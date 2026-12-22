module

public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Coslice
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

/-!
# Cocartesian Edges and Cocartesian Fibrations

Building on TauCeti's definitions and basic closure properties in
`TauCeti.AlgebraicTopology.SimplicialSet.Coslice` and
`TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic` (which provide
`SSet.coslice.restrictionMap`, `SSet.Edge.IsCoCartesian`, `SSet.CoCartesianFibration`, and their
isomorphism, pullback, and composition closure), this module proves the coslice trivial-fibration
characterization of coCartesian edges, opposite duality between coCartesian and Cartesian
fibrations, chosen-lift accessors, equivalence lifting for Cartesian and coCartesian edges, and the
fact that every coCartesian fibration over a quasicategory is a categorical fibration.

## Main declarations

- `SSet.Edge.isCartesian_opEquiv_iff`, `SSet.Edge.isCoCartesian_iff`,
  `SSet.Edge.isCoCartesian_opEquiv_iff`: opposite-duality equivalences and coslice
  trivial-fibration characterization of coCartesian edges.
- `SSet.Edge.IsCartesian.isEquivalence_of_isEquivalence_map`,
  `SSet.Edge.IsCoCartesian.isEquivalence_of_isEquivalence_map`: Cartesian and coCartesian lifts of
  equivalences between quasicategories are equivalences.
- `SSet.coCartesianFibration_iff_cartesianFibration_op`, `SSet.cartesianFibration_op_iff`,
  `SSet.coCartesianFibration_op_iff`, `SSet.CoCartesianFibration.chosenLiftTarget`,
  `SSet.CoCartesianFibration.chosenLiftEdge`, `SSet.CoCartesianFibration.categoricalFibration`,
  `SSet.stdSimplex.not_coCartesianFibration_δ_one`: opposite duality, chosen lifts, categorical
  fibration instance, and `Δ[1]` witnesses.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet
/-! ### Coslice characterization of coCartesian edges -/

namespace Edge
section Defs
variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- The opposite edge `Edge.opEquiv f` is `(opFunctor.map p)`-cartesian if and only if `f` is
`p`-coCartesian. -/
@[simp, grind =]
lemma isCartesian_opEquiv_iff (f : X.Edge x y) (p : X ⟶ S) :
    (Edge.opEquiv f).IsCartesian (opFunctor.map p) ↔ f.IsCoCartesian p :=
  (isCoCartesian_iff_isCartesian_opEquiv f p).symm

/-- An edge `f : x ⟶ y` is `p`-coCartesian if and only if the coslice restriction morphism
`coslice.restrictionMap (stdSimplex.δ 1) p (yonedaEquiv.symm f.edge)` has the right lifting
property with respect to all monomorphisms. -/
theorem isCoCartesian_iff (f : X.Edge x y) (p : X ⟶ S) :
    f.IsCoCartesian p ↔
      (monomorphisms SSet.{u}).rlp
        (coslice.restrictionMap (stdSimplex.δ 1) p (yonedaEquiv.symm f.edge)) := by
  let σ : Δ[1] ⟶ X := yonedaEquiv.symm f.edge
  let σ' : Δ[1] ⟶ X.op := yonedaEquiv.symm (Edge.opEquiv f).edge
  have hσ : σ' = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map σ := by
    dsimp [σ', σ]
    rw [Edge.opEquiv_edge]
    exact (stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm f.edge).symm
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 1) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ 1 := by
      ext j; fin_cases j; rfl
    change SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.stdSimplex.map (SimplexCategory.δ 1))
    rw [stdSimplex.map_comp_opIso_inv, hrev]
  rw [isCoCartesian_iff_isCartesian_opEquiv, Edge.isCartesian_iff,
    ← opFunctor.rlp_monomorphisms_map_iff (coslice.restrictionMap _ _ _)]
  let i : Δ[0] ⟶ Δ[1] := stdSimplex.δ 1
  let i' : Δ[0] ⟶ Δ[1] := stdSimplex.δ 0
  let e_top : opFunctor.obj (coslice σ) ≅ slice σ' :=
    asIso (coslice.opCosliceToSlice σ) ≪≫
      slice.mapIso (stdSimplex.opIso ⦋1⦌).symm (Iso.refl X.op)
        (by dsimp; rw [Category.comp_id, hσ])
  let e_A : opFunctor.obj (coslice (i ≫ σ)) ≅ slice (i' ≫ σ') :=
    asIso (coslice.opCosliceToSlice (i ≫ σ)) ≪≫
      slice.mapIso (stdSimplex.opIso ⦋0⦌).symm (Iso.refl X.op) (by
        dsimp [i, i']
        rw [Category.comp_id, opFunctor.map_comp, ← Category.assoc, ← hδ, Category.assoc, hσ])
  let e_B : opFunctor.obj (coslice (σ ≫ p)) ≅ slice (σ' ≫ opFunctor.map p) :=
    asIso (coslice.opCosliceToSlice (σ ≫ p)) ≪≫
      slice.mapIso (stdSimplex.opIso ⦋1⦌).symm (Iso.refl S.op) (by
        dsimp
        rw [Category.comp_id, opFunctor.map_comp, ← Category.assoc, hσ])
  let e_C : opFunctor.obj (coslice (i ≫ σ ≫ p)) ≅ slice (i' ≫ σ' ≫ opFunctor.map p) :=
    asIso (coslice.opCosliceToSlice (i ≫ σ ≫ p)) ≪≫
      slice.mapIso (stdSimplex.opIso ⦋0⦌).symm (Iso.refl S.op) (by
        dsimp [i, i']
        rw [Category.comp_id, opFunctor.map_comp, opFunctor.map_comp, ← Category.assoc,
          ← Category.assoc, ← hδ, Category.assoc, Category.assoc,
          ← Category.assoc _ _ (opFunctor.map p), ← hσ])
  let f₁₀ : coslice (i ≫ σ) ⟶ coslice (i ≫ σ ≫ p) := coslice.map (𝟙 Δ[0]) p (by simp)
  let f₂₀ : coslice (σ ≫ p) ⟶ coslice (i ≫ σ ≫ p) := coslice.map i (𝟙 S) (by simp)
  let f₁ := opFunctor.map f₁₀
  let f₂ := opFunctor.map f₂₀
  let g₁ : slice (i' ≫ σ') ⟶ slice (i' ≫ σ' ≫ opFunctor.map p) :=
    slice.map (𝟙 Δ[0]) (opFunctor.map p) (by simp)
  let g₂ : slice (σ' ≫ opFunctor.map p) ⟶ slice (i' ≫ σ' ≫ opFunctor.map p) :=
    slice.map i' (𝟙 S.op) (by simp)
  have hw₁ : f₁ ≫ e_C.hom = e_A.hom ≫ g₁ := by
    apply slice.hom_ext
    dsimp [f₁, f₁₀, g₁, e_A, e_C]
    simp [coslice.opCosliceToSlice_map_assoc]
  have hδ' : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map i =
      i' ≫ (stdSimplex.opIso ⦋1⦌).inv := hδ.symm
  have hslice_map {W K L C D M : SSet.{u}} {q₁ : K ⟶ C} {q₂ : L ⟶ D}
      (F : W ⟶ slice q₁) (j : L ⟶ K) (g : C ⟶ D) (h : j ≫ q₁ ≫ g = q₂)
      (u : M ⟶ L) :
      join.map (F ≫ slice.map j g h) u ≫ (slice.homEquiv (𝟙 (slice q₂))).val =
        join.map F (u ≫ j) ≫ (slice.homEquiv (𝟙 (slice q₁))).val ≫ g := by
    have h1 : join.map (F ≫ slice.map j g h) (𝟙 L) ≫ (slice.homEquiv (𝟙 (slice q₂))).val =
        (slice.homEquiv (F ≫ slice.map j g h)).val := by
      rw [← slice.homEquiv_comp_coe, Category.comp_id]
    have h2 : join.map F (𝟙 K) ≫ (slice.homEquiv (𝟙 (slice q₁))).val =
        (slice.homEquiv F).val := by
      rw [← slice.homEquiv_comp_coe, Category.comp_id]
    calc join.map (F ≫ slice.map j g h) u ≫ (slice.homEquiv (𝟙 (slice q₂))).val
        = join.map (𝟙 W) u ≫ join.map (F ≫ slice.map j g h) (𝟙 L) ≫
            (slice.homEquiv (𝟙 (slice q₂))).val := by
          rw [← join.map_comp_assoc, Category.id_comp, Category.comp_id]
      _ = join.map (𝟙 W) u ≫ (slice.homEquiv (F ≫ slice.map j g h)).val := by rw [h1]
      _ = join.map (𝟙 W) (u ≫ j) ≫ (slice.homEquiv F).val ≫ g := by
          rw [slice.homEquiv_comp_map_coe, ← join.map_comp_assoc, Category.id_comp]
      _ = join.map F (u ≫ j) ≫ (slice.homEquiv (𝟙 (slice q₁))).val ≫ g := by
          rw [← h2, Category.assoc, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
  have hw₂ : f₂ ≫ e_C.hom = e_B.hom ≫ g₂ := by
    apply slice.hom_ext
    dsimp [f₂, f₂₀, g₂, e_B, e_C]
    simp only [slice.mapIso_hom, Iso.refl_hom, Iso.symm_hom, slice.homEquiv_comp_coe,
      slice.homEquiv_map_coe, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
    rw [coslice.opCosliceToSlice_map, hslice_map, hslice_map]
    simp [hδ']
  let e_bot := Limits.PreservesPullback.iso opFunctor f₁₀ f₂₀ ≪≫
    asIso (Limits.pullback.map f₁ f₂ g₁ g₂ e_A.hom e_B.hom e_C.hom hw₁ hw₂)
  refine ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk e_top e_bot ?_)).symm
  symm
  apply Limits.pullback.hom_ext
  · apply slice.hom_ext
    have hL : (opFunctor.map (coslice.restrictionMap i p σ) ≫ e_bot.hom) ≫
        Limits.pullback.fst g₁ g₂ =
        opFunctor.map (coslice.map i (𝟙 X) (by simp)) ≫ e_A.hom := by
      dsimp [e_bot]
      rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst,
        Limits.pullbackComparison_comp_fst_assoc, ← opFunctor.map_comp_assoc,
        coslice.restrictionMap_fst]
    change (slice.homEquiv ((opFunctor.map (coslice.restrictionMap i p σ) ≫ e_bot.hom) ≫
      Limits.pullback.fst g₁ g₂)).val =
      (slice.homEquiv (e_top.hom ≫ (slice.restrictionMap i' (opFunctor.map p) σ' ≫
        Limits.pullback.fst g₁ g₂))).val
    rw [hL, slice.restrictionMap_fst]
    dsimp [e_A, e_top]
    simp only [slice.mapIso_hom, Iso.refl_hom, Iso.symm_hom, slice.homEquiv_comp_coe,
      slice.homEquiv_map_coe, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
    rw [coslice.opCosliceToSlice_map, hslice_map, hslice_map]
    simp [hδ']
  · apply slice.hom_ext
    have hL : (opFunctor.map (coslice.restrictionMap i p σ) ≫ e_bot.hom) ≫
        Limits.pullback.snd g₁ g₂ =
        opFunctor.map (coslice.map (𝟙 Δ[1]) p (by simp)) ≫ e_B.hom := by
      dsimp [e_bot]
      rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd,
        Limits.pullbackComparison_comp_snd_assoc, ← opFunctor.map_comp_assoc,
        coslice.restrictionMap_snd]
    change (slice.homEquiv ((opFunctor.map (coslice.restrictionMap i p σ) ≫ e_bot.hom) ≫
      Limits.pullback.snd g₁ g₂)).val =
      (slice.homEquiv (e_top.hom ≫ (slice.restrictionMap i' (opFunctor.map p) σ' ≫
        Limits.pullback.snd g₁ g₂))).val
    rw [hL, slice.restrictionMap_snd]
    dsimp [e_B, e_top]
    simp only [slice.mapIso_hom, Iso.refl_hom, Iso.symm_hom, slice.homEquiv_comp_coe,
      slice.homEquiv_map_coe, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
    rw [coslice.opCosliceToSlice_map, hslice_map,
      reassoc_of% (hslice_map (coslice.opCosliceToSlice σ))]
    simp

end Defs
/-! ### Opposite duality, base change, and equivalence lifting -/

section Properties
variable {X S : SSet.{u}} {x y : X _⦋0⦌}
private lemma isCartesian_iff_of_iso {X' S' : SSet.{u}} {x' y' : X' _⦋0⦌}
    (f : X.Edge x y) (f' : X'.Edge x' y') (p : X ⟶ S) (p' : X' ⟶ S')
    (eX : X ≅ X') (eS : S ≅ S') (hp : eX.hom ≫ p' = p ≫ eS.hom)
    (hf : eX.hom.app _ f.edge = f'.edge) :
    f.IsCartesian p ↔ f'.IsCartesian p' := by
  have sq : IsPullback eX.hom p p' eS.hom := IsPullback.of_horiz_isIso ⟨hp⟩
  have sq' : IsPullback eX.inv p' p eS.inv := IsPullback.of_horiz_isIso ⟨by
    rw [Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, eS.hom_inv_id, Category.comp_id]⟩
  refine ⟨fun h ↦ Edge.IsCartesian.of_isPullback sq' (h.of_edge_eq ?_),
    fun h ↦ Edge.IsCartesian.of_isPullback sq (h.of_edge_eq hf.symm)⟩
  rw [Edge.map_edge, ← hf, ← NatTrans.comp_app_apply, eX.hom_inv_id, NatTrans.id_app,
    ConcreteCategory.id_apply]

/-- The opposite edge `Edge.opEquiv f` is `(opFunctor.map p)`-coCartesian if and only if `f` is
`p`-cartesian. -/
@[simp, grind =]
lemma isCoCartesian_opEquiv_iff (f : X.Edge x y) (p : X ⟶ S) :
    (Edge.opEquiv f).IsCoCartesian (opFunctor.map p) ↔ f.IsCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv]
  refine isCartesian_iff_of_iso (Edge.opEquiv (Edge.opEquiv f)) f
    (opFunctor.map (opFunctor.map p)) p
    (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app S)
    (opFunctorCompOpFunctorIso.hom.naturality p).symm ?_
  simp [Edge.opEquiv_edge]

private lemma join_map_stdSimplex_eq (n₁ n₂ m₁ m₂ : ℕ)
    (f : ⦋n₁⦌ ⟶ ⦋n₂⦌) (g : ⦋m₁⦌ ⟶ ⦋m₂⦌)
    (h : ⦋n₁ + m₁ + 1⦌ ⟶ ⦋n₂ + m₂ + 1⦌)
    (H : ∀ k : Fin (n₁ + m₁ + 2),
      (if hk : (k : ℕ) ≤ n₁ then
        Fin.castLE (by dsimp; omega) (f.toOrderHom ⟨k, by dsimp; omega⟩)
      else
        Fin.cast (by dsimp; omega)
          (Fin.natAdd (n₂ + 1) (g.toOrderHom ⟨k - (n₁ + 1), by dsimp; omega⟩))) =
        h.toOrderHom k) :
    (join.stdSimplexIso.{u} n₁ m₁).inv ≫
      join.map (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.{u}.map g) =
      SSet.stdSimplex.{u}.map h ≫ (join.stdSimplexIso n₂ m₂).inv := by
  rw [Iso.eq_comp_inv]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ (join.yonedaEquiv_stdSimplexIso_inv_map_hom f g k).trans ?_
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply, H k]

private lemma stdSimplex_zero_one_inr_δ₀ :
    stdSimplex.δ (0 : Fin 3) ≫ (join.stdSimplexIso.{u} 0 1).inv = join.inr Δ[0] Δ[1] :=
  (Iso.comp_inv_eq _).2 <| yonedaEquiv.injective <| stdSimplex.ext _ _ fun i ↦
    Eq.trans (by fin_cases i <;> rfl) (join.yonedaEquiv_inr_comp_stdSimplexIso_hom i).symm

private lemma stdSimplex_zero_one_δ₁ :
    stdSimplex.δ (1 : Fin 3) ≫ (join.stdSimplexIso.{u} 0 1).inv =
      (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ 0) := by
  rw [← SSet.stdSimplex.map_id ⦋0⦌]
  exact (join_map_stdSimplex_eq 0 0 0 1 _ _ _ fun k ↦ by fin_cases k <;> rfl).symm

private lemma stdSimplex_one_zero_inr :
    join.inr Δ[1] Δ[0] ≫ (join.stdSimplexIso.{u} 1 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  yonedaEquiv.injective <| stdSimplex.ext _ _ fun i ↦
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom i).trans (by fin_cases i; rfl)

private lemma stdSimplex_one_one_δ (j : Fin 2) :
    (join.stdSimplexIso.{u} 0 0).inv ≫ join.map (stdSimplex.δ j) (𝟙 Δ[0]) =
      stdSimplex.δ j.castSucc ≫ (join.stdSimplexIso 1 0).inv := by
  rw [← SSet.stdSimplex.map_id ⦋0⦌]
  exact join_map_stdSimplex_eq 0 1 0 0 _ _ _ fun k ↦ by fin_cases j <;> fin_cases k <;> rfl

private lemma stdSimplex_one_one_full_δ_left (j : Fin 2) :
    (join.stdSimplexIso.{u} 0 1).inv ≫ join.map (stdSimplex.δ j) (𝟙 Δ[1]) =
      stdSimplex.δ j.castSucc.castSucc ≫ (join.stdSimplexIso 1 1).inv := by
  rw [← SSet.stdSimplex.map_id ⦋1⦌]
  exact join_map_stdSimplex_eq 0 1 1 1 _ _ _ fun k ↦ by fin_cases j <;> fin_cases k <;> rfl

private lemma stdSimplex_one_one_full_δ_right (j : Fin 2) :
    (join.stdSimplexIso.{u} 1 0).inv ≫ join.map (𝟙 Δ[1]) (stdSimplex.δ j) =
      stdSimplex.δ (Fin.natAdd 2 j) ≫ (join.stdSimplexIso 1 1).inv := by
  rw [← SSet.stdSimplex.map_id ⦋1⦌]
  exact join_map_stdSimplex_eq 1 1 0 1 _ _ _ fun k ↦ by fin_cases j <;> fin_cases k <;> rfl

private lemma stdSimplex_one_one_inr :
    join.inr Δ[1] Δ[1] ≫ (join.stdSimplexIso.{u} 1 1).hom =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  yonedaEquiv.injective <| stdSimplex.ext _ _ fun i ↦
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom i).trans (by fin_cases i <;> rfl)

private lemma exists_leftInverse_of_isCartesian_of_isEquivalence_map
    {f : X.Edge x y} {p : X ⟶ S}
    (hf : f.IsCartesian p) (he : (f.map p).IsEquivalence) :
    ∃ g : X.Edge y x, Nonempty (CompStruct g f (Edge.id y)) := by
  let σf : Δ[1] ⟶ X := yonedaEquiv.symm f.edge
  let i₀ : Δ[0] ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let rf := slice.restrictionMap i₀ p σf
  have hrf : (monomorphisms SSet.{u}).rlp rf := (Edge.isCartesian_iff f p).1 hf
  have hδ₀_σf : i₀ ≫ σf = SSet.const y := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, yonedaEquiv_symm_zero]
  let I := he.invStruct
  let e_idy : Δ[1] ⟶ X := yonedaEquiv.symm (Edge.id y).edge
  have hcy_sub : join.inr Δ[0] Δ[0] ≫ (join.stdSimplexIso 0 0).hom ≫ e_idy = i₀ ≫ σf := by
    rw [← join.δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, (Edge.id y).tgt_eq, yonedaEquiv_symm_zero, hδ₀_σf]
  let cy : Δ[0] ⟶ slice (i₀ ≫ σf) :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 0 0).hom ≫ e_idy, hcy_sub⟩
  have hcS_sub : join.inr Δ[0] Δ[1] ≫ (join.stdSimplexIso 0 1).hom ≫
      yonedaEquiv.symm I.invHomId.simplex = σf ≫ p := by
    rw [← stdSimplex_zero_one_inr_δ₀, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, I.invHomId.d₀, Edge.map_edge, yonedaEquiv_symm_comp]
  let cS : Δ[0] ⟶ slice (σf ≫ p) :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm I.invHomId.simplex,
      hcS_sub⟩
  have hcyS : cy ≫ slice.map (p := i₀ ≫ σf) (q := i₀ ≫ σf ≫ p) (𝟙 Δ[0]) p (by simp) =
      cS ≫ slice.map (p := σf ≫ p) (q := i₀ ≫ σf ≫ p) i₀ (𝟙 S) (by simp) := by
    apply slice.hom_ext
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe]
    have hcy_coe : (slice.homEquiv cy).val = (join.stdSimplexIso 0 0).hom ≫ e_idy :=
      congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
    have hcS_coe : (slice.homEquiv cS).val =
        (join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm I.invHomId.simplex :=
      congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
    rw [hcy_coe, hcS_coe, join.map_id, Category.id_comp, Category.comp_id,
      ← cancel_epi (join.stdSimplexIso 0 0).inv, ← Category.assoc (join.stdSimplexIso 0 0).inv,
      Iso.inv_hom_id_assoc, ← Category.assoc,
      ← stdSimplex_zero_one_δ₁, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, I.invHomId.d₁]
    change yonedaEquiv.symm (Edge.id y).edge ≫ p = _
    rw [yonedaEquiv_symm_comp, ← Edge.map_edge (Edge.id y) p, Edge.map_id]
  let b₀ := Limits.pullback.lift cy cS hcyS
  have := hrf _ (monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  have sq₀ : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι rf b₀ :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let τ₂ : join Δ[0] Δ[1] ⟶ X := (slice.homEquiv sq₀.lift).val
  let σ₂ : X _⦋2⦌ := yonedaEquiv ((join.stdSimplexIso 0 1).inv ≫ τ₂)
  have hτ₂_inr : join.inr Δ[0] Δ[1] ≫ τ₂ = σf := (slice.homEquiv sq₀.lift).property
  have hτ₂_fst : join.map (𝟙 Δ[0]) i₀ ≫ τ₂ = (join.stdSimplexIso 0 0).hom ≫ e_idy := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).val) (sq₀.fac_right =≫ Limits.pullback.fst _ _)
    rw [Category.assoc, slice.restrictionMap_fst, Limits.pullback.lift_fst,
      slice.homEquiv_comp_map_coe, Category.comp_id] at h
    exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _))
  have hσ₂_d₀ : X.δ 0 σ₂ = f.edge := by
    dsimp [σ₂]
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% stdSimplex_zero_one_inr_δ₀, hτ₂_inr]
    exact Equiv.apply_symm_apply _ _
  have hσ₂_d₁ : X.δ 1 σ₂ = (Edge.id y).edge := by
    dsimp [σ₂]
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% stdSimplex_zero_one_δ₁, hτ₂_fst,
      Iso.inv_hom_id_assoc]
    exact Equiv.apply_symm_apply _ _
  have hg_src : X.δ 1 (X.δ 2 σ₂) = y := by
    rw [← (Edge.id y).src_eq, ← hσ₂_d₁]
    exact (X.δ_comp_δ_self_apply (i := 1) σ₂).symm
  have hg_tgt : X.δ 0 (X.δ 2 σ₂) = x := by
    rw [← f.src_eq, ← hσ₂_d₀]
    exact X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ₂
  exact ⟨Edge.mk (X.δ 2 σ₂) hg_src hg_tgt, ⟨CompStruct.mk σ₂ rfl hσ₂_d₀ hσ₂_d₁⟩⟩

private lemma exists_three_simplex_of_isEquivalence [Quasicategory S]
    {s₀ s₁ : S _⦋0⦌} {e : S.Edge s₀ s₁} (he : e.IsEquivalence)
    {h₀ : S.Edge s₀ s₀} (c_hf : CompStruct h₀ e e) :
    ∃ ω : Δ[3] ⟶ S,
      stdSimplex.δ 0 ≫ ω = yonedaEquiv.symm (CompStruct.idComp e).simplex ∧
      stdSimplex.δ 1 ≫ ω = yonedaEquiv.symm c_hf.simplex ∧
      stdSimplex.δ 2 ≫ ω = yonedaEquiv.symm (CompStruct.idComp e).simplex := by
  let c_id : CompStruct (Edge.id s₀) e e := CompStruct.idComp e
  let wS : ∀ j : Fin 4, j ≠ Fin.last 3 → (Δ[2] ⟶ S) := fun j _ ↦
    ![yonedaEquiv.symm c_id.simplex, yonedaEquiv.symm c_hf.simplex,
      yonedaEquiv.symm c_id.simplex, yonedaEquiv.symm c_id.simplex] j
  have hwS : horn.IsCompatible wS := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [Fin.last] at hj hk hjk ⊢ <;>
      simp [wS, c_id, stdSimplex.δ_comp_yonedaEquiv_symm, c_hf.d₀, c_hf.d₁,
        -Edge.id_edge, -CompStruct.idComp_simplex]
  have hedge : horn.edge.{u} 3 (Fin.last 3) 2 (Fin.last 3) (Fin.le_last _) (by simp) =
      (horn.ι (Fin.last 3) 0 (by decide)).app _ (yonedaEquiv (stdSimplex.δ 0)) := by
    refine (horn.ι_app_edge (Fin.last 3) 0 (by decide) 1 2 (by decide)).symm.trans (congrArg _ ?_)
    ext i; fin_cases i <;> rfl
  have he_last : (Edge.mk' (hwS.desc.app _
      (horn.edge 3 (Fin.last 3) (Fin.castSucc (Fin.last 2)) (Fin.last 3)
        (Fin.le_last _) (by simp)))).IsEquivalence := by
    refine (isEquivalence_iff_of_edge_eq (e' := e) ?_).2 he
    change hwS.desc.app _ (horn.edge 3 (Fin.last 3) 2 (Fin.last 3) (Fin.le_last _) (by simp)) =
      e.edge
    rw [hedge, hwS.desc_app_ι_app, ← yonedaEquiv_comp]
    simp [wS, c_id, stdSimplex.δ_comp_yonedaEquiv_symm, -CompStruct.idComp_simplex]
  obtain ⟨ω, hω⟩ := Quasicategory.hornFilling_last (n := 1) hwS.desc he_last
  have hface (j : Fin 4) (hj : j ≠ Fin.last 3) : stdSimplex.δ j ≫ ω = wS j hj := by
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ← hwS.δ_yonedaEquiv_of_desc_eq hω j hj]
  exact ⟨ω, hface 0 (by decide), hface 1 (by decide), hface 2 (by decide)⟩

private lemma compStruct_id_id_of_join_hom {f : X.Edge x y} {h : X.Edge x x}
    (c_hf : CompStruct h f f) (τ₃ : join Δ[1] Δ[1] ⟶ X)
    (hτ₃_v₀ : join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[1]) ≫ τ₃ =
      (join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm c_hf.simplex)
    (hτ₃_v₁ : join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[1]) ≫ τ₃ =
      (join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm (CompStruct.idComp f).simplex)
    (hτ₃_bX : join.map (𝟙 Δ[1]) (stdSimplex.δ (0 : Fin 2)) ≫ τ₃ =
      (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm (CompStruct.idComp f).simplex) :
    Nonempty (CompStruct (Edge.id x) (Edge.id x) h) := by
  let c_id : CompStruct (Edge.id x) f f := CompStruct.idComp f
  let ξ : X _⦋2⦌ := yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
    join.map (𝟙 Δ[1]) (stdSimplex.δ (1 : Fin 2)) ≫ τ₃)
  let σ₃ : Δ[3] ⟶ X := (join.stdSimplexIso 1 1).inv ≫ τ₃
  have hξ : yonedaEquiv.symm ξ = stdSimplex.δ (3 : Fin 4) ≫ σ₃ := by
    rw [Equiv.symm_apply_apply (yonedaEquiv (X := X)), ← Category.assoc,
      stdSimplex_one_one_full_δ_right 1]
    rfl
  have hσ₃_0 : stdSimplex.δ (0 : Fin 4) ≫ σ₃ = yonedaEquiv.symm c_id.simplex := by
    change stdSimplex.δ (0 : Fin 2).castSucc.castSucc ≫ (join.stdSimplexIso 1 1).inv ≫ τ₃ = _
    rw [← Category.assoc, ← stdSimplex_one_one_full_δ_left 0, Category.assoc, hτ₃_v₁,
      Iso.inv_hom_id_assoc]
  have hσ₃_1 : stdSimplex.δ (1 : Fin 4) ≫ σ₃ = yonedaEquiv.symm c_hf.simplex := by
    change stdSimplex.δ (1 : Fin 2).castSucc.castSucc ≫ (join.stdSimplexIso 1 1).inv ≫ τ₃ = _
    rw [← Category.assoc, ← stdSimplex_one_one_full_δ_left 1, Category.assoc, hτ₃_v₀,
      Iso.inv_hom_id_assoc]
  have hσ₃_2 : stdSimplex.δ (2 : Fin 4) ≫ σ₃ = yonedaEquiv.symm c_id.simplex := by
    change stdSimplex.δ (Fin.natAdd 2 (0 : Fin 2)) ≫ (join.stdSimplexIso 1 1).inv ≫ τ₃ = _
    rw [← Category.assoc, ← stdSimplex_one_one_full_δ_right 0, Category.assoc, hτ₃_bX,
      Iso.inv_hom_id_assoc]
  have hδ₃ (i : Fin 3) : stdSimplex.δ i ≫ stdSimplex.δ (3 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ i.castSucc :=
    SSet.stdSimplex.δ_comp_δ (n := 1) (i := i) (j := 2) (Fin.le_last i)
  have hξ_d₀ : X.δ 0 ξ = (Edge.id x).edge := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hξ, reassoc_of% (hδ₃ 0)]
    exact (stdSimplex.δ 2 ≫= hσ₃_0).trans
      ((stdSimplex.δ_comp_yonedaEquiv_symm _ 2).trans (congrArg yonedaEquiv.symm c_id.d₂))
  have hξ_d₁ : X.δ 1 ξ = h.edge := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hξ, reassoc_of% (hδ₃ 1)]
    exact (stdSimplex.δ 2 ≫= hσ₃_1).trans
      ((stdSimplex.δ_comp_yonedaEquiv_symm _ 2).trans (congrArg yonedaEquiv.symm c_hf.d₂))
  have hξ_d₂ : X.δ 2 ξ = (Edge.id x).edge := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hξ, reassoc_of% (hδ₃ 2)]
    exact (stdSimplex.δ 2 ≫= hσ₃_2).trans
      ((stdSimplex.δ_comp_yonedaEquiv_symm _ 2).trans (congrArg yonedaEquiv.symm c_id.d₂))
  exact ⟨CompStruct.mk ξ hξ_d₂ hξ_d₀ hξ_d₁⟩

/-- Between quasicategories `X` and `S`, every `p`-cartesian edge `f` of `X` whose base image
`f.map p` is an equivalence in `S` is itself an equivalence in `X`. -/
theorem IsCartesian.isEquivalence_of_isEquivalence_map [Quasicategory X] [Quasicategory S]
    {f : X.Edge x y} {p : X ⟶ S} (hf : f.IsCartesian p) (he : (f.map p).IsEquivalence) :
    f.IsEquivalence := by
  open Truncated.HomotopyCategory₂ in
  let σf : Δ[1] ⟶ X := yonedaEquiv.symm f.edge
  let i₀ : Δ[0] ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let rf := slice.restrictionMap i₀ p σf
  have hrf : (monomorphisms SSet.{u}).rlp rf := (Edge.isCartesian_iff f p).1 hf
  obtain ⟨g, ⟨c_gf⟩⟩ := exists_leftInverse_of_isCartesian_of_isEquivalence_map hf he
  let X₂ := (truncation 2).obj X
  have h_gf_ho : homMk g.toTruncated ≫ homMk f.toTruncated =
      𝟙 (Truncated.HomotopyCategory₂.mk (X := X₂) y) := by
    rw [c_gf.toTruncated.homotopyCategory₂_fac, toTruncated_id]
    exact homMk_id (Truncated.HomotopyCategory₂.mk (X := X₂) y)
  let h : X.Edge x x := Edge.ofTruncated (Truncated.Edge.comp f.toTruncated g.toTruncated)
  let c_fg : CompStruct f g h :=
    CompStruct.ofTruncated (Truncated.Edge.compStruct f.toTruncated g.toTruncated)
  have h_hf_ho : homMk h.toTruncated ≫ homMk f.toTruncated = homMk f.toTruncated := by
    rw [← c_fg.toTruncated.homotopyCategory₂_fac, Category.assoc, h_gf_ho, Category.comp_id]
  let c_hf : CompStruct h f f :=
    CompStruct.ofTruncated (.ofHomotopyCategory₂Fac h_hf_ho)
  let c_id : CompStruct (Edge.id x) f f := CompStruct.idComp f
  have hc_id_map : (c_id.map p).simplex = (CompStruct.idComp (f.map p)).simplex := by
    simp [c_id, CompStruct.idComp_simplex, Edge.map_edge, σ_naturality_apply]
  obtain ⟨ω, hω₀, hω₁, hω₂⟩ := exists_three_simplex_of_isEquivalence he
    ((c_hf.map p).ofEq rfl rfl rfl)
  let v₀ : Δ[0] ⟶ slice σf :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm c_hf.simplex, by
      rw [← stdSimplex_zero_one_inr_δ₀, Category.assoc, Iso.inv_hom_id_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, c_hf.d₀]⟩
  let v₁ : Δ[0] ⟶ slice σf :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm c_id.simplex, by
      rw [← stdSimplex_zero_one_inr_δ₀, Category.assoc, Iso.inv_hom_id_assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, c_id.d₀]⟩
  have hcomp_t : boundary.IsCompatible (n := 0) (fun j : Fin 2 ↦ if j = 0 then v₁ else v₀) :=
    (boundary.isCompatible_zero_iff_true _).2 trivial
  let bX : Δ[1] ⟶ slice (i₀ ≫ σf) :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm c_id.simplex, by
      rw [reassoc_of% stdSimplex_one_zero_inr, stdSimplex.δ_comp_yonedaEquiv_symm, c_id.d₀]⟩
  let bS : Δ[1] ⟶ slice (σf ≫ p) :=
    slice.homEquiv.symm ⟨(join.stdSimplexIso 1 1).hom ≫ ω, by
      rw [reassoc_of% stdSimplex_one_one_inr, hω₀, stdSimplex.δ_comp_yonedaEquiv_symm,
        (CompStruct.idComp (f.map p)).d₀, Edge.map_edge, yonedaEquiv_symm_comp]⟩
  have hv₀_coe : (slice.homEquiv v₀).val =
      (join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm c_hf.simplex :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
  have hv₁_coe : (slice.homEquiv v₁).val =
      (join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm c_id.simplex :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
  have hbX_coe : (slice.homEquiv bX).val =
      (join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm c_id.simplex :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
  have hbS_coe : (slice.homEquiv bS).val = (join.stdSimplexIso 1 1).hom ≫ ω :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _)
  have hbXS : bX ≫ slice.map (p := i₀ ≫ σf) (q := i₀ ≫ σf ≫ p) (𝟙 Δ[0]) p (by simp) =
      bS ≫ slice.map (p := σf ≫ p) (q := i₀ ≫ σf ≫ p) i₀ (𝟙 S) (by simp) := by
    apply slice.hom_ext
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe, hbX_coe, hbS_coe,
      join.map_id, Category.id_comp, Category.comp_id, ← cancel_epi (join.stdSimplexIso 1 0).inv,
      ← Category.assoc (join.stdSimplexIso 1 0).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      stdSimplex_one_one_full_δ_right 0, Category.assoc, Iso.inv_hom_id_assoc]
    change yonedaEquiv.symm c_id.simplex ≫ p = stdSimplex.δ 2 ≫ ω
    rw [hω₂, ← hc_id_map, yonedaEquiv_symm_comp]
    rfl
  let b₁ := Limits.pullback.lift bX bS hbXS
  have hsq₁ : hcomp_t.desc ≫ rf = ∂Δ[1].ι ≫ b₁ := by
    refine boundary.hom_ext fun j ↦ ?_
    rw [boundary.ι_ι_assoc, hcomp_t.ι_desc_assoc]
    apply Limits.pullback.hom_ext
    · apply slice.hom_ext
      rw [Category.assoc, slice.restrictionMap_fst, Category.assoc, Limits.pullback.lift_fst,
        slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, hbX_coe, Category.comp_id]
      fin_cases j
      · change join.map (𝟙 Δ[0]) i₀ ≫ (slice.homEquiv v₁).val =
          join.map (stdSimplex.δ 0) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
            yonedaEquiv.symm c_id.simplex
        rw [hv₁_coe, ← cancel_epi (join.stdSimplexIso 0 0).inv, ← Category.assoc,
          ← stdSimplex_zero_one_δ₁, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
          stdSimplex_one_one_δ 0, Category.assoc, Iso.inv_hom_id_assoc]
        change stdSimplex.δ 1 ≫ yonedaEquiv.symm c_id.simplex =
          stdSimplex.δ 0 ≫ yonedaEquiv.symm c_id.simplex
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
          c_id.d₁, c_id.d₀]
      · change join.map (𝟙 Δ[0]) i₀ ≫ (slice.homEquiv v₀).val =
          join.map (stdSimplex.δ 1) (𝟙 Δ[0]) ≫ (join.stdSimplexIso 1 0).hom ≫
            yonedaEquiv.symm c_id.simplex
        rw [hv₀_coe, ← cancel_epi (join.stdSimplexIso 0 0).inv, ← Category.assoc,
          ← stdSimplex_zero_one_δ₁, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
          stdSimplex_one_one_δ 1, Category.assoc, Iso.inv_hom_id_assoc]
        change stdSimplex.δ 1 ≫ yonedaEquiv.symm c_hf.simplex =
          stdSimplex.δ 1 ≫ yonedaEquiv.symm c_id.simplex
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
          c_hf.d₁, c_id.d₁]
    · apply slice.hom_ext
      rw [Category.assoc, slice.restrictionMap_snd, Category.assoc, Limits.pullback.lift_snd,
        slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, hbS_coe, join.map_id,
        Category.id_comp]
      fin_cases j
      · change (slice.homEquiv v₁).val ≫ p =
          join.map (stdSimplex.δ 0) (𝟙 Δ[1]) ≫ (join.stdSimplexIso 1 1).hom ≫ ω
        rw [hv₁_coe, ← cancel_epi (join.stdSimplexIso 0 1).inv,
          ← Category.assoc (join.stdSimplexIso 0 1).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
          stdSimplex_one_one_full_δ_left 0, Category.assoc, Iso.inv_hom_id_assoc]
        change yonedaEquiv.symm c_id.simplex ≫ p = stdSimplex.δ 0 ≫ ω
        rw [hω₀, ← hc_id_map, yonedaEquiv_symm_comp]
        rfl
      · change (slice.homEquiv v₀).val ≫ p =
          join.map (stdSimplex.δ 1) (𝟙 Δ[1]) ≫ (join.stdSimplexIso 1 1).hom ≫ ω
        rw [hv₀_coe, ← cancel_epi (join.stdSimplexIso 0 1).inv,
          ← Category.assoc (join.stdSimplexIso 0 1).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
          stdSimplex_one_one_full_δ_left 1, Category.assoc, Iso.inv_hom_id_assoc]
        change yonedaEquiv.symm c_hf.simplex ≫ p = stdSimplex.δ 1 ≫ ω
        rw [hω₁, yonedaEquiv_symm_comp]
        rfl
  have := hrf _ (monomorphisms.infer_property ∂Δ[1].ι)
  have sq₁ : CommSq hcomp_t.desc ∂Δ[1].ι rf b₁ := ⟨hsq₁⟩
  obtain ⟨c_ξ⟩ := compStruct_id_id_of_join_hom c_hf (slice.homEquiv sq₁.lift).val
    (by
      have h1 := congrArg (fun F ↦ (slice.homEquiv F).val) (boundary.ι 1 ≫= sq₁.fac_left)
      simpa only [boundary.ι_ι_assoc, hcomp_t.ι_desc, Fin.one_eq_zero_iff, Nat.succ_ne_self,
        ↓reduceIte, slice.homEquiv_comp_coe, hv₀_coe] using h1)
    (by
      have h1 := congrArg (fun F ↦ (slice.homEquiv F).val) (boundary.ι 0 ≫= sq₁.fac_left)
      simpa only [boundary.ι_ι_assoc, hcomp_t.ι_desc, ↓reduceIte,
        slice.homEquiv_comp_coe, hv₁_coe] using h1)
    (by
      have h1 := congrArg (fun F ↦ (slice.homEquiv F).val)
        (sq₁.fac_right =≫ Limits.pullback.fst _ _)
      rw [Category.assoc, slice.restrictionMap_fst, Limits.pullback.lift_fst,
        slice.homEquiv_comp_map_coe, Category.comp_id] at h1
      exact h1.trans hbX_coe)
  have hh_id : homMk h.toTruncated = 𝟙 (Truncated.HomotopyCategory₂.mk (X := X₂) x) := by
    have hfac := c_ξ.toTruncated.homotopyCategory₂_fac
    rw [toTruncated_id, homMk_id, Category.id_comp] at hfac
    exact hfac.symm
  have h_fg_ho : homMk f.toTruncated ≫ homMk g.toTruncated =
      𝟙 (Truncated.HomotopyCategory₂.mk (X := X₂) x) := by
    rw [c_fg.toTruncated.homotopyCategory₂_fac, hh_id]
  rw [isEquivalence_iff_isIso]
  exact ⟨homMk g.toTruncated, h_fg_ho, h_gf_ho⟩

/-- Between quasicategories `X` and `S`, every `p`-coCartesian edge `f` of `X` whose base image
`f.map p` is an equivalence in `S` is itself an equivalence in `X`. -/
theorem IsCoCartesian.isEquivalence_of_isEquivalence_map [Quasicategory X] [Quasicategory S]
    {f : X.Edge x y} {p : X ⟶ S} (hf : f.IsCoCartesian p) (he : (f.map p).IsEquivalence) :
    f.IsEquivalence := by
  have : Quasicategory X.op := (quasicategory_op_iff X).2 inferInstance
  have : Quasicategory S.op := (quasicategory_op_iff S).2 inferInstance
  rw [← isEquivalence_opEquiv_iff]
  refine IsCartesian.isEquivalence_of_isEquivalence_map
    ((isCoCartesian_iff_isCartesian_opEquiv f p).1 hf) ?_
  refine (isEquivalence_iff_of_edge_eq (e := Edge.opEquiv (f.map p)) ?_).1
    ((isEquivalence_opEquiv_iff (f.map p)).2 he)
  rw [Edge.opEquiv_edge, Edge.map_edge, Edge.map_edge, opFunctor_map, Edge.opEquiv_edge,
    Equiv.apply_symm_apply]

end Properties
end Edge

/-- A morphism `p : X ⟶ S` is a coCartesian fibration if and only if its opposite
`opFunctor.map p : X.op ⟶ S.op` is a Cartesian fibration. -/
theorem coCartesianFibration_iff_cartesianFibration_op {X S : SSet.{u}} (p : X ⟶ S) :
    CoCartesianFibration p ↔ CartesianFibration (opFunctor.map p) := by
  constructor
  · intro hp
    refine { mem := ((innerFibration_opFunctor_map_iff p).2 inferInstance).mem,
             exists_isCartesian_lift := fun {y' s'} e' ↦ ?_ }
    let x : X _⦋0⦌ := X.opObjEquiv y'
    let s : S _⦋0⦌ := S.opObjEquiv s'
    have hx : (opFunctor.map p).app _ y' = S.opObjEquiv.symm (p.app _ x) := by
      simp [x, opFunctor_map]
    have hs : S.opObjEquiv.symm s = s' := S.opObjEquiv.symm_apply_apply s'
    let e : S.Edge (p.app _ x) s := Edge.mk (S.opObjEquiv e'.edge)
      (S.opObjEquiv.symm.injective ((S.op_δ 0 e'.edge).symm.trans (e'.tgt_eq.trans hx)))
      (S.opObjEquiv.symm.injective ((S.op_δ 1 e'.edge).symm.trans (e'.src_eq.trans hs.symm)))
    obtain ⟨y, f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e
    have hy' : X.opObjEquiv.symm x = y' := Equiv.symm_apply_apply _ _
    let f' : X.op.Edge (X.opObjEquiv.symm y) y' := (Edge.opEquiv f).ofEq rfl hy'
    have hf'_edge : f'.edge = (Edge.opEquiv f).edge := Edge.ofEq_edge (Edge.opEquiv f) rfl hy'
    refine ⟨X.opObjEquiv.symm y, f',
      ((Edge.isCoCartesian_iff_isCartesian_opEquiv f p).1 hf).of_edge_eq hf'_edge.symm, ?_⟩
    rw [Edge.map_edge, hf'_edge, Edge.opEquiv_edge, opFunctor_map, Equiv.apply_symm_apply,
      ← Edge.map_edge f p, hfe]
    exact S.opObjEquiv.symm_apply_apply e'.edge
  · intro hp
    refine { mem := ((innerFibration_opFunctor_map_iff p).1 inferInstance).mem,
             exists_isCoCartesian_lift := fun {x s'} e ↦ ?_ }
    let y' : X.op _⦋0⦌ := X.opObjEquiv.symm x
    have hy' : S.opObjEquiv.symm (p.app _ x) = (opFunctor.map p).app _ y' := by
      simp [y', opFunctor_map]
    let e' : S.op.Edge (S.opObjEquiv.symm s') ((opFunctor.map p).app _ y') :=
      (Edge.opEquiv e).ofEq rfl hy'
    have he'_edge : e'.edge = S.opObjEquiv.symm e.edge :=
      (Edge.ofEq_edge (Edge.opEquiv e) rfl hy').trans (Edge.opEquiv_edge e)
    obtain ⟨x', f', hf', hfe'⟩ := CartesianFibration.exists_isCartesian_lift
      (p := opFunctor.map p) e'
    let y : X _⦋0⦌ := X.opObjEquiv x'
    let f : X.Edge x y := Edge.mk (X.opObjEquiv f'.edge)
      (X.opObjEquiv.symm.injective ((X.op_δ 0 f'.edge).symm.trans f'.tgt_eq))
      (X.opObjEquiv.symm.injective
        ((X.op_δ 1 f'.edge).symm.trans (f'.src_eq.trans (X.opObjEquiv.symm_apply_apply x').symm)))
    have hf : f.IsCoCartesian p := by
      rw [Edge.isCoCartesian_iff_isCartesian_opEquiv]
      exact hf'.of_edge_eq (by simp [f, Edge.opEquiv_edge])
    refine ⟨y, f, hf, ?_⟩
    apply S.opObjEquiv.symm.injective
    have h1 : S.opObjEquiv.symm ((f.map p).edge) = (f'.map (opFunctor.map p)).edge := by
      rw [Edge.map_edge, Edge.map_edge, opFunctor_map]
      rfl
    rw [h1, hfe', he'_edge]

/-- The opposite `opFunctor.map p` is a Cartesian fibration if and only if `p` is a coCartesian
fibration. -/
@[simp, grind =]
theorem cartesianFibration_op_iff {X S : SSet.{u}} (p : X ⟶ S) :
    CartesianFibration (opFunctor.map p) ↔ CoCartesianFibration p :=
  (coCartesianFibration_iff_cartesianFibration_op p).symm

/-- The opposite `opFunctor.map p` is a coCartesian fibration if and only if `p` is a Cartesian
fibration. -/
@[simp, grind =]
theorem coCartesianFibration_op_iff {X S : SSet.{u}} (p : X ⟶ S) :
    CoCartesianFibration (opFunctor.map p) ↔ CartesianFibration p := by
  rw [coCartesianFibration_iff_cartesianFibration_op]
  have hp : (opFunctorCompOpFunctorIso.app X).hom ≫ p =
      opFunctor.map (opFunctor.map p) ≫ (opFunctorCompOpFunctorIso.app S).hom :=
    (opFunctorCompOpFunctorIso.hom.naturality p).symm
  have sq : IsPullback (opFunctorCompOpFunctorIso.app X).hom
      (opFunctor.map (opFunctor.map p)) p (opFunctorCompOpFunctorIso.app S).hom :=
    IsPullback.of_horiz_isIso ⟨hp⟩
  have sq' : IsPullback (opFunctorCompOpFunctorIso.app X).inv
      p (opFunctor.map (opFunctor.map p)) (opFunctorCompOpFunctorIso.app S).inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  exact ⟨fun _ ↦ CartesianFibration.of_isPullback sq',
    fun _ ↦ CartesianFibration.of_isPullback sq⟩

namespace CoCartesianFibration
variable {X S : SSet.{u}}

/-- Chosen target vertex of a `p`-coCartesian lift of `e : p x ⟶ s'` starting at `x`. -/
noncomputable def chosenLiftTarget (p : X ⟶ S) [CoCartesianFibration p] {x : X _⦋0⦌} {s' : S _⦋0⦌}
    (e : S.Edge (p.app _ x) s') : X _⦋0⦌ :=
  (exists_isCoCartesian_lift (p := p) e).choose

/-- Chosen `p`-coCartesian edge `x ⟶ chosenLiftTarget p e` lifting `e : p x ⟶ s'`. -/
noncomputable def chosenLiftEdge (p : X ⟶ S) [CoCartesianFibration p] {x : X _⦋0⦌} {s' : S _⦋0⦌}
    (e : S.Edge (p.app _ x) s') : X.Edge x (chosenLiftTarget p e) :=
  (exists_isCoCartesian_lift (p := p) e).choose_spec.choose

/-- The chosen lift `chosenLiftEdge p e` is `p`-coCartesian. -/
lemma isCoCartesian_chosenLiftEdge (p : X ⟶ S) [CoCartesianFibration p] {x : X _⦋0⦌} {s' : S _⦋0⦌}
    (e : S.Edge (p.app _ x) s') : (chosenLiftEdge p e).IsCoCartesian p :=
  (exists_isCoCartesian_lift (p := p) e).choose_spec.choose_spec.1

/-- Pushing `chosenLiftEdge p e` forward along `p` recovers the underlying `1`-simplex of `e`. -/
lemma map_chosenLiftEdge (p : X ⟶ S) [CoCartesianFibration p] {x : X _⦋0⦌} {s' : S _⦋0⦌}
    (e : S.Edge (p.app _ x) s') : ((chosenLiftEdge p e).map p).edge = e.edge :=
  (exists_isCoCartesian_lift (p := p) e).choose_spec.choose_spec.2

/-- Applying `p` to the underlying `1`-simplex of `chosenLiftEdge p e` yields `e.edge`. -/
@[simp]
lemma app_chosenLiftEdge_edge (p : X ⟶ S) [CoCartesianFibration p] {x : X _⦋0⦌} {s' : S _⦋0⦌}
    (e : S.Edge (p.app _ x) s') : p.app _ (chosenLiftEdge p e).edge = e.edge :=
  map_chosenLiftEdge p e

/-- The opposite of a coCartesian fibration is a Cartesian fibration. -/
instance cartesianFibration_op (p : X ⟶ S) [CoCartesianFibration p] :
    CartesianFibration (opFunctor.map p) :=
  (coCartesianFibration_iff_cartesianFibration_op p).1 inferInstance

/-- The opposite of a Cartesian fibration is a coCartesian fibration. -/
instance op_of_cartesianFibration (p : X ⟶ S) [CartesianFibration p] :
    CoCartesianFibration (opFunctor.map p) :=
  (coCartesianFibration_op_iff p).2 inferInstance

/-- Every coCartesian fibration whose codomain `S` is a quasicategory is a categorical fibration. -/
instance categoricalFibration [Quasicategory S] (p : X ⟶ S) [CoCartesianFibration p] :
    CategoricalFibration p where
  exists_isEquivalence_lift x₀ {s₁} e he := by
    have : Quasicategory X := quasicategory_of_innerFibration p
    refine ⟨chosenLiftTarget p e, chosenLiftEdge p e, ?_, map_chosenLiftEdge p e⟩
    exact (isCoCartesian_chosenLiftEdge p e).isEquivalence_of_isEquivalence_map
      ((Edge.isEquivalence_iff_of_edge_eq (map_chosenLiftEdge p e)).2 he)

end CoCartesianFibration

/-- Positive and negative witnesses for `CoCartesianFibration` on the nontrivial simplicial set
`Δ[1]`: `𝟙 Δ[1]` is a coCartesian fibration, whereas the vertex inclusion `stdSimplex.δ 1 : Δ[0] ⟶
Δ[1]` (selecting vertex `0`) is an inner fibration that is not a coCartesian fibration. -/
theorem stdSimplex.not_coCartesianFibration_δ_one :
    CoCartesianFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      InnerFibration (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) ∧
      ¬ CoCartesianFibration (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
  refine ⟨inferInstance, inferInstance, fun h ↦ ?_⟩
  let x₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := (stdSimplex.δ (1 : Fin 2)).app _ x₀
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hv₀ : v₀ = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  let e : (Δ[1] : SSet.{u}).Edge v₀ v₁ := Edge.mk (yonedaEquiv (𝟙 Δ[1]))
    (by rw [hv₀]; exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  obtain ⟨y, f, -, hfe⟩ := h.exists_isCoCartesian_lift e
  have h01 := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ s 1) hfe
  have hl : ((f.map (stdSimplex.δ (1 : Fin 2))).edge : Δ[1] _⦋1⦌) 1 = 0 := by
    change ((stdSimplex.δ (1 : Fin 2)).app _ f.edge) 1 = 0
    rw [stdSimplex.hom_app_apply, show f.edge 1 = (0 : Fin 1) from Fin.eq_zero _]
    rfl
  exact zero_ne_one (hl.symm.trans h01)

end SSet
