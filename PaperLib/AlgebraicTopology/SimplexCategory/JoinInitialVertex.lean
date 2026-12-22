module

public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex

/-!
# The join with an initial vertex in the simplex category

This file develops additional categorical and simplicial properties of TauCeti's initial-vertex
join endofunctor `SimplexCategory.vertexJoin : ⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌ = ⦋n + 1⦌` of `SimplexCategory`,
dual to `SimplexCategory.joinVertex` (`⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋0⦌`). The initial vertex
`vertexJoinInl m : ⦋0⦌ ⟶ ⦋0⦌ ⋆ m` and the opposite-face inclusion
`vertexJoinInr m : m ⟶ ⦋0⦌ ⋆ m` (`δ 0`) are natural in `m`.

Via the covariant reversal involution `SimplexCategory.rev`, joining an initial vertex and joining
a final vertex are conjugate endofunctors: `rev ⋙ vertexJoin ≅ joinVertex ⋙ rev`,
`vertexJoin ⋙ rev ≅ rev ⋙ joinVertex`, `rev ⋙ vertexJoin ⋙ rev ≅ joinVertex`, and
`rev ⋙ joinVertex ⋙ rev ≅ vertexJoin`, with `rev` swapping the left and right join inclusions.

For a simplicial object `X`, precomposing with `vertexJoin.op` yields the initial décalage
`vertexJoin.op ⋙ X`, whose `n`-simplices are definitionally `X _⦋n + 1⦌`, whose faces and
degeneracies are `X.δ i.succ` and `X.σ i.succ`, and whose augmentation
`SimplicialObject.decalageAugmentation X : vertexJoin.op ⋙ X ⟶ X` is given by `X.δ 0`.
Dually, the final décalage `joinVertex.op ⋙ X` carries the natural augmentation
`SimplicialObject.finalDecalageAugmentation X : joinVertex.op ⋙ X ⟶ X` given in degree `n` by
`X.δ (Fin.last (n + 1))`.

## Main declarations

* `SimplexCategory.vertexJoin_map_eq_tensorHomOf`: comparison of `vertexJoin.map f` with
  `AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f`.
* `SimplexCategory.vertexJoinInl`, `SimplexCategory.vertexJoinInr`: the initial vertex and
  opposite-face inclusion into `⦋0⦌ ⋆ m`.
* `SimplexCategory.revCompVertexJoinIso`, `SimplexCategory.vertexJoinCompRevIso`,
  `SimplexCategory.revCompVertexJoinCompRevIso`, `SimplexCategory.revCompJoinVertexCompRevIso`:
  natural isomorphisms intertwining and conjugating `vertexJoin` and `joinVertex` by
  `SimplexCategory.rev`.
* `CategoryTheory.SimplicialObject.decalageAugmentation`,
  `CategoryTheory.SimplicialObject.finalDecalageAugmentation`: the natural augmentations
  `vertexJoin.op ⋙ X ⟶ X` and `joinVertex.op ⋙ X ⟶ X` given in degree `n` by `X.δ 0` and
  `X.δ (Fin.last (n + 1))`.
-/

public section

open CategoryTheory Opposite Simplicial

namespace SimplexCategory

/-- `SimplexCategory.vertexJoin` agrees on morphisms with the monoidal join
`AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f` up to the canonical object identifications
`⦋m.len + 1⦌ = ⦋0 + m.len + 1⦌`. -/
theorem vertexJoin_map_eq_tensorHomOf {m n : SimplexCategory} (f : m ⟶ n) :
    vertexJoin.map f =
      eqToHom (by simp) ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f ≫ eqToHom (by simp) := by
  ext i : 3
  cases i using Fin.cases with
  | zero =>
    rw [vertexJoin_map_zero]
    ext
    simp [AugmentedSimplexCategory.tensorHomOf, Fin.addCases, OrderHom.comp_coe,
      Function.comp_apply]
  | succ j =>
    let j' : Fin (m.len + 1) := j
    change (vertexJoin.map f).toOrderHom j'.succ = _
    rw [vertexJoin_map_succ]
    ext
    simp [j', AugmentedSimplexCategory.tensorHomOf, Fin.addCases, Fin.subNat, OrderHom.comp_coe,
      Function.comp_apply, Nat.add_comm 1]
    rfl

/-- The initial vertex `0` of `⦋0⦌ ⋆ m`. -/
def vertexJoinInl (m : SimplexCategory) : ⦋0⦌ ⟶ vertexJoin.obj m :=
  const ⦋0⦌ ⦋m.len + 1⦌ 0

/-- Definition of `SimplexCategory.vertexJoinInl` as the constant morphism at `0`. -/
theorem vertexJoinInl_def (m : SimplexCategory) :
    vertexJoinInl m = const ⦋0⦌ ⦋m.len + 1⦌ 0 :=
  (rfl)

/-- On `⦋n⦌`, the initial vertex of the join is the vertex `0` of `⦋n + 1⦌`. -/
@[simp]
theorem vertexJoinInl_mk (n : ℕ) : vertexJoinInl ⦋n⦌ = const ⦋0⦌ ⦋n + 1⦌ 0 :=
  (rfl)

/-- The inclusion of `m` into `⦋0⦌ ⋆ m` as the `0`-th coface map opposite to the initial vertex. -/
def vertexJoinInr (m : SimplexCategory) : m ⟶ vertexJoin.obj m :=
  δ 0

/-- Definition of `SimplexCategory.vertexJoinInr` as the zeroth coface map `δ 0`. -/
theorem vertexJoinInr_def (m : SimplexCategory) :
    vertexJoinInr m = δ 0 :=
  (rfl)

/-- On `⦋n⦌`, the inclusion into the join with an initial vertex is the zeroth coface map `δ 0`. -/
@[simp]
theorem vertexJoinInr_mk (n : ℕ) : vertexJoinInr ⦋n⦌ = δ 0 :=
  (rfl)

/-- Joining an initial vertex is a faithful endofunctor of `SimplexCategory`. -/
instance : vertexJoin.Faithful where
  map_injective h := by
    ext i : 3
    have hi := congr_toOrderHom_apply h i.succ
    rw [vertexJoin_map_succ, vertexJoin_map_succ] at hi
    exact Fin.succ_inj.mp hi

/-- Joining a final vertex is a faithful endofunctor of `SimplexCategory`. -/
instance : joinVertex.Faithful where
  map_injective h := by
    ext i : 3
    have hi := congr_toOrderHom_apply h i.castSucc
    rw [joinVertex_map_castSucc, joinVertex_map_castSucc] at hi
    exact Fin.castSucc_inj.mp hi

/-- The join with an initial vertex preserves the initial vertex. -/
@[reassoc (attr := simp)]
theorem vertexJoinInl_comp_vertexJoin_map {m n : SimplexCategory} (f : m ⟶ n) :
    vertexJoinInl m ≫ vertexJoin.map f = vertexJoinInl n :=
  Hom.ext_zero_left _ _ (vertexJoin_map_zero f)

/-- The inclusion `m ⟶ ⦋0⦌ ⋆ m` is natural in `m`. -/
@[reassoc]
theorem vertexJoinInr_comp_vertexJoin_map {m n : SimplexCategory} (f : m ⟶ n) :
    vertexJoinInr m ≫ vertexJoin.map f = f ≫ vertexJoinInr n := by
  ext i : 3
  exact vertexJoin_map_succ f i

/-- Any coface map avoiding `0` preserves the initial vertex of the join. -/
theorem vertexJoinInl_comp_δ_succ {n : ℕ} (i : Fin (n + 2)) :
    vertexJoinInl ⦋n⦌ ≫ δ i.succ = vertexJoinInl ⦋n + 1⦌ :=
  (congrArg _ (vertexJoin_map_δ i)).symm.trans
    (vertexJoinInl_comp_vertexJoin_map (δ i))

/-- Collapsing `⦋n⦌` to its initial vertex `0` fixes the edge of `⦋0⦌ ⋆ ⦋n⦌` from the joined
initial vertex `0` to the vertex `1`. -/
theorem mkOfSucc_zero_comp_vertexJoin_map {n : ℕ} :
    mkOfSucc (0 : Fin (n + 1)) ≫
        vertexJoin.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0) =
      mkOfSucc 0 := by
  let g : ⦋n⦌ ⟶ ⦋n⦌ := const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0
  have hg0 : g.toOrderHom 0 = 0 := by simp [g]
  have h0 : (mkOfSucc (0 : Fin (n + 1))).toOrderHom 0 = 0 :=
    (mkOfSucc_homToOrderHom_zero (0 : Fin (n + 1))).trans Fin.castSucc_zero
  have h1 : (mkOfSucc (0 : Fin (n + 1))).toOrderHom 1 = (0 : Fin (n + 1)).succ :=
    mkOfSucc_homToOrderHom_one (0 : Fin (n + 1))
  refine Hom.ext_one_left _ _ ?_ ?_
  · exact (congrArg (· 0) (comp_toOrderHom (mkOfSucc (0 : Fin (n + 1)))
        (vertexJoin.map g))).trans
      ((congrArg (vertexJoin.map g).toOrderHom h0).trans
        ((vertexJoin_map_zero g).trans h0.symm))
  · exact (congrArg (· 1) (comp_toOrderHom (mkOfSucc (0 : Fin (n + 1)))
        (vertexJoin.map g))).trans
      ((congrArg (vertexJoin.map g).toOrderHom h1).trans
        ((vertexJoin_map_succ g 0).trans
          ((congrArg Fin.succ hg0).trans h1.symm)))

/-- Collapsing `⦋n⦌` to its initial vertex `0` sends any edge between two successor vertices of
`⦋0⦌ ⋆ ⦋n⦌` to the constant edge at vertex `1`. -/
theorem mkOfSucc_succ_comp_vertexJoin_map {n : ℕ} (j : Fin n) :
    mkOfSucc j.succ ≫
        vertexJoin.map (const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0) =
      const ⦋1⦌ ⦋n⦌ 0 ≫ δ 0 := by
  let g : ⦋n⦌ ⟶ ⦋n⦌ := const ⦋n⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋n⦌ 0
  have hg (i : Fin (n + 1)) : g.toOrderHom i = 0 := by simp [g]
  have hrhs (k : Fin 2) : (const ⦋1⦌ ⦋n⦌ 0 ≫ δ 0).toOrderHom k = (0 : Fin (n + 1)).succ := by
    simp [δ]
  refine Hom.ext_one_left _ _ ?_ ?_
  · exact (congrArg (· 0) (comp_toOrderHom (mkOfSucc j.succ) (vertexJoin.map g))).trans
      ((congrArg (vertexJoin.map g).toOrderHom
        ((mkOfSucc_homToOrderHom_zero j.succ).trans (Fin.succ_castSucc j).symm)).trans
        ((vertexJoin_map_succ g j.castSucc).trans
          ((congrArg Fin.succ (hg _)).trans (hrhs 0).symm)))
  · exact (congrArg (· 1) (comp_toOrderHom (mkOfSucc j.succ) (vertexJoin.map g))).trans
      ((congrArg (vertexJoin.map g).toOrderHom
        (mkOfSucc_homToOrderHom_one j.succ)).trans
        ((vertexJoin_map_succ g j.succ).trans
          ((congrArg Fin.succ (hg _)).trans (hrhs 1).symm)))

/-- Reversing a morphism obtained by joining an initial vertex agrees with joining a final vertex
to the reversed morphism. -/
theorem rev_map_vertexJoin_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (vertexJoin.map f) = joinVertex.map (rev.map f) :=
  rev_map_rev_map _

/-- Reversing a morphism obtained by joining a final vertex agrees with joining an initial vertex
to the reversed morphism. -/
theorem rev_map_joinVertex_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinVertex.map f) = vertexJoin.map (rev.map f) :=
  congrArg (fun g ↦ rev.map (joinVertex.map g)) (rev_map_rev_map f).symm

/-- Conjugating `joinVertex.map` by `SimplexCategory.rev` yields `vertexJoin.map`. -/
@[simp]
theorem rev_map_joinVertex_map_rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (joinVertex.map (rev.map f)) = vertexJoin.map f :=
  rfl

/-- Conjugating `vertexJoin.map` by `SimplexCategory.rev` yields `joinVertex.map`. -/
@[simp]
theorem rev_map_vertexJoin_map_rev_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (vertexJoin.map (rev.map f)) = joinVertex.map f :=
  (rev_map_vertexJoin_map (rev.map f)).trans (congrArg joinVertex.map (rev_map_rev_map f))

/-- Natural isomorphism `vertexJoin ⋙ rev ≅ rev ⋙ joinVertex` witnessing that joining an
initial vertex followed by order reversal agrees with order reversal followed by joining a final
vertex, i.e., $(-)^{\mathrm{rev}} \circ C_0 \cong C_{\mathrm{last}} \circ (-)^{\mathrm{rev}}$ in
functional composition order (`C₀ = vertexJoin`, `C_last = joinVertex`). -/
def vertexJoinCompRevIso : vertexJoin ⋙ rev ≅ rev ⋙ joinVertex :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((rev_map_vertexJoin_map f).trans (Category.id_comp _).symm)

/-- The forward component of `vertexJoinCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem vertexJoinCompRevIso_hom_app (m : SimplexCategory) :
    vertexJoinCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `vertexJoinCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem vertexJoinCompRevIso_inv_app (m : SimplexCategory) :
    vertexJoinCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ vertexJoin ≅ joinVertex ⋙ rev` witnessing that order
reversal followed by joining an initial vertex agrees with joining a final vertex followed by
order reversal, i.e.,
$C_0 \circ (-)^{\mathrm{rev}} \cong (-)^{\mathrm{rev}} \circ C_{\mathrm{last}}$ in functional
composition order (`C₀ = vertexJoin`, `C_last = joinVertex`). -/
def revCompVertexJoinIso : rev ⋙ vertexJoin ≅ joinVertex ⋙ rev :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((rev_map_joinVertex_map f).symm.trans (Category.id_comp _).symm)

/-- The forward component of `revCompVertexJoinIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompVertexJoinIso_hom_app (m : SimplexCategory) :
    revCompVertexJoinIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompVertexJoinIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompVertexJoinIso_inv_app (m : SimplexCategory) :
    revCompVertexJoinIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ vertexJoin ⋙ rev ≅ joinVertex` expressing `joinVertex` as
the `rev`-conjugate of `vertexJoin`. -/
def revCompVertexJoinCompRevIso : rev ⋙ vertexJoin ⋙ rev ≅ joinVertex :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans
      ((rev_map_vertexJoin_map_rev_map f).trans (Category.id_comp _).symm)

/-- The forward component of `revCompVertexJoinCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompVertexJoinCompRevIso_hom_app (m : SimplexCategory) :
    revCompVertexJoinCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompVertexJoinCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompVertexJoinCompRevIso_inv_app (m : SimplexCategory) :
    revCompVertexJoinCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Natural isomorphism `rev ⋙ joinVertex ⋙ rev ≅ vertexJoin` expressing `vertexJoin` as
the `rev`-conjugate of `joinVertex`. -/
def revCompJoinVertexCompRevIso : rev ⋙ joinVertex ⋙ rev ≅ vertexJoin :=
  Iso.refl _

/-- The forward component of `revCompJoinVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinVertexCompRevIso_hom_app (m : SimplexCategory) :
    revCompJoinVertexCompRevIso.hom.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- The inverse component of `revCompJoinVertexCompRevIso` at `m` is `𝟙 ⦋m.len + 1⦌`. -/
@[simp]
theorem revCompJoinVertexCompRevIso_inv_app (m : SimplexCategory) :
    revCompJoinVertexCompRevIso.inv.app m = 𝟙 ⦋m.len + 1⦌ :=
  (rfl)

/-- Reversal carries the initial vertex of `⦋0⦌ ⋆ m` to the final vertex of `m ⋆ ⦋0⦌`. -/
@[simp]
theorem rev_map_vertexJoinInl (m : SimplexCategory) :
    rev.map (vertexJoinInl m) = joinVertexInr m := by
  rcases m with ⟨n⟩
  rw [vertexJoinInl_mk, joinVertexInr_mk]
  exact Hom.ext_zero_left _ _ (Fin.rev_zero (n + 1))

/-- Reversal carries the opposite-face inclusion `m ⟶ ⦋0⦌ ⋆ m` to `m ⟶ m ⋆ ⦋0⦌`. -/
@[simp]
theorem rev_map_vertexJoinInr (m : SimplexCategory) :
    rev.map (vertexJoinInr m) = joinVertexInl m := by
  rcases m with ⟨n⟩
  exact (congrArg rev.map (vertexJoinInr_mk n)).trans
    ((rev_map_δ 0).trans ((congrArg δ (Fin.rev_zero (n + 1))).trans (joinVertexInl_mk n).symm))

/-- Reversal carries the opposite-face inclusion `m ⟶ m ⋆ ⦋0⦌` to `m ⟶ ⦋0⦌ ⋆ m`. -/
@[simp]
theorem rev_map_joinVertexInl (m : SimplexCategory) :
    rev.map (joinVertexInl m) = vertexJoinInr m :=
  (congrArg rev.map (rev_map_vertexJoinInr m)).symm.trans
    (rev_map_rev_map (vertexJoinInr m))

/-- Reversal carries the final vertex of `m ⋆ ⦋0⦌` to the initial vertex of `⦋0⦌ ⋆ m`. -/
@[simp]
theorem rev_map_joinVertexInr (m : SimplexCategory) :
    rev.map (joinVertexInr m) = vertexJoinInl m :=
  (congrArg rev.map (rev_map_vertexJoinInl m)).symm.trans
    (rev_map_rev_map (vertexJoinInl m))

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

variable {C : Type*} [Category* C] (X : SimplicialObject C)

/-- The natural augmentation `vertexJoin.op ⋙ X ⟶ X` of the initial décalage of `X`, given
in each degree by the zeroth face map forgetting the initial vertex. -/
def decalageAugmentation : vertexJoin.op ⋙ X ⟶ X where
  app m := X.map (vertexJoinInr m.unop).op
  naturality _ _ f :=
    (X.map_comp _ _).symm.trans
      ((congrArg (fun g ↦ X.map g.op)
          (vertexJoinInr_comp_vertexJoin_map f.unop)).trans
        (X.map_comp _ _))

/-- Componentwise definition of `CategoryTheory.SimplicialObject.decalageAugmentation`. -/
theorem decalageAugmentation_def (m : SimplexCategoryᵒᵖ) :
    (decalageAugmentation X).app m = X.map (vertexJoinInr m.unop).op :=
  (rfl)

/-- On `op ⦋n⦌`, the décalage augmentation is the zeroth face map `X.δ 0`. -/
@[simp]
theorem decalageAugmentation_app_op_mk (n : ℕ) :
    (decalageAugmentation X).app (op ⦋n⦌) = X.δ 0 :=
  (rfl)

/-- The natural augmentation `joinVertex.op ⋙ X ⟶ X` of the final décalage of `X`, given in each
degree by the last face map forgetting the final vertex. -/
def finalDecalageAugmentation : joinVertex.op ⋙ X ⟶ X where
  app m := X.map (joinVertexInl m.unop).op
  naturality _ _ f :=
    (X.map_comp _ _).symm.trans
      ((congrArg (fun g ↦ X.map g.op)
          (joinVertexInl_comp_joinVertex_map f.unop)).trans
        (X.map_comp _ _))

/-- Componentwise definition of `CategoryTheory.SimplicialObject.finalDecalageAugmentation`. -/
theorem finalDecalageAugmentation_def (m : SimplexCategoryᵒᵖ) :
    (finalDecalageAugmentation X).app m = X.map (joinVertexInl m.unop).op :=
  (rfl)

/-- On `op ⦋n⦌`, the final décalage augmentation is the last face map `X.δ (Fin.last (n + 1))`. -/
@[simp]
theorem finalDecalageAugmentation_app_op_mk (n : ℕ) :
    (finalDecalageAugmentation X).app (op ⦋n⦌) = X.δ (Fin.last (n + 1)) :=
  congrArg (fun f ↦ X.map (Quiver.Hom.op f)) (joinVertexInl_mk n)

end CategoryTheory.SimplicialObject
