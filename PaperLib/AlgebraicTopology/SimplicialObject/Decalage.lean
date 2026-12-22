module

public import PaperLib.AlgebraicTopology.SimplexCategory.JoinInitialVertex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Initial and final décalage of simplicial objects

This file constructs the vertex-join monads `SimplexCategory.vertexJoinMonad`
(`⦋n⦌ ↦ ⦋0⦌ ⋆ ⦋n⦌`) and `SimplexCategory.joinVertexMonad` (`⦋n⦌ ↦ ⦋n⦌ ⋆ ⦋0⦌`) on
`SimplexCategory`, dualizes them by left whiskering to the initial and final décalage comonads
`CategoryTheory.SimplicialObject.decalageComonad` and
`CategoryTheory.SimplicialObject.finalDecalageComonad` on `SimplicialObject C` for any category
`C`, proves their conjugation under orientation reversal (`_root_.SimplicialObject.opFunctor`),
and establishes Illusie's canonical extra degeneracy `decalageExtraDegeneracy` on the augmented
initial décalage `augmentedDecalage` together with its chain-homotopy and homological
consequences.

## Main declarations

* `SimplexCategory.vertexJoinUnit`, `SimplexCategory.vertexJoinMul`,
  `SimplexCategory.vertexJoinMonad`: the monad structure on `vertexJoin` with unit
  `δ 0` and multiplication `σ 0`.
* `SimplexCategory.joinVertexUnit`, `SimplexCategory.joinVertexMul`,
  `SimplexCategory.joinVertexMonad`: the dual monad structure on `joinVertex` with unit
  `δ (Fin.last _)` and multiplication `σ (Fin.last _)`.
* `CategoryTheory.SimplicialObject.decalage`, `CategoryTheory.SimplicialObject.decalageForget`,
  `CategoryTheory.SimplicialObject.decalageComul`,
  `CategoryTheory.SimplicialObject.decalageComonad`: the initial décalage endofunctor and comonad
  on `SimplicialObject C`.
* `CategoryTheory.SimplicialObject.finalDecalage`,
  `CategoryTheory.SimplicialObject.finalDecalageForget`,
  `CategoryTheory.SimplicialObject.finalDecalageComul`,
  `CategoryTheory.SimplicialObject.finalDecalageComonad`: the final décalage endofunctor and
  comonad on `SimplicialObject C`.
* `CategoryTheory.SimplicialObject.opFunctorCompDecalageIso`,
  `CategoryTheory.SimplicialObject.opFunctorCompFinalDecalageIso`: natural isomorphisms
  conjugating initial and final décalage by `_root_.SimplicialObject.opFunctor`.
* `CategoryTheory.SimplicialObject.decalageToConstZero`,
  `CategoryTheory.SimplicialObject.augmentedDecalage`: Illusie's augmentation
  `(decalage C).obj X ⟶ (const C).obj (X _⦋0⦌)` and the functor `augmentedDecalage C`.
* `CategoryTheory.SimplicialObject.decalageExtraDegeneracy`: the canonical extra degeneracy
  (`s' = X.σ 0`, `s n = X.σ 0`) on `(augmentedDecalage C).obj X` in every category `C`.
* `CategoryTheory.SimplicialObject.decalageChainHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.isZero_homology_decalage_succ`,
  `CategoryTheory.SimplicialObject.homologyZeroDecalageIso`: chain-homotopy equivalence of the
  alternating face map complex of `(decalage C).obj X` with `(ChainComplex.single₀ C).obj (X _⦋0⦌)`
  and vanishing of positive-degree homology.
* `CategoryTheory.SimplicialObject.isEmpty_decalage_stdSimplex_one_iso_const`,
  `CategoryTheory.SimplicialObject.decalageStdSimplexOneHomotopy`: non-isomorphism of
  `(decalage (Type 0)).obj Δ[1]` with `(const (Type 0)).obj (Δ[1] _⦋0⦌)` alongside its explicit
  simplicial deformation-retraction homotopy.
-/

public section

universe v u

open CategoryTheory Opposite Simplicial

namespace SimplexCategory

/-- The unit natural transformation `𝟭 SimplexCategory ⟶ vertexJoin` of the initial-vertex
join monad, given at `m` by the zeroth coface inclusion `vertexJoinInr m : m ⟶ ⦋0⦌ ⋆ m`. -/
@[expose]
def vertexJoinUnit : 𝟭 SimplexCategory ⟶ vertexJoin where
  app := vertexJoinInr
  naturality _ _ f := (vertexJoinInr_comp_vertexJoin_map f).symm

/-- Componentwise definition of `SimplexCategory.vertexJoinUnit`. -/
theorem vertexJoinUnit_def (m : SimplexCategory) :
    vertexJoinUnit.app m = vertexJoinInr m :=
  (rfl)

/-- On `⦋n⦌`, the unit of `vertexJoinMonad` is the zeroth coface `δ 0`. -/
@[simp, grind =]
theorem vertexJoinUnit_app_mk (n : ℕ) :
    vertexJoinUnit.app ⦋n⦌ = δ 0 :=
  vertexJoinInr_mk n

/-- The multiplication natural transformation
`vertexJoin ⋙ vertexJoin ⟶ vertexJoin` of the initial-vertex join monad,
collapsing the two adjoined initial vertices via the zeroth codegeneracy `σ 0`. -/
@[expose]
def vertexJoinMul : vertexJoin ⋙ vertexJoin ⟶ vertexJoin where
  app _ := σ 0
  naturality {m n} f := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    let g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := vertexJoin.map f
    change vertexJoin.map g ≫ σ (0 : Fin (n + 2)) = σ (0 : Fin (m + 2)) ≫ g
    refine hom_ext_zero_succ (m := ⦋m + 1⦌) ?_ (fun i ↦ ?_)
    · change (σ (0 : Fin (n + 2))).toOrderHom ((vertexJoin.map g).toOrderHom 0) =
        g.toOrderHom ((σ (0 : Fin (m + 2))).toOrderHom 0)
      rw [vertexJoin_map_zero g]
      have hg0 : g.toOrderHom 0 = 0 := vertexJoin_map_zero f
      have hσm : (σ (0 : Fin (m + 2))).toOrderHom 0 = 0 :=
        (σ_apply (0 : Fin (m + 2)) 0).trans (Fin.predAbove_of_le_castSucc 0 0 (Fin.zero_le _))
      rw [hσm, hg0]
      exact (σ_apply (0 : Fin (n + 2)) (0 : Fin (n + 3))).trans
        (Fin.predAbove_of_le_castSucc 0 0 (Fin.zero_le _))
    · cases i using Fin.cases with
      | zero =>
        change (σ (0 : Fin (n + 2))).toOrderHom
            ((vertexJoin.map g).toOrderHom (0 : Fin (m + 2)).succ) =
          g.toOrderHom ((σ (0 : Fin (m + 2))).toOrderHom (0 : Fin (m + 2)).succ)
        rw [vertexJoin_map_succ g 0]
        have hg0 : g.toOrderHom 0 = 0 := vertexJoin_map_zero f
        have hσm : (σ (0 : Fin (m + 2))).toOrderHom (0 : Fin (m + 2)).succ = 0 :=
          (σ_apply (0 : Fin (m + 2)) (0 : Fin (m + 2)).succ).trans Fin.predAbove_zero_succ
        rw [hg0, hσm, hg0]
        exact (σ_apply (0 : Fin (n + 2)) (0 : Fin (n + 2)).succ).trans Fin.predAbove_zero_succ
      | succ j =>
        change (σ (0 : Fin (n + 2))).toOrderHom ((vertexJoin.map g).toOrderHom j.succ.succ) =
          g.toOrderHom ((σ (0 : Fin (m + 2))).toOrderHom j.succ.succ)
        rw [vertexJoin_map_succ g j.succ]
        have hσm : (σ (0 : Fin (m + 2))).toOrderHom j.succ.succ = j.succ :=
          Fin.predAbove_of_castSucc_lt 0 j.succ.succ (Fin.succ_pos _)
        rw [hσm]
        exact Fin.predAbove_of_castSucc_lt 0 ((g.toOrderHom j.succ).succ) (Fin.succ_pos _)

/-- Componentwise definition of `SimplexCategory.vertexJoinMul`. -/
theorem vertexJoinMul_def (m : SimplexCategory) :
    vertexJoinMul.app m = σ 0 :=
  (rfl)

/-- On `⦋n⦌`, the multiplication of `vertexJoinMonad` is the zeroth codegeneracy `σ 0`. -/
@[simp, grind =]
theorem vertexJoinMul_app_mk (n : ℕ) :
    vertexJoinMul.app ⦋n⦌ = σ 0 :=
  (rfl)

/-- Left unit law for `SimplexCategory.vertexJoin`. -/
@[reassoc (attr := simp)]
theorem vertexJoinUnit_app_vertexJoin_comp_mul (m : SimplexCategory) :
    vertexJoinUnit.app (vertexJoin.obj m) ≫ vertexJoinMul.app m =
      𝟙 (vertexJoin.obj m) := by
  rcases m with ⟨n⟩
  change vertexJoinUnit.app ⦋n + 1⦌ ≫ σ (0 : Fin (n + 2)) = 𝟙 ⦋n + 1⦌
  rw [vertexJoinUnit_app_mk]
  exact δ_comp_σ_self (i := (0 : Fin (n + 2)))

/-- Right unit law for `SimplexCategory.vertexJoin`. -/
@[reassoc (attr := simp)]
theorem vertexJoin_map_unit_comp_mul (m : SimplexCategory) :
    vertexJoin.map (vertexJoinUnit.app m) ≫ vertexJoinMul.app m =
      𝟙 (vertexJoin.obj m) := by
  rcases m with ⟨n⟩
  have hu : vertexJoin.map (vertexJoinUnit.app ⦋n⦌) = δ (1 : Fin (n + 3)) :=
    (congrArg vertexJoin.map (vertexJoinUnit_app_mk n)).trans
      (vertexJoin_map_δ 0)
  exact (congrArg (· ≫ vertexJoinMul.app ⦋n⦌) hu).trans
    (δ_comp_σ_succ (i := (0 : Fin (n + 2))))

/-- Associativity law for `SimplexCategory.vertexJoinMul`. -/
@[reassoc]
theorem vertexJoin_map_mul_comp_mul (m : SimplexCategory) :
    vertexJoin.map (vertexJoinMul.app m) ≫ vertexJoinMul.app m =
      vertexJoinMul.app (vertexJoin.obj m) ≫ vertexJoinMul.app m := by
  rcases m with ⟨n⟩
  change vertexJoin.map (σ (0 : Fin (n + 2))) ≫ σ (0 : Fin (n + 2)) =
    σ (0 : Fin (n + 3)) ≫ σ (0 : Fin (n + 2))
  rw [vertexJoin_map_σ]
  exact (σ_comp_σ (le_refl (0 : Fin (n + 2)))).symm

/-- The monad on `SimplexCategory` whose underlying endofunctor is `vertexJoin`, with unit
`δ 0` and multiplication `σ 0`. -/
@[expose, simps! coe η μ]
def vertexJoinMonad : Monad SimplexCategory where
  toFunctor := vertexJoin
  η := vertexJoinUnit
  μ := vertexJoinMul
  assoc := vertexJoin_map_mul_comp_mul
  left_unit := vertexJoinUnit_app_vertexJoin_comp_mul
  right_unit := vertexJoin_map_unit_comp_mul

/-- The unit natural transformation `𝟭 SimplexCategory ⟶ joinVertex` of the final-vertex join
monad, given at `m` by the last coface inclusion `joinVertexInl m : m ⟶ m ⋆ ⦋0⦌`. -/
@[expose]
def joinVertexUnit : 𝟭 SimplexCategory ⟶ joinVertex where
  app := joinVertexInl
  naturality _ _ f := (joinVertexInl_comp_joinVertex_map f).symm

/-- Componentwise definition of `SimplexCategory.joinVertexUnit`. -/
theorem joinVertexUnit_def (m : SimplexCategory) :
    joinVertexUnit.app m = joinVertexInl m :=
  (rfl)

/-- On `⦋n⦌`, the unit of `joinVertexMonad` is the last coface `δ (Fin.last (n + 1))`. -/
@[simp, grind =]
theorem joinVertexUnit_app_mk (n : ℕ) :
    joinVertexUnit.app ⦋n⦌ = δ (Fin.last (n + 1)) :=
  joinVertexInl_mk n

/-- The multiplication natural transformation `joinVertex ⋙ joinVertex ⟶ joinVertex` of the
final-vertex join monad, collapsing the two adjoined final vertices via the last codegeneracy
`σ (Fin.last (m.len + 1))`. -/
@[expose]
def joinVertexMul : joinVertex ⋙ joinVertex ⟶ joinVertex where
  app m := σ (Fin.last (m.len + 1))
  naturality {m n} f := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    let g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := joinVertex.map f
    change joinVertex.map g ≫ σ (Fin.last (n + 1)) = σ (Fin.last (m + 1)) ≫ g
    refine hom_ext_castSucc_last (m := ⦋m + 1⦌) (fun i ↦ ?_) ?_
    · cases i using Fin.lastCases with
      | last =>
        change (σ (Fin.last (n + 1))).toOrderHom
            ((joinVertex.map g).toOrderHom (Fin.last (m + 1)).castSucc) =
          g.toOrderHom ((σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 1)).castSucc)
        rw [joinVertex_map_castSucc g (Fin.last (m + 1))]
        have hσm : (σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 1)).castSucc =
            Fin.last (m + 1) :=
          Fin.predAbove_of_le_castSucc _ _ le_rfl
        change (σ (Fin.last (n + 1))).toOrderHom
            ((joinVertex.map f).toOrderHom (Fin.last (m + 1))).castSucc =
          (joinVertex.map f).toOrderHom
            ((σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 1)).castSucc)
        rw [hσm, joinVertex_map_last f]
        exact Fin.predAbove_of_le_castSucc _ _ le_rfl
      | cast j =>
        change (σ (Fin.last (n + 1))).toOrderHom
            ((joinVertex.map g).toOrderHom j.castSucc.castSucc) =
          g.toOrderHom ((σ (Fin.last (m + 1))).toOrderHom j.castSucc.castSucc)
        rw [joinVertex_map_castSucc g j.castSucc]
        have hσm : (σ (Fin.last (m + 1))).toOrderHom j.castSucc.castSucc = j.castSucc :=
          Fin.predAbove_of_le_castSucc _ _
            (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.castSucc))
        change (σ (Fin.last (n + 1))).toOrderHom
            ((joinVertex.map f).toOrderHom j.castSucc).castSucc =
          (joinVertex.map f).toOrderHom ((σ (Fin.last (m + 1))).toOrderHom j.castSucc.castSucc)
        rw [hσm, joinVertex_map_castSucc f j]
        exact Fin.predAbove_of_le_castSucc _ _
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
    · change (σ (Fin.last (n + 1))).toOrderHom ((joinVertex.map g).toOrderHom (Fin.last (m + 2))) =
        g.toOrderHom ((σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 2)))
      rw [joinVertex_map_last g]
      have hσm : (σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 2)) = Fin.last (m + 1) :=
        Fin.predAbove_right_last
      have hσn : (σ (Fin.last (n + 1))).toOrderHom (Fin.last (n + 2)) = Fin.last (n + 1) :=
        Fin.predAbove_right_last
      change (σ (Fin.last (n + 1))).toOrderHom (Fin.last (n + 2)) =
        (joinVertex.map f).toOrderHom ((σ (Fin.last (m + 1))).toOrderHom (Fin.last (m + 2)))
      rw [hσn, hσm, joinVertex_map_last f]

/-- Componentwise definition of `SimplexCategory.joinVertexMul`. -/
theorem joinVertexMul_def (m : SimplexCategory) :
    joinVertexMul.app m = σ (Fin.last (m.len + 1)) :=
  (rfl)

/-- On `⦋n⦌`, the multiplication of `joinVertexMonad` is the last codegeneracy
`σ (Fin.last (n + 1))`. -/
@[simp, grind =]
theorem joinVertexMul_app_mk (n : ℕ) :
    joinVertexMul.app ⦋n⦌ = σ (Fin.last (n + 1)) :=
  (rfl)

/-- Left unit law for `SimplexCategory.joinVertex`. -/
@[reassoc (attr := simp)]
theorem joinVertexUnit_app_joinVertex_comp_mul (m : SimplexCategory) :
    joinVertexUnit.app (joinVertex.obj m) ≫ joinVertexMul.app m = 𝟙 (joinVertex.obj m) := by
  rcases m with ⟨n⟩
  change joinVertexUnit.app ⦋n + 1⦌ ≫ σ (Fin.last (n + 1)) = 𝟙 ⦋n + 1⦌
  rw [joinVertexUnit_app_mk]
  exact δ_comp_σ_succ (i := Fin.last (n + 1))

/-- Right unit law for `SimplexCategory.joinVertex`. -/
@[reassoc (attr := simp)]
theorem joinVertex_map_unit_comp_mul (m : SimplexCategory) :
    joinVertex.map (joinVertexUnit.app m) ≫ joinVertexMul.app m = 𝟙 (joinVertex.obj m) := by
  rcases m with ⟨n⟩
  have hu : joinVertex.map (joinVertexUnit.app ⦋n⦌) = δ (Fin.last (n + 1)).castSucc :=
    (congrArg joinVertex.map (joinVertexUnit_app_mk n)).trans
      (joinVertex_map_δ (Fin.last (n + 1)))
  exact (congrArg (· ≫ joinVertexMul.app ⦋n⦌) hu).trans
    (δ_comp_σ_self (i := Fin.last (n + 1)))

/-- Associativity law for `SimplexCategory.joinVertexMul`. -/
@[reassoc]
theorem joinVertex_map_mul_comp_mul (m : SimplexCategory) :
    joinVertex.map (joinVertexMul.app m) ≫ joinVertexMul.app m =
      joinVertexMul.app (joinVertex.obj m) ≫ joinVertexMul.app m := by
  rcases m with ⟨n⟩
  change joinVertex.map (σ (Fin.last (n + 1))) ≫ σ (Fin.last (n + 1)) =
    σ (Fin.last (n + 2)) ≫ σ (Fin.last (n + 1))
  rw [joinVertex_map_σ]
  exact σ_comp_σ (le_refl (Fin.last (n + 1)))

/-- The monad on `SimplexCategory` whose underlying endofunctor is `joinVertex`, with unit
`δ (Fin.last _)` and multiplication `σ (Fin.last _)`. -/
@[expose, simps! coe η μ]
def joinVertexMonad : Monad SimplexCategory where
  toFunctor := joinVertex
  η := joinVertexUnit
  μ := joinVertexMul
  assoc := joinVertex_map_mul_comp_mul
  left_unit := joinVertexUnit_app_joinVertex_comp_mul
  right_unit := joinVertex_map_unit_comp_mul

/-- Order reversal carries the unit of `vertexJoinMonad` to the unit of
`joinVertexMonad`. -/
@[simp]
theorem rev_map_vertexJoinUnit_app (m : SimplexCategory) :
    rev.map (vertexJoinUnit.app m) = joinVertexUnit.app m :=
  rev_map_vertexJoinInr m

/-- Order reversal carries the unit of `joinVertexMonad` to the unit of
`vertexJoinMonad`. -/
@[simp]
theorem rev_map_joinVertexUnit_app (m : SimplexCategory) :
    rev.map (joinVertexUnit.app m) = vertexJoinUnit.app m :=
  rev_map_joinVertexInl m

/-- Order reversal carries the multiplication of `vertexJoinMonad` to the multiplication of
`joinVertexMonad`. -/
@[simp]
theorem rev_map_vertexJoinMul_app (m : SimplexCategory) :
    rev.map (vertexJoinMul.app m) = joinVertexMul.app m := by
  rcases m with ⟨n⟩
  exact (rev_map_σ (0 : Fin (n + 2))).trans (congrArg σ (Fin.rev_zero (n + 1)))

/-- Order reversal carries the multiplication of `joinVertexMonad` to the multiplication of
`vertexJoinMonad`. -/
@[simp]
theorem rev_map_joinVertexMul_app (m : SimplexCategory) :
    rev.map (joinVertexMul.app m) = vertexJoinMul.app m :=
  (congrArg rev.map (rev_map_vertexJoinMul_app m)).symm.trans
    (rev_map_rev_map (vertexJoinMul.app m))

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory

section Comonads

variable (C : Type u) [Category.{v} C]

/-- Illusie's initial décalage endofunctor `Dec₀` on `SimplicialObject C`, given by precomposing
with `SimplexCategory.vertexJoin.op` (`(Dec₀ X)_n = X_{n + 1}`, discarding `δ 0` and
`σ 0`). -/
@[expose]
def decalage : SimplicialObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj SimplexCategory.vertexJoin.op

/-- Definition of `CategoryTheory.SimplicialObject.decalage` via left whiskering by
`SimplexCategory.vertexJoin.op`. -/
theorem decalage_def :
    decalage C = (Functor.whiskeringLeft _ _ C).obj SimplexCategory.vertexJoin.op :=
  (rfl)

variable {C} in
/-- The `n`-simplices of `(decalage C).obj X` are the `(n + 1)`-simplices of `X`. -/
@[simp]
theorem decalage_obj_obj_mk (X : SimplicialObject C) (n : ℕ) :
    ((decalage C).obj X) _⦋n⦌ = X _⦋n + 1⦌ :=
  (rfl)

variable {C} in
/-- The `i`-th face map of `(decalage C).obj X` is the shifted face map `X.δ i.succ`. -/
@[simp]
theorem decalage_obj_δ (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    ((decalage C).obj X).δ i = X.δ i.succ :=
  vertexJoin_op_comp_δ X i

variable {C} in
/-- The `i`-th degeneracy map of `(decalage C).obj X` is the shifted degeneracy `X.σ i.succ`. -/
@[simp]
theorem decalage_obj_σ (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    ((decalage C).obj X).σ i = X.σ i.succ :=
  vertexJoin_op_comp_σ X i

variable {C} in
/-- In degree `n`, `(decalage C).map f` is the component of `f` at `op ⦋n + 1⦌`. -/
@[simp]
theorem decalage_map_app_op_mk {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    ((decalage C).map f).app (op ⦋n⦌) = f.app (op ⦋n + 1⦌) :=
  (rfl)

/-- The final décalage endofunctor `Dec_last` on `SimplicialObject C`, given by precomposing with
`SimplexCategory.joinVertex.op` (`(Dec_last X)_n = X_{n + 1}`, discarding the last face and
degeneracy in each degree). -/
@[expose]
def finalDecalage : SimplicialObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj SimplexCategory.joinVertex.op

/-- Definition of `CategoryTheory.SimplicialObject.finalDecalage` via left whiskering by
`SimplexCategory.joinVertex.op`. -/
theorem finalDecalage_def :
    finalDecalage C = (Functor.whiskeringLeft _ _ C).obj SimplexCategory.joinVertex.op :=
  (rfl)

variable {C} in
/-- The `n`-simplices of `(finalDecalage C).obj X` are the `(n + 1)`-simplices of `X`. -/
@[simp]
theorem finalDecalage_obj_obj_mk (X : SimplicialObject C) (n : ℕ) :
    ((finalDecalage C).obj X) _⦋n⦌ = X _⦋n + 1⦌ :=
  (rfl)

variable {C} in
/-- The `i`-th face map of `(finalDecalage C).obj X` is `X.δ i.castSucc`. -/
@[simp]
theorem finalDecalage_obj_δ (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    ((finalDecalage C).obj X).δ i = X.δ i.castSucc :=
  joinVertex_op_comp_δ X i

variable {C} in
/-- The `i`-th degeneracy map of `(finalDecalage C).obj X` is `X.σ i.castSucc`. -/
@[simp]
theorem finalDecalage_obj_σ (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    ((finalDecalage C).obj X).σ i = X.σ i.castSucc :=
  joinVertex_op_comp_σ X i

variable {C} in
/-- In degree `n`, `(finalDecalage C).map f` is the component of `f` at `op ⦋n + 1⦌`. -/
@[simp]
theorem finalDecalage_map_app_op_mk {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    ((finalDecalage C).map f).app (op ⦋n⦌) = f.app (op ⦋n + 1⦌) :=
  (rfl)

/-- The forgetful counit natural transformation `decalage C ⟶ 𝟭 (SimplicialObject C)`, whose
component at `X` is `decalageAugmentation X` (degreewise `X.δ 0`). -/
@[expose]
def decalageForget : decalage C ⟶ 𝟭 (SimplicialObject C) where
  app := decalageAugmentation
  naturality X Y f := by
    ext m
    change f.app (op (vertexJoin.obj m.unop)) ≫ (decalageAugmentation Y).app m =
      (decalageAugmentation X).app m ≫ f.app m
    rw [decalageAugmentation_def, decalageAugmentation_def]
    exact (f.naturality (vertexJoinInr m.unop).op).symm

/-- Componentwise definition of `CategoryTheory.SimplicialObject.decalageForget`. -/
theorem decalageForget_def (X : SimplicialObject C) :
    (decalageForget C).app X = decalageAugmentation X :=
  (rfl)

variable {C} in
/-- In degree `n`, the initial décalage counit `(decalageForget C).app X` is `X.δ 0`. -/
@[simp, grind =]
theorem decalageForget_app_app_op_mk (X : SimplicialObject C) (n : ℕ) :
    ((decalageForget C).app X).app (op ⦋n⦌) = X.δ 0 :=
  decalageAugmentation_app_op_mk X n

/-- The comultiplication natural transformation `decalage C ⟶ decalage C ⋙ decalage C` induced by
`SimplexCategory.vertexJoinMul`, given in degree `n` by `X.σ 0`. -/
@[expose]
def decalageComul : decalage C ⟶ decalage C ⋙ decalage C where
  app X :=
    { app m := X.map (vertexJoinMul.app m.unop).op
      naturality _ _ f :=
        (X.map_comp _ _).symm.trans
          ((congrArg (fun g ↦ X.map g.op) (vertexJoinMul.naturality f.unop).symm).trans
            (X.map_comp _ _)) }
  naturality _ _ f := by
    ext m
    exact (f.naturality (vertexJoinMul.app m.unop).op).symm

/-- Componentwise definition of `CategoryTheory.SimplicialObject.decalageComul`. -/
theorem decalageComul_def (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ((decalageComul C).app X).app m = X.map (vertexJoinMul.app m.unop).op :=
  (rfl)

variable {C} in
/-- In degree `n`, the initial décalage comultiplication `(decalageComul C).app X` is `X.σ 0`. -/
@[simp, grind =]
theorem decalageComul_app_app_op_mk (X : SimplicialObject C) (n : ℕ) :
    ((decalageComul C).app X).app (op ⦋n⦌) = X.σ 0 :=
  (rfl)

/-- The initial décalage comonad on `SimplicialObject C`, with underlying functor `decalage C`,
counit `decalageForget C` (`X.δ 0`), and comultiplication `decalageComul C` (`X.σ 0`). -/
@[expose, simps! coe ε δ]
def decalageComonad : Comonad (SimplicialObject C) where
  toFunctor := decalage C
  ε := decalageForget C
  δ := decalageComul C
  coassoc X := by
    ext ⟨⟨n⟩⟩
    change ((decalageComul C).app X).app (op ⦋n⦌) ≫
        ((decalageComul C).app X).app (op ⦋n + 1⦌) =
      ((decalageComul C).app X).app (op ⦋n⦌) ≫
        ((decalageComul C).app ((decalage C).obj X)).app (op ⦋n⦌)
    rw [decalageComul_app_app_op_mk, decalageComul_app_app_op_mk,
      decalageComul_app_app_op_mk, decalage_obj_σ]
    exact X.σ_comp_σ (le_refl (0 : Fin (n + 2)))
  left_counit X := by
    ext ⟨⟨n⟩⟩
    change ((decalageComul C).app X).app (op ⦋n⦌) ≫
      ((decalageForget C).app ((decalage C).obj X)).app (op ⦋n⦌) = 𝟙 (X _⦋n + 1⦌)
    rw [decalageComul_app_app_op_mk, decalageForget_app_app_op_mk, decalage_obj_δ]
    exact X.δ_comp_σ_succ (i := (0 : Fin (n + 2)))
  right_counit X := by
    ext ⟨⟨n⟩⟩
    change ((decalageComul C).app X).app (op ⦋n⦌) ≫
      ((decalageForget C).app X).app (op ⦋n + 1⦌) = 𝟙 (X _⦋n + 1⦌)
    rw [decalageComul_app_app_op_mk, decalageForget_app_app_op_mk]
    exact X.δ_comp_σ_self (i := (0 : Fin (n + 2)))

/-- The forgetful counit natural transformation `finalDecalage C ⟶ 𝟭 (SimplicialObject C)`, whose
component at `X` is `finalDecalageAugmentation X` (degreewise `X.δ (Fin.last (n + 1))`). -/
@[expose]
def finalDecalageForget : finalDecalage C ⟶ 𝟭 (SimplicialObject C) where
  app := finalDecalageAugmentation
  naturality X Y f := by
    ext m
    change f.app (op (joinVertex.obj m.unop)) ≫ (finalDecalageAugmentation Y).app m =
      (finalDecalageAugmentation X).app m ≫ f.app m
    rw [finalDecalageAugmentation_def, finalDecalageAugmentation_def]
    exact (f.naturality (joinVertexInl m.unop).op).symm

/-- Componentwise definition of `CategoryTheory.SimplicialObject.finalDecalageForget`. -/
theorem finalDecalageForget_def (X : SimplicialObject C) :
    (finalDecalageForget C).app X = finalDecalageAugmentation X :=
  (rfl)

variable {C} in
/-- In degree `n`, the final décalage counit `(finalDecalageForget C).app X` is
`X.δ (Fin.last (n + 1))`. -/
@[simp, grind =]
theorem finalDecalageForget_app_app_op_mk (X : SimplicialObject C) (n : ℕ) :
    ((finalDecalageForget C).app X).app (op ⦋n⦌) = X.δ (Fin.last (n + 1)) :=
  finalDecalageAugmentation_app_op_mk X n

/-- The comultiplication natural transformation
`finalDecalage C ⟶ finalDecalage C ⋙ finalDecalage C` induced by `SimplexCategory.joinVertexMul`,
given in degree `n` by `X.σ (Fin.last (n + 1))`. -/
@[expose]
def finalDecalageComul : finalDecalage C ⟶ finalDecalage C ⋙ finalDecalage C where
  app X :=
    { app m := X.map (joinVertexMul.app m.unop).op
      naturality _ _ f :=
        (X.map_comp _ _).symm.trans
          ((congrArg (fun g ↦ X.map g.op) (joinVertexMul.naturality f.unop).symm).trans
            (X.map_comp _ _)) }
  naturality _ _ f := by
    ext m
    exact (f.naturality (joinVertexMul.app m.unop).op).symm

/-- Componentwise definition of `CategoryTheory.SimplicialObject.finalDecalageComul`. -/
theorem finalDecalageComul_def (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ((finalDecalageComul C).app X).app m = X.map (joinVertexMul.app m.unop).op :=
  (rfl)

variable {C} in
/-- In degree `n`, the final décalage comultiplication `(finalDecalageComul C).app X` is
`X.σ (Fin.last (n + 1))`. -/
@[simp, grind =]
theorem finalDecalageComul_app_app_op_mk (X : SimplicialObject C) (n : ℕ) :
    ((finalDecalageComul C).app X).app (op ⦋n⦌) = X.σ (Fin.last (n + 1)) :=
  (rfl)

/-- The final décalage comonad on `SimplicialObject C`, with underlying functor `finalDecalage C`,
counit `finalDecalageForget C` (`X.δ (Fin.last _)`), and comultiplication `finalDecalageComul C`
(`X.σ (Fin.last _)`). -/
@[expose, simps! coe ε δ]
def finalDecalageComonad : Comonad (SimplicialObject C) where
  toFunctor := finalDecalage C
  ε := finalDecalageForget C
  δ := finalDecalageComul C
  coassoc X := by
    ext ⟨⟨n⟩⟩
    change ((finalDecalageComul C).app X).app (op ⦋n⦌) ≫
        ((finalDecalageComul C).app X).app (op ⦋n + 1⦌) =
      ((finalDecalageComul C).app X).app (op ⦋n⦌) ≫
        ((finalDecalageComul C).app ((finalDecalage C).obj X)).app (op ⦋n⦌)
    rw [finalDecalageComul_app_app_op_mk, finalDecalageComul_app_app_op_mk,
      finalDecalageComul_app_app_op_mk, finalDecalage_obj_σ]
    exact (X.σ_comp_σ (le_refl (Fin.last (n + 1)))).symm
  left_counit X := by
    ext ⟨⟨n⟩⟩
    change ((finalDecalageComul C).app X).app (op ⦋n⦌) ≫
      ((finalDecalageForget C).app ((finalDecalage C).obj X)).app (op ⦋n⦌) = 𝟙 (X _⦋n + 1⦌)
    rw [finalDecalageComul_app_app_op_mk, finalDecalageForget_app_app_op_mk, finalDecalage_obj_δ]
    exact X.δ_comp_σ_self (i := Fin.last (n + 1))
  right_counit X := by
    ext ⟨⟨n⟩⟩
    change ((finalDecalageComul C).app X).app (op ⦋n⦌) ≫
      ((finalDecalageForget C).app X).app (op ⦋n + 1⦌) = 𝟙 (X _⦋n + 1⦌)
    rw [finalDecalageComul_app_app_op_mk, finalDecalageForget_app_app_op_mk]
    exact X.δ_comp_σ_succ (i := Fin.last (n + 1))

/-- Natural isomorphism `_root_.SimplicialObject.opFunctor ⋙ decalage C ≅
finalDecalage C ⋙ _root_.SimplicialObject.opFunctor` expressing that initial décalage of the
opposite simplicial object agrees with the opposite of the final décalage. -/
@[expose]
def opFunctorCompDecalageIso :
    _root_.SimplicialObject.opFunctor ⋙ decalage C ≅
      finalDecalage C ⋙ _root_.SimplicialObject.opFunctor :=
  NatIso.ofComponents
    (fun X ↦
      NatIso.ofComponents
        (fun m ↦
          _root_.SimplicialObject.opObjIso (X := X) (n := op (vertexJoin.obj m.unop)) ≪≫
            (_root_.SimplicialObject.opObjIso (X := (finalDecalage C).obj X) (n := m)).symm)
        (fun {m n} f ↦ by
          rcases m with ⟨⟨m⟩⟩
          rcases n with ⟨⟨n⟩⟩
          let u : ⦋n⦌ ⟶ ⦋m⦌ := f.unop
          have hmap : X.map (rev.map (vertexJoin.map u)).op =
              X.map (joinVertex.map (rev.map u)).op :=
            congrArg (fun g ↦ X.map (Quiver.Hom.op g)) (rev_map_vertexJoin_map u)
          change (_root_.SimplicialObject.opFunctor.obj X).map (vertexJoin.map u).op ≫ _ =
            _ ≫ (_root_.SimplicialObject.opFunctor.obj ((finalDecalage C).obj X)).map f
          rw [_root_.SimplicialObject.opFunctor_obj_map,
            _root_.SimplicialObject.opFunctor_obj_map]
          change (𝟙 (X _⦋m + 1⦌) ≫ X.map (rev.map (vertexJoin.map u)).op ≫
              𝟙 (X _⦋n + 1⦌)) ≫ (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) =
            (𝟙 (X _⦋m + 1⦌) ≫ 𝟙 (X _⦋m + 1⦌)) ≫
              (𝟙 (X _⦋m + 1⦌) ≫ X.map (joinVertex.map (rev.map u)).op ≫ 𝟙 (X _⦋n + 1⦌))
          simp only [Category.id_comp, Category.comp_id]
          exact congrArg (· ≫ 𝟙 (X _⦋n + 1⦌)) hmap))
    (fun {X Y} f ↦ by
      ext ⟨⟨n⟩⟩
      change (_root_.SimplicialObject.opFunctor.map f).app (op ⦋n + 1⦌) ≫ _ =
        _ ≫ (_root_.SimplicialObject.opFunctor.map ((finalDecalage C).map f)).app (op ⦋n⦌)
      rw [_root_.SimplicialObject.opFunctor_map_app, _root_.SimplicialObject.opFunctor_map_app]
      change (𝟙 (X _⦋n + 1⦌) ≫ f.app (op ⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌)) ≫
          (𝟙 (Y _⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌)) =
        (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) ≫
          (𝟙 (X _⦋n + 1⦌) ≫ f.app (op ⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌))
      simp)

variable {C} in
/-- Component of the forward natural isomorphism `opFunctorCompDecalageIso C` at `X` and `m`. -/
@[simp]
theorem opFunctorCompDecalageIso_hom_app_app (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ((opFunctorCompDecalageIso C).hom.app X).app m =
      (_root_.SimplicialObject.opObjIso (X := X) (n := op (vertexJoin.obj m.unop))).hom ≫
        (_root_.SimplicialObject.opObjIso (X := (finalDecalage C).obj X) (n := m)).inv :=
  (rfl)

variable {C} in
/-- Component of the inverse natural isomorphism `opFunctorCompDecalageIso C` at `X` and `m`. -/
@[simp]
theorem opFunctorCompDecalageIso_inv_app_app (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    ((opFunctorCompDecalageIso C).inv.app X).app m =
      (_root_.SimplicialObject.opObjIso (X := (finalDecalage C).obj X) (n := m)).hom ≫
        (_root_.SimplicialObject.opObjIso
          (X := X) (n := op (vertexJoin.obj m.unop))).inv :=
  (rfl)

/-- Natural isomorphism `_root_.SimplicialObject.opFunctor ⋙ finalDecalage C ≅
decalage C ⋙ _root_.SimplicialObject.opFunctor` expressing that final décalage of the opposite
simplicial object agrees with the opposite of the initial décalage. -/
@[expose]
def opFunctorCompFinalDecalageIso :
    _root_.SimplicialObject.opFunctor ⋙ finalDecalage C ≅
      decalage C ⋙ _root_.SimplicialObject.opFunctor :=
  NatIso.ofComponents
    (fun X ↦
      NatIso.ofComponents
        (fun m ↦
          _root_.SimplicialObject.opObjIso (X := X) (n := op (joinVertex.obj m.unop)) ≪≫
            (_root_.SimplicialObject.opObjIso (X := (decalage C).obj X) (n := m)).symm)
        (fun {m n} f ↦ by
          rcases m with ⟨⟨m⟩⟩
          rcases n with ⟨⟨n⟩⟩
          let u : ⦋n⦌ ⟶ ⦋m⦌ := f.unop
          have hmap : X.map (rev.map (joinVertex.map u)).op =
              X.map (vertexJoin.map (rev.map u)).op :=
            congrArg (fun g ↦ X.map (Quiver.Hom.op g)) (rev_map_joinVertex_map u)
          change (_root_.SimplicialObject.opFunctor.obj X).map (joinVertex.map u).op ≫ _ =
            _ ≫ (_root_.SimplicialObject.opFunctor.obj ((decalage C).obj X)).map f
          rw [_root_.SimplicialObject.opFunctor_obj_map,
            _root_.SimplicialObject.opFunctor_obj_map]
          change (𝟙 (X _⦋m + 1⦌) ≫ X.map (rev.map (joinVertex.map u)).op ≫
              𝟙 (X _⦋n + 1⦌)) ≫ (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) =
            (𝟙 (X _⦋m + 1⦌) ≫ 𝟙 (X _⦋m + 1⦌)) ≫
              (𝟙 (X _⦋m + 1⦌) ≫ X.map (vertexJoin.map (rev.map u)).op ≫
                𝟙 (X _⦋n + 1⦌))
          simp only [Category.id_comp, Category.comp_id]
          exact congrArg (· ≫ 𝟙 (X _⦋n + 1⦌)) hmap))
    (fun {X Y} f ↦ by
      ext ⟨⟨n⟩⟩
      change (_root_.SimplicialObject.opFunctor.map f).app (op ⦋n + 1⦌) ≫ _ =
        _ ≫ (_root_.SimplicialObject.opFunctor.map ((decalage C).map f)).app (op ⦋n⦌)
      rw [_root_.SimplicialObject.opFunctor_map_app, _root_.SimplicialObject.opFunctor_map_app]
      change (𝟙 (X _⦋n + 1⦌) ≫ f.app (op ⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌)) ≫
          (𝟙 (Y _⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌)) =
        (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) ≫
          (𝟙 (X _⦋n + 1⦌) ≫ f.app (op ⦋n + 1⦌) ≫ 𝟙 (Y _⦋n + 1⦌))
      simp)

variable {C} in
/-- Component of the forward natural isomorphism `opFunctorCompFinalDecalageIso C` at `X` and `m`.
-/
@[simp]
theorem opFunctorCompFinalDecalageIso_hom_app_app (X : SimplicialObject C)
    (m : SimplexCategoryᵒᵖ) :
    ((opFunctorCompFinalDecalageIso C).hom.app X).app m =
      (_root_.SimplicialObject.opObjIso (X := X) (n := op (joinVertex.obj m.unop))).hom ≫
        (_root_.SimplicialObject.opObjIso (X := (decalage C).obj X) (n := m)).inv :=
  (rfl)

variable {C} in
/-- Component of the inverse natural isomorphism `opFunctorCompFinalDecalageIso C` at `X` and `m`.
-/
@[simp]
theorem opFunctorCompFinalDecalageIso_inv_app_app (X : SimplicialObject C)
    (m : SimplexCategoryᵒᵖ) :
    ((opFunctorCompFinalDecalageIso C).inv.app X).app m =
      (_root_.SimplicialObject.opObjIso (X := (decalage C).obj X) (n := m)).hom ≫
        (_root_.SimplicialObject.opObjIso (X := X) (n := op (joinVertex.obj m.unop))).inv :=
  (rfl)

variable {C} in
/-- Orientation reversal intertwines the forgetful counits `decalageForget` and
`finalDecalageForget`. -/
@[reassoc (attr := simp)]
theorem opFunctorCompDecalageIso_hom_app_comp_opFunctor_map_finalDecalageForget
    (X : SimplicialObject C) :
    (opFunctorCompDecalageIso C).hom.app X ≫
        _root_.SimplicialObject.opFunctor.map ((finalDecalageForget C).app X) =
      (decalageForget C).app (_root_.SimplicialObject.opFunctor.obj X) := by
  ext ⟨⟨n⟩⟩
  simp only [NatTrans.comp_app, opFunctorCompDecalageIso_hom_app_app,
    _root_.SimplicialObject.opFunctor_map_app, finalDecalageForget_app_app_op_mk,
    decalageForget_app_app_op_mk, _root_.SimplicialObject.opFunctor_obj_δ, Fin.rev_zero]
  change (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) ≫ 𝟙 (X _⦋n + 1⦌) ≫ X.δ (Fin.last (n + 1)) ≫
      𝟙 (X _⦋n⦌) = 𝟙 (X _⦋n + 1⦌) ≫ X.δ (Fin.last (n + 1)) ≫ 𝟙 (X _⦋n⦌)
  simp

variable {C} in
/-- Orientation reversal intertwines the forgetful counits `finalDecalageForget` and
`decalageForget`. -/
@[reassoc (attr := simp)]
theorem opFunctorCompFinalDecalageIso_hom_app_comp_opFunctor_map_decalageForget
    (X : SimplicialObject C) :
    (opFunctorCompFinalDecalageIso C).hom.app X ≫
        _root_.SimplicialObject.opFunctor.map ((decalageForget C).app X) =
      (finalDecalageForget C).app (_root_.SimplicialObject.opFunctor.obj X) := by
  ext ⟨⟨n⟩⟩
  simp only [NatTrans.comp_app, opFunctorCompFinalDecalageIso_hom_app_app,
    _root_.SimplicialObject.opFunctor_map_app, decalageForget_app_app_op_mk,
    finalDecalageForget_app_app_op_mk, _root_.SimplicialObject.opFunctor_obj_δ, Fin.rev_last]
  change (𝟙 (X _⦋n + 1⦌) ≫ 𝟙 (X _⦋n + 1⦌)) ≫ 𝟙 (X _⦋n + 1⦌) ≫ X.δ 0 ≫ 𝟙 (X _⦋n⦌) =
    𝟙 (X _⦋n + 1⦌) ≫ X.δ 0 ≫ 𝟙 (X _⦋n⦌)
  simp

end Comonads

section AugmentedDecalage

variable {C : Type u} [Category.{v} C]

/-- Illusie's canonical augmentation `(decalage C).obj X ⟶ (const C).obj (X _⦋0⦌)` induced by the
initial-vertex inclusion `SimplexCategory.vertexJoinInl` (`⦋0⦌ ⟶ ⦋0⦌ ⋆ m`). -/
def decalageToConstZero (X : SimplicialObject C) :
    (decalage C).obj X ⟶ (const C).obj (X _⦋0⦌) where
  app m := X.map (SimplexCategory.vertexJoinInl m.unop).op
  naturality _ _ f :=
    ((X.map_comp _ _).symm.trans
      (congrArg (fun g ↦ X.map g.op)
        (SimplexCategory.vertexJoinInl_comp_vertexJoin_map f.unop))).trans
      (Category.comp_id _).symm

/-- Componentwise definition of `CategoryTheory.SimplicialObject.decalageToConstZero`. -/
theorem decalageToConstZero_def (X : SimplicialObject C) (m : SimplexCategoryᵒᵖ) :
    (decalageToConstZero X).app m = X.map (SimplexCategory.vertexJoinInl m.unop).op :=
  (rfl)

/-- In degree `0`, the augmentation `decalageToConstZero X` is the face map `X.δ 1`. -/
@[simp high]
theorem decalageToConstZero_app_op_mk_zero (X : SimplicialObject C) :
    (decalageToConstZero X).app (op ⦋0⦌) = X.δ 1 := by
  refine congrArg (fun g ↦ X.map (Quiver.Hom.op g)) ?_
  rw [vertexJoinInl_mk]
  exact Hom.ext_zero_left _ _ rfl

/-- In degree `n`, the augmentation `decalageToConstZero X` evaluates `X` on the constant
initial-vertex map `⦋0⦌ ⟶ ⦋n + 1⦌`. -/
@[simp]
theorem decalageToConstZero_app_op_mk (X : SimplicialObject C) (n : ℕ) :
    (decalageToConstZero X).app (op ⦋n⦌) = X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op :=
  congrArg (fun g ↦ X.map (Quiver.Hom.op g)) (vertexJoinInl_mk n)

variable (C) in
/-- The functor sending a simplicial object `X` to its augmented initial décalage
`(decalage C).obj X ⟶ (const C).obj (X _⦋0⦌)`. -/
@[expose]
def augmentedDecalage : SimplicialObject C ⥤ SimplicialObject.Augmented C where
  obj X :=
    { left := (decalage C).obj X
      right := X _⦋0⦌
      hom := decalageToConstZero X }
  map f :=
    { left := (decalage C).map f
      right := f.app (op ⦋0⦌)
      w := by
        ext m
        exact (f.naturality (SimplexCategory.vertexJoinInl m.unop).op).symm }

/-- The underlying simplicial object of `(augmentedDecalage C).obj X` is `(decalage C).obj X`. -/
@[simp]
theorem augmentedDecalage_obj_left (X : SimplicialObject C) :
    ((augmentedDecalage C).obj X).left = (decalage C).obj X :=
  (rfl)

/-- The augmentation object of `(augmentedDecalage C).obj X` is `X _⦋0⦌`. -/
@[simp]
theorem augmentedDecalage_obj_right (X : SimplicialObject C) :
    ((augmentedDecalage C).obj X).right = X _⦋0⦌ :=
  (rfl)

/-- The augmentation morphism of `(augmentedDecalage C).obj X` is `decalageToConstZero X`. -/
@[simp]
theorem augmentedDecalage_obj_hom (X : SimplicialObject C) :
    ((augmentedDecalage C).obj X).hom = decalageToConstZero X :=
  (rfl)

/-- The simplicial component of `(augmentedDecalage C).map f` is `(decalage C).map f`. -/
@[simp]
theorem augmentedDecalage_map_left {X Y : SimplicialObject C} (f : X ⟶ Y) :
    ((augmentedDecalage C).map f).left = (decalage C).map f :=
  (rfl)

/-- The augmentation-object component of `(augmentedDecalage C).map f` is `f.app (op ⦋0⦌)`. -/
@[simp]
theorem augmentedDecalage_map_right {X Y : SimplicialObject C} (f : X ⟶ Y) :
    ((augmentedDecalage C).map f).right = f.app (op ⦋0⦌) :=
  (rfl)

variable (C) in
/-- Dropping the augmentation on `augmentedDecalage C` recovers `decalage C`. -/
@[expose, simps!]
def augmentedDecalageCompDropIso :
    augmentedDecalage C ⋙ Augmented.drop ≅ decalage C :=
  Iso.refl _

/-- Illusie's canonical extra degeneracy on the augmented initial décalage
`((augmentedDecalage C).obj X)` in an arbitrary category `C`: the discarded zeroth degeneracies
`s' = X.σ 0` and `s n = X.σ 0` satisfy all extra-degeneracy identities unconditionally. -/
@[expose]
def decalageExtraDegeneracy (X : SimplicialObject C) :
    Augmented.ExtraDegeneracy ((augmentedDecalage C).obj X) where
  s' := X.σ 0
  s _ := X.σ 0
  s'_comp_ε := by
    change X.σ 0 ≫ (decalageToConstZero X).app (op ⦋0⦌) = 𝟙 (X _⦋0⦌)
    rw [decalageToConstZero_app_op_mk_zero]
    exact X.δ_comp_σ_succ (i := (0 : Fin 1))
  s₀_comp_δ₁ := by
    change X.σ 0 ≫ ((decalage C).obj X).δ 1 = (decalageToConstZero X).app (op ⦋0⦌) ≫ X.σ 0
    rw [decalage_obj_δ, decalageToConstZero_app_op_mk_zero]
    exact X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  s_comp_δ₀ n := by
    change X.σ 0 ≫ ((decalage C).obj X).δ 0 = 𝟙 (X _⦋n + 1⦌)
    rw [decalage_obj_δ]
    exact X.δ_comp_σ_succ (i := (0 : Fin (n + 2)))
  s_comp_δ n i := by
    change X.σ 0 ≫ ((decalage C).obj X).δ i.succ = ((decalage C).obj X).δ i ≫ X.σ 0
    rw [decalage_obj_δ, decalage_obj_δ]
    exact X.δ_comp_σ_of_gt (i := i.succ) (j := (0 : Fin (n + 2))) (Fin.succ_pos i)
  s_comp_σ n i := by
    change X.σ 0 ≫ ((decalage C).obj X).σ i.succ = ((decalage C).obj X).σ i ≫ X.σ 0
    rw [decalage_obj_σ, decalage_obj_σ]
    exact (X.σ_comp_σ (Fin.zero_le i.succ)).symm

/-- The degree-`(-1)` section `s'` of `decalageExtraDegeneracy X` is `X.σ 0`. -/
@[simp]
theorem decalageExtraDegeneracy_s' (X : SimplicialObject C) :
    (decalageExtraDegeneracy X).s' = X.σ 0 :=
  (rfl)

/-- In every degree `n`, the extra degeneracy `s n` of `decalageExtraDegeneracy X` is `X.σ 0`. -/
@[simp]
theorem decalageExtraDegeneracy_s (X : SimplicialObject C) (n : ℕ) :
    (decalageExtraDegeneracy X).s n = X.σ 0 :=
  (rfl)

end AugmentedDecalage

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a preadditive category with a zero object, the alternating face map complex of the initial
décalage `(decalage C).obj X` is chain-homotopy equivalent to
`(ChainComplex.single₀ C).obj (X _⦋0⦌)` via `decalageExtraDegeneracy X`. -/
noncomputable def decalageChainHomotopyEquiv [Limits.HasZeroObject C] (X : SimplicialObject C) :
    _root_.HomotopyEquiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj ((decalage C).obj X))
      ((ChainComplex.single₀ C).obj (X _⦋0⦌)) :=
  (decalageExtraDegeneracy X).homotopyEquiv

private theorem hasZeroObject_of_categoryWithHomology [CategoryWithHomology C] (A : C) :
    Limits.HasZeroObject C := by
  let S : ShortComplex C := ShortComplex.mk (𝟙 A) (0 : A ⟶ A) CategoryTheory.Limits.comp_zero
  have hS : S.Exact := by
    rw [S.exact_iff_iCycles_pOpcycles_zero]
    have hp : S.pOpcycles = 0 := by simpa [S] using S.f_pOpcycles
    rw [hp, CategoryTheory.Limits.comp_zero]
  exact hS.hasZeroObject

/-- For any simplicial object `X` in a preadditive category with homology, the alternating face map
complex of `(decalage C).obj X` has zero homology in every positive degree `n + 1`. -/
theorem isZero_homology_decalage_succ [CategoryWithHomology C] (X : SimplicialObject C) (n : ℕ) :
    Limits.IsZero
      (((AlgebraicTopology.alternatingFaceMapComplex C).obj ((decalage C).obj X)).homology
        (n + 1)) := by
  have : Limits.HasZeroObject C := hasZeroObject_of_categoryWithHomology (X _⦋0⦌)
  exact Limits.IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 (X _⦋0⦌) (n + 1)
      (Nat.succ_ne_zero n))
    ((decalageChainHomotopyEquiv X).toHomologyIso (n + 1))

/-- In degree `0`, the homology of the alternating face map complex of `(decalage C).obj X` is
canonically isomorphic to `X _⦋0⦌`. -/
noncomputable def homologyZeroDecalageIso [CategoryWithHomology C]
    (X : SimplicialObject C) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj ((decalage C).obj X)).homology 0 ≅
      X _⦋0⦌ := by
  have : Limits.HasZeroObject C := hasZeroObject_of_categoryWithHomology (X _⦋0⦌)
  exact (decalageChainHomotopyEquiv X).toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (X _⦋0⦌)

end Homology

section NonVacuity

/-- The `0`-simplices of the initial décalage of `Δ[1]` form a nontrivial type (`Δ[1] _⦋1⦌` has
three edges). -/
instance instNontrivialDecalageStdSimplexOneZero :
    Nontrivial (((decalage (Type 0)).obj (Δ[1] : SSet.{0})) _⦋0⦌) := by
  change Nontrivial ((Δ[1] : SSet.{0}) _⦋1⦌)
  refine ⟨SSet.stdSimplex.edge 1 0 0 le_rfl, SSet.stdSimplex.edge 1 1 1 le_rfl, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h 0
  simp [SSet.stdSimplex.edge] at h0

/-- On the standard `1`-simplex `Δ[1] : SSet.{0}`, the initial décalage
`(decalage (Type 0)).obj Δ[1]` is **not** isomorphic to the constant simplicial set
`(const (Type 0)).obj (Δ[1] _⦋0⦌)`: in degree
`0` the former has `3` elements (`Δ[1] _⦋1⦌`) whereas the latter has `2` elements (`Δ[1] _⦋0⦌`). -/
theorem isEmpty_decalage_stdSimplex_one_iso_const :
    IsEmpty (((decalage (Type 0)).obj (Δ[1] : SSet.{0})) ≅
      (const (Type 0)).obj ((Δ[1] : SSet.{0}) _⦋0⦌)) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : (Δ[1] : SSet.{0}) _⦋1⦌ ≃ Fin 2 :=
    (Iso.toEquiv (e.app (op ⦋0⦌))).trans SSet.stdSimplex.obj₀Equiv
  let x₀ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 0 le_rfl
  let x₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (Fin.zero_le 1)
  let x₂ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.edge 1 1 1 le_rfl
  have h₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have := DFunLike.congr_fun h 1
    simp [x₀, x₁, SSet.stdSimplex.edge] at this
  have h₀₂ : x₀ ≠ x₂ := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp [x₀, x₂, SSet.stdSimplex.edge] at this
  have h₁₂ : x₁ ≠ x₂ := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp [x₁, x₂, SSet.stdSimplex.edge] at this
  have hv₀₁ : (φ x₀).val ≠ (φ x₁).val := Fin.val_ne_of_ne (φ.injective.ne h₀₁)
  have hv₀₂ : (φ x₀).val ≠ (φ x₂).val := Fin.val_ne_of_ne (φ.injective.ne h₀₂)
  have hv₁₂ : (φ x₁).val ≠ (φ x₂).val := Fin.val_ne_of_ne (φ.injective.ne h₁₂)
  have hb₀ := (φ x₀).isLt
  have hb₁ := (φ x₁).isLt
  have hb₂ := (φ x₂).isLt
  omega

/-- Despite not being isomorphic to `(const (Type 0)).obj (Δ[1] _⦋0⦌)`, the initial décalage of
`Δ[1]` carries an explicit simplicial deformation-retraction homotopy onto
`(const (Type 0)).obj (Δ[1] _⦋0⦌)` induced by `decalageExtraDegeneracy`. -/
def decalageStdSimplexOneHomotopy :
    SimplicialObject.Homotopy
      (((augmentedDecalage (Type 0)).obj (Δ[1] : SSet.{0})).hom ≫
        (decalageExtraDegeneracy (Δ[1] : SSet.{0})).section_)
      (𝟙 ((decalage (Type 0)).obj (Δ[1] : SSet.{0}))) :=
  (decalageExtraDegeneracy (Δ[1] : SSet.{0})).homotopy

end NonVacuity

end CategoryTheory.SimplicialObject
