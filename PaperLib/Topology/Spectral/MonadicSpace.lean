module

public import PaperLib.Topology.Spectral.QuantifierAlgebra
public import PaperLib.Topology.Spectral.UpperVietoris

/-!
# Monadic Upper Vietoris Spaces, Monadic Maps, and the Category of Monadic Spaces

This module develops McDonald's monadic upper Vietoris spaces (`MonadicUVSpace`), their dual
Halmos monadic Boolean algebras on compact specialization-regular opens (`TopologicalSpace.CoReg`),
the four-way point-filter separation equivalence (`MonadicUVSpace.tfae_rel`), monadic relational
homeomorphisms (`MonadicRelHomeomorph`), monadic upper Vietoris maps (`IsMonadicUVMap`,
`MonadicUVMap`), and the concrete category `MonadicUVSpaceCat` directly on `Mathlib`'s canonical
binary relation carrier `SetRel X X`.

## Main declarations

- `TopologicalSpace.relImageCoRegFilter`, `IsMonadicUVRel`, `isMonadicUVRel_id`,
  `isMonadicUVRel_univ`, `MonadicUVSpace`, `MonadicUVSpace.instIsEquivRel`,
  `IsMonadicUVRel.monadicUVSpace`, `MonadicUVSpace.ext`: relational point-filter images, monadic
  upper Vietoris equivalence relations on `SetRel`, and monadic upper Vietoris spaces.
- `TopologicalSpace.CoReg.monadicQuantifier`,
  `TopologicalSpace.CoReg.isMonadicQuantifier_monadicQuantifier`,
  `TopologicalSpace.CoReg.instMonadicBooleanAlgebra`, `TopologicalSpace.relImageCoReg`,
  `MonadicUVSpace.tfae_rel`: dual `MonadicBooleanAlgebra` structure on `CoReg X` extending
  `CoReg.instBooleanAlgebra` definitionally and four-way point-separation `TFAE`.
- `MonadicRelHomeomorph`, `IsMonadicUVMap`, `IsMonadicUVMap.map_rel`, `MonadicUVMap`,
  `MonadicUVMap.coRegMonadicHom`, `MonadicRelHomeomorph.coRegMonadicEquiv`: monadic relational
  homeomorphisms, monadic upper Vietoris maps, relation preservation, and contravariant monadic
  Boolean algebra functoriality.
- `MonadicUVSpaceCat`, `MonadicUVSpaceCat.isoOfMonadicRelHomeomorph`,
  `MonadicUVSpaceCat.monadicRelHomeomorphOfIso`,
  `MonadicUVSpaceCat.isIso_iff_exists_monadicRelHomeomorph`,
  `MonadicUVSpaceCat.forgetToUVSpaceCat`: concrete category of monadic upper Vietoris spaces,
  characterization of categorical isomorphisms, and faithful forgetful functor to `UVSpaceCat`.
- `not_isMonadicUVRel_focalFinTwo`, `exists_nontrivial_nonDiscrete_isMonadicUVRel`,
  `exists_nontrivial_nonDiscrete_not_isMonadicUVRel`,
  `exists_nontrivial_nonDiscrete_monadicUVSpace`, `exists_nontrivial_isMonadicUVMap`,
  `exists_nontrivial_isUVMap_not_isMonadicUVMap`: nontrivial positive and negative witnesses.

## References

* Joseph McDonald, *Monadic and cylindric expansions of bounded implication algebras*,
  arXiv:2606.03400 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TopologicalSpace
open scoped SetRel

section MonadicUpperVietorisSpaces

namespace TopologicalSpace

/-- Relational point-filter image $\exists_S[\mathcal{COREG}_X(x)] = \{S[U] \mid
U \in \mathcal{COREG}(X),\; x \in U\} \subseteq \mathcal{P}(X)$ of $x \in X$ along
$S : \mathrm{SetRel}\;X\;X$. -/
def relImageCoRegFilter {X : Type*} [TopologicalSpace X] (S : SetRel X X) (x : X) :
    Set (Set X) :=
  (fun U : CoReg X ↦ S.image (U : Set X)) '' {U : CoReg X | x ∈ U}

/-- Definitional expansion of `TopologicalSpace.relImageCoRegFilter`. -/
lemma relImageCoRegFilter_def {X : Type*} [TopologicalSpace X] (S : SetRel X X) (x : X) :
    relImageCoRegFilter S x =
      (fun U : CoReg X ↦ S.image (U : Set X)) '' {U : CoReg X | x ∈ U} := rfl

/-- Membership in `relImageCoRegFilter S x` is witnessed by `U : CoReg X` with `x ∈ U` and
`S.image U = V`. -/
@[grind =]
lemma mem_relImageCoRegFilter_iff {X : Type*} [TopologicalSpace X] {S : SetRel X X} {x : X}
    {V : Set X} :
    V ∈ relImageCoRegFilter S x ↔ ∃ U : CoReg X, x ∈ U ∧ S.image (U : Set X) = V := Iff.rfl

end TopologicalSpace

/-- Predicate stating that a binary relation $S : \mathrm{SetRel}\;X\;X$ on a topological space $X$
is a monadic upper Vietoris relation: $S$ is an equivalence relation (`SetRel.IsEquiv`), `IsCoReg`
is closed under `SetRel.image` along $S$, and points not related by $S$ have distinct relational
point-filter images under `TopologicalSpace.relImageCoRegFilter`. -/
def IsMonadicUVRel {X : Type*} [TopologicalSpace X] (S : SetRel X X) : Prop :=
  S.IsEquiv ∧
    (∀ ⦃U : Set X⦄, IsCoReg U → IsCoReg (S.image U)) ∧
    ∀ ⦃x y : X⦄, ¬ x ~[S] y → relImageCoRegFilter S x ≠ relImageCoRegFilter S y

/-- Unfolding characterization of `IsMonadicUVRel`. -/
@[grind =]
lemma isMonadicUVRel_iff {X : Type*} [TopologicalSpace X] {S : SetRel X X} :
    IsMonadicUVRel S ↔
      S.IsEquiv ∧
        (∀ ⦃U : Set X⦄, IsCoReg U → IsCoReg (S.image U)) ∧
        ∀ ⦃x y : X⦄, ¬ x ~[S] y → relImageCoRegFilter S x ≠ relImageCoRegFilter S y := Iff.rfl

namespace IsMonadicUVRel

variable {X : Type*} [TopologicalSpace X] {S : SetRel X X}

/-- Every monadic upper Vietoris relation satisfies `SetRel.IsEquiv`. -/
theorem isEquiv (hS : IsMonadicUVRel S) : S.IsEquiv := hS.1

/-- Relational saturation `SetRel.image` along a monadic upper Vietoris relation preserves
`TopologicalSpace.IsCoReg`. -/
theorem isCoReg_image (hS : IsMonadicUVRel S) {U : Set X} (hU : IsCoReg U) :
    IsCoReg (S.image U) := hS.2.1 hU

/-- Points not related by a monadic upper Vietoris relation $S$ have distinct relational
point-filter images under `TopologicalSpace.relImageCoRegFilter`. -/
theorem relImageCoRegFilter_ne_of_not_mem (hS : IsMonadicUVRel S) {x y : X} (hxy : ¬ x ~[S] y) :
    relImageCoRegFilter S x ≠ relImageCoRegFilter S y := hS.2.2 hxy

private lemma relImageCoRegFilter_subset_of_rel (hS : IsMonadicUVRel S) {x y : X}
    (hxy : x ~[S] y) : relImageCoRegFilter S x ⊆ relImageCoRegFilter S y := by
  have : S.IsEquiv := hS.isEquiv
  rintro _ ⟨U, hxU, rfl⟩
  exact ⟨CoReg.mk (S.image (U : Set X)) (hS.isCoReg_image U.isCoReg),
    ⟨x, hxU, hxy⟩, S.image_idem (U : Set X)⟩

/-- Sharp point-filter separation biconditional for any monadic upper Vietoris relation $S$:
$x \sim_S y$ holds if and only if `relImageCoRegFilter S x = relImageCoRegFilter S y`. -/
theorem rel_iff_relImageCoRegFilter_eq (hS : IsMonadicUVRel S) {x y : X} :
    x ~[S] y ↔ relImageCoRegFilter S x = relImageCoRegFilter S y := by
  have : S.IsEquiv := hS.isEquiv
  exact ⟨fun hxy ↦ Set.Subset.antisymm (hS.relImageCoRegFilter_subset_of_rel hxy)
      (hS.relImageCoRegFilter_subset_of_rel (S.symm hxy)),
    fun hEq ↦ by by_contra hnot; exact hS.relImageCoRegFilter_ne_of_not_mem hnot hEq⟩

end IsMonadicUVRel

/-- On any upper Vietoris space $X$, the identity relation `SetRel.id` satisfies
`IsMonadicUVRel`. -/
theorem isMonadicUVRel_id {X : Type*} [TopologicalSpace X] [UVSpace X] :
    IsMonadicUVRel (SetRel.id : SetRel X X) := by
  refine ⟨SetRel.isEquiv_id, fun U hU ↦ by rwa [SetRel.image_id], fun x y hxy hEq ↦ hxy ?_⟩
  refine coRegFilterAt_injective (SetLike.ext fun U ↦ ?_)
  have hmem := Set.ext_iff.mp hEq (U : Set X)
  simpa only [mem_coRegFilterAt_iff, mem_relImageCoRegFilter_iff, SetRel.image_id,
    SetLike.coe_set_eq, exists_eq_right] using hmem

/-- On any upper Vietoris space $X$, the universal relation `Set.univ` satisfies
`IsMonadicUVRel`. -/
theorem isMonadicUVRel_univ {X : Type*} [TopologicalSpace X] [UVSpace X] :
    IsMonadicUVRel (Set.univ : SetRel X X) := by
  refine ⟨SetRel.isEquiv_univ, fun U _ ↦ ?_, fun _ _ hnot ↦ absurd trivial hnot⟩
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [SetRel.image_empty_right]; exact isCoReg_empty
  · rw [SetRel.image_univ_left hne]; exact isCoReg_univ

/-- A *monadic upper Vietoris space* (`MonadicUVSpace`) is an upper Vietoris space $X$ equipped
with a binary relation `MonadicUVSpace.rel : SetRel X X` satisfying `IsMonadicUVRel`. -/
class MonadicUVSpace (X : Type*) [TopologicalSpace X] extends UVSpace X where
  /-- The underlying equivalence relation $S \subseteq X \times X$ of the monadic upper Vietoris
  space. -/
  rel : SetRel X X
  /-- Proof that `MonadicUVSpace.rel` satisfies `IsMonadicUVRel`. -/
  isMonadicUVRel : IsMonadicUVRel rel

/-- Equip an upper Vietoris space $X$ with a `MonadicUVSpace` structure from any relation
$S : \mathrm{SetRel}\;X\;X$ satisfying `IsMonadicUVRel`, extending `[UVSpace X]` definitionally. -/
@[instance_reducible]
def IsMonadicUVRel.monadicUVSpace {X : Type*} [TopologicalSpace X] [UVSpace X] {S : SetRel X X}
    (hS : IsMonadicUVRel S) : MonadicUVSpace X where
  rel := S
  isMonadicUVRel := hS

namespace MonadicUVSpace

variable {X : Type*} [TopologicalSpace X]

/-- Two `MonadicUVSpace` structures on a topological space $X$ are equal whenever they have the
same related pairs under `MonadicUVSpace.rel`. -/
@[ext]
theorem ext {inst₁ inst₂ : MonadicUVSpace X}
    (h : ∀ x y : X, x ~[@MonadicUVSpace.rel X _ inst₁] y ↔ x ~[@MonadicUVSpace.rel X _ inst₂] y) :
    inst₁ = inst₂ := by
  have hUV : inst₁.toUVSpace = inst₂.toUVSpace := Subsingleton.elim _ _
  have hRel : inst₁.rel = inst₂.rel := Set.ext fun ⟨x, y⟩ ↦ h x y
  cases inst₁; cases inst₂; cases hUV; cases hRel; rfl

/-- Two `MonadicUVSpace` structures on $X$ are equal when their `SetRel` carriers agree. -/
theorem ext_rel {inst₁ inst₂ : MonadicUVSpace X} (h : inst₁.rel = inst₂.rel) : inst₁ = inst₂ :=
  ext fun x y ↦ Set.ext_iff.mp h (x, y)

section Instances

variable [MonadicUVSpace X]

/-- In any `MonadicUVSpace`, `MonadicUVSpace.rel` is an equivalence relation (`SetRel.IsEquiv`),
automatically synthesizing `IsRefl`, `IsSymm`, and `IsTrans`. -/
instance instIsEquivRel : (MonadicUVSpace.rel (X := X)).IsEquiv :=
  (MonadicUVSpace.isMonadicUVRel (X := X)).isEquiv

/-- `MonadicUVSpace.rel` is reflexive. -/
@[simp] lemma rel_refl (x : X) : x ~[MonadicUVSpace.rel] x := (MonadicUVSpace.rel (X := X)).refl x

/-- `MonadicUVSpace.rel` is symmetric. -/
lemma rel_symm {x y : X} (h : x ~[MonadicUVSpace.rel] y) : y ~[MonadicUVSpace.rel] x :=
  (MonadicUVSpace.rel (X := X)).symm h

/-- `MonadicUVSpace.rel` is transitive. -/
lemma rel_trans {x y z : X} (h₁ : x ~[MonadicUVSpace.rel] y) (h₂ : y ~[MonadicUVSpace.rel] z) :
    x ~[MonadicUVSpace.rel] z := (MonadicUVSpace.rel (X := X)).trans h₁ h₂

/-- Relational saturation along `MonadicUVSpace.rel` preserves `TopologicalSpace.IsCoReg`. -/
theorem isCoReg_image {U : Set X} (hU : IsCoReg U) :
    IsCoReg ((MonadicUVSpace.rel (X := X)).image U) :=
  (MonadicUVSpace.isMonadicUVRel (X := X)).isCoReg_image hU

end Instances

end MonadicUVSpace

namespace TopologicalSpace.CoReg

variable {X : Type*} [TopologicalSpace X] [MonadicUVSpace X]

/-- Relational existential quantifier $\exists_S : \mathcal{COREG}(X) \to \mathcal{COREG}(X)$ on
compact specialization-regular open subsets of a monadic upper Vietoris space $X$. -/
def monadicQuantifier (U : CoReg X) : CoReg X :=
  mk ((MonadicUVSpace.rel (X := X)).image (U : Set X)) (MonadicUVSpace.isCoReg_image U.isCoReg)

/-- Definitional expansion of `CoReg.monadicQuantifier`. -/
lemma monadicQuantifier_def (U : CoReg X) :
    monadicQuantifier U =
      mk ((MonadicUVSpace.rel (X := X)).image (U : Set X))
        (MonadicUVSpace.isCoReg_image U.isCoReg) := rfl

/-- Coercing `CoReg.monadicQuantifier U` to `Set X` gives relational saturation along
`MonadicUVSpace.rel`. -/
@[simp, grind =]
lemma coe_monadicQuantifier (U : CoReg X) :
    (monadicQuantifier U : Set X) = (MonadicUVSpace.rel (X := X)).image (U : Set X) := rfl

/-- On any monadic upper Vietoris space $X$, `CoReg.monadicQuantifier` satisfies Halmos's axioms
`IsMonadicQuantifier` on the Boolean algebra `CoReg X`. -/
theorem isMonadicQuantifier_monadicQuantifier :
    IsMonadicQuantifier (monadicQuantifier (X := X)) := by
  refine isMonadicQuantifier_iff.mpr ⟨?_, ?_, ?_⟩
  · exact SetLike.ext' (by rw [coe_monadicQuantifier, coe_bot, SetRel.image_empty_right])
  · exact fun U ↦ SetLike.coe_subset_coe.mp
      ((MonadicUVSpace.rel (X := X)).self_subset_image (U : Set X))
  · exact fun U V ↦ SetLike.ext' (by
      rw [coe_monadicQuantifier, coe_inf, coe_monadicQuantifier, SetRel.image_inter_image,
        coe_inf, coe_monadicQuantifier, coe_monadicQuantifier])

/-- For any monadic upper Vietoris space $X$, `CoReg X` forms a `MonadicBooleanAlgebra` extending
`CoReg.instBooleanAlgebra` definitionally with existential quantifier `CoReg.monadicQuantifier`. -/
instance instMonadicBooleanAlgebra : MonadicBooleanAlgebra (CoReg X) :=
  isMonadicQuantifier_monadicQuantifier.monadicBooleanAlgebra

/-- Coercing `existsOp U` in `CoReg X` to `Set X` recovers relational saturation along
`MonadicUVSpace.rel`. -/
@[simp, grind =]
theorem coe_existsOp (U : CoReg X) :
    ((existsOp U : CoReg X) : Set X) = (MonadicUVSpace.rel (X := X)).image (U : Set X) := rfl

/-- A point `y` belongs to `existsOp U` in `CoReg X` iff some `x ∈ U` is
`MonadicUVSpace.rel`-related to `y`. -/
@[grind =]
lemma mem_existsOp_iff {U : CoReg X} {y : X} :
    y ∈ existsOp U ↔ ∃ x ∈ U, x ~[MonadicUVSpace.rel] y := by
  rw [← SetLike.mem_coe, coe_existsOp, SetRel.mem_image]; simp only [SetLike.mem_coe]

/-- Coercing `forallOp U` in `CoReg X` to `Set X` yields $(S[U^*])^*$ via `specCompl` and
`SetRel.image` along `MonadicUVSpace.rel`. -/
theorem coe_forallOp (U : CoReg X) :
    ((forallOp U : CoReg X) : Set X) =
      specCompl ((MonadicUVSpace.rel (X := X)).image (specCompl (U : Set X))) := by
  rw [forallOp_def, coe_compl, coe_existsOp, coe_compl]

end TopologicalSpace.CoReg

namespace TopologicalSpace

/-- Bundled relational image $\exists_S(\mathcal{COREG}_X(x)) \subseteq \mathcal{COREG}(X)$ of the
proper neighborhood filter `TopologicalSpace.coRegFilterAt` under `existsOp` in a monadic upper
Vietoris space $X$. -/
def relImageCoReg {X : Type*} [TopologicalSpace X] [MonadicUVSpace X] (x : X) : Set (CoReg X) :=
  existsOp '' (coRegFilterAt x : Set (CoReg X))

/-- Definitional expansion of `TopologicalSpace.relImageCoReg`. -/
lemma relImageCoReg_def {X : Type*} [TopologicalSpace X] [MonadicUVSpace X] (x : X) :
    relImageCoReg x = existsOp '' (coRegFilterAt x : Set (CoReg X)) := rfl

/-- Membership in `relImageCoReg x` is witnessed by `U : CoReg X` with `x ∈ U` and `existsOp U = W`.
-/
@[grind =]
lemma mem_relImageCoReg_iff {X : Type*} [TopologicalSpace X] [MonadicUVSpace X] {x : X}
    {W : CoReg X} :
    W ∈ relImageCoReg x ↔ ∃ U : CoReg X, x ∈ U ∧ existsOp U = W := by
  simp only [relImageCoReg_def, Set.mem_image, SetLike.mem_coe, mem_coRegFilterAt_iff]

private lemma image_coe_relImageCoReg {X : Type*} [TopologicalSpace X] [MonadicUVSpace X]
    (x : X) :
    (SetLike.coe : CoReg X → Set X) '' relImageCoReg x =
      relImageCoRegFilter (MonadicUVSpace.rel (X := X)) x := by
  ext V
  simp only [Set.mem_image, mem_relImageCoReg_iff, mem_relImageCoRegFilter_iff]
  refine ⟨?_, fun ⟨U, hxU, hV⟩ ↦ ⟨existsOp U, ⟨U, hxU, rfl⟩, by rwa [CoReg.coe_existsOp]⟩⟩
  rintro ⟨_, ⟨U, hxU, rfl⟩, rfl⟩
  exact ⟨U, hxU, CoReg.coe_existsOp U⟩

end TopologicalSpace

namespace MonadicUVSpace

variable {X : Type*} [TopologicalSpace X] [MonadicUVSpace X]

/-- In any monadic upper Vietoris space $X$, $x \sim_S y$ holds if and only if
`relImageCoRegFilter` along `MonadicUVSpace.rel` agrees at $x$ and $y$. -/
theorem rel_iff_relImageCoRegFilter_eq {x y : X} :
    x ~[MonadicUVSpace.rel] y ↔
      relImageCoRegFilter (MonadicUVSpace.rel (X := X)) x =
        relImageCoRegFilter (MonadicUVSpace.rel (X := X)) y :=
  (MonadicUVSpace.isMonadicUVRel (X := X)).rel_iff_relImageCoRegFilter_eq

/-- Sharp `CoReg`-level separation biconditional in any monadic upper Vietoris space $X$:
$x \sim_S y$ holds if and only if `relImageCoReg x = relImageCoReg y`. -/
theorem rel_iff_relImageCoReg_eq {x y : X} :
    x ~[MonadicUVSpace.rel] y ↔ relImageCoReg x = relImageCoReg y := by
  rw [rel_iff_relImageCoRegFilter_eq, ← TopologicalSpace.image_coe_relImageCoReg x,
    ← TopologicalSpace.image_coe_relImageCoReg y, Set.image_eq_image SetLike.coe_injective]

/-- Pointwise quantifier-closed characterization of `MonadicUVSpace.rel`: $x \sim_S y$ holds if
and only if $x \in \exists_S(U) \leftrightarrow y \in \exists_S(U)$ for every $U \in
\mathcal{COREG}(X)$. -/
theorem rel_iff_forall_existsOp_mem {x y : X} :
    x ~[MonadicUVSpace.rel] y ↔ ∀ U : CoReg X, x ∈ existsOp U ↔ y ∈ existsOp U := by
  refine ⟨fun hxy U ↦ ?_, fun h ↦ rel_iff_relImageCoReg_eq.mpr ?_⟩
  · simp only [CoReg.mem_existsOp_iff]
    exact ⟨fun ⟨z, hzU, hzx⟩ ↦ ⟨z, hzU, rel_trans hzx hxy⟩,
      fun ⟨z, hzU, hzy⟩ ↦ ⟨z, hzU, rel_trans hzy (rel_symm hxy)⟩⟩
  · ext W
    simp only [mem_relImageCoReg_iff]
    exact ⟨fun ⟨U, hxU, hUW⟩ ↦
        ⟨existsOp U, (h U).mp (SetLike.coe_subset_coe.mpr (le_existsOp U) hxU),
          (existsOp_idem U).trans hUW⟩,
      fun ⟨U, hyU, hUW⟩ ↦
        ⟨existsOp U, (h U).mpr (SetLike.coe_subset_coe.mpr (le_existsOp U) hyU),
          (existsOp_idem U).trans hUW⟩⟩

/-- Four-way point-separation equivalence in a monadic upper Vietoris space $X$: for all
$x, y \in X$, the following are equivalent:
1. $x \sim_S y$ (`MonadicUVSpace.rel`);
2. `relImageCoRegFilter (MonadicUVSpace.rel (X := X)) x =
   relImageCoRegFilter (MonadicUVSpace.rel (X := X)) y`;
3. `relImageCoReg x = relImageCoReg y`;
4. `∀ U : CoReg X, x ∈ existsOp U ↔ y ∈ existsOp U`. -/
theorem tfae_rel (x y : X) :
    [x ~[MonadicUVSpace.rel] y,
      relImageCoRegFilter (MonadicUVSpace.rel (X := X)) x =
        relImageCoRegFilter (MonadicUVSpace.rel (X := X)) y,
      relImageCoReg x = relImageCoReg y,
      ∀ U : CoReg X, x ∈ existsOp U ↔ y ∈ existsOp U].TFAE := by
  refine List.tfae_of_forall (b := x ~[MonadicUVSpace.rel] y) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, iff_self,
    true_and]
  exact ⟨rel_iff_relImageCoRegFilter_eq.symm, rel_iff_relImageCoReg_eq.symm,
    rel_iff_forall_existsOp_mem.symm⟩

end MonadicUVSpace

end MonadicUpperVietorisSpaces

section MonadicUpperVietorisMaps

/-- A *monadic relational homeomorphism* (`MonadicRelHomeomorph`) between monadic upper Vietoris
spaces $X$ and $Y$ is a homeomorphism $e : X \simeq_t Y$ preserving and reflecting
`MonadicUVSpace.rel`. -/
structure MonadicRelHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [MonadicUVSpace X] [MonadicUVSpace Y] extends X ≃ₜ Y where
  /-- The forward map preserves and reflects `MonadicUVSpace.rel`. -/
  map_rel_iff' : ∀ {x₁ x₂ : X},
    toFun x₁ ~[MonadicUVSpace.rel] toFun x₂ ↔ x₁ ~[MonadicUVSpace.rel] x₂

/-- The underlying `Homeomorph` ($X \simeq_t Y$) of a `MonadicRelHomeomorph`. -/
add_decl_doc MonadicRelHomeomorph.toHomeomorph

namespace MonadicRelHomeomorph

section Basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MonadicUVSpace X] [MonadicUVSpace Y] [MonadicUVSpace Z]

/-- `EquivLike` instance for bundled monadic relational homeomorphisms. -/
instance instEquivLike : EquivLike (MonadicRelHomeomorph X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    have hH : e₁.toHomeomorph = e₂.toHomeomorph := Homeomorph.ext (congrFun h₁)
    cases e₁; cases e₂; cases hH; rfl

/-- `HomeomorphClass` instance for bundled monadic relational homeomorphisms. -/
instance instHomeomorphClass : HomeomorphClass (MonadicRelHomeomorph X Y) X Y where
  map_continuous e := e.toHomeomorph.continuous_toFun
  inv_continuous e := e.toHomeomorph.continuous_invFun

/-- Pointwise extensionality for `MonadicRelHomeomorph`. -/
@[ext] theorem ext {e₁ e₂ : MonadicRelHomeomorph X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toHomeomorph` to `X → Y` agrees with `e`. -/
@[simp] lemma coe_toHomeomorph (e : MonadicRelHomeomorph X Y) : (e.toHomeomorph : X → Y) = e := rfl

/-- Evaluating `e.toHomeomorph` at `x` agrees with `e x`. -/
@[simp] lemma toHomeomorph_apply (e : MonadicRelHomeomorph X Y) (x : X) :
    e.toHomeomorph x = e x := rfl

/-- Every `MonadicRelHomeomorph` is continuous. -/
theorem continuous (e : MonadicRelHomeomorph X Y) : Continuous e := e.toHomeomorph.continuous

/-- Every `MonadicRelHomeomorph` preserves and reflects `MonadicUVSpace.rel`. -/
@[simp, grind =] lemma map_rel_iff (e : MonadicRelHomeomorph X Y) {x₁ x₂ : X} :
    e x₁ ~[MonadicUVSpace.rel] e x₂ ↔ x₁ ~[MonadicUVSpace.rel] x₂ := e.map_rel_iff'

variable (X) in
/-- Identity monadic relational homeomorphism on $X$. -/
def refl : MonadicRelHomeomorph X X :=
  { toHomeomorph := Homeomorph.refl X, map_rel_iff' := Iff.rfl }

/-- Definitional expansion of `MonadicRelHomeomorph.refl`. -/
lemma refl_def : refl X = { toHomeomorph := Homeomorph.refl X, map_rel_iff' := Iff.rfl } := rfl

/-- Evaluating `MonadicRelHomeomorph.refl X` at `x` returns `x`. -/
@[simp] lemma refl_apply (x : X) : refl X x = x := rfl

/-- The underlying `Homeomorph` of `MonadicRelHomeomorph.refl X` is `Homeomorph.refl X`. -/
@[simp] lemma toHomeomorph_refl : (refl X).toHomeomorph = Homeomorph.refl X := rfl

/-- Inverse of a monadic relational homeomorphism. -/
def symm (e : MonadicRelHomeomorph X Y) : MonadicRelHomeomorph Y X where
  toHomeomorph := e.toHomeomorph.symm
  map_rel_iff' {y₁ y₂} := by
    have h₁ : e.toFun (e.toHomeomorph.symm.toFun y₁) = y₁ := e.right_inv y₁
    have h₂ : e.toFun (e.toHomeomorph.symm.toFun y₂) = y₂ := e.right_inv y₂
    rw [← e.map_rel_iff', h₁, h₂]

/-- Applying `e` to `e.symm y` returns `y`. -/
@[simp] lemma apply_symm_apply (e : MonadicRelHomeomorph X Y) (y : Y) : e (e.symm y) = y :=
  e.toHomeomorph.apply_symm_apply y

/-- Applying `e.symm` to `e x` returns `x`. -/
@[simp] lemma symm_apply_apply (e : MonadicRelHomeomorph X Y) (x : X) : e.symm (e x) = x :=
  e.toHomeomorph.symm_apply_apply x

/-- Double inverse of a `MonadicRelHomeomorph` returns the original homeomorphism. -/
@[simp] lemma symm_symm (e : MonadicRelHomeomorph X Y) : e.symm.symm = e := rfl

/-- The inverse of `MonadicRelHomeomorph.refl X` is `refl X`. -/
@[simp] lemma symm_refl : (refl X).symm = refl X := rfl

/-- Taking `.symm` commutes with `.toHomeomorph`. -/
@[simp] lemma toHomeomorph_symm (e : MonadicRelHomeomorph X Y) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

/-- Composition of monadic relational homeomorphisms. -/
def trans (e₁ : MonadicRelHomeomorph X Y) (e₂ : MonadicRelHomeomorph Y Z) :
    MonadicRelHomeomorph X Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_rel_iff' := e₂.map_rel_iff.trans e₁.map_rel_iff

/-- Evaluating `e₁.trans e₂` at `x` returns `e₂ (e₁ x)`. -/
@[simp] lemma trans_apply (e₁ : MonadicRelHomeomorph X Y) (e₂ : MonadicRelHomeomorph Y Z) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Taking `.trans` commutes with `.toHomeomorph`. -/
@[simp] lemma toHomeomorph_trans (e₁ : MonadicRelHomeomorph X Y) (e₂ : MonadicRelHomeomorph Y Z) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

/-- Evaluating `(e₁.trans e₂).symm` at `z` returns `e₁.symm (e₂.symm z)`. -/
@[simp] lemma symm_trans_apply (e₁ : MonadicRelHomeomorph X Y) (e₂ : MonadicRelHomeomorph Y Z)
    (z : Z) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Left identity law for `MonadicRelHomeomorph.trans`. -/
@[simp] lemma refl_trans (e : MonadicRelHomeomorph X Y) : (refl X).trans e = e := ext fun _ ↦ rfl

/-- Right identity law for `MonadicRelHomeomorph.trans`. -/
@[simp] lemma trans_refl (e : MonadicRelHomeomorph X Y) : e.trans (refl Y) = e := ext fun _ ↦ rfl

/-- Composing `e` with `e.symm` gives `MonadicRelHomeomorph.refl X`. -/
@[simp] lemma self_trans_symm (e : MonadicRelHomeomorph X Y) : e.trans e.symm = refl X :=
  ext e.symm_apply_apply

/-- Composing `e.symm` with `e` gives `MonadicRelHomeomorph.refl Y`. -/
@[simp] lemma symm_trans_self (e : MonadicRelHomeomorph X Y) : e.symm.trans e = refl Y :=
  ext e.apply_symm_apply

end Basic

end MonadicRelHomeomorph

/-- A map $f : X \to Y$ between monadic upper Vietoris spaces is a *monadic upper Vietoris map*
(`IsMonadicUVMap`) if $f$ satisfies `IsUVMap` and preimage under $f$ commutes with `SetRel.image`
along `MonadicUVSpace.rel` on every $U \in \mathcal{COREG}(Y)$:
$S_X[f^{-1}(U)] = f^{-1}(S_Y[U])$. -/
def IsMonadicUVMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MonadicUVSpace X] [MonadicUVSpace Y] (f : X → Y) : Prop :=
  IsUVMap f ∧
    ∀ U : CoReg Y,
      (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (U : Set Y)) =
        f ⁻¹' (MonadicUVSpace.rel (X := Y)).image (U : Set Y)

/-- Unfolding characterization of `IsMonadicUVMap`. -/
@[grind =]
lemma isMonadicUVMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MonadicUVSpace X] [MonadicUVSpace Y] {f : X → Y} :
    IsMonadicUVMap f ↔
      IsUVMap f ∧
        ∀ U : CoReg Y,
          (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (U : Set Y)) =
            f ⁻¹' (MonadicUVSpace.rel (X := Y)).image (U : Set Y) := Iff.rfl

namespace IsMonadicUVMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MonadicUVSpace X] [MonadicUVSpace Y] [MonadicUVSpace Z]

/-- Every monadic upper Vietoris map is an upper Vietoris map (`IsUVMap`). -/
theorem isUVMap {f : X → Y} (hf : IsMonadicUVMap f) : IsUVMap f := hf.1

/-- Preimage under a monadic upper Vietoris map commutes with `SetRel.image` along
`MonadicUVSpace.rel` on every $U \in \mathcal{COREG}(Y)$. -/
theorem image_preimage {f : X → Y} (hf : IsMonadicUVMap f) (U : CoReg Y) :
    (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (U : Set Y)) =
      f ⁻¹' (MonadicUVSpace.rel (X := Y)).image (U : Set Y) := hf.2 U

/-- Every monadic upper Vietoris map is continuous. -/
theorem continuous {f : X → Y} (hf : IsMonadicUVMap f) : Continuous f := hf.isUVMap.continuous

/-- Every monadic upper Vietoris map is a spectral map. -/
theorem isSpectralMap {f : X → Y} (hf : IsMonadicUVMap f) : IsSpectralMap f :=
  hf.isUVMap.isSpectralMap

/-- The identity map on any monadic upper Vietoris space satisfies `IsMonadicUVMap`. -/
theorem id : IsMonadicUVMap (_root_.id : X → X) := ⟨IsUVMap.id, fun _ ↦ rfl⟩

/-- Composition of monadic upper Vietoris maps satisfies `IsMonadicUVMap`. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : IsMonadicUVMap g) (hf : IsMonadicUVMap f) :
    IsMonadicUVMap (g ∘ f) := by
  refine ⟨hg.isUVMap.comp hf.isUVMap, fun U ↦ ?_⟩
  let W : CoReg Y := CoReg.mk (g ⁻¹' (U : Set Z)) (hg.isUVMap.isCoReg_preimage U.isCoReg)
  calc
    (MonadicUVSpace.rel (X := X)).image ((g ∘ f) ⁻¹' (U : Set Z))
      = (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (W : Set Y)) := rfl
    _ = f ⁻¹' (MonadicUVSpace.rel (X := Y)).image (W : Set Y) := hf.image_preimage W
    _ = f ⁻¹' (g ⁻¹' (MonadicUVSpace.rel (X := Z)).image (U : Set Z)) := by
        rw [CoReg.coe_mk, hg.image_preimage U]
    _ = (g ∘ f) ⁻¹' (MonadicUVSpace.rel (X := Z)).image (U : Set Z) := rfl

/-- Every monadic relational homeomorphism $e : X \to Y$ satisfies `IsMonadicUVMap`. -/
theorem ofMonadicRelHomeomorph (e : MonadicRelHomeomorph X Y) : IsMonadicUVMap e := by
  refine ⟨IsUVMap.ofHomeomorph e.toHomeomorph, fun U ↦ Set.ext fun x₂ ↦ ?_⟩
  simp only [SetRel.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨x₁, hx₁, hrel⟩ ↦ ⟨e x₁, hx₁, e.map_rel_iff.mpr hrel⟩,
    fun ⟨y₁, hy₁, hrel⟩ ↦ ⟨e.symm y₁, by simpa only [e.apply_symm_apply] using hy₁,
      e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using hrel)⟩⟩

/-- Every monadic upper Vietoris map preserves `MonadicUVSpace.rel`:
$x_1 \sim_{S_X} x_2 \implies f(x_1) \sim_{S_Y} f(x_2)$. -/
theorem map_rel {f : X → Y} (hf : IsMonadicUVMap f) {x₁ x₂ : X}
    (hxy : x₁ ~[MonadicUVSpace.rel] x₂) : f x₁ ~[MonadicUVSpace.rel] f x₂ := by
  refine MonadicUVSpace.rel_iff_forall_existsOp_mem.mpr fun U ↦ ?_
  have hmem : ∀ x : X, f x ∈ existsOp U ↔
      x ∈ (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (U : Set Y)) := fun x ↦ by
    rw [← SetLike.mem_coe, CoReg.coe_existsOp, ← Set.mem_preimage (f := f), hf.image_preimage U]
  rw [hmem x₁, hmem x₂]
  simp only [SetRel.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, MonadicUVSpace.rel_trans hzx hxy⟩,
    fun ⟨z, hz, hzx⟩ ↦ ⟨z, hz, MonadicUVSpace.rel_trans hzx (MonadicUVSpace.rel_symm hxy)⟩⟩

end IsMonadicUVMap

/-- Bundled monadic upper Vietoris maps (`MonadicUVMap X Y`) between monadic upper Vietoris spaces
$X$ and $Y$. -/
def MonadicUVMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [MonadicUVSpace X] [MonadicUVSpace Y] : Type _ := {f : X → Y // IsMonadicUVMap f}

namespace MonadicUVMap

section TwoSpaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MonadicUVSpace X] [MonadicUVSpace Y]

/-- `FunLike` instance for bundled monadic upper Vietoris maps. -/
instance instFunLike : FunLike (MonadicUVMap X Y) X Y where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

/-- Construct a bundled `MonadicUVMap` from $f : X \to Y$ and `IsMonadicUVMap f`. -/
def mk (f : X → Y) (hf : IsMonadicUVMap f) : MonadicUVMap X Y := ⟨f, hf⟩

/-- Definitional expansion of `MonadicUVMap.mk`. -/
lemma mk_def (f : X → Y) (hf : IsMonadicUVMap f) : mk f hf = ⟨f, hf⟩ := rfl

/-- Pointwise extensionality for `MonadicUVMap`. -/
@[ext] theorem ext {f g : MonadicUVMap X Y} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

/-- Coercing `MonadicUVMap.mk f hf` to `X → Y` returns `f`. -/
@[simp] lemma coe_mk (f : X → Y) (hf : IsMonadicUVMap f) : (mk f hf : X → Y) = f := rfl

/-- Evaluating `MonadicUVMap.mk f hf` at `x` returns `f x`. -/
@[simp, grind =] lemma mk_apply (f : X → Y) (hf : IsMonadicUVMap f) (x : X) : mk f hf x = f x := rfl

/-- Every bundled `MonadicUVMap` satisfies `IsMonadicUVMap`. -/
theorem isMonadicUVMap (f : MonadicUVMap X Y) : IsMonadicUVMap f := f.property

/-- Every bundled `MonadicUVMap` satisfies `IsUVMap`. -/
theorem isUVMap (f : MonadicUVMap X Y) : IsUVMap f := f.isMonadicUVMap.isUVMap

/-- Every bundled `MonadicUVMap` is continuous. -/
theorem continuous (f : MonadicUVMap X Y) : Continuous f := f.isMonadicUVMap.continuous

/-- Forget the monadic saturation condition to obtain the underlying `UVMap X Y`. -/
def toUVMap (f : MonadicUVMap X Y) : UVMap X Y := UVMap.mk f f.isUVMap

/-- Definitional expansion of `MonadicUVMap.toUVMap`. -/
lemma toUVMap_def (f : MonadicUVMap X Y) : f.toUVMap = UVMap.mk f f.isUVMap := rfl

/-- Coercing `f.toUVMap` to `X → Y` agrees with `f`. -/
@[simp] lemma coe_toUVMap (f : MonadicUVMap X Y) : (f.toUVMap : X → Y) = f := rfl

/-- Applying `f.toUVMap` to `x` agrees with `f x`. -/
@[simp] lemma toUVMap_apply (f : MonadicUVMap X Y) (x : X) : f.toUVMap x = f x := rfl

/-- Preimage under a bundled `MonadicUVMap` commutes with `SetRel.image` on `CoReg Y`. -/
theorem image_preimage (f : MonadicUVMap X Y) (U : CoReg Y) :
    (MonadicUVSpace.rel (X := X)).image (f ⁻¹' (U : Set Y)) =
      f ⁻¹' (MonadicUVSpace.rel (X := Y)).image (U : Set Y) := f.isMonadicUVMap.image_preimage U

/-- Every bundled `MonadicUVMap` preserves `MonadicUVSpace.rel`. -/
theorem map_rel (f : MonadicUVMap X Y) {x₁ x₂ : X} (hxy : x₁ ~[MonadicUVSpace.rel] x₂) :
    f x₁ ~[MonadicUVSpace.rel] f x₂ := f.isMonadicUVMap.map_rel hxy

variable (X) in
/-- Identity monadic upper Vietoris map on $X$. -/
def id : MonadicUVMap X X := mk _root_.id IsMonadicUVMap.id

/-- Definitional expansion of `MonadicUVMap.id`. -/
lemma id_def : MonadicUVMap.id X = mk _root_.id IsMonadicUVMap.id := rfl

/-- Evaluating `MonadicUVMap.id X` at `x` returns `x`. -/
@[simp] lemma id_apply (x : X) : MonadicUVMap.id X x = x := rfl

/-- Forgetting the monadic condition on `MonadicUVMap.id X` gives `UVMap.id X`. -/
@[simp] lemma toUVMap_id : (MonadicUVMap.id X).toUVMap = UVMap.id X := UVMap.ext fun _ ↦ rfl

/-- View a `MonadicRelHomeomorph` as a bundled `MonadicUVMap`. -/
def ofMonadicRelHomeomorph (e : MonadicRelHomeomorph X Y) : MonadicUVMap X Y :=
  mk e (IsMonadicUVMap.ofMonadicRelHomeomorph e)

/-- Definitional expansion of `MonadicUVMap.ofMonadicRelHomeomorph`. -/
lemma ofMonadicRelHomeomorph_def (e : MonadicRelHomeomorph X Y) :
    ofMonadicRelHomeomorph e = mk e (IsMonadicUVMap.ofMonadicRelHomeomorph e) := rfl

/-- Evaluating `ofMonadicRelHomeomorph e` at `x` returns `e x`. -/
@[simp] lemma ofMonadicRelHomeomorph_apply (e : MonadicRelHomeomorph X Y) (x : X) :
    ofMonadicRelHomeomorph e x = e x := rfl

/-- Converting `MonadicRelHomeomorph.refl X` to a `MonadicUVMap` yields `MonadicUVMap.id X`. -/
@[simp] lemma ofMonadicRelHomeomorph_refl :
    ofMonadicRelHomeomorph (MonadicRelHomeomorph.refl X) = MonadicUVMap.id X := ext fun _ ↦ rfl

/-- Contravariant monadic Boolean algebra homomorphism
$f^{-1} : \mathcal{COREG}(Y) \to \mathcal{COREG}(X)$ induced by a `MonadicUVMap`. -/
def coRegMonadicHom (f : MonadicUVMap X Y) : MonadicBooleanHom (CoReg Y) (CoReg X) where
  toBoundedLatticeHom := f.toUVMap.coRegHom
  map_existsOp' U := SetLike.ext' <| by
    change ((f.toUVMap.coRegHom (existsOp U) : CoReg X) : Set X) =
      ((existsOp (f.toUVMap.coRegHom U) : CoReg X) : Set X)
    rw [UVMap.coe_coRegHom_apply, CoReg.coe_existsOp, CoReg.coe_existsOp,
      UVMap.coe_coRegHom_apply, coe_toUVMap, f.image_preimage U]

/-- The underlying bounded-lattice homomorphism of `f.coRegMonadicHom` is `f.toUVMap.coRegHom`. -/
@[simp] lemma toBoundedLatticeHom_coRegMonadicHom (f : MonadicUVMap X Y) :
    f.coRegMonadicHom.toBoundedLatticeHom = f.toUVMap.coRegHom := rfl

/-- Coercing `f.coRegMonadicHom U` to `Set X` gives `f ⁻¹' (U : Set Y)`. -/
@[simp] lemma coe_coRegMonadicHom_apply (f : MonadicUVMap X Y) (U : CoReg Y) :
    (f.coRegMonadicHom U : Set X) = f ⁻¹' (U : Set Y) := by
  rw [← MonadicBooleanHom.toBoundedLatticeHom_apply, toBoundedLatticeHom_coRegMonadicHom,
    UVMap.coe_coRegHom_apply, coe_toUVMap]

/-- A point `x` belongs to `f.coRegMonadicHom U` iff `f x ∈ U`. -/
@[simp, grind =] lemma mem_coRegMonadicHom_apply_iff (f : MonadicUVMap X Y) (U : CoReg Y) (x : X) :
    x ∈ f.coRegMonadicHom U ↔ f x ∈ U := by
  rw [← SetLike.mem_coe, coe_coRegMonadicHom_apply, Set.mem_preimage, SetLike.mem_coe]

/-- `MonadicUVMap.coRegMonadicHom` sends `MonadicUVMap.id` to `MonadicBooleanHom.id`. -/
@[simp] theorem coRegMonadicHom_id :
    (MonadicUVMap.id X).coRegMonadicHom = MonadicBooleanHom.id (CoReg X) :=
  MonadicBooleanHom.ext fun U ↦ CoReg.ext fun x ↦ by simp

end TwoSpaces

section Composition

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MonadicUVSpace X] [MonadicUVSpace Y] [MonadicUVSpace Z]

/-- Composition of bundled monadic upper Vietoris maps. -/
def comp (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) : MonadicUVMap X Z :=
  mk (g ∘ f) (g.isMonadicUVMap.comp f.isMonadicUVMap)

/-- Definitional expansion of `MonadicUVMap.comp`. -/
lemma comp_def (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) :
    g.comp f = mk (g ∘ f) (g.isMonadicUVMap.comp f.isMonadicUVMap) := rfl

/-- Evaluating `g.comp f` at `x` returns `g (f x)`. -/
@[simp] lemma comp_apply (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) (x : X) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `MonadicUVMap.comp`. -/
@[simp] lemma id_comp (f : MonadicUVMap X Y) : (MonadicUVMap.id Y).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for `MonadicUVMap.comp`. -/
@[simp] lemma comp_id (f : MonadicUVMap X Y) : f.comp (MonadicUVMap.id X) = f := ext fun _ ↦ rfl

/-- Associativity of `MonadicUVMap.comp`. -/
@[simp] lemma comp_assoc {W : Type*} [TopologicalSpace W] [MonadicUVSpace W]
    (h : MonadicUVMap Z W) (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- `toUVMap` preserves composition of `MonadicUVMap`s. -/
@[simp] lemma toUVMap_comp (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) :
    (g.comp f).toUVMap = g.toUVMap.comp f.toUVMap := UVMap.ext fun _ ↦ rfl

/-- Composing `ofMonadicRelHomeomorph e.symm` with `ofMonadicRelHomeomorph e` yields `id`. -/
@[simp] lemma symm_comp_ofMonadicRelHomeomorph (e : MonadicRelHomeomorph X Y) :
    (ofMonadicRelHomeomorph e.symm).comp (ofMonadicRelHomeomorph e) = MonadicUVMap.id X :=
  ext e.symm_apply_apply

/-- Composing `ofMonadicRelHomeomorph e` with `ofMonadicRelHomeomorph e.symm` yields `id`. -/
@[simp] lemma ofMonadicRelHomeomorph_comp_symm (e : MonadicRelHomeomorph X Y) :
    (ofMonadicRelHomeomorph e).comp (ofMonadicRelHomeomorph e.symm) = MonadicUVMap.id Y :=
  ext e.apply_symm_apply

/-- `MonadicUVMap.coRegMonadicHom` reverses composition of monadic upper Vietoris maps. -/
@[simp] theorem coRegMonadicHom_comp (g : MonadicUVMap Y Z) (f : MonadicUVMap X Y) :
    (g.comp f).coRegMonadicHom = f.coRegMonadicHom.comp g.coRegMonadicHom :=
  MonadicBooleanHom.ext fun U ↦ CoReg.ext fun x ↦ by simp

end Composition

end MonadicUVMap

namespace MonadicRelHomeomorph

section Equiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MonadicUVSpace X] [MonadicUVSpace Y]

/-- Contravariant monadic Boolean algebra equivalence
$\mathcal{COREG}(Y) \simeq \mathcal{COREG}(X)$ induced by a `MonadicRelHomeomorph`. -/
def coRegMonadicEquiv (e : MonadicRelHomeomorph X Y) :
    MonadicBooleanEquiv (CoReg Y) (CoReg X) where
  toFun := (MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom
  invFun := (MonadicUVMap.ofMonadicRelHomeomorph e.symm).coRegMonadicHom
  left_inv U := CoReg.ext fun y ↦ by simp
  right_inv V := CoReg.ext fun x ↦ by simp
  map_rel_iff' {U₁ U₂} :=
    ⟨fun h y hy ↦ by
        have hx : e.symm y ∈ (MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom U₁ := by
          simpa only [MonadicUVMap.mem_coRegMonadicHom_apply_iff,
            MonadicUVMap.ofMonadicRelHomeomorph_apply, e.apply_symm_apply] using hy
        have hx₂ : e.symm y ∈ (MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom U₂ := h hx
        simpa only [MonadicUVMap.mem_coRegMonadicHom_apply_iff,
          MonadicUVMap.ofMonadicRelHomeomorph_apply, e.apply_symm_apply] using hx₂,
      fun h x hx ↦ h hx⟩
  map_existsOp' := map_existsOp (MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom

/-- The underlying `MonadicBooleanHom` of `e.coRegMonadicEquiv` is
`(MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom`. -/
@[simp] lemma toMonadicBooleanHom_coRegMonadicEquiv (e : MonadicRelHomeomorph X Y) :
    e.coRegMonadicEquiv.toMonadicBooleanHom =
      (MonadicUVMap.ofMonadicRelHomeomorph e).coRegMonadicHom := MonadicBooleanHom.ext fun _ ↦ rfl

/-- Coercing `e.coRegMonadicEquiv U` to `Set X` gives `e ⁻¹' (U : Set Y)`. -/
@[simp] lemma coe_coRegMonadicEquiv_apply (e : MonadicRelHomeomorph X Y) (U : CoReg Y) :
    (e.coRegMonadicEquiv U : Set X) = e ⁻¹' (U : Set Y) :=
  (MonadicUVMap.ofMonadicRelHomeomorph e).coe_coRegMonadicHom_apply U

/-- A point `x` belongs to `e.coRegMonadicEquiv U` iff `e x ∈ U`. -/
@[simp, grind =] lemma mem_coRegMonadicEquiv_apply_iff (e : MonadicRelHomeomorph X Y) (U : CoReg Y)
    (x : X) : x ∈ e.coRegMonadicEquiv U ↔ e x ∈ U :=
  (MonadicUVMap.ofMonadicRelHomeomorph e).mem_coRegMonadicHom_apply_iff U x

/-- Coercing `e.coRegMonadicEquiv.symm V` to `Set Y` gives `e.symm ⁻¹' (V : Set X)`. -/
@[simp] lemma coe_coRegMonadicEquiv_symm_apply (e : MonadicRelHomeomorph X Y) (V : CoReg X) :
    (e.coRegMonadicEquiv.symm V : Set Y) = e.symm ⁻¹' (V : Set X) :=
  (MonadicUVMap.ofMonadicRelHomeomorph e.symm).coe_coRegMonadicHom_apply V

/-- `coRegMonadicEquiv` sends `MonadicRelHomeomorph.refl X` to `MonadicBooleanEquiv.refl`. -/
@[simp] lemma coRegMonadicEquiv_refl :
    (refl X).coRegMonadicEquiv = MonadicBooleanEquiv.refl (CoReg X) :=
  MonadicBooleanEquiv.ext fun U ↦ CoReg.ext fun x ↦ by simp

/-- `coRegMonadicEquiv` commutes with `.symm`. -/
@[simp] lemma coRegMonadicEquiv_symm (e : MonadicRelHomeomorph X Y) :
    e.symm.coRegMonadicEquiv = e.coRegMonadicEquiv.symm :=
  MonadicBooleanEquiv.ext fun _ ↦ CoReg.ext fun _ ↦ Iff.rfl

end Equiv

/-- `coRegMonadicEquiv` reverses composition of `MonadicRelHomeomorph`s. -/
@[simp] lemma coRegMonadicEquiv_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MonadicUVSpace X] [MonadicUVSpace Y] [MonadicUVSpace Z]
    (e₁ : MonadicRelHomeomorph X Y) (e₂ : MonadicRelHomeomorph Y Z) :
    (e₁.trans e₂).coRegMonadicEquiv = e₂.coRegMonadicEquiv.trans e₁.coRegMonadicEquiv :=
  MonadicBooleanEquiv.ext fun U ↦ CoReg.ext fun x ↦ by simp

end MonadicRelHomeomorph

end MonadicUpperVietorisMaps

section MonadicUVSpaceCategory

open CategoryTheory

universe u

/-- The bundled category `MonadicUVSpaceCat` ($\mathbf{MUV}$) of monadic upper Vietoris spaces and
monadic upper Vietoris maps. -/
structure MonadicUVSpaceCat : Type (u + 1) where
  /-- Bundle a carrier type equipped with `TopologicalSpace` and `MonadicUVSpace` into
  `MonadicUVSpaceCat`. -/
  of ::
  /-- The underlying carrier type of the monadic upper Vietoris space. -/
  carrier : Type u
  /-- The `TopologicalSpace` structure on `MonadicUVSpaceCat.carrier`. -/
  [instTopologicalSpace : TopologicalSpace carrier]
  /-- The `MonadicUVSpace` structure on `MonadicUVSpaceCat.carrier`. -/
  [instMonadicUVSpace : MonadicUVSpace carrier]

attribute [instance] MonadicUVSpaceCat.instTopologicalSpace MonadicUVSpaceCat.instMonadicUVSpace

namespace MonadicUVSpaceCat

/-- Coercion from `MonadicUVSpaceCat` to its underlying carrier type in universe $u$. -/
instance instCoeSort : CoeSort MonadicUVSpaceCat.{u} (Type u) := ⟨MonadicUVSpaceCat.carrier⟩
attribute [coe] MonadicUVSpaceCat.carrier
/-- Coercing `MonadicUVSpaceCat.of X` to `Type u` returns `X`. -/
@[simp] lemma coe_of (X : Type u) [TopologicalSpace X] [MonadicUVSpace X] :
    (of X : Type u) = X := rfl

/-- Bundled morphisms in `MonadicUVSpaceCat`, wrapping `MonadicUVMap`. -/
@[ext] structure Hom (X Y : MonadicUVSpaceCat.{u}) where
  /-- Construct a morphism in `MonadicUVSpaceCat` from a `MonadicUVMap`. -/
  mk ::
  /-- The underlying `MonadicUVMap`. -/
  hom' : MonadicUVMap X Y

/-- `CategoryTheory.LargeCategory` structure on `MonadicUVSpaceCat`. -/
instance instLargeCategory : LargeCategory.{u} MonadicUVSpaceCat.{u} where
  Hom := Hom; id X := ⟨MonadicUVMap.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `CategoryTheory.ConcreteCategory` structure on `MonadicUVSpaceCat` with bundled morphisms
`MonadicUVMap`. -/
instance instConcreteCategory :
    ConcreteCategory MonadicUVSpaceCat.{u} (fun X Y ↦ MonadicUVMap X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩

/-- Extract the underlying `MonadicUVMap` from a morphism in `MonadicUVSpaceCat`. -/
abbrev Hom.hom {X Y : MonadicUVSpaceCat.{u}} (f : X ⟶ Y) : MonadicUVMap X Y :=
  ConcreteCategory.hom (C := MonadicUVSpaceCat.{u}) f

/-- Bundle a `MonadicUVMap` as a morphism between `MonadicUVSpaceCat.of` objects. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [MonadicUVSpace X] [TopologicalSpace Y]
    [MonadicUVSpace Y] (f : MonadicUVMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := MonadicUVSpaceCat.{u}) (X := of X) (Y := of Y) f

/-- Two morphisms in `MonadicUVSpaceCat` are equal if and only if they agree on all points. -/
@[ext] theorem ext {X Y : MonadicUVSpaceCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- The underlying `MonadicUVMap` of the identity morphism `𝟙 X` is `MonadicUVMap.id X`. -/
@[simp] lemma hom_id {X : MonadicUVSpaceCat.{u}} : Hom.hom (𝟙 X) = MonadicUVMap.id X := rfl

/-- The underlying `MonadicUVMap` of a composite `f ≫ g` is `(Hom.hom g).comp (Hom.hom f)`. -/
@[simp] lemma hom_comp {X Y Z : MonadicUVSpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl

/-- Extracting the underlying `MonadicUVMap` of `ofHom f` recovers `f`. -/
@[simp] lemma hom_ofHom {X Y : Type u} [TopologicalSpace X] [MonadicUVSpace X] [TopologicalSpace Y]
    [MonadicUVSpace Y] (f : MonadicUVMap X Y) : Hom.hom (ofHom f) = f := rfl

/-- Construct an isomorphism $X \cong Y$ in `MonadicUVSpaceCat` from a `MonadicRelHomeomorph`. -/
@[simps]
def isoOfMonadicRelHomeomorph {X Y : MonadicUVSpaceCat.{u}} (e : MonadicRelHomeomorph X Y) :
    X ≅ Y where
  hom := ConcreteCategory.ofHom (MonadicUVMap.ofMonadicRelHomeomorph e)
  inv := ConcreteCategory.ofHom (MonadicUVMap.ofMonadicRelHomeomorph e.symm)
  hom_inv_id := Hom.ext (MonadicUVMap.symm_comp_ofMonadicRelHomeomorph e)
  inv_hom_id := Hom.ext (MonadicUVMap.ofMonadicRelHomeomorph_comp_symm e)

/-- Extract a `MonadicRelHomeomorph` from an isomorphism $X \cong Y$ in `MonadicUVSpaceCat`. -/
def monadicRelHomeomorphOfIso {X Y : MonadicUVSpaceCat.{u}} (i : X ≅ Y) :
    MonadicRelHomeomorph X Y where
  toEquiv :=
    { toFun := Hom.hom i.hom
      invFun := Hom.hom i.inv
      left_inv := fun x ↦ congrArg (fun f : X ⟶ X ↦ f x) i.hom_inv_id
      right_inv := fun y ↦ congrArg (fun f : Y ⟶ Y ↦ f y) i.inv_hom_id }
  continuous_toFun := (Hom.hom i.hom).continuous
  continuous_invFun := (Hom.hom i.inv).continuous
  map_rel_iff' {x₁ x₂} :=
    ⟨fun h ↦ by
        have h' := (Hom.hom i.inv).map_rel h
        have hx₁ : Hom.hom i.inv (Hom.hom i.hom x₁) = x₁ :=
          congrArg (fun f : X ⟶ X ↦ f x₁) i.hom_inv_id
        have hx₂ : Hom.hom i.inv (Hom.hom i.hom x₂) = x₂ :=
          congrArg (fun f : X ⟶ X ↦ f x₂) i.hom_inv_id
        rwa [hx₁, hx₂] at h',
      fun h ↦ (Hom.hom i.hom).map_rel h⟩

/-- Evaluating `monadicRelHomeomorphOfIso i` at `x` returns `i.hom x`. -/
@[simp] lemma monadicRelHomeomorphOfIso_apply {X Y : MonadicUVSpaceCat.{u}} (i : X ≅ Y) (x : X) :
    monadicRelHomeomorphOfIso i x = i.hom x := rfl

/-- Evaluating `(monadicRelHomeomorphOfIso i).symm` at `y` returns `i.inv y`. -/
@[simp] lemma monadicRelHomeomorphOfIso_symm_apply {X Y : MonadicUVSpaceCat.{u}} (i : X ≅ Y)
    (y : Y) : (monadicRelHomeomorphOfIso i).symm y = i.inv y := rfl

/-- A morphism $f : X \longrightarrow Y$ in `MonadicUVSpaceCat` is an isomorphism if and only if
its underlying map agrees with a `MonadicRelHomeomorph`. -/
theorem isIso_iff_exists_monadicRelHomeomorph {X Y : MonadicUVSpaceCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ ∃ e : MonadicRelHomeomorph X Y, ∀ x : X, f x = e x := by
  refine ⟨fun _ ↦ ⟨monadicRelHomeomorphOfIso (asIso f), fun _ ↦ rfl⟩, fun ⟨e, he⟩ ↦ ?_⟩
  have hf : f = (isoOfMonadicRelHomeomorph e).hom := ext he
  rw [hf]; exact inferInstance

/-- Forgetful functor from `MonadicUVSpaceCat` ($\mathbf{MUV}$) to `UVSpaceCat` ($\mathbf{UV}$)
forgetting the monadic equivalence relation. -/
@[simps]
def forgetToUVSpaceCat : MonadicUVSpaceCat.{u} ⥤ UVSpaceCat.{u} where
  obj X := UVSpaceCat.of X
  map f := ConcreteCategory.ofHom (Hom.hom f).toUVMap

/-- The forgetful functor `MonadicUVSpaceCat.forgetToUVSpaceCat` is faithful. -/
instance instFaithfulForgetToUVSpaceCat : forgetToUVSpaceCat.{u}.Faithful where
  map_injective h := ext fun x ↦ congrArg (fun g : UVSpaceCat.of _ ⟶ UVSpaceCat.of _ ↦ g x) h

/-- `CategoryTheory.HasForget₂` instance equipping `MonadicUVSpaceCat` with its forgetful functor
to `UVSpaceCat`. -/
instance instHasForgetToUVSpaceCat : HasForget₂ MonadicUVSpaceCat.{u} UVSpaceCat.{u} where
  forget₂ := forgetToUVSpaceCat.{u}

end MonadicUVSpaceCat

end MonadicUVSpaceCategory

section Witnesses

/-- Concrete negative witness directly on `TopologicalSpace.focalFinTwoTopology`: the equivalence
relation merging `none` and `some 0` while isolating `some 1` fails `IsMonadicUVRel`. -/
theorem not_isMonadicUVRel_focalFinTwo :
    let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
    ∃ S : SetRel (Option (Fin 2)) (Option (Fin 2)), S.IsEquiv ∧ ¬ IsMonadicUVRel S := by
  let _ : TopologicalSpace (Option (Fin 2)) := focalFinTwoTopology
  let S : SetRel (Option (Fin 2)) (Option (Fin 2)) := {p | p.1 = some 1 ↔ p.2 = some 1}
  refine ⟨S, SetRel.IsEquiv.of_equivalence
    ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, fun hS ↦ ?_⟩
  have hOpen : IsOpen (S.image {some 0}) :=
    (isCoReg_iff.mp (hS.isCoReg_image ((isCoReg_focalFinTwo_iff _).mpr (Or.inr (Or.inl rfl))))).2.1
  have h1 : some 1 ∈ S.image {some 0} := hOpen ⟨some 0, rfl, by decide⟩ ▸ trivial
  rcases h1 with ⟨x, hx, hx1⟩
  have hx0 : x = some 0 := Set.mem_singleton_iff.mp hx
  subst hx0
  exact absurd (hx1.mpr rfl) (by decide)

/-- Positive non-vacuity witness for `IsMonadicUVRel`: there exists a nontrivial, non-discrete
upper Vietoris space carrying monadic upper Vietoris relations both with distinct unrelated points
(`SetRel.id`) and with distinct related points (`Set.univ`). -/
theorem exists_nontrivial_nonDiscrete_isMonadicUVRel :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : UVSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        (∃ S : SetRel X X, (∃ x y : X, ¬ x ~[S] y) ∧ IsMonadicUVRel S) ∧
        (∃ S : SetRel X X, (∃ x y : X, x ≠ y ∧ x ~[S] y) ∧ IsMonadicUVRel S) := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨X, τ, huv, hnt, hnd, ⟨SetRel.id, ⟨x, y, hxy⟩, isMonadicUVRel_id⟩,
    ⟨Set.univ, ⟨x, y, hxy, trivial⟩, isMonadicUVRel_univ⟩⟩

/-- Negative non-tautology witness for `IsMonadicUVRel`: there exists a nontrivial, non-discrete
upper Vietoris space carrying an equivalence relation `S : SetRel X X` that fails
`IsMonadicUVRel`. -/
theorem exists_nontrivial_nonDiscrete_not_isMonadicUVRel :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : UVSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ ∃ S : SetRel X X, S.IsEquiv ∧ ¬ IsMonadicUVRel S := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, ¬ IsOpen ({x₀} : Set X) := by
    by_contra! hall
    exact hnd (discreteTopology_iff_forall_isOpen.mpr fun W ↦
      isOpen_iff_forall_mem_open.mpr fun x hx ↦ ⟨{x}, Set.singleton_subset_iff.mpr hx, hall x, rfl⟩)
  let S : SetRel X X := {p : X × X | p.1 = x₀ ↔ p.2 = x₀}
  refine ⟨X, τ, huv, hnt, hnd, S, SetRel.IsEquiv.of_equivalence
    ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, fun hS ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, y₀ ≠ x₀ := by
    by_contra! hall
    exact hx₀ ((Set.eq_univ_of_forall fun y ↦ Set.mem_singleton_iff.mpr (hall y)) ▸ isOpen_univ)
  let _ : MonadicUVSpace X := hS.monadicUVSpace
  have hnotRel : ¬ x₀ ~[MonadicUVSpace.rel] y₀ := fun hrel ↦ hy₀ (hrel.mp rfl)
  obtain ⟨U, hU⟩ := not_forall.mp fun h ↦
    hnotRel (MonadicUVSpace.rel_iff_forall_existsOp_mem.mpr h)
  let W : CoReg X := existsOp U
  have hzW : ∀ z : X, z ≠ x₀ → (z ∈ W ↔ y₀ ∈ W) := fun z hz ↦ by
    have hzy : z ~[MonadicUVSpace.rel] y₀ := ⟨fun hzx ↦ absurd hzx hz, fun hyx ↦ absurd hyx hy₀⟩
    simpa only [W, existsOp_idem] using MonadicUVSpace.rel_iff_forall_existsOp_mem.mp hzy U
  by_cases hxW : x₀ ∈ W
  · have hyW : y₀ ∉ W := fun hy ↦ hU (iff_of_true hxW hy)
    have hWeq : (W : Set X) = {x₀} := Set.ext fun z ↦
      ⟨fun hz ↦ Set.mem_singleton_iff.mpr (by by_contra hzx; exact hyW ((hzW z hzx).mp hz)),
        fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hxW⟩
    exact hx₀ (hWeq ▸ W.isOpen)
  · have hyW : y₀ ∈ W := by by_contra hyW; exact hU (iff_of_false hxW hyW)
    have hWeq : (W : Set X) = ({x₀} : Set X)ᶜ := Set.ext fun z ↦
      ⟨fun hz hzx ↦ hxW ((Set.mem_singleton_iff.mp hzx) ▸ hz), fun hzx ↦ (hzW z hzx).mpr hyW⟩
    have hmemWc : ∀ z : X, z ∈ Wᶜ → z = x₀ := fun z hz ↦ by
      rw [← SetLike.mem_coe, CoReg.coe_compl, hWeq, mem_specCompl_iff] at hz
      by_contra hzx; exact hz z specializes_rfl hzx
    have hxWc : x₀ ∈ Wᶜ := by
      by_contra hxnot
      have hWcBot : Wᶜ = (⊥ : CoReg X) := CoReg.ext fun z ↦ by
        simp only [CoReg.notMem_bot, iff_false]; exact fun hz ↦ hxnot (hmemWc z hz ▸ hz)
      have hWTop : W = ⊤ := by rw [← compl_compl W, hWcBot, compl_bot]
      exact hxW (hWTop ▸ CoReg.mem_top x₀)
    have hWceq : ((Wᶜ : CoReg X) : Set X) = {x₀} := Set.ext fun z ↦
      ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hmemWc z hz),
        fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hxWc⟩
    exact hx₀ (hWceq ▸ (Wᶜ).isOpen)

/-- Positive non-vacuity witness for `MonadicUVSpace`: there exists a nontrivial, non-discrete
monadic upper Vietoris space. -/
theorem exists_nontrivial_nonDiscrete_monadicUVSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ Nonempty (MonadicUVSpace X) := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv
  exact ⟨X, τ, hnt, hnd, ⟨isMonadicUVRel_id.monadicUVSpace⟩⟩

/-- Positive non-vacuity witness for `IsMonadicUVMap`: there exists a non-constant map between
nontrivial, non-discrete monadic upper Vietoris spaces satisfying `IsMonadicUVMap`. -/
theorem exists_nontrivial_isMonadicUVMap :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MonadicUVSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        ∃ f : X → X, (∃ x₁ x₂ : X, f x₁ ≠ f x₂) ∧ IsMonadicUVMap f := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv
  let inst : MonadicUVSpace X := isMonadicUVRel_id.monadicUVSpace
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨X, τ, inst, hnt, hnd, _root_.id, ⟨x₁, x₂, hne⟩, IsMonadicUVMap.id⟩

/-- Negative non-tautology witness for `IsMonadicUVMap`: there exist nontrivial, non-discrete
monadic upper Vietoris spaces $X$ and $Y$ and an upper Vietoris map $f : X \to Y$ (`IsUVMap f`)
that fails `IsMonadicUVMap f`. -/
theorem exists_nontrivial_isUVMap_not_isMonadicUVMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : MonadicUVSpace X) (_ : MonadicUVSpace Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ DiscreteTopology X ∧ ¬ DiscreteTopology Y ∧
        ∃ f : X → Y, IsUVMap f ∧ ¬ IsMonadicUVMap f := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv
  let instId : MonadicUVSpace X := isMonadicUVRel_id.monadicUVSpace
  let instUniv : MonadicUVSpace X := isMonadicUVRel_univ.monadicUVSpace
  refine ⟨X, X, τ, τ, instId, instUniv, hnt, hnt, hnd, hnd, _root_.id, IsUVMap.id, fun hmon ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hsep : ∃ U : CoReg X, (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U) := by
    by_contra! hall
    exact hxy ((specializes_iff_coRegFilterAt_le.mpr fun U hyU ↦ (hall U).2 hyU).antisymm
      (specializes_iff_coRegFilterAt_le.mpr fun U hxU ↦ (hall U).1 hxU)).eq
  have hcontra {a b : X} {U : CoReg X} (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hEq := @IsMonadicUVMap.image_preimage X X τ τ instId instUniv _root_.id hmon U
    have hbMem : b ∈ SetRel.id.image (_root_.id ⁻¹' (U : Set X)) := by
      change b ∈ (MonadicUVSpace.rel (X := X) (self := instId)).image (_root_.id ⁻¹' (U : Set X))
      rw [hEq]; exact ⟨a, ha, trivial⟩
    rw [SetRel.image_id] at hbMem; exact hb hbMem
  obtain ⟨U, ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩⟩ := hsep
  exacts [hcontra hxU hyU, hcontra hyU hxU]

end Witnesses
