module

public import PaperLib.Topology.Spectral.MonadicSpace

/-!
# Cylindric Upper Vietoris Spaces, Off-Diagonal Disjointness, and `CylindricUVSpaceCat`

This module develops McDonald's $I$-dimensional diagonal-free and full cylindric upper Vietoris
spaces (`DiagFreeCylindricUVSpace`, `CylindricUVSpace`), the four-way off-diagonal disjointness
equivalence (`DiagFreeCylindricUVSpace.offDiagDisjoint_tfae`), their dual Henkin–Monk–Tarski
cylindric Boolean algebras on `TopologicalSpace.CoReg`, indexed and cylindric relational
homeomorphisms (`IndexedRelHomeomorph`, `CylindricRelHomeomorph`), cylindric upper Vietoris maps
(`IsCylindricUVMap`, `CylindricUVMap`), and the concrete category `CylindricUVSpaceCat`.

## Main declarations

- `DiagFreeCylindricUVSpace`, `monadicUVSpace`, `ext`, `ext_rel`, `instIsEquivRel`, `image_comm`,
  `offDiagDisjoint_tfae`.
- `CylindricUVSpace`, `CylindricUVSpace.ext`, `diagCoReg`, `eq_of_rel_of_mem_diag`,
  `image_diag_inter_disjoint_specCompl_set`, `image_diag_inter_disjoint_compl`.
- `TopologicalSpace.CoReg.instDiagFreeCylindricBooleanAlgebra`, `coe_cylOp`, `mem_cylOp_iff`,
  `coe_univCylOp`, `instCylindricBooleanAlgebra`, `coe_diag`, `mem_diag_iff`.
- `IndexedRelHomeomorph`, `CylindricRelHomeomorph`, `IsCylindricUVMap`, `CylindricUVMap`,
  `CylindricUVMap.coRegCylindricHom`, `CylindricRelHomeomorph.coRegCylindricEquiv`.
- `CylindricUVSpaceCat`, `isoOfCylindricRelHomeomorph`, `cylindricRelHomeomorphOfIso`,
  `isIso_iff_exists_cylindricRelHomeomorph`, `forgetToUVSpaceCat`, `forgetToMonadicUVSpaceCat`,
  `forgetToMonadicUVSpaceCat_comp_forgetToUVSpaceCat`.
- `exists_nontrivial_nonDiscrete_cylindricUVSpace_empty`,
  `exists_nontrivial_nonDiscrete_diagFreeCylindricUVSpace`,
  `exists_nontrivial_nonDiscrete_cylindricUVSpace`, `exists_nontrivial_offDiagDisjoint_and_not`,
  `exists_nontrivial_isCylindricUVMap`, `exists_nontrivial_isUVMap_not_isCylindricUVMap`.

## References

* Joseph McDonald, *Canonical completion and duality for cylindric ortholattices and cylindric
  Boolean algebras*, arXiv:2507.17715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TopologicalSpace
open scoped SetRel

universe u v

/-! ### Diagonal-free and full cylindric upper Vietoris spaces -/

/-- An *$I$-dimensional diagonal-free cylindric upper Vietoris space* (`DiagFreeCylindricUVSpace`)
is an upper Vietoris space $X$ (retained outside the quantifier over $I$ so that $0$-dimensional
spaces over empty index types remain upper Vietoris spaces) equipped with an $I$-indexed family of
pairwise commuting monadic upper Vietoris relations `rel i : SetRel X X`. -/
class DiagFreeCylindricUVSpace (I : Type*) (X : Type*) [TopologicalSpace X] extends
    UVSpace X where
  /-- The $I$-indexed family of equivalence relations $S_i \subseteq X \times X$. -/
  rel : I → SetRel X X
  /-- Each coordinate relation `rel i` satisfies `IsMonadicUVRel`. -/
  isMonadicUVRel : ∀ i : I, IsMonadicUVRel (rel i)
  /-- Pairwise commutation under relational composition: `rel i ○ rel k = rel k ○ rel i`. -/
  rel_comm : ∀ i k : I, rel i ○ rel k = rel k ○ rel i

namespace DiagFreeCylindricUVSpace
variable {I X : Type*} [TopologicalSpace X]
/-- Two `DiagFreeCylindricUVSpace` structures on $X$ agree when their relations agree pointwise. -/
@[ext] theorem ext {inst₁ inst₂ : DiagFreeCylindricUVSpace I X}
    (h : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricUVSpace.rel I X _ inst₁ i] y ↔
        x ~[@DiagFreeCylindricUVSpace.rel I X _ inst₂ i] y) : inst₁ = inst₂ := by
  have hUV : inst₁.toUVSpace = inst₂.toUVSpace := Subsingleton.elim _ _
  have hRel : inst₁.rel = inst₂.rel := funext fun i ↦ Set.ext fun ⟨x, y⟩ ↦ h i x y
  cases inst₁; cases inst₂; cases hUV; cases hRel; rfl

/-- Two `DiagFreeCylindricUVSpace` structures on $X$ agree when their `SetRel` carriers agree. -/
theorem ext_rel {inst₁ inst₂ : DiagFreeCylindricUVSpace I X}
    (h : ∀ i : I, inst₁.rel i = inst₂.rel i) : inst₁ = inst₂ :=
  ext fun i x y ↦ Set.ext_iff.mp (h i) (x, y)

variable [DiagFreeCylindricUVSpace I X]
/-- The $i$-th coordinate `MonadicUVSpace` reduct of a `DiagFreeCylindricUVSpace`, sharing
`toUVSpace` definitionally. -/
@[instance_reducible] def monadicUVSpace (i : I) : MonadicUVSpace X where
  rel := rel i; isMonadicUVRel := isMonadicUVRel i

/-- Each coordinate relation `DiagFreeCylindricUVSpace.rel i` is an equivalence relation. -/
instance instIsEquivRel (i : I) : (rel (I := I) (X := X) i).IsEquiv :=
  (isMonadicUVRel (I := I) (X := X) i).isEquiv

@[simp] lemma rel_refl (i : I) (x : X) : x ~[rel (I := I) i] x := (rel (I := I) (X := X) i).refl x

lemma rel_symm {i : I} {x y : X} (h : x ~[rel (I := I) i] y) : y ~[rel (I := I) i] x :=
  (rel (I := I) (X := X) i).symm h

lemma rel_trans {i : I} {x y z : X} (h₁ : x ~[rel (I := I) i] y) (h₂ : y ~[rel (I := I) i] z) :
    x ~[rel (I := I) i] z := (rel (I := I) (X := X) i).trans h₁ h₂

/-- Relational saturation along `DiagFreeCylindricUVSpace.rel i` preserves `IsCoReg`. -/
theorem isCoReg_image (i : I) {U : Set X} (hU : IsCoReg U) :
    IsCoReg ((rel (I := I) (X := X) i).image U) :=
  (isMonadicUVRel (I := I) (X := X) i).isCoReg_image hU

/-- Pairwise commutation of relational saturation: $S_i[S_k[U]] = S_k[S_i[U]]$. -/
theorem image_comm (i k : I) (U : Set X) :
    (rel (I := I) i).image ((rel (I := I) k).image U) =
      (rel (I := I) k).image ((rel (I := I) i).image U) :=
  SetRel.image_comm_of_comp_comm (rel_comm (I := I) (X := X) i k) U

/-- Four-way off-diagonal disjointness equivalence (`TFAE`) in any $I$-dimensional diagonal-free
cylindric upper Vietoris space $X$ for $i \in I$ and $D \in \mathcal{COREG}(X)$:
1. $S_i[D \cap U] \cap S_i[D \cap U^*] = \emptyset$ for every $U \in \mathcal{COREG}(X)$;
2. $S_i[D \cap U] \cap S_i[D \cap U^*] = \emptyset$ for every subset $U \subseteq X$;
3. $S_i[D \cap U] \cap S_i[D \cap U^c] = \emptyset$ for every subset $U \subseteq X$;
4. for all $x, y \in D$, $x \sim_{S_i} y$ implies $x = y$. -/
theorem offDiagDisjoint_tfae (i : I) (D : CoReg X) :
    [∀ U : CoReg X,
        (rel (I := I) i).image ((D : Set X) ∩ (U : Set X)) ∩
          (rel (I := I) i).image ((D : Set X) ∩ specCompl (U : Set X)) = ∅,
      ∀ U : Set X,
        (rel (I := I) i).image ((D : Set X) ∩ U) ∩
          (rel (I := I) i).image ((D : Set X) ∩ specCompl U) = ∅,
      ∀ U : Set X,
        (rel (I := I) i).image ((D : Set X) ∩ U) ∩
          (rel (I := I) i).image ((D : Set X) ∩ Uᶜ) = ∅,
      ∀ ⦃x y : X⦄, x ∈ D → y ∈ D → x ~[rel (I := I) i] y → x = y].TFAE := by
  tfae_have 4 → 3 := fun hd U ↦ Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz₁, hz₂⟩ ↦ by
    rcases hz₁ with ⟨x, ⟨hxD, hxU⟩, hxz⟩; rcases hz₂ with ⟨y, ⟨hyD, hyU⟩, hyz⟩
    exact hyU (hd hxD hyD (rel_trans hxz (rel_symm hyz)) ▸ hxU)
  tfae_have 3 → 2 := fun hc U ↦ Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz₁, hz₂⟩ ↦ by
    rcases hz₂ with ⟨y, ⟨hyD, hyS⟩, hyz⟩
    exact Set.notMem_empty z (hc U ▸ ⟨hz₁, ⟨y, ⟨hyD, hyS y specializes_rfl⟩, hyz⟩⟩)
  tfae_have 2 → 1 := fun hb U ↦ hb (U : Set X)
  tfae_have 1 → 4 := fun ha x y hxD hyD hxy ↦ by
    have hdir : ∀ ⦃a b : X⦄, a ∈ D → b ∈ D → a ~[rel (I := I) i] b →
        ∀ U : CoReg X, a ∈ U → b ∈ U := by
      intro a b haD hbD hab U haU
      rw [← SetLike.mem_coe, ← U.isSpecRegularOpen, mem_specCompl_iff]
      intro b' hb'b hb'U
      have hWopen : IsOpen ((rel (I := I) i).image ((D : Set X) ∩ (U : Set X))) :=
        (isCoReg_image i (UVSpace.inter_isCoReg D.isCoReg U.isCoReg)).2.1
      exact Set.notMem_empty b' (ha U ▸ ⟨hb'b.mem_open hWopen ⟨a, ⟨haD, haU⟩, hab⟩,
        ⟨b', ⟨hb'b.mem_open D.isOpen hbD, hb'U⟩, rel_refl i b'⟩⟩)
    exact coRegFilterAt_injective (SetLike.ext fun U ↦
      ⟨hdir hxD hyD hxy U, hdir hyD hxD (rel_symm hxy) U⟩)
  tfae_finish
end DiagFreeCylindricUVSpace

open DiagFreeCylindricUVSpace (monadicUVSpace)

/-- An *$I$-dimensional cylindric upper Vietoris space* (`CylindricUVSpace`) expands a
`DiagFreeCylindricUVSpace` by compact specialization-regular open diagonal subsets
`diag i k : Set X` obeying symmetry, self-diagonal universality, off-diagonal transitivity, and
off-diagonal complement disjointness on `CoReg X`. -/
class CylindricUVSpace (I : Type*) (X : Type*) [TopologicalSpace X] extends
    DiagFreeCylindricUVSpace I X where
  /-- Diagonal subsets $\Delta_{i,k} \subseteq X$ for $i, k \in I$. -/
  diag : I → I → Set X
  /-- Every diagonal subset $\Delta_{i,k}$ belongs to `TopologicalSpace.IsCoReg`. -/
  isCoReg_diag : ∀ i k : I, IsCoReg (diag i k)
  /-- Symmetry of diagonals: $\Delta_{i,k} = \Delta_{k,i}$. -/
  diag_symm : ∀ i k : I, diag i k = diag k i
  /-- Self-diagonal identity: $\Delta_{i,i} = X$. -/
  diag_self : ∀ i : I, diag i i = Set.univ
  /-- Off-diagonal transitivity: $S_k[\Delta_{i,k} \cap \Delta_{k,l}] = \Delta_{i,l}$ for
  $i \neq k$ and $l \neq k$. -/
  image_diag_inter_diag : ∀ {i k l : I}, i ≠ k → l ≠ k →
    (rel k).image (diag i k ∩ diag k l) = diag i l
  /-- Off-diagonal complement disjointness on `CoReg X`: for $i \neq k$,
  $S_i[\Delta_{i,k} \cap U] \cap S_i[\Delta_{i,k} \cap U^*] = \emptyset$. -/
  disjoint_image_diag_inter_specCompl : ∀ {i k : I}, i ≠ k → ∀ U : CoReg X,
    (rel i).image (diag i k ∩ (U : Set X)) ∩
      (rel i).image (diag i k ∩ specCompl (U : Set X)) = ∅
attribute [simp, grind =] CylindricUVSpace.diag_self

namespace CylindricUVSpace
variable {I X : Type*} [TopologicalSpace X]
/-- Two `CylindricUVSpace` structures on $X$ agree when `rel` and `diag` agree pointwise. -/
@[ext] theorem ext {inst₁ inst₂ : CylindricUVSpace I X}
    (hrel : ∀ (i : I) (x y : X),
      x ~[@DiagFreeCylindricUVSpace.rel I X _ inst₁.toDiagFreeCylindricUVSpace i] y ↔
        x ~[@DiagFreeCylindricUVSpace.rel I X _ inst₂.toDiagFreeCylindricUVSpace i] y)
    (hdiag : ∀ (i k : I) (x : X),
      x ∈ @CylindricUVSpace.diag I X _ inst₁ i k ↔ x ∈ @CylindricUVSpace.diag I X _ inst₂ i k) :
    inst₁ = inst₂ := by
  have hDF : inst₁.toDiagFreeCylindricUVSpace = inst₂.toDiagFreeCylindricUVSpace :=
    DiagFreeCylindricUVSpace.ext hrel
  have hD : inst₁.diag = inst₂.diag := funext fun i ↦ funext fun k ↦ Set.ext (hdiag i k)
  cases inst₁; cases inst₂; cases hDF; cases hD; rfl

variable [CylindricUVSpace I X]
/-- The bundled `CoReg X` element representing the diagonal subset $\Delta_{i,k}$. -/
def diagCoReg (i k : I) : CoReg X := CoReg.mk (diag (I := I) i k) (isCoReg_diag i k)

lemma diagCoReg_def (i k : I) :
    diagCoReg (I := I) (X := X) i k = CoReg.mk (diag (I := I) i k) (isCoReg_diag i k) := rfl

@[simp, grind =] lemma coe_diagCoReg (i k : I) :
    (diagCoReg (I := I) (X := X) i k : Set X) = diag (I := I) i k := rfl

@[simp, grind =] lemma mem_diagCoReg_iff (i k : I) {x : X} :
    x ∈ diagCoReg (I := I) (X := X) i k ↔ x ∈ diag (I := I) i k := Iff.rfl

/-- For $i \neq k$, any two $S_i$-related points belonging to $\Delta_{i,k}$ are equal. -/
theorem eq_of_rel_of_mem_diag {i k : I} (hik : i ≠ k) {x y : X}
    (hx : x ∈ diag (I := I) i k) (hy : y ∈ diag (I := I) i k)
    (hxy : x ~[DiagFreeCylindricUVSpace.rel (I := I) i] y) : x = y := by
  have h := (DiagFreeCylindricUVSpace.offDiagDisjoint_tfae i (diagCoReg (X := X) i k)).out 1 4
  exact h.mp (disjoint_image_diag_inter_specCompl hik) hx hy hxy

/-- Unconditional off-diagonal `specCompl` disjointness for any $U \subseteq X$ ($i \neq k$). -/
theorem image_diag_inter_disjoint_specCompl_set {i k : I} (hik : i ≠ k) (U : Set X) :
    (DiagFreeCylindricUVSpace.rel (I := I) i).image (diag (I := I) i k ∩ U) ∩
      (DiagFreeCylindricUVSpace.rel (I := I) i).image (diag (I := I) i k ∩ specCompl U) = ∅ := by
  have h := (DiagFreeCylindricUVSpace.offDiagDisjoint_tfae i (diagCoReg (X := X) i k)).out 1 2
  exact h.mp (disjoint_image_diag_inter_specCompl hik) U

/-- Unconditional off-diagonal set-complement disjointness for any $U \subseteq X$ ($i \neq k$). -/
theorem image_diag_inter_disjoint_compl {i k : I} (hik : i ≠ k) (U : Set X) :
    (DiagFreeCylindricUVSpace.rel (I := I) i).image (diag (I := I) i k ∩ U) ∩
      (DiagFreeCylindricUVSpace.rel (I := I) i).image (diag (I := I) i k ∩ Uᶜ) = ∅ := by
  have h := (DiagFreeCylindricUVSpace.offDiagDisjoint_tfae i (diagCoReg (X := X) i k)).out 1 3
  exact h.mp (disjoint_image_diag_inter_specCompl hik) U
end CylindricUVSpace

/-! ### Dual cylindric Boolean algebras on `TopologicalSpace.CoReg` -/
namespace TopologicalSpace.CoReg
section DiagFreeCylindricAlgebra
variable {I X : Type*} [TopologicalSpace X] [DiagFreeCylindricUVSpace I X]
/-- Dual `DiagFreeCylindricBooleanAlgebra` on `CoReg X` extending `CoReg.instBooleanAlgebra`
definitionally, with $\exists_i(U) = S_i[U]$. -/
instance instDiagFreeCylindricBooleanAlgebra : DiagFreeCylindricBooleanAlgebra I (CoReg X) :=
  DiagFreeCylindricBooleanAlgebra.ofIsMonadicQuantifier
    (fun i U ↦ @CoReg.monadicQuantifier X _ (monadicUVSpace i) U)
    (fun i ↦ @CoReg.isMonadicQuantifier_monadicQuantifier X _ (monadicUVSpace i))
    (fun i k U ↦ SetLike.ext' (DiagFreeCylindricUVSpace.image_comm i k (U : Set X)))

/-- Coercing `cylOp i U` in `CoReg X` to `Set X` gives relational saturation along `rel i`. -/
@[simp, grind =] theorem coe_cylOp (i : I) (U : CoReg X) :
    ((cylOp i U : CoReg X) : Set X) =
      (DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image (U : Set X) := rfl

@[simp, grind =] lemma mem_cylOp_iff (i : I) {U : CoReg X} {y : X} :
    y ∈ cylOp i U ↔ ∃ x ∈ U, x ~[DiagFreeCylindricUVSpace.rel (I := I) i] y := by
  rw [← SetLike.mem_coe, coe_cylOp, SetRel.mem_image]; simp only [SetLike.mem_coe]

/-- Coercing `univCylOp i U` in `CoReg X` to `Set X` yields $(S_i[U^*])^*$. -/
@[simp, grind =] theorem coe_univCylOp (i : I) (U : CoReg X) :
    ((univCylOp i U : CoReg X) : Set X) =
      specCompl ((DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image
        (specCompl (U : Set X))) := by
  rw [univCylOp_def, coe_compl, coe_cylOp, coe_compl]
end DiagFreeCylindricAlgebra

section CylindricAlgebra
variable {I X : Type*} [TopologicalSpace X] [CylindricUVSpace I X]
/-- Dual `CylindricBooleanAlgebra` on `CoReg X` extending `instDiagFreeCylindricBooleanAlgebra`
definitionally, with $\delta_{i,k} = \Delta_{i,k}$. -/
instance instCylindricBooleanAlgebra : CylindricBooleanAlgebra I (CoReg X) where
  __ := instDiagFreeCylindricBooleanAlgebra (I := I) (X := X)
  diag i k := CylindricUVSpace.diagCoReg (I := I) (X := X) i k
  diag_symm i k := SetLike.ext' (CylindricUVSpace.diag_symm i k)
  diag_self i := SetLike.ext' (CylindricUVSpace.diag_self i)
  cylOp_diag_inf_diag hik hlk := SetLike.ext' (CylindricUVSpace.image_diag_inter_diag hik hlk)
  cylOp_diag_inf_inf_cylOp_diag_inf_compl hik U := SetLike.ext' <| by
    simpa only [coe_inf, coe_cylOp, coe_compl, coe_bot, CylindricUVSpace.coe_diagCoReg] using
      CylindricUVSpace.disjoint_image_diag_inter_specCompl (X := X) hik U

/-- Coercing `diag i k` in `CoReg X` to `Set X` yields `CylindricUVSpace.diag i k`. -/
@[simp, grind =] theorem coe_diag (i k : I) :
    ((CylindricBooleanAlgebra.diag (B := CoReg X) i k : CoReg X) : Set X) =
      CylindricUVSpace.diag (I := I) (X := X) i k := rfl

@[simp, grind =] lemma mem_diag_iff (i k : I) {x : X} :
    x ∈ (CylindricBooleanAlgebra.diag (B := CoReg X) i k : CoReg X) ↔
      x ∈ CylindricUVSpace.diag (I := I) (X := X) i k := Iff.rfl
end CylindricAlgebra
end TopologicalSpace.CoReg

/-! ### Indexed and cylindric relational homeomorphisms and cylindric upper Vietoris maps -/

/-- An *indexed relational homeomorphism* (`IndexedRelHomeomorph`) between $I$-dimensional
diagonal-free cylindric upper Vietoris spaces $X$ and $Y$ is a homeomorphism $e : X \simeq_t Y$
preserving and reflecting `DiagFreeCylindricUVSpace.rel i` for every $i \in I$. -/
structure IndexedRelHomeomorph (I X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [DiagFreeCylindricUVSpace I X] [DiagFreeCylindricUVSpace I Y] extends X ≃ₜ Y where
  /-- The forward map preserves and reflects `DiagFreeCylindricUVSpace.rel i`. -/
  map_rel_iff' : ∀ {i : I} {x₁ x₂ : X},
    toFun x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] toFun x₂ ↔
      x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂

/-- The underlying `Homeomorph` ($X \simeq_t Y$) of an `IndexedRelHomeomorph`. -/
add_decl_doc IndexedRelHomeomorph.toHomeomorph

namespace IndexedRelHomeomorph

variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [DiagFreeCylindricUVSpace I X] [DiagFreeCylindricUVSpace I Y] [DiagFreeCylindricUVSpace I Z]

/-- `EquivLike` instance for bundled indexed relational homeomorphisms. -/
instance instEquivLike : EquivLike (IndexedRelHomeomorph I X Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    have hH : e₁.toHomeomorph = e₂.toHomeomorph := Homeomorph.ext (congrFun h₁)
    cases e₁; cases e₂; cases hH; rfl

/-- `HomeomorphClass` instance for bundled indexed relational homeomorphisms. -/
instance instHomeomorphClass : HomeomorphClass (IndexedRelHomeomorph I X Y) X Y where
  map_continuous e := e.toHomeomorph.continuous_toFun
  inv_continuous e := e.toHomeomorph.continuous_invFun

/-- Pointwise extensionality for `IndexedRelHomeomorph`. -/
@[ext] theorem ext {e₁ e₂ : IndexedRelHomeomorph I X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (I X) in
/-- Identity indexed relational homeomorphism on $X$. -/
def refl : IndexedRelHomeomorph I X X :=
  { toHomeomorph := Homeomorph.refl X, map_rel_iff' := Iff.rfl }

lemma refl_def : refl I X = { toHomeomorph := Homeomorph.refl X, map_rel_iff' := Iff.rfl } := rfl

@[simp] lemma refl_apply (x : X) : refl I X x = x := rfl

@[simp] lemma toHomeomorph_refl : (refl I X).toHomeomorph = Homeomorph.refl X := rfl

section Operations

variable (e : IndexedRelHomeomorph I X Y)

@[simp] lemma coe_toHomeomorph : (e.toHomeomorph : X → Y) = e := rfl

@[simp] lemma toHomeomorph_apply (x : X) : e.toHomeomorph x = e x := rfl

/-- Every `IndexedRelHomeomorph` is continuous. -/
theorem continuous : Continuous e := e.toHomeomorph.continuous

@[simp, grind =] lemma map_rel_iff {i : I} {x₁ x₂ : X} :
    e x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] e x₂ ↔
      x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂ := e.map_rel_iff'

/-- Project an `IndexedRelHomeomorph` to a `MonadicRelHomeomorph` on coordinate $i$. -/
def toMonadicRelHomeomorph (i : I) :
    @MonadicRelHomeomorph X Y _ _ (monadicUVSpace i) (monadicUVSpace i) :=
  @MonadicRelHomeomorph.mk X Y _ _ (monadicUVSpace i) (monadicUVSpace i) e.toHomeomorph
    (fun {x₁ x₂} ↦ e.map_rel_iff' (i := i) (x₁ := x₁) (x₂ := x₂))

@[simp] lemma coe_toMonadicRelHomeomorph (i : I) : (e.toMonadicRelHomeomorph i : X → Y) = e := rfl

@[simp] lemma toMonadicRelHomeomorph_apply (i : I) (x : X) : e.toMonadicRelHomeomorph i x = e x :=
  rfl

/-- Inverse of an indexed relational homeomorphism. -/
def symm : IndexedRelHomeomorph I Y X where
  toHomeomorph := e.toHomeomorph.symm
  map_rel_iff' {i y₁ y₂} := by
    have h₁ : e.toFun (e.toHomeomorph.symm.toFun y₁) = y₁ := e.right_inv y₁
    have h₂ : e.toFun (e.toHomeomorph.symm.toFun y₂) = y₂ := e.right_inv y₂
    rw [← e.map_rel_iff' (i := i), h₁, h₂]

@[simp] lemma apply_symm_apply (y : Y) : e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

@[simp] lemma symm_apply_apply (x : X) : e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

@[simp] lemma symm_symm : e.symm.symm = e := rfl

@[simp] lemma symm_refl : (refl I X).symm = refl I X := rfl

@[simp] lemma toHomeomorph_symm : e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

/-- Composition of indexed relational homeomorphisms. -/
def trans (e₁ : IndexedRelHomeomorph I X Y) (e₂ : IndexedRelHomeomorph I Y Z) :
    IndexedRelHomeomorph I X Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  map_rel_iff' := e₂.map_rel_iff.trans e₁.map_rel_iff

@[simp] lemma trans_apply (e₂ : IndexedRelHomeomorph I Y Z) (x : X) : e.trans e₂ x = e₂ (e x) := rfl

@[simp] lemma toHomeomorph_trans (e₂ : IndexedRelHomeomorph I Y Z) :
    (e.trans e₂).toHomeomorph = e.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp] lemma symm_trans_apply (e₂ : IndexedRelHomeomorph I Y Z) (z : Z) :
    (e.trans e₂).symm z = e.symm (e₂.symm z) := rfl

@[simp] lemma refl_trans : (refl I X).trans e = e := ext fun _ ↦ rfl

@[simp] lemma trans_refl : e.trans (refl I Y) = e := ext fun _ ↦ rfl

@[simp] lemma self_trans_symm : e.trans e.symm = refl I X := ext e.symm_apply_apply

@[simp] lemma symm_trans_self : e.symm.trans e = refl I Y := ext e.apply_symm_apply
end Operations
end IndexedRelHomeomorph

/-- A *cylindric relational homeomorphism* (`CylindricRelHomeomorph`) between $I$-dimensional
cylindric upper Vietoris spaces $X$ and $Y$ is an `IndexedRelHomeomorph` preserving and reflecting
every diagonal subset `CylindricUVSpace.diag i k`. -/
structure CylindricRelHomeomorph (I X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CylindricUVSpace I X] [CylindricUVSpace I Y] extends IndexedRelHomeomorph I X Y where
  /-- The forward map preserves and reflects `CylindricUVSpace.diag i k`. -/
  map_diag_iff' : ∀ {i k : I} {x : X},
    toFun x ∈ CylindricUVSpace.diag (I := I) i k ↔ x ∈ CylindricUVSpace.diag (I := I) i k
/-- The underlying `IndexedRelHomeomorph` of a `CylindricRelHomeomorph`. -/
add_decl_doc CylindricRelHomeomorph.toIndexedRelHomeomorph

namespace CylindricRelHomeomorph
variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CylindricUVSpace I X] [CylindricUVSpace I Y] [CylindricUVSpace I Z]
/-- `EquivLike` instance for bundled cylindric relational homeomorphisms. -/
instance instEquivLike : EquivLike (CylindricRelHomeomorph I X Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    have hI : e₁.toIndexedRelHomeomorph = e₂.toIndexedRelHomeomorph :=
      IndexedRelHomeomorph.ext (congrFun h₁)
    cases e₁; cases e₂; cases hI; rfl

/-- `HomeomorphClass` instance for bundled cylindric relational homeomorphisms. -/
instance instHomeomorphClass : HomeomorphClass (CylindricRelHomeomorph I X Y) X Y where
  map_continuous e := e.toHomeomorph.continuous_toFun
  inv_continuous e := e.toHomeomorph.continuous_invFun

/-- Pointwise extensionality for `CylindricRelHomeomorph`. -/
@[ext] theorem ext {e₁ e₂ : CylindricRelHomeomorph I X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (I X) in
/-- Identity cylindric relational homeomorphism on $X$. -/
def refl : CylindricRelHomeomorph I X X :=
  { toIndexedRelHomeomorph := IndexedRelHomeomorph.refl I X, map_diag_iff' := Iff.rfl }

lemma refl_def : refl I X =
    { toIndexedRelHomeomorph := IndexedRelHomeomorph.refl I X, map_diag_iff' := Iff.rfl } := rfl

@[simp] lemma refl_apply (x : X) : refl I X x = x := rfl

@[simp] lemma toIndexedRelHomeomorph_refl :
    (refl I X).toIndexedRelHomeomorph = IndexedRelHomeomorph.refl I X := rfl
section Operations
variable (e : CylindricRelHomeomorph I X Y)
@[simp] lemma coe_toIndexedRelHomeomorph : (e.toIndexedRelHomeomorph : X → Y) = e := rfl

@[simp] lemma toIndexedRelHomeomorph_apply (x : X) : e.toIndexedRelHomeomorph x = e x := rfl

/-- Every `CylindricRelHomeomorph` is continuous. -/
theorem continuous : Continuous e := e.toHomeomorph.continuous

@[simp, grind =] lemma map_rel_iff {i : I} {x₁ x₂ : X} :
    e x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] e x₂ ↔
      x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂ := e.map_rel_iff'

@[simp, grind =] lemma map_diag_iff {i k : I} {x : X} :
    e x ∈ CylindricUVSpace.diag (I := I) i k ↔ x ∈ CylindricUVSpace.diag (I := I) i k :=
  e.map_diag_iff'

/-- Inverse of a cylindric relational homeomorphism. -/
def symm : CylindricRelHomeomorph I Y X where
  toIndexedRelHomeomorph := e.toIndexedRelHomeomorph.symm
  map_diag_iff' {i k y} :=
    (e.map_diag_iff' (i := i) (k := k) (x := e.invFun y)).symm.trans (by rw [e.right_inv y])

@[simp] lemma apply_symm_apply (y : Y) : e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

@[simp] lemma symm_apply_apply (x : X) : e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

@[simp] lemma symm_symm : e.symm.symm = e := rfl

@[simp] lemma symm_refl : (refl I X).symm = refl I X := rfl

@[simp] lemma toIndexedRelHomeomorph_symm :
    e.symm.toIndexedRelHomeomorph = e.toIndexedRelHomeomorph.symm := rfl

/-- Composition of cylindric relational homeomorphisms. -/
def trans (e₁ : CylindricRelHomeomorph I X Y) (e₂ : CylindricRelHomeomorph I Y Z) :
    CylindricRelHomeomorph I X Z where
  toIndexedRelHomeomorph := e₁.toIndexedRelHomeomorph.trans e₂.toIndexedRelHomeomorph
  map_diag_iff' := e₂.map_diag_iff.trans e₁.map_diag_iff

@[simp] lemma trans_apply (e₂ : CylindricRelHomeomorph I Y Z) (x : X) : e.trans e₂ x = e₂ (e x) :=
  rfl

@[simp] lemma toIndexedRelHomeomorph_trans (e₂ : CylindricRelHomeomorph I Y Z) :
    (e.trans e₂).toIndexedRelHomeomorph =
      e.toIndexedRelHomeomorph.trans e₂.toIndexedRelHomeomorph := rfl

@[simp] lemma symm_trans_apply (e₂ : CylindricRelHomeomorph I Y Z) (z : Z) :
    (e.trans e₂).symm z = e.symm (e₂.symm z) := rfl

@[simp] lemma refl_trans : (refl I X).trans e = e := ext fun _ ↦ rfl

@[simp] lemma trans_refl : e.trans (refl I Y) = e := ext fun _ ↦ rfl

@[simp] lemma self_trans_symm : e.trans e.symm = refl I X := ext e.symm_apply_apply

@[simp] lemma symm_trans_self : e.symm.trans e = refl I Y := ext e.apply_symm_apply
end Operations
end CylindricRelHomeomorph

/-- A map $f : X \to Y$ between $I$-dimensional cylindric upper Vietoris spaces is a
*cylindric upper Vietoris map* (`IsCylindricUVMap I f`) if $f$ satisfies `IsUVMap`, preimage under
$f$ commutes with `SetRel.image` along `DiagFreeCylindricUVSpace.rel i` on every
$U \in \mathcal{COREG}(Y)$, and $f^{-1}(\Delta^Y_{i,k}) = \Delta^X_{i,k}$ for all $i, k \in I$. -/
def IsCylindricUVMap (I : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CylindricUVSpace I X] [CylindricUVSpace I Y] (f : X → Y) : Prop :=
  IsUVMap f ∧
    (∀ (i : I) (U : CoReg Y),
      (DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image (f ⁻¹' (U : Set Y)) =
        f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := I) (X := Y) i).image (U : Set Y)) ∧
    ∀ i k : I, f ⁻¹' CylindricUVSpace.diag (I := I) (X := Y) i k =
      CylindricUVSpace.diag (I := I) (X := X) i k

@[grind =] lemma isCylindricUVMap_iff (I : Type*) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CylindricUVSpace I X] [CylindricUVSpace I Y] {f : X → Y} :
    IsCylindricUVMap I f ↔
      IsUVMap f ∧
        (∀ (i : I) (U : CoReg Y),
          (DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image (f ⁻¹' (U : Set Y)) =
            f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := I) (X := Y) i).image (U : Set Y)) ∧
        ∀ i k : I, f ⁻¹' CylindricUVSpace.diag (I := I) (X := Y) i k =
          CylindricUVSpace.diag (I := I) (X := X) i k := Iff.rfl

namespace IsCylindricUVMap
variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CylindricUVSpace I X] [CylindricUVSpace I Y] [CylindricUVSpace I Z]

/-- Every cylindric upper Vietoris map is an upper Vietoris map (`IsUVMap`). -/
theorem isUVMap {f : X → Y} (hf : IsCylindricUVMap I f) : IsUVMap f := hf.1

/-- Preimage under a cylindric upper Vietoris map commutes with `SetRel.image` on `CoReg Y`. -/
theorem image_preimage {f : X → Y} (hf : IsCylindricUVMap I f) (i : I) (U : CoReg Y) :
    (DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image (f ⁻¹' (U : Set Y)) =
      f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := I) (X := Y) i).image (U : Set Y) := hf.2.1 i U

/-- Preimage under a cylindric upper Vietoris map pulls back each diagonal subset. -/
theorem preimage_diag {f : X → Y} (hf : IsCylindricUVMap I f) (i k : I) :
    f ⁻¹' CylindricUVSpace.diag (I := I) (X := Y) i k =
      CylindricUVSpace.diag (I := I) (X := X) i k := hf.2.2 i k

/-- On each coordinate $i \in I$, a cylindric upper Vietoris map is a `MonadicUVSpace` map. -/
theorem isMonadicUVMap {f : X → Y} (hf : IsCylindricUVMap I f) (i : I) :
    @IsMonadicUVMap X Y _ _ (monadicUVSpace i) (monadicUVSpace i) f :=
  ⟨hf.isUVMap, hf.image_preimage i⟩

/-- Every cylindric upper Vietoris map is continuous. -/
theorem continuous {f : X → Y} (hf : IsCylindricUVMap I f) : Continuous f := hf.isUVMap.continuous

/-- Every cylindric upper Vietoris map is a spectral map. -/
theorem isSpectralMap {f : X → Y} (hf : IsCylindricUVMap I f) : IsSpectralMap f :=
  hf.isUVMap.isSpectralMap

/-- The identity map on any `CylindricUVSpace I X` satisfies `IsCylindricUVMap`. -/
theorem id : IsCylindricUVMap I (_root_.id : X → X) := ⟨IsUVMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of cylindric upper Vietoris maps satisfies `IsCylindricUVMap`. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : IsCylindricUVMap I g) (hf : IsCylindricUVMap I f) :
    IsCylindricUVMap I (g ∘ f) := by
  refine ⟨hg.isUVMap.comp hf.isUVMap, fun i U ↦ ?_, fun i k ↦ ?_⟩
  · let _ : MonadicUVSpace X := monadicUVSpace (I := I) i
    let _ : MonadicUVSpace Y := monadicUVSpace (I := I) i
    let _ : MonadicUVSpace Z := monadicUVSpace (I := I) i
    exact ((hg.isMonadicUVMap i).comp (hf.isMonadicUVMap i)).image_preimage U
  · rw [Set.preimage_comp, hg.preimage_diag i k, hf.preimage_diag i k]

/-- Every cylindric relational homeomorphism $e : X \to Y$ satisfies `IsCylindricUVMap`. -/
theorem ofCylindricRelHomeomorph (e : CylindricRelHomeomorph I X Y) : IsCylindricUVMap I e :=
  ⟨IsUVMap.ofHomeomorph e.toHomeomorph, fun i U ↦ by
      let _ : MonadicUVSpace X := monadicUVSpace (I := I) i
      let _ : MonadicUVSpace Y := monadicUVSpace (I := I) i
      exact (IsMonadicUVMap.ofMonadicRelHomeomorph
        (e.toIndexedRelHomeomorph.toMonadicRelHomeomorph i)).image_preimage U,
    fun _ _ ↦ Set.ext fun _ ↦ e.map_diag_iff⟩

/-- Every cylindric upper Vietoris map preserves `DiagFreeCylindricUVSpace.rel i`. -/
theorem map_rel {f : X → Y} (hf : IsCylindricUVMap I f) {i : I} {x₁ x₂ : X}
    (hxy : x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂) :
    f x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] f x₂ :=
  @IsMonadicUVMap.map_rel X Y _ _ (monadicUVSpace i) (monadicUVSpace i) f
    (hf.isMonadicUVMap i) x₁ x₂ hxy

/-- Pointwise diagonal preservation and reflection for a cylindric upper Vietoris map. -/
theorem mem_diag_iff {f : X → Y} (hf : IsCylindricUVMap I f) {i k : I} {x : X} :
    f x ∈ CylindricUVSpace.diag (I := I) i k ↔ x ∈ CylindricUVSpace.diag (I := I) i k :=
  Set.ext_iff.mp (hf.preimage_diag i k) x

end IsCylindricUVMap

/-- Bundled cylindric upper Vietoris maps (`CylindricUVMap I X Y`) between $I$-dimensional
cylindric upper Vietoris spaces $X$ and $Y$. -/
def CylindricUVMap (I X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CylindricUVSpace I X] [CylindricUVSpace I Y] : Type _ :=
  {f : X → Y // IsCylindricUVMap I f}

namespace CylindricUVMap

variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CylindricUVSpace I X] [CylindricUVSpace I Y] [CylindricUVSpace I Z]

/-- `FunLike` instance for bundled cylindric upper Vietoris maps. -/
instance instFunLike : FunLike (CylindricUVMap I X Y) X Y where
  coe f := f.val; coe_injective _ _ h := Subtype.ext h

/-- Construct a bundled `CylindricUVMap` from $f : X \to Y$ and `IsCylindricUVMap I f`. -/
def mk (f : X → Y) (hf : IsCylindricUVMap I f) : CylindricUVMap I X Y := ⟨f, hf⟩

lemma mk_def (f : X → Y) (hf : IsCylindricUVMap I f) : mk f hf = ⟨f, hf⟩ := rfl

/-- Pointwise extensionality for `CylindricUVMap`. -/
@[ext] theorem ext {f g : CylindricUVMap I X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma coe_mk (f : X → Y) (hf : IsCylindricUVMap I f) : (mk f hf : X → Y) = f := rfl

@[simp, grind =] lemma mk_apply (f : X → Y) (hf : IsCylindricUVMap I f) (x : X) :
    mk f hf x = f x := rfl

variable (I X) in
/-- Identity cylindric upper Vietoris map on $X$. -/
def id : CylindricUVMap I X X := mk _root_.id IsCylindricUVMap.id

lemma id_def : CylindricUVMap.id I X = mk _root_.id IsCylindricUVMap.id := rfl

@[simp] lemma id_apply (x : X) : CylindricUVMap.id I X x = x := rfl

/-- View a `CylindricRelHomeomorph` as a bundled `CylindricUVMap`. -/
def ofCylindricRelHomeomorph (e : CylindricRelHomeomorph I X Y) : CylindricUVMap I X Y :=
  mk e (IsCylindricUVMap.ofCylindricRelHomeomorph e)

lemma ofCylindricRelHomeomorph_def (e : CylindricRelHomeomorph I X Y) :
    ofCylindricRelHomeomorph e = mk e (IsCylindricUVMap.ofCylindricRelHomeomorph e) := rfl

@[simp] lemma ofCylindricRelHomeomorph_apply (e : CylindricRelHomeomorph I X Y) (x : X) :
    ofCylindricRelHomeomorph e x = e x := rfl

@[simp] lemma ofCylindricRelHomeomorph_refl :
    ofCylindricRelHomeomorph (CylindricRelHomeomorph.refl I X) = CylindricUVMap.id I X :=
  ext fun _ ↦ rfl

section Operations

variable (f : CylindricUVMap I X Y)

/-- Every bundled `CylindricUVMap` satisfies `IsCylindricUVMap`. -/
theorem isCylindricUVMap : IsCylindricUVMap I f := f.property

/-- Every bundled `CylindricUVMap` satisfies `IsUVMap`. -/
theorem isUVMap : IsUVMap f := f.isCylindricUVMap.isUVMap

/-- Every bundled `CylindricUVMap` is continuous. -/
theorem continuous : Continuous f := f.isCylindricUVMap.continuous

/-- Forget the cylindric conditions to obtain the underlying `UVMap X Y`. -/
def toUVMap : UVMap X Y := UVMap.mk f f.isUVMap

lemma toUVMap_def : f.toUVMap = UVMap.mk f f.isUVMap := rfl

@[simp] lemma coe_toUVMap : (f.toUVMap : X → Y) = f := rfl

@[simp] lemma toUVMap_apply (x : X) : f.toUVMap x = f x := rfl

@[simp] lemma toUVMap_id : (CylindricUVMap.id I X).toUVMap = UVMap.id X := UVMap.ext fun _ ↦ rfl

/-- Project a `CylindricUVMap` to a `MonadicUVMap` on coordinate $i$. -/
def toMonadicUVMap (i : I) : @MonadicUVMap X Y _ _ (monadicUVSpace i) (monadicUVSpace i) :=
  @MonadicUVMap.mk X Y _ _ (monadicUVSpace i) (monadicUVSpace i) f
    (f.isCylindricUVMap.isMonadicUVMap i)

lemma toMonadicUVMap_def (i : I) :
    f.toMonadicUVMap i = @MonadicUVMap.mk X Y _ _ (monadicUVSpace i) (monadicUVSpace i) f
      (f.isCylindricUVMap.isMonadicUVMap i) := rfl

@[simp] lemma coe_toMonadicUVMap (i : I) : (f.toMonadicUVMap i : X → Y) = f := rfl

@[simp] lemma toMonadicUVMap_apply (i : I) (x : X) : f.toMonadicUVMap i x = f x := rfl

@[simp] lemma toMonadicUVMap_id (i : I) :
    (CylindricUVMap.id I X).toMonadicUVMap i = @MonadicUVMap.id X _ (monadicUVSpace i) := by
  let _ : MonadicUVSpace X := monadicUVSpace (I := I) i; exact MonadicUVMap.ext fun _ ↦ rfl

/-- Preimage under a bundled `CylindricUVMap` commutes with `SetRel.image` on `CoReg Y`. -/
theorem image_preimage (i : I) (U : CoReg Y) :
    (DiagFreeCylindricUVSpace.rel (I := I) (X := X) i).image (f ⁻¹' (U : Set Y)) =
      f ⁻¹' (DiagFreeCylindricUVSpace.rel (I := I) (X := Y) i).image (U : Set Y) :=
  f.isCylindricUVMap.image_preimage i U

/-- Preimage under a bundled `CylindricUVMap` pulls back `CylindricUVSpace.diag i k`. -/
theorem preimage_diag (i k : I) :
    f ⁻¹' CylindricUVSpace.diag (I := I) (X := Y) i k =
      CylindricUVSpace.diag (I := I) (X := X) i k := f.isCylindricUVMap.preimage_diag i k

/-- Every bundled `CylindricUVMap` preserves `DiagFreeCylindricUVSpace.rel i`. -/
theorem map_rel {i : I} {x₁ x₂ : X}
    (hxy : x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] x₂) :
    f x₁ ~[DiagFreeCylindricUVSpace.rel (I := I) i] f x₂ := f.isCylindricUVMap.map_rel hxy

@[simp, grind =] lemma mem_diag_iff {i k : I} {x : X} :
    f x ∈ CylindricUVSpace.diag (I := I) i k ↔ x ∈ CylindricUVSpace.diag (I := I) i k :=
  f.isCylindricUVMap.mem_diag_iff

/-- Contravariant cylindric Boolean algebra homomorphism
$f^{-1} : \mathcal{COREG}(Y) \to \mathcal{COREG}(X)$ induced by a `CylindricUVMap`. -/
def coRegCylindricHom : CylindricBooleanHom I (CoReg Y) (CoReg X) where
  toBoundedLatticeHom := f.toUVMap.coRegHom
  map_cylOp' i U := SetLike.ext' <| by
    change ((f.toUVMap.coRegHom (cylOp i U) : CoReg X) : Set X) =
      ((cylOp i (f.toUVMap.coRegHom U) : CoReg X) : Set X)
    rw [UVMap.coe_coRegHom_apply, CoReg.coe_cylOp, CoReg.coe_cylOp,
      UVMap.coe_coRegHom_apply, coe_toUVMap, f.image_preimage i U]
  map_diag' i k := SetLike.ext' <| by
    change ((f.toUVMap.coRegHom (CylindricBooleanAlgebra.diag i k) : CoReg X) : Set X) =
      ((CylindricBooleanAlgebra.diag i k : CoReg X) : Set X)
    rw [UVMap.coe_coRegHom_apply, CoReg.coe_diag, CoReg.coe_diag, coe_toUVMap, f.preimage_diag i k]

@[simp] lemma toBoundedLatticeHom_coRegCylindricHom :
    f.coRegCylindricHom.toBoundedLatticeHom = f.toUVMap.coRegHom := rfl

@[simp] lemma coe_coRegCylindricHom (U : CoReg Y) : (f.coRegCylindricHom U : Set X) = f ⁻¹' U := by
  rw [← CylindricBooleanHom.toBoundedLatticeHom_apply, toBoundedLatticeHom_coRegCylindricHom,
    UVMap.coe_coRegHom_apply, coe_toUVMap]

@[simp, grind =] lemma mem_coRegCylindricHom_iff (U : CoReg Y) (x : X) :
    x ∈ f.coRegCylindricHom U ↔ f x ∈ U := by
  rw [← SetLike.mem_coe, coe_coRegCylindricHom, Set.mem_preimage, SetLike.mem_coe]

/-- `CylindricUVMap.coRegCylindricHom` sends `CylindricUVMap.id` to `CylindricBooleanHom.id`. -/
@[simp] theorem coRegCylindricHom_id :
    (CylindricUVMap.id I X).coRegCylindricHom = CylindricBooleanHom.id I (CoReg X) :=
  CylindricBooleanHom.ext fun U ↦ CoReg.ext fun x ↦ by simp
end Operations

section Composition
variable (g : CylindricUVMap I Y Z) (f : CylindricUVMap I X Y)
/-- Composition of bundled cylindric upper Vietoris maps. -/
def comp : CylindricUVMap I X Z := mk (g ∘ f) (g.isCylindricUVMap.comp f.isCylindricUVMap)

lemma comp_def : g.comp f = mk (g ∘ f) (g.isCylindricUVMap.comp f.isCylindricUVMap) := rfl

@[simp] lemma comp_apply (x : X) : g.comp f x = g (f x) := rfl

@[simp] lemma toUVMap_comp : (g.comp f).toUVMap = g.toUVMap.comp f.toUVMap := UVMap.ext fun _ ↦ rfl

@[simp] lemma toMonadicUVMap_comp (i : I) :
    (g.comp f).toMonadicUVMap i = @MonadicUVMap.comp X Y Z _ _ _ (monadicUVSpace i)
      (monadicUVSpace i) (monadicUVSpace i) (g.toMonadicUVMap i) (f.toMonadicUVMap i) := by
  let _ : MonadicUVSpace X := monadicUVSpace (I := I) i
  let _ : MonadicUVSpace Y := monadicUVSpace (I := I) i
  let _ : MonadicUVSpace Z := monadicUVSpace (I := I) i
  exact MonadicUVMap.ext fun _ ↦ rfl

/-- `CylindricUVMap.coRegCylindricHom` reverses composition of cylindric upper Vietoris maps. -/
@[simp] theorem coRegCylindricHom_comp :
    (g.comp f).coRegCylindricHom = f.coRegCylindricHom.comp g.coRegCylindricHom :=
  CylindricBooleanHom.ext fun U ↦ CoReg.ext fun x ↦ by simp
end Composition

@[simp] lemma id_comp (f : CylindricUVMap I X Y) : (CylindricUVMap.id I Y).comp f = f :=
  ext fun _ ↦ rfl

@[simp] lemma comp_id (f : CylindricUVMap I X Y) : f.comp (CylindricUVMap.id I X) = f :=
  ext fun _ ↦ rfl

@[simp] lemma comp_assoc {W : Type*} [TopologicalSpace W] [CylindricUVSpace I W]
    (h : CylindricUVMap I Z W) (g : CylindricUVMap I Y Z) (f : CylindricUVMap I X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma symm_comp_ofCylindricRelHomeomorph (e : CylindricRelHomeomorph I X Y) :
    (ofCylindricRelHomeomorph e.symm).comp (ofCylindricRelHomeomorph e) =
      CylindricUVMap.id I X := ext e.symm_apply_apply

@[simp] lemma ofCylindricRelHomeomorph_comp_symm (e : CylindricRelHomeomorph I X Y) :
    (ofCylindricRelHomeomorph e).comp (ofCylindricRelHomeomorph e.symm) =
      CylindricUVMap.id I Y := ext e.apply_symm_apply
end CylindricUVMap

namespace CylindricRelHomeomorph
variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CylindricUVSpace I X] [CylindricUVSpace I Y] [CylindricUVSpace I Z]
variable (e : CylindricRelHomeomorph I X Y)

/-- Contravariant cylindric Boolean algebra equivalence
$\mathcal{COREG}(Y) \simeq \mathcal{COREG}(X)$ induced by a `CylindricRelHomeomorph`. -/
def coRegCylindricEquiv : CylindricBooleanEquiv I (CoReg Y) (CoReg X) where
  toFun := (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom
  invFun := (CylindricUVMap.ofCylindricRelHomeomorph e.symm).coRegCylindricHom
  left_inv U := CoReg.ext fun y ↦ by simp
  right_inv V := CoReg.ext fun x ↦ by simp
  map_rel_iff' {U₁ U₂} :=
    ⟨fun h y hy ↦ by
      have hx : e.symm y ∈ (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom U₁ := by
        simpa only [CylindricUVMap.mem_coRegCylindricHom_iff,
          CylindricUVMap.ofCylindricRelHomeomorph_apply, e.apply_symm_apply] using hy
      have hx₂ : e.symm y ∈ (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom U₂ := h hx
      simpa only [CylindricUVMap.mem_coRegCylindricHom_iff,
        CylindricUVMap.ofCylindricRelHomeomorph_apply, e.apply_symm_apply] using hx₂,
      fun h x hx ↦ h hx⟩
  map_cylOp' := map_cylOp (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom
  map_diag' := map_diag (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom

@[simp] lemma toCylindricBooleanHom_coRegCylindricEquiv :
    e.coRegCylindricEquiv.toCylindricBooleanHom =
      (CylindricUVMap.ofCylindricRelHomeomorph e).coRegCylindricHom :=
  CylindricBooleanHom.ext fun _ ↦ rfl

@[simp] lemma coe_coRegCylindricEquiv_apply (U : CoReg Y) :
    (e.coRegCylindricEquiv U : Set X) = e ⁻¹' (U : Set Y) :=
  (CylindricUVMap.ofCylindricRelHomeomorph e).coe_coRegCylindricHom U

@[simp, grind =] lemma mem_coRegCylindricEquiv_apply_iff (U : CoReg Y) (x : X) :
    x ∈ e.coRegCylindricEquiv U ↔ e x ∈ U :=
  (CylindricUVMap.ofCylindricRelHomeomorph e).mem_coRegCylindricHom_iff U x

@[simp] lemma coe_coRegCylindricEquiv_symm_apply (V : CoReg X) :
    (e.coRegCylindricEquiv.symm V : Set Y) = e.symm ⁻¹' (V : Set X) :=
  (CylindricUVMap.ofCylindricRelHomeomorph e.symm).coe_coRegCylindricHom V

@[simp] lemma coRegCylindricEquiv_refl :
    (refl I X).coRegCylindricEquiv = CylindricBooleanEquiv.refl I (CoReg X) :=
  CylindricBooleanEquiv.ext fun U ↦ CoReg.ext fun x ↦ by simp

@[simp] lemma coRegCylindricEquiv_symm :
    e.symm.coRegCylindricEquiv = e.coRegCylindricEquiv.symm :=
  CylindricBooleanEquiv.ext fun _ ↦ CoReg.ext fun _ ↦ Iff.rfl

@[simp] lemma coRegCylindricEquiv_trans (e₂ : CylindricRelHomeomorph I Y Z) :
    (e.trans e₂).coRegCylindricEquiv = e₂.coRegCylindricEquiv.trans e.coRegCylindricEquiv :=
  CylindricBooleanEquiv.ext fun U ↦ CoReg.ext fun x ↦ by simp
end CylindricRelHomeomorph

/-! ### The category `CylindricUVSpaceCat` and forgetful functors -/
section CylindricUVSpaceCategory
open CategoryTheory

/-- The bundled category `CylindricUVSpaceCat I` ($\mathbf{CUV}_I$) of $I$-dimensional cylindric
upper Vietoris spaces and cylindric upper Vietoris maps. -/
structure CylindricUVSpaceCat (I : Type v) : Type (max (u + 1) v) where
  /-- Bundle a carrier type with `TopologicalSpace` and `CylindricUVSpace I`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Underlying `TopologicalSpace` instance. -/
  [instTopologicalSpace : TopologicalSpace carrier]
  /-- Underlying `CylindricUVSpace I` instance. -/
  [instCylindricUVSpace : CylindricUVSpace I carrier]

attribute [instance] CylindricUVSpaceCat.instTopologicalSpace
  CylindricUVSpaceCat.instCylindricUVSpace

namespace CylindricUVSpaceCat
/-- Coercion from `CylindricUVSpaceCat I` to its underlying carrier type in universe $u$. -/
instance instCoeSort (I : Type v) : CoeSort (CylindricUVSpaceCat.{u, v} I) (Type u) :=
  ⟨CylindricUVSpaceCat.carrier⟩
attribute [coe] CylindricUVSpaceCat.carrier
@[simp] lemma coe_of {I : Type v} (X : Type u) [TopologicalSpace X] [CylindricUVSpace I X] :
    (of (I := I) X : Type u) = X := rfl

/-- Bundled morphisms in `CylindricUVSpaceCat I`, wrapping `CylindricUVMap`. -/
@[ext] structure Hom {I : Type v} (X Y : CylindricUVSpaceCat.{u, v} I) : Type u where
  /-- Construct a morphism in `CylindricUVSpaceCat I` from a `CylindricUVMap`. -/
  mk ::
  /-- The underlying `CylindricUVMap`. -/
  hom' : CylindricUVMap I X Y

/-- `Category` instance on `CylindricUVSpaceCat I`. -/
instance instCategory (I : Type v) :
    Category.{u, max (u + 1) v} (CylindricUVSpaceCat.{u, v} I) where
  Hom := Hom; id X := ⟨CylindricUVMap.id I X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `CylindricUVSpaceCat I` with morphisms `CylindricUVMap`. -/
instance instConcreteCategory (I : Type v) :
    ConcreteCategory.{u} (CylindricUVSpaceCat.{u, v} I) (fun X Y ↦ CylindricUVMap I X Y) where
  hom f := f.hom'; ofHom f := ⟨f⟩

/-- Bundle a `CylindricUVMap` as a morphism between `CylindricUVSpaceCat.of` objects. -/
abbrev ofHom {I : Type v} {X Y : Type u} [TopologicalSpace X] [CylindricUVSpace I X]
    [TopologicalSpace Y] [CylindricUVSpace I Y] (f : CylindricUVMap I X Y) :
    of (I := I) X ⟶ of (I := I) Y :=
  ConcreteCategory.ofHom (C := CylindricUVSpaceCat.{u, v} I)
    (X := of (I := I) X) (Y := of (I := I) Y) f

section Morphisms
variable {I : Type v} {X Y Z : CylindricUVSpaceCat.{u, v} I}
/-- Extract the underlying `CylindricUVMap` from a morphism in `CylindricUVSpaceCat I`. -/
abbrev Hom.hom (f : X ⟶ Y) : CylindricUVMap I X Y :=
  ConcreteCategory.hom (C := CylindricUVSpaceCat.{u, v} I) f

/-- Two morphisms in `CylindricUVSpaceCat I` are equal iff they agree on all points. -/
@[ext] theorem ext {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g := ConcreteCategory.hom_ext _ _ w

@[simp] lemma hom_id : Hom.hom (𝟙 X) = CylindricUVMap.id I X := rfl

@[simp] lemma hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) := rfl

@[simp] lemma hom_ofHom {A B : Type u} [TopologicalSpace A] [CylindricUVSpace I A]
    [TopologicalSpace B] [CylindricUVSpace I B] (f : CylindricUVMap I A B) :
    Hom.hom (ofHom f) = f := rfl

/-- Construct an isomorphism $X \cong Y$ from a `CylindricRelHomeomorph`. -/
@[simps] def isoOfCylindricRelHomeomorph (e : CylindricRelHomeomorph I X Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom (CylindricUVMap.ofCylindricRelHomeomorph e)
  inv := ConcreteCategory.ofHom (CylindricUVMap.ofCylindricRelHomeomorph e.symm)
  hom_inv_id := Hom.ext (CylindricUVMap.symm_comp_ofCylindricRelHomeomorph e)
  inv_hom_id := Hom.ext (CylindricUVMap.ofCylindricRelHomeomorph_comp_symm e)

/-- Extract a `CylindricRelHomeomorph` from an isomorphism $X \cong Y$. -/
def cylindricRelHomeomorphOfIso (i : X ≅ Y) : CylindricRelHomeomorph I X Y where
  toEquiv :=
    { toFun := Hom.hom i.hom, invFun := Hom.hom i.inv
      left_inv := fun x ↦ congrArg (fun f : X ⟶ X ↦ f x) i.hom_inv_id
      right_inv := fun y ↦ congrArg (fun f : Y ⟶ Y ↦ f y) i.inv_hom_id }
  continuous_toFun := (Hom.hom i.hom).continuous
  continuous_invFun := (Hom.hom i.inv).continuous
  map_rel_iff' {idx x₁ x₂} :=
    ⟨fun h ↦ by
      have h₁ : Hom.hom i.inv (Hom.hom i.hom x₁) = x₁ :=
        congrArg (fun f : X ⟶ X ↦ f x₁) i.hom_inv_id
      have h₂ : Hom.hom i.inv (Hom.hom i.hom x₂) = x₂ :=
        congrArg (fun f : X ⟶ X ↦ f x₂) i.hom_inv_id
      simpa only [h₁, h₂] using (Hom.hom i.inv).map_rel h, fun h ↦ (Hom.hom i.hom).map_rel h⟩
  map_diag_iff' {j k x} := (Hom.hom i.hom).mem_diag_iff (i := j) (k := k) (x := x)

@[simp] lemma cylindricRelHomeomorphOfIso_apply (i : X ≅ Y) (x : X) :
    cylindricRelHomeomorphOfIso i x = i.hom x := rfl

@[simp] lemma cylindricRelHomeomorphOfIso_symm_apply (i : X ≅ Y) (y : Y) :
    (cylindricRelHomeomorphOfIso i).symm y = i.inv y := rfl

/-- A morphism in `CylindricUVSpaceCat I` is an isomorphism iff it is a `CylindricRelHomeomorph`. -/
theorem isIso_iff_exists_cylindricRelHomeomorph (f : X ⟶ Y) :
    IsIso f ↔ ∃ e : CylindricRelHomeomorph I X Y, ∀ x : X, f x = e x := by
  refine ⟨fun _ ↦ ⟨cylindricRelHomeomorphOfIso (asIso f), fun _ ↦ rfl⟩, fun ⟨e, he⟩ ↦ ?_⟩
  rw [show f = (isoOfCylindricRelHomeomorph e).hom from ext he]; exact inferInstance
end Morphisms

/-- Forgetful functor from `CylindricUVSpaceCat I` ($\mathbf{CUV}_I$) to `UVSpaceCat`. -/
@[simps] def forgetToUVSpaceCat {I : Type v} : CylindricUVSpaceCat.{u, v} I ⥤ UVSpaceCat.{u} where
  obj X := UVSpaceCat.of X; map f := ConcreteCategory.ofHom (Hom.hom f).toUVMap

/-- The forgetful functor `CylindricUVSpaceCat.forgetToUVSpaceCat` is faithful. -/
instance instFaithfulForgetToUVSpaceCat (I : Type v) :
    (forgetToUVSpaceCat.{u, v} (I := I)).Faithful where
  map_injective h := ext fun x ↦ congrArg (fun g : UVSpaceCat.of _ ⟶ UVSpaceCat.of _ ↦ g x) h

/-- `HasForget₂` instance from `CylindricUVSpaceCat I` to `UVSpaceCat`. -/
instance instHasForgetToUVSpaceCat (I : Type v) :
    HasForget₂ (CylindricUVSpaceCat.{u, v} I) UVSpaceCat.{u} where
  forget₂ := forgetToUVSpaceCat.{u, v}

/-- Coordinate reduct forgetful functor `CylindricUVSpaceCat I ⥤ MonadicUVSpaceCat`. -/
def forgetToMonadicUVSpaceCat {I : Type v} (i : I) :
    CylindricUVSpaceCat.{u, v} I ⥤ MonadicUVSpaceCat.{u} where
  obj X := { carrier := X, instMonadicUVSpace := monadicUVSpace i }
  map f := ⟨(Hom.hom f).toMonadicUVMap i⟩

/-- `CylindricUVSpaceCat.forgetToMonadicUVSpaceCat i` is faithful. -/
instance instFaithfulForgetToMonadicUVSpaceCat {I : Type v} (i : I) :
    (forgetToMonadicUVSpaceCat.{u, v} i).Faithful where
  map_injective h := ext fun x ↦
    congrArg (fun g : (forgetToMonadicUVSpaceCat.{u, v} i).obj _ ⟶
      (forgetToMonadicUVSpaceCat.{u, v} i).obj _ ↦ g x) h

/-- Composing `forgetToMonadicUVSpaceCat i` with `MonadicUVSpaceCat.forgetToUVSpaceCat` yields
`CylindricUVSpaceCat.forgetToUVSpaceCat`. -/
theorem forgetToMonadicUVSpaceCat_comp_forgetToUVSpaceCat {I : Type v} (i : I) :
    forgetToMonadicUVSpaceCat.{u, v} i ⋙ MonadicUVSpaceCat.forgetToUVSpaceCat.{u} =
      forgetToUVSpaceCat.{u, v} := rfl
end CylindricUVSpaceCat
end CylindricUVSpaceCategory

/-! ### Non-vacuity and non-tautology witnesses -/
section Witnesses
@[instance_reducible] private def discreteCylindricUVSpace {I X : Type*} [TopologicalSpace X]
    [UVSpace X] : CylindricUVSpace I X where
  rel _ := SetRel.id; isMonadicUVRel _ := isMonadicUVRel_id; rel_comm _ _ := rfl
  diag _ _ := Set.univ; isCoReg_diag _ _ := isCoReg_univ; diag_symm _ _ := rfl; diag_self _ := rfl
  image_diag_inter_diag _ _ := by rw [Set.inter_self, SetRel.image_id]
  disjoint_image_diag_inter_specCompl _ U := by
    rw [Set.univ_inter, Set.univ_inter, SetRel.image_id, SetRel.image_id]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxU, hxC⟩ ↦ hxC x specializes_rfl hxU

@[instance_reducible] private def finOneOfMonadic {X : Type*} [TopologicalSpace X]
    [MonadicUVSpace X] : CylindricUVSpace (Fin 1) X where
  rel _ := MonadicUVSpace.rel; isMonadicUVRel _ := MonadicUVSpace.isMonadicUVRel
  rel_comm _ _ := rfl; diag _ _ := Set.univ; isCoReg_diag _ _ := isCoReg_univ
  diag_symm _ _ := rfl; diag_self _ := rfl
  image_diag_inter_diag hik _ := absurd (Subsingleton.elim _ _) hik
  disjoint_image_diag_inter_specCompl hik _ := absurd (Subsingleton.elim _ _) hik

@[instance_reducible] private def finTwoMixedDiagFreeUVSpace {X : Type*} [TopologicalSpace X]
    [UVSpace X] : DiagFreeCylindricUVSpace (Fin 2) X where
  rel i := if i = 0 then SetRel.id else Set.univ
  isMonadicUVRel i := by fin_cases i <;> simp [isMonadicUVRel_id, isMonadicUVRel_univ]
  rel_comm i k := by fin_cases i <;> fin_cases k <;> simp [SetRel.comp_id]

/-- $0$-dimensional (`Empty`-indexed) positive witness: retaining `UVSpace X` outside the
quantifier over $I$ yields a nontrivial, non-discrete `CylindricUVSpace Empty X`. -/
theorem exists_nontrivial_nonDiscrete_cylindricUVSpace_empty :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ Nonempty (CylindricUVSpace Empty X) := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv; exact ⟨X, τ, hnt, hnd, ⟨discreteCylindricUVSpace⟩⟩

/-- Positive $2$-dimensional witness for `DiagFreeCylindricUVSpace` with `rel 0 ≠ rel 1`. -/
theorem exists_nontrivial_nonDiscrete_diagFreeCylindricUVSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (inst : DiagFreeCylindricUVSpace (Fin 2) X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ inst.rel 0 ≠ inst.rel 1 := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv; obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨X, τ, finTwoMixedDiagFreeUVSpace, hnt, hnd, fun hEq ↦ hxy ?_⟩
  have h0 : (x, y) ∈ finTwoMixedDiagFreeUVSpace.rel 0 :=
    hEq.symm ▸ (trivial : (x, y) ∈ finTwoMixedDiagFreeUVSpace.rel 1)
  exact h0

/-- Positive $2$-dimensional witness for `CylindricUVSpace` on a nontrivial, non-discrete space. -/
theorem exists_nontrivial_nonDiscrete_cylindricUVSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧ Nonempty (CylindricUVSpace (Fin 2) X) := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv; exact ⟨X, τ, hnt, hnd, ⟨discreteCylindricUVSpace⟩⟩

/-- Positive and negative witnesses for `DiagFreeCylindricUVSpace.offDiagDisjoint_tfae`: `D = ⊤`
satisfies off-diagonal disjointness on `rel 0` (`SetRel.id`) and fails it on `rel 1` (`Set.univ`).
-/
theorem exists_nontrivial_offDiagDisjoint_and_not :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : DiagFreeCylindricUVSpace (Fin 2) X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        (∀ U : CoReg X,
          (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image ((⊤ : CoReg X) ∩ (U : Set X)) ∩
            (DiagFreeCylindricUVSpace.rel (I := Fin 2) 0).image
              ((⊤ : CoReg X) ∩ specCompl (U : Set X)) = ∅) ∧
        ¬ ∀ U : CoReg X,
          (DiagFreeCylindricUVSpace.rel (I := Fin 2) 1).image ((⊤ : CoReg X) ∩ (U : Set X)) ∩
            (DiagFreeCylindricUVSpace.rel (I := Fin 2) 1).image
              ((⊤ : CoReg X) ∩ specCompl (U : Set X)) = ∅ := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv; let _ := finTwoMixedDiagFreeUVSpace (X := X)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨X, τ, finTwoMixedDiagFreeUVSpace, hnt, hnd, ?_, fun hfail ↦ ?_⟩
  · have h := (DiagFreeCylindricUVSpace.offDiagDisjoint_tfae (I := Fin 2) 0 (⊤ : CoReg X)).out 1 4
    exact h.mpr fun _ _ _ _ hab ↦ hab
  · have h := (DiagFreeCylindricUVSpace.offDiagDisjoint_tfae (I := Fin 2) 1 (⊤ : CoReg X)).out 1 4
    exact hxy (h.mp hfail (CoReg.mem_top x) (CoReg.mem_top y) trivial)

/-- Positive non-vacuity witness for `IsCylindricUVMap` on nontrivial, non-discrete spaces. -/
theorem exists_nontrivial_isCylindricUVMap :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CylindricUVSpace (Fin 2) X),
      Nontrivial X ∧ ¬ DiscreteTopology X ∧
        ∃ f : X → X, (∃ x₁ x₂ : X, f x₁ ≠ f x₂) ∧ IsCylindricUVMap (Fin 2) f := by
  obtain ⟨X, τ, hnt, hnd, huv⟩ := exists_nontrivial_focalFinTwo_uvSpace
  let _ := τ; let _ := huv; let inst : CylindricUVSpace (Fin 2) X := discreteCylindricUVSpace
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨X, τ, inst, hnt, hnd, _root_.id, ⟨x₁, x₂, hne⟩, IsCylindricUVMap.id⟩

/-- Negative non-tautology witness for `IsCylindricUVMap`: an `IsUVMap` between nontrivial,
non-discrete `CylindricUVSpace (Fin 1)` spaces failing `IsCylindricUVMap (Fin 1)`. -/
theorem exists_nontrivial_isUVMap_not_isCylindricUVMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : CylindricUVSpace (Fin 1) X) (_ : CylindricUVSpace (Fin 1) Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ DiscreteTopology X ∧ ¬ DiscreteTopology Y ∧
        ∃ f : X → Y, IsUVMap f ∧ ¬ IsCylindricUVMap (Fin 1) f := by
  obtain ⟨X, Y, τX, τY, mX, mY, hntX, hntY, hndX, hndY, f, huv, hnot⟩ :=
    exists_nontrivial_isUVMap_not_isMonadicUVMap
  let _ := τX; let _ := τY; let _ := mX; let _ := mY
  let cX : CylindricUVSpace (Fin 1) X := finOneOfMonadic
  let cY : CylindricUVSpace (Fin 1) Y := finOneOfMonadic
  exact ⟨X, Y, τX, τY, cX, cY, hntX, hntY, hndX, hndY, f, huv,
    fun hcyl ↦ hnot (@IsCylindricUVMap.isMonadicUVMap (Fin 1) X Y τX τY cX cY f hcyl 0)⟩
end Witnesses
