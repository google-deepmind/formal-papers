module

public import PaperLib.Analysis.CStarCategory.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Sub-$C^*$-Categories, $C^*$-Ideals, Relative Topologies, and Equivalence

This module develops sub-$C^*$-categories, two-sided $C^*$-ideals and their lattice and
essentiality theory, the ideal-relative locally convex topology on morphism spaces, the
equivalence between unitary equivalence and $C^*$-equivalence of unital $C^*$-categories via
natural polar modification, and non-vacuity witnesses for essential ideals.

## Main declarations

* `SubCStarCategory`, `SubCStarCategory.endStarSubalgebra`, `SubCStarCategory.toCStarCategory`,
  `SubCStarCategory.incl`, `SubCStarCategory.incl_isFaithful`, `SubCStarCategory.incl_isometry`,
  `SubCStarCategory.full`
* `CStarIdeal`, `CStarIdeal.toSubCStarCategory`, `CStarIdeal.toCStarCategory`, `CStarIdeal.incl`,
  `CStarIdeal.IsEssential`, `CStarIdeal.isEssential_iff_left`, `CStarIdeal.isEssential_iff_end`,
  `CStarIdeal.eq_bot_of_inf_eq_bot`, `CStarIdeal.ofCStarAlgebra`
* `CStarCategory.relativeTopology`, `CStarIdeal.relativeTopology`,
  `CStarIdeal.tendsto_relativeTopology_iff`, `CStarIdeal.norm_le_relativeTopology`,
  `CStarIdeal.continuous_comp_left_relativeTopology`,
  `CStarIdeal.continuous_comp_right_relativeTopology`,
  `CStarIdeal.continuous_starHom_relativeTopology`,
  `CStarIdeal.t2Space_relativeTopology_of_isEssential`
* `CStarEquivalence`, `CStarCategory.comp_cfc_eq_cfc_comp`, `CStarCategory.polar_naturality`,
  `CStarCategory.UnitaryEquivalence.toCStarEquivalence`, `CStarEquivalence.toUnitaryEquivalence`,
  `CStarCategory.nonempty_unitaryEquivalence_iff_nonempty_cstarEquivalence`
* `CStarIdeal.isEssential_top_ofCStarAlgebra_complex`,
  `CStarIdeal.not_isEssential_bot_ofCStarAlgebra_complex`,
  `CStarIdeal.zeroAtInftyUnitizationIdeal`, `CStarIdeal.isEssential_zeroAtInfty_unitization`

## References

* Arthur Pander Maat, *An Eilenberg-Watts Theorem and Morita localization for Hilbert modules
  over $C^*$-categories*, arXiv:2305.10859 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

/-! ### Sub-$C^*$-categories -/

/-- A sub-$C^*$-category of a $C^*$-category `A` consists of a subset of objects `obj` and
norm-closed complex linear morphism subspaces `hom x y` closed under composition and the
involution `starHom`. -/
@[ext]
structure SubCStarCategory (A : CStarCategory.{u, v}) where
  /-- The subset of objects belonging to the sub-$C^*$-category. -/
  obj : Set A.Obj
  /-- The complex linear subspace of morphisms between each pair of objects. -/
  hom : ∀ x y : A.Obj, Submodule ℂ (A.Hom x y)
  /-- Each morphism subspace is norm-closed. -/
  isClosed_hom : ∀ x y : A.Obj, IsClosed (hom x y : Set (A.Hom x y))
  /-- Closure under composition of morphisms. -/
  comp_mem : ∀ {x y z : A.Obj} {f : A.Hom y z} {g : A.Hom x y},
    f ∈ hom y z → g ∈ hom x y → A.comp f g ∈ hom x z
  /-- Closure under the involution `starHom`. -/
  starHom_mem : ∀ {x y : A.Obj} {f : A.Hom x y}, f ∈ hom x y → A.starHom f ∈ hom y x

namespace SubCStarCategory

variable {A : CStarCategory.{u, v}}

/-- The non-unital $*$-subalgebra of `A.Hom x x` cut out by `S.hom x x`. -/
def endStarSubalgebra (S : SubCStarCategory A) (x : A.Obj) :
    NonUnitalStarSubalgebra ℂ (A.Hom x x) where
  carrier := S.hom x x
  add_mem' := (S.hom x x).add_mem'
  zero_mem' := (S.hom x x).zero_mem'
  smul_mem' := (S.hom x x).smul_mem'
  mul_mem' hf hg := S.comp_mem hf hg
  star_mem' hf := S.starHom_mem hf

@[simp, grind =]
lemma mem_endStarSubalgebra (S : SubCStarCategory A) (x : A.Obj) (f : A.Hom x x) :
    f ∈ S.endStarSubalgebra x ↔ f ∈ S.hom x x := Iff.rfl

private theorem exists_star_comp_self_in_submodule {x y : A.Obj}
    (hom : ∀ u v : A.Obj, Submodule ℂ (A.Hom u v))
    (isClosed_end : IsClosed (hom x x : Set (A.Hom x x)))
    (comp_end : ∀ {f g : A.Hom x x}, f ∈ hom x x → g ∈ hom x x → A.comp f g ∈ hom x x)
    (star_end : ∀ {f : A.Hom x x}, f ∈ hom x x → A.starHom f ∈ hom x x)
    (star_comp_self_mem : ∀ a ∈ hom x y, A.comp (A.starHom a) a ∈ hom x x)
    (a : hom x y) :
    ∃ b : hom x x, A.comp (A.starHom a.val) a.val = A.comp (A.starHom b.val) b.val := by
  let E : NonUnitalStarSubalgebra ℂ (A.Hom x x) :=
    { carrier := hom x x
      add_mem' := (hom x x).add_mem'
      zero_mem' := (hom x x).zero_mem'
      smul_mem' := (hom x x).smul_mem'
      mul_mem' := fun hf hg ↦ comp_end hf hg
      star_mem' := fun hf ↦ star_end hf }
  have _ : IsClosed (E : Set (A.Hom x x)) := isClosed_end
  let s : A.Hom x x := A.comp (A.starHom a.val) a.val
  have hs_nonneg : 0 ≤ s := A.star_comp_self_nonneg a.val
  have hs_mem : s ∈ E := star_comp_self_mem a.val a.property
  have hb_mem : cfcₙ Real.sqrt s ∈ E := cfcₙ_mem Real.sqrt hs_mem
  let b : hom x x := ⟨cfcₙ Real.sqrt s, hb_mem⟩
  refine ⟨b, ?_⟩
  have hb_sa : A.starHom b.val = b.val := by
    change star (cfcₙ Real.sqrt s) = cfcₙ Real.sqrt s
    rw [← cfcₙ_star]
    rfl
  rw [hb_sa]
  change s = cfcₙ Real.sqrt s * cfcₙ Real.sqrt s
  rw [← cfcₙ_mul Real.sqrt Real.sqrt s]
  refine (cfcₙ_id' ℝ s hs_nonneg.isSelfAdjoint).symm.trans (cfcₙ_congr fun t ht ↦ ?_)
  exact (Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg s hs_nonneg t ht)).symm

/-- View a `SubCStarCategory A` as a standalone `CStarCategory`. -/
noncomputable def toCStarCategory (S : SubCStarCategory A) : CStarCategory.{u, v} where
  Obj := {x : A.Obj // x ∈ S.obj}
  Hom x y := S.hom x.val y.val
  instNormedAddCommGroup x y := inferInstance
  instNormedSpace x y := inferInstance
  instCompleteSpace x y := (S.isClosed_hom x.val y.val).completeSpace_coe
  comp f g := ⟨A.comp f.val g.val, S.comp_mem f.property g.property⟩
  comp_assoc f g h := Subtype.ext (A.comp_assoc f.val g.val h.val)
  add_comp f₁ f₂ g := Subtype.ext (A.add_comp f₁.val f₂.val g.val)
  comp_add f g₁ g₂ := Subtype.ext (A.comp_add f.val g₁.val g₂.val)
  smul_comp c f g := Subtype.ext (A.smul_comp c f.val g.val)
  comp_smul c f g := Subtype.ext (A.comp_smul c f.val g.val)
  norm_comp_le f g := A.norm_comp_le f.val g.val
  starHom f := ⟨A.starHom f.val, S.starHom_mem f.property⟩
  starHom_involutive f := Subtype.ext (A.starHom_involutive f.val)
  starHom_add f g := Subtype.ext (A.starHom_add f.val g.val)
  starHom_smul c f := Subtype.ext (A.starHom_smul c f.val)
  starHom_comp f g := Subtype.ext (A.starHom_comp f.val g.val)
  norm_star_comp_self a := A.norm_star_comp_self a.val
  exists_star_comp_self {x y} a := by
    obtain ⟨b, hb⟩ := exists_star_comp_self_in_submodule S.hom (S.isClosed_hom x.val x.val)
      (fun hf hg ↦ S.comp_mem hf hg) (fun hf ↦ S.starHom_mem hf)
      (fun u hu ↦ S.comp_mem (S.starHom_mem hu) hu) a
    exact ⟨b, Subtype.ext hb⟩

lemma toCStarCategory_obj_def (S : SubCStarCategory A) :
    S.toCStarCategory.Obj = {x : A.Obj // x ∈ S.obj} := rfl

lemma toCStarCategory_hom_def (S : SubCStarCategory A) (x y : S.toCStarCategory.Obj) :
    S.toCStarCategory.Hom x y = ↥(S.hom x.val y.val) := rfl

/-- Canonical inclusion $C^*$-functor from `S.toCStarCategory` into `A`. -/
def incl (S : SubCStarCategory A) : CStarFunctor S.toCStarCategory A where
  obj x := x.val
  map f := f.val
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_comp _ _ := rfl
  map_starHom _ := rfl

@[simp, grind =]
lemma incl_obj (S : SubCStarCategory A) (x : S.toCStarCategory.Obj) : S.incl.obj x = x.val := rfl

@[simp, grind =]
lemma incl_map (S : SubCStarCategory A) {x y : S.toCStarCategory.Obj}
    (f : S.toCStarCategory.Hom x y) : S.incl.map f = f.val := rfl

@[simp, grind =]
lemma toCStarCategory_comp (S : SubCStarCategory A) {x y z : S.toCStarCategory.Obj}
    (f : S.toCStarCategory.Hom y z) (g : S.toCStarCategory.Hom x y) :
    (S.toCStarCategory.comp f g).val = A.comp f.val g.val := rfl

@[simp, grind =]
lemma toCStarCategory_starHom (S : SubCStarCategory A) {x y : S.toCStarCategory.Obj}
    (f : S.toCStarCategory.Hom x y) :
    (S.toCStarCategory.starHom f).val = A.starHom f.val := rfl

/-- The inclusion $C^*$-functor of a sub-$C^*$-category is faithful. -/
theorem incl_isFaithful (S : SubCStarCategory A) : S.incl.IsFaithful :=
  fun _ _ _ _ h ↦ Subtype.ext h

/-- The inclusion $C^*$-functor of a sub-$C^*$-category is norm-preserving on all morphisms. -/
theorem incl_norm_map (S : SubCStarCategory A) {x y : S.toCStarCategory.Obj}
    (f : S.toCStarCategory.Hom x y) : ‖S.incl.map f‖ = ‖f‖ :=
  S.incl.norm_map_eq_of_faithful S.incl_isFaithful f

/-- The inclusion $C^*$-functor of a sub-$C^*$-category is an isometry on every morphism space. -/
theorem incl_isometry (S : SubCStarCategory A) (x y : S.toCStarCategory.Obj) :
    Isometry (@S.incl.map x y) :=
  S.incl.isometry_map_of_faithful S.incl_isFaithful x y

/-- Full sub-$C^*$-category on a given subset of objects `s : Set A.Obj`. -/
def full (A : CStarCategory.{u, v}) (s : Set A.Obj) : SubCStarCategory A where
  obj := s
  hom _ _ := ⊤
  isClosed_hom _ _ := isClosed_univ
  comp_mem _ _ := trivial
  starHom_mem _ := trivial

@[simp, grind =]
lemma full_obj (A : CStarCategory.{u, v}) (s : Set A.Obj) : (full A s).obj = s := rfl

@[simp, grind =]
lemma full_hom (A : CStarCategory.{u, v}) (s : Set A.Obj) (x y : A.Obj) :
    (full A s).hom x y = ⊤ := rfl

end SubCStarCategory

/-! ### Two-sided $C^*$-ideals and essential ideals -/

/-- A two-sided $C^*$-ideal in a $C^*$-category `A` is a family of norm-closed complex linear
subspaces `hom x y` of `A.Hom x y` closed under left and right composition with arbitrary
morphisms of `A` and closed under `starHom`. -/
@[ext]
structure CStarIdeal (A : CStarCategory.{u, v}) where
  /-- The complex linear subspace of ideal morphisms from `x` to `y`. -/
  hom : ∀ x y : A.Obj, Submodule ℂ (A.Hom x y)
  /-- Each morphism subspace is norm-closed. -/
  isClosed_hom : ∀ x y : A.Obj, IsClosed (hom x y : Set (A.Hom x y))
  /-- Left absorption: `f ∘ g ∈ I(x, z)` for `f ∈ A(y, z)` and `g ∈ I(x, y)`. -/
  comp_mem_left : ∀ {x y z : A.Obj} (f : A.Hom y z) {g : A.Hom x y},
    g ∈ hom x y → A.comp f g ∈ hom x z
  /-- Right absorption: `g ∘ h ∈ I(x, z)` for `g ∈ I(y, z)` and `h ∈ A(x, y)`. -/
  comp_mem_right : ∀ {x y z : A.Obj} {g : A.Hom y z} (h : A.Hom x y),
    g ∈ hom y z → A.comp g h ∈ hom x z
  /-- Closure under the involution `starHom`. -/
  starHom_mem : ∀ {x y : A.Obj} {f : A.Hom x y}, f ∈ hom x y → A.starHom f ∈ hom y x

namespace CStarIdeal

variable {A : CStarCategory.{u, v}}

/-- View a `CStarIdeal A` as a wide `SubCStarCategory A`. -/
def toSubCStarCategory (I : CStarIdeal A) : SubCStarCategory A where
  obj := Set.univ
  hom := I.hom
  isClosed_hom := I.isClosed_hom
  comp_mem _ hg := I.comp_mem_left _ hg
  starHom_mem := I.starHom_mem

@[simp, grind =]
lemma toSubCStarCategory_obj (I : CStarIdeal A) : I.toSubCStarCategory.obj = Set.univ := rfl

@[simp, grind =]
lemma toSubCStarCategory_hom (I : CStarIdeal A) (x y : A.Obj) :
    I.toSubCStarCategory.hom x y = I.hom x y := rfl

/-- View a `CStarIdeal A` directly as a `CStarCategory` with `Obj := A.Obj` and
`Hom x y := I.hom x y`. -/
noncomputable def toCStarCategory (I : CStarIdeal A) : CStarCategory.{u, v} where
  Obj := A.Obj
  Hom x y := I.hom x y
  instNormedAddCommGroup x y := inferInstance
  instNormedSpace x y := inferInstance
  instCompleteSpace x y := (I.isClosed_hom x y).completeSpace_coe
  comp f g := ⟨A.comp f.val g.val, I.comp_mem_left f.val g.property⟩
  comp_assoc f g h := Subtype.ext (A.comp_assoc f.val g.val h.val)
  add_comp f₁ f₂ g := Subtype.ext (A.add_comp f₁.val f₂.val g.val)
  comp_add f g₁ g₂ := Subtype.ext (A.comp_add f.val g₁.val g₂.val)
  smul_comp c f g := Subtype.ext (A.smul_comp c f.val g.val)
  comp_smul c f g := Subtype.ext (A.comp_smul c f.val g.val)
  norm_comp_le f g := A.norm_comp_le f.val g.val
  starHom f := ⟨A.starHom f.val, I.starHom_mem f.property⟩
  starHom_involutive f := Subtype.ext (A.starHom_involutive f.val)
  starHom_add f g := Subtype.ext (A.starHom_add f.val g.val)
  starHom_smul c f := Subtype.ext (A.starHom_smul c f.val)
  starHom_comp f g := Subtype.ext (A.starHom_comp f.val g.val)
  norm_star_comp_self a := A.norm_star_comp_self a.val
  exists_star_comp_self {x y} a := by
    obtain ⟨b, hb⟩ := SubCStarCategory.exists_star_comp_self_in_submodule I.hom (I.isClosed_hom x x)
      (fun _ hg ↦ I.comp_mem_left _ hg) I.starHom_mem (fun u hu ↦ I.comp_mem_left _ hu) a
    exact ⟨b, Subtype.ext hb⟩

@[simp, grind =]
lemma toCStarCategory_obj (I : CStarIdeal A) : I.toCStarCategory.Obj = A.Obj := rfl

lemma toCStarCategory_hom_def (I : CStarIdeal A) (x y : A.Obj) :
    I.toCStarCategory.Hom x y = ↥(I.hom x y) := rfl

/-- Canonical inclusion $C^*$-functor from `I.toCStarCategory` into `A`. -/
def incl (I : CStarIdeal A) : CStarFunctor I.toCStarCategory A where
  obj x := x
  map f := f.val
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_comp _ _ := rfl
  map_starHom _ := rfl

@[simp, grind =]
lemma incl_obj (I : CStarIdeal A) (x : I.toCStarCategory.Obj) : I.incl.obj x = x := rfl

@[simp, grind =]
lemma incl_map (I : CStarIdeal A) {x y : I.toCStarCategory.Obj}
    (f : I.toCStarCategory.Hom x y) : I.incl.map f = f.val := rfl

@[simp, grind =]
lemma toCStarCategory_comp (I : CStarIdeal A) {x y z : I.toCStarCategory.Obj}
    (f : I.toCStarCategory.Hom y z) (g : I.toCStarCategory.Hom x y) :
    (I.toCStarCategory.comp f g).val = A.comp f.val g.val := rfl

@[simp, grind =]
lemma toCStarCategory_starHom (I : CStarIdeal A) {x y : I.toCStarCategory.Obj}
    (f : I.toCStarCategory.Hom x y) :
    (I.toCStarCategory.starHom f).val = A.starHom f.val := rfl

/-- The inclusion $C^*$-functor of a $C^*$-ideal is faithful. -/
theorem incl_isFaithful (I : CStarIdeal A) : I.incl.IsFaithful :=
  fun _ _ _ _ h ↦ Subtype.ext h

/-- The inclusion $C^*$-functor of a $C^*$-ideal is norm-preserving on all morphisms. -/
theorem incl_norm_map (I : CStarIdeal A) {x y : I.toCStarCategory.Obj}
    (f : I.toCStarCategory.Hom x y) : ‖I.incl.map f‖ = ‖f‖ :=
  I.incl.norm_map_eq_of_faithful I.incl_isFaithful f

/-- The inclusion $C^*$-functor of a $C^*$-ideal is an isometry on every morphism space. -/
theorem incl_isometry (I : CStarIdeal A) (x y : I.toCStarCategory.Obj) :
    Isometry (@I.incl.map x y) :=
  I.incl.isometry_map_of_faithful I.incl_isFaithful x y

/-! #### Lattice structure on `CStarIdeal A` -/

instance instLE : LE (CStarIdeal A) where
  le I J := ∀ x y : A.Obj, I.hom x y ≤ J.hom x y

lemma le_def {I J : CStarIdeal A} : (I ≤ J) = (∀ x y : A.Obj, I.hom x y ≤ J.hom x y) := rfl

@[simp, grind =]
lemma le_iff {I J : CStarIdeal A} : I ≤ J ↔ ∀ x y : A.Obj, I.hom x y ≤ J.hom x y := Iff.rfl

instance instPartialOrder : PartialOrder (CStarIdeal A) where
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x y := (h₁ x y).trans (h₂ x y)
  le_antisymm _ _ h₁ h₂ := CStarIdeal.ext <| funext₂ fun x y ↦ le_antisymm (h₁ x y) (h₂ x y)

instance instBot : Bot (CStarIdeal A) where
  bot :=
    { hom := fun _ _ ↦ ⊥
      isClosed_hom := fun _ _ ↦ isClosed_singleton
      comp_mem_left := by
        intro x y z f g hg
        simp only [Submodule.mem_bot] at hg ⊢
        rw [hg, A.comp_zero]
      comp_mem_right := by
        intro x y z g h hg
        simp only [Submodule.mem_bot] at hg ⊢
        rw [hg, A.zero_comp]
      starHom_mem := by
        intro x y f hf
        simp only [Submodule.mem_bot] at hf ⊢
        rw [hf, A.starHom_zero] }

@[simp, grind =]
lemma bot_hom (x y : A.Obj) : (⊥ : CStarIdeal A).hom x y = ⊥ := rfl

lemma mem_bot_iff {x y : A.Obj} {f : A.Hom x y} :
    f ∈ (⊥ : CStarIdeal A).hom x y ↔ f = 0 := by simp

instance instTop : Top (CStarIdeal A) where
  top :=
    { hom := fun _ _ ↦ ⊤
      isClosed_hom := fun _ _ ↦ isClosed_univ
      comp_mem_left := by intro _ _ _ _ _ _; trivial
      comp_mem_right := by intro _ _ _ _ _ _; trivial
      starHom_mem := by intro _ _ _ _; trivial }

@[simp, grind =]
lemma top_hom (x y : A.Obj) : (⊤ : CStarIdeal A).hom x y = ⊤ := rfl

lemma mem_top {x y : A.Obj} (f : A.Hom x y) : f ∈ (⊤ : CStarIdeal A).hom x y := trivial

instance instMin : Min (CStarIdeal A) where
  min I J :=
    { hom := fun x y ↦ I.hom x y ⊓ J.hom x y
      isClosed_hom := fun x y ↦ (I.isClosed_hom x y).inter (J.isClosed_hom x y)
      comp_mem_left := by
        intro x y z f g hg
        exact ⟨I.comp_mem_left f hg.1, J.comp_mem_left f hg.2⟩
      comp_mem_right := by
        intro x y z g h hg
        exact ⟨I.comp_mem_right h hg.1, J.comp_mem_right h hg.2⟩
      starHom_mem := by
        intro x y f hf
        exact ⟨I.starHom_mem hf.1, J.starHom_mem hf.2⟩ }

@[simp, grind =]
lemma inf_hom (I J : CStarIdeal A) (x y : A.Obj) : (I ⊓ J).hom x y = I.hom x y ⊓ J.hom x y := rfl

lemma mem_inf_iff (I J : CStarIdeal A) {x y : A.Obj} {f : A.Hom x y} :
    f ∈ (I ⊓ J).hom x y ↔ f ∈ I.hom x y ∧ f ∈ J.hom x y := Iff.rfl

instance instSemilatticeInf : SemilatticeInf (CStarIdeal A) where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x y := le_inf (h₁ x y) (h₂ x y)

instance instBoundedOrder : BoundedOrder (CStarIdeal A) where
  bot_le _ _ _ := bot_le
  le_top _ _ _ := le_top

/-! #### Essential ideals -/

/-- A $C^*$-ideal `I` of `A` is *essential* if whenever `a : A.Hom x y` satisfies `A.comp a b = 0`
for all `z : A.Obj` and all `b ∈ I.hom z x`, one necessarily has `a = 0`. -/
def IsEssential (I : CStarIdeal A) : Prop :=
  ∀ ⦃x y : A.Obj⦄ (a : A.Hom x y), (∀ z (b : A.Hom z x), b ∈ I.hom z x → A.comp a b = 0) → a = 0

lemma isEssential_def (I : CStarIdeal A) :
    I.IsEssential =
      (∀ ⦃x y : A.Obj⦄ (a : A.Hom x y),
        (∀ z (b : A.Hom z x), b ∈ I.hom z x → A.comp a b = 0) → a = 0) := rfl

@[simp, grind =]
lemma isEssential_iff (I : CStarIdeal A) :
    I.IsEssential ↔
      ∀ ⦃x y : A.Obj⦄ (a : A.Hom x y),
        (∀ z (b : A.Hom z x), b ∈ I.hom z x → A.comp a b = 0) → a = 0 := Iff.rfl

/-- Right-annihilation form of essentiality. -/
theorem IsEssential.eq_zero_of_forall_comp_right_eq_zero {I : CStarIdeal A} (hI : I.IsEssential)
    {x y : A.Obj} {a : A.Hom x y} (ha : ∀ z (b : A.Hom z x), b ∈ I.hom z x → A.comp a b = 0) :
    a = 0 :=
  hI a ha

/-- Left-annihilation criterion for essential ideals: `I` is essential iff left-annihilation by all
composable morphisms in `I` forces `a = 0`. -/
theorem isEssential_iff_left (I : CStarIdeal A) :
    I.IsEssential ↔
      ∀ ⦃x y : A.Obj⦄ (a : A.Hom x y),
        (∀ z (c : A.Hom y z), c ∈ I.hom y z → A.comp c a = 0) → a = 0 := by
  constructor
  · intro hI x y a ha
    rw [← A.starHom_eq_zero]
    refine hI (A.starHom a) fun z b hb ↦ ?_
    have hca : A.comp (A.starHom b) a = 0 := ha z (A.starHom b) (I.starHom_mem hb)
    simpa [A.starHom_comp] using congrArg A.starHom hca
  · intro h x y a ha
    rw [← A.starHom_eq_zero]
    refine h (A.starHom a) fun z c hc ↦ ?_
    have hab : A.comp a (A.starHom c) = 0 := ha z (A.starHom c) (I.starHom_mem hc)
    simpa [A.starHom_comp] using congrArg A.starHom hab

/-- Left-annihilation form of essentiality. -/
theorem IsEssential.eq_zero_of_forall_comp_left_eq_zero {I : CStarIdeal A} (hI : I.IsEssential)
    {x y : A.Obj} {a : A.Hom x y} (ha : ∀ z (c : A.Hom y z), c ∈ I.hom y z → A.comp c a = 0) :
    a = 0 :=
  (I.isEssential_iff_left.mp hI) a ha

/-- Endomorphism detection criterion: an ideal `I` is essential iff right-annihilation by
endomorphisms in `I.hom x x` forces `a = 0` for any `a : A.Hom x y`. -/
theorem isEssential_iff_end (I : CStarIdeal A) :
    I.IsEssential ↔
      ∀ ⦃x y : A.Obj⦄ (a : A.Hom x y),
        (∀ b : A.Hom x x, b ∈ I.hom x x → A.comp a b = 0) → a = 0 := by
  constructor
  · intro hI x y a ha
    refine hI a fun z b hb ↦ ?_
    have hbb : A.comp b (A.starHom b) ∈ I.hom x x := I.comp_mem_right (A.starHom b) hb
    have h0 : A.comp a (A.comp b (A.starHom b)) = 0 := ha _ hbb
    rw [← A.comp_star_self_eq_zero_iff]
    calc A.comp (A.comp a b) (A.starHom (A.comp a b))
        = A.comp (A.comp a b) (A.comp (A.starHom b) (A.starHom a)) := by rw [A.starHom_comp]
      _ = A.comp (A.comp a (A.comp b (A.starHom b))) (A.starHom a) := by
          simp only [A.comp_assoc]
      _ = 0 := by rw [h0, A.zero_comp]
  · intro h x y a ha
    exact h a fun b hb ↦ ha x b hb

/-- Monotonicity of essentiality: any ideal containing an essential ideal is essential. -/
theorem IsEssential.mono {I J : CStarIdeal A} (hI : I.IsEssential) (hIJ : I ≤ J) :
    J.IsEssential :=
  fun _ _ a ha ↦ hI a fun z b hb ↦ ha z b (hIJ z _ hb)

/-- The improper ideal `⊤` is always essential. -/
theorem isEssential_top (A : CStarCategory.{u, v}) : (⊤ : CStarIdeal A).IsEssential :=
  fun _ _ _ ha ↦ A.eq_zero_of_forall_comp_right_eq_zero fun {w} b ↦ ha w b trivial

/-- Zero-intersection criterion for essential ideals: if `I` is an essential $C^*$-ideal of `A`
and `J` is any $C^*$-ideal satisfying `J ⊓ I = ⊥`, then `J = ⊥`. -/
theorem eq_bot_of_inf_eq_bot {I J : CStarIdeal A} (hI : I.IsEssential) (hJI : J ⊓ I = ⊥) :
    J = ⊥ := by
  refine le_bot_iff.mp fun x y c hc ↦ ?_
  rw [bot_hom, Submodule.mem_bot]
  refine hI c fun z b hb ↦ ?_
  have hmem : A.comp c b ∈ (J ⊓ I).hom z y := ⟨J.comp_mem_right b hc, I.comp_mem_left c hb⟩
  rw [hJI, bot_hom, Submodule.mem_bot] at hmem
  exact hmem

end CStarIdeal

/-! ### Ideal-relative topology on morphism spaces -/

namespace CStarCategory

variable (A : CStarCategory.{u, v})

/-- Relative topology on `A.Hom x y` generated by a family of morphism subsets `B : ∀ u v, Set
(A.Hom u v)`, defined as the coarsest topology making all right multiplications `a ↦ A.comp a b`
(`b ∈ B w x`) and left multiplications `a ↦ A.comp c a` (`c ∈ B y z`) continuous. -/
@[instance_reducible]
def relativeTopology (B : ∀ u v : A.Obj, Set (A.Hom u v)) (x y : A.Obj) :
    TopologicalSpace (A.Hom x y) :=
  (⨅ (w : A.Obj) (b : B w x), TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp a b.val)
    inferInstance) ⊓
  (⨅ (z : A.Obj) (c : B y z), TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp c.val a)
    inferInstance)

lemma relativeTopology_def (B : ∀ u v : A.Obj, Set (A.Hom u v)) (x y : A.Obj) :
    A.relativeTopology B x y =
      (⨅ (w : A.Obj) (b : B w x),
        TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp a b.val) inferInstance) ⊓
      (⨅ (z : A.Obj) (c : B y z),
        TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp c.val a) inferInstance) :=
  rfl

/-- Filter convergence characterization for `CStarCategory.relativeTopology`. -/
theorem tendsto_relativeTopology_iff {B : ∀ u v : A.Obj, Set (A.Hom u v)} {x y : A.Obj}
    {ι : Type*} {f : ι → A.Hom x y} {l : Filter ι} {a : A.Hom x y} :
    Filter.Tendsto f l (@nhds _ (A.relativeTopology B x y) a) ↔
      (∀ w (b : B w x), Filter.Tendsto (fun i ↦ A.comp (f i) b.val) l (nhds (A.comp a b.val))) ∧
      (∀ z (c : B y z), Filter.Tendsto (fun i ↦ A.comp c.val (f i)) l (nhds (A.comp c.val a))) := by
  have h_nhds := @nhds_inf (A.Hom x y)
    (⨅ (w : A.Obj) (b : B w x),
      TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp a' b.val) inferInstance)
    (⨅ (z : A.Obj) (c : B y z),
      TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp c.val a') inferInstance)
    a
  rw [relativeTopology_def, h_nhds, Filter.tendsto_inf]
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff,
    Function.comp_def]

/-- The norm topology on `A.Hom x y` is finer than `A.relativeTopology B x y` (expressed as `≤` in
the `TopologicalSpace` lattice). -/
theorem norm_le_relativeTopology (B : ∀ u v : A.Obj, Set (A.Hom u v)) (x y : A.Obj) :
    (inferInstance : TopologicalSpace (A.Hom x y)) ≤ A.relativeTopology B x y := by
  refine le_inf (le_iInf₂ fun w b ↦ ?_) (le_iInf₂ fun z c ↦ ?_)
  · exact ((A.compCLM (x := w) (y := x) (z := y)).flip b.val).continuous.le_induced
  · exact (A.compCLM (x := x) c.val).continuous.le_induced

end CStarCategory

namespace CStarIdeal

variable {A : CStarCategory.{u, v}}

/-- The `I`-relative topology on `A.Hom x y` generated by seminorms `a ↦ ‖A.comp a b‖`
(`b ∈ I.hom w x`) and `a ↦ ‖A.comp c a‖` (`c ∈ I.hom y z`). -/
@[instance_reducible]
def relativeTopology (I : CStarIdeal A) (x y : A.Obj) : TopologicalSpace (A.Hom x y) :=
  A.relativeTopology (fun u v ↦ (I.hom u v : Set (A.Hom u v))) x y

lemma relativeTopology_def (I : CStarIdeal A) (x y : A.Obj) :
    I.relativeTopology x y =
      A.relativeTopology (fun u v ↦ (I.hom u v : Set (A.Hom u v))) x y := rfl

/-- Net/filter convergence characterization for the `I`-relative topology on `A.Hom x y`. -/
theorem tendsto_relativeTopology_iff (I : CStarIdeal A) {x y : A.Obj}
    {ι : Type*} {f : ι → A.Hom x y} {l : Filter ι} {a : A.Hom x y} :
    Filter.Tendsto f l (@nhds _ (I.relativeTopology x y) a) ↔
      (∀ w (b : I.hom w x),
        Filter.Tendsto (fun i ↦ A.comp (f i) b.val) l (nhds (A.comp a b.val))) ∧
      (∀ z (c : I.hom y z),
        Filter.Tendsto (fun i ↦ A.comp c.val (f i)) l (nhds (A.comp c.val a))) :=
  A.tendsto_relativeTopology_iff

/-- The norm topology on `A.Hom x y` is finer than the `I`-relative topology (`norm ≤ rel`). -/
theorem norm_le_relativeTopology (I : CStarIdeal A) (x y : A.Obj) :
    (inferInstance : TopologicalSpace (A.Hom x y)) ≤ I.relativeTopology x y :=
  A.norm_le_relativeTopology _ x y

/-- Norm convergence in `A.Hom x y` implies convergence in the `I`-relative topology. -/
theorem tendsto_relativeTopology_of_norm (I : CStarIdeal A) {x y : A.Obj}
    {ι : Type*} {f : ι → A.Hom x y} {l : Filter ι} {a : A.Hom x y}
    (hf : Filter.Tendsto f l (nhds a)) :
    Filter.Tendsto f l (@nhds _ (I.relativeTopology x y) a) := by
  rw [I.tendsto_relativeTopology_iff]
  exact ⟨fun w b ↦ (((A.compCLM (x := w) (y := x) (z :=
      y)).flip b.val).continuous.tendsto a).comp hf,
    fun z c ↦ ((A.compCLM (x := x) c.val).continuous.tendsto a).comp hf⟩

/-- Antitonicity in the lattice order: a larger $C^*$-ideal induces a finer relative topology. -/
theorem relativeTopology_antitone {I J : CStarIdeal A} (hIJ : I ≤ J) (x y : A.Obj) :
    J.relativeTopology x y ≤ I.relativeTopology x y := by
  refine le_inf (le_iInf₂ fun w b ↦ ?_) (le_iInf₂ fun z c ↦ ?_)
  · exact inf_le_left.trans
      (iInf_le_of_le w (iInf_le _ (⟨b.val, hIJ w x b.property⟩ : (J.hom w x : Set (A.Hom w x)))))
  · exact inf_le_right.trans
      (iInf_le_of_le z (iInf_le _ (⟨c.val, hIJ y z c.property⟩ : (J.hom y z : Set (A.Hom y z)))))

private lemma relativeTopology_le_induced_right (I : CStarIdeal A) {x y w : A.Obj}
    (b : I.hom w x) :
    I.relativeTopology x y ≤
      TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp a b.val) inferInstance := by
  rw [relativeTopology_def, CStarCategory.relativeTopology_def]
  exact inf_le_left.trans
    (iInf_le_of_le w (iInf_le _ (⟨b.val, b.property⟩ : (I.hom w x : Set (A.Hom w x)))))

private lemma relativeTopology_le_induced_left (I : CStarIdeal A) {x y z : A.Obj}
    (c : I.hom y z) :
    I.relativeTopology x y ≤
      TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp c.val a) inferInstance := by
  rw [relativeTopology_def, CStarCategory.relativeTopology_def]
  exact inf_le_right.trans
    (iInf_le_of_le z (iInf_le _ (⟨c.val, c.property⟩ : (I.hom y z : Set (A.Hom y z)))))

/-- Continuity of left multiplication `a ↦ A.comp f a` with respect to the `I`-relative
topology. -/
theorem continuous_comp_left_relativeTopology (I : CStarIdeal A) {x y z : A.Obj}
    (f : A.Hom y z) :
    @Continuous (A.Hom x y) (A.Hom x z) (I.relativeTopology x y) (I.relativeTopology x z)
      (fun a ↦ A.comp f a) := by
  refine (continuous_iff_le_induced (t₁ := I.relativeTopology x y)
    (t₂ := I.relativeTopology x z)).mpr ?_
  simp only [I.relativeTopology_def x z, CStarCategory.relativeTopology_def, induced_inf,
    induced_iInf, induced_compose]
  refine le_inf (le_iInf₂ fun w b ↦ ?_) (le_iInf₂ fun z' c ↦ ?_)
  · have hcomp : TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp a' b.val) inferInstance ≤
        TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp f (A.comp a' b.val)) inferInstance :=
      (induced_mono (A.compCLM (x := w) f).continuous.le_induced).trans_eq induced_compose
    refine (I.relativeTopology_le_induced_right ⟨b.val, b.property⟩).trans ?_
    simpa only [Function.comp_def, A.comp_assoc] using hcomp
  · have hcf : A.comp c.val f ∈ I.hom y z' := I.comp_mem_right f c.property
    simpa only [Function.comp_def, A.comp_assoc] using
      I.relativeTopology_le_induced_left ⟨A.comp c.val f, hcf⟩

/-- Continuity of right multiplication `a ↦ A.comp a g` with respect to the `I`-relative
topology. -/
theorem continuous_comp_right_relativeTopology (I : CStarIdeal A) {w x y : A.Obj}
    (g : A.Hom w x) :
    @Continuous (A.Hom x y) (A.Hom w y) (I.relativeTopology x y) (I.relativeTopology w y)
      (fun a ↦ A.comp a g) := by
  refine (continuous_iff_le_induced (t₁ := I.relativeTopology x y)
    (t₂ := I.relativeTopology w y)).mpr ?_
  simp only [I.relativeTopology_def w y, CStarCategory.relativeTopology_def, induced_inf,
    induced_iInf, induced_compose]
  refine le_inf (le_iInf₂ fun w' b ↦ ?_) (le_iInf₂ fun z c ↦ ?_)
  · have hgb : A.comp g b.val ∈ I.hom w' x := I.comp_mem_left g b.property
    simpa only [Function.comp_def, A.comp_assoc] using
      I.relativeTopology_le_induced_right ⟨A.comp g b.val, hgb⟩
  · have hcomp : TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp c.val a') inferInstance ≤
        TopologicalSpace.induced (fun a' : A.Hom x y ↦ A.comp (A.comp c.val a') g) inferInstance :=
      (induced_mono ((A.compCLM (x := w) (y := x) (z := z)).flip g).continuous.le_induced).trans_eq
        induced_compose
    refine (I.relativeTopology_le_induced_left ⟨c.val, c.property⟩).trans ?_
    simpa only [Function.comp_def, A.comp_assoc] using hcomp

/-- Continuity of the involution `starHom` with respect to the `I`-relative topology. -/
theorem continuous_starHom_relativeTopology (I : CStarIdeal A) (x y : A.Obj) :
    @Continuous (A.Hom x y) (A.Hom y x) (I.relativeTopology x y) (I.relativeTopology y x)
      A.starHom := by
  have hstar_cont : ∀ u v : A.Obj, Continuous (@A.starHom u v) := fun u v ↦
    (Isometry.of_dist_eq fun f g ↦ by
      simp only [dist_eq_norm, ← A.starHom_sub, A.norm_starHom]).continuous
  refine (continuous_iff_le_induced (t₁ := I.relativeTopology x y)
    (t₂ := I.relativeTopology y x)).mpr ?_
  simp only [I.relativeTopology_def y x, CStarCategory.relativeTopology_def, induced_inf,
    induced_iInf, induced_compose]
  refine le_inf (le_iInf₂ fun w b ↦ ?_) (le_iInf₂ fun z c ↦ ?_)
  · have hcomp :
        TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp (A.starHom b.val) a) inferInstance ≤
          TopologicalSpace.induced (fun a : A.Hom x y ↦ A.starHom (A.comp (A.starHom b.val) a))
            inferInstance :=
      (induced_mono (hstar_cont x w).le_induced).trans_eq induced_compose
    refine (I.relativeTopology_le_induced_left ⟨A.starHom b.val, I.starHom_mem b.property⟩).trans ?_
    simpa only [Function.comp_def, A.starHom_comp, A.starHom_involutive] using hcomp
  · have hcomp :
        TopologicalSpace.induced (fun a : A.Hom x y ↦ A.comp a (A.starHom c.val)) inferInstance ≤
          TopologicalSpace.induced (fun a : A.Hom x y ↦ A.starHom (A.comp a (A.starHom c.val)))
            inferInstance :=
      (induced_mono (hstar_cont z y).le_induced).trans_eq induced_compose
    refine (I.relativeTopology_le_induced_right ⟨A.starHom c.val, I.starHom_mem c.property⟩).trans
        ?_
    simpa only [Function.comp_def, A.starHom_comp, A.starHom_involutive] using hcomp

/-- When `I` is an essential $C^*$-ideal of `A`, the `I`-relative topology on every morphism space
`A.Hom x y` is Hausdorff (`T2Space`). -/
theorem t2Space_relativeTopology_of_isEssential {I : CStarIdeal A} (hI : I.IsEssential)
    (x y : A.Obj) : @T2Space (A.Hom x y) (I.relativeTopology x y) := by
  rw [@t2Space_iff_disjoint_nhds _ (I.relativeTopology x y)]
  intro a₁ a₂ hne
  have hdiff : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
  have h_exists : ∃ (w : A.Obj) (b : I.hom w x), A.comp a₁ b.val ≠ A.comp a₂ b.val := by
    by_contra h_all
    push Not at h_all
    refine hdiff (hI (a₁ - a₂) fun w b hb ↦ ?_)
    rw [A.sub_comp, sub_eq_zero]
    exact h_all w ⟨b, hb⟩
  obtain ⟨w, b, hne_b⟩ := h_exists
  have hcont : @Continuous (A.Hom x y) (A.Hom w y) (I.relativeTopology x y) inferInstance
      (fun a ↦ A.comp a b.val) :=
    (continuous_iff_le_induced (t₁ := I.relativeTopology x y) (t₂ := inferInstance)).mpr
      (I.relativeTopology_le_induced_right b)
  have hdisj : Disjoint (nhds (A.comp a₁ b.val)) (nhds (A.comp a₂ b.val)) :=
    disjoint_nhds_nhds.mpr hne_b
  exact (Filter.disjoint_comap hdisj).mono
    (@Continuous.tendsto _ _ (I.relativeTopology x y) inferInstance _ hcont a₁).le_comap
    (@Continuous.tendsto _ _ (I.relativeTopology x y) inferInstance _ hcont a₂).le_comap

end CStarIdeal

/-! ### $C^*$-equivalence vs unitary equivalence of unital $C^*$-categories -/

/-- Data of a $C^*$-equivalence between two unital $C^*$-categories `A` and `B`: unital
$C^*$-functors `functor : A → B` and `inverse : B → A` equipped with invertible natural
transformations `unit : id_A ≅ inverse ∘ functor` and `counit : functor ∘ inverse ≅ id_B`. -/
structure CStarEquivalence (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂})
    [A.HasIdentities] [B.HasIdentities] where
  /-- Forward $C^*$-functor `A → B`. -/
  functor : CStarFunctor A B
  /-- Backward $C^*$-functor `B → A`. -/
  inverse : CStarFunctor B A
  /-- Unitality of `functor`. -/
  isUnital_functor : functor.IsUnitalFunctor
  /-- Unitality of `inverse`. -/
  isUnital_inverse : inverse.IsUnitalFunctor
  /-- Unit family of morphisms `x → inverse.obj (functor.obj x)`. -/
  unit : ∀ x : A.Obj, A.Hom x (inverse.obj (functor.obj x))
  /-- Invertibility of each component of `unit`. -/
  unit_isIso : ∀ x : A.Obj, A.IsIso (unit x)
  /-- Naturality of `unit`. -/
  unit_naturality : ∀ {x y : A.Obj} (f : A.Hom x y),
    A.comp (unit y) f = A.comp (inverse.map (functor.map f)) (unit x)
  /-- Counit family of morphisms `functor.obj (inverse.obj y) → y`. -/
  counit : ∀ y : B.Obj, B.Hom (functor.obj (inverse.obj y)) y
  /-- Invertibility of each component of `counit`. -/
  counit_isIso : ∀ y : B.Obj, B.IsIso (counit y)
  /-- Naturality of `counit`. -/
  counit_naturality : ∀ {x y : B.Obj} (g : B.Hom x y),
    B.comp (counit y) (functor.map (inverse.map g)) = B.comp g (counit x)

namespace CStarCategory

/-- Intertwining of continuous functional calculus: if self-adjoint endomorphisms `a : A.Hom x x`
and `b : A.Hom y y` intertwine a morphism `f : A.Hom x y` (`A.comp b f = A.comp f a`), then
`cfc g b` and `cfc g a` intertwine `f` for every `g : ℝ → ℝ` continuous on
`spectrum ℝ a ∪ spectrum ℝ b`. -/
theorem comp_cfc_eq_cfc_comp {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    {a : A.Hom x x} {b : A.Hom y y} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (f : A.Hom x y) (hfab : A.comp b f = A.comp f a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (spectrum ℝ a ∪ spectrum ℝ b)) :
    A.comp (cfc g b) f = A.comp f (cfc g a) := by
  let K : Set ℝ := spectrum ℝ a ∪ spectrum ℝ b
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact ℝ a).union (spectrum.isCompact ℝ b))
  let G : C(K, ℝ) := ⟨fun t ↦ g t.val, continuousOn_iff_continuous_domRestrict.mp hg⟩
  let inclA : C(spectrum ℝ a, K) := ContinuousMap.inclusion Set.subset_union_left
  let inclB : C(spectrum ℝ b, K) := ContinuousMap.inclusion Set.subset_union_right
  have h_precomp : ∀ {S : Set ℝ} [CompactSpace S] (ι : C(S, K)),
      Continuous (fun F : C(K, ℝ) ↦ F.comp ι) := fun ι ↦
    Metric.continuous_iff.mpr fun F ε hε ↦ ⟨ε, hε, fun G hG ↦ by
      rw [ContinuousMap.dist_lt_iff hε]
      intro t
      exact (ContinuousMap.dist_apply_le_dist (ι t)).trans_lt hG⟩
  have hG : ∀ F : C(K, ℝ),
      A.comp (cfcHom hb (F.comp inclB)) f = A.comp f (cfcHom ha (F.comp inclA)) := by
    intro F
    induction F using ContinuousMap.induction_on_of_compact with
    | const r =>
      have ha' : cfcHom ha ((ContinuousMap.const K r).comp inclA) = algebraMap ℝ (A.Hom x x) r :=
        AlgHomClass.commutes (cfcHom ha) r
      have hb' : cfcHom hb ((ContinuousMap.const K r).comp inclB) = algebraMap ℝ (A.Hom y y) r :=
        AlgHomClass.commutes (cfcHom hb) r
      rw [ha', hb', IsScalarTower.algebraMap_apply ℝ ℂ (A.Hom x x) r,
        IsScalarTower.algebraMap_apply ℝ ℂ (A.Hom y y) r,
        Algebra.algebraMap_eq_smul_one (A := A.Hom x x),
        Algebra.algebraMap_eq_smul_one (A := A.Hom y y),
        end_one_def, end_one_def, A.smul_comp, A.comp_smul, A.idObj_comp, A.comp_idObj]
    | id =>
      have ha' : cfcHom ha ((ContinuousMap.restrict K (.id ℝ)).comp inclA) = a :=
        cfcHom_id ha
      have hb' : cfcHom hb ((ContinuousMap.restrict K (.id ℝ)).comp inclB) = b :=
        cfcHom_id hb
      rw [ha', hb', hfab]
    | star_id =>
      have hstar : star (ContinuousMap.restrict K (.id ℝ)) = ContinuousMap.restrict K (.id ℝ) := by
        ext t; simp
      rw [hstar]
      have ha' : cfcHom ha ((ContinuousMap.restrict K (.id ℝ)).comp inclA) = a :=
        cfcHom_id ha
      have hb' : cfcHom hb ((ContinuousMap.restrict K (.id ℝ)).comp inclB) = b :=
        cfcHom_id hb
      rw [ha', hb', hfab]
    | add F₁ F₂ hF₁ hF₂ =>
      simp only [ContinuousMap.add_comp, map_add, A.add_comp, A.comp_add, hF₁, hF₂]
    | mul F₁ F₂ hF₁ hF₂ =>
      simp only [ContinuousMap.mul_comp, map_mul, BanachStarCategory.end_mul_def]
      rw [A.comp_assoc, hF₂, ← A.comp_assoc, hF₁, A.comp_assoc]
    | frequently F hF =>
      have hcontL : Continuous (fun H : C(K, ℝ) ↦ A.comp (cfcHom hb (H.comp inclB)) f) :=
        ((A.compCLM (x := x) (y := y) (z := y)).flip f).continuous.comp
          ((cfcHom_continuous hb).comp (h_precomp inclB))
      have hcontR : Continuous (fun H : C(K, ℝ) ↦ A.comp f (cfcHom ha (H.comp inclA))) :=
        (A.compCLM (x := x) f).continuous.comp
          ((cfcHom_continuous ha).comp (h_precomp inclA))
      rw [← Set.mem_ofPred (p := fun H : C(K, ℝ) ↦
            A.comp (cfcHom hb (H.comp inclB)) f = A.comp f (cfcHom ha (H.comp inclA))),
          ← (isClosed_eq hcontL hcontR).closure_eq]
      exact mem_closure_of_frequently_of_tendsto hF (continuous_id.tendsto F)
  have hGa : cfc g a = cfcHom ha (G.comp inclA) := by
    rw [cfc_apply g a (ha := ha) (hf := hg.mono Set.subset_union_left)]
    congr 1
  have hGb : cfc g b = cfcHom hb (G.comp inclB) := by
    rw [cfc_apply g b (ha := hb) (hf := hg.mono Set.subset_union_right)]
    congr 1
  rw [hGa, hGb]
  exact hG G

/-- Naturality of polar modification: if `α : ∀ x, B.Hom (F.obj x) (G.obj x)` is a natural
transformation between $C^*$-functors with invertible components (`B.IsIso (α x)`), then its
componentwise polar modification `u x = α x ∘ (α x^* ∘ α x)^{-1/2}` is also natural. -/
theorem polar_naturality {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    [B.HasIdentities] {F G : CStarFunctor A B}
    (α : ∀ x : A.Obj, B.Hom (F.obj x) (G.obj x))
    (h_iso : ∀ x : A.Obj, B.IsIso (α x))
    (h_nat : ∀ {x y : A.Obj} (f : A.Hom x y),
      B.comp (α y) (F.map f) = B.comp (G.map f) (α x))
    {x y : A.Obj} (f : A.Hom x y) :
    B.comp (B.comp (α y) (CFC.rpow (B.comp (B.starHom (α y)) (α y)) (-(1 / 2 : ℝ)))) (F.map f) =
      B.comp (G.map f)
        (B.comp (α x) (CFC.rpow (B.comp (B.starHom (α x)) (α x)) (-(1 / 2 : ℝ)))) := by
  let s : ∀ z : A.Obj, B.Hom (F.obj z) (F.obj z) := fun z ↦ B.comp (B.starHom (α z)) (α z)
  have hs_nonneg : ∀ z, 0 ≤ s z := fun z ↦ B.star_comp_self_nonneg (α z)
  have hs_unit : ∀ z, IsUnit (s z) := fun z ↦ B.isUnit_star_comp_self_of_isIso (h_iso z)
  have h_star_nat : B.comp (F.map f) (B.starHom (α x)) =
      B.comp (B.starHom (α y)) (G.map f) := by
    have h1 := congrArg B.starHom (h_nat (A.starHom f))
    simpa [F.map_starHom, G.map_starHom, B.starHom_comp] using h1
  have hs_nat : B.comp (s y) (F.map f) = B.comp (F.map f) (s x) := by
    calc B.comp (s y) (F.map f)
        = B.comp (B.starHom (α y)) (B.comp (α y) (F.map f)) := B.comp_assoc _ _ _
      _ = B.comp (B.starHom (α y)) (B.comp (G.map f) (α x)) := by rw [h_nat f]
      _ = B.comp (B.comp (B.starHom (α y)) (G.map f)) (α x) := (B.comp_assoc _ _ _).symm
      _ = B.comp (B.comp (F.map f) (B.starHom (α x))) (α x) := by rw [h_star_nat]
      _ = B.comp (F.map f) (s x) := B.comp_assoc _ _ _
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
      (spectrum ℝ (s x) ∪ spectrum ℝ (s y)) := by
    refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_
    rcases ht with htx | hty
    · exact ne_of_gt (lt_of_le_of_ne (spectrum_nonneg_of_nonneg (hs_nonneg x) htx)
        fun h ↦ spectrum.zero_notMem ℝ (hs_unit x) (h ▸ htx))
    · exact ne_of_gt (lt_of_le_of_ne (spectrum_nonneg_of_nonneg (hs_nonneg y) hty)
        fun h ↦ spectrum.zero_notMem ℝ (hs_unit y) (h ▸ hty))
  have hr_nat : B.comp (CFC.rpow (s y) (-(1 / 2 : ℝ))) (F.map f) =
      B.comp (F.map f) (CFC.rpow (s x) (-(1 / 2 : ℝ))) := by
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (hs_nonneg y),
      CFC.rpow_eq_cfc_real (hs_nonneg x)]
    exact B.comp_cfc_eq_cfc_comp (hs_nonneg x).isSelfAdjoint (hs_nonneg y).isSelfAdjoint
      (F.map f) hs_nat hcont
  calc B.comp (B.comp (α y) (CFC.rpow (s y) (-(1 / 2 : ℝ)))) (F.map f)
      = B.comp (α y) (B.comp (CFC.rpow (s y) (-(1 / 2 : ℝ))) (F.map f)) := B.comp_assoc _ _ _
    _ = B.comp (α y) (B.comp (F.map f) (CFC.rpow (s x) (-(1 / 2 : ℝ)))) := by rw [hr_nat]
    _ = B.comp (B.comp (α y) (F.map f)) (CFC.rpow (s x) (-(1 / 2 : ℝ))) :=
        (B.comp_assoc _ _ _).symm
    _ = B.comp (B.comp (G.map f) (α x)) (CFC.rpow (s x) (-(1 / 2 : ℝ))) := by rw [h_nat f]
    _ = B.comp (G.map f) (B.comp (α x) (CFC.rpow (s x) (-(1 / 2 : ℝ)))) := B.comp_assoc _ _ _

/-- Convert a unitary equivalence of unital $C^*$-categories into a $C^*$-equivalence. -/
def UnitaryEquivalence.toCStarEquivalence {A : CStarCategory.{u₁, v₁}}
    {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] [B.HasIdentities]
    (e : UnitaryEquivalence A B) : CStarEquivalence A B where
  functor := e.functor
  inverse := e.inverse
  isUnital_functor := e.isUnital_functor
  isUnital_inverse := e.isUnital_inverse
  unit x := (e.unitIso x).hom
  unit_isIso x := (e.unitIso x).isUnitary.isIso
  unit_naturality f := e.unitIso_naturality f
  counit y := (e.counitIso y).hom
  counit_isIso y := (e.counitIso y).isUnitary.isIso
  counit_naturality g := e.counitIso_naturality g

/-- Convert a $C^*$-equivalence of unital $C^*$-categories into a unitary equivalence via
componentwise polar modification of the unit and counit isomorphisms. -/
noncomputable def _root_.CStarEquivalence.toUnitaryEquivalence {A : CStarCategory.{u₁, v₁}}
    {B : CStarCategory.{u₂, v₂}} [A.HasIdentities] [B.HasIdentities]
    (e : CStarEquivalence A B) : UnitaryEquivalence A B where
  functor := e.functor
  inverse := e.inverse
  isUnital_functor := e.isUnital_functor
  isUnital_inverse := e.isUnital_inverse
  unitIso x :=
    ⟨A.comp (e.unit x) (CFC.rpow (A.comp (A.starHom (e.unit x)) (e.unit x)) (-(1 / 2 : ℝ))),
      (A.iso_polar_isUnitary (e.unit_isIso x)).1,
      (A.iso_polar_isUnitary (e.unit_isIso x)).2⟩
  unitIso_naturality f :=
    polar_naturality (F := CStarFunctor.id A) (G := e.inverse.comp e.functor)
      e.unit e.unit_isIso (fun f' ↦ e.unit_naturality f') f
  counitIso y :=
    ⟨B.comp (e.counit y) (CFC.rpow (B.comp (B.starHom (e.counit y)) (e.counit y)) (-(1 / 2 : ℝ))),
      (B.iso_polar_isUnitary (e.counit_isIso y)).1,
      (B.iso_polar_isUnitary (e.counit_isIso y)).2⟩
  counitIso_naturality g :=
    polar_naturality (F := e.functor.comp e.inverse) (G := CStarFunctor.id B)
      e.counit e.counit_isIso (fun g' ↦ e.counit_naturality g') g

/-- Two unital $C^*$-categories are unitarily equivalent if and only if they are
$C^*$-equivalent. -/
theorem nonempty_unitaryEquivalence_iff_nonempty_cstarEquivalence
    (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂})
    [A.HasIdentities] [B.HasIdentities] :
    Nonempty (UnitaryEquivalence A B) ↔ Nonempty (CStarEquivalence A B) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toCStarEquivalence⟩, fun ⟨e⟩ ↦ ⟨e.toUnitaryEquivalence⟩⟩

end CStarCategory

/-! ### Non-vacuity witnesses -/

namespace CStarIdeal

open scoped ZeroAtInfty

/-- Positive non-vacuity witness: the improper ideal `⊤` on `ofCStarAlgebra ℂ` has nontrivial
ambient morphism spaces and is essential. -/
theorem isEssential_top_ofCStarAlgebra_complex :
    Nontrivial ((CStarCategory.ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (⊤ : CStarIdeal (CStarCategory.ofCStarAlgebra.{0, 0} ℂ)).IsEssential :=
  ⟨inferInstanceAs (Nontrivial ℂ), isEssential_top (CStarCategory.ofCStarAlgebra.{0, 0} ℂ)⟩

/-- Negative non-vacuity witness: the zero ideal `⊥` on `ofCStarAlgebra ℂ` has nontrivial ambient
morphism spaces and is not essential. -/
theorem not_isEssential_bot_ofCStarAlgebra_complex :
    Nontrivial ((CStarCategory.ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      ¬ (⊥ : CStarIdeal (CStarCategory.ofCStarAlgebra.{0, 0} ℂ)).IsEssential := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun h ↦ ?_⟩
  let u : (CStarCategory.ofCStarAlgebra.{0, 0} ℂ).Obj := PUnit.unit
  let oneH : (CStarCategory.ofCStarAlgebra.{0, 0} ℂ).Hom u u := (1 : ℂ)
  have h1 : oneH = 0 :=
    h (x := u) (y := u) oneH fun _ b hb ↦ by
      let b' : ℂ := b
      have hb0 : b' = 0 := (Submodule.mem_bot ℂ).mp hb
      change (1 : ℂ) * b' = 0
      rw [hb0, mul_zero]
  exact one_ne_zero (show (1 : ℂ) = 0 from h1)

/-- Construct a `CStarIdeal` on `CStarCategory.ofCStarAlgebra R` from a norm-closed two-sided
$*$-ideal `J : Submodule ℂ R`. -/
def ofCStarAlgebra (R : Type v) [NonUnitalCStarAlgebra R] (J : Submodule ℂ R)
    (hclosed : IsClosed (J : Set R))
    (hmul_left : ∀ f g : R, g ∈ J → f * g ∈ J)
    (hmul_right : ∀ g h : R, g ∈ J → g * h ∈ J)
    (hstar : ∀ f : R, f ∈ J → star f ∈ J) :
    CStarIdeal (CStarCategory.ofCStarAlgebra.{u, v} R) where
  hom _ _ := J
  isClosed_hom _ _ := hclosed
  comp_mem_left := fun {_ _ _} f {_} hg ↦ hmul_left f _ hg
  comp_mem_right := fun {_ _ _} {_} h hg ↦ hmul_right _ h hg
  starHom_mem := fun {_ _ _} hf ↦ hstar _ hf

/-- Proper essential ideal witness: the augmentation kernel `C₀(ℕ, ℂ)` inside the minimal
unitization `Unitization ℂ C₀(ℕ, ℂ)` forms a proper (`≠ ⊥`, `≠ ⊤`) essential $C^*$-ideal of
`ofCStarAlgebra (Unitization ℂ C₀(ℕ, ℂ))`. -/
noncomputable def zeroAtInftyUnitizationIdeal :
    CStarIdeal (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))) :=
  ofCStarAlgebra (Unitization ℂ C₀(ℕ, ℂ))
    (LinearMap.ker
      ({ toFun := fun a : Unitization ℂ C₀(ℕ, ℂ) ↦ a.fst
         map_add' := Unitization.fst_add
         map_smul' := Unitization.fst_smul } : Unitization ℂ C₀(ℕ, ℂ) →ₗ[ℂ] ℂ))
    (isClosed_singleton.preimage Unitization.continuous_fst)
    (fun f g hg ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hg ⊢
      simp [hg])
    (fun g h hg ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hg ⊢
      simp [hg])
    (fun f hf ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hf ⊢
      simp [hf])

@[simp, grind =]
lemma mem_zeroAtInftyUnitizationIdeal_hom
    {x y : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Obj}
    {a : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Hom x y} :
    a ∈ zeroAtInftyUnitizationIdeal.hom x y ↔
      (let a' : Unitization ℂ C₀(ℕ, ℂ) := a; a'.fst = 0) := by
  let a' : Unitization ℂ C₀(ℕ, ℂ) := a
  change a' ∈ LinearMap.ker
    ({ toFun := fun z : Unitization ℂ C₀(ℕ, ℂ) ↦ z.fst
       map_add' := Unitization.fst_add
       map_smul' := Unitization.fst_smul } : Unitization ℂ C₀(ℕ, ℂ) →ₗ[ℂ] ℂ) ↔ a'.fst = 0
  rw [LinearMap.mem_ker]
  rfl

/-- The augmentation kernel `C₀(ℕ, ℂ)` inside `ofCStarAlgebra (Unitization ℂ C₀(ℕ, ℂ))` is
nontrivial, proper, and essential. -/
theorem isEssential_zeroAtInfty_unitization :
    zeroAtInftyUnitizationIdeal ≠ ⊥ ∧ zeroAtInftyUnitizationIdeal ≠ ⊤ ∧
      zeroAtInftyUnitizationIdeal.IsEssential := by
  let u : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Obj := PUnit.unit
  let δ : ℕ → C₀(ℕ, ℂ) := fun n ↦
    { toFun := fun k ↦ if k = n then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [Filter.eventually_gt_atTop n] with k hk
        simp [hk.ne'] }
  have hδ_ne : ∀ n : ℕ, (Unitization.inr (δ n) : Unitization ℂ C₀(ℕ, ℂ)) ≠ 0 := fun n h ↦ by
    have h0 := congrArg (fun x : Unitization ℂ C₀(ℕ, ℂ) ↦ x.snd n) h
    simp [δ] at h0
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    let δ0 : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Hom u u :=
      Unitization.inr (δ 0)
    have hmem : δ0 ∈ zeroAtInftyUnitizationIdeal.hom u u :=
      mem_zeroAtInftyUnitizationIdeal_hom.mpr (by simp [δ0])
    rw [hbot, bot_hom] at hmem
    exact hδ_ne 0 ((Submodule.mem_bot ℂ).mp hmem)
  · intro htop
    let oneH : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Hom u u :=
      (1 : Unitization ℂ C₀(ℕ, ℂ))
    have hmem : oneH ∈ zeroAtInftyUnitizationIdeal.hom u u := by
      rw [htop]; trivial
    have hfst : (1 : Unitization ℂ C₀(ℕ, ℂ)).fst = 0 :=
      mem_zeroAtInftyUnitizationIdeal_hom.mp hmem
    simp at hfst
  · intro x y a ha
    let a' : Unitization ℂ C₀(ℕ, ℂ) := a
    have h_val : ∀ n : ℕ, a'.fst + a'.snd n = 0 := fun n ↦ by
      let δn : (CStarCategory.ofCStarAlgebra.{0, 0} (Unitization ℂ C₀(ℕ, ℂ))).Hom u x :=
        Unitization.inr (δ n)
      have hδn_mem : δn ∈ zeroAtInftyUnitizationIdeal.hom u x :=
        mem_zeroAtInftyUnitizationIdeal_hom.mpr (by simp [δn])
      have hmul : a' * Unitization.inr (δ n) = 0 := ha u δn hδn_mem
      have heval := congrArg (fun z : Unitization ℂ C₀(ℕ, ℂ) ↦ z.snd n) hmul
      rw [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr] at heval
      simpa [a', δ] using heval
    have hlim0 : Filter.Tendsto (a'.snd : ℕ → ℂ) Filter.atTop (nhds 0) := by
      simpa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
        ZeroAtInftyContinuousMapClass.zero_at_infty a'.snd
    have hlim_neg : Filter.Tendsto (a'.snd : ℕ → ℂ) Filter.atTop (nhds (-a'.fst)) :=
      (tendsto_const_nhds (x := -a'.fst)).congr fun n ↦
        (eq_neg_of_add_eq_zero_right (h_val n)).symm
    have hfst0 : a'.fst = 0 := neg_eq_zero.mp (tendsto_nhds_unique hlim_neg hlim0)
    have ha0 : a' = 0 := by
      refine Unitization.ext hfst0 ?_
      ext n
      simpa [hfst0] using h_val n
    exact ha0

end CStarIdeal
