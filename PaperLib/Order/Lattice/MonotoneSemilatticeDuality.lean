module

public import PaperLib.Order.Lattice.SemilatticeDuality

/-!
# Categorical Duality for Monotone Expansions of Meet-Semilattices with Top

This module develops the topological and categorical duality between monotone expansions of
meet-semilattices with top and $mS$-spaces via multirelations and monotone meet-relations,
building on the semilattice duality of Celani and González (*A Categorical Duality for
Semilattices and Lattices*, Appl. Categor. Struct. 28 (2020), 853–875) and following Calomino,
Menchón, and Zuluaga Botero (*A Topological Duality for Monotone Expansions of Semilattices*,
Appl. Categor. Struct. 30 (2022), 1257–1282). All results are proved under standard Lean axioms.

## References

* B. Gimenez, G. Pelaitay, W. Zuluaga, *A Stone-type duality for semilattices with adjunctions*,
  arXiv:2412.02063 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Order

section MonotoneSemilatticeAlgebra

/-- A monotone expansion of a meet-semilattice with top `A`: a unary monotone operation
`op : A → A`. -/
structure MonotoneSemilattice (A : Type u) [SemilatticeInf A] [OrderTop A] : Type u where
  /-- Unary monotone operation on `A`. -/
  op : A → A
  /-- Monotonicity of `op`. -/
  monotone' : Monotone op

namespace MonotoneSemilattice

/-- Trivial monotone expansion of `A` given by the identity map. -/
def id (A : Type u) [SemilatticeInf A] [OrderTop A] : MonotoneSemilattice A :=
  ⟨_root_.id, monotone_id⟩

variable {A : Type u} [SemilatticeInf A] [OrderTop A]

@[ext] theorem ext {M₁ M₂ : MonotoneSemilattice A} (h : ∀ a, M₁.op a = M₂.op a) : M₁ = M₂ := by
  cases M₁; cases M₂; congr; exact funext h

/-- Monotonicity of the distinguished unary operation `M.op`. -/
theorem monotone (M : MonotoneSemilattice A) : Monotone M.op := M.monotone'

/-- Every monotone operation satisfies `M.op (a ⊓ b) ≤ M.op a ⊓ M.op b`. -/
theorem map_inf_le (M : MonotoneSemilattice A) (a b : A) :
    M.op (a ⊓ b) ≤ M.op a ⊓ M.op b :=
  le_inf (M.monotone inf_le_left) (M.monotone inf_le_right)

@[simp] lemma id_op (a : A) : (MonotoneSemilattice.id A).op a = a := by rfl

end MonotoneSemilattice

/-- A homomorphism of monotone meet-semilattices with top: an `InfTopHom` commuting with `op`. -/
structure MonotoneSemilatticeHom {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (M₁ : MonotoneSemilattice A₁) (M₂ : MonotoneSemilattice A₂) extends InfTopHom A₁ A₂ where
  /-- Commutation with the unary monotone operation. -/
  map_op' : ∀ a : A₁, toFun (M₁.op a) = M₂.op (toFun a)

namespace MonotoneSemilatticeHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃]
  {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂} {M₃ : MonotoneSemilattice A₃}

instance instFunLike : FunLike (MonotoneSemilatticeHom M₁ M₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f; obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g; congr

instance instInfHomClass : InfHomClass (MonotoneSemilatticeHom M₁ M₂) A₁ A₂ where
  map_inf f := f.map_inf'

instance instTopHomClass : TopHomClass (MonotoneSemilatticeHom M₁ M₂) A₁ A₂ where
  map_top f := f.map_top'

@[ext] lemma ext {f g : MonotoneSemilatticeHom M₁ M₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] lemma coe_toInfTopHom (f : MonotoneSemilatticeHom M₁ M₂) : ⇑f.toInfTopHom = f := by rfl

@[simp] lemma coe_mk (f : InfTopHom A₁ A₂) (hf : ∀ a, f (M₁.op a) = M₂.op (f a)) :
    ⇑(MonotoneSemilatticeHom.mk f hf) = f := by rfl

/-- Construct a `MonotoneSemilatticeHom` from an `InfTopHom` commuting with `op`. -/
def ofInfTopHom (f : InfTopHom A₁ A₂) (hf : ∀ a, f (M₁.op a) = M₂.op (f a)) :
    MonotoneSemilatticeHom M₁ M₂ := ⟨f, hf⟩

@[simp] lemma coe_ofInfTopHom (f : InfTopHom A₁ A₂) (hf : ∀ a, f (M₁.op a) = M₂.op (f a)) :
    ⇑(ofInfTopHom f hf) = f := by rfl

/-- Homomorphisms preserve the top element. -/
theorem map_top (f : MonotoneSemilatticeHom M₁ M₂) : f ⊤ = ⊤ := f.map_top'

/-- Homomorphisms preserve binary meets. -/
theorem map_inf (f : MonotoneSemilatticeHom M₁ M₂) (a b : A₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.map_inf' a b

@[simp] lemma map_op (f : MonotoneSemilatticeHom M₁ M₂) (a : A₁) : f (M₁.op a) = M₂.op (f a) :=
  f.map_op' a

/-- Every `MonotoneSemilatticeHom` is monotone. -/
theorem mono (f : MonotoneSemilatticeHom M₁ M₂) : Monotone f := fun _ _ hab ↦ by
  rw [← inf_eq_left, ← f.map_inf, inf_eq_left.mpr hab]

/-- Identity morphism on a monotone meet-semilattice with top. -/
def id (M : MonotoneSemilattice A₁) : MonotoneSemilatticeHom M M where
  toInfTopHom := InfTopHom.id A₁
  map_op' _ := rfl

/-- Composition of morphisms of monotone meet-semilattices with top. -/
def comp (g : MonotoneSemilatticeHom M₂ M₃) (f : MonotoneSemilatticeHom M₁ M₂) :
    MonotoneSemilatticeHom M₁ M₃ where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_op' a := by change g (f (M₁.op a)) = M₃.op (g (f a)); rw [f.map_op, g.map_op]

@[simp] lemma id_apply (M : MonotoneSemilattice A₁) (a : A₁) : id M a = a := by rfl

@[simp] lemma comp_apply (g : MonotoneSemilatticeHom M₂ M₃) (f : MonotoneSemilatticeHom M₁ M₂)
    (a : A₁) : g.comp f a = g (f a) := by rfl

@[simp] lemma comp_id (f : MonotoneSemilatticeHom M₁ M₂) : f.comp (id M₁) = f :=
  ext fun _ ↦ rfl

@[simp] lemma id_comp (f : MonotoneSemilatticeHom M₁ M₂) : (id M₂).comp f = f :=
  ext fun _ ↦ rfl

@[simp] lemma comp_assoc {A₄ : Type*} [SemilatticeInf A₄] [OrderTop A₄]
    {M₄ : MonotoneSemilattice A₄} (h : MonotoneSemilatticeHom M₃ M₄)
    (g : MonotoneSemilatticeHom M₂ M₃) (f : MonotoneSemilatticeHom M₁ M₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

end MonotoneSemilatticeHom

/-- An isomorphism of monotone meet-semilattices with top: an `OrderIso` commuting with `op`. -/
structure MonotoneSemilatticeEquiv {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (M₁ : MonotoneSemilattice A₁) (M₂ : MonotoneSemilattice A₂) extends A₁ ≃o A₂ where
  /-- Commutation with the unary monotone operation. -/
  map_op' : ∀ a : A₁, toFun (M₁.op a) = M₂.op (toFun a)

namespace MonotoneSemilatticeEquiv

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃]
  {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂} {M₃ : MonotoneSemilattice A₃}

instance instEquivLike : EquivLike (MonotoneSemilatticeEquiv M₁ M₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ he₁ => cases e₂ with | mk e₂ he₂ =>
      have he : e₁ = e₂ := DFunLike.coe_injective h₁; subst he; rfl

instance instOrderIsoClass : OrderIsoClass (MonotoneSemilatticeEquiv M₁ M₂) A₁ A₂ where
  map_le_map_iff e := e.map_rel_iff'

/-- Underlying `OrderIso` of a `MonotoneSemilatticeEquiv`. -/
def toOrderIso (e : MonotoneSemilatticeEquiv M₁ M₂) : A₁ ≃o A₂ := e.toRelIso

@[ext] lemma ext {e₁ e₂ : MonotoneSemilatticeEquiv M₁ M₂} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] lemma coe_toOrderIso (e : MonotoneSemilatticeEquiv M₁ M₂) : ⇑e.toOrderIso = e := by rfl

@[simp] lemma map_op (e : MonotoneSemilatticeEquiv M₁ M₂) (a : A₁) : e (M₁.op a) = M₂.op (e a) :=
  e.map_op' a

/-- Reflexivity isomorphism on a monotone meet-semilattice with top. -/
def refl (M : MonotoneSemilattice A₁) : MonotoneSemilatticeEquiv M M where
  toRelIso := OrderIso.refl A₁
  map_op' _ := rfl

/-- Inverse of a `MonotoneSemilatticeEquiv`. -/
def symm (e : MonotoneSemilatticeEquiv M₁ M₂) : MonotoneSemilatticeEquiv M₂ M₁ where
  toRelIso := e.toOrderIso.symm
  map_op' b := by
    apply e.injective
    have h₁ : e (e.toOrderIso.symm (M₂.op b)) = M₂.op b := e.toOrderIso.apply_symm_apply _
    have h₂ : e (e.toOrderIso.symm b) = b := e.toOrderIso.apply_symm_apply b
    change e (e.toOrderIso.symm (M₂.op b)) = e (M₁.op (e.toOrderIso.symm b))
    rw [h₁, e.map_op, h₂]

/-- Composition of `MonotoneSemilatticeEquiv`s. -/
def trans (e₁ : MonotoneSemilatticeEquiv M₁ M₂) (e₂ : MonotoneSemilatticeEquiv M₂ M₃) :
    MonotoneSemilatticeEquiv M₁ M₃ where
  toRelIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_op' a := by change e₂ (e₁ (M₁.op a)) = M₃.op (e₂ (e₁ a)); rw [e₁.map_op, e₂.map_op]

/-- Forgetful conversion from `MonotoneSemilatticeEquiv` to `MonotoneSemilatticeHom`. -/
def toHom (e : MonotoneSemilatticeEquiv M₁ M₂) : MonotoneSemilatticeHom M₁ M₂ where
  toInfTopHom := e.toOrderIso.toInfTopHom
  map_op' := e.map_op'

@[simp] lemma refl_apply (M : MonotoneSemilattice A₁) (a : A₁) : refl M a = a := by rfl

@[simp] lemma symm_apply_apply (e : MonotoneSemilatticeEquiv M₁ M₂) (a : A₁) :
    e.symm (e a) = a := e.toOrderIso.symm_apply_apply a

@[simp] lemma apply_symm_apply (e : MonotoneSemilatticeEquiv M₁ M₂) (b : A₂) :
    e (e.symm b) = b := e.toOrderIso.apply_symm_apply b

@[simp] lemma trans_apply (e₁ : MonotoneSemilatticeEquiv M₁ M₂)
    (e₂ : MonotoneSemilatticeEquiv M₂ M₃) (a : A₁) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl

@[simp] lemma coe_toHom (e : MonotoneSemilatticeEquiv M₁ M₂) : ⇑e.toHom = e := by rfl

/-- Upgrade a bijective `MonotoneSemilatticeHom` to a `MonotoneSemilatticeEquiv`. -/
noncomputable def ofBijective (f : MonotoneSemilatticeHom M₁ M₂) (hf : Function.Bijective f) :
    MonotoneSemilatticeEquiv M₁ M₂ where
  toRelIso :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := fun {a b} ↦
        ⟨fun hle ↦ by
          change f a ≤ f b at hle
          exact inf_eq_left.mp (hf.1 (by rw [f.map_inf, inf_eq_left.mpr hle])),
         fun hle ↦ f.mono hle⟩ }
  map_op' := f.map_op'

@[simp] lemma coe_ofBijective (f : MonotoneSemilatticeHom M₁ M₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := by rfl

end MonotoneSemilatticeEquiv

open CategoryTheory

/-- Category `MonotoneSemilatticeCat.{u}` of monotone meet-semilattices with top. -/
structure MonotoneSemilatticeCat : Type (u + 1) where
  /-- Underlying meet-semilattice with top. -/
  carrier : Type u
  [semilatticeInf : SemilatticeInf carrier]
  [orderTop : OrderTop carrier]
  /-- Distinguished monotone expansion on `carrier`. -/
  str : MonotoneSemilattice carrier

attribute [instance] MonotoneSemilatticeCat.semilatticeInf MonotoneSemilatticeCat.orderTop

namespace MonotoneSemilatticeCat

instance instCoeSort : CoeSort MonotoneSemilatticeCat.{u} (Type u) := ⟨carrier⟩

/-- Wrap a `MonotoneSemilattice A` into `Order.MonotoneSemilatticeCat`. -/
@[expose] def of (A : Type u) [SemilatticeInf A] [OrderTop A] (M : MonotoneSemilattice A) :
    MonotoneSemilatticeCat.{u} := ⟨A, M⟩

instance instCategory : Category MonotoneSemilatticeCat.{u} where
  Hom A B := MonotoneSemilatticeHom A.str B.str
  id A := MonotoneSemilatticeHom.id A.str
  comp f g := g.comp f

@[simp] lemma id_eq_id (A : MonotoneSemilatticeCat.{u}) :
    (𝟙 A : MonotoneSemilatticeHom A.str A.str) = MonotoneSemilatticeHom.id A.str := by rfl

@[simp] lemma comp_eq_comp {A B C : MonotoneSemilatticeCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : MonotoneSemilatticeHom A.str C.str) = g.comp f := by rfl

/-- Construct a categorical isomorphism in `MonotoneSemilatticeCat` from a
`MonotoneSemilatticeEquiv`. -/
def isoOfEquiv {A B : MonotoneSemilatticeCat.{u}} (e : MonotoneSemilatticeEquiv A.str B.str) :
    A ≅ B where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := MonotoneSemilatticeHom.ext fun a ↦ by simp [comp_eq_comp, id_eq_id]
  inv_hom_id := MonotoneSemilatticeHom.ext fun b ↦ by simp [comp_eq_comp, id_eq_id]

end MonotoneSemilatticeCat

end MonotoneSemilatticeAlgebra

section MSpaces

/-- Family `subbasicIntersections K` ($\mathcal{Z}(X)$) of arbitrary intersections of elements of
the subbase `K`. -/
def subbasicIntersections {X : Type*} (K : Set (Set X)) : Set (Set X) :=
  {Z | ∃ 𝒜 ⊆ K, Z = ⋂₀ 𝒜}

/-- Definitional unfolding of `Order.subbasicIntersections`. -/
theorem subbasicIntersections_def {X : Type*} (K : Set (Set X)) :
    subbasicIntersections K = {Z | ∃ 𝒜 ⊆ K, Z = ⋂₀ 𝒜} := by rfl

@[simp] lemma mem_subbasicIntersections_iff {X : Type*} {K : Set (Set X)} {Z : Set X} :
    Z ∈ subbasicIntersections K ↔ ∃ 𝒜 ⊆ K, Z = ⋂₀ 𝒜 := by rfl

/-- Every element of `K` belongs to `subbasicIntersections K`. -/
theorem subset_subbasicIntersections {X : Type*} (K : Set (Set X)) :
    K ⊆ subbasicIntersections K := fun U hU ↦
  ⟨{U}, Set.singleton_subset_iff.mpr hU, (Set.sInter_singleton U).symm⟩

/-- `Set.univ` belongs to `subbasicIntersections K` as the empty intersection. -/
theorem univ_mem_subbasicIntersections {X : Type*} (K : Set (Set X)) :
    Set.univ ∈ subbasicIntersections K :=
  ⟨∅, Set.empty_subset _, Set.sInter_empty.symm⟩

/-- Any intersection of a subfamily of `K` belongs to `subbasicIntersections K`. -/
theorem sInter_mem_subbasicIntersections {X : Type*} {K : Set (Set X)} {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜 ⊆ K) : ⋂₀ 𝒜 ∈ subbasicIntersections K := ⟨𝒜, h𝒜, rfl⟩

/-- Hit family `hitSubbasicIntersections K U` ($L_U$) of subbasic intersections meeting `U`. -/
def hitSubbasicIntersections {X : Type*} (K : Set (Set X)) (U : Set X) : Set (Set X) :=
  {Z | Z ∈ subbasicIntersections K ∧ (Z ∩ U).Nonempty}

/-- Definitional unfolding of `Order.hitSubbasicIntersections`. -/
theorem hitSubbasicIntersections_def {X : Type*} (K : Set (Set X)) (U : Set X) :
    hitSubbasicIntersections K U = {Z | Z ∈ subbasicIntersections K ∧ (Z ∩ U).Nonempty} := by rfl

@[simp] lemma mem_hitSubbasicIntersections_iff {X : Type*} {K : Set (Set X)} {U Z : Set X} :
    Z ∈ hitSubbasicIntersections K U ↔ Z ∈ subbasicIntersections K ∧ (Z ∩ U).Nonempty := by rfl

/-- Monotonicity of `hitSubbasicIntersections K` in the target set `U`. -/
theorem hitSubbasicIntersections_mono {X : Type*} (K : Set (Set X)) {U V : Set X} (h : U ⊆ V) :
    hitSubbasicIntersections K U ⊆ hitSubbasicIntersections K V := fun _ hZ ↦
  ⟨hZ.1, hZ.2.mono (Set.inter_subset_inter_right _ h)⟩

/-- Modal operator `modalOp K R U` ($m_R(U)$) induced by a multirelation `R ⊆ X × Set Y`. -/
def modalOp {X Y : Type*} (K : Set (Set Y)) (R : Set (X × Set Y)) (U : Set Y) : Set X :=
  {x | ∀ Z, (x, Z) ∈ R → Z ∈ hitSubbasicIntersections K U}

/-- Definitional unfolding of `Order.modalOp`. -/
theorem modalOp_def {X Y : Type*} (K : Set (Set Y)) (R : Set (X × Set Y)) (U : Set Y) :
    modalOp K R U = {x | ∀ Z, (x, Z) ∈ R → Z ∈ hitSubbasicIntersections K U} := by rfl

@[simp] lemma mem_modalOp_iff {X Y : Type*} {K : Set (Set Y)} {R : Set (X × Set Y)}
    {U : Set Y} {x : X} :
    x ∈ modalOp K R U ↔ ∀ Z, (x, Z) ∈ R → Z ∈ hitSubbasicIntersections K U := by rfl

/-- Monotonicity of `modalOp K R` in its set argument. -/
theorem modalOp_mono {X Y : Type*} (K : Set (Set Y)) (R : Set (X × Set Y)) {U V : Set Y}
    (h : U ⊆ V) : modalOp K R U ⊆ modalOp K R V := fun _ hx _ hR ↦
  hitSubbasicIntersections_mono K h (hx _ hR)

/-- Predicate expressing that a multirelation `R ⊆ X × Set X` makes `(S, R)` an $mS$-space. -/
def IsMSpace {X : Type*} [TopologicalSpace X] (S : SSpace X) (R : Set (X × Set X)) : Prop :=
  (∀ ⦃x Z⦄, (x, Z) ∈ R → Z ∈ subbasicIntersections S.subbase) ∧
  (∀ ⦃U⦄, U ∈ subbasicCompls S.subbase → modalOp S.subbase R U ∈ subbasicCompls S.subbase) ∧
  (∀ ⦃x Z⦄, (x, Z) ∈ R ↔ Z ∈ subbasicIntersections S.subbase ∧
    ∀ U ∈ subbasicCompls S.subbase, x ∈ modalOp S.subbase R U →
      Z ∈ hitSubbasicIntersections S.subbase U)

/-- Definitional unfolding of `Order.IsMSpace`. -/
theorem isMSpace_def {X : Type*} [TopologicalSpace X] (S : SSpace X) (R : Set (X × Set X)) :
    IsMSpace S R =
      ((∀ ⦃x Z⦄, (x, Z) ∈ R → Z ∈ subbasicIntersections S.subbase) ∧
       (∀ ⦃U⦄, U ∈ subbasicCompls S.subbase → modalOp S.subbase R U ∈ subbasicCompls S.subbase) ∧
       (∀ ⦃x Z⦄, (x, Z) ∈ R ↔ Z ∈ subbasicIntersections S.subbase ∧
         ∀ U ∈ subbasicCompls S.subbase, x ∈ modalOp S.subbase R U →
           Z ∈ hitSubbasicIntersections S.subbase U)) := by rfl

@[simp] lemma isMSpace_iff {X : Type*} [TopologicalSpace X] {S : SSpace X} {R : Set (X × Set X)} :
    IsMSpace S R ↔
      (∀ ⦃x Z⦄, (x, Z) ∈ R → Z ∈ subbasicIntersections S.subbase) ∧
      (∀ ⦃U⦄, U ∈ subbasicCompls S.subbase → modalOp S.subbase R U ∈ subbasicCompls S.subbase) ∧
      (∀ ⦃x Z⦄, (x, Z) ∈ R ↔ Z ∈ subbasicIntersections S.subbase ∧
        ∀ U ∈ subbasicCompls S.subbase, x ∈ modalOp S.subbase R U →
          Z ∈ hitSubbasicIntersections S.subbase U) := by rfl

/-- Characterization on subbasic open sets: for an $mS$-space `(S, R)` and `U ∈ S.subbase`,
`(x, U) ∈ R ↔ x ∉ modalOp S.subbase R Uᶜ`. -/
theorem IsMSpace.compl_mem_relImage_iff_not_mem_modalOp {X : Type*} [TopologicalSpace X]
    {S : SSpace X} {R : Set (X × Set X)} (hR : IsMSpace S R) {U : Set X} (hU : U ∈ S.subbase)
    (x : X) : (x, U) ∈ R ↔ x ∉ modalOp S.subbase R Uᶜ := by
  refine ⟨fun hxU hmem ↦ let ⟨_, hyU, hyUc⟩ := (hmem U hxU).2; hyUc hyU, fun hnot ↦ ?_⟩
  simp only [mem_modalOp_iff, mem_hitSubbasicIntersections_iff] at hnot
  push Not at hnot
  obtain ⟨Z, hxZ, hZ⟩ := hnot
  have hZsub : Z ⊆ U := fun z hzZ ↦ by
    by_contra hzU
    exact Set.not_nonempty_empty (hZ (hR.1 hxZ) ▸ (⟨z, hzZ, hzU⟩ : (Z ∩ Uᶜ).Nonempty))
  exact (hR.2.2).mpr ⟨subset_subbasicIntersections S.subbase hU, fun V _ hxV ↦
    ⟨subset_subbasicIntersections S.subbase hU,
      (hxV Z hxZ).2.mono (Set.inter_subset_inter_left V hZsub)⟩⟩

/-- An $mS$-space multirelation is uniquely determined by the action of `modalOp` on `S(X)`. -/
theorem IsMSpace.ext {X : Type*} [TopologicalSpace X] {S : SSpace X}
    {R₁ R₂ : Set (X × Set X)} (h₁ : IsMSpace S R₁) (h₂ : IsMSpace S R₂)
    (h : ∀ U ∈ subbasicCompls S.subbase, modalOp S.subbase R₁ U = modalOp S.subbase R₂ U) :
    R₁ = R₂ := by
  ext ⟨x, Z⟩; rw [h₁.2.2, h₂.2.2]
  exact and_congr_right fun _ ↦ forall₂_congr fun U hU ↦ by rw [h U hU]

/-- An $mS$-space: an $S$-space equipped with a multirelation `rel` satisfying `IsMSpace`. -/
structure MSpace (X : Type u) [TopologicalSpace X] : Type u where
  /-- Underlying $S$-space structure. -/
  toSSpace : SSpace X
  /-- Multirelation `R ⊆ X × Set X`. -/
  rel : Set (X × Set X)
  /-- Proof that `(toSSpace, rel)` satisfies the $mS$-space axioms. -/
  isMSpace : IsMSpace toSSpace rel

namespace MSpace

/-- Dual monotone meet-semilattice with top `S(X)` equipped with `modalOp` on an $mS$-space. -/
def DualMonotoneSemilattice {X : Type u} [TopologicalSpace X] (M : MSpace X) :
    MonotoneSemilattice M.toSSpace.DualSemilattice where
  op U := ⟨modalOp M.toSSpace.subbase M.rel U, M.isMSpace.2.1 U.property⟩
  monotone' _ _ hUV := modalOp_mono M.toSSpace.subbase M.rel hUV

@[simp] lemma coe_dualMonotoneSemilattice_op {X : Type u} [TopologicalSpace X] (M : MSpace X)
    (U : M.toSSpace.DualSemilattice) :
    ((M.DualMonotoneSemilattice.op U : M.toSSpace.DualSemilattice) : Set X) =
      modalOp M.toSSpace.subbase M.rel U := by rfl

end MSpace

end MSpaces

section SpectralMultirelation

/-- Spectral ideal `{a ∈ A | Disjoint (beta a) Z}` associated to a subset `Z` of
`SemilatticeSpectrum A`. -/
def specIdeal (A : Type*) [SemilatticeInf A] [OrderTop A]
    (Z : Set (SemilatticeSpectrum A)) : Set A :=
  {a | Disjoint (SemilatticeSpectrum.beta a) Z}

/-- Definitional unfolding of `Order.specIdeal`. -/
theorem specIdeal_def (A : Type*) [SemilatticeInf A] [OrderTop A]
    (Z : Set (SemilatticeSpectrum A)) :
    specIdeal A Z = {a | Disjoint (SemilatticeSpectrum.beta a) Z} := by rfl

@[simp] lemma mem_specIdeal_iff {A : Type*} [SemilatticeInf A] [OrderTop A]
    {Z : Set (SemilatticeSpectrum A)} {a : A} :
    a ∈ specIdeal A Z ↔ Disjoint (SemilatticeSpectrum.beta a) Z := by rfl

/-- Spectral multirelation `R_f` associated to a map `f : A → B`. -/
def dualMultirel {A B : Type*} [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (f : A → B) : Set (SemilatticeSpectrum B × Set (SemilatticeSpectrum A)) :=
  {p | p.2 ∈ subbasicIntersections (SemilatticeSpectrum.subbasicOpens A) ∧
    Disjoint (f ⁻¹' (p.1 : Set B)) (specIdeal A p.2)}

/-- Definitional unfolding of `Order.dualMultirel`. -/
theorem dualMultirel_def {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (f : A → B) :
    dualMultirel f = {p | p.2 ∈ subbasicIntersections (SemilatticeSpectrum.subbasicOpens A) ∧
      Disjoint (f ⁻¹' (p.1 : Set B)) (specIdeal A p.2)} := by rfl

@[simp] lemma mem_dualMultirel_iff {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] {f : A → B}
    {p : SemilatticeSpectrum B × Set (SemilatticeSpectrum A)} :
    p ∈ dualMultirel f ↔
      p.2 ∈ subbasicIntersections (SemilatticeSpectrum.subbasicOpens A) ∧
      Disjoint (f ⁻¹' (p.1 : Set B)) (specIdeal A p.2) := by rfl

/-- Modal action of `dualMultirel f` on `beta a`: for any monotone `f : A → B`,
`modalOp (subbasicOpens A) (dualMultirel f) (beta a) = beta (f a)`. -/
theorem modalOp_dualMultirel_beta {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] {f : A → B} (hf : Monotone f) (a : A) :
    modalOp (SemilatticeSpectrum.subbasicOpens A) (dualMultirel f)
      (SemilatticeSpectrum.beta a) = SemilatticeSpectrum.beta (f a) := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP Z hPZ ↦ ?_⟩
  · by_contra hfa
    have hmem : (P, (SemilatticeSpectrum.beta a)ᶜ) ∈ dualMultirel f := by
      refine ⟨subset_subbasicIntersections _ ⟨a, rfl⟩, Set.disjoint_left.mpr fun b hb hbI ↦ ?_⟩
      have hba : b ≤ a := SemilatticeSpectrum.beta_subset_beta_iff.mp
        (Set.disjoint_compl_right_iff_subset.mp hbI)
      exact hfa (P.mem_of_le (hf hba) hb)
    obtain ⟨_, hQc, hQ⟩ := (hP _ hmem).2
    exact hQc hQ
  · refine ⟨hPZ.1, ?_⟩
    obtain ⟨Q, hQa, hQZ⟩ := Set.not_disjoint_iff.mp fun hd ↦ Set.disjoint_left.mp hPZ.2 hP hd
    exact ⟨Q, hQZ, hQa⟩

/-- For every monotone endomap `f : A → A`, `(dualSSpace A, dualMultirel f)` is an $mS$-space. -/
theorem isMSpace_dualMultirel {A : Type*} [SemilatticeInf A] [OrderTop A]
    {f : A → A} (hf : Monotone f) :
    IsMSpace (SemilatticeSpectrum.dualSSpace A) (dualMultirel f) := by
  rw [isMSpace_iff, SemilatticeSpectrum.dualSSpace_subbase]
  refine ⟨fun _ _ h ↦ h.1, fun U hU ↦ ?_, fun P Z ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hU
    rw [modalOp_dualMultirel_beta hf a]
    exact SemilatticeSpectrum.beta_mem_subbasicCompls (f a)
  · refine ⟨fun hPZ ↦ ⟨hPZ.1, fun _ _ hP ↦ hP Z hPZ⟩, fun ⟨hZ, hall⟩ ↦ ⟨hZ, ?_⟩⟩
    refine Set.disjoint_left.mpr fun a ha haI ↦ ?_
    have hP : P ∈ modalOp (SemilatticeSpectrum.subbasicOpens A) (dualMultirel f)
        (SemilatticeSpectrum.beta a) := by rw [modalOp_dualMultirel_beta hf a]; exact ha
    obtain ⟨Q, hQZ, hQa⟩ := (hall _ (SemilatticeSpectrum.beta_mem_subbasicCompls a) hP).2
    exact Set.disjoint_left.mp haI hQa hQZ

/-- Dual $mS$-space of a monotone meet-semilattice with top `M`. -/
@[expose] def MonotoneSemilattice.dualMSpace {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) : MSpace (SemilatticeSpectrum A) where
  toSSpace := SemilatticeSpectrum.dualSSpace A
  rel := dualMultirel M.op
  isMSpace := isMSpace_dualMultirel M.monotone

@[simp] lemma MonotoneSemilattice.dualMSpace_toSSpace {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) :
    M.dualMSpace.toSSpace = SemilatticeSpectrum.dualSSpace A := by rfl

@[simp] lemma MonotoneSemilattice.dualMSpace_rel {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) :
    M.dualMSpace.rel = dualMultirel M.op := by rfl

/-- Canonical isomorphism `M ≃ M.dualMSpace.DualMonotoneSemilattice` induced by `beta`. -/
noncomputable def MonotoneSemilattice.betaEquiv {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) :
    MonotoneSemilatticeEquiv M M.dualMSpace.DualMonotoneSemilattice where
  toRelIso := SemilatticeSpectrum.betaOrderIso A
  map_op' a := Subtype.ext <| by
    have hL : (((SemilatticeSpectrum.betaOrderIso A (M.op a)) :
        (SemilatticeSpectrum.dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) =
        SemilatticeSpectrum.beta (M.op a) :=
      SemilatticeSpectrum.coe_betaOrderIso_apply A (M.op a)
    have hR0 : (((SemilatticeSpectrum.betaOrderIso A a) :
        (SemilatticeSpectrum.dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) =
        SemilatticeSpectrum.beta a :=
      SemilatticeSpectrum.coe_betaOrderIso_apply A a
    have hR1 : ((M.dualMSpace.DualMonotoneSemilattice.op
        (SemilatticeSpectrum.betaOrderIso A a) :
        M.dualMSpace.toSSpace.DualSemilattice) : Set (SemilatticeSpectrum A)) =
      modalOp M.dualMSpace.toSSpace.subbase M.dualMSpace.rel
        ((SemilatticeSpectrum.betaOrderIso A a :
          (SemilatticeSpectrum.dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) :=
      MSpace.coe_dualMonotoneSemilattice_op M.dualMSpace (SemilatticeSpectrum.betaOrderIso A a)
    have hR2 : modalOp M.dualMSpace.toSSpace.subbase M.dualMSpace.rel
        ((SemilatticeSpectrum.betaOrderIso A a :
          (SemilatticeSpectrum.dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) =
        SemilatticeSpectrum.beta (M.op a) := by
      rw [hR0, M.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase, M.dualMSpace_rel]
      exact modalOp_dualMultirel_beta M.monotone a
    exact hL.trans (hR1.trans hR2).symm

@[simp] lemma MonotoneSemilattice.coe_betaEquiv_apply {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) (a : A) :
    ((M.betaEquiv a : (SemilatticeSpectrum.dualSSpace A).DualSemilattice) :
      Set (SemilatticeSpectrum A)) = SemilatticeSpectrum.beta a := by
  exact SemilatticeSpectrum.coe_betaOrderIso_apply A a

end SpectralMultirelation

section MonotoneMeetRelationsAndDuality

/-- A binary relation `T ⊆ X₁ × X₂` is a monotone meet-relation from `M₁` to `M₂` if it is a
meet-relation between the underlying $S$-spaces whose core operator commutes with `modalOp`. -/
def IsMonotoneMeetRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : MSpace X₁) (M₂ : MSpace X₂) (T : Set (X₁ × X₂)) : Prop :=
  IsMeetRelation M₁.toSSpace M₂.toSSpace T ∧
    ∀ U ∈ subbasicCompls M₂.toSSpace.subbase,
      SetRel.core T (modalOp M₂.toSSpace.subbase M₂.rel U) =
        modalOp M₁.toSSpace.subbase M₁.rel (SetRel.core T U)

/-- Definitional unfolding of `Order.IsMonotoneMeetRelation`. -/
theorem isMonotoneMeetRelation_def {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : MSpace X₁) (M₂ : MSpace X₂) (T : Set (X₁ × X₂)) :
    IsMonotoneMeetRelation M₁ M₂ T =
      (IsMeetRelation M₁.toSSpace M₂.toSSpace T ∧
        ∀ U ∈ subbasicCompls M₂.toSSpace.subbase,
          SetRel.core T (modalOp M₂.toSSpace.subbase M₂.rel U) =
            modalOp M₁.toSSpace.subbase M₁.rel (SetRel.core T U)) := by rfl

@[simp] lemma isMonotoneMeetRelation_iff {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {T : Set (X₁ × X₂)} :
    IsMonotoneMeetRelation M₁ M₂ T ↔
      IsMeetRelation M₁.toSSpace M₂.toSSpace T ∧
        ∀ U ∈ subbasicCompls M₂.toSSpace.subbase,
          SetRel.core T (modalOp M₂.toSSpace.subbase M₂.rel U) =
            modalOp M₁.toSSpace.subbase M₁.rel (SetRel.core T U) := by rfl

namespace IsMonotoneMeetRelation

/-- Forgetful projection to the underlying `Order.IsMeetRelation`. -/
theorem isMeetRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMonotoneMeetRelation M₁ M₂ T) : IsMeetRelation M₁.toSSpace M₂.toSSpace T := hT.1

/-- Dual homomorphism `SetRel.core T : S(X₂) → S(X₁)` of monotone meet-semilattices with top. -/
def boxHom {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMonotoneMeetRelation M₁ M₂ T) :
    MonotoneSemilatticeHom M₂.DualMonotoneSemilattice M₁.DualMonotoneSemilattice where
  toInfTopHom := hT.1.boxHom
  map_op' U := Subtype.ext <| by
    change ((hT.1.boxHom (M₂.DualMonotoneSemilattice.op U) :
      M₁.toSSpace.DualSemilattice) : Set X₁) =
      ((M₁.DualMonotoneSemilattice.op (hT.1.boxHom U) :
        M₁.toSSpace.DualSemilattice) : Set X₁)
    rw [IsMeetRelation.coe_boxHom_apply, MSpace.coe_dualMonotoneSemilattice_op,
      MSpace.coe_dualMonotoneSemilattice_op, IsMeetRelation.coe_boxHom_apply]
    exact hT.2 U U.property

@[simp] lemma coe_boxHom_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMonotoneMeetRelation M₁ M₂ T) (U : M₂.toSSpace.DualSemilattice) :
    ((hT.boxHom U : M₁.toSSpace.DualSemilattice) : Set X₁) = SetRel.core T U :=
  IsMeetRelation.coe_boxHom_apply hT.1 U

/-- Two monotone meet-relations with the same dual homomorphism are equal. -/
theorem ext {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {T₁ T₂ : Set (X₁ × X₂)}
    (h₁ : IsMonotoneMeetRelation M₁ M₂ T₁) (h₂ : IsMonotoneMeetRelation M₁ M₂ T₂)
    (h : h₁.boxHom = h₂.boxHom) : T₁ = T₂ :=
  h₁.1.ext h₂.1 (congrArg MonotoneSemilatticeHom.toInfTopHom h)

/-- The dual specialization relation `dualSpecRel X` is a monotone meet-relation on `M`. -/
theorem dualSpecRel {X : Type*} [TopologicalSpace X] (M : MSpace X) :
    IsMonotoneMeetRelation M M (Order.dualSpecRel X) :=
  ⟨isMeetRelation_dualSpecRel M.toSSpace, fun U hU ↦ by
    rw [core_dualSpecRel M.toSSpace (M.isMSpace.2.1 hU), core_dualSpecRel M.toSSpace hU]⟩

/-- Composition of monotone meet-relations via `meetRelComp` is a monotone meet-relation. -/
theorem comp {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    {M₁ : MSpace X₁} {M₂ : MSpace X₂} {M₃ : MSpace X₃}
    {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)}
    (hT : IsMonotoneMeetRelation M₂ M₃ T) (hR : IsMonotoneMeetRelation M₁ M₂ R) :
    IsMonotoneMeetRelation M₁ M₃ (meetRelComp M₃.toSSpace T R) :=
  ⟨hT.1.comp hR.1, fun U hU ↦ by
    rw [core_meetRelComp M₃.toSSpace T R (M₃.isMSpace.2.1 hU), hT.2 U hU,
      hR.2 (SetRel.core T U) (hT.1.1 hU), ← core_meetRelComp M₃.toSSpace T R hU]⟩

end IsMonotoneMeetRelation

/-- An `InfTopHom` commutes with monotone operations if and only if its dual relation
`dualHomRel h` is a monotone meet-relation between the dual $mS$-spaces. -/
theorem monotoneSemilatticeHom_iff_isMonotoneMeetRelation_dualHomRel {A₁ A₂ : Type*}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (M₁ : MonotoneSemilattice A₁) (M₂ : MonotoneSemilattice A₂) (h : InfTopHom A₁ A₂) :
    (∀ a, h (M₁.op a) = M₂.op (h a)) ↔
      IsMonotoneMeetRelation M₂.dualMSpace M₁.dualMSpace (dualHomRel h) := by
  refine ⟨fun hcomm ↦ ⟨isMeetRelation_dualHomRel h, fun U hU ↦ ?_⟩, fun hrel a ↦ ?_⟩
  · simp only [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
      MonotoneSemilattice.dualMSpace_rel] at hU ⊢
    obtain ⟨a, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hU
    rw [modalOp_dualMultirel_beta M₁.monotone a, core_dualHomRel_beta h (M₁.op a),
      core_dualHomRel_beta h a, modalOp_dualMultirel_beta M₂.monotone (h a), hcomm a]
  · have heq := hrel.2 (SemilatticeSpectrum.beta a) (by
      rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
      exact SemilatticeSpectrum.beta_mem_subbasicCompls a)
    simp only [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
      MonotoneSemilattice.dualMSpace_rel] at heq
    rw [modalOp_dualMultirel_beta M₁.monotone a, core_dualHomRel_beta h (M₁.op a),
      core_dualHomRel_beta h a, modalOp_dualMultirel_beta M₂.monotone (h a)] at heq
    exact SemilatticeSpectrum.beta_injective heq

/-- The counit meet-relation `counitMeetRel M.toSSpace` is a monotone meet-relation. -/
theorem isMonotoneMeetRelation_counitMeetRel {X : Type u} [TopologicalSpace X] (M : MSpace X) :
    IsMonotoneMeetRelation M.DualMonotoneSemilattice.dualMSpace M (counitMeetRel M.toSSpace) := by
  refine ⟨isMeetRelation_counitMeetRel M.toSSpace, fun U hU ↦ ?_⟩
  let u : M.toSSpace.DualSemilattice := ⟨U, hU⟩
  rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    MonotoneSemilattice.dualMSpace_rel]
  have h1 : SetRel.core (counitMeetRel M.toSSpace) (modalOp M.toSSpace.subbase M.rel U) =
      SemilatticeSpectrum.beta (M.DualMonotoneSemilattice.op u) :=
    core_counitMeetRel M.toSSpace (M.DualMonotoneSemilattice.op u)
  rw [h1, core_counitMeetRel M.toSSpace u,
    modalOp_dualMultirel_beta M.DualMonotoneSemilattice.monotone u]

/-- The inverse counit meet-relation `counitMeetRelInv M.toSSpace` is a monotone meet-relation. -/
theorem isMonotoneMeetRelation_counitMeetRelInv {X : Type u} [TopologicalSpace X] (M : MSpace X) :
    IsMonotoneMeetRelation M M.DualMonotoneSemilattice.dualMSpace
      (counitMeetRelInv M.toSSpace) := by
  refine ⟨isMeetRelation_counitMeetRelInv M.toSSpace, fun V hV ↦ ?_⟩
  simp only [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    MonotoneSemilattice.dualMSpace_rel] at hV ⊢
  obtain ⟨u, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hV
  rw [modalOp_dualMultirel_beta M.DualMonotoneSemilattice.monotone u,
    core_counitMeetRelInv M.toSSpace (M.DualMonotoneSemilattice.op u),
    core_counitMeetRelInv M.toSSpace u, MSpace.coe_dualMonotoneSemilattice_op]

open CategoryTheory

/-- Category `MSpaceCat.{u}` of $mS$-spaces and monotone meet-relations. -/
structure MSpaceCat : Type (u + 1) where
  /-- Underlying topological space of the $mS$-space. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  /-- Distinguished $mS$-space structure on `carrier`. -/
  str : MSpace carrier

attribute [instance] MSpaceCat.topologicalSpace

namespace MSpaceCat

instance instCoeSort : CoeSort MSpaceCat.{u} (Type u) := ⟨carrier⟩

/-- Wrap an `Order.MSpace X` into `Order.MSpaceCat`. -/
@[expose] def of (X : Type u) [TopologicalSpace X] (M : MSpace X) : MSpaceCat.{u} := ⟨X, M⟩

instance instCategory : Category MSpaceCat.{u} where
  Hom X Y := {T : Set (X × Y) // IsMonotoneMeetRelation X.str Y.str T}
  id X := ⟨dualSpecRel X, IsMonotoneMeetRelation.dualSpecRel X.str⟩
  comp R T := ⟨meetRelComp _ T.val R.val, T.property.comp R.property⟩
  id_comp f := Subtype.ext (meetRelComp_dualSpecRel
    (f : {U : Set _ // IsMonotoneMeetRelation _ _ U}).property.isMeetRelation)
  comp_id f := Subtype.ext (dualSpecRel_meetRelComp
    (f : {U : Set _ // IsMonotoneMeetRelation _ _ U}).property.isMeetRelation)
  assoc R T W := Subtype.ext (meetRelComp_assoc
    (W : {U : Set _ // IsMonotoneMeetRelation _ _ U}).property.isMeetRelation
    (T : {U : Set _ // IsMonotoneMeetRelation _ _ U}).property.isMeetRelation
    (R : {U : Set _ // IsMonotoneMeetRelation _ _ U}).property.isMeetRelation)

/-- Underlying binary relation of a morphism in `Order.MSpaceCat`. -/
@[expose] def homRel {X Y : MSpaceCat.{u}} (R : X ⟶ Y) : Set (X × Y) :=
  (R : {T : Set (X × Y) // IsMonotoneMeetRelation X.str Y.str T}).val

/-- Proof that a morphism in `Order.MSpaceCat` is a monotone meet-relation. -/
theorem hom_isMonotoneMeetRelation {X Y : MSpaceCat.{u}} (R : X ⟶ Y) :
    IsMonotoneMeetRelation X.str Y.str (homRel R) :=
  (R : {T : Set (X × Y) // IsMonotoneMeetRelation X.str Y.str T}).property

/-- Construct a morphism in `Order.MSpaceCat` from a monotone meet-relation. -/
@[expose] def homMk {X Y : MSpaceCat.{u}} (T : Set (X × Y))
    (hT : IsMonotoneMeetRelation X.str Y.str T) : X ⟶ Y :=
  show {R : Set (X × Y) // IsMonotoneMeetRelation X.str Y.str R} from ⟨T, hT⟩

@[ext] lemma hom_ext {X Y : MSpaceCat.{u}} {R T : X ⟶ Y} (h : homRel R = homRel T) : R = T :=
  Subtype.ext h

@[simp] lemma id_rel (X : MSpaceCat.{u}) : homRel (𝟙 X) = dualSpecRel X := by rfl

@[simp] lemma comp_rel {X Y Z : MSpaceCat.{u}} (R : X ⟶ Y) (T : Y ⟶ Z) :
    homRel (R ≫ T) = meetRelComp Z.str.toSSpace (homRel T) (homRel R) := by rfl

@[simp] lemma homRel_homMk {X Y : MSpaceCat.{u}} (T : Set (X × Y))
    (hT : IsMonotoneMeetRelation X.str Y.str T) : homRel (homMk T hT) = T := by rfl

end MSpaceCat

/-- Contravariant spectral functor `MonotoneSemilatticeCat.{u}ᵒᵖ ⥤ MSpaceCat.{u}` sending `M` to
`M.dualMSpace` and `h` to `dualHomRel h.toInfTopHom`. -/
def MonotoneSemilatticeCat.toMSpaceCat : MonotoneSemilatticeCat.{u}ᵒᵖ ⥤ MSpaceCat.{u} where
  obj A := MSpaceCat.of (SemilatticeSpectrum A.unop) A.unop.str.dualMSpace
  map h := MSpaceCat.homMk (dualHomRel h.unop.toInfTopHom)
    ((monotoneSemilatticeHom_iff_isMonotoneMeetRelation_dualHomRel _ _ _).mp h.unop.map_op')
  map_id A := MSpaceCat.hom_ext (by
    rw [MSpaceCat.id_rel]; dsimp only [MSpaceCat.homRel, MSpaceCat.homMk]
    rw [CategoryTheory.unop_id, MonotoneSemilatticeCat.id_eq_id]
    exact dualHomRel_id A.unop)
  map_comp f g := MSpaceCat.hom_ext (by
    rw [MSpaceCat.comp_rel]; dsimp only [MSpaceCat.homRel, MSpaceCat.homMk]
    rw [CategoryTheory.unop_comp, MonotoneSemilatticeCat.comp_eq_comp]
    exact dualHomRel_comp f.unop.toInfTopHom g.unop.toInfTopHom)

/-- Contravariant functor `MSpaceCat.{u} ⥤ MonotoneSemilatticeCat.{u}ᵒᵖ` sending `X` to
`X.str.DualMonotoneSemilattice` and `T` to `boxHom T`. -/
def MSpaceCat.toMonotoneSemilatticeCat : MSpaceCat.{u} ⥤ MonotoneSemilatticeCat.{u}ᵒᵖ where
  obj X := Opposite.op
    (MonotoneSemilatticeCat.of X.str.toSSpace.DualSemilattice X.str.DualMonotoneSemilattice)
  map T := Quiver.Hom.op (MSpaceCat.hom_isMonotoneMeetRelation T).boxHom
  map_id X := Quiver.Hom.unop_inj (MonotoneSemilatticeHom.ext fun U ↦ Subtype.ext <| by
    let U' : X.str.toSSpace.DualSemilattice := U
    have h1 : ((MSpaceCat.hom_isMonotoneMeetRelation (𝟙 X)).boxHom U' : Set X) =
        SetRel.core (dualSpecRel X) (U' : Set X) := by
      rw [IsMonotoneMeetRelation.coe_boxHom_apply, MSpaceCat.id_rel]
    exact h1.trans (core_dualSpecRel X.str.toSSpace U'.property))
  map_comp {X Y Z} R T := Quiver.Hom.unop_inj (MonotoneSemilatticeHom.ext fun U ↦ Subtype.ext <| by
    let U' : Z.str.toSSpace.DualSemilattice := U
    have h1 : ((MSpaceCat.hom_isMonotoneMeetRelation (R ≫ T)).boxHom U' : Set X) =
        SetRel.core (meetRelComp Z.str.toSSpace (MSpaceCat.homRel T) (MSpaceCat.homRel R))
          (U' : Set Z) := by
      rw [IsMonotoneMeetRelation.coe_boxHom_apply, MSpaceCat.comp_rel]
    have h2 : ((MSpaceCat.hom_isMonotoneMeetRelation R).boxHom
        ((MSpaceCat.hom_isMonotoneMeetRelation T).boxHom U') : Set X) =
        SetRel.core (MSpaceCat.homRel R) (SetRel.core (MSpaceCat.homRel T) (U' : Set Z)) := by
      rw [IsMonotoneMeetRelation.coe_boxHom_apply, IsMonotoneMeetRelation.coe_boxHom_apply]
    exact h1.trans ((core_meetRelComp Z.str.toSSpace (MSpaceCat.homRel T)
      (MSpaceCat.homRel R) U'.property).trans h2.symm))

/-- Unit natural isomorphism `𝟭 MonotoneSemilatticeCatᵒᵖ ≅ toMSpaceCat ⋙ toMonotoneSemilatticeCat`
induced by `MonotoneSemilattice.betaEquiv`. -/
noncomputable def monotoneSemilatticeDualityUnit :
    𝟭 MonotoneSemilatticeCat.{u}ᵒᵖ ≅
      MonotoneSemilatticeCat.toMSpaceCat.{u} ⋙ MSpaceCat.toMonotoneSemilatticeCat.{u} :=
  NatIso.ofComponents
    (fun A ↦ (MonotoneSemilatticeCat.isoOfEquiv A.unop.str.betaEquiv).op.symm)
    fun {A B} h ↦ Quiver.Hom.unop_inj (MonotoneSemilatticeHom.ext fun U ↦ by
      dsimp only [Functor.comp_obj, Functor.id_obj, MonotoneSemilatticeCat.toMSpaceCat,
        MSpaceCat.toMonotoneSemilatticeCat, MonotoneSemilatticeCat.of, MSpaceCat.of] at U ⊢
      let f : MonotoneSemilatticeHom B.unop.str A.unop.str := h.unop
      apply SemilatticeSpectrum.beta_injective
      let V : (SemilatticeSpectrum.dualSSpace B.unop).DualSemilattice := U
      let W : (SemilatticeSpectrum.dualSSpace A.unop).DualSemilattice :=
        ((monotoneSemilatticeHom_iff_isMonotoneMeetRelation_dualHomRel
          B.unop.str A.unop.str f.toInfTopHom).mp f.map_op').boxHom U
      have hV : SemilatticeSpectrum.beta ((SemilatticeSpectrum.betaOrderIso B.unop).symm V) =
          (U : Set (SemilatticeSpectrum B.unop)) :=
        SemilatticeSpectrum.beta_betaOrderIso_symm B.unop V
      have hW : SemilatticeSpectrum.beta ((SemilatticeSpectrum.betaOrderIso A.unop).symm W) =
          (W : Set (SemilatticeSpectrum A.unop)) :=
        SemilatticeSpectrum.beta_betaOrderIso_symm A.unop W
      have hWcoe : (W : Set (SemilatticeSpectrum A.unop)) =
          SetRel.core (dualHomRel f.toInfTopHom) (U : Set (SemilatticeSpectrum B.unop)) :=
        IsMonotoneMeetRelation.coe_boxHom_apply _ U
      have hEq : SemilatticeSpectrum.beta (f ((SemilatticeSpectrum.betaOrderIso B.unop).symm V)) =
          SemilatticeSpectrum.beta ((SemilatticeSpectrum.betaOrderIso A.unop).symm W) := by
        rw [hW, hWcoe, ← hV, core_dualHomRel_beta]
        rfl
      exact hEq)

/-- Counit natural isomorphism `toMonotoneSemilatticeCat ⋙ toMSpaceCat ≅ 𝟭 MSpaceCat` induced by
`counitMeetRel`. -/
def monotoneSemilatticeDualityCounit :
    MSpaceCat.toMonotoneSemilatticeCat.{u} ⋙ MonotoneSemilatticeCat.toMSpaceCat.{u} ≅
      𝟭 MSpaceCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := MSpaceCat.homMk (counitMeetRel X.str.toSSpace)
          (isMonotoneMeetRelation_counitMeetRel X.str)
        inv := MSpaceCat.homMk (counitMeetRelInv X.str.toSSpace)
          (isMonotoneMeetRelation_counitMeetRelInv X.str)
        hom_inv_id := MSpaceCat.hom_ext (by
          rw [MSpaceCat.comp_rel, MSpaceCat.id_rel]; dsimp only [MSpaceCat.homRel, MSpaceCat.homMk]
          exact counitMeetRelInv_comp X.str.toSSpace)
        inv_hom_id := MSpaceCat.hom_ext (by
          rw [MSpaceCat.comp_rel, MSpaceCat.id_rel]; dsimp only [MSpaceCat.homRel, MSpaceCat.homMk]
          exact counitMeetRel_comp_inv X.str.toSSpace) })
    fun {X Y} T ↦ MSpaceCat.hom_ext (by
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        MonotoneSemilatticeCat.toMSpaceCat, MSpaceCat.toMonotoneSemilatticeCat,
        MonotoneSemilatticeCat.of, MSpaceCat.of]
      rw [MSpaceCat.comp_rel, MSpaceCat.comp_rel, MSpaceCat.homRel_homMk,
        MSpaceCat.homRel_homMk, MSpaceCat.homRel_homMk]
      exact ((isMeetRelation_counitMeetRel Y.str.toSSpace).comp
        (isMeetRelation_dualHomRel (MSpaceCat.hom_isMonotoneMeetRelation T).boxHom.toInfTopHom)).ext
        ((MSpaceCat.hom_isMonotoneMeetRelation T).isMeetRelation.comp
          (isMeetRelation_counitMeetRel X.str.toSSpace))
        (InfTopHom.ext fun U ↦ Subtype.ext <| by
          rw [IsMeetRelation.coe_boxHom_apply, IsMeetRelation.coe_boxHom_apply,
            core_meetRelComp _ _ _ U.property, core_meetRelComp _ _ _ U.property,
            core_counitMeetRel, core_dualHomRel_beta, MonotoneSemilatticeHom.coe_toInfTopHom,
            ← IsMonotoneMeetRelation.coe_boxHom_apply (MSpaceCat.hom_isMonotoneMeetRelation T) U,
            core_counitMeetRel]))

/-- Categorical dual equivalence `MonotoneSemilatticeCat.{u}ᵒᵖ ≌ MSpaceCat.{u}`
(Calomino–Menchón–Zuluaga Botero). -/
noncomputable def monotoneSemilatticeDuality :
    MonotoneSemilatticeCat.{u}ᵒᵖ ≌ MSpaceCat.{u} :=
  CategoryTheory.Equivalence.mk MonotoneSemilatticeCat.toMSpaceCat
    MSpaceCat.toMonotoneSemilatticeCat monotoneSemilatticeDualityUnit
    monotoneSemilatticeDualityCounit

end MonotoneMeetRelationsAndDuality

section BijectiveTransport

private lemma preimage_mem_subbasicIntersections_iff {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {Z : Set X₂} :
    e ⁻¹' Z ∈ subbasicIntersections K₁ ↔ Z ∈ subbasicIntersections K₂ := by
  refine ⟨fun ⟨𝒜₁, h𝒜₁, hZ⟩ ↦ ⟨(fun V ↦ e '' V) '' 𝒜₁, hK ▸ Set.image_mono h𝒜₁, ?_⟩,
    fun ⟨𝒜₂, h𝒜₂, hZ⟩ ↦ ⟨(fun W ↦ e ⁻¹' W) '' 𝒜₂, ?_, by ext x; simp [hZ]⟩⟩
  · ext y
    have hy : e.symm y ∈ e ⁻¹' Z ↔ y ∈ Z := by simp
    rw [← hy, hZ]
    simp only [Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun V _ ↦
      ⟨fun hV ↦ ⟨e.symm y, hV, e.apply_symm_apply y⟩,
        fun ⟨x, hxV, hxy⟩ ↦ by rwa [← e.symm_apply_eq.mpr hxy.symm] at hxV⟩
  · rintro _ ⟨W, hW, rfl⟩
    obtain ⟨V, hV, rfl⟩ := hK ▸ h𝒜₂ hW
    simpa [Set.preimage_image_eq _ e.injective] using hV

private lemma preimage_mem_subbasicCompls_of_equiv' {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {U : Set X₂} :
    e ⁻¹' U ∈ subbasicCompls K₁ ↔ U ∈ subbasicCompls K₂ := by
  rw [mem_subbasicCompls_iff, mem_subbasicCompls_iff, hK]
  refine ⟨fun hV ↦ ⟨e ⁻¹' Uᶜ, hV, Set.image_preimage_eq _ e.surjective⟩, fun ⟨V, hV, hVU⟩ ↦ ?_⟩
  rw [← Set.preimage_compl, ← hVU, Set.preimage_image_eq _ e.injective]; exact hV

private lemma subbase_symm_eq_of_equiv' {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) :
    K₁ = (fun V ↦ e.symm '' V) '' K₂ := by
  rw [hK]; ext V
  refine ⟨fun hV ↦ ⟨e '' V, ⟨V, hV, rfl⟩, by ext x; simp⟩, fun ⟨W, ⟨V, hV, hW⟩, hWV⟩ ↦ ?_⟩
  rw [← hW] at hWV; convert hV using 1; ext x; simp [← hWV]

private lemma preimage_mem_hitSubbasicIntersections_iff {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {K₁ : Set (Set X₁)} {K₂ : Set (Set X₂)} (hK : K₂ = (fun V ↦ e '' V) '' K₁) {U Z : Set X₂} :
    e ⁻¹' Z ∈ hitSubbasicIntersections K₁ (e ⁻¹' U) ↔ Z ∈ hitSubbasicIntersections K₂ U := by
  simp only [mem_hitSubbasicIntersections_iff, preimage_mem_subbasicIntersections_iff e hK]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨x, hxZ, hxU⟩ ↦ ⟨e x, hxZ, hxU⟩, fun ⟨y, hyZ, hyU⟩ ↦ ⟨e.symm y, by simpa, by simpa⟩⟩

/-- A subbase- and multirelation-preserving bijection `e : X₁ ≃ X₂` induces a monotone
meet-relation `bijectiveMeetRel e`. -/
theorem isMonotoneMeetRelation_bijectiveMeetRel {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : MSpace X₁) (M₂ : MSpace X₂) (e : X₁ ≃ X₂)
    (hK : M₂.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hrel : ∀ x Z, Z ∈ subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.rel ↔ (e x, e '' Z) ∈ M₂.rel)) :
    IsMonotoneMeetRelation M₁ M₂ (bijectiveMeetRel e) := by
  refine ⟨isMeetRelation_bijectiveMeetRel M₁.toSSpace M₂.toSSpace e hK, fun U hU ↦ ?_⟩
  rw [core_bijectiveMeetRel M₂.toSSpace e (M₂.isMSpace.2.1 hU),
    core_bijectiveMeetRel M₂.toSSpace e hU]
  ext x
  refine ⟨fun hx Z hxZ ↦ ?_, fun hx W hxW ↦ ?_⟩
  · have hhit := hx (e '' Z) ((hrel x Z (M₁.isMSpace.1 hxZ)).mp hxZ)
    rwa [← preimage_mem_hitSubbasicIntersections_iff e hK,
      Set.preimage_image_eq _ e.injective] at hhit
  · have hZ : e ⁻¹' W ∈ subbasicIntersections M₁.toSSpace.subbase :=
      (preimage_mem_subbasicIntersections_iff e hK).mpr (M₂.isMSpace.1 hxW)
    have hxZ : (x, e ⁻¹' W) ∈ M₁.rel := (hrel x (e ⁻¹' W) hZ).mpr
      (by rwa [Set.image_preimage_eq _ e.surjective])
    exact (preimage_mem_hitSubbasicIntersections_iff e hK).mp (hx (e ⁻¹' W) hxZ)

/-- Symmetric direction of `isMonotoneMeetRelation_bijectiveMeetRel` for `e.symm`. -/
theorem isMonotoneMeetRelation_bijectiveMeetRel_symm {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (M₁ : MSpace X₁) (M₂ : MSpace X₂) (e : X₁ ≃ X₂)
    (hK : M₂.toSSpace.subbase = (fun V ↦ e '' V) '' M₁.toSSpace.subbase)
    (hrel : ∀ x Z, Z ∈ subbasicIntersections M₁.toSSpace.subbase →
      ((x, Z) ∈ M₁.rel ↔ (e x, e '' Z) ∈ M₂.rel)) :
    IsMonotoneMeetRelation M₂ M₁ (bijectiveMeetRel e.symm) := by
  refine isMonotoneMeetRelation_bijectiveMeetRel M₂ M₁ e.symm (subbase_symm_eq_of_equiv' e hK)
    fun y W hW ↦ ?_
  have hZ : e ⁻¹' W ∈ subbasicIntersections M₁.toSSpace.subbase :=
    (preimage_mem_subbasicIntersections_iff e hK).mpr hW
  have himg : e.symm '' W = e ⁻¹' W := by ext x; simp
  rw [himg, hrel (e.symm y) (e ⁻¹' W) hZ, e.apply_symm_apply, Set.image_preimage_eq _ e.surjective]

/-- Transport of the `IsMSpace` predicate along a subbase-preserving bijection `e : X₁ ≃ X₂`. -/
theorem IsMSpace.ofBijective {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂) (K₂ : Set (Set X₂))
    (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) :
    IsMSpace (SSpace.ofBijective M₁.toSSpace e e.bijective K₂ ht₂ hK)
      {p : X₂ × Set X₂ | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.rel} := by
  let R₂ : Set (X₂ × Set X₂) := {p | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.rel}
  have hmod : ∀ U : Set X₂, ∀ y : X₂,
      y ∈ modalOp K₂ R₂ U ↔ e.symm y ∈ modalOp M₁.toSSpace.subbase M₁.rel (e ⁻¹' U) := by
    intro U y
    refine ⟨fun hy Z hZ ↦ ?_, fun hy W hW ↦
      (preimage_mem_hitSubbasicIntersections_iff e hK).mp (hy (e ⁻¹' W) hW)⟩
    have hmem : (y, e '' Z) ∈ R₂ := by
      change (e.symm y, e ⁻¹' (e '' Z)) ∈ M₁.rel
      rwa [Set.preimage_image_eq _ e.injective]
    have hhit := hy (e '' Z) hmem
    rwa [← preimage_mem_hitSubbasicIntersections_iff e hK,
      Set.preimage_image_eq _ e.injective] at hhit
  rw [isMSpace_iff, SSpace.ofBijective_subbase]
  refine ⟨fun _ _ hW ↦ (preimage_mem_subbasicIntersections_iff e hK).mp (M₁.isMSpace.1 hW),
    fun U hU ↦ ?_, fun y W ↦ ?_⟩
  · rw [← preimage_mem_subbasicCompls_of_equiv' e hK]
    have hpre : e ⁻¹' modalOp K₂ R₂ U = modalOp M₁.toSSpace.subbase M₁.rel (e ⁻¹' U) := by
      ext x; simpa using hmod U (e x)
    rw [hpre]
    exact M₁.isMSpace.2.1 ((preimage_mem_subbasicCompls_of_equiv' e hK).mpr hU)
  · change (e.symm y, e ⁻¹' W) ∈ M₁.rel ↔ _
    rw [M₁.isMSpace.2.2, preimage_mem_subbasicIntersections_iff e hK]
    refine and_congr_right fun _ ↦ ⟨fun h U hU hyU ↦
      (preimage_mem_hitSubbasicIntersections_iff e hK).mp
        (h (e ⁻¹' U) ((preimage_mem_subbasicCompls_of_equiv' e hK).mpr hU) ((hmod U y).mp hyU)),
      fun h V hV hyV ↦ ?_⟩
    have hU : e '' V ∈ subbasicCompls K₂ := by
      rw [← preimage_mem_subbasicCompls_of_equiv' e hK, Set.preimage_image_eq _ e.injective]
      exact hV
    have hhit := h (e '' V) hU
      ((hmod (e '' V) y).mpr (by rwa [Set.preimage_image_eq _ e.injective]))
    rwa [← preimage_mem_hitSubbasicIntersections_iff e hK,
      Set.preimage_image_eq _ e.injective] at hhit

/-- Transport an `Order.MSpace` structure along any subbase-preserving bijection `e : X₁ ≃ X₂`. -/
noncomputable def MSpace.ofBijective {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂) (K₂ : Set (Set X₂))
    (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) : MSpace X₂ where
  toSSpace := SSpace.ofBijective M₁.toSSpace e e.bijective K₂ ht₂ hK
  rel := {p : X₂ × Set X₂ | (e.symm p.1, e ⁻¹' p.2) ∈ M₁.rel}
  isMSpace := IsMSpace.ofBijective M₁ e K₂ ht₂ hK

@[simp] lemma MSpace.ofBijective_subbase {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂) (K₂ : Set (Set X₂))
    (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) :
    (M₁.ofBijective e K₂ ht₂ hK).toSSpace.subbase = K₂ :=
  SSpace.ofBijective_subbase M₁.toSSpace e e.bijective K₂ ht₂ hK

@[simp] lemma MSpace.mem_ofBijective_rel_iff {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂) (K₂ : Set (Set X₂))
    (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) (y : X₂) (W : Set X₂) :
    (y, W) ∈ (M₁.ofBijective e K₂ ht₂ hK).rel ↔ (e.symm y, e ⁻¹' W) ∈ M₁.rel := by rfl

/-- Characterization of the transported multirelation at `e x`. -/
theorem MSpace.apply_mem_ofBijective_rel_iff {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂) (K₂ : Set (Set X₂))
    (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) (x : X₁) (W : Set X₂) :
    (e x, W) ∈ (M₁.ofBijective e K₂ ht₂ hK).rel ↔ (x, e ⁻¹' W) ∈ M₁.rel := by simp

/-- The bijection `e` induces a monotone meet-relation `bijectiveMeetRel e` from `M₁` to
`M₁.ofBijective e K₂ ht₂ hK`. -/
theorem MSpace.isMonotoneMeetRelation_ofBijective {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂)
    (K₂ : Set (Set X₂)) (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) :
    IsMonotoneMeetRelation M₁ (M₁.ofBijective e K₂ ht₂ hK) (bijectiveMeetRel e) :=
  isMonotoneMeetRelation_bijectiveMeetRel M₁ (M₁.ofBijective e K₂ ht₂ hK) e
    ((M₁.ofBijective_subbase e K₂ ht₂ hK).trans hK)
    fun x Z _ ↦ by
      rw [MSpace.apply_mem_ofBijective_rel_iff, Set.preimage_image_eq _ e.injective]

/-- Symmetric monotone meet-relation `bijectiveMeetRel e.symm` from `M₁.ofBijective` to `M₁`. -/
theorem MSpace.isMonotoneMeetRelation_ofBijective_symm {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [t₂ : TopologicalSpace X₂] (M₁ : MSpace X₁) (e : X₁ ≃ X₂)
    (K₂ : Set (Set X₂)) (ht₂ : t₂ = TopologicalSpace.generateFrom K₂)
    (hK : K₂ = (fun V ↦ e '' V) '' M₁.toSSpace.subbase) :
    IsMonotoneMeetRelation (M₁.ofBijective e K₂ ht₂ hK) M₁ (bijectiveMeetRel e.symm) :=
  isMonotoneMeetRelation_bijectiveMeetRel_symm M₁ (M₁.ofBijective e K₂ ht₂ hK) e
    ((M₁.ofBijective_subbase e K₂ ht₂ hK).trans hK)
    fun x Z _ ↦ by
      rw [MSpace.apply_mem_ofBijective_rel_iff, Set.preimage_image_eq _ e.injective]

end BijectiveTransport

/-- Non-vacuity witness: `Order.MSpaceCat.{0}` contains an $mS$-space with nonempty carrier. -/
theorem exists_nonempty_mSpace : ∃ X : MSpaceCat.{0}, Nonempty X :=
  ⟨MSpaceCat.of (SemilatticeSpectrum Bool) (MonotoneSemilattice.id Bool).dualMSpace,
    nonempty_semilatticeSpectrum_bool⟩

end Order
