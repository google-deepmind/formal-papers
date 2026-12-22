module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Quiver Morphisms over Fixed Vertices, Quiver Tensor Products, Double Quivers, and Schurian Quivers

This module develops fixed-vertex quiver morphisms and equivalences, the monoidal tensor product
of quivers over a shared vertex type, path-length identifications for tensor powers, total-arrow
decompositions of double quivers, and Schurian and complete quivers:

1. **Morphisms over fixed vertices and weak-morphism bridges (`Quiver.FixedHom`,
   `Quiver.FixedEquiv`, `Prefunctor`)**: `Quiver.FixedHom`, `Quiver.FixedHom.id`,
   `Quiver.FixedHom.comp`, `Quiver.FixedHom.toPrefunctor`, `Quiver.FixedHom.equivPrefunctor`,
   `Quiver.FixedHom.equivTotalMap`, `Quiver.FixedEquiv`, `Quiver.FixedEquiv.refl`,
   `Quiver.FixedEquiv.symm`, `Quiver.FixedEquiv.trans`, `Prefunctor.equivTotalMap`, and
   `Prefunctor.ext_mapTotal`.
2. **Tensor product of quivers and path-length powers (`Quiver.TensorHom`, `Quiver.tensor`,
   `Quiver.tensorPow`, `Quiver.lengthQuiver`)**: `Quiver.TensorHom`, `Quiver.tensor`,
   `Quiver.FixedHom.tensorMap`, `Quiver.FixedEquiv.tensorCongr`, `Quiver.tensorAssoc`,
   `Quiver.idQuiver`, `Quiver.tensorIdLeft`, `Quiver.tensorIdRight`, `Quiver.pathOneEquivHom`,
   `Quiver.pathTwoEquivTensorHom`, `Quiver.lengthQuiver`, `Quiver.tensorPow`, and
   `Quiver.tensorPowEquivLengthQuiver`.
3. **Double quivers (`Quiver.Symmetrify`)**: `Quiver.symmetrifyTotalEquiv`,
   `Quiver.cardinal_total_symmetrify`, and `Quiver.Hom.toPos_ne_toNeg`.
4. **Schurian and complete quivers (`Quiver.IsSchurian`, `Quiver.IsCompleteOfDegree`,
   `Quiver.IsCompleteOne`)**: equivalence `Quiver.isCompleteOne_iff_isCompleteOfDegree_one`,
   `CategoryTheory.Codiscrete` instances, tensor-product degree multiplication
   `Quiver.isCompleteOfDegree_tensor`, and nontrivial two-vertex separating witnesses on
   `CategoryTheory.Codiscrete Bool` and `Quiver.StepTwoQuiver`.

## Main declarations

* `Quiver.FixedHom`, `Quiver.FixedHom.apply`, `Quiver.FixedHom.id`, `Quiver.FixedHom.comp`,
  `Quiver.FixedHom.toPrefunctor`, `Quiver.FixedHom.toPrefunctor_injective`,
  `Quiver.FixedHom.equivPrefunctor`, `Quiver.FixedHom.equivTotalMap`,
  `Quiver.FixedEquiv`, `Quiver.FixedEquiv.refl`, `Quiver.FixedEquiv.symm`,
  `Quiver.FixedEquiv.trans`, `Quiver.FixedEquiv.homEquiv`,
  `Prefunctor.equivTotalMap`, `Prefunctor.ext_mapTotal`, `Prefunctor.ext_mapTotal_iff`.
* `Quiver.TensorHom`, `Quiver.tensor`, `Quiver.FixedHom.tensorMap`,
  `Quiver.FixedEquiv.tensorCongr`, `Quiver.tensorAssoc`, `Quiver.idQuiver`,
  `Quiver.tensorIdLeft`, `Quiver.tensorIdRight`, `Quiver.uliftQuiver`, `Quiver.uliftQuiverEquiv`,
  `Quiver.pathOneEquivHom`, `Quiver.pathTwoEquivTensorHom`, `Quiver.lengthQuiver`,
  `Quiver.tensorLengthQuiverEquiv`, `Quiver.tensorPow`, `Quiver.tensorPowEquivLengthQuiver`.
* `Quiver.symmetrifyTotalEquiv`, `Quiver.cardinal_total_symmetrify`,
  `Quiver.Hom.toPos_ne_toNeg`, `Quiver.Hom.toPos_ne_toNeg'`.
* `Quiver.IsSchurian`, `Quiver.IsSchurian.hom_eq`, `Quiver.IsCompleteOfDegree`,
  `Quiver.IsCompleteOne`, `Quiver.IsCompleteOne.toIsSchurian`,
  `Quiver.isCompleteOne_iff_isCompleteOfDegree_one`, `Quiver.isCompleteOne_codiscrete`,
  `Quiver.isCompleteOfDegree_tensor`, `Quiver.isCompleteOfDegree_tensor_of_isCompleteOne`,
  `Quiver.StepTwoQuiver`.

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u u₁ u₂ v v₁ v₂ v₃ v₄ w

/-! ### 1. Morphisms over fixed vertices and weak-morphism bridges -/

namespace Quiver

/-- A morphism of quivers over a fixed vertex type `V`, mapping each arrow `a ⟶ b` in `Q₁` to
an arrow `a ⟶ b` in `Q₂`. -/
@[ext]
structure FixedHom {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) :
    Type (max u v₁ v₂) where
  /-- Action of the fixed-vertex quiver morphism on arrows. -/
  toFun : ∀ ⦃a b : V⦄, @Quiver.Hom V Q₁ a b → @Quiver.Hom V Q₂ a b

namespace FixedHom

section

variable {V : Type u} {Q : Quiver.{v} V} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
  {Q₃ : Quiver.{v₃} V} {Q₄ : Quiver.{v₄} V}

/-- Apply a fixed-vertex quiver morphism to an arrow. -/
@[coe]
def apply (f : FixedHom Q₁ Q₂) ⦃a b : V⦄ (e : @Quiver.Hom V Q₁ a b) : @Quiver.Hom V Q₂ a b :=
  f.toFun e

/-- Coerce a fixed-vertex morphism `FixedHom Q₁ Q₂` to its arrow map. -/
instance instCoeFun : CoeFun (FixedHom Q₁ Q₂)
    (fun _ ↦ ∀ ⦃a b : V⦄, @Quiver.Hom V Q₁ a b → @Quiver.Hom V Q₂ a b) where
  coe := FixedHom.apply

/-- Defining equation for `FixedHom.apply`. -/
theorem apply_def (f : FixedHom Q₁ Q₂) {a b : V} (e : @Quiver.Hom V Q₁ a b) :
    f e = f.toFun e := rfl

@[simp] theorem mk_apply (g : ∀ ⦃a b : V⦄, @Quiver.Hom V Q₁ a b → @Quiver.Hom V Q₂ a b)
    {a b : V} (e : @Quiver.Hom V Q₁ a b) : (FixedHom.mk g) e = g e := rfl

/-- Pointwise extensionality characterization for `FixedHom`. -/
theorem ext_iff' {f g : FixedHom Q₁ Q₂} :
    f = g ↔ ∀ ⦃a b : V⦄ (e : @Quiver.Hom V Q₁ a b), f e = g e :=
  ⟨fun h _ _ _ ↦ by subst h; rfl, fun h ↦ by ext a b e; exact h e⟩

/-- The identity fixed-vertex morphism on a quiver `Q`. -/
def id (Q : Quiver.{v} V) : FixedHom Q Q := ⟨fun _ _ e ↦ e⟩

/-- Defining equation for `FixedHom.id`. -/
theorem id_def (Q : Quiver.{v} V) : id Q = ⟨fun _ _ e ↦ e⟩ := rfl

@[simp, grind =] theorem id_apply {a b : V} (e : @Quiver.Hom V Q a b) : (id Q) e = e := rfl

/-- Default inhabited fixed-vertex morphism given by `FixedHom.id Q`. -/
instance (Q : Quiver.{v} V) : Inhabited (FixedHom Q Q) := ⟨id Q⟩

/-- Composition of fixed-vertex quiver morphisms (`(g.comp f) e = g (f e)`). -/
def comp (g : FixedHom Q₂ Q₃) (f : FixedHom Q₁ Q₂) : FixedHom Q₁ Q₃ := ⟨fun _ _ e ↦ g (f e)⟩

/-- Defining equation for `FixedHom.comp`. -/
theorem comp_def (g : FixedHom Q₂ Q₃) (f : FixedHom Q₁ Q₂) :
    g.comp f = ⟨fun _ _ e ↦ g (f e)⟩ := rfl

@[simp, grind =] theorem comp_apply (g : FixedHom Q₂ Q₃) (f : FixedHom Q₁ Q₂) {a b : V}
    (e : @Quiver.Hom V Q₁ a b) : (g.comp f) e = g (f e) := rfl

@[simp] theorem id_comp (f : FixedHom Q₁ Q₂) : (id Q₂).comp f = f := by ext a b e; rfl

@[simp] theorem comp_id (f : FixedHom Q₁ Q₂) : f.comp (id Q₁) = f := by ext a b e; rfl

theorem comp_assoc (h : FixedHom Q₃ Q₄) (g : FixedHom Q₂ Q₃) (f : FixedHom Q₁ Q₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a b e; rfl

/-- View a fixed-vertex morphism `f : FixedHom Q₁ Q₂` as a `Prefunctor` whose object map is the
identity on `V`. -/
def toPrefunctor (f : FixedHom Q₁ Q₂) : @Prefunctor V Q₁ V Q₂ :=
  @Prefunctor.mk V Q₁ V Q₂ _root_.id (fun {_ _} e ↦ f e)

/-- Defining equation for `FixedHom.toPrefunctor`. -/
theorem toPrefunctor_def (f : FixedHom Q₁ Q₂) :
    f.toPrefunctor = @Prefunctor.mk V Q₁ V Q₂ _root_.id (fun {_ _} e ↦ f e) := rfl

@[simp, grind =] theorem toPrefunctor_obj (f : FixedHom Q₁ Q₂) (a : V) :
    @Prefunctor.obj V Q₁ V Q₂ f.toPrefunctor a = a := rfl

@[simp, grind =] theorem toPrefunctor_map (f : FixedHom Q₁ Q₂) {a b : V}
    (e : @Quiver.Hom V Q₁ a b) : @Prefunctor.map V Q₁ V Q₂ f.toPrefunctor a b e = f e := rfl

theorem toPrefunctor_id : (id Q).toPrefunctor = @Prefunctor.id V Q := rfl

theorem toPrefunctor_comp (g : FixedHom Q₂ Q₃) (f : FixedHom Q₁ Q₂) :
    (g.comp f).toPrefunctor =
      @Prefunctor.comp V Q₁ V Q₂ V Q₃ f.toPrefunctor g.toPrefunctor := rfl

/-- `FixedHom.toPrefunctor` embeds `FixedHom Q₁ Q₂` faithfully into weak quiver morphisms
`Prefunctor`. -/
theorem toPrefunctor_injective : Function.Injective (toPrefunctor (Q₁ := Q₁) (Q₂ := Q₂)) := by
  intro f g h
  cases f; cases g
  dsimp only [toPrefunctor] at h
  injection h with _ hm
  exact congrArg FixedHom.mk hm

/-- Equivalence between `FixedHom Q₁ Q₂` and `Prefunctor`s `(V, Q₁) ⥤q (V, Q₂)` fixing vertices. -/
def equivPrefunctor :
    FixedHom Q₁ Q₂ ≃ { φ : @Prefunctor V Q₁ V Q₂ // @Prefunctor.obj V Q₁ V Q₂ φ = _root_.id } where
  toFun f := ⟨f.toPrefunctor, rfl⟩
  invFun φ := ⟨fun {a b} e ↦ @Quiver.homOfEq V Q₂
    (@Prefunctor.obj V Q₁ V Q₂ φ.val a) (@Prefunctor.obj V Q₁ V Q₂ φ.val b) a b
    (@Prefunctor.map V Q₁ V Q₂ φ.val a b e) (congrFun φ.property a) (congrFun φ.property b)⟩
  left_inv f := by ext a b e; exact @Quiver.homOfEq_rfl V Q₂ a b (f e)
  right_inv φ := by
    refine Subtype.ext (@Prefunctor.ext' V V Q₁ Q₂ _ _ (fun a ↦ (congrFun φ.property a).symm) ?_)
    intro a b e; rfl

@[simp, grind =] theorem equivPrefunctor_apply (f : FixedHom Q₁ Q₂) :
    (equivPrefunctor f).val = f.toPrefunctor := rfl

@[simp, grind =] theorem equivPrefunctor_symm_apply
    (φ : { φ : @Prefunctor V Q₁ V Q₂ // @Prefunctor.obj V Q₁ V Q₂ φ = _root_.id }) {a b : V}
    (e : @Quiver.Hom V Q₁ a b) :
    equivPrefunctor.symm φ e =
      @Quiver.homOfEq V Q₂ (@Prefunctor.obj V Q₁ V Q₂ φ.val a) (@Prefunctor.obj V Q₁ V Q₂ φ.val b)
        a b (@Prefunctor.map V Q₁ V Q₂ φ.val a b e) (congrFun φ.property a) (congrFun φ.property b)
          := rfl

/-- Induced total-arrow map of `f.toPrefunctor`. -/
theorem toPrefunctor_mapTotal (f : FixedHom Q₁ Q₂) {a b : V} (e : @Quiver.Hom V Q₁ a b) :
    @Prefunctor.mapTotal V V Q₁ Q₂ f.toPrefunctor (@Quiver.Total.mk V Q₁ a b e) =
      @Quiver.Total.mk V Q₂ a b (f e) := rfl

/-- Equivalence between `FixedHom Q₁ Q₂` and endpoint-preserving maps on `Quiver.Total`. -/
def equivTotalMap :
    FixedHom Q₁ Q₂ ≃
      { g : @Quiver.Total V Q₁ → @Quiver.Total V Q₂ //
        ∀ e : @Quiver.Total V Q₁,
          @Quiver.Total.left V Q₂ (g e) = @Quiver.Total.left V Q₁ e ∧
          @Quiver.Total.right V Q₂ (g e) = @Quiver.Total.right V Q₁ e } where
  toFun f := ⟨@Prefunctor.mapTotal V V Q₁ Q₂ f.toPrefunctor, fun _ ↦ ⟨rfl, rfl⟩⟩
  invFun g := ⟨fun {a b} e ↦
    let ge := g.val (@Quiver.Total.mk V Q₁ a b e)
    let h := g.property (@Quiver.Total.mk V Q₁ a b e)
    @Quiver.homOfEq V Q₂ (@Quiver.Total.left V Q₂ ge) (@Quiver.Total.right V Q₂ ge) a b
      (@Quiver.Total.hom V Q₂ ge) h.1 h.2⟩
  left_inv f := by ext a b e; exact @Quiver.homOfEq_rfl V Q₂ a b (f e)
  right_inv g := by
    refine Subtype.ext (funext fun t ↦ ?_)
    obtain ⟨a, b, e⟩ := t
    have h1 := (g.property (@Quiver.Total.mk V Q₁ a b e)).1
    have h2 := (g.property (@Quiver.Total.mk V Q₁ a b e)).2
    refine @Quiver.Total.ext V Q₂ _ _ h1.symm h2.symm ?_
    exact @Quiver.homOfEq_heq V Q₂ (@Quiver.Total.left V Q₂ (g.val (@Quiver.Total.mk V Q₁ a b e)))
      (@Quiver.Total.right V Q₂ (g.val (@Quiver.Total.mk V Q₁ a b e))) a b h1 h2
      (@Quiver.Total.hom V Q₂ (g.val (@Quiver.Total.mk V Q₁ a b e)))

@[simp, grind =] theorem equivTotalMap_apply (f : FixedHom Q₁ Q₂) (e : @Quiver.Total V Q₁) :
    (equivTotalMap f).val e = @Prefunctor.mapTotal V V Q₁ Q₂ f.toPrefunctor e := rfl

end

end FixedHom

/-- A fixed-vertex equivalence of quivers `Q₁` and `Q₂` over `V`, consisting of mutually inverse
fixed-vertex morphisms. -/
@[ext]
structure FixedEquiv {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) :
    Type (max u v₁ v₂) where
  /-- Forward fixed-vertex morphism from `Q₁` to `Q₂`. -/
  toHom : FixedHom Q₁ Q₂
  /-- Inverse fixed-vertex morphism from `Q₂` to `Q₁`. -/
  invHom : FixedHom Q₂ Q₁
  /-- Left inverse law on arrows of `Q₁`. -/
  left_inv : ∀ ⦃a b : V⦄ (e : @Quiver.Hom V Q₁ a b), invHom (toHom e) = e
  /-- Right inverse law on arrows of `Q₂`. -/
  right_inv : ∀ ⦃a b : V⦄ (e : @Quiver.Hom V Q₂ a b), toHom (invHom e) = e

namespace FixedEquiv

section

variable {V : Type u} {Q : Quiver.{v} V} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
  {Q₃ : Quiver.{v₃} V} {Q₄ : Quiver.{v₄} V}

/-- Two fixed-vertex equivalences are equal whenever their forward morphisms agree. -/
theorem ext_toHom {e₁ e₂ : FixedEquiv Q₁ Q₂} (h : e₁.toHom = e₂.toHom) : e₁ = e₂ := by
  refine FixedEquiv.ext h ?_; ext a b y
  calc e₁.invHom y = e₁.invHom (e₂.toHom (e₂.invHom y)) := by rw [e₂.right_inv]
    _ = e₁.invHom (e₁.toHom (e₂.invHom y)) := by rw [h]
    _ = e₂.invHom y := e₁.left_inv _

@[simp, grind =] theorem invHom_toHom (e : FixedEquiv Q₁ Q₂) {a b : V}
    (x : @Quiver.Hom V Q₁ a b) : e.invHom (e.toHom x) = x := e.left_inv x

@[simp, grind =] theorem toHom_invHom (e : FixedEquiv Q₁ Q₂) {a b : V}
    (y : @Quiver.Hom V Q₂ a b) : e.toHom (e.invHom y) = y := e.right_inv y

@[simp] theorem invHom_comp_toHom (e : FixedEquiv Q₁ Q₂) :
    e.invHom.comp e.toHom = FixedHom.id Q₁ := by ext a b x; exact e.left_inv x

@[simp] theorem toHom_comp_invHom (e : FixedEquiv Q₁ Q₂) :
    e.toHom.comp e.invHom = FixedHom.id Q₂ := by ext a b y; exact e.right_inv y

/-- The reflexive fixed-vertex equivalence on a quiver `Q`. -/
def refl (Q : Quiver.{v} V) : FixedEquiv Q Q where
  toHom := FixedHom.id Q; invHom := FixedHom.id Q
  left_inv _ _ _ := rfl; right_inv _ _ _ := rfl

/-- Default inhabited fixed-vertex equivalence given by `FixedEquiv.refl Q`. -/
instance (Q : Quiver.{v} V) : Inhabited (FixedEquiv Q Q) := ⟨refl Q⟩

@[simp] theorem refl_toHom (Q : Quiver.{v} V) : (refl Q).toHom = FixedHom.id Q := rfl

@[simp] theorem refl_invHom (Q : Quiver.{v} V) : (refl Q).invHom = FixedHom.id Q := rfl

/-- The symmetric inverse of a fixed-vertex equivalence. -/
def symm (e : FixedEquiv Q₁ Q₂) : FixedEquiv Q₂ Q₁ where
  toHom := e.invHom; invHom := e.toHom; left_inv := e.right_inv; right_inv := e.left_inv

@[simp] theorem symm_toHom (e : FixedEquiv Q₁ Q₂) : e.symm.toHom = e.invHom := rfl

@[simp] theorem symm_invHom (e : FixedEquiv Q₁ Q₂) : e.symm.invHom = e.toHom := rfl

@[simp] theorem symm_symm (e : FixedEquiv Q₁ Q₂) : e.symm.symm = e := rfl

/-- Transitive composition of fixed-vertex equivalences (`e₁.trans e₂` applies `e₁` then `e₂`). -/
def trans (e₁ : FixedEquiv Q₁ Q₂) (e₂ : FixedEquiv Q₂ Q₃) : FixedEquiv Q₁ Q₃ where
  toHom := e₂.toHom.comp e₁.toHom; invHom := e₁.invHom.comp e₂.invHom
  left_inv _ _ _ := by simp
  right_inv _ _ _ := by simp

@[simp] theorem trans_toHom (e₁ : FixedEquiv Q₁ Q₂) (e₂ : FixedEquiv Q₂ Q₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

@[simp] theorem trans_invHom (e₁ : FixedEquiv Q₁ Q₂) (e₂ : FixedEquiv Q₂ Q₃) :
    (e₁.trans e₂).invHom = e₁.invHom.comp e₂.invHom := rfl

@[simp] theorem refl_trans (e : FixedEquiv Q₁ Q₂) : (refl Q₁).trans e = e := ext_toHom (by simp)

@[simp] theorem trans_refl (e : FixedEquiv Q₁ Q₂) : e.trans (refl Q₂) = e := ext_toHom (by simp)

@[simp] theorem symm_trans_self (e : FixedEquiv Q₁ Q₂) : e.symm.trans e = refl Q₂ :=
  ext_toHom (by simp)

@[simp] theorem self_trans_symm (e : FixedEquiv Q₁ Q₂) : e.trans e.symm = refl Q₁ :=
  ext_toHom (by simp)

theorem trans_assoc (e₁ : FixedEquiv Q₁ Q₂) (e₂ : FixedEquiv Q₂ Q₃) (e₃ : FixedEquiv Q₃ Q₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := ext_toHom (FixedHom.comp_assoc _ _ _)

/-- A fixed-vertex equivalence induces a bijection between arrow types `a ⟶ b`. -/
def homEquiv (e : FixedEquiv Q₁ Q₂) (a b : V) : @Quiver.Hom V Q₁ a b ≃ @Quiver.Hom V Q₂ a b where
  toFun := fun x ↦ e.toHom x; invFun := fun y ↦ e.invHom y
  left_inv := fun x ↦ e.left_inv x; right_inv := fun y ↦ e.right_inv y

@[simp, grind =] theorem homEquiv_apply (e : FixedEquiv Q₁ Q₂) {a b : V}
    (x : @Quiver.Hom V Q₁ a b) : e.homEquiv a b x = e.toHom x := rfl

@[simp, grind =] theorem homEquiv_symm_apply (e : FixedEquiv Q₁ Q₂) {a b : V}
    (y : @Quiver.Hom V Q₂ a b) : (e.homEquiv a b).symm y = e.invHom y := rfl

end

end FixedEquiv

end Quiver

namespace Prefunctor

section TotalBridge

variable {Q : Type u₁} [Quiver.{v₁} Q] {R : Type u₂} [Quiver.{v₂} R]

/-- Weak quiver morphisms `Q ⥤q R` are in canonical bijection with compatible pairs
`(f₀ : Q → R, f₁ : Quiver.Total Q → Quiver.Total R)` respecting sources and targets. -/
def equivTotalMap (Q : Type u₁) [Quiver.{v₁} Q] (R : Type u₂) [Quiver.{v₂} R] :
    Prefunctor Q R ≃
      { p : (Q → R) × (Quiver.Total Q → Quiver.Total R) //
        ∀ e : Quiver.Total Q, (p.2 e).left = p.1 e.left ∧ (p.2 e).right = p.1 e.right } where
  toFun φ := ⟨(φ.obj, φ.mapTotal), fun _ ↦ ⟨rfl, rfl⟩⟩
  invFun p :=
    { obj := p.val.1
      map := fun {a b} e ↦ Quiver.homOfEq (p.val.2 ⟨a, b, e⟩).hom
        (p.property ⟨a, b, e⟩).1 (p.property ⟨a, b, e⟩).2 }
  left_inv φ := by cases φ; rfl
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl (funext fun ⟨a, b, e⟩ ↦ ?_))
    have h1 := (p.property ⟨a, b, e⟩).1
    have h2 := (p.property ⟨a, b, e⟩).2
    refine @Quiver.Total.ext R _ _ _ h1.symm h2.symm ?_
    exact Quiver.homOfEq_heq h1 h2 (p.val.2 ⟨a, b, e⟩).hom

@[simp, grind =] theorem equivTotalMap_apply_fst (φ : Q ⥤q R) :
    (equivTotalMap Q R φ).val.1 = φ.obj := rfl

@[simp, grind =] theorem equivTotalMap_apply_snd (φ : Q ⥤q R) :
    (equivTotalMap Q R φ).val.2 = φ.mapTotal := rfl

/-- Two prefunctors `φ, ψ : Q ⥤q R` are equal if their vertex maps and total-arrow maps agree. -/
theorem ext_mapTotal {φ ψ : Q ⥤q R} (hobj : φ.obj = ψ.obj) (htot : φ.mapTotal = ψ.mapTotal) :
    φ = ψ := (equivTotalMap Q R).injective (Subtype.ext (Prod.ext hobj htot))

/-- Two prefunctors `φ, ψ : Q ⥤q R` are equal iff their vertex maps and total-arrow maps agree. -/
theorem ext_mapTotal_iff {φ ψ : Q ⥤q R} :
    φ = ψ ↔ φ.obj = ψ.obj ∧ φ.mapTotal = ψ.mapTotal :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hobj, htot⟩ ↦ ext_mapTotal hobj htot⟩

end TotalBridge

end Prefunctor

/-! ### 2. Tensor product of quivers and path-length powers -/

namespace Quiver

section TensorProduct

/-- An arrow from `a` to `c` in the tensor product `Q₁ ⊗_V Q₂`, given by an intermediate vertex
`mid : V` together with `fst : a ⟶ mid` in `Q₁` and `snd : mid ⟶ c` in `Q₂`. -/
@[ext]
structure TensorHom {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) (a c : V) :
    Type (max u v₁ v₂) where
  /-- Intermediate junction vertex. -/
  mid : V
  /-- First arrow `a ⟶ mid` in `Q₁`. -/
  fst : @Quiver.Hom V Q₁ a mid
  /-- Second arrow `mid ⟶ c` in `Q₂`. -/
  snd : @Quiver.Hom V Q₂ mid c

namespace TensorHom

section

variable {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V} {a c : V}

/-- Canonical sigma-type equivalence for `TensorHom Q₁ Q₂ a c`. -/
def equivSigma (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) (a c : V) :
    TensorHom Q₁ Q₂ a c ≃ Σ b : V, @Quiver.Hom V Q₁ a b × @Quiver.Hom V Q₂ b c where
  toFun t := ⟨t.mid, t.fst, t.snd⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSigma_apply (t : TensorHom Q₁ Q₂ a c) :
    equivSigma Q₁ Q₂ a c t = ⟨t.mid, t.fst, t.snd⟩ := rfl

@[simp, grind =] theorem equivSigma_symm_apply
    (s : Σ b : V, @Quiver.Hom V Q₁ a b × @Quiver.Hom V Q₂ b c) :
    (equivSigma Q₁ Q₂ a c).symm s = ⟨s.1, s.2.1, s.2.2⟩ := rfl

end

end TensorHom

/-- Tensor product of two quivers `Q₁` and `Q₂` sharing vertex type `V`. -/
@[instance_reducible]
def tensor {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) : Quiver.{max u v₁ v₂} V :=
  ⟨fun a c ↦ TensorHom Q₁ Q₂ a c⟩

theorem tensor_def {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) :
    tensor Q₁ Q₂ = ⟨fun a c ↦ TensorHom Q₁ Q₂ a c⟩ := rfl

namespace FixedHom

section

variable {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
  {R₁ : Quiver.{v₃} V} {R₂ : Quiver.{v₄} V}

/-- Functorial action of `tensor` on fixed-vertex morphisms. -/
def tensorMap (f : FixedHom Q₁ R₁) (g : FixedHom Q₂ R₂) :
    FixedHom (tensor Q₁ Q₂) (tensor R₁ R₂) where
  toFun _ _ t := ⟨t.mid, f t.fst, g t.snd⟩

theorem tensorMap_def (f : FixedHom Q₁ R₁) (g : FixedHom Q₂ R₂) :
    f.tensorMap g = ⟨fun _ _ t ↦ ⟨t.mid, f t.fst, g t.snd⟩⟩ := rfl

@[simp, grind =] theorem tensorMap_apply (f : FixedHom Q₁ R₁) (g : FixedHom Q₂ R₂) {a c : V}
    (t : TensorHom Q₁ Q₂ a c) : (f.tensorMap g) t = ⟨t.mid, f t.fst, g t.snd⟩ := rfl

@[simp] theorem tensorMap_id : (id Q₁).tensorMap (id Q₂) = id (tensor Q₁ Q₂) := by
  ext a c t; rfl

theorem tensorMap_comp {S₁ : Quiver.{w} V} {S₂ : Quiver.{v} V}
    (f₂ : FixedHom R₁ S₁) (f₁ : FixedHom Q₁ R₁) (g₂ : FixedHom R₂ S₂) (g₁ : FixedHom Q₂ R₂) :
    (f₂.comp f₁).tensorMap (g₂.comp g₁) = (f₂.tensorMap g₂).comp (f₁.tensorMap g₁) := by
  ext a c t; rfl

end

end FixedHom

namespace FixedEquiv

section

variable {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
  {R₁ : Quiver.{v₃} V} {R₂ : Quiver.{v₄} V}

/-- Functorial congruence of `tensor` on fixed-vertex equivalences. -/
def tensorCongr (e₁ : FixedEquiv Q₁ R₁) (e₂ : FixedEquiv Q₂ R₂) :
    FixedEquiv (tensor Q₁ Q₂) (tensor R₁ R₂) where
  toHom := e₁.toHom.tensorMap e₂.toHom
  invHom := e₁.invHom.tensorMap e₂.invHom
  left_inv _ _ t := by refine TensorHom.ext rfl ?_ ?_ <;> simp
  right_inv _ _ t := by refine TensorHom.ext rfl ?_ ?_ <;> simp

@[simp] theorem tensorCongr_toHom (e₁ : FixedEquiv Q₁ R₁) (e₂ : FixedEquiv Q₂ R₂) :
    (e₁.tensorCongr e₂).toHom = e₁.toHom.tensorMap e₂.toHom := rfl

@[simp] theorem tensorCongr_invHom (e₁ : FixedEquiv Q₁ R₁) (e₂ : FixedEquiv Q₂ R₂) :
    (e₁.tensorCongr e₂).invHom = e₁.invHom.tensorMap e₂.invHom := rfl

@[simp] theorem tensorCongr_refl :
    tensorCongr (refl Q₁) (refl Q₂) = refl (tensor Q₁ Q₂) := ext_toHom FixedHom.tensorMap_id

@[simp] theorem tensorCongr_symm (e₁ : FixedEquiv Q₁ R₁) (e₂ : FixedEquiv Q₂ R₂) :
    (e₁.tensorCongr e₂).symm = e₁.symm.tensorCongr e₂.symm := rfl

theorem tensorCongr_trans {S₁ : Quiver.{w} V} {S₂ : Quiver.{v} V}
    (e₁ : FixedEquiv Q₁ R₁) (f₁ : FixedEquiv R₁ S₁)
    (e₂ : FixedEquiv Q₂ R₂) (f₂ : FixedEquiv R₂ S₂) :
    (e₁.tensorCongr e₂).trans (f₁.tensorCongr f₂) =
      (e₁.trans f₁).tensorCongr (e₂.trans f₂) :=
  ext_toHom (FixedHom.tensorMap_comp f₁.toHom e₁.toHom f₂.toHom e₂.toHom).symm

end

end FixedEquiv

/-- Canonical associativity equivalence `(Q₁ ⊗_V Q₂) ⊗_V Q₃ ≃_V Q₁ ⊗_V (Q₂ ⊗_V Q₃)`. -/
def tensorAssoc {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) (Q₃ : Quiver.{v₃} V) :
    FixedEquiv (tensor (tensor Q₁ Q₂) Q₃) (tensor Q₁ (tensor Q₂ Q₃)) where
  toHom := ⟨fun _ _ t ↦ ⟨t.fst.mid, t.fst.fst, ⟨t.mid, t.fst.snd, t.snd⟩⟩⟩
  invHom := ⟨fun _ _ t ↦ ⟨t.snd.mid, ⟨t.mid, t.fst, t.snd.fst⟩, t.snd.snd⟩⟩
  left_inv _ _ _ := rfl
  right_inv _ _ _ := rfl

@[simp, grind =] theorem tensorAssoc_apply {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V)
    (Q₃ : Quiver.{v₃} V) {a d : V} (t : TensorHom (tensor Q₁ Q₂) Q₃ a d) :
    (tensorAssoc Q₁ Q₂ Q₃).toHom t = ⟨t.fst.mid, t.fst.fst, ⟨t.mid, t.fst.snd, t.snd⟩⟩ := rfl

@[simp, grind =] theorem tensorAssoc_symm_apply {V : Type u} (Q₁ : Quiver.{v₁} V)
    (Q₂ : Quiver.{v₂} V) (Q₃ : Quiver.{v₃} V) {a d : V} (t : TensorHom Q₁ (tensor Q₂ Q₃) a d) :
    (tensorAssoc Q₁ Q₂ Q₃).invHom t = ⟨t.snd.mid, ⟨t.mid, t.fst, t.snd.fst⟩, t.snd.snd⟩ := rfl

/-- The identity (unit) quiver on `V`, with a unique arrow `a ⟶ a` for each vertex. -/
@[instance_reducible]
def idQuiver (V : Type u) : Quiver.{0} V := ⟨fun a b ↦ PLift (a = b)⟩

theorem idQuiver_def (V : Type u) : idQuiver V = ⟨fun a b ↦ PLift (a = b)⟩ := rfl

/-- Left unit equivalence `idQuiver V ⊗_V Q ≃_V Q`. -/
def tensorIdLeft {V : Type u} (Q : Quiver.{v} V) : FixedEquiv (tensor (idQuiver V) Q) Q where
  toHom := ⟨fun {_ _} t ↦ @Quiver.homOfEq V Q t.mid _ _ _ t.snd t.fst.down.symm rfl⟩
  invHom := ⟨fun {a _} e ↦ ⟨a, ⟨rfl⟩, e⟩⟩
  left_inv _ _ t := by obtain ⟨m, ⟨hm⟩, e⟩ := t; subst hm; rfl
  right_inv _ _ e := Quiver.homOfEq_rfl e

@[simp, grind =] theorem tensorIdLeft_apply {V : Type u} (Q : Quiver.{v} V) {a c : V}
    (t : TensorHom (idQuiver V) Q a c) :
    (tensorIdLeft Q).toHom t = @Quiver.homOfEq V Q t.mid c a c t.snd t.fst.down.symm rfl := rfl

@[simp, grind =] theorem tensorIdLeft_symm_apply {V : Type u} (Q : Quiver.{v} V) {a c : V}
    (e : @Quiver.Hom V Q a c) : (tensorIdLeft Q).invHom e = ⟨a, ⟨rfl⟩, e⟩ := rfl

/-- Right unit equivalence `Q ⊗_V idQuiver V ≃_V Q`. -/
def tensorIdRight {V : Type u} (Q : Quiver.{v} V) : FixedEquiv (tensor Q (idQuiver V)) Q where
  toHom := ⟨fun {_ _} t ↦ @Quiver.homOfEq V Q _ t.mid _ _ t.fst rfl t.snd.down⟩
  invHom := ⟨fun {_ c} e ↦ ⟨c, e, ⟨rfl⟩⟩⟩
  left_inv _ _ t := by obtain ⟨m, e, ⟨hm⟩⟩ := t; subst hm; rfl
  right_inv _ _ e := Quiver.homOfEq_rfl e

@[simp, grind =] theorem tensorIdRight_apply {V : Type u} (Q : Quiver.{v} V) {a c : V}
    (t : TensorHom Q (idQuiver V) a c) :
    (tensorIdRight Q).toHom t = @Quiver.homOfEq V Q a t.mid a c t.fst rfl t.snd.down := rfl

@[simp, grind =] theorem tensorIdRight_symm_apply {V : Type u} (Q : Quiver.{v} V) {a c : V}
    (e : @Quiver.Hom V Q a c) : (tensorIdRight Q).invHom e = ⟨c, e, ⟨rfl⟩⟩ := rfl

/-- Universe-lifted copy of a quiver `Q` on `V`, lifting hom-types to `Type (max v w)`. -/
@[instance_reducible]
def uliftQuiver {V : Type u} (Q : Quiver.{v} V) : Quiver.{max v w} V :=
  ⟨fun a b ↦ ULift.{w} (@Quiver.Hom V Q a b)⟩

theorem uliftQuiver_def {V : Type u} (Q : Quiver.{v} V) :
    uliftQuiver.{u, v, w} Q = ⟨fun a b ↦ ULift.{w} (@Quiver.Hom V Q a b)⟩ := rfl

/-- Canonical fixed-vertex equivalence between `uliftQuiver.{w} Q` and `Q`. -/
def uliftQuiverEquiv {V : Type u} (Q : Quiver.{v} V) : FixedEquiv (uliftQuiver.{u, v, w} Q) Q where
  toHom := ⟨fun _ _ e ↦ e.down⟩
  invHom := ⟨fun _ _ e ↦ ⟨e⟩⟩
  left_inv _ _ _ := rfl
  right_inv _ _ _ := rfl

@[simp, grind =] theorem uliftQuiverEquiv_apply {V : Type u} (Q : Quiver.{v} V) {a b : V}
    (e : @Quiver.Hom V (uliftQuiver.{u, v, w} Q) a b) :
    (uliftQuiverEquiv Q).toHom e = e.down := rfl

@[simp, grind =] theorem uliftQuiverEquiv_symm_apply {V : Type u} (Q : Quiver.{v} V) {a b : V}
    (e : @Quiver.Hom V Q a b) : (uliftQuiverEquiv Q).invHom e = ⟨e⟩ := rfl

/-! ### Path-length quivers and tensor powers -/

section PathLength

/-- Equivalence between paths of length `1` from `a` to `b` and arrows `a ⟶ b`. -/
def pathOneEquivHom {V : Type u} [Q : Quiver.{v} V] (a b : V) :
    { p : Path a b // p.length = 1 } ≃ (a ⟶ b) where
  toFun p := match p.val, p.property with
    | .nil, hp => absurd hp (by simp)
    | .cons .nil e, _ => e
    | .cons (.cons _ _) _, hp => absurd hp (by simp)
  invFun e := ⟨e.toPath, Path.length_toPath e⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil => simp at hp
    | cons q _ =>
      cases q with
      | nil => rfl
      | cons _ _ => simp at hp
  right_inv _ := rfl

@[simp, grind =] theorem pathOneEquivHom_toPath {V : Type u} [Q : Quiver.{v} V] {a b : V}
    (e : a ⟶ b) : pathOneEquivHom a b ⟨e.toPath, Path.length_toPath e⟩ = e := rfl

@[simp, grind =] theorem pathOneEquivHom_symm_apply {V : Type u} [Q : Quiver.{v} V] {a b : V}
    (e : a ⟶ b) : (pathOneEquivHom a b).symm e = ⟨e.toPath, Path.length_toPath e⟩ := rfl

/-- Equivalence between paths of length `2` from `a` to `c` and `TensorHom Q Q a c`. -/
def pathTwoEquivTensorHom {V : Type u} [Q : Quiver.{v} V] (a c : V) :
    { p : Path a c // p.length = 2 } ≃ TensorHom Q Q a c where
  toFun p := match p.val, p.property with
    | .nil, hp => absurd hp (by simp)
    | .cons .nil _, hp => absurd hp (by simp)
    | .cons (.cons .nil e₁) e₂, _ => ⟨_, e₁, e₂⟩
    | .cons (.cons (.cons _ _) _) _, hp => absurd hp (by simp)
  invFun t := ⟨t.fst.toPath.cons t.snd, rfl⟩
  left_inv := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil => simp at hp
    | cons q _ =>
      cases q with
      | nil => simp at hp
      | cons r _ =>
        cases r with
        | nil => rfl
        | cons _ _ => simp at hp
  right_inv _ := rfl

@[simp, grind =] theorem pathTwoEquivTensorHom_cons {V : Type u} [Q : Quiver.{v} V] {a b c : V}
    (e₁ : a ⟶ b) (e₂ : b ⟶ c) :
    pathTwoEquivTensorHom a c ⟨e₁.toPath.cons e₂, rfl⟩ = ⟨b, e₁, e₂⟩ := rfl

@[simp, grind =] theorem pathTwoEquivTensorHom_symm_apply {V : Type u} [Q : Quiver.{v} V]
    {a c : V} (t : TensorHom Q Q a c) :
    (pathTwoEquivTensorHom a c).symm t = ⟨t.fst.toPath.cons t.snd, rfl⟩ := rfl

/-- The length-`n` path quiver on `V`, whose arrows `a ⟶ b` are paths in `Q` of length `n`. -/
@[instance_reducible]
def lengthQuiver (V : Type u) [Q : Quiver.{v} V] (n : ℕ) : Quiver.{max u v} V :=
  ⟨fun a b ↦ { p : Path a b // p.length = n }⟩

theorem lengthQuiver_def (V : Type u) [Q : Quiver.{v} V] (n : ℕ) :
    lengthQuiver V n = ⟨fun a b ↦ { p : Path a b // p.length = n }⟩ := rfl

/-- Length-`0` paths form a quiver equivalent over `V` to `idQuiver V`. -/
def lengthQuiverZeroEquiv (V : Type u) [Q : Quiver.{v} V] :
    FixedEquiv (lengthQuiver V 0) (idQuiver V) where
  toHom := ⟨fun {_ _} p ↦ ⟨p.val.eq_of_length_zero p.property⟩⟩
  invHom := ⟨fun {a _} h ↦ ⟨h.down ▸ (Path.nil : Path a a), by cases h.down; rfl⟩⟩
  left_inv a _ p := by
    rcases p with ⟨p, hp⟩
    have h0 : a = _ := p.eq_of_length_zero hp
    cases h0; obtain rfl := p.eq_nil_of_length_zero hp; rfl
  right_inv _ _ h := by rcases h with ⟨h⟩; subst h; rfl

/-- Length-`1` paths form a quiver equivalent over `V` to `Q`. -/
def lengthQuiverOneEquiv (V : Type u) [Q : Quiver.{v} V] :
    FixedEquiv (lengthQuiver V 1) Q where
  toHom := ⟨fun {a b} p ↦ pathOneEquivHom a b p⟩
  invHom := ⟨fun {a b} e ↦ (pathOneEquivHom a b).symm e⟩
  left_inv _ _ p := (pathOneEquivHom _ _).left_inv p
  right_inv _ _ e := (pathOneEquivHom _ _).right_inv e

/-- Appending an arrow identifies `lengthQuiver V n ⊗_V Q` with `lengthQuiver V (n + 1)`. -/
def tensorLengthQuiverEquiv (V : Type u) [Q : Quiver.{v} V] (n : ℕ) :
    FixedEquiv (tensor (lengthQuiver V n) Q) (lengthQuiver V (n + 1)) where
  toHom := ⟨fun {_ _} t ↦ ⟨t.fst.val.cons t.snd, by simp [t.fst.property]⟩⟩
  invHom := ⟨fun {_ _} p ↦ match p.val, p.property with
    | .nil, hp => absurd hp (by simp)
    | .cons q e, hp => ⟨_, ⟨q, Nat.succ.inj hp⟩, e⟩⟩
  left_inv _ _ t := by rcases t with ⟨m, ⟨p, hp⟩, e⟩; rfl
  right_inv _ _ p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons _ _ => rfl

/-- The `n`-fold tensor power of a quiver `Q` on `V`: `idQuiver V` at `n = 0`, `Q` at `n = 1`
(both universe-lifted to `max u v`), and `tensorPow Q (n + 1) ⊗_V Q` for `n + 2`. -/
@[instance_reducible]
def tensorPow {V : Type u} (Q : Quiver.{v} V) : ℕ → Quiver.{max u v} V
  | 0 => uliftQuiver.{u, 0, max u v} (idQuiver V)
  | 1 => uliftQuiver.{u, v, u} Q
  | n + 2 => tensor (tensorPow Q (n + 1)) Q

theorem tensorPow_zero {V : Type u} (Q : Quiver.{v} V) :
    tensorPow Q 0 = uliftQuiver.{u, 0, max u v} (idQuiver V) := rfl

theorem tensorPow_one {V : Type u} (Q : Quiver.{v} V) :
    tensorPow Q 1 = uliftQuiver.{u, v, u} Q := rfl

theorem tensorPow_succ_succ {V : Type u} (Q : Quiver.{v} V) (n : ℕ) :
    tensorPow Q (n + 2) = tensor (tensorPow Q (n + 1)) Q := rfl

/-- `tensorPow Q 0` is equivalent over `V` to `idQuiver V`. -/
def tensorPowZeroEquiv {V : Type u} (Q : Quiver.{v} V) :
    FixedEquiv (tensorPow Q 0) (idQuiver V) := uliftQuiverEquiv (idQuiver V)

/-- `tensorPow Q 1` is equivalent over `V` to `Q`. -/
def tensorPowOneEquiv {V : Type u} (Q : Quiver.{v} V) :
    FixedEquiv (tensorPow Q 1) Q := uliftQuiverEquiv Q

/-- Successor recurrence `tensorPow Q (n + 1) ≃_V tensorPow Q n ⊗_V Q` for all `n : ℕ`. -/
def tensorPowSuccEquiv {V : Type u} (Q : Quiver.{v} V) :
    ∀ n : ℕ, FixedEquiv (tensorPow Q (n + 1)) (tensor (tensorPow Q n) Q)
  | 0 => ((tensorPowOneEquiv Q).trans (tensorIdLeft Q).symm).trans
      (FixedEquiv.tensorCongr (tensorPowZeroEquiv Q).symm (FixedEquiv.refl Q))
  | n + 1 => FixedEquiv.refl (tensorPow Q (n + 2))

/-- For every `n : ℕ`, `tensorPow Q n` is equivalent over `V` to `lengthQuiver V n`. -/
def tensorPowEquivLengthQuiver (V : Type u) [Q : Quiver.{v} V] :
    ∀ n : ℕ, FixedEquiv (tensorPow Q n) (lengthQuiver V n)
  | 0 => (tensorPowZeroEquiv Q).trans (lengthQuiverZeroEquiv V).symm
  | 1 => (tensorPowOneEquiv Q).trans (lengthQuiverOneEquiv V).symm
  | n + 2 =>
    (FixedEquiv.tensorCongr (tensorPowEquivLengthQuiver V (n + 1)) (FixedEquiv.refl Q)).trans
      (tensorLengthQuiverEquiv V (n + 1))

end PathLength

end TensorProduct

/-! ### 3. Double quivers -/

section DoubleQuiver

/-- Canonical decomposition of the total arrows of `Symmetrify V` into two copies of
`Quiver.Total V` (formal positive arrows and formal reverse arrows). -/
def symmetrifyTotalEquiv (V : Type u) [Quiver.{v} V] :
    Quiver.Total (Symmetrify V) ≃ Quiver.Total V ⊕ Quiver.Total V where
  toFun
    | ⟨a, b, Sum.inl e⟩ => Sum.inl ⟨a, b, e⟩
    | ⟨a, b, Sum.inr e⟩ => Sum.inr ⟨b, a, e⟩
  invFun
    | Sum.inl ⟨a, b, e⟩ => ⟨a, b, Hom.toPos e⟩
    | Sum.inr ⟨a, b, e⟩ => ⟨b, a, Hom.toNeg e⟩
  left_inv
    | ⟨_, _, Sum.inl _⟩ => rfl
    | ⟨_, _, Sum.inr _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _, _⟩ => rfl
    | Sum.inr ⟨_, _, _⟩ => rfl

@[simp, grind =] theorem symmetrifyTotalEquiv_apply_toPos {V : Type u} [Quiver.{v} V] {a b : V}
    (e : a ⟶ b) : symmetrifyTotalEquiv V ⟨a, b, Hom.toPos e⟩ = Sum.inl ⟨a, b, e⟩ := rfl

@[simp, grind =] theorem symmetrifyTotalEquiv_apply_toNeg {V : Type u} [Quiver.{v} V] {a b : V}
    (e : b ⟶ a) : symmetrifyTotalEquiv V ⟨a, b, Hom.toNeg e⟩ = Sum.inr ⟨b, a, e⟩ := rfl

@[simp, grind =] theorem symmetrifyTotalEquiv_symm_inl {V : Type u} [Quiver.{v} V]
    (t : Quiver.Total V) :
    (symmetrifyTotalEquiv V).symm (Sum.inl t) = ⟨t.left, t.right, Hom.toPos t.hom⟩ := rfl

@[simp, grind =] theorem symmetrifyTotalEquiv_symm_inr {V : Type u} [Quiver.{v} V]
    (t : Quiver.Total V) :
    (symmetrifyTotalEquiv V).symm (Sum.inr t) = ⟨t.right, t.left, Hom.toNeg t.hom⟩ := rfl

/-- Total-arrow cardinality of the doubled quiver:
`#(Quiver.Total (Symmetrify V)) = #(Quiver.Total V) + #(Quiver.Total V)`. -/
theorem cardinal_total_symmetrify (V : Type u) [Quiver.{v} V] :
    Cardinal.mk (Quiver.Total (Symmetrify V)) =
      Cardinal.mk (Quiver.Total V) + Cardinal.mk (Quiver.Total V) := by
  rw [(symmetrifyTotalEquiv V).cardinal_eq, Cardinal.mk_sum, Cardinal.lift_id]

/-- In `Symmetrify V`, `e.toPos` and `e.toNeg` of any self-loop `e : a ⟶ a` are distinct. -/
theorem Hom.toPos_ne_toNeg {V : Type u} [Quiver.{v} V] {a : V} (e : a ⟶ a) :
    (e.toPos : @Quiver.Hom (Symmetrify V) _ a a) ≠ e.toNeg := Sum.inl_ne_inr

/-- In `Symmetrify V`, every positive arrow `e.toPos` is distinct from every reverse `f.toNeg`. -/
theorem Hom.toPos_ne_toNeg' {V : Type u} [Quiver.{v} V] {a b : V} (e : a ⟶ b) (f : b ⟶ a) :
    (e.toPos : @Quiver.Hom (Symmetrify V) _ a b) ≠ f.toNeg := Sum.inl_ne_inr

end DoubleQuiver

/-! ### 4. Schurian and complete quivers, tensor degrees, and nontrivial witnesses -/

section SchurianAndComplete

/-- A quiver `V` is *Schurian* if there is at most one arrow between any two vertices. -/
class IsSchurian (V : Type u) [Quiver.{v} V] : Prop where
  /-- Between any two vertices `a, b : V`, `a ⟶ b` is a subsingleton. -/
  subsingleton_hom : ∀ a b : V, Subsingleton (a ⟶ b)

attribute [instance] IsSchurian.subsingleton_hom

lemma isSchurian_def (V : Type u) [Quiver.{v} V] :
    IsSchurian V ↔ ∀ a b : V, Subsingleton (a ⟶ b) :=
  ⟨fun h ↦ h.subsingleton_hom, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isSchurian_iff (V : Type u) [Quiver.{v} V] :
    IsSchurian V ↔ ∀ a b : V, Subsingleton (a ⟶ b) := isSchurian_def V

theorem isSchurian_iff_isThin (V : Type u) [Quiver.{v} V] : IsSchurian V ↔ IsThin V :=
  isSchurian_iff V

/-- In a Schurian quiver, any two parallel arrows `e₁, e₂ : a ⟶ b` are equal. -/
theorem IsSchurian.hom_eq {V : Type u} [Quiver.{v} V] [IsSchurian V] {a b : V}
    (e₁ e₂ : a ⟶ b) : e₁ = e₂ := Subsingleton.elim e₁ e₂

/-- The opposite of a Schurian quiver is Schurian. -/
instance instIsSchurianOpposite {V : Type u} [Quiver.{v} V] [IsSchurian V] :
    IsSchurian Vᵒᵖ where
  subsingleton_hom a b := (Hom.opEquiv (V := V) (X := b.unop) (Y := a.unop)).symm.subsingleton

/-- `Vᵒᵖ` is Schurian if and only if `V` is Schurian. -/
theorem isSchurian_op_iff (V : Type u) [Quiver.{v} V] : IsSchurian Vᵒᵖ ↔ IsSchurian V :=
  ⟨fun _ ↦ ⟨fun a b ↦ (Hom.opEquiv (V := V) (X := a) (Y := b)).subsingleton⟩,
    fun _ ↦ instIsSchurianOpposite⟩

/-- Every empty quiver is Schurian. -/
instance instIsSchurianEmpty (V : Type u) : IsSchurian (Empty V) where
  subsingleton_hom _ _ := inferInstanceAs (Subsingleton PEmpty)

/-- The identity quiver `idQuiver V` is Schurian. -/
instance instIsSchurianIdQuiver (V : Type u) : @IsSchurian V (idQuiver V) :=
  @IsSchurian.mk V (idQuiver V) fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Fixed-vertex equivalence preserves and reflects Schurianity. -/
theorem isSchurian_congr {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
    (e : FixedEquiv Q₁ Q₂) : @IsSchurian V Q₁ ↔ @IsSchurian V Q₂ :=
  ⟨fun _ ↦ @IsSchurian.mk V Q₂ fun a b ↦ (e.homEquiv a b).symm.subsingleton,
    fun _ ↦ @IsSchurian.mk V Q₁ fun a b ↦ (e.homEquiv a b).subsingleton⟩

/-- A quiver `V` is *complete of degree `κ`* if every hom-type `a ⟶ b` has cardinality `κ`. -/
class IsCompleteOfDegree (V : Type u) [Quiver.{v} V] (κ : Cardinal.{v}) : Prop where
  /-- Every hom-type `a ⟶ b` has cardinality `κ`. -/
  mk_hom_eq : ∀ a b : V, Cardinal.mk (a ⟶ b) = κ

lemma isCompleteOfDegree_def (V : Type u) [Quiver.{v} V] (κ : Cardinal.{v}) :
    IsCompleteOfDegree V κ ↔ ∀ a b : V, Cardinal.mk (a ⟶ b) = κ :=
  ⟨fun h ↦ h.mk_hom_eq, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isCompleteOfDegree_iff (V : Type u) [Quiver.{v} V] (κ : Cardinal.{v}) :
    IsCompleteOfDegree V κ ↔ ∀ a b : V, Cardinal.mk (a ⟶ b) = κ :=
  isCompleteOfDegree_def V κ

/-- The opposite of a quiver complete of degree `κ` is complete of degree `κ`. -/
instance instIsCompleteOfDegreeOpposite {V : Type u} [Quiver.{v} V] {κ : Cardinal.{v}}
    [IsCompleteOfDegree V κ] : IsCompleteOfDegree Vᵒᵖ κ where
  mk_hom_eq a b := by
    rw [← (Hom.opEquiv (V := V) (X := b.unop) (Y := a.unop)).cardinal_eq]
    exact IsCompleteOfDegree.mk_hom_eq b.unop a.unop

/-- `Vᵒᵖ` is complete of degree `κ` if and only if `V` is complete of degree `κ`. -/
theorem isCompleteOfDegree_op_iff (V : Type u) [Quiver.{v} V] (κ : Cardinal.{v}) :
    IsCompleteOfDegree Vᵒᵖ κ ↔ IsCompleteOfDegree V κ :=
  ⟨fun h ↦ ⟨fun a b ↦ by
      rw [(Hom.opEquiv (V := V) (X := a) (Y := b)).cardinal_eq]
      exact h.mk_hom_eq (Opposite.op b) (Opposite.op a)⟩,
    fun _ ↦ instIsCompleteOfDegreeOpposite⟩

/-- Fixed-vertex equivalence transfers `IsCompleteOfDegree` across compatible lifted degrees. -/
theorem isCompleteOfDegree_congr_lift {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
    (e : FixedEquiv Q₁ Q₂) {κ₁ : Cardinal.{v₁}} {κ₂ : Cardinal.{v₂}}
    (hκ : Cardinal.lift.{v₂} κ₁ = Cardinal.lift.{v₁} κ₂) :
    @IsCompleteOfDegree V Q₁ κ₁ ↔ @IsCompleteOfDegree V Q₂ κ₂ := by
  constructor
  · intro h₁
    refine @IsCompleteOfDegree.mk V Q₂ κ₂ fun a b ↦ Cardinal.lift_inj.{v₂, v₁}.mp ?_
    calc Cardinal.lift.{v₁} (Cardinal.mk (@Quiver.Hom V Q₂ a b))
        = Cardinal.lift.{v₂} (Cardinal.mk (@Quiver.Hom V Q₁ a b)) :=
          (e.homEquiv a b).symm.lift_cardinal_eq
      _ = Cardinal.lift.{v₂} κ₁ := by rw [h₁.mk_hom_eq a b]
      _ = Cardinal.lift.{v₁} κ₂ := hκ
  · intro h₂
    refine @IsCompleteOfDegree.mk V Q₁ κ₁ fun a b ↦ Cardinal.lift_inj.{v₁, v₂}.mp ?_
    calc Cardinal.lift.{v₂} (Cardinal.mk (@Quiver.Hom V Q₁ a b))
        = Cardinal.lift.{v₁} (Cardinal.mk (@Quiver.Hom V Q₂ a b)) :=
          (e.homEquiv a b).lift_cardinal_eq
      _ = Cardinal.lift.{v₁} κ₂ := by rw [h₂.mk_hom_eq a b]
      _ = Cardinal.lift.{v₂} κ₁ := hκ.symm

/-- Fixed-vertex equivalence between quivers in the same universe preserves `IsCompleteOfDegree`. -/
theorem isCompleteOfDegree_congr {V : Type u} {Q₁ Q₂ : Quiver.{v} V} (e : FixedEquiv Q₁ Q₂)
    (κ : Cardinal.{v}) : @IsCompleteOfDegree V Q₁ κ ↔ @IsCompleteOfDegree V Q₂ κ :=
  isCompleteOfDegree_congr_lift e rfl

/-- A quiver `V` is *1-complete* if there is a unique arrow between any two vertices. -/
class IsCompleteOne (V : Type u) [Quiver.{v} V] : Prop where
  /-- Between any two vertices there is at least one arrow. -/
  nonempty_hom : ∀ a b : V, Nonempty (a ⟶ b)
  /-- Between any two vertices there is at most one arrow. -/
  subsingleton_hom : ∀ a b : V, Subsingleton (a ⟶ b)

lemma isCompleteOne_def (V : Type u) [Quiver.{v} V] :
    IsCompleteOne V ↔ (∀ a b : V, Nonempty (a ⟶ b)) ∧ (∀ a b : V, Subsingleton (a ⟶ b)) :=
  ⟨fun h ↦ ⟨h.nonempty_hom, h.subsingleton_hom⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =] theorem isCompleteOne_iff (V : Type u) [Quiver.{v} V] :
    IsCompleteOne V ↔ ∀ a b : V, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) :=
  ⟨fun h a b ↦ ⟨h.nonempty_hom a b, h.subsingleton_hom a b⟩, fun h ↦ ⟨fun a b ↦ (h a b).1,
    fun a b ↦ (h a b).2⟩⟩

/-- Every 1-complete quiver is Schurian. -/
instance (priority := 100) IsCompleteOne.toIsSchurian (V : Type u) [Quiver.{v} V]
    [IsCompleteOne V] : IsSchurian V := ⟨IsCompleteOne.subsingleton_hom⟩

/-- A quiver is 1-complete if and only if it is complete of cardinal degree `1`. -/
theorem isCompleteOne_iff_isCompleteOfDegree_one (V : Type u) [Quiver.{v} V] :
    IsCompleteOne V ↔ IsCompleteOfDegree V 1 := by
  simp only [isCompleteOne_iff, isCompleteOfDegree_iff, Cardinal.eq_one_iff_unique, and_comm]

/-- The opposite of a 1-complete quiver is 1-complete. -/
instance instIsCompleteOneOpposite {V : Type u} [Quiver.{v} V] [IsCompleteOne V] :
    IsCompleteOne Vᵒᵖ where
  nonempty_hom a b := let ⟨e⟩ := IsCompleteOne.nonempty_hom b.unop a.unop; ⟨Hom.op e⟩
  subsingleton_hom a b := (Hom.opEquiv (V := V) (X := b.unop) (Y := a.unop)).symm.subsingleton

/-- `Vᵒᵖ` is 1-complete if and only if `V` is 1-complete. -/
theorem isCompleteOne_op_iff (V : Type u) [Quiver.{v} V] :
    IsCompleteOne Vᵒᵖ ↔ IsCompleteOne V := by
  simp only [isCompleteOne_iff_isCompleteOfDegree_one, isCompleteOfDegree_op_iff]

/-- Fixed-vertex equivalence preserves and reflects 1-completeness. -/
theorem isCompleteOne_congr {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
    (e : FixedEquiv Q₁ Q₂) : @IsCompleteOne V Q₁ ↔ @IsCompleteOne V Q₂ := by
  simp only [isCompleteOne_iff]
  refine ⟨fun h a b ↦ ⟨⟨e.homEquiv a b (h a b).1.some⟩,
      @Equiv.subsingleton _ _ (e.homEquiv a b).symm (h a b).2⟩,
    fun h a b ↦ ⟨⟨(e.homEquiv a b).symm (h a b).1.some⟩,
      @Equiv.subsingleton _ _ (e.homEquiv a b) (h a b).2⟩⟩

/-- Every codiscrete category `CategoryTheory.Codiscrete α` is a 1-complete quiver. -/
instance isCompleteOne_codiscrete (α : Type u) : IsCompleteOne (CategoryTheory.Codiscrete α) where
  nonempty_hom _ _ := ⟨default⟩
  subsingleton_hom _ _ := inferInstance

/-- Every codiscrete category `CategoryTheory.Codiscrete α` is complete of degree `1`. -/
theorem isCompleteOfDegree_codiscrete (α : Type u) :
    IsCompleteOfDegree (CategoryTheory.Codiscrete α) 1 :=
  (isCompleteOne_iff_isCompleteOfDegree_one (CategoryTheory.Codiscrete α)).mp inferInstance

/-- Tensor product of quivers complete of degrees `κ₁` and `κ₂` is complete of degree
`#V * (κ₁ * κ₂)` (up to universe lifting). -/
theorem isCompleteOfDegree_tensor {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V}
    {κ₁ : Cardinal.{v₁}} {κ₂ : Cardinal.{v₂}} (h₁ : @IsCompleteOfDegree V Q₁ κ₁)
    (h₂ : @IsCompleteOfDegree V Q₂ κ₂) :
    @IsCompleteOfDegree V (tensor Q₁ Q₂)
      (Cardinal.lift.{max v₁ v₂} (Cardinal.mk V) *
        (Cardinal.lift.{max u v₂} κ₁ * Cardinal.lift.{max u v₁} κ₂)) := by
  refine @IsCompleteOfDegree.mk V (tensor Q₁ Q₂) _ fun a c ↦ ?_
  rw [show (@Quiver.Hom V (tensor Q₁ Q₂) a c) = TensorHom Q₁ Q₂ a c from rfl]
  rw [(TensorHom.equivSigma Q₁ Q₂ a c).cardinal_eq, Cardinal.mk_sigma]
  have hconst : (fun b : V ↦ Cardinal.mk (@Quiver.Hom V Q₁ a b × @Quiver.Hom V Q₂ b c)) =
      fun _ : V ↦ Cardinal.lift.{v₂} κ₁ * Cardinal.lift.{v₁} κ₂ := by
    funext b; rw [Cardinal.mk_prod, h₁.mk_hom_eq a b, h₂.mk_hom_eq b c]
  rw [hconst, Cardinal.sum_const, Cardinal.lift_mul, Cardinal.lift_lift, Cardinal.lift_lift]

/-- Tensor product of two 1-complete quivers on a finite vertex type `V` is complete of degree
`Fintype.card V`. -/
theorem isCompleteOfDegree_tensor_of_isCompleteOne {V : Type u} [Fintype V]
    {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V} (h₁ : @IsCompleteOne V Q₁)
    (h₂ : @IsCompleteOne V Q₂) :
    @IsCompleteOfDegree V (tensor Q₁ Q₂) (Fintype.card V : Cardinal.{max u v₁ v₂}) := by
  have hd₁ : @IsCompleteOfDegree V Q₁ 1 := (@isCompleteOne_iff_isCompleteOfDegree_one V Q₁).mp h₁
  have hd₂ : @IsCompleteOfDegree V Q₂ 1 := (@isCompleteOne_iff_isCompleteOfDegree_one V Q₂).mp h₂
  simpa only [Cardinal.lift_one, mul_one, Cardinal.mk_fintype, Cardinal.lift_natCast] using
    isCompleteOfDegree_tensor hd₁ hd₂

/-! ### 5. Nontrivial two-vertex separating witnesses -/

section Witnesses

/-- The two-vertex single-step quiver with one arrow `fst ⟶ snd` and no other arrows. -/
inductive StepTwoQuiver : Type
  | fst
  | snd
  deriving DecidableEq

namespace StepTwoQuiver

/-- Canonical quiver structure on `StepTwoQuiver` with one arrow `fst ⟶ snd`. -/
instance instQuiver : Quiver.{0} StepTwoQuiver where
  Hom a b := match a, b with
    | .fst, .snd => Unit
    | _, _ => PEmpty

/-- `StepTwoQuiver` is nontrivial (`fst ≠ snd`). -/
instance instNontrivial : Nontrivial StepTwoQuiver := ⟨⟨.fst, .snd, StepTwoQuiver.noConfusion⟩⟩

/-- `StepTwoQuiver` is finite with two vertices. -/
instance instFintype : Fintype StepTwoQuiver := ⟨{.fst, .snd}, fun x ↦ by cases x <;> simp⟩

/-- Every hom-type of `StepTwoQuiver` is finite. -/
instance instFiniteHom (a b : StepTwoQuiver) : Finite (a ⟶ b) :=
  match a, b with
  | .fst, .snd => inferInstanceAs (Finite Unit)
  | .fst, .fst => inferInstanceAs (Finite PEmpty)
  | .snd, .fst => inferInstanceAs (Finite PEmpty)
  | .snd, .snd => inferInstanceAs (Finite PEmpty)

/-- The unique arrow `fst ⟶ snd` in `StepTwoQuiver`. -/
def stepArrow : StepTwoQuiver.fst ⟶ StepTwoQuiver.snd := ()

end StepTwoQuiver

theorem nontrivial_codiscreteBool : Nontrivial (CategoryTheory.Codiscrete Bool) :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg CategoryTheory.Codiscrete.as h)⟩⟩

theorem isCompleteOne_codiscreteBool : IsCompleteOne (CategoryTheory.Codiscrete Bool) :=
  inferInstance

theorem isSchurian_codiscreteBool : IsSchurian (CategoryTheory.Codiscrete Bool) := inferInstance

theorem isCompleteOfDegree_codiscreteBool : IsCompleteOfDegree (CategoryTheory.Codiscrete Bool) 1 :=
  isCompleteOfDegree_codiscrete Bool

/-- Positive `[Nontrivial]` witness: `Quiver.StepTwoQuiver` is Schurian. -/
theorem isSchurian_stepTwoQuiver : IsSchurian StepTwoQuiver := by
  refine ⟨fun a b ↦ ?_⟩
  match a, b with
  | .fst, .snd => exact inferInstanceAs (Subsingleton Unit)
  | .fst, .fst => exact inferInstanceAs (Subsingleton PEmpty)
  | .snd, .fst => exact inferInstanceAs (Subsingleton PEmpty)
  | .snd, .snd => exact inferInstanceAs (Subsingleton PEmpty)

/-- Negative `[Nontrivial]` witness: `Quiver.StepTwoQuiver` is not 1-complete. -/
theorem not_isCompleteOne_stepTwoQuiver : ¬ IsCompleteOne StepTwoQuiver := fun h ↦
  PEmpty.elim (h.nonempty_hom .snd .fst).some

/-- Negative `[Nontrivial]` witness: `Quiver.StepTwoQuiver` is not complete of any degree `κ`. -/
theorem not_exists_isCompleteOfDegree_stepTwoQuiver :
    ¬ ∃ κ : Cardinal.{0}, IsCompleteOfDegree StepTwoQuiver κ := by
  rintro ⟨κ, h⟩
  have h01 : (1 : Cardinal.{0}) = κ := (Cardinal.mk_unit).symm.trans (h.mk_hom_eq .fst .snd)
  have h10 : (0 : Cardinal.{0}) = κ := (Cardinal.mk_pempty).symm.trans (h.mk_hom_eq .snd .fst)
  exact zero_ne_one (h10.trans h01.symm)

/-- Positive `[Nontrivial]` degree-`2` witness: the tensor square of `CategoryTheory.Codiscrete
Bool` is complete of degree `2`. -/
theorem isCompleteOfDegree_tensor_codiscreteBool :
    @IsCompleteOfDegree (CategoryTheory.Codiscrete Bool)
      (tensor inferInstance inferInstance) 2 := by
  let instFin : Fintype (CategoryTheory.Codiscrete Bool) :=
    Fintype.ofEquiv Bool CategoryTheory.codiscreteEquiv.symm
  have hcard : @Fintype.card (CategoryTheory.Codiscrete Bool) instFin = 2 := by
    simpa only [Fintype.card_bool] using
      (@Fintype.card_congr Bool (CategoryTheory.Codiscrete Bool) _ instFin
        CategoryTheory.codiscreteEquiv.symm).symm
  simpa only [hcard, Nat.cast_ofNat] using
    @isCompleteOfDegree_tensor_of_isCompleteOne (CategoryTheory.Codiscrete Bool) instFin
      (inferInstance : Quiver (CategoryTheory.Codiscrete Bool))
      (inferInstance : Quiver (CategoryTheory.Codiscrete Bool))
      (isCompleteOne_codiscrete Bool) (isCompleteOne_codiscrete Bool)

/-- Negative `[Nontrivial]` witness: `tensor` does not preserve Schurianity. -/
theorem not_isSchurian_tensor_codiscreteBool :
    ¬ @IsSchurian (CategoryTheory.Codiscrete Bool) (tensor inferInstance inferInstance) := by
  intro hsch
  let x : CategoryTheory.Codiscrete Bool := ⟨false⟩
  let y : CategoryTheory.Codiscrete Bool := ⟨true⟩
  let Q := (inferInstance : Quiver (CategoryTheory.Codiscrete Bool))
  let t₁ : TensorHom Q Q x x := ⟨x, (), ()⟩
  let t₂ : TensorHom Q Q x x := ⟨y, (), ()⟩
  have heq : t₁ = t₂ :=
    @IsSchurian.hom_eq (CategoryTheory.Codiscrete Bool) (tensor Q Q) hsch x x t₁ t₂
  exact Bool.false_ne_true (congrArg (fun t ↦ t.mid.as) heq)

/-- Negative `[Nontrivial]` witness: `tensor` does not preserve 1-completeness. -/
theorem not_isCompleteOne_tensor_codiscreteBool :
    ¬ @IsCompleteOne (CategoryTheory.Codiscrete Bool) (tensor inferInstance inferInstance) :=
  fun h ↦ not_isSchurian_tensor_codiscreteBool
    (@IsCompleteOne.toIsSchurian (CategoryTheory.Codiscrete Bool)
      (tensor inferInstance inferInstance) h)

/-- Nontrivial `tensorPow` witness on `CategoryTheory.Codiscrete Bool`: `⟨false⟩` admits two
distinct length-`2` paths to itself corresponding to middle vertices `⟨false⟩` and `⟨true⟩`. -/
theorem exists_two_length_two_paths_codiscreteBool :
    ∃ p₁ p₂ : Path (⟨false⟩ : CategoryTheory.Codiscrete Bool) ⟨false⟩,
      p₁.length = 2 ∧ p₂.length = 2 ∧ p₁ ≠ p₂ := by
  let x : CategoryTheory.Codiscrete Bool := ⟨false⟩
  let y : CategoryTheory.Codiscrete Bool := ⟨true⟩
  refine ⟨(@Quiver.Hom.toPath (CategoryTheory.Codiscrete Bool) _ x x ()).cons (() : x ⟶ x),
    (@Quiver.Hom.toPath (CategoryTheory.Codiscrete Bool) _ x y ()).cons (() : y ⟶ x),
    rfl, rfl, fun h ↦ ?_⟩
  have hsub :
      (⟨(@Quiver.Hom.toPath (CategoryTheory.Codiscrete Bool) _ x x ()).cons (() : x ⟶ x),
        rfl⟩ : { p : Path x x // p.length = 2 }) =
      ⟨(@Quiver.Hom.toPath (CategoryTheory.Codiscrete Bool) _ x y ()).cons (() : y ⟶ x),
        rfl⟩ := Subtype.ext h
  exact Bool.false_ne_true (congrArg (fun q ↦ (pathTwoEquivTensorHom x x q).mid.as) hsub)

end Witnesses

end SchurianAndComplete

end Quiver
