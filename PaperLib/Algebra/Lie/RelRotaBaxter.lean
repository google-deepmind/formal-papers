module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Matrix
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
import Mathlib.Tactic.FinCases

/-!
# Relative Rota–Baxter Lie Algebras, Representations, and Derivations

Over an arbitrary commutative ring `R`, this module develops relative Rota–Baxter operators on
Lie modules (`LieModule.IsRelRotaBaxterOp`), the induced Lie algebra structure
(`LieAlgebra.RelRotaBaxter.InducedLie`), morphisms and automorphism groups
(`LieAlgebra.RelRotaBaxter.Hom`, `LieAlgebra.RelRotaBaxter.Equiv`), representations on `2`-term
complexes (`LieAlgebra.RelRotaBaxter.Rep`) together with the semidirect product relative
Rota–Baxter Lie algebra (`SemidirectAlg`, `SemidirectMod`, `semidirectOp`), the derivation Lie
algebra (`LieAlgebra.RelRotaBaxter.Derivation`), and non-degenerate witnesses on the `2 × 2`
upper-triangular Borel subalgebra.

## Main declarations

* `LieModule.IsRelRotaBaxterOp`, `LieModule.isRelRotaBaxterOp_iff`,
  `LieModule.isRelRotaBaxterOp_adjoint_iff`: relative Rota–Baxter operators of weight zero and the
  equivalence with `RotaBaxter.IsLieRotaBaxterOp 0` on the adjoint module.
* `LieAlgebra.RelRotaBaxter.InducedLie`, `LieAlgebra.RelRotaBaxter.InducedLie.toBaseHom`: the
  sub-adjacent Lie algebra on `V` and its Lie homomorphism `T` into `A`.
* `LieAlgebra.RelRotaBaxter.Hom`, `LieAlgebra.RelRotaBaxter.Equiv`: morphisms and equivalences of
  relative Rota–Baxter Lie algebras, with `Group (Equiv T T)`.
* `LieAlgebra.RelRotaBaxter.Rep`, `LieAlgebra.RelRotaBaxter.SemidirectAlg`,
  `LieAlgebra.RelRotaBaxter.SemidirectMod`, `LieAlgebra.RelRotaBaxter.semidirectOp`:
  representations on a `2`-term complex `S : M →ₗ[R] B` and their semidirect product.
* `LieAlgebra.RelRotaBaxter.Derivation`: the Lie algebra of derivations of `(A, V, T)`.
* `LieAlgebra.RelRotaBaxter.upperTriangularOp`: non-abelian relative Rota–Baxter witness on
  `TauCeti.upperTriangular R (Fin 2)` acting on `Fin 2 → R`.

## References

* Qinxiu Sun, Qianwen Zhu, *Non-abelian extensions of relative Rota-Baxter Lie algebras and
  Wells type exact sequences*, arXiv:2404.02752 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LieModule

section Predicate

variable {R : Type*} {A : Type*} {V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V]

/-- An `R`-linear map `T : V →ₗ[R] A` from an `A`-Lie-module `V` into the `R`-Lie algebra `A` is
a relative Rota–Baxter operator (of weight zero, also called an `𝒪`-operator) if
`⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)` for all `u, v : V`. -/
class IsRelRotaBaxterOp (T : V →ₗ[R] A) : Prop where
  /-- The relative Rota–Baxter identity `⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)`. -/
  map_lie_relRotaBaxter (u v : V) : ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)

/-- Characterizing equation for `LieModule.IsRelRotaBaxterOp`. -/
theorem isRelRotaBaxterOp_def (T : V →ₗ[R] A) :
    IsRelRotaBaxterOp T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  ⟨fun h ↦ h.map_lie_relRotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `LieModule.IsRelRotaBaxterOp`. -/
@[simp, grind =]
theorem isRelRotaBaxterOp_iff {T : V →ₗ[R] A} :
    IsRelRotaBaxterOp T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  isRelRotaBaxterOp_def T

/-- The zero linear map is always a relative Rota–Baxter operator. -/
instance instIsRelRotaBaxterOpZero : IsRelRotaBaxterOp (0 : V →ₗ[R] A) where
  map_lie_relRotaBaxter _ _ := by simp

/-- Relative Rota–Baxter operators are closed under scalar multiplication. -/
theorem isRelRotaBaxterOp_smul [LieModule R A V] {T : V →ₗ[R] A} (hT : IsRelRotaBaxterOp T)
    (c : R) : IsRelRotaBaxterOp (c • T) where
  map_lie_relRotaBaxter u v := by
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, hT.map_lie_relRotaBaxter, map_sub,
      map_smul, smul_sub]

/-- Any `R`-linear map from a trivial module into an abelian Lie algebra is a relative
Rota–Baxter operator. -/
theorem isRelRotaBaxterOp_of_isTrivial [IsLieAbelian A] [IsTrivial A V] (T : V →ₗ[R] A) :
    IsRelRotaBaxterOp T where
  map_lie_relRotaBaxter u v := by
    simp only [trivial_lie_zero, sub_self, map_zero]

/-- On the adjoint module `V = A`, `T : A →ₗ[R] A` is a relative Rota–Baxter operator iff it is
a Lie Rota–Baxter operator of weight `0` (`RotaBaxter.IsLieRotaBaxterOp 0 T`). -/
theorem isRelRotaBaxterOp_adjoint_iff (P : A →ₗ[R] A) :
    IsRelRotaBaxterOp P ↔ RotaBaxter.IsLieRotaBaxterOp (0 : R) P := by
  simp only [isRelRotaBaxterOp_iff, RotaBaxter.isLieRotaBaxterOp_iff, zero_smul, add_zero]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [sub_eq_add_neg, lie_skew (P y) x] using h x y
  · simpa [sub_eq_add_neg, lie_skew (P y) x] using h x y

end Predicate

end LieModule

namespace LieAlgebra.RelRotaBaxter

section InducedLie

variable {R : Type*} {A : Type*} {V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V]

/-- Wrapper type carrying the sub-adjacent Lie bracket `⁅u, v⁆_T = ⁅T u, v⁆ - ⁅T v, u⁆`
on `V` associated to a relative Rota–Baxter operator `T : V →ₗ[R] A`. -/
@[ext]
structure InducedLie (T : V →ₗ[R] A) where
  /-- The underlying vector in `V`. -/
  val : V

namespace InducedLie

variable {T : V →ₗ[R] A}

/-- Equivalence identifying `InducedLie T` with the underlying module `V`. -/
@[expose] def toEquiv (T : V →ₗ[R] A) : InducedLie T ≃ V where
  toFun u := u.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (InducedLie T) := (toEquiv T).addCommGroup

instance instModule : Module R (InducedLie T) :=
  { toEquiv T with map_add' := fun _ _ ↦ rfl : InducedLie T ≃+ V }.module R

/-- Linear equivalence identifying `InducedLie T` with `V`. -/
def equiv : InducedLie T ≃ₗ[R] V where
  __ := toEquiv T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem val_zero : (0 : InducedLie T).val = 0 := by rfl

@[simp, grind =] theorem val_add (u v : InducedLie T) : (u + v).val = u.val + v.val := by rfl

@[simp, grind =] theorem val_neg (u : InducedLie T) : (-u).val = -u.val := by rfl

@[simp, grind =] theorem val_sub (u v : InducedLie T) : (u - v).val = u.val - v.val := by rfl

@[simp, grind =] theorem val_smul (c : R) (u : InducedLie T) : (c • u).val = c • u.val := by rfl

@[simp] theorem equiv_apply (u : InducedLie T) : equiv u = u.val := by rfl

@[simp] theorem equiv_symm_apply (v : V) : (equiv (T := T)).symm v = ⟨v⟩ := by rfl

section LieStructure

variable [LieRingModule A V]

/-- The sub-adjacent bracket `⁅u, v⁆_T = ⁅T u, v⁆ - ⁅T v, u⁆` on `InducedLie T`. -/
instance instBracket : Bracket (InducedLie T) (InducedLie T) where
  bracket u v := ⟨⁅T u.val, v.val⁆ - ⁅T v.val, u.val⁆⟩

@[simp, grind =]
theorem val_lie (u v : InducedLie T) :
    ⁅u, v⁆.val = ⁅T u.val, v.val⁆ - ⁅T v.val, u.val⁆ := by rfl

private lemma jacobi_aux [hT : LieModule.IsRelRotaBaxterOp T] (u v w : V) :
    (⁅T (⁅T u, v⁆ - ⁅T v, u⁆), w⁆ - ⁅T w, ⁅T u, v⁆ - ⁅T v, u⁆⁆) +
      (⁅T (⁅T v, w⁆ - ⁅T w, v⁆), u⁆ - ⁅T u, ⁅T v, w⁆ - ⁅T w, v⁆⁆) +
        (⁅T (⁅T w, u⁆ - ⁅T u, w⁆), v⁆ - ⁅T v, ⁅T w, u⁆ - ⁅T u, w⁆⁆) = 0 := by
  have h1 := hT.map_lie_relRotaBaxter u v
  have h2 := hT.map_lie_relRotaBaxter v w
  have h3 := hT.map_lie_relRotaBaxter w u
  rw [← h1, ← h2, ← h3, lie_sub, lie_sub, lie_sub]
  have j1 : ⁅⁅T u, T v⁆, w⁆ = ⁅T u, ⁅T v, w⁆⁆ - ⁅T v, ⁅T u, w⁆⁆ := lie_lie _ _ _
  have j2 : ⁅⁅T v, T w⁆, u⁆ = ⁅T v, ⁅T w, u⁆⁆ - ⁅T w, ⁅T v, u⁆⁆ := lie_lie _ _ _
  have j3 : ⁅⁅T w, T u⁆, v⁆ = ⁅T w, ⁅T u, v⁆⁆ - ⁅T u, ⁅T w, v⁆⁆ := lie_lie _ _ _
  rw [j1, j2, j3]
  abel

/-- Any relative Rota–Baxter operator `T` equips `InducedLie T` with a `LieRing` structure. -/
instance instLieRing [hT : LieModule.IsRelRotaBaxterOp T] : LieRing (InducedLie T) where
  add_lie u v w := InducedLie.ext <| by
    simp only [val_lie, val_add, map_add, add_lie, lie_add]; abel
  lie_add u v w := InducedLie.ext <| by
    simp only [val_lie, val_add, map_add, add_lie, lie_add]; abel
  lie_self u := InducedLie.ext <| by simp only [val_lie, sub_self, val_zero]
  leibniz_lie u v w := InducedLie.ext <| by
    have hj := jacobi_aux (T := T) u.val v.val w.val
    simp only [val_add, val_lie]
    rw [show ⁅T (⁅T w.val, u.val⁆ - ⁅T u.val, w.val⁆), v.val⁆ =
        -⁅T (⁅T u.val, w.val⁆ - ⁅T w.val, u.val⁆), v.val⁆ by
      rw [← neg_lie, ← map_neg, neg_sub]] at hj
    rw [show ⁅T v.val, ⁅T w.val, u.val⁆ - ⁅T u.val, w.val⁆⁆ =
        -⁅T v.val, ⁅T u.val, w.val⁆ - ⁅T w.val, u.val⁆⁆ by
      rw [← lie_neg, neg_sub]] at hj
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero]; convert hj using 1; abel)

/-- Any relative Rota–Baxter operator `T` equips `InducedLie T` with a `LieAlgebra R` structure. -/
instance instLieAlgebra [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] :
    LieAlgebra R (InducedLie T) where
  lie_smul c u v := InducedLie.ext <| by
    simp only [val_lie, val_smul, map_smul, lie_smul, smul_lie, smul_sub]

/-- The operator `T` itself is an `R`-Lie algebra homomorphism `InducedLie T →ₗ⁅R⁆ A`. -/
def toBaseHom [LieModule R A V] [hT : LieModule.IsRelRotaBaxterOp T] :
    InducedLie T →ₗ⁅R⁆ A where
  toFun u := T u.val
  map_add' u v := by simp
  map_smul' c u := by simp
  map_lie' {u v} := by simp [hT.map_lie_relRotaBaxter]

@[simp, grind =]
theorem toBaseHom_apply [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] (u : InducedLie T) :
    toBaseHom u = T u.val := by rfl

end LieStructure

end InducedLie

end InducedLie

section HomEquiv

variable {R : Type*} {A₁ V₁ A₂ V₂ A₃ V₃ : Type*} [CommRing R]
  [LieRing A₁] [LieAlgebra R A₁] [AddCommGroup V₁] [Module R V₁] [LieRingModule A₁ V₁]
  [LieRing A₂] [LieAlgebra R A₂] [AddCommGroup V₂] [Module R V₂] [LieRingModule A₂ V₂]
  [LieRing A₃] [LieAlgebra R A₃] [AddCommGroup V₃] [Module R V₃] [LieRingModule A₃ V₃]

/-- A homomorphism of relative Rota–Baxter Lie algebras `(A₁, V₁, T₁) → (A₂, V₂, T₂)` consists
of an `R`-Lie algebra homomorphism `φ : A₁ →ₗ⁅R⁆ A₂` and an `R`-linear map `ϕ : V₁ →ₗ[R] V₂`
intertwining the operators (`T₂ ∘ ϕ = φ ∘ T₁`) and actions (`ϕ ⁅x, v⁆ = ⁅φ x, ϕ v⁆`). -/
@[ext]
structure Hom (T₁ : V₁ →ₗ[R] A₁) (T₂ : V₂ →ₗ[R] A₂) where
  /-- The underlying Lie algebra homomorphism. -/
  toLieHom : A₁ →ₗ⁅R⁆ A₂
  /-- The underlying linear map on the modules. -/
  toLinearMap : V₁ →ₗ[R] V₂
  /-- Compatibility with the relative Rota–Baxter operators. -/
  map_op' : ∀ v : V₁, T₂ (toLinearMap v) = toLieHom (T₁ v)
  /-- Equivariance with respect to the Lie module actions. -/
  map_lie_mod' : ∀ (x : A₁) (v : V₁), toLinearMap ⁅x, v⁆ = ⁅toLieHom x, toLinearMap v⁆

namespace Hom

theorem map_op {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (f : Hom T₁ T₂) (v : V₁) :
    T₂ (f.toLinearMap v) = f.toLieHom (T₁ v) := f.map_op' v

theorem map_lie_mod {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (f : Hom T₁ T₂) (x : A₁) (v : V₁) :
    f.toLinearMap ⁅x, v⁆ = ⁅f.toLieHom x, f.toLinearMap v⁆ := f.map_lie_mod' x v

/-- The identity homomorphism of a relative Rota–Baxter Lie algebra. -/
def id (T : V₁ →ₗ[R] A₁) : Hom T T where
  toLieHom := LieHom.id
  toLinearMap := LinearMap.id
  map_op' _ := rfl
  map_lie_mod' _ _ := rfl

@[simp] theorem id_toLieHom (T : V₁ →ₗ[R] A₁) : (Hom.id T).toLieHom = LieHom.id := by rfl

@[simp] theorem id_toLinearMap (T : V₁ →ₗ[R] A₁) : (Hom.id T).toLinearMap = LinearMap.id := by rfl

/-- Composition of homomorphisms of relative Rota–Baxter Lie algebras. -/
def comp {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) : Hom T₁ T₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_op' v := by simp [g.map_op, f.map_op]
  map_lie_mod' x v := by simp [g.map_lie_mod, f.map_lie_mod]

@[simp]
theorem comp_toLieHom {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) : (g.comp f).toLieHom = g.toLieHom.comp f.toLieHom := by rfl

@[simp]
theorem comp_toLinearMap {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

@[simp]
theorem id_comp {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (f : Hom T₁ T₂) :
    (Hom.id T₂).comp f = f := by ext <;> rfl

@[simp]
theorem comp_id {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (f : Hom T₁ T₂) :
    f.comp (Hom.id T₁) = f := by ext <;> rfl

theorem comp_assoc {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    {A₄ V₄ : Type*} [LieRing A₄] [LieAlgebra R A₄] [AddCommGroup V₄] [Module R V₄]
    [LieRingModule A₄ V₄] {T₄ : V₄ →ₗ[R] A₄}
    (h : Hom T₃ T₄) (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext <;> rfl

/-- A homomorphism of relative Rota–Baxter Lie algebras induces a Lie algebra homomorphism
between the induced Lie algebras on `V₁` and `V₂`. -/
def mapInducedLie [LieModule R A₁ V₁] [LieModule R A₂ V₂]
    {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂}
    [LieModule.IsRelRotaBaxterOp T₁] [LieModule.IsRelRotaBaxterOp T₂]
    (f : Hom T₁ T₂) : InducedLie T₁ →ₗ⁅R⁆ InducedLie T₂ where
  toFun u := ⟨f.toLinearMap u.val⟩
  map_add' _ _ := InducedLie.ext (map_add f.toLinearMap _ _)
  map_smul' _ _ := InducedLie.ext (map_smul f.toLinearMap _ _)
  map_lie' {u v} := InducedLie.ext <| by
    simp only [InducedLie.val_lie, map_sub, f.map_lie_mod, f.map_op]

@[simp]
theorem mapInducedLie_apply [LieModule R A₁ V₁] [LieModule R A₂ V₂]
    {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂}
    [LieModule.IsRelRotaBaxterOp T₁] [LieModule.IsRelRotaBaxterOp T₂]
    (f : Hom T₁ T₂) (u : InducedLie T₁) :
    (f.mapInducedLie u).val = f.toLinearMap u.val := by rfl

end Hom

/-- An isomorphism (equivalence) of relative Rota–Baxter Lie algebras `(A₁, V₁, T₁) ≃ (A₂, V₂, T₂)`.
For `T₁ = T₂ = T`, `Equiv T T` is the automorphism group `Aut(A, V, T)`. -/
@[ext]
structure Equiv (T₁ : V₁ →ₗ[R] A₁) (T₂ : V₂ →ₗ[R] A₂) where
  /-- The underlying Lie algebra isomorphism. -/
  toLieEquiv : A₁ ≃ₗ⁅R⁆ A₂
  /-- The underlying linear isomorphism on modules. -/
  toLinearEquiv : V₁ ≃ₗ[R] V₂
  /-- Compatibility with the relative Rota–Baxter operators. -/
  map_op' : ∀ v : V₁, T₂ (toLinearEquiv v) = toLieEquiv (T₁ v)
  /-- Equivariance with respect to the Lie module actions. -/
  map_lie_mod' : ∀ (x : A₁) (v : V₁),
    toLinearEquiv ⁅x, v⁆ = ⁅toLieEquiv x, toLinearEquiv v⁆

namespace Equiv

theorem map_op {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) (v : V₁) :
    T₂ (e.toLinearEquiv v) = e.toLieEquiv (T₁ v) := e.map_op' v

theorem map_lie_mod {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) (x : A₁) (v : V₁) :
    e.toLinearEquiv ⁅x, v⁆ = ⁅e.toLieEquiv x, e.toLinearEquiv v⁆ := e.map_lie_mod' x v

/-- Forgetfulness from an equivalence to a homomorphism of relative Rota–Baxter Lie algebras. -/
def toHom {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) : Hom T₁ T₂ where
  toLieHom := e.toLieEquiv.toLieHom
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_op' := e.map_op'
  map_lie_mod' := e.map_lie_mod'

@[simp]
theorem toHom_toLieHom {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) :
    e.toHom.toLieHom = e.toLieEquiv.toLieHom := by rfl

@[simp]
theorem toHom_toLinearMap {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) :
    e.toHom.toLinearMap = e.toLinearEquiv.toLinearMap := by rfl

theorem toHom_injective {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} :
    Function.Injective (toHom (T₁ := T₁) (T₂ := T₂)) := by
  intro e₁ e₂ h
  ext x
  · exact DFunLike.congr_fun (congrArg Hom.toLieHom h) x
  · exact DFunLike.congr_fun (congrArg Hom.toLinearMap h) x

/-- Identity equivalence of a relative Rota–Baxter Lie algebra. -/
def refl (T : V₁ →ₗ[R] A₁) : Equiv T T where
  toLieEquiv := LieEquiv.refl
  toLinearEquiv := LinearEquiv.refl R V₁
  map_op' _ := rfl
  map_lie_mod' _ _ := rfl

@[simp] theorem refl_toLieEquiv (T : V₁ →ₗ[R] A₁) :
    (refl T).toLieEquiv = LieEquiv.refl := by rfl

@[simp] theorem refl_toLinearEquiv (T : V₁ →ₗ[R] A₁) :
    (refl T).toLinearEquiv = LinearEquiv.refl R V₁ := by rfl

/-- Inverse of an equivalence of relative Rota–Baxter Lie algebras. -/
def symm {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) : Equiv T₂ T₁ where
  toLieEquiv := e.toLieEquiv.symm
  toLinearEquiv := e.toLinearEquiv.symm
  map_op' w := by
    apply e.toLieEquiv.injective
    change e.toLieEquiv _ = e.toLieEquiv (e.toLieEquiv.symm (T₂ w))
    rw [e.toLieEquiv.apply_symm_apply, ← e.map_op, LinearEquiv.apply_symm_apply]
  map_lie_mod' y w := by
    apply e.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply, e.map_lie_mod]
    change _ = ⁅e.toLieEquiv (e.toLieEquiv.symm y), _⁆
    rw [e.toLieEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem symm_toLieEquiv {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) :
    e.symm.toLieEquiv = e.toLieEquiv.symm := by rfl

@[simp] theorem symm_toLinearEquiv {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

@[simp] theorem symm_symm {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} (e : Equiv T₁ T₂) :
    e.symm.symm = e := by ext <;> rfl

/-- Composition `e₁.trans e₂` applies `e₁` first, then `e₂`. -/
def trans {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) : Equiv T₁ T₃ where
  toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_op' v := by simp [e₂.map_op, e₁.map_op]
  map_lie_mod' x v := by simp [e₂.map_lie_mod, e₁.map_lie_mod]

@[simp] theorem trans_toLieEquiv {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) :
    (e₁.trans e₂).toLieEquiv = e₁.toLieEquiv.trans e₂.toLieEquiv := by rfl

@[simp] theorem trans_toLinearEquiv {T₁ : V₁ →ₗ[R] A₁} {T₂ : V₂ →ₗ[R] A₂} {T₃ : V₃ →ₗ[R] A₃}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

/-- Automorphisms of `(A₁, V₁, T₁)` form a group under function composition
`(f * g) = g.trans f`, i.e., `(f * g)(x) = f (g x)`. -/
instance instGroup (T : V₁ →ₗ[R] A₁) : Group (Equiv T T) where
  one := refl T
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc f g h := by ext <;> rfl
  one_mul f := by ext <;> rfl
  mul_one f := by ext <;> rfl
  inv_mul_cancel f := by
    ext x
    · exact f.toLieEquiv.symm_apply_apply x
    · exact f.toLinearEquiv.symm_apply_apply x

@[simp]
theorem one_toLieEquiv (T : V₁ →ₗ[R] A₁) : (1 : Equiv T T).toLieEquiv = LieEquiv.refl := by rfl

@[simp]
theorem one_toLinearEquiv (T : V₁ →ₗ[R] A₁) :
    (1 : Equiv T T).toLinearEquiv = LinearEquiv.refl R V₁ := by rfl

@[simp]
theorem mul_toLieEquiv {T : V₁ →ₗ[R] A₁} (f g : Equiv T T) (x : A₁) :
    (f * g).toLieEquiv x = f.toLieEquiv (g.toLieEquiv x) := by rfl

@[simp]
theorem mul_toLinearEquiv {T : V₁ →ₗ[R] A₁} (f g : Equiv T T) (v : V₁) :
    (f * g).toLinearEquiv v = f.toLinearEquiv (g.toLinearEquiv v) := by rfl

@[simp]
theorem inv_toLieEquiv {T : V₁ →ₗ[R] A₁} (f : Equiv T T) :
    f⁻¹.toLieEquiv = f.toLieEquiv.symm := by rfl

@[simp]
theorem inv_toLinearEquiv {T : V₁ →ₗ[R] A₁} (f : Equiv T T) :
    f⁻¹.toLinearEquiv = f.toLinearEquiv.symm := by rfl

end Equiv

end HomEquiv

section Representation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} {A V B M : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- A representation of `(A, V, T)` on a `2`-term complex `S : M →ₗ[R] B` consists of Lie
representations `rhoB : A →ₗ⁅R⁆ Module.End R B`, `rhoM : A →ₗ⁅R⁆ Module.End R M`, and a
linear map `mu : V →ₗ[R] B →ₗ[R] M` satisfying
`(Re1)` `mu ⁅x, v⁆ b = rhoM x (mu v b) - mu v (rhoB x b)` and
`(Re2)` `rhoB (T v) (S m) = S (rhoM (T v) m) + S (mu v (S m))`. -/
@[ext]
structure Rep (T : V →ₗ[R] A) (S : M →ₗ[R] B) where
  /-- Representation of `A` on `B`. -/
  rhoB : A →ₗ⁅R⁆ Module.End R B
  /-- Representation of `A` on `M`. -/
  rhoM : A →ₗ⁅R⁆ Module.End R M
  /-- Crossed coupling map `V → B → M`. -/
  mu : V →ₗ[R] B →ₗ[R] M
  /-- Equivariance `(Re1)` of `mu`. -/
  mu_lie' : ∀ (x : A) (v : V) (b : B), mu ⁅x, v⁆ b = rhoM x (mu v b) - mu v (rhoB x b)
  /-- Operator compatibility `(Re2)` with `S` and `T`. -/
  rhoB_op' : ∀ (v : V) (m : M), rhoB (T v) (S m) = S (rhoM (T v) m) + S (mu v (S m))

namespace Rep

theorem mu_lie {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) (x : A) (v : V) (b : B) :
    rep.mu ⁅x, v⁆ b = rep.rhoM x (rep.mu v b) - rep.mu v (rep.rhoB x b) := rep.mu_lie' x v b

theorem rhoB_op {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) (v : V) (m : M) :
    rep.rhoB (T v) (S m) = S (rep.rhoM (T v) m) + S (rep.mu v (S m)) := rep.rhoB_op' v m

/-- The trivial representation of `(A, V, T)` on `S : M →ₗ[R] B`. -/
def zero (T : V →ₗ[R] A) (S : M →ₗ[R] B) : Rep T S where
  rhoB := 0
  rhoM := 0
  mu := 0
  mu_lie' _ _ _ := by simp
  rhoB_op' _ _ := by simp

@[simp] theorem zero_rhoB (T : V →ₗ[R] A) (S : M →ₗ[R] B) : (zero T S).rhoB = 0 := by rfl

@[simp] theorem zero_rhoM (T : V →ₗ[R] A) (S : M →ₗ[R] B) : (zero T S).rhoM = 0 := by rfl

@[simp] theorem zero_mu (T : V →ₗ[R] A) (S : M →ₗ[R] B) : (zero T S).mu = 0 := by rfl

/-- The adjoint representation of a relative Rota–Baxter Lie algebra `(A, V, T)` on itself
`T : V →ₗ[R] A`, where `rhoB = ad`, `rhoM` is the given action on `V`, and
`mu v a = -⁅a, v⁆`. -/
def adjoint [LieModule R A V] (T : V →ₗ[R] A) [hT : LieModule.IsRelRotaBaxterOp T] : Rep T T where
  rhoB := LieAlgebra.ad R A
  rhoM := LieModule.toEnd R A V
  mu :=
    { toFun := fun v ↦
        { toFun := fun a ↦ -⁅a, v⁆
          map_add' := fun a b ↦ by simp only [add_lie, neg_add_rev]; abel
          map_smul' := fun c a ↦ by simp }
      map_add' := fun u v ↦ LinearMap.ext fun a ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lie_add, neg_add_rev]
        abel
      map_smul' := fun c v ↦ LinearMap.ext fun a ↦ by simp }
  mu_lie' x v a := by
    change -⁅a, ⁅x, v⁆⁆ = ⁅x, -⁅a, v⁆⁆ - (-⁅⁅x, a⁆, v⁆)
    rw [leibniz_lie a x v, ← lie_skew x a, neg_lie, lie_neg]
    abel
  rhoB_op' v m := by
    change ⁅T v, T m⁆ = T ⁅T v, m⁆ + T (-⁅T m, v⁆)
    rw [hT.map_lie_relRotaBaxter, map_sub, map_neg, sub_eq_add_neg]

@[simp] theorem adjoint_rhoB [LieModule R A V] (T : V →ₗ[R] A) [LieModule.IsRelRotaBaxterOp T] :
    (adjoint T).rhoB = LieAlgebra.ad R A := by rfl

@[simp] theorem adjoint_rhoM [LieModule R A V] (T : V →ₗ[R] A) [LieModule.IsRelRotaBaxterOp T] :
    (adjoint T).rhoM = LieModule.toEnd R A V := by rfl

@[simp] theorem adjoint_mu_apply [LieModule R A V] (T : V →ₗ[R] A)
    [LieModule.IsRelRotaBaxterOp T] (v : V) (a : A) :
    (adjoint T).mu v a = -⁅a, v⁆ := by rfl

/-- Explicit `LieRingModule A B` structure attached to `rep.rhoB`. -/
@[instance_reducible]
def lieRingModuleB {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) : LieRingModule A B where
  bracket x b := rep.rhoB x b
  add_lie x y b := by simp
  lie_add x a b := map_add (rep.rhoB x) a b
  leibniz_lie x y b := by
    simp only [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    abel

/-- Explicit `LieModule R A B` structure attached to `rep.rhoB`. -/
lemma lieModuleB {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) :
    let _ := rep.lieRingModuleB
    LieModule R A B := by
  let _ := rep.lieRingModuleB
  exact
    { smul_lie := fun c x b ↦ by
        change rep.rhoB (c • x) b = c • rep.rhoB x b
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := fun c x b ↦ by
        change rep.rhoB x (c • b) = c • rep.rhoB x b
        exact map_smul (rep.rhoB x) c b }

/-- Explicit `LieRingModule A M` structure attached to `rep.rhoM`. -/
@[instance_reducible]
def lieRingModuleM {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) : LieRingModule A M where
  bracket x m := rep.rhoM x m
  add_lie x y m := by simp
  lie_add x m n := map_add (rep.rhoM x) m n
  leibniz_lie x y m := by
    simp only [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    abel

/-- Explicit `LieModule R A M` structure attached to `rep.rhoM`. -/
lemma lieModuleM {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) :
    let _ := rep.lieRingModuleM
    LieModule R A M := by
  let _ := rep.lieRingModuleM
  exact
    { smul_lie := fun c x m ↦ by
        change rep.rhoM (c • x) m = c • rep.rhoM x m
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := fun c x m ↦ by
        change rep.rhoM x (c • m) = c • rep.rhoM x m
        exact map_smul (rep.rhoM x) c m }

end Rep

/-- Underlying Lie algebra `A ⋉ B` of the semidirect product relative Rota–Baxter Lie algebra
associated to a representation `rep : Rep T S`. -/
@[ext]
structure SemidirectAlg {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) where
  /-- The `A`-coordinate. -/
  fst : A
  /-- The `B`-coordinate. -/
  snd : B

namespace SemidirectAlg

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B} {rep : Rep T S}

/-- Equivalence between `SemidirectAlg rep` and `A × B`. -/
@[expose] def toEquiv (rep : Rep T S) : SemidirectAlg rep ≃ A × B where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (SemidirectAlg rep) := (toEquiv rep).addCommGroup

instance instModule : Module R (SemidirectAlg rep) :=
  { toEquiv rep with map_add' := fun _ _ ↦ rfl : SemidirectAlg rep ≃+ A × B }.module R

/-- Linear equivalence between `SemidirectAlg rep` and `A × B`. -/
def toProdEquiv : SemidirectAlg rep ≃ₗ[R] A × B where
  __ := toEquiv rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem zero_fst : (0 : SemidirectAlg rep).fst = 0 := by rfl

@[simp, grind =] theorem zero_snd : (0 : SemidirectAlg rep).snd = 0 := by rfl

@[simp, grind =] theorem add_fst (u v : SemidirectAlg rep) : (u + v).fst = u.fst + v.fst := by rfl

@[simp, grind =] theorem add_snd (u v : SemidirectAlg rep) : (u + v).snd = u.snd + v.snd := by rfl

@[simp, grind =] theorem neg_fst (u : SemidirectAlg rep) : (-u).fst = -u.fst := by rfl

@[simp, grind =] theorem neg_snd (u : SemidirectAlg rep) : (-u).snd = -u.snd := by rfl

@[simp, grind =] theorem sub_fst (u v : SemidirectAlg rep) : (u - v).fst = u.fst - v.fst := by rfl

@[simp, grind =] theorem sub_snd (u v : SemidirectAlg rep) : (u - v).snd = u.snd - v.snd := by rfl

@[simp, grind =] theorem smul_fst (c : R) (u : SemidirectAlg rep) :
    (c • u).fst = c • u.fst := by rfl

@[simp, grind =] theorem smul_snd (c : R) (u : SemidirectAlg rep) :
    (c • u).snd = c • u.snd := by rfl

instance instBracket : Bracket (SemidirectAlg rep) (SemidirectAlg rep) where
  bracket u v := ⟨⁅u.fst, v.fst⁆, rep.rhoB u.fst v.snd - rep.rhoB v.fst u.snd⟩

@[simp, grind =]
theorem lie_fst (u v : SemidirectAlg rep) : ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (u v : SemidirectAlg rep) :
    ⁅u, v⁆.snd = rep.rhoB u.fst v.snd - rep.rhoB v.fst u.snd := by rfl

instance instLieRing : LieRing (SemidirectAlg rep) where
  add_lie u v w := SemidirectAlg.ext (add_lie _ _ _) <| by
    simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel
  lie_add u v w := SemidirectAlg.ext (lie_add _ _ _) <| by
    simp only [lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel
  lie_self u := SemidirectAlg.ext (lie_self _) (sub_self _)
  leibniz_lie u v w := SemidirectAlg.ext (leibniz_lie _ _ _) <| by
    have hcomm (a b : A) (c : B) :
        rep.rhoB ⁅a, b⁆ c = rep.rhoB a (rep.rhoB b c) - rep.rhoB b (rep.rhoB a c) := by
      simp [LieHom.map_lie, Ring.lie_def, mul_apply_eq_comp]
    simp only [add_snd, lie_snd, lie_fst, map_sub, hcomm]
    abel

instance instLieAlgebra : LieAlgebra R (SemidirectAlg rep) where
  lie_smul c u v := SemidirectAlg.ext (lie_smul _ _ _) <| by
    simp only [lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_sub]

end SemidirectAlg

/-- Underlying module `V × M` of the semidirect product relative Rota–Baxter Lie algebra
associated to a representation `rep : Rep T S`. -/
@[ext]
structure SemidirectMod {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) where
  /-- The `V`-coordinate. -/
  fst : V
  /-- The `M`-coordinate. -/
  snd : M

namespace SemidirectMod

variable {T : V →ₗ[R] A} {S : M →ₗ[R] B} {rep : Rep T S}

/-- Equivalence between `SemidirectMod rep` and `V × M`. -/
@[expose] def toEquiv (rep : Rep T S) : SemidirectMod rep ≃ V × M where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (SemidirectMod rep) := (toEquiv rep).addCommGroup

instance instModule : Module R (SemidirectMod rep) :=
  { toEquiv rep with map_add' := fun _ _ ↦ rfl : SemidirectMod rep ≃+ V × M }.module R

/-- Linear equivalence between `SemidirectMod rep` and `V × M`. -/
def toProdEquiv : SemidirectMod rep ≃ₗ[R] V × M where
  __ := toEquiv rep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem zero_fst : (0 : SemidirectMod rep).fst = 0 := by rfl

@[simp, grind =] theorem zero_snd : (0 : SemidirectMod rep).snd = 0 := by rfl

@[simp, grind =] theorem add_fst (u v : SemidirectMod rep) : (u + v).fst = u.fst + v.fst := by rfl

@[simp, grind =] theorem add_snd (u v : SemidirectMod rep) : (u + v).snd = u.snd + v.snd := by rfl

@[simp, grind =] theorem neg_fst (u : SemidirectMod rep) : (-u).fst = -u.fst := by rfl

@[simp, grind =] theorem neg_snd (u : SemidirectMod rep) : (-u).snd = -u.snd := by rfl

@[simp, grind =] theorem sub_fst (u v : SemidirectMod rep) : (u - v).fst = u.fst - v.fst := by rfl

@[simp, grind =] theorem sub_snd (u v : SemidirectMod rep) : (u - v).snd = u.snd - v.snd := by rfl

@[simp, grind =] theorem smul_fst (c : R) (u : SemidirectMod rep) :
    (c • u).fst = c • u.fst := by rfl

@[simp, grind =] theorem smul_snd (c : R) (u : SemidirectMod rep) :
    (c • u).snd = c • u.snd := by rfl

instance instBracket : Bracket (SemidirectAlg rep) (SemidirectMod rep) where
  bracket x v := ⟨⁅x.fst, v.fst⁆, rep.rhoM x.fst v.snd - rep.mu v.fst x.snd⟩

@[simp, grind =]
theorem lie_fst (x : SemidirectAlg rep) (v : SemidirectMod rep) :
    ⁅x, v⁆.fst = ⁅x.fst, v.fst⁆ := by rfl

@[simp, grind =]
theorem lie_snd (x : SemidirectAlg rep) (v : SemidirectMod rep) :
    ⁅x, v⁆.snd = rep.rhoM x.fst v.snd - rep.mu v.fst x.snd := by rfl

instance instLieRingModule : LieRingModule (SemidirectAlg rep) (SemidirectMod rep) where
  add_lie x y v := SemidirectMod.ext (add_lie _ _ _) <| by
    simp only [add_snd, lie_snd, SemidirectAlg.add_fst, SemidirectAlg.add_snd, map_add,
      LinearMap.add_apply]; abel
  lie_add x u v := SemidirectMod.ext (lie_add _ _ _) <| by
    simp only [add_snd, lie_snd, add_fst, add_snd, map_add, LinearMap.add_apply]; abel
  leibniz_lie x y v := SemidirectMod.ext (leibniz_lie _ _ _) <| by
    have hm : rep.rhoM ⁅x.fst, y.fst⁆ =
        rep.rhoM x.fst * rep.rhoM y.fst - rep.rhoM y.fst * rep.rhoM x.fst := by
      simp [LieHom.map_lie, Ring.lie_def]
    simp only [add_snd, lie_snd, lie_fst, SemidirectAlg.lie_fst, SemidirectAlg.lie_snd, map_sub,
      LinearMap.sub_apply, hm, mul_apply_eq_comp, rep.mu_lie x.fst v.fst y.snd,
      rep.mu_lie y.fst v.fst x.snd]
    abel

instance instLieModule [LieModule R A V] : LieModule R (SemidirectAlg rep) (SemidirectMod rep) where
  smul_lie c x v := SemidirectMod.ext (smul_lie _ _ _) <| by
    simp only [smul_snd, lie_snd, SemidirectAlg.smul_fst, SemidirectAlg.smul_snd, map_smul,
      LinearMap.smul_apply, smul_sub]
  lie_smul c x v := SemidirectMod.ext (lie_smul _ _ _) <| by
    simp only [smul_snd, lie_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_sub]

end SemidirectMod

/-- The operator `T_⋉ (v, m) = (T v, S m)` of the semidirect product relative Rota–Baxter Lie
algebra `𝒜 ⋉ ℬ`. -/
def semidirectOp {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S) :
    SemidirectMod rep →ₗ[R] SemidirectAlg rep where
  toFun u := ⟨T u.fst, S u.snd⟩
  map_add' _ _ := SemidirectAlg.ext (map_add T _ _) (map_add S _ _)
  map_smul' _ _ := SemidirectAlg.ext (map_smul T _ _) (map_smul S _ _)

@[simp, grind =]
theorem semidirectOp_fst {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S)
    (u : SemidirectMod rep) : (semidirectOp rep u).fst = T u.fst := by rfl

@[simp, grind =]
theorem semidirectOp_snd {T : V →ₗ[R] A} {S : M →ₗ[R] B} (rep : Rep T S)
    (u : SemidirectMod rep) : (semidirectOp rep u).snd = S u.snd := by rfl

/-- The semidirect product operator `semidirectOp rep` is a relative Rota–Baxter operator whenever
`T` is a relative Rota–Baxter operator. -/
instance instIsRelRotaBaxterOpSemidirectOp {T : V →ₗ[R] A} {S : M →ₗ[R] B}
    [hT : LieModule.IsRelRotaBaxterOp T] (rep : Rep T S) :
    LieModule.IsRelRotaBaxterOp (semidirectOp rep) where
  map_lie_relRotaBaxter u v := by
    ext
    · simp only [SemidirectAlg.lie_fst, SemidirectAlg.sub_fst, semidirectOp_fst,
        SemidirectMod.lie_fst, map_sub, hT.map_lie_relRotaBaxter]
    · simp only [SemidirectAlg.lie_snd, SemidirectAlg.sub_snd, semidirectOp_fst, semidirectOp_snd,
        SemidirectMod.lie_snd, map_sub, rep.rhoB_op u.fst v.snd, rep.rhoB_op v.fst u.snd]
      abel

end Representation

section Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} {A : Type*} {V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V]

/-- A derivation of a relative Rota–Baxter Lie algebra `(A, V, T)` is a pair `(dA, dV)` where
`dA : LieDerivation R A A` and `dV : V →ₗ[R] V` satisfy `(D1)` `T (dV v) = dA (T v)` and `(D2)`
`dV ⁅x, v⁆ = ⁅x, dV v⁆ + ⁅dA x, v⁆`. -/
@[ext]
structure Derivation (T : V →ₗ[R] A) where
  /-- The derivation component on the base Lie algebra `A`. -/
  toLieDerivation : LieDerivation R A A
  /-- The linear endomorphism component on the module `V`. -/
  toLinearMap : V →ₗ[R] V
  /-- Operator compatibility `(D1)` `T (dV v) = dA (T v)`. -/
  map_op' : ∀ v : V, T (toLinearMap v) = toLieDerivation (T v)
  /-- Module Leibniz compatibility `(D2)` `dV ⁅x, v⁆ = ⁅x, dV v⁆ + ⁅dA x, v⁆`. -/
  map_lie_mod' : ∀ (x : A) (v : V),
    toLinearMap ⁅x, v⁆ = ⁅x, toLinearMap v⁆ + ⁅toLieDerivation x, v⁆

namespace Derivation

variable {T : V →ₗ[R] A}

theorem map_op (d : Derivation T) (v : V) : T (d.toLinearMap v) = d.toLieDerivation (T v) :=
  d.map_op' v

theorem map_lie_mod (d : Derivation T) (x : A) (v : V) :
    d.toLinearMap ⁅x, v⁆ = ⁅x, d.toLinearMap v⁆ + ⁅d.toLieDerivation x, v⁆ :=
  d.map_lie_mod' x v

instance instZero : Zero (Derivation T) where
  zero :=
    { toLieDerivation := 0
      toLinearMap := 0
      map_op' := fun _ ↦ by simp
      map_lie_mod' := fun _ _ ↦ by simp }

instance instAdd : Add (Derivation T) where
  add d₁ d₂ :=
    { toLieDerivation := d₁.toLieDerivation + d₂.toLieDerivation
      toLinearMap := d₁.toLinearMap + d₂.toLinearMap
      map_op' := fun v ↦ by simp [d₁.map_op, d₂.map_op]
      map_lie_mod' := fun x v ↦ by
        simp only [LinearMap.add_apply, LieDerivation.add_apply, d₁.map_lie_mod, d₂.map_lie_mod,
          lie_add, add_lie]
        abel }

instance instNeg : Neg (Derivation T) where
  neg d :=
    { toLieDerivation := -d.toLieDerivation
      toLinearMap := -d.toLinearMap
      map_op' := fun v ↦ by simp [d.map_op]
      map_lie_mod' := fun x v ↦ by
        simp only [LinearMap.neg_apply, LieDerivation.neg_apply, d.map_lie_mod, lie_neg, neg_lie]
        abel }

instance instSub : Sub (Derivation T) where
  sub d₁ d₂ :=
    { toLieDerivation := d₁.toLieDerivation - d₂.toLieDerivation
      toLinearMap := d₁.toLinearMap - d₂.toLinearMap
      map_op' := fun v ↦ by simp [d₁.map_op, d₂.map_op]
      map_lie_mod' := fun x v ↦ by
        simp only [LinearMap.sub_apply, LieDerivation.sub_apply, d₁.map_lie_mod, d₂.map_lie_mod,
          lie_sub, sub_lie]
        abel }

instance instSMul [LieModule R A V] : SMul R (Derivation T) where
  smul c d :=
    { toLieDerivation := c • d.toLieDerivation
      toLinearMap := c • d.toLinearMap
      map_op' := fun v ↦ by simp [d.map_op]
      map_lie_mod' := fun x v ↦ by
        simp only [LinearMap.smul_apply, LieDerivation.smul_apply, d.map_lie_mod, lie_smul,
          smul_lie, smul_add] }

@[simp, grind =] theorem zero_toLieDerivation :
    (0 : Derivation T).toLieDerivation = 0 := by rfl

@[simp, grind =] theorem zero_toLinearMap : (0 : Derivation T).toLinearMap = 0 := by rfl

@[simp, grind =] theorem add_toLieDerivation (d₁ d₂ : Derivation T) :
    (d₁ + d₂).toLieDerivation = d₁.toLieDerivation + d₂.toLieDerivation := by rfl

@[simp, grind =] theorem add_toLinearMap (d₁ d₂ : Derivation T) :
    (d₁ + d₂).toLinearMap = d₁.toLinearMap + d₂.toLinearMap := by rfl

@[simp, grind =] theorem neg_toLieDerivation (d : Derivation T) :
    (-d).toLieDerivation = -d.toLieDerivation := by rfl

@[simp, grind =] theorem neg_toLinearMap (d : Derivation T) :
    (-d).toLinearMap = -d.toLinearMap := by rfl

@[simp, grind =] theorem sub_toLieDerivation (d₁ d₂ : Derivation T) :
    (d₁ - d₂).toLieDerivation = d₁.toLieDerivation - d₂.toLieDerivation := by rfl

@[simp, grind =] theorem sub_toLinearMap (d₁ d₂ : Derivation T) :
    (d₁ - d₂).toLinearMap = d₁.toLinearMap - d₂.toLinearMap := by rfl

@[simp, grind =] theorem smul_toLieDerivation [LieModule R A V] (c : R) (d : Derivation T) :
    (c • d).toLieDerivation = c • d.toLieDerivation := by rfl

@[simp, grind =] theorem smul_toLinearMap [LieModule R A V] (c : R) (d : Derivation T) :
    (c • d).toLinearMap = c • d.toLinearMap := by rfl

instance instAddCommGroup : AddCommGroup (Derivation T) where
  add_assoc _ _ _ := Derivation.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Derivation.ext (zero_add _) (zero_add _)
  add_zero _ := Derivation.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := Derivation.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Derivation.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Derivation.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instModule [LieModule R A V] : Module R (Derivation T) where
  one_smul _ := Derivation.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Derivation.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Derivation.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Derivation.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Derivation.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Derivation.ext (zero_smul _ _) (zero_smul _ _)

instance instBracket : Bracket (Derivation T) (Derivation T) where
  bracket d₁ d₂ :=
    { toLieDerivation := ⁅d₁.toLieDerivation, d₂.toLieDerivation⁆
      toLinearMap := ⁅(d₁.toLinearMap : Module.End R V), d₂.toLinearMap⁆
      map_op' := fun v ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, d₁.map_op,
          d₂.map_op, LieDerivation.lie_apply]
      map_lie_mod' := fun x v ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, d₁.map_lie_mod,
          d₂.map_lie_mod, map_add, LieDerivation.lie_apply, lie_sub, sub_lie]
        abel }

@[simp, grind =] theorem lie_toLieDerivation (d₁ d₂ : Derivation T) :
    ⁅d₁, d₂⁆.toLieDerivation = ⁅d₁.toLieDerivation, d₂.toLieDerivation⁆ := by rfl

@[simp, grind =] theorem lie_toLinearMap (d₁ d₂ : Derivation T) :
    ⁅d₁, d₂⁆.toLinearMap =
      ⁅(d₁.toLinearMap : Module.End R V), (d₂.toLinearMap : Module.End R V)⁆ := by rfl

instance instLieRing : LieRing (Derivation T) where
  add_lie _ _ _ := Derivation.ext (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := Derivation.ext (lie_add _ _ _) (lie_add _ _ _)
  lie_self _ := Derivation.ext (lie_self _) (lie_self _)
  leibniz_lie _ _ _ := Derivation.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _)

instance instLieAlgebra [LieModule R A V] : LieAlgebra R (Derivation T) where
  lie_smul _ _ _ := Derivation.ext (lie_smul _ _ _) (lie_smul _ _ _)

end Derivation

end Derivation

section Witness

open TauCeti

/-- On the `2 × 2` upper-triangular Lie algebra `TauCeti.upperTriangular R (Fin 2)` acting on
`Fin 2 → R`, the linear map sending `(v₀, v₁)` to `[[0, v₀], [0, v₁]]` defines a canonical
relative Rota–Baxter operator. -/
def upperTriangularOp (R : Type*) [CommRing R] :
    (Fin 2 → R) →ₗ[R] upperTriangular R (Fin 2) where
  toFun v :=
    ⟨Matrix.of fun i j ↦ if j = 1 then v i else 0,
      mem_upperTriangular_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
  map_add' u v := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem coe_upperTriangularOp (R : Type*) [CommRing R] (v : Fin 2 → R) (i j : Fin 2) :
    (upperTriangularOp R v : Matrix (Fin 2) (Fin 2) R) i j =
      if j = 1 then v i else 0 := by rfl

private lemma upperTriangularOp_lie_zero (R : Type*) [CommRing R] (u v : Fin 2 → R) :
    ⁅upperTriangularOp R u, v⁆ 0 = u 0 * v 1 := by
  change Matrix.mulVec (upperTriangularOp R u : Matrix (Fin 2) (Fin 2) R) v 0 = _
  simp [Matrix.mulVec, dotProduct]

private lemma upperTriangularOp_lie_one (R : Type*) [CommRing R] (u v : Fin 2 → R) :
    ⁅upperTriangularOp R u, v⁆ 1 = u 1 * v 1 := by
  change Matrix.mulVec (upperTriangularOp R u : Matrix (Fin 2) (Fin 2) R) v 1 = _
  simp [Matrix.mulVec, dotProduct]

/-- Over any commutative ring `R`, `upperTriangularOp R` satisfies the relative Rota–Baxter
identity. -/
instance upperTriangularOp_isRelRotaBaxter (R : Type*) [CommRing R] :
    LieModule.IsRelRotaBaxterOp (upperTriangularOp R) where
  map_lie_relRotaBaxter u v := Subtype.ext <| Matrix.ext fun i j ↦ by
    have h00 (w : Fin 2 → R) :
        (upperTriangularOp R w : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := rfl
    have h01 (w : Fin 2 → R) :
        (upperTriangularOp R w : Matrix (Fin 2) (Fin 2) R) 0 1 = w 0 := rfl
    have h10 (w : Fin 2 → R) :
        (upperTriangularOp R w : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := rfl
    have h11 (w : Fin 2 → R) :
        (upperTriangularOp R w : Matrix (Fin 2) (Fin 2) R) 1 1 = w 1 := rfl
    have hl0 : (⁅upperTriangularOp R u, v⁆ - ⁅upperTriangularOp R v, u⁆) 0 =
        u 0 * v 1 - v 0 * u 1 := by
      change ⁅upperTriangularOp R u, v⁆ 0 - ⁅upperTriangularOp R v, u⁆ 0 = _
      rw [upperTriangularOp_lie_zero, upperTriangularOp_lie_zero]
    have hl1 : (⁅upperTriangularOp R u, v⁆ - ⁅upperTriangularOp R v, u⁆) 1 =
        u 1 * v 1 - v 1 * u 1 := by
      change ⁅upperTriangularOp R u, v⁆ 1 - ⁅upperTriangularOp R v, u⁆ 1 = _
      rw [upperTriangularOp_lie_one, upperTriangularOp_lie_one]
    change ((upperTriangularOp R u : Matrix (Fin 2) (Fin 2) R) *
        (upperTriangularOp R v : Matrix (Fin 2) (Fin 2) R) -
      (upperTriangularOp R v : Matrix (Fin 2) (Fin 2) R) *
        (upperTriangularOp R u : Matrix (Fin 2) (Fin 2) R)) i j =
      (upperTriangularOp R (⁅upperTriangularOp R u, v⁆ -
        ⁅upperTriangularOp R v, u⁆) : Matrix (Fin 2) (Fin 2) R) i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [h00 u, h00 v, h01 u, h10 v, h01 v, h10 u, h00]; ring
      · rw [h00 u, h01 v, h01 u, h11 v, h00 v, h11 u, h01, hl0]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [h10 u, h00 v, h11 u, h10 v, h00 u, h11 v, h10]; ring
      · rw [h10 u, h01 v, h11 u, h11 v, h01 u, h10 v, h11, hl1]; ring

/-- Whenever `R` is nontrivial, `upperTriangularOp R` has non-vanishing brackets
`⁅T u, T v⁆ ≠ 0`, witnessing a genuinely non-abelian relative Rota–Baxter Lie algebra. -/
theorem upperTriangularOp_bracket_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ⁅upperTriangularOp R ![1, 0], upperTriangularOp R ![0, 1]⁆ ≠ 0 := by
  intro h
  have h01 := congrArg (fun x : upperTriangular R (Fin 2) ↦ (x : Matrix (Fin 2) (Fin 2) R) 0 1) h
  change (((upperTriangularOp R ![1, 0] : Matrix (Fin 2) (Fin 2) R) *
      (upperTriangularOp R ![0, 1] : Matrix (Fin 2) (Fin 2) R) -
    (upperTriangularOp R ![0, 1] : Matrix (Fin 2) (Fin 2) R) *
      (upperTriangularOp R ![1, 0] : Matrix (Fin 2) (Fin 2) R)) 0 1) = 0 at h01
  simp [Matrix.mul_apply] at h01

end Witness

end LieAlgebra.RelRotaBaxter
