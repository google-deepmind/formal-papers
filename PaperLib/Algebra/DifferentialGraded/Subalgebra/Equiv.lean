module

public import PaperLib.Algebra.DifferentialGraded.SemifreeDifferential

/-!
# Differential Graded Algebra Equivalences

This module develops bundled equivalences (isomorphisms) of internally `ℤ`-graded differential
graded `R`-algebras (`TauCeti.DGAlgEquiv`):

- **Bundled equivalences (`TauCeti.DGAlgEquiv`)**: `R`-algebra equivalences preserving homogeneous
  degrees and commuting with the differentials, equipped with `EquivLike`, `AlgEquivClass`, and
  `GradedEquivLike` (hence `GradedFunLike`) instances and degree reflection
  `TauCeti.DGAlgEquiv.map_mem_iff`.
- **Groupoid and bijective-morphism API**: identity (`TauCeti.DGAlgEquiv.refl`), inversion
  (`TauCeti.DGAlgEquiv.symm`), composition (`TauCeti.DGAlgEquiv.trans`), and promotion of any
  bijective DG algebra morphism (`TauCeti.DGAlgEquiv.ofBijective`).
- **Cohomology isomorphism and quasi-isomorphism bridge**: induced graded cohomology algebra
  equivalence (`TauCeti.DGAlgEquiv.cohomologyAlgEquiv`), preservation and reflection of homogeneous
  cohomology degrees (`TauCeti.DGAlgEquiv.map_cohomologyGrading_eq`,
  `TauCeti.DGAlgEquiv.cohomologyAlgEquiv_mem_cohomologyGrading_iff`), and the quasi-isomorphism
  implication (`TauCeti.DGAlgEquiv.isQuasiIso`).

## Main declarations

- `TauCeti.DGAlgEquiv`: bundled isomorphism of differential graded `R`-algebras.
- `TauCeti.DGAlgEquiv.toGradedAlgHom`, `TauCeti.DGAlgEquiv.toDGAlgHom`: forgetful maps to graded
  and differential graded algebra homomorphisms.
- `TauCeti.DGAlgEquiv.symm_map_mem`, `TauCeti.DGAlgEquiv.map_mem_iff`: homogeneous degree
  reflection for DG algebra equivalences.
- `TauCeti.DGAlgEquiv.refl`, `TauCeti.DGAlgEquiv.symm`, `TauCeti.DGAlgEquiv.trans`,
  `TauCeti.DGAlgEquiv.ofBijective`: groupoid structure and bijective-morphism promotion.
- `TauCeti.DGAlgEquiv.cohomologyAlgEquiv`, `TauCeti.DGAlgEquiv.map_cohomologyGrading_eq`,
  `TauCeti.DGAlgEquiv.isQuasiIso`: induced graded cohomology algebra isomorphism and
  quasi-isomorphism bridge.
-/

@[expose] public section

open scoped DirectSum
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

universe uR uA uB uC uD

/-! ### Differential graded algebra equivalences -/

section DGAlgEquiv

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
  [CommRing R] [Ring A] [Ring B] [Ring C] [Ring D]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}

/-- An **isomorphism** (or **equivalence**) **of differential graded `R`-algebras**: an `R`-algebra
equivalence `A ≃ₐ[R] B` that preserves each homogeneous piece (`a ∈ 𝒜 p → e a ∈ ℬ p`) and commutes
with the differentials (`dB (e a) = e (dA a)`). -/
structure DGAlgEquiv (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    extends A ≃ₐ[R] B where
  /-- An isomorphism of differential graded algebras preserves homogeneous degrees. -/
  map_mem' : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → toAlgEquiv a ∈ ℬ p
  /-- An isomorphism of differential graded algebras commutes with the differentials. -/
  map_d' (a : A) : dB (toAlgEquiv a) = toAlgEquiv (dA a)

namespace DGAlgEquiv

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {hC : IsDGAlgebra 𝒞 dC} {hD : IsDGAlgebra 𝒟 dD}

/-- Two differential graded algebra equivalences are equal when their underlying `R`-algebra
equivalences are equal. -/
theorem toAlgEquiv_injective :
    Function.Injective (toAlgEquiv : DGAlgEquiv hA hB → A ≃ₐ[R] B) := by
  rintro ⟨e, _, _⟩ ⟨f, _, _⟩ h
  cases h
  rfl

/-- Bijective function coercion for `DGAlgEquiv`. -/
instance instEquivLike : EquivLike (DGAlgEquiv hA hB) A B where
  coe e := e.toAlgEquiv
  inv e := e.toAlgEquiv.symm
  left_inv e := e.toAlgEquiv.left_inv
  right_inv e := e.toAlgEquiv.right_inv
  coe_injective' _ _ h _ := toAlgEquiv_injective <| AlgEquiv.ext (congrFun h)

/-- `R`-algebra equivalence class instance for `DGAlgEquiv`. -/
instance instAlgEquivClass : AlgEquivClass (DGAlgEquiv hA hB) R A B where
  map_add e := map_add e.toAlgEquiv
  map_mul e := map_mul e.toAlgEquiv
  map_smulₛₗ e := map_smul e.toAlgEquiv

/-- Reinterpret a differential graded algebra equivalence as a graded `R`-algebra homomorphism. -/
def toGradedAlgHom (e : DGAlgEquiv hA hB) : 𝒜 →ₐᵍ[R] ℬ where
  toAlgHom := e.toAlgEquiv.toAlgHom
  map_mem := e.map_mem'

/-- Definitional equality for `DGAlgEquiv.toGradedAlgHom`. -/
theorem toGradedAlgHom_def (e : DGAlgEquiv hA hB) :
    e.toGradedAlgHom = { toAlgHom := e.toAlgEquiv.toAlgHom, map_mem := e.map_mem' } := rfl

/-- Reinterpret a differential graded algebra equivalence as a morphism of differential graded
`R`-algebras. -/
def toDGAlgHom (e : DGAlgEquiv hA hB) : DGAlgHom hA hB where
  toGradedAlgHom := e.toGradedAlgHom
  map_d' := e.map_d'

/-- Definitional equality for `DGAlgEquiv.toDGAlgHom`. -/
theorem toDGAlgHom_def (e : DGAlgEquiv hA hB) :
    e.toDGAlgHom = { toGradedAlgHom := e.toGradedAlgHom, map_d' := e.map_d' } := rfl

/-- Coercing `e.toAlgEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toAlgEquiv (e : DGAlgEquiv hA hB) : ⇑e.toAlgEquiv = e := rfl

/-- Coercing `e.toGradedAlgHom` to a function agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toGradedAlgHom (e : DGAlgEquiv hA hB) : ⇑e.toGradedAlgHom = e := rfl

/-- Coercing `e.toDGAlgHom` to a function agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toDGAlgHom (e : DGAlgEquiv hA hB) : ⇑e.toDGAlgHom = e := rfl

/-- Evaluating `e.toDGAlgHom` at `a` yields `e a`. -/
@[simp]
theorem toDGAlgHom_apply (e : DGAlgEquiv hA hB) (a : A) : e.toDGAlgHom a = e a := rfl

/-- Two equivalences of differential graded `R`-algebras are equal if they agree pointwise. -/
@[ext]
theorem ext {e f : DGAlgEquiv hA hB} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext e f h

/-- A differential graded algebra equivalence commutes with the differentials. -/
@[simp, grind =]
theorem map_d (e : DGAlgEquiv hA hB) (a : A) : dB (e a) = e (dA a) :=
  e.map_d' a

/-- The inverse of a differential graded algebra equivalence sends homogeneous elements of `ℬ p`
into `𝒜 p`. -/
theorem symm_map_mem (e : DGAlgEquiv hA hB) {p : ℤ} {b : B} (hb : b ∈ ℬ p) :
    e.toAlgEquiv.symm b ∈ 𝒜 p := by
  have h : e (DirectSum.decompose 𝒜 (e.toAlgEquiv.symm b) p : A) = e (e.toAlgEquiv.symm b) := by
    rw [← coe_toDGAlgHom, DGAlgHom.map_decompose e.toDGAlgHom, coe_toDGAlgHom, ← coe_toAlgEquiv,
      e.toAlgEquiv.apply_symm_apply, DirectSum.decompose_of_mem_same ℬ hb]
  rw [← EquivLike.injective e h]
  exact (DirectSum.decompose 𝒜 (e.toAlgEquiv.symm b) p).property

/-- A differential graded algebra equivalence reflects and preserves homogeneous degrees:
`e a ∈ ℬ p ↔ a ∈ 𝒜 p`. -/
@[simp]
theorem map_mem_iff (e : DGAlgEquiv hA hB) {p : ℤ} {a : A} :
    e a ∈ ℬ p ↔ a ∈ 𝒜 p :=
  ⟨fun h ↦ by simpa [← coe_toAlgEquiv] using e.symm_map_mem h, fun h ↦ e.map_mem' h⟩

/-- Graded equivalence class instance for `DGAlgEquiv` (which also supplies `GradedFunLike`). -/
instance instGradedEquivLike : GradedEquivLike (DGAlgEquiv hA hB) 𝒜 ℬ where
  map_mem_iff e := e.map_mem_iff

/-- The identity equivalence of a differential graded `R`-algebra. -/
protected def refl (hA : IsDGAlgebra 𝒜 dA) : DGAlgEquiv hA hA where
  toAlgEquiv := AlgEquiv.refl
  map_mem' h := h
  map_d' _ := rfl

/-- Definitional equality for `DGAlgEquiv.refl`. -/
theorem refl_def (hA : IsDGAlgebra 𝒜 dA) :
    DGAlgEquiv.refl hA =
      { toAlgEquiv := AlgEquiv.refl, map_mem' := fun h ↦ h, map_d' := fun _ ↦ rfl } := rfl

/-- Applying the identity equivalence `DGAlgEquiv.refl hA` fixes every element `a`. -/
@[simp, grind =]
theorem refl_apply (hA : IsDGAlgebra 𝒜 dA) (a : A) : DGAlgEquiv.refl hA a = a := rfl

/-- The underlying function of `DGAlgEquiv.refl hA` is the identity function. -/
@[simp]
theorem coe_refl (hA : IsDGAlgebra 𝒜 dA) : ⇑(DGAlgEquiv.refl hA) = _root_.id := rfl

/-- Converting `DGAlgEquiv.refl hA` to a `DGAlgHom` yields `DGAlgHom.id hA`. -/
@[simp]
theorem refl_toDGAlgHom (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgEquiv.refl hA).toDGAlgHom = DGAlgHom.id hA := by
  ext a; simp

/-- The inverse equivalence of a differential graded `R`-algebra equivalence. -/
def symm (e : DGAlgEquiv hA hB) : DGAlgEquiv hB hA where
  toAlgEquiv := e.toAlgEquiv.symm
  map_mem' h := e.symm_map_mem h
  map_d' b := by
    apply EquivLike.injective e
    have hb : e (e.toAlgEquiv.symm b) = b := e.toAlgEquiv.apply_symm_apply b
    have hdb : e (e.toAlgEquiv.symm (dB b)) = dB b := e.toAlgEquiv.apply_symm_apply (dB b)
    rw [← e.map_d (e.toAlgEquiv.symm b), hb, hdb]

/-- Definitional equality for the underlying `AlgEquiv` of `DGAlgEquiv.symm`. -/
@[simp, grind =]
theorem symm_toAlgEquiv (e : DGAlgEquiv hA hB) : e.symm.toAlgEquiv = e.toAlgEquiv.symm := rfl

/-- Taking the inverse of `e.symm` recovers `e`. -/
@[simp, grind =]
theorem symm_symm (e : DGAlgEquiv hA hB) : e.symm.symm = e := rfl

/-- Applying `e` after `e.symm` yields the identity on `B`. -/
@[simp, grind =]
theorem apply_symm_apply (e : DGAlgEquiv hA hB) (b : B) : e (e.symm b) = b :=
  e.toAlgEquiv.apply_symm_apply b

/-- Applying `e.symm` after `e` yields the identity on `A`. -/
@[simp, grind =]
theorem symm_apply_apply (e : DGAlgEquiv hA hB) (a : A) : e.symm (e a) = a :=
  e.toAlgEquiv.symm_apply_apply a

/-- The inverse of the identity equivalence `DGAlgEquiv.refl hA` is itself. -/
@[simp]
theorem symm_refl (hA : IsDGAlgebra 𝒜 dA) : (DGAlgEquiv.refl hA).symm = DGAlgEquiv.refl hA := rfl

/-- Composing `e.toDGAlgHom` with `e.symm.toDGAlgHom` yields `DGAlgHom.id hB`. -/
@[simp]
theorem toDGAlgHom_comp_symm (e : DGAlgEquiv hA hB) :
    e.toDGAlgHom.comp e.symm.toDGAlgHom = DGAlgHom.id hB := by
  ext b; simp

/-- Composing `e.symm.toDGAlgHom` with `e.toDGAlgHom` yields `DGAlgHom.id hA`. -/
@[simp]
theorem symm_toDGAlgHom_comp (e : DGAlgEquiv hA hB) :
    e.symm.toDGAlgHom.comp e.toDGAlgHom = DGAlgHom.id hA := by
  ext a; simp

/-- Composition of differential graded `R`-algebra equivalences. -/
def trans (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) : DGAlgEquiv hA hC where
  toAlgEquiv := e.toAlgEquiv.trans f.toAlgEquiv
  map_mem' h := f.map_mem' (e.map_mem' h)
  map_d' a := by
    change dC (f (e a)) = f (e (dA a))
    rw [f.map_d, e.map_d]

/-- The underlying `AlgEquiv` of `e.trans f` is `e.toAlgEquiv.trans f.toAlgEquiv`. -/
@[simp, grind =]
theorem trans_toAlgEquiv (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) :
    (e.trans f).toAlgEquiv = e.toAlgEquiv.trans f.toAlgEquiv := rfl

/-- Applying `e.trans f` to `a` evaluates `f (e a)`. -/
@[simp, grind =]
theorem trans_apply (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) (a : A) :
    e.trans f a = f (e a) := rfl

/-- The underlying function of `e.trans f` is `f ∘ e`. -/
@[simp]
theorem coe_trans (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) : ⇑(e.trans f) = f ∘ e := rfl

/-- Converting `e.trans f` to a `DGAlgHom` yields `f.toDGAlgHom.comp e.toDGAlgHom`. -/
@[simp]
theorem trans_toDGAlgHom (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) :
    (e.trans f).toDGAlgHom = f.toDGAlgHom.comp e.toDGAlgHom := by
  ext a; simp

/-- Precomposing `e` with `DGAlgEquiv.refl hA` leaves `e` unchanged. -/
@[simp]
theorem refl_trans (e : DGAlgEquiv hA hB) : (DGAlgEquiv.refl hA).trans e = e := by
  ext a; rfl

/-- Postcomposing `e` with `DGAlgEquiv.refl hB` leaves `e` unchanged. -/
@[simp]
theorem trans_refl (e : DGAlgEquiv hA hB) : e.trans (DGAlgEquiv.refl hB) = e := by
  ext a; rfl

/-- Composing `e.symm` with `e` yields `DGAlgEquiv.refl hB`. -/
@[simp]
theorem symm_trans_self (e : DGAlgEquiv hA hB) : e.symm.trans e = DGAlgEquiv.refl hB := by
  ext b; exact e.apply_symm_apply b

/-- Composing `e` with `e.symm` yields `DGAlgEquiv.refl hA`. -/
@[simp]
theorem self_trans_symm (e : DGAlgEquiv hA hB) : e.trans e.symm = DGAlgEquiv.refl hA := by
  ext a; exact e.symm_apply_apply a

/-- Inversion reverses composition of differential graded algebra equivalences. -/
@[simp]
theorem symm_trans (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) :
    (e.trans f).symm = f.symm.trans e.symm := rfl

/-- Composition of differential graded algebra equivalences is associative. -/
@[simp]
theorem trans_assoc (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) (g : DGAlgEquiv hC hD) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

/-- Promote any bijective morphism `f : (A, dA) → (B, dB)` of differential graded `R`-algebras to
a differential graded `R`-algebra equivalence. -/
noncomputable def ofBijective (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    DGAlgEquiv hA hB where
  toAlgEquiv := AlgEquiv.ofBijective f.toGradedAlgHom.toAlgHom hf
  map_mem' h := by
    rw [AlgEquiv.ofBijective_apply]
    exact GradedFunLike.map_mem f h
  map_d' a := by
    rw [AlgEquiv.ofBijective_apply, AlgEquiv.ofBijective_apply]
    exact f.map_d a

/-- Definitional equality for the underlying `AlgEquiv` of `DGAlgEquiv.ofBijective`. -/
theorem ofBijective_toAlgEquiv (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    (ofBijective f hf).toAlgEquiv = AlgEquiv.ofBijective f.toGradedAlgHom.toAlgHom hf := rfl

/-- Evaluating `ofBijective f hf` at `a` yields `f a`. -/
@[simp, grind =]
theorem ofBijective_apply (f : DGAlgHom hA hB) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a :=
  AlgEquiv.ofBijective_apply f.toGradedAlgHom.toAlgHom hf a

/-- Converting `ofBijective f hf` back to a `DGAlgHom` recovers `f`. -/
@[simp]
theorem toDGAlgHom_ofBijective (f : DGAlgHom hA hB) (hf : Function.Bijective f) :
    (ofBijective f hf).toDGAlgHom = f := by
  ext a
  exact ofBijective_apply f hf a

/-- An equivalence `e : (A, dA) ≃ (B, dB)` of differential graded `R`-algebras induces an
`R`-algebra isomorphism `H(e) : H(A, dA) ≃ₐ[R] H(B, dB)` on cohomology. -/
noncomputable def cohomologyAlgEquiv (e : DGAlgEquiv hA hB) :
    hA.Cohomology ≃ₐ[R] hB.Cohomology :=
  AlgEquiv.ofAlgHom e.toDGAlgHom.cohomologyMap.toAlgHom e.symm.toDGAlgHom.cohomologyMap.toAlgHom
    (AlgHom.ext fun x ↦ by
      have hc := DFunLike.congr_fun
        (congrArg DGAlgHom.cohomologyMap (toDGAlgHom_comp_symm e)) x
      rwa [DGAlgHom.cohomologyMap_comp, DGAlgHom.cohomologyMap_id] at hc)
    (AlgHom.ext fun x ↦ by
      have hc := DFunLike.congr_fun
        (congrArg DGAlgHom.cohomologyMap (symm_toDGAlgHom_comp e)) x
      rwa [DGAlgHom.cohomologyMap_comp, DGAlgHom.cohomologyMap_id] at hc)

/-- Definitional equality for the forward `AlgHom` of `DGAlgEquiv.cohomologyAlgEquiv`. -/
theorem cohomologyAlgEquiv_toAlgHom (e : DGAlgEquiv hA hB) :
    e.cohomologyAlgEquiv.toAlgHom = e.toDGAlgHom.cohomologyMap.toAlgHom := rfl

/-- Evaluating `e.cohomologyAlgEquiv` at `x` yields `e.toDGAlgHom.cohomologyMap x`. -/
@[simp, grind =]
theorem cohomologyAlgEquiv_apply (e : DGAlgEquiv hA hB) (x : hA.Cohomology) :
    e.cohomologyAlgEquiv x = e.toDGAlgHom.cohomologyMap x := rfl

/-- The inverse of `e.cohomologyAlgEquiv` is `e.symm.cohomologyAlgEquiv`. -/
@[simp, grind =]
theorem cohomologyAlgEquiv_symm (e : DGAlgEquiv hA hB) :
    e.cohomologyAlgEquiv.symm = e.symm.cohomologyAlgEquiv := rfl

/-- The identity DG algebra equivalence induces the identity equivalence on cohomology. -/
@[simp]
theorem cohomologyAlgEquiv_refl (hA : IsDGAlgebra 𝒜 dA) :
    (DGAlgEquiv.refl hA).cohomologyAlgEquiv = AlgEquiv.refl := by
  ext x
  simp [cohomologyAlgEquiv_apply]

/-- Composing DG algebra equivalences corresponds to composing their induced cohomology algebra
equivalences. -/
@[simp]
theorem cohomologyAlgEquiv_trans (e : DGAlgEquiv hA hB) (f : DGAlgEquiv hB hC) :
    (e.trans f).cohomologyAlgEquiv = e.cohomologyAlgEquiv.trans f.cohomologyAlgEquiv := by
  ext x
  simp [cohomologyAlgEquiv_apply]

/-- The cohomology algebra isomorphism induced by a differential graded algebra equivalence maps
each degree-`p` cohomology submodule onto the degree-`p` cohomology submodule of the target. -/
theorem map_cohomologyGrading_eq (e : DGAlgEquiv hA hB) (p : ℤ) :
    (hA.cohomologyGrading p).map e.cohomologyAlgEquiv.toLinearMap =
      hB.cohomologyGrading p := by
  ext y
  rw [Submodule.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm.cohomologyAlgEquiv y, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact GradedFunLike.map_mem e.toDGAlgHom.cohomologyMap hx
  · exact GradedFunLike.map_mem e.symm.toDGAlgHom.cohomologyMap hy
  · exact e.cohomologyAlgEquiv.apply_symm_apply y

/-- The cohomology algebra isomorphism induced by a differential graded algebra equivalence
reflects and preserves homogeneous cohomology degrees. -/
theorem cohomologyAlgEquiv_mem_cohomologyGrading_iff (e : DGAlgEquiv hA hB) {p : ℤ}
    {x : hA.Cohomology} :
    e.cohomologyAlgEquiv x ∈ hB.cohomologyGrading p ↔ x ∈ hA.cohomologyGrading p :=
  ⟨fun hy ↦ by
    have hx := GradedFunLike.map_mem e.symm.toDGAlgHom.cohomologyMap hy
    simpa [← cohomologyAlgEquiv_apply, ← cohomologyAlgEquiv_symm] using hx,
   fun hx ↦ GradedFunLike.map_mem e.toDGAlgHom.cohomologyMap hx⟩

/-- Every equivalence of differential graded `R`-algebras is a quasi-isomorphism. -/
theorem isQuasiIso (e : DGAlgEquiv hA hB) : DGAlgHom.IsQuasiIso e.toDGAlgHom :=
  e.cohomologyAlgEquiv.bijective

end DGAlgEquiv

end DGAlgEquiv

end TauCeti
