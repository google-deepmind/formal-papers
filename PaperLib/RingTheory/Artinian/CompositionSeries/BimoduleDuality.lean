module

public import PaperLib.RingTheory.Artinian.CompositionSeries.OmegaLength
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama

/-!
# Bimodule Duality and Orthogonal $\Omega$-Length Duality

Let `R` and `S` be associative unital rings and let `U` be an `R`-`S` bimodule (`[Module R U]
[Module Sᵐᵒᵖ U] [SMulCommClass R Sᵐᵒᵖ U]`). Given a left `R`-module `M`, a right `S`-module `N`
(`[Module Sᵐᵒᵖ N]`), and a pairing `ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U`, we define the orthogonal
submodules `PaperLib.Submodule.rightOrthogonal ϖ C` (`C^⊥`) and
`PaperLib.Submodule.leftOrthogonal ϖ D` (`^⊥D`) together with pairing nondegeneracy
`PaperLib.LinearMap.IsNondegenerate ϖ`.

When `U` is a **simple-dual bimodule** (`PaperLib.Ring.IsSimpleDualBimodule R S U`), `M` has
finite length (`[IsNoetherian R M] [IsArtinian R M]`), and `PaperLib.LinearMap.IsNondegenerate ϖ`,
we prove Anderson--Fuller Theorem 30.1:

* `N` has finite length over `Sᵐᵒᵖ` and `Module.length Sᵐᵒᵖ N = Module.length R M`.
* Double orthogonals close (`^⊥(C^⊥) = C` and `(^⊥D)^⊥ = D`), yielding the order anti-isomorphism
  `PaperLib.Submodule.orthogonalOrderIso : Submodule R M ≃o (Submodule Sᵐᵒᵖ N)ᵒᵈ`.
* For every family `W : ι → Type*` of simple left `R`-modules and every `D : Submodule Sᵐᵒᵖ N`,
  `omegaLength Sᵐᵒᵖ D (fun i ↦ W i →ₗ[R] U) + omegaLength R ↥(leftOrthogonal ϖ D) W =`
  `omegaLength R M W`.

We instantiate `PaperLib.Ring.IsSimpleDualBimodule` on division rings and quasi-Frobenius rings,
establish orthogonals for the coordinatewise product pairing `PaperLib.LinearMap.piDotPairing ϖ`,
and prove concrete duality witnesses on `ZMod 4` and `(Fin 3 → ZMod 2)`.

## Main declarations

- `PaperLib.Submodule.rightOrthogonal`, `PaperLib.Submodule.leftOrthogonal`,
  `PaperLib.Submodule.orthogonalGaloisConnection`
- `PaperLib.LinearMap.IsNondegenerate`, `PaperLib.LinearMap.mulPairing`,
  `PaperLib.LinearMap.piDotPairing`
- `PaperLib.Ring.IsSimpleDualBimodule`, `PaperLib.DivisionRing.instIsSimpleDualBimodule`,
  `PaperLib.Ring.IsQuasiFrobenius.instIsSimpleDualBimodule`
- `PaperLib.Submodule.isNoetherian_and_isArtinian_of_nondegenerate`,
  `PaperLib.Submodule.length_eq_of_isNondegenerate`,
  `PaperLib.Submodule.leftOrthogonal_rightOrthogonal`,
  `PaperLib.Submodule.rightOrthogonal_leftOrthogonal`, `PaperLib.Submodule.orthogonalOrderIso`
- `PaperLib.Module.omegaLength_add_omegaLength_leftOrthogonal`,
  `PaperLib.Module.omegaLength_add_omegaLength_rightOrthogonal`
- `PaperLib.Submodule.leftOrthogonal_piDotPairing_pi_bot`,
  `PaperLib.Submodule.leftOrthogonal_piDotPairing_pi_univ_const`

## References

* Yang Xu, Haibin Kan, Guangyue Han, *A Galois Connection Approach to Wei-Type Duality
  Theorems*, arXiv:2011.13599 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w u₁ u₂

/-! ### Orthogonal submodules and pairing nondegeneracy -/

namespace PaperLib

namespace Submodule

section Orthogonals

variable {R : Type u} {S : Type v} {U : Type w} {M : Type u₁} {N : Type u₂}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Sᵐᵒᵖ N]

/-- The right orthogonal `C^⊥` of `C ≤ M` with respect to `ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U`. -/
@[expose]
def rightOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (C : Submodule R M) : Submodule Sᵐᵒᵖ N where
  carrier := {y : N | ∀ x ∈ C, ϖ x y = 0}
  zero_mem' x _ := map_zero (ϖ x)
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  smul_mem' s {y} h x hx := by rw [map_smul, h x hx, smul_zero]

/-- The left orthogonal `^⊥D` of `D ≤ N` with respect to `ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U`. -/
@[expose] def leftOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (D : Submodule Sᵐᵒᵖ N) : Submodule R M where
  carrier := {x : M | ∀ y ∈ D, ϖ x y = 0}
  zero_mem' y _ := by rw [map_zero, LinearMap.zero_apply]
  add_mem' {x₁ x₂} h₁ h₂ y hy := by
    rw [map_add, LinearMap.add_apply, h₁ y hy, h₂ y hy, add_zero]
  smul_mem' r {x} h y hy := by rw [map_smul, LinearMap.smul_apply, h y hy, smul_zero]

theorem rightOrthogonal_def (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (C : Submodule R M) :
    (rightOrthogonal ϖ C : Set N) = {y : N | ∀ x ∈ C, ϖ x y = 0} := rfl

theorem leftOrthogonal_def (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (D : Submodule Sᵐᵒᵖ N) :
    (leftOrthogonal ϖ D : Set M) = {x : M | ∀ y ∈ D, ϖ x y = 0} := rfl

@[simp, grind =]
theorem mem_rightOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (C : Submodule R M) (y : N) :
    y ∈ rightOrthogonal ϖ C ↔ ∀ x ∈ C, ϖ x y = 0 := Iff.rfl

@[simp, grind =]
theorem mem_leftOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (D : Submodule Sᵐᵒᵖ N) (x : M) :
    x ∈ leftOrthogonal ϖ D ↔ ∀ y ∈ D, ϖ x y = 0 := Iff.rfl

@[simp]
theorem rightOrthogonal_bot (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    rightOrthogonal ϖ (⊥ : Submodule R M) = ⊤ := by ext; simp

@[simp]
theorem leftOrthogonal_bot (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    leftOrthogonal ϖ (⊥ : Submodule Sᵐᵒᵖ N) = ⊤ := by ext; simp

theorem rightOrthogonal_anti (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) : Antitone (rightOrthogonal ϖ) :=
  fun _ _ hC _ hy x hx ↦ hy x (hC hx)

theorem leftOrthogonal_anti (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) : Antitone (leftOrthogonal ϖ) :=
  fun _ _ hD _ hx y hy ↦ hx y (hD hy)

theorem le_rightOrthogonal_iff_le_leftOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U)
    (C : Submodule R M) (D : Submodule Sᵐᵒᵖ N) :
    D ≤ rightOrthogonal ϖ C ↔ C ≤ leftOrthogonal ϖ D :=
  ⟨fun h _ hx _ hy ↦ h hy _ hx, fun h _ hy _ hx ↦ h hx _ hy⟩

/-- Antitone Galois connection between `Submodule R M` and `(Submodule Sᵐᵒᵖ N)ᵒᵈ`. -/
theorem orthogonalGaloisConnection (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    GaloisConnection (fun C : Submodule R M ↦ OrderDual.toDual (rightOrthogonal ϖ C))
      (fun D : (Submodule Sᵐᵒᵖ N)ᵒᵈ ↦ leftOrthogonal ϖ (OrderDual.ofDual D)) :=
  fun C D ↦ le_rightOrthogonal_iff_le_leftOrthogonal ϖ C (OrderDual.ofDual D)

theorem le_leftOrthogonal_rightOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (C : Submodule R M) :
    C ≤ leftOrthogonal ϖ (rightOrthogonal ϖ C) :=
  (orthogonalGaloisConnection ϖ).le_u_l C

theorem le_rightOrthogonal_leftOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (D : Submodule Sᵐᵒᵖ N) :
    D ≤ rightOrthogonal ϖ (leftOrthogonal ϖ D) :=
  (orthogonalGaloisConnection ϖ).l_u_le (OrderDual.toDual D)

@[simp]
theorem rightOrthogonal_leftOrthogonal_rightOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U)
    (C : Submodule R M) :
    rightOrthogonal ϖ (leftOrthogonal ϖ (rightOrthogonal ϖ C)) = rightOrthogonal ϖ C :=
  le_antisymm (rightOrthogonal_anti ϖ (le_leftOrthogonal_rightOrthogonal ϖ C))
    (le_rightOrthogonal_leftOrthogonal ϖ (rightOrthogonal ϖ C))

@[simp]
theorem leftOrthogonal_rightOrthogonal_leftOrthogonal (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U)
    (D : Submodule Sᵐᵒᵖ N) :
    leftOrthogonal ϖ (rightOrthogonal ϖ (leftOrthogonal ϖ D)) = leftOrthogonal ϖ D :=
  le_antisymm (leftOrthogonal_anti ϖ (le_rightOrthogonal_leftOrthogonal ϖ D))
    (le_leftOrthogonal_rightOrthogonal ϖ (leftOrthogonal ϖ D))

theorem rightOrthogonal_sup (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (C₁ C₂ : Submodule R M) :
    rightOrthogonal ϖ (C₁ ⊔ C₂) = rightOrthogonal ϖ C₁ ⊓ rightOrthogonal ϖ C₂ :=
  OrderDual.toDual.injective (orthogonalGaloisConnection ϖ).l_sup

theorem leftOrthogonal_sup (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (D₁ D₂ : Submodule Sᵐᵒᵖ N) :
    leftOrthogonal ϖ (D₁ ⊔ D₂) = leftOrthogonal ϖ D₁ ⊓ leftOrthogonal ϖ D₂ :=
  (orthogonalGaloisConnection ϖ).u_inf

theorem rightOrthogonal_iSup (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) {ι : Sort*} (C : ι → Submodule R M) :
    rightOrthogonal ϖ (⨆ i, C i) = ⨅ i, rightOrthogonal ϖ (C i) :=
  OrderDual.toDual.injective (orthogonalGaloisConnection ϖ).l_iSup

theorem leftOrthogonal_iSup (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) {ι : Sort*}
    (D : ι → Submodule Sᵐᵒᵖ N) :
    leftOrthogonal ϖ (⨆ i, D i) = ⨅ i, leftOrthogonal ϖ (D i) :=
  (orthogonalGaloisConnection ϖ).u_iInf

end Orthogonals

end Submodule

namespace LinearMap

section Nondegenerate

variable {R : Type u} {S : Type v} {U : Type w} {M : Type u₁} {N : Type u₂}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Sᵐᵒᵖ N]

/-- A bilinear bimodule pairing `ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U` is **nondegenerate** when
`⊤^⊥ = ⊥` and `^⊥⊤ = ⊥`. -/
@[expose] def IsNondegenerate (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) : Prop :=
  Submodule.rightOrthogonal ϖ ⊤ = ⊥ ∧ Submodule.leftOrthogonal ϖ ⊤ = ⊥

theorem isNondegenerate_iff (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    LinearMap.IsNondegenerate ϖ ↔
      Submodule.rightOrthogonal ϖ ⊤ = ⊥ ∧ Submodule.leftOrthogonal ϖ ⊤ = ⊥ := Iff.rfl

theorem IsNondegenerate.rightOrthogonal_top {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (h : LinearMap.IsNondegenerate ϖ) : Submodule.rightOrthogonal ϖ ⊤ = ⊥ := h.1

theorem IsNondegenerate.leftOrthogonal_top {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (h : LinearMap.IsNondegenerate ϖ) : Submodule.leftOrthogonal ϖ ⊤ = ⊥ := h.2

theorem IsNondegenerate.eq_zero_of_forall_left {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (h : LinearMap.IsNondegenerate ϖ) {y : N} (hy : ∀ x : M, ϖ x y = 0) : y = 0 := by
  have hy' : y ∈ Submodule.rightOrthogonal ϖ ⊤ := fun x _ ↦ hy x
  rwa [h.rightOrthogonal_top, Submodule.mem_bot] at hy'

theorem IsNondegenerate.eq_zero_of_forall_right {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (h : LinearMap.IsNondegenerate ϖ) {x : M} (hx : ∀ y : N, ϖ x y = 0) : x = 0 := by
  have hx' : x ∈ Submodule.leftOrthogonal ϖ ⊤ := fun y _ ↦ hx y
  rwa [h.leftOrthogonal_top, Submodule.mem_bot] at hx'

theorem IsNondegenerate.injective {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U} (h : LinearMap.IsNondegenerate ϖ) :
    Function.Injective ϖ :=
  (injective_iff_map_eq_zero ϖ).mpr fun _ hx ↦
    h.eq_zero_of_forall_right fun y ↦ LinearMap.congr_fun hx y

theorem IsNondegenerate.flip_injective {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (h : LinearMap.IsNondegenerate ϖ) : Function.Injective ϖ.flip :=
  (injective_iff_map_eq_zero ϖ.flip).mpr fun _ hy ↦
    h.eq_zero_of_forall_left fun x ↦ LinearMap.congr_fun hy x

theorem isNondegenerate_iff_injective (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    LinearMap.IsNondegenerate ϖ ↔ Function.Injective ϖ.flip ∧ Function.Injective ϖ := by
  refine ⟨fun h ↦ ⟨h.flip_injective, h.injective⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [Submodule.eq_bot_iff]
    exact fun y hy ↦ (injective_iff_map_eq_zero ϖ.flip).mp h1 y (LinearMap.ext fun x ↦ hy x trivial)
  · rw [Submodule.eq_bot_iff]
    exact fun x hx ↦ (injective_iff_map_eq_zero ϖ).mp h2 x (LinearMap.ext fun y ↦ hx y trivial)

/-- The coordinatewise product pairing `∑ e, ϖ (α e) (β e)` on `(E → M)` and `(E → N)`. -/
@[expose] def piDotPairing {E : Type*} [Fintype E] (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) :
    (E → M) →ₗ[R] (E → N) →ₗ[Sᵐᵒᵖ] U where
  toFun α :=
    { toFun := fun β ↦ ∑ e : E, ϖ (α e) (β e)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

theorem piDotPairing_def {E : Type*} [Fintype E] (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U)
    (α : E → M) (β : E → N) :
    piDotPairing ϖ α β = ∑ e : E, ϖ (α e) (β e) := rfl

@[simp, grind =]
theorem piDotPairing_apply {E : Type*} [Fintype E] (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U)
    (α : E → M) (β : E → N) :
    piDotPairing ϖ α β = ∑ e : E, ϖ (α e) (β e) := rfl

theorem IsNondegenerate.piDotPairing {E : Type*} [Fintype E] {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U}
    (hϖ : LinearMap.IsNondegenerate ϖ) : IsNondegenerate (LinearMap.piDotPairing (E := E) ϖ) := by
  classical
  rw [isNondegenerate_iff]
  constructor <;> rw [Submodule.eq_bot_iff] <;> intro v hv <;> ext e
  · refine hϖ.eq_zero_of_forall_left fun x ↦ ?_
    have hsum := hv (Pi.single e x : E → M) trivial
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he; exact absurd (Finset.mem_univ e) he
  · refine hϖ.eq_zero_of_forall_right fun y ↦ ?_
    have hsum := hv (Pi.single e y : E → N) trivial
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he; exact absurd (Finset.mem_univ e) he

end Nondegenerate

section MulPairing

/-- The canonical nondegenerate bimodule pairing on a ring `R` given by `(a, b) ↦ a * b`. -/
@[expose] def mulPairing (R : Type u) [Ring R] : R →ₗ[R] R →ₗ[Rᵐᵒᵖ] R where
  toFun a :=
    { toFun := fun b ↦ a * b
      map_add' := mul_add a
      map_smul' := fun s b ↦ by
        simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply]
        exact (mul_assoc a b s.unop).symm }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ add_mul a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b ↦ mul_assoc r a b

theorem mulPairing_def {R : Type u} [Ring R] (a b : R) : mulPairing R a b = a * b := rfl

@[simp, grind =]
theorem mulPairing_apply {R : Type u} [Ring R] (a b : R) : mulPairing R a b = a * b := rfl

theorem mulPairing_isNondegenerate (R : Type u) [Ring R] : IsNondegenerate (mulPairing R) := by
  rw [isNondegenerate_iff]
  constructor <;> rw [Submodule.eq_bot_iff] <;> intro _ hx <;> simpa using hx 1 trivial

end MulPairing

end LinearMap

/-! ### Simple-dual bimodules, universe lifting, and division/QF instantiations -/

namespace Ring

/-- An `R`-`S` bimodule `U` is a **simple-dual bimodule** when `Hom_R(-, U)` maps every simple
left `R`-module in `Type u` to a simple right `S`-module, and `Hom_{Sᵐᵒᵖ}(-, U)` maps every simple
right `S`-module in `Type v` to a simple left `R`-module. -/
class IsSimpleDualBimodule (R : Type u) (S : Type v) (U : Type w)
    [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
    [SMulCommClass R Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U] : Prop where
  /-- Dualizing a simple left `R`-module into `U` yields a simple right `S`-module. -/
  isSimpleModule_hom_left :
    ∀ (X : Type u) [AddCommGroup X] [Module R X],
      IsSimpleModule R X → IsSimpleModule Sᵐᵒᵖ (X →ₗ[R] U)
  /-- Dualizing a simple right `S`-module into `U` yields a simple left `R`-module. -/
  isSimpleModule_hom_right :
    ∀ (Y : Type v) [AddCommGroup Y] [Module Sᵐᵒᵖ Y],
      IsSimpleModule Sᵐᵒᵖ Y → IsSimpleModule R (Y →ₗ[Sᵐᵒᵖ] U)

end Ring

namespace LinearEquiv

section Congr

variable {R : Type u} {S : Type v} {U : Type w}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]

/-- Precomposing left-linear maps into `U` with an `R`-linear equivalence. -/
@[expose] def homLeftCongr [SMulCommClass R Sᵐᵒᵖ U]
    {X₁ X₂ : Type*} [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    (e : X₁ ≃ₗ[R] X₂) :
    (X₁ →ₗ[R] U) ≃ₗ[Sᵐᵒᵖ] (X₂ →ₗ[R] U) where
  toFun f := f.comp e.symm.toLinearMap
  invFun g := g.comp e.toLinearMap
  left_inv f := LinearMap.ext fun x ↦ by simp
  right_inv g := LinearMap.ext fun x ↦ by simp
  map_add' _ _ := LinearMap.ext fun x ↦ by simp
  map_smul' _ _ := LinearMap.ext fun x ↦ by simp

@[simp, grind =]
theorem homLeftCongr_apply [SMulCommClass R Sᵐᵒᵖ U]
    {X₁ X₂ : Type*} [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    (e : X₁ ≃ₗ[R] X₂) (f : X₁ →ₗ[R] U) (x : X₂) :
    (homLeftCongr (S := S) (U := U) e f) x = f (e.symm x) := rfl

/-- Precomposing right-linear maps into `U` with an `Sᵐᵒᵖ`-linear equivalence. -/
@[expose] def homRightCongr [SMulCommClass Sᵐᵒᵖ R U]
    {Y₁ Y₂ : Type*} [AddCommGroup Y₁] [Module Sᵐᵒᵖ Y₁] [AddCommGroup Y₂] [Module Sᵐᵒᵖ Y₂]
    (e : Y₁ ≃ₗ[Sᵐᵒᵖ] Y₂) :
    (Y₁ →ₗ[Sᵐᵒᵖ] U) ≃ₗ[R] (Y₂ →ₗ[Sᵐᵒᵖ] U) where
  toFun f := f.comp e.symm.toLinearMap
  invFun g := g.comp e.toLinearMap
  left_inv f := LinearMap.ext fun y ↦ by simp
  right_inv g := LinearMap.ext fun y ↦ by simp
  map_add' _ _ := LinearMap.ext fun y ↦ by simp
  map_smul' _ _ := LinearMap.ext fun y ↦ by simp

@[simp, grind =]
theorem homRightCongr_apply [SMulCommClass Sᵐᵒᵖ R U]
    {Y₁ Y₂ : Type*} [AddCommGroup Y₁] [Module Sᵐᵒᵖ Y₁] [AddCommGroup Y₂] [Module Sᵐᵒᵖ Y₂]
    (e : Y₁ ≃ₗ[Sᵐᵒᵖ] Y₂) (f : Y₁ →ₗ[Sᵐᵒᵖ] U) (y : Y₂) :
    (homRightCongr (R := R) (U := U) e f) y = f (e.symm y) := rfl

end Congr

end LinearEquiv

namespace Ring

section LiftingAndEval

variable (R : Type u) (S : Type v) (U : Type w)
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
  [SMulCommClass R Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]

theorem exists_linearEquiv_quotient_of_isSimpleModule {X : Type*} [AddCommGroup X] [Module R X]
    (hX : IsSimpleModule R X) :
    ∃ I : Ideal R, I.IsMaximal ∧ Nonempty (X ≃ₗ[R] R ⧸ I) :=
  isSimpleModule_iff_quot_maximal.mp hX

theorem exists_linearEquiv_quotient_op_of_isSimpleModule {Y : Type*} [AddCommGroup Y]
    [Module Sᵐᵒᵖ Y] (hY : IsSimpleModule Sᵐᵒᵖ Y) :
    ∃ J : Ideal Sᵐᵒᵖ, J.IsMaximal ∧ Nonempty (Y ≃ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ ⧸ J) :=
  isSimpleModule_iff_quot_maximal.mp hY

/-- Canonical evaluation map `X →ₗ[R] ((X →ₗ[R] U) →ₗ[Sᵐᵒᵖ] U)`. -/
@[expose] def evalLeftBimodule (X : Type*) [AddCommGroup X] [Module R X] :
    X →ₗ[R] ((X →ₗ[R] U) →ₗ[Sᵐᵒᵖ] U) where
  toFun x := { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_add' _ _ := LinearMap.ext fun f ↦ by simp
  map_smul' _ _ := LinearMap.ext fun f ↦ by simp

theorem evalLeftBimodule_def (X : Type*) [AddCommGroup X] [Module R X]
    (x : X) (f : X →ₗ[R] U) :
    evalLeftBimodule R S U X x f = f x := rfl

@[simp, grind =]
theorem evalLeftBimodule_apply (X : Type*) [AddCommGroup X] [Module R X]
    (x : X) (f : X →ₗ[R] U) :
    evalLeftBimodule R S U X x f = f x := rfl

variable [IsSimpleDualBimodule R S U]

theorem IsSimpleDualBimodule.isSimpleModule_hom_left_any {X : Type*} [AddCommGroup X] [Module R X]
    (hX : IsSimpleModule R X) : IsSimpleModule Sᵐᵒᵖ (X →ₗ[R] U) := by
  obtain ⟨I, _, ⟨e⟩⟩ := exists_linearEquiv_quotient_of_isSimpleModule R hX
  have _ : IsSimpleModule Sᵐᵒᵖ ((R ⧸ I) →ₗ[R] U) :=
    IsSimpleDualBimodule.isSimpleModule_hom_left (R ⧸ I) (IsSimpleModule.congr e.symm)
  exact IsSimpleModule.congr (LinearEquiv.homLeftCongr (S := S) (U := U) e)

theorem IsSimpleDualBimodule.isSimpleModule_hom_right_any {Y : Type*} [AddCommGroup Y]
    [Module Sᵐᵒᵖ Y] (hY : IsSimpleModule Sᵐᵒᵖ Y) : IsSimpleModule R (Y →ₗ[Sᵐᵒᵖ] U) := by
  obtain ⟨J, _, ⟨e⟩⟩ := exists_linearEquiv_quotient_op_of_isSimpleModule S hY
  have _ : IsSimpleModule R ((Sᵐᵒᵖ ⧸ J) →ₗ[Sᵐᵒᵖ] U) :=
    IsSimpleDualBimodule.isSimpleModule_hom_right (Sᵐᵒᵖ ⧸ J) (IsSimpleModule.congr e.symm)
  exact IsSimpleModule.congr (LinearEquiv.homRightCongr (R := R) (U := U) e)

/-- **Simple-module reflexivity**: for any simple left `R`-module `X`, evaluation into the
bidual `((X →ₗ[R] U) →ₗ[Sᵐᵒᵖ] U)` is an `R`-linear equivalence. -/
noncomputable def IsSimpleDualBimodule.evalLeftEquiv (X : Type*) [AddCommGroup X] [Module R X]
    [hX : IsSimpleModule R X] :
    X ≃ₗ[R] ((X →ₗ[R] U) →ₗ[Sᵐᵒᵖ] U) := by
  have : IsSimpleModule Sᵐᵒᵖ (X →ₗ[R] U) :=
    IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX
  have : IsSimpleModule R ((X →ₗ[R] U) →ₗ[Sᵐᵒᵖ] U) :=
    IsSimpleDualBimodule.isSimpleModule_hom_right_any R S U inferInstance
  have hne : evalLeftBimodule R S U X ≠ 0 := by
    have := IsSimpleModule.nontrivial Sᵐᵒᵖ (X →ₗ[R] U)
    obtain ⟨f, hf0⟩ := exists_ne (0 : X →ₗ[R] U)
    have hx : ∃ x : X, f x ≠ 0 := by by_contra! hall; exact hf0 (LinearMap.ext hall)
    obtain ⟨x, hfx⟩ := hx
    exact fun hz ↦ hfx (LinearMap.congr_fun (LinearMap.congr_fun hz x) f)
  exact LinearEquiv.ofBijective (evalLeftBimodule R S U X) (LinearMap.bijective_of_ne_zero hne)

theorem IsSimpleDualBimodule.hom_left_congr_iff
    {X₁ X₂ : Type*} [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    (hX₁ : IsSimpleModule R X₁) (hX₂ : IsSimpleModule R X₂) :
    Nonempty ((X₁ →ₗ[R] U) ≃ₗ[Sᵐᵒᵖ] (X₂ →ₗ[R] U)) ↔ Nonempty (X₁ ≃ₗ[R] X₂) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨LinearEquiv.homLeftCongr (S := S) (U := U) e⟩⟩
  exact ⟨((IsSimpleDualBimodule.evalLeftEquiv R S U X₁).trans
    (LinearEquiv.homRightCongr (R := R) (U := U) e)).trans
    (IsSimpleDualBimodule.evalLeftEquiv R S U X₂).symm⟩

end LiftingAndEval

end Ring

namespace DivisionRing

/-- Every division ring `D` is a simple-dual `D`-`D` bimodule. -/
instance instIsSimpleDualBimodule (D : Type u) [DivisionRing D] :
    Ring.IsSimpleDualBimodule D D D where
  isSimpleModule_hom_left X _ _ hX := by
    obtain ⟨I, hI, ⟨eX⟩⟩ := isSimpleModule_iff_quot_maximal.mp hX
    have hbot : I = ⊥ := (eq_bot_or_eq_top I).resolve_right (Ideal.IsMaximal.ne_top hI)
    let eDual : (D →ₗ[D] D) ≃ₗ[Dᵐᵒᵖ] D :=
      { toFun := fun φ ↦ φ 1
        invFun := LinearMap.mulRight D
        left_inv := fun φ ↦ LinearMap.ext fun d ↦ by
          rw [LinearMap.mulRight_apply, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
        right_inv := fun d ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have _ : IsSimpleModule Dᵐᵒᵖ D := IsSimpleModule.congr (MulOpposite.opLinearEquiv Dᵐᵒᵖ)
    exact IsSimpleModule.congr ((LinearEquiv.homLeftCongr (S := D) (U := D)
      (eX.trans (Submodule.quotEquivOfEqBot I hbot))).trans eDual)
  isSimpleModule_hom_right Y _ _ hY := by
    obtain ⟨J, hJ, ⟨eY⟩⟩ := isSimpleModule_iff_quot_maximal.mp hY
    have hbot : J = ⊥ := (eq_bot_or_eq_top J).resolve_right (Ideal.IsMaximal.ne_top hJ)
    let eYD := (eY.trans (Submodule.quotEquivOfEqBot J hbot)).trans
      (MulOpposite.opLinearEquiv Dᵐᵒᵖ).symm
    let eDual : (D →ₗ[Dᵐᵒᵖ] D) ≃ₗ[D] D :=
      { toFun := fun φ ↦ φ 1
        invFun := fun d ↦
          { toFun := fun x ↦ d * x
            map_add' := mul_add d
            map_smul' := fun s x ↦ by
              simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply]
              exact (mul_assoc d x s.unop).symm }
        left_inv := fun φ ↦ LinearMap.ext fun d ↦ by
          change φ 1 * d = φ d
          rw [← MulOpposite.unop_op d, ← MulOpposite.smul_eq_mul_unop, ← map_smul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
        right_inv := fun d ↦ mul_one d
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact IsSimpleModule.congr ((LinearEquiv.homRightCongr (R := D) (U := D) eYD).trans eDual)

end DivisionRing

namespace Ring.IsQuasiFrobenius

/-- Every quasi-Frobenius ring `R` is a simple-dual `R`-`R` bimodule via Nakayama's ideal
lattice anti-isomorphism. -/
instance instIsSimpleDualBimodule (R : Type u) [Ring R] [Ring.IsQuasiFrobenius R] :
    Ring.IsSimpleDualBimodule R R R where
  isSimpleModule_hom_left X _ _ hX := by
    obtain ⟨I, hI, ⟨eX⟩⟩ := isSimpleModule_iff_quot_maximal.mp hX
    have _ : IsSimpleModule Rᵐᵒᵖ (Ring.rightAnnihilator (I : Set R)) :=
      isSimpleModule_iff_isAtom.mpr ((Ring.isAtom_rightAnnihilator_iff_isMaximal I).mpr hI)
    let eDual : ((R ⧸ I) →ₗ[R] R) ≃ₗ[Rᵐᵒᵖ] Ring.rightAnnihilator (I : Set R) :=
      { toFun := fun φ ↦ ⟨φ (Submodule.Quotient.mk 1), fun x hx ↦ by
          rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
            (Submodule.Quotient.mk_eq_zero I).mpr hx, map_zero]⟩
        invFun := fun c ↦ I.liftQ (LinearMap.mulRight R c.val) fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.mulRight_apply]; exact c.property x hx
        left_inv := fun φ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change r * φ (Submodule.Quotient.mk 1) = φ (Submodule.Quotient.mk r)
          rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        right_inv := fun _ ↦ Subtype.ext (one_mul _)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact IsSimpleModule.congr ((LinearEquiv.homLeftCongr (S := R) (U := R) eX).trans eDual)
  isSimpleModule_hom_right Y _ _ hY := by
    obtain ⟨J, hJ, ⟨eY⟩⟩ := isSimpleModule_iff_quot_maximal.mp hY
    let opEq : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
    let J' : Submodule Rᵐᵒᵖ R := Submodule.comap opEq.toLinearMap (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)
    have hJ' : IsCoatom J' :=
      ((Submodule.orderIsoMapComap opEq).symm.isCoatom_iff (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ)).mpr
        (Ideal.isMaximal_def.mp hJ)
    have _ : IsSimpleModule R (Ring.leftAnnihilator (J' : Set R)) :=
      isSimpleModule_iff_isAtom.mpr ((Ring.isAtom_leftAnnihilator_iff J').mpr hJ')
    let eYJ' := eY.trans ((Submodule.Quotient.equiv J' (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) opEq
      (Submodule.map_comap_eq_of_surjective opEq.surjective _)).symm)
    let eDual : ((R ⧸ J') →ₗ[Rᵐᵒᵖ] R) ≃ₗ[R] Ring.leftAnnihilator (J' : Set R) :=
      { toFun := fun φ ↦ ⟨φ (Submodule.Quotient.mk 1), Ring.mem_leftAnnihilator.mpr fun s hs ↦ by
          have hs' : MulOpposite.op s • (1 : R) = s := by simp
          change φ (Submodule.Quotient.mk 1) * s = 0
          rw [← MulOpposite.unop_op s, ← MulOpposite.smul_eq_mul_unop,
            ← map_smul, ← Submodule.Quotient.mk_smul, hs',
            (Submodule.Quotient.mk_eq_zero J').mpr hs, map_zero]⟩
        invFun := fun c ↦ J'.liftQ
          { toFun := fun x ↦ c.val * x
            map_add' := mul_add c.val
            map_smul' := fun s x ↦ by
              simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply]
              exact (mul_assoc c.val x s.unop).symm }
          fun x hx ↦ by rw [LinearMap.mem_ker]; exact (Ring.mem_leftAnnihilator.mp c.property) x hx
        left_inv := fun φ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change φ (Submodule.Quotient.mk 1) * r = φ (Submodule.Quotient.mk r)
          rw [← MulOpposite.unop_op r, ← MulOpposite.smul_eq_mul_unop,
            ← map_smul, ← Submodule.Quotient.mk_smul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
        right_inv := fun _ ↦ Subtype.ext (mul_one _)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact IsSimpleModule.congr ((LinearEquiv.homRightCongr (R := R) (U := R) eYJ').trans eDual)

end Ring.IsQuasiFrobenius

/-! ### Anderson--Fuller Theorem 30.1: Finite length and duality -/

namespace Submodule

section GenericPairingHelpers

/-- Canonical short exact sequence `0 → B₁ / B₂ → B₀ / B₂ → B₀ / B₁ → 0` for `B₂ ≤ B₁ ≤ B₀`. -/
private theorem exact_subquotient_triple {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀]
    [Module R₀ M₀] {B₂ B₁ B₀ : Submodule R₀ M₀} (h21 : B₂ ≤ B₁) (h10 : B₁ ≤ B₀) :
    ∃ (f : (↥B₁ ⧸ Submodule.comap B₁.subtype B₂) →ₗ[R₀]
        (↥B₀ ⧸ Submodule.comap B₀.subtype B₂))
      (g : (↥B₀ ⧸ Submodule.comap B₀.subtype B₂) →ₗ[R₀]
        (↥B₀ ⧸ Submodule.comap B₀.subtype B₁)),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let p₂₀ := Submodule.comap B₀.subtype B₂
  let p₁₀ := Submodule.comap B₀.subtype B₁
  let p₂₁ := Submodule.comap B₁.subtype B₂
  have h20 : p₂₀ ≤ p₁₀ := fun _ hx ↦ h21 hx
  let f : (↥B₁ ⧸ p₂₁) →ₗ[R₀] (↥B₀ ⧸ p₂₀) :=
    Submodule.mapQ p₂₁ p₂₀ (Submodule.inclusion h10) fun _ hx ↦ hx
  let g : (↥B₀ ⧸ p₂₀) →ₗ[R₀] (↥B₀ ⧸ p₁₀) := Submodule.factor h20
  refine ⟨f, g, ?_, Submodule.factor_surjective h20, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    exact (Submodule.Quotient.mk_eq_zero p₂₁).mpr ((Submodule.Quotient.mk_eq_zero p₂₀).mp hq)
  · rw [LinearMap.exact_iff]
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g]
    refine ⟨fun h ↦ ⟨Submodule.Quotient.mk ⟨x.val, (Submodule.Quotient.mk_eq_zero p₁₀).mp h⟩, rfl⟩,
      ?_⟩
    rintro ⟨q', hq'⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    have hsub := (Submodule.Quotient.eq p₁₀).mpr (h20 ((Submodule.Quotient.eq p₂₀).mp hq'))
    have hy0 : Submodule.Quotient.mk (p := p₁₀) (Submodule.inclusion h10 y) = 0 :=
      (Submodule.Quotient.mk_eq_zero p₁₀).mpr y.property
    change Submodule.Quotient.mk (p := p₁₀) x = 0
    rw [← hsub, hy0]

private def orthoRight {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂] [AddCommGroup U]
    [Module R₁ U] [Module R₂ U] [SMulCommClass R₂ R₁ U] [AddCommGroup A] [Module R₁ A]
    [AddCommGroup B] [Module R₂ B] (φ : A →ₗ[R₁] B →ₗ[R₂] U) (C : Submodule R₁ A) :
    Submodule R₂ B where
  carrier := {y : B | ∀ x ∈ C, φ x y = 0}
  zero_mem' x _ := map_zero (φ x)
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  smul_mem' s {y} h x hx := by rw [map_smul, h x hx, smul_zero]

private theorem orthoRight_anti {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂] [AddCommGroup U]
    [Module R₁ U] [Module R₂ U] [SMulCommClass R₂ R₁ U] [AddCommGroup A] [Module R₁ A]
    [AddCommGroup B] [Module R₂ B] (φ : A →ₗ[R₁] B →ₗ[R₂] U) : Antitone (orthoRight φ) :=
  fun _ _ hC _ hy x hx ↦ hy x (hC hx)

private theorem orthoRight_bot {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂] [AddCommGroup U]
    [Module R₁ U] [Module R₂ U] [SMulCommClass R₂ R₁ U] [AddCommGroup A] [Module R₁ A]
    [AddCommGroup B] [Module R₂ B] (φ : A →ₗ[R₁] B →ₗ[R₂] U) : orthoRight φ ⊥ = ⊤ := by
  ext; simp [orthoRight]

private def orthoQuotientHom {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂] [AddCommGroup U]
    [Module R₁ U] [Module R₂ U] [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) (C₁ C₂ : Submodule R₁ A) :
    ↥(orthoRight φ C₁) →ₗ[R₂] ((↥C₂ ⧸ Submodule.comap C₂.subtype C₁) →ₗ[R₁] U) where
  toFun y :=
    (Submodule.comap C₂.subtype C₁).liftQ ((φ.flip y.val).comp C₂.subtype) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.flip_apply, Submodule.subtype_apply]
      exact y.property x.val (Submodule.mem_comap.mp hx)
  map_add' _ _ := LinearMap.ext fun q ↦ by
    obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [Submodule.liftQ_apply]
  map_smul' _ _ := LinearMap.ext fun q ↦ by
    obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [Submodule.liftQ_apply]

private theorem ker_orthoQuotientHom {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂] [AddCommGroup U]
    [Module R₁ U] [Module R₂ U] [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) (C₁ C₂ : Submodule R₁ A) :
    LinearMap.ker (orthoQuotientHom φ C₁ C₂) =
      Submodule.comap (orthoRight φ C₁).subtype (orthoRight φ C₂) := by
  ext ⟨y, _⟩
  rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_comap, Submodule.subtype_apply]
  change (∀ q, orthoQuotientHom φ C₁ C₂ ⟨y, _⟩ q = 0) ↔ ∀ x ∈ C₂, φ x y = 0
  refine ⟨fun h x hx ↦ by simpa [orthoQuotientHom] using h (Submodule.Quotient.mk ⟨x, hx⟩),
    fun h q ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp [orthoQuotientHom, h x hx]

private noncomputable def orthoQuotientEmbed {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup U] [Module R₁ U] [Module R₂ U] [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) (C₁ C₂ : Submodule R₁ A) :
    (↥(orthoRight φ C₁) ⧸ Submodule.comap (orthoRight φ C₁).subtype (orthoRight φ C₂)) →ₗ[R₂]
      ((↥C₂ ⧸ Submodule.comap C₂.subtype C₁) →ₗ[R₁] U) :=
  let f := orthoQuotientHom φ C₁ C₂
  let e :=
    (Submodule.quotEquivOfEq _ _ (ker_orthoQuotientHom φ C₁ C₂).symm).trans f.quotKerEquivRange
  f.range.subtype.comp e.toLinearMap

private theorem orthoQuotientEmbed_injective {R₁ R₂ U A B : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup U] [Module R₁ U] [Module R₂ U] [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) (C₁ C₂ : Submodule R₁ A) :
    Function.Injective (orthoQuotientEmbed φ C₁ C₂) := by
  let f := orthoQuotientHom φ C₁ C₂
  let e :=
    (Submodule.quotEquivOfEq _ _ (ker_orthoQuotientHom φ C₁ C₂).symm).trans f.quotKerEquivRange
  exact f.range.injective_subtype.comp e.injective

private theorem step_orthoRight_length_le_one {R₁ R₂ U : Type*} {A : Type u₁} {B : Type*}
    [Ring R₁] [Ring R₂] [AddCommGroup U] [Module R₁ U] [Module R₂ U]
    [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (hSimp : ∀ (X : Type u₁) [AddCommGroup X] [Module R₁ X],
      IsSimpleModule R₁ X → IsSimpleModule R₂ (X →ₗ[R₁] U))
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) {C₁ C₂ : Submodule R₁ A} (hC : C₁ ⋖ C₂) :
    IsNoetherian R₂
        (↥(orthoRight φ C₁) ⧸ Submodule.comap (orthoRight φ C₁).subtype (orthoRight φ C₂)) ∧
      IsArtinian R₂
        (↥(orthoRight φ C₁) ⧸ Submodule.comap (orthoRight φ C₁).subtype (orthoRight φ C₂)) ∧
      Module.length R₂
        (↥(orthoRight φ C₁) ⧸ Submodule.comap (orthoRight φ C₁).subtype (orthoRight φ C₂)) ≤ 1 := by
  let T := (↥C₂ ⧸ Submodule.comap C₂.subtype C₁) →ₗ[R₁] U
  have hSimpT : IsSimpleModule R₂ T := hSimp _ ((covBy_iff_quot_is_simple hC.le).mp hC)
  have hlenT : Module.length R₂ T = 1 := Module.length_eq_one_iff.mpr hSimpT
  have _ : IsFiniteLength R₂ T :=
    Module.length_ne_top_iff.mp (by rw [hlenT]; exact WithTop.one_ne_top)
  let ι := orthoQuotientEmbed φ C₁ C₂
  have hι := orthoQuotientEmbed_injective φ C₁ C₂
  exact ⟨isNoetherian_of_injective ι hι, isArtinian_of_injective ι hι,
    (Module.length_le_of_injective ι hι).trans_eq hlenT⟩

private theorem chain_orthoRight_length_le {R₁ R₂ U : Type*} {A : Type u₁} {B : Type*}
    [Ring R₁] [Ring R₂] [AddCommGroup U] [Module R₁ U] [Module R₂ U]
    [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (hSimp : ∀ (X : Type u₁) [AddCommGroup X] [Module R₁ X],
      IsSimpleModule R₁ X → IsSimpleModule R₂ (X →ₗ[R₁] U))
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) :
    ∀ (n : ℕ) (s : CompositionSeries (Submodule R₁ A)), s.length = n →
      IsNoetherian R₂
          (↥(orthoRight φ s.head) ⧸
            Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s.last)) ∧
        IsArtinian R₂
          (↥(orthoRight φ s.head) ⧸
            Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s.last)) ∧
        Module.length R₂
          (↥(orthoRight φ s.head) ⧸
            Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s.last)) ≤
          (s.length : ℕ∞) := by
  intro n; induction n with
  | zero =>
    intro s hs
    have hhl : s.head = s.last := congrArg s (Fin.ext (by simp [hs]))
    have _ : Subsingleton (↥(orthoRight φ s.head) ⧸
        Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s.last)) := by
      rw [hhl, Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_self]
    exact ⟨inferInstance, inferInstance, by simp⟩
  | succ k ih =>
    intro s hs
    let s' := s.eraseLast
    have hs'len : s'.length = k := by simp [s', hs]
    have hhead' : s'.head = s.head := RelSeries.head_eraseLast s
    have hcov : s'.last ⋖ s.last := s.eraseLast_last_rel_last (by omega)
    have hs'le : s.head ≤ s'.last := by
      rw [show s'.last = s ⟨s.length.pred, Nat.lt_succ_iff.mpr (Nat.pred_le _)⟩ from
        RelSeries.last_eraseLast s]
      exact s.head_le _
    obtain ⟨hNs, hAs, hlen_step⟩ := step_orthoRight_length_le_one hSimp φ hcov
    obtain ⟨hNi, hAi, hlen_ih⟩ := ih s' hs'len
    rw [hhead'] at hNi hAi hlen_ih
    let _ := hNs; let _ := hAs; let _ := hNi; let _ := hAi
    obtain ⟨f, g, hf, hg, hfg⟩ := exact_subquotient_triple
      (orthoRight_anti φ hcov.le) (orthoRight_anti φ hs'le)
    refine ⟨isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.mp hfg).symm,
      isArtinian_of_range_eq_ker f g (LinearMap.exact_iff.mp hfg).symm, ?_⟩
    rw [Module.length_eq_add_of_exact f g hf hg hfg]
    calc _ ≤ 1 + (s'.length : ℕ∞) := add_le_add hlen_step hlen_ih
      _ = (s.length : ℕ∞) := by rw [hs, hs'len, add_comm]; norm_cast

private theorem chain_orthoRight_step_length_eq_one {R₁ R₂ U : Type*} {A : Type u₁} {B : Type*}
    [Ring R₁] [Ring R₂] [AddCommGroup U] [Module R₁ U] [Module R₂ U]
    [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    (hSimp : ∀ (X : Type u₁) [AddCommGroup X] [Module R₁ X],
      IsSimpleModule R₁ X → IsSimpleModule R₂ (X →ₗ[R₁] U))
    (φ : A →ₗ[R₁] B →ₗ[R₂] U) :
    ∀ (n : ℕ) (s : CompositionSeries (Submodule R₁ A)), s.length = n →
      Module.length R₂ (↥(orthoRight φ s.head) ⧸
        Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s.last)) = (s.length : ℕ∞) →
      ∀ j : Fin s.length, Module.length R₂ (↥(orthoRight φ (s j.castSucc)) ⧸
        Submodule.comap (orthoRight φ (s j.castSucc)).subtype (orthoRight φ (s j.succ))) = 1 := by
  intro n; induction n with
  | zero => intro s hs _ j; exact Fin.elim0 (hs ▸ j)
  | succ k ih =>
    intro s hs hlen j
    let s' := s.eraseLast
    have hs'len : s'.length = k := by simp [s', hs]
    have hhead' : s'.head = s.head := RelSeries.head_eraseLast s
    have hcov : s'.last ⋖ s.last := s.eraseLast_last_rel_last (by omega)
    have hs'le : s.head ≤ s'.last := by
      rw [show s'.last = s ⟨s.length.pred, Nat.lt_succ_iff.mpr (Nat.pred_le _)⟩ from
        RelSeries.last_eraseLast s]
      exact s.head_le _
    obtain ⟨hNs, hAs, hstep⟩ := step_orthoRight_length_le_one hSimp φ hcov
    obtain ⟨hNi, hAi, hih⟩ := chain_orthoRight_length_le hSimp φ k s' hs'len
    rw [hhead'] at hNi hAi hih
    let _ := hNs; let _ := hAs; let _ := hNi; let _ := hAi
    obtain ⟨f, g, hf, hg, hfg⟩ := exact_subquotient_triple
      (orthoRight_anti φ hcov.le) (orthoRight_anti φ hs'le)
    have hadd := Module.length_eq_add_of_exact f g hf hg hfg
    rw [hlen, hs] at hadd
    have hfin₁ : Module.length R₂ (↥(orthoRight φ s'.last) ⧸
        Submodule.comap (orthoRight φ s'.last).subtype (orthoRight φ s.last)) ≠ ⊤ :=
      Module.length_ne_top
    have hfin₂ : Module.length R₂ (↥(orthoRight φ s.head) ⧸
        Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s'.last)) ≠ ⊤ :=
      Module.length_ne_top
    have h1_nat := ENat.toNat_le_of_le_natCast (n := 1) hstep
    have h2_nat := ENat.toNat_le_of_le_natCast (by simpa [hs'len] using hih)
    have hsum_nat := congrArg ENat.toNat hadd
    rw [ENat.toNat_add hfin₁ hfin₂, ENat.toNat_natCast] at hsum_nat
    have eq1 : Module.length R₂ (↥(orthoRight φ s'.last) ⧸
        Submodule.comap (orthoRight φ s'.last).subtype (orthoRight φ s.last)) = 1 := by
      have hn : (Module.length R₂ (↥(orthoRight φ s'.last) ⧸
          Submodule.comap (orthoRight φ s'.last).subtype (orthoRight φ s.last))).toNat = 1 := by
        omega
      rw [← ENat.natCast_toNat hfin₁, hn]; rfl
    have eq2 : Module.length R₂ (↥(orthoRight φ s'.head) ⧸
        Submodule.comap (orthoRight φ s'.head).subtype (orthoRight φ s'.last)) = k := by
      rw [hhead']
      have hn : (Module.length R₂ (↥(orthoRight φ s.head) ⧸
          Submodule.comap (orthoRight φ s.head).subtype (orthoRight φ s'.last))).toNat = k := by
        omega
      rw [← ENat.natCast_toNat hfin₂, hn]
    have hj_le : j.val ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_eq j.isLt hs)
    rcases lt_or_eq_of_le hj_le with hjlt | hjeq
    · let j' : Fin s'.length := ⟨j.val, hjlt.trans_eq hs'len.symm⟩
      have hsub1 : s' j'.castSucc = s j.castSucc := congrArg s.toFun (Fin.ext rfl)
      have hsub2 : s' j'.succ = s j.succ := congrArg s.toFun (Fin.ext rfl)
      exact (Submodule.subquotientEquivOfEq (orthoRight φ (s j.succ))
          (orthoRight φ (s j.castSucc)) (orthoRight φ (s' j'.succ))
          (orthoRight φ (s' j'.castSucc)) (congrArg (orthoRight φ) hsub2.symm)
          (congrArg (orthoRight φ) hsub1.symm)).length_eq.trans
        (ih s' hs'len (by simpa [hs'len] using eq2) j')
    · have hc : s j.castSucc = s'.last := congrArg s (Fin.ext (by simp [hjeq, hs'len]))
      have hsuc : s j.succ = s.last := congrArg s (Fin.ext (by simp [hjeq, hs]))
      exact (Submodule.subquotientEquivOfEq (orthoRight φ (s j.succ))
          (orthoRight φ (s j.castSucc)) (orthoRight φ s.last) (orthoRight φ s'.last)
          (congrArg (orthoRight φ) hsuc) (congrArg (orthoRight φ) hc)).length_eq.trans eq1

/-- Generic double-orthogonal closure `orthoRight φ.flip (orthoRight φ C) = C`. -/
private theorem double_orthoRight_eq {R₁ R₂ U : Type*} {A : Type u₁} {B : Type u₂}
    [Ring R₁] [Ring R₂] [AddCommGroup U] [Module R₁ U] [Module R₂ U]
    [SMulCommClass R₁ R₂ U] [SMulCommClass R₂ R₁ U]
    [AddCommGroup A] [Module R₁ A] [AddCommGroup B] [Module R₂ B]
    [IsNoetherian R₁ A] [IsArtinian R₁ A] [IsNoetherian R₂ B] [IsArtinian R₂ B]
    (hSimp₁ : ∀ (X : Type u₁) [AddCommGroup X] [Module R₁ X],
      IsSimpleModule R₁ X → IsSimpleModule R₂ (X →ₗ[R₁] U))
    (hSimp₂ : ∀ (Y : Type u₂) [AddCommGroup Y] [Module R₂ Y],
      IsSimpleModule R₂ Y → IsSimpleModule R₁ (Y →ₗ[R₂] U))
    (φ : A →ₗ[R₁] B →ₗ[R₂] U)
    (hφR : orthoRight φ ⊤ = ⊥) (hφL : orthoRight φ.flip ⊤ = ⊥)
    (hlenEq : Module.length R₂ B = Module.length R₁ A) (C : Submodule R₁ A) :
    orthoRight φ.flip (orthoRight φ C) = C := by
  obtain ⟨t₁, ht₁bot, ht₁top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R₁ C
  obtain ⟨t₂, ht₂bot, ht₂top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R₁ (A ⧸ C)
  let s₁ := TauCeti.mapCompositionSeriesOfInjective C.subtype C.injective_subtype t₁
  let s₂ := TauCeti.comapCompositionSeriesOfSurjective C.mkQ C.mkQ_surjective t₂
  obtain ⟨_, _, hle₁⟩ := chain_orthoRight_length_le hSimp₁ φ s₁.length s₁ rfl
  obtain ⟨_, _, hle₂⟩ := chain_orthoRight_length_le hSimp₁ φ s₂.length s₂ rfl
  let D := orthoRight φ C
  have e₁ : (↥(orthoRight φ s₁.head) ⧸
      Submodule.comap (orthoRight φ s₁.head).subtype (orthoRight φ s₁.last)) ≃ₗ[R₂] (B ⧸ D) :=
    (Submodule.subquotientEquivOfEq (orthoRight φ s₁.last) (orthoRight φ s₁.head) D ⊤
      (by simp [s₁, ht₁top, D]) (by simp [s₁, ht₁bot, orthoRight_bot])).trans
      (Submodule.Quotient.equiv _ D Submodule.topEquiv (by ext; simp))
  have e₂ : (↥(orthoRight φ s₂.head) ⧸
      Submodule.comap (orthoRight φ s₂.head).subtype (orthoRight φ s₂.last)) ≃ₗ[R₂] ↥D :=
    (Submodule.subquotientEquivOfEq (orthoRight φ s₂.last) (orthoRight φ s₂.head) ⊥ D
      (by simp [s₂, ht₂top, hφR]) (by simp [s₂, ht₂bot, D])).trans
      (Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype]))
  have h1 : Module.length R₂ (B ⧸ D) ≤ Module.length R₁ C := by
    rw [← e₁.length_eq, ← Module.length_compositionSeries t₁ ht₁bot ht₁top,
      ← TauCeti.mapCompositionSeriesOfInjective_length C.subtype C.injective_subtype t₁]
    exact hle₁
  have h2 : Module.length R₂ D ≤ Module.length R₁ (A ⧸ C) := by
    rw [← e₂.length_eq, ← Module.length_compositionSeries t₂ ht₂bot ht₂top,
      ← TauCeti.comapCompositionSeriesOfSurjective_length C.mkQ C.mkQ_surjective t₂]
    exact hle₂
  have hsumB := Module.length_eq_add_of_exact D.subtype D.mkQ (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hsumA := Module.length_eq_add_of_exact C.subtype C.mkQ (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hfinC : Module.length R₁ C ≠ ⊤ := Module.length_ne_top
  have hfinAC : Module.length R₁ (A ⧸ C) ≠ ⊤ := Module.length_ne_top
  have hfinD : Module.length R₂ D ≠ ⊤ := Module.length_ne_top
  have hfinBD : Module.length R₂ (B ⧸ D) ≠ ⊤ := Module.length_ne_top
  have h1' : (Module.length R₂ (B ⧸ D)).toNat ≤ (Module.length R₁ C).toNat := by
    have h1c := h1
    rw [← ENat.natCast_toNat hfinC] at h1c
    exact ENat.toNat_le_of_le_natCast h1c
  have h2' : (Module.length R₂ D).toNat ≤ (Module.length R₁ (A ⧸ C)).toNat := by
    have h2c := h2
    rw [← ENat.natCast_toNat hfinAC] at h2c
    exact ENat.toNat_le_of_le_natCast h2c
  have hsum' := congrArg ENat.toNat (hsumB.symm.trans (hlenEq.trans hsumA))
  rw [ENat.toNat_add hfinD hfinBD, ENat.toNat_add hfinC hfinAC] at hsum'
  have hBD_eq : Module.length R₂ (B ⧸ D) = Module.length R₁ C := by
    have eq1 : (Module.length R₂ (B ⧸ D)).toNat = (Module.length R₁ C).toNat := by omega
    rw [← ENat.natCast_toNat hfinBD, ← ENat.natCast_toNat hfinC, eq1]
  obtain ⟨u, hubot, hutop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R₂ (B ⧸ D)
  let t := TauCeti.comapCompositionSeriesOfSurjective D.mkQ D.mkQ_surjective u
  obtain ⟨_, _, hle⟩ := chain_orthoRight_length_le hSimp₂ φ.flip t.length t rfl
  have e : (↥(orthoRight φ.flip t.head) ⧸
      Submodule.comap (orthoRight φ.flip t.head).subtype (orthoRight φ.flip t.last)) ≃ₗ[R₁]
      ↥(orthoRight φ.flip D) :=
    (Submodule.subquotientEquivOfEq (orthoRight φ.flip t.last) (orthoRight φ.flip t.head)
      ⊥ (orthoRight φ.flip D)
      (by simp [t, hutop, hφL])
      (by simp [t, hubot, Submodule.comap_bot, Submodule.ker_mkQ])).trans
      (Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype]))
  have hlen_le : Module.length R₁ (orthoRight φ.flip D) ≤ Module.length R₁ C := by
    rw [← e.length_eq, ← hBD_eq,
      ← Module.length_compositionSeries u hubot hutop,
      ← TauCeti.comapCompositionSeriesOfSurjective_length D.mkQ D.mkQ_surjective u]
    exact hle
  have hCle : C ≤ orthoRight φ.flip D := fun x hx y hy ↦ by
    change φ.flip y x = 0; rw [LinearMap.flip_apply]; exact hy x hx
  have hadd : Module.length R₁ (orthoRight φ.flip D) =
      Module.length R₁ C +
        Module.length R₁
          (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C) := by
    have h := Module.length_eq_add_of_exact
      (Submodule.comap (orthoRight φ.flip D).subtype C).subtype
      (Submodule.comap (orthoRight φ.flip D).subtype C).mkQ
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
    rwa [(Submodule.comapSubtypeEquivOfLe hCle).length_eq] at h
  have hfinQ : Module.length R₁
      (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C) ≠ ⊤ :=
    Module.length_ne_top
  have hq0 : Module.length R₁
      (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C) = 0 := by
    have hle0 : Module.length R₁ C + Module.length R₁
        (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C) ≤
        ↑(Module.length R₁ C).toNat := by
      rw [ENat.natCast_toNat hfinC]
      exact hadd ▸ hlen_le
    have h1 := ENat.toNat_le_of_le_natCast hle0
    rw [ENat.toNat_add hfinC hfinQ] at h1
    have hz : (Module.length R₁
        (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C)).toNat = 0 := by
      omega
    rw [← ENat.natCast_toNat hfinQ, hz]; rfl
  have _ : Subsingleton
      (↥(orthoRight φ.flip D) ⧸ Submodule.comap (orthoRight φ.flip D).subtype C) :=
    Module.length_eq_zero_iff.mp hq0
  exact le_antisymm (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim
    (Submodule.Quotient.mk (p := Submodule.comap (orthoRight φ.flip D).subtype C) ⟨x, hx⟩) 0)) hCle

end GenericPairingHelpers

section AndersonFuller

variable {R : Type u} {S : Type v} {U : Type w} {M : Type u₁} {N : Type u₂}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
  [SMulCommClass R Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]
  [Ring.IsSimpleDualBimodule R S U]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Sᵐᵒᵖ N]

/-- Under a nondegenerate pairing into a simple-dual bimodule `U`, finite length of the left
`R`-module `M` transfers to finite length (`IsNoetherian` and `IsArtinian`) of the paired right
`S`-module `N`. -/
theorem isNoetherian_and_isArtinian_of_nondegenerate [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) :
    IsNoetherian Sᵐᵒᵖ N ∧ IsArtinian Sᵐᵒᵖ N := by
  obtain ⟨s, hsbot, hstop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  obtain ⟨hN, hA, _⟩ := chain_orthoRight_length_le
    (fun X _ _ hX ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX)
    ϖ s.length s rfl
  let _ := hN
  let _ := hA
  have e : (↥(orthoRight ϖ s.head) ⧸
      Submodule.comap (orthoRight ϖ s.head).subtype (orthoRight ϖ s.last)) ≃ₗ[Sᵐᵒᵖ] N :=
    (Submodule.subquotientEquivOfEq (orthoRight ϖ s.last) (orthoRight ϖ s.head) ⊥ ⊤
      (by rw [hstop]; exact hϖ.rightOrthogonal_top) (by rw [hsbot, orthoRight_bot])).trans
      ((Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
        Submodule.topEquiv)
  exact ⟨isNoetherian_of_linearEquiv e, isArtinian_of_linearEquiv e⟩

/-- Under a nondegenerate pairing into a simple-dual bimodule `U`, a finite-length left
`R`-module `M` and its paired right `S`-module `N` have equal composition length:
`Module.length Sᵐᵒᵖ N = Module.length R M`. -/
theorem length_eq_of_isNondegenerate [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) :
    Module.length Sᵐᵒᵖ N = Module.length R M := by
  obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_nondegenerate ϖ hϖ
  obtain ⟨s, hsbot, hstop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  obtain ⟨_, _, hle₁⟩ := chain_orthoRight_length_le
    (fun X _ _ hX ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX)
    ϖ s.length s rfl
  have e₁ : (↥(orthoRight ϖ s.head) ⧸
      Submodule.comap (orthoRight ϖ s.head).subtype (orthoRight ϖ s.last)) ≃ₗ[Sᵐᵒᵖ] N :=
    (Submodule.subquotientEquivOfEq (orthoRight ϖ s.last) (orthoRight ϖ s.head) ⊥ ⊤
      (by rw [hstop]; exact hϖ.rightOrthogonal_top) (by rw [hsbot, orthoRight_bot])).trans
      ((Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
        Submodule.topEquiv)
  have hNM : Module.length Sᵐᵒᵖ N ≤ Module.length R M := by
    rw [← e₁.length_eq, ← Module.length_compositionSeries s hsbot hstop]
    exact hle₁
  obtain ⟨t, htbot, httop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian Sᵐᵒᵖ N
  obtain ⟨_, _, hle₂⟩ := chain_orthoRight_length_le
    (fun Y _ _ hY ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_right_any R S U hY)
    ϖ.flip t.length t rfl
  have e₂ : (↥(orthoRight ϖ.flip t.head) ⧸
      Submodule.comap (orthoRight ϖ.flip t.head).subtype (orthoRight ϖ.flip t.last)) ≃ₗ[R] M :=
    (Submodule.subquotientEquivOfEq (orthoRight ϖ.flip t.last) (orthoRight ϖ.flip t.head) ⊥ ⊤
      (by rw [httop]; exact hϖ.leftOrthogonal_top) (by rw [htbot, orthoRight_bot])).trans
      ((Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
        Submodule.topEquiv)
  have hMN : Module.length R M ≤ Module.length Sᵐᵒᵖ N := by
    rw [← e₂.length_eq, ← Module.length_compositionSeries t htbot httop]
    exact hle₂
  exact le_antisymm hNM hMN

/-- Double-orthogonal closure on left submodules (`^⊥(C^⊥) = C`) under a nondegenerate pairing
into a simple-dual bimodule when `M` has finite length. -/
theorem leftOrthogonal_rightOrthogonal [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (C : Submodule R M) :
    leftOrthogonal ϖ (rightOrthogonal ϖ C) = C := by
  obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_nondegenerate ϖ hϖ
  exact double_orthoRight_eq
    (fun X _ _ hX ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX)
    (fun Y _ _ hY ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_right_any R S U hY)
    ϖ hϖ.rightOrthogonal_top hϖ.leftOrthogonal_top (length_eq_of_isNondegenerate ϖ hϖ) C

/-- Double-orthogonal closure on right submodules (`(^⊥D)^⊥ = D`) under a nondegenerate pairing
into a simple-dual bimodule when `M` has finite length. -/
theorem rightOrthogonal_leftOrthogonal [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (D : Submodule Sᵐᵒᵖ N) :
    rightOrthogonal ϖ (leftOrthogonal ϖ D) = D := by
  obtain ⟨_, _⟩ := isNoetherian_and_isArtinian_of_nondegenerate ϖ hϖ
  exact double_orthoRight_eq
    (fun Y _ _ hY ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_right_any R S U hY)
    (fun X _ _ hX ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX)
    ϖ.flip hϖ.leftOrthogonal_top
    (by change orthoRight ϖ ⊤ = ⊥; exact hϖ.rightOrthogonal_top)
    (length_eq_of_isNondegenerate ϖ hϖ).symm D

/-- **Order anti-isomorphism** between `Submodule R M` and `Submodule Sᵐᵒᵖ N`. -/
@[expose] noncomputable def orthogonalOrderIso [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) :
    Submodule R M ≃o (Submodule Sᵐᵒᵖ N)ᵒᵈ where
  toFun C := OrderDual.toDual (rightOrthogonal ϖ C)
  invFun D := leftOrthogonal ϖ (OrderDual.ofDual D)
  left_inv := leftOrthogonal_rightOrthogonal ϖ hϖ
  right_inv D := OrderDual.toDual.injective
    (rightOrthogonal_leftOrthogonal ϖ hϖ (OrderDual.ofDual D))
  map_rel_iff' {C₁ C₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ rightOrthogonal_anti ϖ h⟩
    have h'' := leftOrthogonal_anti ϖ (show rightOrthogonal ϖ C₂ ≤ rightOrthogonal ϖ C₁ from h)
    rwa [leftOrthogonal_rightOrthogonal ϖ hϖ C₁,
      leftOrthogonal_rightOrthogonal ϖ hϖ C₂] at h''

theorem orthogonalOrderIso_def [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) :
    (orthogonalOrderIso ϖ hϖ : Submodule R M → (Submodule Sᵐᵒᵖ N)ᵒᵈ) =
      fun C ↦ OrderDual.toDual (rightOrthogonal ϖ C) := rfl

@[simp, grind =]
theorem orthogonalOrderIso_apply [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (C : Submodule R M) :
    orthogonalOrderIso ϖ hϖ C = OrderDual.toDual (rightOrthogonal ϖ C) := rfl

@[simp, grind =]
theorem orthogonalOrderIso_symm_apply [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (D : (Submodule Sᵐᵒᵖ N)ᵒᵈ) :
    (orthogonalOrderIso ϖ hϖ).symm D = leftOrthogonal ϖ (OrderDual.ofDual D) := rfl

theorem rightOrthogonal_inf [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (C₁ C₂ : Submodule R M) :
    rightOrthogonal ϖ (C₁ ⊓ C₂) = rightOrthogonal ϖ C₁ ⊔ rightOrthogonal ϖ C₂ :=
  OrderDual.toDual.injective ((orthogonalOrderIso ϖ hϖ).map_inf C₁ C₂)

theorem leftOrthogonal_inf [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (D₁ D₂ : Submodule Sᵐᵒᵖ N) :
    leftOrthogonal ϖ (D₁ ⊓ D₂) = leftOrthogonal ϖ D₁ ⊔ leftOrthogonal ϖ D₂ :=
  (orthogonalOrderIso ϖ hϖ).symm.map_sup (OrderDual.toDual D₁) (OrderDual.toDual D₂)

theorem rightOrthogonal_iInf [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ)
    {ι : Sort*} (C : ι → Submodule R M) :
    rightOrthogonal ϖ (⨅ i, C i) = ⨆ i, rightOrthogonal ϖ (C i) :=
  OrderDual.toDual.injective ((orthogonalOrderIso ϖ hϖ).map_iInf C)

theorem leftOrthogonal_iInf [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ)
    {ι : Sort*} (D : ι → Submodule Sᵐᵒᵖ N) :
    leftOrthogonal ϖ (⨅ i, D i) = ⨆ i, leftOrthogonal ϖ (D i) :=
  (orthogonalOrderIso ϖ hϖ).symm.map_iSup fun i ↦ OrderDual.toDual (D i)

end AndersonFuller

end Submodule

namespace Module

section OmegaLengthDuality

variable {R : Type u} {S : Type v} {U : Type w} {M : Type u₁} {N : Type u₂}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
  [SMulCommClass R Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]
  [Ring.IsSimpleDualBimodule R S U]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Sᵐᵒᵖ N]

private theorem rightOrthogonal_covBy_and_quotient_equiv
    [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ)
    (s : CompositionSeries (Submodule R M)) (hsbot : s.head = ⊥) (hstop : s.last = ⊤)
    (j : Fin s.length) :
    Submodule.rightOrthogonal ϖ (s j.succ) ⋖ Submodule.rightOrthogonal ϖ (s j.castSucc) ∧
      Nonempty
        ((↥(Submodule.rightOrthogonal ϖ (s j.castSucc)) ⧸
          Submodule.comap (Submodule.rightOrthogonal ϖ (s j.castSucc)).subtype
            (Submodule.rightOrthogonal ϖ (s j.succ))) ≃ₗ[Sᵐᵒᵖ]
          ((↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)) →ₗ[R] U)) := by
  have eFull : (↥(Submodule.orthoRight ϖ s.head) ⧸
      Submodule.comap (Submodule.orthoRight ϖ s.head).subtype
        (Submodule.orthoRight ϖ s.last)) ≃ₗ[Sᵐᵒᵖ] N :=
    (Submodule.subquotientEquivOfEq (Submodule.orthoRight ϖ s.last)
      (Submodule.orthoRight ϖ s.head) ⊥ ⊤
      (by rw [hstop]; exact hϖ.rightOrthogonal_top)
      (by rw [hsbot, Submodule.orthoRight_bot])).trans
      ((Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
        Submodule.topEquiv)
  have hlenFull : Module.length Sᵐᵒᵖ
      (↥(Submodule.orthoRight ϖ s.head) ⧸
        Submodule.comap (Submodule.orthoRight ϖ s.head).subtype
          (Submodule.orthoRight ϖ s.last)) = (s.length : ℕ∞) := by
    rw [eFull.length_eq, Submodule.length_eq_of_isNondegenerate ϖ hϖ,
      Module.length_compositionSeries s hsbot hstop]
  have hlen_j := Submodule.chain_orthoRight_step_length_eq_one
    (fun X _ _ hX ↦ Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U hX)
    ϖ s.length s rfl hlenFull j
  have hSimpQ : IsSimpleModule Sᵐᵒᵖ
      (↥(Submodule.rightOrthogonal ϖ (s j.castSucc)) ⧸
        Submodule.comap (Submodule.rightOrthogonal ϖ (s j.castSucc)).subtype
          (Submodule.rightOrthogonal ϖ (s j.succ))) :=
    Module.length_eq_one_iff.mp hlen_j
  have hcovQ : Submodule.rightOrthogonal ϖ (s j.succ) ⋖
      Submodule.rightOrthogonal ϖ (s j.castSucc) :=
    (covBy_iff_quot_is_simple (Submodule.rightOrthogonal_anti ϖ (s.step j).le)).mpr hSimpQ
  have _ : IsSimpleModule Sᵐᵒᵖ
      ((↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)) →ₗ[R] U) :=
    Ring.IsSimpleDualBimodule.isSimpleModule_hom_left_any R S U
      (TauCeti.isSimpleModule_subquotient s j)
  let ι := Submodule.orthoQuotientEmbed ϖ (s j.castSucc) (s j.succ)
  have hι := Submodule.orthoQuotientEmbed_injective ϖ (s j.castSucc) (s j.succ)
  have hne0 : ι ≠ 0 := by
    have _ : IsSimpleModule Sᵐᵒᵖ
        (↥(Submodule.orthoRight ϖ (s j.castSucc)) ⧸
          Submodule.comap (Submodule.orthoRight ϖ (s j.castSucc)).subtype
            (Submodule.orthoRight ϖ (s j.succ))) := hSimpQ
    have _ := IsSimpleModule.nontrivial Sᵐᵒᵖ
      (↥(Submodule.orthoRight ϖ (s j.castSucc)) ⧸
        Submodule.comap (Submodule.orthoRight ϖ (s j.castSucc)).subtype
          (Submodule.orthoRight ϖ (s j.succ)))
    obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(Submodule.orthoRight ϖ (s j.castSucc)) ⧸
      Submodule.comap (Submodule.orthoRight ϖ (s j.castSucc)).subtype
        (Submodule.orthoRight ϖ (s j.succ)))
    intro hzero
    apply hx0
    apply hι
    have hx' := congrArg (fun f ↦ f x) hzero
    simpa using hx'
  let _ : IsSimpleModule Sᵐᵒᵖ
      (↥(Submodule.orthoRight ϖ (s j.castSucc)) ⧸
        Submodule.comap (Submodule.orthoRight ϖ (s j.castSucc)).subtype
          (Submodule.orthoRight ϖ (s j.succ))) := hSimpQ
  exact ⟨hcovQ, ⟨LinearEquiv.ofBijective ι (LinearMap.bijective_of_ne_zero hne0)⟩⟩

/-- **Orthogonal $\Omega$-length duality (right-submodule form)**: under a nondegenerate pairing
`ϖ` into a simple-dual bimodule `U`, for every right submodule `D ≤ N` and every family `W` of
simple left `R`-modules,
`omegaLength Sᵐᵒᵖ D (fun i ↦ W i →ₗ[R] U) + omegaLength R ↥(Submodule.leftOrthogonal ϖ D) W`
`= omegaLength R M W`. -/
theorem omegaLength_add_omegaLength_leftOrthogonal [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (D : Submodule Sᵐᵒᵖ N)
    [IsNoetherian Sᵐᵒᵖ D] [IsArtinian Sᵐᵒᵖ D]
    {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ i, IsSimpleModule R (W i)) :
    omegaLength Sᵐᵒᵖ D (fun i ↦ W i →ₗ[R] U) +
        omegaLength R ↥(Submodule.leftOrthogonal ϖ D) W =
      omegaLength R M W := by
  obtain ⟨_, _⟩ := Submodule.isNoetherian_and_isArtinian_of_nondegenerate ϖ hϖ
  let C : Submodule R M := Submodule.leftOrthogonal ϖ D
  have hCD : Submodule.rightOrthogonal ϖ C = D := Submodule.rightOrthogonal_leftOrthogonal ϖ hϖ D
  obtain ⟨t₁, ht₁bot, ht₁top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R C
  obtain ⟨t₂, ht₂bot, ht₂top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R (M ⧸ C)
  let s₁ := TauCeti.mapCompositionSeriesOfInjective C.subtype C.injective_subtype t₁
  let s₂ := TauCeti.comapCompositionSeriesOfSurjective C.mkQ C.mkQ_surjective t₂
  have hs₁bot : s₁.head = ⊥ := by simp [s₁, ht₁bot]
  have hs₁top : s₁.last = C := by simp [s₁, ht₁top]
  have hs₂bot : s₂.head = C := by simp [s₂, ht₂bot]
  have hs₂top : s₂.last = ⊤ := by simp [s₂, ht₂top]
  have hconnect : s₁.last = s₂.head := hs₁top.trans hs₂bot.symm
  let s : CompositionSeries (Submodule R M) := s₁.smash s₂ hconnect
  have hstep_s₂ : ∀ k : Fin s₂.length,
      Submodule.rightOrthogonal ϖ (s₂ k.succ) ⋖ Submodule.rightOrthogonal ϖ (s₂ k.castSucc) ∧
        Nonempty
          ((↥(Submodule.rightOrthogonal ϖ (s₂ k.castSucc)) ⧸
            Submodule.comap (Submodule.rightOrthogonal ϖ (s₂ k.castSucc)).subtype
              (Submodule.rightOrthogonal ϖ (s₂ k.succ))) ≃ₗ[Sᵐᵒᵖ]
            ((↥(s₂ k.succ) ⧸ Submodule.comap (s₂ k.succ).subtype (s₂ k.castSucc)) →ₗ[R] U)) := by
    intro k
    have h1 := rightOrthogonal_covBy_and_quotient_equiv ϖ hϖ s
      (by simp [s, hs₁bot]) (by simp [s, hs₂top]) (k.natAdd s₁.length)
    change Submodule.rightOrthogonal ϖ (s (k.natAdd s₁.length).succ) ⋖
        Submodule.rightOrthogonal ϖ (s (k.natAdd s₁.length).castSucc) ∧
      Nonempty
        ((↥(Submodule.rightOrthogonal ϖ (s (k.natAdd s₁.length).castSucc)) ⧸
          Submodule.comap (Submodule.rightOrthogonal ϖ (s (k.natAdd s₁.length).castSucc)).subtype
            (Submodule.rightOrthogonal ϖ (s (k.natAdd s₁.length).succ))) ≃ₗ[Sᵐᵒᵖ]
          ((↥(s (k.natAdd s₁.length).succ) ⧸
            Submodule.comap (s (k.natAdd s₁.length).succ).subtype
              (s (k.natAdd s₁.length).castSucc)) →ₗ[R] U)) at h1
    have hcast : s (k.natAdd s₁.length).castSucc = s₂ k.castSucc :=
      RelSeries.smash_natAdd hconnect k
    have hsucc : s (k.natAdd s₁.length).succ = s₂ k.succ :=
      RelSeries.smash_succ_natAdd hconnect k
    rwa [hcast, hsucc] at h1
  let t₂' : CompositionSeries (Submodule Sᵐᵒᵖ N) :=
    { length := s₂.length
      toFun := fun k ↦ Submodule.rightOrthogonal ϖ (s₂ k.rev)
      step := fun k ↦ by
        have hcast : k.castSucc.rev = k.rev.succ := by ext; simp [Fin.val_rev]; omega
        have hsucc : k.succ.rev = k.rev.castSucc := by ext; simp [Fin.val_rev]
        rw [hcast, hsucc]
        exact (hstep_s₂ k.rev).1 }
  have ht₂'bot : t₂'.head = ⊥ := by
    change Submodule.rightOrthogonal ϖ (s₂ (0 : Fin (s₂.length + 1)).rev) = ⊥
    have hrev : (0 : Fin (s₂.length + 1)).rev = Fin.last s₂.length := by ext; simp
    rw [hrev]
    change Submodule.rightOrthogonal ϖ s₂.last = ⊥
    rw [hs₂top, hϖ.rightOrthogonal_top]
  have ht₂'last : t₂'.last = D := by
    change Submodule.rightOrthogonal ϖ (s₂ (Fin.last s₂.length).rev) = D
    have hrev : (Fin.last s₂.length).rev = 0 := by ext; simp
    rw [hrev]
    change Submodule.rightOrthogonal ϖ s₂.head = D
    rw [hs₂bot, hCD]
  have hs₂_ge : ∀ m : Fin (s₂.length + 1), C ≤ s₂ m := fun m x hx ↦ by
    rw [TauCeti.comapCompositionSeriesOfSurjective_apply C.mkQ C.mkQ_surjective t₂ m,
      Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx]
    exact Submodule.zero_mem _
  have ht₂'_le : ∀ k : Fin (t₂'.length + 1), t₂' k ≤ D := fun k ↦
    hCD ▸ Submodule.rightOrthogonal_anti ϖ (hs₂_ge k.rev)
  let t₂'' : CompositionSeries (Submodule Sᵐᵒᵖ D) :=
    { length := t₂'.length
      toFun := fun k ↦ (t₂' k).comap D.subtype
      step := fun k ↦ by
        have hmap_cast : ((t₂' k.castSucc).comap D.subtype).map D.subtype = t₂' k.castSucc :=
          Submodule.map_comap_eq_of_le (by simpa using ht₂'_le k.castSucc)
        have hmap_succ : ((t₂' k.succ).comap D.subtype).map D.subtype = t₂' k.succ :=
          Submodule.map_comap_eq_of_le (by simpa using ht₂'_le k.succ)
        have hle : (t₂' k.castSucc).comap D.subtype ≤ (t₂' k.succ).comap D.subtype :=
          Submodule.comap_mono (t₂'.step k).le
        have hne : (t₂' k.castSucc).comap D.subtype ≠ (t₂' k.succ).comap D.subtype := by
          intro heq
          have hmap := congrArg (Submodule.map D.subtype) heq
          rw [hmap_cast, hmap_succ] at hmap
          exact (t₂'.step k).ne hmap
        refine ⟨lt_of_le_of_ne hle hne, fun Z hAZ hZB ↦ ?_⟩
        have hmap_le₁ : t₂' k.castSucc ≤ Z.map D.subtype := by
          rw [← hmap_cast]
          exact Submodule.map_mono hAZ.le
        have hmap_le₂ : Z.map D.subtype ≤ t₂' k.succ := by
          rw [← hmap_succ]
          exact Submodule.map_mono hZB.le
        rcases (t₂'.step k).eq_or_eq hmap_le₁ hmap_le₂ with h1 | h2
        · have hc := congrArg (Submodule.comap D.subtype) h1
          rw [Submodule.comap_map_eq_of_injective D.injective_subtype] at hc
          exact hAZ.ne hc.symm
        · have hc := congrArg (Submodule.comap D.subtype) h2
          rw [Submodule.comap_map_eq_of_injective D.injective_subtype] at hc
          exact hZB.ne hc }
  have ht₂''bot : t₂''.head = ⊥ := by
    change (t₂'.head).comap D.subtype = ⊥
    rw [ht₂'bot, Submodule.comap_bot, Submodule.ker_subtype]
  have ht₂''top : t₂''.last = ⊤ := by
    change (t₂'.last).comap D.subtype = ⊤
    rw [ht₂'last, Submodule.comap_subtype_self]
  have ht₂''map :
      TauCeti.mapCompositionSeriesOfInjective D.subtype D.injective_subtype t₂'' = t₂' := by
    refine RelSeries.ext
      (TauCeti.mapCompositionSeriesOfInjective_length D.subtype D.injective_subtype t₂'')
      (funext fun k ↦ ?_)
    rw [Function.comp_apply, TauCeti.mapCompositionSeriesOfInjective_apply]
    change ((t₂' _).comap D.subtype).map D.subtype = t₂' _
    exact Submodule.map_comap_eq_of_le (by simpa using ht₂'_le _)
  have hfac_iff : ∀ (k : Fin t₂'.length) (i : ι),
      TauCeti.IsCompositionFactorAt t₂' k (W i →ₗ[R] U) ↔
        TauCeti.IsCompositionFactorAt s₂ k.rev (W i) := by
    intro k i
    have hcast : (k.castSucc : Fin (s₂.length + 1)).rev = k.rev.succ := by
      ext; simp [Fin.val_rev]; omega
    have hsucc : (k.succ : Fin (s₂.length + 1)).rev = k.rev.castSucc := by
      ext; simp [Fin.val_rev]
    obtain ⟨eQuot⟩ := (hstep_s₂ k.rev).2
    have eFactor :
        (↥(t₂' k.succ) ⧸ Submodule.comap (t₂' k.succ).subtype (t₂' k.castSucc)) ≃ₗ[Sᵐᵒᵖ]
          ((↥(s₂ k.rev.succ) ⧸
            Submodule.comap (s₂ k.rev.succ).subtype (s₂ k.rev.castSucc)) →ₗ[R] U) := by
      change (↥(Submodule.rightOrthogonal ϖ (s₂ k.succ.rev)) ⧸
          Submodule.comap (Submodule.rightOrthogonal ϖ (s₂ k.succ.rev)).subtype
            (Submodule.rightOrthogonal ϖ (s₂ k.castSucc.rev))) ≃ₗ[Sᵐᵒᵖ] _
      exact (Submodule.subquotientEquivOfEq _ _ _ _ (by rw [hcast]) (by rw [hsucc])).trans eQuot
    rw [TauCeti.isCompositionFactorAt_iff, TauCeti.isCompositionFactorAt_iff]
    refine ⟨fun ⟨g⟩ ↦ ?_,
      fun ⟨g⟩ ↦ ⟨eFactor.trans (LinearEquiv.homLeftCongr (S := S) (U := U) g)⟩⟩
    exact (Ring.IsSimpleDualBimodule.hom_left_congr_iff R S U
      (TauCeti.isSimpleModule_subquotient s₂ k.rev) (hW i)).mp ⟨eFactor.symm.trans g⟩
  have hcard_eq :
      Submodule.omegaCompositionLength t₂' (fun i ↦ W i →ₗ[R] U) =
        Submodule.omegaCompositionLength s₂ W := by
    rw [Submodule.omegaCompositionLength_def, Submodule.omegaCompositionLength_def]
    exact Nat.card_congr (Equiv.subtypeEquiv (Fin.revPerm : Fin t₂'.length ≃ Fin s₂.length)
      fun k ↦ exists_congr fun i ↦ hfac_iff k i)
  have hD_len : omegaLength Sᵐᵒᵖ D (fun i ↦ W i →ₗ[R] U) = omegaLength R (M ⧸ C) W := by
    calc omegaLength Sᵐᵒᵖ D (fun i ↦ W i →ₗ[R] U)
        = Submodule.omegaCompositionLength t₂'' (fun i ↦ W i →ₗ[R] U) :=
          (Submodule.omegaCompositionLength_eq_omegaLength t₂'' ht₂''bot ht₂''top _).symm
      _ = Submodule.omegaCompositionLength
            (TauCeti.mapCompositionSeriesOfInjective D.subtype D.injective_subtype t₂'') _ :=
          (Submodule.omegaCompositionLength_mapCompositionSeriesOfInjective
            D.subtype D.injective_subtype t₂'' _).symm
      _ = Submodule.omegaCompositionLength t₂' (fun i ↦ W i →ₗ[R] U) := by rw [ht₂''map]
      _ = Submodule.omegaCompositionLength s₂ W := hcard_eq
      _ = Submodule.omegaCompositionLength t₂ W :=
          Submodule.omegaCompositionLength_comapCompositionSeriesOfSurjective
            C.mkQ C.mkQ_surjective t₂ W
      _ = omegaLength R (M ⧸ C) W :=
          Submodule.omegaCompositionLength_eq_omegaLength t₂ ht₂bot ht₂top W
  rw [hD_len, add_comm]
  exact (omegaLength_eq_submodule_add_quotient C W).symm

/-- **Orthogonal $\Omega$-length duality (left-submodule form)**: under a nondegenerate pairing
`ϖ` into a simple-dual bimodule `U`, for every left submodule `C ≤ M` and every family `W` of
simple left `R`-modules,
`omegaLength Sᵐᵒᵖ ↥(Submodule.rightOrthogonal ϖ C) (fun i ↦ W i →ₗ[R] U) + omegaLength R ↥C W`
`= omegaLength R M W`. -/
theorem omegaLength_add_omegaLength_rightOrthogonal [IsNoetherian R M] [IsArtinian R M]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (hϖ : LinearMap.IsNondegenerate ϖ) (C : Submodule R M)
    [IsNoetherian Sᵐᵒᵖ ↥(Submodule.rightOrthogonal ϖ C)]
    [IsArtinian Sᵐᵒᵖ ↥(Submodule.rightOrthogonal ϖ C)]
    {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (hW : ∀ i, IsSimpleModule R (W i)) :
    omegaLength Sᵐᵒᵖ ↥(Submodule.rightOrthogonal ϖ C) (fun i ↦ W i →ₗ[R] U) +
        omegaLength R ↥C W =
      omegaLength R M W := by
  have h := omegaLength_add_omegaLength_leftOrthogonal ϖ hϖ (Submodule.rightOrthogonal ϖ C) W hW
  rwa [Submodule.leftOrthogonal_rightOrthogonal ϖ hϖ C] at h

end OmegaLengthDuality

end Module

/-! ### Product-pairing orthogonals of coordinate supports and uniform powers -/

namespace Submodule

section PiOrthogonals

variable {R : Type u} {S : Type v} {U : Type w} {M : Type u₁} {N : Type u₂}
  [Ring R] [Ring S] [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U] [SMulCommClass Sᵐᵒᵖ R U]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Sᵐᵒᵖ N]

theorem leftOrthogonal_piDotPairing_pi_bot {E : Type*} [Fintype E]
    {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U} (hϖ : LinearMap.IsNondegenerate ϖ) (I : Set E) :
    leftOrthogonal (LinearMap.piDotPairing ϖ)
        (Submodule.pi I (fun _ ↦ (⊥ : Submodule Sᵐᵒᵖ N))) =
      Submodule.pi Iᶜ (fun _ ↦ (⊥ : Submodule R M)) := by
  classical
  ext α
  simp only [mem_leftOrthogonal, Submodule.mem_pi, Submodule.mem_bot, Set.mem_compl_iff]
  refine ⟨fun h e he ↦ hϖ.eq_zero_of_forall_right fun y ↦ ?_, fun h β hβ ↦ ?_⟩
  · have hmem : ∀ i ∈ I, (Pi.single e y : E → N) i = 0 := fun i hi ↦ by
      simp [show i ≠ e from fun hEq ↦ he (hEq ▸ hi)]
    have hsum := h (Pi.single e y) hmem
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he'; exact absurd (Finset.mem_univ e) he'
  · rw [LinearMap.piDotPairing_apply]
    exact Finset.sum_eq_zero fun e _ ↦ by by_cases he : e ∈ I <;> simp [hβ, h, he]

theorem leftOrthogonal_piDotPairing_pi_compl_bot {E : Type*} [Fintype E]
    {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U} (hϖ : LinearMap.IsNondegenerate ϖ) (J : Set E) :
    leftOrthogonal (LinearMap.piDotPairing ϖ)
        (Submodule.pi Jᶜ (fun _ ↦ (⊥ : Submodule Sᵐᵒᵖ N))) =
      Submodule.pi J (fun _ ↦ (⊥ : Submodule R M)) := by
  simpa using leftOrthogonal_piDotPairing_pi_bot hϖ Jᶜ

theorem rightOrthogonal_piDotPairing_pi_bot {E : Type*} [Fintype E]
    {ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U} (hϖ : LinearMap.IsNondegenerate ϖ) (I : Set E) :
    rightOrthogonal (LinearMap.piDotPairing ϖ)
        (Submodule.pi I (fun _ ↦ (⊥ : Submodule R M))) =
      Submodule.pi Iᶜ (fun _ ↦ (⊥ : Submodule Sᵐᵒᵖ N)) := by
  classical
  ext β
  simp only [mem_rightOrthogonal, Submodule.mem_pi, Submodule.mem_bot, Set.mem_compl_iff]
  refine ⟨fun h e he ↦ hϖ.eq_zero_of_forall_left fun x ↦ ?_, fun h α hα ↦ ?_⟩
  · have hmem : ∀ i ∈ I, (Pi.single e x : E → M) i = 0 := fun i hi ↦ by
      simp [show i ≠ e from fun hEq ↦ he (hEq ▸ hi)]
    have hsum := h (Pi.single e x) hmem
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he'; exact absurd (Finset.mem_univ e) he'
  · rw [LinearMap.piDotPairing_apply]
    exact Finset.sum_eq_zero fun e _ ↦ by by_cases he : e ∈ I <;> simp [hα, h, he]

theorem leftOrthogonal_piDotPairing_pi_univ {E : Type*} [Fintype E]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (L : E → Submodule Sᵐᵒᵖ N) :
    leftOrthogonal (LinearMap.piDotPairing ϖ) (Submodule.pi Set.univ L) =
      Submodule.pi Set.univ (fun e ↦ leftOrthogonal ϖ (L e)) := by
  classical
  ext α
  simp only [mem_leftOrthogonal, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun h e y hy ↦ ?_, fun h β hβ ↦ ?_⟩
  · have hmem : ∀ i : E, (Pi.single e y : E → N) i ∈ L i := fun i ↦ by
      by_cases hi : i = e
      · subst hi; simpa using hy
      · simp [hi]
    have hsum := h (Pi.single e y) hmem
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he'; exact absurd (Finset.mem_univ e) he'
  · rw [LinearMap.piDotPairing_apply]
    exact Finset.sum_eq_zero fun e _ ↦ h e (β e) (hβ e)

theorem leftOrthogonal_piDotPairing_pi_univ_const {E : Type*} [Fintype E]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (L : Submodule Sᵐᵒᵖ N) :
    leftOrthogonal (LinearMap.piDotPairing ϖ) (Submodule.pi Set.univ (fun _ : E ↦ L)) =
      Submodule.pi Set.univ (fun _ : E ↦ leftOrthogonal ϖ L) :=
  leftOrthogonal_piDotPairing_pi_univ ϖ (fun _ ↦ L)

theorem rightOrthogonal_piDotPairing_pi_univ {E : Type*} [Fintype E]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (K : E → Submodule R M) :
    rightOrthogonal (LinearMap.piDotPairing ϖ) (Submodule.pi Set.univ K) =
      Submodule.pi Set.univ (fun e ↦ rightOrthogonal ϖ (K e)) := by
  classical
  ext β
  simp only [mem_rightOrthogonal, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun h e x hx ↦ ?_, fun h α hα ↦ ?_⟩
  · have hmem : ∀ i : E, (Pi.single e x : E → M) i ∈ K i := fun i ↦ by
      by_cases hi : i = e
      · subst hi; simpa using hx
      · simp [hi]
    have hsum := h (Pi.single e x) hmem
    rw [LinearMap.piDotPairing_apply, Finset.sum_eq_single e] at hsum
    · simpa using hsum
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro he'; exact absurd (Finset.mem_univ e) he'
  · rw [LinearMap.piDotPairing_apply]
    exact Finset.sum_eq_zero fun e _ ↦ h e (α e) (hα e)

theorem rightOrthogonal_piDotPairing_pi_univ_const {E : Type*} [Fintype E]
    (ϖ : M →ₗ[R] N →ₗ[Sᵐᵒᵖ] U) (K : Submodule R M) :
    rightOrthogonal (LinearMap.piDotPairing ϖ) (Submodule.pi Set.univ (fun _ : E ↦ K)) =
      Submodule.pi Set.univ (fun _ : E ↦ rightOrthogonal ϖ K) :=
  rightOrthogonal_piDotPairing_pi_univ ϖ (fun _ ↦ K)

end PiOrthogonals

/-! ### Concrete non-vacuity witnesses (`ZMod 4` and `Fin 3 → ZMod 2`) -/

section ConcreteWitnesses

/-- Non-vacuity witness on the nontrivial non-semisimple quasi-Frobenius ring `ZMod 4`. -/
example :
    ¬ IsSemisimpleRing (ZMod 4) ∧
      LinearMap.IsNondegenerate (LinearMap.mulPairing (ZMod 4)) ∧
      (let W : Unit → Type := fun _ ↦ ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}
       let C : Submodule (ZMod 4) (ZMod 4) := Ideal.span {(2 : ZMod 4)}
       Module.omegaLength (ZMod 4)ᵐᵒᵖ ↥(rightOrthogonal (LinearMap.mulPairing (ZMod 4)) C)
           (fun i ↦ W i →ₗ[ZMod 4] ZMod 4) +
         Module.omegaLength (ZMod 4) ↥C W =
       Module.omegaLength (ZMod 4) (ZMod 4) W) := by
  refine ⟨Ring.isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2,
    LinearMap.mulPairing_isNondegenerate (ZMod 4), ?_⟩
  intro W C
  exact Module.omegaLength_add_omegaLength_rightOrthogonal
    (LinearMap.mulPairing (ZMod 4)) (LinearMap.mulPairing_isNondegenerate (ZMod 4)) C W
    fun _ ↦ isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp Ring.isAtom_span_two_zmod_four.2)

/-- Non-vacuity witness on `(Fin 3 → ZMod 2)` with `LinearMap.piDotPairing`. -/
example :
    let ϖ := LinearMap.piDotPairing (E := Fin 3) (LinearMap.mulPairing (ZMod 2))
    let J : Finset (Fin 3) := {0, 1}
    let D : Submodule (ZMod 2)ᵐᵒᵖ (Fin 3 → ZMod 2) :=
      Submodule.pi (J : Set (Fin 3))ᶜ (fun _ ↦ (⊥ : Submodule (ZMod 2)ᵐᵒᵖ (ZMod 2)))
    let W : Unit → Type := fun _ ↦ ZMod 2
    LinearMap.IsNondegenerate ϖ ∧
      Module.omegaLength (ZMod 2)ᵐᵒᵖ ↥D (fun i ↦ W i →ₗ[ZMod 2] ZMod 2) = 2 ∧
      Module.omegaLength (ZMod 2) ↥(leftOrthogonal ϖ D) W = 1 ∧
      Module.omegaLength (ZMod 2)ᵐᵒᵖ ↥D (fun i ↦ W i →ₗ[ZMod 2] ZMod 2) +
        Module.omegaLength (ZMod 2) ↥(leftOrthogonal ϖ D) W = 3 := by
  intro ϖ J D W
  have hϖ : LinearMap.IsNondegenerate ϖ :=
    LinearMap.IsNondegenerate.piDotPairing (LinearMap.mulPairing_isNondegenerate (ZMod 2))
  have hSimpleZ2 : IsSimpleModule (ZMod 2) (ZMod 2) := by
    have _ : Nontrivial (Submodule (ZMod 2) (ZMod 2)) := ⟨⟨⊥, ⊤, fun h ↦ by
      have h01 : (1 : ZMod 2) = 0 := by
        simpa using congrArg (fun q : Submodule (ZMod 2) (ZMod 2) ↦ (1 : ZMod 2) ∈ q) h
      exact absurd h01 (by decide)⟩⟩
    rw [isSimpleModule_iff]
    exact ⟨fun p ↦ by
      by_cases h1 : (1 : ZMod 2) ∈ p
      · exact Or.inr (eq_top_iff.mpr fun x _ ↦ by simpa using p.smul_mem x h1)
      · left; ext x
        rcases eq_or_ne x 0 with rfl | hx
        · exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ p.zero_mem⟩
        · have hx1 : x = 1 := by revert x hx; decide
          subst hx1
          exact ⟨fun h ↦ absurd h h1, fun h ↦ by simp at h⟩⟩
  have hW : ∀ i : Unit, IsSimpleModule (ZMod 2) (W i) := fun _ ↦ hSimpleZ2
  have hz2 : Module.omegaLength (ZMod 2) (ZMod 2) W = 1 :=
    Module.omegaLength_eq_one_of_isSimpleModule W ⟨(), ⟨LinearEquiv.refl (ZMod 2) (ZMod 2)⟩⟩
  have hM : Module.omegaLength (ZMod 2) (Fin 3 → ZMod 2) W = 3 := by
    rw [Module.omegaLength_pi_const, hz2, Fintype.card_fin, mul_one]
  have hduality := Module.omegaLength_add_omegaLength_leftOrthogonal ϖ hϖ D W hW
  have hleft_eq : leftOrthogonal ϖ D =
      Submodule.pi ((Finset.univ \ J : Finset (Fin 3)) : Set (Fin 3))ᶜ
        (fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2))) := by
    rw [leftOrthogonal_piDotPairing_pi_compl_bot
      (LinearMap.mulPairing_isNondegenerate (ZMod 2)) (J : Set (Fin 3))]
    congr 1; ext e; simp
  have hleft_len : Module.omegaLength (ZMod 2) ↥(leftOrthogonal ϖ D) W = 1 := by
    rw [Module.omegaLength_eq_of_linearEquiv (LinearEquiv.ofEq _ _ hleft_eq) W,
      Module.omegaLength_pi_finset_compl_bot (R := ZMod 2) (M := ZMod 2) (Finset.univ \ J) W]
    have hcard : (Finset.univ \ J).card = 1 := by decide
    rw [hcard, hz2, one_mul]
  exact ⟨hϖ, by omega, hleft_len, by omega⟩

end ConcreteWitnesses

end Submodule

end PaperLib
