module

public import PaperLib.RingTheory.Gorenstein.ColonDuality
public import PaperLib.RingTheory.Gorenstein.DualizingBimodule
public import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein

import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension

/-!
# Gorenstein Algebras, Trace Pairings, and Gale–Coble Subspace Association

Building directly on `TauCeti.MatlisDual R R A`, `TauCeti.IsIwanagaGorenstein`, and
`PaperLib.RingTheory.Gorenstein.ColonDuality`, this module develops Gorenstein `R`-algebras
(`Algebra.IsGorenstein R A`), coinduced two-sided Iwanaga–Gorensteinness from dualizing bimodule
trivializations, Gorenstein trace forms (`Algebra.IsGorensteinTrace`) and perfect multiplication
pairings, Gale–Coble associated subspace duality (`Algebra.associatedSubspace`,
`Algebra.traceAssociatedSubspace`), and diagonal trace algebras (`Algebra.diagTrace`).

## Main declarations

- `Algebra.IsGorenstein`, `AlgEquiv.isGorenstein_iff`, `Algebra.isGorenstein_self`,
  `TauCeti.IsIwanagaGorenstein.of_projective_of_equiv_matlisDual`,
  `TauCeti.IsIwanagaGorenstein.of_finite_of_projective_of_equiv_matlisDual`,
  `Algebra.isGorenstein_of_finite_of_projective_of_equiv_matlisDual`,
  `Algebra.instIsGorensteinDualNumber`, `Algebra.not_isGorenstein_nat_fun`.
- `Algebra.gorensteinTraceLinearMap`, `Algebra.IsGorensteinTrace`, `Algebra.gorensteinTraceEquiv`,
  `Algebra.gorensteinPairing`, `Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing`,
  `AlgEquiv.isGorensteinTrace_iff`, `Algebra.baseChangeTrace`,
  `Algebra.IsGorensteinTrace.isIwanagaGorenstein`, `Algebra.IsGorensteinTrace.isGorenstein`.
- `Algebra.associatedSubspace`, `Algebra.associatedSubspaceEquivDualAnnihilator`,
  `Algebra.associatedSubspaceEquivQuotientDual`, `Algebra.quotientAssociatedSubspaceEquivDual`,
  `Algebra.traceAssociatedSubspace`, `Algebra.finrank_associatedSubspace`,
  `Algebra.associatedSubspace_involutive`, `Algebra.finrank_traceAssociatedSubspace`,
  `Algebra.traceAssociatedSubspace_traceAssociatedSubspace`, `Algebra.diagTrace`,
  `Algebra.isGorensteinTrace_diagTrace`, `Algebra.isGorensteinTrace_id`,
  `Algebra.not_isGorensteinTrace_zero`.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory Abelian MulOpposite TauCeti TauCeti.MatlisDual

/-! ### Gorenstein Algebras, Coinduced Self-Injective Dimension, and Witnesses -/

section CoinducedInjectiveDimension

universe u v

/-- If `R` is a commutative Iwanaga–Gorenstein ring and `A` is a two-sided Noetherian `R`-algebra
that is projective over `R` and admits left `A`-linear and right `A`-linear (`Aᵐᵒᵖ`-linear)
isomorphisms with `MatlisDual R R A`, then `A` is two-sided Iwanaga–Gorenstein. -/
theorem TauCeti.IsIwanagaGorenstein.of_projective_of_equiv_matlisDual {R : Type u} {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] [TauCeti.IsIwanagaGorenstein R]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ] [Module.Projective R A]
    (eLeft : A ≃ₗ[A] MatlisDual R R A) (eRight : A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A) :
    TauCeti.IsIwanagaGorenstein A := by
  obtain ⟨n, _⟩ := TauCeti.IsIwanagaGorenstein.exists_hasInjectiveDimensionLE (A := R)
  have hLeft := TauCeti.MatlisDual.hasInjectiveDimensionLE (R := R) (A := A) R n
  have hRight := TauCeti.MatlisDual.hasInjectiveDimensionLE_op (R := R) (A := A) R n
  exact
    { isNoetherianRing := inferInstance
      isNoetherianRing_op := inferInstance
      exists_hasInjectiveDimensionLE :=
        ⟨n, (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv eLeft n).mpr hLeft⟩
      exists_hasInjectiveDimensionLE_op :=
        ⟨n, (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv eRight n).mpr hRight⟩ }

/-- If `R` is a commutative Iwanaga–Gorenstein ring and `A` is a finitely generated projective
`R`-algebra admitting left `A`-linear and right `A`-linear (`Aᵐᵒᵖ`-linear) isomorphisms with
`MatlisDual R R A`, then `A` is two-sided Iwanaga–Gorenstein. -/
theorem TauCeti.IsIwanagaGorenstein.of_finite_of_projective_of_equiv_matlisDual
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] [TauCeti.IsIwanagaGorenstein R]
    [Module.Finite R A] [Module.Projective R A]
    (eLeft : A ≃ₗ[A] MatlisDual R R A) (eRight : A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A) :
    TauCeti.IsIwanagaGorenstein A := by
  have : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  have : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv R (M := A))
  have : IsNoetherianRing Aᵐᵒᵖ := isNoetherian_of_tower R inferInstance
  exact TauCeti.IsIwanagaGorenstein.of_projective_of_equiv_matlisDual eLeft eRight

end CoinducedInjectiveDimension

namespace Algebra

section GorensteinAlgebra

/-- An associative unital `R`-algebra `A` over a commutative ring `R` is a *Gorenstein `R`-algebra*
if `A` is finitely generated and projective as an `R`-module and, for every prime ideal `p` of `R`,
the localized ring `Localization.AtPrime p ⊗[R] A` is two-sided Iwanaga–Gorenstein. -/
class IsGorenstein (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : Prop where
  /-- A Gorenstein `R`-algebra is finitely generated as an `R`-module. -/
  finite : Module.Finite R A
  /-- A Gorenstein `R`-algebra is projective as an `R`-module. -/
  projective : Module.Projective R A
  /-- Every prime localization `Localization.AtPrime p ⊗[R] A` is two-sided Iwanaga–Gorenstein. -/
  isIwanagaGorenstein_localization (p : Ideal R) [p.IsPrime] :
    TauCeti.IsIwanagaGorenstein (Localization.AtPrime p ⊗[R] A)

attribute [instance] IsGorenstein.finite IsGorenstein.projective
  IsGorenstein.isIwanagaGorenstein_localization

/-- Unfolding characterization of `Algebra.IsGorenstein R A`. -/
@[grind =]
theorem isGorenstein_iff_forall_prime (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    IsGorenstein R A ↔
      Module.Finite R A ∧ Module.Projective R A ∧
        ∀ (p : Ideal R) [p.IsPrime],
          TauCeti.IsIwanagaGorenstein (Localization.AtPrime p ⊗[R] A) :=
  ⟨fun h ↦ ⟨h.finite, h.projective, fun p _ ↦ h.isIwanagaGorenstein_localization p⟩,
   fun ⟨hfin, hproj, hloc⟩ ↦ ⟨hfin, hproj, fun p _ ↦ hloc p⟩⟩

/-- When `Module.Finite R A` and `Module.Projective R A` are already available, `IsGorenstein R A`
reduces to Iwanaga–Gorensteinness of every prime localization `Localization.AtPrime p ⊗[R] A`. -/
theorem isGorenstein_iff_of_finite_of_projective (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A] :
    IsGorenstein R A ↔
      ∀ (p : Ideal R) [p.IsPrime],
        TauCeti.IsIwanagaGorenstein (Localization.AtPrime p ⊗[R] A) :=
  (isGorenstein_iff_forall_prime R A).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Transport of `Algebra.IsGorenstein` along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem IsGorenstein.of_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] [IsGorenstein R A] (e : A ≃ₐ[R] B) :
    IsGorenstein R B where
  finite := Module.Finite.equiv e.toLinearEquiv
  projective := Module.Projective.of_equiv e.toLinearEquiv
  isIwanagaGorenstein_localization p _ :=
    (Algebra.TensorProduct.congr
      (AlgEquiv.refl : Localization.AtPrime p ≃ₐ[R] Localization.AtPrime p)
      e).toRingEquiv.isIwanagaGorenstein

/-- Being a Gorenstein `R`-algebra is invariant under `R`-algebra isomorphism. -/
theorem _root_.AlgEquiv.isGorenstein_iff {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    IsGorenstein R A ↔ IsGorenstein R B :=
  ⟨fun _ ↦ IsGorenstein.of_algEquiv e, fun _ ↦ IsGorenstein.of_algEquiv e.symm⟩

/-- Every commutative Iwanaga–Gorenstein ring `R` is a Gorenstein `R`-algebra over itself. -/
instance isGorenstein_self (R : Type*) [CommRing R] [TauCeti.IsIwanagaGorenstein R] :
    IsGorenstein R R where
  finite := inferInstance
  projective := inferInstance
  isIwanagaGorenstein_localization p _ :=
    (Algebra.TensorProduct.rid R (Localization.AtPrime p)
      (Localization.AtPrime p)).toRingEquiv.symm.isIwanagaGorenstein

/-- Over a field `K`, every finite-dimensional `K`-algebra `B` that is two-sided Iwanaga–Gorenstein
is a Gorenstein `K`-algebra. -/
theorem isGorenstein_of_field (K B : Type*) [Field K] [Ring B] [Algebra K B]
    [Module.Finite K B] [TauCeti.IsIwanagaGorenstein B] :
    IsGorenstein K B where
  finite := inferInstance
  projective := inferInstance
  isIwanagaGorenstein_localization p _ := by
    have hUnits : p.primeCompl ≤ IsUnit.submonoid K := fun y hy ↦
      (IsUnit.mem_submonoid_iff (a := y)).mpr (Ne.isUnit fun h0 ↦ hy (h0 ▸ p.zero_mem))
    let eLoc : K ≃ₐ[K] Localization.AtPrime p := IsLocalization.atUnits K p.primeCompl hUnits
    let eTensor := (Algebra.TensorProduct.congr eLoc (AlgEquiv.refl : B ≃ₐ[K] B)).toRingEquiv
    exact ((Algebra.TensorProduct.lid K B).toRingEquiv.symm.trans eTensor).isIwanagaGorenstein

/-- Scalar extension of a left `A`-linear dualizing trivialization `A ≃ₗ[A] MatlisDual R R A` along
any commutative `R`-algebra `S` produces `S ⊗[R] A ≃ₗ[S ⊗[R] A] MatlisDual S S (S ⊗[R] A)`. -/
private noncomputable def dualizingTrivBaseChangeLeftEquiv {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] (S : Type*) [CommRing S] [Algebra R S]
    (eLeft : A ≃ₗ[A] MatlisDual R R A) :
    (S ⊗[R] A) ≃ₗ[S ⊗[R] A] MatlisDual S S (S ⊗[R] A) := by
  let eS : (S ⊗[R] A) ≃ₗ[S] MatlisDual S S (S ⊗[R] A) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (eLeft.restrictScalars R)).trans (dualizingBaseChangeEquiv S)
  have hsmul : ∀ x, eS x = x • eS 1 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [eS, LinearEquiv.trans_apply, Algebra.TensorProduct.one_def,
        TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
        LinearEquiv.restrictScalars_apply, dualizingBaseChangeEquiv_apply,
        dualizingBaseChangeHom_smul_left, mul_one, ← map_smul, smul_eq_mul]
    | add _ _ hx hy => rw [map_add, add_smul, hx, hy]
  exact
    { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv
      map_add' := eS.map_add
      map_smul' := fun x y ↦ by
        rw [RingHom.id_apply, smul_eq_mul, hsmul (x * y), hsmul y, mul_smul] }

/-- Scalar extension of a right `A`-linear (`Aᵐᵒᵖ`-linear) dualizing trivialization
`A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A` along any commutative `R`-algebra `S` produces
`S ⊗[R] A ≃ₗ[(S ⊗[R] A)ᵐᵒᵖ] MatlisDual S S (S ⊗[R] A)`. -/
private noncomputable def dualizingTrivBaseChangeRightEquiv {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] (S : Type*) [CommRing S] [Algebra R S]
    (eRight : A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A) :
    (S ⊗[R] A) ≃ₗ[(S ⊗[R] A)ᵐᵒᵖ] MatlisDual S S (S ⊗[R] A) := by
  let eS : (S ⊗[R] A) ≃ₗ[S] MatlisDual S S (S ⊗[R] A) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (eRight.restrictScalars R)).trans (dualizingBaseChangeEquiv S)
  have hsmul : ∀ x, eS x = op x • eS 1 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [eS, LinearEquiv.trans_apply, Algebra.TensorProduct.one_def,
        TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
        LinearEquiv.restrictScalars_apply, dualizingBaseChangeEquiv_apply,
        dualizingBaseChangeHom_smul_right, mul_one, ← map_smul, op_smul_eq_mul, one_mul]
    | add _ _ hx hy => rw [map_add, MulOpposite.op_add, add_smul, hx, hy]
  exact
    { toFun := eS, invFun := eS.symm, left_inv := eS.left_inv, right_inv := eS.right_inv
      map_add' := eS.map_add
      map_smul' := fun b y ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective b
        rw [RingHom.id_apply, op_smul_eq_mul, hsmul (y * x), hsmul y, MulOpposite.op_mul,
          mul_smul] }

/-- If `R` is a commutative Iwanaga–Gorenstein ring and `A` is a finitely generated projective
`R`-algebra admitting left `A`-linear and right `A`-linear (`Aᵐᵒᵖ`-linear) isomorphisms with
`MatlisDual R R A`, then `A` is a Gorenstein `R`-algebra. -/
theorem isGorenstein_of_finite_of_projective_of_equiv_matlisDual {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] [TauCeti.IsIwanagaGorenstein R]
    [Module.Finite R A] [Module.Projective R A]
    (eLeft : A ≃ₗ[A] MatlisDual R R A) (eRight : A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A) :
    IsGorenstein R A where
  finite := inferInstance
  projective := inferInstance
  isIwanagaGorenstein_localization p _ :=
    TauCeti.IsIwanagaGorenstein.of_finite_of_projective_of_equiv_matlisDual
      (dualizingTrivBaseChangeLeftEquiv (Localization.AtPrime p) eLeft)
      (dualizingTrivBaseChangeRightEquiv (Localization.AtPrime p) eRight)

end GorensteinAlgebra

end Algebra

section GorensteinAlgebraWitnesses

namespace DualNumber

/-- Over any field `K`, the ring of dual numbers `DualNumber K` is Iwanaga–Gorenstein. -/
instance instIsIwanagaGorenstein (K : Type*) [Field K] :
    TauCeti.IsIwanagaGorenstein (DualNumber K) :=
  (DualNumber.isGorensteinArtin K).isIwanagaGorenstein

end DualNumber

namespace Algebra

/-- Over any field `K`, the dual-number algebra `DualNumber K` is a Gorenstein `K`-algebra. -/
instance instIsGorensteinDualNumber (K : Type*) [Field K] :
    Algebra.IsGorenstein K (DualNumber K) :=
  Algebra.isGorenstein_of_field K (DualNumber K)

end Algebra

/-- Non-trivial positive witness: over any field `K`, `DualNumber K` is a nontrivial Gorenstein
`K`-algebra that is not a field. -/
theorem Algebra.exists_isGorenstein_not_isField (K : Type*) [Field K] :
    Algebra.IsGorenstein K (DualNumber K) ∧ ¬ IsField (DualNumber K) :=
  ⟨inferInstance, DualNumber.not_isField⟩

/-- Over any nontrivial commutative ring `R`, the infinite product `ℕ → R` is not a finitely
generated `R`-module. -/
theorem Module.not_finite_nat_fun (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ → R) := by
  intro _
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let k := R ⧸ m
  let _ : Field k := @Ideal.Quotient.field R _ m hm
  let π : (ℕ → R) →ₗ[R] (ℕ → k) :=
    { toFun := fun f n ↦ Ideal.Quotient.mk m (f n)
      map_add' := fun _ _ ↦ by ext n; simp
      map_smul' := fun _ _ ↦ by ext n; simp [Algebra.smul_def] }
  have hSurj : Function.Surjective π := fun g ↦ by
    choose f hf using fun n ↦ Ideal.Quotient.mk_surjective (g n)
    exact ⟨f, funext hf⟩
  have : Module.Finite R (ℕ → k) := Module.Finite.of_surjective π hSurj
  have : Module.Finite k (ℕ → k) := Module.Finite.of_restrictScalars_finite R k (ℕ → k)
  have : IsNoetherian k (ℕ → k) := isNoetherian_of_isNoetherianRing_of_finite k (ℕ → k)
  have : Finite ℕ := (Pi.linearIndependent_single_one ℕ k).finite_of_isNoetherian
  exact not_finite ℕ

/-- Negative `[Nontrivial R]` witness: over any nontrivial commutative ring `R`, the infinite
product algebra `ℕ → R` is not a Gorenstein `R`-algebra. -/
theorem Algebra.not_isGorenstein_nat_fun (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Algebra.IsGorenstein R (ℕ → R) :=
  fun h ↦ Module.not_finite_nat_fun R h.finite

end GorensteinAlgebraWitnesses

/-! ### Gorenstein Trace Forms and Perfect Multiplication Pairings -/

namespace Algebra

section GorensteinTrace

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- For an `R`-linear functional `τ : A →ₗ[R] R` on a commutative `R`-algebra `A`, the induced
`A`-linear map `A →ₗ[A] MatlisDual R R A` sending `a` to `a • τ` (`b ↦ τ (a * b)`). -/
def gorensteinTraceLinearMap (τ : A →ₗ[R] R) : A →ₗ[A] MatlisDual R R A where
  toFun a := a • (equivLinearMap R R A).symm τ
  map_add' a₁ a₂ := add_smul a₁ a₂ ((equivLinearMap R R A).symm τ)
  map_smul' a₁ a₂ := mul_smul a₁ a₂ ((equivLinearMap R R A).symm τ)

/-- Definitional characterization of `gorensteinTraceLinearMap τ a`. -/
theorem gorensteinTraceLinearMap_def (τ : A →ₗ[R] R) (a : A) :
    gorensteinTraceLinearMap τ a = a • (equivLinearMap R R A).symm τ := rfl

/-- Evaluation of `gorensteinTraceLinearMap τ a` at `b : A` equals `τ (a * b)`. -/
@[simp, grind =] theorem gorensteinTraceLinearMap_apply (τ : A →ₗ[R] R) (a b : A) :
    equivLinearMap R R A (gorensteinTraceLinearMap τ a) b = τ (a * b) := by
  simp [gorensteinTraceLinearMap, mul_comm]

/-- An `R`-linear functional `τ : A →ₗ[R] R` on a commutative `R`-algebra `A` is a *Gorenstein
trace* if `gorensteinTraceLinearMap τ : A →ₗ[A] MatlisDual R R A` is bijective. -/
def IsGorensteinTrace (τ : A →ₗ[R] R) : Prop :=
  Function.Bijective (gorensteinTraceLinearMap τ)

/-- Definitional characterization of `Algebra.IsGorensteinTrace τ`. -/
@[simp, grind =] theorem isGorensteinTrace_iff (τ : A →ₗ[R] R) :
    IsGorensteinTrace τ ↔ Function.Bijective (gorensteinTraceLinearMap τ) := Iff.rfl

/-- Under a Gorenstein trace `τ`, `gorensteinTraceLinearMap τ` upgrades to an `A`-linear
isomorphism `A ≃ₗ[A] MatlisDual R R A`. -/
noncomputable def gorensteinTraceEquiv {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    A ≃ₗ[A] MatlisDual R R A :=
  LinearEquiv.ofBijective (gorensteinTraceLinearMap τ) hτ

/-- The underlying `A`-linear map of `gorensteinTraceEquiv hτ` is `gorensteinTraceLinearMap τ`. -/
theorem gorensteinTraceEquiv_def {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    (gorensteinTraceEquiv hτ).toLinearMap = gorensteinTraceLinearMap τ := rfl

/-- Evaluation of `gorensteinTraceEquiv hτ a` at `b : A` equals `τ (a * b)`. -/
@[simp, grind =]
theorem gorensteinTraceEquiv_apply {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) (a b : A) :
    equivLinearMap R R A (gorensteinTraceEquiv hτ a) b = τ (a * b) :=
  gorensteinTraceLinearMap_apply τ a b

/-- `gorensteinTraceEquiv hτ` sends `1 : A` to `τ` viewed in `MatlisDual R R A`. -/
@[simp, grind =] theorem gorensteinTraceEquiv_one {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    gorensteinTraceEquiv hτ 1 = (equivLinearMap R R A).symm τ := by ext b; simp

/-- Action of `(gorensteinTraceEquiv hτ).symm ω` on `(equivLinearMap R R A).symm τ` recovers `ω`.
-/
@[simp, grind =] theorem gorensteinTraceEquiv_symm_smul {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ)
    (ω : MatlisDual R R A) :
    (gorensteinTraceEquiv hτ).symm ω • (equivLinearMap R R A).symm τ = ω :=
  (gorensteinTraceEquiv hτ).apply_symm_apply ω

/-- Symmetric `R`-bilinear multiplication pairing `A →ₗ[R] (A →ₗ[R] R)` associated to
`τ : A →ₗ[R] R`, sending `(a, b)` to `τ (a * b)`. -/
def gorensteinPairing (τ : A →ₗ[R] R) : A →ₗ[R] (A →ₗ[R] R) :=
  (equivLinearMap R R A).toLinearMap.comp ((gorensteinTraceLinearMap τ).restrictScalars R)

/-- Definitional characterization of `gorensteinPairing τ`. -/
theorem gorensteinPairing_def (τ : A →ₗ[R] R) :
    gorensteinPairing τ =
      (equivLinearMap R R A).toLinearMap.comp ((gorensteinTraceLinearMap τ).restrictScalars R) :=
  rfl

/-- Evaluation of `gorensteinPairing τ` at `a, b : A` equals `τ (a * b)`. -/
@[simp, grind =] theorem gorensteinPairing_apply (τ : A →ₗ[R] R) (a b : A) :
    gorensteinPairing τ a b = τ (a * b) := by simp [gorensteinPairing]

/-- Symmetry of the multiplication trace pairing `gorensteinPairing τ`. -/
theorem gorensteinPairing_comm (τ : A →ₗ[R] R) (a b : A) :
    gorensteinPairing τ a b = gorensteinPairing τ b a := by simp [mul_comm]

/-- `τ : A →ₗ[R] R` is a Gorenstein trace if and only if its multiplication pairing
`gorensteinPairing τ : A →ₗ[R] (A →ₗ[R] R)` is bijective. -/
theorem isGorensteinTrace_iff_bijective_gorensteinPairing (τ : A →ₗ[R] R) :
    IsGorensteinTrace τ ↔ Function.Bijective (gorensteinPairing τ) :=
  ((equivLinearMap R R A).bijective.of_comp_iff' (gorensteinTraceLinearMap τ)).symm

/-- Under a Gorenstein trace `τ`, the multiplication pairing induces an `R`-linear isomorphism
`A ≃ₗ[R] (A →ₗ[R] R)`. -/
noncomputable def gorensteinPairingEquiv {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    A ≃ₗ[R] (A →ₗ[R] R) :=
  ((gorensteinTraceEquiv hτ).restrictScalars R).trans (equivLinearMap R R A)

/-- The underlying `R`-linear map of `gorensteinPairingEquiv hτ` is `gorensteinPairing τ`. -/
theorem gorensteinPairingEquiv_def {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    (gorensteinPairingEquiv hτ).toLinearMap = gorensteinPairing τ := rfl

/-- Evaluation of `gorensteinPairingEquiv hτ` at `a, b : A` equals `τ (a * b)`. -/
@[simp, grind =]
theorem gorensteinPairingEquiv_apply {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) (a b : A) :
    gorensteinPairingEquiv hτ a b = τ (a * b) := by simp [gorensteinPairingEquiv]

/-- The inverse of `gorensteinPairingEquiv hτ` acts via `(gorensteinTraceEquiv hτ).symm` and
`(equivLinearMap R R A).symm`. -/
@[simp, grind =]
theorem gorensteinPairingEquiv_symm_apply {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ)
    (f : A →ₗ[R] R) :
    (gorensteinPairingEquiv hτ).symm f =
      (gorensteinTraceEquiv hτ).symm ((equivLinearMap R R A).symm f) := rfl

/-- Pulling back a Gorenstein trace along an `R`-algebra isomorphism preserves Gorenstein traces. -/
theorem _root_.AlgEquiv.isGorensteinTrace_comp {B : Type*} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) {τ : B →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    IsGorensteinTrace (τ.comp e.toLinearMap) := by
  rw [isGorensteinTrace_iff_bijective_gorensteinPairing] at hτ ⊢
  refine ⟨fun a₁ a₂ h ↦ e.injective (hτ.1 ?_), fun φ ↦ ?_⟩
  · ext b; simpa [gorensteinPairing_apply, map_mul] using DFunLike.congr_fun h (e.symm b)
  · obtain ⟨b, hb⟩ := hτ.2 (φ.comp e.symm.toLinearMap)
    exact ⟨e.symm b, LinearMap.ext fun a ↦ by
      simpa [gorensteinPairing_apply, map_mul] using DFunLike.congr_fun hb (e a)⟩

/-- Pulling back along an `R`-algebra isomorphism `e : A ≃ₐ[R] B` preserves and reflects
Gorenstein traces. -/
theorem _root_.AlgEquiv.isGorensteinTrace_iff {B : Type*} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (τ : B →ₗ[R] R) :
    IsGorensteinTrace (τ.comp e.toLinearMap) ↔ IsGorensteinTrace τ :=
  ⟨fun h ↦ by
    have hcomp : (τ.comp e.toLinearMap).comp e.symm.toLinearMap = τ := by ext b; simp
    exact hcomp ▸ e.symm.isGorensteinTrace_comp h,
   e.isGorensteinTrace_comp⟩

/-- Scalar extension `(S ⊗[R] A) →ₗ[S] S` of `τ : A →ₗ[R] R` along a commutative `R`-algebra `S`. -/
noncomputable def baseChangeTrace (S : Type*) [CommRing S] [Algebra R S] (τ : A →ₗ[R] R) :
    (S ⊗[R] A) →ₗ[S] S :=
  (Algebra.TensorProduct.rid R S S).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) τ)

/-- Definitional characterization of `baseChangeTrace S τ`. -/
theorem baseChangeTrace_def (S : Type*) [CommRing S] [Algebra R S] (τ : A →ₗ[R] R) :
    baseChangeTrace S τ =
      (Algebra.TensorProduct.rid R S S).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) τ) := rfl

/-- Evaluation of `baseChangeTrace S τ` on a pure tensor `s ⊗ₜ[R] a`. -/
@[simp, grind =] theorem baseChangeTrace_tmul (S : Type*) [CommRing S] [Algebra R S] (τ : A →ₗ[R] R)
    (s : S) (a : A) :
    baseChangeTrace S τ (s ⊗ₜ[R] a) = s * algebraMap R S (τ a) := by
  simp [baseChangeTrace, Algebra.smul_def, mul_comm]

/-- For a finitely generated projective commutative `R`-algebra `A`, scalar extension along any
commutative `R`-algebra `S` preserves Gorenstein traces. -/
theorem isGorensteinTrace_baseChange [Module.Finite R A] [Module.Projective R A]
    (S : Type*) [CommRing S] [Algebra R S] {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    IsGorensteinTrace (baseChangeTrace S τ) := by
  rw [isGorensteinTrace_iff_bijective_gorensteinPairing]
  let e₁ : (S ⊗[R] A) ≃ₗ[S] (S ⊗[R] MatlisDual R R A) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      ((gorensteinTraceEquiv hτ).restrictScalars R)
  let e : (S ⊗[R] A) ≃ₗ[S] ((S ⊗[R] A) →ₗ[S] S) :=
    (e₁.trans (dualizingBaseChangeEquiv S)).trans (equivLinearMap S S (S ⊗[R] A))
  have heq : gorensteinPairing (baseChangeTrace S τ) = e.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun s₁ a₁ ↦
      TensorProduct.AlgebraTensorModule.ext fun s₂ a₂ ↦ by
        simp [e, e₁, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  exact heq ▸ e.bijective

private noncomputable def commRightEquivOfLeftEquiv (e : A ≃ₗ[A] MatlisDual R R A) :
    A ≃ₗ[Aᵐᵒᵖ] MatlisDual R R A where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' b a := by
    ext x
    rw [RingHom.id_apply, smul_eq_mul_unop, mul_comm a b.unop, ← smul_eq_mul, e.map_smul,
      MatlisDual.smul_algebra_apply, MatlisDual.smul_op_apply, smul_eq_mul, mul_comm]

/-- A finitely generated projective commutative `R`-algebra `A` admitting a Gorenstein trace
`τ : A →ₗ[R] R` over a commutative Iwanaga–Gorenstein ring `R` is itself Iwanaga–Gorenstein. -/
theorem IsGorensteinTrace.isIwanagaGorenstein [TauCeti.IsIwanagaGorenstein R]
    [Module.Finite R A] [Module.Projective R A] {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    TauCeti.IsIwanagaGorenstein A :=
  TauCeti.IsIwanagaGorenstein.of_finite_of_projective_of_equiv_matlisDual
    (gorensteinTraceEquiv hτ) (commRightEquivOfLeftEquiv (gorensteinTraceEquiv hτ))

/-- A finitely generated projective commutative `R`-algebra `A` admitting a Gorenstein trace
`τ : A →ₗ[R] R` over a commutative Iwanaga–Gorenstein ring `R` is a Gorenstein `R`-algebra. -/
theorem IsGorensteinTrace.isGorenstein [TauCeti.IsIwanagaGorenstein R]
    [Module.Finite R A] [Module.Projective R A] {τ : A →ₗ[R] R} (hτ : IsGorensteinTrace τ) :
    IsGorenstein R A :=
  isGorenstein_of_finite_of_projective_of_equiv_matlisDual
    (gorensteinTraceEquiv hτ) (commRightEquivOfLeftEquiv (gorensteinTraceEquiv hτ))

end GorensteinTrace

/-! ### Gale–Coble Associated Subspace Duality -/

section GaleCobleAssociation

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

variable (R A L) in
/-- Evaluation pairing `L →ₗ[R] (L →ₗ[A] MatlisDual R R A) →ₗ[R] R` sending `(s, ψ)` to `ψ s 1`
via the tensor–Hom adjunction `TauCeti.MatlisDual.homAdjEquiv`. -/
def dualizingEvalPairing : L →ₗ[R] (L →ₗ[A] MatlisDual R R A) →ₗ[R] R :=
  (homAdjEquiv R R A L).toLinearMap.flip

variable (R A L) in
/-- Definitional characterization of `dualizingEvalPairing R A L`. -/
theorem dualizingEvalPairing_def :
    dualizingEvalPairing R A L = (homAdjEquiv R R A L).toLinearMap.flip := rfl

/-- Evaluation of `dualizingEvalPairing R A L` at `s : L` and `ψ : L →ₗ[A] MatlisDual R R A`. -/
@[simp, grind =] theorem dualizingEvalPairing_apply (s : L) (ψ : L →ₗ[A] MatlisDual R R A) :
    dualizingEvalPairing R A L s ψ = equivLinearMap R R A (ψ s) 1 := rfl

variable (A) in
/-- Gale–Coble *associated submodule* `V^⊥ ≤ (L →ₗ[A] MatlisDual R R A)` of an `R`-submodule
`V ≤ L`, pulled back from `V.dualAnnihilator` along `TauCeti.MatlisDual.homAdjEquiv`. -/
def associatedSubspace (V : Submodule R L) : Submodule R (L →ₗ[A] MatlisDual R R A) :=
  V.dualAnnihilator.comap (homAdjEquiv R R A L).toLinearMap

variable (A) in
/-- Definitional characterization of `associatedSubspace A V`. -/
theorem associatedSubspace_def (V : Submodule R L) :
    associatedSubspace A V = V.dualAnnihilator.comap (homAdjEquiv R R A L).toLinearMap := rfl

/-- Membership criterion for `associatedSubspace A V`: `ψ` annihilates `(v ↦ ψ v 1)` on `V`. -/
@[grind =]
theorem mem_associatedSubspace_iff {V : Submodule R L} {ψ : L →ₗ[A] MatlisDual R R A} :
    ψ ∈ associatedSubspace A V ↔ ∀ v ∈ V, equivLinearMap R R A (ψ v) 1 = 0 := by
  rw [associatedSubspace, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  simp only [LinearEquiv.coe_toLinearMap, homAdjEquiv_apply]

/-- The associated submodule of `⊥` is `⊤`. -/
@[simp, grind =]
theorem associatedSubspace_bot : associatedSubspace A (⊥ : Submodule R L) = ⊤ := by
  ext ψ; simp [mem_associatedSubspace_iff]

/-- The associated submodule of `⊤` is `⊥`. -/
@[simp, grind =] theorem associatedSubspace_top : associatedSubspace A (⊤ : Submodule R L) = ⊥ := by
  ext ψ
  rw [mem_associatedSubspace_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ (homAdjEquiv R R A L).injective (LinearMap.ext fun s ↦ by
    simpa using h s Submodule.mem_top), by rintro rfl _ _; simp⟩

/-- `associatedSubspace A` reverses inclusion of `R`-submodules of `L`. -/
theorem associatedSubspace_antitone : Antitone (associatedSubspace (R := R) (L := L) A) :=
  fun _ _ hV _ hψ ↦ mem_associatedSubspace_iff.mpr fun v hv ↦
    mem_associatedSubspace_iff.mp hψ v (hV hv)

variable (A) in
/-- Canonical `R`-linear isomorphism `associatedSubspace A V ≃ₗ[R] V.dualAnnihilator` induced by
`TauCeti.MatlisDual.homAdjEquiv`. -/
def associatedSubspaceEquivDualAnnihilator (V : Submodule R L) :
    associatedSubspace A V ≃ₗ[R] V.dualAnnihilator where
  toFun ψ := ⟨homAdjEquiv R R A L ψ.val, ψ.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r ψ := Subtype.ext (map_smul _ r ψ.val)
  invFun φ := ⟨(homAdjEquiv R R A L).symm φ.val, by
    rw [associatedSubspace, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      (homAdjEquiv R R A L).apply_symm_apply]
    exact φ.property⟩
  left_inv ψ := Subtype.ext ((homAdjEquiv R R A L).symm_apply_apply ψ.val)
  right_inv φ := Subtype.ext ((homAdjEquiv R R A L).apply_symm_apply φ.val)

/-- The underlying linear map of `associatedSubspaceEquivDualAnnihilator A V ψ` is
`homAdjEquiv R R A L ψ.1`. -/
@[simp, grind =] theorem associatedSubspaceEquivDualAnnihilator_apply_val (V : Submodule R L)
    (ψ : associatedSubspace A V) :
    (associatedSubspaceEquivDualAnnihilator A V ψ).val = homAdjEquiv R R A L ψ.val := rfl

/-- The underlying `A`-linear map of `(associatedSubspaceEquivDualAnnihilator A V).symm φ` is
`(homAdjEquiv R R A L).symm φ.1`. -/
@[simp, grind =] theorem associatedSubspaceEquivDualAnnihilator_symm_apply_val (V : Submodule R L)
    (φ : V.dualAnnihilator) :
    ((associatedSubspaceEquivDualAnnihilator A V).symm φ).val =
      (homAdjEquiv R R A L).symm φ.val := rfl

variable (A) in
/-- Canonical `R`-linear isomorphism `associatedSubspace A V ≃ₗ[R] ((L ⧸ V) →ₗ[R] R)`. -/
def associatedSubspaceEquivQuotientDual (V : Submodule R L) :
    associatedSubspace A V ≃ₗ[R] ((L ⧸ V) →ₗ[R] R) :=
  (associatedSubspaceEquivDualAnnihilator A V).trans (Submodule.dualQuotEquivDualAnnihilator V).symm

variable (A) in
/-- Definitional characterization of `associatedSubspaceEquivQuotientDual A V`. -/
theorem associatedSubspaceEquivQuotientDual_def (V : Submodule R L) :
    associatedSubspaceEquivQuotientDual A V =
      (associatedSubspaceEquivDualAnnihilator A V).trans
        (Submodule.dualQuotEquivDualAnnihilator V).symm := rfl

/-- Evaluation of `associatedSubspaceEquivQuotientDual A V ψ` on a coset
`Submodule.Quotient.mk s`. -/
@[simp, grind =] theorem associatedSubspaceEquivQuotientDual_apply_mk (V : Submodule R L)
    (ψ : associatedSubspace A V) (s : L) :
    associatedSubspaceEquivQuotientDual A V ψ (Submodule.Quotient.mk s) =
      equivLinearMap R R A (ψ.val s) 1 := by
  rw [associatedSubspaceEquivQuotientDual_def, LinearEquiv.trans_apply,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  rfl

/-- The underlying `A`-linear map of `(associatedSubspaceEquivQuotientDual A V).symm φ` is
`(homAdjEquiv R R A L).symm (φ.comp V.mkQ)`. -/
@[simp, grind =] theorem associatedSubspaceEquivQuotientDual_symm_apply_val (V : Submodule R L)
    (φ : (L ⧸ V) →ₗ[R] R) :
    ((associatedSubspaceEquivQuotientDual A V).symm φ).val =
      (homAdjEquiv R R A L).symm (φ.comp V.mkQ) := by
  ext s a
  simp only [associatedSubspaceEquivQuotientDual_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, associatedSubspaceEquivDualAnnihilator_symm_apply_val,
    homAdjEquiv_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
  exact Submodule.dualQuotEquivDualAnnihilator_apply V φ (a • s)

variable (A) in
/-- When `L ⧸ V` is finite free over `R`, `associatedSubspace A V` has `R`-finrank equal to
`Module.finrank R (L ⧸ V)`. -/
theorem finrank_associatedSubspace_of_free_quotient (V : Submodule R L)
    [Module.Free R (L ⧸ V)] [Module.Finite R (L ⧸ V)] :
    Module.finrank R (associatedSubspace A V) = Module.finrank R (L ⧸ V) := by
  rw [(associatedSubspaceEquivQuotientDual A V).finrank_eq]
  exact (Module.Free.chooseBasis R (L ⧸ V)).toDualEquiv.symm.finrank_eq

variable (A) in
/-- Restriction map `(L →ₗ[A] MatlisDual R R A) →ₗ[R] (V →ₗ[R] R)` sending `ψ` to
`v ↦ equivLinearMap R R A (ψ v.1) 1`. -/
def associatedRestriction (V : Submodule R L) :
    (L →ₗ[A] MatlisDual R R A) →ₗ[R] (V →ₗ[R] R) :=
  V.dualRestrict.comp (homAdjEquiv R R A L).toLinearMap

variable (A) in
/-- Definitional characterization of `associatedRestriction A V`. -/
theorem associatedRestriction_def (V : Submodule R L) :
    associatedRestriction A V = V.dualRestrict.comp (homAdjEquiv R R A L).toLinearMap := rfl

/-- Evaluation of `associatedRestriction A V ψ` at `v : V` equals `ψ v.1 1`. -/
@[simp, grind =] theorem associatedRestriction_apply (V : Submodule R L)
    (ψ : L →ₗ[A] MatlisDual R R A) (v : V) :
    associatedRestriction A V ψ v = equivLinearMap R R A (ψ v.val) 1 := by
  simp [associatedRestriction]

/-- The kernel of `associatedRestriction A V` is `associatedSubspace A V`. -/
theorem ker_associatedRestriction (V : Submodule R L) :
    LinearMap.ker (associatedRestriction A V) = associatedSubspace A V := by
  ext ψ
  rw [LinearMap.mem_ker, mem_associatedSubspace_iff]
  exact ⟨fun h v hv ↦ by simpa [associatedRestriction_apply] using DFunLike.congr_fun h ⟨v, hv⟩,
    fun h ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ by simpa [associatedRestriction_apply] using h v hv⟩

/-- Given an `R`-linear retraction `π : L →ₗ[R] V` of `V.subtype`, `associatedRestriction A V` is
surjective. -/
theorem surjective_associatedRestriction (V : Submodule R L) (π : L →ₗ[R] V)
    (hπ : ∀ v : V, π v.val = v) :
    Function.Surjective (associatedRestriction A V) := fun φ ↦
  ⟨(homAdjEquiv R R A L).symm (φ.comp π), LinearMap.ext fun v ↦ by simp [hπ v]⟩

variable (A) in
/-- Given an `R`-linear retraction `π : L →ₗ[R] V` (`∀ v : V, π v.1 = v`), restriction induces
`((L →ₗ[A] MatlisDual R R A) ⧸ associatedSubspace A V) ≃ₗ[R] (V →ₗ[R] R)`. -/
noncomputable def quotientAssociatedSubspaceEquivDual (V : Submodule R L) (π : L →ₗ[R] V)
    (hπ : ∀ v : V, π v.val = v) :
    ((L →ₗ[A] MatlisDual R R A) ⧸ associatedSubspace A V) ≃ₗ[R] (V →ₗ[R] R) :=
  (Submodule.quotEquivOfEq _ _ (ker_associatedRestriction V)).symm.trans
    ((associatedRestriction A V).quotKerEquivOfSurjective (surjective_associatedRestriction V π hπ))

variable (A) in
/-- Definitional characterization of `quotientAssociatedSubspaceEquivDual A V π hπ`. -/
theorem quotientAssociatedSubspaceEquivDual_def (V : Submodule R L) (π : L →ₗ[R] V)
    (hπ : ∀ v : V, π v.val = v) :
    quotientAssociatedSubspaceEquivDual A V π hπ =
      (Submodule.quotEquivOfEq _ _ (ker_associatedRestriction V)).symm.trans
        ((associatedRestriction A V).quotKerEquivOfSurjective
          (surjective_associatedRestriction V π hπ)) := rfl

/-- Evaluation of `quotientAssociatedSubspaceEquivDual A V π hπ` on a coset `mk ψ` at `v : V`. -/
@[simp, grind =]
theorem quotientAssociatedSubspaceEquivDual_apply_mk (V : Submodule R L) (π : L →ₗ[R] V)
    (hπ : ∀ v : V, π v.val = v) (ψ : L →ₗ[A] MatlisDual R R A) (v : V) :
    quotientAssociatedSubspaceEquivDual A V π hπ (Submodule.Quotient.mk ψ) v =
      equivLinearMap R R A (ψ v.val) 1 := rfl

/-- Action of `(quotientAssociatedSubspaceEquivDual A V π hπ).symm` on `φ : V →ₗ[R] R`. -/
@[simp, grind =]
theorem quotientAssociatedSubspaceEquivDual_symm_apply (V : Submodule R L) (π : L →ₗ[R] V)
    (hπ : ∀ v : V, π v.val = v) (φ : V →ₗ[R] R) :
    (quotientAssociatedSubspaceEquivDual A V π hπ).symm φ =
      Submodule.Quotient.mk ((homAdjEquiv R R A L).symm (φ.comp π)) :=
  (quotientAssociatedSubspaceEquivDual A V π hπ).injective (LinearMap.ext fun v ↦ by simp [hπ v])

/-- Trace-associated submodule `V^⊥_τ = {b ∈ A | ∀ v ∈ V, τ (v * b) = 0}` inside `A` for an
`R`-linear functional `τ : A →ₗ[R] R` and an `R`-submodule `V ≤ A`. -/
def traceAssociatedSubspace (τ : A →ₗ[R] R) (V : Submodule R A) : Submodule R A where
  carrier := {b : A | ∀ v ∈ V, τ (v * b) = 0}
  add_mem' hb₁ hb₂ v hv := by rw [mul_add, map_add, hb₁ v hv, hb₂ v hv, add_zero]
  zero_mem' v _ := by rw [mul_zero, map_zero]
  smul_mem' r b hb v hv := by rw [mul_smul_comm, LinearMap.map_smul, hb v hv, smul_zero]

/-- Membership criterion for `traceAssociatedSubspace τ V`. -/
@[grind =]
theorem mem_traceAssociatedSubspace_iff {τ : A →ₗ[R] R} {V : Submodule R A} {b : A} :
    b ∈ traceAssociatedSubspace τ V ↔ ∀ v ∈ V, τ (v * b) = 0 := Iff.rfl

/-- The trace-associated submodule of `⊥` is `⊤`. -/
@[simp, grind =] theorem traceAssociatedSubspace_bot (τ : A →ₗ[R] R) :
    traceAssociatedSubspace τ (⊥ : Submodule R A) = ⊤ := by
  ext b; simp [mem_traceAssociatedSubspace_iff]

/-- `traceAssociatedSubspace τ` reverses inclusion of `R`-submodules of `A`. -/
theorem traceAssociatedSubspace_antitone (τ : A →ₗ[R] R) : Antitone (traceAssociatedSubspace τ) :=
  fun _ _ hV _ hb v hv ↦ hb v (hV hv)

/-- Under a Gorenstein trace `τ`, `traceAssociatedSubspace τ V` is `R`-linearly isomorphic to
`V.dualAnnihilator` via `gorensteinPairingEquiv hτ`. -/
noncomputable def traceAssociatedSubspaceEquivDualAnnihilator {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) :
    traceAssociatedSubspace τ V ≃ₗ[R] V.dualAnnihilator where
  toFun b := ⟨gorensteinPairingEquiv hτ b.val,
    (Submodule.mem_dualAnnihilator (gorensteinPairingEquiv hτ b.val)).mpr fun v hv ↦ by
      rw [gorensteinPairingEquiv_apply, mul_comm]; exact b.property v hv⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r b := Subtype.ext (map_smul _ r b.val)
  invFun φ := ⟨(gorensteinPairingEquiv hτ).symm φ.val, fun v hv ↦ by
    have h := (Submodule.mem_dualAnnihilator φ.val).mp φ.property v hv
    rwa [← (gorensteinPairingEquiv hτ).apply_symm_apply φ.val, gorensteinPairingEquiv_apply,
      mul_comm] at h⟩
  left_inv b := Subtype.ext ((gorensteinPairingEquiv hτ).symm_apply_apply b.val)
  right_inv φ := Subtype.ext ((gorensteinPairingEquiv hτ).apply_symm_apply φ.val)

/-- The underlying dual functional of `traceAssociatedSubspaceEquivDualAnnihilator hτ V b` is
`gorensteinPairingEquiv hτ b.1`. -/
@[simp, grind =] theorem traceAssociatedSubspaceEquivDualAnnihilator_apply_val {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) (b : traceAssociatedSubspace τ V) :
    (traceAssociatedSubspaceEquivDualAnnihilator hτ V b).val =
        gorensteinPairingEquiv hτ b.val := rfl

/-- The underlying element of `(traceAssociatedSubspaceEquivDualAnnihilator hτ V).symm φ` is
`(gorensteinPairingEquiv hτ).symm φ.1`. -/
@[simp, grind =] theorem traceAssociatedSubspaceEquivDualAnnihilator_symm_apply_val {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) (φ : V.dualAnnihilator) :
    ((traceAssociatedSubspaceEquivDualAnnihilator hτ V).symm φ).val =
      (gorensteinPairingEquiv hτ).symm φ.val := rfl

/-- Under a Gorenstein trace `τ`, `traceAssociatedSubspace τ V` is `R`-linearly isomorphic to
`associatedSubspace A V`. -/
noncomputable def traceAssociatedSubspaceEquivAssociatedSubspace {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) :
    traceAssociatedSubspace τ V ≃ₗ[R] associatedSubspace A V :=
  (traceAssociatedSubspaceEquivDualAnnihilator hτ V).trans
    (associatedSubspaceEquivDualAnnihilator A V).symm

/-- Definitional characterization of `traceAssociatedSubspaceEquivAssociatedSubspace hτ V`. -/
theorem traceAssociatedSubspaceEquivAssociatedSubspace_def {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) :
    traceAssociatedSubspaceEquivAssociatedSubspace hτ V =
      (traceAssociatedSubspaceEquivDualAnnihilator hτ V).trans
        (associatedSubspaceEquivDualAnnihilator A V).symm := rfl

/-- The underlying `A`-linear map of `traceAssociatedSubspaceEquivAssociatedSubspace hτ V b` is
`(homAdjEquiv R R A A).symm (gorensteinPairingEquiv hτ b.1)`. -/
@[simp, grind =] theorem traceAssociatedSubspaceEquivAssociatedSubspace_apply_val {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) (b : traceAssociatedSubspace τ V) :
    (traceAssociatedSubspaceEquivAssociatedSubspace hτ V b).val =
      (homAdjEquiv R R A A).symm (gorensteinPairingEquiv hτ b.val) := rfl

/-- The underlying element of `(traceAssociatedSubspaceEquivAssociatedSubspace hτ V).symm ψ` is
`(gorensteinPairingEquiv hτ).symm (homAdjEquiv R R A A ψ.1)`. -/
@[simp, grind =]
theorem traceAssociatedSubspaceEquivAssociatedSubspace_symm_apply_val {τ : A →ₗ[R] R}
    (hτ : IsGorensteinTrace τ) (V : Submodule R A) (ψ : associatedSubspace A V) :
    ((traceAssociatedSubspaceEquivAssociatedSubspace hτ V).symm ψ).val =
      (gorensteinPairingEquiv hτ).symm (homAdjEquiv R R A A ψ.val) := rfl

/-- For any `R`-linear map `f : W →ₗ[R] A`, the trace-associated submodule of `LinearMap.range f`
equals `LinearMap.ker (f.dualMap.comp (gorensteinPairing τ))`. -/
theorem traceAssociatedSubspace_eq_ker_transpose {W : Type*} [AddCommGroup W] [Module R W]
    (τ : A →ₗ[R] R) (f : W →ₗ[R] A) :
    traceAssociatedSubspace τ (LinearMap.range f) =
      LinearMap.ker (f.dualMap.comp (gorensteinPairing τ)) := by
  ext b
  simp only [mem_traceAssociatedSubspace_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.dualMap_apply,
    LinearMap.ext_iff, LinearMap.zero_apply, gorensteinPairing_apply]
  exact forall_congr' fun _ ↦ by rw [mul_comm]

end GaleCobleAssociation

section GaleCobleOverField

variable {K B M : Type*} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]

/-- Over a field `K`, `associatedSubspace B V` is finite-dimensional whenever `M` is. -/
theorem finiteDimensional_associatedSubspace [FiniteDimensional K M] (V : Submodule K M) :
    FiniteDimensional K (associatedSubspace B V) :=
  Module.Finite.equiv (associatedSubspaceEquivDualAnnihilator B V).symm

attribute [local instance] finiteDimensional_associatedSubspace

variable (B) in
/-- Over a field `K` with `FiniteDimensional K M`, `dim_K V^⊥ = dim_K M - dim_K V` for every
`K`-subspace `V ≤ M`. -/
theorem finrank_associatedSubspace [FiniteDimensional K M] (V : Submodule K M) :
    Module.finrank K (associatedSubspace B V) = Module.finrank K M - Module.finrank K V := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [(associatedSubspaceEquivDualAnnihilator B V).finrank_eq]; omega

variable (K B M) in
/-- Over a field `K`, `M →ₗ[B] MatlisDual K K B` is finite-dimensional whenever `M` is. -/
theorem finiteDimensional_homMatlisDual [FiniteDimensional K M] :
    FiniteDimensional K (M →ₗ[B] MatlisDual K K B) :=
  Module.Finite.equiv (homAdjEquiv K K B M).symm

attribute [local instance] finiteDimensional_homMatlisDual

variable (B) in
/-- Over a field `K` with `FiniteDimensional K M`, the quotient `(M →ₗ[B] MatlisDual K K B) ⧸ V^⊥`
has dimension `Module.finrank K V`. -/
theorem finrank_quotient_associatedSubspace [FiniteDimensional K M] (V : Submodule K M) :
    Module.finrank K ((M →ₗ[B] MatlisDual K K B) ⧸ associatedSubspace B V) =
      Module.finrank K V := by
  have h1 := Submodule.finrank_quotient_add_finrank (associatedSubspace B V)
  have h2 : Module.finrank K (M →ₗ[B] MatlisDual K K B) = Module.finrank K M := by
    rw [(homAdjEquiv K K B M).finrank_eq, Subspace.dual_finrank_eq]
  have h3 := finrank_associatedSubspace B V
  have h4 := Submodule.finrank_le V
  omega

variable (B) in
/-- Double-orthogonal involution for `associatedSubspace` over a field `K`: pulling back the dual
annihilator of `associatedSubspace B V` along `dualizingEvalPairing K B M` recovers `V`. -/
theorem associatedSubspace_involutive (V : Submodule K M) :
    (associatedSubspace B V).dualAnnihilator.comap (dualizingEvalPairing K B M) = V := by
  ext m
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator, dualizingEvalPairing_apply]
  have hV : m ∈ V ↔ ∀ φ ∈ V.dualAnnihilator, φ m = 0 := by
    rw [← Submodule.mem_dualCoannihilator, Subspace.dualAnnihilator_dualCoannihilator_eq]
  rw [hV]
  refine ⟨fun hm φ hφ ↦ ?_, fun hm ψ hψ ↦ hm (homAdjEquiv K K B M ψ) hψ⟩
  have hψ : (homAdjEquiv K K B M).symm φ ∈ associatedSubspace B V := by
    rw [associatedSubspace, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      (homAdjEquiv K K B M).apply_symm_apply]
    exact hφ
  simpa using hm _ hψ

/-- Over a field `K` with `FiniteDimensional K B` and a Gorenstein trace `τ : B →ₗ[K] K`, every
`K`-subspace `V ≤ B` satisfies `dim_K V^⊥_τ = dim_K B - dim_K V`. -/
theorem finrank_traceAssociatedSubspace [FiniteDimensional K B] {τ : B →ₗ[K] K}
    (hτ : IsGorensteinTrace τ) (V : Submodule K B) :
    Module.finrank K (traceAssociatedSubspace τ V) =
      Module.finrank K B - Module.finrank K V := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [(traceAssociatedSubspaceEquivDualAnnihilator hτ V).finrank_eq]; omega

/-- Over a field `K` with `FiniteDimensional K B` and a Gorenstein trace `τ : B →ₗ[K] K`, every
`K`-subspace `V ≤ B` satisfies the double-orthogonal identity `(V^⊥_τ)^⊥_τ = V`. -/
theorem traceAssociatedSubspace_traceAssociatedSubspace [FiniteDimensional K B] {τ : B →ₗ[K] K}
    (hτ : IsGorensteinTrace τ) (V : Submodule K B) :
    traceAssociatedSubspace τ (traceAssociatedSubspace τ V) = V := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv w hw; rw [mul_comm]; exact hw v hv
  · rw [finrank_traceAssociatedSubspace hτ, finrank_traceAssociatedSubspace hτ]
    exact (Nat.sub_sub_self (Submodule.finrank_le V)).symm

end GaleCobleOverField

/-! ### Diagonal Trace Algebras and Non-Vacuity Witnesses -/

section DiagonalGorensteinAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

variable (R ι) in
/-- Coordinate-sum functional `τ(a) = ∑ i : ι, a i` on the finite product `R`-algebra `ι → R`. -/
def diagTrace : (ι → R) →ₗ[R] R where
  toFun a := ∑ i : ι, a i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Evaluation of `diagTrace R ι` on `a : ι → R` returns `∑ i : ι, a i`. -/
@[simp, grind =] theorem diagTrace_apply (a : ι → R) : diagTrace R ι a = ∑ i : ι, a i := rfl

/-- On `ι → R`, the multiplication pairing of `diagTrace R ι` is the standard dot product
`(a, b) ↦ ∑ i : ι, a i * b i`. -/
@[grind =] theorem gorensteinPairing_diagTrace_apply (a b : ι → R) :
    gorensteinPairing (diagTrace R ι) a b = ∑ i : ι, a i * b i := by simp

variable (R ι) in
/-- For any finite index type `ι` and commutative ring `R`, the coordinate-sum functional
`diagTrace R ι` is a Gorenstein trace on the diagonal `R`-algebra `ι → R`. -/
theorem isGorensteinTrace_diagTrace : IsGorensteinTrace (diagTrace R ι) := by
  classical
  rw [isGorensteinTrace_iff_bijective_gorensteinPairing]
  refine ⟨fun a₁ a₂ h ↦ funext fun i ↦ by
      simpa [gorensteinPairing_diagTrace_apply, Pi.single_apply] using
        DFunLike.congr_fun h (Pi.single i 1),
    fun φ ↦ ⟨fun i ↦ φ (Pi.single i 1), LinearMap.ext fun b ↦ ?_⟩⟩
  have hb : b = ∑ i : ι, b i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [hb, map_sum]
  simp [mul_comm]

variable (R) in
/-- On any commutative ring `R` viewed as an `R`-algebra over itself, the identity map
`LinearMap.id : R →ₗ[R] R` is a Gorenstein trace. -/
theorem isGorensteinTrace_id : IsGorensteinTrace (LinearMap.id : R →ₗ[R] R) := by
  rw [isGorensteinTrace_iff_bijective_gorensteinPairing]
  have heq : gorensteinPairing (LinearMap.id : R →ₗ[R] R) =
      (LinearMap.ringLmapEquivSelf R R R).symm.toLinearMap := by ext; simp
  exact heq ▸ (LinearMap.ringLmapEquivSelf R R R).symm.bijective

variable (R) in
/-- Negative `[Nontrivial R]` witness: on any nontrivial commutative ring `R`, the zero functional
`0 : R →ₗ[R] R` is not a Gorenstein trace. -/
theorem not_isGorensteinTrace_zero [Nontrivial R] : ¬ IsGorensteinTrace (0 : R →ₗ[R] R) :=
  fun h ↦ one_ne_zero (h.1 (by ext; simp))

end DiagonalGorensteinAlgebra

end Algebra

end
