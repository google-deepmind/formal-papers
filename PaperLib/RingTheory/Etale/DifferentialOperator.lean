module

public import PaperLib.RingTheory.DifferentialOperator.Basic
public import TauCeti.RingTheory.Derivation.FormallyEtale

import PaperLib.RingTheory.Etale.Infinitesimal

/-!
# Grothendieck Differential Operators along Unramified and Étale Algebras

Let $R \to A \to B$ be a scalar tower of commutative rings and let $M, N$ be $B$-modules with
compatible $A$- and $R$-actions. Building on `TauCeti.smulCommutator`,
`TauCeti.differentialOperators`, `Derivation.extendOfFormallyEtale`,
`DifferentialOperator.zeroEquiv`, and `Algebra.FormallyEtale.surjectiveLift`, this module proves
order collapse along formally unramified algebras and bijective extension of $m$-th order
differential operators along formally étale algebras without finiteness or Noetherian hypotheses:

* compatible left module structures `DifferentialOperator.instModuleDifferentialOperators` on
  `differentialOperators R B M N m`, `DifferentialOperator.zeroLinearEquiv`, and the $A$-linear
  tower restriction map `DifferentialOperator.towerRestrict`;
* `DifferentialOperator.pointwiseDerivation`, collapse of positive orders
  `DifferentialOperator.differentialOperators_eq_zero_of_formallyUnramified`, the $B$-linear
  `DifferentialOperator.collapseEquiv`, and `DifferentialOperator.formallyUnramified_tfae`;
* `DifferentialOperator.towerRestrict_injective`, `Derivation.restrictOfFormallyEtaleEquiv`, and
  bijective jet-section extension `DifferentialOperator.extendOfFormallyEtale` /
  `DifferentialOperator.towerRestrictEquiv` along formally étale extensions;
* filtered endomorphism lifting `DifferentialOperator.liftEndOfFormallyEtale` /
  `DifferentialOperator.liftEndLinearMap` preserving identities, composition, and Lie brackets,
  plus `[Nontrivial]` higher-order ($m = 2$) positive and negative sharpness witnesses.

## Main declarations

* `DifferentialOperator.smul_mem_of_smulCommClass`,
  `DifferentialOperator.instModuleDifferentialOperators`, `DifferentialOperator.zeroLinearEquiv`,
  `DifferentialOperator.comp_algebraMap_mem`, `DifferentialOperator.towerRestrict`.
* `DifferentialOperator.pointwiseDerivation`,
  `DifferentialOperator.differentialOperators_eq_zero_of_formallyUnramified`,
  `DifferentialOperator.collapseEquiv`, `DifferentialOperator.formallyUnramified_tfae`,
  `DifferentialOperator.formallyUnramified_iff_differentialOperators_one_kaehler_eq_zero`,
  `DifferentialOperator.formallyUnramified_iff_forall_differentialOperators_kaehler_eq_zero`.
* `DifferentialOperator.ext_of_formallyUnramified`, `DifferentialOperator.towerRestrict_injective`,
  `Derivation.restrictOfFormallyEtaleEquiv`, `DifferentialOperator.extendOfFormallyEtale`,
  `DifferentialOperator.towerRestrict_bijective`, `DifferentialOperator.towerRestrictEquiv`,
  `DifferentialOperator.existsUnique_mem_differentialOperators_algebraMap_eq`.
* `DifferentialOperator.liftEndOfFormallyEtale`, `DifferentialOperator.liftEndLinearMap`,
  `DifferentialOperator.liftEndOfFormallyEtale_id`,
  `DifferentialOperator.coe_liftEndOfFormallyEtale_comp`,
  `DifferentialOperator.coe_liftEndOfFormallyEtale_lie`.
* `DifferentialOperator.nontrivial_localizationAway_X_intPolynomial`,
  `DifferentialOperator.bijective_towerRestrictEquiv_two_localizationAway_X_intPolynomial`,
  `DifferentialOperator.liftEnd_secondDerivative_localizationAway_X_notMem_one`,
  `DifferentialOperator.differentialOperators_one_ne_zero_intPolynomial`,
  `DifferentialOperator.not_injective_towerRestrict_one_intPolynomial`,
  `DifferentialOperator.not_surjective_towerRestrict_one_ratPolynomial_aeval_zero`.
-/

public section

open TauCeti
open scoped Polynomial TensorProduct

namespace DifferentialOperator

/-! ### 1. Left scalar action, `A`-linear order-zero equivalence, and tower restriction -/

section LeftModule
variable {R B S S' M N : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]

/-- Scalar commutators with `b : B` commute with left multiplication by `s : S` on `N`. -/
theorem smulCommutator_smul_right [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass B S N] (b : B) (s : S) (D : M →ₗ[R] N) :
    smulCommutator R b (s • D) = s • smulCommutator R b D := by
  ext x; simp [smul_sub, smul_comm b s]

/-- Left scalar multiplication `(s • D) x = s • D x` preserves `differentialOperators R B M N m`
whenever the `S`-action on `N` commutes with both `R` and `B`. -/
theorem smul_mem_of_smulCommClass [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass B S N] (s : S) {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperators R B M N m) : s • D ∈ differentialOperators R B M N m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff] at hD ⊢; intro b x; simp [hD b x, smul_comm b s]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro b; rw [smulCommutator_smul_right]; exact ih (hD b)

/-- Compatible left scalar multiplication on `differentialOperators R B M N m`. -/
instance instSMulDifferentialOperators [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass B S N] {m : ℕ} :
    SMul S (differentialOperators R B M N m) :=
  ⟨fun s D ↦ ⟨s • D.val, smul_mem_of_smulCommClass s D.property⟩⟩

@[simp, norm_cast, grind =] theorem coe_smul_differentialOperators [Monoid S]
    [DistribMulAction S N] [SMulCommClass R S N] [SMulCommClass B S N] {m : ℕ}
    (s : S) (D : differentialOperators R B M N m) :
    ((s • D : differentialOperators R B M N m) : M →ₗ[R] N) = s • (D : M →ₗ[R] N) := by rfl

/-- Multiplicative action of `S` on `differentialOperators R B M N m`. -/
instance instMulActionDifferentialOperators [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass B S N] {m : ℕ} :
    MulAction S (differentialOperators R B M N m) :=
  Subtype.coe_injective.mulAction Subtype.val coe_smul_differentialOperators

/-- Distributive multiplicative action of `S` on `differentialOperators R B M N m`. -/
instance instDistribMulActionDifferentialOperators [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass B S N] {m : ℕ} :
    DistribMulAction S (differentialOperators R B M N m) :=
  Subtype.coe_injective.distribMulAction
    (differentialOperators R B M N m).toAddSubmonoid.subtype coe_smul_differentialOperators

/-- Left `S`-module structure on `differentialOperators R B M N m` for any semiring `S` acting on
`N` and commuting with `R` and `B` (agreeing definitionally with `Submodule.module` at `S = R`). -/
instance instModuleDifferentialOperators [Semiring S] [Module S N]
    [SMulCommClass R S N] [SMulCommClass B S N] {m : ℕ} :
    Module S (differentialOperators R B M N m) :=
  Subtype.coe_injective.module S
    (differentialOperators R B M N m).toAddSubmonoid.subtype coe_smul_differentialOperators

/-- Scalar tower compatibility on `differentialOperators R B M N m` inherited from `N`. -/
instance instIsScalarTowerDifferentialOperators
    [Monoid S] [Monoid S'] [DistribMulAction S N] [DistribMulAction S' N]
    [SMul S S'] [IsScalarTower S S' N] [SMulCommClass R S N] [SMulCommClass B S N]
    [SMulCommClass R S' N] [SMulCommClass B S' N] {m : ℕ} :
    IsScalarTower S S' (differentialOperators R B M N m) :=
  ⟨fun s s' D ↦ Subtype.ext <| LinearMap.ext fun x ↦ smul_assoc s s' (D.val x)⟩

/-- Commuting left scalar actions on `N` induce commuting actions on `differentialOperators`. -/
instance instSMulCommClassDifferentialOperators
    [Monoid S] [Monoid S'] [DistribMulAction S N] [DistribMulAction S' N]
    [SMulCommClass S S' N] [SMulCommClass R S N] [SMulCommClass B S N]
    [SMulCommClass R S' N] [SMulCommClass B S' N] {m : ℕ} :
    SMulCommClass S S' (differentialOperators R B M N m) :=
  ⟨fun s s' D ↦ Subtype.ext <| LinearMap.ext fun x ↦ smul_comm s s' (D.val x)⟩
end LeftModule

section ZeroLinearEquiv
variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

variable (R A M N) in
/-- Canonical `A`-linear equivalence between order-zero differential operators and `M →ₗ[A] N`,
upgrading `DifferentialOperator.zeroEquiv`. -/
def zeroLinearEquiv : differentialOperators R A M N 0 ≃ₗ[A] (M →ₗ[A] N) where
  toFun D := { toFun := (D : M →ₗ[R] N), map_add' := map_add (D : M →ₗ[R] N),
               map_smul' := mem_differentialOperators_zero_iff.1 D.property }
  invFun f := ⟨f.restrictScalars R, f.restrictScalars_mem_differentialOperators_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem zeroLinearEquiv_apply (D : differentialOperators R A M N 0) (x : M) :
    zeroLinearEquiv R A M N D x = (D : M →ₗ[R] N) x := by rfl

theorem zeroLinearEquiv_def (D : differentialOperators R A M N 0) :
    zeroLinearEquiv R A M N D = zeroEquiv R A M N D := by ext x; simp

@[simp, grind =] theorem coe_zeroLinearEquiv_symm_apply (f : M →ₗ[A] N) :
    ((zeroLinearEquiv R A M N).symm f : M →ₗ[R] N) = f.restrictScalars R := by rfl
end ZeroLinearEquiv

section RestrictBaseScalars
variable {R A B M N : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B] [Algebra A B]
  [AddCommMonoid M] [Module B M] [Module A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R B N] [IsScalarTower A B N]

/-- Restricting an `A`-linear map `D : M →ₗ[A] N` to `R` commutes with `B`-scalar commutators. -/
theorem smulCommutator_restrictScalars (b : B) (D : M →ₗ[A] N) :
    (smulCommutator A b D).restrictScalars R = smulCommutator R b (D.restrictScalars R) := by
  ext x; simp

/-- For `D : M →ₗ[A] N`, differential order at most `m` over `R` agrees with order over `A`. -/
theorem restrictScalars_mem_differentialOperators_iff {D : M →ₗ[A] N} {m : ℕ} :
    D.restrictScalars R ∈ differentialOperators R B M N m ↔
      D ∈ differentialOperators A B M N m := by
  induction m generalizing D with
  | zero => simp [mem_differentialOperators_zero_iff]
  | succ m ih => simp_rw [mem_differentialOperators_succ_iff, ← smulCommutator_restrictScalars, ih]
end RestrictBaseScalars

section TowerRestrict
variable {R A B N : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower A B N] [IsScalarTower R B N]

/-- Pre-composing `D : B →ₗ[R] N` with `algebraMap A B` intertwines `A`- and `B`-commutators. -/
theorem smulCommutator_comp_algebraMap (a : A) (D : B →ₗ[R] N) :
    smulCommutator R a (D ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap) =
      smulCommutator R (algebraMap A B a) D ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap := by
  ext x; simp [smul_eq_mul, ← algebraMap_smul B]

/-- Pre-composing an `m`-th order differential operator `D : B →ₗ[R] N` with `algebraMap A B`
yields an `m`-th order differential operator `A →ₗ[R] N` over `R`. -/
theorem comp_algebraMap_mem {D : B →ₗ[R] N} {m : ℕ} (hD : D ∈ differentialOperators R B B N m) :
    D ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap ∈ differentialOperators R A A N m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hD ⊢
    intro a; rw [smulCommutator_comp_algebraMap, hD (algebraMap A B a), LinearMap.zero_comp]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro a; rw [smulCommutator_comp_algebraMap]; exact ih (hD (algebraMap A B a))

variable (R A B N) in
/-- **Tower restriction of differential operators**: pre-composition with `algebraMap A B` defines
an `A`-linear map `differentialOperators R B B N m →ₗ[A] differentialOperators R A A N m`. -/
def towerRestrict (m : ℕ) :
    differentialOperators R B B N m →ₗ[A] differentialOperators R A A N m where
  toFun D :=
    ⟨(D : B →ₗ[R] N) ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap, comp_algebraMap_mem D.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem towerRestrict_def (m : ℕ) (D : differentialOperators R B B N m) :
    towerRestrict R A B N m D = ⟨(D : B →ₗ[R] N) ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap,
      comp_algebraMap_mem D.property⟩ := by rfl

/-- Underlying `R`-linear map of `towerRestrict R A B N m D`. -/
@[grind =] theorem coe_towerRestrict_apply (m : ℕ) (D : differentialOperators R B B N m) :
    (towerRestrict R A B N m D : A →ₗ[R] N) =
      (D : B →ₗ[R] N) ∘ₗ (IsScalarTower.toAlgHom R A B).toLinearMap := by rfl

@[simp, grind =] theorem towerRestrict_apply_apply (m : ℕ) (D : differentialOperators R B B N m)
    (a : A) : (towerRestrict R A B N m D : A →ₗ[R] N) a = (D : B →ₗ[R] N) (algebraMap A B a) := by
  rfl

@[simp, grind =] theorem coe_towerRestrict_mono {m m' : ℕ} (h : m ≤ m')
    (D : differentialOperators R B B N m) :
    (towerRestrict R A B N m' ⟨D.val, differentialOperators_mono h D.property⟩ : A →ₗ[R] N) =
      towerRestrict R A B N m D := by rfl
end TowerRestrict

@[simp] theorem towerRestrict_refl {R A N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] (m : ℕ) :
    towerRestrict R A A N m = LinearMap.id := by ext D a; simp

section TowerRestrictComp
variable {R A B C N : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower R A B] [IsScalarTower R B C] [IsScalarTower R A C] [IsScalarTower A B C]
  [AddCommGroup N] [Module C N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R B N] [IsScalarTower R C N]
  [IsScalarTower A B N] [IsScalarTower B C N] [IsScalarTower A C N]

/-- Tower restriction is contravariantly functorial along a four-ring tower `R → A → B → C`. -/
theorem towerRestrict_comp_towerRestrict (m : ℕ) :
    (towerRestrict R A B N m).comp ((towerRestrict R B C N m).restrictScalars A) =
      towerRestrict R A C N m := by ext D a; simp [← IsScalarTower.algebraMap_apply A B C]

@[simp] theorem towerRestrict_towerRestrict_apply (m : ℕ) (D : differentialOperators R C C N m) :
    towerRestrict R A B N m (towerRestrict R B C N m D) = towerRestrict R A C N m D :=
  DFunLike.congr_fun (towerRestrict_comp_towerRestrict m) D
end TowerRestrictComp

/-! ### 2. Order collapse on formally unramified algebras -/

section PointwiseDerivation
variable {A B M N : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module B M] [Module A M] [IsScalarTower A B M]
  [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- **Pointwise derivation attached to a relative first-order differential operator**: for
`D ∈ differentialOperators A B M N 1` and `x : M`, `b ↦ D (b • x) - b • D x` is a derivation. -/
def pointwiseDerivation {D : M →ₗ[A] N} (hD : D ∈ differentialOperators A B M N 1) (x : M) :
    Derivation A B N where
  toLinearMap := D ∘ₗ (LinearMap.toSpanSingleton B M x).restrictScalars A -
    (LinearMap.toSpanSingleton B N (D x)).restrictScalars A
  map_one_eq_zero' := by simp
  leibniz' b c := by
    have h0 := congr($(mem_one_iff.1 hD b c) x)
    rw [smulCommutator_smulCommutator_apply, LinearMap.zero_apply] at h0
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      LinearMap.toSpanSingleton_apply, smul_sub]
    rw [← mul_smul b c (D x), ← mul_smul c b (D x), mul_comm c b]
    exact sub_eq_zero.1 (by rw [← h0]; abel)

theorem pointwiseDerivation_def {D : M →ₗ[A] N} (hD : D ∈ differentialOperators A B M N 1)
    (x : M) : (pointwiseDerivation hD x : B →ₗ[A] N) =
      D ∘ₗ (LinearMap.toSpanSingleton B M x).restrictScalars A -
        (LinearMap.toSpanSingleton B N (D x)).restrictScalars A := by rfl

@[simp, grind =] theorem pointwiseDerivation_apply {D : M →ₗ[A] N}
    (hD : D ∈ differentialOperators A B M N 1) (x : M) (b : B) :
    pointwiseDerivation hD x b = D (b • x) - b • D x := by rfl
end PointwiseDerivation

section OrderCollapse
variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
  [AddCommMonoid M] [Module B M] [Module A M] [IsScalarTower A B M]
  [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- **Order collapse on formally unramified algebras**: if `B` is formally unramified over `A`,
every relative differential operator `M →ₗ[A] N` of order at most `m` has order at most `0`. -/
theorem differentialOperators_eq_zero_of_formallyUnramified (m : ℕ) :
    differentialOperators A B M N m = differentialOperators A B M N 0 := by
  have h1 : differentialOperators A B M N 1 = differentialOperators A B M N 0 := by
    refine le_antisymm (fun D hD ↦ mem_differentialOperators_zero_iff.2 fun b x ↦ ?_)
      (differentialOperators_le_succ 0)
    have hder : pointwiseDerivation hD x b = 0 := by
      rw [← (pointwiseDerivation hD x).liftKaehlerDifferential_comp_D,
        Subsingleton.elim (KaehlerDifferential.D A B b) 0, map_zero]
    exact sub_eq_zero.1 hder
  induction m with
  | zero => rfl
  | succ m ih =>
    refine le_antisymm (fun D hD ↦ ?_) (differentialOperators_mono (Nat.zero_le _))
    rw [← h1, mem_differentialOperators_succ_iff]
    intro b; rw [← ih]; exact smulCommutator_mem_differentialOperators hD b

variable (A B M N) in
/-- **Canonical `B`-linear collapse isomorphism**: when `B` is formally unramified over `A`,
`differentialOperators A B M N m` identifies `B`-linearly with `M →ₗ[B] N` for every `m : ℕ`. -/
def collapseEquiv (m : ℕ) : differentialOperators A B M N m ≃ₗ[B] (M →ₗ[B] N) where
  toFun D := zeroLinearEquiv A B M N
    ⟨D.val, (differentialOperators_eq_zero_of_formallyUnramified m).le D.property⟩
  invFun f := ⟨f.restrictScalars A,
    differentialOperators_mono (Nat.zero_le m) f.restrictScalars_mem_differentialOperators_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem collapseEquiv_def (m : ℕ) (D : differentialOperators A B M N m) :
    collapseEquiv A B M N m D = zeroLinearEquiv A B M N
      ⟨D.val, (differentialOperators_eq_zero_of_formallyUnramified m).le D.property⟩ := by rfl

@[simp, grind =] theorem collapseEquiv_apply (m : ℕ) (D : differentialOperators A B M N m)
    (x : M) : collapseEquiv A B M N m D x = (D : M →ₗ[A] N) x := by rfl

@[simp, grind =] theorem coe_collapseEquiv_symm_apply (m : ℕ) (f : M →ₗ[B] N) :
    ((collapseEquiv A B M N m).symm f : M →ₗ[A] N) = f.restrictScalars A := by rfl
end OrderCollapse

section KaehlerConverse
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- `B` is formally unramified over `A` iff `differentialOperators A B B Ω[B⁄A] 1` collapses to
order `0`. -/
theorem formallyUnramified_iff_differentialOperators_one_kaehler_eq_zero :
    Algebra.FormallyUnramified A B ↔
      differentialOperators A B B Ω[B⁄A] 1 = differentialOperators A B B Ω[B⁄A] 0 := by
  refine ⟨fun _ ↦ differentialOperators_eq_zero_of_formallyUnramified 1, fun h ↦ ?_⟩
  rw [Algebra.formallyUnramified_iff]
  have hD : (KaehlerDifferential.D A B : B →ₗ[A] Ω[B⁄A]) ∈
      differentialOperators A B B Ω[B⁄A] 0 :=
    h ▸ (KaehlerDifferential.D A B).mem_differentialOperators_one
  have htop : (⊤ : Submodule B Ω[B⁄A]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation A B, Submodule.span_eq_bot]
    rintro _ ⟨b, rfl⟩; simpa using apply_eq_smul_one_of_mem_zero hD b
  exact ⟨fun x y ↦ ((Submodule.eq_bot_iff _).1 htop x trivial).trans
    ((Submodule.eq_bot_iff _).1 htop y trivial).symm⟩

/-- `B` is formally unramified over `A` iff `differentialOperators A B B Ω[B⁄A] m` collapses to
order `0` for every `m : ℕ`. -/
theorem formallyUnramified_iff_forall_differentialOperators_kaehler_eq_zero :
    Algebra.FormallyUnramified A B ↔
      ∀ m : ℕ, differentialOperators A B B Ω[B⁄A] m = differentialOperators A B B Ω[B⁄A] 0 :=
  ⟨fun _ m ↦ differentialOperators_eq_zero_of_formallyUnramified m,
    fun h ↦ formallyUnramified_iff_differentialOperators_one_kaehler_eq_zero.2 (h 1)⟩

variable (A B) in
/-- **Differential-operator characterization of formal unramifiedness**: equivalence between
`Algebra.FormallyUnramified A B`, collapse of `differentialOperators A B B Ω[B⁄A] m` for all
`m : ℕ`, and collapse at order `m = 1`. -/
theorem formallyUnramified_tfae :
    List.TFAE
      [Algebra.FormallyUnramified A B,
       ∀ m : ℕ, differentialOperators A B B Ω[B⁄A] m = differentialOperators A B B Ω[B⁄A] 0,
       differentialOperators A B B Ω[B⁄A] 1 = differentialOperators A B B Ω[B⁄A] 0] := by
  tfae_have 1 → 2 := fun _ m ↦ differentialOperators_eq_zero_of_formallyUnramified m
  tfae_have 2 → 3 := fun h ↦ h 1
  tfae_have 3 → 1 := formallyUnramified_iff_differentialOperators_one_kaehler_eq_zero.2
  tfae_finish
end KaehlerConverse

/-! ### 3. Unique extension of differential operators along formally étale algebras -/

section UnramifiedInjectivity
variable {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyUnramified A B]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower A B N] [IsScalarTower R B N]

/-- Any `Δ ∈ differentialOperators R B B N m` on a formally unramified `A`-algebra `B` vanishing
on `algebraMap A B` is zero. -/
theorem eq_zero_of_mem_differentialOperators_of_algebraMap_eq_zero {m : ℕ} {Δ : B →ₗ[R] N}
    (hΔ : Δ ∈ differentialOperators R B B N m) (h0 : ∀ a : A, Δ (algebraMap A B a) = 0) :
    Δ = 0 := by
  induction m generalizing Δ with
  | zero =>
    ext b
    rw [apply_eq_smul_one_of_mem_zero hΔ b, ← map_one (algebraMap A B), h0 1, smul_zero,
      LinearMap.zero_apply]
  | succ m ih =>
    have hcomm (a : A) : smulCommutator R (algebraMap A B a) Δ = 0 := by
      refine ih (smulCommutator_mem_differentialOperators hΔ (algebraMap A B a)) fun a' ↦ ?_
      rw [smulCommutator_apply_apply, smul_eq_mul, ← map_mul, h0 (a * a'), h0 a', smul_zero,
        sub_zero]
    let ΔA : B →ₗ[A] N :=
      { toFun := Δ, map_add' := map_add Δ
        map_smul' := fun a b ↦ by
          simpa only [RingHom.id_apply, algebraMap_smul] using
            smulCommutator_eq_zero_iff.1 (hcomm a) b }
    have hΔA : ΔA ∈ differentialOperators A B B N 0 := by
      rw [← differentialOperators_eq_zero_of_formallyUnramified (m + 1),
        ← restrictScalars_mem_differentialOperators_iff (R := R)]
      exact hΔ
    ext b; change ΔA b = 0
    rw [apply_eq_smul_one_of_mem_zero hΔA b, ← map_one (algebraMap A B)]
    change b • Δ (algebraMap A B 1) = 0; rw [h0 1, smul_zero]

/-- **Extensionality of differential operators along formally unramified extensions**: two
operators in `differentialOperators R B B N m` agreeing on `algebraMap A B` are equal. -/
theorem ext_of_formallyUnramified {m : ℕ} {D₁ D₂ : B →ₗ[R] N}
    (hD₁ : D₁ ∈ differentialOperators R B B N m) (hD₂ : D₂ ∈ differentialOperators R B B N m)
    (h : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) : D₁ = D₂ :=
  sub_eq_zero.1 <| eq_zero_of_mem_differentialOperators_of_algebraMap_eq_zero (sub_mem hD₁ hD₂)
    fun a ↦ sub_eq_zero.2 (h a)

/-- **Injectivity of tower restriction along formally unramified extensions**. -/
theorem towerRestrict_injective (m : ℕ) : Function.Injective (towerRestrict R A B N m) :=
  fun D₁ D₂ h ↦ Subtype.ext <| ext_of_formallyUnramified (A := A) D₁.property D₂.property fun a ↦
    congr($(Subtype.ext_iff.1 h) a)
end UnramifiedInjectivity
end DifferentialOperator

namespace Derivation
section FormallyEtaleEquiv
variable (R A B N : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower A B N] [IsScalarTower R B N]

/-- Pre-composition `Derivation.compAlgebraMapL R A B N` is bijective when `B` is formally étale
over `A`. -/
theorem compAlgebraMapL_bijective : Function.Bijective (compAlgebraMapL R A B N) :=
  ⟨fun _ _ h ↦ eq_of_formallyUnramified fun a ↦ congr($h a),
    fun D ↦ ⟨D.extendOfFormallyEtale B, ext fun a ↦ D.extendOfFormallyEtale_algebraMap a⟩⟩

/-- **Bundled `B`-linear derivation isomorphism along formally étale extensions**: pre-composition
with `algebraMap A B` and `Derivation.extendOfFormallyEtale B` form a `B`-linear isomorphism
`Derivation R B N ≃ₗ[B] Derivation R A N`. -/
noncomputable def restrictOfFormallyEtaleEquiv : Derivation R B N ≃ₗ[B] Derivation R A N :=
  { compAlgebraMapL R A B N with
    invFun := extendOfFormallyEtale B
    left_inv := fun D ↦
      (eq_extendOfFormallyEtale (T := B) (D.compAlgebraMap A) (δ := D) fun _ ↦ rfl).symm
    right_inv := fun D ↦ ext fun a ↦ D.extendOfFormallyEtale_algebraMap a }

theorem restrictOfFormallyEtaleEquiv_def :
    restrictOfFormallyEtaleEquiv R A B N =
      { compAlgebraMapL R A B N with
        invFun := extendOfFormallyEtale B
        left_inv := fun D ↦
          (eq_extendOfFormallyEtale (T := B) (D.compAlgebraMap A) (δ := D) fun _ ↦ rfl).symm
        right_inv := fun D ↦ ext fun a ↦ D.extendOfFormallyEtale_algebraMap a } := by rfl

@[simp, grind =] theorem restrictOfFormallyEtaleEquiv_apply (D : Derivation R B N) :
    restrictOfFormallyEtaleEquiv R A B N D = D.compAlgebraMap A := by rfl

@[simp, grind =] theorem restrictOfFormallyEtaleEquiv_symm_apply (D : Derivation R A N) :
    (restrictOfFormallyEtaleEquiv R A B N).symm D = D.extendOfFormallyEtale B := by rfl
end FormallyEtaleEquiv
end Derivation

namespace DifferentialOperator

/-! ### Jet-section construction for formally étale extensions -/

section JetAlgebra
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
variable (R A B) in
private def jetMulAlgHom : A ⊗[R] B →ₐ[A] B :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A B) (AlgHom.id R B)

@[simp] private lemma jetMulAlgHom_tmul (a : A) (b : B) :
    jetMulAlgHom R A B (a ⊗ₜ[R] b) = algebraMap A B a * b := by simp [jetMulAlgHom]

variable (R A B) in
private abbrev jetKerIdeal : Ideal (A ⊗[R] B) := RingHom.ker (jetMulAlgHom R A B).toRingHom

private lemma ker_jetMulAlgHom_le_span :
    jetKerIdeal R A B ≤ Ideal.span {a ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] algebraMap A B a | a : A} := by
  intro z hz
  have hmem : z - 1 ⊗ₜ[R] jetMulAlgHom R A B z ∈
      Ideal.span {a ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] algebraMap A B a | a : A} := by
    refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hfactor : a ⊗ₜ[R] b - 1 ⊗ₜ[R] jetMulAlgHom R A B (a ⊗ₜ[R] b) =
          (1 ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] algebraMap A B a) := by
        simp [mul_sub, mul_comm (algebraMap A B a) b]
      rw [hfactor]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
    · have hsplit : (x + y) - 1 ⊗ₜ[R] jetMulAlgHom R A B (x + y) =
          (x - 1 ⊗ₜ[R] jetMulAlgHom R A B x) + (y - 1 ⊗ₜ[R] jetMulAlgHom R A B y) := by
        simp only [map_add, TensorProduct.tmul_add]; abel
      rw [hsplit]; exact add_mem hx hy
  have hz0 : jetMulAlgHom R A B z = 0 := hz; simpa [hz0] using hmem

variable (R A B) in
private def jetQuotAlgHom (m : ℕ) : (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1) →ₐ[A] B :=
  Ideal.Quotient.liftₐ ((jetKerIdeal R A B) ^ (m + 1)) (jetMulAlgHom R A B) fun _ hx ↦
    Ideal.pow_le_self (Nat.succ_ne_zero m) hx

@[simp] private lemma jetQuotAlgHom_mk (m : ℕ) (z : A ⊗[R] B) :
    jetQuotAlgHom R A B m (Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) z) =
      jetMulAlgHom R A B z := rfl

private lemma jetQuotAlgHom_surjective (m : ℕ) : Function.Surjective (jetQuotAlgHom R A B m) :=
  fun b ↦ ⟨Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b), by simp⟩

private lemma ker_jetQuotAlgHom_pow_eq_bot (m : ℕ) :
    (RingHom.ker (jetQuotAlgHom R A B m).toRingHom) ^ (m + 1) = ⊥ := by
  have hle : RingHom.ker (jetQuotAlgHom R A B m).toRingHom ≤
      (jetKerIdeal R A B).map (Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1))) := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x; exact Ideal.mem_map_of_mem _ hx
  rw [eq_bot_iff]; refine (Ideal.pow_right_mono hle (m + 1)).trans ?_
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

private lemma isNilpotent_ker_jetQuotAlgHom (m : ℕ) :
    IsNilpotent (RingHom.ker (jetQuotAlgHom R A B m).toRingHom) :=
  ⟨m + 1, by rw [Submodule.zero_eq_bot]; exact ker_jetQuotAlgHom_pow_eq_bot m⟩

variable (R A B) in
private noncomputable def jetSectionAlgHom [Algebra.FormallyEtale A B] (m : ℕ) :
    B →ₐ[A] (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1) :=
  Algebra.FormallyEtale.surjectiveLift (jetQuotAlgHom R A B m)
    (jetQuotAlgHom_surjective m) (isNilpotent_ker_jetQuotAlgHom m) (AlgHom.id A B)

private lemma jetSectionAlgHom_algebraMap [Algebra.FormallyEtale A B] (m : ℕ) (a : A) :
    jetSectionAlgHom R A B m (algebraMap A B a) =
      Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (a ⊗ₜ[R] 1) := by
  rw [(jetSectionAlgHom R A B m).commutes]; rfl

private lemma jetSectionAlgHom_sub_mem_ker [Algebra.FormallyEtale A B] (m : ℕ) (b : B) :
    jetSectionAlgHom R A B m b -
        Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b) ∈
      RingHom.ker (jetQuotAlgHom R A B m).toRingHom := by
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
  have hb : jetQuotAlgHom R A B m (jetSectionAlgHom R A B m b) = b :=
    Algebra.FormallyEtale.surjectiveLift_apply (jetQuotAlgHom R A B m)
      (jetQuotAlgHom_surjective m) (isNilpotent_ker_jetQuotAlgHom m) (AlgHom.id A B) b
  simp [hb]
end JetAlgebra

section JetEvalBase
variable {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]
variable (B) in
private def jetEvalLinearMap (E : A →ₗ[R] N) : A ⊗[R] B →ₗ[R] N :=
  TensorProduct.lift
    { toFun := fun a ↦ (LinearMap.toSpanSingleton B N (E a)).restrictScalars R
      map_add' := fun a₁ a₂ ↦ by ext b; simp [smul_add]
      map_smul' := fun r a ↦ by ext b; simp [smul_comm b r] }

@[simp] private lemma jetEvalLinearMap_tmul (E : A →ₗ[R] N) (a : A) (b : B) :
    jetEvalLinearMap B E (a ⊗ₜ[R] b) = b • E a := rfl

@[simp] private lemma jetEvalLinearMap_zero : jetEvalLinearMap B (0 : A →ₗ[R] N) = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp

private lemma jetEvalLinearMap_one_tmul_mul (E : A →ₗ[R] N) (b : B) (z : A ⊗[R] B) :
    jetEvalLinearMap B E ((1 ⊗ₜ[R] b) * z) = b • jetEvalLinearMap B E z :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [mul_smul])
    (fun _ _ hx hy ↦ by simp [mul_add, smul_add, hx, hy])
end JetEvalBase
private def jetAnnIdeal {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup N] [Module R N] (P : A ⊗[R] B →ₗ[R] N) :
    Ideal (A ⊗[R] B) where
  carrier := {x | ∀ w : A ⊗[R] B, P (x * w) = 0}
  zero_mem' _ := by simp
  add_mem' hx hy w := by rw [add_mul, map_add, hx w, hy w, add_zero]
  smul_mem' c {x} hx w := by simpa only [smul_eq_mul, mul_assoc, mul_comm c x] using hx (c * w)

section JetDescent
variable {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower A B N] [IsScalarTower R B N]
private lemma jetEvalLinearMap_gen_mul (E : A →ₗ[R] N) (a : A) (z : A ⊗[R] B) :
    jetEvalLinearMap B E ((a ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] algebraMap A B a) * z) =
      jetEvalLinearMap B (smulCommutator R a E) z := by
  have hlin : jetEvalLinearMap B E ∘ₗ
        LinearMap.mulLeft R (a ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] algebraMap A B a) =
      jetEvalLinearMap B (smulCommutator R a E) :=
    TensorProduct.ext' fun x b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sub, jetEvalLinearMap_tmul,
        smulCommutator_apply_apply, smul_sub]
      rw [mul_comm (algebraMap A B a) b, mul_smul, algebraMap_smul, smul_eq_mul]
  exact DFunLike.congr_fun hlin z
variable [IsScalarTower R A B]
private lemma jetKerIdeal_pow_le_jetAnnIdeal {k : ℕ} {E : A →ₗ[R] N}
    (hE : E ∈ differentialOperators R A A N k) :
    (jetKerIdeal R A B) ^ (k + 1) ≤ jetAnnIdeal (jetEvalLinearMap B E) := by
  induction k generalizing E with
  | zero =>
    rw [zero_add, pow_one]; refine ker_jetMulAlgHom_le_span.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩ w; change jetEvalLinearMap B E (_ * w) = 0
    rw [jetEvalLinearMap_gen_mul, smulCommutator_eq_zero_of_mem_differentialOperators_zero hE a]
    simp
  | succ k ih =>
    rw [pow_succ', Submodule.mul_le]; intro x hx y hy
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ jetAnnIdeal (jetEvalLinearMap B E))
      (fun u hu ↦ ?_) (by simp)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [add_mul]; exact add_mem hu₁ hu₂)
      (fun c u _ hu ↦ by
        rw [smul_eq_mul, mul_assoc]; exact (jetAnnIdeal (jetEvalLinearMap B E)).mul_mem_left c hu)
      (ker_jetMulAlgHom_le_span hx)
    rcases hu with ⟨a, rfl⟩; intro w; change jetEvalLinearMap B E ((_ * y) * w) = 0
    rw [mul_assoc, jetEvalLinearMap_gen_mul]
    exact ih (smulCommutator_mem_differentialOperators hE a) hy w

variable (B) in
private def jetDescLinearMap {m : ℕ} (D₀ : differentialOperators R A A N m) :
    ((A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1)) →ₗ[R] N :=
  Submodule.liftQ (((jetKerIdeal R A B) ^ (m + 1)).restrictScalars R)
    (jetEvalLinearMap B (D₀ : A →ₗ[R] N)) fun z hz ↦ by
      simpa using jetKerIdeal_pow_le_jetAnnIdeal (B := B) D₀.property hz 1

@[simp] private lemma jetDescLinearMap_mk {m : ℕ} (D₀ : differentialOperators R A A N m)
    (z : A ⊗[R] B) :
    jetDescLinearMap B D₀ (Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) z) =
      jetEvalLinearMap B (D₀ : A →ₗ[R] N) z := rfl

private lemma jetDescLinearMap_one_tmul_mul {m : ℕ} (D₀ : differentialOperators R A A N m) (b : B)
    (v : (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1)) :
    jetDescLinearMap B D₀
        (Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b) * v) =
      b • jetDescLinearMap B D₀ v := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, jetDescLinearMap_mk, jetEvalLinearMap_one_tmul_mul, jetDescLinearMap_mk]
variable [Algebra.FormallyEtale A B]
variable (B) in
private noncomputable def jetLeftMulOp {m : ℕ} (D₀ : differentialOperators R A A N m)
    (u : (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1)) : B →ₗ[R] N :=
  jetDescLinearMap B D₀ ∘ₗ LinearMap.mulLeft R u ∘ₗ
    ((jetSectionAlgHom R A B m).restrictScalars R).toLinearMap

private lemma smulCommutator_jetLeftMulOp {m : ℕ} (D₀ : differentialOperators R A A N m)
    (u : (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1)) (b : B) :
    smulCommutator R b (jetLeftMulOp B D₀ u) = jetLeftMulOp B D₀
      (u * (jetSectionAlgHom R A B m b -
        Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b))) := by
  ext x
  simp only [smulCommutator_apply_apply, jetLeftMulOp, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply, LinearMap.mulLeft_apply, smul_eq_mul,
    map_mul]
  rw [← jetDescLinearMap_one_tmul_mul, ← map_sub]; congr 1; ring

private lemma list_prod_smulCommutator_jetLeftMulOp {m k : ℕ}
    (D₀ : differentialOperators R A A N m)
    (u : (A ⊗[R] B) ⧸ (jetKerIdeal R A B) ^ (m + 1)) (b : Fin k → B) :
    (List.ofFn fun i ↦ smulCommutator R (b i)).prod (jetLeftMulOp B D₀ u) =
      jetLeftMulOp B D₀ (u * (List.ofFn fun i ↦ jetSectionAlgHom R A B m (b i) -
        Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b i)).prod) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, (commute_smulCommutator_list_prod _ _).eq,
      mul_apply_eq_comp, smulCommutator_jetLeftMulOp, ih]
    congr 1; rw [List.ofFn_succ, List.prod_cons]; ring

private lemma jetLeftMulOp_one_mem {m : ℕ} (D₀ : differentialOperators R A A N m) :
    jetLeftMulOp B D₀ 1 ∈ differentialOperators R B B N m := by
  rw [mem_differentialOperators_iff_forall_list_prod]; intro b
  rw [list_prod_smulCommutator_jetLeftMulOp, one_mul]
  have hmem : (List.ofFn fun i ↦ jetSectionAlgHom R A B m (b i) -
      Ideal.Quotient.mk ((jetKerIdeal R A B) ^ (m + 1)) (1 ⊗ₜ[R] b i)).prod ∈
        (RingHom.ker (jetQuotAlgHom R A B m).toRingHom) ^ (m + 1) := by
    rw [List.prod_ofFn]
    simpa using Ideal.prod_mem_prod (s := Finset.univ)
      (I := fun _ : Fin (m + 1) ↦ RingHom.ker (jetQuotAlgHom R A B m).toRingHom)
      fun i _ ↦ jetSectionAlgHom_sub_mem_ker m (b i)
  rw [ker_jetQuotAlgHom_pow_eq_bot, Ideal.mem_bot] at hmem
  rw [hmem]; ext x; simp [jetLeftMulOp]
end JetDescent

section EtaleExtension
variable {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
  [AddCommGroup N] [Module B N] [Module A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower A B N] [IsScalarTower R B N]

variable (B) in
/-- **Extension of differential operators along a formally étale algebra**: every
`D₀ : differentialOperators R A A N m` extends uniquely to `differentialOperators R B B N m`. -/
noncomputable def extendOfFormallyEtale {m : ℕ}
    (D₀ : differentialOperators R A A N m) : differentialOperators R B B N m :=
  ⟨jetLeftMulOp B D₀ 1, jetLeftMulOp_one_mem D₀⟩

@[simp, grind =] theorem extendOfFormallyEtale_algebraMap {m : ℕ}
    (D₀ : differentialOperators R A A N m) (a : A) :
    (extendOfFormallyEtale B D₀ : B →ₗ[R] N) (algebraMap A B a) = (D₀ : A →ₗ[R] N) a := by
  change jetDescLinearMap B D₀ (1 * jetSectionAlgHom R A B m (algebraMap A B a)) = _
  rw [one_mul, jetSectionAlgHom_algebraMap, jetDescLinearMap_mk, jetEvalLinearMap_tmul, one_smul]

@[simp, grind =] theorem towerRestrict_extendOfFormallyEtale {m : ℕ}
    (D₀ : differentialOperators R A A N m) :
    towerRestrict R A B N m (extendOfFormallyEtale B D₀) = D₀ := by ext a; simp

/-- Uniqueness of `extendOfFormallyEtale`: any `D : differentialOperators R B B N m` agreeing with
`D₀` on `algebraMap A B` equals `extendOfFormallyEtale B D₀`. -/
theorem eq_extendOfFormallyEtale {m : ℕ} (D₀ : differentialOperators R A A N m)
    {D : differentialOperators R B B N m}
    (h : ∀ a : A, (D : B →ₗ[R] N) (algebraMap A B a) = (D₀ : A →ₗ[R] N) a) :
    D = extendOfFormallyEtale B D₀ :=
  towerRestrict_injective (A := A) m <| Subtype.ext <| LinearMap.ext fun a ↦ by
    rw [towerRestrict_apply_apply, towerRestrict_apply_apply, extendOfFormallyEtale_algebraMap,
      h a]

/-- Characterization of `extendOfFormallyEtale B D₀` by its values on `algebraMap A B`. -/
theorem eq_extendOfFormallyEtale_iff {m : ℕ} {D : differentialOperators R B B N m}
    {D₀ : differentialOperators R A A N m} :
    D = extendOfFormallyEtale B D₀ ↔
      ∀ a : A, (D : B →ₗ[R] N) (algebraMap A B a) = (D₀ : A →ₗ[R] N) a :=
  ⟨fun h a ↦ h ▸ extendOfFormallyEtale_algebraMap D₀ a, eq_extendOfFormallyEtale D₀⟩

@[simp, grind =] theorem extendOfFormallyEtale_towerRestrict {m : ℕ}
    (D : differentialOperators R B B N m) :
    extendOfFormallyEtale B (towerRestrict R A B N m D) = D :=
  (eq_extendOfFormallyEtale (B := B) (towerRestrict R A B N m D) (D := D) fun _ ↦ rfl).symm

/-- `towerRestrict R A B N m` is surjective when `B` is formally étale over `A`. -/
theorem towerRestrict_surjective (m : ℕ) : Function.Surjective (towerRestrict R A B N m) :=
  fun D₀ ↦ ⟨extendOfFormallyEtale B D₀, towerRestrict_extendOfFormallyEtale D₀⟩

/-- **Bijectivity of tower restriction along formally étale extensions**. -/
theorem towerRestrict_bijective (m : ℕ) : Function.Bijective (towerRestrict R A B N m) :=
  ⟨towerRestrict_injective m, towerRestrict_surjective m⟩

theorem extendOfFormallyEtale_def {m : ℕ} (D₀ : differentialOperators R A A N m) :
    extendOfFormallyEtale B D₀ = (LinearEquiv.ofBijective (towerRestrict R A B N m)
      (towerRestrict_bijective (R := R) (A := A) (B := B) (N := N) m)).symm D₀ := by
  let e := LinearEquiv.ofBijective (towerRestrict R A B N m)
    (towerRestrict_bijective (R := R) (A := A) (B := B) (N := N) m)
  exact e.injective ((towerRestrict_extendOfFormallyEtale D₀).trans (e.apply_symm_apply D₀).symm)

/-- Existence and uniqueness of `D ∈ differentialOperators R B B N m` extending `D₀` along
`algebraMap A B` when `B` is formally étale over `A`. -/
theorem existsUnique_mem_differentialOperators_algebraMap_eq {m : ℕ} {D₀ : A →ₗ[R] N}
    (hD₀ : D₀ ∈ differentialOperators R A A N m) :
    ∃! D : B →ₗ[R] N,
      D ∈ differentialOperators R B B N m ∧ ∀ a : A, D (algebraMap A B a) = D₀ a := by
  refine ⟨extendOfFormallyEtale B ⟨D₀, hD₀⟩,
    ⟨(extendOfFormallyEtale B ⟨D₀, hD₀⟩).property, extendOfFormallyEtale_algebraMap ⟨D₀, hD₀⟩⟩, ?_⟩
  rintro D ⟨hD, hDa⟩
  exact congr_arg Subtype.val (eq_extendOfFormallyEtale ⟨D₀, hD₀⟩ (D := ⟨D, hD⟩) hDa)

variable (R A B N) in
/-- **Canonical `A`-linear isomorphism of Grothendieck differential operators along formally étale
extensions**: `differentialOperators R B B N m ≃ₗ[A] differentialOperators R A A N m`. -/
noncomputable def towerRestrictEquiv (m : ℕ) :
    differentialOperators R B B N m ≃ₗ[A] differentialOperators R A A N m :=
  { towerRestrict R A B N m with
    invFun := extendOfFormallyEtale B
    left_inv := extendOfFormallyEtale_towerRestrict
    right_inv := towerRestrict_extendOfFormallyEtale }

theorem towerRestrictEquiv_def (m : ℕ) :
    towerRestrictEquiv R A B N m =
      { towerRestrict R A B N m with
        invFun := extendOfFormallyEtale B
        left_inv := extendOfFormallyEtale_towerRestrict
        right_inv := towerRestrict_extendOfFormallyEtale } := by rfl

@[simp, grind =] theorem towerRestrictEquiv_apply (m : ℕ) (D : differentialOperators R B B N m) :
    towerRestrictEquiv R A B N m D = towerRestrict R A B N m D := by rfl

@[simp, grind =] theorem towerRestrictEquiv_symm_apply (m : ℕ)
    (D₀ : differentialOperators R A A N m) :
    (towerRestrictEquiv R A B N m).symm D₀ = extendOfFormallyEtale B D₀ := by rfl

/-- Compatibility of `extendOfFormallyEtale` across filtration inclusions `m ≤ m'`. -/
@[simp, grind =] theorem coe_extendOfFormallyEtale_mono {m m' : ℕ} (h : m ≤ m')
    (D₀ : differentialOperators R A A N m) :
    (extendOfFormallyEtale B (⟨D₀.val, differentialOperators_mono h D₀.property⟩ :
        differentialOperators R A A N m') : B →ₗ[R] N) = extendOfFormallyEtale B D₀ := by
  refine (ext_of_formallyUnramified (A := A) (m := m')
    (differentialOperators_mono h (extendOfFormallyEtale B D₀).property)
    (extendOfFormallyEtale B ⟨D₀.val, differentialOperators_mono h D₀.property⟩).property
    fun a ↦ ?_).symm
  simp
end EtaleExtension

/-! ### Filtered lifting of differential endomorphisms -/

section FilteredEndomorphismLift
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]

variable (B) in
/-- **Filtered differential endomorphism lift**: every `D₀ : differentialOperators R A A A m`
lifts uniquely to `differentialOperators R B B B m` intertwining `algebraMap A B`. -/
noncomputable def liftEndOfFormallyEtale {m : ℕ}
    (D₀ : differentialOperators R A A A m) : differentialOperators R B B B m :=
  extendOfFormallyEtale B
    ⟨(Algebra.linearMap A B).restrictScalars R ∘ₗ (D₀ : A →ₗ[R] A),
      restrictScalars_comp_mem (Algebra.linearMap A B) D₀.property⟩

theorem liftEndOfFormallyEtale_def {m : ℕ} (D₀ : differentialOperators R A A A m) :
    liftEndOfFormallyEtale B D₀ = extendOfFormallyEtale B
      ⟨(Algebra.linearMap A B).restrictScalars R ∘ₗ (D₀ : A →ₗ[R] A),
        restrictScalars_comp_mem (Algebra.linearMap A B) D₀.property⟩ := by rfl

@[simp, grind =] theorem liftEndOfFormallyEtale_algebraMap {m : ℕ}
    (D₀ : differentialOperators R A A A m) (a : A) :
    (liftEndOfFormallyEtale B D₀ : B →ₗ[R] B) (algebraMap A B a) =
      algebraMap A B ((D₀ : A →ₗ[R] A) a) := by simp [liftEndOfFormallyEtale]

/-- Uniqueness of `liftEndOfFormallyEtale B D₀` among `m`-th order differential endomorphisms of
`B` intertwining `D₀` along `algebraMap A B`. -/
theorem eq_liftEndOfFormallyEtale {m : ℕ} (D₀ : differentialOperators R A A A m)
    {D : differentialOperators R B B B m}
    (h : ∀ a : A, (D : B →ₗ[R] B) (algebraMap A B a) = algebraMap A B ((D₀ : A →ₗ[R] A) a)) :
    D = liftEndOfFormallyEtale B D₀ := eq_extendOfFormallyEtale (B := B) _ h

/-- Pointwise intertwining characterization of `liftEndOfFormallyEtale B D₀`. -/
theorem eq_liftEndOfFormallyEtale_iff {m : ℕ} {D : differentialOperators R B B B m}
    {D₀ : differentialOperators R A A A m} :
    D = liftEndOfFormallyEtale B D₀ ↔
      ∀ a : A, (D : B →ₗ[R] B) (algebraMap A B a) = algebraMap A B ((D₀ : A →ₗ[R] A) a) :=
  ⟨fun h a ↦ h ▸ liftEndOfFormallyEtale_algebraMap D₀ a, eq_liftEndOfFormallyEtale D₀⟩

variable (R A B) in
/-- `A`-linear filtered lifting map `D₀ ↦ liftEndOfFormallyEtale B D₀` on `m`-th order
differential endomorphisms. -/
noncomputable def liftEndLinearMap (m : ℕ) :
    differentialOperators R A A A m →ₗ[A] differentialOperators R B B B m where
  toFun := liftEndOfFormallyEtale B
  map_add' D₁ D₂ := (eq_liftEndOfFormallyEtale (D₁ + D₂) fun a ↦ by simp).symm
  map_smul' a₀ D₀ := (eq_liftEndOfFormallyEtale (a₀ • D₀) fun a ↦ by simp [Algebra.smul_def]).symm

@[simp, grind =] theorem liftEndLinearMap_apply (m : ℕ) (D₀ : differentialOperators R A A A m) :
    liftEndLinearMap R A B m D₀ = liftEndOfFormallyEtale B D₀ := by rfl

/-- Lifting the identity endomorphism of `A` at any order `m : ℕ` yields the identity on `B`. -/
@[simp, grind =] theorem liftEndOfFormallyEtale_id {m : ℕ}
    (hidA : (LinearMap.id : A →ₗ[R] A) ∈ differentialOperators R A A A m) :
    liftEndOfFormallyEtale B ⟨LinearMap.id, hidA⟩ =
      ⟨LinearMap.id, differentialOperators_mono (Nat.zero_le m)
        (LinearMap.id : B →ₗ[B] B).restrictScalars_mem_differentialOperators_zero⟩ :=
  (eq_liftEndOfFormallyEtale ⟨LinearMap.id, hidA⟩ fun _ ↦ rfl).symm

@[simp, grind =] theorem coe_liftEndOfFormallyEtale_mono {m m' : ℕ} (h : m ≤ m')
    (D₀ : differentialOperators R A A A m) :
    (liftEndOfFormallyEtale B (⟨D₀.val, differentialOperators_mono h D₀.property⟩ :
        differentialOperators R A A A m') : B →ₗ[R] B) = liftEndOfFormallyEtale B D₀ := by
  refine (ext_of_formallyUnramified (A := A) (m := m')
    (differentialOperators_mono h (liftEndOfFormallyEtale B D₀).property)
    (liftEndOfFormallyEtale B ⟨D₀.val, differentialOperators_mono h D₀.property⟩).property
    fun a ↦ ?_).symm
  simp

/-- **Multiplicativity of filtered endomorphism lifting under composition**: lifting `D₁ ∘ₗ D₂` at
any valid order `m` agrees with `(liftEndOfFormallyEtale B D₁) ∘ₗ (liftEndOfFormallyEtale B D₂)`. -/
@[simp, grind =] theorem coe_liftEndOfFormallyEtale_comp {m₁ m₂ m : ℕ}
    (D₁ : differentialOperators R A A A m₁) (D₂ : differentialOperators R A A A m₂)
    (hcomp : (D₁ : A →ₗ[R] A) ∘ₗ (D₂ : A →ₗ[R] A) ∈ differentialOperators R A A A m) :
    (liftEndOfFormallyEtale B ⟨(D₁ : A →ₗ[R] A) ∘ₗ (D₂ : A →ₗ[R] A), hcomp⟩ : B →ₗ[R] B) =
      (liftEndOfFormallyEtale B D₁ : B →ₗ[R] B) ∘ₗ (liftEndOfFormallyEtale B D₂ : B →ₗ[R] B) := by
  refine ext_of_formallyUnramified (A := A) (m := max m (m₁ + m₂))
    (differentialOperators_mono (le_max_left _ _)
      (liftEndOfFormallyEtale B ⟨(D₁ : A →ₗ[R] A) ∘ₗ (D₂ : A →ₗ[R] A), hcomp⟩).property)
    (differentialOperators_mono (le_max_right _ _)
      (comp_mem_differentialOperators (liftEndOfFormallyEtale B D₁).property
        (liftEndOfFormallyEtale B D₂).property)) fun a ↦ by simp

/-- **Compatibility of filtered endomorphism lifting with associative Lie brackets**: lifting
`⁅D₁, D₂⁆` at any valid order `m` equals `⁅liftEndOfFormallyEtale B D₁,
liftEndOfFormallyEtale B D₂⁆`. -/
@[simp, grind =] theorem coe_liftEndOfFormallyEtale_lie {m₁ m₂ m : ℕ}
    (D₁ : differentialOperators R A A A m₁) (D₂ : differentialOperators R A A A m₂)
    (hlie : ⁅(D₁ : Module.End R A), (D₂ : Module.End R A)⁆ ∈ differentialOperators R A A A m) :
    (liftEndOfFormallyEtale B ⟨⁅(D₁ : Module.End R A), (D₂ : Module.End R A)⁆, hlie⟩ :
        Module.End R B) =
      ⁅(liftEndOfFormallyEtale B D₁ : Module.End R B),
        (liftEndOfFormallyEtale B D₂ : Module.End R B)⁆ := by
  have hrhs : ⁅(liftEndOfFormallyEtale B D₁ : Module.End R B),
      (liftEndOfFormallyEtale B D₂ : Module.End R B)⁆ ∈
        differentialOperators R B B B (m₁ + m₂) := by
    rw [Ring.lie_def]
    exact sub_mem (comp_mem_differentialOperators (liftEndOfFormallyEtale B D₁).property
        (liftEndOfFormallyEtale B D₂).property)
      (add_comm m₂ m₁ ▸ comp_mem_differentialOperators (liftEndOfFormallyEtale B D₂).property
        (liftEndOfFormallyEtale B D₁).property)
  refine ext_of_formallyUnramified (A := A) (m := max m (m₁ + m₂))
    (differentialOperators_mono (le_max_left _ _)
      (liftEndOfFormallyEtale B ⟨⁅(D₁ : Module.End R A), (D₂ : Module.End R A)⁆, hlie⟩).property)
    (differentialOperators_mono (le_max_right _ _) hrhs) fun a ↦ by simp [Ring.lie_def]
end FilteredEndomorphismLift

/-! ### 4. `[Nontrivial]` higher-order positive witnesses and sharpness counterexamples -/

section Witnesses

attribute [local instance 2000] Ring.toIntAlgebra

private noncomputable def evalOneLocalizationAwayX :
    Localization.Away (Polynomial.X : ℤ[X]) →+* ℤ :=
  IsLocalization.Away.lift (S := Localization.Away (Polynomial.X : ℤ[X])) (Polynomial.X : ℤ[X])
    (by simp : IsUnit ((Polynomial.evalRingHom (1 : ℤ)) Polynomial.X))

/-- The Laurent localization `Localization.Away (Polynomial.X : ℤ[X])` is nontrivial. -/
theorem nontrivial_localizationAway_X_intPolynomial :
    Nontrivial (Localization.Away (Polynomial.X : ℤ[X])) :=
  evalOneLocalizationAwayX.domain_nontrivial

/-- Positive higher-order (`m = 2`) isomorphism witness: along the nontrivial étale localization
`ℤ[X] → Localization.Away (Polynomial.X : ℤ[X])` over `ℤ`, `towerRestrictEquiv` at order `2` is
bijective. -/
theorem bijective_towerRestrictEquiv_two_localizationAway_X_intPolynomial :
    Function.Bijective (towerRestrictEquiv ℤ ℤ[X] (Localization.Away (Polynomial.X : ℤ[X]))
      (Localization.Away (Polynomial.X : ℤ[X])) 2) :=
  (towerRestrictEquiv ℤ ℤ[X] (Localization.Away (Polynomial.X : ℤ[X]))
    (Localization.Away (Polynomial.X : ℤ[X])) 2).bijective

/-- Positive higher-order (`m = 2`) strict-order endomorphism lifting witness: the second
derivative `derivative ∘ₗ derivative` on `ℤ[X]` lifts uniquely via `liftEndOfFormallyEtale` to a
second-order differential endomorphism of `Localization.Away (Polynomial.X : ℤ[X])` over `ℤ` that
does **not** have differential order at most `1`. -/
theorem liftEnd_secondDerivative_localizationAway_X_notMem_one :
    let D₀ : differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 2 :=
      ⟨Polynomial.derivative ∘ₗ Polynomial.derivative,
        derivative_comp_derivative_mem_differentialOperators_two⟩
    (liftEndOfFormallyEtale (Localization.Away (Polynomial.X : ℤ[X])) D₀ :
      Localization.Away (Polynomial.X : ℤ[X]) →ₗ[ℤ]
        Localization.Away (Polynomial.X : ℤ[X])) ∉
      differentialOperators ℤ (Localization.Away (Polynomial.X : ℤ[X]))
        (Localization.Away (Polynomial.X : ℤ[X]))
        (Localization.Away (Polynomial.X : ℤ[X])) 1 := by
  intro D₀ h1
  set B := Localization.Away (Polynomial.X : ℤ[X])
  let x : B := algebraMap ℤ[X] B Polynomial.X
  have hcomm := congr($(smulCommutator_eq_zero_of_mem_differentialOperators_zero
    (smulCommutator_mem_differentialOperators h1 x) x) (1 : B))
  have hx1 : (liftEndOfFormallyEtale B D₀ : B →ₗ[ℤ] B) 1 = 0 := by
    rw [← map_one (algebraMap ℤ[X] B), liftEndOfFormallyEtale_algebraMap]; simp [D₀]
  have hxx : (liftEndOfFormallyEtale B D₀ : B →ₗ[ℤ] B) x = 0 := by simp [x, D₀]
  have hxx2 : (liftEndOfFormallyEtale B D₀ : B →ₗ[ℤ] B) (x * x) = 2 := by
    rw [← map_mul (algebraMap ℤ[X] B), liftEndOfFormallyEtale_algebraMap]
    simp [D₀, ← sq, map_ofNat]
  simp only [smulCommutator_apply_apply, smul_eq_mul, mul_one, LinearMap.zero_apply] at hcomm
  rw [hxx2, hxx, hx1, mul_zero, sub_zero, sub_zero] at hcomm
  have h2 : (2 : ℤ) = 0 := by simpa [map_ofNat] using congr_arg evalOneLocalizationAwayX hcomm
  omega

/-- Negative sharpness witness 1: without `Algebra.FormallyUnramified`, relative differential
operators do not collapse to order `0` (`differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 1 ≠ 0`-order). -/
theorem differentialOperators_one_ne_zero_intPolynomial :
    differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 1 ≠ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 :=
  fun heq ↦ derivative_notMem_zero_intPolynomial (heq ▸ derivative_mem_one_intPolynomial)

/-- Negative sharpness witness 2: without `Algebra.FormallyUnramified A B`, `towerRestrict` at
order `1` fails to be injective along `ℤ → ℤ → ℤ[X]`. -/
theorem not_injective_towerRestrict_one_intPolynomial :
    ¬ Function.Injective (towerRestrict ℤ ℤ ℤ[X] ℤ[X] 1) := by
  intro hinj
  let D : differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 1 :=
    ⟨Polynomial.derivative, derivative_mem_one_intPolynomial⟩
  have hD0 : D = 0 := hinj (by ext n; simp [D])
  have hX : (D : ℤ[X] →ₗ[ℤ] ℤ[X]) Polynomial.X = 0 := by rw [hD0]; rfl
  simp [D] at hX

/-- Negative sharpness witness 3: formal unramifiedness alone does not imply surjectivity of
`towerRestrict`. Equipping `ℚ` with `Polynomial.aeval (0 : ℚ)` yields a formally unramified
non-étale extension `ℚ[X] → ℚ` over `ℚ` along which `towerRestrict ℚ ℚ[X] ℚ ℚ 1` is not
surjective. -/
theorem not_surjective_towerRestrict_one_ratPolynomial_aeval_zero :
    let : Algebra ℚ[X] ℚ := (Polynomial.aeval (0 : ℚ)).toRingHom.toAlgebra
    have : IsScalarTower ℚ ℚ[X] ℚ := IsScalarTower.of_algebraMap_eq fun q ↦ by
      change q = Polynomial.aeval (0 : ℚ) (algebraMap ℚ ℚ[X] q); simp
    Algebra.FormallyUnramified ℚ[X] ℚ ∧ ¬ Algebra.FormallyEtale ℚ[X] ℚ ∧
      ¬ Function.Surjective (towerRestrict ℚ ℚ[X] ℚ ℚ 1) := by
  let _ : Algebra ℚ[X] ℚ := (Polynomial.aeval (0 : ℚ)).toRingHom.toAlgebra
  have : IsScalarTower ℚ ℚ[X] ℚ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change q = Polynomial.aeval (0 : ℚ) (algebraMap ℚ ℚ[X] q); simp
  obtain ⟨hunram, hnetale⟩ :=
    Algebra.FormallyEtale.formallyUnramified_and_not_formallyEtale_rat_of_aeval_zero
  refine ⟨hunram, hnetale, fun hsurj ↦ ?_⟩
  let δ₀ : Derivation ℚ ℚ[X] ℚ :=
    (Algebra.linearMap ℚ[X] ℚ).compDer (Polynomial.derivative' (R := ℚ))
  obtain ⟨D, hD⟩ := hsurj ⟨δ₀.toLinearMap, δ₀.mem_differentialOperators_one⟩
  have hX := congr($(Subtype.ext_iff.1 hD) Polynomial.X)
  have halgX : algebraMap ℚ[X] ℚ Polynomial.X = 0 := by
    change Polynomial.aeval (0 : ℚ) Polynomial.X = 0; simp
  have hδX : δ₀ Polynomial.X = 1 := by simp [δ₀]
  rw [towerRestrict_apply_apply, halgX, map_zero] at hX
  exact zero_ne_one (hX.trans hδX)

end Witnesses

end DifferentialOperator
