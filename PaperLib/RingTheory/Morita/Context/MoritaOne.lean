module

public import PaperLib.RingTheory.Morita.Context.Examples
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Bass's Morita I Theorem and Strict/Non-Strict `ℤ`-Witnesses

This module proves Bass's Morita I theorem for `R`-linear Morita pairings (`Algebra.MoritaPairing`):
progenerator properties on all four sides under strictness, balanced tensor equivalences
`fstBalancedTensorEquiv` and `sndBalancedTensorEquiv`, dual bimodule equivalences
`toLeftDualEquiv` and `toRightDualEquiv`, endomorphism `R`-algebra isomorphisms
`rightEndAlgEquiv` and `leftEndAlgEquiv`, the representable `MoritaEquivalence`
(`moritaEquivalence`), balanced-tensor Hom comparisons (`balancedTensorHomEquiv`,
`sndBalancedTensorHomEquiv`), and `[Nontrivial]` strict and non-strict witnesses over `ℤ`.

## Main declarations

* `Algebra.MoritaPairing.IsStrict.isProgenerator_left_fst`,
  `Algebra.MoritaPairing.IsStrict.isProgenerator_right_fst`,
  `Algebra.MoritaPairing.IsStrict.isProgenerator_left_snd`,
  `Algebra.MoritaPairing.IsStrict.isProgenerator_right_snd`
* `Algebra.MoritaPairing.fstBalancedTensorEquiv`, `Algebra.MoritaPairing.sndBalancedTensorEquiv`
* `Algebra.MoritaPairing.toLeftDualEquiv`, `Algebra.MoritaPairing.toRightDualEquiv`,
  `Algebra.MoritaPairing.rightEndAlgEquiv`, `Algebra.MoritaPairing.leftEndAlgEquiv`
* `Algebra.MoritaPairing.homP`, `Algebra.MoritaPairing.homQ`,
  `Algebra.MoritaPairing.moritaEquivalence`, `Algebra.MoritaPairing.isMoritaEquivalent`
* `Algebra.MoritaPairing.balancedTensorHomEquiv`,
  `Algebra.MoritaPairing.sndBalancedTensorHomEquiv`
* `Algebra.MoritaPairing.isStrict_ofModule_int_fin_two`,
  `Algebra.MoritaPairing.twoIntMoritaPairing`,
  `Algebra.MoritaPairing.not_isStrict_twoIntMoritaPairing`
-/

public section

open CategoryTheory MulOpposite
open scoped ModuleCat.Algebra

namespace Algebra.MoritaPairing

/-! ### 1. Progenerators and Balanced Tensor Equivalences -/

section MoritaOneGenerators
variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q)

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `P` is a left `A`-generator. -/
theorem isGenerator_left_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    TauCeti.Module.IsGenerator A P :=
  let ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  ⟨n, fun i ↦ C.fstLeftLinear (q i), p, by simpa using hsum⟩

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `Q` is a right `A`-generator (`IsGenerator Aᵐᵒᵖ Q`). -/
theorem isGenerator_right_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    TauCeti.Module.IsGenerator Aᵐᵒᵖ Q := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  exact ⟨n, fun i ↦ C.fstRightLinear (p i), q, unop_injective (by simpa using hsum)⟩

private lemma exists_split_left_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    ∃ (n : ℕ) (π : (Fin n → B) →ₗ[B] Q) (s : Q →ₗ[B] Fin n → B), π ∘ₗ s = LinearMap.id := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  refine ⟨n, ∑ i, LinearMap.toSpanSingleton B Q (q i) ∘ₗ LinearMap.proj i,
    LinearMap.pi fun i ↦ C.sndLeftLinear (p i), LinearMap.ext fun y ↦ ?_⟩
  have hop : op (∑ i, C.fstPairing (p i) (q i)) = ∑ i, op (C.fstPairing (p i) (q i)) :=
    map_sum (opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _
  have hy : ∑ i, C.sndPairing y (p i) • q i = y := by
    simp_rw [C.sndPairing_smul_eq_fstPairing, ← Finset.sum_smul, ← hop, hsum, op_one, one_smul]
  simpa using hy

private lemma exists_split_right_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    ∃ (n : ℕ) (π : (Fin n → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] P) (s : P →ₗ[Bᵐᵒᵖ] Fin n → Bᵐᵒᵖ),
      π ∘ₗ s = LinearMap.id := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  refine ⟨n, ∑ i, LinearMap.toSpanSingleton Bᵐᵒᵖ P (p i) ∘ₗ LinearMap.proj i,
    LinearMap.pi fun i ↦ C.sndRightLinear (q i), LinearMap.ext fun x ↦ ?_⟩
  have hterm : ∀ i : Fin n, C.sndRightLinear (q i) x • p i = op (C.sndPairing (q i) x) • p i :=
    fun i ↦ by rw [← op_unop (C.sndRightLinear (q i) x), unop_sndRightLinear_apply]
  have hx : ∑ i, C.sndRightLinear (q i) x • p i = x := by
    simp_rw [hterm, ← C.fstPairing_smul_eq_sndPairing, ← Finset.sum_smul, hsum, one_smul]
  simpa using hx

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `P` is finitely generated as a right `B`-module. -/
theorem finite_right_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Module.Finite Bᵐᵒᵖ P :=
  let ⟨_, π, s, h⟩ := C.exists_split_right_of_one_mem_fstTraceIdeal h1
  .of_surjective π (LinearMap.surjective_of_comp_eq_id s π h)

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `P` is projective as a right `B`-module. -/
theorem projective_right_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Module.Projective Bᵐᵒᵖ P :=
  let ⟨_, π, s, h⟩ := C.exists_split_right_of_one_mem_fstTraceIdeal h1; .of_split s π h

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `Q` is finitely generated as a left `B`-module. -/
theorem finite_left_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Module.Finite B Q :=
  let ⟨_, π, s, h⟩ := C.exists_split_left_of_one_mem_fstTraceIdeal h1
  .of_surjective π (LinearMap.surjective_of_comp_eq_id s π h)

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then `Q` is projective as a left `B`-module. -/
theorem projective_left_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Module.Projective B Q :=
  let ⟨_, π, s, h⟩ := C.exists_split_left_of_one_mem_fstTraceIdeal h1; .of_split s π h

/-- Under `C.IsStrict`, `P` is a left `A`-progenerator. -/
theorem IsStrict.isProgenerator_left_fst {C : MoritaPairing R A B P Q} (h : C.IsStrict) :
    Module.IsProgenerator A P :=
  let h1 := (C.isStrict_iff.mp h).1
  let h2 : (1 : B) ∈ C.symm.fstTraceIdeal := C.symm_fstTraceIdeal.symm ▸ (C.isStrict_iff.mp h).2
  let _ := C.symm.finite_left_of_one_mem_fstTraceIdeal h2
  let _ := C.symm.projective_left_of_one_mem_fstTraceIdeal h2
  { toIsGenerator := C.isGenerator_left_of_one_mem_fstTraceIdeal h1 }

/-- Under `C.IsStrict`, `P` is a right `B`-progenerator (`Module.IsProgenerator Bᵐᵒᵖ P`). -/
theorem IsStrict.isProgenerator_right_fst {C : MoritaPairing R A B P Q} (h : C.IsStrict) :
    Module.IsProgenerator Bᵐᵒᵖ P :=
  let h1 := (C.isStrict_iff.mp h).1
  let h2 : (1 : B) ∈ C.symm.fstTraceIdeal := C.symm_fstTraceIdeal.symm ▸ (C.isStrict_iff.mp h).2
  let _ := C.finite_right_of_one_mem_fstTraceIdeal h1
  let _ := C.projective_right_of_one_mem_fstTraceIdeal h1
  { toIsGenerator := C.symm.isGenerator_right_of_one_mem_fstTraceIdeal h2 }

/-- Under `C.IsStrict`, `Q` is a left `B`-progenerator. -/
theorem IsStrict.isProgenerator_left_snd {C : MoritaPairing R A B P Q} (h : C.IsStrict) :
    Module.IsProgenerator B Q := h.symm.isProgenerator_left_fst

/-- Under `C.IsStrict`, `Q` is a right `A`-progenerator (`Module.IsProgenerator Aᵐᵒᵖ Q`). -/
theorem IsStrict.isProgenerator_right_snd {C : MoritaPairing R A B P Q} (h : C.IsStrict) :
    Module.IsProgenerator Aᵐᵒᵖ Q := h.symm.isProgenerator_right_fst
end MoritaOneGenerators

section MoritaOneBalancedTensor
variable {R A B P Q : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q)

/-- Induced `R`-linear map `P ⊗_B Q →ₗ[R] A` descending from the `B`-balanced pairing `μ`. -/
def fstBalancedLift : TauCeti.BalancedTensorProduct R B P Q →ₗ[R] A :=
  TauCeti.BalancedTensorProduct.lift C.fstPairing C.fstPairing_balance

/-- Evaluation of `C.fstBalancedLift` on a pure balanced tensor `p ⊗_B q` is `C.fstPairing p q`. -/
@[simp, grind =] theorem fstBalancedLift_tmul (p : P) (q : Q) :
    C.fstBalancedLift (TauCeti.BalancedTensorProduct.tmul R B p q) = C.fstPairing p q :=
  TauCeti.BalancedTensorProduct.lift_tmul C.fstPairing C.fstPairing_balance p q

/-- Induced `R`-linear map `Q ⊗_A P →ₗ[R] B` descending from the `A`-balanced pairing `τ`. -/
def sndBalancedLift : TauCeti.BalancedTensorProduct R A Q P →ₗ[R] B := C.symm.fstBalancedLift

/-- Evaluation of `C.sndBalancedLift` on a pure balanced tensor `q ⊗_A p` is `C.sndPairing q p`. -/
@[simp, grind =] theorem sndBalancedLift_tmul (q : Q) (p : P) :
    C.sndBalancedLift (TauCeti.BalancedTensorProduct.tmul R A q p) = C.sndPairing q p := by
  simp [sndBalancedLift]

/-- **Bass's Morita I balanced tensor theorem**: over a commutative ring `R`, if
`(1 : A) ∈ C.fstTraceIdeal`, then `C.fstBalancedLift : P ⊗_B Q →ₗ[R] A` is bijective. -/
theorem fstBalancedLift_bijective_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Function.Bijective C.fstBalancedLift := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  let ψ : A → TauCeti.BalancedTensorProduct R B P Q :=
    fun a ↦ ∑ i, TauCeti.BalancedTensorProduct.tmul R B (a • p i) (q i)
  have hop : op (∑ i, C.fstPairing (p i) (q i)) = ∑ i, op (C.fstPairing (p i) (q i)) :=
    map_sum (opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _
  have hright : Function.RightInverse ψ C.fstBalancedLift := fun a ↦ by
    simp [ψ, C.fstPairing_smul_left, ← Finset.mul_sum, hsum]
  have hleft : Function.LeftInverse ψ C.fstBalancedLift := fun z ↦ by
    induction z using TauCeti.BalancedTensorProduct.induction_on with
    | ht x y =>
      have hy : y = ∑ i, C.sndPairing y (p i) • q i := by
        simp_rw [C.sndPairing_smul_eq_fstPairing, ← Finset.sum_smul, ← hop, hsum, op_one, one_smul]
      calc ψ (C.fstBalancedLift (TauCeti.BalancedTensorProduct.tmul R B x y))
        _ = ∑ i, TauCeti.BalancedTensorProduct.tmul R B (C.fstPairing x y • p i) (q i) := by
            simp [ψ]
        _ = ∑ i, TauCeti.BalancedTensorProduct.tmul R B x (C.sndPairing y (p i) • q i) := by
            simp_rw [C.fstPairing_smul_eq_sndPairing, TauCeti.BalancedTensorProduct.balance]
        _ = TauCeti.BalancedTensorProduct.tmul R B x y := by
            simp only [← TauCeti.BalancedTensorProduct.mk_apply, ← map_sum, ← hy]
    | ha z₁ z₂ ih₁ ih₂ =>
      simp only [ψ, map_add, add_smul, TauCeti.BalancedTensorProduct.add_tmul,
        Finset.sum_add_distrib] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Balanced tensor `R`-linear equivalence `P ⊗_B Q ≃ₗ[R] A` when `(1 : A) ∈ C.fstTraceIdeal`. -/
noncomputable def fstBalancedTensorEquiv (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    TauCeti.BalancedTensorProduct R B P Q ≃ₗ[R] A :=
  LinearEquiv.ofBijective C.fstBalancedLift
    (C.fstBalancedLift_bijective_of_one_mem_fstTraceIdeal h1)

/-- Evaluation of `C.fstBalancedTensorEquiv h1` on a pure tensor `p ⊗_B q` is `C.fstPairing p q`. -/
@[simp, grind =] theorem fstBalancedTensorEquiv_tmul (h1 : (1 : A) ∈ C.fstTraceIdeal) (p : P)
    (q : Q) :
    C.fstBalancedTensorEquiv h1 (TauCeti.BalancedTensorProduct.tmul R B p q) = C.fstPairing p q :=
  C.fstBalancedLift_tmul p q

/-- Explicit inverse formula for `C.fstBalancedTensorEquiv` along `∑ i, μ(p i, q i) = 1`. -/
theorem fstBalancedTensorEquiv_symm_apply {n : ℕ} {p : Fin n → P} {q : Fin n → Q}
    (hsum : ∑ i, C.fstPairing (p i) (q i) = 1) (h1 : (1 : A) ∈ C.fstTraceIdeal) (a : A) :
    (C.fstBalancedTensorEquiv h1).symm a =
      ∑ i, TauCeti.BalancedTensorProduct.tmul R B (a • p i) (q i) := by
  apply (C.fstBalancedTensorEquiv h1).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]; simp [C.fstPairing_smul_left, ← Finset.mul_sum, hsum]

/-- Symmetric balanced tensor equivalence `Q ⊗_A P ≃ₗ[R] B` when `(1 : B) ∈ C.sndTraceIdeal`. -/
noncomputable def sndBalancedTensorEquiv (h1 : (1 : B) ∈ C.sndTraceIdeal) :
    TauCeti.BalancedTensorProduct R A Q P ≃ₗ[R] B :=
  C.symm.fstBalancedTensorEquiv (C.symm_fstTraceIdeal.symm ▸ h1)

/-- Evaluation of `C.sndBalancedTensorEquiv h1` on a pure tensor `q ⊗_A p` is `C.sndPairing q p`. -/
@[simp, grind =] theorem sndBalancedTensorEquiv_tmul (h1 : (1 : B) ∈ C.sndTraceIdeal) (q : Q)
    (p : P) :
    C.sndBalancedTensorEquiv h1 (TauCeti.BalancedTensorProduct.tmul R A q p) =
      C.sndPairing q p := by
  simp [sndBalancedTensorEquiv]

/-- Explicit inverse formula for `C.sndBalancedTensorEquiv` along `∑ j, τ(q j, p j) = 1`. -/
theorem sndBalancedTensorEquiv_symm_apply {m : ℕ} {q : Fin m → Q} {p : Fin m → P}
    (hsum : ∑ j, C.sndPairing (q j) (p j) = 1) (h1 : (1 : B) ∈ C.sndTraceIdeal) (b : B) :
    (C.sndBalancedTensorEquiv h1).symm b =
      ∑ j, TauCeti.BalancedTensorProduct.tmul R A (b • q j) (p j) :=
  C.symm.fstBalancedTensorEquiv_symm_apply (by simpa using hsum)
    (C.symm_fstTraceIdeal.symm ▸ h1) b

/-- Left `A`-equivariance of `C.fstBalancedLift` for `BalancedTensorProduct.leftModule A`. -/
theorem fstBalancedLift_smul_left [IsScalarTower R A P] [SMulCommClass A Bᵐᵒᵖ P]
    (a : A) (z : TauCeti.BalancedTensorProduct R B P Q) :
    let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := B) (M := P) (N := Q) A
    C.fstBalancedLift (a • z) = a * C.fstBalancedLift z :=
  let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := B) (M := P) (N := Q) A
  TauCeti.BalancedTensorProduct.lift_smul_left A C.fstPairing C.fstPairing_balance
    C.fstPairing_smul_left a z

/-- Right `A`-equivariance of `C.fstBalancedLift` for `BalancedTensorProduct.rightModule Aᵐᵒᵖ`. -/
theorem fstBalancedLift_smul_right [IsScalarTower R Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (a : A) (z : TauCeti.BalancedTensorProduct R B P Q) :
    let _ := TauCeti.BalancedTensorProduct.rightModule (k := R) (A := B) (M := P) (N := Q) Aᵐᵒᵖ
    C.fstBalancedLift (op a • z) = C.fstBalancedLift z * a :=
  let _ := TauCeti.BalancedTensorProduct.rightModule (k := R) (A := B) (M := P) (N := Q) Aᵐᵒᵖ
  TauCeti.BalancedTensorProduct.lift_smul_right Aᵐᵒᵖ C.fstPairing C.fstPairing_balance
    (fun s m n ↦ C.fstPairing_smul_right s.unop m n) (op a) z
end MoritaOneBalancedTensor

/-! ### 2. Hom-Module Carrier, Dual Bimodule Equivalences, and Endomorphism Isomorphisms -/

/-- Left `B`-module structure on `P →ₗ[A] M` via right multiplication of `B` on `P`. -/
@[expose, instance_reducible]
def homLeftModule (A B P M : Type*) [Semiring A] [Semiring B]
    [AddCommMonoid P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommMonoid M] [Module A M] : Module B (P →ₗ[A] M) :=
  let _ := SMulCommClass.symm A Bᵐᵒᵖ P
  { smul := fun b f ↦ f.comp (DistribSMul.toLinearMap A P (op b))
    one_smul := fun f ↦ LinearMap.ext fun p ↦ congrArg f (one_smul Bᵐᵒᵖ p)
    mul_smul := fun b₁ b₂ f ↦ LinearMap.ext fun p ↦ congrArg f (mul_smul (op b₂) (op b₁) p)
    smul_zero := fun _ ↦ LinearMap.zero_comp _
    smul_add := fun _ _ _ ↦ LinearMap.add_comp _ _ _
    add_smul := fun b₁ b₂ f ↦ LinearMap.ext fun p ↦ by
      change f ((op b₁ + op b₂) • p) = f (op b₁ • p) + f (op b₂ • p); rw [add_smul, map_add]
    zero_smul := fun f ↦ LinearMap.ext fun p ↦ by
      change f ((0 : Bᵐᵒᵖ) • p) = 0; rw [zero_smul, map_zero] }

/-- Canonical `B`-module carrier for `Hom_A(P, M)` (`P →ₗ[A] M`) used in `ModuleCat.{u} B`,
avoiding scalar diamonds with codomain `R`-actions. -/
@[ext]
structure HomMod (A B P M : Type*) [Semiring A] [Semiring B]
    [AddCommMonoid P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommMonoid M] [Module A M] where
  /-- The underlying `A`-linear map `P →ₗ[A] M`. -/
  hom : P →ₗ[A] M

namespace HomMod
variable {A B P M : Type*} [Ring A] [Ring B]
  [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup M] [Module A M]
/-- Zero map in `HomMod A B P M`. -/
instance instZero : Zero (HomMod A B P M) where zero := ⟨0⟩

/-- Pointwise addition on `HomMod A B P M`. -/
instance instAdd : Add (HomMod A B P M) where add f g := ⟨f.hom + g.hom⟩

/-- Pointwise negation on `HomMod A B P M`. -/
instance instNeg : Neg (HomMod A B P M) where neg f := ⟨-f.hom⟩

/-- Pointwise subtraction on `HomMod A B P M`. -/
instance instSub : Sub (HomMod A B P M) where sub f g := ⟨f.hom - g.hom⟩

/-- Left `B`-action on `HomMod A B P M` via right multiplication on `P`. -/
instance instSMul : SMul B (HomMod A B P M) where
  smul b f :=
    let _ := SMulCommClass.symm A Bᵐᵒᵖ P
    ⟨f.hom.comp (DistribSMul.toLinearMap A P (op b))⟩

/-- The underlying linear map of `0 : HomMod A B P M` is `0`. -/
@[simp, grind =] theorem zero_hom : (0 : HomMod A B P M).hom = 0 := (rfl)

/-- The underlying linear map of `f + g` in `HomMod A B P M` is `f.hom + g.hom`. -/
@[simp, grind =] theorem add_hom (f g : HomMod A B P M) : (f + g).hom = f.hom + g.hom := (rfl)

/-- Evaluation of `(b • f).hom` at `p` equals `f.hom (op b • p)`. -/
@[simp, grind =] theorem smul_hom_apply (b : B) (f : HomMod A B P M) (p : P) :
    (b • f).hom p = f.hom (op b • p) := (rfl)

/-- Abelian group structure on `HomMod A B P M`. -/
instance instAddCommGroup : AddCommGroup (HomMod A B P M) where
  add_assoc _ _ _ := HomMod.ext (add_assoc _ _ _)
  zero_add _ := HomMod.ext (zero_add _)
  add_zero _ := HomMod.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := HomMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := HomMod.ext (sub_eq_add_neg _ _)
  add_comm _ _ := HomMod.ext (add_comm _ _)

/-- Left `B`-module structure on `HomMod A B P M`. -/
instance instModule : Module B (HomMod A B P M) :=
  let _ := homLeftModule A B P M
  Function.Injective.module B ⟨⟨HomMod.hom, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ HomMod.ext)
    fun _ _ ↦ rfl

/-- The underlying linear map of a finite sum in `HomMod A B P M` is the sum of underlying maps. -/
@[simp, grind =] theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → HomMod A B P M) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (AddMonoidHom.mk ⟨HomMod.hom, rfl⟩ fun _ _ ↦ rfl) f s

/-- Canonical `B`-linear equivalence between `HomMod A B P M` and `(P →ₗ[A] M)`. -/
def equivLinearMap :
    let _ := homLeftModule A B P M
    HomMod A B P M ≃ₗ[B] (P →ₗ[A] M) :=
  let _ := homLeftModule A B P M
  { toFun := HomMod.hom, invFun := HomMod.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end HomMod

section DualAndEndMaps
variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q)

/-- Canonical `B`-linear map `Q →ₗ[B] (P →ₗ[A] A)`, `q ↦ (p ↦ μ(p, q))`. -/
def toLeftDual [SMulCommClass A Bᵐᵒᵖ P] :
    let _ := homLeftModule A B P A
    Q →ₗ[B] (P →ₗ[A] A) :=
  let _ := homLeftModule A B P A
  { toFun := C.fstLeftLinear
    map_add' := fun q₁ q₂ ↦ LinearMap.ext fun p ↦ by simp [map_add]
    map_smul' := fun b q ↦ LinearMap.ext fun p ↦ by
      change C.fstLeftLinear (b • q) p = C.fstLeftLinear q (op b • p)
      simp [C.fstPairing_balance] }

/-- Evaluation of `C.toLeftDual q` at `p` equals `C.fstPairing p q`. -/
@[simp, grind =] theorem toLeftDual_apply [SMulCommClass A Bᵐᵒᵖ P] (q : Q) (p : P) :
    C.toLeftDual q p = C.fstPairing p q := C.fstLeftLinear_apply q p

/-- Right `A`-equivariance of `C.toLeftDual`. -/
theorem toLeftDual_smul_right [SMulCommClass A Bᵐᵒᵖ P] (a : A) (q : Q) :
    C.toLeftDual (op a • q) = op a • C.toLeftDual q :=
  LinearMap.ext fun p ↦ by simpa using C.fstPairing_smul_right a p q

/-- `R`-linearity of `C.toLeftDual`. -/
theorem toLeftDual_smul_scalar [SMulCommClass A Bᵐᵒᵖ P] (r : R) (q : Q) :
    C.toLeftDual (r • q) = r • C.toLeftDual q :=
  LinearMap.ext fun p ↦ by simp

/-- When `(1 : B) ∈ C.sndTraceIdeal`, `C.toLeftDual : Q → (P →ₗ[A] A)` is bijective. -/
theorem toLeftDual_bijective_of_one_mem_sndTraceIdeal [SMulCommClass A Bᵐᵒᵖ P]
    (h2 : (1 : B) ∈ C.sndTraceIdeal) : Function.Bijective C.toLeftDual := by
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.1 h2
  let inv : (P →ₗ[A] A) → Q := fun φ ↦ ∑ j, op (φ (p j)) • q j
  have hop : op (∑ j, C.sndPairing (q j) (p j)) = ∑ j, op (C.sndPairing (q j) (p j)) :=
    map_sum (opAddEquiv : B ≃+ Bᵐᵒᵖ) _ _
  have hleft : Function.LeftInverse inv C.toLeftDual := fun y ↦ by
    calc inv (C.toLeftDual y) = ∑ j, op (C.fstPairing (p j) y) • q j := by simp [inv]
      _ = ∑ j, C.sndPairing (q j) (p j) • y := by simp_rw [← C.sndPairing_smul_eq_fstPairing]
      _ = y := by rw [← Finset.sum_smul, hsum, one_smul]
  have hright : Function.RightInverse inv C.toLeftDual := fun φ ↦ LinearMap.ext fun x ↦ by
    calc C.toLeftDual (inv φ) x = ∑ j, C.fstPairing x (op (φ (p j)) • q j) := by
          simp [inv, map_sum]
      _ = φ (∑ j, C.fstPairing x (q j) • p j) := by
          simp_rw [C.fstPairing_smul_right]; simp [map_sum, map_smul]
      _ = φ (op (∑ j, C.sndPairing (q j) (p j)) • x) := by
          simp_rw [C.fstPairing_smul_eq_sndPairing, ← Finset.sum_smul, ← hop]
      _ = φ x := by rw [hsum, op_one, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Canonical `B`-linear dual isomorphism `Q ≃ₗ[B] (P →ₗ[A] A)` under `1 ∈ C.sndTraceIdeal`. -/
noncomputable def toLeftDualEquiv [SMulCommClass A Bᵐᵒᵖ P] (h2 : (1 : B) ∈ C.sndTraceIdeal) :
    let _ := homLeftModule A B P A
    Q ≃ₗ[B] (P →ₗ[A] A) :=
  let _ := homLeftModule A B P A
  LinearEquiv.ofBijective C.toLeftDual (C.toLeftDual_bijective_of_one_mem_sndTraceIdeal h2)

/-- Evaluation of `C.toLeftDualEquiv h2 q` at `p` equals `C.fstPairing p q`. -/
@[simp, grind =] theorem toLeftDualEquiv_apply [SMulCommClass A Bᵐᵒᵖ P]
    (h2 : (1 : B) ∈ C.sndTraceIdeal) (q : Q) (p : P) :
    C.toLeftDualEquiv h2 q p = C.fstPairing p q := C.toLeftDual_apply q p

/-- Canonical `A`-linear dual isomorphism `P ≃ₗ[A] (Q →ₗ[B] B)` under `1 ∈ C.fstTraceIdeal`. -/
noncomputable def toRightDualEquiv [SMulCommClass B Aᵐᵒᵖ Q] (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    let _ := homLeftModule B A Q B
    P ≃ₗ[A] (Q →ₗ[B] B) := C.symm.toLeftDualEquiv (C.symm_sndTraceIdeal.symm ▸ h1)

/-- Evaluation of `C.toRightDualEquiv h1 p` at `q` equals `C.sndPairing q p`. -/
@[simp, grind =] theorem toRightDualEquiv_apply [SMulCommClass B Aᵐᵒᵖ Q]
    (h1 : (1 : A) ∈ C.fstTraceIdeal) (p : P) (q : Q) :
    C.toRightDualEquiv h1 p q = C.sndPairing q p := by
  simp [toRightDualEquiv]

section EndAlgebras
variable [IsScalarTower R A P] [IsScalarTower R Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]

/-- Canonical `R`-algebra homomorphism `Bᵐᵒᵖ →ₐ[R] Module.End A P` via right multiplication. -/
def rightEndAlgHom : Bᵐᵒᵖ →ₐ[R] Module.End A P :=
  let _ := C
  let _ := SMulCommClass.symm A Bᵐᵒᵖ P
  Algebra.lsmul R A P

/-- Evaluation of `C.rightEndAlgHom b` at `p` is the right action `b • p`. -/
@[simp, grind =] theorem rightEndAlgHom_apply (b : Bᵐᵒᵖ) (p : P) :
    C.rightEndAlgHom b p = b • p := (rfl)

/-- Under `1 ∈ C.sndTraceIdeal`, `C.rightEndAlgHom : Bᵐᵒᵖ →ₐ[R] Module.End A P` is bijective. -/
theorem rightEndAlgHom_bijective_of_one_mem_sndTraceIdeal (h2 : (1 : B) ∈ C.sndTraceIdeal) :
    Function.Bijective C.rightEndAlgHom := by
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.1 h2
  let inv : Module.End A P → Bᵐᵒᵖ := fun f ↦ op (∑ j, C.sndPairing (q j) (f (p j)))
  have hop : op (∑ j, C.sndPairing (q j) (p j)) = ∑ j, op (C.sndPairing (q j) (p j)) :=
    map_sum (opAddEquiv : B ≃+ Bᵐᵒᵖ) _ _
  have hleft : Function.LeftInverse inv C.rightEndAlgHom := fun b ↦ unop_injective <| by
    simp only [inv, unop_op, rightEndAlgHom_apply]
    have hb : ∀ j, C.sndPairing (q j) (b • p j) = C.sndPairing (q j) (p j) * b.unop :=
      fun j ↦ C.sndPairing_smul_right b.unop (q j) (p j)
    simp_rw [hb, ← Finset.sum_mul, hsum, one_mul]
  have hright : Function.RightInverse inv C.rightEndAlgHom := fun f ↦ LinearMap.ext fun x ↦ by
    change op (∑ j, C.sndPairing (q j) (f (p j))) • x = f x
    have hop_f : op (∑ j, C.sndPairing (q j) (f (p j))) = ∑ j, op (C.sndPairing (q j) (f (p j))) :=
      map_sum (opAddEquiv : B ≃+ Bᵐᵒᵖ) _ _
    rw [hop_f, Finset.sum_smul]
    simp_rw [← C.fstPairing_smul_eq_sndPairing, ← f.map_smul, ← map_sum,
      C.fstPairing_smul_eq_sndPairing, ← Finset.sum_smul, ← hop, hsum, op_one, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Endomorphism `R`-algebra isomorphism `Bᵐᵒᵖ ≃ₐ[R] Module.End A P` under `1 ∈ C.sndTraceIdeal`. -/
noncomputable def rightEndAlgEquiv (h2 : (1 : B) ∈ C.sndTraceIdeal) : Bᵐᵒᵖ ≃ₐ[R] Module.End A P :=
  AlgEquiv.ofBijective C.rightEndAlgHom (C.rightEndAlgHom_bijective_of_one_mem_sndTraceIdeal h2)

/-- Evaluation of `C.rightEndAlgEquiv h2 b` at `p` is the right action `b • p`. -/
@[simp, grind =] theorem rightEndAlgEquiv_apply (h2 : (1 : B) ∈ C.sndTraceIdeal) (b : Bᵐᵒᵖ)
    (p : P) : C.rightEndAlgEquiv h2 b p = b • p := (rfl)

/-- Canonical `R`-algebra homomorphism `A →ₐ[R] Module.End Bᵐᵒᵖ P` via left multiplication. -/
def leftEndAlgHom : A →ₐ[R] Module.End Bᵐᵒᵖ P :=
  let _ := C
  Algebra.lsmul R Bᵐᵒᵖ P

/-- Evaluation of `C.leftEndAlgHom a` at `p` is the left action `a • p`. -/
@[simp, grind =] theorem leftEndAlgHom_apply (a : A) (p : P) : C.leftEndAlgHom a p = a • p := (rfl)

/-- When `(1 : A) ∈ C.fstTraceIdeal`, `C.leftEndAlgHom : A →ₐ[R] Module.End Bᵐᵒᵖ P` is bijective. -/
theorem leftEndAlgHom_bijective_of_one_mem_fstTraceIdeal (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    Function.Bijective C.leftEndAlgHom := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  let inv : Module.End Bᵐᵒᵖ P → A := fun f ↦ ∑ i, C.fstPairing (f (p i)) (q i)
  have hleft : Function.LeftInverse inv C.leftEndAlgHom := fun a ↦ by
    simp [inv, C.fstPairing_smul_left, ← Finset.mul_sum, hsum]
  have hright : Function.RightInverse inv C.leftEndAlgHom := fun f ↦ LinearMap.ext fun x ↦ by
    change (∑ i, C.fstPairing (f (p i)) (q i)) • x = f x
    rw [Finset.sum_smul]
    simp_rw [C.fstPairing_smul_eq_sndPairing, ← f.map_smul, ← map_sum,
      ← C.fstPairing_smul_eq_sndPairing, ← Finset.sum_smul, hsum, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Endomorphism `R`-algebra isomorphism `A ≃ₐ[R] Module.End Bᵐᵒᵖ P` under `1 ∈ C.fstTraceIdeal`. -/
noncomputable def leftEndAlgEquiv (h1 : (1 : A) ∈ C.fstTraceIdeal) : A ≃ₐ[R] Module.End Bᵐᵒᵖ P :=
  AlgEquiv.ofBijective C.leftEndAlgHom (C.leftEndAlgHom_bijective_of_one_mem_fstTraceIdeal h1)

/-- Evaluation of `C.leftEndAlgEquiv h1 a` at `p` is the left action `a • p`. -/
@[simp, grind =] theorem leftEndAlgEquiv_apply (h1 : (1 : A) ∈ C.fstTraceIdeal) (a : A) (p : P) :
    C.leftEndAlgEquiv h1 a p = a • p := (rfl)
end EndAlgebras
end DualAndEndMaps

/-! ### 3. Representable Morita Equivalence and Balanced-Tensor Hom Comparison -/

section MoritaEquivalenceFunctors
universe u
variable {R : Type*} [CommSemiring R] {A B P Q : Type u} [Ring A] [Algebra R A]
  [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]

/-- The representable functor `C.homP : ModuleCat.{u} A ⥤ ModuleCat.{u} B` sending `M` to
`HomMod A B P M` (`P →ₗ[A] M` with `B` acting via right multiplication on `P`). -/
@[expose]
def homP [SMulCommClass A Bᵐᵒᵖ P] (_C : MoritaPairing R A B P Q) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj M := ModuleCat.of B (HomMod A B P M)
  map g := ModuleCat.ofHom
    { toFun := fun f ↦ ⟨g.hom.comp f.hom⟩,
      map_add' := fun f₁ f₂ ↦ HomMod.ext (LinearMap.comp_add f₁.hom f₂.hom g.hom),
      map_smul' := fun _ _ ↦ HomMod.ext (LinearMap.comp_assoc _ _ _) }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ HomMod.ext rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ HomMod.ext rfl

/-- Action of `C.homP.map g` on `f : HomMod A B P M₁` postcomposes with `g.hom`. -/
@[simp, grind =] theorem homP_map_hom_apply [SMulCommClass A Bᵐᵒᵖ P] (C : MoritaPairing R A B P Q)
    {M₁ M₂ : ModuleCat.{u} A} (g : M₁ ⟶ M₂) (f : HomMod A B P M₁) (p : P) :
    ((C.homP.map g).hom f).hom p = g.hom (f.hom p) := (rfl)

/-- `C.homP` is an `R`-linear functor. -/
instance instLinearHomP [IsScalarTower R A P] [IsScalarTower R Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    (C : MoritaPairing R A B P Q) : C.homP.Linear R where
  map_smul {M₁ _} g r := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ HomMod.ext <|
      LinearMap.ext fun p ↦ by
    let f' : HomMod A B P M₁ := f
    change algebraMap R A r • g.hom (f'.hom p) = g.hom (f'.hom (op (algebraMap R B r) • p))
    have hr : op (algebraMap R B r) • p = r • p := algebraMap_smul Bᵐᵒᵖ r p
    rw [hr, ← IsScalarTower.algebraMap_smul A r p, f'.hom.map_smul, g.hom.map_smul]

/-- The dual representable functor `C.homQ : ModuleCat.{u} B ⥤ ModuleCat.{u} A` sending `N` to
`HomMod B A Q N` (`Q →ₗ[B] N` with `A` acting via right multiplication on `Q`). -/
@[expose]
def homQ [SMulCommClass B Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q) :
    ModuleCat.{u} B ⥤ ModuleCat.{u} A := C.symm.homP

/-- `C.homQ` is an `R`-linear functor. -/
instance instLinearHomQ [IsScalarTower R B Q] [IsScalarTower R Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) : C.homQ.Linear R := C.symm.instLinearHomP

/-- Natural `A`-linear unit map `η_M : M →ₗ[A] C.homQ.obj (C.homP.obj M)`. -/
def homUnitHom [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) (M : ModuleCat.{u} A) :
    M →ₗ[A] HomMod B A Q (HomMod A B P M) where
  toFun m :=
    ⟨{ toFun := fun q ↦ ⟨⟨⟨fun p ↦ C.fstPairing p q • m, fun _ _ ↦ by simp [add_smul]⟩,
         fun _ _ ↦ by simp [C.fstPairing_smul_left, mul_smul]⟩⟩,
       map_add' := fun _ _ ↦ HomMod.ext <| LinearMap.ext fun _ ↦ by simp [add_smul],
       map_smul' := fun b q ↦ HomMod.ext <| LinearMap.ext fun p ↦
         congrArg (· • m) (C.fstPairing_balance b p q).symm }⟩
  map_add' m₁ m₂ := HomMod.ext <| LinearMap.ext fun q ↦ HomMod.ext <| LinearMap.ext fun p ↦
    smul_add (C.fstPairing p q) m₁ m₂
  map_smul' a m := HomMod.ext <| LinearMap.ext fun q ↦ HomMod.ext <| LinearMap.ext fun p ↦ by
    change C.fstPairing p q • (a • m) = C.fstPairing p (op a • q) • m
    rw [C.fstPairing_smul_right, mul_smul]

/-- Evaluation of `C.homUnitHom M m` at `q : Q` and `p : P` equals `C.fstPairing p q • m`. -/
@[simp, grind =] theorem homUnitHom_apply [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) (M : ModuleCat.{u} A) (m : M) (q : Q) (p : P) :
    ((C.homUnitHom M m).hom q).hom p = C.fstPairing p q • m := (rfl)

/-- When `(1 : A) ∈ C.fstTraceIdeal`, `C.homUnitHom M` is bijective for every `M`. -/
theorem homUnitHom_bijective_of_one_mem_fstTraceIdeal
    [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) (h1 : (1 : A) ∈ C.fstTraceIdeal) (M : ModuleCat.{u} A) :
    Function.Bijective (C.homUnitHom M) := by
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.1 h1
  have hop : op (∑ i, C.fstPairing (p i) (q i)) = ∑ i, op (C.fstPairing (p i) (q i)) :=
    map_sum (opAddEquiv : A ≃+ Aᵐᵒᵖ) _ _
  let inv : HomMod B A Q (HomMod A B P M) → M := fun Φ ↦ ∑ i, (Φ.hom (q i)).hom (p i)
  have hleft : Function.LeftInverse inv (C.homUnitHom M) := fun m ↦ by
    simp [inv, ← Finset.sum_smul, hsum]
  have hright : Function.RightInverse inv (C.homUnitHom M) := fun Φ ↦
    HomMod.ext <| LinearMap.ext fun y ↦ HomMod.ext <| LinearMap.ext fun x ↦ by
      change C.fstPairing x y • ∑ i : Fin n, (Φ.hom (q i)).hom (p i) = (Φ.hom y).hom x
      rw [Finset.smul_sum]
      have hstep : ∀ i : Fin n, C.fstPairing x y • (Φ.hom (q i)).hom (p i) =
          (Φ.hom (C.sndPairing y (p i) • q i)).hom x := fun i ↦ by
        rw [← (Φ.hom (q i)).hom.map_smul, C.fstPairing_smul_eq_sndPairing, ← HomMod.smul_hom_apply,
          ← Φ.hom.map_smul]
      simp_rw [hstep]
      rw [show (∑ i : Fin n, (Φ.hom (C.sndPairing y (p i) • q i)).hom x) =
          (Φ.hom (∑ i : Fin n, C.sndPairing y (p i) • q i)).hom x by
        rw [map_sum, HomMod.sum_hom, LinearMap.sum_apply]]
      have hy : ∑ i : Fin n, C.sndPairing y (p i) • q i = y := by
        simp_rw [C.sndPairing_smul_eq_fstPairing, ← Finset.sum_smul, ← hop, hsum, op_one, one_smul]
      rw [hy]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Natural unit isomorphism `𝟭 (ModuleCat.{u} A) ≅ C.homP ⋙ C.homQ` under `1 ∈ C.fstTraceIdeal`. -/
noncomputable def homUnitIso [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) (h1 : (1 : A) ∈ C.fstTraceIdeal) :
    𝟭 (ModuleCat.{u} A) ≅ C.homP ⋙ C.homQ :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofBijective (C.homUnitHom M)
      (C.homUnitHom_bijective_of_one_mem_fstTraceIdeal h1 M)).toModuleIso)
    fun g ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ HomMod.ext <| LinearMap.ext fun q ↦
      HomMod.ext <| LinearMap.ext fun p ↦ (g.hom.map_smul (C.fstPairing p q) m).symm

/-- Counit isomorphism `C.homQ ⋙ C.homP ≅ 𝟭 (ModuleCat.{u} B)` under `1 ∈ C.sndTraceIdeal`. -/
noncomputable def homCounitIso [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : MoritaPairing R A B P Q) (h2 : (1 : B) ∈ C.sndTraceIdeal) :
    C.homQ ⋙ C.homP ≅ 𝟭 (ModuleCat.{u} B) :=
  (C.symm.homUnitIso (C.symm_fstTraceIdeal.symm ▸ h2)).symm

section StrictEquivalence
variable [IsScalarTower R A P] [IsScalarTower R Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [SMulCommClass B Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q)

/-- **Bass's Morita I categorical equivalence**: for a strict `R`-linear Morita pairing `C` in a
common universe `u`, `C.homP` and `C.homQ` form an explicit `MoritaEquivalence R A B`. -/
noncomputable def moritaEquivalence (h : C.IsStrict) : MoritaEquivalence R A B where
  eqv := .mk' C.homP C.homQ (C.homUnitIso (C.isStrict_iff.mp h).1)
    (C.homCounitIso (C.isStrict_iff.mp h).2) fun M ↦
    ModuleCat.hom_ext <| LinearMap.ext fun f ↦ by
      let h2 : (1 : B) ∈ C.symm.fstTraceIdeal := C.symm_fstTraceIdeal.symm ▸ (C.isStrict_iff.mp h).2
      let eSymm := LinearEquiv.ofBijective (C.symm.homUnitHom (C.homP.obj M))
        (C.symm.homUnitHom_bijective_of_one_mem_fstTraceIdeal h2 (C.homP.obj M))
      apply eSymm.injective
      refine (eSymm.apply_symm_apply _).trans ?_
      let f' : HomMod A B P M := f
      refine HomMod.ext <| LinearMap.ext fun p ↦ HomMod.ext <| LinearMap.ext fun q ↦
        HomMod.ext <| LinearMap.ext fun x ↦ ?_
      change C.fstPairing x q • f'.hom p = f'.hom (op (C.symm.fstPairing q p) • x)
      rw [C.symm_fstPairing, ← f'.hom.map_smul, C.fstPairing_smul_eq_sndPairing]
  linear := C.instLinearHomP

/-- The forward functor of `C.moritaEquivalence h` is `C.homP`. -/
@[simp, grind =] theorem moritaEquivalence_functor (h : C.IsStrict) :
    (C.moritaEquivalence h).eqv.functor = C.homP := (rfl)

/-- The inverse functor of `C.moritaEquivalence h` is `C.homQ`. -/
@[simp, grind =] theorem moritaEquivalence_inverse (h : C.IsStrict) :
    (C.moritaEquivalence h).eqv.inverse = C.homQ := (rfl)

/-- Every strict `R`-linear Morita pairing in universe `u` witnesses `IsMoritaEquivalent R A B`. -/
theorem isMoritaEquivalent (h : C.IsStrict) : IsMoritaEquivalent R A B :=
  ⟨⟨C.moritaEquivalence h⟩⟩
end StrictEquivalence
end MoritaEquivalenceFunctors

section BalancedTensorHomComparison
variable {R A B P Q : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] (C : MoritaPairing R A B P Q)

private def balancedHomBilinear (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] : Q →ₗ[R] M →ₗ[R] (P →ₗ[A] M) where
  toFun q :=
    { toFun := fun m ↦ ⟨⟨fun p ↦ C.fstPairing p q • m, fun _ _ ↦ by simp [add_smul]⟩,
        fun _ _ ↦ by simp [C.fstPairing_smul_left, mul_smul]⟩,
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun p ↦ smul_add (C.fstPairing p q) m₁ m₂,
      map_smul' := fun r m ↦ LinearMap.ext fun p ↦ smul_comm (C.fstPairing p q) r m }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' r q := LinearMap.ext fun m ↦ LinearMap.ext fun p ↦ by
    change C.fstPairing p (r • q) • m = r • (C.fstPairing p q • m); rw [map_smul, smul_assoc]

private lemma balancedHomBilinear_balance (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (a : A) (q : Q) (m : M) :
    C.balancedHomBilinear M (op a • q) m = C.balancedHomBilinear M q (a • m) :=
  LinearMap.ext fun p ↦ by
    change C.fstPairing p (op a • q) • m = C.fstPairing p q • (a • m)
    rw [C.fstPairing_smul_right, mul_smul]

variable [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q]
section FstBalancedHom
variable [IsScalarTower R B Q]
/-- Natural `B`-linear comparison map `Q ⊗_A M →ₗ[B] (P →ₗ[A] M)` sending `q ⊗ m` to
`p ↦ μ(p, q) • m` for any `R`-central left `A`-module `M`. -/
def balancedTensorToHom (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] :
    let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := A) (M := Q) (N := M) B
    let _ := homLeftModule A B P M
    TauCeti.BalancedTensorProduct R A Q M →ₗ[B] (P →ₗ[A] M) :=
  let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := A) (M := Q) (N := M) B
  let _ := homLeftModule A B P M
  let liftR := TauCeti.BalancedTensorProduct.lift (C.balancedHomBilinear M)
    (C.balancedHomBilinear_balance M)
  { toFun := liftR, map_add' := liftR.map_add',
    map_smul' := fun b z ↦ TauCeti.BalancedTensorProduct.lift_smul_left B (C.balancedHomBilinear M)
      (C.balancedHomBilinear_balance M)
      (fun b' q m ↦ LinearMap.ext fun p ↦ congrArg (· • m) (C.fstPairing_balance b' p q).symm) b z }

/-- Evaluation of `C.balancedTensorToHom M` on a pure tensor `q ⊗_A m` at `p` is
`C.fstPairing p q • m`. -/
@[simp, grind =] theorem balancedTensorToHom_tmul {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] (q : Q) (m : M) (p : P) :
    C.balancedTensorToHom M (TauCeti.BalancedTensorProduct.tmul R A q m) p =
      C.fstPairing p q • m := by
  change (TauCeti.BalancedTensorProduct.lift (C.balancedHomBilinear M)
    (C.balancedHomBilinear_balance M) (TauCeti.BalancedTensorProduct.tmul R A q m)) p =
    C.fstPairing p q • m
  rw [TauCeti.BalancedTensorProduct.lift_tmul]; rfl

/-- When `(1 : B) ∈ C.sndTraceIdeal`, `C.balancedTensorToHom M : Q ⊗_A M → (P →ₗ[A] M)` is
bijective for every `R`-central left `A`-module `M`. -/
theorem balancedTensorToHom_bijective_of_one_mem_sndTraceIdeal (h2 : (1 : B) ∈ C.sndTraceIdeal)
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] :
    Function.Bijective (C.balancedTensorToHom M) := by
  obtain ⟨_, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.1 h2
  have hop : op (∑ j, C.sndPairing (q j) (p j)) = ∑ j, op (C.sndPairing (q j) (p j)) :=
    map_sum (opAddEquiv : B ≃+ Bᵐᵒᵖ) _ _
  let inv : (P →ₗ[A] M) → TauCeti.BalancedTensorProduct R A Q M :=
    fun f ↦ ∑ j, TauCeti.BalancedTensorProduct.tmul R A (q j) (f (p j))
  have hright : Function.RightInverse inv (C.balancedTensorToHom M) := fun f ↦
    LinearMap.ext fun x ↦ by
      simp only [inv, map_sum, LinearMap.sum_apply, balancedTensorToHom_tmul]
      calc ∑ j, C.fstPairing x (q j) • f (p j)
        _ = f (∑ j, C.fstPairing x (q j) • p j) := by simp [map_sum, map_smul]
        _ = f (op (∑ j, C.sndPairing (q j) (p j)) • x) := by
            simp_rw [C.fstPairing_smul_eq_sndPairing, ← Finset.sum_smul, ← hop]
        _ = f x := by rw [hsum, op_one, one_smul]
  have hleft : Function.LeftInverse inv (C.balancedTensorToHom M) := fun z ↦ by
    induction z using TauCeti.BalancedTensorProduct.induction_on with
    | ht y x =>
      calc inv (C.balancedTensorToHom M (TauCeti.BalancedTensorProduct.tmul R A y x))
        _ = ∑ j, TauCeti.BalancedTensorProduct.tmul R A (q j) (C.fstPairing (p j) y • x) := by
            simp [inv]
        _ = ∑ j, TauCeti.BalancedTensorProduct.tmul R A (C.sndPairing (q j) (p j) • y) x := by
            simp_rw [← TauCeti.BalancedTensorProduct.balance, ← C.sndPairing_smul_eq_fstPairing]
        _ = TauCeti.BalancedTensorProduct.tmul R A y x := by
            simp only [← TauCeti.BalancedTensorProduct.mk_apply, ← LinearMap.sum_apply, ← map_sum,
              ← Finset.sum_smul, hsum, one_smul]
    | ha z₁ z₂ ih₁ ih₂ =>
      simp only [inv, map_add, LinearMap.add_apply, TauCeti.BalancedTensorProduct.tmul_add,
        Finset.sum_add_distrib] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Natural `B`-linear equivalence `Q ⊗_A M ≃ₗ[B] (P →ₗ[A] M)` under `1 ∈ C.sndTraceIdeal`. -/
noncomputable def balancedTensorHomEquiv (h2 : (1 : B) ∈ C.sndTraceIdeal)
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] :
    let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := A) (M := Q) (N := M) B
    let _ := homLeftModule A B P M
    TauCeti.BalancedTensorProduct R A Q M ≃ₗ[B] (P →ₗ[A] M) :=
  let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := A) (M := Q) (N := M) B
  let _ := homLeftModule A B P M
  LinearEquiv.ofBijective (C.balancedTensorToHom M)
    (C.balancedTensorToHom_bijective_of_one_mem_sndTraceIdeal h2 M)

/-- Evaluation of `C.balancedTensorHomEquiv h2 M` on `q ⊗_A m` at `p` is `C.fstPairing p q • m`. -/
@[simp, grind =] theorem balancedTensorHomEquiv_tmul (h2 : (1 : B) ∈ C.sndTraceIdeal)
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (q : Q) (m : M) (p : P) :
    C.balancedTensorHomEquiv h2 M (TauCeti.BalancedTensorProduct.tmul R A q m) p =
      C.fstPairing p q • m := C.balancedTensorToHom_tmul q m p

end FstBalancedHom

/-- Symmetric `A`-linear equivalence `P ⊗_B N ≃ₗ[A] (Q →ₗ[B] N)` under `1 ∈ C.fstTraceIdeal`. -/
noncomputable def sndBalancedTensorHomEquiv [IsScalarTower R A P] (h1 : (1 : A) ∈ C.fstTraceIdeal)
    (N : Type*) [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] :
    let _ := TauCeti.BalancedTensorProduct.leftModule (k := R) (A := B) (M := P) (N := N) A
    let _ := homLeftModule B A Q N
    TauCeti.BalancedTensorProduct R B P N ≃ₗ[A] (Q →ₗ[B] N) :=
  C.symm.balancedTensorHomEquiv (C.symm_sndTraceIdeal.symm ▸ h1) N

/-- Evaluation of `C.sndBalancedTensorHomEquiv h1 N` on `p ⊗_B n` at `q` is
`C.sndPairing q p • n`. -/
@[simp, grind =] theorem sndBalancedTensorHomEquiv_tmul [IsScalarTower R A P]
    (h1 : (1 : A) ∈ C.fstTraceIdeal) {N : Type*} [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] (p : P) (n : N) (q : Q) :
    C.sndBalancedTensorHomEquiv h1 N (TauCeti.BalancedTensorProduct.tmul R B p n) q =
      C.sndPairing q p • n := by
  simp [sndBalancedTensorHomEquiv]
end BalancedTensorHomComparison

/-! ### 4. Domain-Authentic `[Nontrivial]` Strict and Non-Strict Witnesses over `ℤ` -/

section IntWitnesses
/-- Positive strict witness: `ofModule ℤ ℤ (Fin 2 → ℤ)` is strict. -/
theorem isStrict_ofModule_int_fin_two : (ofModule ℤ ℤ (Fin 2 → ℤ)).IsStrict :=
  (isStrict_ofModule_iff (R := ℤ) (A := ℤ) (P := Fin 2 → ℤ)).mpr inferInstance

/-- `ofModule ℤ ℤ (Fin 2 → ℤ)` realizes `IsMoritaEquivalent ℤ ℤ (Module.End ℤ (Fin 2 → ℤ))ᵐᵒᵖ`. -/
theorem isMoritaEquivalent_int_end_fin_two_op :
    IsMoritaEquivalent ℤ ℤ (Module.End ℤ (Fin 2 → ℤ))ᵐᵒᵖ :=
  (ofModule ℤ ℤ (Fin 2 → ℤ)).isMoritaEquivalent isStrict_ofModule_int_fin_two

/-- The even-integer ideal `2ℤ = Ideal.span {(2 : ℤ)}`. -/
abbrev twoIntIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

/-- Right `ℤ`-module structure (`Module ℤᵐᵒᵖ`) on `2ℤ`. -/
scoped instance instModuleOpTwoIntIdeal : Module ℤᵐᵒᵖ ↥twoIntIdeal :=
  let _ : SMul ℤᵐᵒᵖ ↥twoIntIdeal :=
      ⟨fun a x ↦ ⟨x.val * a.unop, twoIntIdeal.mul_mem_right a.unop x.property⟩⟩
  Function.Injective.module ℤᵐᵒᵖ twoIntIdeal.subtype.toAddMonoidHom Subtype.val_injective
    (fun _ _ ↦ rfl)

/-- Scalar tower `ℤ → ℤᵐᵒᵖ → ↥twoIntIdeal`. -/
scoped instance instIsScalarTowerOpTwoIntIdeal : IsScalarTower ℤ ℤᵐᵒᵖ ↥twoIntIdeal where
  smul_assoc r a x := Subtype.ext (mul_smul_comm r x.val a.unop)

/-- Commutativity between left and right `ℤ`-actions on `↥twoIntIdeal`. -/
scoped instance instSMulCommClassTwoIntIdeal : SMulCommClass ℤ ℤᵐᵒᵖ ↥twoIntIdeal where
  smul_comm a b x := Subtype.ext (mul_assoc a x.val b.unop).symm

/-- Nontriviality of `2ℤ`. -/
scoped instance instNontrivialTwoIntIdeal : Nontrivial ↥twoIntIdeal :=
  ⟨⟨2, Ideal.mem_span_singleton_self 2⟩, 0, fun h ↦ by
    have hv := congrArg Subtype.val h; norm_num at hv⟩

/-- Faithfulness of `2ℤ` as a `ℤ`-module. -/
scoped instance instFaithfulSMulTwoIntIdeal : FaithfulSMul ℤ ↥twoIntIdeal where
  eq_of_smul_eq_smul {r s} hrs := by
    have h2 := congrArg Subtype.val (hrs ⟨2, Ideal.mem_span_singleton_self 2⟩)
    change r * 2 = s * 2 at h2; omega

/-- `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] ↥twoIntIdeal` sending `n ↦ 2 * n`. -/
def intEquivTwoIntIdeal : ℤ ≃ₗ[ℤ] ↥twoIntIdeal where
  toFun n := ⟨2 * n, Ideal.mem_span_singleton.mpr ⟨n, rfl⟩⟩
  invFun x := x.val / 2
  left_inv n := Int.mul_ediv_cancel_left n (by decide : (2 : ℤ) ≠ 0)
  right_inv x := Subtype.ext <| by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp x.property; change 2 * (x.val / 2) = x.val; omega
  map_add' m n := Subtype.ext (mul_add 2 m n)
  map_smul' r n := Subtype.ext <| by change 2 * (r * n) = r * (2 * n); ring

/-- Multiplication Morita pairing `(ℤ, ℤ, 2ℤ, ℤ, μ, τ)` over `ℤ`. -/
def twoIntMoritaPairing : MoritaPairing ℤ ℤ ℤ ↥twoIntIdeal ℤ where
  fstPairing :=
    { toFun := fun x ↦ ⟨⟨fun y ↦ x.val * y, mul_add x.val⟩, fun r y ↦ mul_smul_comm r x.val y⟩,
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_mul x₁.val x₂.val y,
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ smul_mul_assoc r x.val y }
  sndPairing :=
    { toFun := fun y ↦ ⟨⟨fun x ↦ y * x.val, fun x₁ x₂ ↦ mul_add y x₁.val x₂.val⟩,
        fun r x ↦ mul_smul_comm r y x.val⟩,
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ add_mul y₁ y₂ x.val,
      map_smul' := fun r y ↦ LinearMap.ext fun x ↦ smul_mul_assoc r y x.val }
  fstPairing_smul_left a x y := mul_assoc a x.val y
  fstPairing_smul_right a x y := (mul_assoc x.val y a).symm
  fstPairing_balance b x y := mul_assoc x.val b y
  sndPairing_smul_left b y x := mul_assoc b y x.val
  sndPairing_smul_right b y x := (mul_assoc y x.val b).symm
  sndPairing_balance a y x := mul_assoc y a x.val
  fstPairing_smul_eq_sndPairing x x' y := Subtype.ext (mul_assoc x.val y x'.val)
  sndPairing_smul_eq_fstPairing y y' x := mul_assoc y x.val y'

/-- `(1 : ℤ) ∉ twoIntMoritaPairing.fstTraceIdeal`, since every elementary pairing is even. -/
theorem one_notMem_fstTraceIdeal_twoIntMoritaPairing :
    (1 : ℤ) ∉ twoIntMoritaPairing.fstTraceIdeal := by
  rw [twoIntMoritaPairing.mem_fstTraceIdeal_iff]
  rintro ⟨n, p, q, hsum⟩
  have hdvd : (2 : ℤ) ∣ ∑ i, twoIntMoritaPairing.fstPairing (p i) (q i) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp (p i).property) (q i)
  rw [hsum] at hdvd; omega

/-- `(1 : ℤ) ∉ twoIntMoritaPairing.sndTraceIdeal`. -/
theorem one_notMem_sndTraceIdeal_twoIntMoritaPairing :
    (1 : ℤ) ∉ twoIntMoritaPairing.sndTraceIdeal := by
  rw [twoIntMoritaPairing.mem_sndTraceIdeal_iff]; rintro ⟨_, q, p, hsum⟩
  have hdvd : (2 : ℤ) ∣ ∑ j, twoIntMoritaPairing.sndPairing (q j) (p j) :=
    Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp (p j).property) (q j)
  rw [hsum] at hdvd; omega

/-- `twoIntMoritaPairing` is not strict despite `2ℤ` and `ℤ` being faithful free `ℤ`-modules. -/
theorem not_isStrict_twoIntMoritaPairing : ¬ twoIntMoritaPairing.IsStrict :=
  fun h ↦ one_notMem_fstTraceIdeal_twoIntMoritaPairing (twoIntMoritaPairing.isStrict_iff.mp h).1
end IntWitnesses

end Algebra.MoritaPairing
