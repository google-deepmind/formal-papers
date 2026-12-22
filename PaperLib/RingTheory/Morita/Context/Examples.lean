module

public import PaperLib.RingTheory.Azumaya.Progenerator
public import PaperLib.RingTheory.Morita.Context.Defs
public import TauCeti.RingTheory.Idempotents.Module

import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Morita.Corner.Basic

/-!
# Standard Endomorphism and Idempotent-Corner Morita Pairings

This module constructs the two fundamental examples of `R`-linear Morita pairings:
1. The standard endomorphism pairing `Algebra.MoritaPairing.ofModule R A P` between `A` and
   `(Module.End A P)ᵐᵒᵖ`, whose strictness characterizes left `A`-progenerators.
2. The idempotent-corner pairing `Algebra.MoritaPairing.ofIdempotent R he` between `A` and
   `he.Corner` (`e A e`), whose strictness characterizes full idempotents
   `TwoSidedIdeal.span {e} = ⊤`.

## Main declarations

* `Algebra.MoritaPairing.ofModule`, `Algebra.MoritaPairing.asIdeal_fstTraceIdeal_ofModule`,
  `Algebra.MoritaPairing.one_mem_fstTraceIdeal_ofModule_iff`,
  `Algebra.MoritaPairing.one_mem_sndTraceIdeal_ofModule_iff`,
  `Algebra.MoritaPairing.isStrict_ofModule_iff`
* `Algebra.MoritaPairing.ofIdempotent`, `Algebra.MoritaPairing.one_mem_sndTraceIdeal_ofIdempotent`,
  `Algebra.MoritaPairing.sndTraceIdeal_ofIdempotent`,
  `Algebra.MoritaPairing.fstTraceIdeal_ofIdempotent`,
  `Algebra.MoritaPairing.isStrict_ofIdempotent_iff`
-/

public section

open MulOpposite
open scoped Pointwise

/-! ### Standard Endomorphism Pairings -/

section EndomorphismPairing
namespace Module.End
/-- Right action of `(Module.End A P)ᵐᵒᵖ` on a left `A`-module `P`. -/
instance instModuleOpOp (A P : Type*) [Semiring A] [AddCommMonoid P]
    [Module A P] : Module (Module.End A P)ᵐᵒᵖᵐᵒᵖ P :=
  Module.compHom P (RingEquiv.opOp (Module.End A P)).symm.toRingHom

/-- Evaluation of the opposite right action of `(Module.End A P)ᵐᵒᵖ` on `P`. -/
@[simp, grind =] theorem op_smul_eq_apply {A P : Type*} [Semiring A]
    [AddCommMonoid P] [Module A P] (b : (Module.End A P)ᵐᵒᵖ) (p : P) : op b • p = b.unop p := (rfl)

/-- Scalar tower `R → (Module.End A P)ᵐᵒᵖᵐᵒᵖ → P`. -/
instance instIsScalarTowerOpOp (R A P : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] :
    IsScalarTower R (Module.End A P)ᵐᵒᵖᵐᵒᵖ P where smul_assoc _ _ _ := rfl

/-- Commutativity between left `A`-action and right `(Module.End A P)ᵐᵒᵖ`-action on `P`. -/
instance instSMulCommClassOpOp (A P : Type*) [Semiring A] [AddCommMonoid P]
    [Module A P] : SMulCommClass A (Module.End A P)ᵐᵒᵖᵐᵒᵖ P where
  smul_comm a b p := (b.unop.unop.map_smul a p).symm
end Module.End

namespace LinearMap
/-- Left action of `(Module.End A P)ᵐᵒᵖ` on `P →ₗ[A] A` by precomposition. -/
instance instSMulEndOpDual (A P : Type*) [Semiring A] [AddCommMonoid P]
    [Module A P] : SMul (Module.End A P)ᵐᵒᵖ (P →ₗ[A] A) where smul b φ := φ.comp b.unop

/-- Evaluation of the precomposition action of `(Module.End A P)ᵐᵒᵖ` on `P →ₗ[A] A`. -/
@[simp, grind =] theorem endOp_smul_apply {A P : Type*} [Semiring A]
    [AddCommMonoid P] [Module A P] (b : (Module.End A P)ᵐᵒᵖ) (φ : P →ₗ[A] A) (p : P) :
    (b • φ) p = φ (b.unop p) := (rfl)

/-- Left `(Module.End A P)ᵐᵒᵖ`-module structure on `P →ₗ[A] A` by precomposition. -/
instance instModuleEndOpDual (A P : Type*) [Semiring A] [AddCommMonoid P]
    [Module A P] : Module (Module.End A P)ᵐᵒᵖ (P →ₗ[A] A) where
  one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_zero _ := rfl; smul_add _ _ _ := rfl
  add_smul f g φ := LinearMap.ext fun p ↦ map_add φ (f.unop p) (g.unop p)
  zero_smul φ := LinearMap.comp_zero φ

/-- Scalar tower `R → (Module.End A P)ᵐᵒᵖ → (P →ₗ[A] A)`. -/
instance instIsScalarTowerEndOpDual (R A P : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] :
    IsScalarTower R (Module.End A P)ᵐᵒᵖ (P →ₗ[A] A) where
  smul_assoc r b φ := LinearMap.ext fun p ↦ φ.map_smul_of_tower r (b.unop p)

/-- Commutativity between left `(Module.End A P)ᵐᵒᵖ`-action and right `A`-action on `P →ₗ[A] A`. -/
instance instSMulCommClassEndOpDual (A P : Type*) [Semiring A] [AddCommMonoid P]
    [Module A P] : SMulCommClass (Module.End A P)ᵐᵒᵖ Aᵐᵒᵖ (P →ₗ[A] A) where
  smul_comm _ _ _ := LinearMap.ext fun _ ↦ rfl
end LinearMap

namespace Algebra.MoritaPairing
section OfModuleDefs
variable (R A P : Type*) [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]

/-- The **standard endomorphism Morita pairing** `MoritaPairing.ofModule R A P` of an `R`-central
left `A`-module `P`, pairing `P` and `P →ₗ[A] A` between `A` and `(Module.End A P)ᵐᵒᵖ`. -/
def ofModule : MoritaPairing R A (Module.End A P)ᵐᵒᵖ P (P →ₗ[A] A) where
  fstPairing :=
    ⟨⟨fun p ↦ ⟨⟨fun φ ↦ φ p, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun p₁ p₂ ↦ LinearMap.ext fun φ ↦ map_add φ p₁ p₂⟩,
      fun r p ↦ LinearMap.ext fun φ ↦ φ.map_smul_of_tower r p⟩
  sndPairing :=
    { toFun := fun φ ↦ ⟨⟨fun p ↦ op (φ.smulRight p),
        fun p₁ p₂ ↦ unop_injective <| LinearMap.ext fun x ↦ smul_add (φ x) p₁ p₂⟩,
        fun r p ↦ unop_injective <| LinearMap.ext fun x ↦ smul_comm (φ x) r p⟩,
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun p ↦ unop_injective <| LinearMap.ext fun x ↦
        add_smul (φ₁ x) (φ₂ x) p,
      map_smul' := fun r φ ↦ LinearMap.ext fun p ↦ unop_injective <| LinearMap.ext fun x ↦
        smul_assoc r (φ x) p }
  fstPairing_smul_left a p φ := φ.map_smul a p
  fstPairing_smul_right _ _ _ := rfl
  fstPairing_balance _ _ _ := rfl
  sndPairing_smul_left _ _ _ := unop_injective <| LinearMap.ext fun _ ↦ rfl
  sndPairing_smul_right b φ p := unop_injective <| LinearMap.ext fun x ↦
    (b.unop.map_smul (φ x) p).symm
  sndPairing_balance a φ p := unop_injective <| LinearMap.ext fun x ↦ mul_smul (φ x) a p
  fstPairing_smul_eq_sndPairing _ _ _ := rfl
  sndPairing_smul_eq_fstPairing φ φ' p := LinearMap.ext fun x ↦ φ'.map_smul (φ x) p
end OfModuleDefs

section OfModuleProps
variable {R A P : Type*} [CommSemiring R] [Ring A] [Algebra R A]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
/-- Evaluation of the first pairing of `ofModule R A P` applies `φ` to `p`. -/
@[simp, grind =] theorem ofModule_fstPairing_apply (p : P) (φ : P →ₗ[A] A) :
    (ofModule R A P).fstPairing p φ = φ p := (rfl)

/-- Unopposite evaluation of the second pairing of `ofModule R A P` sends `x` to `φ x • p`. -/
@[simp, grind =] theorem unop_ofModule_sndPairing_apply (φ : P →ₗ[A] A) (p x : P) :
    ((ofModule R A P).sndPairing φ p).unop x = φ x • p := (rfl)

/-- The first trace ideal of `ofModule R A P`, as a left ideal of `A`, coincides with the module
trace ideal `⨆ φ : P →ₗ[A] A, LinearMap.range φ`. -/
theorem asIdeal_fstTraceIdeal_ofModule :
    (ofModule R A P).fstTraceIdeal.asIdeal = ⨆ φ : P →ₗ[A] A, LinearMap.range φ := by
  ext a
  rw [TwoSidedIdeal.mem_asIdeal, (ofModule R A P).mem_fstTraceIdeal_iff]
  refine ⟨fun ⟨_, p, φ, h⟩ ↦ h ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem (φ i) (LinearMap.mem_range_self (φ i) (p i)), fun ha ↦ ?_⟩
  refine Submodule.iSup_induction (fun φ : P →ₗ[A] A ↦ LinearMap.range φ)
    (motive := fun x ↦ ∃ (n : ℕ) (p : Fin n → P) (φ : Fin n → P →ₗ[A] A), ∑ i, φ i (p i) = x)
    ha (fun φ _ ⟨p, hp⟩ ↦ ⟨1, fun _ ↦ p, fun _ ↦ φ, by simp [hp]⟩)
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩ ?_
  rintro _ _ ⟨n, p, φ, rfl⟩ ⟨m, p', φ', rfl⟩
  exact ⟨n + m, Fin.append p p', Fin.append φ φ', by simp [Fin.sum_univ_add]⟩

/-- `(1 : A) ∈ (ofModule R A P).fstTraceIdeal` iff `P` is a left `A`-generator. -/
@[simp, grind =] theorem one_mem_fstTraceIdeal_ofModule_iff :
    (1 : A) ∈ (ofModule R A P).fstTraceIdeal ↔ TauCeti.Module.IsGenerator A P := by
  rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.eq_top_iff_one, asIdeal_fstTraceIdeal_ofModule,
    TauCeti.Module.isGenerator_iff_iSup_range_eq_top]

/-- `(1 : (Module.End A P)ᵐᵒᵖ) ∈ (ofModule R A P).sndTraceIdeal` iff `P` is finite projective. -/
@[simp, grind =] theorem one_mem_sndTraceIdeal_ofModule_iff :
    (1 : (Module.End A P)ᵐᵒᵖ) ∈ (ofModule R A P).sndTraceIdeal ↔
      Module.Finite A P ∧ Module.Projective A P := by
  rw [(ofModule R A P).mem_sndTraceIdeal_iff]
  constructor
  · rintro ⟨m, φ, p, hsum⟩
    have hdual : ∀ x : P, ∑ j : Fin m, φ j x • p j = x := fun x ↦ by
      simpa using LinearMap.congr_fun (congrArg unop hsum) x
    let s : P →ₗ[A] (Fin m → A) := LinearMap.pi φ
    let π : (Fin m → A) →ₗ[A] P := ∑ j, LinearMap.toSpanSingleton A P (p j) ∘ₗ LinearMap.proj j
    have hπs : π ∘ₗ s = LinearMap.id := LinearMap.ext fun x ↦ by simp [s, π, hdual x]
    exact ⟨.of_surjective π (LinearMap.surjective_of_comp_eq_id s π hπs), .of_split s π hπs⟩
  · rintro ⟨_, _⟩
    obtain ⟨m, π, s, -, -, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
    refine ⟨m, fun j ↦ LinearMap.proj j ∘ₗ s, fun j ↦ π (Pi.single j 1), unop_injective ?_⟩
    ext x
    simpa [map_sum, map_smul] using
      (congrArg π ((Pi.basisFun A (Fin m)).sum_repr (s x))).trans (LinearMap.congr_fun hπs x)

/-- `ofModule R A P` is strict iff `P` is a left `A`-progenerator. -/
@[simp, grind =] theorem isStrict_ofModule_iff :
    (ofModule R A P).IsStrict ↔ Module.IsProgenerator A P := by
  rw [isStrict_iff, one_mem_fstTraceIdeal_ofModule_iff, one_mem_sndTraceIdeal_ofModule_iff,
    Module.isProgenerator_iff]; tauto
end OfModuleProps
end Algebra.MoritaPairing
end EndomorphismPairing

/-! ### Idempotent Corner Pairings -/

section IdempotentCornerInstances
variable {A : Type*} [Ring A]

namespace IsIdempotentElem
variable {e : A} (he : IsIdempotentElem e)

/-- Right action of `he.Corner` (`e A e`) on `A e = Ideal.span {e}` by multiplication. -/
instance instSMulCornerOpSpan : SMul he.Cornerᵐᵒᵖ ↥(Ideal.span ({e} : Set A)) where
  smul b x := ⟨x.val * b.unop.val, (Ideal.span ({e} : Set A)).mul_mem_left x.val
    (Ideal.mem_span_singleton'.2 ⟨b.unop.val, he.corner_val_mul b.unop⟩)⟩

/-- Coercion of the right `he.Corner`-action on `Ideal.span {e}` to multiplication in `A`. -/
@[simp, grind =] theorem coe_cornerOp_smul_span (b : he.Cornerᵐᵒᵖ)
    (x : ↥(Ideal.span ({e} : Set A))) :
    ((b • x : ↥(Ideal.span ({e} : Set A))) : A) = x.val * b.unop.val := (rfl)

/-- Right `he.Corner`-module structure on `A e = Ideal.span {e}`. -/
instance instModuleCornerOpSpan : Module he.Cornerᵐᵒᵖ ↥(Ideal.span ({e} : Set A)) where
  one_smul x := by exact Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp x.property)
  mul_smul b c x := Subtype.ext (mul_assoc x.val c.unop.val b.unop.val).symm
  smul_zero b := Subtype.ext (zero_mul b.unop.val)
  smul_add b x y := Subtype.ext (add_mul x.val y.val b.unop.val)
  add_smul b c x := Subtype.ext (mul_add x.val b.unop.val c.unop.val)
  zero_smul x := Subtype.ext (mul_zero x.val)

/-- Scalar tower `R → he.Cornerᵐᵒᵖ → Ideal.span {e}`. -/
instance instIsScalarTowerCornerOpSpan (R : Type*) [CommSemiring R] [Algebra R A] :
    IsScalarTower R he.Cornerᵐᵒᵖ ↥(Ideal.span ({e} : Set A)) where
  smul_assoc r b x := Subtype.ext (mul_smul_comm r x.val b.unop.val)

/-- Commutativity between left `A`-action and right `he.Corner`-action on `A e`. -/
instance instSMulCommClassSpanCornerOp :
    SMulCommClass A he.Cornerᵐᵒᵖ ↥(Ideal.span ({e} : Set A)) where
  smul_comm a b x := Subtype.ext (mul_assoc a x.val b.unop.val).symm
end IsIdempotentElem

namespace Submodule
/-- Compatible `R`-module structure on `e A = ↥(e • (⊤ : Submodule ℤ A))`. -/
instance instModulePointwiseSmulTop (R : Type*) [CommSemiring R] [Algebra R A]
    (e : A) : Module R ↥(e • (⊤ : Submodule ℤ A)) :=
  have hmem : ∀ (r : R) (x : ↥(e • (⊤ : Submodule ℤ A))), r • x.val ∈ e • (⊤ : Submodule ℤ A) :=
    fun r x ↦ by
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 x.property
      exact hy ▸ smul_comm r e y ▸ Submodule.smul_mem_pointwise_smul (r • y) e ⊤ trivial
  let _ : SMul R ↥(e • (⊤ : Submodule ℤ A)) := ⟨fun r x ↦ ⟨r • x.val, hmem r x⟩⟩
  Function.Injective.module R (e • (⊤ : Submodule ℤ A)).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ ↦ rfl)

/-- Coercion of `R`-scalar multiplication on `e • (⊤ : Submodule ℤ A)` to `A`. -/
@[simp, grind =] theorem coe_smul_pointwiseSmulTop {R : Type*} [CommSemiring R]
    [Algebra R A] (e : A) (r : R) (x : ↥(e • (⊤ : Submodule ℤ A))) :
    ((r • x : ↥(e • (⊤ : Submodule ℤ A))) : A) = r • x.val := (rfl)

/-- Right `A`-module structure (`Module Aᵐᵒᵖ`) on `e A = ↥(e • (⊤ : Submodule ℤ A))`. -/
instance instModuleOpPointwiseSmulTop (e : A) :
    Module Aᵐᵒᵖ ↥(e • (⊤ : Submodule ℤ A)) :=
  have hmem : ∀ (a : Aᵐᵒᵖ) (x : ↥(e • (⊤ : Submodule ℤ A))),
      x.val * a.unop ∈ e • (⊤ : Submodule ℤ A) := fun a x ↦ by
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 x.property
    rw [← hy, smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem_pointwise_smul (y * a.unop) e ⊤ trivial
  let _ : SMul Aᵐᵒᵖ ↥(e • (⊤ : Submodule ℤ A)) := ⟨fun a x ↦ ⟨x.val * a.unop, hmem a x⟩⟩
  Function.Injective.module Aᵐᵒᵖ (e • (⊤ : Submodule ℤ A)).subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ ↦ rfl)

/-- Coercion of right `A`-scalar multiplication on `e • (⊤ : Submodule ℤ A)` to `A`. -/
@[simp, grind =] theorem coe_op_smul_pointwiseSmulTop (e : A) (a : Aᵐᵒᵖ)
    (x : ↥(e • (⊤ : Submodule ℤ A))) :
    ((a • x : ↥(e • (⊤ : Submodule ℤ A))) : A) = x.val * a.unop := (rfl)

/-- Scalar tower `R → Aᵐᵒᵖ → ↥(e • (⊤ : Submodule ℤ A))`. -/
instance instIsScalarTowerOpPointwiseSmulTop (R : Type*) [CommSemiring R]
    [Algebra R A] (e : A) : IsScalarTower R Aᵐᵒᵖ ↥(e • (⊤ : Submodule ℤ A)) where
  smul_assoc r a x := Subtype.ext (mul_smul_comm r x.val a.unop)
end Submodule

namespace IsIdempotentElem
variable {e : A} (he : IsIdempotentElem e)

/-- Scalar tower `R → he.Corner → ↥(e • (⊤ : Submodule ℤ A))`. -/
instance instIsScalarTowerCornerPointwiseSmulTop (R : Type*) [CommSemiring R] [Algebra R A] :
    IsScalarTower R he.Corner ↥(e • (⊤ : Submodule ℤ A)) where
  smul_assoc r b x := Subtype.ext (smul_mul_assoc r b.val x.val)

/-- Commutativity between left `he.Corner`-action and right `A`-action on `e A`. -/
instance instSMulCommClassCornerOpSmulTop :
    SMulCommClass he.Corner Aᵐᵒᵖ ↥(e • (⊤ : Submodule ℤ A)) where
  smul_comm b a x := Subtype.ext (mul_assoc b.val x.val a.unop).symm
end IsIdempotentElem
end IdempotentCornerInstances

namespace Algebra.MoritaPairing
section OfIdempotentDefs
variable (R : Type*) [CommSemiring R] {A : Type*} [Ring A] [Algebra R A]

/-- The **idempotent corner Morita pairing** `MoritaPairing.ofIdempotent R he` attached to an
idempotent `e ∈ A`, pairing `P = A e` and `Q = e A` between `A` and `he.Corner` (`e A e`). -/
def ofIdempotent {e : A} (he : IsIdempotentElem e) :
    MoritaPairing R A he.Corner ↥(Ideal.span ({e} : Set A)) ↥(e • (⊤ : Submodule ℤ A)) where
  fstPairing :=
    ⟨⟨fun p ↦ ⟨⟨fun q ↦ p.val * q.val, fun q₁ q₂ ↦ mul_add p.val q₁.val q₂.val⟩,
        fun r q ↦ mul_smul_comm r p.val q.val⟩,
      fun p₁ p₂ ↦ LinearMap.ext fun q ↦ add_mul p₁.val p₂.val q.val⟩,
      fun r p ↦ LinearMap.ext fun q ↦ smul_mul_assoc r p.val q.val⟩
  sndPairing :=
    { toFun := fun q ↦
        { toFun := fun p ↦ ⟨q.val * p.val, (Subsemigroup.mem_corner_iff he).2
            ⟨by rw [← mul_assoc, ← smul_eq_mul e q.val, he.smul_eq_self_of_mem_smul_top q.property],
              by rw [mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp p.property]⟩⟩,
          map_add' := fun p₁ p₂ ↦ Subtype.ext (mul_add q.val p₁.val p₂.val),
          map_smul' := fun r p ↦ Subtype.ext (mul_smul_comm r q.val p.val) },
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun p ↦ Subtype.ext (add_mul q₁.val q₂.val p.val),
      map_smul' := fun r q ↦ LinearMap.ext fun p ↦ Subtype.ext (smul_mul_assoc r q.val p.val) }
  fstPairing_smul_left a p q := mul_assoc a p.val q.val
  fstPairing_smul_right a p q := (mul_assoc p.val q.val a).symm
  fstPairing_balance b p q := mul_assoc p.val b.val q.val
  sndPairing_smul_left b q p := Subtype.ext (mul_assoc b.val q.val p.val)
  sndPairing_smul_right b q p := Subtype.ext (mul_assoc q.val p.val b.val).symm
  sndPairing_balance a q p := Subtype.ext (mul_assoc q.val a p.val)
  fstPairing_smul_eq_sndPairing p p' q := Subtype.ext (mul_assoc p.val q.val p'.val)
  sndPairing_smul_eq_fstPairing q q' p := Subtype.ext (mul_assoc q.val p.val q'.val)
end OfIdempotentDefs

section OfIdempotentProps
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {e : A} (he : IsIdempotentElem e)
/-- Evaluation of the first pairing of `ofIdempotent R he` is ambient multiplication `p.1 * q.1`. -/
@[simp, grind =] theorem ofIdempotent_fstPairing_apply (p : ↥(Ideal.span ({e} : Set A)))
    (q : ↥(e • (⊤ : Submodule ℤ A))) : (ofIdempotent R he).fstPairing p q = p.val * q.val := (rfl)

/-- Underlying value of the second pairing of `ofIdempotent R he` is `q.1 * p.1`. -/
@[simp, grind =] theorem val_ofIdempotent_sndPairing_apply (q : ↥(e • (⊤ : Submodule ℤ A)))
    (p : ↥(Ideal.span ({e} : Set A))) : ((ofIdempotent R he).sndPairing q p).val =
        q.val * p.val := (rfl)

/-- For any idempotent `e ∈ A`, `(1 : he.Corner) ∈ (ofIdempotent R he).sndTraceIdeal`. -/
theorem one_mem_sndTraceIdeal_ofIdempotent : (1 : he.Corner) ∈ (ofIdempotent R he).sndTraceIdeal :=
  (Subtype.ext (by simp [he.eq]) :
    (ofIdempotent R he).sndPairing he.smulTopGen ⟨e, Ideal.mem_span_singleton_self e⟩ = 1) ▸
    (ofIdempotent R he).sndPairing_mem_sndTraceIdeal _ _

/-- The second trace ideal of `ofIdempotent R he` is always the whole corner ring `⊤`. -/
@[simp, grind =] theorem sndTraceIdeal_ofIdempotent : (ofIdempotent R he).sndTraceIdeal = ⊤ :=
  TwoSidedIdeal.eq_top _ (one_mem_sndTraceIdeal_ofIdempotent he)

/-- The first trace ideal of `ofIdempotent R he` equals `TwoSidedIdeal.span {e}`. -/
@[simp, grind =] theorem fstTraceIdeal_ofIdempotent :
    (ofIdempotent R he).fstTraceIdeal = TwoSidedIdeal.span {e} := by
  apply le_antisymm
  · rw [fstTraceIdeal_def, TwoSidedIdeal.span_le]
    rintro _ ⟨p, q, rfl⟩
    change p.val * q.val ∈ (TwoSidedIdeal.span ({e} : Set A) : Set A)
    rw [SetLike.mem_coe, ← (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp p.property]
    exact (TwoSidedIdeal.span ({e} : Set A)).mul_mem_right _ _
      ((TwoSidedIdeal.span ({e} : Set A)).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
  · rw [TwoSidedIdeal.span_le]
    intro x hx
    have hmem := (ofIdempotent R he).fstPairing_mem_fstTraceIdeal
      ⟨e, Ideal.mem_span_singleton_self e⟩ he.smulTopGen
    have he_eq : (ofIdempotent R he).fstPairing ⟨e, Ideal.mem_span_singleton_self e⟩
        he.smulTopGen = x := by simp [Set.mem_singleton_iff.1 hx, he.eq]
    exact he_eq ▸ hmem

/-- `ofIdempotent R he` is strict iff `e` is full in `A` (`TwoSidedIdeal.span {e} = ⊤`). -/
@[simp, grind =] theorem isStrict_ofIdempotent_iff :
    (ofIdempotent R he).IsStrict ↔ TwoSidedIdeal.span {e} = ⊤ := by
  rw [(ofIdempotent R he).isStrict_iff_traceIdeal_eq_top, fstTraceIdeal_ofIdempotent,
    sndTraceIdeal_ofIdempotent]; simp
end OfIdempotentProps
end Algebra.MoritaPairing
