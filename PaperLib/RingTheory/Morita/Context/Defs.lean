module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Morita Pairings, Trace Ideals, Strictness, and Generalized Matrix Algebras

This module defines `R`-linear Morita pairings (`Algebra.MoritaPairing`), their dual pairings
(`symm`), context trace two-sided ideals (`fstTraceIdeal`, `sndTraceIdeal`), strictness
(`IsStrict`), and the generalized `2 × 2` Morita matrix algebra (`MatrixRing`) together with its
diagonal idempotent corner `R`-algebra equivalences (`diagFstCornerAlgEquiv`,
`diagSndCornerAlgEquiv`) and fullness criteria.

## Main declarations

* `Algebra.MoritaPairing`, `Algebra.MoritaPairing.symm`
* `Algebra.MoritaPairing.fstTraceIdeal`, `Algebra.MoritaPairing.sndTraceIdeal`,
  `Algebra.MoritaPairing.mem_fstTraceIdeal_iff`, `Algebra.MoritaPairing.mem_sndTraceIdeal_iff`
* `Algebra.MoritaPairing.IsStrict`, `Algebra.MoritaPairing.isStrict_iff`,
  `Algebra.MoritaPairing.isStrict_iff_traceIdeal_eq_top`
* `Algebra.MoritaPairing.MatrixRing`, `Algebra.MoritaPairing.diagFst`,
  `Algebra.MoritaPairing.diagSnd`, `Algebra.MoritaPairing.MatrixRing.instRing`,
  `Algebra.MoritaPairing.MatrixRing.instAlgebra`
* `Algebra.MoritaPairing.diagFstCornerAlgEquiv`, `Algebra.MoritaPairing.diagSndCornerAlgEquiv`,
  `Algebra.MoritaPairing.span_diagFst_eq_top_iff`, `Algebra.MoritaPairing.span_diagSnd_eq_top_iff`,
  `Algebra.MoritaPairing.span_diagFst_eq_top_and_span_diagSnd_eq_top_iff_isStrict`
-/

public section

open MulOpposite

namespace Algebra

/-! ### Morita Pairings, Trace Ideals, Strictness, and Generalized Matrix Algebras -/

section MoritaPairingDefs
variable (R A B P Q : Type*) [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]

/-- An `R`-linear Morita pairing (Morita context) between unital `R`-algebras `A` and `B` across an
`R`-central `(A, B)`-bimodule `P` and `(B, A)`-bimodule `Q`, consisting of balanced pairings
`fstPairing` (`μ`) and `sndPairing` (`τ`) satisfying mixed associativity. -/
@[ext]
structure MoritaPairing where
  /-- The first pairing `μ : P →ₗ[R] Q →ₗ[R] A`. -/
  fstPairing : P →ₗ[R] Q →ₗ[R] A
  /-- The second pairing `τ : Q →ₗ[R] P →ₗ[R] B`. -/
  sndPairing : Q →ₗ[R] P →ₗ[R] B
  /-- Left `A`-linearity `μ(a • p, q) = a * μ(p, q)`. -/
  fstPairing_smul_left : ∀ (a : A) (p : P) (q : Q), fstPairing (a • p) q = a * fstPairing p q
  /-- Right `A`-linearity `μ(p, op a • q) = μ(p, q) * a`. -/
  fstPairing_smul_right : ∀ (a : A) (p : P) (q : Q), fstPairing p (op a • q) = fstPairing p q * a
  /-- `B`-balancing `μ(op b • p, q) = μ(p, b • q)`. -/
  fstPairing_balance : ∀ (b : B) (p : P) (q : Q), fstPairing (op b • p) q = fstPairing p (b • q)
  /-- Left `B`-linearity `τ(b • q, p) = b * τ(q, p)`. -/
  sndPairing_smul_left : ∀ (b : B) (q : Q) (p : P), sndPairing (b • q) p = b * sndPairing q p
  /-- Right `B`-linearity `τ(q, op b • p) = τ(q, p) * b`. -/
  sndPairing_smul_right : ∀ (b : B) (q : Q) (p : P), sndPairing q (op b • p) = sndPairing q p * b
  /-- `A`-balancing `τ(op a • q, p) = τ(q, a • p)`. -/
  sndPairing_balance : ∀ (a : A) (q : Q) (p : P), sndPairing (op a • q) p = sndPairing q (a • p)
  /-- First mixed associativity law `μ(p, q) • p' = op (τ(q, p')) • p`. -/
  fstPairing_smul_eq_sndPairing :
    ∀ (p p' : P) (q : Q), fstPairing p q • p' = op (sndPairing q p') • p
  /-- Second mixed associativity law `τ(q, p) • q' = op (μ(p, q')) • q`. -/
  sndPairing_smul_eq_fstPairing :
    ∀ (q q' : Q) (p : P), sndPairing q p • q' = op (fstPairing p q') • q

namespace MoritaPairing
variable {R A B P Q} (C : MoritaPairing R A B P Q)

/-- The dual Morita pairing `C.symm : MoritaPairing R B A Q P`. -/
def symm : MoritaPairing R B A Q P :=
  ⟨C.sndPairing, C.fstPairing, C.sndPairing_smul_left, C.sndPairing_smul_right,
    C.sndPairing_balance, C.fstPairing_smul_left, C.fstPairing_smul_right, C.fstPairing_balance,
    C.sndPairing_smul_eq_fstPairing, C.fstPairing_smul_eq_sndPairing⟩

/-- The first pairing of `C.symm` is `C.sndPairing`. -/
@[simp, grind =] theorem symm_fstPairing : C.symm.fstPairing = C.sndPairing := (rfl)

/-- The second pairing of `C.symm` is `C.fstPairing`. -/
@[simp, grind =] theorem symm_sndPairing : C.symm.sndPairing = C.fstPairing := (rfl)

/-- Dualizing a Morita pairing twice recovers the original pairing. -/
@[simp, grind =] theorem symm_symm : C.symm.symm = C := (rfl)

/-- Left `A`-linear functional `p ↦ μ(p, q)` attached to `q : Q`. -/
def fstLeftLinear (q : Q) : P →ₗ[A] A :=
  ⟨⟨fun p ↦ C.fstPairing p q, fun _ _ ↦ by simp⟩, fun a p ↦ C.fstPairing_smul_left a p q⟩

/-- Evaluation of `C.fstLeftLinear q` at `p` equals `C.fstPairing p q`. -/
@[simp, grind =] theorem fstLeftLinear_apply (q : Q) (p : P) :
    C.fstLeftLinear q p = C.fstPairing p q := (rfl)

/-- Right `A`-linear functional `q ↦ op(μ(p, q))` attached to `p : P` (valued in `Aᵐᵒᵖ`). -/
def fstRightLinear (p : P) : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ :=
  ⟨⟨fun q ↦ op (C.fstPairing p q), fun _ _ ↦ by simp⟩, fun a q ↦
    congrArg op (C.fstPairing_smul_right a.unop p q)⟩

/-- Unopposite evaluation of `C.fstRightLinear p` at `q` equals `C.fstPairing p q`. -/
@[simp, grind =] theorem unop_fstRightLinear_apply (p : P) (q : Q) :
    (C.fstRightLinear p q).unop = C.fstPairing p q := (rfl)

/-- Left `B`-linear functional `q ↦ τ(q, p)` attached to `p : P`. -/
def sndLeftLinear (p : P) : Q →ₗ[B] B := C.symm.fstLeftLinear p

/-- Evaluation of `C.sndLeftLinear p` at `q` equals `C.sndPairing q p`. -/
@[simp, grind =] theorem sndLeftLinear_apply (p : P) (q : Q) :
    C.sndLeftLinear p q = C.sndPairing q p := (rfl)

/-- Right `B`-linear functional `p ↦ op(τ(q, p))` attached to `q : Q` (valued in `Bᵐᵒᵖ`). -/
def sndRightLinear (q : Q) : P →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ := C.symm.fstRightLinear q

/-- Unopposite evaluation of `C.sndRightLinear q` at `p` equals `C.sndPairing q p`. -/
@[simp, grind =] theorem unop_sndRightLinear_apply (q : Q) (p : P) :
    (C.sndRightLinear q p).unop = C.sndPairing q p := (rfl)

/-- The first context trace two-sided ideal `I_C ⊆ A`, generated by `C.fstPairing p q`. -/
def fstTraceIdeal : TwoSidedIdeal A :=
  TwoSidedIdeal.span {a | ∃ (p : P) (q : Q), C.fstPairing p q = a}

/-- Definitional equation for `MoritaPairing.fstTraceIdeal`. -/
theorem fstTraceIdeal_def :
    C.fstTraceIdeal = TwoSidedIdeal.span {a | ∃ (p : P) (q : Q), C.fstPairing p q = a} := (rfl)

/-- The second context trace two-sided ideal `J_C ⊆ B`, generated by `C.sndPairing q p`. -/
def sndTraceIdeal : TwoSidedIdeal B :=
  TwoSidedIdeal.span {b | ∃ (q : Q) (p : P), C.sndPairing q p = b}

/-- Definitional equation for `MoritaPairing.sndTraceIdeal`. -/
theorem sndTraceIdeal_def :
    C.sndTraceIdeal = TwoSidedIdeal.span {b | ∃ (q : Q) (p : P), C.sndPairing q p = b} := (rfl)

/-- The first trace ideal of `C.symm` equals `C.sndTraceIdeal`. -/
@[simp, grind =] theorem symm_fstTraceIdeal : C.symm.fstTraceIdeal = C.sndTraceIdeal := (rfl)

/-- The second trace ideal of `C.symm` equals `C.fstTraceIdeal`. -/
@[simp, grind =] theorem symm_sndTraceIdeal : C.symm.sndTraceIdeal = C.fstTraceIdeal := (rfl)

/-- Every elementary pairing `C.fstPairing p q` belongs to `C.fstTraceIdeal`. -/
theorem fstPairing_mem_fstTraceIdeal (p : P) (q : Q) : C.fstPairing p q ∈ C.fstTraceIdeal :=
  TwoSidedIdeal.subset_span ⟨p, q, rfl⟩

/-- Every elementary pairing `C.sndPairing q p` belongs to `C.sndTraceIdeal`. -/
theorem sndPairing_mem_sndTraceIdeal (q : Q) (p : P) : C.sndPairing q p ∈ C.sndTraceIdeal :=
  TwoSidedIdeal.subset_span ⟨q, p, rfl⟩

/-- Finite-sum characterization of `C.fstTraceIdeal`: `a ∈ C.fstTraceIdeal` iff
`a = ∑ i, C.fstPairing (p i) (q i)` for finitely many `p i : P` and `q i : Q`. -/
theorem mem_fstTraceIdeal_iff {a : A} :
    a ∈ C.fstTraceIdeal ↔
      ∃ (n : ℕ) (p : Fin n → P) (q : Fin n → Q), ∑ i, C.fstPairing (p i) (q i) = a := by
  let H : AddSubgroup A :=
    { carrier := {x | ∃ (n : ℕ) (p : Fin n → P) (q : Fin n → Q), ∑ i, C.fstPairing (p i) (q i) = x}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      add_mem' := fun ⟨n, p, q, hp⟩ ⟨m, p', q', hp'⟩ ↦
        ⟨n + m, Fin.append p p', Fin.append q q', by simp [Fin.sum_univ_add, hp, hp']⟩
      neg_mem' := fun ⟨n, p, q, hp⟩ ↦
        ⟨n, fun i ↦ -p i, q, by simp [Finset.sum_neg_distrib, hp]⟩ }
  refine ⟨fun ha ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h ▸ sum_mem fun _ _ ↦ C.fstPairing_mem_fstTraceIdeal _ _⟩
  exact ((TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H)).2 <| by
    rintro u _ ⟨p, q, rfl⟩ v
    exact ⟨1, fun _ ↦ u • p, fun _ ↦ op v • q, by
      simp [C.fstPairing_smul_left, C.fstPairing_smul_right, mul_assoc]⟩) ha

/-- Finite-sum characterization of `C.sndTraceIdeal`: `b ∈ C.sndTraceIdeal` iff
`b = ∑ j, C.sndPairing (q j) (p j)` for finitely many `q j : Q` and `p j : P`. -/
theorem mem_sndTraceIdeal_iff {b : B} :
    b ∈ C.sndTraceIdeal ↔
      ∃ (m : ℕ) (q : Fin m → Q) (p : Fin m → P), ∑ j, C.sndPairing (q j) (p j) = b :=
  C.symm.mem_fstTraceIdeal_iff

/-- A Morita pairing `C` is **strict** when `1 ∈ C.fstTraceIdeal` and `1 ∈ C.sndTraceIdeal`. -/
def IsStrict (C : MoritaPairing R A B P Q) : Prop :=
  (1 : A) ∈ C.fstTraceIdeal ∧ (1 : B) ∈ C.sndTraceIdeal

/-- Definitional characterization of `MoritaPairing.IsStrict`. -/
@[grind =] theorem isStrict_iff :
    C.IsStrict ↔ (1 : A) ∈ C.fstTraceIdeal ∧ (1 : B) ∈ C.sndTraceIdeal := Iff.rfl

/-- Strictness is equivalent to both trace two-sided ideals being `⊤`. -/
theorem isStrict_iff_traceIdeal_eq_top :
    C.IsStrict ↔ C.fstTraceIdeal = ⊤ ∧ C.sndTraceIdeal = ⊤ :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨TwoSidedIdeal.eq_top _ h₁, TwoSidedIdeal.eq_top _ h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁ ▸ TwoSidedIdeal.mem_top A, h₂ ▸ TwoSidedIdeal.mem_top B⟩⟩

/-- The dual pairing `C.symm` is strict if and only if `C` is strict. -/
@[simp, grind =] theorem symm_isStrict_iff : C.symm.IsStrict ↔ C.IsStrict := by
  rw [isStrict_iff, isStrict_iff, symm_fstTraceIdeal, symm_sndTraceIdeal, and_comm]

/-- Dualizing preserves strictness of a Morita pairing. -/
theorem IsStrict.symm (h : C.IsStrict) : C.symm.IsStrict := C.symm_isStrict_iff.mpr h

/-- The generalized `2 × 2` Morita matrix algebra `Λ(C)` attached to `C`. -/
@[ext]
structure MatrixRing (C : MoritaPairing R A B P Q) where
  /-- Top-left `(1, 1)` entry in `A`. -/
  tl : A
  /-- Top-right `(1, 2)` entry in `P`. -/
  tr : P
  /-- Bottom-left `(2, 1)` entry in `Q`. -/
  bl : Q
  /-- Bottom-right `(2, 2)` entry in `B`. -/
  br : B

namespace MatrixRing
variable {C}
/-- Zero block matrix in `C.MatrixRing`. -/
instance instZero : Zero C.MatrixRing where zero := ⟨0, 0, 0, 0⟩

/-- Componentwise addition on `C.MatrixRing`. -/
instance instAdd : Add C.MatrixRing where
  add x y := ⟨x.tl + y.tl, x.tr + y.tr, x.bl + y.bl, x.br + y.br⟩

/-- Componentwise negation on `C.MatrixRing`. -/
instance instNeg : Neg C.MatrixRing where neg x := ⟨-x.tl, -x.tr, -x.bl, -x.br⟩

/-- Componentwise subtraction on `C.MatrixRing`. -/
instance instSub : Sub C.MatrixRing where
  sub x y := ⟨x.tl - y.tl, x.tr - y.tr, x.bl - y.bl, x.br - y.br⟩

/-- Diagonal `S`-scalar action on `C.MatrixRing`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S P] [SMul S Q] [SMul S B] :
    SMul S C.MatrixRing where smul s x := ⟨s • x.tl, s • x.tr, s • x.bl, s • x.br⟩

/-- Identity block matrix `diag(1_A, 1_B)` in `C.MatrixRing`. -/
instance instOne : One C.MatrixRing where one := ⟨1, 0, 0, 1⟩

/-- Block matrix multiplication on `C.MatrixRing` via `C.fstPairing` and `C.sndPairing`. -/
instance instMul : Mul C.MatrixRing where
  mul x y :=
    ⟨x.tl * y.tl + C.fstPairing x.tr y.bl, x.tl • y.tr + op y.br • x.tr,
      op y.tl • x.bl + x.br • y.bl, C.sndPairing x.bl y.tr + x.br * y.br⟩

/-- The top-left entry of `0 : C.MatrixRing` is `0`. -/
@[simp, grind =] theorem zero_tl : (0 : C.MatrixRing).tl = 0 := (rfl)

/-- The top-right entry of `0 : C.MatrixRing` is `0`. -/
@[simp, grind =] theorem zero_tr : (0 : C.MatrixRing).tr = 0 := (rfl)

/-- The bottom-left entry of `0 : C.MatrixRing` is `0`. -/
@[simp, grind =] theorem zero_bl : (0 : C.MatrixRing).bl = 0 := (rfl)

/-- The bottom-right entry of `0 : C.MatrixRing` is `0`. -/
@[simp, grind =] theorem zero_br : (0 : C.MatrixRing).br = 0 := (rfl)

/-- Top-left entry of a sum in `C.MatrixRing`. -/
@[simp, grind =] theorem add_tl (x y : C.MatrixRing) : (x + y).tl = x.tl + y.tl := (rfl)

/-- Top-right entry of a sum in `C.MatrixRing`. -/
@[simp, grind =] theorem add_tr (x y : C.MatrixRing) : (x + y).tr = x.tr + y.tr := (rfl)

/-- Bottom-left entry of a sum in `C.MatrixRing`. -/
@[simp, grind =] theorem add_bl (x y : C.MatrixRing) : (x + y).bl = x.bl + y.bl := (rfl)

/-- Bottom-right entry of a sum in `C.MatrixRing`. -/
@[simp, grind =] theorem add_br (x y : C.MatrixRing) : (x + y).br = x.br + y.br := (rfl)

/-- Top-left entry of a negation in `C.MatrixRing`. -/
@[simp, grind =] theorem neg_tl (x : C.MatrixRing) : (-x).tl = -x.tl := (rfl)

/-- Top-right entry of a negation in `C.MatrixRing`. -/
@[simp, grind =] theorem neg_tr (x : C.MatrixRing) : (-x).tr = -x.tr := (rfl)

/-- Bottom-left entry of a negation in `C.MatrixRing`. -/
@[simp, grind =] theorem neg_bl (x : C.MatrixRing) : (-x).bl = -x.bl := (rfl)

/-- Bottom-right entry of a negation in `C.MatrixRing`. -/
@[simp, grind =] theorem neg_br (x : C.MatrixRing) : (-x).br = -x.br := (rfl)

/-- Top-left entry of a difference in `C.MatrixRing`. -/
@[simp, grind =] theorem sub_tl (x y : C.MatrixRing) : (x - y).tl = x.tl - y.tl := (rfl)

/-- Top-right entry of a difference in `C.MatrixRing`. -/
@[simp, grind =] theorem sub_tr (x y : C.MatrixRing) : (x - y).tr = x.tr - y.tr := (rfl)

/-- Bottom-left entry of a difference in `C.MatrixRing`. -/
@[simp, grind =] theorem sub_bl (x y : C.MatrixRing) : (x - y).bl = x.bl - y.bl := (rfl)

/-- Bottom-right entry of a difference in `C.MatrixRing`. -/
@[simp, grind =] theorem sub_br (x y : C.MatrixRing) : (x - y).br = x.br - y.br := (rfl)

/-- Top-left entry of a scalar multiple in `C.MatrixRing`. -/
@[simp, grind =] theorem smul_tl {S : Type*} [SMul S A] [SMul S P] [SMul S Q] [SMul S B] (s : S)
    (x : C.MatrixRing) : (s • x).tl = s • x.tl := (rfl)

/-- Top-right entry of a scalar multiple in `C.MatrixRing`. -/
@[simp, grind =] theorem smul_tr {S : Type*} [SMul S A] [SMul S P] [SMul S Q] [SMul S B] (s : S)
    (x : C.MatrixRing) : (s • x).tr = s • x.tr := (rfl)

/-- Bottom-left entry of a scalar multiple in `C.MatrixRing`. -/
@[simp, grind =] theorem smul_bl {S : Type*} [SMul S A] [SMul S P] [SMul S Q] [SMul S B] (s : S)
    (x : C.MatrixRing) : (s • x).bl = s • x.bl := (rfl)

/-- Bottom-right entry of a scalar multiple in `C.MatrixRing`. -/
@[simp, grind =] theorem smul_br {S : Type*} [SMul S A] [SMul S P] [SMul S Q] [SMul S B] (s : S)
    (x : C.MatrixRing) : (s • x).br = s • x.br := (rfl)

/-- Top-left entry of `1 : C.MatrixRing`. -/
@[simp, grind =] theorem one_tl : (1 : C.MatrixRing).tl = 1 := (rfl)

/-- Top-right entry of `1 : C.MatrixRing`. -/
@[simp, grind =] theorem one_tr : (1 : C.MatrixRing).tr = 0 := (rfl)

/-- Bottom-left entry of `1 : C.MatrixRing`. -/
@[simp, grind =] theorem one_bl : (1 : C.MatrixRing).bl = 0 := (rfl)

/-- Bottom-right entry of `1 : C.MatrixRing`. -/
@[simp, grind =] theorem one_br : (1 : C.MatrixRing).br = 1 := (rfl)

/-- Top-left entry of a product in `C.MatrixRing`. -/
@[simp, grind =] theorem mul_tl (x y : C.MatrixRing) :
    (x * y).tl = x.tl * y.tl + C.fstPairing x.tr y.bl := (rfl)

/-- Top-right entry of a product in `C.MatrixRing`. -/
@[simp, grind =] theorem mul_tr (x y : C.MatrixRing) :
    (x * y).tr = x.tl • y.tr + op y.br • x.tr := (rfl)

/-- Bottom-left entry of a product in `C.MatrixRing`. -/
@[simp, grind =] theorem mul_bl (x y : C.MatrixRing) :
    (x * y).bl = op y.tl • x.bl + x.br • y.bl := (rfl)

/-- Bottom-right entry of a product in `C.MatrixRing`. -/
@[simp, grind =] theorem mul_br (x y : C.MatrixRing) :
    (x * y).br = C.sndPairing x.bl y.tr + x.br * y.br := (rfl)

/-- Abelian group structure on `C.MatrixRing`. -/
instance instAddCommGroup : AddCommGroup C.MatrixRing where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Componentwise `R`-module structure on `C.MatrixRing`. -/
instance instModule : Module R C.MatrixRing where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- Top-left entry of a finite sum in `C.MatrixRing`. -/
@[simp, grind =] theorem sum_tl {ι : Type*} (s : Finset ι) (f : ι → C.MatrixRing) :
    (∑ i ∈ s, f i).tl = ∑ i ∈ s, (f i).tl := map_sum (AddMonoidHom.mk ⟨tl, rfl⟩ fun _ _ ↦ rfl) f s

/-- Top-right entry of a finite sum in `C.MatrixRing`. -/
@[simp, grind =] theorem sum_tr {ι : Type*} (s : Finset ι) (f : ι → C.MatrixRing) :
    (∑ i ∈ s, f i).tr = ∑ i ∈ s, (f i).tr := map_sum (AddMonoidHom.mk ⟨tr, rfl⟩ fun _ _ ↦ rfl) f s

/-- Bottom-left entry of a finite sum in `C.MatrixRing`. -/
@[simp, grind =] theorem sum_bl {ι : Type*} (s : Finset ι) (f : ι → C.MatrixRing) :
    (∑ i ∈ s, f i).bl = ∑ i ∈ s, (f i).bl := map_sum (AddMonoidHom.mk ⟨bl, rfl⟩ fun _ _ ↦ rfl) f s

/-- Bottom-right entry of a finite sum in `C.MatrixRing`. -/
@[simp, grind =] theorem sum_br {ι : Type*} (s : Finset ι) (f : ι → C.MatrixRing) :
    (∑ i ∈ s, f i).br = ∑ i ∈ s, (f i).br := map_sum (AddMonoidHom.mk ⟨br, rfl⟩ fun _ _ ↦ rfl) f s
end MatrixRing

/-- The first diagonal idempotent `e₁ = diag(1_A, 0)` in `C.MatrixRing`. -/
def diagFst : C.MatrixRing := ⟨1, 0, 0, 0⟩

/-- The second diagonal idempotent `e₂ = diag(0, 1_B)` in `C.MatrixRing`. -/
def diagSnd : C.MatrixRing := ⟨0, 0, 0, 1⟩

/-- Top-left entry of `C.diagFst`. -/
@[simp, grind =] theorem diagFst_tl : C.diagFst.tl = 1 := (rfl)

/-- Top-right entry of `C.diagFst`. -/
@[simp, grind =] theorem diagFst_tr : C.diagFst.tr = 0 := (rfl)

/-- Bottom-left entry of `C.diagFst`. -/
@[simp, grind =] theorem diagFst_bl : C.diagFst.bl = 0 := (rfl)

/-- Bottom-right entry of `C.diagFst`. -/
@[simp, grind =] theorem diagFst_br : C.diagFst.br = 0 := (rfl)

/-- Top-left entry of `C.diagSnd`. -/
@[simp, grind =] theorem diagSnd_tl : C.diagSnd.tl = 0 := (rfl)

/-- Top-right entry of `C.diagSnd`. -/
@[simp, grind =] theorem diagSnd_tr : C.diagSnd.tr = 0 := (rfl)

/-- Bottom-left entry of `C.diagSnd`. -/
@[simp, grind =] theorem diagSnd_bl : C.diagSnd.bl = 0 := (rfl)

/-- Bottom-right entry of `C.diagSnd`. -/
@[simp, grind =] theorem diagSnd_br : C.diagSnd.br = 1 := (rfl)

/-- `C.diagFst` is an idempotent element of `C.MatrixRing`. -/
theorem isIdempotentElem_diagFst : IsIdempotentElem C.diagFst := by ext <;> simp

/-- `C.diagSnd` is an idempotent element of `C.MatrixRing`. -/
theorem isIdempotentElem_diagSnd : IsIdempotentElem C.diagSnd := by ext <;> simp

/-- The diagonal idempotents `e₁` and `e₂` sum to `1` in `C.MatrixRing`. -/
@[simp, grind =] theorem diagFst_add_diagSnd : C.diagFst + C.diagSnd = 1 := by ext <;> simp

/-- `e₁ * e₂ = 0` in `C.MatrixRing`. -/
@[simp, grind =] theorem diagFst_mul_diagSnd : C.diagFst * C.diagSnd = 0 := by ext <;> simp

/-- `e₂ * e₁ = 0` in `C.MatrixRing`. -/
@[simp, grind =] theorem diagSnd_mul_diagFst : C.diagSnd * C.diagFst = 0 := by ext <;> simp

/-- Corner projection `e₁ * x * e₁` isolates the top-left entry `x.tl` in `C.MatrixRing`. -/
@[simp, grind =] theorem diagFst_mul_mul_diagFst (x : C.MatrixRing) :
    C.diagFst * x * C.diagFst = ⟨x.tl, 0, 0, 0⟩ := by ext <;> simp

/-- Corner projection `e₂ * x * e₂` isolates the bottom-right entry `x.br` in `C.MatrixRing`. -/
@[simp, grind =] theorem diagSnd_mul_mul_diagSnd (x : C.MatrixRing) :
    C.diagSnd * x * C.diagSnd = ⟨0, 0, 0, x.br⟩ := by ext <;> simp
end MoritaPairing
end MoritaPairingDefs

section MoritaMatrixRingBimodule
variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]

namespace MoritaPairing
variable (C : MoritaPairing R A B P Q)

/-- Associative unital ring structure on `C.MatrixRing`. -/
instance MatrixRing.instRing : Ring C.MatrixRing where
  left_distrib _ _ _ := by
    ext <;> simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
      MatrixRing.add_tl, MatrixRing.add_tr, MatrixRing.add_bl, MatrixRing.add_br,
      MulOpposite.op_add, mul_add, map_add, smul_add, add_smul] <;> abel
  right_distrib _ _ _ := by
    ext <;> simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
      MatrixRing.add_tl, MatrixRing.add_tr, MatrixRing.add_bl, MatrixRing.add_br,
      add_mul, map_add, LinearMap.add_apply, smul_add, add_smul] <;> abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ :=
    have htr (a : A) (b : B) (p : P) : op b • (a • p) = a • (op b • p) := (smul_comm a _ p).symm
    have hbl (b : B) (a : A) (q : Q) : op a • (b • q) = b • (op a • q) := (smul_comm b _ q).symm
    by
      ext <;> simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        MulOpposite.op_add, MulOpposite.op_mul, add_mul, mul_add, map_add, LinearMap.add_apply,
        add_smul, smul_add, mul_smul, mul_assoc, C.fstPairing_smul_left, C.fstPairing_smul_right,
        C.fstPairing_balance, C.sndPairing_smul_left, C.sndPairing_smul_right,
        C.sndPairing_balance, C.fstPairing_smul_eq_sndPairing, C.sndPairing_smul_eq_fstPairing,
        htr, hbl] <;> abel
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

/-- Matrix transpose-swap ring equivalence `C.MatrixRing ≃+* C.symm.MatrixRing`. -/
def matrixRingSymmRingEquiv : C.MatrixRing ≃+* C.symm.MatrixRing :=
  { toFun := fun x ↦ ⟨x.br, x.bl, x.tr, x.tl⟩, invFun := fun y ↦ ⟨y.br, y.bl, y.tr, y.tl⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ by ext <;> simp [add_comm], map_add' := fun _ _ ↦ rfl }

/-- `C.diagFst` is full in `C.MatrixRing` iff `(1 : B) ∈ C.sndTraceIdeal`. -/
theorem span_diagFst_eq_top_iff :
    TwoSidedIdeal.span ({C.diagFst} : Set C.MatrixRing) = ⊤ ↔ (1 : B) ∈ C.sndTraceIdeal := by
  constructor
  · intro hfull
    let H : AddSubgroup C.MatrixRing :=
      { carrier := {x | x.br ∈ C.sndTraceIdeal}, zero_mem' := C.sndTraceIdeal.zero_mem,
        add_mem' := fun hx hy ↦ C.sndTraceIdeal.add_mem hx hy,
        neg_mem' := fun hx ↦ C.sndTraceIdeal.neg_mem hx }
    refine ((TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H)).2 fun u x hx v ↦ ?_)
      (hfull ▸ TwoSidedIdeal.mem_top C.MatrixRing (x := 1))
    rw [Set.mem_singleton_iff.1 hx]
    change (u * C.diagFst * v).br ∈ C.sndTraceIdeal
    rw [show (u * C.diagFst * v).br = C.sndPairing u.bl v.tr by simp]
    exact C.sndPairing_mem_sndTraceIdeal u.bl v.tr
  · intro h1
    obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.1 h1
    let I := TwoSidedIdeal.span ({C.diagFst} : Set C.MatrixRing)
    have hmem_fst : C.diagFst ∈ I := TwoSidedIdeal.subset_span rfl
    have hsum_mem : ∑ j : Fin m, (⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ : C.MatrixRing) ∈ I :=
      sum_mem fun j _ ↦ by
        have hp : (⟨0, 0, q j, 0⟩ : C.MatrixRing) * C.diagFst * ⟨0, p j, 0, 0⟩ =
            ⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ := by ext <;> simp
        exact hp ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hmem_fst)
    have hsum_eq : ∑ j : Fin m, (⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ : C.MatrixRing) =
        C.diagSnd := by ext <;> simp [hsum]
    exact TwoSidedIdeal.eq_top I (C.diagFst_add_diagSnd ▸ I.add_mem hmem_fst (hsum_eq ▸ hsum_mem))

/-- `C.diagSnd` is full in `C.MatrixRing` iff `(1 : A) ∈ C.fstTraceIdeal`. -/
theorem span_diagSnd_eq_top_iff :
    TwoSidedIdeal.span ({C.diagSnd} : Set C.MatrixRing) = ⊤ ↔ (1 : A) ∈ C.fstTraceIdeal := by
  have hspan : TwoSidedIdeal.span ({C.diagSnd} : Set C.MatrixRing) = ⊤ ↔
      TwoSidedIdeal.span ({C.symm.diagFst} : Set C.symm.MatrixRing) = ⊤ :=
    ⟨fun h ↦ Set.image_singleton (f := C.matrixRingSymmRingEquiv) (a := C.diagSnd) ▸
        TwoSidedIdeal.span_image_eq_top C.matrixRingSymmRingEquiv.toRingHom h,
      fun h ↦ Set.image_singleton (f := C.matrixRingSymmRingEquiv.symm) (a := C.symm.diagFst) ▸
        TwoSidedIdeal.span_image_eq_top C.matrixRingSymmRingEquiv.symm.toRingHom h⟩
  rw [hspan, C.symm.span_diagFst_eq_top_iff, C.symm_sndTraceIdeal]

/-- Both diagonal idempotents `e₁` and `e₂` are full in `C.MatrixRing` iff `C` is strict. -/
theorem span_diagFst_eq_top_and_span_diagSnd_eq_top_iff_isStrict :
    (TwoSidedIdeal.span ({C.diagFst} : Set C.MatrixRing) = ⊤ ∧
      TwoSidedIdeal.span ({C.diagSnd} : Set C.MatrixRing) = ⊤) ↔ C.IsStrict := by
  rw [C.span_diagFst_eq_top_iff, C.span_diagSnd_eq_top_iff, C.isStrict_iff, and_comm]
end MoritaPairing
end MoritaMatrixRingBimodule

section MoritaMatrixRingAlgebra
variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [IsScalarTower R A P] [IsScalarTower R Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  [IsScalarTower R B Q] [IsScalarTower R Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]

namespace MoritaPairing
variable (C : MoritaPairing R A B P Q)
namespace MatrixRing
variable {C}
/-- Canonical `R`-algebra structure on `C.MatrixRing`. -/
instance instAlgebra : Algebra R C.MatrixRing :=
  Algebra.ofModule
    (fun r x y ↦ MatrixRing.ext (by simp) (by simp [smul_assoc, smul_comm (op y.br) r x.tr])
      (by simp [smul_comm (op y.tl) r x.bl, smul_assoc]) (by simp))
    (fun r x y ↦
      have hopB : op (r • y.br) = r • op y.br := rfl
      have hopA : op (r • y.tl) = r • op y.tl := rfl
      MatrixRing.ext (by simp) (by simp [smul_comm x.tl r y.tr, hopB, smul_assoc])
        (by simp [hopA, smul_assoc, smul_comm x.br r y.bl]) (by simp))

/-- Top-left entry of `algebraMap R C.MatrixRing r` equals `algebraMap R A r`. -/
@[simp, grind =] theorem algebraMap_tl (r : R) :
    (algebraMap R C.MatrixRing r).tl = algebraMap R A r := by simp [Algebra.algebraMap_eq_smul_one]

/-- Top-right entry of `algebraMap R C.MatrixRing r` is `0`. -/
@[simp, grind =] theorem algebraMap_tr (r : R) : (algebraMap R C.MatrixRing r).tr = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Bottom-left entry of `algebraMap R C.MatrixRing r` is `0`. -/
@[simp, grind =] theorem algebraMap_bl (r : R) : (algebraMap R C.MatrixRing r).bl = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Bottom-right entry of `algebraMap R C.MatrixRing r` equals `algebraMap R B r`. -/
@[simp, grind =] theorem algebraMap_br (r : R) :
    (algebraMap R C.MatrixRing r).br = algebraMap R B r := by simp [Algebra.algebraMap_eq_smul_one]
end MatrixRing

/-- Canonical `R`-algebra isomorphism `e₁ Λ(C) e₁ ≃ₐ[R] A` on the first diagonal corner. -/
def diagFstCornerAlgEquiv : C.isIdempotentElem_diagFst.Corner ≃ₐ[R] A where
  toFun u := u.val.tl
  invFun a := ⟨⟨a, 0, 0, 0⟩, (Subsemigroup.mem_corner_iff C.isIdempotentElem_diagFst).2
    ⟨by ext <;> simp, by ext <;> simp⟩⟩
  left_inv u := Subtype.ext <| (C.diagFst_mul_mul_diagFst u.val).symm.trans <| by
    rw [C.isIdempotentElem_diagFst.mul_corner_val, C.isIdempotentElem_diagFst.corner_val_mul]
  right_inv _ := rfl
  map_mul' u v := by
    have hbl := congrArg MatrixRing.bl (C.isIdempotentElem_diagFst.mul_corner_val v)
    rw [MatrixRing.mul_bl, C.diagFst_bl, C.diagFst_br, smul_zero, zero_smul, add_zero] at hbl
    simp [hbl.symm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `C.diagFstCornerAlgEquiv` extracts the top-left entry `u.1.tl`. -/
@[simp, grind =] theorem diagFstCornerAlgEquiv_apply (u : C.isIdempotentElem_diagFst.Corner) :
    C.diagFstCornerAlgEquiv u = u.val.tl := (rfl)

/-- Underlying block matrix of `C.diagFstCornerAlgEquiv.symm a`. -/
@[simp, grind =] theorem val_diagFstCornerAlgEquiv_symm_apply (a : A) :
    (C.diagFstCornerAlgEquiv.symm a).val = ⟨a, 0, 0, 0⟩ := (rfl)

/-- Canonical `R`-algebra isomorphism `e₂ Λ(C) e₂ ≃ₐ[R] B` on the second diagonal corner. -/
def diagSndCornerAlgEquiv : C.isIdempotentElem_diagSnd.Corner ≃ₐ[R] B :=
  (AlgEquiv.ofCommutes
      (C.isIdempotentElem_diagSnd.cornerEquiv C.symm.isIdempotentElem_diagFst
        C.matrixRingSymmRingEquiv (by ext <;> rfl))
      fun _ ↦ Subtype.ext <| by
        change (C.isIdempotentElem_diagSnd.cornerEquiv C.symm.isIdempotentElem_diagFst
          C.matrixRingSymmRingEquiv (by ext <;> rfl) _).val = _
        rw [IsIdempotentElem.val_cornerEquiv_apply]
        rfl).trans
    C.symm.diagFstCornerAlgEquiv

/-- Evaluation of `C.diagSndCornerAlgEquiv` extracts the bottom-right entry `u.1.br`. -/
@[simp, grind =] theorem diagSndCornerAlgEquiv_apply (u : C.isIdempotentElem_diagSnd.Corner) :
    C.diagSndCornerAlgEquiv u = u.val.br :=
  congrArg MatrixRing.tl
    (C.isIdempotentElem_diagSnd.val_cornerEquiv_apply C.symm.isIdempotentElem_diagFst
      C.matrixRingSymmRingEquiv (by ext <;> rfl) u)

/-- Underlying block matrix of `C.diagSndCornerAlgEquiv.symm b`. -/
@[simp, grind =] theorem val_diagSndCornerAlgEquiv_symm_apply (b : B) :
    (C.diagSndCornerAlgEquiv.symm b).val = ⟨0, 0, 0, b⟩ := by
  have h := C.isIdempotentElem_diagSnd.val_cornerEquiv_symm_apply C.symm.isIdempotentElem_diagFst
    C.matrixRingSymmRingEquiv (by ext <;> rfl) (C.symm.diagFstCornerAlgEquiv.symm b)
  exact h.trans rfl
end MoritaPairing
end MoritaMatrixRingAlgebra

end Algebra
