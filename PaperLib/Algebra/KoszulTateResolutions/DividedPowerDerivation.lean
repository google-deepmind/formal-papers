module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Divided-Power Derivations and Homogeneous Piece Equivalences

For a module `V` over a commutative semiring `R`, an `R`-derivation `D` from the universal divided
power algebra `DividedPowerAlgebra R V` to a `DividedPowerAlgebra R V`-module `N` is a
*divided-power derivation* (`DividedPowerAlgebra.IsDPDerivation`) if it satisfies the divided-power
chain rule `D (dp R (k + 1) v) = dp R k v • D (dp R 1 v)` for all `k : ℕ` and `v : V`.

Every `R`-linear map `f : V →ₗ[R] N` extends uniquely to a divided-power derivation
`DividedPowerAlgebra.dpDerivation f` constructed via `DividedPowerAlgebra.lift'` into a trivial
square-zero extension, without factorial division or characteristic assumptions. This yields an
`R`-linear equivalence `DividedPowerAlgebra.dpDerivationEquiv` between the submodule of
divided-power derivations and `V →ₗ[R] N`, together with the universal divided-power Kähler
derivation `DividedPowerAlgebra.kaehlerDP` into `DividedPowerAlgebra R V ⊗[R] V`. Over `ZMod 2`,
ordinary derivations need not satisfy `IsDPDerivation`:
`exists_derivation_char_two_not_isDPDerivation` exhibits an `𝔽₂`-derivation killing all degree-one
generators while sending `dp 2 1` to a nonzero class.

We also construct canonical `R`-linear equivalences `homogeneousZeroEquiv` (`R ≃ₗ[R] Γ⁰_R(V)`) and
`homogeneousOneEquiv` (`V ≃ₗ[R] Γ¹_R(V)`) for every module `V` over any commutative semiring `R`.
Rank-one bases, freeness of homogeneous pieces, and the divided-power shift operator are developed
in `PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift`.

## Main declarations

- `DividedPowerAlgebra.IsDPDerivation`: predicate asserting the divided-power chain rule
  `D (dp R (k + 1) v) = dp R k v • D (dp R 1 v)`.
- `DividedPowerAlgebra.dpDerivation`: universal divided-power derivation extending `f : V →ₗ[R] N`.
- `DividedPowerAlgebra.dpDerivationSubmodule`, `DividedPowerAlgebra.dpDerivationEquiv`: the
  `R`-submodule of divided-power derivations and its `R`-linear equivalence with `V →ₗ[R] N`.
- `DividedPowerAlgebra.kaehlerDP`, `DividedPowerAlgebra.kaehlerDP_lift_eq_dpDerivation`,
  `DividedPowerAlgebra.kaehlerDP_lift_apply`: the universal divided-power Kähler derivation into
  `DividedPowerAlgebra R V ⊗[R] V` and its universal factorization property.
- `DividedPowerAlgebra.charTwoNonDPDerivation`,
  `DividedPowerAlgebra.exists_derivation_char_two_not_isDPDerivation`: characteristic-two witness
  of an ordinary derivation that vanishes in degree `1`, is nonzero on `dp 2 1`, and is not a
  divided-power derivation.
- `DividedPowerAlgebra.homogeneousZeroEquiv`, `DividedPowerAlgebra.homogeneousOneEquiv`:
  canonical `R`-linear equivalences `R ≃ₗ[R] Γ⁰_R(V)` and `V ≃ₗ[R] Γ¹_R(V)`.
-/

public section

open scoped TensorProduct

namespace DividedPowerAlgebra

/-! ### Private symmetric bimodule wrapper for trivial square-zero extensions -/

private structure SymmMod (A N : Type*) where
  val : N

@[ext]
private lemma SymmMod.ext {A N : Type*} {x y : SymmMod A N} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

private instance instAddCommMonoidSymmMod {A N : Type*} [AddCommMonoid N] :
    AddCommMonoid (SymmMod A N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  nsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg SymmMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg SymmMod.mk (zero_add _)
  add_zero _ := congrArg SymmMod.mk (add_zero _)
  nsmul_zero _ := congrArg SymmMod.mk (zero_smul _ _)
  nsmul_succ _ _ := congrArg SymmMod.mk (succ_nsmul _ _)
  add_comm _ _ := congrArg SymmMod.mk (add_comm _ _)

private lemma SymmMod.val_zero {A N : Type*} [AddCommMonoid N] :
    (0 : SymmMod A N).val = 0 := rfl

private lemma SymmMod.val_add {A N : Type*} [AddCommMonoid N] (x y : SymmMod A N) :
    (x + y).val = x.val + y.val := rfl

private lemma SymmMod.val_sum {ι A N : Type*} [AddCommMonoid N] (s : Finset ι)
    (g : ι → SymmMod A N) : (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val :=
  map_sum (⟨⟨SymmMod.val, rfl⟩, fun _ _ ↦ rfl⟩ : SymmMod A N →+ N) g s

private instance instModuleSymmMod {S A N : Type*} [Semiring S] [AddCommMonoid N] [Module S N] :
    Module S (SymmMod A N) where
  smul s x := ⟨s • x.val⟩
  one_smul _ := congrArg SymmMod.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg SymmMod.mk (mul_smul _ _ _)
  smul_zero _ := congrArg SymmMod.mk (smul_zero _)
  smul_add _ _ _ := congrArg SymmMod.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg SymmMod.mk (add_smul _ _ _)
  zero_smul _ := congrArg SymmMod.mk (zero_smul _ _)

private lemma SymmMod.val_smul {S A N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    (s : S) (x : SymmMod A N) : (s • x).val = s • x.val := rfl

private instance instModuleMulOppositeSymmMod {A N : Type*} [CommSemiring A] [AddCommMonoid N]
    [Module A N] : Module Aᵐᵒᵖ (SymmMod A N) where
  smul a x := ⟨a.unop • x.val⟩
  one_smul _ := congrArg SymmMod.mk (one_smul _ _)
  mul_smul a b x := congrArg SymmMod.mk <| by
    change (b.unop * a.unop) • x.val = a.unop • (b.unop • x.val); rw [mul_comm, mul_smul]
  smul_zero _ := congrArg SymmMod.mk (smul_zero _)
  smul_add _ _ _ := congrArg SymmMod.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg SymmMod.mk (add_smul _ _ _)
  zero_smul _ := congrArg SymmMod.mk (zero_smul _ _)

private instance instIsCentralScalarSymmMod {A N : Type*} [CommSemiring A] [AddCommMonoid N]
    [Module A N] : IsCentralScalar A (SymmMod A N) where
  op_smul_eq_smul _ _ := rfl

private instance instIsScalarTowerSymmMod {R A N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] :
    IsScalarTower R A (SymmMod A N) where
  smul_assoc r a x := congrArg SymmMod.mk (smul_assoc r a x.val)

private instance instIsScalarTowerMulOppositeSymmMod {R A N : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N]
    [IsScalarTower R A N] : IsScalarTower R Aᵐᵒᵖ (SymmMod A N) where
  smul_assoc r a x := congrArg SymmMod.mk (smul_assoc r a.unop x.val)

private def sndValLinearMap {R A N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (φ : A →ₐ[R] TrivSqZeroExt A (SymmMod A N)) : A →ₗ[R] N where
  toFun x := (φ x).snd.val
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add, SymmMod.val_add]
  map_smul' r x := by rw [map_smul, TrivSqZeroExt.snd_smul, SymmMod.val_smul, RingHom.id_apply]

private def derivationOfAlgHom {R A N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (φ : A →ₐ[R] TrivSqZeroExt A (SymmMod A N)) (hφ : ∀ x, (φ x).fst = x) : Derivation R A N where
  toLinearMap := sndValLinearMap φ
  map_one_eq_zero' := by
    change (φ 1).snd.val = 0; rw [map_one, TrivSqZeroExt.snd_one, SymmMod.val_zero]
  leibniz' x y := by
    change (φ (x * y)).snd.val = x • (φ y).snd.val + y • (φ x).snd.val
    rw [map_mul, TrivSqZeroExt.snd_mul, hφ x, hφ y, op_smul_eq_smul, SymmMod.val_add,
      SymmMod.val_smul, SymmMod.val_smul]

/-! ### Divided-power derivations and universal property -/

section DPDerivation
variable {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N] [Module (DividedPowerAlgebra R V) N]

/-- An `R`-derivation `D` on `DividedPowerAlgebra R V` is a *divided-power derivation* if
`D (dp R (k + 1) v) = dp R k v • D (dp R 1 v)` for every `k : ℕ` and `v : V`. -/
@[expose] def IsDPDerivation (D : Derivation R (DividedPowerAlgebra R V) N) : Prop :=
  ∀ (k : ℕ) (v : V), D (dp R (k + 1) v) = dp R k v • D (dp R 1 v)

/-- Definitional unfolding of `IsDPDerivation`. -/
theorem isDPDerivation_def (D : Derivation R (DividedPowerAlgebra R V) N) :
    IsDPDerivation D = ∀ (k : ℕ) (v : V), D (dp R (k + 1) v) = dp R k v • D (dp R 1 v) := rfl

/-- Characterization of `IsDPDerivation` by the divided-power chain rule on generators. -/
@[grind =]
theorem isDPDerivation_iff {D : Derivation R (DividedPowerAlgebra R V) N} :
    IsDPDerivation D ↔ ∀ (k : ℕ) (v : V), D (dp R (k + 1) v) = dp R k v • D (dp R 1 v) := Iff.rfl

/-- The zero derivation is a divided-power derivation. -/
theorem isDPDerivation_zero : IsDPDerivation (0 : Derivation R (DividedPowerAlgebra R V) N) :=
  fun _ _ ↦ by simp

/-- The sum of two divided-power derivations is a divided-power derivation. -/
theorem IsDPDerivation.add {D₁ D₂ : Derivation R (DividedPowerAlgebra R V) N}
    (h₁ : IsDPDerivation D₁) (h₂ : IsDPDerivation D₂) : IsDPDerivation (D₁ + D₂) :=
  fun k v ↦ by simp only [add_apply, h₁ k v, h₂ k v, smul_add]

/-- Scalar multiplication preserves divided-power derivations. -/
theorem IsDPDerivation.smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] [SMulCommClass S (DividedPowerAlgebra R V) N]
    (s : S) {D : Derivation R (DividedPowerAlgebra R V) N} (hD : IsDPDerivation D) :
    IsDPDerivation (s • D) :=
  fun k v ↦ by simp only [smul_apply, hD k v, smul_comm s (dp R k v)]

/-- Two divided-power derivations that agree on all degree-one generators `dp R 1 v` are equal. -/
theorem eq_of_isDPDerivation {D₁ D₂ : Derivation R (DividedPowerAlgebra R V) N}
    (h₁ : IsDPDerivation D₁) (h₂ : IsDPDerivation D₂)
    (h : ∀ v, D₁ (dp R 1 v) = D₂ (dp R 1 v)) : D₁ = D₂ := by
  ext x
  induction x using DividedPowerAlgebra.induction_on with
  | C r => simp
  | add x y hx hy => simp [hx, hy]
  | dp x n v hx =>
    rw [Derivation.leibniz, Derivation.leibniz, hx]
    cases n with
    | zero => simp [dp_zero]
    | succ k => rw [h₁ k v, h₂ k v, h v]

variable (R V N) in
/-- The `R`-submodule of `Derivation R (DividedPowerAlgebra R V) N` consisting of divided-power
derivations. -/
@[expose] def dpDerivationSubmodule [SMulCommClass R (DividedPowerAlgebra R V) N] :
    Submodule R (Derivation R (DividedPowerAlgebra R V) N) where
  carrier := {D | IsDPDerivation D}
  zero_mem' := isDPDerivation_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hD := hD.smul r

/-- Membership in `dpDerivationSubmodule R V N` is equivalent to `IsDPDerivation`. -/
@[simp, grind =]
theorem mem_dpDerivationSubmodule [SMulCommClass R (DividedPowerAlgebra R V) N]
    {D : Derivation R (DividedPowerAlgebra R V) N} :
    D ∈ dpDerivationSubmodule R V N ↔ IsDPDerivation D := Iff.rfl

private noncomputable def dpDerivFun (f : V →ₗ[R] N) (p : ℕ × V) :
    TrivSqZeroExt (DividedPowerAlgebra R V) (SymmMod (DividedPowerAlgebra R V) N) :=
  match p.1 with
  | 0 => 1
  | k + 1 => TrivSqZeroExt.inl (dp R (k + 1) p.2) + TrivSqZeroExt.inr ⟨dp R k p.2 • f p.2⟩

private lemma fst_dpDerivFun (f : V →ₗ[R] N) (n : ℕ) (v : V) :
    (dpDerivFun f (n, v)).fst = dp R n v := by
  cases n <;> simp [dpDerivFun, dp_zero]

private lemma snd_dpDerivFun_zero (f : V →ₗ[R] N) (v : V) :
    (dpDerivFun f (0, v)).snd = 0 := rfl

private lemma snd_dpDerivFun_succ (f : V →ₗ[R] N) (k : ℕ) (v : V) :
    (dpDerivFun f (k + 1, v)).snd = ⟨dp R k v • f v⟩ := by simp [dpDerivFun]

private lemma dpDerivFun_mul (f : V →ₗ[R] N) (n p : ℕ) (v : V) :
    dpDerivFun f (n, v) * dpDerivFun f (p, v) =
      (n + p).choose n • dpDerivFun f (n + p, v) := by
  cases n with
  | zero => simp [dpDerivFun]
  | succ a =>
    cases p with
    | zero => simp [dpDerivFun]
    | succ b =>
      have hab : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
      ext
      · simp only [fst_dpDerivFun, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, dp_mul]
      · rw [hab]
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, fst_dpDerivFun,
          snd_dpDerivFun_succ, op_smul_eq_smul, SymmMod.val_add, SymmMod.val_smul]
        rw [← mul_smul, ← mul_smul, dp_mul, dp_mul]
        have hab1 : a + 1 + b = a + b + 1 := by omega
        have hab2 : b + 1 + a = a + b + 1 := by omega
        have hchoose : (a + b + 1).choose (b + 1) = (a + b + 1).choose a := by
          have heq : a + b + 1 = a + (b + 1) := by omega
          rw [heq, Nat.choose_symm_add]
        rw [hab1, hab2, hchoose, Nat.choose_succ_succ (a + b + 1) a, add_smul,
          smul_assoc, smul_assoc, add_comm]

private lemma dpDerivFun_add (f : V →ₗ[R] N) (n : ℕ) (u v : V) :
    dpDerivFun f (n, u + v) =
      (Finset.antidiagonal n).sum fun kl ↦ dpDerivFun f (kl.1, u) * dpDerivFun f (kl.2, v) := by
  cases n with
  | zero => simp [dpDerivFun]
  | succ k =>
    ext
    · rw [fst_dpDerivFun, TrivSqZeroExt.fst_sum]
      simp_rw [TrivSqZeroExt.fst_mul, fst_dpDerivFun]
      exact dp_add
    · rw [snd_dpDerivFun_succ, TrivSqZeroExt.snd_sum, SymmMod.val_sum]
      simp only [TrivSqZeroExt.snd_mul, fst_dpDerivFun, op_smul_eq_smul, SymmMod.val_add,
        SymmMod.val_smul]
      rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ]
      simp only [snd_dpDerivFun_zero, snd_dpDerivFun_succ, SymmMod.val_zero, smul_zero, zero_add,
        ← mul_smul]
      simp_rw [mul_comm (dp R _ v) (dp R _ u), ← Finset.sum_smul, ← dp_add]
      rw [map_add, smul_add, add_comm]

section IsScalarTower
variable [IsScalarTower R (DividedPowerAlgebra R V) N]

private lemma dpDerivFun_smul (f : V →ₗ[R] N) (n : ℕ) (r : R) (v : V) :
    dpDerivFun f (n, r • v) = r ^ n • dpDerivFun f (n, v) := by
  cases n with
  | zero => simp [dpDerivFun]
  | succ k =>
    ext
    · simp [dpDerivFun, dp_smul]
    · simp only [snd_dpDerivFun_succ, TrivSqZeroExt.snd_smul, SymmMod.val_smul]
      rw [dp_smul, map_smul, smul_assoc, ← smul_comm r (dp R k v), ← mul_smul, ← pow_succ]

private noncomputable def dpDerivAlgHom (f : V →ₗ[R] N) :
    DividedPowerAlgebra R V →ₐ[R]
      TrivSqZeroExt (DividedPowerAlgebra R V) (SymmMod (DividedPowerAlgebra R V) N) :=
  lift' (f := dpDerivFun f) (fun _ ↦ rfl) (dpDerivFun_smul f) (dpDerivFun_mul f) (dpDerivFun_add f)

private lemma dpDerivAlgHom_dp (f : V →ₗ[R] N) (n : ℕ) (v : V) :
    dpDerivAlgHom f (dp R n v) = dpDerivFun f (n, v) := lift'_apply_dp ..

private lemma fst_dpDerivAlgHom (f : V →ₗ[R] N) (x : DividedPowerAlgebra R V) :
    (dpDerivAlgHom f x).fst = x := by
  have h : (TrivSqZeroExt.fstHom R (DividedPowerAlgebra R V)
      (SymmMod (DividedPowerAlgebra R V) N)).comp (dpDerivAlgHom f) = AlgHom.id R _ :=
    algHom_ext fun n v ↦ by simp [dpDerivAlgHom_dp, fst_dpDerivFun]
  exact AlgHom.congr_fun h x

/-- The universal divided-power derivation on `DividedPowerAlgebra R V` extending an `R`-linear
map `f : V →ₗ[R] N`, characterized by `dpDerivation f (dp R (k + 1) v) = dp R k v • f v`. -/
noncomputable def dpDerivation (f : V →ₗ[R] N) : Derivation R (DividedPowerAlgebra R V) N :=
  derivationOfAlgHom (dpDerivAlgHom f) (fst_dpDerivAlgHom f)

/-- `dpDerivation f` vanishes on `dp R 0 v = 1`. -/
@[simp, grind =]
theorem dpDerivation_dp_zero (f : V →ₗ[R] N) (v : V) :
    dpDerivation f (dp R 0 v) = 0 := by rw [dp_zero, Derivation.map_one_eq_zero]

/-- Value of `dpDerivation f` on `dp R (k + 1) v`. -/
@[simp, grind =]
theorem dpDerivation_dp_succ (f : V →ₗ[R] N) (k : ℕ) (v : V) :
    dpDerivation f (dp R (k + 1) v) = dp R k v • f v := by
  change (dpDerivAlgHom f (dp R (k + 1) v)).snd.val = dp R k v • f v
  rw [dpDerivAlgHom_dp, snd_dpDerivFun_succ]

/-- Value of `dpDerivation f` on a degree-one generator `dp R 1 v`. -/
@[simp high, grind =]
theorem dpDerivation_dp_one (f : V →ₗ[R] N) (v : V) :
    dpDerivation f (dp R 1 v) = f v := by
  simpa only [Nat.zero_add, dp_zero, one_smul] using dpDerivation_dp_succ f 0 v

/-- Value of `dpDerivation f` on the canonical embedding `embed R V v`. -/
@[simp, grind =]
theorem dpDerivation_embed (f : V →ₗ[R] N) (v : V) :
    dpDerivation f (embed R V v) = f v := by rw [embed_def, dpDerivation_dp_one]

/-- Every `dpDerivation f` satisfies the divided-power chain rule `IsDPDerivation`. -/
theorem isDPDerivation_dpDerivation (f : V →ₗ[R] N) : IsDPDerivation (dpDerivation f) :=
  fun k v ↦ by rw [dpDerivation_dp_succ, dpDerivation_dp_one]

/-- Uniqueness of the universal divided-power derivation: any divided-power derivation `D` whose
restriction to degree-one generators equals `f` coincides with `dpDerivation f`. -/
theorem dpDerivation_unique {D : Derivation R (DividedPowerAlgebra R V) N}
    (hD : IsDPDerivation D) {f : V →ₗ[R] N} (hf : ∀ v, D (dp R 1 v) = f v) :
    D = dpDerivation f :=
  eq_of_isDPDerivation hD (isDPDerivation_dpDerivation f) fun v ↦ by
    rw [hf v, dpDerivation_dp_one]

/-- `dpDerivation` sends the zero linear map to the zero derivation. -/
@[simp]
theorem dpDerivation_zero : dpDerivation (0 : V →ₗ[R] N) = 0 :=
  (dpDerivation_unique isDPDerivation_zero fun _ ↦ rfl).symm

/-- `dpDerivation` is additive in the underlying linear map. -/
@[simp]
theorem dpDerivation_add (f g : V →ₗ[R] N) :
    dpDerivation (f + g) = dpDerivation f + dpDerivation g :=
  (dpDerivation_unique ((isDPDerivation_dpDerivation f).add (isDPDerivation_dpDerivation g))
    fun v ↦ by rw [add_apply, dpDerivation_dp_one, dpDerivation_dp_one, LinearMap.add_apply]).symm

/-- `dpDerivation` is `R`-homogeneous in the underlying linear map. -/
@[simp]
theorem dpDerivation_smul (r : R) (f : V →ₗ[R] N) :
    dpDerivation (r • f) = r • dpDerivation f :=
  (dpDerivation_unique ((isDPDerivation_dpDerivation f).smul r)
    fun v ↦ by rw [smul_apply, dpDerivation_dp_one, LinearMap.smul_apply]).symm

variable (R V N) in
/-- The canonical `R`-linear equivalence between the submodule of divided-power derivations
`dpDerivationSubmodule R V N` and `V →ₗ[R] N`, given by restriction along `embed R V` and
universal divided-power extension `dpDerivation`. -/
noncomputable def dpDerivationEquiv : dpDerivationSubmodule R V N ≃ₗ[R] (V →ₗ[R] N) where
  toFun D := D.val.toLinearMap.comp (embed R V)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun f := ⟨dpDerivation f, isDPDerivation_dpDerivation f⟩
  left_inv D := Subtype.ext <| (dpDerivation_unique D.property fun _ ↦ by rfl).symm
  right_inv f := LinearMap.ext fun v ↦ dpDerivation_embed f v

/-- Evaluation of `dpDerivationEquiv R V N` on a divided-power derivation and a vector `v`. -/
@[simp, grind =]
theorem dpDerivationEquiv_apply (D : dpDerivationSubmodule R V N) (v : V) :
    dpDerivationEquiv R V N D v = D.val (dp R 1 v) := by rfl

/-- The underlying derivation of `(dpDerivationEquiv R V N).symm f` is `dpDerivation f`. -/
@[simp, grind =]
theorem coe_dpDerivationEquiv_symm_apply (f : V →ₗ[R] N) :
    ((dpDerivationEquiv R V N).symm f : Derivation R (DividedPowerAlgebra R V) N) =
      dpDerivation f := by rfl

end IsScalarTower
end DPDerivation

/-! ### Universal divided-power Kähler differential -/

section KaehlerDP
variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The universal divided-power Kähler differential
`d_Γ : DividedPowerAlgebra R V → DividedPowerAlgebra R V ⊗[R] V`, defined as the divided-power
derivation extending `v ↦ 1 ⊗ₜ v`. -/
noncomputable def kaehlerDP :
    Derivation R (DividedPowerAlgebra R V) (DividedPowerAlgebra R V ⊗[R] V) :=
  dpDerivation (TensorProduct.mk R (DividedPowerAlgebra R V) V 1)

/-- Definitional unfolding of `kaehlerDP`. -/
theorem kaehlerDP_def :
    kaehlerDP R V = dpDerivation (TensorProduct.mk R (DividedPowerAlgebra R V) V 1) := by rfl

variable {R V}

/-- `kaehlerDP R V` vanishes on `dp R 0 v = 1`. -/
@[simp, grind =]
theorem kaehlerDP_dp_zero (v : V) : kaehlerDP R V (dp R 0 v) = 0 :=
  dpDerivation_dp_zero _ v

/-- Value of `kaehlerDP R V` on `dp R (k + 1) v`. -/
@[simp, grind =]
theorem kaehlerDP_dp_succ (k : ℕ) (v : V) :
    kaehlerDP R V (dp R (k + 1) v) = dp R k v ⊗ₜ[R] v := by
  rw [kaehlerDP_def, dpDerivation_dp_succ, TensorProduct.mk_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- Value of `kaehlerDP R V` on a degree-one generator `dp R 1 v`. -/
@[simp high, grind =]
theorem kaehlerDP_dp_one (v : V) : kaehlerDP R V (dp R 1 v) = 1 ⊗ₜ[R] v := by
  rw [kaehlerDP_def, dpDerivation_dp_one, TensorProduct.mk_apply]

/-- Value of `kaehlerDP R V` on `embed R V v`. -/
@[simp, grind =]
theorem kaehlerDP_embed (v : V) : kaehlerDP R V (embed R V v) = 1 ⊗ₜ[R] v := by
  rw [embed_def, kaehlerDP_dp_one]

/-- The universal divided-power Kähler differential is a divided-power derivation. -/
theorem isDPDerivation_kaehlerDP : IsDPDerivation (kaehlerDP R V) :=
  isDPDerivation_dpDerivation _

private lemma prod_dp_eq_one_of_sum_eq_zero (l : List (ℕ × V)) (hl : (l.map Prod.fst).sum = 0) :
    (l.map fun nm ↦ dp R nm.1 nm.2).prod = 1 := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl
    simp only [List.map_cons, List.prod_cons, hl.1, dp_zero, one_mul, ih hl.2]

/-- Any `R`-derivation on `DividedPowerAlgebra R V` vanishes on `homogeneousSubmodule 0`. -/
theorem derivation_eq_zero_of_mem_zero {N : Type*} [AddCommMonoid N] [Module R N]
    [Module (DividedPowerAlgebra R V) N] (D : Derivation R (DividedPowerAlgebra R V) N)
    {x : DividedPowerAlgebra R V} (hx : x ∈ homogeneousSubmodule (R := R) (M := V) 0) :
    D x = 0 := by
  induction hx using homogeneousSubmodule_induction with
  | prod_dp l hl => rw [prod_dp_eq_one_of_sum_eq_zero l hl, Derivation.map_one_eq_zero]
  | zero => exact map_zero D
  | add _ _ _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul r _ _ hy => rw [Derivation.map_smul, hy, smul_zero]

/-- `kaehlerDP R V` vanishes on the degree-zero homogeneous piece `homogeneousSubmodule 0`. -/
theorem kaehlerDP_eq_zero_of_mem_zero {x : DividedPowerAlgebra R V}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := V) 0) : kaehlerDP R V x = 0 :=
  derivation_eq_zero_of_mem_zero (kaehlerDP R V) hx

private lemma smul_mem_range_tensorMap_subtype {a b : ℕ} {g : DividedPowerAlgebra R V}
    (hg : g ∈ homogeneousSubmodule (R := R) (M := V) a) {z : DividedPowerAlgebra R V ⊗[R] V}
    (hz : z ∈ LinearMap.range
      (TensorProduct.map (homogeneousSubmodule (R := R) (M := V) b).subtype LinearMap.id)) :
    g • z ∈ LinearMap.range
      (TensorProduct.map (homogeneousSubmodule (R := R) (M := V) (a + b)).subtype
        LinearMap.id) := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul x v =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul', smul_eq_mul]
    exact ⟨⟨g * x.val, mul_mem_homogeneousSubmodule hg x.property⟩ ⊗ₜ[R] v, rfl⟩
  | add _ _ hw₁ hw₂ => rw [map_add, smul_add]; exact Submodule.add_mem _ hw₁ hw₂

private lemma kaehlerDP_list_prod_mem_succ (k : ℕ) (l : List (ℕ × V))
    (hl : (l.map Prod.fst).sum = k + 1) :
    kaehlerDP R V (l.map fun nm ↦ dp R nm.1 nm.2).prod ∈
      LinearMap.range
        (TensorProduct.map (homogeneousSubmodule (R := R) (M := V) k).subtype LinearMap.id) := by
  induction l generalizing k with
  | nil => simp at hl
  | cons nm l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hl ⊢
    rw [Derivation.leibniz]
    match nm with
    | (0, _) =>
      simp only [Nat.zero_add] at hl
      rw [dp_zero, one_smul, Derivation.map_one_eq_zero, smul_zero, add_zero]
      exact ih k hl
    | (a + 1, u) =>
      refine Submodule.add_mem _ ?_ ?_
      · rcases eq_or_ne (l.map Prod.fst).sum 0 with h0 | hne
        · rw [prod_dp_eq_one_of_sum_eq_zero l h0, Derivation.map_one_eq_zero, smul_zero]
          exact Submodule.zero_mem _
        · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hab : a + 1 + b = k := by omega
          exact hab ▸ smul_mem_range_tensorMap_subtype (dp_mem_homogeneousSubmodule (a + 1) u)
            (ih b hb)
      · rw [kaehlerDP_dp_succ, TensorProduct.smul_tmul', smul_eq_mul]
        have hdeg : (l.map Prod.fst).sum + a = k := by omega
        exact ⟨⟨_, hdeg ▸ mul_mem_homogeneousSubmodule (prod_dp_mem_homogeneousSubmodule l)
          (dp_mem_homogeneousSubmodule a u)⟩ ⊗ₜ[R] u, rfl⟩

/-- Homogeneity of `kaehlerDP`: the universal divided-power Kähler differential maps
`homogeneousSubmodule (k + 1)` into the image of `Γᵏ_R(V) ⊗[R] V` inside `Γ_R(V) ⊗[R] V`. -/
theorem kaehlerDP_mem_of_mem_succ {k : ℕ} {x : DividedPowerAlgebra R V}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := V) (k + 1)) :
    kaehlerDP R V x ∈ LinearMap.range
      (TensorProduct.map (homogeneousSubmodule (R := R) (M := V) k).subtype LinearMap.id) := by
  induction hx using homogeneousSubmodule_induction with
  | prod_dp l hl => exact kaehlerDP_list_prod_mem_succ k l hl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r _ _ hy => rw [Derivation.map_smul]; exact Submodule.smul_mem _ r hy

/-- Universal factorization of `dpDerivation f` through `kaehlerDP R V`: for any `R`-linear map
`f : V →ₗ[R] N`, pushing `kaehlerDP R V` forward along the `DividedPowerAlgebra R V`-linear map
`g ⊗ₜ v ↦ g • f v` recovers `dpDerivation f`. -/
theorem kaehlerDP_lift_eq_dpDerivation {N : Type*} [AddCommMonoid N] [Module R N]
    [Module (DividedPowerAlgebra R V) N] [IsScalarTower R (DividedPowerAlgebra R V) N]
    (f : V →ₗ[R] N) :
    (TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul (DividedPowerAlgebra R V) (V →ₗ[R] N)).flip f)).compDer
        (kaehlerDP R V) = dpDerivation f := by
  let φ : DividedPowerAlgebra R V ⊗[R] V →ₗ[DividedPowerAlgebra R V] N :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul (DividedPowerAlgebra R V) (V →ₗ[R] N)).flip f)
  have hD : IsDPDerivation (φ.compDer (kaehlerDP R V)) := fun k v ↦ by
    change φ (kaehlerDP R V (dp R (k + 1) v)) = dp R k v • φ (kaehlerDP R V (dp R 1 v))
    rw [kaehlerDP_dp_succ, kaehlerDP_dp_one, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  refine dpDerivation_unique hD fun v ↦ ?_
  change φ (kaehlerDP R V (dp R 1 v)) = f v
  rw [kaehlerDP_dp_one]; simp [φ]

/-- Elementwise universal factorization of `dpDerivation f` through `kaehlerDP R V`. -/
theorem kaehlerDP_lift_apply {N : Type*} [AddCommMonoid N] [Module R N]
    [Module (DividedPowerAlgebra R V) N] [IsScalarTower R (DividedPowerAlgebra R V) N]
    (f : V →ₗ[R] N) (x : DividedPowerAlgebra R V) :
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul (DividedPowerAlgebra R V) (V →ₗ[R] N)).flip f)
      (kaehlerDP R V x) = dpDerivation f x :=
  Derivation.congr_fun (kaehlerDP_lift_eq_dpDerivation f) x

end KaehlerDP

/-! ### Characteristic-two witness of a non-divided-power derivation -/

section CharTwoWitness
open TrivSqZeroExt

private abbrev Q2 :=
  DividedPowerAlgebra (ZMod 2) (ZMod 2) ⧸ augmentationIdeal (ZMod 2) (ZMod 2)

private noncomputable def charTwoDerivFun (p : ℕ × ZMod 2) :
    TrivSqZeroExt (DividedPowerAlgebra (ZMod 2) (ZMod 2))
      (SymmMod (DividedPowerAlgebra (ZMod 2) (ZMod 2)) Q2) :=
  match p.1 with
  | 0 => 1
  | 1 => inl (dp (ZMod 2) 1 p.2)
  | 2 => inl (dp (ZMod 2) 2 p.2) +
      inr ⟨Ideal.Quotient.mk (augmentationIdeal (ZMod 2) (ZMod 2))
        (algebraMap (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2)) (p.2 ^ 2))⟩
  | n + 3 => inl (dp (ZMod 2) (n + 3) p.2)

private lemma fst_charTwoDerivFun (n : ℕ) (v : ZMod 2) :
    (charTwoDerivFun (n, v)).fst = dp (ZMod 2) n v := by
  match n with
  | 0 => simp [charTwoDerivFun, dp_zero]
  | 1 | 2 | _ + 3 => simp [charTwoDerivFun]

private lemma snd_charTwoDerivFun_eq_zero_of_ne_two {n : ℕ} (hn : n ≠ 2) (v : ZMod 2) :
    (charTwoDerivFun (n, v)).snd = 0 := by
  match n with
  | 0 | 1 | _ + 3 => rfl
  | 2 => exact absurd rfl hn

private lemma dp_smul_quot_eq_zero {k : ℕ} (hk : k ≠ 0) (v : ZMod 2) (q : Q2) :
    dp (ZMod 2) k v • q = 0 := by
  induction q using Quotient.inductionOn with | h x =>
  change Ideal.Quotient.mk (augmentationIdeal (ZMod 2) (ZMod 2)) (dp (ZMod 2) k v * x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right x _ (dp_mem_augmentationIdeal hk v)

private lemma charTwoDerivFun_smul (n : ℕ) (r v : ZMod 2) :
    charTwoDerivFun (n, r • v) = r ^ n • charTwoDerivFun (n, v) := by
  ext
  · rw [fst_charTwoDerivFun, dp_smul, fst_smul, fst_charTwoDerivFun]
  · match n with
    | 0 | 1 | _ + 3 => simp [charTwoDerivFun, SymmMod.val_zero]
    | 2 =>
      have hr : r = 0 ∨ r = 1 := by revert r; decide
      rcases hr with rfl | rfl <;> simp [charTwoDerivFun, SymmMod.val_zero]

private lemma charTwoDerivFun_mul (n p : ℕ) (v : ZMod 2) :
    charTwoDerivFun (n, v) * charTwoDerivFun (p, v) =
      (n + p).choose n • charTwoDerivFun (n + p, v) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [charTwoDerivFun]
  rcases eq_or_ne p 0 with rfl | hp; · simp [charTwoDerivFun]
  ext
  · simp [fst_charTwoDerivFun, dp_mul]
  · simp only [snd_mul, fst_charTwoDerivFun, op_smul_eq_smul, SymmMod.val_add,
      SymmMod.val_smul, dp_smul_quot_eq_zero hn, dp_smul_quot_eq_zero hp, add_zero, snd_smul]
    rcases eq_or_ne (n + p) 2 with h2 | hne2
    · obtain ⟨rfl, rfl⟩ : n = 1 ∧ p = 1 := by omega
      change (0 : Q2) = (2 : ℕ) • _
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2z, zero_smul]
    · rw [snd_charTwoDerivFun_eq_zero_of_ne_two hne2, SymmMod.val_zero, smul_zero]

private lemma charTwoDerivFun_add (n : ℕ) (u v : ZMod 2) :
    charTwoDerivFun (n, u + v) =
      (Finset.antidiagonal n).sum fun kl ↦
        charTwoDerivFun (kl.1, u) * charTwoDerivFun (kl.2, v) := by
  ext
  · rw [fst_charTwoDerivFun, fst_sum]; simp_rw [fst_mul, fst_charTwoDerivFun]; exact dp_add
  · rw [snd_sum, SymmMod.val_sum]
    match n with
    | 0 => simp [charTwoDerivFun, SymmMod.val_zero]
    | 1 =>
      simp [charTwoDerivFun, Finset.Nat.antidiagonal_succ, SymmMod.val_zero, SymmMod.val_add,
        SymmMod.val_smul]
    | 2 =>
      have hchar2 : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by fin_cases u <;> fin_cases v <;> decide
      simp only [Finset.Nat.antidiagonal_succ, Finset.map_cons, Finset.sum_cons,
        Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton]
      change (charTwoDerivFun (2, u + v)).snd.val =
        (charTwoDerivFun (0, u) * charTwoDerivFun (2, v)).snd.val +
          ((charTwoDerivFun (1, u) * charTwoDerivFun (1, v)).snd.val +
            (charTwoDerivFun (2, u) * charTwoDerivFun (0, v)).snd.val)
      simp only [snd_mul, fst_charTwoDerivFun, dp_zero, one_smul, op_smul_eq_smul,
        SymmMod.val_add, SymmMod.val_smul, dp_smul_quot_eq_zero one_ne_zero]
      simp only [charTwoDerivFun, snd_add, snd_inl, snd_inr, snd_one, SymmMod.val_zero,
        smul_zero, add_zero, zero_add]
      rw [hchar2, map_add, map_add, add_comm]
    | n + 3 =>
      rw [snd_charTwoDerivFun_eq_zero_of_ne_two (by omega), SymmMod.val_zero, eq_comm]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      rw [Finset.mem_antidiagonal] at hkl
      simp only [snd_mul, fst_charTwoDerivFun, op_smul_eq_smul, SymmMod.val_add, SymmMod.val_smul]
      have h1 : dp (ZMod 2) kl.1 u • (charTwoDerivFun (kl.2, v)).snd.val = 0 := by
        rcases eq_or_ne kl.1 0 with h0 | h0
        · rw [snd_charTwoDerivFun_eq_zero_of_ne_two (by omega), SymmMod.val_zero, smul_zero]
        · exact dp_smul_quot_eq_zero h0 u _
      have h2 : dp (ZMod 2) kl.2 v • (charTwoDerivFun (kl.1, u)).snd.val = 0 := by
        rcases eq_or_ne kl.2 0 with h0 | h0
        · rw [snd_charTwoDerivFun_eq_zero_of_ne_two (by omega), SymmMod.val_zero, smul_zero]
        · exact dp_smul_quot_eq_zero h0 v _
      rw [h1, h2, add_zero]

private noncomputable def charTwoDerivAlgHom :
    DividedPowerAlgebra (ZMod 2) (ZMod 2) →ₐ[ZMod 2]
      TrivSqZeroExt (DividedPowerAlgebra (ZMod 2) (ZMod 2))
        (SymmMod (DividedPowerAlgebra (ZMod 2) (ZMod 2)) Q2) :=
  lift' (f := charTwoDerivFun) (fun _ ↦ rfl) charTwoDerivFun_smul
    charTwoDerivFun_mul charTwoDerivFun_add

private lemma charTwoDerivAlgHom_dp (n : ℕ) (v : ZMod 2) :
    charTwoDerivAlgHom (dp (ZMod 2) n v) = charTwoDerivFun (n, v) := lift'_apply_dp ..

private lemma fst_charTwoDerivAlgHom (x : DividedPowerAlgebra (ZMod 2) (ZMod 2)) :
    (charTwoDerivAlgHom x).fst = x := by
  have h : (TrivSqZeroExt.fstHom (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2))
      (SymmMod (DividedPowerAlgebra (ZMod 2) (ZMod 2)) Q2)).comp charTwoDerivAlgHom =
      AlgHom.id (ZMod 2) _ :=
    algHom_ext fun n v ↦ by simp [charTwoDerivAlgHom_dp, fst_charTwoDerivFun]
  exact AlgHom.congr_fun h x

/-- An explicit `ZMod 2`-derivation on `DividedPowerAlgebra (ZMod 2) (ZMod 2)` valued in the
residue quotient `Γ_{𝔽₂}(𝔽₂) ⧸ Γ_{𝔽₂}(𝔽₂)₊` that kills every degree-one generator `dp 1 v`, sends
`dp 2 v` to the residue class of `v ^ 2`, and kills `dp (n + 3) v`. -/
noncomputable def charTwoNonDPDerivation :
    Derivation (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2))
      (DividedPowerAlgebra (ZMod 2) (ZMod 2) ⧸ augmentationIdeal (ZMod 2) (ZMod 2)) :=
  derivationOfAlgHom charTwoDerivAlgHom fst_charTwoDerivAlgHom

/-- `charTwoNonDPDerivation` vanishes on every degree-one generator `dp (ZMod 2) 1 v`. -/
@[simp, grind =]
theorem charTwoNonDPDerivation_dp_one (v : ZMod 2) :
    charTwoNonDPDerivation (dp (ZMod 2) 1 v) = 0 := by
  change (charTwoDerivAlgHom (dp (ZMod 2) 1 v)).snd.val = 0
  rw [charTwoDerivAlgHom_dp]; rfl

/-- `charTwoNonDPDerivation` sends `dp (ZMod 2) 2 v` to the residue class of `v ^ 2`. -/
@[simp, grind =]
theorem charTwoNonDPDerivation_dp_two (v : ZMod 2) :
    charTwoNonDPDerivation (dp (ZMod 2) 2 v) =
      Ideal.Quotient.mk (augmentationIdeal (ZMod 2) (ZMod 2))
        (algebraMap (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2)) (v ^ 2)) := by
  change (charTwoDerivAlgHom (dp (ZMod 2) 2 v)).snd.val = _
  rw [charTwoDerivAlgHom_dp]; simp [charTwoDerivFun]

/-- `charTwoNonDPDerivation` vanishes on `dp (ZMod 2) (n + 3) v` for all `n : ℕ`. -/
@[simp, grind =]
theorem charTwoNonDPDerivation_dp_add_three (n : ℕ) (v : ZMod 2) :
    charTwoNonDPDerivation (dp (ZMod 2) (n + 3) v) = 0 := by
  change (charTwoDerivAlgHom (dp (ZMod 2) (n + 3) v)).snd.val = 0
  rw [charTwoDerivAlgHom_dp]; rfl

/-- At `v = 1`, `charTwoNonDPDerivation` evaluates to `1` on `dp (ZMod 2) 2 1`. -/
theorem charTwoNonDPDerivation_dp_two_one :
    charTwoNonDPDerivation (dp (ZMod 2) 2 1) = 1 := by
  rw [charTwoNonDPDerivation_dp_two, one_pow, map_one, map_one]

/-- `charTwoNonDPDerivation` does not satisfy `IsDPDerivation`. -/
theorem not_isDPDerivation_charTwoNonDPDerivation :
    ¬ IsDPDerivation charTwoNonDPDerivation := by
  intro hD
  have h := hD 1 1
  rw [charTwoNonDPDerivation_dp_two, charTwoNonDPDerivation_dp_one, smul_zero] at h
  simp only [one_pow, Ideal.Quotient.eq_zero_iff_mem, algebraMap_mem_augmentationIdeal_iff,
    one_ne_zero] at h

/-- Over `ZMod 2`, there exists an `𝔽₂`-derivation on `DividedPowerAlgebra (ZMod 2) (ZMod 2)`
valued in `Γ_{𝔽₂}(𝔽₂) ⧸ Γ_{𝔽₂}(𝔽₂)₊` that vanishes on all `dp 1 v`, is nonzero at `dp 2 1`, and is
not a divided-power derivation. -/
theorem exists_derivation_char_two_not_isDPDerivation :
    ∃ D : Derivation (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2))
        (DividedPowerAlgebra (ZMod 2) (ZMod 2) ⧸ augmentationIdeal (ZMod 2) (ZMod 2)),
      (∀ v, D (dp (ZMod 2) 1 v) = 0) ∧
        D (dp (ZMod 2) 2 1) = 1 ∧
        D (dp (ZMod 2) 2 1) ≠ 0 ∧
        ¬ IsDPDerivation D := by
  refine ⟨charTwoNonDPDerivation, charTwoNonDPDerivation_dp_one, charTwoNonDPDerivation_dp_two_one,
    ?_, not_isDPDerivation_charTwoNonDPDerivation⟩
  rw [charTwoNonDPDerivation_dp_two]
  simp only [one_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, algebraMap_mem_augmentationIdeal_iff,
    one_ne_zero, not_false_eq_true]

/-- Non-vacuity witness: over `ℤ`, the canonical map `ℤ →ₗ[ℤ] DividedPowerAlgebra ℤ ℤ` induces a
nonzero divided-power derivation. -/
theorem exists_nontrivial_isDPDerivation_int :
    ∃ D : Derivation ℤ (DividedPowerAlgebra ℤ ℤ) (DividedPowerAlgebra ℤ ℤ),
      D ≠ 0 ∧ IsDPDerivation D := by
  refine ⟨dpDerivation (Algebra.linearMap ℤ (DividedPowerAlgebra ℤ ℤ)), ?_,
    isDPDerivation_dpDerivation _⟩
  intro h
  have h1 : dpDerivation (Algebra.linearMap ℤ (DividedPowerAlgebra ℤ ℤ)) (dp ℤ 1 1) = 0 := by
    rw [h]; rfl
  rw [dpDerivation_dp_one, Algebra.linearMap_apply, map_one] at h1
  have haug := congrArg (augmentation ℤ ℤ) h1
  simp at haug

end CharTwoWitness

/-! ### Homogeneous piece equivalences (`Γ⁰`, `Γ¹`, and rank-one `Γᵈ`) -/

section HomogeneousZero
variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The canonical `R`-linear equivalence `R ≃ₗ[R] Γ⁰_R(V)` sending `r` to `r • 1`, with inverse
given by the augmentation `augmentation R V`. -/
noncomputable def homogeneousZeroEquiv :
    R ≃ₗ[R] homogeneousSubmodule (R := R) (M := V) 0 where
  toFun r := r • ⟨1, one_mem_homogeneousSubmodule⟩
  map_add' r s := add_smul r s _
  map_smul' r s := by rw [RingHom.id_apply, smul_eq_mul, mul_smul]
  invFun x := augmentation R V x.val
  left_inv r := by
    change augmentation R V (r • (1 : DividedPowerAlgebra R V)) = r
    rw [Algebra.smul_def, mul_one, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  right_inv x := by
    apply Subtype.ext
    have h1 := DirectSum.decompose_of_mem_same (homogeneousSubmodule (R := R) (M := V)) x.property
    rw [coe_decompose_apply_zero, Algebra.algebraMap_eq_smul_one] at h1
    exact h1

/-- Evaluation of `homogeneousZeroEquiv R V` at a scalar `r : R`. -/
@[simp, grind =]
theorem homogeneousZeroEquiv_apply (r : R) :
    homogeneousZeroEquiv R V r = r • ⟨1, one_mem_homogeneousSubmodule⟩ := by rfl

/-- The underlying algebra element of `homogeneousZeroEquiv R V r` is `algebraMap R _ r`. -/
theorem coe_homogeneousZeroEquiv_apply (r : R) :
    (homogeneousZeroEquiv R V r : DividedPowerAlgebra R V) =
      algebraMap R (DividedPowerAlgebra R V) r := by
  change r • (1 : DividedPowerAlgebra R V) = _; rw [Algebra.algebraMap_eq_smul_one]

/-- The inverse of `homogeneousZeroEquiv R V` evaluates `augmentation R V`. -/
@[simp, grind =]
theorem homogeneousZeroEquiv_symm_apply (x : homogeneousSubmodule (R := R) (M := V) 0) :
    (homogeneousZeroEquiv R V).symm x = augmentation R V x.val := by rfl

end HomogeneousZero

section HomogeneousOne
private def degOneDetectorFun {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    (p : ℕ × V) : TrivSqZeroExt R (SymmMod R V) :=
  match p.1 with
  | 0 => 1
  | 1 => TrivSqZeroExt.inr ⟨p.2⟩
  | _ + 2 => 0

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

private lemma degOneDetectorFun_mul (n p : ℕ) (v : V) :
    degOneDetectorFun (R := R) (n, v) * degOneDetectorFun (R := R) (p, v) =
      (n + p).choose n • degOneDetectorFun (R := R) (n + p, v) := by
  match n, p with
  | 0, _ | _ + 1, 0 | 1, 1 => simp [degOneDetectorFun]
  | 1, p + 2 =>
    have h : 1 + (p + 2) = (p + 1) + 2 := by omega
    rw [h]; simp [degOneDetectorFun]
  | n + 2, m + 1 =>
    have h : n + 2 + (m + 1) = (n + m + 1) + 2 := by omega
    rw [h]; simp [degOneDetectorFun]

private lemma degOneDetectorFun_add (n : ℕ) (u v : V) :
    degOneDetectorFun (R := R) (n, u + v) =
      (Finset.antidiagonal n).sum fun kl ↦
        degOneDetectorFun (R := R) (kl.1, u) * degOneDetectorFun (R := R) (kl.2, v) := by
  match n with
  | 0 => simp [degOneDetectorFun]
  | 1 =>
    ext
    · simp [degOneDetectorFun, Finset.Nat.antidiagonal_succ]
    · simp [degOneDetectorFun, Finset.Nat.antidiagonal_succ, SymmMod.val_add, add_comm]
  | n + 2 =>
    change (0 : TrivSqZeroExt R (SymmMod R V)) = _
    rw [eq_comm]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    match kl with
    | (0, l) =>
      obtain rfl : l = n + 2 := by omega
      simp [degOneDetectorFun]
    | (k + 1, 0) =>
      obtain rfl : k = n + 1 := by omega
      simp [degOneDetectorFun]
    | (1, 1) | (1, _ + 2) | (_ + 2, _ + 1) => simp [degOneDetectorFun]

private lemma degOneDetectorFun_smul (n : ℕ) (r : R) (v : V) :
    degOneDetectorFun (R := R) (n, r • v) = r ^ n • degOneDetectorFun (R := R) (n, v) := by
  match n with
  | 0 | _ + 2 => simp [degOneDetectorFun]
  | 1 => ext <;> simp [degOneDetectorFun, SymmMod.val_smul]

private noncomputable def degOneDetectorAlgHom :
    DividedPowerAlgebra R V →ₐ[R] TrivSqZeroExt R (SymmMod R V) :=
  lift' (f := degOneDetectorFun (R := R) (V := V)) (fun _ ↦ rfl)
    degOneDetectorFun_smul degOneDetectorFun_mul degOneDetectorFun_add

private lemma degOneDetectorAlgHom_dp (n : ℕ) (v : V) :
    degOneDetectorAlgHom (dp R n v) = degOneDetectorFun (R := R) (n, v) :=
  lift'_apply_dp ..

private noncomputable def degOneProj : DividedPowerAlgebra R V →ₗ[R] V where
  toFun x := (degOneDetectorAlgHom x).snd.val
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add, SymmMod.val_add]
  map_smul' r x := by rw [map_smul, TrivSqZeroExt.snd_smul, SymmMod.val_smul, RingHom.id_apply]

private lemma degOneProj_dp_one (v : V) : degOneProj (R := R) (dp R 1 v) = v := by
  change (degOneDetectorAlgHom (dp R 1 v)).snd.val = v
  rw [degOneDetectorAlgHom_dp]; rfl

private lemma prod_dp_deg_one_mem_range_embed (l : List (ℕ × V)) (hl : (l.map Prod.fst).sum = 1) :
    ∃ v : V, (l.map fun nm ↦ dp R nm.1 nm.2).prod = dp R 1 v := by
  induction l with
  | nil => simp at hl
  | cons nm l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hl ⊢
    match nm with
    | (0, _) =>
      simp only [Nat.zero_add] at hl
      obtain ⟨v, hv⟩ := ih hl
      exact ⟨v, by rw [dp_zero, one_mul, hv]⟩
    | (1, u) =>
      have hl0 : (l.map Prod.fst).sum = 0 := by omega
      exact ⟨u, by rw [prod_dp_eq_one_of_sum_eq_zero l hl0, mul_one]⟩
    | (_ + 2, _) => omega

variable (R V) in
/-- The canonical `R`-linear equivalence `V ≃ₗ[R] Γ¹_R(V)` sending `v` to `dp R 1 v`, valid for
every module `V` over any commutative semiring `R`. Its inverse is extracted via `lift'` into the
trivial square-zero extension `TrivSqZeroExt R V`. -/
noncomputable def homogeneousOneEquiv :
    V ≃ₗ[R] homogeneousSubmodule (R := R) (M := V) 1 where
  toFun := LinearMap.codRestrict (homogeneousSubmodule (R := R) (M := V) 1) (embed R V)
    (dp_mem_homogeneousSubmodule 1)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun x := degOneProj (R := R) x.val
  left_inv v := degOneProj_dp_one (R := R) v
  right_inv x := by
    rcases x with ⟨x, hx⟩
    apply Subtype.ext
    change embed R V (degOneProj (R := R) x) = x
    induction hx using homogeneousSubmodule_induction with
    | prod_dp l hl =>
      obtain ⟨v, hv⟩ := prod_dp_deg_one_mem_range_embed (R := R) l hl
      rw [hv, degOneProj_dp_one, embed_def]
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul r _ _ hy => rw [LinearMap.map_smul, LinearMap.map_smul, hy]

/-- Evaluation of `homogeneousOneEquiv R V` at a vector `v : V`. -/
@[simp, grind =]
theorem homogeneousOneEquiv_apply (v : V) :
    homogeneousOneEquiv R V v = ⟨dp R 1 v, dp_mem_homogeneousSubmodule 1 v⟩ := by rfl

/-- The underlying algebra element of `homogeneousOneEquiv R V v` is `dp R 1 v`. -/
theorem coe_homogeneousOneEquiv_apply (v : V) :
    (homogeneousOneEquiv R V v : DividedPowerAlgebra R V) = dp R 1 v := by rfl

/-- The inverse of `homogeneousOneEquiv R V` sends `dp R 1 v` back to `v`. -/
@[simp, grind =]
theorem homogeneousOneEquiv_symm_apply_dp_one (v : V) :
    (homogeneousOneEquiv R V).symm ⟨dp R 1 v, dp_mem_homogeneousSubmodule 1 v⟩ = v := by
  simpa only [homogeneousOneEquiv_apply] using (homogeneousOneEquiv R V).symm_apply_apply v

end HomogeneousOne

end DividedPowerAlgebra
