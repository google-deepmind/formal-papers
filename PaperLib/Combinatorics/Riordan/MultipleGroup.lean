module

public import PaperLib.Combinatorics.Riordan.MultipleArray
public import PaperLib.Combinatorics.Riordan.Subgroups

import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Multiple Riordan Group and Its Subgroups

This module equips `Combinatorics.MultipleRiordanArray R k` over any commutative ring `R`
(`k ≥ 1`) with its root-free group structure under standard Lean axioms, relates group operations
to `Matrix.ltMul` and leading principal submatrices, establishes the formal $k$-th root product
and inverse formulas, constructs `MultipleRiordanArray R 1 ≃* RiordanArray R` and
`RiordanArray.checkerboardSubgroup R →* DoubleRiordanArray R`, defines the normal Appell subgroup
`DoubleRiordanArray.appellSubgroup R`, and provides non-commutativity, inverse, and separation
witnesses over `ℤ`.

## Main declarations

- **Identity, multiplication, inverse, and group structure**:
  `Combinatorics.MultipleRiordanArray.instOne`, `Combinatorics.MultipleRiordanArray.instMul`,
  `Combinatorics.MultipleRiordanArray.invContractProdF`,
  `Combinatorics.MultipleRiordanArray.invG`, `Combinatorics.MultipleRiordanArray.invF`,
  `Combinatorics.MultipleRiordanArray.instInv`, `Combinatorics.MultipleRiordanArray.instGroup`,
  `Combinatorics.MultipleRiordanArray.toMatrix_one`,
  `Combinatorics.MultipleRiordanArray.toMatrix_mul`,
  `Combinatorics.MultipleRiordanArray.toMatrix_mul_inv`,
  `Combinatorics.MultipleRiordanArray.toMatrix_inv_mul`,
  `Combinatorics.MultipleRiordanArray.leadPrincipalHom`.
- **Formal $k$-th root group formulas**:
  `Combinatorics.MultipleRiordanArray.mul_g_of_pow_eq`,
  `Combinatorics.MultipleRiordanArray.h_mul_mul_f_of_pow_eq`,
  `Combinatorics.MultipleRiordanArray.mul_f_of_pow_eq_of_isUnit`,
  `Combinatorics.MultipleRiordanArray.inv_g_of_pow_eq`,
  `Combinatorics.MultipleRiordanArray.inv_f_mul_subst_of_pow_eq`.
- **Isomorphisms, embeddings, and Appell subgroup**:
  `Combinatorics.MultipleRiordanArray.oneEquivRiordan`,
  `Combinatorics.MultipleRiordanArray.checkerboardEmb`,
  `Combinatorics.MultipleRiordanArray.checkerboardEmb_injective`,
  `Combinatorics.DoubleRiordanArray.appellSubgroup`,
  `Combinatorics.DoubleRiordanArray.appellSubgroup_normal`.
- **Witnesses over `ℤ`**:
  `Combinatorics.exists_doubleRiordan_mul_ne_mul_int`,
  `Combinatorics.doubleRiordan_inv_witness_int`,
  `Combinatorics.doubleRiordan_not_in_checkerboard_int`.

## References

* Shakuan Frankson, *Finding an Isomorphism between the Riordan Group and a Subgroup of the
  Double Riordan Group*, arXiv:2410.10709 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open scoped PowerSeries
open PowerSeries (coeff constantCoeff shift expand contract subst HasSubst IsSupportedOnDvd
  isUnit_iff_constantCoeff isUnit_shift_iff coeff_zero_eq_constantCoeff_apply
  X_mul_shift_of_constantCoeff_zero shift_X_mul shift_mul_of_constantCoeff_zero coeff_contract
  constantCoeff_contract coeff_shift expand_X constantCoeff_X coeff_succ_X_mul
  coeff_expand_mul isSupportedOnDvd_expand coeff_X coeff_X_pow)

namespace MultipleRiordanArray

private lemma constantCoeff_subst_eq {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hψ : constantCoeff ψ = 0) : constantCoeff (φ.subst ψ) = constantCoeff φ := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hψ φ
  simpa [PowerSeries.constantCoeff_eq] using h

private lemma subst_prod {R ι : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a)
    (s : Finset ι) (f : ι → R⟦X⟧) : (∏ i ∈ s, f i).subst a = ∏ i ∈ s, (f i).subst a := by
  simp only [← PowerSeries.coe_substAlgHom ha, map_prod]

private lemma isSupportedOnDvd_one {R : Type*} [Semiring R] (f : R⟦X⟧) :
    IsSupportedOnDvd 1 f :=
  PowerSeries.isSupportedOnDvd_iff.mpr fun n hn ↦ absurd (one_dvd n) hn

private lemma expand_eq_subst_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    f.expand k hk = f.subst (PowerSeries.X ^ k) := by
  have h := PowerSeries.subst_expand_eq_subst_pow hk f
    (HasSubst.of_constantCoeff_zero' constantCoeff_X)
  rwa [PowerSeries.X_subst] at h

/-! ### 1. Identity Element -/

section Identity

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k]

/-- The identity $k$-multiple Riordan array `(1; X, …, X)` over `R`. -/
noncomputable instance instOne : One (MultipleRiordanArray R k) where
  one :=
    { g := 1, f := fun _ ↦ PowerSeries.X
      isUnit_constantCoeff_g := by simp, isSupportedOnDvd_g := IsSupportedOnDvd.one k
      constantCoeff_f := fun _ ↦ constantCoeff_X
      isSupportedOnDvd_shift_f := fun _ ↦ by
        rw [PowerSeries.shift_X]; exact IsSupportedOnDvd.one k
      isUnit_coeff_one_f := fun _ ↦ by simp }

/-- Inhabited instance on `Combinatorics.MultipleRiordanArray R k`, given by `1`. -/
noncomputable instance instInhabited : Inhabited (MultipleRiordanArray R k) := ⟨1⟩

/-- Leading column series of `1`. -/
@[simp] theorem one_g : (1 : MultipleRiordanArray R k).g = 1 := rfl

/-- Multiplier series `(1 : MultipleRiordanArray R k).f i`. -/
@[simp] theorem one_f (i : Fin k) : (1 : MultipleRiordanArray R k).f i = PowerSeries.X := rfl

/-- Contraction of the leading column series of `1`. -/
@[simp] theorem contractG_one : (1 : MultipleRiordanArray R k).contractG = 1 := by
  rw [contractG_def, one_g, PowerSeries.contract_one (NeZero.ne k)]

/-- Contraction of each shifted multiplier series of `1`. -/
@[simp] theorem contractF_one (i : Fin k) : (1 : MultipleRiordanArray R k).contractF i = 1 := by
  rw [contractF_def, one_f, PowerSeries.shift_X, PowerSeries.contract_one (NeZero.ne k)]

/-- Multiplier product of `1` equals `X ^ k`. -/
@[simp] theorem prodF_one : (1 : MultipleRiordanArray R k).prodF = PowerSeries.X ^ k := by
  rw [prodF_def]; simp [one_f]

/-- Contracted multiplier product of `1` equals `X`. -/
@[simp] theorem contractProdF_one :
    (1 : MultipleRiordanArray R k).contractProdF = PowerSeries.X := by
  rw [contractProdF_def]; simp [contractF_one]

/-- Prefix multiplier products of `1` equal `X ^ r` for `r ≤ k`. -/
theorem prefixProdF_one {r : ℕ} (hr : r ≤ k) :
    (1 : MultipleRiordanArray R k).prefixProdF r = PowerSeries.X ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [prefixProdF_succ _ hr, ih (Nat.le_of_lt hr), one_f, pow_succ]

/-- Column generating series of `1` in column `m` equals `X ^ m`. -/
@[simp] theorem colGen_one (m : ℕ) :
    (1 : MultipleRiordanArray R k).colGen m = PowerSeries.X ^ m := by
  have hr : m % k ≤ k := Nat.le_of_lt (Nat.mod_lt m (NeZero.pos k))
  rw [colGen_def, one_g, one_mul, prefixProdF_one hr, prodF_one, ← pow_mul, ← pow_add,
    Nat.mod_add_div]

/-- The infinite matrix representation of `1 : MultipleRiordanArray R k` is `1`. -/
@[simp] theorem toMatrix_one : (1 : MultipleRiordanArray R k).toMatrix = 1 := by
  ext n m; simp [toMatrix_apply, entry_def, colGen_one, coeff_X_pow, Matrix.one_apply]

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `1` is `1`. -/
@[simp] theorem leadPrincipal_one (n : ℕ) :
    (1 : MultipleRiordanArray R k).leadPrincipal n = 1 := by
  rw [leadPrincipal_def, toMatrix_one, Matrix.leadPrincipal_one]

end Identity

/-! ### 2. Multiplication and Matrix Compatibility -/

section Multiplication

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k]

/-- Contracting `D.prodF` by `k` yields `D.contractProdF`. -/
theorem contract_prodF (D : MultipleRiordanArray R k) : contract k D.prodF = D.contractProdF := by
  rw [← D.expand_contractProdF, PowerSeries.contract_expand (NeZero.ne k)]

/-- Root-free multiplication on `Combinatorics.MultipleRiordanArray R k`. -/
noncomputable instance instMul : Mul (MultipleRiordanArray R k) where
  mul D₁ D₂ :=
    { g := D₁.g * D₂.contractG.subst D₁.prodF
      f := fun i ↦ D₁.f i * (D₂.contractF i).subst D₁.prodF
      isUnit_constantCoeff_g := by
        rw [map_mul, constantCoeff_subst_eq D₁.constantCoeff_prodF, constantCoeff_contractG]
        exact D₁.isUnit_constantCoeff_g.mul D₂.isUnit_constantCoeff_g
      isSupportedOnDvd_g := D₁.isSupportedOnDvd_g.mul
        (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _ D₁.hasSubst_prodF
          D₁.isSupportedOnDvd_prodF)
      constantCoeff_f := fun i ↦ by rw [map_mul, D₁.constantCoeff_f i, zero_mul]
      isSupportedOnDvd_shift_f := fun i ↦ by
        rw [shift_mul_of_constantCoeff_zero (D₁.constantCoeff_f i)]
        exact (D₁.isSupportedOnDvd_shift_f i).mul
          (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _ D₁.hasSubst_prodF
            D₁.isSupportedOnDvd_prodF)
      isUnit_coeff_one_f := fun i ↦ by
        rw [← isUnit_shift_iff, shift_mul_of_constantCoeff_zero (D₁.constantCoeff_f i)]
        refine (D₁.isUnit_shift_f i).mul (isUnit_iff_constantCoeff.mpr ?_)
        rw [constantCoeff_subst_eq D₁.constantCoeff_prodF, constantCoeff_contractF]
        exact D₂.isUnit_coeff_one_f i }

/-- Leading column series of a product `D₁ * D₂`. -/
@[simp] theorem mul_g (D₁ D₂ : MultipleRiordanArray R k) :
    (D₁ * D₂).g = D₁.g * D₂.contractG.subst D₁.prodF := rfl

/-- Multiplier series `(D₁ * D₂).f i` of a product `D₁ * D₂`. -/
@[simp] theorem mul_f (D₁ D₂ : MultipleRiordanArray R k) (i : Fin k) :
    (D₁ * D₂).f i = D₁.f i * (D₂.contractF i).subst D₁.prodF := rfl

/-- Contraction of the leading column series of `D₁ * D₂`. -/
theorem contractG_mul (D₁ D₂ : MultipleRiordanArray R k) :
    (D₁ * D₂).contractG = D₁.contractG * D₂.contractG.subst D₁.contractProdF := by
  rw [contractG_def, mul_g, PowerSeries.contract_mul_of_isSupportedOnDvd (NeZero.ne k)
      D₁.isSupportedOnDvd_g (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _
        D₁.hasSubst_prodF D₁.isSupportedOnDvd_prodF),
    PowerSeries.contract_subst_of_isSupportedOnDvd (NeZero.ne k) _ D₁.hasSubst_prodF
      D₁.isSupportedOnDvd_prodF, D₁.contract_prodF, ← contractG_def]

/-- Contraction of each shifted multiplier series of `D₁ * D₂`. -/
theorem contractF_mul (D₁ D₂ : MultipleRiordanArray R k) (i : Fin k) :
    (D₁ * D₂).contractF i = D₁.contractF i * (D₂.contractF i).subst D₁.contractProdF := by
  rw [contractF_def, mul_f, shift_mul_of_constantCoeff_zero (D₁.constantCoeff_f i),
    PowerSeries.contract_mul_of_isSupportedOnDvd (NeZero.ne k) (D₁.isSupportedOnDvd_shift_f i)
      (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _ D₁.hasSubst_prodF
        D₁.isSupportedOnDvd_prodF),
    PowerSeries.contract_subst_of_isSupportedOnDvd (NeZero.ne k) _ D₁.hasSubst_prodF
      D₁.isSupportedOnDvd_prodF, D₁.contract_prodF, ← contractF_def]

/-- Multiplier product of `D₁ * D₂` equals `D₂.contractProdF.subst D₁.prodF`. -/
theorem prodF_mul (D₁ D₂ : MultipleRiordanArray R k) :
    (D₁ * D₂).prodF = D₂.contractProdF.subst D₁.prodF := by
  rw [prodF_def, contractProdF_def, PowerSeries.subst_mul D₁.hasSubst_prodF,
    PowerSeries.subst_X D₁.hasSubst_prodF, subst_prod D₁.hasSubst_prodF]
  simp_rw [mul_f]; rw [Finset.prod_mul_distrib, prodF_def]

/-- Contracted multiplier product of `D₁ * D₂` equals
`D₂.contractProdF.subst D₁.contractProdF`. -/
theorem contractProdF_mul (D₁ D₂ : MultipleRiordanArray R k) :
    (D₁ * D₂).contractProdF = D₂.contractProdF.subst D₁.contractProdF := by
  rw [← contract_prodF, prodF_mul,
    PowerSeries.contract_subst_of_isSupportedOnDvd (NeZero.ne k) _ D₁.hasSubst_prodF
      D₁.isSupportedOnDvd_prodF, contract_prodF]

private lemma prefixProdF_eq_X_pow_mul_expand (D : MultipleRiordanArray R k) {r : ℕ}
    (hr : r ≤ k) : D.prefixProdF r = PowerSeries.X ^ r *
      (∏ i : Fin k, if (i : ℕ) < r then D.contractF i else 1).expand k (NeZero.ne k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrk : r < k := hr; let ir : Fin k := ⟨r, hrk⟩
    rw [prefixProdF_succ D hrk, ih (Nat.le_of_lt hrk)]
    have hprod : (∏ i : Fin k, if (i : ℕ) < r + 1 then D.contractF i else 1) =
        (∏ i : Fin k, if (i : ℕ) < r then D.contractF i else 1) * D.contractF ir := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ir),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ ir),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self r) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl r)), one_mul, mul_comm (D.contractF ir)]
      refine congrArg (· * D.contractF ir) (Finset.prod_congr rfl fun i hi ↦ ?_)
      have hne : i.val ≠ r := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [show i.val < r + 1 ↔ i.val < r by omega]
    rw [hprod, map_mul, pow_succ]; conv_lhs => rw [← D.X_mul_expand_contractF ir]
    ring

/-- Matrix multiplication compatibility: `(D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix`.
-/
@[simp] theorem toMatrix_mul (D₁ D₂ : MultipleRiordanArray R k) :
    (D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix := by
  ext n m; simp only [Matrix.ltMul_apply, toMatrix_apply, entry_def]
  let r := m % k; let q := m / k
  let P := ∏ i : Fin k, if (i : ℕ) < r then D₂.contractF i else 1
  let S := D₂.contractG * P * D₂.contractProdF ^ q
  have hcol : D₂.colGen m = PowerSeries.X ^ r * S.expand k (NeZero.ne k) := by
    rw [colGen_def, ← D₂.expand_contractG, D₂.prefixProdF_eq_X_pow_mul_expand
      (Nat.le_of_lt (Nat.mod_lt m (NeZero.pos k))), ← D₂.expand_contractProdF]
    dsimp only [S, P, r, q]; simp only [map_mul, map_pow]; ring
  have hmod : PowerSeries.IsModSupported k r (D₂.colGen m) := by
    rw [hcol]; exact PowerSeries.isModSupported_X_pow_mul_expand (NeZero.ne k) r S
  have hvec := congrFun (D₁.ltMulVec_toMatrix_of_isModSupported
    (Nat.mod_lt m (NeZero.pos k)) hmod) n
  rw [Matrix.ltMulVec_apply, hcol, PowerSeries.slice_X_pow_mul (NeZero.ne k) S] at hvec
  simp only [toMatrix_apply, entry_def, ← hcol] at hvec
  rw [hvec]; refine congrArg (coeff n) ?_
  have hsubP : P.subst D₁.prodF =
      ∏ i : Fin k, if (i : ℕ) < r then (D₂.contractF i).subst D₁.prodF else 1 := by
    dsimp only [P]; rw [subst_prod D₁.hasSubst_prodF]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> [rfl; exact PowerSeries.subst_one _]
  have hpre : D₁.prefixProdF r * P.subst D₁.prodF = (D₁ * D₂).prefixProdF r := by
    rw [prefixProdF_def, prefixProdF_def, hsubP, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> [rfl; rw [mul_one]]
  have hS : S.subst D₁.prodF = D₂.contractG.subst D₁.prodF * P.subst D₁.prodF *
      (D₁ * D₂).prodF ^ q := by
    dsimp only [S]
    rw [PowerSeries.subst_mul D₁.hasSubst_prodF, PowerSeries.subst_mul D₁.hasSubst_prodF,
      PowerSeries.subst_pow D₁.hasSubst_prodF, ← prodF_mul]
  rw [hS, colGen_def, mul_g]; dsimp only [r, q]; rw [← hpre]; ring

/-- Leading principal submatrices preserve multiplication on `MultipleRiordanArray R k`. -/
@[simp] theorem leadPrincipal_mul (D₁ D₂ : MultipleRiordanArray R k) (n : ℕ) :
    (D₁ * D₂).leadPrincipal n = D₁.leadPrincipal n * D₂.leadPrincipal n := by
  rw [leadPrincipal_def, toMatrix_mul, D₁.isLowerTriangular_toMatrix.leadPrincipal_ltMul n,
    ← leadPrincipal_def, ← leadPrincipal_def]

end Multiplication

/-! ### 3. Root-Free Inverse and Group Structure -/

section InverseAndGroup

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k]

/-- Compositional inverse of `D.contractProdF` in `R⟦X⟧`. -/
noncomputable def invContractProdF (D : MultipleRiordanArray R k) : R⟦X⟧ :=
  D.contractProdF.substInvOfIsUnit D.isUnit_coeff_one_contractProdF

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.invContractProdF`. -/
theorem invContractProdF_def (D : MultipleRiordanArray R k) :
    D.invContractProdF = D.contractProdF.substInvOfIsUnit D.isUnit_coeff_one_contractProdF := by
  rfl

/-- The constant coefficient of `D.invContractProdF` is `0`. -/
@[simp, grind =] theorem constantCoeff_invContractProdF (D : MultipleRiordanArray R k) :
    constantCoeff D.invContractProdF = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

/-- `D.invContractProdF` is substitutable in `R⟦X⟧`. -/
theorem hasSubst_invContractProdF (D : MultipleRiordanArray R k) :
    HasSubst D.invContractProdF :=
  HasSubst.of_constantCoeff_zero' D.constantCoeff_invContractProdF

private lemma constantCoeff_contractG_subst_inv (D : MultipleRiordanArray R k) :
    constantCoeff (D.contractG.subst D.invContractProdF) =
      (D.isUnit_constantCoeff_g.unit : R) := by
  rw [constantCoeff_subst_eq D.constantCoeff_invContractProdF, constantCoeff_contractG,
    IsUnit.unit_spec]

private lemma constantCoeff_contractF_subst_inv (D : MultipleRiordanArray R k) (i : Fin k) :
    constantCoeff ((D.contractF i).subst D.invContractProdF) =
      ((D.isUnit_coeff_one_f i).unit : R) := by
  rw [constantCoeff_subst_eq D.constantCoeff_invContractProdF, constantCoeff_contractF,
    IsUnit.unit_spec]

/-- Leading column generating series of the group inverse `D⁻¹`. -/
noncomputable def invG (D : MultipleRiordanArray R k) : R⟦X⟧ :=
  (PowerSeries.invOfUnit (D.contractG.subst D.invContractProdF)
    D.isUnit_constantCoeff_g.unit).expand k (NeZero.ne k)

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.invG`. -/
theorem invG_def (D : MultipleRiordanArray R k) :
    D.invG = (PowerSeries.invOfUnit (D.contractG.subst D.invContractProdF)
      D.isUnit_constantCoeff_g.unit).expand k (NeZero.ne k) := by rfl

/-- Multiplier generating series `(D⁻¹).f i` of the group inverse `D⁻¹`. -/
noncomputable def invF (D : MultipleRiordanArray R k) (i : Fin k) : R⟦X⟧ :=
  PowerSeries.X * (PowerSeries.invOfUnit ((D.contractF i).subst D.invContractProdF)
    (D.isUnit_coeff_one_f i).unit).expand k (NeZero.ne k)

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.invF`. -/
theorem invF_def (D : MultipleRiordanArray R k) (i : Fin k) :
    D.invF i = PowerSeries.X * (PowerSeries.invOfUnit ((D.contractF i).subst D.invContractProdF)
      (D.isUnit_coeff_one_f i).unit).expand k (NeZero.ne k) := by rfl

/-- Root-free group inverse on `Combinatorics.MultipleRiordanArray R k`. -/
noncomputable instance instInv : Inv (MultipleRiordanArray R k) where
  inv D :=
    { g := D.invG, f := D.invF
      isUnit_constantCoeff_g := by
        rw [invG_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_invOfUnit]
        exact Units.isUnit _
      isSupportedOnDvd_g := by rw [invG_def]; exact isSupportedOnDvd_expand (NeZero.ne k) _
      constantCoeff_f := fun i ↦ by rw [invF_def, map_mul, constantCoeff_X, zero_mul]
      isSupportedOnDvd_shift_f := fun i ↦ by
        rw [invF_def, shift_X_mul]; exact isSupportedOnDvd_expand (NeZero.ne k) _
      isUnit_coeff_one_f := fun i ↦ by
        rw [invF_def, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_invOfUnit]
        exact Units.isUnit _ }

/-- Leading column generating series of `D⁻¹`. -/
theorem inv_g (D : MultipleRiordanArray R k) : (D⁻¹).g = D.invG := rfl

/-- Multiplier generating series of `D⁻¹`. -/
theorem inv_f (D : MultipleRiordanArray R k) (i : Fin k) : (D⁻¹).f i = D.invF i := rfl

/-- Contraction of the leading column series of `D⁻¹`. -/
theorem contractG_inv (D : MultipleRiordanArray R k) :
    (D⁻¹).contractG = PowerSeries.invOfUnit (D.contractG.subst D.invContractProdF)
      D.isUnit_constantCoeff_g.unit := by
  rw [contractG_def, inv_g, invG_def, PowerSeries.contract_expand (NeZero.ne k)]

/-- Contraction of each shifted multiplier series of `D⁻¹`. -/
theorem contractF_inv (D : MultipleRiordanArray R k) (i : Fin k) :
    (D⁻¹).contractF i = PowerSeries.invOfUnit ((D.contractF i).subst D.invContractProdF)
      (D.isUnit_coeff_one_f i).unit := by
  rw [contractF_def, inv_f, invF_def, shift_X_mul, PowerSeries.contract_expand (NeZero.ne k)]

/-- The contracted multiplier product of `D⁻¹` equals `D.invContractProdF`. -/
theorem contractProdF_inv (D : MultipleRiordanArray R k) :
    (D⁻¹).contractProdF = D.invContractProdF := by
  have hsub : PowerSeries.X = D.invContractProdF *
      ∏ i : Fin k, (D.contractF i).subst D.invContractProdF := by
    have hr := PowerSeries.subst_substInvOfIsUnit_right D.contractProdF
      D.constantCoeff_contractProdF D.isUnit_coeff_one_contractProdF
    rw [← invContractProdF_def] at hr; nth_rw 1 [D.contractProdF_def] at hr
    rw [PowerSeries.subst_mul D.hasSubst_invContractProdF,
      PowerSeries.subst_X D.hasSubst_invContractProdF,
      subst_prod D.hasSubst_invContractProdF] at hr
    exact hr.symm
  have hprod : (∏ i : Fin k, (D.contractF i).subst D.invContractProdF) *
      ∏ i : Fin k, (D⁻¹).contractF i = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [contractF_inv]
    exact PowerSeries.mul_invOfUnit _ _ (D.constantCoeff_contractF_subst_inv i)
  calc (D⁻¹).contractProdF
      = PowerSeries.X * ∏ i : Fin k, (D⁻¹).contractF i := contractProdF_def _
    _ = (D.invContractProdF * ∏ i : Fin k, (D.contractF i).subst D.invContractProdF) *
          ∏ i : Fin k, (D⁻¹).contractF i := by rw [← hsub]
    _ = D.invContractProdF * ((∏ i : Fin k, (D.contractF i).subst D.invContractProdF) *
          ∏ i : Fin k, (D⁻¹).contractF i) := mul_assoc _ _ _
    _ = D.invContractProdF := by rw [hprod, mul_one]

/-- The multiplier product of `D⁻¹` equals `D.invContractProdF.expand k (NeZero.ne k)`. -/
theorem prodF_inv (D : MultipleRiordanArray R k) :
    (D⁻¹).prodF = D.invContractProdF.expand k (NeZero.ne k) := by
  rw [← (D⁻¹).expand_contractProdF, contractProdF_inv]

/-- Group structure on `Combinatorics.MultipleRiordanArray R k` over any commutative ring `R`. -/
noncomputable instance instGroup : Group (MultipleRiordanArray R k) where
  one_mul D := toMatrix_injective (by simp)
  mul_one D := toMatrix_injective (by
    rw [toMatrix_mul, toMatrix_one, D.isLowerTriangular_toMatrix.ltMul_one])
  mul_assoc D₁ D₂ D₃ := toMatrix_injective (by
    simp only [toMatrix_mul]; exact D₂.isLowerTriangular_toMatrix.ltMul_assoc)
  inv_mul_cancel D := by
    ext : 1
    · have hsub : PowerSeries.expand k (NeZero.ne k) (D.contractG.subst D.invContractProdF) =
          D.contractG.subst (PowerSeries.expand k (NeZero.ne k) D.invContractProdF) :=
        PowerSeries.expand_subst k (NeZero.ne k) D.hasSubst_invContractProdF D.contractG
      rw [mul_g, inv_g, invG_def, prodF_inv, ← hsub, ← map_mul,
        PowerSeries.invOfUnit_mul _ _ D.constantCoeff_contractG_subst_inv, map_one, one_g]
    · funext i
      have hsub : PowerSeries.expand k (NeZero.ne k)
            ((D.contractF i).subst D.invContractProdF) =
          (D.contractF i).subst (PowerSeries.expand k (NeZero.ne k) D.invContractProdF) :=
        PowerSeries.expand_subst k (NeZero.ne k) D.hasSubst_invContractProdF (D.contractF i)
      rw [mul_f, inv_f, invF_def, prodF_inv, ← hsub, mul_assoc, ← map_mul,
        PowerSeries.invOfUnit_mul _ _ (D.constantCoeff_contractF_subst_inv i),
        map_one, mul_one, one_f]

/-- Right inverse identity for infinite matrices: `D.toMatrix.ltMul (D⁻¹).toMatrix = 1`. -/
theorem toMatrix_mul_inv (D : MultipleRiordanArray R k) :
    D.toMatrix.ltMul (D⁻¹).toMatrix = 1 := by
  rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- Left inverse identity for infinite matrices: `(D⁻¹).toMatrix.ltMul D.toMatrix = 1`. -/
theorem toMatrix_inv_mul (D : MultipleRiordanArray R k) :
    (D⁻¹).toMatrix.ltMul D.toMatrix = 1 := by
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- Right inverse identity on `(n + 1) × (n + 1)` leading principal submatrices. -/
theorem leadPrincipal_mul_inv (D : MultipleRiordanArray R k) (n : ℕ) :
    D.leadPrincipal n * (D⁻¹).leadPrincipal n = 1 := by
  rw [← leadPrincipal_mul, mul_inv_cancel, leadPrincipal_one]

/-- Left inverse identity on `(n + 1) × (n + 1)` leading principal submatrices. -/
theorem leadPrincipal_inv_mul (D : MultipleRiordanArray R k) (n : ℕ) :
    (D⁻¹).leadPrincipal n * D.leadPrincipal n = 1 := by
  rw [← leadPrincipal_mul, inv_mul_cancel, leadPrincipal_one]

end InverseAndGroup

section LeadPrincipalHom

/-- Group homomorphism sending a $k$-multiple Riordan array to its `(n + 1) × (n + 1)`
leading principal submatrix. -/
noncomputable def leadPrincipalHom (R : Type*) [CommRing R] (k : ℕ) [NeZero k] (n : ℕ) :
    MultipleRiordanArray R k →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun D := D.leadPrincipal n
  map_one' := leadPrincipal_one n
  map_mul' D₁ D₂ := leadPrincipal_mul D₁ D₂ n

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.leadPrincipalHom`. -/
theorem leadPrincipalHom_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] (n : ℕ)
    (D : MultipleRiordanArray R k) : leadPrincipalHom R k n D = D.leadPrincipal n := by rfl

/-- Evaluation of `Combinatorics.MultipleRiordanArray.leadPrincipalHom`. -/
@[simp, grind =] theorem leadPrincipalHom_apply (R : Type*) [CommRing R] (k : ℕ) [NeZero k]
    (n : ℕ) (D : MultipleRiordanArray R k) : leadPrincipalHom R k n D = D.leadPrincipal n := by
  rfl

end LeadPrincipalHom

/-! ### 4. Formal `k`-th Root Group Formulas -/

section RootFormulas

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k]

/-- Formal $k$-th root product rule for the leading column series: if `h(0) = 0` and
`h ^ k = D₁.prodF`, then `(D₁ * D₂).g = D₁.g * D₂.g.subst h`. -/
theorem mul_g_of_pow_eq (D₁ D₂ : MultipleRiordanArray R k) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hhk : h ^ k = D₁.prodF) :
    (D₁ * D₂).g = D₁.g * D₂.g.subst h := by
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh₀
  rw [mul_g]; refine congrArg (D₁.g * ·) ?_
  calc D₂.contractG.subst D₁.prodF = D₂.contractG.subst (h ^ k) := by rw [hhk]
    _ = (D₂.contractG.expand k (NeZero.ne k)).subst h :=
        (PowerSeries.subst_expand_eq_subst_pow (NeZero.ne k) D₂.contractG hs).symm
    _ = D₂.g.subst h := by rw [D₂.expand_contractG]

/-- Formal $k$-th root product rule for multipliers in cleared-denominator form: if `h(0) = 0` and
`h ^ k = D₁.prodF`, then `h * (D₁ * D₂).f i = D₁.f i * (D₂.f i).subst h`. -/
theorem h_mul_mul_f_of_pow_eq (D₁ D₂ : MultipleRiordanArray R k) (i : Fin k) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hhk : h ^ k = D₁.prodF) :
    h * (D₁ * D₂).f i = D₁.f i * (D₂.f i).subst h := by
  have hs : HasSubst h := HasSubst.of_constantCoeff_zero' hh₀
  have hsub : (D₂.f i).subst h = h * (D₂.contractF i).subst D₁.prodF := by
    conv_lhs => rw [← D₂.X_mul_expand_contractF i]
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
      PowerSeries.subst_expand_eq_subst_pow (NeZero.ne k) (D₂.contractF i) hs, hhk]
  rw [mul_f, hsub]; ring

/-- Formal $k$-th root product rule for shifted multipliers when `[X¹] h` is a unit. -/
theorem mul_f_of_pow_eq_of_isUnit (D₁ D₂ : MultipleRiordanArray R k) (i : Fin k) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hhk : h ^ k = D₁.prodF) :
    shift ((D₁ * D₂).f i) =
      shift (D₁.f i) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ * shift ((D₂.f i).subst h) := by
  have hX2 : PowerSeries.X * (shift h * shift ((D₁ * D₂).f i)) =
      PowerSeries.X * (shift (D₁.f i) * shift ((D₂.f i).subst h)) := by
    have hshift := congrArg shift (h_mul_mul_f_of_pow_eq D₁ D₂ i hh₀ hhk)
    rw [shift_mul_of_constantCoeff_zero hh₀,
      shift_mul_of_constantCoeff_zero (D₁.constantCoeff_f i),
      ← X_mul_shift_of_constantCoeff_zero ((D₁ * D₂).constantCoeff_f i),
      ← X_mul_shift_of_constantCoeff_zero
        (PowerSeries.constantCoeff_subst_eq_zero hh₀ _ (D₂.constantCoeff_f i))] at hshift
    linear_combination hshift
  have hsh := congrArg shift hX2
  rw [shift_X_mul, shift_X_mul] at hsh
  let u := ((isUnit_shift_iff h).mpr hh₁).unit
  have hu : (u : R⟦X⟧) = shift h := ((isUnit_shift_iff h).mpr hh₁).unit_spec
  calc shift ((D₁ * D₂).f i)
      = (↑u⁻¹ : R⟦X⟧) * (shift h * shift ((D₁ * D₂).f i)) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    _ = shift (D₁.f i) * ↑u⁻¹ * shift ((D₂.f i).subst h) := by rw [hsh]; ring

/-- Formal $k$-th root inverse formula for `g`: when `h(0) = 0`, `[X¹] h ∈ Rˣ`, and
`h ^ k = D.prodF`, its compositional inverse `hbar := h.substInvOfIsUnit hh₁` satisfies
`hbar ^ k = D.invContractProdF.expand k (NeZero.ne k)` and `(D⁻¹).g * D.g.subst hbar = 1`. -/
theorem inv_g_of_pow_eq (D : MultipleRiordanArray R k) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hhk : h ^ k = D.prodF) :
    (h.substInvOfIsUnit hh₁) ^ k = D.invContractProdF.expand k (NeZero.ne k) ∧
      (D⁻¹).g * D.g.subst (h.substInvOfIsUnit hh₁) = 1 := by
  let hbar := h.substInvOfIsUnit hh₁
  have hbar₀ : constantCoeff hbar = 0 := PowerSeries.constantCoeff_substInvOfIsUnit h hh₁
  have hs_hbar : HasSubst hbar := HasSubst.of_constantCoeff_zero' hbar₀
  have hs_hbar_k : HasSubst (hbar ^ k) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_pow, hbar₀, zero_pow (NeZero.ne k)])
  have hsub_k : D.contractProdF.subst (hbar ^ k) = PowerSeries.X ^ k := by
    rw [← PowerSeries.subst_expand_eq_subst_pow (NeZero.ne k) D.contractProdF hs_hbar,
      D.expand_contractProdF, ← hhk, PowerSeries.subst_pow hs_hbar,
      PowerSeries.subst_substInvOfIsUnit_right h hh₀ hh₁]
  have hcomp : PowerSeries.subst (hbar ^ k)
        (PowerSeries.subst D.contractProdF D.invContractProdF) =
      PowerSeries.subst (PowerSeries.subst (hbar ^ k) D.contractProdF) D.invContractProdF :=
    PowerSeries.subst_comp_subst_apply (R := R) (S := R) (T := R) D.hasSubst_contractProdF
      hs_hbar_k D.invContractProdF
  have hleft : PowerSeries.subst D.contractProdF D.invContractProdF = PowerSeries.X := by
    rw [invContractProdF_def]
    exact PowerSeries.subst_substInvOfIsUnit_left D.contractProdF D.constantCoeff_contractProdF
      D.isUnit_coeff_one_contractProdF
  have hpow : hbar ^ k = D.invContractProdF.expand k (NeZero.ne k) := by
    calc hbar ^ k = PowerSeries.subst (hbar ^ k) (PowerSeries.X : R⟦X⟧) :=
          (PowerSeries.subst_X hs_hbar_k).symm
      _ = PowerSeries.subst (hbar ^ k)
            (PowerSeries.subst D.contractProdF D.invContractProdF) := by rw [hleft]
      _ = PowerSeries.subst (PowerSeries.subst (hbar ^ k) D.contractProdF) D.invContractProdF :=
          hcomp
      _ = D.invContractProdF.subst (PowerSeries.X ^ k) := by rw [hsub_k]
      _ = D.invContractProdF.expand k (NeZero.ne k) :=
          (expand_eq_subst_X_pow (NeZero.ne k) D.invContractProdF).symm
  refine ⟨hpow, ?_⟩
  rw [← mul_g_of_pow_eq (D⁻¹) D hbar₀ (hpow.trans D.prodF_inv.symm), inv_mul_cancel, one_g]

/-- Formal $k$-th root inverse formula for multipliers:
`(D⁻¹).f i * (D.f i).subst (h.substInvOfIsUnit hh₁) = PowerSeries.X * h.substInvOfIsUnit hh₁`.
-/
theorem inv_f_mul_subst_of_pow_eq (D : MultipleRiordanArray R k) (i : Fin k) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hhk : h ^ k = D.prodF) :
    (D⁻¹).f i * (D.f i).subst (h.substInvOfIsUnit hh₁) =
      PowerSeries.X * h.substInvOfIsUnit hh₁ := by
  have hmul := h_mul_mul_f_of_pow_eq (D⁻¹) D i
    (PowerSeries.constantCoeff_substInvOfIsUnit h hh₁)
    ((D.inv_g_of_pow_eq hh₀ hh₁ hhk).1.trans D.prodF_inv.symm)
  rw [inv_mul_cancel, one_f] at hmul; rw [← hmul, mul_comm]

end RootFormulas

/-! ### 5. Isomorphisms and Embeddings -/

section Homomorphisms

/-- Multiplicative group isomorphism `MultipleRiordanArray R 1 ≃* RiordanArray R` identifying
$1$-multiple Riordan arrays with classical proper Riordan arrays. -/
noncomputable def oneEquivRiordan (R : Type*) [CommRing R] :
    MultipleRiordanArray R 1 ≃* RiordanArray R where
  toFun D :=
    { g := D.g, f := D.f 0, isUnit_constantCoeff_g := D.isUnit_constantCoeff_g,
      constantCoeff_f := D.constantCoeff_f 0, isUnit_coeff_one_f := D.isUnit_coeff_one_f 0 }
  invFun D :=
    { g := D.g, f := fun _ ↦ D.f, isUnit_constantCoeff_g := D.isUnit_constantCoeff_g,
      isSupportedOnDvd_g := isSupportedOnDvd_one D.g,
      constantCoeff_f := fun _ ↦ D.constantCoeff_f,
      isSupportedOnDvd_shift_f := fun _ ↦ isSupportedOnDvd_one _,
      isUnit_coeff_one_f := fun _ ↦ D.isUnit_coeff_one_f }
  left_inv D := by ext : 1 <;> [rfl; (funext i; fin_cases i; rfl)]
  right_inv _ := rfl
  map_mul' D₁ D₂ := by
    have hprod : D₁.prodF = D₁.f 0 := by rw [prodF_def, Fin.prod_univ_one]
    have hg : D₂.contractG = D₂.g := by rw [contractG_def, PowerSeries.contract_one_left]
    have hf : D₂.contractF 0 = shift (D₂.f 0) := by
      rw [contractF_def, PowerSeries.contract_one_left]
    refine RiordanArray.ext (by simp [mul_g, hprod, hg]) ?_
    simp only [mul_f, RiordanArray.mul_f, hprod, hf]
    have hs : HasSubst (D₁.f 0) := D₁.hasSubst_f 0
    calc D₁.f 0 * (shift (D₂.f 0)).subst (D₁.f 0)
        = (PowerSeries.X * shift (D₂.f 0)).subst (D₁.f 0) := by
          rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
      _ = (D₂.f 0).subst (D₁.f 0) := by
          rw [X_mul_shift_of_constantCoeff_zero (D₂.constantCoeff_f 0)]

/-- Forward evaluation of `Combinatorics.MultipleRiordanArray.oneEquivRiordan`. -/
theorem oneEquivRiordan_apply (R : Type*) [CommRing R] (D : MultipleRiordanArray R 1) :
    oneEquivRiordan R D =
      ⟨D.g, D.f 0, D.isUnit_constantCoeff_g, D.constantCoeff_f 0, D.isUnit_coeff_one_f 0⟩ := by
  rfl

/-- Inverse evaluation of `Combinatorics.MultipleRiordanArray.oneEquivRiordan`. -/
theorem oneEquivRiordan_symm_apply (R : Type*) [CommRing R] (D : RiordanArray R) :
    (oneEquivRiordan R).symm D = ⟨D.g, fun _ ↦ D.f, D.isUnit_constantCoeff_g,
      PowerSeries.isSupportedOnDvd_iff.mpr fun n hn ↦ absurd (one_dvd n) hn,
      fun _ ↦ D.constantCoeff_f,
      fun _ ↦ PowerSeries.isSupportedOnDvd_iff.mpr fun n hn ↦ absurd (one_dvd n) hn,
      fun _ ↦ D.isUnit_coeff_one_f⟩ := by rfl

/-- Leading column series under `oneEquivRiordan`. -/
@[simp] theorem oneEquivRiordan_apply_g (R : Type*) [CommRing R]
    (D : MultipleRiordanArray R 1) : (oneEquivRiordan R D).g = D.g := by rfl

/-- Multiplier series under `oneEquivRiordan`. -/
@[simp] theorem oneEquivRiordan_apply_f (R : Type*) [CommRing R]
    (D : MultipleRiordanArray R 1) : (oneEquivRiordan R D).f = D.f 0 := by rfl

/-- Leading column series under `(oneEquivRiordan R).symm`. -/
@[simp] theorem oneEquivRiordan_symm_apply_g (R : Type*) [CommRing R] (D : RiordanArray R) :
    ((oneEquivRiordan R).symm D).g = D.g := by rfl

/-- Multiplier series under `(oneEquivRiordan R).symm`. -/
@[simp] theorem oneEquivRiordan_symm_apply_f (R : Type*) [CommRing R] (D : RiordanArray R)
    (i : Fin 1) : ((oneEquivRiordan R).symm D).f i = D.f := by rfl

private noncomputable def checkerboardToDouble {R : Type*} [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) : DoubleRiordanArray R :=
  DoubleRiordanArray.mk₂ C.val.g C.val.f C.val.f C.val.isUnit_constantCoeff_g
    (RiordanArray.mem_checkerboardSubgroup.mp C.property).1
    (RiordanArray.mem_checkerboardSubgroup.mp C.property).2 C.val.isUnit_coeff_one_f
    (RiordanArray.mem_checkerboardSubgroup.mp C.property).2 C.val.isUnit_coeff_one_f

private lemma checkerboardToDouble_g {R : Type*} [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) : (checkerboardToDouble C).g = C.val.g :=
  DoubleRiordanArray.mk₂_g ..

private lemma checkerboardToDouble_f {R : Type*} [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) (i : Fin 2) :
    (checkerboardToDouble C).f i = C.val.f := by
  fin_cases i <;> [exact DoubleRiordanArray.mk₂_f_zero ..; exact DoubleRiordanArray.mk₂_f_one ..]

/-- Monoid homomorphism embedding `RiordanArray.checkerboardSubgroup R` into
`DoubleRiordanArray R` via `(g, f) ↦ (g; f, f)`. -/
noncomputable def checkerboardEmb (R : Type*) [CommRing R] :
    ↥(RiordanArray.checkerboardSubgroup R) →* DoubleRiordanArray R where
  toFun := checkerboardToDouble
  map_one' := DoubleRiordanArray.ext₂ (checkerboardToDouble_g 1)
    (checkerboardToDouble_f 1 0) (checkerboardToDouble_f 1 1)
  map_mul' C₁ C₂ := by
    have hpow : C₁.val.f ^ 2 = (checkerboardToDouble C₁).prodF := by
      rw [prodF_double_eq, checkerboardToDouble_f, checkerboardToDouble_f, sq]
    have hg : (checkerboardToDouble C₁ * checkerboardToDouble C₂).g =
        (checkerboardToDouble (C₁ * C₂)).g := by
      rw [mul_g_of_pow_eq _ _ C₁.val.constantCoeff_f hpow, checkerboardToDouble_g,
        checkerboardToDouble_g, checkerboardToDouble_g, Subgroup.coe_mul, RiordanArray.mul_g]
    have hf : ∀ i : Fin 2, (checkerboardToDouble C₁ * checkerboardToDouble C₂).f i =
        (checkerboardToDouble (C₁ * C₂)).f i := fun i ↦ by
      have hmul := h_mul_mul_f_of_pow_eq (checkerboardToDouble C₁) (checkerboardToDouble C₂) i
        C₁.val.constantCoeff_f hpow
      rw [checkerboardToDouble_f, checkerboardToDouble_f, ← RiordanArray.mul_f,
        ← Subgroup.coe_mul, ← checkerboardToDouble_f (C₁ * C₂) i] at hmul
      have hsh := congrArg shift hmul
      rw [shift_mul_of_constantCoeff_zero C₁.val.constantCoeff_f,
        shift_mul_of_constantCoeff_zero C₁.val.constantCoeff_f] at hsh
      exact C₁.val.isUnit_shift_f.mul_left_cancel hsh
    exact DoubleRiordanArray.ext₂ hg.symm (hf 0).symm (hf 1).symm

/-- Unfolding formula for `Combinatorics.MultipleRiordanArray.checkerboardEmb`. -/
theorem checkerboardEmb_def (R : Type*) [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    checkerboardEmb R C =
        DoubleRiordanArray.mk₂ C.val.g C.val.f C.val.f C.val.isUnit_constantCoeff_g
      (RiordanArray.mem_checkerboardSubgroup.mp C.property).1
      (RiordanArray.mem_checkerboardSubgroup.mp C.property).2 C.val.isUnit_coeff_one_f
      (RiordanArray.mem_checkerboardSubgroup.mp C.property).2 C.val.isUnit_coeff_one_f := by rfl

/-- Leading column series of `checkerboardEmb R C`. -/
@[simp] theorem checkerboardEmb_g (R : Type*) [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardEmb R C).g = C.val.g := by
  rw [checkerboardEmb_def, DoubleRiordanArray.mk₂_g]

/-- First multiplier series of `checkerboardEmb R C`. -/
@[simp] theorem checkerboardEmb_f_zero (R : Type*) [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardEmb R C).f 0 = C.val.f := by
  rw [checkerboardEmb_def, DoubleRiordanArray.mk₂_f_zero]

/-- Second multiplier series of `checkerboardEmb R C`. -/
@[simp] theorem checkerboardEmb_f_one (R : Type*) [CommRing R]
    (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardEmb R C).f 1 = C.val.f := by
  rw [checkerboardEmb_def, DoubleRiordanArray.mk₂_f_one]

/-- The embedding `checkerboardEmb R` is injective. -/
theorem checkerboardEmb_injective (R : Type*) [CommRing R] :
    Function.Injective (checkerboardEmb R) := by
  intro C₁ C₂ h
  have hg := congrArg MultipleRiordanArray.g h
  have hf := congrArg (fun D : DoubleRiordanArray R ↦ D.f 0) h
  simp only [checkerboardEmb_g] at hg; simp only [checkerboardEmb_f_zero] at hf
  exact Subtype.ext (RiordanArray.ext hg hf)

end Homomorphisms

end MultipleRiordanArray

namespace DoubleRiordanArray

section Appell

variable (R : Type*) [CommRing R]

private lemma mem_appell_contractF_eq_one {D : DoubleRiordanArray R}
    (hD : D.f 0 = PowerSeries.X ∧ D.f 1 = PowerSeries.X) (i : Fin 2) : D.contractF i = 1 := by
  have hfi : D.f i = PowerSeries.X := by fin_cases i <;> [exact hD.1; exact hD.2]
  rw [MultipleRiordanArray.contractF_def, hfi, PowerSeries.shift_X,
    PowerSeries.contract_one (by decide)]

/-- The Appell subgroup of `Combinatorics.DoubleRiordanArray R`, consisting of all double
Riordan arrays `(g; X, X)`. -/
noncomputable def appellSubgroup : Subgroup (DoubleRiordanArray R) where
  carrier := {D | D.f 0 = PowerSeries.X ∧ D.f 1 = PowerSeries.X}
  one_mem' := ⟨MultipleRiordanArray.one_f 0, MultipleRiordanArray.one_f 1⟩
  mul_mem' {D₁ D₂} h₁ h₂ := ⟨by
      change (D₁ * D₂).f 0 = PowerSeries.X
      rw [MultipleRiordanArray.mul_f, mem_appell_contractF_eq_one R h₂ 0,
        PowerSeries.subst_one, mul_one, h₁.1], by
      change (D₁ * D₂).f 1 = PowerSeries.X
      rw [MultipleRiordanArray.mul_f, mem_appell_contractF_eq_one R h₂ 1,
        PowerSeries.subst_one, mul_one, h₁.2]⟩
  inv_mem' {D} h := by
    have hf : ∀ i : Fin 2, (D⁻¹).f i = PowerSeries.X := fun i ↦ by
      have hmul := congrArg (fun E : DoubleRiordanArray R ↦ E.f i) (inv_mul_cancel D)
      rw [MultipleRiordanArray.one_f, MultipleRiordanArray.mul_f,
        mem_appell_contractF_eq_one R h i, PowerSeries.subst_one, mul_one] at hmul
      exact hmul
    exact ⟨hf 0, hf 1⟩

/-- Definitional carrier formula for `Combinatorics.DoubleRiordanArray.appellSubgroup`. -/
theorem appellSubgroup_def :
    (appellSubgroup R : Set (DoubleRiordanArray R)) =
      {D | D.f 0 = PowerSeries.X ∧ D.f 1 = PowerSeries.X} := by rfl

variable {R} in
/-- Membership characterization for `Combinatorics.DoubleRiordanArray.appellSubgroup`. -/
@[simp, grind =] theorem mem_appellSubgroup {D : DoubleRiordanArray R} :
    D ∈ appellSubgroup R ↔ D.f 0 = PowerSeries.X ∧ D.f 1 = PowerSeries.X := Iff.rfl

/-- The Appell subgroup `Combinatorics.DoubleRiordanArray.appellSubgroup R` is normal in
`Combinatorics.DoubleRiordanArray R`. -/
@[instance] theorem appellSubgroup_normal : (appellSubgroup R).Normal where
  conj_mem D hD G := by
    rw [mem_appellSubgroup] at hD ⊢
    have hGD_f : ∀ i : Fin 2, (G * D).f i = G.f i := fun i ↦ by
      rw [MultipleRiordanArray.mul_f, mem_appell_contractF_eq_one R hD i,
        PowerSeries.subst_one, mul_one]
    have hGD_prod : (G * D).prodF = G.prodF := by
      rw [MultipleRiordanArray.prodF_def, MultipleRiordanArray.prodF_def]
      exact Finset.prod_congr rfl fun i _ ↦ hGD_f i
    have hf : ∀ i : Fin 2, (G * D * G⁻¹).f i = PowerSeries.X := fun i ↦ by
      have hGG := congrArg (fun E : DoubleRiordanArray R ↦ E.f i) (mul_inv_cancel G)
      rw [MultipleRiordanArray.one_f] at hGG
      rw [MultipleRiordanArray.mul_f, hGD_f i, hGD_prod, ← MultipleRiordanArray.mul_f, hGG]
    exact ⟨hf 0, hf 1⟩

variable {R} in
/-- The double Appell subgroup is commutative. -/
theorem appellSubgroup_mul_comm {D₁ D₂ : DoubleRiordanArray R}
    (h₁ : D₁ ∈ appellSubgroup R) (h₂ : D₂ ∈ appellSubgroup R) : D₁ * D₂ = D₂ * D₁ := by
  rw [mem_appellSubgroup] at h₁ h₂
  have hg12 : (D₁ * D₂).g = D₁.g * D₂.g := by
    rw [MultipleRiordanArray.mul_g_of_pow_eq D₁ D₂ constantCoeff_X
      (by rw [MultipleRiordanArray.prodF_double_eq, h₁.1, h₁.2, sq]), PowerSeries.X_subst]
  have hg21 : (D₂ * D₁).g = D₂.g * D₁.g := by
    rw [MultipleRiordanArray.mul_g_of_pow_eq D₂ D₁ constantCoeff_X
      (by rw [MultipleRiordanArray.prodF_double_eq, h₂.1, h₂.2, sq]), PowerSeries.X_subst]
  have h12 := (appellSubgroup R).mul_mem h₁ h₂; have h21 := (appellSubgroup R).mul_mem h₂ h₁
  rw [mem_appellSubgroup] at h12 h21
  exact ext₂ (by rw [hg12, hg21, mul_comm]) (h12.1.trans h21.1.symm) (h12.2.trans h21.2.symm)

end Appell

end DoubleRiordanArray

/-! ### 6. Non-Vacuity and Non-Abelian Witnesses over `ℤ` -/

section Witnesses

/-- Non-commutativity of `DoubleRiordanArray ℤ`: there exist `D₁, D₂` with `D₁ * D₂ ≠ D₂ * D₁`.
-/
theorem exists_doubleRiordan_mul_ne_mul_int :
    ∃ D₁ D₂ : DoubleRiordanArray ℤ, D₁ * D₂ ≠ D₂ * D₁ := by
  have hg₁_even : (1 + PowerSeries.X ^ 2 : ℤ⟦X⟧).IsEven :=
    PowerSeries.isEven_one.add (PowerSeries.isEven_X_pow 1)
  have hf₀_odd : (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧).IsOdd :=
    PowerSeries.isOdd_X.add (PowerSeries.IsOdd.X_pow_of_odd ⟨1, rfl⟩)
  let D₁ := DoubleRiordanArray.mk₂ (1 + PowerSeries.X ^ 2) PowerSeries.X PowerSeries.X
    (by simp) hg₁_even PowerSeries.isOdd_X (by simp) PowerSeries.isOdd_X (by simp)
  let D₂ := DoubleRiordanArray.mk₂ (1 : ℤ⟦X⟧) (PowerSeries.X + PowerSeries.X ^ 3) PowerSeries.X
    (by simp) PowerSeries.isEven_one hf₀_odd (by simp [coeff_X_pow]) PowerSeries.isOdd_X (by simp)
  have hD₁g : D₁.g = 1 + PowerSeries.X ^ 2 := DoubleRiordanArray.mk₂_g ..
  have hD₂g : D₂.g = 1 := DoubleRiordanArray.mk₂_g ..
  have hD₂f0 : D₂.f 0 = PowerSeries.X + PowerSeries.X ^ 3 := DoubleRiordanArray.mk₂_f_zero ..
  have hD₂f1 : D₂.f 1 = PowerSeries.X := DoubleRiordanArray.mk₂_f_one ..
  have hD₂c : D₂.contractG = 1 := by
    rw [MultipleRiordanArray.contractG_def, hD₂g, PowerSeries.contract_one (by decide)]
  have hD₁c : D₁.contractG = 1 + PowerSeries.X := by
    rw [MultipleRiordanArray.contractG_def, hD₁g, PowerSeries.contract_add,
      PowerSeries.contract_one (by decide)]
    ext n; simp only [map_add, coeff_contract, coeff_X_pow, PowerSeries.coeff_one, coeff_X]
    rcases n with _ | _ | n <;> simp
  have h4_left : coeff 4 ((D₁ * D₂).g) = 0 := by
    rw [MultipleRiordanArray.mul_g, hD₂c, PowerSeries.subst_one, mul_one, hD₁g]
    simp [coeff_X_pow]
  have h4_right : coeff 4 ((D₂ * D₁).g) = 1 := by
    rw [MultipleRiordanArray.mul_g, hD₂g, one_mul, hD₁c,
      PowerSeries.subst_add D₂.hasSubst_prodF, PowerSeries.subst_one,
      PowerSeries.subst_X D₂.hasSubst_prodF, MultipleRiordanArray.prodF_double_eq, hD₂f0, hD₂f1,
      show 1 + (PowerSeries.X + PowerSeries.X ^ 3) * PowerSeries.X =
        (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 : ℤ⟦X⟧) by ring]
    simp [coeff_X_pow]
  exact ⟨D₁, D₂, fun h ↦ zero_ne_one (by
    have hc := congrArg (fun D : DoubleRiordanArray ℤ ↦ coeff 4 D.g) h
    rwa [h4_left, h4_right] at hc)⟩

/-- Nontrivial inverse witness over `ℤ`: an explicit non-checkerboard double Riordan array
whose inverse components `(D⁻¹).g`, `(D⁻¹).f 0`, `(D⁻¹).f 1` have exact closed forms and satisfy
`D⁻¹ * D = 1` and `D * D⁻¹ = 1`. -/
theorem doubleRiordan_inv_witness_int :
    ∃ D : DoubleRiordanArray ℤ, D ≠ 1 ∧ D.f 0 ≠ D.f 1 ∧
      (D⁻¹).g = (invOneSubX ℤ).expand 2 (by decide) ∧
      (D⁻¹).f 0 = PowerSeries.X * (invOneSubX ℤ).expand 2 (by decide) ∧
      (D⁻¹).f 1 = PowerSeries.X * (1 - PowerSeries.X ^ 2) ∧
      D⁻¹ * D = 1 ∧ D * D⁻¹ = 1 := by
  let g : ℤ⟦X⟧ := 1 - PowerSeries.X ^ 2
  let f₀ : ℤ⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X ^ 2)
  let f₁ : ℤ⟦X⟧ := PowerSeries.X * (invOneSubX ℤ).expand 2 (by decide)
  have hg_even : g.IsEven := by
    rw [show g = 1 + (-PowerSeries.X ^ 2) by simp [g, sub_eq_add_neg]]
    exact PowerSeries.isEven_one.add (PowerSeries.isEven_X_pow 1).neg
  have hf₀_odd : f₀.IsOdd :=
    (PowerSeries.isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift f₀).mpr
      ⟨by simp [f₀], by
        rw [show f₀ = PowerSeries.X * (1 - (PowerSeries.X : ℤ⟦X⟧).expand 2 (by decide)) by
          simp [f₀, expand_X], shift_X_mul]
        exact (IsSupportedOnDvd.one 2).sub (isSupportedOnDvd_expand (by decide) _)⟩
  have hf₁_odd : f₁.IsOdd :=
    (PowerSeries.isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift f₁).mpr
      ⟨by simp [f₁], by
        rw [show shift f₁ = (invOneSubX ℤ).expand 2 (by decide) from shift_X_mul _]
        exact isSupportedOnDvd_expand (by decide) _⟩
  let D := DoubleRiordanArray.mk₂ g f₀ f₁ (by simp [g]) hg_even hf₀_odd
    (by simp [f₀, coeff_succ_X_mul 0]) hf₁_odd
    (by simp [f₁, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply])
  have hDg : D.g = g := DoubleRiordanArray.mk₂_g ..
  have hDf0 : D.f 0 = f₀ := DoubleRiordanArray.mk₂_f_zero ..
  have hDf1 : D.f 1 = f₁ := DoubleRiordanArray.mk₂_f_one ..
  have hcG : D.contractG = 1 - PowerSeries.X := by
    rw [MultipleRiordanArray.contractG_def, hDg,
      show g = (1 - PowerSeries.X : ℤ⟦X⟧).expand 2 (by decide) by
        simp [g, map_sub, map_one, expand_X], PowerSeries.contract_expand (by decide)]
  have hcF0 : D.contractF 0 = 1 - PowerSeries.X := by
    rw [MultipleRiordanArray.contractF_def, hDf0,
      show f₀ = PowerSeries.X * (1 - PowerSeries.X : ℤ⟦X⟧).expand 2 (by decide) by
        simp [f₀, map_sub, map_one, expand_X],
      shift_X_mul, PowerSeries.contract_expand (by decide)]
  have hcF1 : D.contractF 1 = invOneSubX ℤ := by
    rw [MultipleRiordanArray.contractF_def, hDf1,
      show shift f₁ = (invOneSubX ℤ).expand 2 (by decide) from shift_X_mul _,
      PowerSeries.contract_expand (by decide)]
  have hinv_cp : D.invContractProdF = PowerSeries.X := by
    have hcp : D.contractProdF = PowerSeries.X := by
      rw [MultipleRiordanArray.contractProdF_def, Fin.prod_univ_two, hcF0, hcF1,
        one_sub_X_mul_invOneSubX, mul_one]
    rw [MultipleRiordanArray.invContractProdF_def]
    refine (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X D.contractProdF
      D.constantCoeff_contractProdF D.isUnit_coeff_one_contractProdF
      (HasSubst.of_constantCoeff_zero' constantCoeff_X) ?_).symm
    rw [hcp, PowerSeries.X_subst]
  have hinv_lr : ∀ {a b : ℤ⟦X⟧} (u : ℤˣ), a * b = 1 → constantCoeff a = (u : ℤ) →
      PowerSeries.invOfUnit a u = b := fun {a b} u hab ha ↦ by
    calc PowerSeries.invOfUnit a u = PowerSeries.invOfUnit a u * (a * b) := by rw [hab, mul_one]
      _ = (PowerSeries.invOfUnit a u * a) * b := (mul_assoc _ _ _).symm
      _ = b := by rw [PowerSeries.invOfUnit_mul _ u ha, one_mul]
  have hg_inv : (D⁻¹).g = (invOneSubX ℤ).expand 2 (by decide) := by
    rw [MultipleRiordanArray.inv_g, MultipleRiordanArray.invG_def, hinv_cp, PowerSeries.X_subst,
      hcG, hinv_lr D.isUnit_constantCoeff_g.unit (one_sub_X_mul_invOneSubX ℤ) (by
        rw [IsUnit.unit_spec, hDg]; simp [g])]
  have hf0_inv : (D⁻¹).f 0 = PowerSeries.X * (invOneSubX ℤ).expand 2 (by decide) := by
    rw [MultipleRiordanArray.inv_f, MultipleRiordanArray.invF_def, hinv_cp, PowerSeries.X_subst,
      hcF0, hinv_lr (D.isUnit_coeff_one_f 0).unit (one_sub_X_mul_invOneSubX ℤ) (by
        rw [IsUnit.unit_spec, hDf0]; simp [f₀, coeff_succ_X_mul 0])]
  have hf1_inv : (D⁻¹).f 1 = PowerSeries.X * (1 - PowerSeries.X ^ 2) := by
    rw [MultipleRiordanArray.inv_f, MultipleRiordanArray.invF_def, hinv_cp, PowerSeries.X_subst,
      hcF1, hinv_lr (D.isUnit_coeff_one_f 1).unit (invOneSubX_mul_one_sub_X ℤ) (by
        rw [IsUnit.unit_spec, hDf1]
        simp [f₁, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply])]
    simp [map_sub, map_one, expand_X]
  refine ⟨D, fun h ↦ ?_, fun h ↦ ?_, hg_inv, hf0_inv, hf1_inv, inv_mul_cancel D, mul_inv_cancel D⟩
  · have h2 := congrArg (fun E : DoubleRiordanArray ℤ ↦ coeff 2 E.g) h
    rw [hDg, MultipleRiordanArray.one_g] at h2; simp [g, coeff_X_pow] at h2
  · have h3 := congrArg (coeff 3) h; rw [hDf0, hDf1] at h3
    have hf0_c3 : coeff 3 f₀ = -1 := by
      rw [show f₀ = PowerSeries.X - PowerSeries.X ^ 3 by simp [f₀, mul_sub]; ring]
      simp [coeff_X, coeff_X_pow]
    have hf1_c3 : coeff 3 f₁ = 1 := by
      rw [show coeff 3 f₁ = coeff (2 * 1) ((invOneSubX ℤ).expand 2 (by decide)) by
        simp [f₁, coeff_succ_X_mul 2], coeff_expand_mul, coeff_invOneSubX]
    rw [hf0_c3, hf1_c3] at h3; omega

/-- Separation witness over `ℤ`: the double Riordan array `(1; X, X + X ^ 3)` does not lie in
the image of `checkerboardEmb ℤ`. -/
theorem doubleRiordan_not_in_checkerboard_int :
    ∃ D : DoubleRiordanArray ℤ,
      D.g = 1 ∧ D.f 0 = PowerSeries.X ∧ D.f 1 = PowerSeries.X + PowerSeries.X ^ 3 ∧
        D ∉ Set.range (MultipleRiordanArray.checkerboardEmb ℤ) := by
  have hf₁_odd : (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧).IsOdd :=
    PowerSeries.isOdd_X.add (PowerSeries.IsOdd.X_pow_of_odd ⟨1, rfl⟩)
  let D := DoubleRiordanArray.mk₂ (1 : ℤ⟦X⟧) PowerSeries.X (PowerSeries.X + PowerSeries.X ^ 3)
    (by simp) PowerSeries.isEven_one PowerSeries.isOdd_X (by simp) hf₁_odd (by simp [coeff_X_pow])
  have hDf0 : D.f 0 = PowerSeries.X := DoubleRiordanArray.mk₂_f_zero ..
  have hDf1 : D.f 1 = PowerSeries.X + PowerSeries.X ^ 3 := DoubleRiordanArray.mk₂_f_one ..
  refine ⟨D, DoubleRiordanArray.mk₂_g .., hDf0, hDf1, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := congrArg (fun E : DoubleRiordanArray ℤ ↦ E.f 0) hC
  have h1 := congrArg (fun E : DoubleRiordanArray ℤ ↦ E.f 1) hC
  rw [MultipleRiordanArray.checkerboardEmb_f_zero, hDf0] at h0
  rw [MultipleRiordanArray.checkerboardEmb_f_one, hDf1] at h1
  have h3 := congrArg (coeff 3) (h0.symm.trans h1)
  simp [coeff_X, coeff_X_pow] at h3

end Witnesses

end Combinatorics
