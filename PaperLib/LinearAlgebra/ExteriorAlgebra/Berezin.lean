module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.RingTheory.Nilpotent.Exp

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Berezin Integration, Grassmann Cycle Identities, and Determinant Formulas

Given a commutative ring `R` and an `R`-module `V`, this module develops single-variable and paired
Berezin integration on `ExteriorAlgebra R V`, Grassmann permutation and alternating-cycle sign
identities, and the Berezin integral representation of matrix determinants:

1. **Single-variable Berezin integration**:
   - `ExteriorAlgebra.berezinVarInt`: left interior contraction against `b.coord i` for a basis
     `b : Module.Basis κ R V`, together with `@[simp]` evaluation, square-zero, anticommutation,
     and graded Leibniz lemmas (`berezinVarInt_one`, `berezinVarInt_ι_self`, `berezinVarInt_ι_ne`,
     `berezinVarInt_sq`, `berezinVarInt_anticomm`, `berezinVarInt_ι_ne_mul`,
     `berezinVarInt_ι_mul_of_berezinVarInt_eq_zero`).
2. **Paired Grassmann generators and Berezin integration**:
   - `ExteriorAlgebra.grassmannConjGen`, `ExteriorAlgebra.grassmannGen`,
     `ExteriorAlgebra.berezinPairStep`, `ExteriorAlgebra.commute_berezinPairStep`, and
     `ExteriorAlgebra.berezinPairInt`: paired Berezin integration over `κ ⊕ κ` via
     `Finset.univ.noncommProd (berezinPairStep b)` composed with the canonical augmentation
     `ExteriorAlgebra.algebraMapInv`, together with `@[simp]` evaluation lemmas on diagonal and
     off-diagonal Grassmann monomials.
3. **Grassmann permutation, chain, and alternating-cycle sign identities**:
   - `ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen`: centrality of degree-`2`
     Grassmann products in `ExteriorAlgebra R V`.
   - `ExteriorAlgebra.prod_grassmannGen_mul_grassmannConjGen_perm`: sign transformation under
     permutations on lists and on `Finset.univ`.
   - `ExteriorAlgebra.prod_blowupChain_grassmann`: Grassmann chain identity producing the sign
     factor `(-1) ^ (r - 1)` for `r ≥ 1`.
   - `ExteriorAlgebra.prod_alternatingCycle_grassmann`: alternating-cycle identity producing the
     sign factor `(-1) ^ (m + 1)` for `m ≥ 1`.
4. **Berezin determinant identities**:
   - `ExteriorAlgebra.berezinPairInt_prod_one_sub_eq_det`: evaluation of
     `berezinPairInt b (∏ i, ∏ j, (1 - A i j • (grassmannConjGen b i * grassmannGen b j)))`
     to `A.det` over any commutative ring `R`.
   - `ExteriorAlgebra.nilpotentExp`, `ExteriorAlgebra.berezinPairInt_nilpotentExp_neg_sum_eq_det`,
     and `ExteriorAlgebra.berezinPairInt_exp_neg_sum_eq_det`: exponential Berezin determinant
     identities via truncated nilpotent exponentials over any `ℚ`-algebra `R` and via
     `NormedSpace.exp` over `ℂ`.

## Main declarations

- `ExteriorAlgebra.berezinVarInt`
- `ExteriorAlgebra.grassmannConjGen`, `ExteriorAlgebra.grassmannGen`,
  `ExteriorAlgebra.berezinPairStep`, `ExteriorAlgebra.commute_berezinPairStep`,
  `ExteriorAlgebra.berezinPairInt`
- `ExteriorAlgebra.commute_grassmannGen_mul_grassmannConjGen`,
  `ExteriorAlgebra.prod_grassmannGen_mul_grassmannConjGen_perm`,
  `ExteriorAlgebra.prod_blowupChain_grassmann`, `ExteriorAlgebra.prod_alternatingCycle_grassmann`
- `ExteriorAlgebra.berezinPairInt_prod_one_sub_eq_det`, `ExteriorAlgebra.nilpotentExp`,
  `ExteriorAlgebra.berezinPairInt_nilpotentExp_neg_sum_eq_det`,
  `ExteriorAlgebra.berezinPairInt_exp_neg_sum_eq_det`

## References

* Sri Tata, *Rank-$N$ Dimer Models on Surfaces*, arXiv:2408.12066 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace ExteriorAlgebra

open CliffordAlgebra
open scoped Nat

/-! ### 1. Single-Variable Berezin Integration -/

section SingleVariable

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma basis_coord_self (b : Module.Basis κ R V) (i : κ) : b.coord i (b i) = 1 := by
  rw [b.coord_apply, b.repr_self, Finsupp.single_eq_same]

private lemma basis_coord_ne (b : Module.Basis κ R V) {i j : κ} (hij : i ≠ j) :
    b.coord i (b j) = 0 := by
  simp [b.coord_apply, hij.symm]

/-- Single-variable **Berezin integration** along the `i`-th coordinate of a basis
`b : Module.Basis κ R V`, defined as left interior contraction against `b.coord i`. -/
@[expose] noncomputable def berezinVarInt (b : Module.Basis κ R V) (i : κ) :
    ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) (b.coord i)

/-- Definitional unfolding of `ExteriorAlgebra.berezinVarInt`. -/
theorem berezinVarInt_def (b : Module.Basis κ R V) (i : κ) :
    berezinVarInt b i = CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) (b.coord i) :=
  rfl

/-- Berezin integration annihilates scalars. -/
@[simp, grind =]
theorem berezinVarInt_algebraMap (b : Module.Basis κ R V) (i : κ) (r : R) :
    berezinVarInt b i (algebraMap R (ExteriorAlgebra R V) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R V) (b.coord i) r

/-- Berezin integration annihilates `1`. -/
@[simp, grind =]
theorem berezinVarInt_one (b : Module.Basis κ R V) (i : κ) :
    berezinVarInt b i 1 = 0 :=
  CliffordAlgebra.contractLeft_one (0 : QuadraticForm R V) (b.coord i)

/-- Berezin integration of the `i`-th basis generator `ι R (b i)` equals `1`. -/
@[simp, grind =]
theorem berezinVarInt_ι_self (b : Module.Basis κ R V) (i : κ) :
    berezinVarInt b i (ι R (b i)) = 1 := by
  rw [berezinVarInt, CliffordAlgebra.contractLeft_ι, basis_coord_self, map_one]

/-- Berezin integration of a distinct basis generator `ι R (b j)` (`i ≠ j`) vanishes. -/
@[simp, grind =]
theorem berezinVarInt_ι_ne (b : Module.Basis κ R V) {i j : κ} (hij : i ≠ j) :
    berezinVarInt b i (ι R (b j)) = 0 := by
  rw [berezinVarInt, CliffordAlgebra.contractLeft_ι, basis_coord_ne b hij, map_zero]

/-- Repeated single-variable Berezin integration vanishes (`∂ᵢ² = 0`). -/
@[simp, grind =]
theorem berezinVarInt_sq (b : Module.Basis κ R V) (i : κ) (x : ExteriorAlgebra R V) :
    berezinVarInt b i (berezinVarInt b i x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (b.coord i) x

/-- Single-variable Berezin integrals anticommute: `∂ᵢ (∂ⱼ x) = - ∂ⱼ (∂ᵢ x)`. -/
theorem berezinVarInt_anticomm (b : Module.Basis κ R V) (i j : κ) (x : ExteriorAlgebra R V) :
    berezinVarInt b i (berezinVarInt b j x) = -berezinVarInt b j (berezinVarInt b i x) :=
  CliffordAlgebra.contractLeft_comm (b.coord i) (b.coord j) x

/-- Additive swap identity for single-variable Berezin integration: `∂ᵢ (∂ⱼ x) + ∂ⱼ (∂ᵢ x) = 0`. -/
@[simp]
theorem berezinVarInt_add_swap (b : Module.Basis κ R V) (i j : κ) (x : ExteriorAlgebra R V) :
    berezinVarInt b i (berezinVarInt b j x) + berezinVarInt b j (berezinVarInt b i x) = 0 := by
  rw [berezinVarInt_anticomm, neg_add_cancel]

/-- Graded Leibniz rule for single-variable Berezin integration against any generator `ι R v`. -/
theorem berezinVarInt_ι_mul (b : Module.Basis κ R V) (i : κ) (v : V) (x : ExteriorAlgebra R V) :
    berezinVarInt b i (ι R v * x) = b.coord i v • x - ι R v * berezinVarInt b i x :=
  CliffordAlgebra.contractLeft_ι_mul (b.coord i) v x

@[simp] theorem berezinVarInt_ι_ne_mul (b : Module.Basis κ R V) {i j : κ} (hij : i ≠ j)
    (x : ExteriorAlgebra R V) :
    berezinVarInt b i (ι R (b j) * x) = -(ι R (b j) * berezinVarInt b i x) := by
  rw [berezinVarInt_ι_mul, basis_coord_ne b hij, zero_smul, zero_sub]

/-- Single-variable Berezin integration of `ι R (b i) * x` equals `x` whenever `x` is annihilated
by `berezinVarInt b i`. -/
@[simp] theorem berezinVarInt_ι_mul_of_berezinVarInt_eq_zero (b : Module.Basis κ R V) (i : κ)
    {x : ExteriorAlgebra R V} (hx : berezinVarInt b i x = 0) :
    berezinVarInt b i (ι R (b i) * x) = x := by
  rw [berezinVarInt_ι_mul, basis_coord_self, one_smul, hx, mul_zero, sub_zero]

/-- Product rule for single-variable Berezin integration: if `berezinVarInt b k` annihilates both
`x` and `y`, then it annihilates `x * y`. -/
theorem berezinVarInt_mul_eq_zero (b : Module.Basis κ R V) (k : κ) {x y : ExteriorAlgebra R V}
    (hx : berezinVarInt b k x = 0) (hy : berezinVarInt b k y = 0) :
    berezinVarInt b k (x * y) = 0 := by
  rw [berezinVarInt_def, CliffordAlgebra.contractLeft_mul]
  change berezinVarInt b k x * y + involute x * berezinVarInt b k y = 0
  rw [hx, hy, zero_mul, mul_zero, add_zero]

end SingleVariable

/-! ### 2. Paired Grassmann Generators and Berezin Integration -/

section PairedBerezin

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Conjugate Grassmann generator `θ̄ᵢ = ι R (b (Sum.inl i))` associated with a paired basis
`b : Module.Basis (κ ⊕ κ) R V`. -/
@[expose] noncomputable def grassmannConjGen (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    ExteriorAlgebra R V :=
  ExteriorAlgebra.ι R (b (Sum.inl i))

theorem grassmannConjGen_def (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    grassmannConjGen b i = ExteriorAlgebra.ι R (b (Sum.inl i)) := rfl

/-- Grassmann generator `θᵢ = ι R (b (Sum.inr i))` associated with a paired basis
`b : Module.Basis (κ ⊕ κ) R V`. -/
@[expose] noncomputable def grassmannGen (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    ExteriorAlgebra R V :=
  ExteriorAlgebra.ι R (b (Sum.inr i))

theorem grassmannGen_def (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    grassmannGen b i = ExteriorAlgebra.ι R (b (Sum.inr i)) := rfl

@[simp] theorem grassmannConjGen_sq (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    grassmannConjGen b i * grassmannConjGen b i = 0 := ExteriorAlgebra.ι_sq_zero _

@[simp] theorem grassmannGen_sq (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    grassmannGen b i * grassmannGen b i = 0 := ExteriorAlgebra.ι_sq_zero _

@[simp] theorem berezinVarInt_inl_grassmannConjGen_self (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinVarInt b (Sum.inl i) (grassmannConjGen b i) = 1 := berezinVarInt_ι_self b (Sum.inl i)

@[simp] theorem berezinVarInt_inl_grassmannConjGen_ne (b : Module.Basis (κ ⊕ κ) R V) {i j : κ}
    (hij : i ≠ j) : berezinVarInt b (Sum.inl i) (grassmannConjGen b j) = 0 :=
  berezinVarInt_ι_ne b (Sum.inl_injective.ne hij)

@[simp] theorem berezinVarInt_inl_grassmannGen (b : Module.Basis (κ ⊕ κ) R V) (i j : κ) :
    berezinVarInt b (Sum.inl i) (grassmannGen b j) = 0 := berezinVarInt_ι_ne b Sum.inl_ne_inr

@[simp] theorem berezinVarInt_inr_grassmannGen_self (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinVarInt b (Sum.inr i) (grassmannGen b i) = 1 := berezinVarInt_ι_self b (Sum.inr i)

@[simp] theorem berezinVarInt_inr_grassmannGen_ne (b : Module.Basis (κ ⊕ κ) R V) {i j : κ}
    (hij : i ≠ j) : berezinVarInt b (Sum.inr i) (grassmannGen b j) = 0 :=
  berezinVarInt_ι_ne b (Sum.inr_injective.ne hij)

@[simp] theorem berezinVarInt_inr_grassmannConjGen (b : Module.Basis (κ ⊕ κ) R V) (i j : κ) :
    berezinVarInt b (Sum.inr i) (grassmannConjGen b j) = 0 := berezinVarInt_ι_ne b Sum.inr_ne_inl

@[simp] theorem berezinVarInt_inl_grassmannConjGen_mul_of_eq_zero (b : Module.Basis (κ ⊕ κ) R V)
    (i : κ) {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inl i) x = 0) :
    berezinVarInt b (Sum.inl i) (grassmannConjGen b i * x) = x :=
  berezinVarInt_ι_mul_of_berezinVarInt_eq_zero b (Sum.inl i) hx

@[simp] theorem berezinVarInt_inr_grassmannGen_mul_of_eq_zero (b : Module.Basis (κ ⊕ κ) R V)
    (i : κ) {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inr i) x = 0) :
    berezinVarInt b (Sum.inr i) (grassmannGen b i * x) = x :=
  berezinVarInt_ι_mul_of_berezinVarInt_eq_zero b (Sum.inr i) hx

@[simp] theorem berezinVarInt_inl_grassmannConjGen_ne_mul (b : Module.Basis (κ ⊕ κ) R V)
    {i j : κ} (hij : i ≠ j) (x : ExteriorAlgebra R V) :
    berezinVarInt b (Sum.inl i) (grassmannConjGen b j * x) =
      -(grassmannConjGen b j * berezinVarInt b (Sum.inl i) x) :=
  berezinVarInt_ι_ne_mul b (Sum.inl_injective.ne hij) x

@[simp] theorem berezinVarInt_inl_grassmannGen_mul (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) (x : ExteriorAlgebra R V) :
    berezinVarInt b (Sum.inl i) (grassmannGen b j * x) =
      -(grassmannGen b j * berezinVarInt b (Sum.inl i) x) :=
  berezinVarInt_ι_ne_mul b Sum.inl_ne_inr x

@[simp] theorem berezinVarInt_inr_grassmannGen_ne_mul (b : Module.Basis (κ ⊕ κ) R V)
    {i j : κ} (hij : i ≠ j) (x : ExteriorAlgebra R V) :
    berezinVarInt b (Sum.inr i) (grassmannGen b j * x) =
      -(grassmannGen b j * berezinVarInt b (Sum.inr i) x) :=
  berezinVarInt_ι_ne_mul b (Sum.inr_injective.ne hij) x

@[simp] theorem berezinVarInt_inr_grassmannConjGen_mul (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) (x : ExteriorAlgebra R V) :
    berezinVarInt b (Sum.inr i) (grassmannConjGen b j * x) =
      -(grassmannConjGen b j * berezinVarInt b (Sum.inr i) x) :=
  berezinVarInt_ι_ne_mul b Sum.inr_ne_inl x

/-- Paired Berezin integration step `(berezinVarInt b (Sum.inl i)) ∘ₗ (berezinVarInt b (Sum.inr i))`
integrating first with respect to `θᵢ` and then with respect to `θ̄ᵢ`. -/
@[expose] noncomputable def berezinPairStep (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V :=
  (berezinVarInt b (Sum.inl i)).comp (berezinVarInt b (Sum.inr i))

theorem berezinPairStep_def (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinPairStep b i = (berezinVarInt b (Sum.inl i)).comp (berezinVarInt b (Sum.inr i)) := rfl

theorem berezinPairStep_apply (b : Module.Basis (κ ⊕ κ) R V) (i : κ) (x : ExteriorAlgebra R V) :
    berezinPairStep b i x = berezinVarInt b (Sum.inl i) (berezinVarInt b (Sum.inr i) x) := rfl

/-- Paired Berezin integration steps commute for all indices `i, j : κ`. -/
theorem commute_berezinPairStep (b : Module.Basis (κ ⊕ κ) R V) (i j : κ) :
    Commute (berezinPairStep b i) (berezinPairStep b j) := by
  refine LinearMap.ext fun x ↦ ?_
  simp_rw [mul_apply_eq_comp, berezinPairStep_apply]
  rw [berezinVarInt_anticomm b (Sum.inr i) (Sum.inl j), map_neg,
    berezinVarInt_anticomm b (Sum.inl i) (Sum.inl j), neg_neg,
    berezinVarInt_anticomm b (Sum.inr i) (Sum.inr j), map_neg,
    berezinVarInt_anticomm b (Sum.inl i) (Sum.inr j), neg_neg]

@[simp] theorem berezinPairStep_one (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinPairStep b i 1 = 0 := by simp [berezinPairStep_apply]

@[simp] theorem berezinPairStep_self (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinPairStep b i (grassmannGen b i * grassmannConjGen b i) = 1 := by
  simp [berezinPairStep_apply]

@[simp] theorem berezinPairStep_conj_self (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinPairStep b i (grassmannConjGen b i * grassmannGen b i) = -1 := by
  simp [berezinPairStep_apply]

theorem berezinPairStep_self_mul_of_eq_zero (b : Module.Basis (κ ⊕ κ) R V) (i : κ)
    {x : ExteriorAlgebra R V} (hInl : berezinVarInt b (Sum.inl i) x = 0)
    (hInr : berezinVarInt b (Sum.inr i) x = 0) :
    berezinPairStep b i ((grassmannGen b i * grassmannConjGen b i) * x) = x := by
  rw [berezinPairStep_apply, mul_assoc, berezinVarInt_inr_grassmannGen_mul_of_eq_zero,
    berezinVarInt_inl_grassmannConjGen_mul_of_eq_zero b i hInl]
  rw [berezinVarInt_inr_grassmannConjGen_mul, hInr, mul_zero, neg_zero]

theorem berezinPairStep_ne_mul (b : Module.Basis (κ ⊕ κ) R V) {i j k : κ}
    (hij : i ≠ j) (hik : i ≠ k) (x : ExteriorAlgebra R V) :
    berezinPairStep b i ((grassmannGen b j * grassmannConjGen b k) * x) =
      (grassmannGen b j * grassmannConjGen b k) * berezinPairStep b i x := by
  simp only [berezinPairStep_apply, mul_assoc, berezinVarInt_inr_grassmannGen_ne_mul b hij,
    berezinVarInt_inr_grassmannConjGen_mul, map_neg, neg_neg,
    berezinVarInt_inl_grassmannGen_mul, berezinVarInt_inl_grassmannConjGen_ne_mul b hik]

/-- Total **paired Berezin integral** over `[Fintype κ]`, obtained by composing the commuting
product of `berezinPairStep b i` over `Finset.univ` with the canonical augmentation
`ExteriorAlgebra.algebraMapInv`. -/
@[expose] noncomputable def berezinPairInt [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) :
    ExteriorAlgebra R V →ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R V →ₐ[R] R).toLinearMap.comp
    (Finset.univ.noncommProd (berezinPairStep b) fun i _ j _ _ ↦ commute_berezinPairStep b i j)

/-- Definitional unfolding of `ExteriorAlgebra.berezinPairInt`. -/
theorem berezinPairInt_def [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) :
    berezinPairInt b =
      (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R V →ₐ[R] R).toLinearMap.comp
        (Finset.univ.noncommProd (berezinPairStep b)
          fun i _ j _ _ ↦ commute_berezinPairStep b i j) :=
  rfl

theorem berezinPairStep_eq_zero_of_inl (b : Module.Basis (κ ⊕ κ) R V) (k : κ)
    {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inl k) x = 0) :
    berezinPairStep b k x = 0 := by
  rw [berezinPairStep_apply, berezinVarInt_anticomm, hx, map_zero, neg_zero]

theorem berezinPairStep_eq_zero_of_inr (b : Module.Basis (κ ⊕ κ) R V) (k : κ)
    {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inr k) x = 0) :
    berezinPairStep b k x = 0 := by
  rw [berezinPairStep_apply, hx, map_zero]

theorem berezinPairInt_eq_zero_of_step [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) (k : κ)
    {x : ExteriorAlgebra R V} (hx : berezinPairStep b k x = 0) :
    berezinPairInt b x = 0 := by
  classical
  have hcomm : (↑(Finset.univ : Finset κ) : Set κ).Pairwise
      (Function.onFun Commute (berezinPairStep b)) :=
    fun i _ j _ _ ↦ commute_berezinPairStep b i j
  have hcomm_erase : (↑(Finset.univ.erase k) : Set κ).Pairwise
      (Function.onFun Commute (berezinPairStep b)) :=
    hcomm.mono (Finset.erase_subset k Finset.univ)
  have hcomm_ins : (↑(insert k (Finset.univ.erase k)) : Set κ).Pairwise
      (Function.onFun Commute (berezinPairStep b)) := by
    rw [Finset.insert_erase (Finset.mem_univ k)]; exact hcomm
  have hprod : Finset.univ.noncommProd (berezinPairStep b) hcomm =
      (Finset.univ.erase k).noncommProd (berezinPairStep b) hcomm_erase * berezinPairStep b k := by
    have h1 : Finset.univ.noncommProd (berezinPairStep b) hcomm =
        (insert k (Finset.univ.erase k)).noncommProd (berezinPairStep b) hcomm_ins :=
      Finset.noncommProd_congr (Finset.insert_erase (Finset.mem_univ k)).symm
        (fun _ _ ↦ rfl) hcomm
    rw [h1, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase k _)]
    exact (Finset.noncommProd_commute _ _ _ _ fun j hj ↦
      hcomm (Finset.mem_univ k) (Finset.mem_univ j) (Finset.ne_of_mem_erase hj).symm).eq
  rw [berezinPairInt, LinearMap.comp_apply, hprod, mul_apply_eq_comp, hx, map_zero, map_zero]

theorem berezinPairInt_eq_zero_of_inl [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) (k : κ)
    {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inl k) x = 0) :
    berezinPairInt b x = 0 :=
  berezinPairInt_eq_zero_of_step b k (berezinPairStep_eq_zero_of_inl b k hx)

theorem berezinPairInt_eq_zero_of_inr [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) (k : κ)
    {x : ExteriorAlgebra R V} (hx : berezinVarInt b (Sum.inr k) x = 0) :
    berezinPairInt b x = 0 :=
  berezinPairInt_eq_zero_of_step b k (berezinPairStep_eq_zero_of_inr b k hx)

@[simp] theorem berezinPairInt_one [Fintype κ] [Nonempty κ] (b : Module.Basis (κ ⊕ κ) R V) :
    berezinPairInt b 1 = 0 := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact berezinPairInt_eq_zero_of_inr b k (berezinVarInt_one b (Sum.inr k))

@[simp] theorem berezinPairInt_algebraMap [Fintype κ] [Nonempty κ] (b : Module.Basis (κ ⊕ κ) R V)
    (r : R) : berezinPairInt b (algebraMap R (ExteriorAlgebra R V) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, berezinPairInt_one, smul_zero]

@[simp] theorem berezinPairInt_grassmannGen [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V) (i : κ) :
    berezinPairInt b (grassmannGen b i) = 0 :=
  berezinPairInt_eq_zero_of_inl b i (berezinVarInt_inl_grassmannGen b i i)

@[simp] theorem berezinPairInt_grassmannConjGen [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    (i : κ) : berezinPairInt b (grassmannConjGen b i) = 0 :=
  berezinPairInt_eq_zero_of_inr b i (berezinVarInt_inr_grassmannConjGen b i i)

@[simp] theorem berezinPairInt_single_pair_of_ne [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    {i j : κ} (hij : i ≠ j) :
    berezinPairInt b (grassmannGen b i * grassmannConjGen b j) = 0 := by
  refine berezinPairInt_eq_zero_of_inl b i ?_; simp [hij]

@[simp] theorem berezinPairInt_conj_single_pair_of_ne [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    {i j : κ} (hij : i ≠ j) :
    berezinPairInt b (grassmannConjGen b i * grassmannGen b j) = 0 := by
  refine berezinPairInt_eq_zero_of_inr b i ?_; simp [hij]

end PairedBerezin

/-! ### 3. Grassmann Permutation, Chain, and Alternating-Cycle Sign Identities -/

section CycleAndPerm

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every degree-`2` product `ι R u * ι R v` is central in `ExteriorAlgebra R V`. -/
theorem commute_ι_mul_ι (u v : V) (x : ExteriorAlgebra R V) :
    Commute (ι R u * ι R v) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact (Algebra.commutes r (ι R u * ι R v)).symm
  | add x y hx hy => exact hx.add_right hy
  | ι_mul x w hx =>
    have hw : Commute (ι R u * ι R v) (ι R w) := by
      have hvw : ι R v * ι R w = -(ι R w * ι R v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
      have huw : ι R u * ι R w = -(ι R w * ι R u) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u w)
      change (ι R u * ι R v) * ι R w = ι R w * (ι R u * ι R v)
      rw [mul_assoc, hvw, mul_neg, ← mul_assoc, huw, neg_mul, neg_neg, mul_assoc]
    exact hw.mul_right hx

/-- Degree-`2` Grassmann products `grassmannGen b i * grassmannConjGen b j` are central in
`ExteriorAlgebra R V`. -/
theorem commute_grassmannGen_mul_grassmannConjGen (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) (x : ExteriorAlgebra R V) :
    Commute (grassmannGen b i * grassmannConjGen b j) x :=
  commute_ι_mul_ι _ _ x

/-- Degree-`2` Grassmann products `grassmannConjGen b i * grassmannGen b j` are central in
`ExteriorAlgebra R V`. -/
theorem commute_grassmannConjGen_mul_grassmannGen (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) (x : ExteriorAlgebra R V) :
    Commute (grassmannConjGen b i * grassmannGen b j) x :=
  commute_ι_mul_ι _ _ x

private lemma grassmannGen_mul_grassmannConjGen_mem_center (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) :
    grassmannGen b i * grassmannConjGen b j ∈ Subalgebra.center R (ExteriorAlgebra R V) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ (commute_grassmannGen_mul_grassmannConjGen b i j x).symm

private lemma grassmannConjGen_mul_grassmannGen_mem_center (b : Module.Basis (κ ⊕ κ) R V)
    (i j : κ) :
    grassmannConjGen b i * grassmannGen b j ∈ Subalgebra.center R (ExteriorAlgebra R V) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ (commute_grassmannConjGen_mul_grassmannGen b i j x).symm

private lemma commute_of_mem_center {a : ExteriorAlgebra R V}
    (ha : a ∈ Subalgebra.center R (ExteriorAlgebra R V)) (y : ExteriorAlgebra R V) :
    Commute a y :=
  (Subalgebra.mem_center_iff.mp ha y).symm

private lemma noncommProd_mem_center {α : Type*} (s : Finset α) (f : α → ExteriorAlgebra R V)
    (hf : ∀ i ∈ s, f i ∈ Subalgebra.center R (ExteriorAlgebra R V))
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i) (f j)) :
    s.noncommProd f hcomm ∈ Subalgebra.center R (ExteriorAlgebra R V) := by
  classical
  induction s using Finset.induction with
  | empty => exact Subalgebra.one_mem _
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    exact Subalgebra.mul_mem _ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma grassmannGen_mul_grassmannConjGen_swap (b : Module.Basis (κ ⊕ κ) R V)
    (u v x y : κ) :
    (grassmannGen b v * grassmannConjGen b x) * (grassmannGen b u * grassmannConjGen b y) =
      -((grassmannGen b u * grassmannConjGen b x) * (grassmannGen b v * grassmannConjGen b y)) := by
  have hswap : grassmannConjGen b x * grassmannGen b u =
      -(grassmannGen b u * grassmannConjGen b x) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hcomm := (commute_grassmannGen_mul_grassmannConjGen b u x (grassmannGen b v)).eq
  calc
    (grassmannGen b v * grassmannConjGen b x) * (grassmannGen b u * grassmannConjGen b y)
      = grassmannGen b v * (grassmannConjGen b x * grassmannGen b u) * grassmannConjGen b y := by
          simp only [mul_assoc]
    _ = -((grassmannGen b v * (grassmannGen b u * grassmannConjGen b x)) *
          grassmannConjGen b y) := by rw [hswap, mul_neg, neg_mul]
    _ = -((grassmannGen b u * grassmannConjGen b x) *
          (grassmannGen b v * grassmannConjGen b y)) := by rw [← hcomm, mul_assoc]

private lemma list_prod_perm_of_comm {α M : Type*} [Monoid M] {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂) (f : α → M) (hcomm : ∀ a b, Commute (f a) (f b)) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction hperm with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap x y _ => simp only [List.map_cons, List.prod_cons, ← mul_assoc, (hcomm y x).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma list_prod_grassmannGen_mul_grassmannConjGen_perm_swap [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) {l : List κ} (hl : l.Nodup) {x y : κ}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (σ : Equiv.Perm κ) :
    (l.map fun i ↦ grassmannGen b ((σ * Equiv.swap x y) i) * grassmannConjGen b i).prod =
      -((l.map fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i).prod) := by
  have hperm : l.Perm (x :: y :: (l.erase x).erase y) :=
    (List.perm_cons_erase hx).trans
      (List.Perm.cons x (List.perm_cons_erase ((List.mem_erase_of_ne hxy.symm).mpr hy)))
  have hcomm : ∀ (τ : Equiv.Perm κ) (i j : κ),
      Commute (grassmannGen b (τ i) * grassmannConjGen b i)
        (grassmannGen b (τ j) * grassmannConjGen b j) :=
    fun τ i j ↦ commute_grassmannGen_mul_grassmannConjGen b (τ i) i _
  rw [list_prod_perm_of_comm hperm _ (hcomm (σ * Equiv.swap x y)),
    list_prod_perm_of_comm hperm _ (hcomm σ)]
  simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_assoc]
  have hrest : (((l.erase x).erase y).map fun i ↦
      grassmannGen b (σ (Equiv.swap x y i)) * grassmannConjGen b i).prod =
      (((l.erase x).erase y).map fun i ↦
        grassmannGen b (σ i) * grassmannConjGen b i).prod := by
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    have hnodup' : (x :: y :: (l.erase x).erase y).Nodup := hperm.nodup_iff.mp hl
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup'
    have hix : i ≠ x := fun h ↦ hnodup'.1.2 (h ▸ hi)
    have hiy : i ≠ y := fun h ↦ hnodup'.2.1 (h ▸ hi)
    rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
  rw [hrest, mul_assoc (grassmannGen b (σ y) * grassmannConjGen b x) (grassmannGen b (σ x)),
    mul_assoc (grassmannGen b (σ x) * grassmannConjGen b x) (grassmannGen b (σ y)),
    grassmannGen_mul_grassmannConjGen_swap, neg_mul]

/-- List-product permutation identity for paired Grassmann generators: if `l : List κ` has no
duplicates and `σ : Equiv.Perm κ` fixes elements outside `l`, then permuting `grassmannGen` by `σ`
multiplies the product along `l` by `(σ.sign : R)`. -/
theorem list_prod_grassmannGen_mul_grassmannConjGen_perm [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) {l : List κ} (hl : l.Nodup) (σ : Equiv.Perm κ)
    (hσ : ∀ i, i ∉ l → σ i = i) :
    (l.map fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i).prod =
      (σ.sign : R) • (l.map fun i ↦ grassmannGen b i * grassmannConjGen b i).prod := by
  induction hn : (Finset.univ.filter fun i ↦ σ i ≠ i).card using Nat.strong_induction_on
      generalizing σ with
  | ind n ih =>
    by_cases h1 : σ = 1
    · subst h1; simp
    · obtain ⟨x, hxne⟩ : ∃ x, σ x ≠ x := by
        by_contra h; push Not at h; exact h1 (Equiv.ext h)
      have hxl : x ∈ l := by_contra fun hnx ↦ hxne (hσ x hnx)
      let y := σ⁻¹ x
      have hσy : σ y = x := σ.apply_symm_apply x
      have hxy : x ≠ y := by intro heq; exact hxne (heq ▸ hσy)
      have hyne : σ y ≠ y := by rw [hσy]; exact hxy
      have hyl : y ∈ l := by_contra fun hny ↦ hyne (hσ y hny)
      let τ : Equiv.Perm κ := σ * Equiv.swap x y
      have hτ_fix : ∀ i, i ∉ l → τ i = i := fun i hi ↦ by
        have hix : i ≠ x := fun h ↦ hi (h ▸ hxl)
        have hiy : i ≠ y := fun h ↦ hi (h ▸ hyl)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hix hiy, hσ i hi]
      have hτ_sub : (Finset.univ.filter fun i ↦ τ i ≠ i) ⊂
          (Finset.univ.filter fun i ↦ σ i ≠ i) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne⟩, ?_⟩
          rw [Finset.mem_filter, not_and, not_not]
          intro _
          dsimp [τ]
          rw [Equiv.swap_apply_left, hσy]
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, fun hσi ↦ hi.2 ?_⟩
          by_cases hix : i = x
          · subst hix; dsimp [τ]; rw [Equiv.swap_apply_left, hσy]
          · by_cases hiy : i = y
            · subst hiy; rw [hσy] at hσi; exact False.elim (hxy hσi)
            · simp [τ, Equiv.swap_apply_of_ne_of_ne hix hiy, hσi]
      have hlt : (Finset.univ.filter fun i ↦ τ i ≠ i).card < n :=
        hn ▸ Finset.card_lt_card hτ_sub
      have hσ_eq : σ = τ * Equiv.swap x y := by simp [τ, mul_assoc]
      have hsign : (Equiv.swap x y).sign = -1 := by
        rw [Equiv.Perm.sign_swap]
        simp [hxy]
      rw [hσ_eq, list_prod_grassmannGen_mul_grassmannConjGen_perm_swap b hl hxl hyl hxy τ,
        ih _ hlt τ hτ_fix rfl]
      simp_rw [Equiv.Perm.sign_mul, hsign]
      simp

/-- Permutation sign identity for paired Grassmann generators over `Finset.univ`. -/
theorem prod_grassmannGen_mul_grassmannConjGen_perm [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) (σ : Equiv.Perm κ)
    {hcomm₁ : (↑(Finset.univ : Finset κ) : Set κ).Pairwise
      (Function.onFun Commute fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i)}
    {hcomm₂ : (↑(Finset.univ : Finset κ) : Set κ).Pairwise
      (Function.onFun Commute fun i ↦ grassmannGen b i * grassmannConjGen b i)} :
    Finset.univ.noncommProd (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i) hcomm₁ =
      (σ.sign : R) •
        Finset.univ.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm₂ := by
  let l := (Finset.univ : Finset κ).toList
  have hl : l.Nodup := Finset.nodup_toList Finset.univ
  have hto : l.toFinset = Finset.univ := Finset.toList_toFinset Finset.univ
  have hcomm₁' : (↑l.toFinset : Set κ).Pairwise
      (Function.onFun Commute fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i) := by
    rw [hto]; exact hcomm₁
  have hcomm₂' : (↑l.toFinset : Set κ).Pairwise
      (Function.onFun Commute fun i ↦ grassmannGen b i * grassmannConjGen b i) := by
    rw [hto]; exact hcomm₂
  have hc₁ : Finset.univ.noncommProd (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i) hcomm₁ =
      l.toFinset.noncommProd (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i) hcomm₁' :=
    Finset.noncommProd_congr hto.symm (fun _ _ ↦ rfl) hcomm₁
  have hc₂ : Finset.univ.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm₂ =
      l.toFinset.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm₂' :=
    Finset.noncommProd_congr hto.symm (fun _ _ ↦ rfl) hcomm₂
  rw [hc₁, hc₂,
    Finset.noncommProd_toFinset l (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i) hcomm₁' hl,
    Finset.noncommProd_toFinset l (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm₂' hl]
  exact list_prod_grassmannGen_mul_grassmannConjGen_perm b hl σ fun i hi ↦
    False.elim (hi (Finset.mem_toList.mpr (Finset.mem_univ i)))

private lemma list_ofFn_split_last {M : Type*} [Monoid M] (n : ℕ) (f : Fin (n + 1) → M) :
    (List.ofFn f).prod = (List.ofFn fun i : Fin n ↦ f i.castSucc).prod * f (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one]

private lemma blowupChain_grassmann_aux (b : Module.Basis (κ ⊕ κ) R V) :
    ∀ (n : ℕ) (wb ww : Fin (n + 1) → κ) (εEven : Fin n → R) (εOdd : Fin (n + 1) → R),
      (List.ofFn fun k : Fin n ↦
        (-εEven k) • (grassmannConjGen b (wb k.castSucc) * grassmannGen b (ww k.succ))).prod *
        (List.ofFn fun k : Fin (n + 1) ↦
          εOdd k • (grassmannConjGen b (ww k) * grassmannGen b (wb k))).prod =
        ((-1 : R) ^ n * (∏ k : Fin n, εEven k) * (∏ k : Fin (n + 1), εOdd k)) •
          ((List.ofFn fun k : Fin n ↦
            (grassmannGen b (wb k.castSucc) * grassmannConjGen b (wb k.castSucc)) *
            (grassmannGen b (ww k.succ) * grassmannConjGen b (ww k.succ))).prod *
            (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last n))))
  | 0, wb, ww, εEven, εOdd => by simp [Fin.last]
  | n + 1, wb, ww, εEven, εOdd => by
    let wb' : Fin (n + 1) → κ := fun k ↦ wb k.castSucc
    let ww' : Fin (n + 1) → κ := fun k ↦ ww k.castSucc
    let εEven' : Fin n → R := fun k ↦ εEven k.castSucc
    let εOdd' : Fin (n + 1) → R := fun k ↦ εOdd k.castSucc
    have heven := list_ofFn_split_last n fun k : Fin (n + 1) ↦
      (-εEven k) • (grassmannConjGen b (wb k.castSucc) * grassmannGen b (ww k.succ))
    have hodd := list_ofFn_split_last (n + 1) fun k : Fin ((n + 1) + 1) ↦
      εOdd k • (grassmannConjGen b (ww k) * grassmannGen b (wb k))
    have hcomm_e : Commute
        ((-εEven (Fin.last n)) •
          (grassmannConjGen b (wb (Fin.last n).castSucc) *
            grassmannGen b (ww (Fin.last n).succ)))
        (List.ofFn fun k : Fin (n + 1) ↦
          εOdd k.castSucc •
            (grassmannConjGen b (ww k.castSucc) * grassmannGen b (wb k.castSucc))).prod :=
      (commute_grassmannConjGen_mul_grassmannGen b _ _ _).smul_left _
    change _ = _
    rw [heven, hodd, mul_assoc, ← mul_assoc _ (List.ofFn fun k : Fin (n + 1) ↦ _).prod,
      hcomm_e.eq]
    simp_rw [← mul_assoc]
    have hih := blowupChain_grassmann_aux b n wb' ww' εEven' εOdd'
    dsimp only [wb', ww', εEven', εOdd'] at hih ⊢
    simp_rw [Fin.castSucc_succ] at hih
    rw [hih]
    have htail : ∀ L : ExteriorAlgebra R V,
        L * (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last n).castSucc)) *
        (grassmannConjGen b (wb (Fin.last n).castSucc) * grassmannGen b (ww (Fin.last n).succ)) *
        (grassmannConjGen b (ww (Fin.last (n + 1))) * grassmannGen b (wb (Fin.last (n + 1)))) =
        (L * ((grassmannGen b (wb (Fin.last n).castSucc) *
          grassmannConjGen b (wb (Fin.last n).castSucc)) *
        (grassmannGen b (ww (Fin.last n).succ) *
          grassmannConjGen b (ww (Fin.last n).succ)))) *
        (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last (n + 1)))) := by
      intro L
      set u := wb (Fin.last n).castSucc
      set v := ww (Fin.last (n + 1))
      have hc1 := (commute_grassmannGen_mul_grassmannConjGen b u u (grassmannConjGen b (ww 0))).eq
      have hc2 := (commute_grassmannGen_mul_grassmannConjGen b v v (grassmannConjGen b (ww 0))).eq
      dsimp only [v]
      rw [Fin.succ_last]
      simp only [← mul_assoc]
      rw [mul_assoc (L * grassmannConjGen b (ww 0)) (grassmannGen b u) (grassmannConjGen b u),
        mul_assoc L (grassmannConjGen b (ww 0)) (grassmannGen b u * grassmannConjGen b u),
        ← hc1]
      simp only [← mul_assoc]
      rw [mul_assoc (L * grassmannGen b u * grassmannConjGen b u * grassmannConjGen b (ww 0))
          (grassmannGen b (ww (Fin.last (n + 1)))) (grassmannConjGen b (ww (Fin.last (n + 1)))),
        mul_assoc (L * grassmannGen b u * grassmannConjGen b u) (grassmannConjGen b (ww 0))
          (grassmannGen b (ww (Fin.last (n + 1))) * grassmannConjGen b (ww (Fin.last (n + 1)))),
        ← hc2]
      simp only [mul_assoc]; rfl
    have hpair := (list_ofFn_split_last n fun k : Fin (n + 1) ↦
      (grassmannGen b (wb k.castSucc) * grassmannConjGen b (wb k.castSucc)) *
      (grassmannGen b (ww k.succ) * grassmannConjGen b (ww k.succ))).symm
    simp only [Fin.castSucc_zero, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [htail, hpair, Fin.prod_univ_castSucc (n := n) εEven,
      Fin.prod_univ_castSucc (n := n + 1) εOdd]
    simp only [← mul_assoc]; congr 1; ring

/-- **Alternating Grassmann chain identity**: for `r ≥ 1` and index families
`wb ww : Fin r → κ`, multiplying the `r - 1` shifted degree-`2` factors by the `r` paired
factors extracts `r - 1` diagonal pair factors times the boundary factor
`grassmannConjGen b (ww ⟨0, hr⟩) * grassmannGen b (wb ⟨r - 1, _⟩)` with sign `(-1) ^ (r - 1)`. -/
theorem prod_blowupChain_grassmann (b : Module.Basis (κ ⊕ κ) R V) {r : ℕ} (hr : 1 ≤ r)
    (wb ww : Fin r → κ) (εEven : Fin (r - 1) → R) (εOdd : Fin r → R) :
    (List.ofFn fun k : Fin (r - 1) ↦
      (-εEven k) • (grassmannConjGen b (wb ⟨k.val, by omega⟩) *
        grassmannGen b (ww ⟨k.val + 1, by omega⟩))).prod *
      (List.ofFn fun k : Fin r ↦
        εOdd k • (grassmannConjGen b (ww k) * grassmannGen b (wb k))).prod =
      ((-1 : R) ^ (r - 1) * (∏ k : Fin (r - 1), εEven k) * (∏ k : Fin r, εOdd k)) •
        ((List.ofFn fun k : Fin (r - 1) ↦
          (grassmannGen b (wb ⟨k.val, by omega⟩) * grassmannConjGen b (wb ⟨k.val, by omega⟩)) *
          (grassmannGen b (ww ⟨k.val + 1, by omega⟩) *
            grassmannConjGen b (ww ⟨k.val + 1, by omega⟩))).prod *
          (grassmannConjGen b (ww ⟨0, hr⟩) * grassmannGen b (wb ⟨r - 1, by omega⟩))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact blowupChain_grassmann_aux b n wb ww εEven εOdd

private lemma list_ofFn_mul_of_comm {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f g : Fin n → M), (∀ a c, Commute (g a) (f c)) →
      (List.ofFn fun k ↦ f k * g k).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | n + 1, f, g, hcomm => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    have hih := list_ofFn_mul_of_comm n (fun k ↦ f k.succ) (fun k ↦ g k.succ)
      (fun a c ↦ hcomm a.succ c.succ)
    change (f 0 * g 0) * (List.ofFn fun k ↦ f k.succ * g k.succ).prod =
      (f 0 * (List.ofFn fun k ↦ f k.succ).prod) * (g 0 * (List.ofFn fun k ↦ g k.succ).prod)
    rw [hih]
    have hc : Commute (g 0) (List.ofFn fun k ↦ f k.succ).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
      exact hcomm 0 c.succ
    calc
      (f 0 * g 0) * ((List.ofFn fun k ↦ f k.succ).prod * (List.ofFn fun k ↦ g k.succ).prod)
        = f 0 * (g 0 * (List.ofFn fun k ↦ f k.succ).prod) *
            (List.ofFn fun k ↦ g k.succ).prod := by simp only [mul_assoc]
      _ = (f 0 * (List.ofFn fun k ↦ f k.succ).prod) *
            (g 0 * (List.ofFn fun k ↦ g k.succ).prod) := by rw [hc.eq]; simp only [mul_assoc]

/-- **Alternating-cycle Grassmann sign identity**: for `m ≥ 1` and index families
`wb ww : Fin m → κ`, reorganizing the cyclic product of alternating degree-`2` Grassmann factors
into diagonal pair factors introduces the sign `(-1 : R) ^ (m + 1)`. -/
theorem prod_alternatingCycle_grassmann (b : Module.Basis (κ ⊕ κ) R V) {m : ℕ} (hm : 1 ≤ m)
    (wb ww : Fin m → κ) (εEven εOdd : Fin m → R) :
    (List.ofFn fun k : Fin m ↦
      ((-εEven k) • (grassmannConjGen b (wb k) *
        grassmannGen b (ww ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩))) *
      (εOdd k • (grassmannConjGen b (ww k) * grassmannGen b (wb k)))).prod =
      ((-1 : R) ^ (m + 1) * ∏ k : Fin m, εEven k * εOdd k) •
        (List.ofFn fun k : Fin m ↦
          (grassmannGen b (wb k) * grassmannConjGen b (wb k)) *
          (grassmannGen b (ww k) * grassmannConjGen b (ww k))).prod := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let f : Fin (n + 1) → ExteriorAlgebra R V := fun k ↦
    (-εEven k) • (grassmannConjGen b (wb k) *
      grassmannGen b (ww ⟨(k.val + 1) % (n + 1), Nat.mod_lt _ hm⟩))
  let g : Fin (n + 1) → ExteriorAlgebra R V := fun k ↦
    εOdd k • (grassmannConjGen b (ww k) * grassmannGen b (wb k))
  have hsplit : (List.ofFn fun k : Fin (n + 1) ↦ f k * g k).prod =
      (List.ofFn f).prod * (List.ofFn g).prod :=
    list_ofFn_mul_of_comm (n + 1) f g fun _ _ ↦
      (commute_grassmannConjGen_mul_grassmannGen b _ _ _).smul_left _
  rw [hsplit]
  let εEven' : Fin n → R := fun k ↦ εEven k.castSucc
  have hf : (List.ofFn f).prod =
      (List.ofFn fun k : Fin n ↦
        (-εEven' k) • (grassmannConjGen b (wb k.castSucc) * grassmannGen b (ww k.succ))).prod *
      f (Fin.last n) := by
    rw [list_ofFn_split_last n f]
    refine congrArg (· * f (Fin.last n))
      (congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_)))
    have hidx : (⟨(k.val + 1) % (n + 1), Nat.mod_lt _ hm⟩ : Fin (n + 1)) = k.succ := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    dsimp [f, εEven']; rw [hidx]
  have hcomm_f : Commute (f (Fin.last n)) (List.ofFn g).prod :=
    (commute_grassmannConjGen_mul_grassmannGen b _ _ _).smul_left _
  rw [hf, mul_assoc, hcomm_f.eq, ← mul_assoc, blowupChain_grassmann_aux b n wb ww εEven' εOdd]
  have hlast_idx : (⟨(n + 1) % (n + 1), Nat.mod_lt _ hm⟩ : Fin (n + 1)) = 0 := by
    ext; exact Nat.mod_self (n + 1)
  have hclose : (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last n))) *
      (grassmannConjGen b (wb (Fin.last n)) * grassmannGen b (ww 0)) =
      -((grassmannGen b (wb (Fin.last n)) * grassmannConjGen b (wb (Fin.last n))) *
      (grassmannGen b (ww 0) * grassmannConjGen b (ww 0))) := by
    have hswap : grassmannConjGen b (ww 0) * grassmannGen b (ww 0) =
        -(grassmannGen b (ww 0) * grassmannConjGen b (ww 0)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have hc := (commute_grassmannGen_mul_grassmannConjGen b (wb (Fin.last n)) (wb (Fin.last n))
      (grassmannConjGen b (ww 0))).eq
    calc
      (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last n))) *
          (grassmannConjGen b (wb (Fin.last n)) * grassmannGen b (ww 0))
        = grassmannConjGen b (ww 0) *
            (grassmannGen b (wb (Fin.last n)) * grassmannConjGen b (wb (Fin.last n))) *
            grassmannGen b (ww 0) := by simp only [mul_assoc]
      _ = (grassmannGen b (wb (Fin.last n)) * grassmannConjGen b (wb (Fin.last n))) *
            (grassmannConjGen b (ww 0) * grassmannGen b (ww 0)) := by rw [← hc, mul_assoc]
      _ = -((grassmannGen b (wb (Fin.last n)) * grassmannConjGen b (wb (Fin.last n))) *
            (grassmannGen b (ww 0) * grassmannConjGen b (ww 0))) := by rw [hswap, mul_neg]
  have hf_last : f (Fin.last n) =
      (-εEven (Fin.last n)) • (grassmannConjGen b (wb (Fin.last n)) * grassmannGen b (ww 0)) := by
    dsimp [f, Fin.last]; rw [hlast_idx]
  rw [hf_last, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    mul_assoc _ (grassmannConjGen b (ww 0) * grassmannGen b (wb (Fin.last n))), hclose]
  rw [mul_neg, mul_neg, mul_neg, smul_neg, neg_smul, neg_neg]
  let P : Fin (n + 1) → ExteriorAlgebra R V := fun k ↦
    grassmannGen b (wb k) * grassmannConjGen b (wb k)
  let Q : Fin (n + 1) → ExteriorAlgebra R V := fun k ↦
    grassmannGen b (ww k) * grassmannConjGen b (ww k)
  have hp1 := list_ofFn_mul_of_comm n (fun k : Fin n ↦ P k.castSucc) (fun k : Fin n ↦ Q k.succ)
    (fun _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b _ _ _)
  have hp2 := list_ofFn_mul_of_comm (n + 1) P Q
    (fun _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b _ _ _)
  have hP : (List.ofFn fun k : Fin n ↦ P k.castSucc).prod * P (Fin.last n) =
      (List.ofFn P).prod := (list_ofFn_split_last n P).symm
  have hQ : Q 0 * (List.ofFn fun k : Fin n ↦ Q k.succ).prod = (List.ofFn Q).prod := by
    rw [List.ofFn_succ, List.prod_cons]
  have hrearrange : (List.ofFn fun k : Fin n ↦ P k.castSucc * Q k.succ).prod *
      (P (Fin.last n) * Q 0) = (List.ofFn fun k : Fin (n + 1) ↦ P k * Q k).prod := by
    rw [hp1, hp2, ← hP, ← hQ]
    have hc1 : P (Fin.last n) * (List.ofFn fun k : Fin n ↦ Q k.succ).prod =
        (List.ofFn fun k : Fin n ↦ Q k.succ).prod * P (Fin.last n) :=
      (commute_grassmannGen_mul_grassmannConjGen b (wb (Fin.last n)) (wb (Fin.last n)) _).eq
    have hcQ : Q 0 * (List.ofFn fun k : Fin n ↦ Q k.succ).prod =
        (List.ofFn fun k : Fin n ↦ Q k.succ).prod * Q 0 :=
      (commute_grassmannGen_mul_grassmannConjGen b (ww 0) (ww 0) _).eq
    set PL := (List.ofFn fun k : Fin n ↦ P k.castSucc).prod
    set QL := (List.ofFn fun k : Fin n ↦ Q k.succ).prod
    rw [hcQ, mul_assoc PL QL (P (Fin.last n) * Q 0), ← mul_assoc QL (P (Fin.last n)) (Q 0),
      ← hc1, mul_assoc (P (Fin.last n)) QL (Q 0), ← mul_assoc PL (P (Fin.last n)) (QL * Q 0)]
  change _ • ((List.ofFn fun k : Fin n ↦ P k.castSucc * Q k.succ).prod *
    (P (Fin.last n) * Q 0)) = _ • (List.ofFn fun k : Fin (n + 1) ↦ P k * Q k).prod
  rw [hrearrange]
  congr 1
  dsimp [εEven']
  rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc (n := n) εEven]
  ring

end CycleAndPerm

/-! ### 4. Berezin Determinant Identities -/

section Determinant

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma berezinVarInt_inl_noncommProd_eq_zero (b : Module.Basis (κ ⊕ κ) R V)
    {s : Finset κ} {f g : κ → κ} {k : κ} (hk : ∀ i ∈ s, g i ≠ k)
    (hcomm : (↑s : Set κ).Pairwise fun i j ↦
      Commute (grassmannGen b (f i) * grassmannConjGen b (g i))
        (grassmannGen b (f j) * grassmannConjGen b (g j))) :
    berezinVarInt b (Sum.inl k)
      (s.noncommProd (fun i ↦ grassmannGen b (f i) * grassmannConjGen b (g i)) hcomm) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    refine berezinVarInt_mul_eq_zero b (Sum.inl k) ?_
      (ih (fun i hi ↦ hk i (Finset.mem_insert_of_mem hi)) _)
    simp [(hk a (Finset.mem_insert_self a s)).symm]

private lemma berezinVarInt_inr_noncommProd_eq_zero (b : Module.Basis (κ ⊕ κ) R V)
    {s : Finset κ} {f g : κ → κ} {k : κ} (hk : ∀ i ∈ s, f i ≠ k)
    (hcomm : (↑s : Set κ).Pairwise fun i j ↦
      Commute (grassmannGen b (f i) * grassmannConjGen b (g i))
        (grassmannGen b (f j) * grassmannConjGen b (g j))) :
    berezinVarInt b (Sum.inr k)
      (s.noncommProd (fun i ↦ grassmannGen b (f i) * grassmannConjGen b (g i)) hcomm) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    refine berezinVarInt_mul_eq_zero b (Sum.inr k) ?_
      (ih (fun i hi ↦ hk i (Finset.mem_insert_of_mem hi)) _)
    simp [(hk a (Finset.mem_insert_self a s)).symm]

private lemma noncommProd_pairStep_self (b : Module.Basis (κ ⊕ κ) R V) (s : Finset κ)
    (hstep : (↑s : Set κ).Pairwise fun i j ↦
      Commute (berezinPairStep b i) (berezinPairStep b j))
    (hgen : (↑s : Set κ).Pairwise fun i j ↦
      Commute (grassmannGen b i * grassmannConjGen b i)
        (grassmannGen b j * grassmannConjGen b j)) :
    (s.noncommProd (berezinPairStep b) hstep)
      (s.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hgen) = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hcomm_step : berezinPairStep b a * s.noncommProd (berezinPairStep b)
        (hstep.mono (Finset.subset_insert a s)) =
        s.noncommProd (berezinPairStep b) (hstep.mono (Finset.subset_insert a s)) *
          berezinPairStep b a :=
      (Finset.noncommProd_commute _ _ _ _ fun j hj ↦
        hstep (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj ha).symm).eq
    rw [hcomm_step, mul_apply_eq_comp, berezinPairStep_self_mul_of_eq_zero b a
      (berezinVarInt_inl_noncommProd_eq_zero b (fun j hj ↦ ne_of_mem_of_not_mem hj ha) _)
      (berezinVarInt_inr_noncommProd_eq_zero b (fun j hj ↦ ne_of_mem_of_not_mem hj ha) _)]
    exact ih _ _

/-- Paired Berezin integral of the ordered top Grassmann monomial equals `1`. -/
@[simp]
theorem berezinPairInt_prod_univ [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    {hcomm : (↑(Finset.univ : Finset κ) : Set κ).Pairwise
      fun i j ↦ Commute (grassmannGen b i * grassmannConjGen b i)
        (grassmannGen b j * grassmannConjGen b j)} :
    berezinPairInt b
      (Finset.univ.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm) = 1 := by
  have h := noncommProd_pairStep_self b Finset.univ
    (fun i _ j _ _ ↦ commute_berezinPairStep b i j) hcomm
  rw [berezinPairInt, LinearMap.comp_apply, h, AlgHom.toLinearMap_apply, map_one]

/-- Paired Berezin integral vanishes on any partial product over `s ≠ Finset.univ`. -/
@[simp]
theorem berezinPairInt_noncommProd_of_ne_univ [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    {s : Finset κ} (hs : s ≠ Finset.univ)
    {hcomm : (↑s : Set κ).Pairwise
      fun i j ↦ Commute (grassmannGen b i * grassmannConjGen b i)
        (grassmannGen b j * grassmannConjGen b j)} :
    berezinPairInt b
      (s.noncommProd (fun i ↦ grassmannGen b i * grassmannConjGen b i) hcomm) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
    by_contra h; push Not at h; exact hs (Finset.eq_univ_iff_forall.mpr h)
  exact berezinPairInt_eq_zero_of_inr b k
    (berezinVarInt_inr_noncommProd_eq_zero b (fun j hj ↦ ne_of_mem_of_not_mem hj hk) hcomm)

/-- Paired Berezin integral vanishes on any off-diagonal monomial `∏ i, θ_{f i} θ̄_{g i}` where
either `f` or `g` fails to be bijective. -/
theorem berezinPairInt_noncommProd_offDiag [Fintype κ] (b : Module.Basis (κ ⊕ κ) R V)
    {f g : κ → κ} (hfg : ¬ Function.Bijective f ∨ ¬ Function.Bijective g)
    {hcomm : (↑(Finset.univ : Finset κ) : Set κ).Pairwise
      fun i j ↦ Commute (grassmannGen b (f i) * grassmannConjGen b (g i))
        (grassmannGen b (f j) * grassmannConjGen b (g j))} :
    berezinPairInt b
      (Finset.univ.noncommProd (fun i ↦ grassmannGen b (f i) * grassmannConjGen b (g i)) hcomm) =
      0 := by
  rcases hfg with hf | hg
  · have hns : ¬ Function.Surjective f :=
      fun hs ↦ hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    rw [Function.Surjective, not_forall] at hns
    obtain ⟨k, hk⟩ := hns
    exact berezinPairInt_eq_zero_of_inr b k
      (berezinVarInt_inr_noncommProd_eq_zero b (fun i _ hi ↦ hk ⟨i, hi⟩) hcomm)
  · have hns : ¬ Function.Surjective g :=
      fun hs ↦ hg ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    rw [Function.Surjective, not_forall] at hns
    obtain ⟨k, hk⟩ := hns
    exact berezinPairInt_eq_zero_of_inl b k
      (berezinVarInt_inl_noncommProd_eq_zero b (fun i _ hi ↦ hk ⟨i, hi⟩) hcomm)

private lemma grassmannConjGen_mul_grassmannGen_sq_zero (b : Module.Basis (κ ⊕ κ) R V)
    (i j₁ j₂ : κ) :
    (grassmannConjGen b i * grassmannGen b j₁) *
      (grassmannConjGen b i * grassmannGen b j₂) = 0 := by
  have hc := (commute_grassmannConjGen_mul_grassmannGen b i j₁ (grassmannConjGen b i)).eq
  rw [← mul_assoc, hc, ← mul_assoc, grassmannConjGen_sq, zero_mul, zero_mul]

private lemma grassmannConjGen_mul_grassmannGen_sq_zero_right (b : Module.Basis (κ ⊕ κ) R V)
    (i₁ i₂ j : κ) :
    (grassmannConjGen b i₁ * grassmannGen b j) *
      (grassmannConjGen b i₂ * grassmannGen b j) = 0 := by
  have hc := (commute_grassmannConjGen_mul_grassmannGen b i₁ j (grassmannConjGen b i₂)).eq
  rw [← mul_assoc, hc]
  simp only [mul_assoc, grassmannGen_sq, mul_zero]

private lemma noncommProd_row_one_sub (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R)
    (i : κ) (s : Finset κ)
    (hcomm : (↑s : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂))) :
    s.noncommProd (fun j ↦ 1 - A i j • (grassmannConjGen b i * grassmannGen b j)) hcomm =
      1 - ∑ j ∈ s, A i j • (grassmannConjGen b i * grassmannGen b j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih (hcomm.mono (Finset.subset_insert a s)),
      Finset.sum_insert ha]
    have hcross : A i a • (grassmannConjGen b i * grassmannGen b a) *
        ∑ j ∈ s, A i j • (grassmannConjGen b i * grassmannGen b j) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_mul_smul_comm, grassmannConjGen_mul_grassmannGen_sq_zero, smul_zero]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hcross, sub_zero, sub_sub, one_mul, add_comm]

private lemma coe_finset_prod_center {α : Type*} (s : Finset α)
    (f : α → Subalgebra.center R (ExteriorAlgebra R V))
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i : ExteriorAlgebra R V) (f j)) :
    ((∏ i ∈ s, f i : Subalgebra.center R (ExteriorAlgebra R V)) : ExteriorAlgebra R V) =
      s.noncommProd (fun i ↦ (f i : ExteriorAlgebra R V)) hcomm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Subalgebra.coe_mul, ih]

private lemma noncommProd_smul {α M : Type*} [Ring M] [Algebra R M] (s : Finset α)
    (c : α → R) (f : α → M)
    (hcomm₁ : (↑s : Set α).Pairwise fun i j ↦ Commute (c i • f i) (c j • f j))
    (hcomm₂ : (↑s : Set α).Pairwise fun i j ↦ Commute (f i) (f j)) :
    s.noncommProd (fun i ↦ c i • f i) hcomm₁ =
      (∏ i ∈ s, c i) • s.noncommProd f hcomm₂ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
      ih (hcomm₁.mono (Finset.subset_insert a s)) (hcomm₂.mono (Finset.subset_insert a s)),
      smul_mul_smul_comm]

/-- **Berezin determinant identity**: for any commutative ring `R`, finite decidable index type
`κ`, paired basis `b : Module.Basis (κ ⊕ κ) R V`, and matrix `A : Matrix κ κ R`, the paired Berezin
integral of `∏ i, ∏ j, (1 - A i j • (grassmannConjGen b i * grassmannGen b j))` equals `A.det`. -/
theorem berezinPairInt_prod_one_sub_eq_det [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R)
    {hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂))}
    {houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₁ j • (grassmannConjGen b i₁ * grassmannGen b j)) (hinner i₁))
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₂ j • (grassmannConjGen b i₂ * grassmannGen b j)) (hinner i₂))} :
    berezinPairInt b
      (Finset.univ.noncommProd
        (fun i ↦ Finset.univ.noncommProd
          (fun j ↦ 1 - A i j • (grassmannConjGen b i * grassmannGen b j)) (hinner i))
        houter) = A.det := by
  let C := Subalgebra.center R (ExteriorAlgebra R V)
  let pairC : κ → κ → C := fun i j ↦
    ⟨grassmannConjGen b i * grassmannGen b j, grassmannConjGen_mul_grassmannGen_mem_center b i j⟩
  let termC : κ → Option κ → C
    | _, none => 1
    | i, some j => (-A i j) • pairC i j
  have hrow_eq : Finset.univ.noncommProd
      (fun i ↦ Finset.univ.noncommProd
        (fun j ↦ 1 - A i j • (grassmannConjGen b i * grassmannGen b j)) (hinner i))
      houter =
      ((∏ i : κ, ∑ o : Option κ, termC i o : C) : ExteriorAlgebra R V) := by
    have hcommC : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
        Commute ((∑ o : Option κ, termC i₁ o : C) : ExteriorAlgebra R V)
          ((∑ o : Option κ, termC i₂ o : C) : ExteriorAlgebra R V) :=
      fun i₁ _ i₂ _ _ ↦ commute_of_mem_center (∑ o : Option κ, termC i₁ o).property _
    rw [coe_finset_prod_center Finset.univ (fun i ↦ ∑ o : Option κ, termC i o) hcommC]
    refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) houter
    rw [noncommProd_row_one_sub]
    simp [Fintype.sum_option, termC, pairC, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hdist : (∏ i : κ, ∑ o : Option κ, termC i o) =
      ∑ g : κ → Option κ, ∏ i : κ, termC i (g i) := by
    rw [Finset.prod_univ_sum (fun _ : κ ↦ (Finset.univ : Finset (Option κ))) termC,
      Fintype.piFinset_univ]
  change berezinPairInt b _ = A.det
  rw [hrow_eq, hdist]
  change berezinPairInt b (C.val (∑ g : κ → Option κ, ∏ i : κ, termC i (g i))) = A.det
  rw [map_sum, map_sum]
  have hperm_term : ∀ σ : Equiv.Perm κ,
      berezinPairInt b (C.val (∏ i : κ, termC i (some (σ i)))) =
        (σ.sign : R) * ∏ i : κ, A i (σ i) := by
    intro σ
    change berezinPairInt b ((∏ i : κ, termC i (some (σ i)) : C) : ExteriorAlgebra R V) = _
    have hprod_eq : ((∏ i : κ, termC i (some (σ i)) : C) : ExteriorAlgebra R V) =
        (∏ i : κ, -A i (σ i)) •
          Finset.univ.noncommProd (fun i ↦ grassmannConjGen b i * grassmannGen b (σ i))
            (fun i _ j _ _ ↦ commute_grassmannConjGen_mul_grassmannGen b i (σ i) _) := by
      rw [coe_finset_prod_center Finset.univ (fun i ↦ (-A i (σ i)) • pairC i (σ i))
        (fun i _ j _ _ ↦ (commute_grassmannConjGen_mul_grassmannGen b i (σ i) _).smul_left _)]
      exact noncommProd_smul Finset.univ (fun i ↦ -A i (σ i))
        (fun i ↦ grassmannConjGen b i * grassmannGen b (σ i)) _ _
    have hswap_prod :
        Finset.univ.noncommProd (fun i ↦ grassmannConjGen b i * grassmannGen b (σ i))
          (fun i _ j _ _ ↦ commute_grassmannConjGen_mul_grassmannGen b i (σ i) _) =
        (-1 : R) ^ Fintype.card κ •
          Finset.univ.noncommProd (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i)
            (fun i _ j _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b (σ i) i _) := by
      have h1 : ∀ i : κ, grassmannConjGen b i * grassmannGen b (σ i) =
          (-1 : R) • (grassmannGen b (σ i) * grassmannConjGen b i) := fun i ↦ by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      have hcongr :
          Finset.univ.noncommProd (fun i ↦ grassmannConjGen b i * grassmannGen b (σ i))
            (fun i _ j _ _ ↦ commute_grassmannConjGen_mul_grassmannGen b i (σ i) _) =
          Finset.univ.noncommProd
            (fun i ↦ (-1 : R) • (grassmannGen b (σ i) * grassmannConjGen b i))
            (fun i _ j _ _ ↦
              (commute_grassmannGen_mul_grassmannConjGen b (σ i) i _).smul_left _) :=
        Finset.noncommProd_congr rfl (fun i _ ↦ h1 i) _
      have hsmul := noncommProd_smul Finset.univ (fun _ : κ ↦ (-1 : R))
        (fun i ↦ grassmannGen b (σ i) * grassmannConjGen b i)
        (fun i _ j _ _ ↦ (commute_grassmannGen_mul_grassmannConjGen b (σ i) i _).smul_left _)
        (fun i _ j _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b (σ i) i _)
      rw [hcongr, hsmul]
      simp
    have hperm := prod_grassmannGen_mul_grassmannConjGen_perm b σ
      (hcomm₁ := fun i _ j _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b (σ i) i _)
      (hcomm₂ := fun i _ j _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b i i _)
    have htop := berezinPairInt_prod_univ b
      (hcomm := fun i _ j _ _ ↦ commute_grassmannGen_mul_grassmannConjGen b i i _)
    rw [hprod_eq, hswap_prod, hperm, smul_smul, smul_smul, map_smul, htop, smul_eq_mul, mul_one]
    have hsign_prod : (∏ i : κ, -A i (σ i)) * (-1 : R) ^ Fintype.card κ =
        ∏ i : κ, A i (σ i) := by
      rw [Finset.prod_neg, Finset.card_univ, mul_comm _ ((-1 : R) ^ Fintype.card κ), ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsign_prod, mul_comm]
  have hzero_term : ∀ g : κ → Option κ,
      (¬ ∃ σ : Equiv.Perm κ, g = fun i ↦ some (σ i)) →
      berezinPairInt b (C.val (∏ i : κ, termC i (g i))) = 0 := by
    intro g hno
    change berezinPairInt b ((∏ i : κ, termC i (g i) : C) : ExteriorAlgebra R V) = 0
    by_cases hg : ∀ i : κ, (g i).isSome
    · let ψ : κ → κ := fun i ↦ Option.get (g i) (hg i)
      have hg_eq : ∀ i : κ, g i = some (ψ i) := fun i ↦ (Option.some_get (hg i)).symm
      have hnot_inj : ¬ Function.Injective ψ := fun hinj ↦
        hno ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hinj), funext hg_eq⟩
      rw [Function.not_injective_iff] at hnot_inj
      obtain ⟨i₁, i₂, hψeq, hine⟩ := hnot_inj
      have hzeroC : (∏ i : κ, termC i (g i) : C) = 0 := by
        have h12 : termC i₁ (g i₁) * termC i₂ (g i₂) = 0 := by
          ext; rw [hg_eq i₁, hg_eq i₂]
          change ((-A i₁ (ψ i₁)) • (grassmannConjGen b i₁ * grassmannGen b (ψ i₁))) *
            ((-A i₂ (ψ i₂)) • (grassmannConjGen b i₂ * grassmannGen b (ψ i₂))) = 0
          rw [smul_mul_smul_comm, hψeq, grassmannConjGen_mul_grassmannGen_sq_zero_right, smul_zero]
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ termC i (g i)) (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ termC i (g i))
            (Finset.mem_erase.mpr ⟨hine.symm, Finset.mem_univ i₂⟩),
          ← mul_assoc, h12, zero_mul]
      rw [hzeroC, ZeroMemClass.coe_zero, map_zero]
    · push Not at hg
      obtain ⟨i₀, hi₀⟩ := hg
      have hnone : g i₀ = none := by
        cases hgi : g i₀ with
        | none => rfl
        | some j => simp [hgi] at hi₀
      refine berezinPairInt_eq_zero_of_inl b i₀ ?_
      have hcommC : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦
          Commute (termC i (g i) : ExteriorAlgebra R V) (termC j (g j)) :=
        fun i _ j _ _ ↦ commute_of_mem_center (termC i (g i)).property _
      rw [coe_finset_prod_center Finset.univ (fun i ↦ termC i (g i)) hcommC]
      have hinl_term : ∀ i : κ,
          berezinVarInt b (Sum.inl i₀) (termC i (g i) : ExteriorAlgebra R V) = 0 := fun i ↦ by
        by_cases hii₀ : i = i₀
        · subst hii₀; rw [hnone]; simp [termC]
        · cases hgi : g i with
          | none => simp [termC]
          | some j =>
            change berezinVarInt b (Sum.inl i₀)
              ((-A i j) • (grassmannConjGen b i * grassmannGen b j)) = 0
            rw [map_smul, berezinVarInt_inl_grassmannConjGen_ne_mul b (Ne.symm hii₀),
              berezinVarInt_inl_grassmannGen, mul_zero, neg_zero, smul_zero]
      have hvanish : ∀ s : Finset κ,
          (hcs : (↑s : Set κ).Pairwise fun i j ↦
            Commute (termC i (g i) : ExteriorAlgebra R V) (termC j (g j))) →
          berezinVarInt b (Sum.inl i₀)
            (s.noncommProd (fun i ↦ (termC i (g i) : ExteriorAlgebra R V)) hcs) = 0 := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hcs
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
          exact berezinVarInt_mul_eq_zero b (Sum.inl i₀) (hinl_term a)
            (ih (hcs.mono (Finset.subset_insert a s)))
      exact hvanish Finset.univ hcommC
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  symm
  refine Finset.sum_bij_ne_zero (fun (σ : Equiv.Perm κ) _ _ (i : κ) ↦ some (σ i))
    (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun σ _ _ ↦ (hperm_term σ).symm)
  · intro σ₁ _ _ σ₂ _ _ h
    ext i
    exact Option.some.inj (congr_fun h i)
  · intro g _ hnz
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm κ, g = fun i ↦ some (σ i) := by
      by_contra hno; exact hnz (hzero_term g hno)
    refine ⟨σ, Finset.mem_univ σ, fun h0 ↦ hnz ?_, hσ.symm⟩
    rw [hσ]
    exact (hperm_term σ).trans h0

end Determinant

section NilpotentExp

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

/-- Truncated exponential map `nilpotentExp a = ∑ n < sInf {k | a ^ k = 0}, (n!)⁻¹ • a ^ n` on an
`R`-algebra `A` over a commutative `ℚ`-algebra `R`. -/
noncomputable def nilpotentExp (a : A) : A :=
  ∑ n ∈ Finset.range (sInf {k : ℕ | a ^ k = 0}), algebraMap ℚ R ((n ! : ℚ)⁻¹) • a ^ n

theorem nilpotentExp_eq_sum {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentExp (R := R) a =
      ∑ n ∈ Finset.range k, algebraMap ℚ R ((n ! : ℚ)⁻¹) • a ^ n := by
  have hle : sInf {m : ℕ | a ^ m = 0} ≤ k := Nat.sInf_le h
  have hmem : a ^ sInf {m : ℕ | a ^ m = 0} = 0 := Nat.sInf_mem (s := {m : ℕ | a ^ m = 0}) ⟨k, h⟩
  rw [nilpotentExp, ← Finset.sum_range_add_sum_Ico _ hle]
  suffices ∑ n ∈ Finset.Ico (sInf {m : ℕ | a ^ m = 0}) k,
      algebraMap ℚ R ((n ! : ℚ)⁻¹) • a ^ n = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [pow_eq_zero_of_le (Finset.mem_Ico.mp hn).1 hmem, smul_zero]

@[simp]
theorem nilpotentExp_zero : nilpotentExp (R := R) (0 : A) = 1 := by
  simp [nilpotentExp_eq_sum (pow_one (0 : A))]

theorem nilpotentExp_sq_zero {a : A} (ha : a ^ 2 = 0) :
    nilpotentExp (R := R) a = 1 + a := by
  rw [nilpotentExp_eq_sum ha, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma nilpotentExp_mem_center {a : A} (ha : a ∈ Subalgebra.center R A) :
    nilpotentExp (R := R) a ∈ Subalgebra.center R A :=
  Subalgebra.sum_mem _ fun n _ ↦ Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ha n) _

theorem nilpotentExp_add_of_commute {a b : A} (hcomm : Commute a b)
    (ha : IsNilpotent a) (hb : IsNilpotent b) :
    nilpotentExp (R := R) (a + b) = nilpotentExp (R := R) a * nilpotentExp (R := R) b := by
  obtain ⟨n₁, hn₁⟩ := ha
  obtain ⟨n₂, hn₂⟩ := hb
  let N := n₁ ⊔ n₂
  have haN : a ^ (N + 1) = 0 := pow_eq_zero_of_le (Nat.le_trans le_sup_left (Nat.le_succ N)) hn₁
  have hbN : b ^ (N + 1) = 0 := pow_eq_zero_of_le (Nat.le_trans le_sup_right (Nat.le_succ N)) hn₂
  have habN : (a + b) ^ (2 * N + 1) = 0 :=
    hcomm.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero haN hbN (by omega)
  rw [nilpotentExp_eq_sum habN, nilpotentExp_eq_sum haN, nilpotentExp_eq_sum hbN]
  let R2N := Finset.range (2 * N + 1)
  let RN := Finset.range (N + 1)
  have s₁ : ∑ i ∈ R2N, algebraMap ℚ R ((i ! : ℚ)⁻¹) • (a + b) ^ i =
      ∑ p ∈ R2N.sigma (fun i ↦ Finset.range (i + 1)),
        (algebraMap ℚ R ((p.2 ! : ℚ)⁻¹) * algebraMap ℚ R (((p.1 - p.2)! : ℚ)⁻¹)) •
          (a ^ p.2 * b ^ (p.1 - p.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Commute.add_pow hcomm i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hq : (i ! : ℚ)⁻¹ * (i.choose j : ℚ) = (j ! : ℚ)⁻¹ * ((i - j)! : ℚ)⁻¹ := by
      rw [Nat.choose_eq_factorial_div_factorial hij,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hij) (by positivity), Nat.cast_mul]
      have hi0 : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hj0 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hij0 : ((i - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - j))
      field_simp [hi0, hj0, hij0]
    have hR : algebraMap ℚ R ((i ! : ℚ)⁻¹) * (i.choose j : R) =
        algebraMap ℚ R ((j ! : ℚ)⁻¹) * algebraMap ℚ R (((i - j)! : ℚ)⁻¹) := by
      simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq
    have hcA : (i.choose j : A) = algebraMap R A (i.choose j : R) := by simp
    rw [hcA, ← Algebra.commutes (i.choose j : R) (a ^ j * b ^ (i - j)), ← Algebra.smul_def,
      smul_smul, hR, ← smul_smul]
  rw [s₁, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [smul_mul_smul_comm]
  symm
  refine Finset.sum_bij_ne_zero (fun (p : ℕ × ℕ) _ _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_
    (fun ⟨i, j⟩ _ _ ↦ by simp [add_tsub_cancel_left])
  · rintro ⟨i, j⟩ hij _
    dsimp [RN, R2N] at hij ⊢
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsum : i + j ≤ 2 * N := by rw [two_mul]; exact Nat.add_le_add hi' hj'
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsum),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right i j))⟩
  · rintro ⟨x₁, y₁⟩ _ _ ⟨x₂, y₂⟩ _ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    ext <;> omega
  · rintro ⟨i, j⟩ hij hnz
    dsimp [RN, R2N] at hij ⊢
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hij
    have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hi_le : j ≤ N := by
      by_contra hlt
      exact hnz (by rw [pow_eq_zero_of_le (Nat.lt_of_not_ge hlt) haN, zero_mul, smul_zero])
    have hj_le : i - j ≤ N := by
      by_contra hlt
      exact hnz (by rw [pow_eq_zero_of_le (Nat.lt_of_not_ge hlt) hbN, mul_zero, smul_zero])
    refine ⟨(j, i - j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)⟩,
      fun h0 ↦ hnz h0, Sigma.ext (Nat.add_sub_cancel' hj') HEq.rfl⟩

theorem nilpotentExp_sum_of_commute {α : Type*} (s : Finset α) (f : α → A)
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i) (f j))
    (hnil : ∀ i ∈ s, IsNilpotent (f i))
    (hcomm_exp : (↑s : Set α).Pairwise fun i j ↦
      Commute (nilpotentExp (R := R) (f i)) (nilpotentExp (R := R) (f j))) :
    nilpotentExp (R := R) (∑ i ∈ s, f i) =
      s.noncommProd (fun i ↦ nilpotentExp (R := R) (f i)) hcomm_exp := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hcomm_s := hcomm.mono (Finset.subset_insert a s)
    have hnil_s : ∀ i ∈ s, IsNilpotent (f i) := fun i hi ↦ hnil i (Finset.mem_insert_of_mem hi)
    have hnil_sum : IsNilpotent (∑ i ∈ s, f i) :=
      Commute.isNilpotent_sum hnil_s fun i j hi hj ↦ by
        rcases eq_or_ne i j with rfl | hij
        · exact Commute.refl _
        · exact hcomm_s hi hj hij
    rw [Finset.sum_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      nilpotentExp_add_of_commute _ (hnil a (Finset.mem_insert_self a s)) hnil_sum,
      ih hcomm_s hnil_s]
    exact Commute.sum_right _ _ _ fun i hi ↦
      hcomm (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm

end NilpotentExp

section ExponentialDeterminant

variable {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma nilpotentExp_neg_sum_grassmann [Algebra ℚ R] [Fintype κ]
    (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R)
    {hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂))}
    {houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₁ j • (grassmannConjGen b i₁ * grassmannGen b j)) (hinner i₁))
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₂ j • (grassmannConjGen b i₂ * grassmannGen b j)) (hinner i₂))} :
    nilpotentExp (R := R)
        (-(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j))) =
      Finset.univ.noncommProd
        (fun i ↦ Finset.univ.noncommProd
          (fun j ↦ 1 - A i j • (grassmannConjGen b i * grassmannGen b j)) (hinner i))
        houter := by
  let x : κ → κ → ExteriorAlgebra R V := fun i j ↦
    (-A i j) • (grassmannConjGen b i * grassmannGen b j)
  have hx_center : ∀ i j : κ, x i j ∈ Subalgebra.center R (ExteriorAlgebra R V) := fun i j ↦
    Subalgebra.smul_mem _ (grassmannConjGen_mul_grassmannGen_mem_center b i j) _
  have hx_sq : ∀ i j : κ, x i j ^ 2 = 0 := fun i j ↦ by
    rw [sq, smul_mul_smul_comm, grassmannConjGen_mul_grassmannGen_sq_zero, smul_zero]
  have hx_nil : ∀ i j : κ, IsNilpotent (x i j) := fun i j ↦ ⟨2, hx_sq i j⟩
  have hnil_row : ∀ i : κ, ∀ j ∈ (Finset.univ : Finset κ), IsNilpotent (x i j) :=
    fun i j _ ↦ hx_nil i j
  have hsum_eq : -(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j)) =
      ∑ i : κ, ∑ j : κ, x i j := by
    simp [x, Finset.sum_neg_distrib, neg_smul]
  rw [hsum_eq, nilpotentExp_sum_of_commute Finset.univ (fun i ↦ ∑ j : κ, x i j)
    (fun i₁ _ i₂ _ _ ↦ commute_of_mem_center (Subalgebra.sum_mem _ fun j₁ _ ↦ hx_center i₁ j₁) _)
    (fun i _ ↦ Commute.isNilpotent_sum (hnil_row i)
      (fun j₁ j₂ _ _ ↦ commute_of_mem_center (hx_center i j₁) _))
    (fun i₁ _ i₂ _ _ ↦ commute_of_mem_center
      (nilpotentExp_mem_center (Subalgebra.sum_mem _ fun j₁ _ ↦ hx_center i₁ j₁)) _)]
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  rw [nilpotentExp_sum_of_commute Finset.univ (x i)
    (fun j₁ _ j₂ _ _ ↦ commute_of_mem_center (hx_center i j₁) _) (fun j _ ↦ hx_nil i j)
    (fun j₁ _ j₂ _ _ ↦ commute_of_mem_center (nilpotentExp_mem_center (hx_center i j₁)) _)]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  rw [nilpotentExp_sq_zero (hx_sq i j)]
  simp [x, sub_eq_add_neg, neg_smul]

/-- **Exponential Berezin determinant identity over `ℚ`-algebras**: for any commutative
`ℚ`-algebra `R`, finite decidable index type `κ`, paired basis `b : Module.Basis (κ ⊕ κ) R V`,
and matrix `A : Matrix κ κ R`, the paired Berezin integral of
`nilpotentExp (-(∑ i, ∑ j, A i j • (grassmannConjGen b i * grassmannGen b j)))` equals `A.det`. -/
theorem berezinPairInt_nilpotentExp_neg_sum_eq_det [Algebra ℚ R] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) R V) (A : Matrix κ κ R) :
    berezinPairInt b
      (nilpotentExp (R := R)
        (-(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j)))) = A.det := by
  have hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂)) :=
    fun i j₁ _ j₂ _ _ ↦ commute_of_mem_center
      (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.smul_mem _ (grassmannConjGen_mul_grassmannGen_mem_center b i j₁) _)) _
  have houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₁ j • (grassmannConjGen b i₁ * grassmannGen b j)) (hinner i₁))
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₂ j • (grassmannConjGen b i₂ * grassmannGen b j)) (hinner i₂)) :=
    fun i₁ _ i₂ _ _ ↦ commute_of_mem_center (noncommProd_mem_center Finset.univ _
      (fun j _ ↦ Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.smul_mem _ (grassmannConjGen_mul_grassmannGen_mem_center b i₁ j) _)) _) _
  rw [nilpotentExp_neg_sum_grassmann b A (hinner := hinner) (houter := houter),
    berezinPairInt_prod_one_sub_eq_det b A]

private lemma sum_pow_card_succ_eq_zero {A α : Type*} [Ring A] (s : Finset α) (f : α → A)
    (hsq : ∀ i ∈ s, f i ^ 2 = 0)
    (hcomm : (↑s : Set α).Pairwise fun i j ↦ Commute (f i) (f j)) :
    (∑ i ∈ s, f i) ^ (s.card + 1) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hca : Commute (f a) (∑ i ∈ s, f i) :=
      Commute.sum_right _ _ _ fun i hi ↦
        hcomm (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [hca.add_pow]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ s.card + 1 + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rcases le_or_gt 2 k with hk2 | hk2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      rw [pow_add, hsq a (Finset.mem_insert_self a s), mul_zero, zero_mul, zero_mul]
    · have hpow : (∑ i ∈ s, f i) ^ (s.card + 1 + 1 - k) = 0 :=
        pow_eq_zero_of_le (by omega)
          (ih (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))
            (hcomm.mono (Finset.subset_insert a s)))
      rw [hpow, mul_zero, zero_mul]

end ExponentialDeterminant

section ComplexDeterminant

variable {V κ : Type*} [AddCommGroup V] [Module ℂ V]

/-- Over `ℂ` equipped with any topological ring topology on `ExteriorAlgebra ℂ V`,
`NormedSpace.exp (- ∑ i, ∑ j, A i j • (grassmannConjGen b i * grassmannGen b j))` equals the
ordered product `∏ i, ∏ j, (1 - A i j • (grassmannConjGen b i * grassmannGen b j))`. -/
theorem exp_neg_sum_grassmann_eq_prod_one_sub
    (t : TopologicalSpace (ExteriorAlgebra ℂ V))
    (ht : @IsTopologicalRing (ExteriorAlgebra ℂ V) t _) [Fintype κ]
    (b : Module.Basis (κ ⊕ κ) ℂ V) (A : Matrix κ κ ℂ)
    {hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂))}
    {houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₁ j • (grassmannConjGen b i₁ * grassmannGen b j)) (hinner i₁))
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₂ j • (grassmannConjGen b i₂ * grassmannGen b j)) (hinner i₂))} :
    @NormedSpace.exp (ExteriorAlgebra ℂ V) _ t ht
        (-(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j))) =
      Finset.univ.noncommProd
        (fun i ↦ Finset.univ.noncommProd
          (fun j ↦ 1 - A i j • (grassmannConjGen b i * grassmannGen b j)) (hinner i))
        houter := by
  let x : κ × κ → ExteriorAlgebra ℂ V := fun ij ↦
    (-A ij.1 ij.2) • (grassmannConjGen b ij.1 * grassmannGen b ij.2)
  have hx_sq : ∀ ij ∈ (Finset.univ : Finset (κ × κ)), x ij ^ 2 = 0 := fun ij _ ↦ by
    rw [sq, smul_mul_smul_comm, grassmannConjGen_mul_grassmannGen_sq_zero, smul_zero]
  have hx_comm : (↑(Finset.univ : Finset (κ × κ)) : Set (κ × κ)).Pairwise
      fun p q ↦ Commute (x p) (x q) := fun p _ q _ _ ↦
    (commute_grassmannConjGen_mul_grassmannGen b p.1 p.2 _).smul_left _
  let S := -(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j))
  have hS_eq : S = ∑ ij : κ × κ, x ij := by
    rw [Fintype.sum_prod_type]
    simp [S, x, Finset.sum_neg_distrib, neg_smul]
  let N := (Finset.univ : Finset (κ × κ)).card + 1
  have hS_pow : S ^ N = 0 := hS_eq ▸ sum_pow_card_succ_eq_zero Finset.univ x hx_sq hx_comm
  let _ := t
  let _ := ht
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have htsum : (∑' n : ℕ, (n !⁻¹ : ℂ) • S ^ n) =
      ∑ n ∈ Finset.range N, (algebraMap ℚ ℂ ((n ! : ℚ)⁻¹)) • S ^ n := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [pow_eq_zero_of_le hn hS_pow, smul_zero]
  change (∑' n : ℕ, (n !⁻¹ : ℂ) • S ^ n) = _
  rw [htsum, ← nilpotentExp_eq_sum (R := ℂ) hS_pow]
  exact nilpotentExp_neg_sum_grassmann b A (hinner := hinner) (houter := houter)

/-- **Complex exponential Berezin determinant identity**: over `ℂ` equipped with any
topological ring topology on `ExteriorAlgebra ℂ V`, the paired Berezin integral of
`NormedSpace.exp (-∑ i, ∑ j, A i j • (grassmannConjGen b i * grassmannGen b j))` equals `A.det`. -/
theorem berezinPairInt_exp_neg_sum_eq_det
    (t : TopologicalSpace (ExteriorAlgebra ℂ V))
    (ht : @IsTopologicalRing (ExteriorAlgebra ℂ V) t _) [Fintype κ] [DecidableEq κ]
    (b : Module.Basis (κ ⊕ κ) ℂ V) (A : Matrix κ κ ℂ) :
    berezinPairInt b
      (@NormedSpace.exp (ExteriorAlgebra ℂ V) _ t ht
        (-(∑ i : κ, ∑ j : κ, A i j • (grassmannConjGen b i * grassmannGen b j)))) = A.det := by
  have hinner : ∀ i : κ, (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun j₁ j₂ ↦
      Commute (1 - A i j₁ • (grassmannConjGen b i * grassmannGen b j₁))
        (1 - A i j₂ • (grassmannConjGen b i * grassmannGen b j₂)) :=
    fun i j₁ _ j₂ _ _ ↦ commute_of_mem_center
      (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.smul_mem _ (grassmannConjGen_mul_grassmannGen_mem_center b i j₁) _)) _
  have houter : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i₁ i₂ ↦
      Commute
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₁ j • (grassmannConjGen b i₁ * grassmannGen b j)) (hinner i₁))
        (Finset.univ.noncommProd
          (fun j ↦ 1 - A i₂ j • (grassmannConjGen b i₂ * grassmannGen b j)) (hinner i₂)) :=
    fun i₁ _ i₂ _ _ ↦ commute_of_mem_center (noncommProd_mem_center Finset.univ _
      (fun j _ ↦ Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.smul_mem _ (grassmannConjGen_mul_grassmannGen_mem_center b i₁ j) _)) _) _
  rw [exp_neg_sum_grassmann_eq_prod_one_sub t ht b A (hinner := hinner) (houter := houter),
    berezinPairInt_prod_one_sub_eq_det b A]

end ComplexDeterminant

end ExteriorAlgebra
