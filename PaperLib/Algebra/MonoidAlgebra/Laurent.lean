module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.MonoidAlgebra.Units

import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Multivariate Laurent Polynomial Algebras, Monomial Units, and Automorphism Groups

Given a commutative ring `R` and a finite index type `ι`, the multivariate Laurent polynomial
algebra `R[x_i^{\pm 1} \mid i \in \iota]` is modeled canonically as `AddMonoidAlgebra R (ι → ℤ)`:

1. **Two unique sums and unit classification** (`AddMonoidAlgebra.instTwoUniqueSumsFunInt`,
   `AddMonoidAlgebra.laurentX`, `AddMonoidAlgebra.laurentUnit`, `AddMonoidAlgebra.laurentXUnit`,
   `AddMonoidAlgebra.laurent_isUnit_iff_exists_smul_single`,
   `AddMonoidAlgebra.laurentUnitsEquiv`): via `Finsupp.equivFunOnFinite`, any finite product
   `ι → ℤ` has `TwoUniqueSums`, so over an integral domain `R` every unit of
   `AddMonoidAlgebra R (ι → ℤ)` is a scalar multiple `c • single α 1` (`c ∈ Rˣ`, `α : ι → ℤ`),
   identifying `(AddMonoidAlgebra R (ι → ℤ))ˣ ≃* Rˣ × Multiplicative (ι → ℤ)`.
2. **Monomial–matrix automorphisms** (`AddMonoidAlgebra.pullbackScale`,
   `AddMonoidAlgebra.laurentAut`, `AddMonoidAlgebra.laurentAut_mul`,
   `AddMonoidAlgebra.laurentAut_symm`, `AddMonoidAlgebra.laurentAut_injective`): for `λ : ι → Rˣ`
   and `M ∈ GL ι ℤ`, `laurentAut λ M` is the `R`-algebra automorphism sending `x_i` to
   `λ_i • x^{M e_i}` and `x^α` to `(∏ i, λ_i^{α_i}) • x^{M α}`, with explicit composition and
   inversion laws.
3. **Semidirect product classification** (`AddMonoidAlgebra.laurentAutAction`,
   `AddMonoidAlgebra.semidirectToLaurentAut`, `AddMonoidAlgebra.existsUnique_laurentAut`,
   `AddMonoidAlgebra.laurentAutMulEquivSemidirect`, `AddMonoidAlgebra.laurentAutMatrixHom`,
   `AddMonoidAlgebra.laurentAutScale`): over any integral domain `R`,
   `(ι → Rˣ) ⋊[laurentAutAction R ι] GL ι ℤ ≃* (AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] ...)` with
   explicit matrix and scaling projections.
4. **Domain-authentic witnesses** on `AddMonoidAlgebra ℚ (Fin 2 → ℤ)`.

## Main declarations

- `AddMonoidAlgebra.instTwoUniqueSumsFunInt`, `AddMonoidAlgebra.laurentX`,
  `AddMonoidAlgebra.laurentUnit`, `AddMonoidAlgebra.laurentXUnit`,
  `AddMonoidAlgebra.laurentUnitsEquiv`, `AddMonoidAlgebra.laurent_isUnit_iff_exists_smul_single`:
  generators, monomial units, and unit group classification.
- `AddMonoidAlgebra.scalePow`, `AddMonoidAlgebra.pullbackScale`, `AddMonoidAlgebra.laurentAutHom`,
  `AddMonoidAlgebra.laurentAut`, `AddMonoidAlgebra.laurentAut_mul`,
  `AddMonoidAlgebra.laurentAut_symm`, `AddMonoidAlgebra.laurentAut_injective`:
  monomial–matrix automorphisms and their algebraic calculus.
- `AddMonoidAlgebra.laurentAutAction`, `AddMonoidAlgebra.semidirectToLaurentAut`,
  `AddMonoidAlgebra.existsUnique_laurentAut`, `AddMonoidAlgebra.laurentAutMulEquivSemidirect`,
  `AddMonoidAlgebra.laurentAutMatrixHom`, `AddMonoidAlgebra.laurentAutScale`:
  semidirect product decomposition of `Aut_R(R[ι → ℤ])` over an integral domain.

## References

* Anderson Porto, Marcelo Veloso, *On the Isotropy Groups of Locally Finite Derivations of
  Laurent Polynomial Algebras*, arXiv:2610.12777 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace AddMonoidAlgebra

/-! ### 1. Two unique sums, coordinate variables, and monomial units -/

section TwoUniqueSums

/-- Every finitely indexed lattice `ι → ℤ` has the two-unique-sums property. -/
scoped instance instTwoUniqueSumsFunInt {ι : Type*} [Finite ι] : TwoUniqueSums (ι → ℤ) :=
  let φ : (ι → ℤ) →ₙ+ (ι →₀ ℤ) :=
    { toFun := Finsupp.equivFunOnFinite.symm
      map_add' := fun _ _ ↦ by ext i; rfl }
  TwoUniqueSums.of_injective_addHom φ
    (show Function.Injective φ from Finsupp.equivFunOnFinite.symm.injective) inferInstance

end TwoUniqueSums

section GeneratorsAndUnits

variable (R : Type*) {ι : Type*} [CommRing R]

/-- The `i`-th coordinate variable `x_i = x^{e_i}` in `AddMonoidAlgebra R (ι → ℤ)`. -/
noncomputable def laurentX [DecidableEq ι] (i : ι) : AddMonoidAlgebra R (ι → ℤ) :=
  single (Pi.single i 1) 1

/-- Definitional unfolding of `AddMonoidAlgebra.laurentX`. -/
theorem laurentX_def [DecidableEq ι] (i : ι) :
    laurentX R i = single (Pi.single i (1 : ℤ)) (1 : R) := rfl

/-- The monomial `x^α` bundled as a unit of `AddMonoidAlgebra R (ι → ℤ)`. -/
noncomputable def laurentUnit (α : ι → ℤ) : (AddMonoidAlgebra R (ι → ℤ))ˣ where
  val := single α 1
  inv := single (-α) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, mul_one, one_def]
  inv_val := by rw [single_mul_single, neg_add_cancel, mul_one, one_def]

/-- Definitional unfolding of `AddMonoidAlgebra.laurentUnit`. -/
theorem laurentUnit_def (α : ι → ℤ) :
    (laurentUnit R α : AddMonoidAlgebra R (ι → ℤ)) = single α 1 := rfl

@[simp, grind =]
theorem coe_laurentUnit (α : ι → ℤ) :
    ((laurentUnit R α : (AddMonoidAlgebra R (ι → ℤ))ˣ) : AddMonoidAlgebra R (ι → ℤ)) =
      single α 1 := rfl

@[simp]
theorem laurentUnit_zero : laurentUnit R (0 : ι → ℤ) = 1 :=
  Units.ext rfl

@[simp]
theorem laurentUnit_add (α β : ι → ℤ) :
    laurentUnit R (α + β) = laurentUnit R α * laurentUnit R β :=
  Units.ext (by simp [single_mul_single])

@[simp]
theorem laurentUnit_neg (α : ι → ℤ) : laurentUnit R (-α) = (laurentUnit R α)⁻¹ :=
  Units.ext rfl

/-- Raising a Laurent monomial unit to an integer power multiplies its exponent vector. -/
theorem laurentUnit_zpow (α : ι → ℤ) (m : ℤ) :
    laurentUnit R α ^ m = laurentUnit R (m • α) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih, ← laurentUnit_add, add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub_one, ih, ← laurentUnit_neg, ← laurentUnit_add, sub_smul, one_smul, sub_eq_add_neg]

/-- The `i`-th coordinate variable `x_i` bundled as a unit of `AddMonoidAlgebra R (ι → ℤ)`. -/
noncomputable def laurentXUnit [DecidableEq ι] (i : ι) : (AddMonoidAlgebra R (ι → ℤ))ˣ :=
  laurentUnit R (Pi.single i 1)

/-- Definitional unfolding of `AddMonoidAlgebra.laurentXUnit`. -/
theorem laurentXUnit_def [DecidableEq ι] (i : ι) :
    laurentXUnit R i = laurentUnit R (Pi.single i 1) := rfl

@[simp, grind =]
theorem coe_laurentXUnit [DecidableEq ι] (i : ι) :
    ((laurentXUnit R i : (AddMonoidAlgebra R (ι → ℤ))ˣ) : AddMonoidAlgebra R (ι → ℤ)) =
      laurentX R i := rfl

/-- Factorization of any Laurent monomial `x^α` as a product of integer powers `∏ i, x_i^{α_i}`. -/
theorem laurentUnit_eq_prod_zpow [Fintype ι] [DecidableEq ι] (α : ι → ℤ) :
    laurentUnit R α = ∏ i : ι, laurentXUnit R i ^ α i := by
  have hpi : α = ∑ i : ι, α i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hprod : (∏ i : ι, laurentXUnit R i ^ α i) =
      laurentUnit R (∑ i : ι, α i • Pi.single i (1 : ℤ)) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, laurentXUnit_def, laurentUnit_zpow,
        laurentUnit_add]
  rw [hprod, ← hpi]

/-- Factorization of `single α 1` as a product of unit powers `∏ i, (laurentXUnit R i) ^ α i`. -/
theorem single_one_eq_prod_zpow [Fintype ι] [DecidableEq ι] (α : ι → ℤ) :
    single α (1 : R) = ((∏ i : ι, laurentXUnit R i ^ α i : (AddMonoidAlgebra R (ι → ℤ))ˣ) :
      AddMonoidAlgebra R (ι → ℤ)) := by
  rw [← laurentUnit_eq_prod_zpow, coe_laurentUnit]

private theorem smul_laurentUnit_val (c : Rˣ) (α : ι → ℤ) :
    ((Units.map (Algebra.ofId R (AddMonoidAlgebra R (ι → ℤ))).toMonoidHom c *
        laurentUnit R α : (AddMonoidAlgebra R (ι → ℤ))ˣ) : AddMonoidAlgebra R (ι → ℤ)) =
      (c : R) • single α 1 := by
  rw [Units.val_mul, Units.coe_map, coe_laurentUnit]
  change algebraMap R (AddMonoidAlgebra R (ι → ℤ)) (c : R) * single α 1 = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

section DomainUnits

variable [IsDomain R] [Finite ι]

/-- Over an integral domain `R` and finite index set `ι`, every unit of
`AddMonoidAlgebra R (ι → ℤ)` is a scalar unit multiple of a Laurent monomial. -/
theorem laurent_isUnit_iff_exists_smul_single (f : AddMonoidAlgebra R (ι → ℤ)) :
    IsUnit f ↔ ∃ (c : Rˣ) (α : ι → ℤ), f = (c : R) • single α 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨c, α, hf⟩ ↦
    ⟨Units.map (Algebra.ofId R (AddMonoidAlgebra R (ι → ℤ))).toMonoidHom c * laurentUnit R α,
      (smul_laurentUnit_val R c α).trans hf.symm⟩⟩
  let p := AddMonoidAlgebra.unitsEquiv u
  exact ⟨p.1, (p.2.toAdd : ι → ℤ), by
    rw [← hu, AddMonoidAlgebra.val_eq_single_unitsEquiv u, smul_single, smul_eq_mul, mul_one]⟩

/-- Multiplicative isomorphism identifying the unit group of `AddMonoidAlgebra R (ι → ℤ)` with
`Rˣ × Multiplicative (ι → ℤ)` over an integral domain `R` and finite `ι`. -/
noncomputable def laurentUnitsEquiv :
    (AddMonoidAlgebra R (ι → ℤ))ˣ ≃* Rˣ × Multiplicative (ι → ℤ) where
  toFun u :=
    ((AddMonoidAlgebra.unitsEquiv u).1,
      Multiplicative.ofAdd ((AddMonoidAlgebra.unitsEquiv u).2.toAdd : ι → ℤ))
  invFun p := AddMonoidAlgebra.unitsSingle
    (p.1, Multiplicative.ofAdd ⟨p.2.toAdd, -p.2.toAdd, add_neg_cancel _, neg_add_cancel _⟩)
  left_inv u := by
    conv_rhs => rw [← AddMonoidAlgebra.unitsSingle_unitsEquiv u]
    exact congrArg AddMonoidAlgebra.unitsSingle
      (Prod.ext rfl (congrArg Multiplicative.ofAdd (AddUnits.ext rfl)))
  right_inv p := by simp
  map_mul' u v := by simp [map_mul, AddUnits.val_add]

@[simp]
theorem laurentUnitsEquiv_symm_apply (c : Rˣ) (α : ι → ℤ) :
    ((laurentUnitsEquiv R (ι := ι)).symm (c, Multiplicative.ofAdd α) :
        AddMonoidAlgebra R (ι → ℤ)) =
      (c : R) • single α 1 := by
  change (AddMonoidAlgebra.unitsSingle (R := R) (M := ι → ℤ)
      (c, Multiplicative.ofAdd ⟨α, -α, add_neg_cancel _, neg_add_cancel _⟩) :
      AddMonoidAlgebra R (ι → ℤ)) = (c : R) • single α 1
  simp [smul_single]

end DomainUnits

end GeneratorsAndUnits

/-! ### 2. Monomial–matrix automorphisms and their algebra -/

section MonomialAutomorphisms

variable {R ι : Type*} [CommRing R]

private theorem laurentAlgHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ ψ : AddMonoidAlgebra R (ι → ℤ) →ₐ[R] A}
    (h : ∀ α : ι → ℤ, φ (single α 1) = ψ (single α 1)) : φ = ψ := by
  rw [lift_unique' φ, lift_unique' ψ]
  congr 1; apply MonoidHom.ext; intro p; exact h p.toAdd

section FintypeScale

variable [Fintype ι]

/-- Evaluation of a scaling tuple `λ : ι → Rˣ` at an exponent vector `α : ι → ℤ`, namely
`∏ i, λ_i^{α_i}`. -/
def scalePow (scale : ι → Rˣ) (α : ι → ℤ) : Rˣ :=
  ∏ i : ι, scale i ^ α i

/-- Definitional unfolding of `AddMonoidAlgebra.scalePow`. -/
theorem scalePow_def (scale : ι → Rˣ) (α : ι → ℤ) :
    scalePow scale α = ∏ i : ι, scale i ^ α i := rfl

@[simp, grind =]
theorem scalePow_zero (scale : ι → Rˣ) : scalePow scale 0 = 1 := by
  simp [scalePow]

@[simp, grind =]
theorem scalePow_add (scale : ι → Rˣ) (α β : ι → ℤ) :
    scalePow scale (α + β) = scalePow scale α * scalePow scale β := by
  simp [scalePow, zpow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem scalePow_one (α : ι → ℤ) : scalePow (1 : ι → Rˣ) α = 1 := by
  simp [scalePow]

@[simp]
theorem scalePow_pi_single [DecidableEq ι] (scale : ι → Rˣ) (i : ι) :
    scalePow scale (Pi.single i 1) = scale i := by
  simp [scalePow, Pi.single_apply]

/-- Pullback of a scaling tuple `λ : ι → Rˣ` along an integer matrix `M`, defined by
`(pullbackScale M λ)_i = ∏_j λ_j^{M_{ji}}`. -/
def pullbackScale (M : Matrix ι ι ℤ) (scale : ι → Rˣ) : ι → Rˣ :=
  fun i ↦ ∏ j : ι, scale j ^ M j i

/-- Definitional unfolding of `AddMonoidAlgebra.pullbackScale`. -/
theorem pullbackScale_def (M : Matrix ι ι ℤ) (scale : ι → Rˣ) (i : ι) :
    pullbackScale M scale i = ∏ j : ι, scale j ^ M j i := rfl

@[simp, grind =]
theorem pullbackScale_one [DecidableEq ι] (scale : ι → Rˣ) : pullbackScale 1 scale = scale := by
  ext i
  change (∏ j : ι, scale j ^ (1 : Matrix ι ι ℤ) j i : Rˣ).val = (scale i : R)
  simp [Matrix.one_apply, Finset.prod_ite_eq']

@[simp]
theorem pullbackScale_scale_one (M : Matrix ι ι ℤ) :
    pullbackScale M (1 : ι → Rˣ) = 1 := by
  ext i; simp [pullbackScale]

private lemma group_zpow_sum {G κ : Type*} [CommGroup G] (s : Finset κ) (a : G) (f : κ → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- Pullback of scalings is contravariantly multiplicative in the integer matrix. -/
theorem pullbackScale_mul (M N : Matrix ι ι ℤ) (scale : ι → Rˣ) :
    pullbackScale M (pullbackScale N scale) = pullbackScale (N * M) scale := by
  ext i
  simp only [pullbackScale_def]
  have h : (∏ j : ι, (∏ r : ι, scale r ^ N r j) ^ M j i) =
      ∏ r : ι, scale r ^ (∑ j : ι, N r j * M j i) := by
    simp_rw [← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun r _ ↦ (group_zpow_sum Finset.univ (scale r) _).symm
  rw [h]
  refine congrArg (fun k ↦ ((k : Rˣ) : R)) (Finset.prod_congr rfl fun r _ ↦ ?_)
  rw [Matrix.mul_apply]

/-- Pullback of scalings commutes with pointwise multiplication of scaling tuples. -/
theorem pullbackScale_mul_right (M : Matrix ι ι ℤ) (scale₁ scale₂ : ι → Rˣ) :
    pullbackScale M (scale₁ * scale₂) = pullbackScale M scale₁ * pullbackScale M scale₂ := by
  ext i; simp [pullbackScale, mul_zpow, Finset.prod_mul_distrib]

/-- Evaluating a scaling tuple at `M *ᵥ α` agrees with evaluating its `M`-pullback at `α`. -/
theorem scalePow_mulVec (scale : ι → Rˣ) (M : Matrix ι ι ℤ) (α : ι → ℤ) :
    scalePow scale (M *ᵥ α) = scalePow (pullbackScale M scale) α := by
  simp only [scalePow, pullbackScale, Matrix.mulVec, dotProduct]
  have h : (∏ j : ι, scale j ^ ∑ i : ι, M j i * α i) =
      ∏ i : ι, (∏ j : ι, scale j ^ M j i) ^ α i := by
    simp_rw [group_zpow_sum Finset.univ, zpow_mul, ← Finset.prod_zpow]
    exact Finset.prod_comm
  exact h

/-- Combined scaling evaluation governing composition of monomial–matrix endomorphisms. -/
theorem scalePow_mul_eq_pullbackScale (scale₁ scale₂ : ι → Rˣ) (M : Matrix ι ι ℤ) (α : ι → ℤ) :
    scalePow scale₂ α * scalePow scale₁ (M *ᵥ α) =
      scalePow (scale₂ * pullbackScale M scale₁) α := by
  rw [scalePow_mulVec]
  simp [scalePow, mul_zpow, Finset.prod_mul_distrib]

/-- `R`-algebra endomorphism of `AddMonoidAlgebra R (ι → ℤ)` determined by unit scalings
`scale : ι → Rˣ` and an integer matrix `M`, sending `x^α` to `(scalePow scale α) • x^{M α}`. -/
noncomputable def laurentAutHom (scale : ι → Rˣ) (M : Matrix ι ι ℤ) :
    AddMonoidAlgebra R (ι → ℤ) →ₐ[R] AddMonoidAlgebra R (ι → ℤ) :=
  lift R (AddMonoidAlgebra R (ι → ℤ)) (ι → ℤ)
    ⟨⟨fun p ↦ ((scalePow scale p.toAdd : Rˣ) : R) • single (M *ᵥ p.toAdd) 1, by
      change ((scalePow scale 0 : Rˣ) : R) • single (M *ᵥ (0 : ι → ℤ)) 1 = 1
      simp [one_def]⟩,
      fun p q ↦ by
        change ((scalePow scale (p.toAdd + q.toAdd) : Rˣ) : R) •
            single (M *ᵥ (p.toAdd + q.toAdd)) 1 =
          (((scalePow scale p.toAdd : Rˣ) : R) • single (M *ᵥ p.toAdd) 1) *
            (((scalePow scale q.toAdd : Rˣ) : R) • single (M *ᵥ q.toAdd) 1)
        rw [smul_mul_smul_comm, single_mul_single, scalePow_add, Units.val_mul,
          Matrix.mulVec_add, mul_one]⟩

@[simp]
theorem laurentAutHom_single (scale : ι → Rˣ) (M : Matrix ι ι ℤ) (α : ι → ℤ) (c : R) :
    laurentAutHom scale M (single α c) = (c * (scalePow scale α : R)) • single (M *ᵥ α) 1 := by
  dsimp only [laurentAutHom]
  rw [lift_single]
  change c • (((scalePow scale α : Rˣ) : R) • single (M *ᵥ α) 1) = _
  rw [smul_smul]

theorem laurentAutHom_single_one (scale : ι → Rˣ) (M : Matrix ι ι ℤ) (α : ι → ℤ) :
    laurentAutHom scale M (single α 1) = (scalePow scale α : R) • single (M *ᵥ α) 1 := by
  simp

private theorem laurentAutHom_comp (scale₁ scale₂ : ι → Rˣ) (M₁ M₂ : Matrix ι ι ℤ) :
    (laurentAutHom scale₁ M₁).comp (laurentAutHom scale₂ M₂) =
      laurentAutHom (scale₂ * pullbackScale M₂ scale₁) (M₁ * M₂) := by
  apply laurentAlgHom_ext; intro α
  rw [AlgHom.comp_apply, laurentAutHom_single_one, map_smul, laurentAutHom_single_one,
    smul_smul, laurentAutHom_single_one, Matrix.mulVec_mulVec, ← Units.val_mul,
    scalePow_mul_eq_pullbackScale]

private theorem laurentAutHom_id [DecidableEq ι] :
    laurentAutHom (1 : ι → Rˣ) (1 : Matrix ι ι ℤ) = AlgHom.id R (AddMonoidAlgebra R (ι → ℤ)) := by
  apply laurentAlgHom_ext; intro α
  simp

end FintypeScale

section GLAut

variable [Fintype ι] [DecidableEq ι]

/-- The `R`-algebra automorphism of `AddMonoidAlgebra R (ι → ℤ)` induced by unit scalings
`scale : ι → Rˣ` and a unimodular integer matrix `M ∈ GL ι ℤ`, sending
`x_i ↦ (scale i : R) • x^{M e_i}`. -/
noncomputable def laurentAut (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ) :=
  AlgEquiv.ofAlgHom (laurentAutHom scale M.val)
    (laurentAutHom (pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale⁻¹)
      (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val)
    (by
      rw [laurentAutHom_comp,
        show pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale⁻¹ *
            pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale = 1 by
          rw [← pullbackScale_mul_right, inv_mul_cancel, pullbackScale_scale_one],
        show M.val * (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val = 1 from M.mul_inv,
        laurentAutHom_id])
    (by
      rw [laurentAutHom_comp, pullbackScale_mul,
        show (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val * M.val = 1 from M.inv_mul,
        pullbackScale_one, mul_inv_cancel, laurentAutHom_id])

@[simp, grind =]
theorem laurentAut_single (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ)
    (α : ι → ℤ) (c : R) :
    laurentAut scale M (single α c) =
      (c * (scalePow scale α : R)) • single (M.val *ᵥ α) 1 :=
  laurentAutHom_single scale M.val α c

@[simp, grind =]
theorem laurentAut_laurentX (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) (i : ι) :
    laurentAut scale M (laurentX R i) = (scale i : R) • single (M.val.col i) 1 := by
  rw [laurentX_def, laurentAut_single, one_mul, scalePow_pi_single, Matrix.mulVec_single_one]

@[simp]
theorem laurentAut_one :
    laurentAut (1 : ι → Rˣ) (1 : Matrix.GeneralLinearGroup ι ℤ) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective laurentAutHom_id

/-- Composition law for `AddMonoidAlgebra.laurentAut`. -/
theorem laurentAut_mul (scale₁ scale₂ : ι → Rˣ) (M₁ M₂ : Matrix.GeneralLinearGroup ι ℤ) :
    laurentAut scale₁ M₁ * laurentAut scale₂ M₂ =
      laurentAut (scale₂ * pullbackScale M₂.val scale₁) (M₁ * M₂) :=
  AlgEquiv.coe_toAlgHom_injective (laurentAutHom_comp scale₁ scale₂ M₁.val M₂.val)

/-- Inverse formula for `AddMonoidAlgebra.laurentAut`. -/
@[simp]
theorem laurentAut_symm (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    (laurentAut scale M).symm =
      laurentAut (pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale⁻¹) M⁻¹ :=
  AlgEquiv.coe_toAlgHom_injective rfl

/-- Over a nontrivial commutative ring `R`, `AddMonoidAlgebra.laurentAut` is injective in
`(scale, M)`. -/
theorem laurentAut_injective [Nontrivial R] {scale₁ scale₂ : ι → Rˣ}
    {M₁ M₂ : Matrix.GeneralLinearGroup ι ℤ}
    (h : laurentAut (R := R) scale₁ M₁ = laurentAut scale₂ M₂) :
    scale₁ = scale₂ ∧ M₁ = M₂ := by
  have hcol : ∀ i : ι, scale₁ i = scale₂ i ∧ M₁.val.col i = M₂.val.col i := fun i ↦ by
    have hx := congrArg (fun φ : AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ) ↦
      φ (laurentX R i)) h
    simp only [laurentAut_laurentX, smul_single, smul_eq_mul, mul_one] at hx
    obtain ⟨hm, hc⟩ := (single_inj.mp hx).resolve_right (fun hc ↦ (scale₁ i).ne_zero hc.1)
    exact ⟨Units.ext hc, hm⟩
  refine ⟨funext fun i ↦ (hcol i).1, Matrix.GeneralLinearGroup.ext fun r c ↦ ?_⟩
  exact congrFun (hcol c).2 r

end GLAut

end MonomialAutomorphisms

/-! ### 3. Semidirect product classification of `Aut_R(R[ι → ℤ])` -/

section SemidirectClassification

variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Left conjugation action `GL ι ℤ →* MulAut (ι → Rˣ)` sending `M` to
`λ ↦ pullbackScale (M⁻¹).val λ`, so `(M • λ)_i = ∏_j λ_j^{(M⁻¹)_{ji}}`. -/
def laurentAutAction : Matrix.GeneralLinearGroup ι ℤ →* MulAut (ι → Rˣ) where
  toFun M :=
    { toFun := pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val
      invFun := pullbackScale M.val
      left_inv := fun scale ↦ by
        rw [pullbackScale_mul, M.inv_mul, pullbackScale_one]
      right_inv := fun scale ↦ by
        rw [pullbackScale_mul, M.mul_inv, pullbackScale_one]
      map_mul' := fun s₁ s₂ ↦ pullbackScale_mul_right _ s₁ s₂ }
  map_one' := by
    ext M : 1; simp [pullbackScale_one]
  map_mul' M₁ M₂ := by
    ext scale i : 2
    change pullbackScale ((M₁ * M₂)⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale i =
      pullbackScale (M₁⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val
        (pullbackScale (M₂⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale) i
    rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, pullbackScale_mul]

@[simp, grind =]
theorem laurentAutAction_apply (M : Matrix.GeneralLinearGroup ι ℤ) (scale : ι → Rˣ) :
    laurentAutAction R ι M scale = pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale :=
  rfl

/-- Canonical group homomorphism `(ι → Rˣ) ⋊[laurentAutAction R ι] GL ι ℤ →* Aut_R(R[ι → ℤ])`
sending `(scale, M)` to `laurentAut scale 1 * laurentAut 1 M`. -/
noncomputable def semidirectToLaurentAut :
    (ι → Rˣ) ⋊[laurentAutAction R ι] Matrix.GeneralLinearGroup ι ℤ →*
      (AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) :=
  SemidirectProduct.lift
    ⟨⟨fun scale ↦ laurentAut scale 1, laurentAut_one⟩, fun s₁ s₂ ↦ by
      rw [laurentAut_mul, one_mul, Matrix.GeneralLinearGroup.coe_one, pullbackScale_one,
        mul_comm]⟩
    ⟨⟨fun M ↦ laurentAut 1 M, laurentAut_one⟩, fun M₁ M₂ ↦ by
      rw [laurentAut_mul, pullbackScale_scale_one, mul_one]⟩
    (fun M ↦ by
      ext scale : 1
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, MulAut.conj_apply,
        MulEquiv.coe_toMonoidHom, laurentAutAction_apply]
      symm
      change (laurentAut 1 M * laurentAut scale 1) * (laurentAut 1 M)⁻¹ =
        laurentAut (pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale) 1
      have hinv : (laurentAut (R := R) (1 : ι → Rˣ) M)⁻¹ = laurentAut 1 M⁻¹ := by
        change (laurentAut (R := R) 1 M).symm = _
        rw [laurentAut_symm, inv_one, pullbackScale_scale_one]
      rw [hinv, laurentAut_mul, laurentAut_mul]
      simp [pullbackScale_scale_one])

theorem semidirectToLaurentAut_apply (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    semidirectToLaurentAut R ι ⟨scale, M⟩ = laurentAut (pullbackScale M.val scale) M := by
  change laurentAut scale 1 * laurentAut 1 M = _
  rw [laurentAut_mul, one_mul]
  congr 1; ext i; simp

theorem semidirectToLaurentAut_apply_symm_scale (scale : ι → Rˣ)
    (M : Matrix.GeneralLinearGroup ι ℤ) :
    semidirectToLaurentAut R ι ⟨pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale, M⟩ =
      laurentAut scale M := by
  rw [semidirectToLaurentAut_apply, pullbackScale_mul, M.inv_mul, pullbackScale_one]

/-- Injectivity of `semidirectToLaurentAut` over any nontrivial commutative ring. -/
theorem semidirectToLaurentAut_injective [Nontrivial R] :
    Function.Injective (semidirectToLaurentAut R ι) := by
  rintro ⟨s₁, M₁⟩ ⟨s₂, M₂⟩ h
  rw [semidirectToLaurentAut_apply, semidirectToLaurentAut_apply] at h
  obtain ⟨hs, rfl⟩ := laurentAut_injective h
  have hs' := congrArg (pullbackScale (M₁⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val) hs
  simp only [pullbackScale_mul, M₁.mul_inv, pullbackScale_one] at hs'
  rw [hs']

section DomainClassification

variable [IsDomain R]

/-- Over an integral domain `R` and finite index set `ι`, every `R`-algebra automorphism of
`AddMonoidAlgebra R (ι → ℤ)` has the monomial–matrix form `laurentAut scale M` for a unique pair
`(scale, M) : (ι → Rˣ) × GL ι ℤ`. -/
theorem existsUnique_laurentAut
    (φ : AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) :
    ∃! p : (ι → Rˣ) × Matrix.GeneralLinearGroup ι ℤ, φ = laurentAut p.1 p.2 := by
  have hx : ∀ i : ι, ∃ (c : Rˣ) (m : ι → ℤ), φ (laurentX R i) = (c : R) • single m 1 := fun i ↦
    (laurent_isUnit_iff_exists_smul_single R _).mp
      ((Units.map (φ : AddMonoidAlgebra R (ι → ℤ) →* AddMonoidAlgebra R (ι → ℤ))
        (laurentXUnit R i)).isUnit)
  have hx' : ∀ i : ι, ∃ (c' : Rˣ) (m' : ι → ℤ),
      φ.symm (laurentX R i) = (c' : R) • single m' 1 := fun i ↦
    (laurent_isUnit_iff_exists_smul_single R _).mp
      ((Units.map (φ.symm : AddMonoidAlgebra R (ι → ℤ) →* AddMonoidAlgebra R (ι → ℤ))
        (laurentXUnit R i)).isUnit)
  choose scale m hm using hx
  choose scale' m' hm' using hx'
  let M : Matrix ι ι ℤ := Matrix.of fun r i ↦ m i r
  let M' : Matrix ι ι ℤ := Matrix.of fun r j ↦ m' j r
  have hunit (ψ : AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ))
      (s : ι → Rˣ) (col : ι → ι → ℤ)
      (hcol : ∀ i : ι, ψ (laurentX R i) = (s i : R) • single (col i) 1) (α : ι → ℤ) :
      ψ (single α 1) =
        (scalePow s α : R) • single ((Matrix.of fun r i ↦ col i r) *ᵥ α) 1 := by
    let ψMon : AddMonoidAlgebra R (ι → ℤ) →* AddMonoidAlgebra R (ι → ℤ) := ψ
    have hmap : ∀ i : ι, Units.map ψMon (laurentXUnit R i) =
        Units.map (Algebra.ofId R (AddMonoidAlgebra R (ι → ℤ))).toMonoidHom (s i) *
          laurentUnit R (col i) := fun i ↦
      Units.ext ((hcol i).trans (smul_laurentUnit_val R (s i) (col i)).symm)
    have hprod_unit : (∏ i : ι, laurentUnit R (α i • col i)) =
        laurentUnit R ((Matrix.of fun r i ↦ col i r) *ᵥ α) := by
      have hexp : ∑ i : ι, α i • col i = (Matrix.of fun r i ↦ col i r) *ᵥ α := by
        ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [← hexp]
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, laurentUnit_add]
    calc
      ψ (single α 1)
        = (Units.map ψMon (∏ i : ι, laurentXUnit R i ^ α i) :
            AddMonoidAlgebra R (ι → ℤ)) := by
            rw [← laurentUnit_eq_prod_zpow, Units.coe_map, coe_laurentUnit]; rfl
      _ = ((∏ i : ι,
              (Units.map (Algebra.ofId R (AddMonoidAlgebra R (ι → ℤ))).toMonoidHom (s i) ^ α i *
                laurentUnit R (α i • col i)) : (AddMonoidAlgebra R (ι → ℤ))ˣ) :
            AddMonoidAlgebra R (ι → ℤ)) := by
            rw [map_prod]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [map_zpow, hmap, mul_zpow, laurentUnit_zpow]
      _ = ((Units.map (Algebra.ofId R (AddMonoidAlgebra R (ι → ℤ))).toMonoidHom
              (∏ i : ι, s i ^ α i) *
            laurentUnit R ((Matrix.of fun r i ↦ col i r) *ᵥ α) :
              (AddMonoidAlgebra R (ι → ℤ))ˣ) : AddMonoidAlgebra R (ι → ℤ)) := by
            rw [Finset.prod_mul_distrib, hprod_unit]
            congr 2
            simp only [map_prod, map_zpow]
      _ = (scalePow s α : R) • single ((Matrix.of fun r i ↦ col i r) *ᵥ α) 1 := by
            rw [smul_laurentUnit_val, scalePow_def]
  have hMM' : M * M' = 1 := by
    ext r j
    have heq := congrArg φ (hm' j)
    rw [show φ (φ.symm (laurentX R j)) = laurentX R j from φ.apply_symm_apply _,
      laurentX_def, map_smul, hunit φ scale m hm (m' j), smul_smul, smul_single, smul_eq_mul,
      mul_one] at heq
    obtain ⟨hvec, _⟩ := (single_inj.mp heq.symm).resolve_right
      (fun hc ↦ ((scale' j * scalePow scale (m' j) : Rˣ) : Rˣ).ne_zero hc.1)
    have hcol_eq : (M * M') r j = ((Matrix.of fun r i ↦ m i r) *ᵥ m' j) r := by
      simp [M, M', Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol_eq, congrFun hvec r, Pi.single_apply, Matrix.one_apply]
  have hM'M : M' * M = 1 := by
    ext r i
    have heq := congrArg φ.symm (hm i)
    rw [show φ.symm (φ (laurentX R i)) = laurentX R i from φ.symm_apply_apply _,
      laurentX_def, map_smul, hunit φ.symm scale' m' hm' (m i), smul_smul, smul_single, smul_eq_mul,
      mul_one] at heq
    obtain ⟨hvec, _⟩ := (single_inj.mp heq.symm).resolve_right
      (fun hc ↦ ((scale i * scalePow scale' (m i) : Rˣ) : Rˣ).ne_zero hc.1)
    have hcol_eq : (M' * M) r i = ((Matrix.of fun r i ↦ m' i r) *ᵥ m i) r := by
      simp [M, M', Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol_eq, congrFun hvec r, Pi.single_apply, Matrix.one_apply]
  let MGL : Matrix.GeneralLinearGroup ι ℤ := ⟨M, M', hMM', hM'M⟩
  have hφ : φ = laurentAut scale MGL := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply laurentAlgHom_ext
    intro α
    change φ (single α 1) = laurentAut scale MGL (single α 1)
    rw [hunit φ scale m hm α, laurentAut_single, one_mul]
  refine ⟨(scale, MGL), hφ, fun ⟨s', M''⟩ h' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := laurentAut_injective (h'.symm.trans hφ)
  rfl

/-- Surjectivity of `semidirectToLaurentAut` over any integral domain. -/
theorem semidirectToLaurentAut_surjective :
    Function.Surjective (semidirectToLaurentAut R ι) := by
  intro φ
  obtain ⟨⟨scale, M⟩, rfl, -⟩ := existsUnique_laurentAut R ι φ
  exact ⟨⟨pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale, M⟩,
    semidirectToLaurentAut_apply_symm_scale R ι scale M⟩

/-- **Semidirect product classification of `Aut_R(R[x_i^{±1}])`**: over an integral domain `R` and
finite index set `ι`, `Aut_R(AddMonoidAlgebra R (ι → ℤ))` is multiplicatively isomorphic to
`(ι → Rˣ) ⋊[laurentAutAction R ι] GL ι ℤ`. -/
noncomputable def laurentAutMulEquivSemidirect :
    (ι → Rˣ) ⋊[laurentAutAction R ι] Matrix.GeneralLinearGroup ι ℤ ≃*
      (AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) :=
  MulEquiv.ofBijective (semidirectToLaurentAut R ι)
    ⟨semidirectToLaurentAut_injective R ι, semidirectToLaurentAut_surjective R ι⟩

theorem laurentAutMulEquivSemidirect_apply (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    laurentAutMulEquivSemidirect R ι ⟨scale, M⟩ = laurentAut (pullbackScale M.val scale) M :=
  semidirectToLaurentAut_apply R ι scale M

@[simp]
theorem laurentAutMulEquivSemidirect_inl (scale : ι → Rˣ) :
    laurentAutMulEquivSemidirect R ι (SemidirectProduct.inl scale) = laurentAut scale 1 := by
  change laurentAutMulEquivSemidirect R ι ⟨scale, 1⟩ = _
  rw [laurentAutMulEquivSemidirect_apply, Matrix.GeneralLinearGroup.coe_one, pullbackScale_one]

@[simp]
theorem laurentAutMulEquivSemidirect_inr (M : Matrix.GeneralLinearGroup ι ℤ) :
    laurentAutMulEquivSemidirect R ι (SemidirectProduct.inr M) = laurentAut 1 M := by
  change laurentAutMulEquivSemidirect R ι ⟨1, M⟩ = _
  rw [laurentAutMulEquivSemidirect_apply, pullbackScale_scale_one]

/-- Canonical group homomorphism `Aut_R(AddMonoidAlgebra R (ι → ℤ)) →* GL ι ℤ` sending `ρ` to its
exponent matrix `M_ρ`. -/
noncomputable def laurentAutMatrixHom :
    (AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) →*
      Matrix.GeneralLinearGroup ι ℤ :=
  SemidirectProduct.rightHom.comp (laurentAutMulEquivSemidirect R ι).symm.toMonoidHom

@[simp, grind =]
theorem laurentAutMatrixHom_laurentAut (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    laurentAutMatrixHom R ι (laurentAut scale M) = M := by
  rw [laurentAutMatrixHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← semidirectToLaurentAut_apply_symm_scale R ι scale M]
  change SemidirectProduct.rightHom ((laurentAutMulEquivSemidirect R ι).symm
    (laurentAutMulEquivSemidirect R ι _)) = M
  rw [(laurentAutMulEquivSemidirect R ι).symm_apply_apply]
  rfl

/-- Canonical scaling tuple `λ_ρ : ι → Rˣ` extracted from `ρ ∈ Aut_R(AddMonoidAlgebra R (ι → ℤ))`,
so that `ρ = laurentAut (laurentAutScale R ι ρ) (laurentAutMatrixHom R ι ρ)`. -/
noncomputable def laurentAutScale
    (φ : AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) : ι → Rˣ :=
  pullbackScale (laurentAutMatrixHom R ι φ).val ((laurentAutMulEquivSemidirect R ι).symm φ).left

@[simp, grind =]
theorem laurentAutScale_laurentAut (scale : ι → Rˣ) (M : Matrix.GeneralLinearGroup ι ℤ) :
    laurentAutScale R ι (laurentAut scale M) = scale := by
  rw [laurentAutScale, laurentAutMatrixHom_laurentAut,
    ← semidirectToLaurentAut_apply_symm_scale R ι scale M]
  change pullbackScale M.val ((laurentAutMulEquivSemidirect R ι).symm
    (laurentAutMulEquivSemidirect R ι
      ⟨pullbackScale (M⁻¹ : Matrix.GeneralLinearGroup ι ℤ).val scale, M⟩)).left = scale
  rw [(laurentAutMulEquivSemidirect R ι).symm_apply_apply, pullbackScale_mul, M.inv_mul,
    pullbackScale_one]

/-- Every automorphism `φ` reconstructs uniquely as
`laurentAut (laurentAutScale R ι φ) (laurentAutMatrixHom R ι φ)`. -/
theorem eq_laurentAut_scale_matrix
    (φ : AddMonoidAlgebra R (ι → ℤ) ≃ₐ[R] AddMonoidAlgebra R (ι → ℤ)) :
    φ = laurentAut (laurentAutScale R ι φ) (laurentAutMatrixHom R ι φ) := by
  obtain ⟨⟨s, M⟩, rfl, -⟩ := existsUnique_laurentAut R ι φ
  rw [laurentAutScale_laurentAut, laurentAutMatrixHom_laurentAut]

end DomainClassification

end SemidirectClassification

/-! ### 4. Concrete witnesses on `ℚ[x_0^{±1}, x_1^{±1}]` -/

section Witnesses

/-- The coordinate-swap involution of `AddMonoidAlgebra ℚ (Fin 2 → ℤ)` squares to `1` and has
unimodular exponent matrix of determinant `-1`. -/
theorem laurentAut_swap_rat_sq :
    let swap : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      ⟨Matrix.of fun i j ↦ if i = j then 0 else 1,
        Matrix.of fun i j ↦ if i = j then 0 else 1,
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    laurentAut (R := ℚ) (1 : Fin 2 → ℚˣ) swap * laurentAut 1 swap = 1 ∧
      Matrix.GeneralLinearGroup.det swap = -1 := by
  intro swap
  refine ⟨?_, Units.ext (by simp [Matrix.GeneralLinearGroup.det, swap, Matrix.det_fin_two])⟩
  have hsq : swap * swap = 1 := by
    apply Matrix.GeneralLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> decide
  rw [laurentAut_mul, pullbackScale_scale_one, mul_one, hsq, laurentAut_one]
  rfl

/-- Over `ℚ`, `Aut_ℚ(ℚ[x_0^{±1}, x_1^{±1}])` contains non-diagonal automorphisms. -/
theorem exists_non_diagonal_laurentAut_rat :
    ∃ φ : AddMonoidAlgebra ℚ (Fin 2 → ℤ) ≃ₐ[ℚ] AddMonoidAlgebra ℚ (Fin 2 → ℤ),
      laurentAutMatrixHom ℚ (Fin 2) φ ≠ 1 := by
  let swap : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of fun i j ↦ if i = j then 0 else 1,
      Matrix.of fun i j ↦ if i = j then 0 else 1,
      by ext i j; fin_cases i <;> fin_cases j <;> decide,
      by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  refine ⟨laurentAut 1 swap, fun h ↦ ?_⟩
  rw [laurentAutMatrixHom_laurentAut] at h
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ g 0 1) h
  norm_num [swap] at h01

end Witnesses

end AddMonoidAlgebra
end
