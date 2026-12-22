module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import TauCeti.Algebra.OreExtension.Basic

import PaperLib.RingTheory.WeylAlgebra.CharP
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.OreExtension.Degree

/-!
# Extended Weyl Algebras, Excess Gradings, Formal Adjoints, and Deformed Weyl Algebras

This module constructs the extended Weyl algebra $\mathcal{W}(R, E, \varphi, \sigma)$ over a
commutative ring $R$ and an additive abelian group $E$ equipped with $\varphi : E \to_+ R$ and
$\sigma \in E$, as the Ore extension of $R[E]$ by $\delta(e^\alpha) = \varphi(\alpha)
e^{\alpha - \sigma}$. We develop its PBW coordinates, $E$-excess grading and balanced subalgebra,
formal adjoint anti-automorphism, generalized Boole and Toscano--Maier identities, faithful
embeddings of `WeylAlgebra R Unit` and `DeformedWeylAlgebra R s`, and rational witnesses.

## Main declarations

- `WeylAlgebra.groupAlgDeriv`, `WeylAlgebra.ExtendedWeylAlgebra`: group-algebra derivation and
  extended Weyl algebra `TauCeti.OreExtension`.
- `WeylAlgebra.ExtendedWeylAlgebra.xPow`, `WeylAlgebra.ExtendedWeylAlgebra.D`,
  `WeylAlgebra.ExtendedWeylAlgebra.eulerOp`, `WeylAlgebra.ExtendedWeylAlgebra.isDomain`:
  generators $x^\alpha, D$, Euler operator $\theta = x^\sigma D$, and integral-domain criterion.
- `WeylAlgebra.ExtendedWeylAlgebra.pbwCoeff`, `WeylAlgebra.ExtendedWeylAlgebra.excessSubmodule`,
  `WeylAlgebra.ExtendedWeylAlgebra.balancedSubalgebra`: PBW coordinates, $E$-excess grading, and
  degree-$0$ balanced subalgebra.
- `WeylAlgebra.ExtendedWeylAlgebra.formalAdjointAlgEquiv`,
  `WeylAlgebra.ExtendedWeylAlgebra.formalAdjoint`: formal adjoint sending $x^\alpha \mapsto
  x^\alpha$, $D \mapsto -D$, preserving every excess submodule.
- `WeylAlgebra.ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_eq_left`,
  `WeylAlgebra.ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_eq_right`,
  `WeylAlgebra.ExtendedWeylAlgebra.xPow_mul_D_mul_xPow_pow_eq_symm`: generalized Boole and
  Toscano--Maier normal-ordering identities.
- `WeylAlgebra.ExtendedWeylAlgebra.toExtendedWeyl`,
  `WeylAlgebra.ExtendedWeylAlgebra.toExtendedWeyl_injective`: faithful embedding of
  `WeylAlgebra R Unit`.
- `WeylAlgebra.DeformedWeylAlgebra`, `WeylAlgebra.DeformedWeylAlgebra.zeroAlgEquiv`,
  `WeylAlgebra.DeformedWeylAlgebra.toWeylAlgebra`,
  `WeylAlgebra.DeformedWeylAlgebra.toWeylAlgebra_injective`,
  `WeylAlgebra.DeformedWeylAlgebra.toExtendedWeyl`: deformed Weyl algebra with $U V = V U + V^s$
  and faithful embeddings into `WeylAlgebra R Unit` and `ExtendedWeylAlgebra`.
- `WeylAlgebra.ExtendedWeylAlgebra.ratExtendedWeyl_isDomain`,
  `WeylAlgebra.ExtendedWeylAlgebra.ratExtendedWeyl_half_notMem_balancedSubalgebra`,
  `WeylAlgebra.ExtendedWeylAlgebra.ratExtendedWeyl_half_notMem_range_toExtendedWeyl`,
  `WeylAlgebra.ExtendedWeylAlgebra.ratDeformedWeyl_noncommute`: $\mathbb{Q}$-witnesses.

## References

* Robert S. Maier, *Boson Operator Ordering Identities from Generalized Stirling and Eulerian
  Numbers*, arXiv:2308.10332 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace WeylAlgebra

section ExtendedDefinition

private noncomputable def groupAlgDerivLinearMap (R E : Type*) [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) : AddMonoidAlgebra R E →ₗ[R] AddMonoidAlgebra R E :=
  (Finsupp.lsum R fun α : E ↦
    { toFun := fun r ↦ AddMonoidAlgebra.single (α - step) (r * φ α)
      map_add' := fun r s ↦ by rw [add_mul, AddMonoidAlgebra.single_add]
      map_smul' := fun c r ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc, AddMonoidAlgebra.smul_single'] }) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
private theorem groupAlgDerivLinearMap_single (R E : Type*) [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step α : E) (r : R) :
    groupAlgDerivLinearMap R E φ step (AddMonoidAlgebra.single α r) =
      AddMonoidAlgebra.single (α - step) (r * φ α) := by simp [groupAlgDerivLinearMap]

/-- The `R`-derivation on `AddMonoidAlgebra R E` associated to `φ : E →+ R` and `step : E`,
mapping `AddMonoidAlgebra.single α r` to `AddMonoidAlgebra.single (α - step) (r * φ α)`. -/
noncomputable def groupAlgDeriv (R E : Type*) [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) :
    TauCeti.SigmaDerivation (AlgHom.id R (AddMonoidAlgebra R E)) where
  toLinearMap := groupAlgDerivLinearMap R E φ step
  leibniz' a b := by
    have hsingle (α β : E) (r s : R) :
        groupAlgDerivLinearMap R E φ step
            (AddMonoidAlgebra.single α r * AddMonoidAlgebra.single β s) =
          AddMonoidAlgebra.single α r *
              groupAlgDerivLinearMap R E φ step (AddMonoidAlgebra.single β s) +
            groupAlgDerivLinearMap R E φ step (AddMonoidAlgebra.single α r) *
              AddMonoidAlgebra.single β s := by
      simp only [AddMonoidAlgebra.single_mul_single, groupAlgDerivLinearMap_single, map_add]
      rw [show r * s * (φ α + φ β) = r * (s * φ β) + r * φ α * s by ring,
        AddMonoidAlgebra.single_add]
      nth_rw 1 [show α + β - step = α + (β - step) by abel]
      rw [show α + β - step = α - step + β by abel]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum, AlgHom.id_apply, hsingle,
      Finset.sum_add_distrib]
  map_one' := by
    rw [AddMonoidAlgebra.one_def, groupAlgDerivLinearMap_single, map_zero, mul_zero,
      AddMonoidAlgebra.single_zero]

@[simp, grind =]
theorem groupAlgDeriv_single {R E : Type*} [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step α : E) (r : R) :
    groupAlgDeriv R E φ step (AddMonoidAlgebra.single α r) =
      AddMonoidAlgebra.single (α - step) (r * φ α) :=
  groupAlgDerivLinearMap_single R E φ step α r

theorem groupAlgDeriv_one {R E : Type*} [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) : groupAlgDeriv R E φ step 1 = 0 :=
  (groupAlgDeriv R E φ step).map_one

theorem groupAlgDeriv_algebraMap {R E : Type*} [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) (r : R) :
    groupAlgDeriv R E φ step (algebraMap R (AddMonoidAlgebra R E) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, groupAlgDeriv_one, smul_zero]

theorem groupAlgDeriv_single_zero {R E : Type*} [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) (r : R) :
    groupAlgDeriv R E φ step (AddMonoidAlgebra.single 0 r) = 0 := by simp

/-- The extended Weyl algebra $\mathcal{W}(R, E, \varphi, \sigma)$ as the Ore extension
`(AddMonoidAlgebra R E)[D; groupAlgDeriv R E φ step]`. -/
abbrev ExtendedWeylAlgebra (R E : Type*) [CommRing R] [AddCommGroup E]
    (φ : E →+ R) (step : E) : Type _ :=
  TauCeti.OreExtension (AlgHom.id R (AddMonoidAlgebra R E)) (groupAlgDeriv R E φ step)

end ExtendedDefinition

namespace ExtendedWeylAlgebra

section GeneratorsAndCommutation

variable {R E : Type*} [CommRing R] [AddCommGroup E]

/-- The exponential coordinate generator $x^\alpha$ in `ExtendedWeylAlgebra R E φ step`. -/
noncomputable def xPow (φ : E →+ R) (step α : E) : ExtendedWeylAlgebra R E φ step :=
  TauCeti.OreExtension.C (AddMonoidAlgebra.single α 1)

theorem xPow_def (φ : E →+ R) (step α : E) :
    xPow φ step α = TauCeti.OreExtension.C (AddMonoidAlgebra.single α 1) := by rfl

/-- The differential generator $D$ in `ExtendedWeylAlgebra R E φ step`. -/
noncomputable def D (φ : E →+ R) (step : E) : ExtendedWeylAlgebra R E φ step :=
  TauCeti.OreExtension.X

theorem D_def (φ : E →+ R) (step : E) : D φ step = TauCeti.OreExtension.X := by rfl

/-- The Euler operator $\theta = x^{\sigma} D$ in `ExtendedWeylAlgebra R E φ step`. -/
noncomputable def eulerOp (φ : E →+ R) (step : E) : ExtendedWeylAlgebra R E φ step :=
  xPow φ step step * D φ step

theorem eulerOp_def (φ : E →+ R) (step : E) :
    eulerOp φ step = xPow φ step step * D φ step := by rfl

variable {φ : E →+ R} {step : E}

@[simp, grind =]
theorem xPow_zero : xPow φ step (0 : E) = 1 := by
  rw [xPow_def, ← AddMonoidAlgebra.one_def, TauCeti.OreExtension.C_one]

@[simp, grind =]
theorem xPow_mul_xPow (α β : E) : xPow φ step α * xPow φ step β = xPow φ step (α + β) := by
  rw [xPow_def, xPow_def, xPow_def, ← TauCeti.OreExtension.C_mul,
    AddMonoidAlgebra.single_mul_single, one_mul]

theorem xPow_add (α β : E) : xPow φ step (α + β) = xPow φ step α * xPow φ step β :=
  (xPow_mul_xPow α β).symm

@[simp, grind =]
theorem xPow_pow (α : E) (n : ℕ) : xPow φ step α ^ n = xPow φ step (n • α) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, xPow_mul_xPow, succ_nsmul]

theorem xPow_neg_mul_xPow (α : E) : xPow φ step (-α) * xPow φ step α = 1 := by simp

theorem xPow_mul_xPow_neg (α : E) : xPow φ step α * xPow φ step (-α) = 1 := by simp

/-- Fundamental Ore relation $D x^\alpha = x^\alpha D + \varphi(\alpha) x^{\alpha - \sigma}$. -/
@[simp, grind =]
theorem D_mul_xPow (α : E) :
    D φ step * xPow φ step α = xPow φ step α * D φ step + φ α • xPow φ step (α - step) := by
  rw [D_def, xPow_def, TauCeti.OreExtension.X_mul_C, AlgHom.id_apply, groupAlgDeriv_single,
    one_mul, ← mul_one (φ α), ← AddMonoidAlgebra.smul_single', map_smul, mul_one]
  simp only [← xPow_def]

theorem D_mul_xPow_sub (α : E) :
    D φ step * xPow φ step α - xPow φ step α * D φ step = φ α • xPow φ step (α - step) := by
  rw [D_mul_xPow, add_sub_cancel_left]

/-- Euler commutation law $\theta x^\alpha = x^\alpha (\theta + \varphi(\alpha))$. -/
@[simp, grind =]
theorem eulerOp_mul_xPow (α : E) :
    eulerOp φ step * xPow φ step α = xPow φ step α * (eulerOp φ step + φ α • 1) := by
  rw [eulerOp_def, mul_assoc, D_mul_xPow, mul_add, ← mul_assoc, xPow_mul_xPow, add_comm step α,
    ← xPow_mul_xPow, mul_assoc, ← eulerOp_def, mul_smul_comm, xPow_mul_xPow,
    add_sub_cancel, mul_add, mul_smul_comm, mul_one]

@[simp, grind =]
theorem xPow_neg_mul_eulerOp_mul_xPow (α : E) :
    xPow φ step (-α) * eulerOp φ step * xPow φ step α = eulerOp φ step + φ α • 1 := by
  rw [mul_assoc, eulerOp_mul_xPow, ← mul_assoc, xPow_neg_mul_xPow, one_mul]

theorem eulerOp_mul_D :
    eulerOp φ step * D φ step = D φ step * (eulerOp φ step - φ step • 1) := by
  rw [eulerOp_def, mul_sub, ← mul_assoc, D_mul_xPow, sub_self, xPow_zero, add_mul,
    ← Algebra.algebraMap_eq_smul_one, Algebra.commutes, add_sub_cancel_right]

private theorem xPow_neg_mul_aeval_mul_xPow (r : E) (w : ExtendedWeylAlgebra R E φ step)
    (P : Polynomial R) :
    xPow φ step (-r) * Polynomial.aeval w P * xPow φ step r =
      Polynomial.aeval (xPow φ step (-r) * w * xPow φ step r) P := by
  let conj : ExtendedWeylAlgebra R E φ step →ₐ[R] ExtendedWeylAlgebra R E φ step :=
    { toFun := fun u ↦ xPow φ step (-r) * u * xPow φ step r
      map_one' := by simp
      map_mul' := fun a b ↦ by
        calc xPow φ step (-r) * (a * b) * xPow φ step r
            = xPow φ step (-r) * a * (xPow φ step r * xPow φ step (-r)) *
                (b * xPow φ step r) := by rw [xPow_mul_xPow_neg, mul_one]; simp only [mul_assoc]
          _ = (xPow φ step (-r) * a * xPow φ step r) *
                (xPow φ step (-r) * b * xPow φ step r) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [mul_add, add_mul]
      commutes' := fun c ↦ by rw [← Algebra.commutes, mul_assoc, xPow_neg_mul_xPow, mul_one] }
  have hcomp : conj.comp (Polynomial.aeval w) =
      Polynomial.aeval (xPow φ step (-r) * w * xPow φ step r) := by
    apply Polynomial.algHom_ext
    simp [conj]
  exact AlgHom.congr_fun hcomp P

@[simp, grind =]
theorem xPow_neg_mul_degenerateDescFactorial_eulerOp_mul_xPow (r : E) (lam : R) (n : ℕ) :
    xPow φ step (-r) * Polynomial.aeval (eulerOp φ step) (degenerateDescPochhammer R lam n) *
        xPow φ step r =
      Polynomial.aeval (eulerOp φ step + φ r • 1) (degenerateDescPochhammer R lam n) := by
  rw [xPow_neg_mul_aeval_mul_xPow, xPow_neg_mul_eulerOp_mul_xPow]

theorem isDomain [IsDomain (AddMonoidAlgebra R E)] :
    IsDomain (ExtendedWeylAlgebra R E φ step) :=
  TauCeti.OreExtension.isDomain Function.injective_id

theorem isDomain_of_uniqueSums [IsDomain R] [UniqueSums E] :
    IsDomain (ExtendedWeylAlgebra R E φ step) := isDomain

end GeneratorsAndCommutation

section PBWAndGrading

variable {R E : Type*} [CommRing R] [AddCommGroup E] {φ : E →+ R} {step : E}

/-- The `(α, k)`-th PBW coordinate of `w : ExtendedWeylAlgebra R E φ step`. -/
noncomputable def pbwCoeff (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) : R :=
  (TauCeti.OreExtension.coeff w k).coeff α

theorem pbwCoeff_def (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff w α k = (TauCeti.OreExtension.coeff w k).coeff α := by rfl

@[simp] theorem pbwCoeff_zero (α : E) (k : ℕ) :
    pbwCoeff (0 : ExtendedWeylAlgebra R E φ step) α k = 0 := by simp [pbwCoeff_def]

@[simp] theorem pbwCoeff_add (u v : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (u + v) α k = pbwCoeff u α k + pbwCoeff v α k := by simp [pbwCoeff_def]

@[simp] theorem pbwCoeff_smul (r : R) (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (r • w) α k = r * pbwCoeff w α k := by simp [pbwCoeff_def]

@[simp] theorem pbwCoeff_neg (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (-w) α k = -pbwCoeff w α k := by simp [pbwCoeff_def]

@[simp] theorem pbwCoeff_sub (u v : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (u - v) α k = pbwCoeff u α k - pbwCoeff v α k := by simp [pbwCoeff_def]

@[simp]
theorem pbwCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ExtendedWeylAlgebra R E φ step)
    (α : E) (k : ℕ) :
    pbwCoeff (∑ i ∈ s, f i) α k = ∑ i ∈ s, pbwCoeff (f i) α k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Two elements of `ExtendedWeylAlgebra R E φ step` agree iff all PBW coefficients agree. -/
theorem ext_pbwCoeff {u v : ExtendedWeylAlgebra R E φ step} :
    u = v ↔ ∀ (α : E) (k : ℕ), pbwCoeff u α k = pbwCoeff v α k := by
  refine ⟨by rintro rfl _ _; rfl, fun h ↦ TauCeti.OreExtension.ext fun k ↦ ?_⟩
  ext α; exact h α k

@[simp]
theorem pbwCoeff_xPow_mul_D_pow [DecidableEq E] (α : E) (k : ℕ) (β : E) (m : ℕ) :
    pbwCoeff (xPow φ step α * D φ step ^ k) β m = if β = α ∧ m = k then 1 else 0 := by
  rw [pbwCoeff_def, xPow_def, D_def, TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
    TauCeti.OreExtension.coeff_monomial]
  by_cases hmk : m = k
  · subst hmk; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  · simp [hmk, Ne.symm hmk]

theorem pbwCoeff_algebraMap [DecidableEq E] (r : R) (β : E) (m : ℕ) :
    pbwCoeff (algebraMap R (ExtendedWeylAlgebra R E φ step) r) β m =
      if β = 0 ∧ m = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, pbwCoeff_smul]
  have h1 : (1 : ExtendedWeylAlgebra R E φ step) = xPow φ step 0 * D φ step ^ 0 := by simp
  rw [h1, pbwCoeff_xPow_mul_D_pow]
  split_ifs <;> simp

@[simp]
theorem pbwCoeff_one [DecidableEq E] (β : E) (m : ℕ) :
    pbwCoeff (1 : ExtendedWeylAlgebra R E φ step) β m = if β = 0 ∧ m = 0 then 1 else 0 := by
  rw [← map_one (algebraMap R (ExtendedWeylAlgebra R E φ step)), pbwCoeff_algebraMap]

@[simp]
theorem pbwCoeff_xPow [DecidableEq E] (α β : E) (m : ℕ) :
    pbwCoeff (xPow φ step α) β m = if β = α ∧ m = 0 then 1 else 0 := by
  simpa using pbwCoeff_xPow_mul_D_pow (φ := φ) (step := step) α 0 β m

@[simp]
theorem pbwCoeff_D [DecidableEq E] (β : E) (m : ℕ) :
    pbwCoeff (D φ step) β m = if β = 0 ∧ m = 1 then 1 else 0 := by
  simpa using pbwCoeff_xPow_mul_D_pow (φ := φ) (step := step) 0 1 β m

theorem pbwCoeff_xPow_mul (γ : E) (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (xPow φ step γ * w) α k = pbwCoeff w (α - γ) k := by
  rw [pbwCoeff_def, xPow_def, TauCeti.OreExtension.coeff_C_mul,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub, pbwCoeff_def]

private theorem coeff_groupAlgDeriv (f : AddMonoidAlgebra R E) (α : E) :
    (groupAlgDeriv R E φ step f).coeff α = f.coeff (α + step) * φ (α + step) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [map_finsuppSum, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply,
    Finsupp.sum_eq_single (α + step)]
  · simp [AddMonoidAlgebra.coeff_single]
  · intro β _ hne
    simp only [groupAlgDeriv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (hne (by rw [h]; abel)).elim
  · intro _; simp

theorem pbwCoeff_D_mul_zero (w : ExtendedWeylAlgebra R E φ step) (α : E) :
    pbwCoeff (D φ step * w) α 0 = pbwCoeff w (α + step) 0 * φ (α + step) := by
  rw [pbwCoeff_def, D_def, TauCeti.OreExtension.coeff_X_mul_zero, coeff_groupAlgDeriv,
    pbwCoeff_def]

theorem pbwCoeff_D_mul_succ (w : ExtendedWeylAlgebra R E φ step) (α : E) (k : ℕ) :
    pbwCoeff (D φ step * w) α (k + 1) =
      pbwCoeff w α k + pbwCoeff w (α + step) (k + 1) * φ (α + step) := by
  rw [pbwCoeff_def, D_def, TauCeti.OreExtension.coeff_X_mul_succ, AlgHom.id_apply,
    AddMonoidAlgebra.coeff_add, add_apply, coeff_groupAlgDeriv, pbwCoeff_def,
    pbwCoeff_def]

/-- Every element of `ExtendedWeylAlgebra` equals the finite sum of its PBW monomial terms. -/
theorem sum_pbwCoeff_eq (w : ExtendedWeylAlgebra R E φ step) :
    ∑ k ∈ w.toFinsupp.support, ∑ α ∈ (TauCeti.OreExtension.coeff w k).coeff.support,
      pbwCoeff w α k • (xPow φ step α * D φ step ^ k) = w := by
  conv_rhs => rw [← TauCeti.OreExtension.sum_monomial_eq w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (TauCeti.OreExtension.coeff w k)]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, pbwCoeff_def, xPow_def, D_def,
    ← mul_one ((TauCeti.OreExtension.coeff w k).coeff α), ← AddMonoidAlgebra.smul_single',
    map_smul, mul_one, smul_mul_assoc]

variable (R E φ step) in
/-- The `R`-submodule of elements of `ExtendedWeylAlgebra R E φ step` homogeneous of `E`-excess
`e`, meaning every nonzero PBW coefficient `pbwCoeff w α k` satisfies `α - k • step = e`. -/
def excessSubmodule (e : E) : Submodule R (ExtendedWeylAlgebra R E φ step) where
  carrier := {w | ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α - k • step = e}
  zero_mem' α k h := (h (pbwCoeff_zero α k)).elim
  add_mem' {u v} hu hv α k h := by
    rw [pbwCoeff_add] at h
    by_cases hu0 : pbwCoeff u α k = 0
    · rw [hu0, zero_add] at h; exact hv α k h
    · exact hu α k hu0
  smul_mem' r u hu α k h := by rw [pbwCoeff_smul] at h; exact hu α k (right_ne_zero_of_mul h)

theorem excessSubmodule_def (e : E) :
    (excessSubmodule R E φ step e : Set (ExtendedWeylAlgebra R E φ step)) =
      {w | ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α - k • step = e} := by rfl

@[simp, grind =]
theorem mem_excessSubmodule_iff {e : E} {w : ExtendedWeylAlgebra R E φ step} :
    w ∈ excessSubmodule R E φ step e ↔
      ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α - k • step = e := Iff.rfl

theorem xPow_mem_excessSubmodule (α : E) : xPow φ step α ∈ excessSubmodule R E φ step α := by
  classical
  intro β m h; rw [pbwCoeff_xPow] at h
  split_ifs at h with hc <;> [rw [hc.1, hc.2, zero_smul, sub_zero]; exact (h rfl).elim]

theorem D_mem_excessSubmodule : D φ step ∈ excessSubmodule R E φ step (-step) := by
  classical
  intro β m h; rw [pbwCoeff_D] at h
  split_ifs at h with hc <;> [rw [hc.1, hc.2, one_smul, zero_sub]; exact (h rfl).elim]

theorem xPow_mul_D_pow_mem_excessSubmodule (α : E) (k : ℕ) :
    xPow φ step α * D φ step ^ k ∈ excessSubmodule R E φ step (α - k • step) := by
  classical
  intro β m h; rw [pbwCoeff_xPow_mul_D_pow] at h
  split_ifs at h with hc <;> [rw [hc.1, hc.2]; exact (h rfl).elim]

theorem xPow_mul_mem_excessSubmodule (γ : E) {e : E} {w : ExtendedWeylAlgebra R E φ step}
    (hw : w ∈ excessSubmodule R E φ step e) :
    xPow φ step γ * w ∈ excessSubmodule R E φ step (γ + e) := by
  intro α k h; rw [pbwCoeff_xPow_mul] at h; rw [← hw (α - γ) k h]; abel

theorem D_mul_mem_excessSubmodule {e : E} {w : ExtendedWeylAlgebra R E φ step}
    (hw : w ∈ excessSubmodule R E φ step e) :
    D φ step * w ∈ excessSubmodule R E φ step (e - step) := by
  intro α k h
  cases k with
  | zero =>
    rw [pbwCoeff_D_mul_zero] at h
    have he := hw (α + step) 0 (left_ne_zero_of_mul h)
    simp only [zero_smul, sub_zero] at he ⊢; rw [← he]; abel
  | succ k =>
    rw [pbwCoeff_D_mul_succ] at h
    by_cases h1 : pbwCoeff w α k = 0
    · rw [h1, zero_add] at h
      rw [← hw (α + step) (k + 1) (left_ne_zero_of_mul h)]; abel
    · rw [← hw α k h1, succ_nsmul]; abel

private theorem D_pow_mul_mem_excessSubmodule (n : ℕ) {e : E}
    {w : ExtendedWeylAlgebra R E φ step} (hw : w ∈ excessSubmodule R E φ step e) :
    D φ step ^ n * w ∈ excessSubmodule R E φ step (e - n • step) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    have hs := D_mul_mem_excessSubmodule ih
    rwa [show e - n • step - step = e - (n + 1) • step by rw [succ_nsmul]; abel] at hs

/-- Multiplication in `ExtendedWeylAlgebra` is graded by excess:
`(excess e₁) * (excess e₂) ≤ excess (e₁ + e₂)`. -/
theorem mul_mem_excessSubmodule {e₁ e₂ : E} {u v : ExtendedWeylAlgebra R E φ step}
    (hu : u ∈ excessSubmodule R E φ step e₁) (hv : v ∈ excessSubmodule R E φ step e₂) :
    u * v ∈ excessSubmodule R E φ step (e₁ + e₂) := by
  nth_rw 1 [← sum_pbwCoeff_eq u]
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  have hαk : α - k • step = e₁ :=
    hu α k (by simpa [pbwCoeff_def] using Finsupp.mem_support_iff.mp hα)
  rw [smul_mul_assoc, mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have hx := xPow_mul_mem_excessSubmodule α (D_pow_mul_mem_excessSubmodule k hv)
  rwa [show α + (e₂ - k • step) = e₁ + e₂ by rw [← hαk]; abel] at hx

theorem pow_mem_excessSubmodule {e : E} {w : ExtendedWeylAlgebra R E φ step}
    (hw : w ∈ excessSubmodule R E φ step e) (n : ℕ) :
    w ^ n ∈ excessSubmodule R E φ step (n • e) := by
  induction n with
  | zero =>
    classical
    rw [pow_zero, zero_smul]
    intro α k h; rw [pbwCoeff_one] at h
    split_ifs at h with hc <;> [rw [hc.1, hc.2, zero_smul, sub_zero]; exact (h rfl).elim]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_excessSubmodule ih hw

variable (R E φ step) in
/-- The balanced `R`-subalgebra of `ExtendedWeylAlgebra R E φ step` consisting of all elements of
excess `0` (so every nonzero PBW term `x^α D^k` satisfies `α = k • step`). -/
def balancedSubalgebra : Subalgebra R (ExtendedWeylAlgebra R E φ step) where
  __ := excessSubmodule R E φ step 0
  one_mem' := by simpa using pow_mem_excessSubmodule (xPow_mem_excessSubmodule (φ := φ)
    (step := step) 0) 0
  mul_mem' {a b} ha hb := by simpa using mul_mem_excessSubmodule ha hb
  algebraMap_mem' r := by
    classical
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ (fun α k h ↦ ?_)
    rw [pbwCoeff_one] at h
    split_ifs at h with hc <;> [rw [hc.1, hc.2, zero_smul, sub_zero]; exact (h rfl).elim]

theorem balancedSubalgebra_def :
    (balancedSubalgebra R E φ step : Set (ExtendedWeylAlgebra R E φ step)) =
      {w | ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α - k • step = 0} := by rfl

@[simp, grind =]
theorem mem_balancedSubalgebra_iff {w : ExtendedWeylAlgebra R E φ step} :
    w ∈ balancedSubalgebra R E φ step ↔
      ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α - k • step = 0 := Iff.rfl

theorem mem_balancedSubalgebra_iff_eq {w : ExtendedWeylAlgebra R E φ step} :
    w ∈ balancedSubalgebra R E φ step ↔
      ∀ (α : E) (k : ℕ), pbwCoeff w α k ≠ 0 → α = k • step := by
  simp only [mem_balancedSubalgebra_iff, sub_eq_zero]

theorem eulerOp_mem_balancedSubalgebra :
    eulerOp φ step ∈ balancedSubalgebra R E φ step := by
  rw [eulerOp_def]
  have h := mul_mem_excessSubmodule (xPow_mem_excessSubmodule (φ := φ) (step := step) step)
    (D_mem_excessSubmodule (φ := φ) (step := step))
  rwa [add_neg_cancel] at h

theorem xPow_neg_mul_pow_mem_balancedSubalgebra {e : E} {w : ExtendedWeylAlgebra R E φ step}
    (hw : w ∈ excessSubmodule R E φ step e) (n : ℕ) :
    xPow φ step (-(n • e)) * w ^ n ∈ balancedSubalgebra R E φ step := by
  have h := mul_mem_excessSubmodule (xPow_mem_excessSubmodule (φ := φ) (step := step) (-(n • e)))
    (pow_mem_excessSubmodule hw n)
  rwa [neg_add_cancel] at h

theorem xPow_neg_mul_word_pow_mem_balancedSubalgebra (α β : E) (n : ℕ) :
    xPow φ step (-(n • (α + β - step))) * (xPow φ step α * D φ step * xPow φ step β) ^ n ∈
      balancedSubalgebra R E φ step := by
  have hword : xPow φ step α * D φ step * xPow φ step β ∈
      excessSubmodule R E φ step (α + β - step) := by
    have h1 := mul_mem_excessSubmodule (xPow_mem_excessSubmodule (φ := φ) (step := step) α)
      (D_mem_excessSubmodule (φ := φ) (step := step))
    have h2 := mul_mem_excessSubmodule h1 (xPow_mem_excessSubmodule (φ := φ) (step := step) β)
    rwa [show α + -step + β = α + β - step by abel] at h2
  exact xPow_neg_mul_pow_mem_balancedSubalgebra hword n

end PBWAndGrading

section FormalAdjoint

variable (R E : Type*) [CommRing R] [AddCommGroup E] (φ : E →+ R) (step : E)

private noncomputable def opCAlgHom :
    AddMonoidAlgebra R E →ₐ[R] (ExtendedWeylAlgebra R E φ step)ᵐᵒᵖ where
  toFun f := MulOpposite.op (TauCeti.OreExtension.C f)
  map_one' := by simp
  map_mul' f g := by rw [mul_comm f g, TauCeti.OreExtension.C_mul, MulOpposite.op_mul]
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

@[simp]
private theorem opCAlgHom_apply (f : AddMonoidAlgebra R E) :
    opCAlgHom R E φ step f = MulOpposite.op (TauCeti.OreExtension.C f) := by rfl

private noncomputable def formalAdjointHom :
    ExtendedWeylAlgebra R E φ step →ₐ[R] (ExtendedWeylAlgebra R E φ step)ᵐᵒᵖ :=
  TauCeti.OreExtension.liftAlgHom (opCAlgHom R E φ step)
    (MulOpposite.op (-D φ step)) fun a ↦ by
      simp only [opCAlgHom_apply, AlgHom.id_apply, ← MulOpposite.op_mul, ← MulOpposite.op_add,
        neg_mul, mul_neg, D_def, TauCeti.OreExtension.X_mul_C, neg_add, neg_add_cancel_right]

private theorem opComm_formalAdjointHom (y : (ExtendedWeylAlgebra R E φ step)ᵐᵒᵖ) :
    AlgHom.opComm (formalAdjointHom R E φ step) y =
      MulOpposite.unop (formalAdjointHom R E φ step (MulOpposite.unop y)) := by rfl

/-- The formal adjoint anti-automorphism of `ExtendedWeylAlgebra R E φ step`, realized as an
`R`-algebra isomorphism onto `(ExtendedWeylAlgebra R E φ step)ᵐᵒᵖ` sending
`xPow φ step α ↦ MulOpposite.op (xPow φ step α)` and `D φ step ↦ MulOpposite.op (-D φ step)`. -/
noncomputable def formalAdjointAlgEquiv :
    ExtendedWeylAlgebra R E φ step ≃ₐ[R] (ExtendedWeylAlgebra R E φ step)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (formalAdjointHom R E φ step) (AlgHom.opComm (formalAdjointHom R E φ step))
    (by
      ext y
      obtain ⟨w, rfl⟩ := MulOpposite.op_surjective y
      induction w using TauCeti.OreExtension.induction_on_mul with
      | C a => simp [formalAdjointHom]
      | X =>
        have hD : formalAdjointHom R E φ step (D φ step) = MulOpposite.op (-D φ step) := by
          rw [D_def]; exact TauCeti.OreExtension.liftAlgHom_X _ _ _
        rw [AlgHom.comp_apply, AlgHom.id_apply, opComm_formalAdjointHom, MulOpposite.unop_op,
          ← D_def, hD, MulOpposite.unop_op, map_neg, hD, ← MulOpposite.op_neg, neg_neg]
      | add p q hp hq => simp_all [MulOpposite.op_add]
      | mul p q hp hq => simp_all [MulOpposite.op_mul])
    (TauCeti.OreExtension.algHom_ext
      (fun a ↦ by simp [formalAdjointHom])
      (by
        have hD : formalAdjointHom R E φ step (D φ step) = MulOpposite.op (-D φ step) := by
          rw [D_def]; exact TauCeti.OreExtension.liftAlgHom_X _ _ _
        rw [AlgHom.comp_apply, AlgHom.id_apply, opComm_formalAdjointHom, ← D_def, hD,
          MulOpposite.unop_op, map_neg, hD, MulOpposite.unop_neg, MulOpposite.unop_op, neg_neg,
          D_def]))

variable {R E φ step}

@[simp, grind =] theorem formalAdjointAlgEquiv_xPow (α : E) :
    formalAdjointAlgEquiv R E φ step (xPow φ step α) = MulOpposite.op (xPow φ step α) := by
  simp [formalAdjointAlgEquiv, formalAdjointHom, xPow_def]

@[simp, grind =] theorem formalAdjointAlgEquiv_D :
    formalAdjointAlgEquiv R E φ step (D φ step) = MulOpposite.op (-D φ step) := by
  nth_rw 1 [D_def]; simp [formalAdjointAlgEquiv, formalAdjointHom]

@[simp, grind =] theorem formalAdjointAlgEquiv_symm_op_xPow (α : E) :
    (formalAdjointAlgEquiv R E φ step).symm (MulOpposite.op (xPow φ step α)) =
      xPow φ step α := by
  simp [formalAdjointAlgEquiv, formalAdjointHom, xPow_def]

@[simp, grind =] theorem formalAdjointAlgEquiv_symm_op_D :
    (formalAdjointAlgEquiv R E φ step).symm (MulOpposite.op (D φ step)) = -D φ step := by
  nth_rw 1 [D_def]; simp [formalAdjointAlgEquiv, formalAdjointHom]

variable (R E φ step) in
/-- The formal adjoint as an `R`-linear involution `ExtendedWeylAlgebra R E φ step ≃ₗ[R] ...`,
reversing multiplication and fixing `xPow φ step α` while negating `D φ step`. -/
noncomputable def formalAdjoint :
    ExtendedWeylAlgebra R E φ step ≃ₗ[R] ExtendedWeylAlgebra R E φ step where
  toFun w := MulOpposite.unop (formalAdjointAlgEquiv R E φ step w)
  invFun w := MulOpposite.unop (formalAdjointAlgEquiv R E φ step w)
  left_inv w := by
    simpa [formalAdjointAlgEquiv, opComm_formalAdjointHom] using
      (formalAdjointAlgEquiv R E φ step).symm_apply_apply w
  right_inv w := by
    simpa [formalAdjointAlgEquiv, opComm_formalAdjointHom] using
      (formalAdjointAlgEquiv R E φ step).symm_apply_apply w
  map_add' a b := by simp
  map_smul' r a := by simp

theorem formalAdjoint_def (w : ExtendedWeylAlgebra R E φ step) :
    formalAdjoint R E φ step w = MulOpposite.unop (formalAdjointAlgEquiv R E φ step w) := by rfl

@[simp, grind =] theorem formalAdjoint_one : formalAdjoint R E φ step 1 = 1 := by
  simp [formalAdjoint_def]

@[simp, grind =] theorem formalAdjoint_mul (a b : ExtendedWeylAlgebra R E φ step) :
    formalAdjoint R E φ step (a * b) =
      formalAdjoint R E φ step b * formalAdjoint R E φ step a := by simp [formalAdjoint_def]

@[simp, grind =] theorem formalAdjoint_formalAdjoint (w : ExtendedWeylAlgebra R E φ step) :
    formalAdjoint R E φ step (formalAdjoint R E φ step w) = w :=
  (formalAdjoint R E φ step).left_inv w

@[simp, grind =] theorem formalAdjoint_xPow (α : E) :
    formalAdjoint R E φ step (xPow φ step α) = xPow φ step α := by simp [formalAdjoint_def]

@[simp, grind =] theorem formalAdjoint_D :
    formalAdjoint R E φ step (D φ step) = -D φ step := by simp [formalAdjoint_def]

@[simp, grind =] theorem formalAdjoint_pow (w : ExtendedWeylAlgebra R E φ step) (n : ℕ) :
    formalAdjoint R E φ step (w ^ n) = formalAdjoint R E φ step w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', formalAdjoint_mul, ih]

theorem formalAdjoint_algebraMap (r : R) :
    formalAdjoint R E φ step (algebraMap R (ExtendedWeylAlgebra R E φ step) r) =
      algebraMap R (ExtendedWeylAlgebra R E φ step) r := by
  rw [formalAdjoint_def, AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

@[simp] theorem formalAdjoint_eulerOp :
    formalAdjoint R E φ step (eulerOp φ step) = -eulerOp φ step - φ step • 1 := by
  rw [eulerOp_def, formalAdjoint_mul, formalAdjoint_D, formalAdjoint_xPow, neg_mul, D_mul_xPow,
    sub_self, xPow_zero, ← eulerOp_def, neg_add, sub_eq_add_neg]

/-- `formalAdjoint` preserves every excess submodule `excessSubmodule R E φ step e`. -/
theorem formalAdjoint_mem_excessSubmodule {e : E} {w : ExtendedWeylAlgebra R E φ step}
    (hw : w ∈ excessSubmodule R E φ step e) :
    formalAdjoint R E φ step w ∈ excessSubmodule R E φ step e := by
  nth_rw 1 [← sum_pbwCoeff_eq w]
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  have hαk : α - k • step = e :=
    hw α k (by simpa [pbwCoeff_def] using Finsupp.mem_support_iff.mp hα)
  rw [map_smul, formalAdjoint_mul, formalAdjoint_pow, formalAdjoint_D, formalAdjoint_xPow]
  refine Submodule.smul_mem _ _ ?_
  have hmul := mul_mem_excessSubmodule
    (pow_mem_excessSubmodule (Submodule.neg_mem _ D_mem_excessSubmodule) k)
    (xPow_mem_excessSubmodule (φ := φ) (step := step) α)
  rwa [show k • (-step) + α = e by rw [smul_neg, ← hαk]; abel] at hmul

theorem formalAdjoint_mem_excessSubmodule_iff {e : E}
    {w : ExtendedWeylAlgebra R E φ step} :
    formalAdjoint R E φ step w ∈ excessSubmodule R E φ step e ↔
      w ∈ excessSubmodule R E φ step e :=
  ⟨fun h ↦ by simpa using formalAdjoint_mem_excessSubmodule h, formalAdjoint_mem_excessSubmodule⟩

theorem formalAdjoint_mem_balancedSubalgebra_iff
    {w : ExtendedWeylAlgebra R E φ step} :
    formalAdjoint R E φ step w ∈ balancedSubalgebra R E φ step ↔
      w ∈ balancedSubalgebra R E φ step :=
  formalAdjoint_mem_excessSubmodule_iff (e := 0)

theorem formalAdjoint_xPow_mul_D_mul_xPow_pow (α β : E) (n : ℕ) :
    formalAdjoint R E φ step ((xPow φ step α * D φ step * xPow φ step β) ^ n) =
      (-(xPow φ step β * D φ step * xPow φ step α)) ^ n := by
  rw [formalAdjoint_pow, formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_xPow,
    formalAdjoint_D, formalAdjoint_xPow, neg_mul, mul_neg, mul_assoc]

end FormalAdjoint

section GeneralizedBooleIdentities

variable {R E : Type*} [CommRing R] [AddCommGroup E] {φ : E →+ R} {step : E}

/-- Noncommutative falling-factorial product expansion in any `R`-algebra `A`. -/
theorem aeval_degenerateDescPochhammer_eq_noncommProd {A : Type*} [Ring A] [Algebra R A]
    (lam : R) (w : A) (n : ℕ) :
    Polynomial.aeval w (degenerateDescPochhammer R lam n) =
      (Finset.range n).noncommProd (fun k : ℕ ↦ w - ((k : R) * lam) • (1 : A))
        (fun a _ b _ _ ↦ by
          have ha := Algebra.commutes ((a : R) * lam) w
          have hb := Algebra.commutes ((b : R) * lam) w
          have hab := Algebra.commutes ((a : R) * lam) (algebraMap R A ((b : R) * lam))
          simp only [Algebra.algebraMap_eq_smul_one] at ha hb hab
          exact ((Commute.refl w).sub_left ha).sub_right (Commute.sub_left (Commute.symm hb) hab))
    := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, map_mul, ih, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    symm; rw [Finset.range_add_one]
    exact Finset.noncommProd_insert_of_notMem' _ _ _ _ Finset.notMem_range_self

private theorem eulerOp_mul_xPow_sub_mul_D (α : E) :
    eulerOp φ step * (xPow φ step (step - α) * D φ step) =
      (xPow φ step (step - α) * D φ step) * (eulerOp φ step - φ α • 1) := by
  rw [← mul_assoc, eulerOp_mul_xPow, mul_add, add_mul, mul_assoc (xPow φ step (step - α)),
    eulerOp_mul_D, ← mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc]
  rw [mul_sub, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_one, sub_add_eq_add_sub,
    add_sub_assoc]
  congr 1
  rw [map_sub, sub_smul]
  abel

private theorem eulerOp_mul_xPow_sub_mul_D_pow (α : E) (n : ℕ) :
    eulerOp φ step * (xPow φ step (step - α) * D φ step) ^ n =
      (xPow φ step (step - α) * D φ step) ^ n * (eulerOp φ step - ((n : R) * φ α) • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := xPow φ step (step - α) * D φ step
    calc eulerOp φ step * u ^ (n + 1)
        = (eulerOp φ step * u ^ n) * u := by rw [pow_succ, ← mul_assoc]
      _ = u ^ n * ((eulerOp φ step - ((n : R) * φ α) • 1) * u) := by rw [ih, mul_assoc]
      _ = u ^ n * (u * (eulerOp φ step - φ α • 1) - ((n : R) * φ α) • u) := by
            rw [sub_mul, eulerOp_mul_xPow_sub_mul_D, smul_mul_assoc, one_mul]
      _ = u ^ (n + 1) * (eulerOp φ step - (((n + 1 : ℕ) : R) * φ α) • 1) := by
            rw [mul_sub, ← mul_assoc, mul_smul_comm, ← pow_succ, mul_sub, mul_sub,
              mul_smul_comm, mul_one, mul_smul_comm, mul_one, Nat.cast_add, Nat.cast_one,
              add_mul, one_mul, add_smul]
            abel

/-- **Generalized Boole / Toscano--Maier left normal-ordering identity**:
$(\theta)_{n, \varphi(\alpha)} = (x^\alpha)^n (x^{\sigma - \alpha} D)^n$. -/
theorem degenerateDescFactorial_eulerOp_eq_left (α : E) (n : ℕ) :
    Polynomial.aeval (eulerOp φ step) (degenerateDescPochhammer R (φ α) n) =
      xPow φ step α ^ n * (xPow φ step (step - α) * D φ step) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : eulerOp φ step = xPow φ step α * (xPow φ step (step - α) * D φ step) := by
      rw [← mul_assoc, xPow_mul_xPow, add_sub_cancel, eulerOp_def]
    rw [degenerateDescPochhammer_succ, map_mul, ih, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_assoc,
      ← eulerOp_mul_xPow_sub_mul_D_pow, hstep, pow_succ (xPow φ step α),
      pow_succ' (xPow φ step (step - α) * D φ step)]
    simp only [mul_assoc]

/-- **Generalized Boole / Toscano--Maier right normal-ordering identity**:
$(\theta)_{n, \varphi(\alpha)} = (\theta x^\alpha)^n (x^{-\alpha})^n$. -/
theorem degenerateDescFactorial_eulerOp_eq_right (α : E) (n : ℕ) :
    Polynomial.aeval (eulerOp φ step) (degenerateDescPochhammer R (φ α) n) =
      (eulerOp φ step * xPow φ step α) ^ n * xPow φ step (-α) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, map_mul, ih, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have hconj :
        xPow φ step α ^ n * eulerOp φ step * xPow φ step (-α) ^ n =
          eulerOp φ step - ((n : R) * φ α) • 1 := by
      have h0 := xPow_neg_mul_eulerOp_mul_xPow (φ := φ) (step := step) (-(n • α))
      rw [neg_neg, ← smul_neg, ← xPow_pow, ← xPow_pow, smul_neg, map_neg, map_nsmul, nsmul_eq_mul,
        neg_smul, ← sub_eq_add_neg] at h0
      exact h0
    rw [← hconj]
    calc
      ((eulerOp φ step * xPow φ step α) ^ n * xPow φ step (-α) ^ n) *
          (xPow φ step α ^ n * eulerOp φ step * xPow φ step (-α) ^ n)
        = (eulerOp φ step * xPow φ step α) ^ n *
            ((xPow φ step (-α) ^ n * xPow φ step α ^ n) * eulerOp φ step *
              xPow φ step (-α) ^ n) := by simp only [mul_assoc]
      _ = (eulerOp φ step * xPow φ step α) ^ n *
            (eulerOp φ step * (xPow φ step α * xPow φ step (-α)) * xPow φ step (-α) ^ n) := by
            rw [xPow_pow, xPow_pow, xPow_mul_xPow, smul_neg, neg_add_cancel, xPow_zero, one_mul,
              xPow_mul_xPow_neg, mul_one]
      _ = (eulerOp φ step * xPow φ step α) ^ (n + 1) * xPow φ step (-α) ^ (n + 1) := by
            rw [pow_succ, pow_succ']; simp only [mul_assoc]

private theorem xPow_neg_mul_pow_mul_xPow (r : E) (u : ExtendedWeylAlgebra R E φ step) (n : ℕ) :
    xPow φ step (-r) * u ^ n * xPow φ step r = (xPow φ step (-r) * u * xPow φ step r) ^ n := by
  simpa using xPow_neg_mul_aeval_mul_xPow r u (Polynomial.X ^ n)

private theorem xPow_neg_mul_mul_mul_xPow (r : E) (a b : ExtendedWeylAlgebra R E φ step) :
    xPow φ step (-r) * (a * b) * xPow φ step r =
      (xPow φ step (-r) * a * xPow φ step r) * (xPow φ step (-r) * b * xPow φ step r) := by
  calc xPow φ step (-r) * (a * b) * xPow φ step r
      = xPow φ step (-r) * a * 1 * b * xPow φ step r := by simp only [mul_one, mul_assoc]
    _ = (xPow φ step (-r) * a * xPow φ step r) * (xPow φ step (-r) * b * xPow φ step r) := by
        rw [← xPow_mul_xPow_neg (φ := φ) (step := step) r]; simp only [mul_assoc]

/-- Shifted generalized Boole identity (left form). -/
theorem degenerateDescFactorial_eulerOp_add_eq_left (α r : E) (n : ℕ) :
    Polynomial.aeval (eulerOp φ step + φ r • 1) (degenerateDescPochhammer R (φ α) n) =
      xPow φ step α ^ n * (xPow φ step (step - α - r) * D φ step * xPow φ step r) ^ n := by
  rw [← xPow_neg_mul_degenerateDescFactorial_eulerOp_mul_xPow,
    degenerateDescFactorial_eulerOp_eq_left, xPow_neg_mul_mul_mul_xPow,
    xPow_neg_mul_pow_mul_xPow, xPow_neg_mul_pow_mul_xPow]
  simp only [← mul_assoc, xPow_mul_xPow, show -r + α + r = α by abel,
    show -r + (step - α) = step - α - r by abel]

/-- Shifted generalized Boole identity (right form). -/
theorem degenerateDescFactorial_eulerOp_add_eq_right (α r : E) (n : ℕ) :
    Polynomial.aeval (eulerOp φ step + φ r • 1) (degenerateDescPochhammer R (φ α) n) =
      (xPow φ step (step - r) * D φ step * xPow φ step (α + r)) ^ n * xPow φ step (-α) ^ n := by
  rw [← xPow_neg_mul_degenerateDescFactorial_eulerOp_mul_xPow,
    degenerateDescFactorial_eulerOp_eq_right, xPow_neg_mul_mul_mul_xPow,
    xPow_neg_mul_pow_mul_xPow, xPow_neg_mul_pow_mul_xPow, eulerOp_def]
  simp only [← mul_assoc, xPow_mul_xPow, show -r + step = step - r by abel,
    show -r + -α + r = -α by abel]
  rw [mul_assoc (xPow φ step (step - r) * D φ step), xPow_mul_xPow]

/-- Reparametrized Toscano--Maier symmetric equality in `ExtendedWeylAlgebra`:
$(x^{\sigma - L - R})^n (x^L D x^R)^n =
(x^{\sigma - R} D x^{\sigma - L})^n (x^{L + R - \sigma})^n$. -/
theorem xPow_mul_D_mul_xPow_pow_eq_symm (L R_exp : E) (n : ℕ) :
    xPow φ step (step - L - R_exp) ^ n * (xPow φ step L * D φ step * xPow φ step R_exp) ^ n =
      (xPow φ step (step - R_exp) * D φ step * xPow φ step (step - L)) ^ n *
        xPow φ step (L + R_exp - step) ^ n := by
  have hL := degenerateDescFactorial_eulerOp_add_eq_left (φ := φ) (step := step)
    (step - L - R_exp) R_exp n
  have hR := degenerateDescFactorial_eulerOp_add_eq_right (φ := φ) (step := step)
    (step - L - R_exp) R_exp n
  rw [show step - (step - L - R_exp) - R_exp = L by abel] at hL
  rw [show step - L - R_exp + R_exp = step - L by abel,
    show -(step - L - R_exp) = L + R_exp - step by abel] at hR
  exact hL.symm.trans hR

end GeneralizedBooleIdentities

section UniversalWeylEmbedding

variable {R E : Type*} [CommRing R] [AddCommGroup E]

theorem commutator_xPow_mul_D_xPow_step {φ : E →+ R} {step : E} (α : E) :
    (xPow φ step α * D φ step) * xPow φ step step -
        xPow φ step step * (xPow φ step α * D φ step) =
      φ step • xPow φ step α := by
  rw [mul_assoc, D_mul_xPow, mul_add, ← mul_assoc, xPow_mul_xPow, add_comm α step,
    ← xPow_mul_xPow, mul_assoc, sub_self, xPow_zero, mul_smul_comm, mul_one, add_sub_cancel_left]

/-- Canonical embedding `WeylAlgebra R Unit →ₐ[R] ExtendedWeylAlgebra R E φ step` when
`φ step = 1`. -/
noncomputable def toExtendedWeyl {φ : E →+ R} {step : E} (hstep : φ step = 1) :
    WeylAlgebra R Unit →ₐ[R] ExtendedWeylAlgebra R E φ step :=
  WeylAlgebra.lift R
    ⟨(fun _ ↦ xPow φ step step, fun _ ↦ D φ step), by
      refine isWeylPair_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
      · exact (hij (Subsingleton.elim i j)).elim
      · rw [D_mul_xPow, sub_self, xPow_zero, hstep, one_smul]⟩

@[simp, grind =] theorem toExtendedWeyl_X {φ : E →+ R} {step : E} (hstep : φ step = 1) :
    toExtendedWeyl hstep (WeylAlgebra.X R ()) = xPow φ step step := WeylAlgebra.lift_X _ ()

@[simp, grind =] theorem toExtendedWeyl_D {φ : E →+ R} {step : E} (hstep : φ step = 1) :
    toExtendedWeyl hstep (WeylAlgebra.D R ()) = D φ step := WeylAlgebra.lift_D _ ()

/-- When `n ↦ n • step` is injective on `ℕ`, `toExtendedWeyl hstep` is injective. -/
theorem toExtendedWeyl_injective {φ : E →+ R} {step : E} (hstep : φ step = 1)
    (hinj : Function.Injective (fun n : ℕ ↦ n • step)) :
    Function.Injective (toExtendedWeyl hstep) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  apply WeylAlgebra.pbwCoeff_ext
  intro a b
  rw [WeylAlgebra.pbwCoeff_zero]
  have hw_coeff := congrArg (fun u ↦ pbwCoeff u (a • step) b) hw
  rw [pbwCoeff_zero] at hw_coeff
  conv_lhs at hw_coeff => rw [← WeylAlgebra.sum_pbwCoeff_eq w, map_sum, pbwCoeff_finset_sum]
  have hterm : ∀ p ∈ (WeylAlgebra.pbwCoeffFinsupp w).support,
      pbwCoeff (toExtendedWeyl hstep
        (WeylAlgebra.pbwCoeff w p.1 p.2 • (WeylAlgebra.X R () ^ p.1 * WeylAlgebra.D R () ^ p.2)))
        (a • step) b =
      if p = (a, b) then WeylAlgebra.pbwCoeff w a b else 0 := by
    intro p _
    rw [map_smul, pbwCoeff_smul, map_mul, map_pow, map_pow, toExtendedWeyl_X, toExtendedWeyl_D,
      xPow_pow, pbwCoeff_xPow_mul_D_pow]
    by_cases hp : p = (a, b)
    · subst hp; simp
    · have hne : ¬(a • step = p.1 • step ∧ b = p.2) := fun ⟨h1, h2⟩ ↦
        hp (Prod.ext (hinj h1).symm h2.symm)
      simp [hp, hne]
  rw [Finset.sum_congr rfl hterm] at hw_coeff
  by_cases hmem : (a, b) ∈ (WeylAlgebra.pbwCoeffFinsupp w).support
  · rw [Finset.sum_eq_single (a, b)] at hw_coeff
    · simpa using hw_coeff
    · intro p _ hp; simp [hp]
    · intro hnot; exact (hnot hmem).elim
  · simpa [WeylAlgebra.pbwCoeffFinsupp_apply] using Finsupp.notMem_support_iff.mp hmem

theorem formalAdjointAlgEquiv_comp_toExtendedWeyl {φ : E →+ R} {step : E}
    (hstep : φ step = 1) :
    (formalAdjointAlgEquiv R E φ step).toAlgHom.comp (toExtendedWeyl hstep) =
      (toExtendedWeyl hstep).op.comp (WeylAlgebra.transposeAlgEquiv R Unit).toAlgHom := by
  apply WeylAlgebra.algHom_ext <;> intro i <;> cases i <;> simp

theorem formalAdjoint_toExtendedWeyl {φ : E →+ R} {step : E} (hstep : φ step = 1)
    (w : WeylAlgebra R Unit) :
    formalAdjoint R E φ step (toExtendedWeyl hstep w) =
      toExtendedWeyl hstep (MulOpposite.unop (WeylAlgebra.transposeAlgEquiv R Unit w)) := by
  have h := AlgHom.congr_fun (formalAdjointAlgEquiv_comp_toExtendedWeyl hstep) w
  simpa [formalAdjoint_def] using congrArg MulOpposite.unop h

end UniversalWeylEmbedding

end ExtendedWeylAlgebra

/-! ### Deformed Weyl algebras -/

namespace DeformedWeylAlgebra

/-- Defining relation `U * V = V * U + V ^ s` on `FreeAlgebra R Bool`
(`false = V`, `true = U`). -/
inductive Rel (R : Type*) [CommRing R] (s : ℕ) :
    FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  /-- Deformed commutation relation $U V = V U + V^s$. -/
  | u_mul_v :
      Rel R s (FreeAlgebra.ι R true * FreeAlgebra.ι R false)
        (FreeAlgebra.ι R false * FreeAlgebra.ι R true + FreeAlgebra.ι R false ^ s)

end DeformedWeylAlgebra

/-- The deformed Weyl algebra over `R` of exponent `s : ℕ`, presented by
`U * V = V * U + V ^ s`. -/
abbrev DeformedWeylAlgebra (R : Type*) [CommRing R] (s : ℕ) : Type _ :=
  RingQuot (DeformedWeylAlgebra.Rel R s)

namespace DeformedWeylAlgebra

section Presentation

variable (R : Type*) [CommRing R] (s : ℕ)

/-- The coordinate-like generator `V` of `DeformedWeylAlgebra R s`. -/
noncomputable def V : DeformedWeylAlgebra R s :=
  RingQuot.mkAlgHom R (Rel R s) (FreeAlgebra.ι R false)

theorem V_def : V R s = RingQuot.mkAlgHom R (Rel R s) (FreeAlgebra.ι R false) := by rfl

/-- The differential-like generator `U` of `DeformedWeylAlgebra R s`. -/
noncomputable def U : DeformedWeylAlgebra R s :=
  RingQuot.mkAlgHom R (Rel R s) (FreeAlgebra.ι R true)

theorem U_def : U R s = RingQuot.mkAlgHom R (Rel R s) (FreeAlgebra.ι R true) := by rfl

@[grind =]
theorem U_mul_V : U R s * V R s = V R s * U R s + V R s ^ s := by
  have h := RingQuot.mkAlgHom_rel R (Rel.u_mul_v (R := R) (s := s))
  simp only [map_mul, map_add, map_pow] at h
  rw [← U_def, ← V_def] at h
  exact h

theorem U_mul_V_sub : U R s * V R s - V R s * U R s = V R s ^ s :=
  sub_eq_of_eq_add' (U_mul_V R s)

theorem lift_freeAlgebra_rel {A : Type*} [Semiring A] [Algebra R A]
    {v u : A} (h : u * v = v * u + v ^ s) {x y : FreeAlgebra R Bool}
    (hrel : Rel R s x y) :
    FreeAlgebra.lift R (fun b ↦ cond b u v) x =
      FreeAlgebra.lift R (fun b ↦ cond b u v) y := by
  rcases hrel with ⟨⟩; simp [h]

/-- Universal property of `DeformedWeylAlgebra R s`. -/
noncomputable def lift {A : Type*} [Semiring A] [Algebra R A] :
    {p : A × A // p.2 * p.1 = p.1 * p.2 + p.1 ^ s} ≃ (DeformedWeylAlgebra R s →ₐ[R] A) where
  toFun p :=
    RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun b ↦ cond b p.val.2 p.val.1),
        fun _ _ hrel ↦ lift_freeAlgebra_rel R s p.property hrel⟩
  invFun F :=
    ⟨(F (V R s), F (U R s)), by
      simpa only [map_mul, map_add, map_pow] using congrArg F (U_mul_V R s)⟩
  left_inv p := by
    ext <;>
    exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R s)
      (FreeAlgebra.lift R (fun b ↦ cond b p.val.2 p.val.1))
      (fun _ _ hrel ↦ lift_freeAlgebra_rel R s p.property hrel) _).trans (by simp)
  right_inv F := by
    apply RingQuot.ringQuot_ext' R
    apply FreeAlgebra.hom_ext
    ext b
    cases b <;>
      exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R s)
        (FreeAlgebra.lift R (fun b ↦ cond b (F (U R s)) (F (V R s)))) _
        (FreeAlgebra.ι R _)).trans (by simp [V_def, U_def])

theorem lift_def {A : Type*} [Semiring A] [Algebra R A]
    (p : {p : A × A // p.2 * p.1 = p.1 * p.2 + p.1 ^ s}) :
    lift R s p =
      RingQuot.liftAlgHom R
        ⟨FreeAlgebra.lift R (fun b ↦ cond b p.val.2 p.val.1),
          fun _ _ hrel ↦ lift_freeAlgebra_rel R s p.property hrel⟩ := by rfl

@[simp, grind =] theorem lift_V {A : Type*} [Semiring A] [Algebra R A]
    (p : {p : A × A // p.2 * p.1 = p.1 * p.2 + p.1 ^ s}) :
    lift R s p (V R s) = p.val.1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R s)
    (FreeAlgebra.lift R (fun b ↦ cond b p.val.2 p.val.1))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel R s p.property hrel) (FreeAlgebra.ι R false)).trans
        (by simp)

@[simp, grind =] theorem lift_U {A : Type*} [Semiring A] [Algebra R A]
    (p : {p : A × A // p.2 * p.1 = p.1 * p.2 + p.1 ^ s}) :
    lift R s p (U R s) = p.val.2 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R s)
    (FreeAlgebra.lift R (fun b ↦ cond b p.val.2 p.val.1))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel R s p.property hrel) (FreeAlgebra.ι R true)).trans
        (by simp)

@[simp, grind =] theorem lift_symm_apply {A : Type*} [Semiring A] [Algebra R A]
    (F : DeformedWeylAlgebra R s →ₐ[R] A) :
    ((lift R s).symm F : A × A) = (F (V R s), F (U R s)) := by rfl

variable {R s}

@[ext (iff := false)]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : DeformedWeylAlgebra R s →ₐ[R] A}
    (hV : f (V R s) = g (V R s)) (hU : f (U R s) = g (U R s)) : f = g := by
  apply (lift R s).symm.injective; ext <;> assumption

theorem algHom_ext_iff {A : Type*} [Semiring A] [Algebra R A]
    {f g : DeformedWeylAlgebra R s →ₐ[R] A} :
    f = g ↔ f (V R s) = g (V R s) ∧ f (U R s) = g (U R s) :=
  ⟨fun h ↦ ⟨congrArg (· (V R s)) h, congrArg (· (U R s)) h⟩, fun ⟨hV, hU⟩ ↦ algHom_ext hV hU⟩

@[ext (iff := false)]
theorem algEquiv_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : DeformedWeylAlgebra R s ≃ₐ[R] A}
    (hV : f (V R s) = g (V R s)) (hU : f (U R s) = g (U R s)) : f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext hV hU)

theorem induction_on {motive : DeformedWeylAlgebra R s → Prop} (w : DeformedWeylAlgebra R s)
    (halg : ∀ r : R, motive (algebraMap R (DeformedWeylAlgebra R s) r))
    (hV : motive (V R s)) (hU : motive (U R s))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R s) w
  induction u with
  | grade0 r => rw [AlgHom.commutes]; exact halg r
  | grade1 b => cases b <;> [exact hV; exact hU]
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

end Presentation

section Embeddings

variable (R : Type*) [CommRing R]

/-- At `s = 0`, `DeformedWeylAlgebra R 0` is canonically isomorphic to `WeylAlgebra R Unit`. -/
noncomputable def zeroAlgEquiv : DeformedWeylAlgebra R 0 ≃ₐ[R] WeylAlgebra R Unit :=
  AlgEquiv.ofAlgHom
    (lift R 0 ⟨(WeylAlgebra.X R (), WeylAlgebra.D R ()), by simp [D_mul_X_self]⟩)
    (WeylAlgebra.lift R
      ⟨(fun _ ↦ V R 0, fun _ ↦ U R 0),
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ (h rfl).elim,
          fun _ ↦ by simpa using U_mul_V R 0⟩⟩)
    (WeylAlgebra.algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp))
    (algHom_ext (by simp) (by simp))

@[simp, grind =] theorem zeroAlgEquiv_V :
    zeroAlgEquiv R (V R 0) = WeylAlgebra.X R () := by simp [zeroAlgEquiv]

@[simp, grind =] theorem zeroAlgEquiv_U :
    zeroAlgEquiv R (U R 0) = WeylAlgebra.D R () := by simp [zeroAlgEquiv]

@[simp, grind =] theorem zeroAlgEquiv_symm_X :
    (zeroAlgEquiv R).symm (WeylAlgebra.X R ()) = V R 0 := by simp [zeroAlgEquiv]

@[simp, grind =] theorem zeroAlgEquiv_symm_D :
    (zeroAlgEquiv R).symm (WeylAlgebra.D R ()) = U R 0 := by simp [zeroAlgEquiv]

variable (s : ℕ)

/-- Canonical `R`-algebra homomorphism `DeformedWeylAlgebra R s →ₐ[R] WeylAlgebra R Unit`
sending `V ↦ X` and `U ↦ X ^ s * D`. -/
noncomputable def toWeylAlgebra : DeformedWeylAlgebra R s →ₐ[R] WeylAlgebra R Unit :=
  lift R s ⟨(WeylAlgebra.X R (), WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()), by
    rw [mul_assoc, WeylAlgebra.D_mul_X_self, mul_add, mul_one, ← mul_assoc,
      (WeylAlgebra.commute_X (k := R) () ()).pow_left s, mul_assoc]⟩

@[simp, grind =] theorem toWeylAlgebra_V :
    toWeylAlgebra R s (V R s) = WeylAlgebra.X R () := by simp [toWeylAlgebra]

@[simp, grind =] theorem toWeylAlgebra_U :
    toWeylAlgebra R s (U R s) = WeylAlgebra.X R () ^ s * WeylAlgebra.D R () := by
  simp [toWeylAlgebra]

private theorem U_mul_V_pow (i : ℕ) :
    U R s * V R s ^ i = V R s ^ i * U R s + i • V R s ^ (i + s - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases i with _ | i
    · simp [U_mul_V]
    · rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, U_mul_V, mul_add, ← mul_assoc,
        ← pow_succ, ← pow_add, smul_mul_assoc, ← pow_succ,
        show i + 1 + s - 1 = i + s by omega, show i + s + 1 = i + 1 + s by omega,
        show i + 2 + s - 1 = i + 1 + s by omega, add_assoc,
        add_comm (V R s ^ (i + 1 + s)), ← succ_nsmul]

private theorem mem_normalSpan (w : DeformedWeylAlgebra R s) :
    w ∈ Submodule.span R (Set.range fun p : ℕ × ℕ ↦ V R s ^ p.1 * U R s ^ p.2) := by
  let S := Submodule.span R (Set.range fun p : ℕ × ℕ ↦ V R s ^ p.1 * U R s ^ p.2)
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hx
      have hU_mul : ∀ m : ℕ, ∀ v ∈ S, U R s ^ m * v ∈ S := by
        intro m
        induction m with
        | zero => intro v hv; simpa using hv
        | succ m ih =>
          intro v hv
          rw [pow_succ', mul_assoc]
          have hU_one : ∀ y ∈ S, U R s * y ∈ S := fun y hy ↦ by
            induction hy using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨⟨a, b⟩, rfl⟩ := hz
              rw [← mul_assoc, U_mul_V_pow, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]
              exact S.add_mem (Submodule.subset_span ⟨(a, b + 1), rfl⟩)
                (S.smul_mem _ (Submodule.subset_span ⟨(a + s - 1, b), rfl⟩))
            | zero => simp
            | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
            | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
          exact hU_one _ (ih v hv)
      have hV_mul : ∀ m : ℕ, ∀ v ∈ S, V R s ^ m * v ∈ S := fun m v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨⟨a, b⟩, rfl⟩ := hz
          rw [← mul_assoc, ← pow_add]
          exact Submodule.subset_span ⟨(m + a, b), rfl⟩
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
        | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
      intro v hv
      rw [mul_assoc]
      exact hV_mul i _ (hU_mul j v hv)
    | zero => intro v _; simp
    | add a b _ _ ha hb => intro v hv; rw [add_mul]; exact S.add_mem (ha v hv) (hb v hv)
    | smul r a _ ha => intro v hv; rw [smul_mul_assoc]; exact S.smul_mem r (ha v hv)
  induction w using induction_on with
  | halg r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r (Submodule.subset_span ⟨(0, 0), by simp⟩)
  | hV => exact Submodule.subset_span ⟨(1, 0), by simp⟩
  | hU => exact Submodule.subset_span ⟨(0, 1), by simp⟩
  | hadd a b ha hb => exact S.add_mem ha hb
  | hmul a b ha hb => exact hmul a ha b hb

private theorem pbwCoeff_X_pow_mul (m : ℕ) (w : WeylAlgebra R Unit) (a b : ℕ) :
    WeylAlgebra.pbwCoeff (WeylAlgebra.X R () ^ m * w) a b =
      if m ≤ a then WeylAlgebra.pbwCoeff w (a - m) b else 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, WeylAlgebra.pbwCoeff_X_mul]
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, ih, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem pbwCoeff_X_pow_mul_X_pow_D_pow (j i a b : ℕ) :
    (j < b →
      WeylAlgebra.pbwCoeff
        (WeylAlgebra.X R () ^ i * (WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()) ^ j) a b = 0) ∧
    (WeylAlgebra.pbwCoeff
      (WeylAlgebra.X R () ^ i * (WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()) ^ j) a j =
        if a = i + j * s then 1 else 0) := by
  induction j generalizing i a b with
  | zero =>
    have h0 : (WeylAlgebra.X R () ^ i *
        (WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()) ^ 0 : WeylAlgebra R Unit) =
        WeylAlgebra.X R () ^ i * WeylAlgebra.D R () ^ 0 := by simp
    refine ⟨fun hb ↦ ?_, ?_⟩
    · rw [h0, WeylAlgebra.pbwCoeff_X_pow_mul_D_pow]; simp [hb.ne']
    · rw [h0, WeylAlgebra.pbwCoeff_X_pow_mul_D_pow]; simp
  | succ j ih =>
    have hrew :
        (WeylAlgebra.X R () ^ i * (WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()) ^ (j + 1) :
          WeylAlgebra R Unit) =
          WeylAlgebra.X R () ^ (i + s) *
            (WeylAlgebra.D R () *
              (WeylAlgebra.X R () ^ 0 * (WeylAlgebra.X R () ^ s * WeylAlgebra.D R ()) ^ j)) := by
      rw [pow_succ', pow_zero, one_mul, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine ⟨fun hb ↦ ?_, ?_⟩
    · rw [hrew, pbwCoeff_X_pow_mul]
      split_ifs with hs
      · rw [WeylAlgebra.pbwCoeff_D_mul, WeylAlgebra.pbwCoeff_mul_D]
        rw [(ih 0 (a - (i + s)) (b - 1)).1 (by omega),
          (ih 0 (a - (i + s) + 1) b).1 (by omega)]
        simp
      · rfl
    · rw [hrew, pbwCoeff_X_pow_mul]
      by_cases hs : i + s ≤ a
      · simp only [hs, ↓reduceIte]
        rw [WeylAlgebra.pbwCoeff_D_mul, WeylAlgebra.pbwCoeff_mul_D,
          (ih 0 (a - (i + s) + 1) (j + 1)).1 (Nat.lt_succ_self j)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          mul_zero, add_zero, (ih 0 (a - (i + s)) j).2, zero_add]
        have heq : (a - (i + s) = j * s) ↔ (a = i + (j + 1) * s) := by
          rw [Nat.add_mul, one_mul]; omega
        simp [heq]
      · simp only [hs, ↓reduceIte]
        have hne : a ≠ i + (j + 1) * s := fun h ↦ hs (by rw [h, Nat.add_mul, one_mul]; omega)
        simp [hne]

/-- `toWeylAlgebra R s : DeformedWeylAlgebra R s →ₐ[R] WeylAlgebra R Unit` is injective over
every commutative ring `R` and every deformation exponent `s : ℕ`. -/
theorem toWeylAlgebra_injective : Function.Injective (toWeylAlgebra R s) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_normalSpan R s w)
  have hzero : c = 0 := by
    by_contra hne
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image c.support Prod.snd
      (Finsupp.support_nonempty_iff.mpr hne)
    have hsum : (∑ p ∈ c.support, c p • toWeylAlgebra R s (V R s ^ p.1 * U R s ^ p.2)) = 0 := by
      calc ∑ p ∈ c.support, c p • toWeylAlgebra R s (V R s ^ p.1 * U R s ^ p.2)
          = toWeylAlgebra R s (∑ p ∈ c.support, c p • (V R s ^ p.1 * U R s ^ p.2)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
        _ = toWeylAlgebra R s w := by rw [← hc]; rfl
        _ = 0 := hw
    have hpbw := congrArg (fun u ↦ WeylAlgebra.pbwCoeff u (p₀.1 + p₀.2 * s) p₀.2) hsum
    rw [WeylAlgebra.pbwCoeff_finset_sum, WeylAlgebra.pbwCoeff_zero] at hpbw
    have hterm : ∀ p ∈ c.support,
        WeylAlgebra.pbwCoeff (c p • toWeylAlgebra R s (V R s ^ p.1 * U R s ^ p.2))
          (p₀.1 + p₀.2 * s) p₀.2 = if p = p₀ then c p₀ else 0 := by
      intro p hp
      rw [WeylAlgebra.pbwCoeff_smul, map_mul, map_pow, map_pow, toWeylAlgebra_V, toWeylAlgebra_U]
      by_cases hlt : p.2 < p₀.2
      · rw [(pbwCoeff_X_pow_mul_X_pow_D_pow R s p.2 p.1 _ p₀.2).1 hlt, mul_zero]
        exact (ite_eq_right_iff.mpr fun h ↦ by subst h; exact (hlt.ne rfl).elim).symm
      · have hj : p.2 = p₀.2 := Nat.le_antisymm (hmax p hp) (Nat.le_of_not_gt hlt)
        rw [← hj, (pbwCoeff_X_pow_mul_X_pow_D_pow R s p.2 p.1 _ p.2).2]
        by_cases hi : p₀.1 + p₀.2 * s = p.1 + p.2 * s
        · have hp' : p = p₀ := Prod.ext (by rw [hj] at hi; omega) hj
          subst hp'; simp
        · have hpne : p ≠ p₀ := fun h ↦ hi (by subst h; rfl)
          have hi' : p₀.1 ≠ p.1 := fun h ↦ hi (by rw [h, hj])
          simp [hi', hpne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h hp₀).elim] at hpbw
    exact (Finsupp.mem_support_iff.mp hp₀) hpbw
  rw [← hc, hzero, Finsupp.sum_zero_index]

theorem isDomain [IsDomain R] : IsDomain (DeformedWeylAlgebra R s) := by
  have : IsDomain (WeylAlgebra R Unit) := WeylAlgebra.isDomain_unit (R := R)
  exact (toWeylAlgebra_injective R s).isDomain (toWeylAlgebra R s).toRingHom

end Embeddings

section ExtendedWeylEmbedding

variable {R E : Type*} [CommRing R] [AddCommGroup E]

/-- Canonical embedding `DeformedWeylAlgebra R s →ₐ[R] ExtendedWeylAlgebra R E φ step`. -/
noncomputable def toExtendedWeyl (φ : E →+ R) (step : E) (s : ℕ) (hstep : φ step = 1) :
    DeformedWeylAlgebra R s →ₐ[R] ExtendedWeylAlgebra R E φ step :=
  (ExtendedWeylAlgebra.toExtendedWeyl hstep).comp (toWeylAlgebra R s)

@[simp, grind =] theorem toExtendedWeyl_V (φ : E →+ R) (step : E) (s : ℕ) (hstep : φ step = 1) :
    toExtendedWeyl φ step s hstep (V R s) = ExtendedWeylAlgebra.xPow φ step step := by
  simp [toExtendedWeyl]

@[simp, grind =] theorem toExtendedWeyl_U (φ : E →+ R) (step : E) (s : ℕ) (hstep : φ step = 1) :
    toExtendedWeyl φ step s hstep (U R s) =
      ExtendedWeylAlgebra.xPow φ step (s • step) * ExtendedWeylAlgebra.D φ step := by
  simp [toExtendedWeyl]

theorem toExtendedWeyl_injective (φ : E →+ R) (step : E) (s : ℕ) (hstep : φ step = 1)
    (hinj : Function.Injective (fun n : ℕ ↦ n • step)) :
    Function.Injective (toExtendedWeyl φ step s hstep) :=
  (ExtendedWeylAlgebra.toExtendedWeyl_injective hstep hinj).comp (toWeylAlgebra_injective R s)

end ExtendedWeylEmbedding

end DeformedWeylAlgebra

/-! ### Non-vacuity and separation witnesses over `ℚ` -/

namespace ExtendedWeylAlgebra

theorem ratExtendedWeyl_isDomain :
    IsDomain (ExtendedWeylAlgebra ℚ ℚ (AddMonoidHom.id ℚ) 1) := isDomain_of_uniqueSums

theorem ratExtendedWeyl_half_notMem_balancedSubalgebra :
    xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ≠ 0 ∧
      xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ∈
        excessSubmodule ℚ ℚ (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ∧
      xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ∉
        balancedSubalgebra ℚ ℚ (AddMonoidHom.id ℚ) (1 : ℚ) := by
  refine ⟨fun h ↦ ?_, xPow_mem_excessSubmodule _, fun h ↦ ?_⟩
  · have hc := congrArg (fun w ↦ pbwCoeff w (1 / 2 : ℚ) 0) h; simp at hc
  · have hc := (mem_balancedSubalgebra_iff.mp h) (1 / 2 : ℚ) 0 (by simp); norm_num at hc

theorem ratExtendedWeyl_half_notMem_range_toExtendedWeyl :
    xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ∉
      Set.range (toExtendedWeyl (R := ℚ) (E := ℚ) (φ := AddMonoidHom.id ℚ) (step := 1) rfl) := by
  rintro ⟨w, hw⟩
  have hrange : ∀ u : WeylAlgebra ℚ Unit,
      pbwCoeff (toExtendedWeyl (R := ℚ) (E := ℚ) (φ := AddMonoidHom.id ℚ) (step := 1) rfl u)
        (1 / 2 : ℚ) 0 = 0 := by
    intro u
    rw [← WeylAlgebra.sum_pbwCoeff_eq u, map_sum, pbwCoeff_finset_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [map_smul, pbwCoeff_smul, map_mul, map_pow, map_pow, toExtendedWeyl_X, toExtendedWeyl_D,
      xPow_pow, pbwCoeff_xPow_mul_D_pow]
    split_ifs with hcond
    · exfalso
      have hn : ((p.1 : ℚ)) = 1 / 2 := by simpa using hcond.1.symm
      have h2 : 2 * p.1 = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (p.1 : ℚ) = 1)
      omega
    · simp
  have h1 := congrArg (fun z ↦ pbwCoeff z (1 / 2 : ℚ) 0) hw
  rw [hrange w, pbwCoeff_xPow] at h1; norm_num at h1

theorem ratExtendedWeyl_boole_half_sq :
    Polynomial.aeval (eulerOp (AddMonoidHom.id ℚ) (1 : ℚ))
        (degenerateDescPochhammer ℚ (1 / 2 : ℚ) 2) =
      xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) ^ 2 *
        (xPow (AddMonoidHom.id ℚ) (1 : ℚ) (1 / 2 : ℚ) * D (AddMonoidHom.id ℚ) (1 : ℚ)) ^ 2 := by
  have h := degenerateDescFactorial_eulerOp_eq_left (R := ℚ) (E := ℚ)
    (φ := AddMonoidHom.id ℚ) (step := 1) (1 / 2 : ℚ) 2
  rwa [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num] at h

theorem ratDeformedWeyl_noncommute :
    DeformedWeylAlgebra.U ℚ 2 * DeformedWeylAlgebra.V ℚ 2 ≠
      DeformedWeylAlgebra.V ℚ 2 * DeformedWeylAlgebra.U ℚ 2 := by
  intro h
  have h0 : (DeformedWeylAlgebra.V ℚ 2) ^ 2 = 0 := by
    rw [← DeformedWeylAlgebra.U_mul_V_sub, h, sub_self]
  have h1 := congrArg (DeformedWeylAlgebra.toWeylAlgebra ℚ 2) h0
  rw [map_pow, DeformedWeylAlgebra.toWeylAlgebra_V, map_zero] at h1
  have h2 := congrArg (fun w ↦ WeylAlgebra.pbwCoeff w 2 0) h1
  have hX2 : (WeylAlgebra.X ℚ () ^ 2 : WeylAlgebra ℚ Unit) =
      WeylAlgebra.X ℚ () ^ 2 * WeylAlgebra.D ℚ () ^ 0 := by simp
  rw [hX2, WeylAlgebra.pbwCoeff_X_pow_mul_D_pow, WeylAlgebra.pbwCoeff_zero] at h2
  simp at h2

end ExtendedWeylAlgebra

end WeylAlgebra
