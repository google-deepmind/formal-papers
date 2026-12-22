module

public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Finiteness
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading.Connected
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Integral
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.IntegrallyClosed
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Localization
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Polynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SmashProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import TauCeti.Algebra.Bialgebra.Quotient

/-!
# Manin's Quantum Matrix Bialgebra $M_q(2; R)$, the Quantum Determinant, and $\mathrm{SL}_q(2; R)$

Formalizes $q$-quantum $2 \times 2$ matrix quadruples (`IsQuantumMatrixQuadruple`), Manin's
$2 \times 2$ quantum matrix algebra $M_q(2; R)$ (`QuantumMatrixTwo R q`) via an iterated Ore
extension over $R[b, c]$, its PBW basis, universal lift, `RingQuot` presentation, bialgebra
structure, right comodule-algebra coaction on `TauCeti.QuantumPlane (q : R)`,
$\det_q = a d - q b c$, Laplace cofactor identities, and $\mathrm{SL}_q(2; R)$ (`QuantumSL2 R q`).

## Main declarations

- `IsQuantumMatrixQuadruple`, `exists_isQuantumMatrixQuadruple_rat`,
  `exists_not_isQuantumMatrixQuadruple_rat`, `QuantumMatrixTwo`, `QuantumMatrixTwo.qDet`,
  `QuantumMatrixTwo.basis`, `QuantumMatrixTwo.lift`, `QuantumMatrixTwo.presentedAlgEquiv`.
- `QuantumMatrixTwo.comulAlgHom`, `QuantumMatrixTwo.counitAlgHom`, `QuantumMatrixTwo.instBialgebra`,
  `TauCeti.QuantumPlane.quantumMatrixCoactAlgHom`,
  `TauCeti.QuantumPlane.quantumPlaneComoduleAlgebra`.
- `QuantumMatrixTwo.qDet_mem_center`, `QuantumMatrixTwo.isGroupLikeElem_qDet`,
  `QuantumMatrixTwo.genMatrix_mul_adjugateMatrix`, `QuantumMatrixTwo.adjugateMatrix_mul_genMatrix`,
  `QuantumMatrixTwo.detIdeal`, `QuantumSL2`, `QuantumSL2.instHopfAlgebra`,
  `QuantumSL2.antipodeSqAlgEquiv`, `QuantumSL2.antipode_comp_antipode_ne_id`.

## References

* Gabriel Wong, *Topological subregions in Chern Simons theory and topological string theory*,
  arXiv:2511.08746 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Coalgebra Bialgebra HopfAlgebra TauCeti TensorProduct

section Quadruple
variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
/-- Six-relation FRT-Manin predicate on `(a, b, c, d)` in an `R`-algebra `A`. -/
def IsQuantumMatrixQuadruple (q : Rˣ) (a b c d : A) : Prop :=
  a * b = (q : R) • (b * a) ∧ a * c = (q : R) • (c * a) ∧ b * d = (q : R) • (d * b) ∧
    c * d = (q : R) • (d * c) ∧ b * c = c * b ∧
    a * d - d * a = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (b * c)

/-- Characterization of `IsQuantumMatrixQuadruple` by the six FRT-Manin relations. -/
@[simp, grind =] theorem isQuantumMatrixQuadruple_iff (q : Rˣ) (a b c d : A) :
    IsQuantumMatrixQuadruple q a b c d ↔
      a * b = (q : R) • (b * a) ∧ a * c = (q : R) • (c * a) ∧ b * d = (q : R) • (d * b) ∧
        c * d = (q : R) • (d * c) ∧ b * c = c * b ∧
        a * d - d * a = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (b * c) := Iff.rfl

namespace IsQuantumMatrixQuadruple
variable {q : Rˣ} {a b c d : A}
/-- Reversed commutation law `d * b = q⁻¹ • (b * d)` for a quantum matrix quadruple. -/
theorem mul_db (h : IsQuantumMatrixQuadruple q a b c d) : d * b = ((q⁻¹ : Rˣ) : R) • (b * d) := by
  rw [h.2.2.1, smul_smul, Units.inv_mul, one_smul]

/-- Reversed commutation law `d * c = q⁻¹ • (c * d)` for a quantum matrix quadruple. -/
theorem mul_dc (h : IsQuantumMatrixQuadruple q a b c d) : d * c = ((q⁻¹ : Rˣ) : R) • (c * d) := by
  rw [h.2.2.2.1, smul_smul, Units.inv_mul, one_smul]

/-- Reordered commutator formula `d * a = a * d - (q - q⁻¹) • (b * c)`. -/
theorem mul_da (h : IsQuantumMatrixQuadruple q a b c d) :
    d * a = a * d - ((q : R) - ((q⁻¹ : Rˣ) : R)) • (b * c) := by rw [← h.2.2.2.2.2, sub_sub_cancel]

/-- Any `R`-algebra homomorphism preserves `IsQuantumMatrixQuadruple`. -/
theorem map (h : IsQuantumMatrixQuadruple q a b c d) (f : A →ₐ[R] B) :
    IsQuantumMatrixQuadruple q (f a) (f b) (f c) (f d) :=
  ⟨by rw [← map_mul, h.1, map_smul, map_mul], by rw [← map_mul, h.2.1, map_smul, map_mul],
   by rw [← map_mul, h.2.2.1, map_smul, map_mul], by rw [← map_mul, h.2.2.2.1, map_smul, map_mul],
   by rw [← map_mul, h.2.2.2.2.1, map_mul],
   by rw [← map_mul, ← map_mul, ← map_sub, h.2.2.2.2.2, map_smul, map_mul]⟩

/-- The identity quadruple `(1, 0, 0, 1)` in `A` satisfies `IsQuantumMatrixQuadruple`. -/
theorem one_zero_zero_one (q : Rˣ) : IsQuantumMatrixQuadruple q (1 : A) 0 0 1 := by simp

/-- Matrix-multiplication tensor lift of `IsQuantumMatrixQuadruple` to `A ⊗[R] A`. -/
theorem tensorMul (h : IsQuantumMatrixQuadruple q a b c d) :
    IsQuantumMatrixQuadruple q (a ⊗ₜ[R] a + b ⊗ₜ[R] c) (a ⊗ₜ[R] b + b ⊗ₜ[R] d)
      (c ⊗ₜ[R] a + d ⊗ₜ[R] c) (c ⊗ₜ[R] b + d ⊗ₜ[R] d) := by
  rcases h with ⟨hab, hac, hbd, hcd, hbc, had⟩
  have had' := eq_add_of_sub_eq had; have hcb := hbc.symm; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_add, hab, hac, hbd, hcd,
      hcb, had', add_tmul, tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      mul_sub, sub_mul, Units.mul_inv, Units.inv_mul] <;> module
end IsQuantumMatrixQuadruple

/-- Positive `[Nontrivial]` witness: `(1, 0, 0, 1)` in `ℚ` at `q = 2`. -/
theorem exists_isQuantumMatrixQuadruple_rat :
    ∃ a b c d : ℚ, IsQuantumMatrixQuadruple (Units.mk0 (2 : ℚ) (by norm_num)) a b c d :=
  ⟨1, 0, 0, 1, IsQuantumMatrixQuadruple.one_zero_zero_one _⟩

/-- Negative `[Nontrivial]` witness: `(1, 1, 1, 0)` in `ℚ` at `q = 2` fails `a b = q b a`. -/
theorem exists_not_isQuantumMatrixQuadruple_rat :
    ∃ a b c d : ℚ, ¬ IsQuantumMatrixQuadruple (Units.mk0 (2 : ℚ) (by norm_num)) a b c d := by
  refine ⟨1, 1, 1, 0, fun h ↦ ?_⟩; have hab := h.1; norm_num at hab
end Quadruple

namespace QuantumMatrixTwo
/-- Commutative two-variable polynomial base algebra `R[b, c] = (R[b])[c]`. -/
abbrev BasePoly (R : Type*) [CommRing R] : Type _ := Polynomial (Polynomial R)
section BaseAndStepOne
variable {R : Type*} [CommRing R]
private noncomputable def bBase : BasePoly R := Polynomial.C Polynomial.X

private noncomputable def cBase : BasePoly R := Polynomial.X

private noncomputable def scaleBase (s : R) : BasePoly R →ₐ[R] BasePoly R :=
  Polynomial.eval₂AlgHom ((Polynomial.CAlgHom (R := R) (A := Polynomial R)).comp
    (Polynomial.aeval (s • (Polynomial.X : Polynomial R))))
    (s • (Polynomial.X : BasePoly R)) (fun _ ↦ Commute.all _ _)

@[simp] private lemma scaleBase_C (s : R) (p : Polynomial R) : scaleBase s (Polynomial.C p) =
    Polynomial.C (Polynomial.aeval (s • (Polynomial.X : Polynomial R)) p) := by simp [scaleBase]

@[simp] private lemma scaleBase_bBase (s : R) : scaleBase s (bBase : BasePoly R) = s • bBase := by
  rw [bBase, scaleBase_C, Polynomial.aeval_X, ← Polynomial.CAlgHom_apply (R := R), map_smul,
    Polynomial.CAlgHom_apply]

@[simp] private lemma scaleBase_cBase (s : R) :
    scaleBase s (cBase : BasePoly R) = s • cBase := by simp [scaleBase, cBase]

private lemma scaleBase_comp_apply (s t : R) (p : BasePoly R) :
    scaleBase s (scaleBase t p) = scaleBase (s * t) p :=
  DFunLike.congr_fun (show (scaleBase s).comp (scaleBase (R := R) t) = scaleBase (s * t) by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext; simp [scaleBase_C, smul_smul, mul_comm s t]
    · simp [scaleBase, smul_smul, mul_comm s t]) p

@[simp] private lemma scaleBase_one : scaleBase (1 : R) = AlgHom.id R (BasePoly R) := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext; simp [scaleBase_C]
  · simp [scaleBase]

private noncomputable def liftBase {A : Type*} [Ring A] [Algebra R A] (B C : A)
    (hBC : B * C = C * B) : BasePoly R →ₐ[R] A :=
  Polynomial.eval₂AlgHom (Polynomial.aeval B) C fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact Commute.add_left hp₁ hp₂
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      exact Commute.mul_left (Algebra.commute_algebraMap_left r C)
        ((show Commute B C from hBC).pow_left n)

@[simp] private lemma liftBase_C {A : Type*} [Ring A] [Algebra R A] (B C : A) (hBC : B * C = C * B)
    (p : Polynomial R) : liftBase B C hBC (Polynomial.C p) = Polynomial.aeval B p := by
  simp [liftBase]

@[simp] private lemma liftBase_bBase {A : Type*} [Ring A] [Algebra R A] (B C : A)
    (hBC : B * C = C * B) : liftBase B C hBC (bBase : BasePoly R) = B := by simp [bBase]

@[simp] private lemma liftBase_cBase {A : Type*} [Ring A] [Algebra R A] (B C : A)
    (hBC : B * C = C * B) : liftBase B C hBC (cBase : BasePoly R) = C := by simp [liftBase, cBase]

/-- First Ore twist `σ_a : R[b, c] →ₐ[R] R[b, c]` scaling `b ↦ q b` and `c ↦ q c`. -/
@[no_expose] noncomputable def sigmaA (q : Rˣ) : BasePoly R →ₐ[R] BasePoly R := scaleBase (q : R)

private lemma sigmaA_apply (q : Rˣ) (p : BasePoly R) : sigmaA q p = scaleBase (q : R) p := rfl
end BaseAndStepOne

/-- First-stage Ore extension `R[b, c][a; σ_a, 0]`. -/
abbrev StepOne (R : Type*) [CommRing R] (q : Rˣ) : Type _ := OreExtension (sigmaA (R := R) q) 0
section SecondOreStep
variable {R : Type*} [CommRing R]
private lemma monomial_mul_stepOne (q : Rˣ) (m n : ℕ) (p₁ p₂ : BasePoly R) :
    OreExtension.monomial (σ := sigmaA q) (δ := 0) m p₁ *
      OreExtension.monomial (σ := sigmaA q) (δ := 0) n p₂ =
      OreExtension.monomial (m + n) (p₁ * scaleBase ((q : R) ^ m) p₂) := by
  have hX (k : ℕ) : (OreExtension.X (σ := sigmaA q) (δ := 0)) ^ k * OreExtension.C p₂ =
      OreExtension.C (scaleBase ((q : R) ^ k) p₂) * OreExtension.X ^ k := by
    induction k with
    | zero => simp [scaleBase_one]
    | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, OreExtension.X_mul_C,
        SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, sigmaA_apply,
        scaleBase_comp_apply, ← pow_succ', mul_assoc]
  rw [← OreExtension.C_mul_X_pow_eq_monomial, ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc,
    ← mul_assoc (OreExtension.X ^ m), hX, mul_assoc (OreExtension.C _), ← pow_add, ← mul_assoc,
    ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial]

/-- Second Ore twist `σ_d` on `StepOne R q` sending `b, c ↦ q⁻¹ b, q⁻¹ c` and `a ↦ a`. -/
@[no_expose] noncomputable def sigmaD (q : Rˣ) : StepOne R q →ₐ[R] StepOne R q :=
  OreExtension.liftAlgHom
    ((OreExtension.CAlgHom (σ := sigmaA q) (δ := 0)).comp (scaleBase ((q⁻¹ : Rˣ) : R)))
    (OreExtension.X (σ := sigmaA q) (δ := 0)) fun p ↦ by
      simp [sigmaA_apply, OreExtension.X_mul_C, scaleBase_comp_apply,
        mul_comm (q : R) ((q⁻¹ : Rˣ) : R)]

private lemma sigmaD_C (q : Rˣ) (p : BasePoly R) :
    sigmaD q (OreExtension.C p) = OreExtension.C (scaleBase ((q⁻¹ : Rˣ) : R) p) := by simp [sigmaD]

/-- The second Ore twist `sigmaD q` fixes the generator `OreExtension.X` (representing `a`). -/
@[simp] theorem sigmaD_X (q : Rˣ) :
    sigmaD q (OreExtension.X (σ := sigmaA q) (δ := 0)) = OreExtension.X := by simp [sigmaD]

private lemma sigmaD_monomial (q : Rˣ) (m : ℕ) (p : BasePoly R) :
    sigmaD q (OreExtension.monomial m p) =
      OreExtension.monomial m (scaleBase ((q⁻¹ : Rˣ) : R) p) := by
  rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, sigmaD_C, sigmaD_X,
    OreExtension.C_mul_X_pow_eq_monomial]

private noncomputable def deltaDTerm (q : Rˣ) : ℕ → BasePoly R →ₗ[R] StepOne R q
  | 0 => 0
  | m + 1 => (OreExtension.monomial (σ := sigmaA q) (δ := 0) m).comp
      ((-(q⁻¹ : Rˣ).val * ((q : R) ^ (2 * (m + 1)) - 1)) •
        ((LinearMap.mulRight R (bBase * cBase : BasePoly R)).comp
          (scaleBase ((q⁻¹ : Rˣ) : R)).toLinearMap))

private noncomputable def deltaDLinear (q : Rˣ) : StepOne R q →ₗ[R] StepOne R q :=
  (Finsupp.lsum R (deltaDTerm q)).comp
    ((OreExtension.leftCoeffLinearEquiv (σ := sigmaA q) (δ := 0)).toLinearMap.restrictScalars R)

private lemma deltaDLinear_monomial (q : Rˣ) (m : ℕ) (p : BasePoly R) :
    deltaDLinear q (OreExtension.monomial m p) = deltaDTerm q m p := by
  simp only [deltaDLinear, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, OreExtension.leftCoeffLinearEquiv_apply,
      OreExtension.toFinsupp_monomial,
    Finsupp.lsum_single]

private lemma deltaDLinear_zero (q : Rˣ) (p : BasePoly R) :
    deltaDLinear q (OreExtension.monomial 0 p) = 0 :=
  deltaDLinear_monomial q 0 p

private lemma deltaDLinear_succ (q : Rˣ) (m : ℕ) (p : BasePoly R) :
    deltaDLinear q (OreExtension.monomial (m + 1) p) = OreExtension.monomial m
      ((-(q⁻¹ : Rˣ).val * ((q : R) ^ (2 * (m + 1)) - 1)) •
        (scaleBase ((q⁻¹ : Rˣ) : R) p * (bBase * cBase))) :=
  deltaDLinear_monomial q (m + 1) p

/-- Skew derivation `δ_d : SigmaDerivation (sigmaD q)` with `δ_d(a) = -(q - q⁻¹) • (b * c)`. -/
@[no_expose] noncomputable def deltaD (q : Rˣ) : SigmaDerivation (sigmaD q) where
  toLinearMap := deltaDLinear q
  map_one' := by
    change deltaDLinear q (OreExtension.C 1) = 0
    rw [← OreExtension.monomial_zero_left, deltaDLinear_zero]
  leibniz' u v := by
    have hs1 (m : ℕ) (p : BasePoly R) : scaleBase ((q⁻¹ : Rˣ) : R) (scaleBase ((q : R) ^ (m + 1)) p)
        = scaleBase ((q : R) ^ m) p := by
      rw [scaleBase_comp_apply, pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
    have hs2 (m : ℕ) (p : BasePoly R) : scaleBase ((q : R) ^ (m + 1)) (scaleBase ((q⁻¹ : Rˣ) : R) p)
        = scaleBase ((q : R) ^ m) p := by
      rw [scaleBase_comp_apply, pow_succ', mul_comm (q : R), mul_assoc, Units.mul_inv, mul_one]
    have hbilin (m n : ℕ) (p₁ p₂ : BasePoly R) :
        deltaDLinear q (OreExtension.monomial m p₁ * OreExtension.monomial n p₂) =
          sigmaD q (OreExtension.monomial m p₁) * deltaDLinear q (OreExtension.monomial n p₂) +
            deltaDLinear q (OreExtension.monomial m p₁) * OreExtension.monomial n p₂ := by
      rcases m with _ | m <;> rcases n with _ | n
      · rw [monomial_mul_stepOne, zero_add, deltaDLinear_zero, deltaDLinear_zero, deltaDLinear_zero,
          mul_zero, zero_mul, add_zero]
      · simp only [monomial_mul_stepOne, zero_add, pow_zero, scaleBase_one, AlgHom.id_apply,
          sigmaD_monomial, deltaDLinear_zero, zero_mul, add_zero, deltaDLinear_succ, map_mul]
        congr 1; simp only [Algebra.smul_def]; ring
      · simp only [monomial_mul_stepOne, add_zero, sigmaD_monomial, deltaDLinear_zero, mul_zero,
          zero_add, deltaDLinear_succ, map_mul, hs1]; congr 1; simp only [Algebra.smul_def]; ring
      · have hsbc : scaleBase ((q : R) ^ (m + 1)) (bBase * cBase) =
            ((q : R) ^ (2 * (m + 1))) • (bBase * cBase) := by
          rw [map_mul, scaleBase_bBase, scaleBase_cBase, smul_mul_smul_comm, ← pow_add, two_mul]
        rw [monomial_mul_stepOne, show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega,
          deltaDLinear_succ, sigmaD_monomial, deltaDLinear_succ, deltaDLinear_succ,
          monomial_mul_stepOne, monomial_mul_stepOne, show m + (n + 1) = m + 1 + n by omega,
          ← map_add (OreExtension.monomial (σ := sigmaA q) (δ := 0) (m + 1 + n))]; congr 1
        rw [map_mul, hs1, map_smul, map_mul, hs2, hsbc]
        simp only [Algebra.smul_def, map_sub, map_one, map_mul, map_neg, map_pow, pow_add, pow_mul]
        ring
    have hmon (m : ℕ) (p₁ : BasePoly R) (w : StepOne R q) :
        deltaDLinear q (OreExtension.monomial m p₁ * w) =
          sigmaD q (OreExtension.monomial m p₁) * deltaDLinear q w +
            deltaDLinear q (OreExtension.monomial m p₁) * w := by
      induction w using OreExtension.induction_on with
      | zero => simp
      | add _ _ _ _ _ ihw => rw [mul_add, map_add, map_add, mul_add, mul_add, ihw, hbilin]; abel
    induction u using OreExtension.induction_on with
    | zero => simp
    | add _ _ _ _ _ ihu =>
      rw [add_mul, map_add, map_add, add_mul, map_add, add_mul, ihu, hmon]; abel

/-- The skew derivation `deltaD q` vanishes on the base subalgebra `R[b, c]`. -/
@[simp] theorem deltaD_C (q : Rˣ) (p : BasePoly R) : deltaD q (OreExtension.C p) = 0 := by
  change deltaDLinear q (OreExtension.C p) = 0
  rw [← OreExtension.monomial_zero_left]; exact deltaDLinear_zero q p

private lemma deltaD_X (q : Rˣ) : deltaD q (OreExtension.X (σ := sigmaA q) (δ := 0)) =
    OreExtension.C (-((q : R) - ((q⁻¹ : Rˣ) : R)) • (bBase * cBase)) := by
  rw [OreExtension.X_eq_monomial]; change deltaDLinear q (OreExtension.monomial 1 1) = _
  rw [deltaDLinear_succ, map_one, one_mul, OreExtension.monomial_zero_left]; congr 2
  calc -(q⁻¹ : Rˣ).val * ((q : R) ^ (2 * (0 + 1)) - 1)
      = -((((q⁻¹ : Rˣ) : R) * (q : R)) * (q : R) - ((q⁻¹ : Rˣ) : R)) := by ring
    _ = -((q : R) - ((q⁻¹ : Rˣ) : R)) := by rw [Units.inv_mul, one_mul]
end SecondOreStep
end QuantumMatrixTwo

/-- Manin's `$2 \times 2$ quantum matrix algebra` `(R[b, c][a; σ_a, 0])[d; σ_d, δ_d]`. -/
abbrev QuantumMatrixTwo (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  OreExtension (QuantumMatrixTwo.sigmaD (R := R) q) (QuantumMatrixTwo.deltaD (R := R) q)

namespace QuantumMatrixTwo
section GeneratorsAndBasis
variable {R : Type*} [CommRing R] (q : Rˣ)
/-- Additive group structure on `QuantumMatrixTwo R q`. -/
noncomputable instance instAddCommGroup : AddCommGroup (QuantumMatrixTwo R q) :=
  OreExtension.instAddCommGroup (k := R) (S := StepOne R q)

/-- Associative ring structure on `QuantumMatrixTwo R q`. -/
noncomputable instance instRing : Ring (QuantumMatrixTwo R q) :=
  OreExtension.instRing (k := R) (S := StepOne R q)

/-- Canonical `(1, 1)`-entry generator `a` of `QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def a : QuantumMatrixTwo R q :=
  OreExtension.C (σ := sigmaD q) (δ := deltaD q) (OreExtension.X (σ := sigmaA q) (δ := 0))

/-- Canonical `(1, 2)`-entry generator `b` of `QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def b : QuantumMatrixTwo R q :=
  OreExtension.C (σ := sigmaD q) (δ := deltaD q) (OreExtension.C (σ := sigmaA q) (δ := 0) bBase)

/-- Canonical `(2, 1)`-entry generator `c` of `QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def c : QuantumMatrixTwo R q :=
  OreExtension.C (σ := sigmaD q) (δ := deltaD q) (OreExtension.C (σ := sigmaA q) (δ := 0) cBase)

/-- Canonical `(2, 2)`-entry generator `d` of `QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def d : QuantumMatrixTwo R q :=
  OreExtension.X (σ := sigmaD q) (δ := deltaD q)

/-- The quantum determinant `det_q = a * d - q • (b * c)` in `QuantumMatrixTwo R q`. -/
noncomputable def qDet : QuantumMatrixTwo R q := a q * d q - (q : R) • (b q * c q)

/-- Definitional formula `qDet q = a q * d q - (q : R) • (b q * c q)`. -/
theorem qDet_def : qDet q = a q * d q - (q : R) • (b q * c q) := rfl

/-- Commutation relation `a * b = q • (b * a)` in `QuantumMatrixTwo R q`. -/
theorem a_mul_b : a q * b q = (q : R) • (b q * a q) := by
  dsimp only [a, b]; rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
    Pi.zero_apply, map_zero, add_zero, sigmaA_apply, scaleBase_bBase, map_smul, smul_mul_assoc,
    map_smul, OreExtension.C_mul]

/-- Commutation relation `a * c = q • (c * a)` in `QuantumMatrixTwo R q`. -/
theorem a_mul_c : a q * c q = (q : R) • (c q * a q) := by
  dsimp only [a, c]; rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
    Pi.zero_apply, map_zero, add_zero, sigmaA_apply, scaleBase_cBase, map_smul, smul_mul_assoc,
    map_smul, OreExtension.C_mul]

/-- Reversed commutation relation `d * b = q⁻¹ • (b * d)` in `QuantumMatrixTwo R q`. -/
theorem d_mul_b : d q * b q = ((q⁻¹ : Rˣ) : R) • (b q * d q) := by
  dsimp only [d, b]; rw [OreExtension.X_mul_C, sigmaD_C, deltaD_C, map_zero, add_zero,
    scaleBase_bBase, map_smul, map_smul, smul_mul_assoc]

/-- Commutation relation `b * d = q • (d * b)` in `QuantumMatrixTwo R q`. -/
theorem b_mul_d : b q * d q = (q : R) • (d q * b q) := by
  rw [d_mul_b, smul_smul, Units.mul_inv, one_smul]

/-- Reversed commutation relation `d * c = q⁻¹ • (c * d)` in `QuantumMatrixTwo R q`. -/
theorem d_mul_c : d q * c q = ((q⁻¹ : Rˣ) : R) • (c q * d q) := by
  dsimp only [d, c]; rw [OreExtension.X_mul_C, sigmaD_C, deltaD_C, map_zero, add_zero,
    scaleBase_cBase, map_smul, map_smul, smul_mul_assoc]

/-- Commutation relation `c * d = q • (d * c)` in `QuantumMatrixTwo R q`. -/
theorem c_mul_d : c q * d q = (q : R) • (d q * c q) := by
  rw [d_mul_c, smul_smul, Units.mul_inv, one_smul]

/-- Commutation relation `b * c = c * b` in `QuantumMatrixTwo R q`. -/
theorem b_mul_c : b q * c q = c q * b q := by
  dsimp only [b, c]; simp only [← OreExtension.C_mul, mul_comm bBase cBase]

/-- Reordered commutator relation `d * a = a * d - (q - q⁻¹) • (b * c)` in `QuantumMatrixTwo R q`.
-/
theorem d_mul_a : d q * a q = a q * d q - ((q : R) - ((q⁻¹ : Rˣ) : R)) • (b q * c q) := by
  dsimp only [d, a, b, c]; rw [OreExtension.X_mul_C, sigmaD_X, deltaD_X, neg_smul, map_neg,
    map_smul, OreExtension.C_mul, map_neg, map_smul, OreExtension.C_mul, ← sub_eq_add_neg]

/-- Commutator relation `a * d - d * a = (q - q⁻¹) • (b * c)` in `QuantumMatrixTwo R q`. -/
theorem a_mul_d_sub_d_mul_a :
    a q * d q - d q * a q = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (b q * c q) := by
  rw [d_mul_a, sub_sub_cancel]

/-- `(a q, b q, c q, d q)` forms a `$q$-quantum $2 \times 2$ matrix quadruple`. -/
theorem isQuantumMatrixQuadruple_generators : IsQuantumMatrixQuadruple q (a q) (b q) (c q) (d q) :=
  ⟨a_mul_b q, a_mul_c q, b_mul_d q, c_mul_d q, b_mul_c q, a_mul_d_sub_d_mul_a q⟩

/-- Ordered PBW monomial basis `{b^i c^j a^m d^n}_{(i, j, m, n) ∈ ℕ⁴}` of `QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def basis : Module.Basis (ℕ × ℕ × ℕ × ℕ) R (QuantumMatrixTwo R q) :=
  ((((Polynomial.basisMonomials R).smulTower (Polynomial.basisMonomials (Polynomial R))).smulTower
    (OreExtension.monomialBasis (σ := sigmaA q) (δ := 0))).smulTower
      (OreExtension.monomialBasis (σ := sigmaD q) (δ := deltaD q))).reindex
    ⟨fun u ↦ (u.1.1.1, u.1.1.2, u.1.2, u.2), fun v ↦ (((v.1, v.2.1), v.2.2.1), v.2.2.2),
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluating `QuantumMatrixTwo.basis q` at `(i, j, m, n)` yields `b^i * c^j * a^m * d^n`. -/
@[simp, grind =] theorem basis_apply (i j m n : ℕ) :
    basis q (i, j, m, n) = b q ^ i * c q ^ j * a q ^ m * d q ^ n := by
  have hb : ((Polynomial.X : Polynomial R) ^ i) • (Polynomial.X : BasePoly R) ^ j =
      (bBase : BasePoly R) ^ i * cBase ^ j := by
    rw [Polynomial.smul_eq_C_mul, bBase, cBase, ← map_pow]
  let C₁ := OreExtension.CAlgHom (σ := sigmaA q) (δ := 0)
  let C₂ := OreExtension.CAlgHom (σ := sigmaD q) (δ := deltaD q)
  simp only [basis, Module.Basis.reindex_apply, Equiv.coe_fn_symm_mk, Module.Basis.smulTower_apply,
    Polynomial.coe_basisMonomials, OreExtension.monomialBasis_apply, OreExtension.smul_eq_C_mul,
    ← OreExtension.X_pow_eq_monomial, ← Polynomial.X_pow_eq_monomial]
  rw [hb, ← OreExtension.CAlgHom_eq_C (σ := sigmaA q), map_mul C₁, map_pow C₁, map_pow C₁,
    ← OreExtension.CAlgHom_eq_C (σ := sigmaD q), map_mul C₂, map_mul C₂, map_pow C₂, map_pow C₂,
    map_pow C₂]; simp only [C₁, C₂, OreExtension.CAlgHom_eq_C]; rfl

/-- Over any nontrivial commutative ring `R`, `QuantumMatrixTwo R q` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (QuantumMatrixTwo R q) := inferInstance

/-- Whenever `(q : R) ≠ 1`, `QuantumMatrixTwo R q` is noncommutative (`a q * b q ≠ b q * a q`). -/
theorem a_mul_b_ne_b_mul_a {q : Rˣ} (hq : (q : R) ≠ 1) : a q * b q ≠ b q * a q := by
  have : Nontrivial R := ⟨⟨(q : R), 1, hq⟩⟩
  intro h; have hba : b q * a q = basis q (1, 0, 1, 0) := by simp [basis_apply]
  have hab := congrArg (fun z ↦ (basis q).repr z (1, 0, 1, 0)) h
  rw [a_mul_b, hba, map_smul, Module.Basis.repr_self] at hab; simp only [Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same] at hab; exact hq hab

/-- The four generators `{a q, b q, c q, d q}` generate `QuantumMatrixTwo R q` as an `R`-algebra.
-/
theorem adjoin_generators_eq_top :
    Algebra.adjoin R ({a q, b q, c q, d q} : Set (QuantumMatrixTwo R q)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  let S := Algebra.adjoin R ({a q, b q, c q, d q} : Set (QuantumMatrixTwo R q))
  have hmon (idx : ℕ × ℕ × ℕ × ℕ) : basis q idx ∈ S := by
    rcases idx with ⟨i, j, m, n⟩; rw [basis_apply]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem (Algebra.subset_adjoin (by simp)) i)
      (S.pow_mem (Algebra.subset_adjoin (by simp)) j))
      (S.pow_mem (Algebra.subset_adjoin (by simp)) m))
      (S.pow_mem (Algebra.subset_adjoin (by simp)) n)
  rw [← (basis q).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact S.toSubmodule.sum_mem fun idx _ ↦ S.toSubmodule.smul_mem _ (hmon idx)
end GeneratorsAndBasis

section UniversalLift
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {q : Rˣ}
private lemma mul_liftBase_eq_of_ab_ac {A11 A12 A21 : A}
    (hab : A11 * A12 = (q : R) • (A12 * A11)) (hac : A11 * A21 = (q : R) • (A21 * A11))
    (hbc : A12 * A21 = A21 * A12) (p : BasePoly R) :
    A11 * liftBase A12 A21 hbc p = liftBase A12 A21 hbc (scaleBase (q : R) p) * A11 := by
  have sc_b : SemiconjBy A11 A12 (algebraMap R A (q : R) * A12) := by
    rw [SemiconjBy, mul_assoc, ← Algebra.smul_def]; exact hab
  have sc_c : SemiconjBy A11 A21 (algebraMap R A (q : R) * A21) := by
    rw [SemiconjBy, mul_assoc, ← Algebra.smul_def]; exact hac
  have hpoly1 (f : Polynomial R) : A11 * Polynomial.aeval A12 f = Polynomial.aeval A12
      (Polynomial.aeval ((q : R) • (Polynomial.X : Polynomial R)) f) * A11 := by
    induction f using Polynomial.induction_on' with
    | add _ _ hf₁ hf₂ => rw [map_add, map_add, map_add, mul_add, add_mul, hf₁, hf₂]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
        map_smul, Polynomial.aeval_X, Algebra.smul_def, Algebra.left_comm, (sc_b.pow_right n).eq,
        mul_assoc]
  induction p using Polynomial.induction_on' with
  | add _ _ hp₁ hp₂ => rw [map_add, map_add, map_add, mul_add, add_mul, hp₁, hp₂]
  | monomial k f =>
    rw [show Polynomial.monomial k f = Polynomial.C f * cBase ^ k by
        rw [cBase, Polynomial.C_mul_X_pow_eq_monomial],
      map_mul, map_pow, liftBase_C, liftBase_cBase, map_mul, scaleBase_C, map_pow, scaleBase_cBase,
      map_mul, liftBase_C, map_pow, map_smul, liftBase_cBase, ← mul_assoc, hpoly1 f, mul_assoc,
      (sc_c.pow_right k).eq, ← Algebra.smul_def, ← mul_assoc]

private noncomputable def liftStepOne {A11 A12 A21 A22 : A}
    (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22) : StepOne R q →ₐ[R] A :=
  OreExtension.liftAlgHom (liftBase A12 A21 h.2.2.2.2.1) A11 fun p ↦ by
    simp [sigmaA_apply, mul_liftBase_eq_of_ab_ac h.1 h.2.1 h.2.2.2.2.1 p]

variable (A11 A12 A21 A22 : A) in
/-- Universal `R`-algebra lift out of `QuantumMatrixTwo R q` for `(A11, A12, A21, A22)`. -/
@[no_expose] noncomputable def lift (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22) :
    QuantumMatrixTwo R q →ₐ[R] A := OreExtension.liftAlgHom (liftStepOne h) A22 fun u ↦ by
  let S : Subalgebra R (StepOne R q) :=
    { carrier := {u | A22 * liftStepOne h u =
        liftStepOne h (sigmaD q u) * A22 + liftStepOne h (deltaD q u)}
      mul_mem' := fun hu₁ hu₂ ↦ by
        simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
        rw [map_mul (liftStepOne h), ← mul_assoc, hu₁, add_mul, mul_assoc, hu₂, mul_add,
          SigmaDerivation.leibniz, map_add (liftStepOne h), map_mul (liftStepOne h),
          map_mul (liftStepOne h), map_mul (sigmaD q), map_mul (liftStepOne h), ← mul_assoc]; abel
      one_mem' := by simp
      add_mem' := fun hu₁ hu₂ ↦ by
        simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
        rw [map_add, map_add, map_add, map_add, map_add, mul_add, add_mul, hu₁, hu₂]; abel
      algebraMap_mem' := fun r ↦ by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes, Algebra.commutes]
        have hd0 : deltaD q (algebraMap R (StepOne R q) r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, SigmaDerivation.map_one, smul_zero]
        rw [hd0, map_zero, add_zero] }
  change u ∈ S; refine OreExtension.induction_on_mul u (fun p ↦ ?_) ?_
    (fun _ _ hu₁ hu₂ ↦ S.add_mem hu₁ hu₂) (fun _ _ hu₁ hu₂ ↦ S.mul_mem hu₁ hu₂)
  · change A22 * liftStepOne h (OreExtension.C p) = _
    rw [sigmaD_C, deltaD_C, map_zero, add_zero]; dsimp only [liftStepOne]
    rw [OreExtension.liftAlgHom_C, OreExtension.liftAlgHom_C]
    exact mul_liftBase_eq_of_ab_ac (q := q⁻¹) h.mul_db h.mul_dc h.2.2.2.2.1 p
  · change A22 * liftStepOne h OreExtension.X = _; rw [sigmaD_X, deltaD_X]
    dsimp only [liftStepOne]; rw [OreExtension.liftAlgHom_X, OreExtension.liftAlgHom_C, map_smul,
      map_mul, liftBase_bBase, liftBase_cBase, h.mul_da, neg_smul, sub_eq_add_neg]
section LiftEval
variable {A11 A12 A21 A22 : A} (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22)
/-- Evaluation of `QuantumMatrixTwo.lift` on `a q`. -/
@[simp, grind =] theorem lift_a : lift A11 A12 A21 A22 h (a q) = A11 := by
  simp [lift, liftStepOne, a]

/-- Evaluation of `QuantumMatrixTwo.lift` on `b q`. -/
@[simp, grind =] theorem lift_b : lift A11 A12 A21 A22 h (b q) = A12 := by
  simp [lift, liftStepOne, b]

/-- Evaluation of `QuantumMatrixTwo.lift` on `c q`. -/
@[simp, grind =] theorem lift_c : lift A11 A12 A21 A22 h (c q) = A21 := by
  simp [lift, liftStepOne, c]

/-- Evaluation of `QuantumMatrixTwo.lift` on `d q`. -/
@[simp, grind =] theorem lift_d : lift A11 A12 A21 A22 h (d q) = A22 := by simp [lift, d]

/-- Evaluation of `QuantumMatrixTwo.lift` on the quantum determinant `qDet q`. -/
@[simp, grind =] theorem lift_qDet :
    lift A11 A12 A21 A22 h (qDet q) = A11 * A22 - (q : R) • (A12 * A21) := by
  rw [qDet_def, map_sub, map_mul, map_smul, map_mul, lift_a, lift_b, lift_c, lift_d]
end LiftEval
/-- Two `R`-algebra maps out of `QuantumMatrixTwo R q` agree iff they agree on `a, b, c, d`. -/
@[ext] theorem algHom_ext {f g : QuantumMatrixTwo R q →ₐ[R] A}
    (ha : f (a q) = g (a q)) (hb : f (b q) = g (b q))
    (hc : f (c q) = g (c q)) (hd : f (d q) = g (d q)) : f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_generators_eq_top q)
  rintro x (rfl | rfl | rfl | rfl); exacts [ha, hb, hc, hd]

/-- Uniqueness of `QuantumMatrixTwo.lift`. -/
theorem lift_unique {A11 A12 A21 A22 : A} (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22)
    {f : QuantumMatrixTwo R q →ₐ[R] A}
    (ha : f (a q) = A11) (hb : f (b q) = A12) (hc : f (c q) = A21) (hd : f (d q) = A22) :
    f = lift A11 A12 A21 A22 h := algHom_ext (ha.trans (lift_a h).symm) (hb.trans (lift_b h).symm)
  (hc.trans (lift_c h).symm) (hd.trans (lift_d h).symm)

variable (R) in
/-- Defining six FRT-Manin relations on `FreeAlgebra R (Fin 2 × Fin 2)`. -/
inductive Rel (q : Rˣ) : FreeAlgebra R (Fin 2 × Fin 2) → FreeAlgebra R (Fin 2 × Fin 2) → Prop
  /-- Relation `X₁₁ X₁₂ = q (X₁₂ X₁₁)`. -/
  | ab : Rel q (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (0, 1))
      ((q : R) • (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (0, 0)))
  /-- Relation `X₁₁ X₂₁ = q (X₂₁ X₁₁)`. -/
  | ac : Rel q (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (1, 0))
      ((q : R) • (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (0, 0)))
  /-- Relation `X₁₂ X₂₂ = q (X₂₂ X₁₂)`. -/
  | bd : Rel q (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 1))
      ((q : R) • (FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (0, 1)))
  /-- Relation `X₂₁ X₂₂ = q (X₂₂ X₂₁)`. -/
  | cd : Rel q (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (1, 1))
      ((q : R) • (FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (1, 0)))
  /-- Relation `X₁₂ X₂₁ = X₂₁ X₁₂`. -/
  | bc : Rel q (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 0))
      (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (0, 1))
  /-- Relation `X₁₁ X₂₂ - X₂₂ X₁₁ = (q - q⁻¹)(X₁₂ X₂₁)`. -/
  | ad : Rel q (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (1, 1) -
        FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (0, 0))
      (((q : R) - ((q⁻¹ : Rˣ) : R)) • (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 0)))

private noncomputable def genByIdx (q : Rˣ) (ij : Fin 2 × Fin 2) : QuantumMatrixTwo R q :=
  if ij.1 = 0 then (if ij.2 = 0 then a q else b q) else (if ij.2 = 0 then c q else d q)

variable (R) in
/-- Canonical `R`-algebra isomorphism `RingQuot (Rel R q) ≃ₐ[R] QuantumMatrixTwo R q`. -/
@[no_expose] noncomputable def presentedAlgEquiv (q : Rˣ) :
    RingQuot (Rel R q) ≃ₐ[R] QuantumMatrixTwo R q :=
  let mkQ := RingQuot.mkAlgHom R (Rel R q)
  let fwd : RingQuot (Rel R q) →ₐ[R] QuantumMatrixTwo R q :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (genByIdx q), by
      rintro _ _ (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)
      exacts [by simpa [genByIdx] using a_mul_b q, by simpa [genByIdx] using a_mul_c q,
        by simpa [genByIdx] using b_mul_d q, by simpa [genByIdx] using c_mul_d q,
        by simpa [genByIdx] using b_mul_c q, by simpa [genByIdx] using a_mul_d_sub_d_mul_a q]⟩
  let bwd : QuantumMatrixTwo R q →ₐ[R] RingQuot (Rel R q) :=
    lift (mkQ (FreeAlgebra.ι R (0, 0))) (mkQ (FreeAlgebra.ι R (0, 1)))
      (mkQ (FreeAlgebra.ι R (1, 0))) (mkQ (FreeAlgebra.ι R (1, 1)))
      ⟨by rw [← map_mul, ← map_mul, ← map_smul]; exact RingQuot.mkAlgHom_rel R Rel.ab,
       by rw [← map_mul, ← map_mul, ← map_smul]; exact RingQuot.mkAlgHom_rel R Rel.ac,
       by rw [← map_mul, ← map_mul, ← map_smul]; exact RingQuot.mkAlgHom_rel R Rel.bd,
       by rw [← map_mul, ← map_mul, ← map_smul]; exact RingQuot.mkAlgHom_rel R Rel.cd,
       by rw [← map_mul, ← map_mul]; exact RingQuot.mkAlgHom_rel R Rel.bc,
       by rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← map_smul]
          exact RingQuot.mkAlgHom_rel R Rel.ad⟩
  have hbwd_a : bwd (a q) = mkQ (FreeAlgebra.ι R (0, 0)) := lift_a _
  have hbwd_b : bwd (b q) = mkQ (FreeAlgebra.ι R (0, 1)) := lift_b _
  have hbwd_c : bwd (c q) = mkQ (FreeAlgebra.ι R (1, 0)) := lift_c _
  have hbwd_d : bwd (d q) = mkQ (FreeAlgebra.ι R (1, 1)) := lift_d _
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by simp [fwd, mkQ, hbwd_a, genByIdx]) (by simp [fwd, mkQ, hbwd_b, genByIdx])
      (by simp [fwd, mkQ, hbwd_c, genByIdx]) (by simp [fwd, mkQ, hbwd_d, genByIdx]))
    (by apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [fwd, mkQ, genByIdx, hbwd_a, hbwd_b, hbwd_c, hbwd_d])

/-- Forward action of `presentedAlgEquiv R q` on the free-algebra generators `ι (i, j)`. -/
@[simp, grind =] theorem presentedAlgEquiv_mk (q : Rˣ) (i j : Fin 2) :
    presentedAlgEquiv R q (RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R (i, j))) =
      if i = 0 then (if j = 0 then a q else b q) else (if j = 0 then c q else d q) := by
  fin_cases i <;> fin_cases j <;> simp [presentedAlgEquiv, genByIdx]

/-- Inverse action of `(presentedAlgEquiv R q).symm` on `a q`. -/
@[simp] theorem presentedAlgEquiv_symm_a (q : Rˣ) : (presentedAlgEquiv R q).symm (a q) =
    RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R (0, 0)) :=
  (presentedAlgEquiv R q).injective (by simp)

/-- Inverse action of `(presentedAlgEquiv R q).symm` on `b q`. -/
@[simp] theorem presentedAlgEquiv_symm_b (q : Rˣ) : (presentedAlgEquiv R q).symm (b q) =
    RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R (0, 1)) :=
  (presentedAlgEquiv R q).injective (by simp)

/-- Inverse action of `(presentedAlgEquiv R q).symm` on `c q`. -/
@[simp] theorem presentedAlgEquiv_symm_c (q : Rˣ) : (presentedAlgEquiv R q).symm (c q) =
    RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R (1, 0)) :=
  (presentedAlgEquiv R q).injective (by simp)

/-- Inverse action of `(presentedAlgEquiv R q).symm` on `d q`. -/
@[simp] theorem presentedAlgEquiv_symm_d (q : Rˣ) : (presentedAlgEquiv R q).symm (d q) =
    RingQuot.mkAlgHom R (Rel R q) (FreeAlgebra.ι R (1, 1)) :=
  (presentedAlgEquiv R q).injective (by simp)
end UniversalLift

section Bialgebra
variable {R : Type*} [CommRing R] (q : Rˣ)
/-- Matrix-multiplication comultiplication `R`-algebra map `Δ` on `QuantumMatrixTwo R q`. -/
noncomputable def comulAlgHom :
    QuantumMatrixTwo R q →ₐ[R] QuantumMatrixTwo R q ⊗[R] QuantumMatrixTwo R q :=
  lift (a q ⊗ₜ[R] a q + b q ⊗ₜ[R] c q) (a q ⊗ₜ[R] b q + b q ⊗ₜ[R] d q)
    (c q ⊗ₜ[R] a q + d q ⊗ₜ[R] c q) (c q ⊗ₜ[R] b q + d q ⊗ₜ[R] d q)
    (isQuantumMatrixQuadruple_generators q).tensorMul

/-- Uniqueness of `QuantumMatrixTwo.comulAlgHom`. -/
theorem comulAlgHom_unique
    {f : QuantumMatrixTwo R q →ₐ[R] QuantumMatrixTwo R q ⊗[R] QuantumMatrixTwo R q}
    (ha : f (a q) = a q ⊗ₜ[R] a q + b q ⊗ₜ[R] c q) (hb : f (b q) = a q ⊗ₜ[R] b q + b q ⊗ₜ[R] d q)
    (hc : f (c q) = c q ⊗ₜ[R] a q + d q ⊗ₜ[R] c q) (hd : f (d q) = c q ⊗ₜ[R] b q + d q ⊗ₜ[R] d q) :
    f = comulAlgHom q := lift_unique _ ha hb hc hd

/-- Identity-matrix counit `R`-algebra homomorphism `ε : QuantumMatrixTwo R q →ₐ[R] R`. -/
noncomputable def counitAlgHom : QuantumMatrixTwo R q →ₐ[R] R :=
  lift 1 0 0 1 (IsQuantumMatrixQuadruple.one_zero_zero_one q)

/-- Uniqueness of `QuantumMatrixTwo.counitAlgHom`. -/
theorem counitAlgHom_unique {f : QuantumMatrixTwo R q →ₐ[R] R}
    (ha : f (a q) = 1) (hb : f (b q) = 0) (hc : f (c q) = 0) (hd : f (d q) = 1) :
    f = counitAlgHom q := lift_unique _ ha hb hc hd

/-- Matrix-multiplication `R`-bialgebra structure on `QuantumMatrixTwo R q`. -/
noncomputable instance instBialgebra : Bialgebra R (QuantumMatrixTwo R q) :=
  Bialgebra.ofAlgHom (comulAlgHom q) (counitAlgHom q)
    (by refine algHom_ext ?_ ?_ ?_ ?_ <;>
          simp only [comulAlgHom, AlgHom.comp_apply, lift_a, lift_b, lift_c, lift_d, map_add,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
            Algebra.TensorProduct.assoc_tmul, add_tmul, tmul_add] <;> abel)
    (algHom_ext (by simp [comulAlgHom, counitAlgHom]) (by simp [comulAlgHom, counitAlgHom])
      (by simp [comulAlgHom, counitAlgHom]) (by simp [comulAlgHom, counitAlgHom]))
    (algHom_ext (by simp [comulAlgHom, counitAlgHom]) (by simp [comulAlgHom, counitAlgHom])
      (by simp [comulAlgHom, counitAlgHom]) (by simp [comulAlgHom, counitAlgHom]))

/-- Comultiplication on `a q`: `Δ(a) = a ⊗ a + b ⊗ c`. -/
@[simp, grind =] theorem comul_a : comul (R := R) (a q) = a q ⊗ₜ[R] a q + b q ⊗ₜ[R] c q := lift_a _

/-- Comultiplication on `b q`: `Δ(b) = a ⊗ b + b ⊗ d`. -/
@[simp, grind =] theorem comul_b : comul (R := R) (b q) = a q ⊗ₜ[R] b q + b q ⊗ₜ[R] d q := lift_b _

/-- Comultiplication on `c q`: `Δ(c) = c ⊗ a + d ⊗ c`. -/
@[simp, grind =] theorem comul_c : comul (R := R) (c q) = c q ⊗ₜ[R] a q + d q ⊗ₜ[R] c q := lift_c _

/-- Comultiplication on `d q`: `Δ(d) = c ⊗ b + d ⊗ d`. -/
@[simp, grind =] theorem comul_d : comul (R := R) (d q) = c q ⊗ₜ[R] b q + d q ⊗ₜ[R] d q := lift_d _

/-- Counit on `a q`: `ε(a) = 1`. -/
@[simp, grind =] theorem counit_a : counit (R := R) (a q) = 1 := lift_a _

/-- Counit on `b q`: `ε(b) = 0`. -/
@[simp, grind =] theorem counit_b : counit (R := R) (b q) = 0 := lift_b _

/-- Counit on `c q`: `ε(c) = 0`. -/
@[simp, grind =] theorem counit_c : counit (R := R) (c q) = 0 := lift_c _

/-- Counit on `d q`: `ε(d) = 1`. -/
@[simp, grind =] theorem counit_d : counit (R := R) (d q) = 1 := lift_d _

/-- Evaluation of `QuantumMatrixTwo.comulAlgHom q` agrees with `Coalgebra.comul`. -/
@[simp] theorem comulAlgHom_apply (x : QuantumMatrixTwo R q) : comulAlgHom q x = comul x := rfl

/-- Evaluation of `QuantumMatrixTwo.counitAlgHom q` agrees with `Coalgebra.counit`. -/
@[simp] theorem counitAlgHom_apply (x : QuantumMatrixTwo R q) : counitAlgHom q x = counit x := rfl

/-- Over `[Nontrivial R]`, `QuantumMatrixTwo R q` is non-cocommutative (`τ(Δ(b q)) ≠ Δ(b q)`). -/
theorem comm_comul_b_ne_comul_b [Nontrivial R] :
    TensorProduct.comm R (QuantumMatrixTwo R q) (QuantumMatrixTwo R q)
        (comul (R := R) (b q)) ≠ comul (R := R) (b q) := fun hcomm ↦ by
  have hφ := congrArg ((TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map ((basis q).coord (1, 0, 0, 0)) ((basis q).coord (0, 0, 1, 0))) hcomm
  rw [comul_b, show a q = basis q (0, 0, 1, 0) by simp, show b q = basis q (1, 0, 0, 0) by simp,
    show d q = basis q (0, 0, 0, 1) by simp] at hφ
  simp only [map_add, LinearMap.comp_apply, TensorProduct.comm_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, Module.Basis.coord_apply,
      Module.Basis.repr_self,
    Finsupp.single_apply, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false, false_and,
    ↓reduceIte, zero_smul, one_smul, add_zero] at hφ
end Bialgebra
end QuantumMatrixTwo

namespace TauCeti.QuantumPlane
section QuantumMatrixCoaction
variable {R : Type*} [CommRing R] (q : Rˣ)
/-- Unique `R`-algebra map `ρ : R_q[x, y] →ₐ[R] R_q[x, y] ⊗[R] M_q(2; R)` with
`x ↦ x ⊗ a + y ⊗ c` and `y ↦ x ⊗ b + y ⊗ d`. -/
noncomputable def quantumMatrixCoactAlgHom :
    QuantumPlane (q : R) →ₐ[R] QuantumPlane (q : R) ⊗[R] QuantumMatrixTwo R q :=
  lift (x (q : R) ⊗ₜ[R] QuantumMatrixTwo.a q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.c q)
    (x (q : R) ⊗ₜ[R] QuantumMatrixTwo.b q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.d q) <| by
    have hxy := x_mul_y (q : R); have hab := QuantumMatrixTwo.a_mul_b (R := R) q
    have hcd := QuantumMatrixTwo.c_mul_d (R := R) q
    have hcb := (QuantumMatrixTwo.b_mul_c (R := R) q).symm
    have had' := eq_add_of_sub_eq (QuantumMatrixTwo.a_mul_d_sub_d_mul_a (R := R) q)
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_add, hxy, hab, hcd,
      hcb, had', tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, sub_mul,
      Units.inv_mul]; module

/-- Action of `quantumMatrixCoactAlgHom q` on the generator `x`. -/
@[simp, grind =] theorem quantumMatrixCoactAlgHom_x : quantumMatrixCoactAlgHom q (x (q : R)) =
    x (q : R) ⊗ₜ[R] QuantumMatrixTwo.a q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.c q := lift_x _

/-- Action of `quantumMatrixCoactAlgHom q` on the generator `y`. -/
@[simp, grind =] theorem quantumMatrixCoactAlgHom_y : quantumMatrixCoactAlgHom q (y (q : R)) =
    x (q : R) ⊗ₜ[R] QuantumMatrixTwo.b q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.d q := lift_y _

/-- Uniqueness of `TauCeti.QuantumPlane.quantumMatrixCoactAlgHom`. -/
theorem quantumMatrixCoactAlgHom_unique
    {f : QuantumPlane (q : R) →ₐ[R] QuantumPlane (q : R) ⊗[R] QuantumMatrixTwo R q}
    (hx : f (x (q : R)) =
      x (q : R) ⊗ₜ[R] QuantumMatrixTwo.a q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.c q)
    (hy : f (y (q : R)) =
      x (q : R) ⊗ₜ[R] QuantumMatrixTwo.b q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.d q) :
    f = quantumMatrixCoactAlgHom q := algHom_ext (hx.trans (quantumMatrixCoactAlgHom_x q).symm)
  (hy.trans (quantumMatrixCoactAlgHom_y q).symm)

/-- Right `QuantumMatrixTwo R q`-comodule algebra structure on `TauCeti.QuantumPlane (q : R)`. -/
@[instance_reducible] noncomputable def quantumPlaneComoduleAlgebra :
    ComoduleAlgebra R (QuantumMatrixTwo R q) (QuantumPlane (q : R)) where
  coact := (quantumMatrixCoactAlgHom q).toLinearMap
  coassoc := by
    ext p; exact DFunLike.congr_fun (show ((Algebra.TensorProduct.assoc R R R (QuantumPlane (q : R))
          (QuantumMatrixTwo R q) (QuantumMatrixTwo R q)).toAlgHom.comp
        ((Algebra.TensorProduct.map (quantumMatrixCoactAlgHom q)
            (AlgHom.id R (QuantumMatrixTwo R q))).comp (quantumMatrixCoactAlgHom q))) =
        (Algebra.TensorProduct.map (AlgHom.id R (QuantumPlane (q : R)))
          (Bialgebra.comulAlgHom R (QuantumMatrixTwo R q))).comp (quantumMatrixCoactAlgHom q) by
      refine algHom_ext ?_ ?_ <;>
        simp only [AlgHom.comp_apply, quantumMatrixCoactAlgHom_x, quantumMatrixCoactAlgHom_y,
          map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
          QuantumMatrixTwo.comul_a, QuantumMatrixTwo.comul_b, QuantumMatrixTwo.comul_c,
          QuantumMatrixTwo.comul_d, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul,
          add_tmul, tmul_add] <;> abel) p
  lTensor_counit_comp_coact := by
    let ridAlg : QuantumPlane (q : R) ⊗[R] R →ₐ[R] QuantumPlane (q : R) :=
      Algebra.TensorProduct.rid R R (QuantumPlane (q : R))
    have heq : ridAlg.comp ((Algebra.TensorProduct.map (AlgHom.id R (QuantumPlane (q : R)))
        (Bialgebra.counitAlgHom R (QuantumMatrixTwo R q))).comp (quantumMatrixCoactAlgHom q)) =
          AlgHom.id R (QuantumPlane (q : R)) := algHom_ext (by simp [ridAlg]) (by simp [ridAlg])
    have hlin : (TensorProduct.rid R (QuantumPlane (q : R))).toLinearMap.comp
        (LinearMap.lTensor (QuantumPlane (q : R)) (counit (R := R))) =
        ridAlg.toLinearMap.comp (Algebra.TensorProduct.map (AlgHom.id R (QuantumPlane (q : R)))
          (Bialgebra.counitAlgHom R (QuantumMatrixTwo R q))).toLinearMap := by ext; rfl
    ext p; apply (TensorProduct.rid R (QuantumPlane (q : R))).injective
    simpa [ridAlg] using (LinearMap.congr_fun hlin (quantumMatrixCoactAlgHom q p)).trans
      (DFunLike.congr_fun heq p)
  coact_one := map_one (quantumMatrixCoactAlgHom q)
  coact_mul := map_mul (quantumMatrixCoactAlgHom q)

/-- Coaction of `quantumPlaneComoduleAlgebra q` on the generator `x`. -/
@[simp, grind =] theorem quantumPlaneComoduleAlgebra_coact_x :
    (quantumPlaneComoduleAlgebra q).coact (x (q : R)) =
      x (q : R) ⊗ₜ[R] QuantumMatrixTwo.a q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.c q := lift_x _

/-- Coaction of `quantumPlaneComoduleAlgebra q` on the generator `y`. -/
@[simp, grind =] theorem quantumPlaneComoduleAlgebra_coact_y :
    (quantumPlaneComoduleAlgebra q).coact (y (q : R)) =
      x (q : R) ⊗ₜ[R] QuantumMatrixTwo.b q + y (q : R) ⊗ₜ[R] QuantumMatrixTwo.d q := lift_y _
end QuantumMatrixCoaction
end TauCeti.QuantumPlane

namespace QuantumMatrixTwo
section DeterminantAndCofactors
variable {R : Type*} [CommRing R] (q : Rˣ)
/-- Alternative formula `qDet q = d q * a q - ((q⁻¹ : Rˣ) : R) • (b q * c q)`. -/
theorem qDet_eq_d_mul_a_sub : qDet q = d q * a q - ((q⁻¹ : Rˣ) : R) • (b q * c q) := by
  rw [qDet_def, d_mul_a, sub_smul]; abel

/-- Canonical $2 \times 2$ generator matrix `T = ((a, b), (c, d))` over `QuantumMatrixTwo R q`. -/
noncomputable def genMatrix : Matrix (Fin 2) (Fin 2) (QuantumMatrixTwo R q) :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a q else b q) else (if j = 0 then c q else d q)

/-- Quantum adjugate matrix `T̃ = ((d, -q⁻¹ b), (-q c, a))` over `QuantumMatrixTwo R q`. -/
noncomputable def adjugateMatrix : Matrix (Fin 2) (Fin 2) (QuantumMatrixTwo R q) :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then d q else -(((q⁻¹ : Rˣ) : R) • b q))
    else (if j = 0 then -((q : R) • c q) else a q)

/-- `(0, 0)`-entry of `genMatrix q` is `a q`. -/
@[simp] theorem genMatrix_00 : genMatrix q 0 0 = a q := rfl

/-- `(0, 1)`-entry of `genMatrix q` is `b q`. -/
@[simp] theorem genMatrix_01 : genMatrix q 0 1 = b q := rfl

/-- `(1, 0)`-entry of `genMatrix q` is `c q`. -/
@[simp] theorem genMatrix_10 : genMatrix q 1 0 = c q := rfl

/-- `(1, 1)`-entry of `genMatrix q` is `d q`. -/
@[simp] theorem genMatrix_11 : genMatrix q 1 1 = d q := rfl

/-- `(0, 0)`-entry of `adjugateMatrix q` is `d q`. -/
@[simp] theorem adjugateMatrix_00 : adjugateMatrix q 0 0 = d q := rfl

/-- `(0, 1)`-entry of `adjugateMatrix q` is `-q⁻¹ • b q`. -/
@[simp] theorem adjugateMatrix_01 : adjugateMatrix q 0 1 = -(((q⁻¹ : Rˣ) : R) • b q) := rfl

/-- `(1, 0)`-entry of `adjugateMatrix q` is `-q • c q`. -/
@[simp] theorem adjugateMatrix_10 : adjugateMatrix q 1 0 = -((q : R) • c q) := rfl

/-- `(1, 1)`-entry of `adjugateMatrix q` is `a q`. -/
@[simp] theorem adjugateMatrix_11 : adjugateMatrix q 1 1 = a q := rfl

/-- Right quantum Laplace cofactor identity `T * T̃ = qDet q • 1`. -/
@[simp] theorem genMatrix_mul_adjugateMatrix : genMatrix q * adjugateMatrix q =
    qDet q • (1 : Matrix (Fin 2) (Fin 2) (QuantumMatrixTwo R q)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, Fin.one_eq_zero_iff, ↓reduceIte, genMatrix_00,
      genMatrix_01, genMatrix_10, genMatrix_11, adjugateMatrix_00, adjugateMatrix_01,
      adjugateMatrix_10, adjugateMatrix_11, smul_eq_mul, mul_one, mul_zero, mul_neg, mul_smul_comm]
  · rw [← sub_eq_add_neg, ← qDet_def]
  · rw [a_mul_b, smul_smul, Units.inv_mul, one_smul, neg_add_cancel]
  · rw [c_mul_d, add_neg_cancel]; simp
  · rw [← b_mul_c, add_comm, ← sub_eq_add_neg, ← qDet_eq_d_mul_a_sub]

/-- Left quantum Laplace cofactor identity `T̃ * T = qDet q • 1`. -/
@[simp] theorem adjugateMatrix_mul_genMatrix : adjugateMatrix q * genMatrix q =
    qDet q • (1 : Matrix (Fin 2) (Fin 2) (QuantumMatrixTwo R q)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, Fin.one_eq_zero_iff, ↓reduceIte, genMatrix_00,
      genMatrix_01, genMatrix_10, genMatrix_11, adjugateMatrix_00, adjugateMatrix_01,
      adjugateMatrix_10, adjugateMatrix_11, smul_eq_mul, mul_one, mul_zero, neg_mul, smul_mul_assoc]
  · rw [← sub_eq_add_neg, ← qDet_eq_d_mul_a_sub]
  · rw [d_mul_b, add_neg_cancel]
  · rw [a_mul_c, neg_add_cancel]; simp
  · rw [← b_mul_c, add_comm, ← sub_eq_add_neg, ← qDet_def]

/-- Centrality of the quantum determinant: `qDet q ∈ Subalgebra.center R (QuantumMatrixTwo R q)`. -/
theorem qDet_mem_center : qDet q ∈ Subalgebra.center R (QuantumMatrixTwo R q) := by
  have hassoc : (genMatrix q * adjugateMatrix q) * genMatrix q =
      genMatrix q * (adjugateMatrix q * genMatrix q) := Matrix.mul_assoc _ _ _
  rw [genMatrix_mul_adjugateMatrix, adjugateMatrix_mul_genMatrix, smul_mul_assoc, one_mul] at hassoc
  have hrhs (i j : Fin 2) : (genMatrix q * (qDet q • 1)) i j = genMatrix q i j * qDet q := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Subalgebra.mem_center_iff]; intro y
  have hy : y ∈ Algebra.adjoin R ({a q, b q, c q, d q} : Set _) := by
    rw [adjoin_generators_eq_top]; trivial
  refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ Algebra.commutes r (qDet q))
    (fun _ _ _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
    (fun _ _ _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) hy
  rcases hx with rfl | rfl | rfl | rfl
  exacts [(hrhs 0 0).symm.trans (congrArg (fun M ↦ M 0 0) hassoc.symm),
    (hrhs 0 1).symm.trans (congrArg (fun M ↦ M 0 1) hassoc.symm),
    (hrhs 1 0).symm.trans (congrArg (fun M ↦ M 1 0) hassoc.symm),
    (hrhs 1 1).symm.trans (congrArg (fun M ↦ M 1 1) hassoc.symm)]

/-- Counit of the quantum determinant: `ε(qDet q) = 1`. -/
@[simp, grind =] theorem counit_qDet : counit (R := R) (qDet q) = 1 := by
  rw [← counitAlgHom_apply, qDet_def, map_sub, map_mul, map_smul, map_mul]; simp

/-- Comultiplication of the quantum determinant: `Δ(qDet q) = qDet q ⊗ₜ qDet q`. -/
@[simp, grind =] theorem comul_qDet : comul (R := R) (qDet q) = qDet q ⊗ₜ[R] qDet q := by
  rcases isQuantumMatrixQuadruple_generators (R := R) q with ⟨hab, hac, hbd, hcd, hbc, had⟩
  have had' := eq_add_of_sub_eq had; have hcb := hbc.symm
  rw [← comulAlgHom_apply, qDet_def, map_sub, map_mul, map_smul, map_mul]
  simp only [comulAlgHom_apply, comul_a, comul_b, comul_c, comul_d, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, smul_add, sub_tmul, tmul_sub, hab, hac, hbd, hcd, hcb,
    had', add_tmul, tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
    mul_sub, sub_mul, Units.mul_inv, Units.inv_mul]; module

/-- The quantum determinant `qDet q` is group-like in `QuantumMatrixTwo R q`. -/
theorem isGroupLikeElem_qDet : IsGroupLikeElem R (qDet q) := ⟨counit_qDet q, comul_qDet q⟩

/-- Two-sided ideal `I_q = ⟨qDet q - 1⟩` of `QuantumMatrixTwo R q`. -/
noncomputable def detIdeal : Ideal (QuantumMatrixTwo R q) := Ideal.span {qDet q - 1}

/-- Equational definition of `QuantumMatrixTwo.detIdeal`. -/
theorem detIdeal_def : detIdeal q = Ideal.span {qDet q - 1} := rfl

/-- `detIdeal q` is a two-sided ideal of `QuantumMatrixTwo R q`. -/
instance instIsTwoSidedDetIdeal : (detIdeal q).IsTwoSided where
  mul_mem_of_left {z} w hz := by
    refine Submodule.span_induction (p := fun z _ ↦ z * w ∈ detIdeal q) ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact (detIdeal q).add_mem hu hv)
      (fun x _ _ hu ↦ by rw [smul_eq_mul, mul_assoc]; exact (detIdeal q).mul_mem_left x hu) hz
    rintro _ rfl; rw [show (qDet q - 1) * w = w * (qDet q - 1) by
      rw [sub_mul, mul_sub, one_mul, mul_one,
        (Subalgebra.mem_center_iff.mp (qDet_mem_center q) w).symm]]
    exact (detIdeal q).mul_mem_left w (Ideal.subset_span rfl)

/-- The underlying `R`-submodule of `detIdeal q` is a coideal of `QuantumMatrixTwo R q`. -/
instance instIsCoidealDetIdeal : ((detIdeal q).restrictScalars R).IsCoideal where
  counit_eq_zero {x} hx := by
    refine Submodule.span_induction (p := fun x _ ↦ counit (R := R) x = 0) ?_ (map_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, Bialgebra.counit_mul, hu, mul_zero]) hx
    rintro _ rfl; rw [map_sub, counit_qDet, Bialgebra.counit_one, sub_self]
  map_mkQ_comul_eq_zero {x} hx := by
    let Φ := (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (detIdeal q))
      (Ideal.Quotient.mkₐ R (detIdeal q))).comp (Bialgebra.comulAlgHom R (QuantumMatrixTwo R q))
    change Φ x = 0; refine Submodule.span_induction (p := fun x _ ↦ Φ x = 0) ?_ (map_zero Φ)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hx
    rintro _ rfl; have hdet1 : Ideal.Quotient.mkₐ R (detIdeal q) (qDet q) = 1 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (detIdeal q)),
        ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    simp [Φ, hdet1, Algebra.TensorProduct.one_def]
end DeterminantAndCofactors
end QuantumMatrixTwo

/-- Coordinate quantum special linear group `SL_q(2; R)` as `QuantumMatrixTwo R q ⧸ detIdeal q`. -/
abbrev QuantumSL2 (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  QuantumMatrixTwo R q ⧸ QuantumMatrixTwo.detIdeal q

namespace QuantumSL2
section HopfStructure
variable {R : Type*} [CommRing R] (q : Rˣ)
/-- Canonical surjective quotient `R`-bialgebra map `π : QuantumMatrixTwo R q →ₐc[R] QuantumSL2`. -/
noncomputable def mkBialgHom : QuantumMatrixTwo R q →ₐc[R] QuantumSL2 R q :=
  Bialgebra.Quotient.mkBialgHom (R := R) (QuantumMatrixTwo.detIdeal q)

/-- Evaluation of `QuantumSL2.mkBialgHom q` agrees with `Ideal.Quotient.mk`. -/
theorem mkBialgHom_apply (x : QuantumMatrixTwo R q) :
    mkBialgHom q x = Ideal.Quotient.mk (QuantumMatrixTwo.detIdeal q) x := rfl

/-- Surjectivity of `QuantumSL2.mkBialgHom q`. -/
theorem mkBialgHom_surjective : Function.Surjective (mkBialgHom (R := R) q) :=
  Bialgebra.Quotient.mkBialgHom_surjective (QuantumMatrixTwo.detIdeal q)

/-- Image generator `ā` in `QuantumSL2 R q`. -/
noncomputable def a : QuantumSL2 R q := mkBialgHom q (QuantumMatrixTwo.a q)

/-- Image generator `b̄` in `QuantumSL2 R q`. -/
noncomputable def b : QuantumSL2 R q := mkBialgHom q (QuantumMatrixTwo.b q)

/-- Image generator `c̄` in `QuantumSL2 R q`. -/
noncomputable def c : QuantumSL2 R q := mkBialgHom q (QuantumMatrixTwo.c q)

/-- Image generator `d̄` in `QuantumSL2 R q`. -/
noncomputable def d : QuantumSL2 R q := mkBialgHom q (QuantumMatrixTwo.d q)

/-- The quantum determinant `qDet q` maps to `1` in `QuantumSL2 R q`. -/
theorem mkBialgHom_qDet : mkBialgHom q (QuantumMatrixTwo.qDet q) = 1 := by
  rw [mkBialgHom_apply, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (QuantumMatrixTwo.detIdeal q)),
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

/-- Determinant-`1` relation `ā * d̄ - q • (b̄ * c̄) = 1` in `QuantumSL2 R q`. -/
theorem a_mul_d_sub_q_b_mul_c : a q * d q - (q : R) • (b q * c q) = 1 := by
  rw [← mkBialgHom_qDet q, QuantumMatrixTwo.qDet_def, map_sub, map_mul, map_smul, map_mul]; rfl

/-- Alternative determinant-`1` relation `d̄ * ā - q⁻¹ • (b̄ * c̄) = 1` in `QuantumSL2 R q`. -/
theorem d_mul_a_sub_qInv_b_mul_c : d q * a q - ((q⁻¹ : Rˣ) : R) • (b q * c q) = 1 := by
  rw [← mkBialgHom_qDet q, QuantumMatrixTwo.qDet_eq_d_mul_a_sub, map_sub, map_mul, map_smul,
    map_mul]; rfl

/-- The image generators `(ā, b̄, c̄, d̄)` form a `$q$-quantum $2 \times 2$ matrix quadruple`. -/
theorem isQuantumMatrixQuadruple_generators : IsQuantumMatrixQuadruple q (a q) (b q) (c q) (d q) :=
  (QuantumMatrixTwo.isQuantumMatrixQuadruple_generators q).map (mkBialgHom q).toAlgHom

/-- Universal `R`-algebra lift out of `QuantumSL2 R q` for determinant-`1` quadruples. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra R A] (A11 A12 A21 A22 : A)
    (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22)
    (hdet : A11 * A22 - (q : R) • (A12 * A21) = 1) : QuantumSL2 R q →ₐ[R] A :=
  Ideal.Quotient.liftₐ (QuantumMatrixTwo.detIdeal q) (QuantumMatrixTwo.lift A11 A12 A21 A22 h) <| by
    intro x hx; refine Submodule.span_induction
      (p := fun x _ ↦ QuantumMatrixTwo.lift A11 A12 A21 A22 h x = 0) ?_ (map_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hx
    rintro _ rfl; rw [map_sub, map_one, QuantumMatrixTwo.lift_qDet, hdet, sub_self]
section LiftSL2Eval
variable {A : Type*} [Ring A] [Algebra R A] {A11 A12 A21 A22 : A}
  (h : IsQuantumMatrixQuadruple q A11 A12 A21 A22) (hdet : A11 * A22 - (q : R) • (A12 * A21) = 1)
/-- Evaluation of `QuantumSL2.lift` on `a q`. -/
@[simp, grind =] theorem lift_a : lift q A11 A12 A21 A22 h hdet (a q) = A11 :=
  QuantumMatrixTwo.lift_a h

/-- Evaluation of `QuantumSL2.lift` on `b q`. -/
@[simp, grind =] theorem lift_b : lift q A11 A12 A21 A22 h hdet (b q) = A12 :=
  QuantumMatrixTwo.lift_b h

/-- Evaluation of `QuantumSL2.lift` on `c q`. -/
@[simp, grind =] theorem lift_c : lift q A11 A12 A21 A22 h hdet (c q) = A21 :=
  QuantumMatrixTwo.lift_c h

/-- Evaluation of `QuantumSL2.lift` on `d q`. -/
@[simp, grind =] theorem lift_d : lift q A11 A12 A21 A22 h hdet (d q) = A22 :=
  QuantumMatrixTwo.lift_d h
end LiftSL2Eval
/-- Two `R`-algebra maps out of `QuantumSL2 R q` agree iff they agree on `a, b, c, d`. -/
@[ext] theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {f g : QuantumSL2 R q →ₐ[R] A}
    (ha : f (a q) = g (a q)) (hb : f (b q) = g (b q))
    (hc : f (c q) = g (c q)) (hd : f (d q) = g (d q)) : f = g :=
  Ideal.Quotient.algHom_ext R (QuantumMatrixTwo.algHom_ext ha hb hc hd)

/-- The four image generators `{ā, b̄, c̄, d̄}` generate `QuantumSL2 R q` as an `R`-algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin R ({a q, b q, c q, d q} : Set (QuantumSL2 R q)) = ⊤ := by
  rw [eq_top_iff]; rintro y -; obtain ⟨x, rfl⟩ := mkBialgHom_surjective q y
  let S := Algebra.adjoin R ({a q, b q, c q, d q} : Set (QuantumSL2 R q))
  change mkBialgHom q x ∈ S; refine Algebra.adjoin_induction (fun _ hw ↦ ?_)
    (fun r ↦ by rw [AlgHomClass.commutes]; exact S.algebraMap_mem r)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact S.add_mem hu hv)
    (fun _ _ _ _ hu hv ↦ by rw [map_mul]; exact S.mul_mem hu hv)
    (show x ∈ Algebra.adjoin R ({QuantumMatrixTwo.a q, QuantumMatrixTwo.b q,
        QuantumMatrixTwo.c q, QuantumMatrixTwo.d q} : Set _) by
      rw [QuantumMatrixTwo.adjoin_generators_eq_top]; trivial)
  rcases hw with rfl | rfl | rfl | rfl <;> exact Algebra.subset_adjoin (by simp [a, b, c, d])

/-- Comultiplication on `ā`: `Δ(ā) = ā ⊗ ā + b̄ ⊗ c̄`. -/
@[simp, grind =] theorem comul_a : comul (R := R) (a q) = a q ⊗ₜ[R] a q + b q ⊗ₜ[R] c q := by
  simp [a, b, c, mkBialgHom_apply]

/-- Comultiplication on `b̄`: `Δ(b̄) = ā ⊗ b̄ + b̄ ⊗ d̄`. -/
@[simp, grind =] theorem comul_b : comul (R := R) (b q) = a q ⊗ₜ[R] b q + b q ⊗ₜ[R] d q := by
  simp [a, b, d, mkBialgHom_apply]

/-- Comultiplication on `c̄`: `Δ(c̄) = c̄ ⊗ ā + d̄ ⊗ c̄`. -/
@[simp, grind =] theorem comul_c : comul (R := R) (c q) = c q ⊗ₜ[R] a q + d q ⊗ₜ[R] c q := by
  simp [a, c, d, mkBialgHom_apply]

/-- Comultiplication on `d̄`: `Δ(d̄) = c̄ ⊗ b̄ + d̄ ⊗ d̄`. -/
@[simp, grind =] theorem comul_d : comul (R := R) (d q) = c q ⊗ₜ[R] b q + d q ⊗ₜ[R] d q := by
  simp [b, c, d, mkBialgHom_apply]

/-- Counit on `ā`: `ε(ā) = 1`. -/
@[simp, grind =] theorem counit_a : counit (R := R) (a q) = 1 := by simp [a, mkBialgHom_apply]

/-- Counit on `b̄`: `ε(b̄) = 0`. -/
@[simp, grind =] theorem counit_b : counit (R := R) (b q) = 0 := by simp [b, mkBialgHom_apply]

/-- Counit on `c̄`: `ε(c̄) = 0`. -/
@[simp, grind =] theorem counit_c : counit (R := R) (c q) = 0 := by simp [c, mkBialgHom_apply]

/-- Counit on `d̄`: `ε(d̄) = 1`. -/
@[simp, grind =] theorem counit_d : counit (R := R) (d q) = 1 := by simp [d, mkBialgHom_apply]

/-- Antipode as an `R`-algebra map `S : QuantumSL2 R q →ₐ[R] (QuantumSL2 R q)ᵐᵒᵖ`. -/
@[no_expose] noncomputable def antipodeAlgHomOp : QuantumSL2 R q →ₐ[R] (QuantumSL2 R q)ᵐᵒᵖ :=
  let h := isQuantumMatrixQuadruple_generators (R := R) q
  lift q (MulOpposite.op (d q)) (MulOpposite.op (-(((q⁻¹ : Rˣ) : R) • b q)))
    (MulOpposite.op (-((q : R) • c q))) (MulOpposite.op (a q))
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply MulOpposite.unop_injective <;>
          simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
            MulOpposite.unop_smul, neg_mul, mul_neg, smul_neg, neg_neg, smul_mul_assoc,
            mul_smul_comm, smul_smul]
        · rw [h.2.2.1, smul_smul, Units.inv_mul, one_smul, mul_comm (q : R), Units.inv_mul,
            one_smul]
        · rw [h.2.2.2.1, smul_smul]
        · rw [h.1, smul_smul, mul_comm ((q⁻¹ : Rˣ) : R) (q : R)]
        · rw [h.2.1, smul_smul]
        · rw [h.2.2.2.2.1, mul_comm ((q⁻¹ : Rˣ) : R) (q : R)]
        · rw [h.2.2.2.2.2, Units.inv_mul, mul_one, ← h.2.2.2.2.1]) <| by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_smul, MulOpposite.unop_one, neg_mul, mul_neg, smul_neg, neg_neg,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← h.2.2.2.2.1, Units.inv_mul, mul_one, a_mul_d_sub_q_b_mul_c]

@[simp] private lemma antipodeAlgHomOp_a : antipodeAlgHomOp q (a q) = MulOpposite.op (d q) := by
  dsimp only [antipodeAlgHomOp]; exact lift_a _ _ _

@[simp] private lemma antipodeAlgHomOp_b :
    antipodeAlgHomOp q (b q) = MulOpposite.op (-(((q⁻¹ : Rˣ) : R) • b q)) := by
  dsimp only [antipodeAlgHomOp]; exact lift_b _ _ _

@[simp] private lemma antipodeAlgHomOp_c :
    antipodeAlgHomOp q (c q) = MulOpposite.op (-((q : R) • c q)) := by
  dsimp only [antipodeAlgHomOp]; exact lift_c _ _ _

@[simp] private lemma antipodeAlgHomOp_d : antipodeAlgHomOp q (d q) = MulOpposite.op (a q) := by
  dsimp only [antipodeAlgHomOp]; exact lift_d _ _ _

/-- Canonical `R`-Hopf algebra structure on `QuantumSL2 R q` ($\mathrm{SL}_q(2; R)$). -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (QuantumSL2 R q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeAlgHomOp q) (adjoin_generators_eq_top q)
    (by have h := isQuantumMatrixQuadruple_generators (R := R) q
        rintro x (rfl | rfl | rfl | rfl) <;>
          simp only [comul_a, comul_b, comul_c, comul_d, counit_a, counit_b, counit_c, counit_d,
            map_add, LinearMap.rTensor_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            antipodeAlgHomOp_a, antipodeAlgHomOp_b, antipodeAlgHomOp_c, antipodeAlgHomOp_d,
            LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op,
            LinearMap.mul'_apply, Algebra.linearMap_apply, map_one, map_zero, neg_mul,
            smul_mul_assoc]
        · rw [← sub_eq_add_neg, d_mul_a_sub_qInv_b_mul_c]
        · rw [h.mul_db, add_neg_cancel]
        · rw [h.2.1, neg_add_cancel]
        · rw [← h.2.2.2.2.1, add_comm, ← sub_eq_add_neg, a_mul_d_sub_q_b_mul_c])
    (by have h := isQuantumMatrixQuadruple_generators (R := R) q
        rintro x (rfl | rfl | rfl | rfl) <;>
          simp only [comul_a, comul_b, comul_c, comul_d, counit_a, counit_b, counit_c, counit_d,
            map_add, LinearMap.lTensor_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            antipodeAlgHomOp_a, antipodeAlgHomOp_b, antipodeAlgHomOp_c, antipodeAlgHomOp_d,
            LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op,
            LinearMap.mul'_apply, Algebra.linearMap_apply, map_one, map_zero, mul_neg,
            mul_smul_comm]
        · rw [← sub_eq_add_neg, a_mul_d_sub_q_b_mul_c]
        · rw [h.1, smul_smul, Units.inv_mul, one_smul, neg_add_cancel]
        · rw [h.2.2.2.1, add_neg_cancel]
        · rw [← h.2.2.2.2.1, add_comm, ← sub_eq_add_neg, d_mul_a_sub_qInv_b_mul_c])

/-- Antipode on `ā`: `S(ā) = d̄`. -/
@[simp, grind =] theorem antipode_a : HopfAlgebra.antipode R (a q) = d q := by
  change (antipodeAlgHomOp q (a q)).unop = _; simp

/-- Antipode on `b̄`: `S(b̄) = -q⁻¹ • b̄`. -/
@[simp, grind =] theorem antipode_b : HopfAlgebra.antipode R (b q) = -(((q⁻¹ : Rˣ) : R) • b q) := by
  change (antipodeAlgHomOp q (b q)).unop = _; simp

/-- Antipode on `c̄`: `S(c̄) = -q • c̄`. -/
@[simp, grind =] theorem antipode_c : HopfAlgebra.antipode R (c q) = -((q : R) • c q) := by
  change (antipodeAlgHomOp q (c q)).unop = _; simp

/-- Antipode on `d̄`: `S(d̄) = ā`. -/
@[simp, grind =] theorem antipode_d : HopfAlgebra.antipode R (d q) = a q := by
  change (antipodeAlgHomOp q (d q)).unop = _; simp

/-- Square of the antipode on `ā`: `S(S(ā)) = ā`. -/
theorem antipode_sq_a :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (a q)) = a q := by simp

/-- Square of the antipode on `b̄`: `S(S(b̄)) = (q⁻¹)² • b̄`. -/
theorem antipode_sq_b : HopfAlgebra.antipode R (HopfAlgebra.antipode R (b q)) =
    (((q⁻¹ : Rˣ) ^ 2 : Rˣ) : R) • b q := by simp [sq, smul_smul]

/-- Square of the antipode on `c̄`: `S(S(c̄)) = q² • c̄`. -/
theorem antipode_sq_c : HopfAlgebra.antipode R (HopfAlgebra.antipode R (c q)) =
    ((q ^ 2 : Rˣ) : R) • c q := by simp [sq, smul_smul]

/-- Square of the antipode on `d̄`: `S(S(d̄)) = d̄`. -/
theorem antipode_sq_d :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (d q)) = d q := by simp

private noncomputable def scaleDiagAlgHom (u : Rˣ) : QuantumSL2 R q →ₐ[R] QuantumSL2 R q :=
  let h := isQuantumMatrixQuadruple_generators (R := R) q
  lift q (a q) (((u⁻¹ : Rˣ) : R) • b q) ((u : R) • c q) (d q)
    ⟨by rw [mul_smul_comm, h.1, smul_mul_assoc, smul_comm],
     by rw [mul_smul_comm, h.2.1, smul_mul_assoc, smul_comm],
     by rw [smul_mul_assoc, h.2.2.1, mul_smul_comm, smul_comm],
     by rw [smul_mul_assoc, h.2.2.2.1, mul_smul_comm, smul_comm],
     by rw [smul_mul_smul_comm, smul_mul_smul_comm (u : R), mul_comm ((u⁻¹ : Rˣ) : R) (u : R),
          h.2.2.2.2.1],
     by rw [smul_mul_smul_comm, Units.inv_mul, one_smul, h.2.2.2.2.2]⟩
    (by rw [smul_mul_smul_comm, Units.inv_mul, one_smul, a_mul_d_sub_q_b_mul_c])

/-- Square of the antipode `S²` as an `R`-algebra automorphism of `QuantumSL2 R q`. -/
@[no_expose] noncomputable def antipodeSqAlgEquiv : QuantumSL2 R q ≃ₐ[R] QuantumSL2 R q :=
  AlgEquiv.ofAlgHom (scaleDiagAlgHom q (q ^ 2)) (scaleDiagAlgHom q ((q⁻¹ : Rˣ) ^ 2))
    (algHom_ext q (by simp [scaleDiagAlgHom])
      (by simp [scaleDiagAlgHom, smul_smul, inv_pow, ← mul_pow])
      (by simp [scaleDiagAlgHom, smul_smul, ← mul_pow]) (by simp [scaleDiagAlgHom]))
    (algHom_ext q (by simp [scaleDiagAlgHom])
      (by simp [scaleDiagAlgHom, smul_smul, inv_pow, ← mul_pow])
      (by simp [scaleDiagAlgHom, smul_smul, ← mul_pow]) (by simp [scaleDiagAlgHom]))

/-- Evaluation of `antipodeSqAlgEquiv q` agrees with `S ∘ S`. -/
@[simp, grind =] theorem antipodeSqAlgEquiv_apply (x : QuantumSL2 R q) :
    antipodeSqAlgEquiv q x = HopfAlgebra.antipode R (HopfAlgebra.antipode R x) := by
  let sSqAlg : QuantumSL2 R q →ₐ[R] QuantumSL2 R q :=
    AlgHom.ofLinearMap ((HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)) (by simp)
      (fun _ _ ↦ by simp [HopfAlgebra.antipode_mul_antidistrib])
  exact DFunLike.congr_fun (show (antipodeSqAlgEquiv q : QuantumSL2 R q →ₐ[R] _) = sSqAlg from
    algHom_ext q (by simp [antipodeSqAlgEquiv, scaleDiagAlgHom, sSqAlg])
      (by simp [antipodeSqAlgEquiv, scaleDiagAlgHom, sSqAlg, sq, smul_smul])
      (by simp [antipodeSqAlgEquiv, scaleDiagAlgHom, sSqAlg, sq, smul_smul])
      (by simp [antipodeSqAlgEquiv, scaleDiagAlgHom, sSqAlg])) x

/-- Inverse action `(antipodeSqAlgEquiv q).symm (a q) = a q`. -/
@[simp] theorem antipodeSqAlgEquiv_symm_a : (antipodeSqAlgEquiv q).symm (a q) = a q :=
  (antipodeSqAlgEquiv q).injective (by simp)

/-- Inverse action `(antipodeSqAlgEquiv q).symm (b q) = q² • b q`. -/
@[simp] theorem antipodeSqAlgEquiv_symm_b :
    (antipodeSqAlgEquiv q).symm (b q) = ((q ^ 2 : Rˣ) : R) • b q :=
  (antipodeSqAlgEquiv q).injective (by
    rw [AlgEquiv.apply_symm_apply, map_smul, antipodeSqAlgEquiv_apply, antipode_sq_b, smul_smul]
    simp [← Units.val_mul, ← mul_pow])

/-- Inverse action `(antipodeSqAlgEquiv q).symm (c q) = (q⁻¹)² • c q`. -/
@[simp] theorem antipodeSqAlgEquiv_symm_c :
    (antipodeSqAlgEquiv q).symm (c q) = (((q⁻¹ : Rˣ) ^ 2 : Rˣ) : R) • c q :=
  (antipodeSqAlgEquiv q).injective (by
    rw [AlgEquiv.apply_symm_apply, map_smul, antipodeSqAlgEquiv_apply, antipode_sq_c, smul_smul]
    simp [← Units.val_mul, ← mul_pow])

/-- Inverse action `(antipodeSqAlgEquiv q).symm (d q) = d q`. -/
@[simp] theorem antipodeSqAlgEquiv_symm_d : (antipodeSqAlgEquiv q).symm (d q) = d q :=
  (antipodeSqAlgEquiv q).injective (by simp)

/-- Diagonal torus specialization `QuantumSL2 R q →ₐ[R] R` sending `(ā, b̄, c̄, d̄)` to
`(u, 0, 0, u⁻¹)`. -/
noncomputable def torusAlgHom (u : Rˣ) : QuantumSL2 R q →ₐ[R] R :=
  lift q (u : R) 0 0 ((u⁻¹ : Rˣ) : R)
    ⟨by simp, by simp, by simp, by simp, by simp, by simp [mul_comm (u : R) ((u⁻¹ : Rˣ) : R)]⟩
    (by simp)

/-- Evaluation of `torusAlgHom q u` on `a q`. -/
@[simp, grind =] theorem torusAlgHom_a (u : Rˣ) : torusAlgHom q u (a q) = (u : R) := lift_a _ _ _

/-- Evaluation of `torusAlgHom q u` on `b q`. -/
@[simp, grind =] theorem torusAlgHom_b (u : Rˣ) : torusAlgHom q u (b q) = 0 := lift_b _ _ _

/-- Evaluation of `torusAlgHom q u` on `c q`. -/
@[simp, grind =] theorem torusAlgHom_c (u : Rˣ) : torusAlgHom q u (c q) = 0 := lift_c _ _ _

/-- Evaluation of `torusAlgHom q u` on `d q`. -/
@[simp, grind =] theorem torusAlgHom_d (u : Rˣ) :
    torusAlgHom q u (d q) = ((u⁻¹ : Rˣ) : R) := lift_d _ _ _

/-- Classical `q = 1` upper triangular specialization `QuantumSL2 R 1 →ₐ[R] R`. -/
noncomputable def upperTriangularAlgHom : QuantumSL2 R 1 →ₐ[R] R :=
  lift 1 1 1 0 1 ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ (by simp)

/-- Evaluation of `upperTriangularAlgHom` on `a 1`. -/
@[simp, grind =] theorem upperTriangularAlgHom_a :
    upperTriangularAlgHom (a (1 : Rˣ) : QuantumSL2 R 1) = 1 := lift_a _ _ _

/-- Evaluation of `upperTriangularAlgHom` on `b 1`. -/
@[simp, grind =] theorem upperTriangularAlgHom_b :
    upperTriangularAlgHom (b (1 : Rˣ) : QuantumSL2 R 1) = 1 := lift_b _ _ _

/-- Evaluation of `upperTriangularAlgHom` on `c 1`. -/
@[simp, grind =] theorem upperTriangularAlgHom_c :
    upperTriangularAlgHom (c (1 : Rˣ) : QuantumSL2 R 1) = 0 := lift_c _ _ _

/-- Evaluation of `upperTriangularAlgHom` on `d 1`. -/
@[simp, grind =] theorem upperTriangularAlgHom_d :
    upperTriangularAlgHom (d (1 : Rˣ) : QuantumSL2 R 1) = 1 := lift_d _ _ _

/-- Upper triangular `2 × 2` matrix map `QuantumSL2 R q →ₐ[R] Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def upperTriangularMatrixAlgHom : QuantumSL2 R q →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  let eA : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (q : R) else 0) else (if j = 0 then 0 else 1)
  let eB : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else 0
  let eD : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((q⁻¹ : Rˣ) : R) else 0) else (if j = 0 then 0 else 1)
  lift q eA eB 0 eD
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [eA, eB, Matrix.mul_apply, Fin.sum_univ_two],
     by simp,
     by ext i j; fin_cases i <;> fin_cases j <;> simp [eB, eD, Matrix.mul_apply, Fin.sum_univ_two],
     by simp, by simp,
     by ext i j; fin_cases i <;> fin_cases j <;>
          simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (q : R) ((q⁻¹ : Rˣ) : R)]⟩
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [eA, eD, Matrix.mul_apply, Fin.sum_univ_two])

/-- `(0, 1)`-entry of `upperTriangularMatrixAlgHom q (b q)` equals `1`. -/
@[simp, grind =] theorem upperTriangularMatrixAlgHom_b_01 :
    upperTriangularMatrixAlgHom q (b q) 0 1 = 1 := by
  have hb : upperTriangularMatrixAlgHom q (b q) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (0 : R) else 1) else 0 := by
    dsimp only [upperTriangularMatrixAlgHom]; exact lift_b _ _ _
  rw [hb]; rfl

/-- Over any nontrivial commutative ring `R`, `QuantumSL2 R q` is nontrivial (`1 ≠ 0`). -/
instance instNontrivial [Nontrivial R] : Nontrivial (QuantumSL2 R q) :=
  (torusAlgHom q 1).domain_nontrivial

/-- Whenever `(q : R) ^ 2 ≠ 1`, the squared antipode on `QuantumSL2 R q` satisfies `S ∘ S ≠ id`. -/
theorem antipode_comp_antipode_ne_id {q : Rˣ} (hq : (q : R) ^ 2 ≠ 1) :
    (HopfAlgebra.antipode R (A := QuantumSL2 R q)).comp
        (HopfAlgebra.antipode R (A := QuantumSL2 R q)) ≠ LinearMap.id := by
  intro h; have hb := LinearMap.congr_fun h (b q)
  simp only [LinearMap.comp_apply, antipode_sq_b, LinearMap.id_apply] at hb
  have hmat := congrArg (fun x ↦ upperTriangularMatrixAlgHom q x 0 1) hb
  simp only [map_smul, Matrix.smul_apply, upperTriangularMatrixAlgHom_b_01, smul_eq_mul, mul_one,
    Units.val_pow_eq_pow_val] at hmat
  exact hq (calc (q : R) ^ 2 = (q : R) ^ 2 * 1 := (mul_one _).symm
    _ = (q : R) ^ 2 * (((q⁻¹ : Rˣ) : R) ^ 2) := by rw [← hmat]
    _ = ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 := (mul_pow _ _ 2).symm
    _ = 1 := by rw [Units.mul_inv, one_pow])
end HopfStructure
end QuantumSL2
