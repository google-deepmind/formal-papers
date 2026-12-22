/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.GroupAlgebra
public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.HaarFactorization
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Form

import Mathlib.Analysis.Complex.Norm
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Unitary Weingarten Calculus on `U(n)`

This module proves the unitary Weingarten integration formula for polynomial expectations against
the normalized Haar probability measure `TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)` for
**all** dimensions `n : ℕ` and **all** degrees `k, l : ℕ` (including high-degree moments `k > n`):

1. **Degree-mismatch vanishing (`k ≠ l`)**: translating by a scalar phase `e^{iθ} I_n ∈ U(n)` shows
   that `∫ U, (∏ r, U_{i_r, j_r}) (∏ s, conj (U_{i'_s, j'_s})) dU = 0`.
2. **General Weingarten formula (`k = l`)**: via Haar averaging on `(ℂⁿ)^{⊗k}`, Weyl's unitarian
   trick, and Schur–Weyl duality, for **any** `w : Equiv.Perm (Fin k) → ℂ` satisfying the
   generalized inverse equation `G_{k, n} * w * G_{k, n} = G_{k, n}`,
   `∫ U, (∏ r, U_{i_r, j_r}) (∏ r, conj (U_{i'_r, j'_r})) dU` equals
   `∑ σ, ∑ τ, (∏ r, δ(i (σ r), i' r)) * (∏ r, δ(j (τ r), j' r)) * w (τ⁻¹ * σ)`,
   which simplifies to `w (σ * τ⁻¹)` whenever `w` is a class function.
3. **Canonical `weingartenFun` specializations**: instantiating `w` as
   `Weingarten.weingartenFun (n : ℂ)` holds unconditionally for all `k, n : ℕ`, and for `k ≤ n`
   yields the standard Haar-expectation representations of `Wg_{k, n}`.

## Main declarations

* `ProbabilityTheory.integral_prod_mul_conj_unitaryGroup_haarProb_eq_zero_of_ne`: vanishing of
  unbalanced unitary monomial expectations (`k ≠ l`).
* `ProbabilityTheory.integral_prod_mul_conj_unitaryGroup_haarProb`: general unitary Weingarten
  formula for any `w` satisfying `G_{k, n} * w * G_{k, n} = G_{k, n}`.
* `ProbabilityTheory.integral_prod_mul_conj_unitaryGroup_haarProb_of_isClassFun`: class-function
  form with `w (σ * τ⁻¹)`.
* `ProbabilityTheory.integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun`: specialization
  to `Weingarten.weingartenFun (n : ℂ)` for all `k, n : ℕ`.
* `ProbabilityTheory.weingartenFun_eq_integral_haarProb`,
  `ProbabilityTheory.weingartenFun_eq_integral_haarProb_row`: Haar expectation formulas for
  `Wg_{k, n}` when `k ≤ n`.

## References

* Benoît Collins, Sho Matsumoto, *Weingarten Calculus with Virtual Isometries*, arXiv:2510.21186
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Weingarten
open scoped BigOperators Matrix TensorProduct

namespace ProbabilityTheory

section DegreeMismatch

/-- A unimodular scalar `c : ℂ` (`‖c‖ = 1`) embeds as the scalar unitary matrix `c • 1 ∈ U(n)`. -/
private def scalarUnitary (n : ℕ) (c : ℂ) (hc : ‖c‖ = 1) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨c • (1 : Matrix (Fin n) (Fin n) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hmul : c * starRingEnd ℂ c = 1 := by
      rw [mul_comm, ← RCLike.star_def, RCLike.star_def, Complex.conj_mul', hc,
        Complex.ofReal_one, one_pow]
    simp [Matrix.mul_apply, Matrix.one_apply, hmul]⟩

@[simp]
private lemma scalarUnitary_coe (n : ℕ) (c : ℂ) (hc : ‖c‖ = 1) :
    (scalarUnitary n c hc : Matrix (Fin n) (Fin n) ℂ) = c • 1 :=
  rfl

/-- Unbalanced polynomial expectations on `U(n)` vanish: if `k ≠ l`, then
`∫ U, (∏ r : Fin k, U_{i r, j r}) * (∏ s : Fin l, conj (U_{i' s, j' s})) ∂haarProb U(n) = 0`. -/
theorem integral_prod_mul_conj_unitaryGroup_haarProb_eq_zero_of_ne {n k l : ℕ} (hkl : k ≠ l)
    (i j : Fin k → Fin n) (i' j' : Fin l → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (i r) (j r)) *
          (∏ s : Fin l, starRingEnd ℂ (U.val (i' s) (j' s)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) = 0 := by
  let θ : ℝ := Real.pi / ((k : ℝ) - (l : ℝ))
  let c : ℂ := Complex.exp (Complex.I * θ)
  have hc : ‖c‖ = 1 := by
    simp [c]
  let W : Matrix.unitaryGroup (Fin n) ℂ := scalarUnitary n c hc
  let f : Matrix.unitaryGroup (Fin n) ℂ → ℂ := fun U ↦
    (∏ r : Fin k, U.val (i r) (j r)) *
      (∏ s : Fin l, starRingEnd ℂ (U.val (i' s) (j' s)))
  have hshift :
      (∫ U, f (W * U) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) =
        ∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) :=
    integral_mul_left_eq_self f W
  have hfactor : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      f (W * U) = (c ^ k * (starRingEnd ℂ c) ^ l) * f U := fun U ↦ by
    have hentry : ∀ a b : Fin n, (W * U).val a b = c * U.val a b := fun a b ↦ by
      simp [W, Submonoid.coe_mul]
    simp only [f, hentry, map_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hphase : c ^ k * (starRingEnd ℂ c) ^ l = -1 := by
    have hstar : starRingEnd ℂ c = Complex.exp (-(Complex.I * θ)) := by
      simp [c, ← Complex.exp_conj, mul_comm]
    rw [hstar, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    have hklR : (k : ℝ) - (l : ℝ) ≠ 0 := by
      intro h
      exact hkl (Nat.cast_injective (sub_eq_zero.mp h))
    have hexp : (k : ℂ) * (Complex.I * θ) + (l : ℂ) * -(Complex.I * θ) =
        Real.pi * Complex.I := by
      have hsub : ((k : ℂ) - (l : ℂ)) * (θ : ℂ) = (Real.pi : ℂ) := by
        have hsubR : ((k : ℝ) - (l : ℝ)) * θ = Real.pi := by
          dsimp only [θ]
          field_simp [hklR]
        exact_mod_cast hsubR
      calc (k : ℂ) * (Complex.I * θ) + (l : ℂ) * -(Complex.I * θ)
          = ((k : ℂ) - (l : ℂ)) * (θ : ℂ) * Complex.I := by ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hsub]
    rw [hexp, Complex.exp_pi_mul_I]
  have hneg :
      (∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) =
        -(∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) := by
    calc
      (∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
          = ∫ U, f (W * U) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := hshift.symm
      _ = ∫ U, (-1 : ℂ) * f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          change f (W * U) = -1 * f U
          rw [hfactor U, hphase]
      _ = -(∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) := by
          rw [integral_const_mul]
          ring
  exact CharZero.eq_neg_self_iff.mp hneg

end DegreeMismatch

section WeingartenProof

/-- Equivalence between `σ`-invariant maps `Fin k → Fin n` and maps out of the orbit quotient. -/
private def invFunEquivOrbitFun {n k : ℕ} (σ : Equiv.Perm (Fin k)) :
    {a : Fin k → Fin n // ∀ i : Fin k, a (σ.symm i) = a i} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) where
  toFun a q := Quotient.liftOn' q a.val fun x y hxy ↦ by
    obtain ⟨m, hm⟩ := hxy
    have hstep : ∀ z : Fin k, a.val (σ z) = a.val z := fun z ↦ by
      have h := a.property (σ z)
      simpa using h.symm
    have hzpow : ∀ z : Fin k, ∀ m : ℤ, a.val ((σ ^ m) z) = a.val z := by
      intro z m
      induction m using Int.induction_on with
      | zero => simp
      | succ t ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep, ih]
      | pred t ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        have hsymm : a.val (σ⁻¹ ((σ ^ (-t : ℤ)) z)) = a.val ((σ ^ (-t : ℤ)) z) := a.property _
        rw [hsymm, ih]
    rw [← hm, hzpow x m]
  invFun g := ⟨fun i ↦ g (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i), fun i ↦
    congrArg g (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid σ) (σ.symm i) i ⟨(1 : ℤ), by simp⟩)⟩
  left_inv a := by ext i; rfl
  right_inv g := by
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl

/-- Trace of `TauCeti.permTensorAction ℂ n k σ` equals `Weingarten.gramFun (n : ℂ) σ`. -/
private lemma trace_permTensorAction_eq_gramFun {n k : ℕ} (σ : Equiv.Perm (Fin k)) :
    LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ)) (TauCeti.permTensorAction ℂ n k σ) =
      Weingarten.gramFun (n : ℂ) σ := by
  classical
  let b := TauCeti.tensorPowerBasis ℂ n k
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ a : Fin k → Fin n,
      LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k σ) a a =
        if ∀ i : Fin k, a (σ.symm i) = a i then (1 : ℂ) else 0 := fun a ↦ by
    rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis]
    change b.repr (b fun i ↦ a (σ.symm i)) a = _
    rw [Module.Basis.repr_self]
    by_cases h : (fun i ↦ a (σ.symm i)) = a
    · have h' : ∀ i, a (σ.symm i) = a i := congrFun h
      simp [h']
    · have h' : ¬∀ i, a (σ.symm i) = a i := fun hf ↦ h (funext hf)
      simp [h', Ne.symm h]
  have hsum : ∑ a : Fin k → Fin n,
      LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k σ) a a =
        ∑ a : Fin k → Fin n, if ∀ i : Fin k, a (σ.symm i) = a i then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ hdiag a
  change (∑ a : Fin k → Fin n, LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k σ) a a) = _
  rw [hsum, Finset.sum_boole]
  have hcard :
      (Finset.univ.filter fun a : Fin k → Fin n ↦ ∀ i : Fin k, a (σ.symm i) = a i).card =
        n ^ TauCeti.orbitCount σ := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (invFunEquivOrbitFun (n := n) σ), Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, TauCeti.orbitCount_def]
  rw [hcard, Weingarten.gramFun_def]
  push_cast
  rfl

private lemma tensorPowerBasis_orthonormal {n k : ℕ} (a b : Fin k → Fin n) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k
        (TauCeti.tensorPowerBasis ℂ n k a) (TauCeti.tensorPowerBasis ℂ n k b) =
      if a = b then 1 else 0 := by
  simp only [TauCeti.tensorPowerBasis_apply, TauCeti.tensorPowerForm_tprod_tprod]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp [dotProduct, Pi.single_apply]
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hab
    simp only [hab, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simp [dotProduct, Pi.single_apply, hr.symm]

private lemma tensorPowerForm_tensorPowerRep_basis {n k : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin k → Fin n) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.tensorPowerBasis ℂ n k i)
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) (TauCeti.tensorPowerBasis ℂ n k j)) =
      ∏ r : Fin k, U.val (i r) (j r) := by
  simp only [TauCeti.tensorPowerBasis_apply, TauCeti.tensorPowerRep,
    Representation.tensorPower_apply, PiTensorProduct.map_tprod,
    TauCeti.tensorPowerForm_tprod_tprod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [TauCeti.stdRep_apply, Unitary.val_toUnits_apply, dotProduct, Matrix.mulVec_single,
    Pi.single_apply]

private lemma tensorPowerForm_tensorPowerRep_inv_basis {n k : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (j' i' : Fin k → Fin n) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.tensorPowerBasis ℂ n k j')
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) (TauCeti.tensorPowerBasis ℂ n k i')) =
      ∏ r : Fin k, starRingEnd ℂ (U.val (i' r) (j' r)) := by
  have hstar : star (Unitary.toUnits U) = Unitary.toUnits U⁻¹ := by
    ext a b
    simp [Unitary.val_toUnits_apply]
  rw [← hstar, ← TauCeti.tensorPowerForm_tensorPowerRep_apply]
  have hsymm := congrArg (starRingEnd ℂ) <|
    (TauCeti.isSymm_tensorPowerForm (𝕜 := ℂ) (n := n) (d := k)).eq
      (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) (TauCeti.tensorPowerBasis ℂ n k j'))
      (TauCeti.tensorPowerBasis ℂ n k i')
  rw [Complex.conj_conj, tensorPowerForm_tensorPowerRep_basis, map_prod] at hsymm
  exact hsymm

private lemma tensorPowerForm_linearMap_matrix {n k : ℕ}
    (T : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) (a c : Fin k → Fin n) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.tensorPowerBasis ℂ n k a)
        (T (TauCeti.tensorPowerBasis ℂ n k c)) =
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ n k)
        (TauCeti.tensorPowerBasis ℂ n k) T a c := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  conv_lhs => rw [← b.sum_repr (T (b c))]
  simp only [map_sum, map_smul, smul_eq_mul]
  have hterm : ∀ x : Fin k → Fin n,
      (b.repr (T (b c))) x * TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) (b x) =
        if x = a then (b.repr (T (b c))) a else 0 := fun x ↦ by
    rw [tensorPowerBasis_orthonormal]
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [LinearMap.toMatrix_apply]

private lemma continuous_finset_sum_c {α ι β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_c {α ι β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CommMonoid β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_unitaryGroup_matrix_coeff {n k : ℕ}
    (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) (v w : ⨂[ℂ]^k (Fin n → ℂ)) :
    Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k v
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w) := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  have h_entry : ∀ x y : Fin k → Fin n, Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y)) := by
    intro x y
    have hsplit : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y)) =
          ∑ p : Fin k → Fin n, ∑ q : Fin k → Fin n,
            (∏ r : Fin k, U.val (x r) (p r)) * LinearMap.toMatrix b b A p q *
              (∏ r : Fin k, starRingEnd ℂ (U.val (y r) (q r))) := by
      intro U
      have hinner : ∀ q : Fin k → Fin n,
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U)) (A (b q))) =
            ∑ p : Fin k → Fin n,
              (∏ r : Fin k, U.val (x r) (p r)) * LinearMap.toMatrix b b A p q := fun q ↦ by
        conv_lhs => arg 2; arg 2; rw [← b.sum_repr (A (b q))]
        simp only [map_sum, map_smul, smul_eq_mul, LinearMap.toMatrix_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp : TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) (b p)) =
            ∏ r : Fin k, U.val (x r) (p r) :=
          tensorPowerForm_tensorPowerRep_basis U x p
        rw [hp, mul_comm]
      simp only [LinearMap.comp_apply]
      conv_lhs =>
        arg 2; arg 2
        rw [← b.sum_repr (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) (b y))]
      simp only [map_sum, map_smul, smul_eq_mul, hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hq : b.repr (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) (b y)) q =
          ∏ r : Fin k, starRingEnd ℂ (U.val (y r) (q r)) := by
        have hmat :
            LinearMap.toMatrix b b (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) q y =
              b.repr (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) (b y)) q :=
          LinearMap.toMatrix_apply _ _ _ _ _
        rw [← hmat, ← tensorPowerForm_linearMap_matrix]
        exact tensorPowerForm_tensorPowerRep_inv_basis U q y
      rw [hq]
      ring
    simp_rw [hsplit]
    refine continuous_finset_sum_c _ fun p _ ↦ continuous_finset_sum_c _ fun q _ ↦ ?_
    have hU : ∀ r s : Fin n, Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ ↦ U.val r s :=
      fun r s ↦ Continuous.matrix_elem continuous_subtypeVal r s
    refine ((continuous_finset_prod_c _ fun r _ ↦ hU (x r) (p r)).mul continuous_const).mul ?_
    exact continuous_finset_prod_c _ fun r _ ↦ Complex.continuous_conj.comp (hU (y r) (q r))
  have hexpand : (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k v
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w)) =
      fun U ↦ ∑ x : Fin k → Fin n, ∑ y : Fin k → Fin n,
        star (b.repr v x) * b.repr w y *
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y)) := by
    funext U
    have hv : TauCeti.tensorPowerForm (𝕜 := ℂ) n k v
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w) =
        ∑ x : Fin k → Fin n, star (b.repr v x) *
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        RCLike.star_def]
    rw [hv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => arg 2; arg 2; rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hexpand]
  refine continuous_finset_sum_c _ fun x _ ↦ continuous_finset_sum_c _ fun y _ ↦ ?_
  exact continuous_const.mul (h_entry x y)

private lemma integrable_unitaryGroup_matrix_coeff {n k : ℕ}
    (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) (v w : ⨂[ℂ]^k (Fin n → ℂ)) :
    Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k v
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) :=
  (continuous_unitaryGroup_matrix_coeff A v w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Haar average of `U ↦ U^{⊗k} ∘ A ∘ (U⁻¹)^{⊗k}` on `End_ℂ((ℂⁿ)^{⊗k})`, constructed via its
integrated matrix entries in the orthonormal monomial basis. -/
private def haarConjugateAvg (n k : ℕ) (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) :
    Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ)) :=
  (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ n k) (TauCeti.tensorPowerBasis ℂ n k)).symm
    (Matrix.of fun a c ↦
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.tensorPowerBasis ℂ n k a)
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹))
            (TauCeti.tensorPowerBasis ℂ n k c))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))

private lemma tensorPowerForm_haarConjugateAvg {n k : ℕ}
    (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) (v w : ⨂[ℂ]^k (Fin n → ℂ)) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k v (haarConjugateAvg n k A w) =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k v
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  have hbasis : ∀ x y : Fin k → Fin n,
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x) (haarConjugateAvg n k A (b y)) =
        ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y))
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := fun x y ↦ by
    rw [tensorPowerForm_linearMap_matrix, haarConjugateAvg, LinearEquiv.apply_symm_apply,
      Matrix.of_apply]
  have hv_lhs : TauCeti.tensorPowerForm (𝕜 := ℂ) n k v (haarConjugateAvg n k A w) =
      ∑ x : Fin k → Fin n, star (b.repr v x) *
        ∑ y : Fin k → Fin n, b.repr w y *
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x) (haarConjugateAvg n k A (b y)) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    conv_lhs => arg 2; arg 2; rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hv_lhs]
  simp_rw [hbasis]
  have hint_y : ∀ x : Fin k → Fin n,
      (∑ y : Fin k → Fin n, b.repr w y * ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        ∑ y : Fin k → Fin n, b.repr w y *
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b x)
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b y))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := fun x ↦ by
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum _ fun y _ ↦
      (integrable_unitaryGroup_matrix_coeff A (b x) (b y)).const_mul _).symm
  simp_rw [hint_y, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ ↦ ?_]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    conv_rhs => arg 2; rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
  · refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun y _ ↦
      (integrable_unitaryGroup_matrix_coeff A (b x) (b y)).const_mul _

private lemma eq_of_forall_tensorPowerForm_eq {n k : ℕ} {x y : ⨂[ℂ]^k (Fin n → ℂ)}
    (h : ∀ v : ⨂[ℂ]^k (Fin n → ℂ),
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k v x = TauCeti.tensorPowerForm (𝕜 := ℂ) n k v y) :
    x = y := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  apply b.repr.injective
  ext a
  have ha := h (b a)
  have hrep : ∀ z : ⨂[ℂ]^k (Fin n → ℂ),
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) z = (b.repr z) a := fun z ↦ by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ c : Fin k → Fin n,
        (b.repr z) c * TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) (b c) =
          if c = a then (b.repr z) a else 0 := fun c ↦ by
      rw [tensorPowerBasis_orthonormal]
      by_cases hc : c = a
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
    simp
  simpa [hrep] using ha

private lemma commute_haarConjugateAvg_tensorPowerRep_toUnits {n k : ℕ}
    (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) (W : Matrix.unitaryGroup (Fin n) ℂ) :
    Commute (haarConjugateAvg n k A)
      (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W)) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun w ↦ ?_
  apply eq_of_forall_tensorPowerForm_eq
  intro v
  have hstar_inv : star (Unitary.toUnits W⁻¹) = Unitary.toUnits W := by
    ext a b; simp [Unitary.val_toUnits_apply]
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    tensorPowerForm_haarConjugateAvg A v (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W) w)]
  conv_rhs =>
    rw [← hstar_inv, ← TauCeti.tensorPowerForm_tensorPowerRep_apply,
      tensorPowerForm_haarConjugateAvg A (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) v) w]
  have hshift :
      (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k
          (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) v)
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) w)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k
          (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) v)
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (W⁻¹ * U)) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (W⁻¹ * U)⁻¹)) w)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) :=
    (integral_mul_left_eq_self _ W⁻¹).symm
  rw [hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have hL :
      (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
        TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹))
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W) w) =
      TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U)
        (A (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (U⁻¹ * W)) w)) := by
    simp [LinearMap.comp_apply, map_mul, mul_apply_eq_comp]
  have hR :
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) v)
        ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (W⁻¹ * U)) ∘ₗ A ∘ₗ
          TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (W⁻¹ * U)⁻¹)) w) =
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) v)
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹)
          (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U)
            (A (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits (U⁻¹ * W)) w)))) := by
    simp only [LinearMap.comp_apply, map_mul, mul_inv_rev, inv_inv, mul_apply_eq_comp]
  dsimp only
  rw [hL, hR, TauCeti.tensorPowerForm_tensorPowerRep_apply, hstar_inv]
  have hWW : ∀ u : ⨂[ℂ]^k (Fin n → ℂ),
      TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W)
        (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits W⁻¹) u) = u := fun u ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rfl
  rw [hWW]

private lemma exists_toMonoidAlgebra_eq_haarConjugateAvg {n k : ℕ}
    (A : Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ))) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      haarConjugateAvg n k A =
        TauCeti.permTensorActionAlgHom ℂ n k (Weingarten.toMonoidAlgebra c) := by
  have _ : NeZero (k.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)⟩
  have hinter : Representation.IsIntertwiningMap
      ((TauCeti.tensorPowerRep ℂ n k).comp
        (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
      ((TauCeti.tensorPowerRep ℂ n k).comp Unitary.toUnits)
      (haarConjugateAvg n k A) :=
    ⟨fun W w ↦ by
      have h := LinearMap.congr_fun
        (commute_haarConjugateAvg_tensorPowerRep_toUnits A W).eq w
      simpa [mul_apply_eq_comp] using h⟩
  have hrat := (TauCeti.isPolynomialRep_tensorPowerRep n k).isRationalRep
  have hgl := hrat.isIntertwiningMap_of_comp_toUnits hrat hinter
  have hcomm : ∀ g : GL (Fin n) ℂ,
      Commute (haarConjugateAvg n k A) (TauCeti.tensorPowerRep ℂ n k g) := fun g ↦
    LinearMap.ext fun w ↦ by
      simpa [mul_apply_eq_comp] using hgl.isIntertwining g w
  obtain ⟨a, ha⟩ := (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep
    (haarConjugateAvg n k A)).mpr hcomm
  refine ⟨fun σ ↦ a.coeff σ, ?_⟩
  have hto : Weingarten.toMonoidAlgebra (fun σ ↦ a.coeff σ) = a := by
    ext σ
    rw [Weingarten.toMonoidAlgebra_coeff]
  rw [hto]
  exact ha.symm

private lemma trace_permTensorAction_comp_toMonoidAlgebra {n k : ℕ}
    (c : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
        (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
          TauCeti.permTensorActionAlgHom ℂ n k (Weingarten.toMonoidAlgebra c)) =
      Weingarten.permConv c (Weingarten.gramFun (n : ℂ)) π := by
  rw [TauCeti.permTensorActionAlgHom_eq_sum]
  have hcomp :
      TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
          ∑ σ : Equiv.Perm (Fin k),
            (Weingarten.toMonoidAlgebra c).coeff σ • TauCeti.permTensorAction ℂ n k σ =
        ∑ σ : Equiv.Perm (Fin k),
          TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
            ((Weingarten.toMonoidAlgebra c).coeff σ • TauCeti.permTensorAction ℂ n k σ) := by
    ext v
    simp
  rw [hcomp, map_sum, Weingarten.permConv_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Weingarten.toMonoidAlgebra_coeff, LinearMap.comp_smul, map_smul, smul_eq_mul,
    ← Module.End.mul_eq_comp, ← map_mul, trace_permTensorAction_eq_gramFun,
    ← Weingarten.gramFun_inv (n : ℂ) (π⁻¹ * σ), mul_inv_rev, inv_inv]

/-- Rank-one operator `v ↦ ⟨e_{j'}, v⟩ e_j` on `(ℂⁿ)^{⊗k}`. -/
private def rankOneBasisOp {n k : ℕ} (j j' : Fin k → Fin n) :
    Module.End ℂ (⨂[ℂ]^k (Fin n → ℂ)) :=
  LinearMap.smulRight
    (TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.tensorPowerBasis ℂ n k j'))
    (TauCeti.tensorPowerBasis ℂ n k j)

private lemma prod_ite_eq_one_iff_eq {n k : ℕ} (f g : Fin k → Fin n) :
    (∏ r : Fin k, if f r = g r then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma trace_permTensorAction_comp_rankOneBasisOp {n k : ℕ}
    (π : Equiv.Perm (Fin k)) (j j' : Fin k → Fin n) :
    LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
        (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ rankOneBasisOp j j') =
      ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0 := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hterm : ∀ a : Fin k → Fin n,
      LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ rankOneBasisOp j j') a a =
        if a = j' then ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0 else 0 := fun a ↦ by
    rw [← tensorPowerForm_linearMap_matrix]
    simp only [LinearMap.comp_apply, rankOneBasisOp, LinearMap.smulRight_apply, map_smul,
      smul_eq_mul, tensorPowerBasis_orthonormal]
    by_cases ha : a = j'
    · subst ha
      simp only [↓reduceIte, one_mul, TauCeti.permTensorAction_tensorPowerBasis]
      have hsymm : (fun r ↦ j ((π⁻¹).symm r)) = fun r ↦ j (π r) := rfl
      rw [hsymm]
      change TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) (b fun r ↦ j (π r)) = _
      rw [tensorPowerBasis_orthonormal, prod_ite_eq_one_iff_eq (fun r ↦ j (π r)) a]
      simp only [eq_comm (a := a)]
    · simp [ha, Ne.symm ha]
  change (∑ a : Fin k → Fin n,
    LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ rankOneBasisOp j j') a a) = _
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
  simp

private lemma tensorPowerForm_permTensorAction_inv {n k : ℕ}
    (π : Equiv.Perm (Fin k)) (x y : ⨂[ℂ]^k (Fin n → ℂ)) :
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k x (TauCeti.permTensorAction ℂ n k π⁻¹ y) =
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π x) y := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  have hx : TauCeti.tensorPowerForm (𝕜 := ℂ) n k x (TauCeti.permTensorAction ℂ n k π⁻¹ y) =
      ∑ a : Fin k → Fin n, star (b.repr x a) *
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) (TauCeti.permTensorAction ℂ n k π⁻¹ y) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      RCLike.star_def]
  have hx' : TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π x) y =
      ∑ a : Fin k → Fin n, star (b.repr x a) *
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π (b a)) y := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RCLike.star_def]
  rw [hx, hx']
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  conv_lhs => arg 2; arg 2; rw [← b.sum_repr y]
  conv_rhs => arg 2; rw [← b.sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [TauCeti.permTensorAction_tensorPowerBasis, TauCeti.permTensorAction_tensorPowerBasis]
  have h1 : (fun i ↦ c ((π⁻¹).symm i)) = fun i ↦ c (π i) := rfl
  rw [h1]
  change TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a) (b fun i ↦ c (π i)) =
    TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b fun i ↦ a (π.symm i)) (b c)
  rw [tensorPowerBasis_orthonormal, tensorPowerBasis_orthonormal]
  by_cases h : a = fun i ↦ c (π i)
  · have h' : (fun i ↦ a (π.symm i)) = c := funext fun i ↦
      congrFun h (π.symm i) |>.trans (by simp)
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : (fun i ↦ a (π.symm i)) ≠ c := fun heq ↦ h (funext fun i ↦
      (congrFun heq (π i)).symm.trans (by simp) |>.symm)
    rw [ite_eq_right h, ite_eq_right h']

private lemma trace_permTensorAction_comp_haarConjugateAvg {n k : ℕ}
    (π : Equiv.Perm (Fin k)) (j j' : Fin k → Fin n) :
    LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
        (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ haarConjugateAvg n k (rankOneBasisOp j j')) =
      ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0 := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  let A := rankOneBasisOp j j'
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ a : Fin k → Fin n,
      LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ haarConjugateAvg n k A) a a =
        ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
          TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π (b a))
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b a))
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := fun a ↦ by
    rw [← tensorPowerForm_linearMap_matrix, LinearMap.comp_apply,
      tensorPowerForm_permTensorAction_inv, tensorPowerForm_haarConjugateAvg]
  change (∑ a : Fin k → Fin n,
    LinearMap.toMatrix b b (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ haarConjugateAvg n k A) a a) = _
  rw [Finset.sum_congr rfl fun a _ ↦ hdiag a]
  rw [← integral_finsetSum _ fun a _ ↦
    integrable_unitaryGroup_matrix_coeff A (TauCeti.permTensorAction ℂ n k π (b a)) (b a)]
  have hconst : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      (∑ a : Fin k → Fin n,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π (b a))
          ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b a))) =
      ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0 := by
    intro U
    have hrewrite : ∀ a : Fin k → Fin n,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π (b a))
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b a)) =
          LinearMap.toMatrix b b
            (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) a a := fun a ↦ by
      rw [← tensorPowerForm_linearMap_matrix]
      change TauCeti.tensorPowerForm (𝕜 := ℂ) n k (TauCeti.permTensorAction ℂ n k π (b a)) _ =
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b a)
          (TauCeti.permTensorAction ℂ n k π⁻¹
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) (b a)))
      exact (tensorPowerForm_permTensorAction_inv π (b a) _).symm
    simp_rw [hrewrite]
    have htr :
        (∑ a : Fin k → Fin n,
          LinearMap.toMatrix b b
            (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) a a) =
        LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
          (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) :=
      (LinearMap.trace_eq_matrix_trace ℂ b _).symm
    rw [htr]
    have hcomm := (TauCeti.commute_permTensorAction_tensorPowerRep ℂ n k π⁻¹ (Unitary.toUnits U)).eq
    have hinv_g : TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) *
        TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) = 1 := by
      rw [← map_mul, map_inv, inv_mul_cancel, map_one]
    calc
      LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
          (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) ∘ₗ A ∘ₗ
            TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹))
        = LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
            ((TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) *
              (TauCeti.permTensorAction ℂ n k π⁻¹ * A)) *
              TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)) := by
            congr 1
            change TauCeti.permTensorAction ℂ n k π⁻¹ *
                (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) *
                  (A * TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹))) =
              (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) *
                (TauCeti.permTensorAction ℂ n k π⁻¹ * A)) *
                TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹)
            rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, mul_assoc]
      _ = LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
            (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U⁻¹) *
              (TauCeti.tensorPowerRep ℂ n k (Unitary.toUnits U) *
                (TauCeti.permTensorAction ℂ n k π⁻¹ * A))) := by
            rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
            (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ A) := by
            rw [← mul_assoc, hinv_g, one_mul, Module.End.mul_eq_comp]
      _ = ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0 :=
            trace_permTensorAction_comp_rankOneBasisOp π j j'
  simp_rw [hconst]
  simp

private lemma permTensorActionAlgHom_toMonoidAlgebra_eq_zero_of_permConv_gramFun_eq_zero
    {n k : ℕ} {x : Equiv.Perm (Fin k) → ℂ}
    (hx : Weingarten.permConv x (Weingarten.gramFun (n : ℂ)) = 0) :
    TauCeti.permTensorActionAlgHom ℂ n k (Weingarten.toMonoidAlgebra x) = 0 := by
  classical
  let b := TauCeti.tensorPowerBasis ℂ n k
  let T := TauCeti.permTensorActionAlgHom ℂ n k (Weingarten.toMonoidAlgebra x)
  have hsum :
      ∑ a : Fin k → Fin n, TauCeti.tensorPowerForm (𝕜 := ℂ) n k (T (b a)) (T (b a)) = 0 := by
    have hT : ∀ a : Fin k → Fin n,
        T (b a) = ∑ σ : Equiv.Perm (Fin k), x σ • b (fun i ↦ a (σ.symm i)) := fun a ↦ by
      simp only [T, TauCeti.permTensorActionAlgHom_eq_sum, LinearMap.sum_apply,
        LinearMap.smul_apply, Weingarten.toMonoidAlgebra_coeff]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [TauCeti.permTensorAction_tensorPowerBasis]
    have hT_inner : ∀ a : Fin k → Fin n,
        TauCeti.tensorPowerForm (𝕜 := ℂ) n k (T (b a)) (T (b a)) =
          ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
            star (x σ) * (x τ *
              if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then (1 : ℂ) else 0) := fun a ↦ by
      let rhs := T (b a)
      change TauCeti.tensorPowerForm (𝕜 := ℂ) n k (T (b a)) rhs = _
      rw [hT a]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        RCLike.star_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [rhs]
      rw [hT a, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul, smul_eq_mul, tensorPowerBasis_orthonormal]
    simp_rw [hT_inner]
    rw [Finset.sum_comm]
    have hswap :
        (∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k → Fin n, ∑ τ : Equiv.Perm (Fin k),
          star (x σ) * (x τ *
            if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then (1 : ℂ) else 0)) =
        ∑ σ : Equiv.Perm (Fin k), star (x σ) * ∑ τ : Equiv.Perm (Fin k), x τ *
          ∑ a : Fin k → Fin n,
            if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    calc
      (∑ σ : Equiv.Perm (Fin k), ∑ a : Fin k → Fin n, ∑ τ : Equiv.Perm (Fin k),
        star (x σ) * (x τ * if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then 1 else 0))
        = ∑ σ : Equiv.Perm (Fin k), star (x σ) * ∑ τ : Equiv.Perm (Fin k), x τ *
            ∑ a : Fin k → Fin n,
              (if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then (1 : ℂ) else 0) := hswap
      _ = ∑ σ : Equiv.Perm (Fin k), star (x σ) * ∑ τ : Equiv.Perm (Fin k), x τ *
            Weingarten.gramFun (n : ℂ) (τ⁻¹ * σ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.sum_congr rfl fun τ _ ↦ ?_)
          congr 1
          have heq : ∀ a : Fin k → Fin n,
              ((fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i))) ↔
                ∀ i : Fin k, a ((τ⁻¹ * σ).symm i) = a i := fun a ↦ by
            have hinv : ∀ i : Fin k, (τ⁻¹ * σ).symm i = σ.symm (τ i) := fun _ ↦ rfl
            constructor
            · intro h i
              rw [hinv i]
              exact (congrFun h (τ i)).trans (by simp)
            · intro h
              funext i
              have hi : a ((τ⁻¹ * σ).symm (τ.symm i)) = a (τ.symm i) := h (τ.symm i)
              rw [hinv (τ.symm i), Equiv.apply_symm_apply] at hi
              exact hi
          have hcard :
              (∑ a : Fin k → Fin n,
                if (fun i ↦ a (σ.symm i)) = (fun i ↦ a (τ.symm i)) then (1 : ℂ) else 0) =
              ∑ a : Fin k → Fin n,
                if ∀ i : Fin k, a ((τ⁻¹ * σ).symm i) = a i then (1 : ℂ) else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by simp only [heq a]
          rw [hcard, Finset.sum_boole]
          have hcount :
              (Finset.univ.filter fun a : Fin k → Fin n ↦
                ∀ i : Fin k, a ((τ⁻¹ * σ).symm i) = a i).card =
                n ^ TauCeti.orbitCount (τ⁻¹ * σ) := by
            rw [← Fintype.card_subtype,
              Fintype.card_congr (invFunEquivOrbitFun (n := n) (τ⁻¹ * σ)),
              Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
              TauCeti.orbitCount_def]
          rw [hcount, Weingarten.gramFun_def]
          push_cast
          rfl
      _ = ∑ σ : Equiv.Perm (Fin k),
            star (x σ) * Weingarten.permConv x (Weingarten.gramFun (n : ℂ)) σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Weingarten.permConv_def]
      _ = 0 := by simp [hx]
  have hre := congrArg Complex.re hsum
  simp only [Complex.zero_re, Complex.re_sum] at hre
  have hform_re : ∀ v : ⨂[ℂ]^k (Fin n → ℂ),
      (TauCeti.tensorPowerForm (𝕜 := ℂ) n k v v).re = ∑ c : Fin k → Fin n, ‖b.repr v c‖ ^ 2 := by
    intro v
    rw [TauCeti.tensorPowerForm_apply]
    simp only [Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    rfl
  simp_rw [hform_re] at hre
  have hall_a : ∀ a ∈ Finset.univ, ∑ c : Fin k → Fin n, ‖b.repr (T (b a)) c‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun c _ ↦ sq_nonneg _).mp hre
  apply b.ext
  intro a
  have hall_c : ∀ c ∈ Finset.univ, ‖b.repr (T (b a)) c‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).mp
      (hall_a a (Finset.mem_univ a))
  apply b.repr.injective
  ext c
  have hnorm : ‖b.repr (T (b a)) c‖ = 0 := sq_eq_zero_iff.mp (hall_c c (Finset.mem_univ c))
  change (b.repr (T (b a))) c = (b.repr (0 : ⨂[ℂ]^k (Fin n → ℂ))) c
  rw [map_zero, zero_apply]
  exact norm_eq_zero.mp hnorm

end WeingartenProof

section WeingartenMain

/-- **General unitary Weingarten formula**: for any `n, k : ℕ` and any function
`w : Equiv.Perm (Fin k) → ℂ` satisfying the generalized inverse equation
`G_{k, n} * w * G_{k, n} = G_{k, n}`,
`∫ U, (∏ r, U_{i r, j r}) * (∏ r, conj (U_{i' r, j' r})) ∂haarProb U(n)` equals
`∑ σ, ∑ τ, (∏ r, δ(i (σ r), i' r)) * (∏ r, δ(j (τ r), j' r)) * w (τ⁻¹ * σ)`. -/
theorem integral_prod_mul_conj_unitaryGroup_haarProb {n k : ℕ}
    {w : Equiv.Perm (Fin k) → ℂ}
    (hw : Weingarten.permConv (Weingarten.permConv (Weingarten.gramFun (n : ℂ)) w)
        (Weingarten.gramFun (n : ℂ)) = Weingarten.gramFun (n : ℂ))
    (i j i' j' : Fin k → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (i' r) (j' r)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0) *
          (∏ r : Fin k, if j (τ r) = j' r then (1 : ℂ) else 0) * w (τ⁻¹ * σ) := by
  let b := TauCeti.tensorPowerBasis ℂ n k
  let A := rankOneBasisOp j j'
  have hint_eq :
      (∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (i' r) (j' r)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) =
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b i) (haarConjugateAvg n k A (b i')) := by
    rw [tensorPowerForm_haarConjugateAvg A (b i) (b i')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [LinearMap.comp_apply, A, rankOneBasisOp, LinearMap.smulRight_apply, map_smul,
      smul_eq_mul]
    have h1 := tensorPowerForm_tensorPowerRep_basis U i j
    have h2 := tensorPowerForm_tensorPowerRep_inv_basis U j' i'
    rw [h1, h2]
    ring
  obtain ⟨c, hc⟩ := exists_toMonoidAlgebra_eq_haarConjugateAvg A
  let f : Equiv.Perm (Fin k) → ℂ := fun π ↦ ∏ r : Fin k, if j (π r) = j' r then (1 : ℂ) else 0
  have hcf : Weingarten.permConv c (Weingarten.gramFun (n : ℂ)) = f := by
    ext π
    have htr := congrArg (fun T ↦ LinearMap.trace ℂ (⨂[ℂ]^k (Fin n → ℂ))
      (TauCeti.permTensorAction ℂ n k π⁻¹ ∘ₗ T)) hc
    rw [trace_permTensorAction_comp_haarConjugateAvg,
      trace_permTensorAction_comp_toMonoidAlgebra] at htr
    exact htr.symm
  have hdiff_zero :
      Weingarten.permConv (c - Weingarten.permConv f w) (Weingarten.gramFun (n : ℂ)) = 0 := by
    ext π
    have hsub : ∀ p q : Equiv.Perm (Fin k) → ℂ,
        Weingarten.permConv (p - q) (Weingarten.gramFun (n : ℂ)) π =
          Weingarten.permConv p (Weingarten.gramFun (n : ℂ)) π -
            Weingarten.permConv q (Weingarten.gramFun (n : ℂ)) π := fun p q ↦ by
      simp [Weingarten.permConv_def, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hcf, Weingarten.permConv_assoc]
    have hfwG : Weingarten.permConv (Weingarten.permConv f w) (Weingarten.gramFun (n : ℂ)) = f := by
      calc Weingarten.permConv (Weingarten.permConv f w) (Weingarten.gramFun (n : ℂ))
          = Weingarten.permConv
              (Weingarten.permConv (Weingarten.permConv c (Weingarten.gramFun (n : ℂ))) w)
              (Weingarten.gramFun (n : ℂ)) := by rw [hcf]
        _ = Weingarten.permConv c
              (Weingarten.permConv (Weingarten.permConv (Weingarten.gramFun (n : ℂ)) w)
                (Weingarten.gramFun (n : ℂ))) := by
              rw [Weingarten.permConv_assoc c, Weingarten.permConv_assoc]
        _ = Weingarten.permConv c (Weingarten.gramFun (n : ℂ)) := by rw [hw]
        _ = f := hcf
    rw [← Weingarten.permConv_assoc, hfwG, sub_self, Pi.zero_apply]
  have hT_eq : haarConjugateAvg n k A =
      TauCeti.permTensorActionAlgHom ℂ n k
        (Weingarten.toMonoidAlgebra (Weingarten.permConv f w)) := by
    have h0 := permTensorActionAlgHom_toMonoidAlgebra_eq_zero_of_permConv_gramFun_eq_zero hdiff_zero
    have hlin : TauCeti.permTensorActionAlgHom ℂ n k
          (Weingarten.toMonoidAlgebra (c - Weingarten.permConv f w)) =
        TauCeti.permTensorActionAlgHom ℂ n k (Weingarten.toMonoidAlgebra c) -
          TauCeti.permTensorActionAlgHom ℂ n k
            (Weingarten.toMonoidAlgebra (Weingarten.permConv f w)) := by
      rw [← map_sub]
      congr 1
      ext σ
      simp [Weingarten.toMonoidAlgebra_coeff]
    rw [hlin, sub_eq_zero] at h0
    rw [hc, h0]
  rw [hint_eq, hT_eq, TauCeti.permTensorActionAlgHom_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Weingarten.toMonoidAlgebra_coeff]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [TauCeti.permTensorAction_tensorPowerBasis]
  change Weingarten.permConv f w σ *
      TauCeti.tensorPowerForm (𝕜 := ℂ) n k (b i) (b fun r ↦ i' (σ.symm r)) = _
  rw [tensorPowerBasis_orthonormal]
  have hdelta : (if i = (fun r ↦ i' (σ.symm r)) then (1 : ℂ) else 0) =
      ∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0 := by
    rw [prod_ite_eq_one_iff_eq (fun r ↦ i (σ r)) i']
    by_cases hi : i = fun r ↦ i' (σ.symm r)
    · have hi' : (fun r ↦ i (σ r)) = i' := funext fun r ↦
        (congrFun hi (σ r)).trans (by simp)
      rw [ite_eq_left hi, ite_eq_left hi']
    · have hi' : (fun r ↦ i (σ r)) ≠ i' := fun h ↦ hi (funext fun r ↦
        (congrFun h (σ.symm r)).symm.trans (by simp) |>.symm)
      rw [ite_eq_right hi, ite_eq_right hi']
  rw [Weingarten.permConv_def, hdelta, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  dsimp only [f]
  ring

/-- Class-function form of the unitary Weingarten formula (`w (σ * τ⁻¹)`). -/
theorem integral_prod_mul_conj_unitaryGroup_haarProb_of_isClassFun {n k : ℕ}
    {w : Equiv.Perm (Fin k) → ℂ}
    (hconj : ∀ σ τ : Equiv.Perm (Fin k), w (τ * σ * τ⁻¹) = w σ)
    (hw : Weingarten.permConv (Weingarten.permConv (Weingarten.gramFun (n : ℂ)) w)
        (Weingarten.gramFun (n : ℂ)) = Weingarten.gramFun (n : ℂ))
    (i j i' j' : Fin k → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (i' r) (j' r)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0) *
          (∏ r : Fin k, if j (τ r) = j' r then (1 : ℂ) else 0) * w (σ * τ⁻¹) := by
  rw [integral_prod_mul_conj_unitaryGroup_haarProb hw i j i' j']
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hcw : w (τ⁻¹ * σ) = w (σ * τ⁻¹) := by
    have := hconj (τ⁻¹ * σ) τ
    simpa [mul_assoc] using this.symm
  rw [hcw]

/-- Unconditional unitary Weingarten formula instantiated at `Weingarten.weingartenFun (n : ℂ)`
for all `n, k : ℕ` (including `k > n`). -/
theorem integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun (n k : ℕ)
    (i j i' j' : Fin k → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (i' r) (j' r)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0) *
          (∏ r : Fin k, if j (τ r) = j' r then (1 : ℂ) else 0) *
          Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹) :=
  integral_prod_mul_conj_unitaryGroup_haarProb_of_isClassFun
    (Weingarten.weingartenFun_conj (n : ℂ))
    (Weingarten.permConv_gramFun_weingartenFun_gramFun (n : ℂ)) i j i' j'

/-- For `k ≤ n`, `Weingarten.weingartenFun (n : ℂ) σ` equals the Haar expectation
`∫ U, (∏ r, U_{r, r}) * (∏ r, conj (U_{σ r, r})) ∂haarProb U(n)`. -/
theorem weingartenFun_eq_integral_haarProb {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    Weingarten.weingartenFun (n : ℂ) σ =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (Fin.castLE hk r) (Fin.castLE hk r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (Fin.castLE hk (σ r)) (Fin.castLE hk r)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun]
  have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  have hsingle_i : ∀ ρ : Equiv.Perm (Fin k),
      (∏ r : Fin k, if Fin.castLE hk (ρ r) = Fin.castLE hk (σ r) then (1 : ℂ) else 0) =
        if ρ = σ then 1 else 0 := fun ρ ↦ by
    rw [prod_ite_eq_one_iff_eq (fun r ↦ Fin.castLE hk (ρ r)) (fun r ↦ Fin.castLE hk (σ r))]
    by_cases h : ρ = σ
    · subst h; simp
    · have hne : (fun r ↦ Fin.castLE hk (ρ r)) ≠ fun r ↦ Fin.castLE hk (σ r) := fun hf ↦
        h (Equiv.Perm.ext fun r ↦ hinj (congrFun hf r))
      simp [h, hne]
  have hsingle_j : ∀ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, if Fin.castLE hk (τ r) = Fin.castLE hk r then (1 : ℂ) else 0) =
        if τ = 1 then 1 else 0 := fun τ ↦ by
    rw [prod_ite_eq_one_iff_eq (fun r ↦ Fin.castLE hk (τ r)) (fun r ↦ Fin.castLE hk r)]
    by_cases h : τ = 1
    · subst h; simp
    · have hne : (fun r ↦ Fin.castLE hk (τ r)) ≠ fun r ↦ Fin.castLE hk r := fun hf ↦
        h (Equiv.Perm.ext fun r ↦ hinj (congrFun hf r))
      simp [h, hne]
  simp_rw [hsingle_i, hsingle_j]
  simp

/-- Row-permuted Haar expectation representation of `Weingarten.weingartenFun (n : ℂ) π` for
`k ≤ n`: `Wg_{k, n}(π) = ∫ U, (∏ r, U_{r, r}) * (∏ r, conj (U_{r, π r})) ∂haarProb U(n)`. -/
theorem weingartenFun_eq_integral_haarProb_row {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin k)) :
    Weingarten.weingartenFun (n : ℂ) π =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.val (Fin.castLE hk r) (Fin.castLE hk r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.val (Fin.castLE hk r) (Fin.castLE hk (π r))))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun]
  have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  have hsingle_i : ∀ ρ : Equiv.Perm (Fin k),
      (∏ r : Fin k, if Fin.castLE hk (ρ r) = Fin.castLE hk r then (1 : ℂ) else 0) =
        if ρ = 1 then 1 else 0 := fun ρ ↦ by
    rw [prod_ite_eq_one_iff_eq (fun r ↦ Fin.castLE hk (ρ r)) (fun r ↦ Fin.castLE hk r)]
    by_cases h : ρ = 1
    · subst h; simp
    · have hne : (fun r ↦ Fin.castLE hk (ρ r)) ≠ fun r ↦ Fin.castLE hk r := fun hf ↦
        h (Equiv.Perm.ext fun r ↦ hinj (congrFun hf r))
      simp [h, hne]
  have hsingle_j : ∀ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, if Fin.castLE hk (τ r) = Fin.castLE hk (π r) then (1 : ℂ) else 0) =
        if τ = π then 1 else 0 := fun τ ↦ by
    rw [prod_ite_eq_one_iff_eq (fun r ↦ Fin.castLE hk (τ r)) (fun r ↦ Fin.castLE hk (π r))]
    by_cases h : τ = π
    · subst h; simp
    · have hne : (fun r ↦ Fin.castLE hk (τ r)) ≠ fun r ↦ Fin.castLE hk (π r) := fun hf ↦
        h (Equiv.Perm.ext fun r ↦ hinj (congrFun hf r))
      simp [h, hne]
  simp_rw [hsingle_i, hsingle_j]
  simp

end WeingartenMain

end ProbabilityTheory

end
