module

public import PaperLib.Algebra.Vertex.FreeFermion.PosVertexOperators
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Ring

/-!
# Negative-Mode Bosonic Vertex Operators, Formal VEV Series, and Weyl Commutation

Constructs the formal power-series vacuum expectation value `FreeFermion.vevSeries`, the
negative-mode bosonic Hamiltonians `FreeFermion.negSingleHamiltonian` and
`FreeFermion.negAlphabetHamiltonian`, and the invertible negative vertex operators
`FreeFermion.expNegSingleUnit` and `FreeFermion.expNegAlphabetUnit`. Establishes dual-vacuum
left invariance of `vevSeries`, negative boson-fermion conjugation identities (including binomial
integer powers `(expNegSingleUnit (-X))^k`), and the positive-negative Weyl commutation relation
`e^{H_+(X)} e^{-H_-(Y)} = ∏_{i,j} (1 - X_i Y_j) e^{-H_-(Y)} e^{H_+(X)}`. All declarations are
proved under standard Lean axioms.

## Main declarations

- `FreeFermion.vevSeries`, `FreeFermion.vevSeries_shiftedDualVacuum_expNegAlphabet_mul`,
  `FreeFermion.vevSeries_shiftedDualVacuum_expNegSingleUnit_zpow_mul`,
  `FreeFermion.vevSeries_mul_expPosEnd_shiftedVacuum`: formal VEV power series and one-sided
  invariance on shifted dual and primal vacua.
- `FreeFermion.negPsiShiftSeries`, `FreeFermion.negPsiStarShiftSeries`,
  `FreeFermion.negSingleHamiltonian`, `FreeFermion.negAlphabetHamiltonian`,
  `FreeFermion.expNegSingle`, `FreeFermion.expNegSingleUnit`,
  `FreeFermion.expNegAlphabet`, `FreeFermion.expNegAlphabetUnit`: negative-mode vertex operators
  and shift series in `PowerSeries (Module.End R (FockSpace R))`.
- `FreeFermion.expNegAlphabetUnit_conj_psiEnd`,
  `FreeFermion.expNegAlphabetUnit_inv_conj_psiEnd`,
  `FreeFermion.expNegAlphabetUnit_conj_psiStarEnd`,
  `FreeFermion.expNegAlphabetUnit_inv_conj_psiStarEnd`,
  `FreeFermion.expNegSingleUnit_conj_psiEnd`, `FreeFermion.expNegSingleUnit_inv_conj_psiEnd`,
  `FreeFermion.expNegSingleUnit_conj_psiStarEnd`,
  `FreeFermion.expNegSingleUnit_inv_conj_psiStarEnd`,
  `FreeFermion.expNegSingleUnit_neg_X_zpow_conj_psiEnd`,
  `FreeFermion.expNegSingleUnit_neg_X_zpow_conj_psiStarEnd`: negative boson-fermion
  conjugation laws.
- `FreeFermion.expPosEnd_powerSum_mul_expNegAlphabetUnit_inv`,
  `FreeFermion.expPosEnd_singleVar_mul_expNegSingleUnit_inv`: positive-negative bosonic Weyl
  commutation relations.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FreeFermion

open PowerSeries

section NegVertexOperator
section VevSeries
variable {R : Type*} [CommRing R]

/-- Formal power-series vacuum expectation value `⟨w | Φ | v⟩ ∈ R⟦X⟧`. -/
def vevSeries (w : DualFockSpace R) (Φ : PowerSeries (Module.End R (FockSpace R)))
    (v : FockSpace R) : PowerSeries R := mk fun d ↦ vev w (coeff d Φ v)

theorem vevSeries_def (w : DualFockSpace R) (Φ : PowerSeries (Module.End R (FockSpace R)))
    (v : FockSpace R) : vevSeries w Φ v = mk fun d ↦ vev w (coeff d Φ v) := by rfl

@[simp] theorem coeff_vevSeries (w : DualFockSpace R)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (d : ℕ) :
    coeff d (vevSeries w Φ v) = vev w (coeff d Φ v) := coeff_mk d _

@[simp] theorem vevSeries_zero (w : DualFockSpace R) (v : FockSpace R) :
    vevSeries w 0 v = 0 := by ext d; simp

@[simp] theorem vevSeries_add (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries w (Φ + Ψ) v = vevSeries w Φ v + vevSeries w Ψ v := by ext d; simp [map_add]

@[simp] theorem vevSeries_neg (w : DualFockSpace R)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries w (-Φ) v = -vevSeries w Φ v := by ext d; simp

@[simp] theorem vevSeries_sub (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries w (Φ - Ψ) v = vevSeries w Φ v - vevSeries w Ψ v := by ext d; simp [map_sub]

@[simp] theorem vevSeries_C (w : DualFockSpace R) (f : Module.End R (FockSpace R))
    (v : FockSpace R) : vevSeries w (C f) v = C (vev w (f v)) := by
  ext d; cases d <;> simp

@[simp] theorem vevSeries_centralSeries_mul (w : DualFockSpace R) (f : PowerSeries R)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries w (centralSeries f * Φ) v = f * vevSeries w Φ v := by
  ext d; simp [coeff_mul]

/-- Negative-mode shift series `∑_{d ≥ 0} (∑_{N=0}^d coeff_d(coeff_N F) ψ_{m + N}) X^d`. -/
def negPsiShiftSeries (F : PowerSeries (PowerSeries R)) (m : ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiEnd (m + (N : ℤ))

theorem negPsiShiftSeries_def (F : PowerSeries (PowerSeries R)) (m : ℤ) :
    negPsiShiftSeries F m = mk fun d ↦
      ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiEnd (m + (N : ℤ)) := by rfl

@[simp] theorem coeff_negPsiShiftSeries (F : PowerSeries (PowerSeries R)) (m : ℤ) (d : ℕ) :
    coeff d (negPsiShiftSeries F m) =
      ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiEnd (m + (N : ℤ)) := coeff_mk d _

/-- Dual negative-mode shift series `∑_{d ≥ 0} (∑_{N=0}^d coeff_d(coeff_N F) ψ*_{m - N}) X^d`. -/
def negPsiStarShiftSeries (F : PowerSeries (PowerSeries R)) (m : ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiStarEnd (m - (N : ℤ))

theorem negPsiStarShiftSeries_def (F : PowerSeries (PowerSeries R)) (m : ℤ) :
    negPsiStarShiftSeries F m = mk fun d ↦
      ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiStarEnd (m - (N : ℤ)) := by rfl

@[simp] theorem coeff_negPsiStarShiftSeries (F : PowerSeries (PowerSeries R)) (m : ℤ) (d : ℕ) :
    coeff d (negPsiStarShiftSeries F m) =
      ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • psiStarEnd (m - (N : ℤ)) := coeff_mk d _

private def IsSubdiag (F : PowerSeries (PowerSeries R)) : Prop :=
  ∀ ⦃d N : ℕ⦄, d < N → coeff d (coeff N F) = 0

private theorem isSubdiag_one : IsSubdiag (1 : PowerSeries (PowerSeries R)) := fun _ N h ↦ by
  rw [coeff_one, ite_eq_right_iff.mpr fun h0 ↦ by omega, map_zero]

private theorem isSubdiag_mul {F G : PowerSeries (PowerSeries R)}
    (hF : IsSubdiag F) (hG : IsSubdiag G) : IsSubdiag (F * G) := fun d N h ↦ by
  rw [coeff_mul, map_sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
  by_cases h1 : q.1 < p.1
  · rw [hF h1, zero_mul]
  · rw [hG (by omega), mul_zero]

private theorem isSubdiag_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (PowerSeries R))
    (hf : ∀ i ∈ s, IsSubdiag (f i)) : IsSubdiag (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSubdiag_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isSubdiag_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end VevSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Single-variable negative bosonic Hamiltonian `H_-(y) = ∑_{n ≥ 1} (y^n / n) a_{-n}` in
`PowerSeries (Module.End R (FockSpace R))`, truncated to `1 ≤ n ≤ d` in degree `d` (which agrees
with the full sum whenever `constantCoeff y = 0`). -/
def negSingleHamiltonian (y : PowerSeries R) : PowerSeries (Module.End R (FockSpace R)) :=
  mk fun d ↦ ∑ n ∈ Finset.Icc 1 d,
    (algebraMap ℚ R (1 / (n : ℚ)) * coeff d (y ^ n)) • currentOp (R := R) (-(n : ℤ))

theorem negSingleHamiltonian_def (y : PowerSeries R) : negSingleHamiltonian y =
    mk fun d ↦ ∑ n ∈ Finset.Icc 1 d,
      (algebraMap ℚ R (1 / (n : ℚ)) * coeff d (y ^ n)) • currentOp (R := R) (-(n : ℤ)) := by rfl

@[simp] theorem coeff_negSingleHamiltonian (y : PowerSeries R) (d : ℕ) :
    coeff d (negSingleHamiltonian y) = ∑ n ∈ Finset.Icc 1 d,
      (algebraMap ℚ R (1 / (n : ℚ)) * coeff d (y ^ n)) • currentOp (R := R) (-(n : ℤ)) :=
  coeff_mk d _

@[simp] theorem constantCoeff_negSingleHamiltonian (y : PowerSeries R) :
    constantCoeff (negSingleHamiltonian y) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_negSingleHamiltonian]; simp

@[simp] theorem negSingleHamiltonian_zero : negSingleHamiltonian (0 : PowerSeries R) = 0 := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_negSingleHamiltonian, map_zero]
  exact Finset.sum_eq_zero fun n hn ↦ by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [zero_pow hn0]

/-- Negative bosonic Hamiltonians `H_-(y₁)` and `H_-(y₂)` commute in
`PowerSeries (Module.End R (FockSpace R))`. -/
theorem commute_negSingleHamiltonian (y₁ y₂ : PowerSeries R) :
    Commute (negSingleHamiltonian y₁) (negSingleHamiltonian y₂) := by
  rw [Commute, SemiconjBy]; refine PowerSeries.ext fun d ↦ ?_; rw [coeff_mul, coeff_mul]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ ↦
    coeff p.1 (negSingleHamiltonian y₂) * coeff p.2 (negSingleHamiltonian y₁))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_negSingleHamiltonian, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : (-(m : ℤ)) < 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  have hn0 : (-(n : ℤ)) < 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (_ * _), currentOp_comm_of_neg hn0 hm0]

/-- Multi-variable negative bosonic Hamiltonian `H_-(Y) = ∑_j H_-(Y_j)` for a finite alphabet. -/
def negAlphabetHamiltonian {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    PowerSeries (Module.End R (FockSpace R)) := ∑ j : κ, negSingleHamiltonian (Y j)

theorem negAlphabetHamiltonian_def {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    negAlphabetHamiltonian Y = ∑ j : κ, negSingleHamiltonian (Y j) := by rfl

@[simp] theorem coeff_negAlphabetHamiltonian {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R)
    (d : ℕ) : coeff d (negAlphabetHamiltonian Y) = ∑ j : κ, coeff d (negSingleHamiltonian (Y j)) :=
  by simp [negAlphabetHamiltonian]

@[simp] theorem constantCoeff_negAlphabetHamiltonian {κ : Type*} [Fintype κ]
    (Y : κ → PowerSeries R) : constantCoeff (negAlphabetHamiltonian Y) = 0 := by
  simp [negAlphabetHamiltonian]

/-- Multi-variable negative bosonic Hamiltonians `H_-(Y₁)` and `H_-(Y₂)` commute. -/
theorem commute_negAlphabetHamiltonian {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (Y₁ : κ₁ → PowerSeries R) (Y₂ : κ₂ → PowerSeries R) :
    Commute (negAlphabetHamiltonian Y₁) (negAlphabetHamiltonian Y₂) :=
  Commute.sum_left _ _ _ fun i _ ↦
    Commute.sum_right _ _ _ fun j _ ↦ commute_negSingleHamiltonian (Y₁ i) (Y₂ j)

/-- Single-variable negative bosonic vertex operator `e^{H_-(y)}` as a formal power series. -/
def expNegSingle (y : PowerSeries R) : PowerSeries (Module.End R (FockSpace R)) :=
  expSeries (negSingleHamiltonian y)

theorem expNegSingle_def (y : PowerSeries R) :
    expNegSingle y = expSeries (negSingleHamiltonian y) := by rfl

/-- Invertible single-variable negative bosonic vertex operator in
`(PowerSeries (Module.End R (FockSpace R)))ˣ`. -/
def expNegSingleUnit (y : PowerSeries R) : (PowerSeries (Module.End R (FockSpace R)))ˣ :=
  expSeriesUnit (negSingleHamiltonian y) (constantCoeff_negSingleHamiltonian y)

theorem expNegSingleUnit_def (y : PowerSeries R) : expNegSingleUnit y =
    expSeriesUnit (negSingleHamiltonian y) (constantCoeff_negSingleHamiltonian y) := by rfl

@[simp] theorem val_expNegSingleUnit (y : PowerSeries R) :
    ((expNegSingleUnit y : (PowerSeries (Module.End R (FockSpace R)))ˣ) :
      PowerSeries (Module.End R (FockSpace R))) = expNegSingle y := by
  rw [expNegSingleUnit_def, val_expSeriesUnit, expNegSingle_def]

/-- Underlying power series of `(expNegSingleUnit y)⁻¹`, namely `e^{-H_-(y)}`. -/
theorem val_inv_expNegSingleUnit (y : PowerSeries R) :
    (((expNegSingleUnit y)⁻¹ : (PowerSeries (Module.End R (FockSpace R)))ˣ) :
      PowerSeries (Module.End R (FockSpace R))) = expSeries (-negSingleHamiltonian y) := by
  rw [expNegSingleUnit_def, val_inv_expSeriesUnit]

/-- Multi-variable negative bosonic vertex operator `e^{H_-(Y)}` as a formal power series. -/
def expNegAlphabet {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    PowerSeries (Module.End R (FockSpace R)) := expSeries (negAlphabetHamiltonian Y)

theorem expNegAlphabet_def {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    expNegAlphabet Y = expSeries (negAlphabetHamiltonian Y) := by rfl

/-- Invertible multi-variable negative bosonic vertex operator in
`(PowerSeries (Module.End R (FockSpace R)))ˣ`. -/
def expNegAlphabetUnit {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    (PowerSeries (Module.End R (FockSpace R)))ˣ :=
  expSeriesUnit (negAlphabetHamiltonian Y) (constantCoeff_negAlphabetHamiltonian Y)

theorem expNegAlphabetUnit_def {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    expNegAlphabetUnit Y =
      expSeriesUnit (negAlphabetHamiltonian Y) (constantCoeff_negAlphabetHamiltonian Y) := by rfl

@[simp] theorem val_expNegAlphabetUnit {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    ((expNegAlphabetUnit Y : (PowerSeries (Module.End R (FockSpace R)))ˣ) :
      PowerSeries (Module.End R (FockSpace R))) = expNegAlphabet Y := by
  rw [expNegAlphabetUnit_def, val_expSeriesUnit, expNegAlphabet_def]

/-- Underlying power series of `(expNegAlphabetUnit Y)⁻¹`, namely `e^{-H_-(Y)}`. -/
theorem val_inv_expNegAlphabetUnit {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R) :
    (((expNegAlphabetUnit Y)⁻¹ : (PowerSeries (Module.End R (FockSpace R)))ˣ) :
      PowerSeries (Module.End R (FockSpace R))) = expSeries (-negAlphabetHamiltonian Y) := by
  rw [expNegAlphabetUnit_def, val_inv_expSeriesUnit]

private theorem vevSeries_shiftedDualVacuum_expSeries_mul (r : ℤ)
    (H Φ : PowerSeries (Module.End R (FockSpace R)))
    (hvan : ∀ (k d : ℕ) (u : FockSpace R),
      vev (shiftedDualVacuum R r) (coeff d (H ^ (k + 1)) u) = 0) (v : FockSpace R) :
    vevSeries (shiftedDualVacuum R r) (expSeries H * Φ) v =
      vevSeries (shiftedDualVacuum R r) Φ v := by
  ext d; rw [coeff_vevSeries, coeff_vevSeries, coeff_mul, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single (0, d)]
  · rw [coeff_expSeries]; simp
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
    rw [mul_apply_eq_comp, coeff_expSeries, Finset.sum_range_succ', pow_zero,
      coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp1, mul_zero, add_zero,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul R, LinearMap.smul_apply, map_smul,
      hvan, smul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot

/-- Left invariance `<r| e^{H_-(Y)} = <r|` under `vevSeries` on any shifted dual vacuum. -/
@[simp] theorem vevSeries_shiftedDualVacuum_expNegAlphabet_mul {κ : Type*} [Fintype κ]
    (r : ℤ) (Y : κ → PowerSeries R) (Φ : PowerSeries (Module.End R (FockSpace R)))
    (v : FockSpace R) :
    vevSeries (shiftedDualVacuum R r) (expNegAlphabet Y * Φ) v =
      vevSeries (shiftedDualVacuum R r) Φ v :=
  vevSeries_shiftedDualVacuum_expSeries_mul r _ Φ (fun _ _ _ ↦ by
    rw [pow_succ', coeff_mul, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [mul_apply_eq_comp, coeff_negAlphabetHamiltonian, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [coeff_negSingleHamiltonian, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn0 : (-(n : ℤ)) < 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [LinearMap.smul_apply, map_smul, vev_shiftedDualVacuum_currentOp_of_neg hn0, smul_zero]) v

/-- Left invariance `<0| e^{H_-(Y)} = <0|` under `vevSeries` on the dual vacuum. -/
@[simp] theorem vevSeries_dualVacuum_expNegAlphabet_mul {κ : Type*} [Fintype κ]
    (Y : κ → PowerSeries R) (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries (dualVacuum R) (expNegAlphabet Y * Φ) v = vevSeries (dualVacuum R) Φ v := by
  rw [← shiftedDualVacuum_zero, vevSeries_shiftedDualVacuum_expNegAlphabet_mul]

/-- Left invariance `<r| e^{k H_-(y)} = <r|` for all integer powers `k : ℤ`. -/
@[simp] theorem vevSeries_shiftedDualVacuum_expNegSingleUnit_zpow_mul (r : ℤ) (y : PowerSeries R)
    (k : ℤ) (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries (shiftedDualVacuum R r)
        ((↑(expNegSingleUnit y ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) v =
      vevSeries (shiftedDualVacuum R r) Φ v := by
  rw [expNegSingleUnit_def, expSeriesUnit_zpow, val_expSeriesUnit]
  exact vevSeries_shiftedDualVacuum_expSeries_mul r _ Φ (fun _ _ _ ↦ by
    rw [pow_succ', coeff_mul, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [mul_apply_eq_comp, map_zsmul, LinearMap.smul_apply, map_zsmul, coeff_negSingleHamiltonian,
      LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun n hn ↦ ?_, smul_zero]
    have hn0 : (-(n : ℤ)) < 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [LinearMap.smul_apply, map_smul, vev_shiftedDualVacuum_currentOp_of_neg hn0, smul_zero]) v

/-- Left invariance `⟨0| e^{k H_-(y)} = ⟨0|` under `vevSeries` on the dual vacuum. -/
@[simp] theorem vevSeries_dualVacuum_expNegSingleUnit_zpow_mul (y : PowerSeries R) (k : ℤ)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries (dualVacuum R)
        ((↑(expNegSingleUnit y ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) v =
      vevSeries (dualVacuum R) Φ v := by
  rw [← shiftedDualVacuum_zero, vevSeries_shiftedDualVacuum_expNegSingleUnit_zpow_mul]

/-- Right invariance `e^{H_+(t)} |r⟩ = |r⟩` under `vevSeries` on any shifted vacuum. -/
@[simp] theorem vevSeries_mul_expPosEnd_shiftedVacuum (w : DualFockSpace R)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (t : ℕ → R) (r : ℤ) :
    vevSeries w (Φ * C (expPosEnd t)) (shiftedVacuum r) = vevSeries w Φ (shiftedVacuum r) := by
  ext d; simp [coeff_mul_C, mul_apply_eq_comp]

private theorem isSubdiag_log_mul (a : PowerSeries R) {y : PowerSeries R}
    (hy : constantCoeff y = 0) : IsSubdiag (C a * logSeries (C y * X)) := fun c n hcn ↦ by
  rw [coeff_C_mul]; cases n with
  | zero => omega
  | succ n =>
    rw [coeff_logSeries, Finset.sum_eq_single (n + 1)]
    · rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]
      simp only [↓reduceIte, coeff_mul, algebraMap_apply]
      refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
      have hz : ∑ q ∈ Finset.antidiagonal p.2,
          coeff q.1 (C (algebraMap ℚ R (1 / (n + 1 : ℕ)))) * coeff q.2 (y ^ (n + 1)) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          rw [Finset.mem_antidiagonal] at hq; rw [coeff_pow_eq_zero_of_lt hy (by omega), mul_zero]
      rw [hz, mul_zero]
    · intro k _ hne; rw [mul_pow, ← map_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot

private theorem isSubdiag_expSeries_log (a : PowerSeries R) {y : PowerSeries R}
    (hy : constantCoeff y = 0) : IsSubdiag (expSeries (C a * logSeries (C y * X))) := by
  set L := C a * logSeries (C y * X)
  have hpow : ∀ k : ℕ, IsSubdiag (L ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using isSubdiag_one (R := R)
    | succ _ ih => rw [pow_succ']; exact isSubdiag_mul (isSubdiag_log_mul a hy) ih
  intro d N h; rw [coeff_expSeries, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [algebraMap_apply, coeff_C_mul, hpow k h, mul_zero]

private def negGenShift (op : ℤ → Module.End R (FockSpace R)) (step : ℤ)
    (F : PowerSeries (PowerSeries R)) (m : ℤ) : PowerSeries (Module.End R (FockSpace R)) :=
  mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (coeff N F) • op (m + step * N)

omit [Algebra ℚ R] in
private theorem negGenShift_one (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (m : ℤ) :
    negGenShift op step 1 m = C (op m) := by
  ext d; rw [negGenShift, coeff_mk, Finset.sum_eq_single 0]
  · cases d <;> simp [coeff_C]
  · intro N _ hN; rw [coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hN, map_zero, zero_smul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

private theorem negSingleHamiltonian_comm_negGenShift
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (sgn : R)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := R) (-(n : ℤ)) * op k - op k * currentOp (-(n : ℤ)) = sgn • op (k + step * n))
    {y : PowerSeries R} (hy : constantCoeff y = 0)
    {F : PowerSeries (PowerSeries R)} (hF : IsSubdiag F) (t : R) (m : ℤ) :
    (t • negSingleHamiltonian y) * negGenShift op step F m -
        negGenShift op step F m * (t • negSingleHamiltonian y) =
      negGenShift op step ((C (C (t * sgn)) * logSeries (C y * X)) * F) m := by
  set L : PowerSeries (PowerSeries R) := C (C (t * sgn)) * logSeries (C y * X)
  have hLcoeff (n c : ℕ) : coeff c (coeff n L) =
      if n = 0 then 0 else t * sgn * (algebraMap ℚ R (1 / (n : ℚ)) * coeff c (y ^ n)) := by
    rw [coeff_C_mul]; cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), coeff_logSeries,
        Finset.sum_eq_single (n + 1)]
      · rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]
        simp only [↓reduceIte, algebraMap_apply, coeff_C_mul]
      · intro k _ hne; rw [mul_pow, ← map_pow, coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  refine PowerSeries.ext fun d ↦ ?_
  rw [map_sub, coeff_mul, coeff_mul]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ ↦
    coeff p.1 (negGenShift op step F m) * coeff p.2 (t • negSingleHamiltonian y))]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← Finset.sum_sub_distrib]; simp only [negGenShift, coeff_mk]
  have h1 : ∀ p ∈ Finset.antidiagonal d,
      coeff p.1 (t • negSingleHamiltonian y) *
          (∑ a ∈ Finset.range (p.2 + 1), coeff p.2 (coeff a F) • op (m + step * a)) -
        (∑ a ∈ Finset.range (p.2 + 1), coeff p.2 (coeff a F) • op (m + step * a)) *
          coeff p.1 (t • negSingleHamiltonian y) =
      ∑ n ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (d + 1),
        (coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) • op (m + step * ((n + a : ℕ) : ℤ)) :=
    fun p hp ↦ by
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_smul, coeff_negSingleHamiltonian, Finset.smul_sum, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hstep : ∀ n ∈ Finset.Icc 1 p.1,
          (t • ((algebraMap ℚ R (1 / (n : ℚ)) * coeff p.1 (y ^ n)) •
            currentOp (R := R) (-(n : ℤ)))) *
            (∑ a ∈ Finset.range (p.2 + 1), coeff p.2 (coeff a F) • op (m + step * a)) -
          (∑ a ∈ Finset.range (p.2 + 1), coeff p.2 (coeff a F) • op (m + step * a)) *
            (t • ((algebraMap ℚ R (1 / (n : ℚ)) * coeff p.1 (y ^ n)) •
              currentOp (R := R) (-(n : ℤ)))) =
          ∑ a ∈ Finset.range (d + 1),
            (coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) •
              op (m + step * ((n + a : ℕ) : ℤ)) := fun n hn ↦ by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
          (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha ↦ ?_)
        · rw [smul_smul, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
            ← smul_sub, hcomm n (m + step * a) (Finset.mem_Icc.mp hn).1, smul_smul, hLcoeff n p.1,
            ite_eq_right_iff.mpr fun h0 ↦ by have := (Finset.mem_Icc.mp hn).1; omega,
            show m + step * a + step * n = m + step * ((n + a : ℕ) : ℤ) by push_cast; ring]
          congr 1; ring
        · rw [Finset.mem_range, not_lt] at ha; rw [hF (by omega), mul_zero, zero_smul]
      rw [Finset.sum_congr rfl hstep]
      refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_Icc.mp hn).2; omega)) fun n _ hnot ↦
          Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hn0 : n = 0
      · subst hn0; rw [hLcoeff 0 p.1]; simp
      · simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero.mpr hn0, true_and, not_le] at hnot
        rw [hLcoeff n p.1, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
          coeff_pow_eq_zero_of_lt hy hnot, mul_zero, mul_zero, zero_mul, zero_smul]
  rw [Finset.sum_congr rfl h1]
  trans ∑ n ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (d + 1), ∑ p ∈ Finset.antidiagonal d,
      ((coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) •
        op (m + step * ((n + a : ℕ) : ℤ)) : Module.End R (FockSpace R))
  · have hstep1 : (∑ p ∈ Finset.antidiagonal d, ∑ n ∈ Finset.range (d + 1),
        ∑ a ∈ Finset.range (d + 1), ((coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) •
          op (m + step * ((n + a : ℕ) : ℤ)) : Module.End R (FockSpace R))) =
      ∑ n ∈ Finset.range (d + 1), ∑ p ∈ Finset.antidiagonal d,
        ∑ a ∈ Finset.range (d + 1), ((coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) •
          op (m + step * ((n + a : ℕ) : ℤ)) : Module.End R (FockSpace R)) :=
      Finset.sum_comm
    rw [hstep1]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
  have hLsum (n a : ℕ) : ∑ p ∈ Finset.antidiagonal d,
      (coeff p.1 (coeff n L) * coeff p.2 (coeff a F)) • op (m + step * ((n + a : ℕ) : ℤ)) =
      coeff d (coeff n L * coeff a F) • op (m + step * ((n + a : ℕ) : ℤ)) := by
    rw [← Finset.sum_smul, ← coeff_mul]
  rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ hLsum n a]
  have hanti := sum_range_antidiag_eq (d + 1)
    (fun q ↦ coeff d (coeff q.1 L * coeff q.2 F) • op (m + step * ((q.1 + q.2 : ℕ) : ℤ)))
    (fun q _ ↦ by
      have hz : coeff d (coeff q.1 L * coeff q.2 F) = 0 := by
        rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
        by_cases h1 : p.1 < q.1
        · rw [isSubdiag_log_mul _ hy h1, zero_mul]
        · rw [hF (by omega), mul_zero]
      rw [hz, zero_smul])
  rw [← hanti]; refine Finset.sum_congr rfl fun N _ ↦ ?_; rw [coeff_mul, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [Finset.mem_antidiagonal.mp hq]

private theorem expSeries_negSingleHamiltonian_conj_negGenShift
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (sgn : R)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := R) (-(n : ℤ)) * op k - op k * currentOp (-(n : ℤ)) = sgn • op (k + step * n))
    {y : PowerSeries R} (hy : constantCoeff y = 0)
    {F : PowerSeries (PowerSeries R)} (hF : IsSubdiag F) (t : R) (m : ℤ) :
    expSeries (t • negSingleHamiltonian y) * negGenShift op step F m *
        expSeries (-(t • negSingleHamiltonian y)) =
      negGenShift op step (expSeries (C (C (t * sgn)) * logSeries (C y * X)) * F) m := by
  set L : PowerSeries (PowerSeries R) := C (C (t * sgn)) * logSeries (C y * X)
  have hL0 : constantCoeff L = 0 := by simp [L]
  have hsubPow : ∀ k : ℕ, IsSubdiag (L ^ k * F) := fun k ↦ by
    induction k with
    | zero => simpa using hF
    | succ _ ih => rw [pow_succ', mul_assoc]; exact isSubdiag_mul (isSubdiag_log_mul _ hy) ih
  have had : ∀ k : ℕ, adIter (t • negSingleHamiltonian y) (negGenShift op step F m) k =
      negGenShift op step (L ^ k * F) m := fun k ↦ by
    induction k with
    | zero => simp [adIter_zero]
    | succ k ih =>
      rw [adIter_succ, ih, negSingleHamiltonian_comm_negGenShift op step sgn hcomm hy (hsubPow k)
        t m, pow_succ']; simp only [L, mul_assoc]
  have ht0 : constantCoeff (t • negSingleHamiltonian y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_negSingleHamiltonian, smul_zero]
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_expSeries_conj_eq_sum_adIter ht0]; simp_rw [had, negGenShift, coeff_mk]
  have hsc (q : ℚ) (f : Module.End R (FockSpace R)) :
      algebraMap ℚ (Module.End R (FockSpace R)) q * f = algebraMap ℚ R q • f := by
    rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul R q f]
  simp_rw [hsc, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [← Finset.sum_smul (s := Finset.range (d + 1))
    (f := fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff d (coeff N (L ^ k * F)))]
  congr 1
  rw [Finset.mem_range] at hN; symm; rw [coeff_mul, map_sum]
  trans ∑ p ∈ Finset.antidiagonal N, ∑ k ∈ Finset.range (d + 1),
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff d (coeff p.1 (L ^ k) * coeff p.2 F)
  · refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    rw [coeff_expSeries_eq_sum hL0 p.1 (K := d + 1) (by omega), Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [algebraMap_apply, mul_assoc, coeff_C_mul]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_mul, map_sum, Finset.mul_sum]

private theorem expSeries_negFinset_conj_negGenShift
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (sgn : R)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := R) (-(n : ℤ)) * op k - op k * currentOp (-(n : ℤ)) = sgn • op (k + step * n))
    {κ : Type*} (s : Finset κ) (Y : κ → PowerSeries R) (hY : ∀ j ∈ s, constantCoeff (Y j) = 0)
    {F : PowerSeries (PowerSeries R)} (hF : IsSubdiag F) (t : R) (m : ℤ) :
    expSeries (t • ∑ j ∈ s, negSingleHamiltonian (Y j)) * negGenShift op step F m *
        expSeries (-(t • ∑ j ∈ s, negSingleHamiltonian (Y j))) =
      negGenShift op step ((∏ j ∈ s, expSeries (C (C (t * sgn)) * logSeries (C (Y j) * X))) * F)
        m := by
  classical
  have hcc : ∀ s' : Finset κ, constantCoeff (t • ∑ j ∈ s', negSingleHamiltonian (Y j)) = 0 := by
    intro s'
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, map_sum,
      Finset.sum_eq_zero (fun j _ ↦ by
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_negSingleHamiltonian]),
      smul_zero]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : constantCoeff (t • negSingleHamiltonian (Y a)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul]; simp [coeff_zero_eq_constantCoeff_apply]
    have hcommH : Commute (t • negSingleHamiltonian (Y a))
        (t • ∑ j ∈ s, negSingleHamiltonian (Y j)) :=
      ((Commute.sum_right _ _ _ fun _ _ ↦ commute_negSingleHamiltonian _ _).smul_left t).smul_right
        t
    rw [Finset.sum_insert ha, smul_add, neg_add, expSeries_add_of_commute ha0 (hcc s) hcommH,
      expSeries_add_of_commute (by simp [ha0]) (by simp [hcc s]) hcommH.neg_left.neg_right,
      (commute_expSeries (by simp [ha0]) (by simp [hcc s]) hcommH.neg_left.neg_right).eq]
    have hassoc : (expSeries (t • negSingleHamiltonian (Y a)) *
          expSeries (t • ∑ j ∈ s, negSingleHamiltonian (Y j))) * negGenShift op step F m *
          (expSeries (-(t • ∑ j ∈ s, negSingleHamiltonian (Y j))) *
            expSeries (-(t • negSingleHamiltonian (Y a)))) =
        expSeries (t • negSingleHamiltonian (Y a)) *
          (expSeries (t • ∑ j ∈ s, negSingleHamiltonian (Y j)) * negGenShift op step F m *
            expSeries (-(t • ∑ j ∈ s, negSingleHamiltonian (Y j)))) *
          expSeries (-(t • negSingleHamiltonian (Y a))) := by simp only [mul_assoc]
    rw [hassoc, ih (fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)),
      expSeries_negSingleHamiltonian_conj_negGenShift op step sgn hcomm
        (hY a (Finset.mem_insert_self a s)) (isSubdiag_mul (isSubdiag_prod s _ fun j hj ↦
          isSubdiag_expSeries_log _ (hY j (Finset.mem_insert_of_mem hj))) hF) t m,
      Finset.prod_insert ha, mul_assoc]

private theorem expSeries_log_C_mul_X (y : PowerSeries R) :
    expSeries (logSeries (C y * X)) = mk fun N ↦ y ^ N := by
  rw [expSeries_logSeries (by simp)]; ext N
  rw [coeff_mk, coeff_mk, Finset.sum_eq_single N]
  · rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]; simp
  · intro k _ hne; rw [mul_pow, ← map_pow, coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot

private theorem expNegAlphabet_conj_aux {κ : Type*} [Fintype κ]
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ) (sgn : R)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := R) (-(n : ℤ)) * op k - op k * currentOp (-(n : ℤ)) = sgn • op (k + step * n))
    (Y : κ → PowerSeries R) (hY : ∀ j, constantCoeff (Y j) = 0) (t : R) (m : ℤ) :
    expSeries (t • negAlphabetHamiltonian Y) * C (op m) *
        expSeries (-(t • negAlphabetHamiltonian Y)) =
      negGenShift op step (∏ j : κ, expSeries (C (C (t * sgn)) * logSeries (C (Y j) * X))) m := by
  rw [← negGenShift_one op step m, negAlphabetHamiltonian_def]
  simpa using expSeries_negFinset_conj_negGenShift op step sgn hcomm Finset.univ Y
    (fun j _ ↦ hY j) isSubdiag_one t m

/-- Multi-variable negative bosonic vertex operator conjugation of `psiEnd`. -/
theorem expNegAlphabetUnit_conj_psiEnd {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R)
    (hY : ∀ j, constantCoeff (Y j) = 0) (m : ℤ) :
    (expNegAlphabetUnit Y : PowerSeries (Module.End R (FockSpace R))) * C (psiEnd m) *
        (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      negPsiShiftSeries (∏ j : κ, mk fun N ↦ Y j ^ N) m := by
  have h := expNegAlphabet_conj_aux (R := R) psiEnd 1 1
    (fun n k _ ↦ by simpa [sub_neg_eq_add] using currentOp_comm_psiEnd (R := R) (-(n : ℤ)) k)
    Y hY 1 m
  simp only [one_smul, one_mul, map_one, val_expNegAlphabetUnit, expNegAlphabet_def,
    val_inv_expNegAlphabetUnit] at h ⊢
  simpa [negPsiShiftSeries, negGenShift, expSeries_log_C_mul_X] using h

/-- Inverse multi-variable negative bosonic vertex operator conjugation of `psiEnd`. -/
theorem expNegAlphabetUnit_inv_conj_psiEnd {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R)
    (hY : ∀ j, constantCoeff (Y j) = 0) (m : ℤ) :
    (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * C (psiEnd m) *
        (expNegAlphabetUnit Y : PowerSeries (Module.End R (FockSpace R))) =
      negPsiShiftSeries (∏ j : κ, (1 - C (Y j) * X)) m := by
  have h := expNegAlphabet_conj_aux (R := R) psiEnd 1 1
    (fun n k _ ↦ by simpa [sub_neg_eq_add] using currentOp_comm_psiEnd (R := R) (-(n : ℤ)) k)
    Y hY (-1) m
  have hexp : ∀ j : κ, expSeries (-logSeries (C (Y j) * X)) = 1 - C (Y j) * X :=
    fun j ↦ expSeries_neg_logSeries (by simp)
  simp only [neg_one_smul, neg_neg, map_neg, map_one, neg_mul, one_mul,
    val_expNegAlphabetUnit, expNegAlphabet_def, val_inv_expNegAlphabetUnit] at h ⊢
  simpa [negPsiShiftSeries, negGenShift, hexp] using h

/-- Multi-variable negative bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expNegAlphabetUnit_conj_psiStarEnd {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R)
    (hY : ∀ j, constantCoeff (Y j) = 0) (m : ℤ) :
    (expNegAlphabetUnit Y : PowerSeries (Module.End R (FockSpace R))) * C (psiStarEnd m) *
        (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      negPsiStarShiftSeries (∏ j : κ, (1 - C (Y j) * X)) m := by
  have h := expNegAlphabet_conj_aux (R := R) psiStarEnd (-1) (-1)
    (fun n k _ ↦ by simpa [sub_eq_add_neg] using currentOp_comm_psiStarEnd (R := R) (-(n : ℤ)) k)
    Y hY 1 m
  have hexp : ∀ j : κ, expSeries (-logSeries (C (Y j) * X)) = 1 - C (Y j) * X :=
    fun j ↦ expSeries_neg_logSeries (by simp)
  simp only [one_smul, one_mul, map_neg, map_one, neg_mul, val_expNegAlphabetUnit,
    expNegAlphabet_def, val_inv_expNegAlphabetUnit] at h ⊢
  simpa [negPsiStarShiftSeries, negGenShift, sub_eq_add_neg, hexp] using h

/-- Inverse multi-variable negative bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expNegAlphabetUnit_inv_conj_psiStarEnd {κ : Type*} [Fintype κ] (Y : κ → PowerSeries R)
    (hY : ∀ j, constantCoeff (Y j) = 0) (m : ℤ) :
    (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * C (psiStarEnd m) *
        (expNegAlphabetUnit Y : PowerSeries (Module.End R (FockSpace R))) =
      negPsiStarShiftSeries (∏ j : κ, mk fun N ↦ Y j ^ N) m := by
  have h := expNegAlphabet_conj_aux (R := R) psiStarEnd (-1) (-1)
    (fun n k _ ↦ by simpa [sub_eq_add_neg] using currentOp_comm_psiStarEnd (R := R) (-(n : ℤ)) k)
    Y hY (-1) m
  simp only [neg_one_smul, neg_neg, mul_neg, neg_mul, one_mul, map_one, val_expNegAlphabetUnit,
    expNegAlphabet_def, val_inv_expNegAlphabetUnit] at h ⊢
  simpa [negPsiStarShiftSeries, negGenShift, sub_eq_add_neg, expSeries_log_C_mul_X] using h

private theorem expNegSingleUnit_eq_expNegAlphabetUnit (y : PowerSeries R) :
    expNegSingleUnit y = expNegAlphabetUnit (fun _ : Unit ↦ y) := by
  apply Units.ext; simp [expNegSingleUnit, expNegAlphabetUnit, negAlphabetHamiltonian]

/-- Single-variable negative bosonic vertex operator conjugation of `psiEnd`. -/
theorem expNegSingleUnit_conj_psiEnd {y : PowerSeries R} (hy : constantCoeff y = 0) (m : ℤ) :
    (expNegSingleUnit y : PowerSeries (Module.End R (FockSpace R))) * C (psiEnd m) *
        (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (y ^ N) • psiEnd (m + (N : ℤ)) := by
  rw [expNegSingleUnit_eq_expNegAlphabetUnit, expNegAlphabetUnit_conj_psiEnd _ (fun _ ↦ hy)]
  simp [negPsiShiftSeries]

/-- Inverse single-variable negative bosonic vertex operator conjugation of `psiEnd`. -/
theorem expNegSingleUnit_inv_conj_psiEnd {y : PowerSeries R} (hy : constantCoeff y = 0) (m : ℤ) :
    (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * C (psiEnd m) *
        (expNegSingleUnit y : PowerSeries (Module.End R (FockSpace R))) =
      C (psiEnd m) - centralSeries y * C (psiEnd (m + 1)) := by
  rw [expNegSingleUnit_eq_expNegAlphabetUnit, expNegAlphabetUnit_inv_conj_psiEnd _ (fun _ ↦ hy)]
  have hprod : (∏ _ : Unit, (1 - C y * X)) = 1 - C y * X := Fintype.prod_unique _
  ext d; rw [map_sub, coeff_negPsiShiftSeries, hprod, coeff_mul_C]
  rcases d with _ | d
  · simp [coeff_C, hy]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ ↦ by simp [coeff_one], zero_add]
    simp [coeff_C, coeff_centralSeries, ← Algebra.smul_def, sub_eq_add_neg, add_comm]

/-- Single-variable negative bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expNegSingleUnit_conj_psiStarEnd {y : PowerSeries R} (hy : constantCoeff y = 0) (m : ℤ) :
    (expNegSingleUnit y : PowerSeries (Module.End R (FockSpace R))) * C (psiStarEnd m) *
        (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      C (psiStarEnd m) - centralSeries y * C (psiStarEnd (m - 1)) := by
  rw [expNegSingleUnit_eq_expNegAlphabetUnit, expNegAlphabetUnit_conj_psiStarEnd _ (fun _ ↦ hy)]
  have hprod : (∏ _ : Unit, (1 - C y * X)) = 1 - C y * X := Fintype.prod_unique _
  ext d; rw [map_sub, coeff_negPsiStarShiftSeries, hprod, coeff_mul_C]
  rcases d with _ | d
  · simp [coeff_C, hy]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ ↦ by simp [coeff_one], zero_add]
    simp [coeff_C, coeff_centralSeries, ← Algebra.smul_def, sub_eq_add_neg, add_comm]

/-- Inverse single-variable negative bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expNegSingleUnit_inv_conj_psiStarEnd {y : PowerSeries R} (hy : constantCoeff y = 0)
    (m : ℤ) : (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        C (psiStarEnd m) * (expNegSingleUnit y : PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ ∑ N ∈ Finset.range (d + 1), coeff d (y ^ N) • psiStarEnd (m - (N : ℤ)) := by
  rw [expNegSingleUnit_eq_expNegAlphabetUnit, expNegAlphabetUnit_inv_conj_psiStarEnd _ (fun _ ↦ hy)]
  simp [negPsiStarShiftSeries]

omit [Algebra ℚ R] in
private theorem conj_two_term_series (w : (PowerSeries (Module.End R (FockSpace R)))ˣ)
    (op : ℤ → Module.End R (FockSpace R)) (step : ℤ)
    (hw : ∀ q : ℤ, (w : PowerSeries (Module.End R (FockSpace R))) * C (op q) *
        (↑w⁻¹ : PowerSeries (Module.End R (FockSpace R))) = C (op q) + X * C (op (q + step)))
    (r m : ℤ) :
    (w : PowerSeries (Module.End R (FockSpace R))) *
        (mk fun d ↦ Ring.choose (r - 1) d • op (m + step * d)) *
        (↑w⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ Ring.choose r d • op (m + step * d) := by
  let S := PowerSeries (Module.End R (FockSpace R))
  ext d
  have htrunc : coeff d ((w : S) * (mk fun c ↦ Ring.choose (r - 1) c • op (m + step * c)) *
        (↑w⁻¹ : S)) =
      coeff d ((w : S) * (∑ c ∈ Finset.range (d + 1),
        Ring.choose (r - 1) c • (C (op (m + step * c)) * X ^ c)) * (↑w⁻¹ : S)) := by
    simp only [coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
    congr 1; rw [coeff_mk, map_sum, Finset.sum_eq_single q.2]
    · simp
    · intro c _ hne; rw [map_zsmul, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, smul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [htrunc, Finset.mul_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ c ∈ Finset.range (d + 1),
      coeff d ((w : S) * (Ring.choose (r - 1) c • (C (op (m + step * c)) * X ^ c)) * (↑w⁻¹ : S)) =
      coeff d (Ring.choose (r - 1) c • ((C (op (m + step * c)) +
        X * C (op (m + step * c + step))) * X ^ c)) := fun c _ ↦ by
    have hXc (Φ : S) : Φ * X ^ c = X ^ c * Φ := by
      rw [← centralSeries_X (R := R) (E := Module.End R (FockSpace R)), ← map_pow]
      exact (commute_centralSeries ((X : PowerSeries R) ^ c) Φ).symm.eq
    calc coeff d ((w : S) * (Ring.choose (r - 1) c • (C (op (m + step * c)) * X ^ c)) *
            (↑w⁻¹ : S))
        = Ring.choose (r - 1) c • coeff d (((w : S) * C (op (m + step * c)) * (↑w⁻¹ : S)) *
            X ^ c) := by
          rw [mul_smul_comm, smul_mul_assoc, map_zsmul]; congr 2
          calc (w : S) * (C (op (m + step * c)) * X ^ c) * (↑w⁻¹ : S)
              = (w : S) * C (op (m + step * c)) * (X ^ c * (↑w⁻¹ : S)) := by simp only [mul_assoc]
            _ = (w : S) * C (op (m + step * c)) * (↑w⁻¹ : S) * X ^ c := by
                  rw [← hXc (↑w⁻¹ : S), ← mul_assoc]
      _ = _ := by rw [hw, ← map_zsmul]
  rw [Finset.sum_congr rfl hterm]; rcases d with _ | d
  · rw [Finset.sum_range_one]; simp
  · simp only [map_zsmul, add_mul, map_add, mul_assoc, smul_add]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single (d + 1)
        (fun c _ hne ↦ by rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne,
          smul_zero]) (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
      Finset.sum_eq_single d
        (fun c _ hne ↦ by rw [coeff_succ_X_mul, coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, smul_zero])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    have hch := Ring.choose_succ_succ (r - 1) d; rw [sub_add_cancel] at hch
    have hstepd : m + step * (d : ℤ) + step = m + step * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [coeff_C_mul_X_pow, coeff_succ_X_mul, ↓reduceIte, coeff_mk, hstepd, ← add_smul,
      add_comm (Ring.choose (r - 1) (d + 1)), ← hch]

omit [Algebra ℚ R] in
private theorem zpow_conj_ringChoose_of_two_term
    (w : (PowerSeries (Module.End R (FockSpace R)))ˣ) (op : ℤ → Module.End R (FockSpace R))
    (step : ℤ)
    (hw : ∀ q : ℤ, (w : PowerSeries (Module.End R (FockSpace R))) * C (op q) *
        (↑w⁻¹ : PowerSeries (Module.End R (FockSpace R))) = C (op q) + X * C (op (q + step)))
    (k m : ℤ) :
    (↑(w ^ k) : PowerSeries (Module.End R (FockSpace R))) * C (op m) *
        (↑(w ^ (-k)) : PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ Ring.choose k d • op (m + step * d) := by
  let S := PowerSeries (Module.End R (FockSpace R))
  have hfwd (r : ℤ) : (w : S) * (mk fun d ↦ Ring.choose (r - 1) d • op (m + step * d)) *
      (↑w⁻¹ : S) = mk fun d ↦ Ring.choose r d • op (m + step * d) :=
    conj_two_term_series w op step hw r m
  have hbwd (r : ℤ) : (↑w⁻¹ : S) * (mk fun d ↦ Ring.choose r d • op (m + step * d)) * (w : S) =
      mk fun d ↦ Ring.choose (r - 1) d • op (m + step * d) := by
    calc (↑w⁻¹ : S) * (mk fun d ↦ Ring.choose r d • op (m + step * d)) * (w : S)
        = ((↑w⁻¹ : S) * (w : S)) * (mk fun d ↦ Ring.choose (r - 1) d •
            op (m + step * d)) * ((↑w⁻¹ : S) * (w : S)) := by rw [← hfwd r]; simp only [mul_assoc]
      _ = _ := by rw [Units.inv_mul, one_mul, mul_one]
  induction k with
  | zero => ext d; rw [neg_zero, zpow_zero, Units.val_one, one_mul, mul_one, coeff_mk,
      Ring.choose_zero_ite]; cases d <;> simp [coeff_C]
  | succ n ih =>
    have hc1 : (w : S) * ↑(w ^ (n : ℤ)) = ↑(w ^ ((n : ℤ) + 1)) := by
      rw [← Units.val_mul, ← zpow_one_add, add_comm]
    have hc2 : (↑(w ^ (-(n : ℤ))) : S) * (↑w⁻¹ : S) = ↑(w ^ (-((n : ℤ) + 1))) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, ← neg_add]
    rw [← hc1, ← hc2, show ((w : S) * ↑(w ^ (n : ℤ))) * C (op m) *
        (↑(w ^ (-(n : ℤ))) * (↑w⁻¹ : S)) =
      (w : S) * (↑(w ^ (n : ℤ)) * C (op m) * ↑(w ^ (-(n : ℤ)))) * (↑w⁻¹ : S) by
      simp only [mul_assoc], ih]
    simpa using hfwd ((n : ℤ) + 1)
  | pred n ih =>
    have hc1 : (↑w⁻¹ : S) * ↑(w ^ (-(n : ℤ))) = ↑(w ^ (-(n : ℤ) - 1)) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, add_comm, sub_eq_add_neg]
    have hc2 : (↑(w ^ (n : ℤ)) : S) * (w : S) = ↑(w ^ (-(-(n : ℤ) - 1))) := by
      rw [← Units.val_mul, ← zpow_add_one, show -(-(n : ℤ) - 1) = (n : ℤ) + 1 by omega]
    rw [neg_neg] at ih
    rw [← hc1, ← hc2, show ((↑w⁻¹ : S) * ↑(w ^ (-(n : ℤ)))) * C (op m) *
        (↑(w ^ (n : ℤ)) * (w : S)) =
      (↑w⁻¹ : S) * (↑(w ^ (-(n : ℤ))) * C (op m) * ↑(w ^ (n : ℤ))) * (w : S) by
      simp only [mul_assoc], ih]
    exact hbwd (-(n : ℤ))

/-- Integer-power conjugation of `psiEnd` by `expNegSingleUnit (-X) ^ k` (`e^{k H_-(-X)}`). -/
theorem expNegSingleUnit_neg_X_zpow_conj_psiEnd (k m : ℤ) :
    (↑(expNegSingleUnit (-X : PowerSeries R) ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        C (psiEnd m) *
        (↑(expNegSingleUnit (-X : PowerSeries R) ^ (-k)) :
          PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ Ring.choose (-k) d • psiEnd (m + (d : ℤ)) := by
  have hw : ∀ q : ℤ, (↑(expNegSingleUnit (-X : PowerSeries R))⁻¹ :
        PowerSeries (Module.End R (FockSpace R))) * C (psiEnd q) *
        (↑((expNegSingleUnit (-X : PowerSeries R))⁻¹)⁻¹ :
          PowerSeries (Module.End R (FockSpace R))) = C (psiEnd q) + X * C (psiEnd (q + 1)) :=
    fun q ↦ by simpa [sub_eq_add_neg] using
      expNegSingleUnit_inv_conj_psiEnd (R := R) (y := -X) (by simp) q
  have h := zpow_conj_ringChoose_of_two_term (expNegSingleUnit (-X : PowerSeries R))⁻¹ psiEnd 1 hw
    (-k) m
  simp only [one_mul, inv_zpow, ← zpow_neg, neg_neg] at h; exact h

/-- Integer-power conjugation of `psiStarEnd` by `expNegSingleUnit (-X) ^ k` (`e^{k H_-(-X)}`). -/
theorem expNegSingleUnit_neg_X_zpow_conj_psiStarEnd (k m : ℤ) :
    (↑(expNegSingleUnit (-X : PowerSeries R) ^ k) : PowerSeries (Module.End R (FockSpace R))) *
        C (psiStarEnd m) *
        (↑(expNegSingleUnit (-X : PowerSeries R) ^ (-k)) :
          PowerSeries (Module.End R (FockSpace R))) =
      mk fun d ↦ Ring.choose k d • psiStarEnd (m - (d : ℤ)) := by
  have hw : ∀ q : ℤ, (expNegSingleUnit (-X : PowerSeries R) :
        PowerSeries (Module.End R (FockSpace R))) * C (psiStarEnd q) *
        (↑(expNegSingleUnit (-X : PowerSeries R))⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      C (psiStarEnd q) + X * C (psiStarEnd (q + (-1))) := fun q ↦ by
    simpa [sub_eq_add_neg] using expNegSingleUnit_conj_psiStarEnd (R := R) (y := -X) (by simp) q
  simpa only [sub_eq_add_neg, neg_one_mul] using zpow_conj_ringChoose_of_two_term
    (expNegSingleUnit (-X : PowerSeries R)) psiStarEnd (-1) hw k m

private theorem expPosEnd_conj_negSingleHamiltonian (t : ℕ → R) (y : PowerSeries R) :
    C (expPosEnd t) * (-negSingleHamiltonian y) * C (expPosEnd (-t)) =
      centralSeries (-mk fun d ↦ ∑ n ∈ Finset.Icc 1 d, t n * coeff d (y ^ n)) +
        (-negSingleHamiltonian y) := by
  rw [mul_neg, neg_mul, map_neg, ← neg_add, neg_inj]; refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_mul_C, coeff_C_mul, map_add, coeff_centralSeries, coeff_mk, coeff_negSingleHamiltonian,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun n hn ↦ by
      rw [mul_smul_comm, smul_mul_assoc, expPosEnd_conj_currentOp_neg t (Finset.mem_Icc.mp hn).1,
        smul_add, smul_smul], Finset.sum_add_distrib, add_comm]
  congr 1; rw [Module.algebraMap_end_eq_smul_id, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  have hqn : algebraMap ℚ R (1 / (n : ℚ)) * (n : R) = 1 := by
    simpa using congr_arg (algebraMap ℚ R) (one_div_mul_cancel hn0)
  congr 1; calc algebraMap ℚ R (1 / (n : ℚ)) * coeff d (y ^ n) * ((n : R) * t n)
      = (algebraMap ℚ R (1 / (n : ℚ)) * (n : R)) * (t n * coeff d (y ^ n)) := by ring
    _ = t n * coeff d (y ^ n) := by rw [hqn, one_mul]

private theorem sum_logSeries_smul (c : R) (y : PowerSeries R) (d : ℕ) :
    ∑ n ∈ Finset.Icc 1 d, singleVarCoupling c n * coeff d (y ^ n) = coeff d (logSeries (c • y)) :=
  by rw [coeff_logSeries]; refine Finset.sum_congr rfl fun n hn ↦ ?_
     rw [singleVarCoupling_of_ne_zero c (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), smul_pow,
       coeff_smul, smul_eq_mul]; ring

/-- Multi-variable positive-negative bosonic Weyl commutation between
`expPosEnd (powerSumCoupling X)` and `(expNegAlphabetUnit Y)⁻¹`. -/
theorem expPosEnd_powerSum_mul_expNegAlphabetUnit_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → R) (Y : κ → PowerSeries R) (hY : ∀ j, constantCoeff (Y j) = 0) :
    C (expPosEnd (powerSumCoupling X)) *
        (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      centralSeries (∏ i : ι, ∏ j : κ, (1 - X i • Y j)) *
        (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        C (expPosEnd (powerSumCoupling X)) := by
  let z : PowerSeries R := -∑ i : ι, ∑ j : κ, logSeries (X i • Y j)
  have hz : constantCoeff z = 0 := by simp [z]
  have hc0 : ∀ i j, constantCoeff (X i • Y j) = 0 := fun i j ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, hY j,
      smul_zero]
  have hexpz : expSeries z = ∏ i : ι, ∏ j : κ, (1 - X i • Y j) := by
    simp only [z, ← Finset.sum_neg_distrib]
    rw [expSeries_sum _ _ fun _ _ ↦ by simp [constantCoeff_logSeries]]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [expSeries_sum _ _ fun _ _ ↦ by simp [constantCoeff_logSeries]]
    exact Finset.prod_congr rfl fun j _ ↦ expSeries_neg_logSeries (hc0 i j)
  have hconj : C (expPosUnit (powerSumCoupling X) : Module.End R (FockSpace R)) *
        (-negAlphabetHamiltonian Y) *
        C (↑(expPosUnit (powerSumCoupling X))⁻¹ : Module.End R (FockSpace R)) =
      centralSeries z + (-negAlphabetHamiltonian Y) := by
    rw [val_expPosUnit, val_inv_expPosUnit, negAlphabetHamiltonian_def, ← Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have hsum : ∀ j : κ, C (expPosEnd (powerSumCoupling X)) * (-negSingleHamiltonian (Y j)) *
          C (expPosEnd (-powerSumCoupling X)) =
        centralSeries (-mk fun d ↦ ∑ n ∈ Finset.Icc 1 d,
          powerSumCoupling X n * coeff d (Y j ^ n)) + (-negSingleHamiltonian (Y j)) :=
      fun j ↦ expPosEnd_conj_negSingleHamiltonian (powerSumCoupling X) (Y j)
    simp_rw [hsum, Finset.sum_add_distrib]; congr 1
    rw [← map_sum, Finset.sum_neg_distrib]; congr 2
    ext d; simp only [map_sum, coeff_mk, powerSumCoupling_def, Finset.sum_apply, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 d)]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sum_logSeries_smul (X i) (Y j) d
  have hweyl := conj_unit_expSeries_of_central_add (expPosUnit (powerSumCoupling X))
    (by simp [constantCoeff_negAlphabetHamiltonian]) hz hconj
  rw [hexpz, val_expPosUnit, val_inv_expPosUnit] at hweyl
  calc C (expPosEnd (powerSumCoupling X)) *
          (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R)))
      = (C (expPosEnd (powerSumCoupling X)) * expSeries (-negAlphabetHamiltonian Y) *
            C (expPosEnd (-powerSumCoupling X))) * C (expPosEnd (powerSumCoupling X)) := by
          rw [val_inv_expNegAlphabetUnit, mul_assoc, mul_assoc, ← map_mul C, expPosEnd_neg_mul,
            map_one, mul_one]
    _ = centralSeries (∏ i : ι, ∏ j : κ, (1 - X i • Y j)) *
          (↑(expNegAlphabetUnit Y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
          C (expPosEnd (powerSumCoupling X)) := by rw [hweyl, val_inv_expNegAlphabetUnit]

/-- Single-variable positive-negative bosonic Weyl commutation between
`expPosEnd (singleVarCoupling c)` and `(expNegSingleUnit y)⁻¹`. -/
theorem expPosEnd_singleVar_mul_expNegSingleUnit_inv (c : R) {y : PowerSeries R}
    (hy : constantCoeff y = 0) :
    C (expPosEnd (singleVarCoupling c)) *
        (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      centralSeries (1 - c • y) *
        (↑(expNegSingleUnit y)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        C (expPosEnd (singleVarCoupling c)) := by
  have h := expPosEnd_powerSum_mul_expNegAlphabetUnit_inv (fun _ : Unit ↦ c) (fun _ : Unit ↦ y)
    (fun _ ↦ hy)
  have hp : powerSumCoupling (fun _ : Unit ↦ c) = singleVarCoupling c := by
    rw [powerSumCoupling_def, Fintype.sum_unique]
  have ha : (expNegAlphabetUnit (fun _ : Unit ↦ y))⁻¹ = (expNegSingleUnit y)⁻¹ := by
    rw [← expNegSingleUnit_eq_expNegAlphabetUnit]
  simpa [hp, ha] using h

end NegVertexOperator

end FreeFermion
