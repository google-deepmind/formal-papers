module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Affine-Linear Multivariate Lagrange Inversion

This module formalizes Laurent constant-term extraction, multivariate polynomial embeddings into
Laurent polynomials, and the affine-linear multivariate Lagrange inversion theorem for formal
power series over `AddMonoidAlgebra R (Fin m → ℤ)`.

## Main declarations

- `MvPowerSeries.laurentConstCoeff`: `R`-linear constant-term extraction `[z^0]` on
  `AddMonoidAlgebra R (Fin m → ℤ)`.
- `MvPowerSeries.mvSeriesLaurentConstCoeff`, `MvPowerSeries.powerSeriesLaurentConstCoeff`:
  coefficientwise Laurent constant-term extraction on multivariate and univariate formal power
  series.
- `MvPowerSeries.mvPolyToLaurent`: canonical `R`-algebra embedding of `MvPolynomial (Fin m) R`
  into `AddMonoidAlgebra R (Fin m → ℤ)`.
- `MvPowerSeries.laurentLift`: coefficientwise inclusion of `MvPowerSeries τ R` into
  `MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))`.
- `MvPowerSeries.rowRatio`, `MvPowerSeries.isUnit_one_sub_rowRatio`,
  `MvPowerSeries.isUnit_det_one_sub`: row ratios and invertibility criteria for `1 - U` and
  `1 - rowRatio U v i`.
- `MvPowerSeries.affineLagrangeInversion`: for a matrix `U` and vector `v` of formal power series
  with zero constant coefficients, every monomial in the unique solution `y = (1 - U)⁻¹ *ᵥ v` of
  `y = U *ᵥ y + v` equals the Laurent constant term `[z^0]` of
  `z^a * det(1 - U) * ∏ i, (1 - rowRatio U v i)⁻¹`.

All results are proved under standard Lean axioms.

## Formalization notes

None.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

open scoped Matrix

/-! ### Section 1: Laurent Constant-Term Extraction and Polynomial Embedding -/

/-- The `R`-linear map extracting the constant term `[z^0]` of a multivariate Laurent polynomial
in `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def laurentConstCoeff {m : ℕ} {R : Type*} [Semiring R] :
    AddMonoidAlgebra R (Fin m → ℤ) →ₗ[R] R where
  toFun h := h.coeff 0
  map_add' _ _ := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' _ _ := by simp [AddMonoidAlgebra.coeff_smul]

@[simp]
theorem laurentConstCoeff_apply {m : ℕ} {R : Type*} [Semiring R]
    (h : AddMonoidAlgebra R (Fin m → ℤ)) : laurentConstCoeff h = h.coeff 0 := by rfl

/-- Coefficientwise extraction of the Laurent constant term `[z^0]` from a multivariate formal
power series with coefficients in `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def mvSeriesLaurentConstCoeff {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (f : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) : MvPowerSeries τ R :=
  fun μ ↦ (coeff μ f).coeff 0

@[simp]
theorem coeff_mvSeriesLaurentConstCoeff {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (f : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) (μ : τ →₀ ℕ) :
    coeff μ (mvSeriesLaurentConstCoeff f) = (coeff μ f).coeff 0 := by rfl

@[simp]
theorem mvSeriesLaurentConstCoeff_zero {τ : Type*} {m : ℕ} {R : Type*} [Semiring R] :
    mvSeriesLaurentConstCoeff (0 : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) = 0 := by
  ext μ; simp [AddMonoidAlgebra.coeff_zero]

@[simp]
theorem mvSeriesLaurentConstCoeff_add {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (f g : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) :
    mvSeriesLaurentConstCoeff (f + g) =
      mvSeriesLaurentConstCoeff f + mvSeriesLaurentConstCoeff g := by
  ext μ; simp [AddMonoidAlgebra.coeff_add]

theorem mvSeriesLaurentConstCoeff_sum {ι τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) :
    mvSeriesLaurentConstCoeff (∑ i ∈ s, f i) = ∑ i ∈ s, mvSeriesLaurentConstCoeff (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coefficientwise extraction of the Laurent constant term `[z^0]` from a univariate formal
power series with coefficients in `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def powerSeriesLaurentConstCoeff {m : ℕ} {R : Type*} [Semiring R]
    (f : PowerSeries (AddMonoidAlgebra R (Fin m → ℤ))) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).coeff 0

@[simp]
theorem coeff_powerSeriesLaurentConstCoeff {m : ℕ} {R : Type*} [Semiring R]
    (f : PowerSeries (AddMonoidAlgebra R (Fin m → ℤ))) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesLaurentConstCoeff f) = (PowerSeries.coeff n f).coeff 0 := by
  simp [powerSeriesLaurentConstCoeff]

/-- The `R`-algebra homomorphism embedding multivariate polynomials `MvPolynomial (Fin m) R`
into multivariate Laurent polynomials `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def mvPolyToLaurent {m : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin m) R →ₐ[R] AddMonoidAlgebra R (Fin m → ℤ) :=
  MvPolynomial.aeval fun i : Fin m ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R)

theorem mvPolyToLaurent_def {m : ℕ} {R : Type*} [CommSemiring R] :
    (mvPolyToLaurent : MvPolynomial (Fin m) R →ₐ[R] AddMonoidAlgebra R (Fin m → ℤ)) =
      MvPolynomial.aeval fun i : Fin m ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R) := by
  rfl

@[simp]
theorem mvPolyToLaurent_X {m : ℕ} {R : Type*} [CommSemiring R] (i : Fin m) :
    mvPolyToLaurent (MvPolynomial.X i : MvPolynomial (Fin m) R) =
      AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : R) := by simp [mvPolyToLaurent]

/-- `mvPolyToLaurent` maps constant polynomials `C r` to the degree-`0` Laurent monomial `r`. -/
theorem mvPolyToLaurent_C {m : ℕ} {R : Type*} [CommSemiring R] (r : R) :
    mvPolyToLaurent (MvPolynomial.C r : MvPolynomial (Fin m) R) =
      AddMonoidAlgebra.single (0 : Fin m → ℤ) r := by
  simp [mvPolyToLaurent, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def]

/-- Coefficientwise inclusion of `MvPowerSeries τ R` into
`MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))` sending each coefficient `r` to `r * z^0`. -/
noncomputable def laurentLift {τ : Type*} {m : ℕ} {R : Type*} [Semiring R] :
    MvPowerSeries τ R →+* MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)) :=
  MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := R))

theorem laurentLift_def {τ : Type*} {m : ℕ} {R : Type*} [Semiring R] :
    (laurentLift : MvPowerSeries τ R →+* MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) =
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := Fin m → ℤ) (R := R)) := by rfl

@[simp]
theorem coeff_laurentLift {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (f : MvPowerSeries τ R) (μ : τ →₀ ℕ) :
    coeff μ (laurentLift (m := m) f) = AddMonoidAlgebra.single (0 : Fin m → ℤ) (coeff μ f) := by
  simp [laurentLift]

@[simp]
theorem constantCoeff_laurentLift {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (f : MvPowerSeries τ R) :
    constantCoeff (laurentLift (m := m) f) =
      AddMonoidAlgebra.single (0 : Fin m → ℤ) (constantCoeff f) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact coeff_laurentLift (m := m) f 0

@[simp]
theorem laurentLift_C {τ : Type*} {m : ℕ} {R : Type*} [Semiring R] (r : R) :
    laurentLift (m := m) (C (σ := τ) r) = C (AddMonoidAlgebra.single (0 : Fin m → ℤ) r) := by
  rw [laurentLift_def, MvPowerSeries.map_C]; rfl

@[simp]
theorem laurentLift_X {τ : Type*} {m : ℕ} {R : Type*} [Semiring R] (i : τ) :
    laurentLift (m := m) (X (R := R) i) = X i := by
  rw [laurentLift_def, MvPowerSeries.map_X]

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private lemma coeff_single_mul {R G : Type*} [Semiring R] [AddCommGroup G]
    (a : G) (r : R) (f : AddMonoidAlgebra R G) (b : G) :
    (AddMonoidAlgebra.single a r * f).coeff b = r * f.coeff (b - a) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : b - a ∈ f.coeff.support
  · rw [Finset.sum_eq_single (b - a)]
    · simp [add_sub_cancel]
    · intro x _ hx
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hx (by rw [heq, add_sub_cancel_left]))
    · intro hn; exact (hn h).elim
  · rw [Finset.sum_eq_zero]
    · simp [Finsupp.notMem_support_iff.mp h]
    · intro x hx
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (h (by rwa [heq, add_sub_cancel_left]))

private lemma coeff_mul_zero {R G : Type*} [Semiring R] [AddCommGroup G]
    (f g : AddMonoidAlgebra R G) :
    (f * g).coeff 0 = ∑ e ∈ f.coeff.support, f.coeff e * g.coeff (-e) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [coeff_single_mul, zero_sub]

/-- Extracting the Laurent constant term is left `MvPowerSeries τ R`-linear with respect to
`laurentLift`. -/
theorem mvSeriesLaurentConstCoeff_laurentLift_mul {τ : Type*} {m : ℕ} {R : Type*} [Semiring R]
    (c : MvPowerSeries τ R) (f : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ))) :
    mvSeriesLaurentConstCoeff (laurentLift (m := m) c * f) = c * mvSeriesLaurentConstCoeff f := by
  classical
  ext μ
  simp only [coeff_mvSeriesLaurentConstCoeff, coeff_mul, AddMonoidAlgebra.coeff_sum,
    finsupp_sum_apply, coeff_laurentLift]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [coeff_single_mul, sub_zero]

/-- The `i`-th row ratio `z_i⁻¹ * (∑ j, U i j * z_j + v i)` in the affine-linear Lagrange
inversion formula. -/
noncomputable def rowRatio {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R)) (v : Fin m → MvPowerSeries τ R) (i : Fin m) :
    MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)) :=
  C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1) *
    (∑ j : Fin m, laurentLift (U i j) * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
      laurentLift (v i))

theorem rowRatio_def {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R)) (v : Fin m → MvPowerSeries τ R) (i : Fin m) :
    rowRatio U v i =
      C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1) *
        (∑ j : Fin m, laurentLift (U i j) * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
          laurentLift (v i)) := by rfl

@[simp]
theorem constantCoeff_rowRatio {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R)) (v : Fin m → MvPowerSeries τ R)
    (hU : ∀ i j, constantCoeff (U i j) = 0) (hv : ∀ i, constantCoeff (v i) = 0) (i : Fin m) :
    constantCoeff (rowRatio U v i) = 0 := by simp [rowRatio, hU, hv]

/-- When `U` and `v` have zero constant terms, `1 - rowRatio U v i` is a unit in the Laurent
multivariate power series ring. -/
theorem isUnit_one_sub_rowRatio {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R)) (v : Fin m → MvPowerSeries τ R)
    (hU : ∀ i j, constantCoeff (U i j) = 0) (hv : ∀ i, constantCoeff (v i) = 0) (i : Fin m) :
    IsUnit (1 - rowRatio U v i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one,
    constantCoeff_rowRatio U v hU hv i, sub_zero]; exact isUnit_one

/-- When every entry of `U` has zero constant term, `det (1 - U)` is a unit in
`MvPowerSeries τ R`. -/
theorem isUnit_det_one_sub {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R))
    (hU : ∀ i j, constantCoeff (U i j) = 0) : IsUnit (1 - U).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have hmap : constantCoeff.mapMatrix (1 - U) = (1 : Matrix (Fin m) (Fin m) R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hU]
    · simp [hij, hU]
  rw [hmap, Matrix.det_one]; exact isUnit_one

/-! ### Section 2: 1-Variable Laurent Substitution and Affine-Linear Lagrange Inversion -/

private lemma coeff_pow_eq_zero_of_c0 {τ B : Type*} [CommRing B]
    {w : MvPowerSeries τ B} (hw : constantCoeff w = 0) :
    ∀ (n : ℕ) (μ : τ →₀ ℕ), μ.degree < n → coeff μ (w ^ n) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, μ, h => by
    classical
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hw, mul_zero]
    · have hpos : 0 < p.2.degree :=
        Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff p.2).mp hp2)
      have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
      rw [coeff_pow_eq_zero_of_c0 hw n p.1 (by omega), zero_mul]

private noncomputable def invOneSubExplicit {τ B : Type*} [CommRing B]
    (f : MvPowerSeries τ B) : MvPowerSeries τ B :=
  fun μ ↦ ∑ n ∈ Finset.range (μ.degree + 1), coeff μ (f ^ n)

private lemma ringInverse_one_sub_eq_explicit {τ B : Type*} [CommRing B]
    {f : MvPowerSeries τ B} (hf : constantCoeff f = 0) :
    Ring.inverse (1 - f) = invOneSubExplicit f := by
  classical
  have hmul : (1 - f) * invOneSubExplicit f = 1 := by
    ext μ; rw [sub_mul, one_mul, map_sub, coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal μ, coeff p.1 f * coeff p.2 (invOneSubExplicit f) =
        ∑ n ∈ Finset.range μ.degree, coeff μ (f ^ (n + 1)) := by
      have hinner : ∀ p ∈ Finset.antidiagonal μ,
          coeff p.1 f * coeff p.2 (invOneSubExplicit f) =
            ∑ n ∈ Finset.range μ.degree, coeff p.1 f * coeff p.2 (f ^ n) := by
        intro p hp; rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hf, zero_mul]; simp
        · have hpos : 0 < p.1.degree :=
            Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff p.1).mp hp1)
          have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
          change coeff p.1 f * ∑ n ∈ Finset.range (p.2.degree + 1), coeff p.2 (f ^ n) = _
          rw [Finset.mul_sum]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
          rw [Finset.mem_range, not_lt] at hn
          rw [coeff_pow_eq_zero_of_c0 hf n p.2 (by omega), mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ', coeff_mul]
    rw [hsum]
    change (∑ n ∈ Finset.range (μ.degree + 1), coeff μ (f ^ n)) -
      ∑ n ∈ Finset.range μ.degree, coeff μ (f ^ (n + 1)) = coeff μ 1
    rw [Finset.sum_range_succ']; simp
  have hu : IsUnit (1 - f) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hf, sub_zero]; exact isUnit_one
  calc Ring.inverse (1 - f) = Ring.inverse (1 - f) * ((1 - f) * invOneSubExplicit f) := by
        rw [hmul, mul_one]
    _ = invOneSubExplicit f := Ring.inverse_mul_cancel_left _ _ hu

private def IsNonnegZ {τ B : Type*} [Semiring B]
    (H : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) : Prop :=
  ∀ μ (k : ℤ), k < 0 → (coeff μ H).coeff k = 0

private lemma isNonnegZ_C_single {τ B : Type*} [Semiring B] (n : ℤ) (hn : 0 ≤ n) (b : B) :
    IsNonnegZ (C (AddMonoidAlgebra.single n b) : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) := by
  classical
  intro μ k hk
  by_cases hμ : μ = 0
  · subst hμ; rw [MvPowerSeries.coeff_zero_C, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hk hn))]
  · rw [MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim,
      AddMonoidAlgebra.coeff_zero]; rfl

private lemma isNonnegZ_one {τ B : Type*} [Semiring B] :
    IsNonnegZ (1 : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) := by
  simpa [← AddMonoidAlgebra.one_def] using isNonnegZ_C_single (τ := τ) (0 : ℤ) le_rfl (1 : B)

private lemma isNonnegZ_map_singleZero {τ B : Type*} [Semiring B] (f : MvPowerSeries τ B) :
    IsNonnegZ (MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := B)) f) := by
  intro μ k hk; simp only [coeff_map, AddMonoidAlgebra.singleZeroRingHom_apply]
  change (AddMonoidAlgebra.single (0 : ℤ) (coeff μ f)).coeff k = 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (ne_of_lt hk)]

private lemma isNonnegZ_add {τ B : Type*} [Semiring B]
    {H₁ H₂ : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (h₁ : IsNonnegZ H₁) (h₂ : IsNonnegZ H₂) : IsNonnegZ (H₁ + H₂) := fun μ k hk ↦ by
  simp [AddMonoidAlgebra.coeff_add, h₁ μ k hk, h₂ μ k hk]

private lemma isNonnegZ_sub {τ B : Type*} [Ring B]
    {H₁ H₂ : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (h₁ : IsNonnegZ H₁) (h₂ : IsNonnegZ H₂) : IsNonnegZ (H₁ - H₂) := fun μ k hk ↦ by
  have hadd := congrArg (fun g : ℤ →₀ B ↦ g k)
    (AddMonoidAlgebra.coeff_add (coeff μ (H₁ - H₂)) (coeff μ H₂))
  rw [← map_add, sub_add_cancel] at hadd
  simp only [FunLike.coe_add, Pi.add_apply, h₁ μ k hk, h₂ μ k hk, add_zero] at hadd
  exact hadd.symm

private lemma isNonnegZ_mul {τ B : Type*} [Semiring B]
    {H₁ H₂ : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (h₁ : IsNonnegZ H₁) (h₂ : IsNonnegZ H₂) : IsNonnegZ (H₁ * H₂) := by
  classical
  intro μ k hk; rw [coeff_mul, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_; rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
  have hge₁ : 0 ≤ m₁ := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hm₁) (h₁ p.1 m₁ (not_le.mp hlt))
  have hge₂ : 0 ≤ m₂ := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hm₂) (h₂ p.2 m₂ (not_le.mp hlt))
  exact ite_eq_right_iff.mpr fun heq ↦
    False.elim (ne_of_gt (lt_of_lt_of_le hk (add_nonneg hge₁ hge₂)) heq)

private lemma isNonnegZ_prod {ι τ B : Type*} [CommSemiring B]
    (s : Finset ι) (f : ι → MvPowerSeries τ (AddMonoidAlgebra B ℤ))
    (hf : ∀ i ∈ s, IsNonnegZ (f i)) : IsNonnegZ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isNonnegZ_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNonnegZ_mul (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isNonnegZ_ringInverse_one_sub {τ B : Type*} [CommRing B]
    {f : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (hf0 : constantCoeff f = 0) (hf : IsNonnegZ f) : IsNonnegZ (Ring.inverse (1 - f)) := by
  have hpow : ∀ n : ℕ, IsNonnegZ (f ^ n) := fun n ↦ by
    induction n with
    | zero => simpa using isNonnegZ_one
    | succ n ih => rw [pow_succ]; exact isNonnegZ_mul ih hf
  rw [ringInverse_one_sub_eq_explicit hf0]; intro μ k hk
  change (∑ n ∈ Finset.range (μ.degree + 1), coeff μ (f ^ n)).coeff k = 0
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  exact Finset.sum_eq_zero fun n _ ↦ hpow n μ k hk

private noncomputable def evalPolyZ {τ B : Type*} [CommRing B]
    (w : MvPowerSeries τ B) (h : AddMonoidAlgebra B ℤ) : MvPowerSeries τ B :=
  ∑ k ∈ h.coeff.support, C (h.coeff k) * w ^ k.toNat

private lemma evalPolyZ_single {τ B : Type*} [CommRing B]
    (w : MvPowerSeries τ B) (n : ℤ) (b : B) :
    evalPolyZ w (AddMonoidAlgebra.single n b) = C b * w ^ n.toNat := by
  classical
  by_cases hb : b = 0
  · subst hb; simp [evalPolyZ, AddMonoidAlgebra.coeff_zero]
  · simp [evalPolyZ, AddMonoidAlgebra.coeff_single, Finsupp.support_single n hb]

private lemma evalPolyZ_add {τ B : Type*} [CommRing B]
    (w : MvPowerSeries τ B) (h₁ h₂ : AddMonoidAlgebra B ℤ) :
    evalPolyZ w (h₁ + h₂) = evalPolyZ w h₁ + evalPolyZ w h₂ := by
  classical
  let s := h₁.coeff.support ∪ h₂.coeff.support
  have hsub : ∀ h : AddMonoidAlgebra B ℤ, h.coeff.support ⊆ s →
      evalPolyZ w h = ∑ k ∈ s, C (h.coeff k) * w ^ k.toNat := fun h hs ↦
    Finset.sum_subset hs fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, map_zero, zero_mul]
  rw [hsub (h₁ + h₂) (by rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add),
    hsub h₁ Finset.subset_union_left, hsub h₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, map_add, add_mul]

private lemma evalPolyZ_sum {ι τ B : Type*} [CommRing B]
    (w : MvPowerSeries τ B) (s : Finset ι) (f : ι → AddMonoidAlgebra B ℤ) :
    evalPolyZ w (∑ i ∈ s, f i) = ∑ i ∈ s, evalPolyZ w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalPolyZ, AddMonoidAlgebra.coeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, evalPolyZ_add, ih]

private lemma evalPolyZ_mul {τ B : Type*} [CommRing B]
    (w : MvPowerSeries τ B) {h₁ h₂ : AddMonoidAlgebra B ℤ}
    (hn₁ : ∀ k : ℤ, k < 0 → h₁.coeff k = 0) (hn₂ : ∀ k : ℤ, k < 0 → h₂.coeff k = 0) :
    evalPolyZ w (h₁ * h₂) = evalPolyZ w h₁ * evalPolyZ w h₂ := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single h₁, ← AddMonoidAlgebra.sum_coeff_single h₂]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    evalPolyZ_sum, evalPolyZ_single]
  simp only [evalPolyZ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hge₁ : 0 ≤ k₁ := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hk₁) (hn₁ k₁ (not_le.mp hlt))
  have hge₂ : 0 ≤ k₂ := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hk₂) (hn₂ k₂ (not_le.mp hlt))
  rw [show (k₁ + k₂).toNat = k₁.toNat + k₂.toNat by omega, pow_add, map_mul]; ring

private noncomputable def evalZ {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) (H : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) : MvPowerSeries τ B :=
  fun μ ↦ ∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 H))

private lemma evalZ_C_single {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) (n : ℤ) (b : B) :
    evalZ w (C (AddMonoidAlgebra.single n b)) = C b * w ^ n.toNat := by
  ext μ; change ∑ p ∈ Finset.antidiagonal μ, _ = _
  rw [Finset.sum_eq_single (0, μ)]
  · simp [evalPolyZ_single]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hp))
    simp [MvPowerSeries.coeff_C, hp1, evalPolyZ, AddMonoidAlgebra.coeff_zero]
  · intro hmem; simp at hmem

private lemma evalZ_one {τ B : Type*} [DecidableEq τ] [CommRing B] (w : MvPowerSeries τ B) :
    evalZ w 1 = 1 := by
  rw [show (1 : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) = C (AddMonoidAlgebra.single 0 1) by
    rw [← AddMonoidAlgebra.one_def, map_one], evalZ_C_single]; simp

private lemma evalZ_add {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) (H₁ H₂ : MvPowerSeries τ (AddMonoidAlgebra B ℤ)) :
    evalZ w (H₁ + H₂) = evalZ w H₁ + evalZ w H₂ := by
  ext μ
  change ∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 (H₁ + H₂))) =
    (∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 H₁))) +
    ∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 H₂))
  simp [evalPolyZ_add, Finset.sum_add_distrib]

private lemma evalZ_map_singleZero {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w f : MvPowerSeries τ B) :
    evalZ w (MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := B)) f) = f := by
  ext μ; change ∑ p ∈ Finset.antidiagonal μ, _ = _
  rw [Finset.sum_eq_single (μ, 0)]
  · simp [evalPolyZ_single]
  · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by simpa [h0] using hp) h0)
    simp [evalPolyZ_single, MvPowerSeries.coeff_C, hp2]
  · intro hmem; simp at hmem

private lemma sum_antidiagonal_four {τ B : Type*} [DecidableEq τ] [AddCommMonoid B]
    (μ : τ →₀ ℕ) (g : (τ →₀ ℕ) → (τ →₀ ℕ) → (τ →₀ ℕ) → (τ →₀ ℕ) → B) :
    (∑ p ∈ Finset.antidiagonal μ, ∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal p.2,
      g q.1 q.2 r.1 r.2) =
    (∑ p ∈ Finset.antidiagonal μ, ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
      g a.1 b.1 a.2 b.2) := by
  let S := (Finset.antidiagonal μ).sigma fun p ↦
    (Finset.antidiagonal p.1) ×ˢ (Finset.antidiagonal p.2)
  have h1 : (∑ p ∈ Finset.antidiagonal μ, ∑ q ∈ Finset.antidiagonal p.1,
      ∑ r ∈ Finset.antidiagonal p.2, g q.1 q.2 r.1 r.2) =
      ∑ x ∈ S, g x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_product]
  have h2 : (∑ p ∈ Finset.antidiagonal μ, ∑ a ∈ Finset.antidiagonal p.1,
      ∑ b ∈ Finset.antidiagonal p.2, g a.1 b.1 a.2 b.2) =
      ∑ x ∈ S, g x.2.1.1 x.2.2.1 x.2.1.2 x.2.2.2 := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_product]
  rw [h1, h2]
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2),
    ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨p, ⟨q, r⟩⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by calc (q.1 + r.1) + (q.2 + r.2) = (q.1 + q.2) + (r.1 + r.2) := by abel
      _ = p.1 + p.2 := by rw [hx.2.1, hx.2.2]
      _ = μ := hx.1, trivial, trivial⟩
  · intro ⟨p₁, ⟨q₁, r₁⟩⟩ hx₁ ⟨p₂, ⟨q₂, r₂⟩⟩ hx₂ heq
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨_, ⟨hq1, hr1⟩, ⟨hq2, hr2⟩⟩
    have hq : q₁ = q₂ := Prod.ext hq1 hq2
    have hr : r₁ = r₂ := Prod.ext hr1 hr2
    have hp : p₁ = p₂ := Prod.ext (by rw [← hx₁.2.1, ← hx₂.2.1, hq])
      (by rw [← hx₁.2.2, ← hx₂.2.2, hr])
    subst hp; subst hq; subst hr; rfl
  · intro ⟨p, ⟨a, b⟩⟩ hy
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(a.1 + b.1, a.2 + b.2), ((a.1, b.1), (a.2, b.2))⟩, ?_, by simp [hy.2.1, hy.2.2]⟩
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal]
    exact ⟨by calc (a.1 + b.1) + (a.2 + b.2) = (a.1 + a.2) + (b.1 + b.2) := by abel
      _ = p.1 + p.2 := by rw [hy.2.1, hy.2.2]
      _ = μ := hy.1, trivial, trivial⟩

private lemma evalZ_mul {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) {H₁ H₂ : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (h₁ : IsNonnegZ H₁) (h₂ : IsNonnegZ H₂) : evalZ w (H₁ * H₂) = evalZ w H₁ * evalZ w H₂ := by
  ext μ
  change ∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 (H₁ * H₂))) =
    coeff μ (evalZ w H₁ * evalZ w H₂)
  rw [coeff_mul]; simp only [coeff_mul, evalPolyZ_sum, map_sum]
  have hL : ∀ p ∈ Finset.antidiagonal μ,
      ∑ q ∈ Finset.antidiagonal p.1, coeff p.2 (evalPolyZ w (coeff q.1 H₁ * coeff q.2 H₂)) =
        ∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal p.2,
          coeff r.1 (evalPolyZ w (coeff q.1 H₁)) * coeff r.2 (evalPolyZ w (coeff q.2 H₂)) := by
    intro p _
    exact Finset.sum_congr rfl fun q _ ↦ by rw [evalPolyZ_mul w (h₁ q.1) (h₂ q.2), coeff_mul]
  have hR : ∀ p ∈ Finset.antidiagonal μ,
      coeff p.1 (evalZ w H₁) * coeff p.2 (evalZ w H₂) =
        ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2,
          coeff a.2 (evalPolyZ w (coeff a.1 H₁)) * coeff b.2 (evalPolyZ w (coeff b.1 H₂)) := by
    intro p _; change (∑ a ∈ Finset.antidiagonal p.1, _) * (∑ b ∈ Finset.antidiagonal p.2, _) = _
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact sum_antidiagonal_four μ fun a b c d ↦
    coeff c (evalPolyZ w (coeff a H₁)) * coeff d (evalPolyZ w (coeff b H₂))

private lemma evalZ_prod {ι τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) (s : Finset ι)
    (f : ι → MvPowerSeries τ (AddMonoidAlgebra B ℤ))
    (hf : ∀ i ∈ s, IsNonnegZ (f i)) : evalZ w (∏ i ∈ s, f i) = ∏ i ∈ s, evalZ w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalZ_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalZ_mul w (hf a (Finset.mem_insert_self _ _))
        (isNonnegZ_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma evalZ_ringInverse_one_sub {τ B : Type*} [DecidableEq τ] [CommRing B]
    (w : MvPowerSeries τ B) {f : MvPowerSeries τ (AddMonoidAlgebra B ℤ)}
    (hf0 : constantCoeff f = 0) (hf : IsNonnegZ f) (hu : IsUnit (1 - evalZ w f)) :
    evalZ w (Ring.inverse (1 - f)) = Ring.inverse (1 - evalZ w f) := by
  have hsub : evalZ w (1 - f) = 1 - evalZ w f := by
    have h := evalZ_add w (1 -
      f) f; rw [sub_add_cancel, evalZ_one] at h; exact eq_sub_of_add_eq h.symm
  have hmul : (1 - evalZ w f) * evalZ w (Ring.inverse (1 - f)) = 1 := by
    rw [← hsub, ← evalZ_mul w (isNonnegZ_sub isNonnegZ_one hf)
      (isNonnegZ_ringInverse_one_sub hf0 hf)]
    have huf : IsUnit (1 - f) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hf0, sub_zero]; exact isUnit_one
    rw [Ring.mul_inverse_cancel _ huf, evalZ_one]
  calc evalZ w (Ring.inverse (1 - f))
      = Ring.inverse (1 - evalZ w f) * ((1 - evalZ w f) * evalZ w (Ring.inverse (1 - f))) := by
        rw [Ring.inverse_mul_cancel_left _ _ hu]
    _ = Ring.inverse (1 - evalZ w f) := by rw [hmul, mul_one]

private lemma constCoeff_mul_invOneSubZ {τ B : Type*} [DecidableEq τ] [CommRing B]
    {w : MvPowerSeries τ B} (hw : constantCoeff w = 0)
    {H : MvPowerSeries τ (AddMonoidAlgebra B ℤ)} (hH : IsNonnegZ H) :
    (fun μ ↦ (coeff μ (H * Ring.inverse (1 -
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := B)) w *
        C (AddMonoidAlgebra.single (-1 : ℤ) 1)))).coeff 0) = evalZ w H := by
  let f : MvPowerSeries τ (AddMonoidAlgebra B ℤ) :=
    MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := B)) w *
      C (AddMonoidAlgebra.single (-1 : ℤ) 1)
  have hf0 : constantCoeff f = 0 := by simp [f, hw]
  have hfpow : ∀ n : ℕ, f ^ n =
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := B)) (w ^ n) *
        C (AddMonoidAlgebra.single (-(n : ℤ)) 1) := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, map_one, Nat.cast_zero, neg_zero, one_mul]
      rw [← AddMonoidAlgebra.one_def, map_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, map_mul]
      have hCm : C (AddMonoidAlgebra.single (-(n : ℤ)) (1 : B)) *
          C (AddMonoidAlgebra.single (-1 : ℤ) (1 : B)) =
          (C (AddMonoidAlgebra.single (-(↑(n + 1) : ℤ)) (1 : B)) :
            MvPowerSeries τ (AddMonoidAlgebra B ℤ)) := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]; congr 2; omega
      calc _ = (MvPowerSeries.map AddMonoidAlgebra.singleZeroRingHom (w ^ n) *
              MvPowerSeries.map AddMonoidAlgebra.singleZeroRingHom w) *
            (C (AddMonoidAlgebra.single (-(n : ℤ)) 1) * C (AddMonoidAlgebra.single (-1 : ℤ) 1))
              := by
            ring
        _ = _ := by rw [hCm]
  have hQcoeff : ∀ (μ : τ →₀ ℕ) (k : ℤ),
      (coeff μ (Ring.inverse (1 - f))).coeff k = if k ≤ 0 then coeff μ (w ^ (-k).toNat) else 0 := by
    intro μ k; rw [ringInverse_one_sub_eq_explicit hf0]
    change (∑ n ∈ Finset.range (μ.degree + 1), coeff μ (f ^ n)).coeff k = _
    rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
    have hterm : ∀ n : ℕ, (coeff μ (f ^ n)).coeff k =
        if -(n : ℤ) = k then coeff μ (w ^ n) else 0 := fun n ↦ by
      rw [hfpow n, coeff_mul_C, coeff_map, AddMonoidAlgebra.singleZeroRingHom_apply]
      change (AddMonoidAlgebra.single (0 : ℤ) (coeff μ (w ^ n)) *
        AddMonoidAlgebra.single (-(n : ℤ)) 1).coeff k = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp_rw [hterm]
    split_ifs with hk
    · by_cases hmem : (-k).toNat ∈ Finset.range (μ.degree + 1)
      · rw [Finset.sum_eq_single (-k).toNat]
        · exact ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim
        · intro n _ hne; exact ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : -(n : ℤ) ≠ k) h)
        · intro hn; exact (hn hmem).elim
      · rw [Finset.mem_range, not_lt] at hmem; rw [Finset.sum_eq_zero]
        · exact (coeff_pow_eq_zero_of_c0 hw (-k).toNat μ (by omega)).symm
        · intro n hn; rw [Finset.mem_range] at hn
          exact ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : -(n : ℤ) ≠ k) h)
    · exact Finset.sum_eq_zero fun n _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim ((by omega : -(n : ℤ) ≠ k) h)
  ext μ
  change (coeff μ (H * Ring.inverse (1 - f))).coeff 0 =
    ∑ p ∈ Finset.antidiagonal μ, coeff p.2 (evalPolyZ w (coeff p.1 H))
  rw [coeff_mul, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_mul_zero, evalPolyZ, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hge : 0 ≤ k := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hk) (hH p.1 k (not_le.mp hlt))
  rw [hQcoeff p.2 (-k), ite_eq_left_iff.mpr fun h ↦ (h (neg_nonpos.mpr hge)).elim,
    neg_neg, coeff_C_mul]

private def splitLastAddEquiv (m : ℕ) : (Fin (m + 1) → ℤ) ≃+ ℤ × (Fin m → ℤ) where
  toFun e := (e (Fin.last m), fun i ↦ e i.castSucc)
  invFun p := Fin.lastCases p.1 p.2
  left_inv e := by ext i; refine Fin.lastCases ?_ (fun _ ↦ by simp) i; simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private noncomputable def splitLastEquiv (m : ℕ) (R : Type*) [CommRing R] :
    AddMonoidAlgebra R (Fin (m + 1) → ℤ) ≃+*
      AddMonoidAlgebra (AddMonoidAlgebra R (Fin m → ℤ)) ℤ :=
  (AddMonoidAlgebra.mapDomainRingEquiv R (splitLastAddEquiv m)).trans
    AddMonoidAlgebra.curryRingEquiv

private lemma splitLastEquiv_single {m : ℕ} {R : Type*} [CommRing R]
    (e : Fin (m + 1) → ℤ) (r : R) :
    splitLastEquiv m R (AddMonoidAlgebra.single e r) =
      AddMonoidAlgebra.single (e (Fin.last m))
        (AddMonoidAlgebra.single (fun i : Fin m ↦ e i.castSucc) r) := by
  simp [splitLastEquiv, splitLastAddEquiv]

private lemma splitLastEquiv_constCoeff {m : ℕ} {R : Type*} [CommRing R]
    (h : AddMonoidAlgebra R (Fin (m + 1) → ℤ)) :
    ((splitLastEquiv m R h).coeff 0).coeff 0 = h.coeff 0 := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single h]
  rw [Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply,
    AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  have hterm : ∀ e : Fin (m + 1) → ℤ,
      ((splitLastEquiv m R (AddMonoidAlgebra.single e (h.coeff e))).coeff 0).coeff 0 =
        if e = 0 then h.coeff 0 else 0 := fun e ↦ by
    rw [splitLastEquiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hlast : e (Fin.last m) = 0
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hlast.symm).elim]
      by_cases heq : e = 0
      · subst heq; rw [ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim, AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_same
      · rw [ite_eq_right_iff.mpr fun h' ↦ (heq h').elim]
        have hcast : (fun i : Fin m ↦ e i.castSucc) ≠ 0 := fun hc ↦
          heq (funext fun j ↦ Fin.lastCases hlast (fun i ↦ congrFun hc i) j)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hcast.symm]
    · rw [ite_eq_right_iff.mpr fun h' ↦ (hlast h'.symm).elim,
        ite_eq_right_iff.mpr fun h' ↦ False.elim (hlast (by rw [h']; rfl)),
        AddMonoidAlgebra.coeff_zero]; rfl
  simp_rw [hterm]
  by_cases h0 : (0 : Fin (m + 1) → ℤ) ∈ h.coeff.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ hne; simp [hne]
    · intro hn; exact (hn h0).elim
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp h0).symm
    · intro e he; simp [show e ≠ 0 from fun h' ↦ h0 (h' ▸ he)]

private lemma det_one_sub_splitLast {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R))
    (hU : ∀ i j, constantCoeff (U i j) = 0) :
    let uInv := Ring.inverse (1 - U (Fin.last m) (Fin.last m))
    let U' : Matrix (Fin m) (Fin m) (MvPowerSeries τ R) :=
      Matrix.of fun i j ↦ U i.castSucc j.castSucc +
        U i.castSucc (Fin.last m) * uInv * U (Fin.last m) j.castSucc
    (1 - U).det = (1 - U (Fin.last m) (Fin.last m)) * (1 - U').det := by
  intro uInv U'
  let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
  let A : Matrix (Fin m) (Fin m) (MvPowerSeries τ R) :=
    Matrix.of fun i j ↦ (1 - U) i.castSucc j.castSucc
  let B : Matrix (Fin m) (Fin 1) (MvPowerSeries τ R) :=
    Matrix.of fun i _ ↦ (1 - U) i.castSucc (Fin.last m)
  let Cmat : Matrix (Fin 1) (Fin m) (MvPowerSeries τ R) :=
    Matrix.of fun _ j ↦ (1 - U) (Fin.last m) j.castSucc
  let D : Matrix (Fin 1) (Fin 1) (MvPowerSeries τ R) :=
    Matrix.of fun _ _ ↦ 1 - U (Fin.last m) (Fin.last m)
  have heL : ∀ i : Fin m, e.symm (Sum.inl i) = i.castSucc := fun i ↦ by
    ext; simp [e, finSumFinEquiv_apply_left]
  have heR : ∀ x : Fin 1, e.symm (Sum.inr x) = Fin.last m := fun x ↦ by
    rw [Fin.eq_zero x]; ext; simp [e, finSumFinEquiv_apply_right]
  have hsub : (1 - U).submatrix e.symm e.symm = Matrix.fromBlocks A B Cmat D := by
    ext x y; rcases x with i | x <;> rcases y with j | y <;>
      simp [Matrix.submatrix_apply, heL, heR, A, B, Cmat, D]
  have hu : IsUnit (1 - U (Fin.last m) (Fin.last m)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hU, sub_zero]; exact isUnit_one
  let Dinv : Matrix (Fin 1) (Fin 1) (MvPowerSeries τ R) := Matrix.of fun _ _ ↦ uInv
  let _ : Invertible D :=
    { invOf := Dinv
      invOf_mul_self := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [Dinv, D, Matrix.mul_apply, uInv, Ring.inverse_mul_cancel _ hu]
      mul_invOf_self := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [Dinv, D, Matrix.mul_apply, uInv, Ring.mul_inverse_cancel _ hu] }
  rw [← Matrix.det_submatrix_equiv_self e.symm (1 - U), hsub, Matrix.det_fromBlocks₂₂]
  have hschur : A - B * (⅟D) * Cmat = 1 - U' := by
    apply Matrix.ext; intro i j; change A i j - (B * Dinv * Cmat) i j = (1 - U') i j
    simp only [A, B, Cmat, Dinv, U', Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last j).symm, ↓reduceIte, zero_sub, Fin.castSucc_inj]
    ring
  rw [hschur]; simp [D]

private noncomputable def schurCoeff {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R)) (j : Fin m) :
    MvPowerSeries τ R :=
  Ring.inverse (1 - U (Fin.last m) (Fin.last m)) * U (Fin.last m) j.castSucc

private noncomputable def schurShift {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R))
    (v : Fin (m + 1) → MvPowerSeries τ R) : MvPowerSeries τ R :=
  Ring.inverse (1 - U (Fin.last m) (Fin.last m)) * v (Fin.last m)

private noncomputable def schurMat {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R)) :
    Matrix (Fin m) (Fin m) (MvPowerSeries τ R) :=
  Matrix.of fun i j ↦ U i.castSucc j.castSucc +
    U i.castSucc (Fin.last m) * Ring.inverse (1 - U (Fin.last m) (Fin.last m)) *
      U (Fin.last m) j.castSucc

private noncomputable def schurVec {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R))
    (v : Fin (m + 1) → MvPowerSeries τ R) (i : Fin m) : MvPowerSeries τ R :=
  v i.castSucc + U i.castSucc (Fin.last m) * schurShift U v

private lemma affineSol_splitLast {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R))
    (v : Fin (m + 1) → MvPowerSeries τ R) (hU : ∀ i j, constantCoeff (U i j) = 0) :
    (∀ i : Fin m, ((1 - U)⁻¹ *ᵥ v) i.castSucc = ((1 - schurMat U)⁻¹ *ᵥ schurVec U v) i) ∧
    ((1 - U)⁻¹ *ᵥ v) (Fin.last m) =
      ∑ j : Fin m, schurCoeff U j * ((1 - schurMat U)⁻¹ *ᵥ schurVec U v) j +
        schurShift U v := by
  let uInv := Ring.inverse (1 - U (Fin.last m) (Fin.last m))
  let c := schurCoeff U
  let cStar := schurShift U v
  let U' := schurMat U
  let v' := schurVec U v
  change (∀ i : Fin m, ((1 - U)⁻¹ *ᵥ v) i.castSucc = ((1 - U')⁻¹ *ᵥ v') i) ∧
    ((1 - U)⁻¹ *ᵥ v) (Fin.last m) = ∑ j : Fin m, c j * ((1 - U')⁻¹ *ᵥ v') j + cStar
  let uLast : MvPowerSeries τ R := 1 - U (Fin.last m) (Fin.last m)
  have huLast : IsUnit uLast := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hU, sub_zero]; exact isUnit_one
  have hU' : ∀ i j, constantCoeff (U' i j) = 0 := fun i j ↦ by simp [U', schurMat, hU]
  let y : Fin (m + 1) → MvPowerSeries τ R := (1 - U)⁻¹ *ᵥ v
  have hy_eq : (1 - U) *ᵥ y = v := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_one_sub U hU)]
  have hy_last : y (Fin.last m) = ∑ j : Fin m, c j * y j.castSucc + cStar := by
    have hrow := congrFun hy_eq (Fin.last m)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.sub_apply,
      Matrix.one_apply, ↓reduceIte] at hrow
    have hneg : ∑ x : Fin m, ((if Fin.last m = x.castSucc then (1 : MvPowerSeries τ R) else 0) -
        U (Fin.last m) x.castSucc) * y x.castSucc =
        -(∑ x : Fin m, U (Fin.last m) x.castSucc * y x.castSucc) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [(Fin.castSucc_ne_last x).symm]
    rw [hneg] at hrow
    have hmul : uLast * y (Fin.last m) =
        ∑ j : Fin m, U (Fin.last m) j.castSucc * y j.castSucc + v (Fin.last m) := by
      rw [add_comm]; exact eq_add_of_sub_eq (by rw [sub_eq_add_neg, add_comm]; exact hrow)
    calc y (Fin.last m) = uInv * (uLast * y (Fin.last m)) :=
          (Ring.inverse_mul_cancel_left _ _ huLast).symm
      _ = uInv * (∑ j : Fin m, U (Fin.last m) j.castSucc * y j.castSucc + v (Fin.last m)) := by
          rw [hmul]
      _ = ∑ j : Fin m, c j * y j.castSucc + cStar := by
          rw [mul_add, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by simp [c, schurCoeff, uInv, mul_assoc]
  have hy_cast : ∀ i : Fin m, y i.castSucc = ((1 - U')⁻¹ *ᵥ v') i := by
    have hsys : (1 - U') *ᵥ (fun i : Fin m ↦ y i.castSucc) = v' := by
      ext i
      have hrow := congrFun hy_eq i.castSucc
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.sub_apply,
        Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte, zero_sub, neg_mul] at hrow
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, U', v',
        schurMat, schurVec, Matrix.of_apply]
      have hstep : ∑ x : Fin m, ((if i = x then 1 else 0) -
          (U i.castSucc x.castSucc +
            U i.castSucc (Fin.last m) * uInv * U (Fin.last m) x.castSucc)) *
            y x.castSucc =
          (∑ x : Fin m, ((if i.castSucc = x.castSucc then 1 else 0) -
            U i.castSucc x.castSucc) * y x.castSucc) -
            U i.castSucc (Fin.last m) * ∑ x : Fin m, c x * y x.castSucc := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by
          simp only [Fin.castSucc_inj, c, schurCoeff, uInv]; ring
      rw [hstep, eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using hrow :
        (∑ x : Fin m, ((if i.castSucc = x.castSucc then 1 else 0) -
          U i.castSucc x.castSucc) * y x.castSucc) -
          U i.castSucc (Fin.last m) * y (Fin.last m) = v i.castSucc), hy_last,
        mul_add, add_comm (U i.castSucc (Fin.last m) * _), ← add_assoc, add_sub_cancel_right]
    have hinv : (fun i : Fin m ↦ y i.castSucc) = (1 - U')⁻¹ *ᵥ v' := by
      rw [← hsys, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_det_one_sub U' hU'), Matrix.one_mulVec]
    exact fun i ↦ congrFun hinv i
  refine ⟨hy_cast, ?_⟩
  change y (Fin.last m) = _; rw [hy_last]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_cast j]

private lemma splitLast_C_eq {τ R : Type*} {m : ℕ} [CommRing R]
    (b : AddMonoidAlgebra R (Fin m → ℤ)) :
    MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom
      (M := ℤ) (R := AddMonoidAlgebra R (Fin m → ℤ))) (C (σ := τ) b) =
      C (AddMonoidAlgebra.single (0 : ℤ) b) := by
  classical
  ext μ; by_cases hμ : μ = 0
  · subst hμ; simp
  · simp only [coeff_map, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim, map_zero]

private lemma splitLast_map_C_single {τ R : Type*} {m : ℕ} [CommRing R]
    (e : Fin (m + 1) → ℤ) (r : R) :
    MvPowerSeries.map (splitLastEquiv m R).toRingHom (C (σ := τ) (AddMonoidAlgebra.single e r)) =
      C (AddMonoidAlgebra.single (e (Fin.last m))
        (AddMonoidAlgebra.single (fun i : Fin m ↦ e i.castSucc) r)) := by
  classical
  ext μ; by_cases hμ : μ = 0
  · subst hμ; simp [splitLastEquiv_single]
  · simp only [coeff_map, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hμ h).elim, map_zero]

private lemma splitLast_map_laurentLift {τ R : Type*} {m : ℕ} [CommRing R]
    (f : MvPowerSeries τ R) :
    MvPowerSeries.map (splitLastEquiv m R).toRingHom (laurentLift (m := m + 1) f) =
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom
        (M := ℤ) (R := AddMonoidAlgebra R (Fin m → ℤ))) (laurentLift (m := m) f) := by
  ext μ
  simp only [coeff_map, coeff_laurentLift, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    splitLastEquiv_single, AddMonoidAlgebra.singleZeroRingHom_apply]; rfl

private lemma splitLast_map_castTerm {τ R : Type*} {m : ℕ} [CommRing R]
    (f : MvPowerSeries τ R) (j : Fin m) :
    MvPowerSeries.map (splitLastEquiv m R).toRingHom
        (laurentLift f * C (AddMonoidAlgebra.single (Pi.single j.castSucc (1 : ℤ)) 1)) =
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom
          (M := ℤ) (R := AddMonoidAlgebra R (Fin m → ℤ)))
        (laurentLift f * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)) := by
  rw [map_mul, splitLast_map_laurentLift, splitLast_map_C_single, map_mul, splitLast_C_eq]
  congr 2
  rw [show (Pi.single j.castSucc (1 : ℤ) : Fin (m + 1) → ℤ) (Fin.last m) = 0 by
      simp [(Fin.castSucc_ne_last j).symm],
    show (fun i : Fin m ↦ (Pi.single j.castSucc (1 : ℤ) : Fin (m + 1) → ℤ) i.castSucc) =
      Pi.single j (1 : ℤ) by ext i; simp [Pi.single_apply, Fin.castSucc_inj]]

private lemma splitLast_map_lastTerm {τ R : Type*} {m : ℕ} [CommRing R]
    (f : MvPowerSeries τ R) :
    MvPowerSeries.map (splitLastEquiv m R).toRingHom
        (laurentLift f * C (AddMonoidAlgebra.single (Pi.single (Fin.last m) (1 : ℤ)) 1)) =
      MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom
          (M := ℤ) (R := AddMonoidAlgebra R (Fin m → ℤ))) (laurentLift f) *
        C (AddMonoidAlgebra.single (1 : ℤ) 1) := by
  rw [map_mul, splitLast_map_laurentLift, splitLast_map_C_single,
    show (fun i : Fin m ↦ (Pi.single (Fin.last m) (1 : ℤ) : Fin (m + 1) → ℤ) i.castSucc) = 0 from
      funext fun i ↦ by simp [Fin.castSucc_ne_last],
    show (Pi.single (Fin.last m) (1 : ℤ) : Fin (m + 1) → ℤ) (Fin.last m) = 1 by simp,
    ← AddMonoidAlgebra.one_def]

private lemma ringInverse_map_unit {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {x : A} (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have h1 : φ x * φ (Ring.inverse x) = 1 := by
    simpa [map_mul] using congrArg φ (Ring.mul_inverse_cancel _ hx)
  calc φ (Ring.inverse x) = Ring.inverse (φ x) * (φ x * φ (Ring.inverse x)) :=
        (Ring.inverse_mul_cancel_left _ _ (hx.map φ)).symm
    _ = Ring.inverse (φ x) := by rw [h1, mul_one]

private lemma ringInverse_mul_units {A : Type*} [CommRing A] {x y : A}
    (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * y) = Ring.inverse x * Ring.inverse y := by
  have h1 : (x * y) * (Ring.inverse x * Ring.inverse y) = 1 := by
    calc _ = (x * Ring.inverse x) * (y * Ring.inverse y) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hx, Ring.mul_inverse_cancel _ hy, mul_one]
  calc Ring.inverse (x * y) =
    Ring.inverse (x * y) * ((x * y) * (Ring.inverse x * Ring.inverse y)) :=
        by rw [h1, mul_one]
    _ = Ring.inverse x * Ring.inverse y := Ring.inverse_mul_cancel_left _ _ (hx.mul hy)

private lemma splitLast_rhs_step {τ R : Type*} {m : ℕ} [CommRing R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPowerSeries τ R))
    (v : Fin (m + 1) → MvPowerSeries τ R)
    (hU : ∀ i j, constantCoeff (U i j) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (a : Fin (m + 1) → ℕ) :
    let w : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)) :=
      ∑ j : Fin m, laurentLift (schurCoeff U j) *
          C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
        laurentLift (schurShift U v)
    mvSeriesLaurentConstCoeff (C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) *
        laurentLift (1 - U).det * ∏ i : Fin (m + 1), Ring.inverse (1 - rowRatio U v i)) =
      mvSeriesLaurentConstCoeff
        (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1) *
          w ^ a (Fin.last m) * laurentLift (1 - schurMat U).det *
          ∏ i : Fin m, Ring.inverse (1 - rowRatio (schurMat U) (schurVec U v) i)) := by
  classical
  intro w
  let uInv := Ring.inverse (1 - U (Fin.last m) (Fin.last m))
  let U' := schurMat U
  let v' := schurVec U v
  let uLast : MvPowerSeries τ R := 1 - U (Fin.last m) (Fin.last m)
  have huLast : IsUnit uLast := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hU, sub_zero]; exact isUnit_one
  have hU' : ∀ i j, constantCoeff (U' i j) = 0 := fun i j ↦ by simp [U', schurMat, hU]
  have hv' : ∀ i, constantCoeff (v' i) = 0 := fun i ↦ by
    simp [v', schurVec, schurShift, hU, hv]
  have hw0 : constantCoeff w = 0 := by simp [w, schurCoeff, schurShift, hU, hv]
  let φ := MvPowerSeries.map (σ := τ) (splitLastEquiv m R).toRingHom
  let liftZ := MvPowerSeries.map (σ := τ)
    (AddMonoidAlgebra.singleZeroRingHom (M := ℤ) (R := AddMonoidAlgebra R (Fin m → ℤ)))
  have hcastT : ∀ (f : MvPowerSeries τ R) (j : Fin m),
      φ (laurentLift f * C (AddMonoidAlgebra.single (Pi.single j.castSucc (1 : ℤ)) 1)) =
        liftZ (laurentLift f * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)) :=
    splitLast_map_castTerm
  have hlast_factor :
      1 - φ (rowRatio U v (Fin.last m)) =
        liftZ (laurentLift uLast) * (1 - liftZ w * C (AddMonoidAlgebra.single (-1 : ℤ) 1)) := by
    have hrr : φ (rowRatio U v (Fin.last m)) =
        liftZ (laurentLift (U (Fin.last m) (Fin.last m))) +
          liftZ (∑ j : Fin m, laurentLift (U (Fin.last m) j.castSucc) *
            C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
            laurentLift (v (Fin.last m))) * C (AddMonoidAlgebra.single (-1 : ℤ) 1) := by
      rw [rowRatio_def, map_mul, map_add, map_sum, Fin.sum_univ_castSucc, splitLast_map_C_single,
        splitLast_map_lastTerm, splitLast_map_laurentLift]
      simp_rw [hcastT]
      rw [show (fun i : Fin m ↦
            (-(Pi.single (Fin.last m) (1 : ℤ) : Fin (m + 1) → ℤ)) i.castSucc) = 0 from
          funext fun i ↦ by simp [Fin.castSucc_ne_last],
        show (-(Pi.single (Fin.last m) (1 : ℤ) : Fin (m + 1) → ℤ)) (Fin.last m) = -1 by simp,
        ← AddMonoidAlgebra.one_def, ← map_sum, map_add]
      have hcancel : (C (σ := τ) (AddMonoidAlgebra.single (-1 : ℤ)
          (1 : AddMonoidAlgebra R (Fin m → ℤ))) * C (AddMonoidAlgebra.single (1 : ℤ) 1)) = 1 := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
          ← AddMonoidAlgebra.one_def, map_one]
      calc _ = liftZ (laurentLift (U (Fin.last m) (Fin.last m))) *
              (C (σ := τ) (AddMonoidAlgebra.single (-1 : ℤ) 1) *
                C (AddMonoidAlgebra.single (1 : ℤ) 1)) +
            (liftZ (∑ j : Fin m, laurentLift (U (Fin.last m) j.castSucc) *
                C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)) +
              liftZ (laurentLift (v (Fin.last m)))) * C (AddMonoidAlgebra.single (-1 : ℤ) 1) := by
            ring
        _ = _ := by rw [hcancel, mul_one]
    have huLast_mul : uLast * uInv = 1 := Ring.mul_inverse_cancel _ huLast
    have hw_mul : laurentLift uLast * w =
        ∑ j : Fin m, laurentLift (U (Fin.last m) j.castSucc) *
          C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) + laurentLift (v (Fin.last m)) := by
      simp only [w, mul_add, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, ← map_mul]
          simp only [schurCoeff, ← mul_assoc, show uLast *
            Ring.inverse (1 - U (Fin.last m) (Fin.last m)) = 1 from huLast_mul, one_mul]
      · rw [← map_mul]
        simp only [schurShift, ← mul_assoc, show uLast *
          Ring.inverse (1 - U (Fin.last m) (Fin.last m)) = 1 from huLast_mul, one_mul]
    rw [hrr, mul_sub, mul_one, ← mul_assoc, ← map_mul, hw_mul,
      show liftZ (laurentLift uLast) = 1 - liftZ (laurentLift (U (Fin.last m) (Fin.last m))) by
        simp [uLast, liftZ]]; ring
  have hcast_rr : ∀ i : Fin m,
      φ (rowRatio U v i.castSucc) =
        liftZ (C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1) *
          (∑ j : Fin m, laurentLift (U i.castSucc j.castSucc) *
            C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
            laurentLift (v i.castSucc))) +
        liftZ (C (AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) 1) *
          laurentLift (U i.castSucc (Fin.last m))) *
          C (AddMonoidAlgebra.single (1 : ℤ) 1) := fun i ↦ by
    rw [rowRatio_def, map_mul, map_add, map_sum, Fin.sum_univ_castSucc, splitLast_map_C_single,
      splitLast_map_lastTerm, splitLast_map_laurentLift]
    simp_rw [hcastT]
    rw [show (-(Pi.single i.castSucc (1 : ℤ) : Fin (m + 1) → ℤ)) (Fin.last m) = 0 by
        simp [(Fin.castSucc_ne_last i).symm],
      show (fun j : Fin m ↦ (-(Pi.single i.castSucc (1 : ℤ) : Fin (m + 1) → ℤ)) j.castSucc) =
        -Pi.single i (1 : ℤ) by ext j; simp [Pi.single_apply, Fin.castSucc_inj],
      ← splitLast_C_eq, ← map_sum]
    simp only [map_mul, map_add]; ring
  have hcast_nn : ∀ i : Fin m, IsNonnegZ (φ (rowRatio U v i.castSucc)) := fun i ↦ by
    rw [hcast_rr i]
    exact isNonnegZ_add (isNonnegZ_map_singleZero _)
      (isNonnegZ_mul (isNonnegZ_map_singleZero _) (isNonnegZ_C_single 1 (by omega) 1))
  have hcast_c0 : ∀ i : Fin m, constantCoeff (φ (rowRatio U v i.castSucc)) = 0 := fun i ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_rowRatio U v hU hv, map_zero]
  have hcast_eval : ∀ i : Fin m, evalZ w (φ (rowRatio U v i.castSucc)) = rowRatio U' v' i := by
    intro i
    rw [hcast_rr i, evalZ_add, evalZ_map_singleZero,
      evalZ_mul w (isNonnegZ_map_singleZero _) (isNonnegZ_C_single 1 (by omega) 1),
      evalZ_map_singleZero, evalZ_C_single]
    simp only [Int.toNat_one, pow_one, map_one, one_mul, rowRatio_def, w, U', v',
      schurMat, schurVec, schurCoeff, schurShift, Matrix.of_apply]
    have hsum : ∑ j : Fin m, laurentLift (U i.castSucc j.castSucc +
          U i.castSucc (Fin.last m) * uInv * U (Fin.last m) j.castSucc) *
          C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) =
        ∑ j : Fin m, laurentLift (U i.castSucc j.castSucc) *
            C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
          laurentLift (U i.castSucc (Fin.last m)) *
            ∑ j : Fin m, laurentLift (uInv * U (Fin.last m) j.castSucc) *
              C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_add, map_mul]; ring
    rw [hsum]; simp only [map_add, map_mul]; ring
  let H : MvPowerSeries τ (AddMonoidAlgebra (AddMonoidAlgebra R (Fin m → ℤ)) ℤ) :=
    C (AddMonoidAlgebra.single (a (Fin.last m) : ℤ)
      (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1)) *
    liftZ (laurentLift (1 - U').det) *
    ∏ i : Fin m, Ring.inverse (1 - φ (rowRatio U v i.castSucc))
  have hH_nn : IsNonnegZ H :=
    isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_C_single (a (Fin.last m) : ℤ) (Int.natCast_nonneg _) _)
      (isNonnegZ_map_singleZero _))
      (isNonnegZ_prod Finset.univ _ fun i _ ↦ isNonnegZ_ringInverse_one_sub (hcast_c0 i)
        (hcast_nn i))
  have hφ_body :
      φ (C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) * laurentLift (1 - U).det *
          ∏ i : Fin (m + 1), Ring.inverse (1 - rowRatio U v i)) =
      H * Ring.inverse (1 - liftZ w * C (AddMonoidAlgebra.single (-1 : ℤ) 1)) := by
    have hdet : (1 - U).det = uLast * (1 - U').det := det_one_sub_splitLast U hU
    have hu1 : IsUnit (liftZ (laurentLift uLast)) := (huLast.map laurentLift).map liftZ
    have hu2 : IsUnit (1 - liftZ w * C (AddMonoidAlgebra.single (-1 : ℤ) 1)) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff, hw0, map_zero, zero_mul, sub_zero]
      exact isUnit_one
    rw [Fin.prod_univ_castSucc, map_mul, map_mul, map_mul, map_prod, splitLast_map_C_single, hdet,
      map_mul, map_mul, splitLast_map_laurentLift, splitLast_map_laurentLift]
    have hinv_m : ∀ i : Fin (m + 1),
        φ (Ring.inverse (1 - rowRatio U v i)) = Ring.inverse (1 - φ (rowRatio U v i)) := fun i ↦ by
      simpa [map_sub, map_one] using ringInverse_map_unit φ (isUnit_one_sub_rowRatio U v hU hv i)
    simp_rw [hinv_m]; rw [hlast_factor, ringInverse_mul_units hu1 hu2]; dsimp only [H]
    calc _ = C (AddMonoidAlgebra.single (a (Fin.last m) : ℤ)
              (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1)) *
            liftZ (laurentLift (1 - U').det) *
            (∏ i : Fin m, Ring.inverse (1 - φ (rowRatio U v i.castSucc))) *
            (liftZ (laurentLift uLast) * Ring.inverse (liftZ (laurentLift uLast))) *
            Ring.inverse (1 - liftZ w * C (AddMonoidAlgebra.single (-1 : ℤ) 1)) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu1, mul_one]
  have heval_H : evalZ w H =
      C (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1) * w ^ a (Fin.last m) *
        laurentLift (1 - U').det * ∏ i : Fin m, Ring.inverse (1 - rowRatio U' v' i) := by
    dsimp only [H]
    rw [evalZ_mul w (isNonnegZ_mul
          (isNonnegZ_C_single (a (Fin.last m) : ℤ) (Int.natCast_nonneg _) _)
          (isNonnegZ_map_singleZero _))
        (isNonnegZ_prod Finset.univ _ fun i _ ↦ isNonnegZ_ringInverse_one_sub (hcast_c0 i)
          (hcast_nn i)),
      evalZ_mul w (isNonnegZ_C_single (a (Fin.last m) : ℤ) (Int.natCast_nonneg _) _)
        (isNonnegZ_map_singleZero _),
      evalZ_C_single, evalZ_map_singleZero,
      evalZ_prod w Finset.univ _ fun i _ ↦ isNonnegZ_ringInverse_one_sub (hcast_c0 i) (hcast_nn i)]
    simp only [Int.toNat_natCast]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [evalZ_ringInverse_one_sub w (hcast_c0 i) (hcast_nn i)
        (by rw [hcast_eval i]; exact isUnit_one_sub_rowRatio U' v' hU' hv' i), hcast_eval i]
  ext μ
  rw [coeff_mvSeriesLaurentConstCoeff, coeff_mvSeriesLaurentConstCoeff,
    ← splitLastEquiv_constCoeff (m := m)]
  have h1 : splitLastEquiv m R (coeff μ (C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) *
      laurentLift (1 - U).det * ∏ i : Fin (m + 1), Ring.inverse (1 - rowRatio U v i))) =
      coeff μ (H * Ring.inverse (1 - liftZ w * C (AddMonoidAlgebra.single (-1 : ℤ) 1))) := by
    rw [← hφ_body]; rfl
  have h2 : (coeff μ (H * Ring.inverse (1 - liftZ w *
      C (AddMonoidAlgebra.single (-1 : ℤ) 1)))).coeff 0 = coeff μ (evalZ w H) :=
    congrFun (constCoeff_mul_invOneSubZ hw0 hH_nn) μ
  rw [h1, h2, heval_H]

private lemma linearPow_constCoeff_ind {τ R : Type*} {m : ℕ} [CommRing R]
    (c : Fin m → MvPowerSeries τ R) (cStar : MvPowerSeries τ R) (y' : Fin m → MvPowerSeries τ R)
    (w tail : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)))
    (hw : w = ∑ j : Fin m, laurentLift (c j) * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
      laurentLift cStar)
    (hbase : ∀ b : Fin m → ℕ,
      mvSeriesLaurentConstCoeff (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) * tail) =
      ∏ i : Fin m, (y' i) ^ (b i)) :
    ∀ (r : ℕ) (b : Fin m → ℕ),
      mvSeriesLaurentConstCoeff
          (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) * w ^ r * tail) =
        (∑ j : Fin m, c j * y' j + cStar) ^ r * ∏ i : Fin m, (y' i) ^ (b i) := by
  intro r; induction r with
  | zero => intro b; simp [hbase b]
  | succ r ihr =>
    intro b
    have hCw : C (σ := τ) (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) (1 : R)) * w =
        (∑ j : Fin m, laurentLift (c j) *
          C (AddMonoidAlgebra.single
            (fun i : Fin m ↦ ((b i + if i = j then 1 else 0 : ℕ) : ℤ)) 1)) +
        laurentLift cStar * C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) := by
      rw [hw, mul_add, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : C (σ := τ) (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) (1 : R)) *
            C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) =
            C (AddMonoidAlgebra.single
              (fun i : Fin m ↦ ((b i + if i = j then 1 else 0 : ℕ) : ℤ)) 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 2; ext i; by_cases hij : i = j <;> simp [hij]
        calc _ = laurentLift (c j) *
              (C (σ := τ) (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) *
                C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1)) := by ring
          _ = _ := by rw [hexp]
      · ring
    have hstep : C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) * w ^ (r + 1) * tail =
        (∑ j : Fin m, laurentLift (c j) *
          (C (AddMonoidAlgebra.single
              (fun i : Fin m ↦ ((b i + if i = j then 1 else 0 : ℕ) : ℤ)) 1) *
            w ^ r * tail)) +
        laurentLift cStar *
          (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) * w ^ r * tail) := by
      calc _ = (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) * w) * (w ^ r * tail)
        := by
            rw [pow_succ']; ring
        _ = _ := by
            rw [hCw, add_mul, Finset.sum_mul]; congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ by ring
            · ring
    rw [hstep, mvSeriesLaurentConstCoeff_add, mvSeriesLaurentConstCoeff_sum,
      mvSeriesLaurentConstCoeff_laurentLift_mul, ihr b]
    have hsum : ∑ j : Fin m, mvSeriesLaurentConstCoeff (laurentLift (c j) *
          (C (AddMonoidAlgebra.single
              (fun i : Fin m ↦ ((b i + if i = j then 1 else 0 : ℕ) : ℤ)) 1) *
            w ^ r * tail)) =
        ∑ j : Fin m, c j * ((∑ l : Fin m, c l * y' l + cStar) ^ r *
          (y' j * ∏ i : Fin m, (y' i) ^ (b i))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mvSeriesLaurentConstCoeff_laurentLift_mul, ihr (fun i ↦ b i + if i = j then 1 else 0)]
      congr 2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ y' i ^ b i) (Finset.mem_univ j),
        show y' j ^ (b j + if j = j then 1 else 0) = y' j * y' j ^ b j by simp [pow_succ'],
        mul_assoc]
      congr 2; exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hsum, pow_succ', add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring

/-- Affine-linear multivariate Lagrange inversion: for `U` and `v` with zero constant
coefficients, every monomial in the unique solution `y = (1 - U)⁻¹ *ᵥ v` of `y = U *ᵥ y + v`
equals the Laurent constant term `[z^0]` of `z^a * det(1 - U) * ∏ i, (1 - rowRatio U v i)⁻¹`. -/
theorem affineLagrangeInversion {τ : Type*} {m : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin m) (Fin m) (MvPowerSeries τ R)) (v : Fin m → MvPowerSeries τ R)
    (hU : ∀ i j, constantCoeff (U i j) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (a : Fin m → ℕ) :
    (∏ i : Fin m, (((1 - U)⁻¹ *ᵥ v) i) ^ (a i)) =
      mvSeriesLaurentConstCoeff (C (AddMonoidAlgebra.single (fun i ↦ (a i : ℤ)) 1) *
        laurentLift (1 - U).det * ∏ i : Fin m, Ring.inverse (1 - rowRatio U v i)) := by
  induction m with
  | zero =>
    classical
    ext μ
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Matrix.det_isEmpty, map_one, mul_one,
      coeff_mvSeriesLaurentConstCoeff]
    have hC1 : (C (AddMonoidAlgebra.single (fun i : Fin 0 ↦ (a i : ℤ)) (1 : R)) :
        MvPowerSeries τ (AddMonoidAlgebra R (Fin 0 → ℤ))) = 1 := by
      rw [show (fun i : Fin 0 ↦ (a i : ℤ)) = 0 from funext fun i ↦ i.elim0,
        ← AddMonoidAlgebra.one_def, map_one]
    rw [hC1]; by_cases hμ : μ = 0
    · subst hμ; rw [MvPowerSeries.coeff_zero_one, MvPowerSeries.coeff_zero_one,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ (hμ h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hμ h).elim, AddMonoidAlgebra.coeff_zero]; rfl
  | succ m ih =>
    let c := schurCoeff U
    let cStar := schurShift U v
    let U' := schurMat U
    let v' := schurVec U v
    have hU' : ∀ i j, constantCoeff (U' i j) = 0 := fun i j ↦ by simp [U', schurMat, hU]
    have hv' : ∀ i, constantCoeff (v' i) = 0 := fun i ↦ by
      simp [v', schurVec, schurShift, hU, hv]
    let y' : Fin m → MvPowerSeries τ R := (1 - U')⁻¹ *ᵥ v'
    let w : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)) :=
      ∑ j : Fin m, laurentLift (c j) * C (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) +
        laurentLift cStar
    let tail : MvPowerSeries τ (AddMonoidAlgebra R (Fin m → ℤ)) :=
      laurentLift (1 - U').det * ∏ i : Fin m, Ring.inverse (1 - rowRatio U' v' i)
    rcases affineSol_splitLast U v hU with ⟨hy_cast, hy_last⟩
    rw [splitLast_rhs_step U v hU hv a]
    have hbase : ∀ b : Fin m → ℕ,
        mvSeriesLaurentConstCoeff (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (b i : ℤ)) 1) *
          tail) = ∏ i : Fin m, (y' i) ^ (b i) := fun b ↦ by
      dsimp only [tail, y']; rw [← mul_assoc]; exact (ih U' v' hU' hv' b).symm
    have hpow := linearPow_constCoeff_ind c cStar y' w tail rfl hbase
      (a (Fin.last m)) (fun i ↦ a i.castSucc)
    change ∏ i : Fin (m + 1), (((1 - U)⁻¹ *ᵥ v) i) ^ (a i) =
      mvSeriesLaurentConstCoeff
        (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1) *
          w ^ a (Fin.last m) * laurentLift (1 - U').det *
          ∏ i : Fin m, Ring.inverse (1 - rowRatio U' v' i))
    rw [mul_assoc _ (laurentLift (1 - U').det)]
    change ∏ i : Fin (m + 1), (((1 - U)⁻¹ *ᵥ v) i) ^ (a i) =
      mvSeriesLaurentConstCoeff
        (C (AddMonoidAlgebra.single (fun i : Fin m ↦ (a i.castSucc : ℤ)) 1) *
          w ^ a (Fin.last m) * tail)
    rw [hpow, Fin.prod_univ_castSucc, hy_last, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hy_cast i]

end MvPowerSeries
