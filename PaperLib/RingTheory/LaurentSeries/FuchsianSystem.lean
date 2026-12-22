module

public import PaperLib.RingTheory.LaurentSeries.NilssonExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Formal Fuchsian Differential Systems and Sibuya Splitting

Formal theory of first-order linear differential systems over `LaurentSeries ℂ` with respect to
the Euler derivation `θ = t d/dt`:

1. `LaurentSeries.eulerDerivLaurent`, `LaurentSeries.laurentOfPowerSeriesMatrix`, and
   `LaurentSeries.isUnit_of_coeff_zero_isUnit`.
2. `LaurentSeries.exists_powerSeries_fundamental_of_regular` (ordinary-point power-series solver).
3. `LaurentSeries.sylvester_bijective_of_coprime_charpoly` and
   `LaurentSeries.exists_conj_blockDiag_of_coprime_charpoly` (Sylvester & primary decomposition).
4. `LaurentSeries.IsFuchsian`, `LaurentSeries.exists_fuchsian_nonresonant_gauge`,
   `LaurentSeries.exists_constant_gauge_of_nonresonant`,
   `LaurentSeries.exists_fundamental_const_euler`, and `LaurentSeries.exists_fundamental_fuchsian`.
5. `LaurentSeries.exists_splitting_gauge_of_coprime_charpoly` (Sibuya–Wasow splitting lemma).

All results are proved under standard Lean axioms.
-/

open scoped Matrix Polynomial

public section

namespace PaperLib.LaurentSeries

open _root_.LaurentSeries

/-! ### 1. Euler derivation on `LaurentSeries ℂ` and power-series matrices -/

private lemma le_orderTop_of_forall_ne_zero {f : LaurentSeries ℂ} {m : WithTop ℤ}
    (hm : ∀ k : ℤ, f.coeff k ≠ 0 → m ≤ (k : WithTop ℤ)) : m ≤ f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
    have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hf
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hm f.order hlc

/-- The Euler derivation `θ = t d/dt` on `LaurentSeries ℂ`, sending `f` to
`HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f`. -/
noncomputable def eulerDerivLaurent :
    Derivation ℂ (LaurentSeries ℂ) (LaurentSeries ℂ) :=
  HahnSeries.single (1 : ℤ) (1 : ℂ) • TauCeti.laurentSeriesDerivation ℂ

/-- Definitional unfolding of `eulerDerivLaurent`. -/
theorem eulerDerivLaurent_def (f : LaurentSeries ℂ) :
    eulerDerivLaurent f = HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f := by
  simp [eulerDerivLaurent]

/-- Evaluation of `eulerDerivLaurent` on a Laurent series. -/
@[simp]
theorem eulerDerivLaurent_apply (f : LaurentSeries ℂ) :
    eulerDerivLaurent f = HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f :=
  eulerDerivLaurent_def f

/-- The `n`-th coefficient of `eulerDerivLaurent f` is `n * f.coeff n`. -/
theorem coeff_eulerDerivLaurent (f : LaurentSeries ℂ) (n : ℤ) :
    (eulerDerivLaurent f).coeff n = (n : ℂ) * f.coeff n := by
  rw [eulerDerivLaurent_apply, LaurentSeries.coeff_single_one_mul_derivative, zsmul_eq_mul]

/-- The Euler derivation does not decrease `orderTop`. -/
theorem orderTop_eulerDerivLaurent_ge (f : LaurentSeries ℂ) :
    f.orderTop ≤ (eulerDerivLaurent f).orderTop :=
  le_orderTop_of_forall_ne_zero fun _ hn ↦
    HahnSeries.orderTop_le_of_coeff_ne_zero
      (right_ne_zero_of_mul (coeff_eulerDerivLaurent _ _ ▸ hn))

/-- `HahnSeries.laurentToNilsson` intertwines `eulerDerivLaurent` and
`HahnSeries.eulerDerivNilsson`. -/
theorem laurentToNilsson_eulerDerivLaurent (f : LaurentSeries ℂ) :
    HahnSeries.eulerDerivNilsson (HahnSeries.laurentToNilsson f) =
      HahnSeries.laurentToNilsson (eulerDerivLaurent f) := by
  rw [eulerDerivLaurent_apply, HahnSeries.eulerDerivNilsson_laurentToNilsson]

/-- `HahnSeries.laurentToExp` intertwines `eulerDerivLaurent` and `HahnSeries.eulerDerivExp`. -/
theorem laurentToExp_eulerDerivLaurent (f : LaurentSeries ℂ) :
    HahnSeries.eulerDerivExp (HahnSeries.laurentToExp f) =
      HahnSeries.laurentToExp (eulerDerivLaurent f) := by
  rw [eulerDerivLaurent_apply, HahnSeries.eulerDerivExp_laurentToExp]

private lemma map_deriv_mul {A : Type*} [CommRing A] {ι κ μ : Type*} [Fintype κ] (D : A → A)
    (h0 : D 0 = 0) (hadd : ∀ a b, D (a + b) = D a + D b)
    (hleib : ∀ a b, D (a * b) = a * D b + b * D a) (M : Matrix ι κ A) (N : Matrix κ μ A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  have hsum : ∀ (s : Finset κ) (f : κ → A), D (∑ k ∈ s, f k) = ∑ k ∈ s, D (f k) := fun s f ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [hsum]; simp_rw [hleib]; rw [Finset.sum_add_distrib, add_comm]
  have hswap : (∑ x : κ, N x j * D (M i x)) = ∑ x : κ, D (M i x) * N x j :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hswap]

private lemma map_eulerDerivLaurent_mul {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ (LaurentSeries ℂ)) (N : Matrix κ μ (LaurentSeries ℂ)) :
    (M * N).map eulerDerivLaurent = M.map eulerDerivLaurent * N + M * N.map eulerDerivLaurent :=
  map_deriv_mul eulerDerivLaurent (map_zero _) (map_add _)
    (fun a b ↦ by simp [Derivation.leibniz]) M N

private lemma map_eulerDerivLaurent_C {ι κ : Type*} (M : Matrix ι κ ℂ) :
    (M.map (HahnSeries.C : ℂ → LaurentSeries ℂ)).map eulerDerivLaurent = 0 := by
  ext i j k; simp [HahnSeries.C_apply]

private lemma map_eulerDerivLaurent_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι (LaurentSeries ℂ)).map eulerDerivLaurent = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma reindex_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [Mul R] [AddCommMonoid R]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e :=
  Matrix.submatrix_mul A B e.symm e.symm e.symm e.symm.bijective

private lemma reindex_one {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R] [One R]
    (e : ι ≃ κ) : (1 : Matrix ι ι R).reindex e e = 1 := by
  ext i j; by_cases hij : i = j; · subst hij; simp
  · simp [hij]

private lemma reindex_add {ι κ R : Type*} [Add R] (e : ι ≃ κ) (A B : Matrix ι ι R) :
    (A + B).reindex e e = A.reindex e e + B.reindex e e := rfl

private lemma coeff_sum_laurent {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← HahnSeries.coeff.addMonoidHom_apply, map_sum]; rfl

private noncomputable def ofPSMatrix {ι : Type*} (M : ℕ → Matrix ι ι ℂ) :
    Matrix ι ι (LaurentSeries ℂ) :=
  Matrix.of fun i j ↦ HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n ↦ M n i j)

private lemma coeff_ofPSMatrix_natCast {ι : Type*} (M : ℕ → Matrix ι ι ℂ) (i j : ι) (n : ℕ) :
    (ofPSMatrix M i j).coeff (n : ℤ) = M n i j := by
  simp [ofPSMatrix, HahnSeries.ofPowerSeries_apply_coeff]

private lemma coeff_ofPSMatrix_of_neg {ι : Type*} (M : ℕ → Matrix ι ι ℂ) (i j : ι) {k : ℤ}
    (hk : k < 0) : (ofPSMatrix M i j).coeff k = 0 :=
  (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) k hk

private lemma orderTop_ofPSMatrix_ge_zero {ι : Type*} (M : ℕ → Matrix ι ι ℂ) (i j : ι) :
    (0 : WithTop ℤ) ≤ (ofPSMatrix M i j).orderTop :=
  le_orderTop_of_forall_ne_zero fun _ hk ↦ by
    by_contra hlt; push Not at hlt
    exact hk (coeff_ofPSMatrix_of_neg M i j (WithTop.coe_lt_coe.mp hlt))

/-- Build a power-series matrix `∑_{n ≥ 0} M n * t^n` over `LaurentSeries ℂ`. -/
noncomputable def laurentOfPowerSeriesMatrix {N : ℕ}
    (M : ℕ → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
  ofPSMatrix M

/-- Definitional unfolding of `laurentOfPowerSeriesMatrix`. -/
theorem laurentOfPowerSeriesMatrix_def {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    laurentOfPowerSeriesMatrix M =
      Matrix.of fun i j ↦ HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n ↦ M n i j) := by
  rfl

/-- Nonnegative integer coefficients of `laurentOfPowerSeriesMatrix M`. -/
@[simp]
theorem coeff_laurentOfPowerSeriesMatrix_natCast {N : ℕ}
    (M : ℕ → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (n : ℕ) :
    (laurentOfPowerSeriesMatrix M i j).coeff (n : ℤ) = M n i j :=
  coeff_ofPSMatrix_natCast M i j n

/-- Negative integer coefficients of `laurentOfPowerSeriesMatrix M` vanish. -/
theorem coeff_laurentOfPowerSeriesMatrix_of_neg {N : ℕ}
    (M : ℕ → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) {k : ℤ} (hk : k < 0) :
    (laurentOfPowerSeriesMatrix M i j).coeff k = 0 :=
  coeff_ofPSMatrix_of_neg M i j hk

/-- Every entry of `laurentOfPowerSeriesMatrix M` has nonnegative `orderTop`. -/
theorem orderTop_laurentOfPowerSeriesMatrix_ge_zero {N : ℕ}
    (M : ℕ → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (0 : WithTop ℤ) ≤ (laurentOfPowerSeriesMatrix M i j).orderTop :=
  orderTop_ofPSMatrix_ge_zero M i j

private lemma zero_le_orderTop_iff {f : LaurentSeries ℂ} :
    (0 : WithTop ℤ) ≤ f.orderTop ↔ ∀ k : ℤ, k < 0 → f.coeff k = 0 :=
  ⟨fun hf k hk ↦ by
    by_contra hne
    exact not_lt_of_ge (hf.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hne))
      (WithTop.coe_lt_coe.mpr hk),
   fun h ↦ le_orderTop_of_forall_ne_zero fun k hk ↦ by
    by_contra hlt; push Not at hlt; exact hk (h k (WithTop.coe_lt_coe.mp hlt))⟩

private lemma eq_ofPowerSeries_of_zero_le_orderTop {f : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n : ℕ ↦ f.coeff (n : ℤ)) = f := by
  ext k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  · push Not at hk; rw [zero_le_orderTop_iff.mp hf k hk]
    exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) k hk

private lemma coeff_mul_natCast_of_zero_le_orderTop {f g : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : (0 : WithTop ℤ) ≤ g.orderTop) (n : ℕ) :
    (f * g).coeff (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), f.coeff (k : ℤ) * g.coeff ((n - k : ℕ) : ℤ) := by
  set pf : PowerSeries ℂ := PowerSeries.mk fun m ↦ f.coeff (m : ℤ)
  set pg : PowerSeries ℂ := PowerSeries.mk fun m ↦ g.coeff (m : ℤ)
  rw [← eq_ofPowerSeries_of_zero_le_orderTop hf, ← eq_ofPowerSeries_of_zero_le_orderTop hg,
    ← map_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ PowerSeries.coeff a pf *
      PowerSeries.coeff b pg)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [pf, pg]

private lemma zero_le_orderTop_mul {f g : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : (0 : WithTop ℤ) ≤ g.orderTop) :
    (0 : WithTop ℤ) ≤ (f * g).orderTop :=
  (by simp : (0 : WithTop ℤ) =
    0 + 0).trans_le ((add_le_add hf hg).trans HahnSeries.orderTop_add_le_mul)

private lemma zero_le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ)
    (hf : ∀ i ∈ s, (0 : WithTop ℤ) ≤ (f i).orderTop) :
    (0 : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop :=
  zero_le_orderTop_iff.mpr fun k hk ↦ by
    rw [coeff_sum_laurent]
    exact Finset.sum_eq_zero fun i hi ↦ zero_le_orderTop_iff.mp (hf i hi) k hk

private lemma isUnit_of_coeff_zero_isUnit_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (LaurentSeries ℂ)}
    (hord : ∀ i j, (0 : WithTop ℤ) ≤ (M i j).orderTop)
    (h0 : IsUnit (M.map (fun f ↦ f.coeff 0))) : IsUnit M := by
  set M_ps : Matrix ι ι (PowerSeries ℂ) :=
    Matrix.of fun i j ↦ PowerSeries.mk fun n ↦ (M i j).coeff (n : ℤ)
  let φ : PowerSeries ℂ →+* LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ
  have hM : φ.mapMatrix M_ps = M :=
    Matrix.ext fun i j ↦ eq_ofPowerSeries_of_zero_le_orderTop (hord i j)
  have hM0 : PowerSeries.constantCoeff.mapMatrix M_ps = M.map (fun f ↦ f.coeff 0) :=
    Matrix.ext fun i j ↦ by simp [M_ps]
  have hdet0 : (Matrix.det M).coeff 0 = Matrix.det (M.map (fun f ↦ f.coeff 0)) := by
    conv_lhs => rw [← hM]
    rw [← RingHom.map_det φ M_ps, ← hM0, ← RingHom.map_det PowerSeries.constantCoeff M_ps]
    change (HahnSeries.ofPowerSeries ℤ ℂ M_ps.det).coeff (0 : ℕ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
  have hdet0_ne : (Matrix.det M).coeff 0 ≠ 0 :=
    hdet0 ▸ ((Matrix.isUnit_iff_isUnit_det _).mp h0).ne_zero
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr fun h ↦ hdet0_ne (by simp [h]))

/-- A matrix of power series over `LaurentSeries ℂ` with invertible constant term is a unit. -/
theorem isUnit_of_coeff_zero_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hord : ∀ i j, (0 : WithTop ℤ) ≤ (M i j).orderTop)
    (h0 : IsUnit (M.map (fun f ↦ f.coeff 0))) : IsUnit M :=
  isUnit_of_coeff_zero_isUnit_gen hord h0

private lemma map_C_laurent_inv {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : IsUnit Q) :
    let cL : ℂ →+* LaurentSeries ℂ := HahnSeries.C
    cL.mapMatrix Q * cL.mapMatrix Q⁻¹ = 1 ∧ cL.mapMatrix Q⁻¹ * cL.mapMatrix Q = 1 ∧
    IsUnit (cL.mapMatrix Q) := by
  intro cL
  have hm1 : cL.mapMatrix Q * cL.mapMatrix Q⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ), map_one]
  have hm2 : cL.mapMatrix Q⁻¹ * cL.mapMatrix Q = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ), map_one]
  exact ⟨hm1, hm2, isUnit_iff_exists.mpr ⟨cL.mapMatrix Q⁻¹, hm1, hm2⟩⟩

/-! ### 2. Ordinary-point power-series fundamental matrix solver -/

private noncomputable def regularFundamentalSeq {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
      A.map (fun f ↦ f.coeff (k : ℤ)) * regularFundamentalSeq A (n - k)

/-- **Ordinary-Point Fundamental Matrix Theorem**: for any regular matrix
`A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)` with `0 ≤ (A i j).orderTop`, there exists a
power-series fundamental matrix `Z` satisfying `Z(0) = 1` and `Z' = A Z`. -/
theorem exists_powerSeries_fundamental_of_regular {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (hA : ∀ i j, (0 : WithTop ℤ) ≤ (A i j).orderTop) :
    ∃ Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ),
      (∀ i j, (0 : WithTop ℤ) ≤ (Z i j).orderTop) ∧
      Z.map (fun f ↦ f.coeff 0) = 1 ∧
      Z.map (LaurentSeries.derivative ℂ) = A * Z := by
  let Z := laurentOfPowerSeriesMatrix (regularFundamentalSeq A)
  refine ⟨Z, fun i j ↦ orderTop_laurentOfPowerSeriesMatrix_ge_zero _ i j, ?_, ?_⟩
  · ext i j; change (Z i j).coeff (0 : ℕ) = _
    rw [coeff_laurentOfPowerSeriesMatrix_natCast]; simp [regularFundamentalSeq]
  · ext i j k
    rw [Matrix.map_apply, LaurentSeries.coeff_derivative, Matrix.mul_apply, coeff_sum_laurent]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
        coeff_laurentOfPowerSeriesMatrix_natCast, zsmul_eq_mul,
        show (((k + 1 : ℕ) : ℤ) : ℂ) = (k + 1 : ℂ) by push_cast; rfl]
      simp only [regularFundamentalSeq, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k), one_mul,
        Matrix.sum_apply]
      simp_rw [Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [coeff_mul_natCast_of_zero_le_orderTop (hA i l)
        (orderTop_laurentOfPowerSeriesMatrix_ge_zero _ l j)]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_laurentOfPowerSeriesMatrix_natCast]
    · push Not at hk
      have hZ_ord := fun a b ↦
        orderTop_laurentOfPowerSeriesMatrix_ge_zero (regularFundamentalSeq A) a b
      have hLHS : (LaurentSeries.derivative ℂ (Z i j)).coeff k = 0 :=
        zero_le_orderTop_iff.mp (LaurentSeries.zero_le_orderTop_derivative (hZ_ord i j)) k hk
      rw [LaurentSeries.coeff_derivative] at hLHS
      rw [hLHS]; symm
      exact Finset.sum_eq_zero fun l _ ↦
        zero_le_orderTop_iff.mp (zero_le_orderTop_mul (hA i l) (hZ_ord l j)) k hk

/-! ### 3. Sylvester equation and primary block-diagonalization over `ℂ` -/

private lemma aeval_mul_eq_mul_aeval {n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin n₁) ℂ} {M₂ : Matrix (Fin n₂) (Fin n₂) ℂ}
    {X : Matrix (Fin n₁) (Fin n₂) ℂ} (hX : M₁ * X = X * M₂) (p : Polynomial ℂ) :
    Polynomial.aeval M₁ p * X = X * Polynomial.aeval M₂ p := by
  have hpow : ∀ k : ℕ, M₁ ^ k * X = X * M₂ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hX, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hpow k]

/-- **Sylvester Equation Bijectivity**: if `M₁` and `M₂` are complex square matrices with coprime
characteristic polynomials, then the Sylvester operator `X ↦ M₁ * X - X * M₂` is bijective. -/
theorem sylvester_bijective_of_coprime_charpoly {n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (M₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    (hcop : IsCoprime M₁.charpoly M₂.charpoly) :
    Function.Bijective (fun X : Matrix (Fin n₁) (Fin n₂) ℂ ↦ M₁ * X - X * M₂) := by
  let L : Matrix (Fin n₁) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin n₁) (Fin n₂) ℂ :=
    { toFun := fun X ↦ M₁ * X - X * M₂
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hch := aeval_mul_eq_mul_aeval (sub_eq_zero.mp hX) M₁.charpoly
    rw [Matrix.aeval_self_charpoly M₁, Matrix.zero_mul] at hch
    rcases hcop with ⟨u, v, huv⟩
    have heval := congrArg (Polynomial.aeval M₂) huv
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly M₂, mul_zero,
      add_zero] at heval
    have heval' : Polynomial.aeval M₂ M₁.charpoly * Polynomial.aeval M₂ u = 1 := by
      rw [← map_mul, mul_comm, map_mul]; exact heval
    calc X = X * (Polynomial.aeval M₂ M₁.charpoly * Polynomial.aeval M₂ u) := by
          rw [heval', Matrix.mul_one]
      _ = (X * Polynomial.aeval M₂ M₁.charpoly) * Polynomial.aeval M₂ u :=
          (Matrix.mul_assoc _ _ _).symm
      _ = (0 : Matrix (Fin n₁) (Fin n₂) ℂ) * Polynomial.aeval M₂ u := by rw [← hch]
      _ = 0 := Matrix.zero_mul _
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma isCoprime_of_no_common_root {p q : Polynomial ℂ} (hq : q ≠ 0)
    (hno : ∀ z : ℂ, p.IsRoot z → ¬ q.IsRoot z) : IsCoprime p q := by
  let g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun h0 ↦ hq (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p q))
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun h0 ↦
      hpos (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
    rcases EuclideanDomain.gcd_dvd_left p q with ⟨a, ha⟩
    rcases EuclideanDomain.gcd_dvd_right p q with ⟨b, hb⟩
    exact hno z (by rw [Polynomial.IsRoot, ha, Polynomial.eval_mul, hz, zero_mul])
      (by rw [Polynomial.IsRoot, hb, Polynomial.eval_mul, hz, zero_mul])
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
      hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h0, Polynomial.C_0]))
  rcases hg_unit with ⟨u, hu⟩
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p q, ↑u⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  calc (↑u⁻¹ * EuclideanDomain.gcdA p q) * p + (↑u⁻¹ * EuclideanDomain.gcdB p q) * q
      = ↑u⁻¹ * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
    _ = ↑u⁻¹ * ↑u := by rw [← hbez, hu]
    _ = 1 := Units.inv_mul u

private lemma mulVecLin_aeval {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p).mulVecLin = Polynomial.aeval M.mulVecLin p := by
  have hpow : ∀ k : ℕ, (M ^ k).mulVecLin = M.mulVecLin ^ k := fun k ↦ by
    induction k with
    | zero => ext v i; simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]; rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k c =>
    ext v i; simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow k]

private lemma isRoot_of_aeval_eq_zero_of_isRoot_charpoly {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {p : Polynomial ℂ} (hp : Polynomial.aeval M p = 0)
    {z : ℂ} (hz : M.charpoly.IsRoot z) : p.IsRoot z := by
  obtain ⟨v, hv_ne, hv0⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr ((Matrix.eval_charpoly M z).symm.trans hz)
  have hMv : M *ᵥ v = z • v := by
    have h1 : Matrix.scalar (Fin n) z *ᵥ v = z • v := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, h1, sub_eq_zero] at hv0; exact hv0.symm
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (z ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul,
        pow_succ', mul_comm]
  have haeval : ∀ q : Polynomial ℂ, (Polynomial.aeval M q) *ᵥ v = (Polynomial.eval z q) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, Matrix.add_mulVec, ha, hb, Polynomial.eval_add, add_smul]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]
  have hpv := haeval p
  rw [hp, Matrix.zero_mulVec] at hpv
  exact (smul_eq_zero.mp hpv.symm).resolve_right hv_ne

private lemma ker_aeval_invariant {N : ℕ} (f : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (p : Polynomial ℂ) : ∀ x ∈ LinearMap.ker (Polynomial.aeval f p),
      f x ∈ LinearMap.ker (Polynomial.aeval f p) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hcomm := congrArg (fun g : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) ↦ g x)
    (show Polynomial.aeval f (p * Polynomial.X) = Polynomial.aeval f (Polynomial.X * p) by
      rw [mul_comm])
  simp only [map_mul, mul_apply_eq_comp, Polynomial.aeval_X] at hcomm
  rw [hcomm, hx, map_zero]

private lemma aeval_toMatrix_restrict_ker_eq_zero {N d : ℕ}
    (f : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (p : Polynomial ℂ)
    (b : Module.Basis (Fin d) ℂ (LinearMap.ker (Polynomial.aeval f p))) :
    Polynomial.aeval (LinearMap.toMatrix b b (f.restrict (ker_aeval_invariant f p))) p = 0 := by
  let fR := f.restrict (ker_aeval_invariant f p)
  have hrestr : Polynomial.aeval fR p = 0 := by
    ext ⟨x, hx⟩ i
    have hcomm : ∀ q : Polynomial ℂ, (Polynomial.aeval fR q ⟨x, hx⟩ : Fin N → ℂ) =
        Polynomial.aeval f q x := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial k c =>
        have hpow : ∀ m : ℕ, ((fR ^ m) ⟨x, hx⟩ : Fin N → ℂ) = (f ^ m) x := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
            change f ((fR ^ m) ⟨x, hx⟩ : Fin N → ℂ) = _; rw [ih]
        simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow k]
    rw [hcomm p, LinearMap.mem_ker.mp hx]; rfl
  change Polynomial.aeval ((LinearMap.toMatrixAlgEquiv b) fR) p = 0
  rw [Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) fR p, hrestr, map_zero]

/-- **Primary Block-Diagonalization over `ℂ`**: given a monic coprime factorization
`M.charpoly = p₁ * p₂`, `M` is conjugate to a block-diagonal matrix with blocks having
characteristic polynomials `p₁` and `p₂`. -/
theorem exists_conj_blockDiag_of_coprime_charpoly {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) {p₁ p₂ : Polynomial ℂ}
    (hp : M.charpoly = p₁ * p₂) (hcop : IsCoprime p₁ p₂)
    (hp₁ : p₁.Monic) (hp₂ : p₂.Monic) :
    ∃ (e : Fin p₁.natDegree ⊕ Fin p₂.natDegree ≃ Fin N)
      (Q : Matrix (Fin N) (Fin N) ℂ)
      (M₁ : Matrix (Fin p₁.natDegree) (Fin p₁.natDegree) ℂ)
      (M₂ : Matrix (Fin p₂.natDegree) (Fin p₂.natDegree) ℂ),
      IsUnit Q ∧
      Q * M = (Matrix.fromBlocks M₁ 0 0 M₂).reindex e e * Q ∧
      M₁.charpoly = p₁ ∧ M₂.charpoly = p₂ := by
  let f := M.mulVecLin
  let V₁ := LinearMap.ker (Polynomial.aeval f p₁)
  let V₂ := LinearMap.ker (Polynomial.aeval f p₂)
  have hf_ch : Polynomial.aeval f M.charpoly = 0 := by
    rw [← mulVecLin_aeval, Matrix.aeval_self_charpoly, Matrix.mulVecLin_zero]
  rcases hcop with ⟨u, v, huv⟩
  have hcompl : IsCompl V₁ V₂ := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      have h1 := congrArg (fun g : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) ↦ g x)
        (congrArg (Polynomial.aeval f) huv)
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
        one_apply_eq_self, LinearMap.mem_ker.mp hx.1, LinearMap.mem_ker.mp hx.2,
        map_zero, add_zero] at h1
      exact h1.symm
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨Polynomial.aeval f (v * p₂) x, ?_, Polynomial.aeval f (u * p₁) x, ?_, ?_⟩
      · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
          show p₁ * (v * p₂) = v * M.charpoly by rw [hp]; ring, map_mul, mul_apply_eq_comp,
          hf_ch, LinearMap.zero_apply, map_zero]
      · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul,
          show p₂ * (u * p₁) = u * M.charpoly by rw [hp]; ring, map_mul, mul_apply_eq_comp,
          hf_ch, LinearMap.zero_apply, map_zero]
      · have h1 := congrArg (fun g : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) ↦ g x)
          (congrArg (Polynomial.aeval f) huv)
        simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self] at h1
        rw [add_comm]; exact h1
  let f₁ := f.restrict (ker_aeval_invariant f p₁)
  let f₂ := f.restrict (ker_aeval_invariant f p₂)
  let d₁ := Module.finrank ℂ V₁; let d₂ := Module.finrank ℂ V₂
  let b₁ := Module.finBasis ℂ V₁; let b₂ := Module.finBasis ℂ V₂
  let eProd := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  let b : Module.Basis (Fin d₁ ⊕ Fin d₂) ℂ (Fin N → ℂ) := (b₁.prod b₂).map eProd
  let M₁' := LinearMap.toMatrix b₁ b₁ f₁; let M₂' := LinearMap.toMatrix b₂ b₂ f₂
  have hfe₁ : ∀ j : Fin d₁, eProd.symm (f (b (Sum.inl j))) = (f₁ (b₁ j), 0) := fun j ↦
    eProd.injective (by rw [LinearEquiv.apply_symm_apply]; simp [eProd, b, f₁])
  have hfe₂ : ∀ j : Fin d₂, eProd.symm (f (b (Sum.inr j))) = (0, f₂ (b₂ j)) := fun j ↦
    eProd.injective (by rw [LinearEquiv.apply_symm_apply]; simp [eProd, b, f₂])
  have htoMat : LinearMap.toMatrix b b f = Matrix.fromBlocks M₁' 0 0 M₂' := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, b,
          Module.Basis.map_repr, LinearEquiv.trans_apply, hfe₁ j, Module.Basis.prod_repr_inl, M₁']
      | inr j => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply,
          b, Module.Basis.map_repr, LinearEquiv.trans_apply, hfe₂ j, Module.Basis.prod_repr_inl,
          map_zero, FunLike.coe_zero, Pi.zero_apply]
    | inr i => cases j with
      | inl j => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
          b, Module.Basis.map_repr, LinearEquiv.trans_apply, hfe₁ j, Module.Basis.prod_repr_inr,
          map_zero, FunLike.coe_zero, Pi.zero_apply]
      | inr j => simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, b,
          Module.Basis.map_repr, LinearEquiv.trans_apply, hfe₂ j, Module.Basis.prod_repr_inr, M₂']
  have hcard : Fintype.card (Fin d₁ ⊕ Fin d₂) = Fintype.card (Fin N) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1; simpa [Fintype.card_fin] using h1.symm
  let e' : Fin d₁ ⊕ Fin d₂ ≃ Fin N := Fintype.equivOfCardEq hcard
  let b' := b.reindex e'; let bStd := Pi.basisFun ℂ (Fin N)
  let Q := LinearMap.toMatrix bStd b' LinearMap.id
  let Qinv := LinearMap.toMatrix b' bStd LinearMap.id
  have hQQinv : Q * Qinv = 1 := by
    rw [← LinearMap.toMatrix_comp b' bStd b', LinearMap.id_comp, LinearMap.toMatrix_id]
  have hQinvQ : Qinv * Q = 1 := by
    rw [← LinearMap.toMatrix_comp bStd b' bStd, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hconj' : Q * M = (Matrix.fromBlocks M₁' 0 0 M₂').reindex e' e' * Q := by
    rw [show (Matrix.fromBlocks M₁' 0 0 M₂').reindex e' e' = LinearMap.toMatrix b' b' f by
        rw [← htoMat]; ext i j; simp [b', LinearMap.toMatrix_apply],
      show M = LinearMap.toMatrix bStd bStd f by simp [f, bStd]]
    change LinearMap.toMatrix bStd b' LinearMap.id * LinearMap.toMatrix bStd bStd f =
      LinearMap.toMatrix b' b' f * LinearMap.toMatrix bStd b' LinearMap.id
    rw [← LinearMap.toMatrix_comp bStd bStd b', ← LinearMap.toMatrix_comp bStd b' b',
      LinearMap.id_comp, LinearMap.comp_id]
  have hchar_eq : M.charpoly = M₁'.charpoly * M₂'.charpoly := by
    have hsim : M.charpoly = ((Matrix.fromBlocks M₁' 0 0 M₂').reindex e' e').charpoly :=
      calc M.charpoly = (Qinv * (Q * M)).charpoly := by
            rw [← Matrix.mul_assoc, hQinvQ, Matrix.one_mul]
        _ = (((Matrix.fromBlocks M₁' 0 0 M₂').reindex e' e' * Q) * Qinv).charpoly := by
            rw [hconj', Matrix.charpoly_mul_comm]
        _ = ((Matrix.fromBlocks M₁' 0 0 M₂').reindex e' e').charpoly := by
            rw [Matrix.mul_assoc, hQQinv, Matrix.mul_one]
    rw [hsim, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hcop₁₂ : IsCoprime M₁'.charpoly p₂ :=
    isCoprime_of_no_common_root hp₂.ne_zero fun z hz₁ hz₂ ↦ by
      have hp₁z := isRoot_of_aeval_eq_zero_of_isRoot_charpoly
        (aeval_toMatrix_restrict_ker_eq_zero f p₁ b₁) hz₁
      simpa [Polynomial.IsRoot.eq_zero hp₁z, Polynomial.IsRoot.eq_zero hz₂] using
        congrArg (Polynomial.eval z) huv
  have hcop₂₁ : IsCoprime M₂'.charpoly p₁ :=
    isCoprime_of_no_common_root hp₁.ne_zero fun z hz₂ hz₁ ↦ by
      have hp₂z := isRoot_of_aeval_eq_zero_of_isRoot_charpoly
        (aeval_toMatrix_restrict_ker_eq_zero f p₂ b₂) hz₂
      simpa [Polynomial.IsRoot.eq_zero hz₁, Polynomial.IsRoot.eq_zero hp₂z] using
        congrArg (Polynomial.eval z) huv
  have hprod_eq : M₁'.charpoly * M₂'.charpoly = p₁ * p₂ := hchar_eq.symm.trans hp
  have hch₁ : M₁'.charpoly = p₁ :=
    Polynomial.eq_of_monic_of_associated (Matrix.charpoly_monic M₁') hp₁
      (associated_of_dvd_dvd (hcop₁₂.dvd_of_dvd_mul_right ⟨M₂'.charpoly, hprod_eq.symm⟩)
        (hcop₂₁.symm.dvd_of_dvd_mul_right ⟨p₂, hprod_eq⟩))
  have hch₂ : M₂'.charpoly = p₂ := mul_left_cancel₀ hp₁.ne_zero (hch₁ ▸ hprod_eq)
  have hd₁ : d₁ = p₁.natDegree := by rw [← hch₁, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hd₂ : d₂ = p₂.natDegree := by rw [← hch₂, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e₁ := finCongr hd₁; let e₂ := finCongr hd₂
  let M₁ := M₁'.reindex e₁ e₁; let M₂ := M₂'.reindex e₂ e₂
  let e := (e₁.sumCongr e₂).symm.trans e'
  refine ⟨e, Q, M₁, M₂, isUnit_iff_exists.mpr ⟨Qinv, hQQinv, hQinvQ⟩, ?_, ?_, ?_⟩
  · convert hconj' using 2; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.sumCongr_apply]
    cases e'.symm i <;> cases e'.symm j <;> simp [M₁, M₂]
  · simpa [M₁] using (Matrix.charpoly_reindex e₁ M₁').trans hch₁
  · simpa [M₂] using (Matrix.charpoly_reindex e₂ M₂').trans hch₂

/-! ### 4. Fuchsian (regular singular) differential systems -/

/-- A first-order Euler system `θ Y = B Y` over `LaurentSeries ℂ` is *Fuchsian* (regular singular)
if every entry of `B` has nonnegative `orderTop`. -/
def IsFuchsian {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : Prop :=
  ∀ i j, (0 : WithTop ℤ) ≤ (B i j).orderTop

/-- Definitional unfolding of `IsFuchsian`. -/
theorem isFuchsian_def {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    IsFuchsian B ↔ ∀ i j, (0 : WithTop ℤ) ≤ (B i j).orderTop := Iff.rfl

/-- Characterization of `IsFuchsian` by entrywise nonnegative `orderTop`. -/
theorem isFuchsian_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    IsFuchsian B ↔ ∀ i j, (0 : WithTop ℤ) ≤ (B i j).orderTop := Iff.rfl

private lemma charpoly_sub_smul_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (M - c • 1).charpoly = M.charpoly.comp (Polynomial.X + Polynomial.C c) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [Matrix.eval_charpoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Matrix.eval_charpoly]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.scalar_apply]; ring
  · simp [Matrix.scalar_apply, hij]

private lemma exists_monic_coprime_root_split {p : Polynomial ℂ} (hp : p.Monic) {z : ℂ}
    (hz : p.IsRoot z) :
    ∃ (k : ℕ) (q : Polynomial ℂ),
      1 ≤ k ∧ q.Monic ∧ p = (Polynomial.X - Polynomial.C z) ^ k * q ∧
      ¬ q.IsRoot z ∧ IsCoprime ((Polynomial.X - Polynomial.C z) ^ k) q := by
  classical
  let k := p.rootMultiplicity z
  have hk : 1 ≤ k := Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp.ne_zero).mpr hz)
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p z
  have hq_mon : q.Monic :=
    Polynomial.Monic.of_mul_monic_left ((Polynomial.monic_X_sub_C z).pow k) (hq ▸ hp)
  have hq_nroot : ¬ q.IsRoot z := fun hrz ↦ by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hrz
    have hle := (Polynomial.le_rootMultiplicity_iff hp.ne_zero).mpr
      ⟨r, by rw [hq, hr, pow_succ]; ring⟩
    omega
  refine ⟨k, q, hk, hq_mon, hq, hq_nroot,
    isCoprime_of_no_common_root hq_mon.ne_zero fun w hw₁ hw₂ ↦ ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, pow_eq_zero_iff (by omega : k ≠ 0), sub_eq_zero] at hw₁
  exact hq_nroot (hw₁ ▸ hw₂)

private noncomputable def natDiff (a b : ℂ) : ℕ := by
  classical exact if h : ∃ k : ℕ, a = b + (k : ℂ) then Classical.choose h else 0

private lemma natDiff_eq_of_eq_add {a b : ℂ} {k : ℕ} (h : a = b + (k : ℂ)) : natDiff a b = k := by
  classical
  have hex : ∃ m : ℕ, a = b + (m : ℂ) := ⟨k, h⟩
  simp only [natDiff, hex, ↓reduceDIte]
  exact Nat.cast_injective (add_left_cancel ((Classical.choose_spec hex).symm.trans h))

private noncomputable def natGap (R : Multiset ℂ) (a : ℂ) : ℕ := by
  classical exact R.toFinset.sup (fun b ↦ natDiff a b)

private noncomputable def resDefect (p : Polynomial ℂ) : ℕ :=
  (p.roots.map fun a ↦ natGap p.roots a).sum

private lemma resDefect_shift_lt {p q : Polynomial ℂ} {z μ : ℂ} {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hq_mon : q.Monic) (hq_nroot : ¬ q.IsRoot z)
    (hp : p = (Polynomial.X - Polynomial.C z) ^ k * q)
    (hμ : μ ∈ p.roots) (hzd : z = μ + (d : ℂ))
    (hmax : ∀ w ∈ p.roots, ∀ m : ℕ, 1 ≤ m → w ≠ z + (m : ℂ)) :
    resDefect ((Polynomial.X - Polynomial.C (z - 1)) ^ k * q) < resDefect p := by
  classical
  set p' := (Polynomial.X - Polynomial.C (z - 1)) ^ k * q
  have hle_gap : ∀ {R : Multiset ℂ} {a b : ℂ}, b ∈ R → natDiff a b ≤ natGap R a :=
    fun hb ↦ Finset.le_sup (f := fun x ↦ natDiff _ x) (Multiset.mem_toFinset.mpr hb)
  have hgap_le : ∀ {R : Multiset ℂ} {a : ℂ} {m : ℕ},
      natGap R a ≤ m ↔ ∀ b ∈ R, natDiff a b ≤ m := by
    intro R a m; simp [natGap, Finset.sup_le_iff]
  have hp_ne : p ≠ 0 := by
    rw [hp]; exact mul_ne_zero (((Polynomial.monic_X_sub_C z).pow k).ne_zero) hq_mon.ne_zero
  have hp'_ne : p' ≠ 0 :=
    mul_ne_zero (((Polynomial.monic_X_sub_C (z - 1)).pow k).ne_zero) hq_mon.ne_zero
  have hRp : p.roots = Multiset.replicate k z + q.roots := by
    rw [hp, Polynomial.roots_mul (hp ▸ hp_ne), Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
  have hRp' : p'.roots = Multiset.replicate k (z - 1) + q.roots := by
    rw [Polynomial.roots_mul hp'_ne, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
  have hgap_q : ∀ w ∈ q.roots, natGap p'.roots w ≤ natGap p.roots w := fun w hw ↦
    hgap_le.mpr fun b hb ↦ by
      rw [hRp', Multiset.mem_add, Multiset.mem_replicate] at hb
      rcases hb with ⟨_, rfl⟩ | hbq
      · by_cases hex : ∃ m : ℕ, w = (z - 1) + (m : ℂ)
        · rcases hex with ⟨m, hm⟩; rw [natDiff_eq_of_eq_add hm]
          rcases m with _ | _ | m
          · exact Nat.zero_le _
          · exact absurd ((show w = z by rw [hm]; push_cast; ring) ▸
              (Polynomial.mem_roots hq_mon.ne_zero).mp hw) hq_nroot
          · exact absurd (by rw [hm]; push_cast; ring)
              (hmax w (by rw [hRp]; exact Multiset.mem_add.mpr (Or.inr hw)) (m +
                1) (Nat.succ_pos m))
        · simp [natDiff, hex]
      · exact hle_gap (by rw [hRp]; exact Multiset.mem_add.mpr (Or.inr hbq))
  have hgap_z : natGap p'.roots (z - 1) < natGap p.roots z := by
    have h1 : 1 ≤ natGap p.roots z := hd.trans (natDiff_eq_of_eq_add hzd ▸ hle_gap hμ)
    suffices hle : natGap p'.roots (z - 1) ≤ natGap p.roots z - 1 by omega
    refine hgap_le.mpr fun b hb ↦ ?_
    rw [hRp', Multiset.mem_add, Multiset.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩ | hbq
    · rw [natDiff_eq_of_eq_add (show z - 1 = (z - 1) + (0 : ℕ) by simp)]; exact Nat.zero_le _
    · by_cases hex : ∃ m : ℕ, z - 1 = b + (m : ℂ)
      · rcases hex with ⟨m, hm⟩; rw [natDiff_eq_of_eq_add hm]
        have hzbm : z = b + ((m + 1 : ℕ) : ℂ) := by
          have := congrArg (· + 1) hm; simpa [sub_add_cancel, add_assoc] using this
        have hle2 := natDiff_eq_of_eq_add hzbm ▸
          hle_gap (R := p.roots) (by rw [hRp]; exact Multiset.mem_add.mpr (Or.inr hbq))
        omega
      · simp [natDiff, hex]
  have hsum_q : (q.roots.map fun a ↦ natGap p'.roots a).sum ≤
      (q.roots.map fun a ↦ natGap p.roots a).sum := by
    have : ∀ s : Multiset ℂ, (∀ a ∈ s, natGap p'.roots a ≤ natGap p.roots a) →
        (s.map fun a ↦ natGap p'.roots a).sum ≤ (s.map fun a ↦ natGap p.roots a).sum := by
      intro s hs; induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact add_le_add (hs a (Multiset.mem_cons_self a t))
          (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    exact this q.roots hgap_q
  change (p'.roots.map fun a ↦ natGap p'.roots a).sum < (p.roots.map fun a ↦ natGap p.roots a).sum
  conv_lhs => arg 1; arg 2; rw [hRp']
  conv_rhs => arg 1; arg 2; rw [hRp]
  rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.sum_replicate, smul_eq_mul, smul_eq_mul]
  exact add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgap_z (by omega)) hsum_q

private lemma gaugeEquiv_trans {N : ℕ} {P₁ P₂ B B₁ B₂ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (h1 : P₁.map eulerDerivLaurent + P₁ * B = B₁ * P₁)
    (h2 : P₂.map eulerDerivLaurent + P₂ * B₁ = B₂ * P₂) :
    (P₂ * P₁).map eulerDerivLaurent + (P₂ * P₁) * B = B₂ * (P₂ * P₁) := by
  rw [map_eulerDerivLaurent_mul, Matrix.mul_assoc P₂ P₁ B, add_assoc, ← Matrix.mul_add, h1,
    ← Matrix.mul_assoc, ← Matrix.add_mul, h2, Matrix.mul_assoc]

private lemma exists_fuchsian_shear_step {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (hB : IsFuchsian B)
    (hres : ∃ n : ℕ, 1 ≤ n ∧
      ¬ IsCoprime ((B.map (·.coeff 0)) - (n : ℂ) • 1).charpoly (B.map (·.coeff 0)).charpoly) :
    ∃ (P B' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
      IsUnit P ∧ IsFuchsian B' ∧ P.map eulerDerivLaurent + P * B = B' * P ∧
      resDefect (B'.map (·.coeff 0)).charpoly < resDefect (B.map (·.coeff 0)).charpoly := by
  classical
  set B₀ := B.map (·.coeff 0)
  rcases hres with ⟨n, hn, hncop⟩
  have hex_root : ∃ μ : ℂ, B₀.charpoly.IsRoot μ ∧ B₀.charpoly.IsRoot (μ + (n : ℂ)) := by
    by_contra hno; push Not at hno; apply hncop
    refine isCoprime_of_no_common_root (Matrix.charpoly_monic B₀).ne_zero fun μ hμ₁ hμ₂ ↦ ?_
    rw [charpoly_sub_smul_one, Polynomial.IsRoot, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at hμ₁
    exact hno μ hμ₂ hμ₁
  rcases hex_root with ⟨μ, hμ, hμn⟩
  have hB₀_ne := (Matrix.charpoly_monic B₀).ne_zero
  have hμ_mem : μ ∈ B₀.charpoly.roots := (Polynomial.mem_roots hB₀_ne).mpr hμ
  have hμn_mem : μ + (n : ℂ) ∈ B₀.charpoly.roots := (Polynomial.mem_roots hB₀_ne).mpr hμn
  let S := B₀.charpoly.roots.toFinset.filter fun w ↦ ∃ m : ℕ, w = μ + (m : ℂ)
  obtain ⟨z, hzS, hz_max⟩ := Finset.exists_max_image S (fun w ↦ natDiff w μ)
    ⟨μ + (n : ℂ), Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hμn_mem, n, rfl⟩⟩
  obtain ⟨hz_roots, d, hzd⟩ := Finset.mem_filter.mp hzS
  have hz_mem : z ∈ B₀.charpoly.roots := Multiset.mem_toFinset.mp hz_roots
  have hd_ge : 1 ≤ d := by
    have hle := hz_max (μ + (n : ℂ)) (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hμn_mem, n, rfl⟩)
    rw [natDiff_eq_of_eq_add rfl, natDiff_eq_of_eq_add hzd] at hle; omega
  have hmax : ∀ w ∈ B₀.charpoly.roots, ∀ m : ℕ, 1 ≤ m → w ≠ z + (m : ℂ) := fun w hw m hm hwm ↦ by
    have hwdm : w = μ + ((d + m : ℕ) : ℂ) := by rw [hwm, hzd]; push_cast; ring
    have hle := hz_max w (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hw, d + m, hwdm⟩)
    rw [natDiff_eq_of_eq_add hwdm, natDiff_eq_of_eq_add hzd] at hle; omega
  obtain ⟨k, q, hk, hq_mon, hfac, hq_nroot, hcop⟩ :=
    exists_monic_coprime_root_split (Matrix.charpoly_monic B₀)
      ((Polynomial.mem_roots hB₀_ne).mp hz_mem)
  set p₁ := (Polynomial.X - Polynomial.C z) ^ k
  obtain ⟨e, Q, M₁, M₂, hQ_unit, hQ_conj, hM₁_ch, hM₂_ch⟩ :=
    exists_conj_blockDiag_of_coprime_charpoly B₀ hfac hcop
      ((Polynomial.monic_X_sub_C z).pow k) hq_mon
  let cL : ℂ →+* LaurentSeries ℂ := HahnSeries.C
  let Q_L := cL.mapMatrix Q; let Qinv_L := cL.mapMatrix Q⁻¹
  obtain ⟨_, hQL_mul', hQL_unit⟩ := map_C_laurent_inv hQ_unit
  let B₁ := Q_L * B * Qinv_L
  have hB₁_gauge : Q_L.map eulerDerivLaurent + Q_L * B = B₁ * Q_L := by
    rw [show Q_L.map eulerDerivLaurent = 0 from map_eulerDerivLaurent_C Q, zero_add,
      Matrix.mul_assoc, hQL_mul', Matrix.mul_one]
  have hC_fuch : ∀ M : Matrix (Fin N) (Fin N) ℂ, IsFuchsian (cL.mapMatrix M) := fun M i j ↦ by
    change (0 : WithTop ℤ) ≤ (HahnSeries.C (M i j) : LaurentSeries ℂ).orderTop
    by_cases h0 : M i j = 0 <;> simp [h0, HahnSeries.C_apply]
  have hmul_fuch : ∀ X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ),
      IsFuchsian X → IsFuchsian Y → IsFuchsian (X * Y) := fun X Y hX hY i j ↦ by
    rw [Matrix.mul_apply]; exact zero_le_orderTop_sum _ _ fun l _ ↦ zero_le_orderTop_mul (hX i l)
      (hY l j)
  have hB₁_fuch : IsFuchsian B₁ := hmul_fuch _ _ (hmul_fuch _ _ (hC_fuch Q) hB) (hC_fuch Q⁻¹)
  have hB₁_c0 : B₁.map (·.coeff 0) = (Matrix.fromBlocks M₁ 0 0 M₂).reindex e e := by
    have hc0 : ∀ X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), IsFuchsian X → IsFuchsian Y →
        (X * Y).map (·.coeff 0) = X.map (·.coeff 0) * Y.map (·.coeff 0) := fun X Y hX hY ↦ by
      ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, coeff_sum_laurent]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simpa using coeff_mul_natCast_of_zero_le_orderTop (hX i l) (hY l j) 0
    have hQc0 : ∀ M : Matrix (Fin N) (Fin N) ℂ, (cL.mapMatrix M).map (·.coeff 0) = M := fun M ↦ by
      ext i j; simp [cL, HahnSeries.C_apply]
    rw [show B₁ = (Q_L * B) * Qinv_L from rfl, hc0 _ _ (hmul_fuch _ _ (hC_fuch Q) hB) (hC_fuch Q⁻¹),
      hc0 _ _ (hC_fuch Q) hB, hQc0 Q, hQc0 Q⁻¹, hQ_conj, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit), Matrix.mul_one]
  let tInv : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) (1 : ℂ)
  let tPos : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) (1 : ℂ)
  have ht_mul : tInv * tPos = 1 := by
    simp [tInv, tPos, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  have ht_mul' : tPos * tInv = 1 := by
    simp [tInv, tPos, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  let S_blk : Matrix (Fin p₁.natDegree ⊕ Fin q.natDegree) (Fin p₁.natDegree ⊕ Fin q.natDegree)
      (LaurentSeries ℂ) := Matrix.fromBlocks (tInv • 1) 0 0 1
  let Sinv_blk : Matrix (Fin p₁.natDegree ⊕ Fin q.natDegree) (Fin p₁.natDegree ⊕ Fin q.natDegree)
      (LaurentSeries ℂ) := Matrix.fromBlocks (tPos • 1) 0 0 1
  have hS_unit : IsUnit (S_blk.reindex e e) := isUnit_iff_exists.mpr ⟨Sinv_blk.reindex e e,
    by rw [← reindex_mul, Matrix.fromBlocks_multiply]
       simp [Matrix.mul_smul, smul_smul, ht_mul', ← Matrix.fromBlocks_one],
    by rw [← reindex_mul, Matrix.fromBlocks_multiply]
       simp [Matrix.mul_smul, smul_smul, ht_mul, ← Matrix.fromBlocks_one]⟩
  let C_blk := B₁.reindex e.symm e.symm
  let B₂_blk := Matrix.fromBlocks (C_blk.toBlocks₁₁ - 1) (tInv • C_blk.toBlocks₁₂)
    (tPos • C_blk.toBlocks₂₁) C_blk.toBlocks₂₂
  let B₂ := B₂_blk.reindex e e
  have hS_deriv : S_blk.map eulerDerivLaurent = Matrix.fromBlocks ((-tInv) • 1) 0 0 0 := by
    simp only [S_blk, Matrix.fromBlocks_map, map_eulerDerivLaurent_one, Matrix.map_zero, map_zero]
    congr 1; ext a b m; by_cases hab : a = b; · subst hab; simp [tInv]
    · simp [hab]
  have hS_gauge_blk : S_blk.map eulerDerivLaurent + S_blk * C_blk = B₂_blk * S_blk := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks C_blk]
    rw [hS_deriv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, sub_eq_add_neg, neg_smul, add_comm]
    congr 1; · exact Matrix.ext fun a b ↦ by simp [mul_add]
    · rw [smul_smul, ht_mul, one_smul]
  have hS_gauge : (S_blk.reindex e e).map eulerDerivLaurent + S_blk.reindex e e * B₁ =
      B₂ * S_blk.reindex e e := by
    rw [show (S_blk.reindex e e).map eulerDerivLaurent = (S_blk.map eulerDerivLaurent).reindex e e
        by ext i j; simp, show B₁ = C_blk.reindex e e by simp [C_blk], ← reindex_mul, ← reindex_add,
      hS_gauge_blk, ← reindex_mul]
  have hC_c0 : C_blk.map (·.coeff 0) = Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext a b
    simpa [C_blk, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M (e a) (e b)) hB₁_c0
  have hB₂_fuch : IsFuchsian B₂ := by
    intro i j
    change (0 : WithTop ℤ) ≤ (B₂_blk.reindex e e i j).orderTop
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : e.symm i with
    | inl a => cases hj : e.symm j with
      | inl b =>
        refine zero_le_orderTop_iff.mpr fun m hm ↦ ?_
        have h1 := zero_le_orderTop_iff.mp (hB₁_fuch (e (Sum.inl a)) (e (Sum.inl b))) m hm
        have h2 : ((1 : Matrix (Fin p₁.natDegree) (Fin p₁.natDegree) (LaurentSeries ℂ)) a b).coeff m
            = 0 := by
          by_cases hab : a = b
          · subst hab; simp [HahnSeries.coeff_one, ne_of_lt hm]
          · simp [hab]
        simp [B₂_blk, C_blk, Matrix.toBlocks₁₁, h1, h2]
      | inr b =>
        refine zero_le_orderTop_iff.mpr fun m hm ↦ ?_
        simp only [B₂_blk, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, tInv,
          HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
        rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h0 | hlt
        · rw [h0]; simpa [Matrix.toBlocks₁₂] using
            congrArg (fun M ↦ M (Sum.inl a) (Sum.inr b)) hC_c0
        · exact zero_le_orderTop_iff.mp (hB₁_fuch (e (Sum.inl a)) (e (Sum.inr b))) (m + 1) hlt
    | inr a => cases hj : e.symm j with
      | inl b =>
        refine zero_le_orderTop_iff.mpr fun m hm ↦ ?_
        simp only [B₂_blk, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, tPos,
          HahnSeries.coeff_single_mul, one_mul]
        exact zero_le_orderTop_iff.mp (hB₁_fuch (e (Sum.inr a)) (e (Sum.inl b))) (m - 1) (by omega)
      | inr b => exact hB₁_fuch (e (Sum.inr a)) (e (Sum.inr b))
  have hB₂_c0 : B₂.map (·.coeff 0) =
      (Matrix.fromBlocks (M₁ - 1) (C_blk.toBlocks₁₂.map (·.coeff 1)) 0 M₂).reindex e e := by
    have hblk : B₂_blk.map (·.coeff 0) =
        Matrix.fromBlocks (M₁ - 1) (C_blk.toBlocks₁₂.map (·.coeff 1)) 0 M₂ := by
      rw [Matrix.fromBlocks_map]
      congr 1
      · ext a b
        have hM1 : (C_blk.toBlocks₁₁ a b).coeff 0 = M₁ a b := by
          simpa [Matrix.toBlocks₁₁] using congrArg (fun M ↦ M (Sum.inl a) (Sum.inl b)) hC_c0
        simp only [Matrix.map_apply, Matrix.sub_apply, HahnSeries.coeff_sub, hM1]
        by_cases hab : a = b
        · subst hab; simp [HahnSeries.coeff_one]
        · simp [hab]
      · ext a b; simp [tInv, HahnSeries.coeff_single_mul]
      · ext a b
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, tPos,
          HahnSeries.coeff_single_mul, one_mul, zero_sub, Matrix.zero_apply]
        exact zero_le_orderTop_iff.mp (hB₁_fuch _ _) (-1) (by omega)
      · ext a b
        simpa [Matrix.toBlocks₂₂] using congrArg (fun M ↦ M (Sum.inr a) (Sum.inr b)) hC_c0
    rw [← hblk]; ext i j; simp [B₂]
  have hB₂_ch : (B₂.map (·.coeff 0)).charpoly = (Polynomial.X - Polynomial.C (z - 1)) ^ k * q := by
    rw [hB₂_c0, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hM₂_ch,
      show M₁ - 1 = M₁ - (1 : ℂ) • 1 by simp, charpoly_sub_smul_one, hM₁_ch]
    congr 1
    simp only [p₁, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub, map_one]; ring
  refine ⟨S_blk.reindex e e * Q_L, B₂, hS_unit.mul hQL_unit, hB₂_fuch,
    gaugeEquiv_trans hB₁_gauge hS_gauge, ?_⟩
  rw [hB₂_ch]
  exact resDefect_shift_lt hk hd_ge hq_mon hq_nroot hfac hμ_mem hzd hmax

/-- **Fuchsian Shearing Reduction**: every Fuchsian system `θ Y = B Y` is gauge-equivalent over
`LaurentSeries ℂ` to a nonresonant Fuchsian system `θ Y = B' Y`. -/
theorem exists_fuchsian_nonresonant_gauge {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (hB : IsFuchsian B) :
    ∃ (P B' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
      IsUnit P ∧ IsFuchsian B' ∧ P.map eulerDerivLaurent + P * B = B' * P ∧
      ∀ n : ℕ, 1 ≤ n →
        IsCoprime ((B'.map (·.coeff 0)) - (n : ℂ) • 1).charpoly
          (B'.map (·.coeff 0)).charpoly := by
  suffices h : ∀ d : ℕ, ∀ B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ),
      IsFuchsian B → resDefect (B.map (·.coeff 0)).charpoly = d →
      ∃ (P B' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)),
        IsUnit P ∧ IsFuchsian B' ∧ P.map eulerDerivLaurent + P * B = B' * P ∧
        ∀ n : ℕ, 1 ≤ n →
          IsCoprime ((B'.map (·.coeff 0)) - (n : ℂ) • 1).charpoly
            (B'.map (·.coeff 0)).charpoly from h _ B hB rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B hB hd
    by_cases hnr : ∀ n : ℕ, 1 ≤ n →
        IsCoprime ((B.map (·.coeff 0)) - (n : ℂ) • 1).charpoly (B.map (·.coeff 0)).charpoly
    · exact ⟨1, B, isUnit_one, hB,
        by rw [map_eulerDerivLaurent_one, zero_add, Matrix.one_mul, Matrix.mul_one], hnr⟩
    · push Not at hnr
      obtain ⟨P₁, B₁, hP₁, hB₁, hEq₁, hlt⟩ := exists_fuchsian_shear_step B hB hnr
      obtain ⟨P₂, B', hP₂, hB', hEq₂, hnr'⟩ := ih _ (hd ▸ hlt) B₁ hB₁ rfl
      exact ⟨P₂ * P₁, B', hP₂.mul hP₁, hB', gaugeEquiv_trans hEq₁ hEq₂, hnr'⟩

/-- **Formal Gauge Reduction of Nonresonant Fuchsian Systems**: any nonresonant Fuchsian system
is formally gauge-equivalent via a power-series matrix with constant term `1` to its constant
leading term `B₀`. -/
theorem exists_constant_gauge_of_nonresonant {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (hB : IsFuchsian B)
    (hnr : ∀ n : ℕ, 1 ≤ n →
      IsCoprime ((B.map (·.coeff 0)) - (n : ℂ) • 1).charpoly
        (B.map (·.coeff 0)).charpoly) :
    ∃ P : Matrix (Fin N) (Fin N) (LaurentSeries ℂ),
      IsUnit P ∧ P.map eulerDerivLaurent + P * B =
        (B.map (fun f ↦ HahnSeries.C (f.coeff 0))) * P := by
  set B₀ := B.map (·.coeff 0)
  let Bseq : ℕ → Matrix (Fin N) (Fin N) ℂ := fun m ↦ B.map (fun f ↦ f.coeff (m : ℤ))
  let sylv : ∀ n : ℕ, 1 ≤ n → Matrix (Fin N) (Fin N) ℂ ≃ Matrix (Fin N) (Fin N) ℂ := fun n hn ↦
    Equiv.ofBijective _ (sylvester_bijective_of_coprime_charpoly (B₀ - (n : ℂ) • 1) B₀ (hnr n hn))
  let stepF : (n : ℕ) → ((k : ℕ) → k < n → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ
    | 0, _ => 1
    | m + 1, rec => (sylv (m + 1) (Nat.succ_pos m)).symm
        (∑ k ∈ Finset.range (m + 1), (if hk : k < m + 1 then rec k hk else 0) * Bseq (m + 1 - k))
  let Pseq : ℕ → Matrix (Fin N) (Fin N) ℂ := WellFounded.fix Nat.lt_wfRel.wf stepF
  have hP0 : Pseq 0 = 1 := WellFounded.fix_eq Nat.lt_wfRel.wf stepF 0
  have hPsucc : ∀ m : ℕ,
      (B₀ - ((m + 1 : ℕ) : ℂ) • 1) * Pseq (m + 1) - Pseq (m + 1) * B₀ =
        ∑ k ∈ Finset.range (m + 1), Pseq k * Bseq (m + 1 - k) := fun m ↦ by
    have hdef : Pseq (m + 1) = (sylv (m + 1) (Nat.succ_pos m)).symm
        (∑ k ∈ Finset.range (m + 1), Pseq k * Bseq (m + 1 - k)) := by
      rw [show Pseq (m + 1) = _ from WellFounded.fix_eq Nat.lt_wfRel.wf stepF (m + 1)]
      dsimp only [stepF]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceDIte]; rfl
    have happ := (sylv (m + 1) (Nat.succ_pos m)).apply_symm_apply
      (∑ k ∈ Finset.range (m + 1), Pseq k * Bseq (m + 1 - k))
    change (B₀ - ((m + 1 : ℕ) : ℂ) • 1) * _ - _ * B₀ = _ at happ
    rwa [← hdef] at happ
  let P := laurentOfPowerSeriesMatrix Pseq
  have hP_ord := fun i j ↦ orderTop_laurentOfPowerSeriesMatrix_ge_zero Pseq i j
  have hP_c0 : P.map (·.coeff 0) = 1 := by
    ext i j; change (P i j).coeff (0 : ℕ) = _; rw [coeff_laurentOfPowerSeriesMatrix_natCast, hP0]
  refine ⟨P, isUnit_of_coeff_zero_isUnit hP_ord (hP_c0 ▸ isUnit_one), ?_⟩
  ext i j k
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, HahnSeries.coeff_add,
    coeff_sum_laurent, coeff_eulerDerivLaurent]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hRHS_term : ∀ l : Fin N,
        (HahnSeries.C ((B i l).coeff 0) * P l j).coeff (k : ℤ) = B₀ i l * Pseq k l j := fun l ↦ by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        coeff_laurentOfPowerSeriesMatrix_natCast]; rfl
    have hLHS_mul : ∀ l : Fin N, (P i l * B l j).coeff (k : ℤ) =
        ∑ m ∈ Finset.range (k + 1), Pseq m i l * Bseq (k - m) l j := fun l ↦ by
      rw [coeff_mul_natCast_of_zero_le_orderTop (hP_ord i l) (hB l j)]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_laurentOfPowerSeriesMatrix_natCast]; rfl
    simp_rw [hRHS_term, hLHS_mul]
    rw [coeff_laurentOfPowerSeriesMatrix_natCast, Finset.sum_comm]
    cases k with
    | zero => simp [hP0, Bseq, B₀, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
    | succ m =>
      rw [Finset.sum_range_succ, Nat.sub_self]
      have hEq := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hPsucc m)
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.sum_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_mul] at hEq
      rw [show (((m + 1 : ℕ) : ℤ) : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
        show Bseq 0 = B₀ from rfl]
      linear_combination -hEq
  · push Not at hk
    rw [coeff_laurentOfPowerSeriesMatrix_of_neg Pseq i j hk, mul_zero, zero_add]
    have hL : ∑ l : Fin N, (P i l * B l j).coeff k = 0 := Finset.sum_eq_zero fun l _ ↦
      zero_le_orderTop_iff.mp (zero_le_orderTop_mul (hP_ord i l) (hB l j)) k hk
    have hR : ∑ l : Fin N, (HahnSeries.C ((B i l).coeff 0) * P l j).coeff k = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          coeff_laurentOfPowerSeriesMatrix_of_neg Pseq l j hk, mul_zero]
    rw [hL, hR]

private lemma map_eulerDerivNilsson_mul {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ HahnSeries.NilssonRing) (N : Matrix κ μ HahnSeries.NilssonRing) :
    (M * N).map HahnSeries.eulerDerivNilsson =
      M.map HahnSeries.eulerDerivNilsson * N + M * N.map HahnSeries.eulerDerivNilsson :=
  map_deriv_mul HahnSeries.eulerDerivNilsson (map_zero _) (map_add _)
    (fun a b ↦ by simp [Derivation.leibniz]) M N

private lemma eulerDerivNilsson_monomial_C (k : ℕ) (c : ℂ) :
    HahnSeries.eulerDerivNilsson
      (Polynomial.monomial k (HahnSeries.C c : HahnSeries.ComplexHahn)) =
      match k with
      | 0 => 0
      | m + 1 => Polynomial.monomial m (HahnSeries.C (((m + 1 : ℂ) * c))) := by
  cases k with
  | zero =>
    rw [Polynomial.monomial_zero_left, HahnSeries.eulerDerivNilsson_C, HahnSeries.eulerDerivHahn_C,
      Polynomial.C_0]
  | succ m =>
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    change (HahnSeries.eulerDerivNilsson (Polynomial.monomial (m + 1) (HahnSeries.C c))).coeff j =
      (Polynomial.monomial m (HahnSeries.C ((m + 1 : ℂ) * c))).coeff j
    rw [HahnSeries.coeff_eulerDerivNilsson]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hjm : j = m
    · subst hjm
      simp only [(Nat.succ_ne_self j).symm, ↓reduceIte, map_zero, zero_add]
      rw [← HahnSeries.C_mul_eq_smul, ← map_mul]
    · by_cases h1 : j = m + 1 <;> simp [h1, hjm]

private lemma exists_fundamental_const_nilpotent {N : ℕ} (B₀ : Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (hnilp : (B₀ - z • 1) ^ N = 0) :
    ∃ V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing,
      Matrix.det V ≠ 0 ∧
      V.map HahnSeries.eulerDerivNilsson =
        (B₀.map (fun c ↦ Polynomial.C (HahnSeries.C c))) * V := by
  cases N with
  | zero => refine ⟨1, by simp, by ext i; exact i.elim0⟩
  | succ N' =>
    let cNil : ℂ →+* HahnSeries.NilssonRing :=
      Polynomial.C.comp (HahnSeries.C : ℂ →+* HahnSeries.ComplexHahn)
    let Nmat := B₀ - z • 1
    let term : ℕ → Matrix (Fin (N' + 1)) (Fin (N' + 1)) HahnSeries.NilssonRing := fun m ↦
      (((m.factorial : ℂ)⁻¹ • Nmat ^ m).map
        (fun c ↦ Polynomial.monomial m (HahnSeries.C c : HahnSeries.ComplexHahn)))
    let E := ∑ m ∈ Finset.range (N' + 1), term m
    let tLam : HahnSeries.NilssonRing :=
      Polynomial.C (HahnSeries.single (HahnSeries.toLexComplex z) (1 : ℂ))
    let V := tLam • E
    have hE_eval0 : E.map (Polynomial.eval 0) = 1 := Matrix.ext fun i j ↦ by
      change (Polynomial.evalRingHom 0) (E i j) = (1 : Matrix _ _ HahnSeries.ComplexHahn) i j
      simp only [E, Matrix.sum_apply, map_sum, Polynomial.coe_evalRingHom, term, Matrix.map_apply,
        Polynomial.eval_monomial]
      rw [Finset.sum_eq_single 0]
      · by_cases hij : i = j
        · subst hij; simp [HahnSeries.C_apply, HahnSeries.single_zero_one]
        · simp [hij]
      · intro m _ hm0; simp [zero_pow hm0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N'))).elim
    have hdetE_ne : Matrix.det E ≠ 0 := fun h0 ↦ by
      have hev : (Polynomial.evalRingHom (0 : HahnSeries.ComplexHahn)) (Matrix.det E) = 1 := by
        rw [RingHom.map_det]; change Matrix.det (E.map (Polynomial.eval 0)) = 1
        rw [hE_eval0, Matrix.det_one]
      rw [h0, map_zero] at hev; exact zero_ne_one hev
    have htLam_ne : tLam ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun P : HahnSeries.NilssonRing ↦
        (P.coeff 0).coeff (HahnSeries.toLexComplex z)) h0
      simp [tLam] at hc
    have hdetV_ne : Matrix.det V ≠ 0 := by
      rw [show V = tLam • E from rfl, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero _ htLam_ne) hdetE_ne
    have hstep_mul : ∀ m : ℕ, Nmat.map cNil * term m =
        (((m.factorial : ℂ)⁻¹ • Nmat ^ (m + 1)).map
          (fun c ↦ Polynomial.monomial m (HahnSeries.C c : HahnSeries.ComplexHahn))) :=
      fun m ↦ Matrix.ext fun i j ↦ by
        simp only [term, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, cNil,
          RingHom.coe_comp, Function.comp_apply, pow_succ', Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Polynomial.C_mul_monomial, ← map_mul]; congr 2; ring
    have hE_deriv : E.map HahnSeries.eulerDerivNilsson = Nmat.map cNil * E := by
      have hterm_deriv : ∀ m : ℕ,
          (term (m + 1)).map HahnSeries.eulerDerivNilsson = Nmat.map cNil * term m := fun m ↦ by
        rw [hstep_mul]; refine Matrix.ext fun i j ↦ ?_
        simp only [term, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          eulerDerivNilsson_monomial_C]
        have hfac : (m + 1 : ℂ) * ((m + 1).factorial : ℂ)⁻¹ = (m.factorial : ℂ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
            show ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 by push_cast; rfl,
            mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), one_mul]
        rw [← mul_assoc, hfac]
      have hlast : Nmat.map cNil * term N' = 0 := by
        rw [hstep_mul, hnilp]; exact Matrix.ext fun i j ↦ by simp
      have hmap_sum : E.map HahnSeries.eulerDerivNilsson =
          ∑ m ∈ Finset.range (N' + 1), (term m).map HahnSeries.eulerDerivNilsson :=
        Matrix.ext fun i j ↦ by simp [E, map_sum]
      have hterm0 : (term 0).map HahnSeries.eulerDerivNilsson = 0 := Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [term]
        · simp [term, hij]
      rw [hmap_sum, Finset.sum_range_succ', hterm0, add_zero,
        show E = ∑ m ∈ Finset.range (N' + 1), term m from rfl, Matrix.mul_sum,
        Finset.sum_range_succ, hlast, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ hterm_deriv m
    have htLam_deriv : HahnSeries.eulerDerivNilsson tLam = cNil z * tLam := by
      simp [tLam, cNil, ← Polynomial.C_mul, HahnSeries.C_apply, HahnSeries.single_mul_single]
    refine ⟨V, hdetV_ne, ?_⟩
    have hV_deriv : V.map HahnSeries.eulerDerivNilsson =
        (cNil z * tLam) • E + tLam • (Nmat.map cNil * E) := by
      rw [← hE_deriv]
      exact Matrix.ext fun i j ↦ by simp [V, Derivation.leibniz, htLam_deriv, mul_comm, add_comm]
    rw [hV_deriv]; refine Matrix.ext fun i j ↦ ?_
    simp only [V, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, Nmat, Matrix.sub_apply, Finset.mul_sum]
    have hsum_eq : ∑ l : Fin (N' + 1),
        tLam * (cNil (B₀ i l - z * (1 : Matrix _ _ ℂ) i l) * E l j) =
        ∑ l : Fin (N' + 1),
          (Polynomial.C (HahnSeries.C (B₀ i l)) * (tLam * E l j) -
            (if i = l then cNil z * tLam * E i j else 0)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        by_cases hil : i = l
        · subst hil; simp [cNil, map_sub]; ring
        · simp [hil, cNil]; ring
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left_iff.mpr (by simp)]
    ring

/-- **Constant-Coefficient Euler Fundamental Matrix**: every complex square matrix `B₀` admits a
nonsingular fundamental matrix `V` in `HahnSeries.NilssonRing` solving `θ V = B₀ V`. -/
theorem exists_fundamental_const_euler {N : ℕ} (B₀ : Matrix (Fin N) (Fin N) ℂ) :
    ∃ V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing,
      Matrix.det V ≠ 0 ∧
      V.map HahnSeries.eulerDerivNilsson =
        (B₀.map (fun c ↦ Polynomial.C (HahnSeries.C c))) * V := by
  let cNil : ℂ →+* HahnSeries.NilssonRing :=
    Polynomial.C.comp (HahnSeries.C : ℂ →+* HahnSeries.ComplexHahn)
  have hcNil_inj : Function.Injective cNil := Polynomial.C_injective.comp HahnSeries.C_injective
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => refine ⟨1, by simp, by ext i; exact i.elim0⟩
    | succ N' =>
      have hdeg : B₀.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic B₀).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact_mod_cast Nat.succ_ne_zero N'
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root B₀.charpoly hdeg
      obtain ⟨k, q, hk, hq_mon, hfac, _, hcop⟩ :=
        exists_monic_coprime_root_split (Matrix.charpoly_monic B₀) hz
      set p₁ := (Polynomial.X - Polynomial.C z) ^ k
      have hp₁_mon : p₁.Monic := (Polynomial.monic_X_sub_C z).pow k
      by_cases hq0 : q.natDegree = 0
      · have hq1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq0
        have hkN : k = N' + 1 := by
          have h1 := congrArg Polynomial.natDegree hfac
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hq1, mul_one,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
          exact h1.symm
        have hnilp : (B₀ - z • 1) ^ (N' + 1) = 0 := by
          have hch := Matrix.aeval_self_charpoly B₀
          rw [hfac, hq1, mul_one, show p₁ = (Polynomial.X - Polynomial.C z) ^ k from rfl,
            hkN, map_pow, map_sub, Polynomial.aeval_X,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hch
          exact hch
        exact exists_fundamental_const_nilpotent B₀ z hnilp
      · have hdeg_sum : p₁.natDegree + q.natDegree = N' + 1 := by
          have h1 := congrArg Polynomial.natDegree hfac
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
            Polynomial.natDegree_mul hp₁_mon.ne_zero hq_mon.ne_zero] at h1; exact h1.symm
        have hp₁_pos : 1 ≤ p₁.natDegree := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hk
        have hq_pos : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr hq0
        obtain ⟨e, Q, M₁, M₂, hQ_unit, hQ_conj, _, _⟩ :=
          exists_conj_blockDiag_of_coprime_charpoly B₀ hfac hcop hp₁_mon hq_mon
        obtain ⟨V₁, hV₁_det, hV₁_eq⟩ := ih p₁.natDegree (by omega) M₁
        obtain ⟨V₂, hV₂_det, hV₂_eq⟩ := ih q.natDegree (by omega) M₂
        let Vblk := (Matrix.fromBlocks V₁ 0 0 V₂).reindex e e
        let V := cNil.mapMatrix Q⁻¹ * Vblk
        have hQQinv := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit)
        have hQinvQ := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit)
        have hdetV_ne : Matrix.det V ≠ 0 := by
          rw [Matrix.det_mul, ← RingHom.map_det cNil Q⁻¹, Matrix.det_reindex_self,
            Matrix.det_fromBlocks_zero₁₂]
          have hdetQinv : Matrix.det Q⁻¹ ≠ 0 :=
            right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hQQinv, Matrix.det_one])
          exact mul_ne_zero (fun h ↦ hdetQinv (hcNil_inj (h.trans (map_zero cNil).symm)))
            (mul_ne_zero hV₁_det hV₂_det)
        refine ⟨V, hdetV_ne, ?_⟩
        have hVblk_eq : Vblk.map HahnSeries.eulerDerivNilsson =
            cNil.mapMatrix ((Matrix.fromBlocks M₁ 0 0 M₂).reindex e e) * Vblk := by
          have h1 : (Matrix.fromBlocks V₁ 0 0 V₂).map HahnSeries.eulerDerivNilsson =
              (Matrix.fromBlocks M₁ 0 0 M₂).map cNil * Matrix.fromBlocks V₁ 0 0 V₂ := by
            rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
            simp only [Matrix.map_zero, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
              zero_add, hV₁_eq, hV₂_eq]; rfl
          rw [show Vblk.map HahnSeries.eulerDerivNilsson =
              ((Matrix.fromBlocks V₁ 0 0 V₂).map HahnSeries.eulerDerivNilsson).reindex e e by
                ext i j; simp [Vblk],
            show cNil.mapMatrix ((Matrix.fromBlocks M₁ 0 0 M₂).reindex e e) =
              ((Matrix.fromBlocks M₁ 0 0 M₂).map cNil).reindex e e by ext i j; simp,
            h1, ← reindex_mul]
        have hconj2 : Q⁻¹ * (Matrix.fromBlocks M₁ 0 0 M₂).reindex e e = B₀ * Q⁻¹ :=
          calc Q⁻¹ * (Matrix.fromBlocks M₁ 0 0 M₂).reindex e e
              = Q⁻¹ * ((Matrix.fromBlocks M₁ 0 0 M₂).reindex e e * Q) * Q⁻¹ := by
                simp only [Matrix.mul_assoc, hQQinv, Matrix.mul_one]
            _ = (Q⁻¹ * Q) * B₀ * Q⁻¹ := by rw [← hQ_conj]; simp only [Matrix.mul_assoc]
            _ = B₀ * Q⁻¹ := by rw [hQinvQ, Matrix.one_mul]
        rw [show V = cNil.mapMatrix Q⁻¹ * Vblk from rfl, map_eulerDerivNilsson_mul,
          show (cNil.mapMatrix Q⁻¹).map HahnSeries.eulerDerivNilsson = 0 by ext i j; simp [cNil],
          Matrix.zero_mul, zero_add, hVblk_eq, ← Matrix.mul_assoc, ← map_mul, hconj2, map_mul,
          Matrix.mul_assoc]; rfl

/-- **Main Fuchsian Fundamental Matrix Theorem**: every Fuchsian differential system
`θ Y = B Y` over `LaurentSeries ℂ` admits a nonsingular fundamental matrix `V` in
`HahnSeries.NilssonRing` satisfying `eulerDerivNilsson V = B V`. -/
theorem exists_fundamental_fuchsian {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (hB : IsFuchsian B) :
    ∃ V : Matrix (Fin N) (Fin N) HahnSeries.NilssonRing,
      Matrix.det V ≠ 0 ∧
      V.map HahnSeries.eulerDerivNilsson = B.map HahnSeries.laurentToNilsson * V := by
  obtain ⟨P₁, B', hP₁, hB', hEq₁, hnr⟩ := exists_fuchsian_nonresonant_gauge B hB
  obtain ⟨P₂, hP₂, hEq₂⟩ := exists_constant_gauge_of_nonresonant B' hB' hnr
  let P := P₂ * P₁; have hP_unit : IsUnit P := hP₂.mul hP₁
  let B₀ := B'.map (·.coeff 0)
  let B₀_L : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := B'.map (fun f ↦ HahnSeries.C (f.coeff 0))
  have hEq := gaugeEquiv_trans hEq₁ hEq₂
  obtain ⟨W, hW_det, hW_eq⟩ := exists_fundamental_const_euler B₀
  have hPPinv := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
  have hPinvP := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
  have hPinv_deriv : P⁻¹.map eulerDerivLaurent = B * P⁻¹ - P⁻¹ * B₀_L := by
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) ↦
      M.map eulerDerivLaurent) hPPinv
    rw [map_eulerDerivLaurent_mul, map_eulerDerivLaurent_one] at h0
    calc P⁻¹.map eulerDerivLaurent
        = P⁻¹ * (P * P⁻¹.map eulerDerivLaurent) := by
            rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
      _ = -(P⁻¹ * ((B₀_L * P - P * B) * P⁻¹)) := by
            rw [eq_neg_of_add_eq_zero_right h0, eq_sub_of_add_eq hEq, Matrix.mul_neg]
      _ = -(P⁻¹ * (B₀_L * (P * P⁻¹) - P * (B * P⁻¹))) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc B₀_L P P⁻¹, Matrix.mul_assoc P B P⁻¹]
      _ = -(P⁻¹ * B₀_L - (P⁻¹ * P) * (B * P⁻¹)) := by
            rw [hPPinv, Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc]
      _ = B * P⁻¹ - P⁻¹ * B₀_L := by rw [hPinvP, Matrix.one_mul, neg_sub]
  let φ : LaurentSeries ℂ →+* HahnSeries.NilssonRing := HahnSeries.laurentToNilsson.toRingHom
  let V := φ.mapMatrix P⁻¹ * W
  have hdetV : Matrix.det V ≠ 0 := by
    rw [Matrix.det_mul, ← RingHom.map_det φ P⁻¹]
    have hdetPinv : Matrix.det P⁻¹ ≠ 0 :=
      right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hPPinv, Matrix.det_one])
    exact mul_ne_zero
      (fun h ↦ hdetPinv (HahnSeries.laurentToNilsson_injective (h.trans (map_zero _).symm))) hW_det
  refine ⟨V, hdetV, ?_⟩
  have hB0_map : φ.mapMatrix B₀_L = B₀.map (fun c ↦ Polynomial.C (HahnSeries.C c)) :=
    Matrix.ext fun i j ↦ by simp [B₀_L, B₀, φ, HahnSeries.C_apply]
  have hPinv_map_deriv : (φ.mapMatrix P⁻¹).map HahnSeries.eulerDerivNilsson =
      φ.mapMatrix B * φ.mapMatrix P⁻¹ - φ.mapMatrix P⁻¹ * φ.mapMatrix B₀_L := by
    rw [show (φ.mapMatrix P⁻¹).map HahnSeries.eulerDerivNilsson =
          φ.mapMatrix (P⁻¹.map eulerDerivLaurent) from
        Matrix.ext fun i j ↦ laurentToNilsson_eulerDerivLaurent (P⁻¹ i j),
      hPinv_deriv, map_sub, map_mul, map_mul]
  rw [show V = φ.mapMatrix P⁻¹ * W from rfl, map_eulerDerivNilsson_mul, hPinv_map_deriv, hW_eq,
    ← hB0_map, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, sub_add_cancel]; rfl

/-! ### 5. Sibuya–Wasow block-diagonal splitting lemma -/

/-- **Sibuya–Wasow Splitting Lemma**: for an irregular singular Euler system `θ Y = B Y` of pole
order at most `r ≥ 1` whose leading matrix `B_{-r}` has characteristic polynomial `p₁ * p₂` with
monic coprime factors, a formal gauge transformation `P` decouples it into blocks of sizes
`p₁.natDegree` and `p₂.natDegree`. -/
theorem exists_splitting_gauge_of_coprime_charpoly {N r : ℕ} (hr : 1 ≤ r)
    (B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
    (hord : ∀ i j, (-(r : ℤ) : WithTop ℤ) ≤ (B i j).orderTop)
    {p₁ p₂ : Polynomial ℂ} (hp₁ : p₁.Monic) (hp₂ : p₂.Monic) (hcop : IsCoprime p₁ p₂)
    (hchar : (B.map (fun f ↦ f.coeff (-(r : ℤ)))).charpoly = p₁ * p₂) :
    ∃ (e : Fin p₁.natDegree ⊕ Fin p₂.natDegree ≃ Fin N)
      (P : Matrix (Fin N) (Fin N) (LaurentSeries ℂ))
      (B₁ : Matrix (Fin p₁.natDegree) (Fin p₁.natDegree) (LaurentSeries ℂ))
      (B₂ : Matrix (Fin p₂.natDegree) (Fin p₂.natDegree) (LaurentSeries ℂ)),
      IsUnit P ∧
      P.map eulerDerivLaurent + P * B = (Matrix.fromBlocks B₁ 0 0 B₂).reindex e e * P := by
  classical
  set d₁ := p₁.natDegree; set d₂ := p₂.natDegree; let ι := Fin d₁ ⊕ Fin d₂
  set Blead := B.map (fun f ↦ f.coeff (-(r : ℤ)))
  obtain ⟨e, Q, M₁, M₂, hQ_unit, hQ_conj, hM₁_ch, hM₂_ch⟩ :=
    exists_conj_blockDiag_of_coprime_charpoly Blead hchar hcop hp₁ hp₂
  have hcopM : IsCoprime M₁.charpoly M₂.charpoly := by rwa [hM₁_ch, hM₂_ch]
  let cL : ℂ →+* LaurentSeries ℂ := HahnSeries.C
  let Q_L := cL.mapMatrix Q; let Qinv_L := cL.mapMatrix Q⁻¹
  obtain ⟨_, hQL_mul', hQL_unit⟩ := map_C_laurent_inv hQ_unit
  let B' : Matrix ι ι (LaurentSeries ℂ) := (Q_L * B * Qinv_L).reindex e.symm e.symm
  let tr : LaurentSeries ℂ := HahnSeries.single (r : ℤ) (1 : ℂ)
  let tnr : LaurentSeries ℂ := HahnSeries.single (-(r : ℤ)) (1 : ℂ)
  have htr_mul : tnr * tr = 1 := by
    simp [tr, tnr, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  let Bps : Matrix ι ι (LaurentSeries ℂ) := tr • B'
  have hord' : ∀ i j, (((-(r : ℤ) : ℤ) : WithTop ℤ)) ≤ (B i j).orderTop := fun i j ↦ hord i j
  have hBps_ord : ∀ i j, (0 : WithTop ℤ) ≤ (Bps i j).orderTop := fun i j ↦
    zero_le_orderTop_iff.mpr fun k hk ↦ by
      simp only [Bps, Matrix.smul_apply, smul_eq_mul, tr, HahnSeries.coeff_single_mul, one_mul,
        B', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, coeff_sum_laurent]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Finset.sum_mul, coeff_sum_laurent]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [Q_L, Qinv_L, RingHom.mapMatrix_apply, Matrix.map_apply, cL, HahnSeries.C_apply,
        mul_assoc, HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_mul_single]
      have hlt : ((k - (r : ℤ) : ℤ) : WithTop ℤ) < (B m l).orderTop :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hord' m l)
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, zero_mul, mul_zero]
  have hBps_c0 : Bps.map (·.coeff 0) = Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext i j
    simp only [Bps, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, tr,
      HahnSeries.coeff_single_mul, one_mul, zero_sub, B', Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, coeff_sum_laurent]
    have hterm : ∀ l : Fin N,
        ((∑ m : Fin N, Q_L (e i) m * B m l) * Qinv_L l (e j)).coeff (-(r : ℤ)) =
          (∑ m : Fin N, Q (e i) m * Blead m l) * Q⁻¹ l (e j) := fun l ↦ by
      rw [Finset.sum_mul, coeff_sum_laurent, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp [Q_L, Qinv_L, cL, Blead, HahnSeries.C_apply, mul_assoc, HahnSeries.coeff_mul_single]
    simp_rw [Equiv.symm_symm, hterm]
    rw [show ∑ l, (∑ m, Q (e i) m * Blead m l) * Q⁻¹ l (e j) = (Q * Blead * Q⁻¹) (e i) (e j) by
        simp [Matrix.mul_apply], hQ_conj, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit), Matrix.mul_one,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_apply_apply]
  let Bseq : ℕ → Matrix ι ι ℂ := fun m ↦ Bps.map (fun f ↦ f.coeff (m : ℤ))
  let sylv₁₂ := Equiv.ofBijective _ (sylvester_bijective_of_coprime_charpoly M₁ M₂ hcopM)
  let sylv₂₁ := Equiv.ofBijective _ (sylvester_bijective_of_coprime_charpoly M₂ M₁ hcopM.symm)
  let stepRD : (n : ℕ) → ((k : ℕ) → k < n → Matrix ι ι ℂ × Matrix ι ι ℂ) →
      Matrix ι ι ℂ × Matrix ι ι ℂ
    | 0, _ => (1, Matrix.fromBlocks M₁ 0 0 M₂)
    | m + 1, rec =>
      let K : Matrix ι ι ℂ :=
        (if h : r ≤ m + 1 then (((m + 1 - r : ℕ) : ℂ) • (rec (m + 1 - r) (by omega)).1) else 0) +
        (∑ k ∈ Finset.range (m + 1),
          (if hk : k < m + 1 then (rec k hk).1 else 0) * Bseq (m + 1 - k)) -
        (∑ k ∈ Finset.Ico 1 (m + 1),
          (if hk : k < m + 1 then (rec k hk).2 else 0) *
            (if hk' : m + 1 - k < m + 1 then (rec (m + 1 - k) hk').1 else 0))
      (Matrix.fromBlocks 0 (sylv₁₂.symm K.toBlocks₁₂) (sylv₂₁.symm K.toBlocks₂₁) 0,
       Matrix.fromBlocks K.toBlocks₁₁ 0 0 K.toBlocks₂₂)
  let RD := WellFounded.fix Nat.lt_wfRel.wf stepRD
  let Rseq := fun n ↦ (RD n).1; let Dseq := fun n ↦ (RD n).2
  have hRD0 : RD 0 = (1, Matrix.fromBlocks M₁ 0 0 M₂) := WellFounded.fix_eq Nat.lt_wfRel.wf stepRD 0
  have hR0 : Rseq 0 = 1 := congrArg Prod.fst hRD0
  have hD0 : Dseq 0 = Matrix.fromBlocks M₁ 0 0 M₂ := congrArg Prod.snd hRD0
  have hD_diag : ∀ n : ℕ, (Dseq n).toBlocks₁₂ = 0 ∧ (Dseq n).toBlocks₂₁ = 0 := fun n ↦ by
    cases n with
    | zero => rw [hD0]; simp
    | succ m =>
      change (WellFounded.fix Nat.lt_wfRel.wf stepRD (m + 1)).2.toBlocks₁₂ = 0 ∧
        (WellFounded.fix Nat.lt_wfRel.wf stepRD (m + 1)).2.toBlocks₂₁ = 0
      rw [WellFounded.fix_eq Nat.lt_wfRel.wf stepRD (m + 1)]; simp [stepRD]
  have hRD_eq : ∀ m : ℕ,
      (if r ≤ m + 1 then (((m + 1 - r : ℕ) : ℂ) • Rseq (m + 1 - r)) else 0) +
        (∑ k ∈ Finset.range (m + 1), Rseq k * Bseq (m + 1 - k)) + Rseq (m + 1) * Bseq 0 =
      Dseq 0 * Rseq (m + 1) +
        (∑ k ∈ Finset.Ico 1 (m + 1), Dseq k * Rseq (m + 1 - k)) + Dseq (m + 1) := fun m ↦ by
    let K : Matrix ι ι ℂ :=
      (if r ≤ m + 1 then (((m + 1 - r : ℕ) : ℂ) • Rseq (m + 1 - r)) else 0) +
      (∑ k ∈ Finset.range (m + 1), Rseq k * Bseq (m + 1 - k)) -
      (∑ k ∈ Finset.Ico 1 (m + 1), Dseq k * Rseq (m + 1 - k))
    have hstep : RD (m + 1) =
        (Matrix.fromBlocks 0 (sylv₁₂.symm K.toBlocks₁₂) (sylv₂₁.symm K.toBlocks₂₁) 0,
         Matrix.fromBlocks K.toBlocks₁₁ 0 0 K.toBlocks₂₂) := by
      rw [show RD (m + 1) = _ from WellFounded.fix_eq Nat.lt_wfRel.wf stepRD (m + 1)]
      dsimp only [stepRD]
      have hK_eq :
          (if h : r ≤ m + 1 then (((m + 1 - r : ℕ) : ℂ) • (RD (m + 1 - r)).1) else 0) +
          (∑ k ∈ Finset.range (m + 1),
            (if hk : k < m + 1 then (RD k).1 else 0) * Bseq (m + 1 - k)) -
          (∑ k ∈ Finset.Ico 1 (m + 1),
            (if hk : k < m + 1 then (RD k).2 else 0) *
              (if hk' : m + 1 - k < m + 1 then (RD (m + 1 - k)).1 else 0)) = K := by
        dsimp only [K, Rseq, Dseq]
        have h1 : ∑ k ∈ Finset.range (m + 1),
            (if hk : k < m + 1 then (RD k).1 else 0) * Bseq (m + 1 - k) =
            ∑ k ∈ Finset.range (m + 1), (RD k).1 * Bseq (m + 1 - k) :=
          Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceDIte]
        have h2 : ∑ k ∈ Finset.Ico 1 (m + 1),
            (if hk : k < m + 1 then (RD k).2 else 0) *
              (if hk' : m + 1 - k < m + 1 then (RD (m + 1 - k)).1 else 0) =
            ∑ k ∈ Finset.Ico 1 (m + 1), (RD k).2 * (RD (m + 1 - k)).1 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk1 := (Finset.mem_Ico.mp hk).1; have hk2 := (Finset.mem_Ico.mp hk).2
            simp only [hk2, show m + 1 - k < m + 1 by omega, ↓reduceDIte]
        rw [h1, h2]; by_cases hrm : r ≤ m + 1 <;> simp [hrm]
      exact congrArg (fun M : Matrix ι ι ℂ ↦
        (Matrix.fromBlocks 0 (sylv₁₂.symm M.toBlocks₁₂) (sylv₂₁.symm M.toBlocks₂₁) 0,
         Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂)) hK_eq
    have hcomm : Dseq 0 * Rseq (m + 1) - Rseq (m + 1) * Bseq 0 + Dseq (m + 1) = K := by
      rw [hD0, show Bseq 0 = Matrix.fromBlocks M₁ 0 0 M₂ from hBps_c0,
        show Rseq (m + 1) = _ from congrArg Prod.fst hstep,
        show Dseq (m + 1) = _ from congrArg Prod.snd hstep,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, ← sub_eq_add_neg]
      have h12 : M₁ * sylv₁₂.symm K.toBlocks₁₂ - sylv₁₂.symm K.toBlocks₁₂ * M₂ = K.toBlocks₁₂ :=
        sylv₁₂.apply_symm_apply K.toBlocks₁₂
      have h21 : M₂ * sylv₂₁.symm K.toBlocks₂₁ - sylv₂₁.symm K.toBlocks₂₁ * M₁ = K.toBlocks₂₁ :=
        sylv₂₁.apply_symm_apply K.toBlocks₂₁
      rw [h12, h21, Matrix.fromBlocks_toBlocks]
    ext i j; have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hcomm
    simp only [K, Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linear_combination -hij
  let R := ofPSMatrix Rseq; let Dps := ofPSMatrix Dseq
  have hR_ord : ∀ i j, (0 : WithTop ℤ) ≤ (R i j).orderTop := orderTop_ofPSMatrix_ge_zero Rseq
  have hDps_ord : ∀ i j, (0 : WithTop ℤ) ≤ (Dps i j).orderTop := orderTop_ofPSMatrix_ge_zero Dseq
  have hR_c : ∀ i j (n : ℕ), (R i j).coeff (n : ℤ) = Rseq n i j := coeff_ofPSMatrix_natCast Rseq
  have hD_c : ∀ i j (n : ℕ), (Dps i j).coeff (n : ℤ) = Dseq n i j := coeff_ofPSMatrix_natCast Dseq
  have hR_unit : IsUnit R := isUnit_of_coeff_zero_isUnit_gen hR_ord (by
    have hc0 : R.map (·.coeff 0) = 1 := by ext i j; simpa [hR0] using hR_c i j 0
    rw [hc0]; exact isUnit_one)
  have hmain_ps : tr • R.map eulerDerivLaurent + R * Bps = Dps * R := by
    ext i j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
      smul_eq_mul, HahnSeries.coeff_add, coeff_sum_laurent, tr, HahnSeries.coeff_single_mul,
      one_mul, coeff_eulerDerivLaurent]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      have hLHS_mul : ∑ l : ι, (R i l * Bps l j).coeff (k : ℤ) =
          ∑ n ∈ Finset.range (k + 1), (Rseq n * Bseq (k - n)) i j := by
        simp_rw [coeff_mul_natCast_of_zero_le_orderTop (hR_ord i _) (hBps_ord _ j), hR_c]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by simp [Matrix.mul_apply, Bseq]
      have hRHS_mul : ∑ l : ι, (Dps i l * R l j).coeff (k : ℤ) =
          ∑ n ∈ Finset.range (k + 1), (Dseq n * Rseq (k - n)) i j := by
        simp_rw [coeff_mul_natCast_of_zero_le_orderTop (hDps_ord i _) (hR_ord _ j), hD_c, hR_c]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by simp [Matrix.mul_apply]
      rw [hLHS_mul, hRHS_mul]
      cases k with
      | zero =>
        rw [Nat.cast_zero, zero_le_orderTop_iff.mp (hR_ord i j) _ (by omega : (0 : ℤ) - r < 0),
          mul_zero, zero_add]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hR0, hD0,
          Matrix.one_mul, Matrix.mul_one]
        exact congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hBps_c0
      | succ m =>
        have hderiv : ((((m + 1 : ℕ) : ℤ) - (r : ℤ) : ℤ) : ℂ) *
              (R i j).coeff (((m + 1 : ℕ) : ℤ) - (r : ℤ)) =
            (if r ≤ m + 1 then (((m + 1 - r : ℕ) : ℂ) • Rseq (m + 1 - r)) else 0) i j := by
          by_cases hrm : r ≤ m + 1
          · rw [show (((m + 1 : ℕ) : ℤ) - (r : ℤ)) = ((m + 1 - r : ℕ) : ℤ) by omega, hR_c]
            simp [hrm]
          · rw [zero_le_orderTop_iff.mp (hR_ord i j) _
              (by omega : (((m + 1 : ℕ) : ℤ) - (r : ℤ)) < 0), mul_zero]; simp [hrm]
        rw [hderiv, Finset.sum_range_succ (fun n ↦ (Rseq n * Bseq (m + 1 - n)) i j), Nat.sub_self,
          Finset.sum_range_succ (fun n ↦ (Dseq n * Rseq (m + 1 - n)) i j), Nat.sub_self, hR0,
          Matrix.mul_one]
        conv_rhs =>
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), Nat.sub_zero]
        have h := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) (hRD_eq m)
        simp only [Matrix.add_apply, Matrix.sum_apply] at h; linear_combination h
    · push Not at hk
      rw [zero_le_orderTop_iff.mp (hR_ord i j) _ (by omega : k - (r : ℤ) < 0), mul_zero, zero_add,
        Finset.sum_eq_zero fun l _ ↦
          zero_le_orderTop_iff.mp (zero_le_orderTop_mul (hR_ord i l) (hBps_ord l j)) k hk,
        Finset.sum_eq_zero fun l _ ↦
          zero_le_orderTop_iff.mp (zero_le_orderTop_mul (hDps_ord i l) (hR_ord l j)) k hk]
  let D : Matrix ι ι (LaurentSeries ℂ) := tnr • Dps
  have hmain : R.map eulerDerivLaurent + R * B' = D * R := by
    have h := congrArg (tnr • ·) hmain_ps
    simp only [smul_add, smul_smul, htr_mul, one_smul] at h
    simpa [Bps, D, Matrix.mul_smul, Matrix.smul_mul, smul_smul, htr_mul] using h
  have hD_blocks : D = Matrix.fromBlocks D.toBlocks₁₁ 0 0 D.toBlocks₂₂ := by
    have hzero : ∀ (i j : ι), (∀ n : ℕ, Dseq n i j = 0) → D i j = 0 := fun i j h0 ↦ by
      ext k
      simp only [D, Matrix.smul_apply, smul_eq_mul, tnr, HahnSeries.coeff_single_mul, one_mul,
        HahnSeries.coeff_zero]
      by_cases hk : 0 ≤ k - -(r : ℤ)
      · lift (k - -(r : ℤ)) to ℕ using hk with n hn; rw [hD_c, h0 n]
      · push Not at hk; exact zero_le_orderTop_iff.mp (hDps_ord i j) _ hk
    have h12 : D.toBlocks₁₂ = 0 := Matrix.ext fun a b ↦
      hzero (Sum.inl a) (Sum.inr b) fun n ↦ congrArg (fun M ↦ M a b) (hD_diag n).1
    have h21 : D.toBlocks₂₁ = 0 := Matrix.ext fun a b ↦
      hzero (Sum.inr a) (Sum.inl b) fun n ↦ congrArg (fun M ↦ M a b) (hD_diag n).2
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks D]
    rw [h12, h21]
  have hRre_unit : IsUnit (R.reindex e e) := by
    rcases isUnit_iff_exists.mp hR_unit with ⟨Rinv, h1, h2⟩
    exact isUnit_iff_exists.mpr ⟨Rinv.reindex e e,
      by rw [← reindex_mul, h1, reindex_one], by rw [← reindex_mul, h2, reindex_one]⟩
  refine ⟨e, R.reindex e e * Q_L, D.toBlocks₁₁, D.toBlocks₂₂, hRre_unit.mul hQL_unit, ?_⟩
  rw [← hD_blocks]
  have hQ_gauge : Q_L.map eulerDerivLaurent + Q_L * B = (B'.reindex e e) * Q_L := by
    have h0 : Q_L.map eulerDerivLaurent = 0 := map_eulerDerivLaurent_C Q
    rw [h0, zero_add, show B'.reindex e e = Q_L * B * Qinv_L by simp [B'],
      Matrix.mul_assoc, hQL_mul', Matrix.mul_one]
  have hR_gauge : (R.reindex e e).map eulerDerivLaurent + R.reindex e e * B'.reindex e e =
      D.reindex e e * R.reindex e e := by
    rw [show (R.reindex e e).map eulerDerivLaurent = (R.map eulerDerivLaurent).reindex e e by
        ext i j; simp, ← reindex_mul, ← reindex_add, hmain, ← reindex_mul]
  exact gaugeEquiv_trans hQ_gauge hR_gauge

end PaperLib.LaurentSeries

end
