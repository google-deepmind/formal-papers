module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Determinant
public import PaperLib.LinearAlgebra.NonnegativeTensor.TraceSum
public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import PaperLib.RingTheory.MvPowerSeries.RowDifferentialLagrange
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Finset.NoncommProd
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Formal Log-Determinants and Morozov–Shakirov Differential Traces

Four algebraic and combinatorial identities proved under standard Lean axioms:
1. Univariate log-det: `coeff d (-logOf (1 - B).det) = ∑ N ∈ Icc 1 d, N⁻¹ * coeff d (tr B^N)`.
2. Multivariate row-scaled log-det: `coeff γ (genericLogDet n K) = L⁻¹ • coeff γ (tr S^L)`.
3. Hypermatrix spectral moments: `A.spectralMoment d = d * coeff d (-logOf (deformResultant F))`.
4. Morozov–Shakirov trace: `(d * k) * morozovShakirovTrace k F d = A.shaoQiHuTraceSum d`,
   with the `n = 1` base case and homogeneous linear-power differential evaluation.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/
public section
open scoped BigOperators PowerSeries
/-! ### Section 1: Univariate Formal Log-Determinant and Trace Power Sums -/
namespace PowerSeries
private lemma derivation_prod {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq ι] (D : Derivation R S S) (s : Finset ι) (f : ι → S) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]; rw [add_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]; ring

private lemma derivation_det {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (D : Derivation R S S) (A : Matrix ι ι S) :
    D A.det = (A.adjugate * A.map D).trace := by
  rw [← Matrix.sum_det_updateCol_eq_trace_adjugate_mul]; simp_rw [Matrix.det_apply]; rw [map_sum]
  calc ∑ σ : Equiv.Perm ι, D ((Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i)
      = ∑ σ : Equiv.Perm ι, ∑ j : ι, (Equiv.Perm.sign σ : ℤ) •
          ((∏ k ∈ Finset.univ.erase j, A (σ k) k) * D (A (σ j) j)) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [map_zsmul, derivation_prod, Finset.smul_sum]
    _ = ∑ j : ι, ∑ σ : Equiv.Perm ι,
          (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, (A.updateCol j fun k ↦ D (A k j)) (σ i) i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        simp only [Matrix.updateCol_self]
        exact congrArg (D (A (σ j) j) * ·) (Finset.prod_congr rfl fun _ hk ↦
          (Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)).symm)

private lemma map_derivation_pow {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (D : Derivation R S S) (B : Matrix ι ι S) :
    ∀ m : ℕ, (B ^ m).map D = ∑ j ∈ Finset.range m, B ^ j * B.map D * B ^ (m - 1 - j)
  | 0 => by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply_ne, hij]
  | m + 1 => by
    have hmul : ∀ A C : Matrix ι ι S, (A * C).map D = A.map D * C + A * C.map D := fun A C ↦ by
      ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
        smul_eq_mul, Finset.sum_add_distrib]
      rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
    rw [pow_succ, hmul, map_derivation_pow D B m, Finset.sum_mul, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjm : j < m := Finset.mem_range.mp hj
    rw [mul_assoc, mul_assoc, ← pow_succ, show m - 1 - j + 1 = m - j by omega, ← mul_assoc]

private lemma derivation_trace_pow_succ {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (D : Derivation R S S) (B : Matrix ι ι S) (N : ℕ) :
    D ((B ^ (N + 1)).trace) = ((N + 1 : ℕ) : S) * (B ^ N * B.map D).trace := by
  rw [show D ((B ^ (N + 1)).trace) =
    ((B ^ (N + 1)).map D).trace by simp [Matrix.trace, Matrix.diag],
    map_derivation_pow, Matrix.trace_sum, Finset.sum_congr rfl fun j hj ↦ by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
        Nat.sub_add_cancel hjN], Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma coeff_pow_eq_zero_of_lt {K ι : Type*} [CommSemiring K]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι (PowerSeries K)}
    (hB : ∀ i j, constantCoeff (B i j) = 0) :
    ∀ {N n : ℕ}, n < N → ∀ i j : ι, coeff n ((B ^ N) i j) = 0
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | N + 1, n, hn, i, j => by
    rw [pow_succ, Matrix.mul_apply, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hB, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hB (by omega : p.1 < N) i k, zero_mul]

private lemma coeff_trace_mul_eq_zero_of_lt {K ι : Type*} [CommSemiring K]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι (PowerSeries K)}
    (hB : ∀ i j, constantCoeff (B i j) = 0) (C : Matrix ι ι (PowerSeries K))
    {N n : ℕ} (hn : n < N) : coeff n ((B ^ N * C).trace) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
      have := Finset.mem_antidiagonal.mp hp
      rw [coeff_pow_eq_zero_of_lt hB (by omega : p.1 < N) i k, zero_mul]

/-- Univariate formal log-determinant equals the trace power sum: for `B : Matrix ι ι K⟦X⟧` with
vanishing constant term and `1 ≤ d`,
`coeff d (-logOf (1 - B).det) = ∑ N ∈ Icc 1 d, (N : K)⁻¹ * coeff d ((B ^ N).trace)`. -/
theorem coeff_neg_logOf_det_one_sub {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (PowerSeries K))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff d (-PowerSeries.logOf (1 - B).det) =
      ∑ N ∈ Finset.Icc 1 d, (N : K)⁻¹ * PowerSeries.coeff d ((B ^ N).trace) := by
  let s : ℕ → K := fun n ↦ -∑ N ∈ Finset.Icc 1 n, (n : K) * (N : K)⁻¹ * coeff n ((B ^ N).trace)
  have hdet1 : constantCoeff (1 - B).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show (1 - B).map (constantCoeff (R := K)) =
      (1 : Matrix ι ι K) by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hB],
      Matrix.det_one]
  have hlog : logOf (1 - B).det = mk fun n ↦ (n : ℚ)⁻¹ • s n := by
    rw [logOf_eq_mk_iff hdet1 s]; ext n
    have hs_eq : ∀ m ≤ n, s (m + 1) =
        -coeff m (((∑ j ∈ Finset.range (n + 1), B ^ j) * B.map (d⁄dX)).trace) := fun m hmn ↦ by
      have hterm : ∀ N ∈ Finset.Icc 1 (m + 1),
          ((m + 1 : ℕ) : K) * (N : K)⁻¹ * coeff (m + 1) ((B ^ N).trace) =
            coeff m ((B ^ (N - 1) * B.map (d⁄dX)).trace) := fun N hN ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hN).1
        have hder := congrArg (coeff m) (derivation_trace_pow_succ (d⁄dX) B j)
        rw [coeff_derivative, show ((j + 1 : ℕ) : PowerSeries K) = C ((j + 1 : ℕ) : K) from
          (map_natCast C (j + 1)).symm, coeff_C_mul] at hder
        have h1 : ((m + 1 : ℕ) : K) * ((j + 1 : ℕ) : K)⁻¹ * coeff (m + 1) ((B ^ (j + 1)).trace) =
            ((j + 1 : ℕ) : K)⁻¹ * (coeff (m + 1) ((B ^ (j + 1)).trace) * ((m : K) + 1)) := by
          push_cast; ring
        rw [h1, hder, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)),
          Nat.add_sub_cancel]
      have hreindex : ∑ N ∈ Finset.Icc 1 (m + 1), coeff m ((B ^ (N - 1) * B.map (d⁄dX)).trace) =
          ∑ j ∈ Finset.range (m + 1), coeff m ((B ^ j * B.map (d⁄dX)).trace) :=
        Finset.sum_nbij (· - 1) (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; simp; omega)
          (fun _ ha _ hb hab ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
              Nat.add_sub_cancel j 1⟩)
          (fun _ _ ↦ rfl)
      rw [show s (m + 1) = -∑ N ∈ Finset.Icc 1 (m + 1),
            ((m + 1 : ℕ) : K) * (N : K)⁻¹ * coeff (m + 1) ((B ^ N).trace) from rfl,
        Finset.sum_congr rfl hterm, hreindex, Finset.sum_mul, Matrix.trace_sum, map_sum]
      exact congrArg Neg.neg (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn))
        fun j _ hj ↦ coeff_trace_mul_eq_zero_of_lt hB (B.map (d⁄dX))
          (by rw [Finset.mem_range] at hj; omega))
    let G : Matrix ι ι (PowerSeries K) := ∑ j ∈ Finset.range (n + 1), B ^ j
    have hmul_lhs : coeff n ((mk fun m ↦ s (m + 1)) * (1 - B).det) =
        coeff n (-(G * B.map (d⁄dX)).trace * (1 - B).det) := by
      rw [coeff_mul, coeff_mul]; exact Finset.sum_congr rfl fun p hp ↦ by
        have := Finset.mem_antidiagonal.mp hp; rw [coeff_mk, hs_eq p.1 (by omega), map_neg]
    have htelescope : (1 - B) * G = 1 - B ^ (n + 1) := by
      dsimp only [G]
      rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ (pow_succ' B j).symm,
        Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]; abel
    have hadj : (1 - B).det • G = (1 - B).adjugate - (1 - B).adjugate * B ^ (n + 1) := by
      have h1 := congrArg ((1 - B).adjugate * ·) htelescope
      rwa [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, mul_sub,
        mul_one] at h1
    have htrace_eq : -(G * B.map (d⁄dX)).trace * (1 - B).det =
        -((1 - B).adjugate * B.map (d⁄dX)).trace +
          ((1 - B).adjugate * B ^ (n + 1) * B.map (d⁄dX)).trace := by
      rw [show -(G * B.map (d⁄dX)).trace * (1 - B).det = -(((1 - B).det • G) * B.map (d⁄dX)).trace
        by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring, hadj, sub_mul,
        Matrix.trace_sub]; ring
    have hrem : coeff n (((1 - B).adjugate * B ^ (n + 1) * B.map (d⁄dX)).trace) = 0 := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      simpa [Matrix.mul_assoc] using
        coeff_trace_mul_eq_zero_of_lt hB (B.map (d⁄dX) * (1 - B).adjugate) (Nat.lt_succ_self n)
    have hmap : (1 - B).map (d⁄dX) = -B.map (d⁄dX) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply_ne, hij]
    rw [hmul_lhs, htrace_eq, map_add, hrem, add_zero,
      show d⁄dX (1 - B).det = -((1 - B).adjugate * B.map (d⁄dX)).trace by
        rw [derivation_det (PowerSeries.derivative (R := K)) (1 - B), hmap, Matrix.mul_neg,
          Matrix.trace_neg]]
  rw [hlog, map_neg, coeff_mk, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  simp only [s, mul_neg, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

/-- Specialization of `coeff_neg_logOf_det_one_sub` to `B = X • M`: for `1 ≤ d`,
`coeff d (-logOf (1 - X • M).det) = ∑ N ∈ Icc 1 d, (N : K)⁻¹ * coeff (d - N) ((M ^ N).trace)`. -/
theorem coeff_neg_logOf_det_one_sub_X_smul {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (PowerSeries K)) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff d (-PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries K) • M).det) =
      ∑ N ∈ Finset.Icc 1 d, (N : K)⁻¹ * PowerSeries.coeff (d - N) ((M ^ N).trace) := by
  rw [coeff_neg_logOf_det_one_sub ((X : PowerSeries K) • M) (fun _ _ ↦ by simp) hd]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, coeff_X_pow_mul']; simp [(Finset.mem_Icc.mp hN).2]

end PowerSeries
/-! ### Section 2: Hypermatrix Forms, Deformed Resultants, and Spectral Moments -/
namespace Hypermatrix
private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hx _ => simp [Finset.sum_insert hx]

private lemma prod_X_eq_monomial_sum_single {σ R : Type*} [CommSemiring R] :
    ∀ {k : ℕ} (α : Fin k → σ), (∏ t : Fin k, (MvPolynomial.X (α t) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ t : Fin k, Finsupp.single (α t) 1) 1
  | 0, _ => by simp
  | k + 1, α => by
    rw [Fin.prod_univ_succ, prod_X_eq_monomial_sum_single (fun t ↦ α t.succ), MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, Fin.sum_univ_succ]

/-- Homogeneous degree-`k` polynomial system associated to an order-`(k + 1)` hypermatrix `A` on
`Fin n`: `(hypermatrixForm A i)(x) = ∑_{α : Fin k → Fin n} A(i, α) ∏ t, x_{α(t)}`. -/
noncomputable def hypermatrixForm {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (k + 1) (Fin n) R) : Fin n → MvPolynomial (Fin n) R :=
  fun i ↦ ∑ α : Fin k → Fin n,
    MvPolynomial.C (A (Fin.cons i α)) * ∏ t : Fin k, MvPolynomial.X (α t)

/-- Definitional unfolding of `Hypermatrix.hypermatrixForm`. -/
theorem hypermatrixForm_def {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (k + 1) (Fin n) R) :
    hypermatrixForm A = fun i ↦ ∑ α : Fin k → Fin n,
      MvPolynomial.C (A (Fin.cons i α)) * ∏ t : Fin k, MvPolynomial.X (α t) := by rfl

private lemma hypermatrixForm_eq_sum_monomial {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (k + 1) (Fin n) R) (i : Fin n) :
    hypermatrixForm A i = ∑ α : Fin k → Fin n,
      MvPolynomial.monomial (∑ t : Fin k, Finsupp.single (α t) 1) (A (Fin.cons i α)) := by
  rw [hypermatrixForm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [prod_X_eq_monomial_sum_single, MvPolynomial.C_mul_monomial, mul_one]

/-- Every component of `hypermatrixForm A` is homogeneous of degree `k`. -/
theorem isHomogeneous_hypermatrixForm {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (k + 1) (Fin n) R) (i : Fin n) : (hypermatrixForm A i).IsHomogeneous k := by
  rw [hypermatrixForm_eq_sum_monomial]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦
    MvPolynomial.isHomogeneous_monomial _ (by rw [map_sum]; simp)

/-- Evaluating `hypermatrixForm A i` at `x` recovers the contraction `contract A x i`. -/
theorem eval_hypermatrixForm {n k : ℕ} {R : Type*} [CommSemiring R]
    (A : Hypermatrix (k + 1) (Fin n) R) (x : Fin n → R) (i : Fin n) :
    MvPolynomial.eval x (hypermatrixForm A i) = contract A x i := by
  simp [hypermatrixForm_def, contract_apply_succ]

private lemma hypermatrixForm_unitTensor {n k : ℕ} {R : Type*} [CommSemiring R] (i : Fin n) :
    hypermatrixForm (unitTensor (k + 1) (Fin n) : Hypermatrix (k + 1) (Fin n) R) i =
      (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k := by
  rw [hypermatrixForm_def]; dsimp only
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ i)
    (fun α _ hα ↦ by
      obtain ⟨t, ht⟩ : ∃ t : Fin k, α t ≠ i := by by_contra! hall; exact hα (funext hall)
      rw [unitTensor_def, diagonalTensor_apply_of_ne (fun _ ↦ (1 : R)) (j := t.succ) (k := 0)
        (by simpa using ht), map_zero, zero_mul])
    (fun habs ↦ absurd (Finset.mem_univ _) habs),
    show (Fin.cons i (fun _ : Fin k ↦ i) : Fin (k + 1) → Fin n) = fun _ ↦ i from
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
    unitTensor_def, diagonalTensor_const (Nat.succ_pos k)]; simp

private lemma hypermatrixForm_smul {n k : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A : Hypermatrix (k + 1) (Fin n) R) (i : Fin n) :
    hypermatrixForm (c • A) i = MvPolynomial.C c * hypermatrixForm A i := by
  simp only [hypermatrixForm_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- The hypermatrix determinant of `A : Hypermatrix (k + 1) (Fin n) ℂ` coincides with the Macaulay
multivariate resultant of its homogeneous form system `hypermatrixForm A`. -/
theorem det_eq_multivariateResultant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (A : Hypermatrix (k + 1) (Fin n) ℂ) :
    A.det = PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
      (hypermatrixForm A) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Q : MvPolynomial (Fin (k + 1) → Fin n) ℂ :=
    PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
      (hypermatrixForm fun idx ↦
        (MvPolynomial.X idx : MvPolynomial (Fin (k + 1) → Fin n) ℂ))
  have hevalQ : ∀ B : Hypermatrix (k + 1) (Fin n) ℂ, MvPolynomial.eval B Q =
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
        (hypermatrixForm B) :=
    fun _ ↦ by
      dsimp only [Q]; rw [PaperLib.MvPolynomial.map_multivariateResultant]
      congr 1; funext _; simp [hypermatrixForm_def, map_sum, map_mul, map_prod]
  let D : ℕ := n * k ^ (n - 1)
  have hQ_smul : ∀ (c : ℂ) (B : Hypermatrix (k + 1) (Fin n) ℂ),
      MvPolynomial.eval (c • B) Q = c ^ D * MvPolynomial.eval B Q := fun c B ↦ by
    rw [hevalQ, hevalQ, show hypermatrixForm (c • B) = fun i ↦ MvPolynomial.C c *
      hypermatrixForm B i from funext (hypermatrixForm_smul c B),
      PaperLib.MvPolynomial.multivariateResultant_smul]
    congr 1; simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (k ^ (n - 1)) n]; rfl
  have hprime := prime_detPoly (V := Fin n) (m := k + 1) (by omega)
  have hrad : Q ∈ (Ideal.span ({detPoly (k + 1) (Fin n)} :
      Set (MvPolynomial (Fin (k + 1) → Fin n) ℂ))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro B hB; rw [MvPolynomial.mem_zeroLocus_iff] at hB
    obtain ⟨x, hx, hcon⟩ := (det_eq_zero_iff (by omega) B).mp (by
      simpa [det_def, MvPolynomial.aeval_eq_eval] using
        hB (detPoly (k + 1) (Fin n)) (Ideal.subset_span rfl) :
        Hypermatrix.det (m := k + 1) (V := Fin n) B = 0)
    rw [MvPolynomial.aeval_eq_eval, hevalQ,
      PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn
        (fun _ ↦ hk) (isHomogeneous_hypermatrixForm B)]
    exact ⟨x, hx, fun i ↦ by rw [eval_hypermatrixForm]; exact congrFun hcon i⟩
  obtain ⟨_, ha⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨R, hQR⟩ := hprime.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp ha)
  have hR_const : detPoly (k + 1) (Fin n) * (R - MvPolynomial.C (MvPolynomial.eval 0 R)) = 0 := by
    refine MvPolynomial.funext fun (B : Hypermatrix (k + 1) (Fin n) ℂ) ↦ ?_
    rw [map_mul, map_sub, MvPolynomial.eval_C, map_zero, ← det_def]
    by_cases hB : B.det = 0
    · rw [hB, zero_mul]
    · let p : Polynomial ℂ := MvPolynomial.aeval (fun idx ↦ Polynomial.C (B idx) * Polynomial.X) R
      have hp_eval : ∀ t : ℂ, p.eval t = MvPolynomial.eval (t • B) R := fun t ↦ by
        change (Polynomial.evalRingHom t) ((MvPolynomial.aeval _).toRingHom R) = _
        rw [← RingHom.comp_apply]
        exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun _ ↦ by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul,
            mul_comm]) R
      have hpeq : p = Polynomial.C (MvPolynomial.eval B R) := by
        by_contra hne
        refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))) (Set.Finite.subset
          (Finset.finite_toSet (p - Polynomial.C (MvPolynomial.eval B R)).roots.toFinset)
          fun t ht ↦ ?_)
        have ht0 : t ≠ 0 := by simpa using ht
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
          Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hp_eval, sub_eq_zero]
        have h1 := congrArg (MvPolynomial.eval (t • B)) hQR
        have h2 := congrArg (MvPolynomial.eval B) hQR
        rw [hQ_smul, map_mul, ← det_def, det_smul (by omega)] at h1
        rw [map_mul, ← det_def] at h2; simp only [Fintype.card_fin, Nat.add_sub_cancel] at h1
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero D ht0) hB) (by rw [← h1, h2]; ring)
      have h0 := congrArg (Polynomial.eval 0) hpeq
      rw [hp_eval, zero_smul, Polynomial.eval_C] at h0; rw [h0, sub_self, mul_zero]
  have hR_C : R = MvPolynomial.C (MvPolynomial.eval 0 R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hR_const).resolve_left hprime.ne_zero)
  have hc1 : MvPolynomial.eval 0 R = 1 := by
    let U : Hypermatrix (k + 1) (Fin n) ℂ := unitTensor (k + 1) (Fin n)
    have h1 := congrArg (MvPolynomial.eval U) hQR
    rw [hevalQ, show hypermatrixForm U = fun i : Fin n ↦
      (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ k from funext hypermatrixForm_unitTensor,
      PaperLib.MvPolynomial.multivariateResultant_X_pow, hR_C, map_mul, MvPolynomial.eval_C,
      ← det_def, det_unitTensor (V := Fin n) (m := k + 1) (by omega), one_mul] at h1
    exact h1.symm
  rw [det_def, show detPoly (k + 1) (Fin n) = Q by rw [hQR, hR_C, hc1, map_one, mul_one], hevalQ]

/-- Deformed Macaulay resultant power series `Res(x_0^k - t F_0, …, x_{n-1}^k - t F_{n-1}) ∈ R⟦t⟧`
for a family `F : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def deformResultant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) : PowerSeries R :=
  PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
    fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (PowerSeries R)) ^ k -
      MvPolynomial.C PowerSeries.X * MvPolynomial.map PowerSeries.C (F i)

/-- Definitional unfolding of `Hypermatrix.deformResultant`. -/
theorem deformResultant_def {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) :
    deformResultant hn hk F =
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
        fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (PowerSeries R)) ^ k -
          MvPolynomial.C PowerSeries.X * MvPolynomial.map PowerSeries.C (F i) := by rfl

/-- The constant term of `deformResultant hn hk F` is `1`. -/
theorem constantCoeff_deformResultant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) :
    PowerSeries.constantCoeff (deformResultant hn hk F) = 1 := by
  rw [deformResultant_def, PaperLib.MvPolynomial.map_multivariateResultant,
    show (fun i : Fin n ↦ MvPolynomial.map PowerSeries.constantCoeff
      ((MvPolynomial.X i : MvPolynomial (Fin n) (PowerSeries R)) ^ k -
        MvPolynomial.C PowerSeries.X * MvPolynomial.map PowerSeries.C (F i))) =
      fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k from
      funext fun _ ↦ by simp [map_sub, map_pow, map_mul],
    PaperLib.MvPolynomial.multivariateResultant_X_pow]

/-- Every spectral moment `A.spectralMoment d` (`1 ≤ d`) of an order-`(k + 1)` complex hypermatrix
`A` on `Fin n` equals `d * coeff d (-logOf (deformResultant hn hk (hypermatrixForm A)))`. -/
theorem spectralMoment_eq_mul_coeff_neg_logOf_deformResultant
    {n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) (A : Hypermatrix (k + 1) (Fin n) ℂ) :
    A.spectralMoment d = (d : ℂ) * PowerSeries.coeff d
      (-PowerSeries.logOf (deformResultant hn hk (hypermatrixForm A))) := by
  let P : Polynomial ℂ :=
    PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k) (fun _ ↦ hk)
      fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℂ)) ^ k -
        MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (hypermatrixForm A i)
  let Q : Polynomial ℂ :=
    (A.charpoly.roots.map fun μ ↦ (1 : Polynomial ℂ) - Polynomial.C μ * Polynomial.X).prod
  have hchar_prod : A.charpoly =
      (A.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    simpa [(monic_charpoly (V := Fin n) (m := k + 1) (by omega) A).leadingCoeff] using
      (splits_charpoly A).eq_prod_roots
  have hcard : A.charpoly.roots.card = n * k ^ (n - 1) := by
    rw [← (splits_charpoly A).natDegree_eq_card_roots]
    simpa using natDegree_charpoly (V := Fin n) (m := k + 1) (by omega) A
  have hPQ : P = Q := Polynomial.funext fun t ↦ by
    have hPeval : P.eval t = (unitTensor (k + 1) (Fin n) - t • A).det := by
      change (Polynomial.evalRingHom t) P = _; dsimp only [P]
      rw [PaperLib.MvPolynomial.map_multivariateResultant, det_eq_multivariateResultant hn hk]
      congr 1; funext i
      rw [show hypermatrixForm (unitTensor (k + 1) (Fin n) - t • A) i =
        hypermatrixForm (unitTensor (k + 1) (Fin n)) i - hypermatrixForm (t • A) i by
          simp only [hypermatrixForm_def, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib],
        hypermatrixForm_unitTensor, hypermatrixForm_smul]
      simp [map_sub, map_pow, map_mul, MvPolynomial.map_map,
        show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
          RingHom.ext fun _ ↦ by simp, MvPolynomial.map_id]
    rw [hPeval]; by_cases ht : t = 0
    · subst ht; simp only [zero_smul, sub_zero, det_unitTensor (V := Fin n) (m := k + 1) (by omega),
        Q, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero]
      exact (Multiset.prod_eq_one fun _ hx ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; rfl).symm
    · have hfac : unitTensor (k + 1) (Fin n) - t • A =
          t • (t⁻¹ • unitTensor (k + 1) (Fin n) - A) := by
        ext _; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      rw [hfac, det_smul (by omega), ← charpoly_eval, hchar_prod, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def]
      simp only [Fintype.card_fin, Nat.add_sub_cancel, ← hcard, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Q, Polynomial.eval_multiset_prod, Multiset.map_map,
        Function.comp_def, Polynomial.eval_one, Polynomial.eval_mul]
      have hmul : ∀ s : Multiset ℂ, t ^ s.card * (s.map fun μ ↦ t⁻¹ - μ).prod =
          (s.map fun μ ↦ 1 - μ * t).prod := fun s ↦ by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          rw [mul_mul_mul_comm, ih, mul_sub, mul_inv_cancel₀ ht, mul_comm t a]
      exact hmul A.charpoly.roots
  have hdef_eq : deformResultant hn hk (hypermatrixForm A) =
      (A.charpoly.roots.map fun μ ↦ (1 : PowerSeries ℂ) -
        PowerSeries.C μ * PowerSeries.X).prod := by
    have hPcoe : Polynomial.coeToPowerSeries.ringHom P =
        deformResultant hn hk (hypermatrixForm A) := by
      dsimp only [P]; rw [deformResultant_def, PaperLib.MvPolynomial.map_multivariateResultant]
      congr 1; funext _; simp [map_sub, map_pow, map_mul, MvPolynomial.map_map,
        show (Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C : ℂ →+* PowerSeries ℂ) =
          PowerSeries.C from RingHom.ext fun _ ↦ by simp]
    rw [← hPcoe, hPQ]
    simp only [Q, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one,
      map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hlog_prod : ∀ s : Multiset (PowerSeries ℂ), (∀ f ∈ s, PowerSeries.constantCoeff f = 1) →
      PowerSeries.logOf s.prod = (s.map PowerSeries.logOf).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp [PowerSeries.logOf_one]
    | cons a s ih =>
      intro hs
      have hs' := fun f hf ↦ hs f (Multiset.mem_cons_of_mem hf)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        PowerSeries.logOf_mul (hs a (Multiset.mem_cons_self a s)) (by
          rw [map_multiset_prod]; exact Multiset.prod_eq_one fun _ hx ↦ by
            obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hx; exact hs' f hf), ih hs']
  rw [hdef_eq, hlog_prod _ fun _ hf ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hf; simp,
    spectralMoment_def, map_neg, map_multiset_sum, ← Multiset.sum_map_neg,
    ← Multiset.sum_map_mul_left, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk,
    Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, mul_neg, neg_neg]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ by
    field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)])

/-! ### Section 3: Multivariate Generic Row-Scaled Log-Determinant -/
/-- Generic row-scaled matrix `S : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) K[M_{ij}])`
with entries `S i j = s_i * M_{ij}`. -/
noncomputable def genericRowMat (n : ℕ) (K : Type*) [CommSemiring K] :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) (MvPolynomial (Fin n × Fin n) K)) :=
  Matrix.of fun i j ↦ MvPowerSeries.X i * MvPowerSeries.C (MvPolynomial.X (i, j))

/-- Definitional unfolding of `Hypermatrix.genericRowMat`. -/
theorem genericRowMat_def (n : ℕ) (K : Type*) [CommSemiring K] :
    genericRowMat n K = Matrix.of fun i j ↦
      MvPowerSeries.X i * MvPowerSeries.C (MvPolynomial.X (i, j)) := by rfl

/-- Generic multivariate log-determinant `-formalLog (1 - genericRowMat n K).det`. -/
noncomputable def genericLogDet (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    MvPowerSeries (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  -MvPowerSeries.formalLog (1 - genericRowMat n K).det

/-- Definitional unfolding of `Hypermatrix.genericLogDet`. -/
theorem genericLogDet_def (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    genericLogDet n K = -MvPowerSeries.formalLog (1 - genericRowMat n K).det := by rfl

private lemma coeff_genericRowMat_pow_eq_zero_of_sum_ne {n : ℕ} {K : Type*} [CommSemiring K] :
    ∀ {m : ℕ} {γ : Fin n →₀ ℕ}, (∑ i : Fin n, γ i) ≠ m → ∀ a b : Fin n,
      MvPowerSeries.coeff γ ((genericRowMat n K ^ m) a b) = 0
  | 0, γ, hγ, a, b => by
    have hγ0 : γ ≠ 0 := fun h ↦ hγ (by simp [h])
    by_cases hab : a = b
    · subst hab; simp [MvPowerSeries.coeff_one, hγ0]
    · simp [Matrix.one_apply_ne hab]
  | m + 1, γ, hγ, a, b => by
    rw [pow_succ, Matrix.mul_apply, map_sum]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = γ := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = Finsupp.single c 1
    · have hp1 : (∑ i : Fin n, p.1 i) ≠ m := fun h1 ↦ hγ <| by
        have hadd : ∑ i : Fin n, γ i = (∑ i : Fin n, p.1 i) + ∑ i : Fin n, p.2 i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hsum, add_apply]
        rw [hadd, h1, hp2]; simp
      rw [coeff_genericRowMat_pow_eq_zero_of_sum_ne hp1 a c, zero_mul]
    · rw [show MvPowerSeries.coeff p.2 (genericRowMat n K c b) = 0 by
        rw [genericRowMat_def, Matrix.of_apply, mul_comm, MvPowerSeries.coeff_C_mul,
          MvPowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2), mul_zero], mul_zero]

private lemma coeff_eq_zero_of_unit_mul_eq_zero_le {n : ℕ} {R : Type*} [CommRing R]
    {u h : MvPowerSeries (Fin n) R} (hu : MvPowerSeries.constantCoeff u = 1) {L : ℕ}
    (huh : ∀ δ : Fin n →₀ ℕ, (∑ i : Fin n, δ i) ≤ L → MvPowerSeries.coeff δ (u * h) = 0) :
    ∀ N ≤ L, ∀ δ : Fin n →₀ ℕ, (∑ i : Fin n, δ i) = N → MvPowerSeries.coeff δ h = 0 := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hNL δ hδ; have h0 := huh δ (hδ.le.trans hNL)
    rw [MvPowerSeries.coeff_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, δ)).mpr (zero_add δ))] at h0
    have hrest : ∑ p ∈ (Finset.antidiagonal δ).erase (0, δ),
        MvPowerSeries.coeff p.1 u * MvPowerSeries.coeff p.2 h = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hsum : p.1 + p.2 = δ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
        have hp1ne : p.1 ≠ 0 :=
          fun h1 ↦ Finset.ne_of_mem_erase hp (Prod.ext h1 (by simpa [h1] using hsum))
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, p.1 i₀ ≠ 0 := by
          by_contra! hall; exact hp1ne (Finsupp.ext hall)
        have hadd : (∑ i : Fin n, p.1 i) + ∑ i : Fin n, p.2 i = ∑ i : Fin n, δ i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hsum, add_apply]
        have hpos : 0 < ∑ i : Fin n, p.1 i :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ _, Nat.pos_of_ne_zero hi₀⟩
        rw [ih (∑ i : Fin n, p.2 i) (by omega) (by omega) p.2 rfl, mul_zero]
    rwa [hrest, add_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hu, one_mul] at h0

private lemma coeff_X_mul_pderiv {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin n) (f : MvPowerSeries (Fin n) R) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff γ (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      (γ i : R) * MvPowerSeries.coeff γ f := by
  rw [MvPowerSeries.coeff_mul]; by_cases hi : γ i = 0
  · rw [hi, Nat.cast_zero, zero_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : p.1 ≠ Finsupp.single i 1 := fun h1 ↦ by
      have := congrArg (fun g : Fin n →₀ ℕ ↦ g i) (Finset.mem_antidiagonal.mp hp); simp [h1,
        hi] at this
    rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  · let γ' : Fin n →₀ ℕ := γ - Finsupp.single i 1
    have hγ : Finsupp.single i 1 + γ' = γ := by
      ext j; simp only [γ', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · simp [hji]
    rw [Finset.sum_eq_single (Finsupp.single i 1, γ')
      (fun p hp hne ↦ by
        have hp1 : p.1 ≠ Finsupp.single i 1 := fun h1 ↦ hne <| Prod.ext h1 <| Finsupp.ext fun j ↦ by
          have hj := congrArg (fun g : Fin n →₀ ℕ ↦ g j)
            ((Finset.mem_antidiagonal.mp hp).trans hγ.symm)
          simp only [add_apply, h1] at hj; exact Nat.add_left_cancel hj
        rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), zero_mul])
      (fun habs ↦ absurd (Finset.mem_antidiagonal.mpr hγ) habs)]
    simp only [MvPowerSeries.coeff_X, ↓reduceIte, one_mul, MvPowerSeries.coeff_pderiv,
      add_comm γ', hγ, mul_comm]
    rw [← show γ' i + 1 = γ i by simpa [add_comm] using congrArg (fun g : Fin n →₀ ℕ ↦ g i) hγ,
      Nat.cast_add, Nat.cast_one]

/-- Coefficient of `genericLogDet n K` at any multi-index `γ : Fin n →₀ ℕ` of positive total
degree `L = ∑ i, γ i ≥ 1`:
`coeff γ (genericLogDet n K) = (L : K)⁻¹ • coeff γ ((genericRowMat n K ^ L).trace)`. -/
theorem coeff_genericLogDet {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (γ : Fin n →₀ ℕ) (hL : 1 ≤ ∑ i : Fin n, γ i) :
    MvPowerSeries.coeff γ (genericLogDet n K) = ((∑ i : Fin n, γ i : ℕ) : K)⁻¹ •
      MvPowerSeries.coeff γ ((genericRowMat n K ^ (∑ i : Fin n, γ i)).trace) := by
  let S := genericRowMat n K; let R := MvPolynomial (Fin n × Fin n) K
  let E : MvPowerSeries (Fin n) R :=
    ∑ i : Fin n, MvPowerSeries.X i * MvPowerSeries.pderiv i (genericLogDet n K)
  have hdet1 : MvPowerSeries.constantCoeff (1 - S).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show (1 - S).map (MvPowerSeries.constantCoeff (σ := Fin n) (R := R)) =
        (1 : Matrix (Fin n) (Fin n) R) by ext i j; by_cases hij : i = j <;>
          simp [Matrix.one_apply, hij, S, genericRowMat_def], Matrix.det_one]
  have hE_mul : (1 - S).det * E = ((1 - S).adjugate * S).trace := by
    dsimp only [E]; rw [Finset.mul_sum]
    have hterm : ∀ i : Fin n,
        (1 - S).det * (MvPowerSeries.X i * MvPowerSeries.pderiv i (genericLogDet n K)) =
          ((1 - S).adjugate * ((MvPowerSeries.X i : MvPowerSeries (Fin n) R) •
            S.map (MvPowerSeries.pderiv i))).trace := fun i ↦ by
      have hmap : (1 - S).map (MvPowerSeries.pderiv i) = -S.map (MvPowerSeries.pderiv i) := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply_ne, hab]
      have hder := PowerSeries.derivation_det (MvPowerSeries.pderiv (R := R) i) (1 - S)
      rw [hmap, Matrix.mul_neg, Matrix.trace_neg] at hder
      rw [genericLogDet_def, map_neg, mul_neg, mul_neg, mul_left_comm,
        MvPowerSeries.mul_pderiv_formalLog hdet1 i, hder, mul_neg, neg_neg, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Matrix.trace_sum, ← Finset.mul_sum]
    congr 2; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hpd : ∀ i : Fin n, MvPowerSeries.pderiv i (S a b) =
        if a = i then MvPowerSeries.C (MvPolynomial.X (a, b)) else 0 := fun i ↦ by
      rw [show S a b = MvPowerSeries.X a * MvPowerSeries.C (MvPolynomial.X (a, b)) from rfl,
        (MvPowerSeries.pderiv i).leibniz, MvPowerSeries.pderiv_C, smul_zero, zero_add,
        MvPowerSeries.pderiv_X, smul_eq_mul]
      by_cases hai : a = i <;> simp [hai]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by
        rw [hpd i, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hia), mul_zero])
      (fun habs ↦ absurd (Finset.mem_univ a) habs), hpd a,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rfl
  let L : ℕ := ∑ i : Fin n, γ i
  let T : MvPowerSeries (Fin n) R := ∑ j ∈ Finset.range L, (S ^ (j + 1)).trace
  have hdiff : (1 - S).det * (E - T) = ((1 - S).adjugate * S ^ (L + 1)).trace := by
    rw [mul_sub, hE_mul]
    let G : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R) := ∑ j ∈ Finset.range L, S ^ j
    have htelescope : (1 - S) * G = 1 - S ^ L := by
      dsimp only [G]
      rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ (pow_succ' S j).symm,
        show L = L - 1 + 1 from (Nat.sub_add_cancel hL).symm,
        Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]; abel
    have hadj : (1 - S).det • (G * S) = (1 - S).adjugate * S - (1 - S).adjugate * S ^ (L + 1) := by
      have h1 := congrArg (fun M ↦ (1 - S).adjugate * M * S) htelescope
      simp only [← Matrix.mul_assoc] at h1
      rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul] at h1
      simpa only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc, ← pow_succ] using h1
    rw [show (1 - S).det * T = ((1 - S).adjugate * S).trace - ((1 - S).adjugate * S ^ (L + 1)).trace
      by rw [← show (G * S).trace =
        T by simp only [G, T, Finset.sum_mul, Matrix.trace_sum, ← pow_succ],
        ← smul_eq_mul, ← Matrix.trace_smul, hadj, Matrix.trace_sub]]; abel
  have hvanish : ∀ δ : Fin n →₀ ℕ, (∑ i : Fin n, δ i) ≤ L →
      MvPowerSeries.coeff δ ((1 - S).det * (E - T)) = 0 := fun δ hδ ↦ by
    rw [hdiff]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [MvPowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
        have hsum : p.1 + p.2 = δ := Finset.mem_antidiagonal.mp hp
        have hp2 : (∑ i : Fin n, p.2 i) ≤ L :=
          (Finset.sum_le_sum fun i _ ↦ Nat.le_add_left (p.2 i) (p.1 i)).trans
            ((Finset.sum_congr rfl fun i _ ↦ by rw [← hsum, add_apply]).trans_le hδ)
        rw [coeff_genericRowMat_pow_eq_zero_of_sum_ne (by omega) b a, mul_zero]
  have hET := coeff_eq_zero_of_unit_mul_eq_zero_le hdet1 hvanish L le_rfl γ rfl
  rw [map_sub, sub_eq_zero] at hET
  have hE_coeff : MvPowerSeries.coeff γ E =
    ((L : ℕ) : K) • MvPowerSeries.coeff γ (genericLogDet n K) := by
    simp only [E, map_sum, coeff_X_mul_pderiv, ← Finset.sum_mul, ← Nat.cast_sum]
    change ((L : ℕ) : R) * MvPowerSeries.coeff γ (genericLogDet n K) = _
    rw [Algebra.smul_def, map_natCast]
  have hT_coeff : MvPowerSeries.coeff γ T = MvPowerSeries.coeff γ ((S ^ L).trace) := by
    dsimp only [T]; rw [map_sum, Finset.sum_eq_single (L - 1) (fun j hj _ ↦ by
        have := Finset.mem_range.mp hj; simp only [Matrix.trace, Matrix.diag, map_sum]
        exact Finset.sum_eq_zero fun a _ ↦ coeff_genericRowMat_pow_eq_zero_of_sum_ne (by omega) a a)
      (fun habs ↦ absurd (Finset.mem_range.mpr (by omega)) habs), Nat.sub_add_cancel hL]
  rw [hE_coeff, hT_coeff] at hET
  rw [← hET, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

/-! ### Section 4: Differential Operators, Linear-Power Evaluation, and Morozov–Shakirov Trace -/
private lemma eval_smul_eq {σ R : Type*} [CommSemiring R] (x : σ → R) (c : R)
    (p : MvPolynomial σ R) : MvPolynomial.eval x (c • p) = c * MvPolynomial.eval x p := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]

private lemma descFactorial_add_aux (n a : ℕ) :
    ∀ b : ℕ, n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b
  | 0 => by simp
  | b + 1 => by
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, descFactorial_add_aux n a b,
      Nat.sub_sub]; ring

/-- Pairwise commutativity of powers of partial derivatives on any `Finset`. -/
theorem pderiv_pow_pairwise {σ A : Type*} [CommSemiring A] (α : σ →₀ ℕ) (s : Finset σ) :
    (↑s : Set σ).Pairwise
      (Function.onFun Commute fun p : σ ↦ (MvPolynomial.pderiv (R := A) p).toLinearMap ^ α p) :=
  fun _ _ _ _ _ ↦ (MvPowerSeries.pderiv_toLinearMap_commute _ _).pow_pow _ _

/-- Constant-coefficient differential operator `P(∂)` on `MvPolynomial (Fin r) A` associated to
`P : MvPolynomial (Fin r) K` for any commutative `K`-algebra `A`. -/
noncomputable def polyDiffOp {r : ℕ} {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (P : MvPolynomial (Fin r) K) : Module.End A (MvPolynomial (Fin r) A) :=
  ∑ α ∈ P.support, algebraMap K A (P.coeff α) • Finset.univ.noncommProd
    (fun l : Fin r ↦ (MvPolynomial.pderiv (R := A) l).toLinearMap ^ α l)
    (pderiv_pow_pairwise (A := A) α Finset.univ)

/-- Definitional unfolding of `Hypermatrix.polyDiffOp`. -/
theorem polyDiffOp_def {r : ℕ} {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (P : MvPolynomial (Fin r) K) :
    polyDiffOp (A := A) P = ∑ α ∈ P.support, algebraMap K A (P.coeff α) • Finset.univ.noncommProd
      (fun l : Fin r ↦ (MvPolynomial.pderiv (R := A) l).toLinearMap ^ α l)
      (pderiv_pow_pairwise (A := A) α Finset.univ) := by rfl

private lemma pderiv_pow_linear_pow {r : ℕ} {A : Type*} [CommRing A] (y : Fin r → A) (l : Fin r) :
    ∀ k N : ℕ, ((MvPolynomial.pderiv (R := A) l).toLinearMap ^ k)
          ((∑ j : Fin r, MvPolynomial.C (y j) * MvPolynomial.X j) ^ (N + k)) =
        (((N + k).descFactorial k : ℕ) : A) • (MvPolynomial.C (y l ^ k) *
            (∑ j : Fin r, MvPolynomial.C (y j) * MvPolynomial.X j) ^ N)
  | 0, _ => by simp
  | k + 1, N => by
    have hlin : MvPolynomial.pderiv l (∑ j : Fin r, MvPolynomial.C (y j) * MvPolynomial.X j) =
        MvPolynomial.C (y l) := by
      rw [map_sum, Finset.sum_eq_single l
        (fun _ _ hjl ↦ by simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hjl])
        (fun habs ↦ absurd (Finset.mem_univ l) habs)]; simp
    rw [pow_succ', mul_apply_eq_comp, show N + (k + 1) = (N + 1) + k by omega,
      pderiv_pow_linear_pow y l k (N + 1), (MvPolynomial.pderiv (R := A) l).toLinearMap.map_smul]
    change (((N + 1 + k).descFactorial k : ℕ) : A) • MvPolynomial.pderiv l _ = _
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, hlin, Nat.add_sub_cancel,
      show (N + 1 + k).descFactorial (k + 1) = (N + 1 + k).descFactorial k * (N + 1) by
        rw [Nat.descFactorial_succ, show N + 1 + k - k = N + 1 by omega, mul_comm]]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, map_mul, map_add, map_one,
      map_natCast, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring

private lemma noncommProd_pderiv_linear_pow {r : ℕ} {A : Type*} [CommRing A]
    (y : Fin r → A) (α : Fin r →₀ ℕ) (s : Finset (Fin r)) :
    ∀ N : ℕ, (s.noncommProd (fun l : Fin r ↦ (MvPolynomial.pderiv (R := A) l).toLinearMap ^ α l)
          (pderiv_pow_pairwise (A := A) α s))
        ((∑ j : Fin r, MvPolynomial.C (y j) * MvPolynomial.X j) ^ (N + ∑ l ∈ s, α l)) =
      (((N + ∑ l ∈ s, α l).descFactorial (∑ l ∈ s, α l) : ℕ) : A) •
        (MvPolynomial.C (∏ l ∈ s, y l ^ α l) *
          (∑ j : Fin r, MvPolynomial.C (y j) * MvPolynomial.X j) ^ N) := by
  classical
  induction s using Finset.induction with
  | empty => intro _; rw [Finset.noncommProd_empty]; simp
  | @insert a s ha ih =>
    intro N
    rw [Finset.noncommProd_insert_of_notMem s a _ (pderiv_pow_pairwise (A := A) α _) ha,
      mul_apply_eq_comp, Finset.sum_insert ha,
      show N + (α a + ∑ l ∈ s, α l) = (N + α a) + ∑ l ∈ s, α l by omega, ih (N + α a), map_smul]
    have hC_comm : ∀ m c p, ((MvPolynomial.pderiv (R := A) a).toLinearMap ^ m)
        (MvPolynomial.C c * p) =
          MvPolynomial.C c * ((MvPolynomial.pderiv (R := A) a).toLinearMap ^ m) p := by
      intro m c p; induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ', mul_apply_eq_comp, ihm]; exact MvPolynomial.pderiv_C_mul
    have hdesc : (N + α a + ∑ l ∈ s, α l).descFactorial (α a + ∑ l ∈ s, α l) =
        (N + α a + ∑ l ∈ s, α l).descFactorial (∑ l ∈ s, α l) * (N + α a).descFactorial (α a) := by
      rw [add_comm (α a), descFactorial_add_aux]; congr 2; omega
    rw [hC_comm, pderiv_pow_linear_pow y a (α a) N, mul_smul_comm, smul_smul,
      Finset.prod_insert ha, map_mul, hdesc, Nat.cast_mul]; congr 1; ring

/-- Applying `polyDiffOp P` (for `P` homogeneous of degree `M`) to the `M`-th power of a linear
form `∑ l, y_l x_l` and evaluating at `0` yields `M! * P(y)`. -/
theorem eval_zero_polyDiffOp_linear_pow {r M : ℕ} {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {P : MvPolynomial (Fin r) K} (hP : P.IsHomogeneous M) (y : Fin r → A) :
    MvPolynomial.eval (0 : Fin r → A)
      (polyDiffOp P ((∑ l : Fin r, MvPolynomial.C (y l) * MvPolynomial.X l) ^ M)) =
      (M.factorial : A) * MvPolynomial.aeval y P := by
  rw [polyDiffOp_def, LinearMap.sum_apply, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ l : Fin r, α l = M := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (MvPolynomial.mem_support_iff.mp hα)
  have hterm := noncommProd_pderiv_linear_pow y α Finset.univ 0
  rw [zero_add, hsum, Nat.descFactorial_self, pow_zero, mul_one] at hterm
  rw [LinearMap.smul_apply, hterm, smul_smul, eval_smul_eq, MvPolynomial.eval_C]; ring

private noncomputable def fullDiffOp {σ K : Type*} [Fintype σ] [CommSemiring K]
    (P : MvPolynomial σ K) : Module.End K (MvPolynomial σ K) :=
  ∑ α ∈ P.support, P.coeff α • Finset.univ.noncommProd
    (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ α p)
    (pderiv_pow_pairwise (A := K) α Finset.univ)

private lemma fullDiffOp_monomial {σ K : Type*} [Fintype σ] [CommSemiring K]
    (α : σ →₀ ℕ) (c : K) : fullDiffOp (MvPolynomial.monomial α c) = c • Finset.univ.noncommProd
      (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ α p)
      (pderiv_pow_pairwise (A := K) α Finset.univ) := by
  classical
  by_cases hc : c = 0 <;> simp [fullDiffOp, hc]

private lemma fullDiffOp_add {σ K : Type*} [Fintype σ] [CommSemiring K]
    (P Q : MvPolynomial σ K) : fullDiffOp (P + Q) = fullDiffOp P + fullDiffOp Q := by
  classical
  let s := P.support ∪ Q.support
  have hsum : ∀ R : MvPolynomial σ K, R.support ⊆ s → fullDiffOp R = ∑ α ∈ s, R.coeff α •
      Finset.univ.noncommProd (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ α p)
        (pderiv_pow_pairwise (A := K) α Finset.univ) := fun _ hR ↦
    Finset.sum_subset hR fun _ _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
  rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
    hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [show (P + Q).coeff α = P.coeff α + Q.coeff α by simp [AddMonoidAlgebra.coeff_add], add_smul]

private lemma fullDiffOp_smul {σ K : Type*} [Fintype σ] [CommSemiring K]
    (c : K) (P : MvPolynomial σ K) : fullDiffOp (c • P) = c • fullDiffOp P := by
  rw [fullDiffOp, fullDiffOp, Finset.smul_sum, Finset.sum_subset MvPolynomial.support_smul fun _ _
    hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_smul]

private lemma fullDiffOp_one {σ K : Type*} [Fintype σ] [CommSemiring K] :
    fullDiffOp (1 : MvPolynomial σ K) = 1 := by
  classical
  rw [show (1 : MvPolynomial σ K) = MvPolynomial.monomial 0 1 from rfl, fullDiffOp_monomial,
    one_smul]
  have hone : ∀ s : Finset σ, s.noncommProd
      (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ ((0 : σ →₀ ℕ) p))
      (pderiv_pow_pairwise (A := K) 0 s) = 1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => rw [Finset.noncommProd_empty]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ (pderiv_pow_pairwise (A := K) 0 _) ha, ih]; simp
  exact hone Finset.univ

private lemma fullDiffOp_mul {σ K : Type*} [Fintype σ] [CommSemiring K]
    (P Q : MvPolynomial σ K) : fullDiffOp (P * Q) = fullDiffOp P * fullDiffOp Q := by
  induction P using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => rw [add_mul, fullDiffOp_add, fullDiffOp_add, add_mul, ih₁, ih₂]
  | monomial α _ =>
    induction Q using MvPolynomial.induction_on' with
    | add _ _ ih₁ ih₂ => rw [mul_add, fullDiffOp_add, fullDiffOp_add, mul_add, ih₁, ih₂]
    | monomial β _ =>
      rw [MvPolynomial.monomial_mul_monomial, fullDiffOp_monomial, fullDiffOp_monomial,
        fullDiffOp_monomial, smul_mul_smul_comm]; congr 1
      rw [← Finset.noncommProd_mul_distrib (s := Finset.univ)
        (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ α p)
        (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ β p)
        (pderiv_pow_pairwise (A := K) α Finset.univ) (pderiv_pow_pairwise (A := K) β Finset.univ)
        (fun _ _ _ _ _ ↦ (MvPowerSeries.pderiv_toLinearMap_commute _ _).pow_pow _ _)]
      exact Finset.noncommProd_congr rfl (fun _ _ ↦ by simp [pow_add]) _

private lemma fullDiffOp_sum {σ ι K : Type*} [Fintype σ] [CommSemiring K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    fullDiffOp (∑ i ∈ s, f i) = ∑ i ∈ s, fullDiffOp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fullDiffOp]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, fullDiffOp_add, ih, Finset.sum_insert ha]

private lemma fullDiffOp_pow {σ K : Type*} [Fintype σ] [CommSemiring K]
    (P : MvPolynomial σ K) (m : ℕ) : fullDiffOp (P ^ m) = fullDiffOp P ^ m := by
  induction m with
  | zero => simp [fullDiffOp_one]
  | succ _ ih => rw [pow_succ, pow_succ, fullDiffOp_mul, ih]

/-- Pairwise commutativity of powers of row partial derivatives on `Fin n`. -/
theorem sqPderiv_pow_pairwise {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (α : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    (↑s : Set (Fin n)).Pairwise (Function.onFun Commute fun l : Fin n ↦
        (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ α l) :=
  fun _ _ _ _ _ ↦ (MvPowerSeries.pderiv_toLinearMap_commute _ _).pow_pow _ _

/-- Constant-coefficient differential operator `P(∂_{i,0}, …, ∂_{i,n-1})` acting on row `i` of the
square matrix variables `Fin n × Fin n`. -/
noncomputable def sqRowDiffOp {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P : MvPolynomial (Fin n) K) : Module.End K (MvPolynomial (Fin n × Fin n) K) :=
  ∑ α ∈ P.support, P.coeff α • Finset.univ.noncommProd
    (fun l : Fin n ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ α l)
    (sqPderiv_pow_pairwise i α Finset.univ)

/-- Definitional unfolding of `Hypermatrix.sqRowDiffOp`. -/
theorem sqRowDiffOp_def {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P : MvPolynomial (Fin n) K) :
    sqRowDiffOp i P = ∑ α ∈ P.support, P.coeff α • Finset.univ.noncommProd
      (fun l : Fin n ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ α l)
      (sqPderiv_pow_pairwise i α Finset.univ) := by rfl

theorem sqRowDiffOp_monomial {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (α : Fin n →₀ ℕ) (c : K) :
    sqRowDiffOp i (MvPolynomial.monomial α c) = c • Finset.univ.noncommProd
      (fun l : Fin n ↦ (MvPolynomial.pderiv (R := K) (i, l)).toLinearMap ^ α l)
      (sqPderiv_pow_pairwise i α Finset.univ) := by
  classical
  by_cases hc : c = 0 <;> simp [sqRowDiffOp, hc]

private lemma noncommProd_image_inj {α β M : Type*} [Monoid M] [DecidableEq β]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) (f : β → M)
    (hcomm : (↑(s.image g) : Set β).Pairwise (Function.onFun Commute f)) :
    (s.image g).noncommProd f hcomm =
      s.noncommProd (f ∘ g) (fun _ ha _ hb hab ↦ hcomm (Finset.mem_image_of_mem g ha)
        (Finset.mem_image_of_mem g hb) (hg.ne hab)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hpw0 : (↑(∅ : Finset β) : Set β).Pairwise (Function.onFun Commute f) := by simp
    exact (Finset.noncommProd_congr (Finset.image_empty g) (fun _ _ ↦ rfl) hpw0).trans
      ((Finset.noncommProd_empty f hpw0).trans (Finset.noncommProd_empty (f ∘ g) _).symm)
  | @insert a s ha ih =>
    have hnot : g a ∉ s.image g := fun h ↦ by
      obtain ⟨_, hbs, hba⟩ := Finset.mem_image.mp h; exact ha (hg hba ▸ hbs)
    have hcomm' : (↑(insert (g a) (s.image g)) : Set β).Pairwise (Function.onFun Commute f) := by
      rwa [← Finset.image_insert]
    have hpw : (↑(insert a s) : Set α).Pairwise (Function.onFun Commute (f ∘ g)) :=
      fun _ hx _ hy hxy ↦ hcomm (Finset.mem_image_of_mem g hx) (Finset.mem_image_of_mem g hy)
        (hg.ne hxy)
    rw [Finset.noncommProd_congr (Finset.image_insert g a s) (fun _ _ ↦ rfl) hcomm,
      Finset.noncommProd_insert_of_notMem (s.image g) (g a) f hcomm' hnot,
      ih (hcomm'.mono (by simp)), Finset.noncommProd_insert_of_notMem s a (f ∘ g) hpw ha]; rfl

private lemma noncommProd_subset {α M : Type*} [Monoid M] {s t : Finset α}
    (hst : s ⊆ t) (f : α → M) (hcomm : (↑t : Set α).Pairwise (Function.onFun Commute f))
    (hf : ∀ x ∈ t, x ∉ s → f x = 1) :
    s.noncommProd f (hcomm.mono (Finset.coe_subset.mpr hst)) = t.noncommProd f hcomm := by
  classical
  have haux : ∀ (u : Finset α) (hu : (↑(s ∪ u) : Set α).Pairwise (Function.onFun Commute f)),
      (∀ x ∈ u, x ∉ s → f x = 1) →
      s.noncommProd f (hu.mono (Finset.coe_subset.mpr Finset.subset_union_left)) =
        (s ∪ u).noncommProd f hu := fun u ↦ by
    induction u using Finset.induction with
    | empty =>
      intro hu _
      exact Finset.noncommProd_congr (Finset.union_empty s).symm (fun _ _ ↦ rfl) _
    | insert a u ha ih =>
      intro hu hfu
      by_cases has : a ∈ s
      · have heq : s ∪ insert a u = s ∪ u := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun hx ↦ Or.inl (hx ▸ has)) Or.inr,
            fun h ↦ h.elim Or.inl fun hx ↦ Or.inr (Or.inr hx)⟩
        rw [Finset.noncommProd_congr heq (fun _ _ ↦ rfl) hu]
        exact ih _ fun x hx ↦ hfu x (Finset.mem_insert_of_mem hx)
      · have hnot : a ∉ s ∪ u := by simp [has, ha]
        have heq : s ∪ insert a u = insert a (s ∪ u) := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hu' : (↑(insert a (s ∪ u)) : Set α).Pairwise (Function.onFun Commute f) := by
          rwa [← heq]
        rw [Finset.noncommProd_congr heq (fun _ _ ↦ rfl) hu,
          Finset.noncommProd_insert_of_notMem (s ∪ u) a f hu' hnot,
          hfu a (Finset.mem_insert_self a u) has, one_mul]
        exact ih _ fun x hx ↦ hfu x (Finset.mem_insert_of_mem hx)
  exact (haux (t \ s) (by rwa [Finset.union_sdiff_of_subset hst])
    fun x hx ↦ hf x (Finset.mem_sdiff.mp hx).1).trans
    (Finset.noncommProd_congr (Finset.union_sdiff_of_subset hst) (fun _ _ ↦ rfl) _)

private lemma sqRowDiffOp_eq_fullDiffOp_rename {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P : MvPolynomial (Fin n) K) :
    sqRowDiffOp i P = fullDiffOp (MvPolynomial.rename (fun l : Fin n ↦ (i, l)) P) := by
  rw [sqRowDiffOp_def]; conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum, fullDiffOp_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.rename_monomial, fullDiffOp_monomial]; congr 1
  let β : (Fin n × Fin n) →₀ ℕ := Finsupp.mapDomain (fun l : Fin n ↦ (i, l)) α
  have hinj : Function.Injective (fun l : Fin n ↦ (i, l)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hβ_apply : ∀ p : Fin n × Fin n, β p = if p.1 = i then α p.2 else 0 := by
    rintro ⟨u, v⟩; by_cases hu : u = i
    · subst hu; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact Finsupp.mapDomain_apply_of_injective hinj α v
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      exact Finsupp.mapDomain_of_notMem_range α (u, v) fun ⟨_, hl⟩ ↦ hu (Prod.mk.inj hl).1.symm
  symm
  rw [← noncommProd_subset (s := Finset.univ.image (fun l : Fin n ↦ (i, l)))
      (Finset.subset_univ _) _ (pderiv_pow_pairwise (A := K) β Finset.univ) fun p _ hp ↦ by
        have hp1 : p.1 ≠ i := fun h1 ↦
          hp (Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext h1.symm rfl⟩)
        rw [hβ_apply p, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1), pow_zero],
    noncommProd_image_inj Finset.univ (fun l : Fin n ↦ (i, l)) hinj]
  exact Finset.noncommProd_congr rfl (fun l _ ↦ by simp [hβ_apply (i, l)]) _

@[simp] theorem sqRowDiffOp_zero {n : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    sqRowDiffOp i (0 : MvPolynomial (Fin n) K) = 0 := by simp [sqRowDiffOp]

@[simp] theorem sqRowDiffOp_add {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P Q : MvPolynomial (Fin n) K) :
    sqRowDiffOp i (P + Q) = sqRowDiffOp i P + sqRowDiffOp i Q := by
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, map_add, fullDiffOp_add]

@[simp] theorem sqRowDiffOp_smul {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (c : K) (P : MvPolynomial (Fin n) K) :
    sqRowDiffOp i (c • P) = c • sqRowDiffOp i P := by
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, map_smul, fullDiffOp_smul]

@[simp] theorem sqRowDiffOp_one {n : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    sqRowDiffOp i (1 : MvPolynomial (Fin n) K) = 1 := by
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, map_one, fullDiffOp_one]

theorem sqRowDiffOp_comm {n : ℕ} {K : Type*} [CommSemiring K]
    (i₁ i₂ : Fin n) (P₁ P₂ : MvPolynomial (Fin n) K) :
    Commute (sqRowDiffOp i₁ P₁) (sqRowDiffOp i₂ P₂) := by
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, Commute, SemiconjBy, ← fullDiffOp_mul, mul_comm]

theorem sqRowDiffOp_mul {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P Q : MvPolynomial (Fin n) K) :
    sqRowDiffOp i (P * Q) = (sqRowDiffOp i P).comp (sqRowDiffOp i Q) := by
  change sqRowDiffOp i (P * Q) = sqRowDiffOp i P * sqRowDiffOp i Q
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, map_mul, fullDiffOp_mul]

theorem sqRowDiffOp_pow {n : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (P : MvPolynomial (Fin n) K) (d : ℕ) :
    (sqRowDiffOp i P) ^ d = sqRowDiffOp i (P ^ d) := by
  simp only [sqRowDiffOp_eq_fullDiffOp_rename, map_pow, fullDiffOp_pow]

/-- Pairwise commutativity of powers of row-differential operators on any `Finset (Fin n)`. -/
theorem sqRowDiffOp_pow_pairwise {n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin n → MvPolynomial (Fin n) K) (μ : Fin n → ℕ) (s : Finset (Fin n)) :
    (↑s : Set (Fin n)).Pairwise
      (Function.onFun Commute fun i : Fin n ↦ sqRowDiffOp i (F i) ^ μ i) :=
  fun _ _ _ _ _ ↦ (sqRowDiffOp_comm _ _ _ _).pow_pow _ _

/-- Morozov–Shakirov differential trace `T_d(F)` of degree `d` for a family of `n` degree-`k` forms
`F : Fin n → MvPolynomial (Fin n) K`. -/
noncomputable def morozovShakirovTrace {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (F : Fin n → MvPolynomial (Fin n) K) (d : ℕ) : K :=
  ∑ μ ∈ Finset.Nat.antidiagonalTuple n d, ((∏ i : Fin n, (k * μ i).factorial : ℕ) : K)⁻¹ *
    MvPolynomial.eval (0 : Fin n × Fin n → K) ((Finset.univ.noncommProd
      (fun i : Fin n ↦ sqRowDiffOp i (F i) ^ μ i) (sqRowDiffOp_pow_pairwise F μ Finset.univ))
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ k * μ i) (genericLogDet n K)))

/-- Definitional unfolding of `Hypermatrix.morozovShakirovTrace`. -/
theorem morozovShakirovTrace_def {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (F : Fin n → MvPolynomial (Fin n) K) (d : ℕ) :
    morozovShakirovTrace k F d = ∑ μ ∈ Finset.Nat.antidiagonalTuple n d,
      ((∏ i : Fin n, (k * μ i).factorial : ℕ) : K)⁻¹ *
        MvPolynomial.eval (0 : Fin n × Fin n → K) ((Finset.univ.noncommProd
          (fun i : Fin n ↦ sqRowDiffOp i (F i) ^ μ i) (sqRowDiffOp_pow_pairwise F μ Finset.univ))
          (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ k * μ i)
            (genericLogDet n K))) := by rfl

private lemma noncommProd_sqRowDiffOp_pow {n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin n → MvPolynomial (Fin n) K) (μ : Fin n → ℕ) :
    Finset.univ.noncommProd (fun i : Fin n ↦ sqRowDiffOp i (F i) ^ μ i)
        (sqRowDiffOp_pow_pairwise F μ Finset.univ) =
      fullDiffOp (∏ i : Fin n, MvPolynomial.rename (fun l : Fin n ↦ (i, l)) (F i) ^ μ i) := by
  have hgen : ∀ s : Finset (Fin n), s.noncommProd (fun i : Fin n ↦ sqRowDiffOp i (F i) ^ μ i)
      (sqRowDiffOp_pow_pairwise F μ s) =
      fullDiffOp (∏ i ∈ s, MvPolynomial.rename (fun l : Fin n ↦ (i, l)) (F i) ^ μ i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => rw [Finset.noncommProd_empty, Finset.prod_empty, fullDiffOp_one]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ (sqRowDiffOp_pow_pairwise F μ _) ha,
        Finset.prod_insert ha, fullDiffOp_mul, ← ih, sqRowDiffOp_eq_fullDiffOp_rename,
        fullDiffOp_pow]
  exact hgen Finset.univ

private lemma pderiv_pow_monomial {σ K : Type*} [CommSemiring K] (p : σ) (β : σ →₀ ℕ) (c : K) :
    ∀ k : ℕ, ((MvPolynomial.pderiv (R := K) p).toLinearMap ^ k) (MvPolynomial.monomial β c) =
      if k ≤ β p then
        MvPolynomial.monomial (β - Finsupp.single p k) (((β p).descFactorial k : ℕ) * c) else 0
  | 0 => by simp
  | k + 1 => by
    classical
    rw [pow_succ', mul_apply_eq_comp, pderiv_pow_monomial p β c k]
    by_cases hk : k + 1 ≤ β p
    · simp only [Nat.le_of_succ_le hk, hk, ↓reduceIte]
      change MvPolynomial.pderiv p _ = _; rw [MvPolynomial.pderiv_monomial]
      have hsing : β - Finsupp.single p k - Finsupp.single p 1 = β - Finsupp.single p (k + 1) := by
        ext q; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hqp : q = p
        · subst hqp; simp; omega
        · simp [hqp]
      rw [show (β - Finsupp.single p k) p = β p - k by simp, hsing, Nat.descFactorial_succ]
      congr 1; push_cast; ring
    · by_cases hk' : k ≤ β p
      · simp only [hk', hk, ↓reduceIte]; change MvPolynomial.pderiv p _ = 0
        rw [MvPolynomial.pderiv_monomial, show (β - Finsupp.single p k) p = 0 by simp; omega,
          Nat.cast_zero, mul_zero, map_zero]
      · simp [hk', hk]

private lemma noncommProd_pderiv_monomial {σ K : Type*} [CommSemiring K]
    (α β : σ →₀ ℕ) (c : K) (s : Finset σ) :
    (s.noncommProd (fun p : σ ↦ (MvPolynomial.pderiv (R := K) p).toLinearMap ^ α p)
        (pderiv_pow_pairwise (A := K) α s)) (MvPolynomial.monomial β c) =
      if ∀ p ∈ s, α p ≤ β p then MvPolynomial.monomial (β - ∑ p ∈ s, Finsupp.single p (α p))
          ((∏ p ∈ s, ((β p).descFactorial (α p) : K)) * c) else 0 := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.noncommProd_empty]; simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ (pderiv_pow_pairwise (A := K) α _) ha,
      mul_apply_eq_comp, ih]
    by_cases hs : ∀ p ∈ s, α p ≤ β p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), pderiv_pow_monomial,
        show (β - ∑ p ∈ s, Finsupp.single p (α p)) a = β a by
          simp only [Finsupp.tsub_apply, finsupp_sum_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_zero fun p hp ↦ by simp [show a ≠ p from fun h ↦ ha (h ▸ hp)],
            Nat.sub_zero]]
      by_cases ha_le : α a ≤ β a
      · have hall : ∀ p ∈ insert a s, α p ≤ β p :=
          fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ ha_le) (hs p)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_le h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hall h), Finset.sum_insert ha, Finset.prod_insert ha,
          tsub_tsub, add_comm (Finsupp.single a (α a)), mul_assoc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_le),
          ite_eq_right_iff.mpr fun h ↦ absurd (h a (Finset.mem_insert_self a s)) ha_le]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
        ite_eq_right_iff.mpr fun h ↦ absurd (fun p hp ↦ h p (Finset.mem_insert_of_mem hp)) hs,
        map_zero]

private lemma eval_zero_fullDiffOp_monomial {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring K] (α β : σ →₀ ℕ) (c : K) :
    MvPolynomial.eval (0 : σ → K)
        (fullDiffOp (MvPolynomial.monomial α c) (MvPolynomial.monomial β 1)) =
      if α = β then c * (∏ p : σ, (α p).factorial : K) else 0 := by
  rw [fullDiffOp_monomial, LinearMap.smul_apply, noncommProd_pderiv_monomial, eval_smul_eq]
  split_ifs with hle hab hab
  · subst hab; rw [mul_one, MvPolynomial.eval_monomial,
      show ∑ p : σ, Finsupp.single p (α p) = α by ext p; simp, tsub_self]
    simp [Nat.descFactorial_self]
  · rw [mul_one, MvPolynomial.eval_monomial,
      show ∑ p : σ, Finsupp.single p (α p) = α by ext p; simp]
    have hne : β - α ≠ 0 := fun h0 ↦ hab <| Finsupp.ext fun p ↦ by
      have hle' := hle p (Finset.mem_univ p)
      have h0p := congrArg (fun g : σ →₀ ℕ ↦ g p) h0
      simp only [Finsupp.tsub_apply, FunLike.coe_zero, Pi.zero_apply] at h0p; omega
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : σ, (β - α) p₀ ≠ 0 := by by_contra! hall; exact hne (Finsupp.ext hall)
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hp₀) (zero_pow hp₀),
      mul_zero, mul_zero]
  · subst hab; exact absurd (fun _ _ ↦ le_rfl) hle
  · rw [map_zero, mul_zero]

private lemma matrix_pow_eq_sum_walks {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) : ∀ (L : ℕ) (i j : Fin n),
      (M ^ L) i j = ∑ w : Fin (L + 1) → Fin n,
        if w 0 = i ∧ w (Fin.last L) = j then ∏ t : Fin L, M (w t.castSucc) (w t.succ) else 0
  | 0, i, j => by
    have hfun : ∀ w : Fin 1 → Fin n, w 0 = i ∧ w (Fin.last 0) = j ↔ i = j ∧ w = fun _ ↦ i :=
      fun w ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.symm.trans h1, funext fun t ↦ by rw [Fin.eq_zero t, h0]⟩,
        fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨rfl, rfl⟩⟩
    by_cases hij : i = j
    · subst hij; rw [pow_zero, Matrix.one_apply_eq, Finset.sum_eq_single (fun _ : Fin 1 ↦ i)
        (fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hfun w).mp h).2 hw)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [pow_zero, Matrix.one_apply_ne hij]
      exact (Finset.sum_eq_zero fun w _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((hfun w).mp h).1 hij).symm
  | L + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_eq_sum_walks M L i, Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
    let e : (Fin (L + 1) → Fin n) × Fin n ≃ (Fin (L + 2) → Fin n) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (fun t ↦ w t.castSucc, w (Fin.last (L + 1)))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
        right_inv := fun _ ↦ funext fun t ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) t }
    rw [← e.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (w (Fin.last L))
          (fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hk)
          (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single j (fun _ _ hx ↦ by
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_last]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx) (fun h ↦ absurd (Finset.mem_univ j) h)]
    have h0e : e (w, j) 0 = w 0 := by
      change Fin.snoc (α := fun _ ↦ Fin n) w j (0 : Fin (L + 2)) = w 0
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    rw [h0e, show e (w, j) (Fin.last (L + 1)) = j by simp [e]]
    by_cases h0 : w 0 = i
    · simp only [h0, and_self, ↓reduceIte, Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ ↦ ?_) ?_
      · change M (w t.castSucc) (w t.succ) = M (Fin.snoc (α := fun _ ↦ Fin n) w j
          t.castSucc.castSucc) (Fin.snoc (α := fun _ ↦ Fin n) w j t.castSucc.succ)
        rw [Fin.snoc_castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, Fin.snoc_castSucc]
      · change M (w (Fin.last L)) j = M (Fin.snoc (α := fun _ ↦ Fin n) w j
          (Fin.last L).castSucc) (Fin.snoc (α := fun _ ↦ Fin n) w j (Fin.last L).succ)
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    · simp [h0]

private noncomputable def walkStartFinsupp {n L : ℕ} (w : Fin (L + 1) → Fin n) : Fin n →₀ ℕ :=
  ∑ t : Fin L, Finsupp.single (w t.castSucc) 1

private noncomputable def walkArcFinsupp {n L : ℕ} (w : Fin (L + 1) → Fin n) :
    (Fin n × Fin n) →₀ ℕ := ∑ t : Fin L, Finsupp.single (w t.castSucc, w t.succ) 1

private lemma walkArcFinsupp_apply {n L : ℕ} (w : Fin (L + 1) → Fin n) (u v : Fin n) :
    walkArcFinsupp w (u, v) =
      (Finset.univ.filter fun t : Fin L ↦ w t.castSucc = u ∧ w t.succ = v).card := by
  simp only [walkArcFinsupp, finsupp_sum_apply, Finsupp.single_apply, Prod.mk.injEq,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ if_congr (and_congr eq_comm eq_comm) rfl rfl

private lemma walkStartFinsupp_apply {n L : ℕ} (w : Fin (L + 1) → Fin n) (u : Fin n) :
    walkStartFinsupp w u = ∑ v : Fin n, walkArcFinsupp w (u, v) := by
  simp only [walkStartFinsupp, walkArcFinsupp, finsupp_sum_apply, Finsupp.single_apply,
    Prod.mk.injEq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hu : u = w t.castSucc
  · simp only [hu, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (w t.succ)
      (fun _ _ hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hv)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp [hu]

private lemma prod_X_walkStart {n : ℕ} {K : Type*} [CommSemiring K] :
    ∀ {L : ℕ} (w : Fin (L + 1) → Fin n),
      (∏ t : Fin L, (MvPowerSeries.X (w t.castSucc) :
          MvPowerSeries (Fin n) (MvPolynomial (Fin n × Fin n) K))) =
        MvPowerSeries.monomial (walkStartFinsupp w) 1
  | 0, _ => by simp [walkStartFinsupp]
  | L + 1, w => by
    rw [Fin.prod_univ_succ,
      show (∏ t : Fin L, (MvPowerSeries.X (w t.succ.castSucc) :
          MvPowerSeries (Fin n) (MvPolynomial (Fin n × Fin n) K))) =
        MvPowerSeries.monomial (walkStartFinsupp fun t ↦ w t.succ) 1 from
        prod_X_walkStart (K := K) (fun t : Fin (L + 1) ↦ w t.succ),
      MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
    congr 1; simp [walkStartFinsupp, Fin.sum_univ_succ]

private lemma coeff_genericRowMat_pow_trace {n L : ℕ} {K : Type*} [CommSemiring K]
    (γ : Fin n →₀ ℕ) : MvPowerSeries.coeff γ ((genericRowMat n K ^ L).trace) =
      ∑ w : Fin (L + 1) → Fin n,
        if w 0 = w (Fin.last L) ∧ walkStartFinsupp w = γ then
          MvPolynomial.monomial (walkArcFinsupp w) (1 : K) else 0 := by
  have htr : (genericRowMat n K ^ L).trace = ∑ w : Fin (L + 1) → Fin n,
      if w 0 = w (Fin.last L) then
        ∏ t : Fin L, genericRowMat n K (w t.castSucc) (w t.succ) else 0 := by
    simp only [Matrix.trace, Matrix.diag, matrix_pow_eq_sum_walks]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hc : w 0 = w (Fin.last L)
    · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (w (Fin.last L))
        (fun _ _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · simp only [hc, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hc
  rw [htr, map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hc : w 0 = w (Fin.last L)
  · simp only [hc, true_and, ↓reduceIte]
    have hprod : ∏ t : Fin L, genericRowMat n K (w t.castSucc) (w t.succ) =
        MvPowerSeries.monomial (walkStartFinsupp w)
          (MvPolynomial.monomial (walkArcFinsupp w) (1 : K)) := by
      simp only [genericRowMat_def, Matrix.of_apply, Finset.prod_mul_distrib, ← map_prod]
      rw [prod_X_walkStart,
        prod_X_eq_monomial_sum_single (fun t : Fin L ↦ (w t.castSucc, w t.succ)),
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, add_zero,
        one_mul]; rfl
    rw [hprod, MvPowerSeries.coeff_monomial]
    by_cases hγ : walkStartFinsupp w = γ
    · simp [hγ]
    · simp [hγ, Ne.symm hγ]
  · simp [hc]

private lemma prod_mvMonomial {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (e : ι → σ →₀ ℕ) (c : ι → R) : ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha,
      Finset.prod_insert ha]

private lemma card_closed_walks_eq {n L : ℕ} {dec : DecidableEq (Fin n)} (m : Fin n → Fin n → ℕ)
    (hL : ∑ u : Fin n, ∑ v : Fin n, m u v = L) (hL0 : L ≠ 0)
    (P : (Fin (L + 1) → Fin n) → Prop) [DecidablePred P]
    (hP : ∀ w, P w ↔ w 0 = w (Fin.last L) ∧ ∀ u v : Fin n,
      (Finset.univ.filter fun t : Fin L ↦ w t.castSucc = u ∧ w t.succ = v).card = m u v) :
    (Finset.univ.filter P).card = @multiArcClosedWalkCount (Fin n) _ dec m := by
  rw [multiArcClosedWalkCount_def]; dsimp only; subst hL
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hL0), Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun w ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP])

private lemma sigma_ext_tupleFun {n d k : ℕ}
    {μ₁ μ₂ : { μ : Fin n → ℕ // μ ∈ Finset.Nat.antidiagonalTuple n d }}
    {G₁ : (i : Fin n) → Fin (μ₁.val i) → (Fin k → Fin n)}
    {G₂ : (i : Fin n) → Fin (μ₂.val i) → (Fin k → Fin n)} (hμ : μ₁ = μ₂)
    (hG : ∀ (i : Fin n) (j : ℕ) (h₁ : j < μ₁.val i) (h₂ : j < μ₂.val i),
      G₁ i ⟨j, h₁⟩ = G₂ i ⟨j, h₂⟩) :
    (⟨μ₁, G₁⟩ : Σ μ : { μ : Fin n → ℕ // μ ∈ Finset.Nat.antidiagonalTuple n d },
      (i : Fin n) → Fin (μ.val i) → (Fin k → Fin n)) = ⟨μ₂, G₂⟩ := by
  subst hμ; congr 1; funext i j; exact hG i j.val j.isLt j.isLt

/-- Combinatorial evaluation of the Morozov–Shakirov differential trace on `hypermatrixForm A`:
for `1 ≤ k`, `1 ≤ d`, and `A : Hypermatrix (k + 1) (Fin n) K`,
`((d * k : ℕ) : K) * morozovShakirovTrace k (hypermatrixForm A) d = A.shaoQiHuTraceSum d`. -/
theorem morozovShakirovTrace_hypermatrixForm_eq {n k d : ℕ} {K : Type*} [Field K] [CharZero K]
    (hk : 1 ≤ k) (hd : 1 ≤ d) (A : Hypermatrix (k + 1) (Fin n) K) :
    ((d * k : ℕ) : K) * morozovShakirovTrace k (hypermatrixForm A) d = A.shaoQiHuTraceSum d := by
  classical
  have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd hk
  have hdk_ne : ((d * k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [morozovShakirovTrace_def, Finset.mul_sum, shaoQiHuTraceSum_def]
  let eFam : (Σ μ : { μ : Fin n → ℕ // μ ∈ Finset.Nat.antidiagonalTuple n d },
        (i : Fin n) → Fin (μ.val i) → (Fin k → Fin n)) ≃ RootedTupleFamily (Fin n) (k + 1) d :=
    { toFun := fun ⟨⟨μ, hμ⟩, G⟩ ↦ ⟨fun i ↦ List.ofFn (G i), by
        simpa [List.length_ofFn] using (Finset.Nat.mem_antidiagonalTuple.mp hμ)⟩
      invFun := fun L ↦ ⟨⟨fun i ↦
          (L.val i).length, Finset.Nat.mem_antidiagonalTuple.mpr L.property⟩,
        fun i j ↦ (L.val i)[j.val]'j.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦
        sigma_ext_tupleFun (Subtype.ext (funext fun _ ↦ List.length_ofFn)) fun _ _ _ _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  rw [← eFam.sum_comp, Fintype.sum_sigma, ← Finset.sum_attach (Finset.Nat.antidiagonalTuple n d)]
  refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ ↦ ?_
  have hμ_sum : ∑ i : Fin n, μ i = d := Finset.Nat.mem_antidiagonalTuple.mp hμ
  let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ k * μ i
  have hγ_sum : ∑ i : Fin n, γ i = d * k := by
    simp only [γ, Finsupp.coe_equivFunOnFinite_symm, ← Finset.mul_sum, hμ_sum, mul_comm]
  rw [coeff_genericLogDet γ (by omega), hγ_sum, map_smul, eval_smul_eq,
    show ((d * k : ℕ) : K) * (((∏ i : Fin n, (k * μ i).factorial : ℕ) : K)⁻¹ *
      (((d * k : ℕ) : K)⁻¹ * _)) = ((∏ i : Fin n, (k * μ i).factorial : ℕ) : K)⁻¹ * _ by
      rw [← mul_assoc, ← mul_assoc, mul_right_comm ((d * k : ℕ) : K), mul_inv_cancel₀ hdk_ne,
        one_mul], noncommProd_sqRowDiffOp_pow]
  have hpoly_expand :
      (∏ i : Fin n, MvPolynomial.rename (fun l : Fin n ↦ (i, l)) (hypermatrixForm A i) ^ μ i) =
        ∑ G : (i : Fin n) → Fin (μ i) → (Fin k → Fin n), MvPolynomial.monomial
            (∑ i : Fin n, ∑ j : Fin (μ i), ∑ t : Fin k, Finsupp.single (i, G i j t) 1)
            (∏ i : Fin n, ∏ j : Fin (μ i), A (Fin.cons i (G i j))) := by
    have hrow : ∀ i : Fin n,
        MvPolynomial.rename (fun l : Fin n ↦ (i, l)) (hypermatrixForm A i) ^ μ i =
          ∑ g : Fin (μ i) → (Fin k → Fin n), MvPolynomial.monomial
            (∑ j : Fin (μ i), ∑ t : Fin k, Finsupp.single (i, g j t) 1)
            (∏ j : Fin (μ i), A (Fin.cons i (g j))) := fun i ↦ by
      rw [hypermatrixForm_eq_sum_monomial, map_sum]
      have hren : ∀ α : Fin k → Fin n, MvPolynomial.rename (fun l : Fin n ↦ (i, l))
            (MvPolynomial.monomial (∑ t : Fin k, Finsupp.single (α t) 1) (A (Fin.cons i α))) =
          MvPolynomial.monomial (∑ t : Fin k, Finsupp.single (i, α t) 1) (A (Fin.cons i α)) :=
        fun _ ↦ by
          rw [MvPolynomial.rename_monomial]; congr 2
          exact (map_sum (Finsupp.mapDomain.addMonoidHom (M := ℕ) (fun l : Fin n ↦ (i, l))) _
            _).trans (Finset.sum_congr rfl fun _ _ ↦ Finsupp.mapDomain_single)
      simp_rw [hren]
      rw [show ∀ x : MvPolynomial (Fin n × Fin n) K, x ^ μ i = ∏ _ : Fin (μ i), x from
        fun _ ↦ by simp, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ prod_mvMonomial _ _ _
    simp_rw [hrow]; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ prod_mvMonomial _ _ _
  rw [hpoly_expand, fullDiffOp_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  let L := eFam ⟨⟨μ, hμ⟩, G⟩
  let mL : (Fin n × Fin n) →₀ ℕ :=
    ∑ i : Fin n, ∑ j : Fin (μ i), ∑ t : Fin k, Finsupp.single (i, G i j t) 1
  have hmL_eq : ∀ u v : Fin n, mL (u, v) = rootedTupleArcMult L u v := fun u v ↦ by
    rw [rootedTupleArcMult_def]
    simp only [mL, L, eFam, Equiv.coe_fn_mk, finsupp_sum_apply, Finsupp.single_apply,
      Prod.mk.injEq, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
    rw [Finset.sum_eq_single u (fun _ _ hiu ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hiu)
      (fun h ↦ absurd (Finset.mem_univ u) h)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      by_cases h : G u j t = v
      · simp [h]
      · simp [h, Ne.symm h]
  have hout : ∀ u : Fin n, ∑ v : Fin n, rootedTupleArcMult L u v = k * μ u := fun u ↦ by
    rw [Finset.sum_congr rfl fun v _ ↦ (hmL_eq u v).symm]
    simp only [mL, finsupp_sum_apply, Finsupp.single_apply, Prod.mk.injEq]
    rw [Finset.sum_comm, Finset.sum_eq_single u (fun _ _ hiu ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hiu) (fun h ↦ absurd (Finset.mem_univ u) h),
      Finset.sum_comm]
    calc ∑ j : Fin (μ u), ∑ v : Fin n, ∑ t : Fin k, (if u = u ∧ v = G u j t then 1 else 0)
        = ∑ j : Fin (μ u), ∑ t : Fin k, (1 : ℕ) := Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by
              rw [Finset.sum_eq_single (G u j t)
                (fun _ _ hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hv)
                (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      _ = k * μ u := by simp [mul_comm]
  have hsum_mL : ∑ u : Fin n, ∑ v : Fin n, rootedTupleArcMult L u v = d * k := by
    simp_rw [hout, ← Finset.mul_sum, hμ_sum, mul_comm]
  have houtdeg : rootedTupleOutdegFactProd L = ∏ u : Fin n, (k * μ u).factorial := by
    rw [rootedTupleOutdegFactProd_def]; exact Finset.prod_congr rfl fun u _ ↦ by rw [hout u]
  have harcfact : rootedTupleArcFactProd L = ∏ p : Fin n × Fin n, (mL p).factorial := by
    rw [rootedTupleArcFactProd_def, ← Fintype.prod_prod_type']
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hmL_eq p.1 p.2]
  have hentry : rootedTupleEntryProd A L =
      ∏ i : Fin n, ∏ j : Fin (μ i), A (Fin.cons i (G i j)) := by
    rw [rootedTupleEntryProd_def]; exact Finset.prod_congr rfl fun _ _ ↦ by
      simp [L, eFam, List.map_ofFn, List.prod_ofFn, rootedIdx_succ]
  rw [coeff_genericRowMat_pow_trace (K := K) γ, map_sum, map_sum, ← hentry]
  have hwalk_eval :
      (∑ w : Fin (d * k + 1) → Fin n, MvPolynomial.eval (0 : Fin n × Fin n → K)
          ((fullDiffOp (MvPolynomial.monomial mL (rootedTupleEntryProd A L)))
            (if w 0 = w (Fin.last (d * k)) ∧ walkStartFinsupp w = γ then
              MvPolynomial.monomial (walkArcFinsupp w) (1 : K) else 0))) =
      rootedTupleEntryProd A L * (rootedTupleArcFactProd L : K) * (rootedTupleWalkCount L : K) := by
    let P : (Fin (d * k + 1) → Fin n) → Prop := fun w ↦ w 0 = w (Fin.last (d * k)) ∧
      ∀ u v : Fin n, (Finset.univ.filter fun t : Fin (d * k) ↦
        w t.castSucc = u ∧ w t.succ = v).card = rootedTupleArcMult L u v
    have hterm : ∀ w : Fin (d * k + 1) → Fin n, MvPolynomial.eval (0 : Fin n × Fin n → K)
          ((fullDiffOp (MvPolynomial.monomial mL (rootedTupleEntryProd A L)))
            (if w 0 = w (Fin.last (d * k)) ∧ walkStartFinsupp w = γ then
              MvPolynomial.monomial (walkArcFinsupp w) (1 : K) else 0)) =
        if P w then rootedTupleEntryProd A L * (rootedTupleArcFactProd L : K) else 0 := fun w ↦ by
      by_cases h1 : w 0 = w (Fin.last (d * k)) ∧ walkStartFinsupp w = γ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), eval_zero_fullDiffOp_monomial]
        have hiff : mL = walkArcFinsupp w ↔ ∀ u v : Fin n,
            (Finset.univ.filter fun t : Fin (d * k) ↦ w t.castSucc = u ∧ w t.succ = v).card =
              rootedTupleArcMult L u v :=
          ⟨fun heq u v ↦ by rw [← walkArcFinsupp_apply, ← heq, hmL_eq],
           fun hall ↦ Finsupp.ext fun ⟨u, v⟩ ↦ by rw [hmL_eq, walkArcFinsupp_apply, hall u v]⟩
        by_cases h2 : mL = walkArcFinsupp w
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1.1, hiff.mp h2⟩ h), harcfact, Nat.cast_prod]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h.2) h2)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), map_zero, map_zero]
        refine (ite_eq_right_iff.mpr fun ⟨hc, hall⟩ ↦ absurd ⟨hc, Finsupp.ext fun u ↦ ?_⟩ h1).symm
        rw [walkStartFinsupp_apply]; simp only [γ, Finsupp.coe_equivFunOnFinite_symm]
        exact (Finset.sum_congr rfl fun v _ ↦ by rw [walkArcFinsupp_apply, hall u v]).trans (hout u)
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, rootedTupleWalkCount_def,
      card_closed_walks_eq (dec := Classical.decEq (Fin n)) (rootedTupleArcMult L) hsum_mL
        (by omega) P fun _ ↦ by
          dsimp only [P]
          exact and_congr_right fun _ ↦ forall₂_congr fun u v ↦
            iff_of_eq (congrArg (fun s ↦ Finset.card s = rootedTupleArcMult L u v)
              (Finset.ext fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]))]
  rw [hwalk_eval, ← houtdeg]; ring

/-- Base case `n = 1` of the Morozov–Shakirov resultant trace identity: for `1 ≤ k`, `1 ≤ d`,
and `F : Fin 1 → MvPolynomial (Fin 1) K` homogeneous of degree `k`,
`coeff d (-logOf (deformResultant (by omega) hk F)) = (k : K) * morozovShakirovTrace k F d`. -/
theorem coeff_neg_logOf_deformResultant_fin_one {K : Type*} [Field K] [CharZero K]
    {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {F : Fin 1 → MvPolynomial (Fin 1) K} (hF : ∀ i, (F i).IsHomogeneous k) :
    PowerSeries.coeff d (-PowerSeries.logOf (deformResultant (by omega) hk F)) =
      (k : K) * morozovShakirovTrace k F d := by
  classical
  let c : K := (F 0).coeff (Finsupp.single 0 k)
  have hF0 : F 0 = MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k := by
    ext α; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hα : α = Finsupp.single 0 k
    · subst hα; simp [c]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
      by_contra hne; apply hα; refine Finsupp.ext fun i ↦ ?_
      rw [Fin.eq_zero i, Finsupp.single_eq_same]
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF 0 hne
  have hdef : deformResultant (by omega) hk F = 1 - PowerSeries.C c * PowerSeries.X := by
    rw [deformResultant_def, show (fun i : Fin 1 ↦ (MvPolynomial.X i :
        MvPolynomial (Fin 1) (PowerSeries K)) ^ k -
        MvPolynomial.C PowerSeries.X * MvPolynomial.map PowerSeries.C (F i)) =
      fun i : Fin 1 ↦ MvPolynomial.C (1 - PowerSeries.C c * PowerSeries.X) *
        (MvPolynomial.X i : MvPolynomial (Fin 1) (PowerSeries K)) ^ k from funext fun i ↦ by
      rw [Fin.eq_zero i, hF0, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
        map_sub, map_one, map_mul, sub_mul, one_mul]; ring,
      PaperLib.MvPolynomial.multivariateResultant_diagonal_const]; simp
  let A : Hypermatrix (k + 1) (Fin 1) K := fun _ ↦ c
  have hFA : F = hypermatrixForm A := funext fun i ↦ by
    rw [Fin.eq_zero i, hF0, hypermatrixForm_def]
    simp only [A, Finset.univ_unique, Finset.sum_singleton]
    rw [show (default : Fin k → Fin 1) = fun _ ↦ 0 from funext fun _ ↦ Fin.eq_zero _]; simp
  have hsqh : A.shaoQiHuTraceSum d = c ^ d := by
    rw [shaoQiHuTraceSum_def]
    let L₀ : RootedTupleFamily (Fin 1) (k + 1) d := ⟨fun _ ↦ List.replicate d (fun _ ↦ 0), by simp⟩
    rw [Finset.sum_eq_single L₀
      (fun L _ hL ↦ False.elim <| hL <| Subtype.ext <| funext fun i ↦ by
        rw [Fin.eq_zero i]; exact List.eq_replicate_iff.mpr
          ⟨by simpa [Finset.univ_unique] using L.property, fun α _ ↦ funext fun t ↦ Fin.eq_zero
              (α t)⟩)
      (fun habs ↦ absurd (Finset.mem_univ L₀) habs)]
    have harc : rootedTupleArcMult L₀ 0 0 = d * k := by
      simp [rootedTupleArcMult_def, L₀, List.map_replicate, List.sum_replicate,
        Finset.filter_true_of_mem]
    have hsum : ∑ u : Fin 1, ∑ v : Fin 1, rootedTupleArcMult L₀ u v = d * k := by
      simp [Finset.univ_unique, Fin.default_eq_zero, harc]
    have hwc : rootedTupleWalkCount L₀ = 1 := by
      rw [rootedTupleWalkCount_def,
        ← card_closed_walks_eq (dec := Classical.decEq (Fin 1)) (rootedTupleArcMult L₀) hsum
          (Nat.mul_pos hd hk).ne' (fun _ ↦ True) fun _ ↦
          ⟨fun _ ↦ ⟨Subsingleton.elim _ _, fun u v ↦ by
            rw [Fin.eq_zero u, Fin.eq_zero v, harc]
            exact (congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun _ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.eq_zero])).trans
              (by simp)⟩, fun _ ↦ trivial⟩]; simp
    rw [show rootedTupleArcFactProd L₀ = (d * k).factorial by
        simp [rootedTupleArcFactProd_def, Finset.univ_unique, Fin.default_eq_zero, harc],
      show rootedTupleOutdegFactProd L₀ = (d * k).factorial by
        simp [rootedTupleOutdegFactProd_def, Finset.univ_unique, Fin.default_eq_zero, harc],
      show rootedTupleEntryProd A L₀ = c ^ d by
        simp [rootedTupleEntryProd_def, L₀, A, Finset.univ_unique, List.map_replicate,
          List.prod_replicate],
      hwc, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul, Nat.cast_one,
      mul_one]
  have hms := morozovShakirovTrace_hypermatrixForm_eq hk hd A
  rw [← hFA, hsqh] at hms; push_cast at hms
  rw [hdef, PowerSeries.logOf_one_sub_C_mul_X, map_neg, PowerSeries.coeff_mk, Rat.smul_def,
    Rat.cast_inv, Rat.cast_natCast, mul_neg, neg_neg, ← hms]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

end Hypermatrix
