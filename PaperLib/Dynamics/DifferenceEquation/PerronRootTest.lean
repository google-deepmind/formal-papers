module

public import PaperLib.Dynamics.DifferenceEquation.Clark
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Sort

import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Pituk's Sharp Perron Root Test for Nonautonomous Linear Difference Equations

Asymptotic spectral growth theory for nonautonomous $k$th-order homogeneous linear difference
equations $x_{n+k} + \sum_{i=0}^{k-1} p_i(n) x_{n+k-1-i} = 0$ ($n \in \mathbb{N}$) with
$\lim_{n \to \infty} p_i(n) = q_i$:

1. **Nonautonomous linear lag recurrences, sliding state vectors, and limiting characteristic
   polynomial**: `Dynamics.IsLinearLagSolution`, `Dynamics.lagState`,
   `Dynamics.lagState_ne_zero_of_isLinearLagSolution`, and `Dynamics.limitCharpoly`.
2. **Schur triangularization and modulus-layer filtration**: unitary upper-triangular reduction
   `Dynamics.exists_schur_tri_diag_aeval` and rescaled modulus-layer dominance
   `Dynamics.exists_dominant_layer_of_schur` without distinct-modulus assumptions.
3. **Pituk's sharp Perron root-test theorem**: for any solution $(x_n)_{n \in \mathbb{N}}$ over
   $\mathbb{C}$ or $\mathbb{R}$ not eventually zero, $\|X_n\|^{1/n} \to |\lambda|$ and
   $\limsup_{n \to \infty} |x_n|^{1/n} = |\lambda|$ for a complex root $\lambda$ of
   `limitCharpoly q` (`Dynamics.tendsto_norm_lagState_rpow_of_isLinearLagSolution`,
   `Dynamics.pituk_limsup_norm_rpow_of_isLinearLagSolution`,
   `Dynamics.pituk_limsup_abs_rpow_of_isLinearLagSolution_real`).

## Main declarations

- `Dynamics.IsLinearLagSolution`, `Dynamics.lagState`,
  `Dynamics.lagState_ne_zero_of_isLinearLagSolution`, `Dynamics.limitCharpoly`,
  `Dynamics.limitCharpoly_monic`, `Dynamics.companionOfCoeff`, `Dynamics.pertMatrixOfCoeff`,
  `Dynamics.diagPowMatrix`, `Dynamics.layerNorm`.
- `Dynamics.exists_schur_tri_diag_aeval`, `Dynamics.exists_dominant_layer_of_schur`.
- `Dynamics.tendsto_norm_lagState_rpow_of_isLinearLagSolution`,
  `Dynamics.pituk_limsup_norm_rpow_of_isLinearLagSolution`,
  `Dynamics.pituk_limsup_abs_rpow_of_isLinearLagSolution_real`.

## References

* Erkan Taşdemir, Melih Göcen, Yüksel Soykan, *Global Dynamical Behaviours and Periodicity of a
  Certain Quadratic-Rational Difference Equation with Delay*, arXiv:2112.09983 (2021) (source
  licensed under CC BY 4.0).
-/
public section

open Filter
open scoped Topology Matrix Polynomial

namespace Dynamics
/-! ### 1. Nonautonomous linear lag recurrences, state vectors, and characteristic polynomials -/
section LinearLagDefinitions
variable {R : Type*} {k : ℕ}
/-- A sequence `x : ℕ → R` is a solution of the nonautonomous `k`th-order homogeneous linear
difference equation $x_{n+k} + \sum_{i=0}^{k-1} p_i(n) x_{n+k-1-i} = 0$ if this identity holds
for every `n : ℕ`. -/
@[expose] def IsLinearLagSolution [AddCommMonoid R] [Mul R]
    (p : Fin k → ℕ → R) (x : ℕ → R) : Prop :=
  ∀ n : ℕ, x (n + k) + ∑ i : Fin k, p i n * x (n + k - 1 - i.val) = 0

/-- Definitional unfolding of `Dynamics.IsLinearLagSolution`. -/
theorem isLinearLagSolution_def [AddCommMonoid R] [Mul R] (p : Fin k → ℕ → R) (x : ℕ → R) :
    IsLinearLagSolution p x =
      ∀ n : ℕ, x (n + k) + ∑ i : Fin k, p i n * x (n + k - 1 - i.val) = 0 := rfl

@[simp, grind =]
theorem isLinearLagSolution_iff [AddCommMonoid R] [Mul R] {p : Fin k → ℕ → R} {x : ℕ → R} :
    IsLinearLagSolution p x ↔
      ∀ n : ℕ, x (n + k) + ∑ i : Fin k, p i n * x (n + k - 1 - i.val) = 0 := Iff.rfl

/-- Applying `IsLinearLagSolution` at time step `n`. -/
theorem IsLinearLagSolution.apply [AddCommMonoid R] [Mul R] {p : Fin k → ℕ → R} {x : ℕ → R}
    (hx : IsLinearLagSolution p x) (n : ℕ) :
    x (n + k) + ∑ i : Fin k, p i n * x (n + k - 1 - i.val) = 0 := hx n

/-- Shifting time forward by `m` turns a solution for `p` into a solution for
`fun i n ↦ p i (m + n)`. -/
theorem IsLinearLagSolution.shift [AddCommMonoid R] [Mul R] {p : Fin k → ℕ → R} {x : ℕ → R}
    (hx : IsLinearLagSolution p x) (m : ℕ) :
    IsLinearLagSolution (fun i n ↦ p i (m + n)) (fun n ↦ x (m + n)) := by
  intro n; dsimp only
  have h1 : m + (n + k) = (m + n) + k := by omega
  rw [h1]
  have h2 : (∑ i : Fin k, p i (m + n) * x (m + (n + k - 1 - i.val))) =
      ∑ i : Fin k, p i (m + n) * x ((m + n) + k - 1 - i.val) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; omega
  rw [h2]; exact hx (m + n)

/-- Any solution of a `k`th-order linear homogeneous recurrence that is not eventually zero must
have order `1 ≤ k`. -/
theorem one_le_of_isLinearLagSolution_of_not_eventually_zero [AddCommMonoid R] [Mul R]
    {p : Fin k → ℕ → R} {x : ℕ → R} (hx : IsLinearLagSolution p x)
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  refine hnot (Eventually.of_forall fun n ↦ ?_)
  simpa using hx n

/-- Real-to-complex lifting equivalence for `IsLinearLagSolution`. -/
theorem isLinearLagSolution_ofReal_iff {p : Fin k → ℕ → ℝ} {x : ℕ → ℝ} :
    IsLinearLagSolution (fun i n ↦ (p i n : ℂ)) (fun n ↦ (x n : ℂ)) ↔
      IsLinearLagSolution p x := by
  simp only [isLinearLagSolution_iff]
  refine forall_congr' fun n ↦ ?_
  norm_cast

/-- The sliding `k`-component lag state vector
$X_n = (x_{n+k-1}, x_{n+k-2}, \dots, x_n) \in R^k$. -/
@[expose] def lagState (k : ℕ) (x : ℕ → R) (n : ℕ) : Fin k → R :=
  fun i ↦ x (n + k - 1 - i.val)

/-- Definitional unfolding of `Dynamics.lagState`. -/
theorem lagState_def (k : ℕ) (x : ℕ → R) (n : ℕ) :
    lagState k x n = fun i : Fin k ↦ x (n + k - 1 - i.val) := rfl

@[simp, grind =]
theorem lagState_apply (k : ℕ) (x : ℕ → R) (n : ℕ) (i : Fin k) :
    lagState k x n i = x (n + k - 1 - i.val) := rfl

/-- If `x` solves a homogeneous linear recurrence of order `k` and is not eventually zero, then
its sliding lag state `lagState k x n` is nonzero at every time `n : ℕ`. -/
theorem lagState_ne_zero_of_isLinearLagSolution [NonUnitalNonAssocSemiring R]
    {p : Fin k → ℕ → R} {x : ℕ → R} (hx : IsLinearLagSolution p x)
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0) (n : ℕ) :
    lagState k x n ≠ 0 := by
  intro hzero
  have hk : 1 ≤ k := one_le_of_isLinearLagSolution_of_not_eventually_zero hx hnot
  have hvanish : ∀ r : ℕ, x (n + r) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r < k
      · let idx : Fin k := ⟨k - 1 - r, by omega⟩
        have hidx := congr_fun hzero idx
        simp only [lagState_apply, Pi.zero_apply, idx] at hidx
        have heq : n + k - 1 - (k - 1 - r) = n + r := by omega
        rwa [heq] at hidx
      · let m : ℕ := n + (r - k)
        have hm : m + k = n + r := by omega
        have hrec := hx m
        rw [hm] at hrec
        have hsum : (∑ i : Fin k, p i m * x (n + r - 1 - i.val)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsub : n + r - 1 - i.val = n + (r - 1 - i.val) := by omega
          rw [hsub, ih (r - 1 - i.val) (by omega), mul_zero]
        rw [hsum, add_zero] at hrec
        exact hrec
  refine hnot (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
  have hmd : n + (m - n) = m := by omega
  rw [← hmd]; exact hvanish (m - n)

/-- Embedding `ℕ → ℝ` into `ℕ → ℂ` preserves the supremum norm of `lagState`. -/
theorem norm_lagState_ofReal (k : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    ‖lagState k (fun m ↦ (x m : ℂ)) n‖ = ‖lagState k x n‖ := by
  simp only [Pi.norm_def, lagState_apply, Complex.nnNorm_real]

/-- The limiting characteristic polynomial
$\lambda^k + \sum_{i=0}^{k-1} q_i \lambda^{k-1-i} \in R[X]$ associated to `q : Fin k → R`. -/
@[expose] noncomputable def limitCharpoly [Semiring R] (q : Fin k → R) : R[X] :=
  Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (q i) * Polynomial.X ^ (k - 1 - i.val)

/-- Definitional unfolding of `Dynamics.limitCharpoly`. -/
theorem limitCharpoly_def [Semiring R] (q : Fin k → R) :
    limitCharpoly q =
      Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (q i) * Polynomial.X ^ (k - 1 - i.val) := rfl

/-- `limitCharpoly q` is monic of degree `k` over any semiring `R`. -/
theorem limitCharpoly_monic [Semiring R] (q : Fin k → R) : (limitCharpoly q).Monic := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [limitCharpoly_def]
  · rw [limitCharpoly_def, add_comm]
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one k ?_ ?_
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_X_pow_le k))
      refine (Polynomial.natDegree_sum_le (Finset.univ : Finset (Fin k))
        (fun i : Fin k ↦ Polynomial.C (q i) * Polynomial.X ^ (k - 1 - i.val))).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨by omega, fun i _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · have hcoeff : ∀ (s : Finset (Fin k)) (g : Fin k → R[X]),
          (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, hcoeff]
      have h0 :
          (∑ i : Fin k, (Polynomial.C (q i) * Polynomial.X ^ (k - 1 - i.val)).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · omega
        · rfl
      rw [h0, zero_add]

/-- `limitCharpoly q` is nonzero over any nontrivial semiring `R`. -/
theorem limitCharpoly_ne_zero [Semiring R] [Nontrivial R] (q : Fin k → R) :
    limitCharpoly q ≠ 0 :=
  (limitCharpoly_monic q).ne_zero

/-- Mapping `limitCharpoly q` along `ℝ →+* ℂ` yields `limitCharpoly (fun i ↦ (q i : ℂ))`. -/
theorem limitCharpoly_map_ofReal (q : Fin k → ℝ) :
    (limitCharpoly q).map (algebraMap ℝ ℂ) = limitCharpoly (fun i ↦ (q i : ℂ)) := by
  simp [limitCharpoly_def, Polynomial.map_sum]

/-- Evaluation of `limitCharpoly q` on `ℂ` agrees with `limitCharpoly (fun i ↦ (q i : ℂ))`. -/
theorem aeval_limitCharpoly_ofReal_iff (q : Fin k → ℝ) (z : ℂ) :
    Polynomial.aeval z (limitCharpoly q) = 0 ↔
      Polynomial.aeval z (limitCharpoly fun i ↦ (q i : ℂ)) = 0 := by
  rw [← limitCharpoly_map_ofReal, Polynomial.aeval_map_algebraMap]

/-- When `1 ≤ k` and the constant term `q ⟨k - 1, _⟩` is nonzero, every root of
`limitCharpoly q` in a commutative ring is nonzero. -/
theorem ne_zero_of_aeval_limitCharpoly_eq_zero [CommRing R]
    {q : Fin k → R} (hk : 1 ≤ k) (hq : q ⟨k - 1, by omega⟩ ≠ 0)
    {z : R} (hz : Polynomial.aeval z (limitCharpoly q) = 0) : z ≠ 0 := by
  intro hz0
  subst hz0
  rw [limitCharpoly_def, map_add, map_pow, Polynomial.aeval_X, zero_pow (by omega), zero_add,
    map_sum] at hz
  have hsum : (∑ i : Fin k, Polynomial.aeval (0 : R)
      (Polynomial.C (q i) * Polynomial.X ^ (k - 1 - i.val))) = q ⟨k - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp
    · intro i _ hne
      have hne' : i.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      simp [zero_pow (show k - 1 - i.val ≠ 0 by omega)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum] at hz
  exact hq hz

end LinearLagDefinitions

/-! ### 2. Companion matrix system, triangular rescaling, and modulus-layer dominance -/

section CompanionSystem

/-- Top-row companion matrix `Matrix.clarkCompanion (-q)` with characteristic polynomial
`limitCharpoly q`. -/
@[expose] def companionOfCoeff {R : Type*} [Ring R] {m : ℕ} (q : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.clarkCompanion (-q)

/-- Definitional unfolding of `Dynamics.companionOfCoeff`. -/
theorem companionOfCoeff_def {R : Type*} [Ring R] {m : ℕ} (q : Fin (m + 1) → R) :
    companionOfCoeff q = Matrix.clarkCompanion (-q) := rfl

/-- The characteristic polynomial of `companionOfCoeff q` equals `limitCharpoly q`. -/
theorem charpoly_companionOfCoeff {R : Type*} [CommRing R] {m : ℕ} (q : Fin (m + 1) → R) :
    (companionOfCoeff q).charpoly = limitCharpoly q := by
  rw [companionOfCoeff_def, Matrix.charpoly_clarkCompanion, limitCharpoly_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Pi.neg_apply, neg_mul]

/-- Top-row perturbation matrix encoding the discrepancy `q j - p j n`. -/
@[expose] def pertMatrixOfCoeff {R : Type*} [Ring R] {m : ℕ}
    (p : Fin (m + 1) → ℕ → R) (q : Fin (m + 1) → R) (n : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (q j - p j n) (fun _ ↦ 0) i

/-- State-space recurrence `X_{n+1} = (C_q + E_n) X_n` for `IsLinearLagSolution p x`. -/
theorem lagState_succ_eq_add_mulVec {R : Type*} [CommRing R] {m : ℕ}
    {p : Fin (m + 1) → ℕ → R} {x : ℕ → R} (hx : IsLinearLagSolution p x)
    (q : Fin (m + 1) → R) (n : ℕ) :
    lagState (m + 1) x (n + 1) =
      (companionOfCoeff q + pertMatrixOfCoeff p q n) *ᵥ lagState (m + 1) x n := by
  ext i
  rw [Matrix.add_mulVec, Pi.add_apply]
  cases i using Fin.cases with
  | zero =>
    have h1 : (companionOfCoeff q *ᵥ lagState (m + 1) x n) 0 =
        ∑ j : Fin (m + 1), -q j * x (n + m - j.val) := by
      simp [companionOfCoeff_def, Matrix.clarkCompanion_mulVec, lagState_apply]
    have h2 : (pertMatrixOfCoeff p q n *ᵥ lagState (m + 1) x n) 0 =
        ∑ j : Fin (m + 1), (q j - p j n) * x (n + m - j.val) := by
      simp [pertMatrixOfCoeff, Matrix.mulVec, dotProduct, lagState_apply]
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hsum : (∑ j : Fin (m + 1), (-q j * x (n + m - j.val) +
        (q j - p j n) * x (n + m - j.val))) =
        -∑ j : Fin (m + 1), p j n * x (n + m - j.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    have hrec := hx n
    have hidx : n + (m + 1) = (n + 1) + (m + 1) - 1 - 0 := by omega
    rw [hidx] at hrec
    have hsum' : (∑ i : Fin (m + 1), p i n * x ((n + 1) + (m + 1) - 1 - 0 - 1 - i.val)) =
        ∑ j : Fin (m + 1), p j n * x (n + m - j.val) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; omega
    rw [hsum'] at hrec
    simp only [lagState_apply, Fin.val_zero]
    exact eq_neg_of_add_eq_zero_left hrec
  | succ i' =>
    have h1 : (companionOfCoeff q *ᵥ lagState (m + 1) x n) i'.succ =
        lagState (m + 1) x n i'.castSucc := by
      simp [companionOfCoeff_def, Matrix.clarkCompanion_mulVec, Fin.init]
    have h2 : (pertMatrixOfCoeff p q n *ᵥ lagState (m + 1) x n) i'.succ = 0 := by
      simp [pertMatrixOfCoeff, Matrix.mulVec, dotProduct]
    rw [h1, h2, add_zero]
    simp only [lagState_apply, Fin.val_succ, Fin.val_castSucc]
    congr 1; omega

/-- Convergence of the perturbation matrix `pertMatrixOfCoeff p q n` to `0` as `n → ∞`. -/
theorem tendsto_pertMatrixOfCoeff {m : ℕ} {p : Fin (m + 1) → ℕ → ℂ} {q : Fin (m + 1) → ℂ}
    (hp : ∀ i, Tendsto (p i) atTop (𝓝 (q i))) :
    Tendsto (pertMatrixOfCoeff p q) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  cases i using Fin.cases with
  | zero => simpa [pertMatrixOfCoeff] using (tendsto_const_nhds (x := q j)).sub (hp j)
  | succ i' => simp [pertMatrixOfCoeff]

private lemma eigenvector_last_ne_zero {m : ℕ} (q : Fin (m + 1) → ℂ) {lam : ℂ}
    {w : Fin (m + 1) → ℂ} (hw_ne : w ≠ 0) (hw_eig : companionOfCoeff q *ᵥ w = lam • w) :
    w (Fin.last m) ≠ 0 := by
  intro hlast
  refine hw_ne (funext fun i ↦ ?_)
  have hdown : ∀ d : ℕ, (hd : d ≤ m) → w ⟨m - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero => intro _; simpa [Fin.last] using hlast
    | succ d ih =>
      intro hd
      let idx : Fin m := ⟨m - (d + 1), by omega⟩
      have hrow := congr_fun hw_eig idx.succ
      rw [companionOfCoeff_def, Matrix.clarkCompanion_mulVec, Fin.cons_succ] at hrow
      have hsucc : idx.succ = ⟨m - d, by omega⟩ := by ext; dsimp [idx]; omega
      rw [Pi.smul_apply, hsucc, ih (by omega), smul_zero] at hrow
      exact hrow
  have hid : (⟨m - (m - i.val), by omega⟩ : Fin (m + 1)) = i := by ext; dsimp; omega
  rw [← hid]
  exact hdown (m - i.val) (by omega)

end CompanionSystem

section TriangularRescaling

/-- Diagonal scaling matrix `diag(1, δ, δ², ..., δ^m)` over `ℂ`. -/
@[expose] def diagPowMatrix {m : ℕ} (δ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (m + 1) ↦ (δ : ℂ) ^ i.val

/-- Definitional unfolding of `Dynamics.diagPowMatrix`. -/
theorem diagPowMatrix_def {m : ℕ} (δ : ℝ) :
    diagPowMatrix (m := m) δ = Matrix.diagonal fun i : Fin (m + 1) ↦ (δ : ℂ) ^ i.val := rfl

/-- Product law `diagPowMatrix δ₁ * diagPowMatrix δ₂ = diagPowMatrix (δ₁ * δ₂)`. -/
lemma diagPowMatrix_mul_diagPowMatrix {m : ℕ} (δ₁ δ₂ : ℝ) :
    diagPowMatrix (m := m) δ₁ * diagPowMatrix (m := m) δ₂ = diagPowMatrix (m := m) (δ₁ * δ₂) := by
  rw [diagPowMatrix_def, diagPowMatrix_def, diagPowMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_pow]
  · simp [hij]

/-- Coordinate action `(diagPowMatrix δ *ᵥ v) i = (δ : ℂ) ^ i.val * v i`. -/
lemma mulVec_diagPowMatrix_apply {m : ℕ} (δ : ℝ) (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    (diagPowMatrix (m := m) δ *ᵥ v) i = (δ : ℂ) ^ i.val * v i := by
  simp [diagPowMatrix_def, Matrix.mulVec_diagonal]

/-- Right-inverse identity `diagPowMatrix δ * diagPowMatrix δ⁻¹ = 1` for `δ ≠ 0`. -/
lemma diagPowMatrix_mul_inv {m : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    diagPowMatrix (m := m) δ * diagPowMatrix (m := m) δ⁻¹ = 1 := by
  rw [diagPowMatrix_mul_diagPowMatrix, mul_inv_cancel₀ hδ, diagPowMatrix_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Left-inverse identity `diagPowMatrix δ⁻¹ * diagPowMatrix δ = 1` for `δ ≠ 0`. -/
lemma inv_mul_diagPowMatrix {m : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    diagPowMatrix (m := m) δ⁻¹ * diagPowMatrix (m := m) δ = 1 := by
  simpa [inv_inv] using diagPowMatrix_mul_inv (m := m) (inv_ne_zero hδ)

/-- Entrywise formula for conjugating `T` by `diagPowMatrix δ`. -/
lemma rescaleUpperTriangular_apply {m : ℕ} (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (δ : ℝ) (i j : Fin (m + 1)) :
    (diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) i j =
      ((δ⁻¹ : ℂ) ^ i.val) * T i j * ((δ : ℂ) ^ j.val) := by
  rw [diagPowMatrix_def, diagPowMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Complex.ofReal_inv, mul_assoc]

private lemma rescaleUpperTriangular_diag {m : ℕ} (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (m + 1)) :
    (diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) i i = T i i := by
  rw [rescaleUpperTriangular_apply, mul_comm (((δ : ℂ)⁻¹) ^ i.val), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hδ), one_pow, mul_one]

private lemma rescaleUpperTriangular_isUpperTriangular {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hT : T.IsUpperTriangular) (δ : ℝ) :
    (diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ).IsUpperTriangular := by
  intro i j hij
  rw [rescaleUpperTriangular_apply, hT hij, mul_zero, zero_mul]

/-- Any upper-triangular complex matrix can be diagonally rescaled to make every strict-upper row
sum smaller than any given `ε > 0`. -/
lemma exists_rescaleUpperTriangular_small_superdiag {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hT : T.IsUpperTriangular)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      let S := diagPowMatrix δ⁻¹ * T * diagPowMatrix δ
      S.IsUpperTriangular ∧
      (∀ i : Fin (m + 1), S i i = T i i) ∧
      (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j‖ < ε) := by
  let M : ℝ := 1 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖T i j‖
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖T i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let δ : ℝ := min (1 / 2) (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ ε / (2 * M) := min_le_right _ _
  refine ⟨δ, hδ_pos, hδ_lt_one, rescaleUpperTriangular_isUpperTriangular hT δ,
    fun i ↦ rescaleUpperTriangular_diag T hδ_pos.ne' i, fun i ↦ ?_⟩
  let S := diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
      ‖S i j‖ ≤ δ * ‖T i j‖ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hij : i.val < j.val := hj.2
    dsimp only [S]
    rw [rescaleUpperTriangular_apply, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hpow : δ⁻¹ ^ i.val * δ ^ j.val = δ ^ (j.val - i.val) := by
      have hj_eq : j.val = i.val + (j.val - i.val) := by omega
      rw [hj_eq, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ_pos.ne', one_pow, one_mul,
        Nat.add_sub_cancel_left]
    rw [mul_right_comm, hpow]
    have hpow_le : δ ^ (j.val - i.val) ≤ δ := by
      simpa using pow_le_pow_of_le_one hδ_pos.le hδ_lt_one.le (show 1 ≤ j.val - i.val by omega)
    exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j‖
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), δ * ‖T i j‖ :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j : Fin (m + 1), δ * ‖T i j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun j : Fin (m + 1) ↦ i < j) Finset.univ)
          fun _ _ _ ↦ mul_nonneg hδ_pos.le (norm_nonneg _)
    _ = δ * ∑ j : Fin (m + 1), ‖T i j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * M := by
        refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
        have hle1 : ∑ j : Fin (m + 1), ‖T i j‖ ≤
            ∑ a : Fin (m + 1), ∑ j : Fin (m + 1), ‖T a j‖ :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)
        linarith
    _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right hδ_le hM_pos.le
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

end TriangularRescaling

section ModulusLayers

private noncomputable def modSet {m : ℕ} (d : Fin (m + 1) → ℂ) : Finset ℝ :=
  Finset.univ.image (fun i ↦ ‖d i‖)

private lemma modSet_nonempty {m : ℕ} (d : Fin (m + 1) → ℂ) : (modSet d).Nonempty :=
  ⟨‖d 0‖, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- Supremum norm restricted to coordinates `i` whose diagonal modulus `‖d i‖` equals `ρ`. -/
@[expose] noncomputable def layerNorm {m : ℕ} (d : Fin (m + 1) → ℂ) (ρ : ℝ)
    (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ) : ℝ :=
  (Finset.univ.filter fun i : Fin (m + 1) ↦ ‖d i‖ = ρ).sup'
    (let ⟨i, hi⟩ := hρ; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    (fun i ↦ ‖y i‖)

/-- Definitional unfolding of `Dynamics.layerNorm`. -/
theorem layerNorm_def {m : ℕ} (d : Fin (m + 1) → ℂ) (ρ : ℝ)
    (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ) :
    layerNorm d ρ hρ y =
      (Finset.univ.filter fun i : Fin (m + 1) ↦ ‖d i‖ = ρ).sup'
        (let ⟨i, hi⟩ := hρ; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun i ↦ ‖y i‖) := rfl

private lemma layerNorm_nonneg {m : ℕ} (d : Fin (m + 1) → ℂ) (ρ : ℝ)
    (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ) :
    0 ≤ layerNorm d ρ hρ y := by
  obtain ⟨i, hi⟩ := hρ
  exact (norm_nonneg (y i)).trans
    (Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

private lemma norm_le_layerNorm {m : ℕ} (d : Fin (m + 1) → ℂ) (ρ : ℝ)
    (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ)
    {i : Fin (m + 1)} (hi : ‖d i‖ = ρ) :
    ‖y i‖ ≤ layerNorm d ρ hρ y :=
  Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma layerNorm_le_norm {m : ℕ} (d : Fin (m + 1) → ℂ) (ρ : ℝ)
    (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ) :
    layerNorm d ρ hρ y ≤ ‖y‖ := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact norm_le_pi_norm y i

private lemma exists_norm_eq_pi_norm {m : ℕ} (y : Fin (m + 1) → ℂ) :
    ∃ i : Fin (m + 1), ‖y i‖ = ‖y‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦ ‖y j‖)
  refine ⟨i, le_antisymm (norm_le_pi_norm y i) ?_⟩
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (y i)), ← hi]
  intro j
  exact Finset.le_sup' (fun l ↦ ‖y l‖) (Finset.mem_univ j)

private lemma layerNorm_step_bounds {m : ℕ} {d : Fin (m + 1) → ℂ}
    {S E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hS_tri : S.IsUpperTriangular)
    (hS_diag : ∀ i : Fin (m + 1), S i i = d i)
    {ε : ℝ} (_hε : 0 < ε)
    (hS_row : ∀ i : Fin (m + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j‖ < ε)
    (hE_row : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖E i j‖ ≤ ε)
    (ρ : ℝ) (hρ : ∃ i : Fin (m + 1), ‖d i‖ = ρ) (y : Fin (m + 1) → ℂ) :
    ρ * layerNorm d ρ hρ y - 2 * ε * ‖y‖ ≤ layerNorm d ρ hρ ((S + E) *ᵥ y) ∧
      layerNorm d ρ hρ ((S + E) *ᵥ y) ≤ ρ * layerNorm d ρ hρ y + 2 * ε * ‖y‖ := by
  have hcoord : ∀ i : Fin (m + 1),
      ((S + E) *ᵥ y) i = d i * y i +
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j) + (E *ᵥ y) i) := by
    intro i
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsplit : (∑ j : Fin (m + 1), S i j * y j) =
        d i * y i + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS_diag i]
      congr 1
      refine (Finset.sum_subset (f := fun j ↦ S i j * y j)
        (s₁ := Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j))
        (s₂ := Finset.univ.erase i) (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
      · rw [Finset.mem_filter] at hj
        exact Finset.mem_erase.mpr ⟨hj.2.ne', Finset.mem_univ j⟩
      · rw [Finset.mem_erase] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hji : j < i := lt_of_le_of_ne hnot hj.1
        rw [hS_tri hji, zero_mul]
    rw [hsplit, add_assoc]
  have htail : ∀ i : Fin (m + 1),
      ‖(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j) + (E *ᵥ y) i‖ ≤
        2 * ε * ‖y‖ := by
    intro i
    have h1 : ‖∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j‖ ≤
        ε * ‖y‖ := by
      calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j‖
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j * y j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j‖ * ‖y‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _)
        _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), ‖S i j‖) * ‖y‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right (hS_row i).le (norm_nonneg _)
    have h2 : ‖(E *ᵥ y) i‖ ≤ ε * ‖y‖ := by
      rw [Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin (m + 1), E i j * y j‖
          ≤ ∑ j : Fin (m + 1), ‖E i j * y j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (m + 1), ‖E i j‖ * ‖y‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _)
        _ = (∑ j : Fin (m + 1), ‖E i j‖) * ‖y‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right (hE_row i) (norm_nonneg _)
    linarith [norm_add_le
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j) ((E *ᵥ y) i)]
  have hρ_nn : 0 ≤ ρ := let ⟨i, hi⟩ := hρ; hi ▸ norm_nonneg (d i)
  refine ⟨?_, ?_⟩
  · have hmem : (Finset.univ.filter fun i : Fin (m + 1) ↦ ‖d i‖ = ρ).Nonempty :=
      let ⟨i, hi⟩ := hρ; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hmem (fun i ↦ ‖y i‖)
    have hdi₀ : ‖d i₀‖ = ρ := (Finset.mem_filter.mp hi₀_mem).2
    have hlow : ρ * ‖y i₀‖ - 2 * ε * ‖y‖ ≤ ‖((S + E) *ᵥ y) i₀‖ := by
      rw [hcoord i₀]
      have htri := norm_sub_norm_le (d i₀ * y i₀)
        (-((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i₀ < j), S i₀ j * y j) + (E *ᵥ y) i₀))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hdi₀] at htri
      linarith [htail i₀]
    rw [← hi₀_eq] at hlow
    exact hlow.trans (norm_le_layerNorm d ρ hρ ((S + E) *ᵥ y) hdi₀)
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hdi : ‖d i‖ = ρ := (Finset.mem_filter.mp hi).2
    rw [hcoord i]
    calc ‖d i * y i +
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j) + (E *ᵥ y) i)‖
        ≤ ‖d i * y i‖ +
            ‖(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), S i j * y j) + (E *ᵥ y) i‖ :=
          norm_add_le _ _
      _ ≤ ρ * layerNorm d ρ hρ y + 2 * ε * ‖y‖ := by
          rw [norm_mul, hdi]
          linarith [mul_le_mul_of_nonneg_left (norm_le_layerNorm d ρ hρ y hdi) hρ_nn, htail i]

private lemma tendsto_const_rpow_one_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ b ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ b ^ t) 0 := Real.continuousAt_const_rpow hb.ne'
  rw [ContinuousAt, Real.rpow_zero] at hcont
  exact hcont.comp tendsto_one_div_atTop_nhds_zero_nat

private lemma rpow_bounds_of_single_sandwich {a : ℕ → ℝ} {ρ ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < ρ)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hbound : ∀ᶠ n in atTop, (ρ - ε) * a n ≤ a (n + 1) ∧ a (n + 1) ≤ (ρ + ε) * a n) :
    ∀ᶠ n in atTop, ρ - 2 * ε < a n ^ ((1 : ℝ) / (n : ℝ)) ∧
      a n ^ ((1 : ℝ) / (n : ℝ)) < ρ + 2 * ε := by
  have hc₁ : 0 < ρ - ε := sub_pos.mpr hε_lt
  have hc₂ : 0 < ρ + ε := by linarith
  rcases eventually_atTop.mp (hpos.and hbound) with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : 1 ≤ N := le_max_right _ _
  have haN : 0 < a N := (hN₀ N hN_ge).1
  have hgeom : ∀ k : ℕ, (ρ - ε) ^ k * a N ≤ a (N + k) ∧ a (N + k) ≤ (ρ + ε) ^ k * a N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨_, hlow, hhigh⟩ := hN₀ (N + k) (by omega)
      rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 hc₁.le).trans hlow,
        hhigh.trans (mul_le_mul_of_nonneg_left ih.2 hc₂.le)⟩
  let b₁ : ℝ := a N / (ρ - ε) ^ N
  let b₂ : ℝ := a N / (ρ + ε) ^ N
  have hb₁ : 0 < b₁ := div_pos haN (pow_pos hc₁ N)
  have hb₂ : 0 < b₂ := div_pos haN (pow_pos hc₂ N)
  rcases Metric.tendsto_atTop.mp (tendsto_const_rpow_one_div hb₁) (ε / (ρ - ε))
    (div_pos hε_pos hc₁) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp (tendsto_const_rpow_one_div hb₂) (ε / (ρ + ε))
    (div_pos hε_pos hc₂) with ⟨N₂, hN₂⟩
  refine eventually_atTop.mpr ⟨max N (max N₁ N₂), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : 1 ≤ n := hN_pos.trans hnN
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hlow_k, hhigh_k⟩ := hgeom (n - N)
  rw [show N + (n - N) = n by omega] at hlow_k hhigh_k
  have hpow_div : ∀ (c : ℝ), c ≠ 0 → (a N / c ^ N) * c ^ n = a N * c ^ (n - N) := by
    intro c hc
    have hpow : c ^ n = c ^ (n - N) * c ^ N := by rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [hpow, div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ (a N * c ^ (n - N)) (pow_ne_zero N hc)]
  have hlow_n : b₁ * (ρ - ε) ^ n ≤ a n := by rw [hpow_div (ρ - ε) hc₁.ne']; linarith
  have hhigh_n : a n ≤ b₂ * (ρ + ε) ^ n := by rw [hpow_div (ρ + ε) hc₂.ne']; linarith
  have hexp_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have hrpow_low : b₁ ^ ((1 : ℝ) / (n : ℝ)) * (ρ - ε) ≤ a n ^ ((1 : ℝ) / (n : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hlow_n hexp_nn
    rw [Real.mul_rpow hb₁.le (pow_nonneg hc₁.le n), ← Real.rpow_natCast, ← Real.rpow_mul hc₁.le,
      mul_one_div_cancel hn_ne, Real.rpow_one] at h
    exact h
  have hrpow_high : a n ^ ((1 : ℝ) / (n : ℝ)) ≤ b₂ ^ ((1 : ℝ) / (n : ℝ)) * (ρ + ε) := by
    have h := Real.rpow_le_rpow (hN₀ n (hN_ge.trans hnN)).1.le hhigh_n hexp_nn
    rw [Real.mul_rpow hb₂.le (pow_nonneg hc₂.le n), ← Real.rpow_natCast, ← Real.rpow_mul hc₂.le,
      mul_one_div_cancel hn_ne, Real.rpow_one] at h
    exact h
  have hd₁ : |b₁ ^ ((1 : ℝ) / (n : ℝ)) - 1| < ε / (ρ - ε) := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have hd₂ : |b₂ ^ ((1 : ℝ) / (n : ℝ)) - 1| < ε / (ρ + ε) := by
    simpa [Real.dist_eq] using hN₂ n hn2
  have hb₁_gt : 1 - ε / (ρ - ε) < b₁ ^ ((1 : ℝ) / (n : ℝ)) := by linarith [(abs_lt.mp hd₁).1]
  have hb₂_lt : b₂ ^ ((1 : ℝ) / (n : ℝ)) < 1 + ε / (ρ + ε) := by linarith [(abs_lt.mp hd₂).2]
  have hleft : ρ - 2 * ε < a n ^ ((1 : ℝ) / (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hb₁_gt hc₁
    have hsimp : (1 - ε / (ρ - ε)) * (ρ - ε) = ρ - 2 * ε := by field_simp [hc₁.ne']; ring
    linarith
  have hright : a n ^ ((1 : ℝ) / (n : ℝ)) < ρ + 2 * ε := by
    have hmul := mul_lt_mul_of_pos_right hb₂_lt hc₂
    have hsimp : (1 + ε / (ρ + ε)) * (ρ + ε) = ρ + 2 * ε := by field_simp [hc₂.ne']; ring
    linarith
  exact ⟨hleft, hright⟩

private lemma rpow_bound_of_single_ratio_small {a : ℕ → ℝ} {ε : ℝ}
    (hε_pos : 0 < ε)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hbound : ∀ᶠ n in atTop, a (n + 1) ≤ ε * a n) :
    ∀ᶠ n in atTop, a n ^ ((1 : ℝ) / (n : ℝ)) < 2 * ε := by
  rcases eventually_atTop.mp (hpos.and hbound) with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_pos : 1 ≤ N := le_max_right _ _
  have haN : 0 < a N := (hN₀ N hN_ge).1
  have hgeom : ∀ k : ℕ, a (N + k) ≤ ε ^ k * a N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hN₀ (N + k) (by omega)).2
      rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hε_pos.le)
  let b : ℝ := a N / ε ^ N
  have hb : 0 < b := div_pos haN (pow_pos hε_pos N)
  rcases Metric.tendsto_atTop.mp (tendsto_const_rpow_one_div hb) 1 zero_lt_one with ⟨N₁, hN₁⟩
  refine eventually_atTop.mpr ⟨max N N₁, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : 1 ≤ n := hN_pos.trans hnN
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhigh_k := hgeom (n - N)
  rw [show N + (n - N) = n by omega] at hhigh_k
  have hhigh_n : a n ≤ b * ε ^ n := by
    dsimp only [b]
    have hpow : ε ^ n = ε ^ (n - N) * ε ^ N := by rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [hpow, div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ (a N * ε ^ (n - N)) (pow_ne_zero N hε_pos.ne')]
    linarith
  have hexp_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have hrpow_high : a n ^ ((1 : ℝ) / (n : ℝ)) ≤ b ^ ((1 : ℝ) / (n : ℝ)) * ε := by
    have h := Real.rpow_le_rpow (hN₀ n (hN_ge.trans hnN)).1.le hhigh_n hexp_nn
    rw [Real.mul_rpow hb.le (pow_nonneg hε_pos.le n), ← Real.rpow_natCast,
      ← Real.rpow_mul hε_pos.le, mul_one_div_cancel hn_ne, Real.rpow_one] at h
    exact h
  have hd : |b ^ ((1 : ℝ) / (n : ℝ)) - 1| < 1 := by simpa [Real.dist_eq] using hN₁ n hn1
  have hb_lt : b ^ ((1 : ℝ) / (n : ℝ)) < 2 := by linarith [(abs_lt.mp hd).2]
  exact hrpow_high.trans_lt (mul_lt_mul_of_pos_right hb_lt hε_pos)

end ModulusLayers

/-! ### 3. Pituk's sharp Perron root test and Poincaré's ratio theorem -/

section PitukRootTest

/-- Unitary Schur upper-triangularization of `companionOfCoeff q` whose diagonal entries
enumerate the complex roots of `limitCharpoly q`. -/
theorem exists_schur_tri_diag_aeval {m : ℕ} (q : Fin (m + 1) → ℂ) :
    ∃ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ ∧
      (star U * companionOfCoeff q * U).IsUpperTriangular ∧
      (∀ i : Fin (m + 1), Polynomial.aeval ((star U * companionOfCoeff q * U) i i)
        (limitCharpoly q) = 0) ∧
      (∀ z : ℂ, Polynomial.aeval z (limitCharpoly q) = 0 →
        ∃ i : Fin (m + 1), (star U * companionOfCoeff q * U) i i = z) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (companionOfCoeff q)
  have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  rw [charpoly_companionOfCoeff q] at hroots
  refine ⟨U, hU, hT, fun i ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : ((star U * companionOfCoeff q * U) i i) ∈ (limitCharpoly q).roots := by
      rw [hroots]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hisroot := (Polynomial.mem_roots (limitCharpoly_ne_zero q)).mp hmem
    rw [Polynomial.IsRoot] at hisroot
    simpa [Polynomial.aeval_def] using hisroot
  · have hisroot : (limitCharpoly q).IsRoot z := by
      rw [Polynomial.IsRoot]
      simpa [Polynomial.aeval_def] using hz
    have hmem : z ∈ (limitCharpoly q).roots :=
      (Polynomial.mem_roots (limitCharpoly_ne_zero q)).mpr hisroot
    rw [hroots] at hmem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
    exact ⟨i, hi⟩

/-- Existence of a dominant Schur diagonal index `iStar` governing the asymptotic $n$th-root
growth rate of `lagState (m + 1) x n` and arbitrary-precision rescaled layer dominance. -/
theorem exists_dominant_layer_of_schur {m : ℕ}
    {p : Fin (m + 1) → ℕ → ℂ} {q : Fin (m + 1) → ℂ}
    (hp : ∀ i : Fin (m + 1), Tendsto (p i) atTop (𝓝 (q i)))
    {x : ℕ → ℂ} (hx : IsLinearLagSolution p x) (hnot : ¬ ∀ᶠ n in atTop, x n = 0)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (hT : (star U * companionOfCoeff q * U).IsUpperTriangular) :
    let d : Fin (m + 1) → ℂ := fun i ↦ (star U * companionOfCoeff q * U) i i
    ∃ iStar : Fin (m + 1),
      Tendsto (fun n : ℕ ↦ ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖d iStar‖) ∧
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        let _P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ
        let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ⁻¹ * star U
        let y : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pinv *ᵥ lagState (m + 1) x n
        (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
          ‖(diagPowMatrix (m := m) δ⁻¹ * (star U * companionOfCoeff q * U) *
            diagPowMatrix (m := m) δ) i j‖ < ε) ∧
        ∀ᶠ n in atTop,
          ‖y n‖ ≠ 0 ∧
          layerNorm d ‖d iStar‖ ⟨iStar, rfl⟩ (y n) = ‖y n‖ ∧
          (‖d iStar‖ - 2 * ε) * ‖y n‖ ≤ ‖y (n + 1)‖ ∧
          ‖y (n + 1)‖ ≤ (‖d iStar‖ + 2 * ε) * ‖y n‖ := by
  intro d
  let T := star U * companionOfCoeff q * U
  let Lmod : List ℝ := (modSet d).sort (· ≥ ·)
  have hL_nonempty : 0 < Lmod.length :=
    List.length_pos_of_mem ((Finset.mem_sort (· ≥ ·)).mpr
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩))
  let r : ℕ := Lmod.length
  let μ : Fin r → ℝ := fun s ↦ Lmod.get s
  have hμ_mem : ∀ s : Fin r, ∃ i : Fin (m + 1), ‖d i‖ = μ s := fun s ↦ by
    have hm : μ s ∈ Lmod := List.get_mem Lmod s
    rw [Finset.mem_sort] at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  have hμ_surj : ∀ i : Fin (m + 1), ∃ s : Fin r, ‖d i‖ = μ s := fun i ↦ by
    have hm : ‖d i‖ ∈ Lmod := (Finset.mem_sort (· ≥ ·)).mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hm
    exact ⟨s, hs.symm⟩
  have hμ_anti : StrictAnti μ := by
    intro s t hst
    have hge : μ t ≤ μ s :=
      (List.pairwise_iff_get.mp (Finset.pairwise_sort (modSet d) (· ≥ ·))) s t hst
    have hne : μ s ≠ μ t :=
      (List.nodup_iff_injective_get.mp (Finset.sort_nodup (modSet d) (· ≥ ·))).ne hst.ne
    exact lt_of_le_of_ne hge hne.symm
  have hU_left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hX_ne : ∀ n : ℕ, lagState (m + 1) x n ≠ 0 :=
    lagState_ne_zero_of_isLinearLagSolution hx hnot
  -- Construct transformed coordinates `y_δ` for any `ε > 0`
  have hcoord_sys : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ
      let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ⁻¹ * star U
      let y : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pinv *ᵥ lagState (m + 1) x n
      (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
        ‖(diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) i j‖ < ε) ∧
      (∀ n : ℕ, 0 < ‖y n‖) ∧
      (∀ s : Fin r, ∀ᶠ n in atTop,
        μ s * layerNorm d (μ s) (hμ_mem s) (y n) - 2 * ε * ‖y n‖ ≤
          layerNorm d (μ s) (hμ_mem s) (y (n + 1)) ∧
        layerNorm d (μ s) (hμ_mem s) (y (n + 1)) ≤
          μ s * layerNorm d (μ s) (hμ_mem s) (y n) + 2 * ε * ‖y n‖) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_lt, hS_tri, hS_diag, hS_row⟩ :=
      exists_rescaleUpperTriangular_small_superdiag hT hε
    let S := diagPowMatrix δ⁻¹ * T * diagPowMatrix δ
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ
    let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ⁻¹ * star U
    let y : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pinv *ᵥ lagState (m + 1) x n
    have hPinvP : Pinv * P = 1 := by
      calc Pinv * P = diagPowMatrix δ⁻¹ * (star U * U) * diagPowMatrix δ := by
            simp only [Pinv, P, Matrix.mul_assoc]
        _ = 1 := by rw [hU_left, Matrix.mul_one, inv_mul_diagPowMatrix hδ_pos.ne']
    have hPPinv : P * Pinv = 1 := by
      calc P * Pinv = U * (diagPowMatrix δ * diagPowMatrix δ⁻¹) * star U := by
            simp only [P, Pinv, Matrix.mul_assoc]
        _ = 1 := by rw [diagPowMatrix_mul_inv hδ_pos.ne', Matrix.mul_one, hU_right]
    have hPS : Pinv * companionOfCoeff q * P = S := by
      simp only [S, T, Pinv, P, Matrix.mul_assoc]
    have hy_rec : ∀ n : ℕ, y (n + 1) = (S + Pinv * pertMatrixOfCoeff p q n * P) *ᵥ y n := by
      intro n
      dsimp only [y]
      rw [lagState_succ_eq_add_mulVec hx q n, Matrix.mulVec_mulVec, Matrix.mul_add,
        Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      · calc (Pinv * companionOfCoeff q) *ᵥ lagState (m + 1) x n
            = (Pinv * companionOfCoeff q * (P * Pinv)) *ᵥ lagState (m + 1) x n := by
              rw [hPPinv, Matrix.mul_one]
          _ = ((Pinv * companionOfCoeff q * P) * Pinv) *ᵥ lagState (m + 1) x n := by
              simp only [Matrix.mul_assoc]
          _ = (S * Pinv) *ᵥ lagState (m + 1) x n := by rw [hPS]
      · calc (Pinv * pertMatrixOfCoeff p q n) *ᵥ lagState (m + 1) x n
            = (Pinv * pertMatrixOfCoeff p q n * (P * Pinv)) *ᵥ lagState (m + 1) x n := by
              rw [hPPinv, Matrix.mul_one]
          _ = ((Pinv * pertMatrixOfCoeff p q n * P) * Pinv) *ᵥ lagState (m + 1) x n := by
              simp only [Matrix.mul_assoc]
    have hE_tend : Tendsto (fun n : ℕ ↦ Pinv * pertMatrixOfCoeff p q n * P) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_pertMatrixOfCoeff hp)).mul tendsto_const_nhds
    have hE_ev : ∀ᶠ n in atTop, ∀ i : Fin (m + 1),
        ∑ j : Fin (m + 1), ‖(Pinv * pertMatrixOfCoeff p q n * P) i j‖ ≤ ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hball : ∀ ij : Fin (m + 1) × Fin (m + 1), ∃ N : ℕ, ∀ n ≥ N,
          ‖(Pinv * pertMatrixOfCoeff p q n * P) ij.1 ij.2‖ < ε / ((m : ℝ) + 1) := by
        intro ij
        have hij := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hE_tend) ij.1)) ij.2
        rcases Metric.tendsto_atTop.mp hij (ε / ((m : ℝ) + 1)) (div_pos hε hm_pos) with ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ by simpa [dist_zero_right] using hN n hn⟩
      choose N hN using hball
      refine eventually_atTop.mpr ⟨Finset.univ.sup N, fun n hn i ↦ ?_⟩
      calc ∑ j : Fin (m + 1), ‖(Pinv * pertMatrixOfCoeff p q n * P) i j‖
          ≤ ∑ _j : Fin (m + 1), ε / ((m : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦
            (hN (i, j) n ((Finset.le_sup (Finset.mem_univ (i, j))).trans hn)).le
        _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
    refine ⟨δ, hδ_pos, hδ_lt, hS_row, fun n ↦ ?_, fun s ↦ ?_⟩
    · refine norm_pos_iff.mpr fun hy0 ↦ hX_ne n ?_
      dsimp only [y] at hy0
      have hback : P *ᵥ ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) = 0 := by
        rw [hy0, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec] at hback
    · refine hE_ev.mono fun n hEn ↦ ?_
      have hstep := layerNorm_step_bounds hS_tri hS_diag hε hS_row hEn (μ s) (hμ_mem s) (y n)
      rwa [← hy_rec n] at hstep
  let gaps : Finset ℝ := insert 1
    ((Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 < p.2).image
      (fun p ↦ (μ p.1 - μ p.2) / 6))
  have hgaps_pos : ∀ g ∈ gaps, 0 < g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact zero_lt_one
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg'
      exact div_pos (sub_pos.mpr (hμ_anti (Finset.mem_filter.mp hp).2)) (by norm_num)
  let η : ℝ := gaps.min' (Finset.insert_nonempty _ _)
  have hη_pos : 0 < η := hgaps_pos η (Finset.min'_mem _ _)
  have hη_le_gap : ∀ {s t : Fin r}, s < t → η ≤ (μ s - μ t) / 6 := fun hst ↦
    Finset.min'_le _ _ (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(_, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩)))
  let lastS : Fin r := ⟨r - 1, Nat.sub_lt hL_nonempty zero_lt_one⟩
  have hnorm_equiv : ∀ (δ : ℝ) (hδ : 0 < δ),
      let P := U * diagPowMatrix δ
      let Pinv := diagPowMatrix δ⁻¹ * star U
      let y : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pinv *ᵥ lagState (m + 1) x n
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ,
        c₁ * ‖lagState (m + 1) x n‖ ≤ ‖y n‖ ∧ ‖y n‖ ≤ c₂ * ‖lagState (m + 1) x n‖ := by
    intro δ hδ P Pinv y
    have hPPinv : P * Pinv = 1 := by
      calc P * Pinv = U * (diagPowMatrix δ * diagPowMatrix δ⁻¹) * star U := by
            simp only [P, Pinv, Matrix.mul_assoc]
        _ = 1 := by rw [diagPowMatrix_mul_inv hδ.ne', Matrix.mul_one, hU_right]
    let Msum (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ℝ :=
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖A i j‖
    have hMsum_nn : ∀ A, 0 ≤ Msum A := fun A ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hop : ∀ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (v : Fin (m + 1) → ℂ),
        ‖A *ᵥ v‖ ≤ ((m : ℝ) + 1) * (Msum A + 1) * ‖v‖ := fun A v ↦ by
      rw [pi_norm_le_iff_of_nonneg (by have := hMsum_nn A; positivity)]
      intro i
      rw [Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin (m + 1), A i j * v j‖
          ≤ ∑ j : Fin (m + 1), ‖A i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (m + 1), (Msum A + 1) * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            have hAij : ‖A i j‖ ≤ Msum A + 1 := by
              have h1 : ‖A i j‖ ≤ ∑ l : Fin (m + 1), ‖A i l‖ :=
                Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
              have h2 : ∑ l : Fin (m + 1), ‖A i l‖ ≤ Msum A := Finset.single_le_sum
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
              linarith
            exact mul_le_mul hAij (norm_le_pi_norm v j) (norm_nonneg _)
              (by have := hMsum_nn A; positivity)
        _ = ((m : ℝ) + 1) * (Msum A + 1) * ‖v‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    let C₁ : ℝ := ((m : ℝ) + 1) * (Msum P + 1)
    let C₂ : ℝ := ((m : ℝ) + 1) * (Msum Pinv + 1)
    have hC₁ : 0 < C₁ := by have := hMsum_nn P; positivity
    have hC₂ : 0 < C₂ := by have := hMsum_nn Pinv; positivity
    refine ⟨C₁⁻¹, C₂, inv_pos.mpr hC₁, hC₂, fun n ↦ ⟨?_, hop Pinv (lagState (m + 1) x n)⟩⟩
    have hX : lagState (m + 1) x n = P *ᵥ y n := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    exact (inv_mul_le_iff₀ hC₁).mpr (by rw [hX]; exact hop P (y n))
  have hex_layer_for : ∀ (η' : ℝ), 0 < η' → η' ≤ η →
      ∃ (s' : Fin r) (δ' : ℝ), 0 < δ' ∧ δ' < 1 ∧
        let P' := U * diagPowMatrix δ'
        let P'inv := diagPowMatrix δ'⁻¹ * star U
        let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
        (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
          ‖(diagPowMatrix (m := m) δ'⁻¹ * T * diagPowMatrix (m := m) δ') i j‖ < η') ∧
        ∀ᶠ n in atTop,
          ‖y' n‖ ≠ 0 ∧
          layerNorm d (μ s') (hμ_mem s') (y' n) = ‖y' n‖ ∧
          (μ s' - 2 * η') * ‖y' n‖ ≤ ‖y' (n + 1)‖ ∧
          ‖y' (n + 1)‖ ≤ (μ s' + 2 * η') * ‖y' n‖ := by
    intro η' hη'_pos hη'_le
    obtain ⟨δ', hδ'_pos, hδ'_lt, hS'_row, hy'_pos, hy'_step⟩ := hcoord_sys η' hη'_pos
    let P'inv := diagPowMatrix δ'⁻¹ * star U
    let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
    let u' : Fin r → ℕ → ℝ := fun s n ↦
      (Finset.univ.filter fun t : Fin r ↦ t ≤ s).sup'
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩⟩
        (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
    let l' : Fin r → ℕ → ℝ := fun s n ↦
      if h : ∃ t : Fin r, s < t then
        (Finset.univ.filter fun t : Fin r ↦ s < t).sup'
          (let ⟨t, ht⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)
          (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
      else 0
    have hsplit' : ∀ (s : Fin r) (n : ℕ), ‖y' n‖ = max (u' s n) (l' s n) := by
      intro s n
      refine le_antisymm ?_ (max_le
        (Finset.sup'_le _ _ fun t _ ↦ layerNorm_le_norm d (μ t) (hμ_mem t) (y' n))
        (by
          dsimp only [l']
          split_ifs with h
          · exact Finset.sup'_le _ _ fun t _ ↦ layerNorm_le_norm d (μ t) (hμ_mem t) (y' n)
          · exact norm_nonneg (y' n)))
      obtain ⟨i₀, hi₀⟩ := exists_norm_eq_pi_norm (y' n)
      obtain ⟨t₀, ht₀⟩ := hμ_surj i₀
      rw [← hi₀]
      have hle := norm_le_layerNorm d (μ t₀) (hμ_mem t₀) (y' n) ht₀
      by_cases hts : t₀ ≤ s
      · refine hle.trans (le_max_of_le_left ?_)
        change layerNorm d (μ t₀) (hμ_mem t₀) (y' n) ≤ u' s n
        exact Finset.le_sup' (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hts⟩)
      · have hst : s < t₀ := lt_of_not_ge hts
        refine hle.trans (le_max_of_le_right ?_)
        change layerNorm d (μ t₀) (hμ_mem t₀) (y' n) ≤ l' s n
        dsimp only [l']
        split_ifs with h
        · exact Finset.le_sup' (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hst⟩)
        · exact absurd ⟨t₀, hst⟩ h
    have hall' : ∀ᶠ n in atTop, ∀ t : Fin r,
        μ t * layerNorm d (μ t) (hμ_mem t) (y' n) - 2 * η' * ‖y' n‖ ≤
          layerNorm d (μ t) (hμ_mem t) (y' (n + 1)) ∧
        layerNorm d (μ t) (hμ_mem t) (y' (n + 1)) ≤
          μ t * layerNorm d (μ t) (hμ_mem t) (y' n) + 2 * η' * ‖y' n‖ :=
      eventually_all.mpr hy'_step
    have hdich' : ∀ (s : Fin r), 0 < μ s →
        (∀ᶠ n in atTop, l' s n ≤ u' s n) ∨ (∀ᶠ n in atTop, u' s n < l' s n) := by
      intro s _
      by_cases hlt : ∃ t : Fin r, s < t
      · let s1 : Fin r := ⟨s.val + 1, by
          obtain ⟨t, ht⟩ := hlt
          exact Nat.lt_of_le_of_lt ht t.isLt⟩
        have hs_lt_s1 : s < s1 := Nat.lt_succ_self s.val
        have hgap := hη'_le.trans (hη_le_gap hs_lt_s1)
        rcases eventually_atTop.mp hall' with ⟨N, hN⟩
        have hinv_step : ∀ n ≥ N, l' s n ≤ u' s n → l' s (n + 1) ≤ u' s (n + 1) := by
          intro n hn hle
          have hyn_eq : ‖y' n‖ = u' s n := by rw [hsplit' s n, max_eq_left hle]
          obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup'
            (s := Finset.univ.filter fun t : Fin r ↦ t ≤ s)
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩⟩
            (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
          have ht₀_le : t₀ ≤ s := (Finset.mem_filter.mp ht₀_mem).2
          have hμ_ge : μ s ≤ μ t₀ := hμ_anti.antitone ht₀_le
          have hlow := (hN n hn t₀).1
          have ht₀_eq' : u' s n = layerNorm d (μ t₀) (hμ_mem t₀) (y' n) := ht₀_eq
          rw [← ht₀_eq', ← hyn_eq] at hlow
          have hu_next : (μ s - 2 * η') * u' s n ≤ u' s (n + 1) := by
            have h1 : (μ s - 2 * η') * u' s n ≤ μ t₀ * u' s n - 2 * η' * u' s n := by
              have := mul_le_mul_of_nonneg_right hμ_ge (norm_nonneg (y' n))
              rw [hyn_eq] at this
              linarith
            rw [← hyn_eq] at h1
            have hlow' : (μ s - 2 * η') * u' s n ≤ layerNorm d (μ t₀) (hμ_mem t₀) (y' (n + 1)) := by
              have hh := h1.trans hlow
              rwa [hyn_eq] at hh
            exact hlow'.trans (Finset.le_sup'
              (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' (n + 1))) ht₀_mem)
          dsimp only [l']
          simp only [hlt, ↓reduceDIte]
          refine Finset.sup'_le _ _ fun t ht_mem ↦ ?_
          have ht_gt : s < t := (Finset.mem_filter.mp ht_mem).2
          have hs1_le_t : s1 ≤ t := Nat.succ_le_of_lt ht_gt
          have hμ_le : μ t ≤ μ s1 := hμ_anti.antitone hs1_le_t
          have hhigh := (hN n hn t).2
          have hLt_le : layerNorm d (μ t) (hμ_mem t) (y' n) ≤ u' s n :=
            (layerNorm_le_norm d (μ t) (hμ_mem t) (y' n)).trans hyn_eq.le
          have hLt_nn : 0 ≤ layerNorm d (μ t) (hμ_mem t) (y' n) :=
            layerNorm_nonneg d (μ t) (hμ_mem t) (y' n)
          have h2 : μ t * layerNorm d (μ t) (hμ_mem t) (y' n) + 2 * η' * ‖y' n‖ ≤
              (μ s1 + 2 * η') * u' s n := by
            have hμ_mul : μ t * layerNorm d (μ t) (hμ_mem t) (y' n) ≤ μ s1 * u' s n := by
              have hμ1 : 0 ≤ μ t := let ⟨i, hi⟩ := hμ_mem t; hi ▸ norm_nonneg (d i)
              exact mul_le_mul hμ_le hLt_le hLt_nn (hμ1.trans hμ_le)
            rw [hyn_eq]; linarith
          have h3 : (μ s1 + 2 * η') * u' s n ≤ (μ s - 2 * η') * u' s n := by
            have hu_nn : 0 ≤ u' s n := hyn_eq ▸ norm_nonneg (y' n)
            exact mul_le_mul_of_nonneg_right (by linarith) hu_nn
          exact hhigh.trans ((h2.trans h3).trans hu_next)
        by_cases hex : ∃ n ≥ N, l' s n ≤ u' s n
        · left
          obtain ⟨n₀, hn₀_ge, hn₀_le⟩ := hex
          refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          induction k with
          | zero => simpa using hn₀_le
          | succ k ih =>
            rw [show n₀ + (k + 1) = (n₀ + k) + 1 by omega]
            exact hinv_step (n₀ + k) (by omega) (ih (by omega))
        · right
          push Not at hex
          exact eventually_atTop.mpr ⟨N, hex⟩
      · left
        refine Eventually.of_forall fun n ↦ ?_
        dsimp only [l', u']
        simp only [hlt, ↓reduceDIte]
        exact (layerNorm_nonneg d (μ s) (hμ_mem s) (y' n)).trans
          (Finset.le_sup' (s := Finset.univ.filter fun t : Fin r ↦ t ≤ s)
            (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩))
    classical
    let G' : Finset (Fin r) := Finset.univ.filter fun s : Fin r ↦ ∀ᶠ n in atTop, l' s n ≤ u' s n
    have hG'_ne : G'.Nonempty := by
      refine ⟨lastS, Finset.mem_filter.mpr ⟨Finset.mem_univ lastS, Eventually.of_forall fun n ↦ ?_⟩⟩
      have hno_gt : ¬ ∃ t : Fin r, lastS < t := by
        rintro ⟨t, ht⟩
        have hlt : t.val < r := t.isLt
        have hle : lastS.val < t.val := ht
        change r - 1 < t.val at hle
        omega
      change l' lastS n ≤ u' lastS n
      dsimp only [l', u']
      simp only [hno_gt, ↓reduceDIte]
      exact (layerNorm_nonneg d (μ lastS) (hμ_mem lastS) (y' n)).trans
        (Finset.le_sup' (s := Finset.univ.filter fun t : Fin r ↦ t ≤ lastS)
          (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ lastS, le_rfl⟩))
    let s' : Fin r := G'.min' hG'_ne
    have hs'_in : ∀ᶠ n in atTop, l' s' n ≤ u' s' n :=
      (Finset.mem_filter.mp (Finset.min'_mem G' hG'_ne)).2
    have hs'_dom : ∀ᶠ n in atTop,
        layerNorm d (μ s') (hμ_mem s') (y' n) = ‖y' n‖ := by
      have hprev_lt : ∀ t : Fin r, t < s' →
          ∀ᶠ n in atTop, layerNorm d (μ t) (hμ_mem t) (y' n) < ‖y' n‖ := by
        intro t hts
        have ht_not_G : t ∉ G' := fun hmem ↦ not_lt_of_ge (Finset.min'_le G' t hmem) hts
        rw [Finset.mem_filter, not_and] at ht_not_G
        have hμt_pos : 0 < μ t := by
          have hle0 : 0 ≤ μ s' := let ⟨i, hi⟩ := hμ_mem s'; hi ▸ norm_nonneg (d i)
          exact hle0.trans_lt (hμ_anti hts)
        have hlt_ev := (hdich' t hμt_pos).resolve_left (ht_not_G (Finset.mem_univ t))
        refine hlt_ev.mono fun n hn ↦ ?_
        have h1 : layerNorm d (μ t) (hμ_mem t) (y' n) ≤ u' t n := by
          change layerNorm d (μ t) (hμ_mem t) (y' n) ≤
            (Finset.univ.filter fun j : Fin r ↦ j ≤ t).sup' _ _
          exact Finset.le_sup' (s := Finset.univ.filter fun j : Fin r ↦ j ≤ t)
            (fun j ↦ layerNorm d (μ j) (hμ_mem j) (y' n))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩)
        have h2 : l' t n ≤ ‖y' n‖ := by rw [hsplit' t n]; exact le_max_right _ _
        exact (h1.trans_lt hn).trans_le h2
      have hall_prev : ∀ᶠ n in atTop, ∀ t : Fin r, t < s' →
          layerNorm d (μ t) (hμ_mem t) (y' n) < ‖y' n‖ :=
        eventually_all.mpr fun t ↦ by
          by_cases hts : t < s'
          · exact (hprev_lt t hts).mono fun n hn _ ↦ hn
          · exact Eventually.of_forall fun _ h ↦ absurd h hts
      refine (hs'_in.and hall_prev).mono fun n ⟨hle, hlt_prev⟩ ↦ ?_
      have hyn_eq : ‖y' n‖ = u' s' n := by rw [hsplit' s' n, max_eq_left hle]
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.univ.filter fun t : Fin r ↦ t ≤ s')
        ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', le_rfl⟩⟩
        (fun t ↦ layerNorm d (μ t) (hμ_mem t) (y' n))
      have ht₀_le : t₀ ≤ s' := (Finset.mem_filter.mp ht₀_mem).2
      have ht₀_eq' : u' s' n = layerNorm d (μ t₀) (hμ_mem t₀) (y' n) := ht₀_eq
      rw [← hyn_eq] at ht₀_eq'
      have ht₀_eq_s' : t₀ = s' := by
        by_contra hne
        have hlt' : t₀ < s' := lt_of_le_of_ne ht₀_le hne
        have := hlt_prev t₀ hlt'
        linarith
      subst ht₀_eq_s'
      exact ht₀_eq'.symm
    have hs'_dom1 : ∀ᶠ n in atTop, layerNorm d (μ s') (hμ_mem s') (y' (n + 1)) = ‖y' (n + 1)‖ := by
      rcases eventually_atTop.mp hs'_dom with ⟨N, hN⟩
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
    refine ⟨s', δ', hδ'_pos, hδ'_lt, hS'_row, ((hs'_dom.and hs'_dom1).and (hy'_step s')).mono
      fun n ⟨⟨hdom, hdom1⟩, hst⟩ ↦ ?_⟩
    rw [hdom, hdom1] at hst
    exact ⟨(hy'_pos n).ne', hdom, by linarith [hst.1], by linarith [hst.2]⟩
  obtain ⟨sStar, δη, hδη_pos, hδη_lt, _, hη_ev⟩ := hex_layer_for η hη_pos le_rfl
  obtain ⟨iStar, hiStar⟩ := hμ_mem sStar
  let Pηinv := diagPowMatrix δη⁻¹ * star U
  let yη : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pηinv *ᵥ lagState (m + 1) x n
  have hnot_geom : ∀ {A B ρ₁ ρ₂ : ℝ}, 0 < A → 0 ≤ B → 0 ≤ ρ₂ → ρ₂ < ρ₁ →
      (∀ k : ℕ, A * ρ₁ ^ k ≤ B * ρ₂ ^ k) → False := by
    intro A B ρ₁ ρ₂ hA hB hρ₂_nn hρ hle
    have hρ₁_pos : 0 < ρ₁ := hρ₂_nn.trans_lt hρ
    have htend : Tendsto (fun k : ℕ ↦ B * (ρ₂ / ρ₁) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ₂_nn hρ₁_pos.le)
          ((div_lt_one hρ₁_pos).mpr hρ))
    rcases Metric.tendsto_atTop.mp htend (A / 2) (half_pos hA) with ⟨K, hK⟩
    have hKK := hK K le_rfl
    have hnn : 0 ≤ B * (ρ₂ / ρ₁) ^ K :=
      mul_nonneg hB (pow_nonneg (div_nonneg hρ₂_nn hρ₁_pos.le) K)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hKK
    have h1 : A ≤ B * (ρ₂ / ρ₁) ^ K := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hρ₁_pos K)]
      exact hle K
    linarith
  have hs'_eq_sStar : ∀ (η' : ℝ) (hη'_pos : 0 < η') (hη'_le : η' ≤ η),
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
        let P' := U * diagPowMatrix δ'
        let P'inv := diagPowMatrix δ'⁻¹ * star U
        let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
        (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
          ‖(diagPowMatrix (m := m) δ'⁻¹ * T * diagPowMatrix (m := m) δ') i j‖ < η') ∧
        ∀ᶠ n in atTop,
          ‖y' n‖ ≠ 0 ∧
          layerNorm d ‖d iStar‖ ⟨iStar, rfl⟩ (y' n) = ‖y' n‖ ∧
          (‖d iStar‖ - 2 * η') * ‖y' n‖ ≤ ‖y' (n + 1)‖ ∧
          ‖y' (n + 1)‖ ≤ (‖d iStar‖ + 2 * η') * ‖y' n‖ := by
    intro η' hη'_pos hη'_le
    obtain ⟨s', δ', hδ'_pos, hδ'_lt, hS'_row, hev'⟩ := hex_layer_for η' hη'_pos hη'_le
    have hs_eq : s' = sStar := by
      by_contra hne
      let P'inv := diagPowMatrix δ'⁻¹ * star U
      let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
      obtain ⟨c₁, c₂, hc₁, hc₂, hb_η⟩ := hnorm_equiv δη hδη_pos
      obtain ⟨c₁', c₂', hc₁', hc₂', hb'⟩ := hnorm_equiv δ' hδ'_pos
      rcases eventually_atTop.mp (hev'.and hη_ev) with ⟨N, hN⟩
      have hcontra : ∀ {s₁ s₂ : Fin r} {η₁ η₂ c₁₁ c₂₁ c₁₂ c₂₂ : ℝ}
          {y₁ y₂ : ℕ → Fin (m + 1) → ℂ},
          s₁ < s₂ → 0 < η₁ → η₁ ≤ η → 0 < η₂ → η₂ ≤ η →
          0 < c₁₁ → 0 < c₂₁ → 0 < c₁₂ → 0 < c₂₂ → 0 < ‖y₁ N‖ →
          (∀ n, c₁₁ * ‖lagState (m + 1) x n‖ ≤ ‖y₁ n‖ ∧ ‖y₁ n‖ ≤ c₂₁ * ‖lagState (m + 1) x n‖) →
          (∀ n, c₁₂ * ‖lagState (m + 1) x n‖ ≤ ‖y₂ n‖ ∧ ‖y₂ n‖ ≤ c₂₂ * ‖lagState (m + 1) x n‖) →
          (∀ k : ℕ, (μ s₁ - 2 * η₁) * ‖y₁ (N + k)‖ ≤ ‖y₁ (N + k + 1)‖) →
          (∀ k : ℕ, ‖y₂ (N + k + 1)‖ ≤ (μ s₂ + 2 * η₂) * ‖y₂ (N + k)‖) →
          False := by
        intro s₁ s₂ η₁ η₂ c₁₁ c₂₁ c₁₂ c₂₂ y₁ y₂
          hlt hη₁_pos hη₁ hη₂_pos hη₂ hc11 hc21 hc12 hc22 hy1N hb1 hb2 hst1 hst2
        have hgap := hη_le_gap hlt
        let ρ₁ : ℝ := μ s₁ - 2 * η₁
        let ρ₂ : ℝ := μ s₂ + 2 * η₂
        have hρ₂_nn : 0 ≤ ρ₂ := by
          have hle0 : 0 ≤ μ s₂ := let ⟨i, hi⟩ := hμ_mem s₂; hi ▸ norm_nonneg (d i)
          dsimp only [ρ₂]; linarith
        have hρ : ρ₂ < ρ₁ := by dsimp only [ρ₁, ρ₂]; linarith
        have hgeom : ∀ k : ℕ, ρ₁ ^ k * ‖y₁ N‖ ≤ ‖y₁ (N + k)‖ ∧ ‖y₂ (N + k)‖ ≤ ρ₂ ^ k * ‖y₂ N‖ := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ', pow_succ', mul_assoc, mul_assoc]
            exact ⟨(mul_le_mul_of_nonneg_left ih.1 (hρ₂_nn.trans hρ.le)).trans (hst1 k),
              (hst2 k).trans (mul_le_mul_of_nonneg_left ih.2 hρ₂_nn)⟩
        refine hnot_geom (mul_pos (inv_pos.mpr hc21) hy1N)
          (mul_nonneg (inv_nonneg.mpr hc12.le) (norm_nonneg (y₂ N))) hρ₂_nn hρ fun k ↦ ?_
        obtain ⟨h1, h2⟩ := hgeom k
        have hX1 : c₂₁⁻¹ * (ρ₁ ^ k * ‖y₁ N‖) ≤ ‖lagState (m + 1) x (N + k)‖ :=
          (inv_mul_le_iff₀ hc21).mpr (h1.trans (hb1 (N + k)).2)
        have hX2 : ‖lagState (m + 1) x (N + k)‖ ≤ c₁₂⁻¹ * (ρ₂ ^ k * ‖y₂ N‖) :=
          (le_inv_mul_iff₀ hc12).mpr ((hb2 (N + k)).1.trans h2)
        calc c₂₁⁻¹ * ‖y₁ N‖ * ρ₁ ^ k = c₂₁⁻¹ * (ρ₁ ^ k * ‖y₁ N‖) := by ring
          _ ≤ c₁₂⁻¹ * (ρ₂ ^ k * ‖y₂ N‖) := hX1.trans hX2
          _ = c₁₂⁻¹ * ‖y₂ N‖ * ρ₂ ^ k := by ring
      have hy'N : 0 < ‖y' N‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hN N le_rfl).1.1)
      have hyηN : 0 < ‖yη N‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hN N le_rfl).2.1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra hlt hη'_pos hη'_le hη_pos le_rfl hc₁' hc₂' hc₁ hc₂ hy'N hb' hb_η
          (fun k ↦ (hN (N + k) (by omega)).1.2.2.1) (fun k ↦ (hN (N + k) (by omega)).2.2.2.2)
      · exact hcontra hgt hη_pos le_rfl hη'_pos hη'_le hc₁ hc₂ hc₁' hc₂' hyηN hb_η hb'
          (fun k ↦ (hN (N + k) (by omega)).2.2.2.1) (fun k ↦ (hN (N + k) (by omega)).1.2.2.2)
    rw [hs_eq] at hev'
    refine ⟨δ', hδ'_pos, hδ'_lt, hS'_row, hev'.mono fun n ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
    simp only [layerNorm_def, ← hiStar] at h2 ⊢
    rw [← hiStar] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨iStar, ?_, fun ε hε ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases h0 : ‖d iStar‖ = 0
    · rw [h0]
      let η' : ℝ := min η (ε / 8)
      have hη'_pos : 0 < η' := lt_min hη_pos (by linarith)
      obtain ⟨δ', hδ'_pos, _, _, hev'⟩ := hs'_eq_sStar η' hη'_pos (min_le_left _ _)
      let P'inv := diagPowMatrix δ'⁻¹ * star U
      let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
      have hy'_rpow := rpow_bound_of_single_ratio_small (a := fun n ↦ ‖y' n‖)
        (by positivity : 0 < 2 * η')
        (hev'.mono fun n hn ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn.1))
        (hev'.mono fun n hn ↦ by have h4 := hn.2.2.2; rw [h0, zero_add] at h4; exact h4)
      obtain ⟨c₁', _, hc₁', _, hb'⟩ := hnorm_equiv δ' hδ'_pos
      have hc1_ev := eventually_atTop.mpr (Metric.tendsto_atTop.mp
        (tendsto_const_rpow_one_div (inv_pos.mpr hc₁')) 1 zero_lt_one)
      rcases eventually_atTop.mp (hy'_rpow.and hc1_ev) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hy_lt, hc_dist⟩ := hN n hn
      have hc1_lt : (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) < 2 := by
        rw [Real.dist_eq, abs_lt] at hc_dist; linarith
      have hX_le : ‖lagState (m + 1) x n‖ ≤ c₁'⁻¹ * ‖y' n‖ :=
        (le_inv_mul_iff₀ hc₁').mpr (hb' n).1
      have hX_rpow : ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ)) ≤
          (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        have h := Real.rpow_le_rpow (z := (1 : ℝ) / (n : ℝ)) (norm_nonneg _) hX_le (by positivity)
        rw [Real.mul_rpow (inv_nonneg.mpr hc₁'.le) (norm_nonneg _)] at h
        exact h
      have hη'_le : 2 * (2 * η') ≤ ε / 2 := by have := min_le_right η (ε / 8); linarith
      have hy_nonneg : 0 ≤ ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hprod_lt : (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) <
          2 * (ε / 2) :=
        calc (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ))
            ≤ 2 * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hc1_lt.le hy_nonneg
          _ < 2 * (2 * (2 * η')) := mul_lt_mul_of_pos_left hy_lt zero_lt_two
          _ ≤ 2 * (ε / 2) := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      linarith
    · have hpos : 0 < ‖d iStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let η' : ℝ := min η (min (ε / 12) (‖d iStar‖ / 8))
      have hη'_pos : 0 < η' := lt_min hη_pos (lt_min (by linarith) (by linarith))
      have h2η'_lt : 2 * η' < ‖d iStar‖ := by
        have hle := (min_le_right η (min (ε / 12) (‖d iStar‖ / 8))).trans
          (min_le_right (ε / 12) (‖d iStar‖ / 8))
        linarith
      obtain ⟨δ', hδ'_pos, _, _, hev'⟩ := hs'_eq_sStar η' hη'_pos (min_le_left _ _)
      let P'inv := diagPowMatrix δ'⁻¹ * star U
      let y' : ℕ → Fin (m + 1) → ℂ := fun n ↦ P'inv *ᵥ lagState (m + 1) x n
      have hy'_rpow := rpow_bounds_of_single_sandwich (a := fun n ↦ ‖y' n‖) (ε := 2 * η')
        (by positivity) h2η'_lt
        (hev'.mono fun n hn ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn.1))
        (hev'.mono fun n hn ↦ ⟨hn.2.2.1, hn.2.2.2⟩)
      obtain ⟨c₁', c₂', hc₁', hc₂', hb'⟩ := hnorm_equiv δ' hδ'_pos
      let τ : ℝ := ε / (6 * (‖d iStar‖ + ε))
      have hτ_pos : 0 < τ := div_pos hε (by positivity)
      have hτ_lt1 : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hc1_ev := eventually_atTop.mpr (Metric.tendsto_atTop.mp
        (tendsto_const_rpow_one_div (inv_pos.mpr hc₁')) τ hτ_pos)
      have hc2_ev := eventually_atTop.mpr (Metric.tendsto_atTop.mp
        (tendsto_const_rpow_one_div (inv_pos.mpr hc₂')) τ hτ_pos)
      rcases eventually_atTop.mp (hy'_rpow.and (hc1_ev.and hc2_ev)) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨⟨hy_lo, hy_hi⟩, hc1_d, hc2_d⟩ := hN n hn
      have hc1_lt : (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) < 1 + τ := by
        rw [Real.dist_eq, abs_lt] at hc1_d; linarith
      have hc2_gt : 1 - τ < (c₂'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [Real.dist_eq, abs_lt] at hc2_d; linarith
      have hX_lo : (c₂'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) ≤
          ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        have h := Real.rpow_le_rpow (z := (1 : ℝ) / (n : ℝ)) (by positivity)
          ((inv_mul_le_iff₀ hc₂').mpr (hb' n).2) (by positivity)
        rw [Real.mul_rpow (inv_nonneg.mpr hc₂'.le) (norm_nonneg _)] at h
        exact h
      have hX_hi : ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ)) ≤
          (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        have h := Real.rpow_le_rpow (z := (1 : ℝ) / (n : ℝ)) (norm_nonneg _)
          ((le_inv_mul_iff₀ hc₁').mpr (hb' n).1) (by positivity)
        rw [Real.mul_rpow (inv_nonneg.mpr hc₁'.le) (norm_nonneg _)] at h
        exact h
      have hη'_le_e12 : η' ≤ ε / 12 := (min_le_right _ _).trans (min_le_left _ _)
      have h_lo_pos : 0 < ‖d iStar‖ - 4 * η' := by
        have hle := (min_le_right η (min (ε / 12) (‖d iStar‖ / 8))).trans
          (min_le_right (ε / 12) (‖d iStar‖ / 8))
        linarith
      have hτ_mul : τ * (‖d iStar‖ + ε) = ε / 6 := by
        dsimp only [τ]; field_simp [(by positivity : ‖d iStar‖ + ε ≠ 0)]
      have hleft_bd : ‖d iStar‖ - ε <
          (c₂'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        have h1 : (1 - τ) * (‖d iStar‖ - 2 * (2 * η')) <
            (c₂'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) :=
          mul_lt_mul'' hc2_gt hy_lo (by linarith) (by linarith)
        have h2 : (1 - τ) * (‖d iStar‖ - 2 * (2 * η')) =
            ‖d iStar‖ - 4 * η' - τ * (‖d iStar‖ - 4 * η') := by ring
        have h3 : τ * (‖d iStar‖ - 4 * η') ≤ τ * (‖d iStar‖ + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
        linarith
      have hright_bd : (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) <
          ‖d iStar‖ + ε := by
        have h1 : (c₁'⁻¹) ^ ((1 : ℝ) / (n : ℝ)) * ‖y' n‖ ^ ((1 : ℝ) / (n : ℝ)) <
            (1 + τ) * (‖d iStar‖ + 2 * (2 * η')) :=
          mul_lt_mul'' hc1_lt hy_hi (Real.rpow_nonneg (inv_nonneg.mpr hc₁'.le) _) (by positivity)
        have h2 : (1 + τ) * (‖d iStar‖ + 2 * (2 * η')) =
            ‖d iStar‖ + 4 * η' + τ * (‖d iStar‖ + 4 * η') := by ring
        have h3 : τ * (‖d iStar‖ + 4 * η') ≤ τ * (‖d iStar‖ + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · by_cases hle : ε ≤ η
    · exact hs'_eq_sStar ε hε hle
    · obtain ⟨δ', hδ'_pos, hδ'_lt, hS'_row, hev'⟩ := hs'_eq_sStar η hη_pos le_rfl
      refine ⟨δ', hδ'_pos, hδ'_lt, fun i ↦ (hS'_row i).trans (by linarith),
        hev'.mono fun n ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ?_, ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h3
      · exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Pituk's sharp Perron root test (state-space norm form)**: if $x : \mathbb{N} \to \mathbb{C}$
is a solution of `IsLinearLagSolution p x` that is not eventually zero and
`∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i))`, then there exists a root $\lambda \in \mathbb{C}$ of
`limitCharpoly q` such that $\|X_n\|^{1/n} \to |\lambda|$ as $n \to \infty$. -/
theorem tendsto_norm_lagState_rpow_of_isLinearLagSolution {k : ℕ}
    {p : Fin k → ℕ → ℂ} {q : Fin k → ℂ} {x : ℕ → ℂ}
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0) :
    ∃ lam : ℂ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp (one_le_of_isLinearLagSolution_of_not_eventually_zero hx hnot))
  obtain ⟨U, hU, hT_tri, hdiag_root, _⟩ := exists_schur_tri_diag_aeval q
  obtain ⟨iStar, htend, _⟩ := exists_dominant_layer_of_schur hp hx hnot hU hT_tri
  exact ⟨(star U * companionOfCoeff q * U) iStar iStar, hdiag_root iStar, htend⟩

/-- **Pituk's sharp Perron root test (scalar limsup form)**: under the hypotheses of
`tendsto_norm_lagState_rpow_of_isLinearLagSolution`, there exists a root $\lambda \in \mathbb{C}$
of `limitCharpoly q` such that $\|X_n\|^{1/n} \to |\lambda|$ and
$\limsup_{n \to \infty} |x_n|^{1/n} = |\lambda|$. -/
theorem pituk_limsup_norm_rpow_of_isLinearLagSolution {k : ℕ}
    {p : Fin k → ℕ → ℂ} {q : Fin k → ℂ} {x : ℕ → ℂ}
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0) :
    ∃ lam : ℂ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) ∧
      Filter.limsup (fun n : ℕ ↦ ‖x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop = ‖lam‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp (one_le_of_isLinearLagSolution_of_not_eventually_zero hx hnot))
  obtain ⟨lam, hroot, htend⟩ := tendsto_norm_lagState_rpow_of_isLinearLagSolution hx hp hnot
  have hle : ∀ n : ℕ, ‖x n‖ ^ ((1 : ℝ) / (n : ℝ)) ≤
      ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ)) := fun n ↦
    Real.rpow_le_rpow (norm_nonneg _)
      (by simpa [lagState_apply] using norm_le_pi_norm (lagState (m + 1) x n) (Fin.last m))
      (by positivity)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ‖x n‖ ^ ((1 : ℝ) / (n : ℝ))) := by
    rcases Metric.tendsto_atTop.mp htend 1 zero_lt_one with ⟨N₁, hN₁⟩
    refine isBoundedUnder_of_eventually_le (a := ‖lam‖ + 1)
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
    have h2 := hN₁ n hn; rw [Real.dist_eq, abs_lt] at h2; linarith [hle n]
  refine ⟨lam, hroot, htend, le_antisymm ?_ ?_⟩
  · calc Filter.limsup (fun n : ℕ ↦ ‖x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop
        ≤ Filter.limsup (fun n : ℕ ↦ ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hle)
            (isCoboundedUnder_le_of_le atTop fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            htend.isBoundedUnder_le
      _ = ‖lam‖ := htend.limsup_eq
  · by_cases h0 : ‖lam‖ = 0
    · rw [h0]
      exact Filter.le_limsup_of_frequently_le
        (Frequently.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hbdd
    · have hpos : 0 < ‖lam‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' : ℝ := min ε (‖lam‖ / 2)
      have hε'_pos : 0 < ε' := lt_min hε (half_pos hpos)
      have hexp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + (m : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) / ((n : ℝ) + (m : ℝ))) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at h1
        refine h1.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        have hden : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
        field_simp [hden]; ring
      have hrpow_lim : Tendsto
          (fun n : ℕ ↦ (‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ))) ^
            ((n : ℝ) / ((n : ℝ) + (m : ℝ)))) atTop (𝓝 ‖lam‖) := by
        simpa [Real.rpow_one] using htend.rpow hexp_lim (Or.inl hpos.ne')
      have hev_gt : ∀ᶠ n in atTop,
          ‖lam‖ - ε' < (‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ))) ^
            ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ∧
          ‖lam‖ - ε' < ‖lagState (m + 1) x n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        rcases Metric.tendsto_atTop.mp hrpow_lim ε' hε'_pos with ⟨N₁, hN₁⟩
        rcases Metric.tendsto_atTop.mp htend ε' hε'_pos with ⟨N₂, hN₂⟩
        refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
        · have h2 := hN₁ n ((le_max_left _ _).trans hn); rw [Real.dist_eq, abs_lt] at h2; linarith
        · have h2 := hN₂ n ((le_max_right _ _).trans hn); rw [Real.dist_eq, abs_lt] at h2; linarith
      have hfreq : ∃ᶠ s in atTop, ‖lam‖ - ε' < ‖x s‖ ^ ((1 : ℝ) / (s : ℝ)) := by
        rw [Filter.frequently_atTop]; intro N
        rcases eventually_atTop.mp
          (hev_gt.and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))) with ⟨N₀, hN₀⟩
        obtain ⟨⟨hgt1, hgt2⟩, hnN, hn_pos⟩ := hN₀ N₀ le_rfl
        obtain ⟨i₀, hi₀⟩ := exists_norm_eq_pi_norm (lagState (m + 1) x N₀)
        let s : ℕ := N₀ + m - i₀.val
        have hs_ge : N₀ ≤ s := by have := Nat.le_of_lt_succ i₀.isLt; omega
        have hs_le : s ≤ N₀ + m := by omega
        have hxs : ‖x s‖ = ‖lagState (m + 1) x N₀‖ := by
          rw [← hi₀, lagState_apply, show N₀ + (m + 1) - 1 - i₀.val = s by omega]
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn_pos hs_ge)
        have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hn_pos
        refine ⟨s, hnN.trans hs_ge, ?_⟩
        rcases le_total 1 ‖lagState (m + 1) x N₀‖ with hge1 | hle1
        · refine hgt1.trans_le ?_
          rw [hxs, ← Real.rpow_mul (norm_nonneg _),
            show ((1 : ℝ) / (N₀ : ℝ)) * ((N₀ : ℝ) / ((N₀ : ℝ) + (m : ℝ))) =
              (1 : ℝ) / ((N₀ : ℝ) + (m : ℝ)) by field_simp [hN0_pos.ne']]
          exact Real.rpow_le_rpow_of_exponent_le hge1
            (one_div_le_one_div_of_le hs_pos (by exact_mod_cast hs_le))
        · refine hgt2.trans_le ?_
          rw [hxs]
          have hX_pos : 0 < ‖lagState (m + 1) x N₀‖ :=
            norm_pos_iff.mpr (lagState_ne_zero_of_isLinearLagSolution hx hnot N₀)
          exact Real.rpow_le_rpow_of_exponent_ge hX_pos hle1
            (one_div_le_one_div_of_le hN0_pos (by exact_mod_cast hs_ge))
      have hlim_ge : ‖lam‖ - ε' ≤ Filter.limsup (fun n : ℕ ↦ ‖x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop :=
        Filter.le_limsup_of_frequently_le (hfreq.mono fun _ h ↦ h.le) hbdd
      have := min_le_left ε (‖lam‖ / 2); linarith

/-- **Pituk's sharp Perron root test (real case)**: if `p : Fin k → ℕ → ℝ` converges componentwise
to `q : Fin k → ℝ` and `x : ℕ → ℝ` solves `IsLinearLagSolution p x` without being eventually zero,
then there exists a complex root $\lambda \in \mathbb{C}$ of `limitCharpoly q` such that
$\lim_{n \to \infty} \|X_n\|^{1/n} = |\lambda|$ and
$\limsup_{n \to \infty} |x_n|^{1/n} = |\lambda|$. -/
theorem pituk_limsup_abs_rpow_of_isLinearLagSolution_real {k : ℕ}
    {p : Fin k → ℕ → ℝ} {q : Fin k → ℝ} {x : ℕ → ℝ}
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0) :
    ∃ lam : ℂ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) ∧
      Filter.limsup (fun n : ℕ ↦ |x n| ^ ((1 : ℝ) / (n : ℝ))) atTop = ‖lam‖ := by
  have hxC : IsLinearLagSolution (fun i n ↦ (p i n : ℂ)) (fun n ↦ (x n : ℂ)) :=
    isLinearLagSolution_ofReal_iff.mpr hx
  have hpC : ∀ i : Fin k, Tendsto (fun n ↦ (p i n : ℂ)) atTop (𝓝 (q i : ℂ)) :=
    fun i ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp (hp i)
  have hnotC : ¬ ∀ᶠ n in atTop, (x n : ℂ) = 0 := fun hev ↦
    hnot (hev.mono fun n hn ↦ Complex.ofReal_eq_zero.mp hn)
  obtain ⟨lam, hroot, htend, hlimsup⟩ :=
    pituk_limsup_norm_rpow_of_isLinearLagSolution hxC hpC hnotC
  refine ⟨lam, (aeval_limitCharpoly_ofReal_iff q lam).mpr hroot, ?_, ?_⟩
  · simpa only [norm_lagState_ofReal] using htend
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hlimsup

end PitukRootTest

end Dynamics
