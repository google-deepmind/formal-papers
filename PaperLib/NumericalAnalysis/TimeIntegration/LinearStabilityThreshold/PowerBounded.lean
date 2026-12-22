module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Three-Way Power-Boundedness Equivalence on $\mathrm{SL}_2(\mathbb{R})$

Developed under standard Lean axioms, spectral and geometric stability characterization for
$2 \times 2$ real matrices of unit determinant, following Blanes, Casas, and Murua:
1. Entrywise and operator-norm power-boundedness `IsPowerBoundedMatrix` along matrix powers $A^n$.
2. Trichotomy on $\mathrm{SL}_2(\mathbb{R})$: $A$ is power-bounded if and only if
   $|\mathrm{tr}(A)/2| < 1$ or $A = \pm I_2$, proved via the Chebyshev trace recurrence and
   nilpotent Jordan normal form at $|\mathrm{tr}(A)/2| = 1$.
3. Equivalence between power-boundedness, complex diagonalizability with unit-modulus eigenvalues
   (`IsDiagModulusOneComplex`), and real similarity to the planar rotation matrix at angle
   $\arccos(\mathrm{tr}(A)/2)$ (`IsSimilarToRotationArccos`).

## Main declarations

- `NumericalAnalysis.IsPowerBoundedMatrix`,
  `NumericalAnalysis.isPowerBoundedMatrix_iff_opNorm_le`: uniform boundedness of matrix powers
  $A^n$ ($n \in \mathbb{N}$).
- `NumericalAnalysis.IsDiagModulusOneComplex`, `NumericalAnalysis.rotationMatrix2`,
  `NumericalAnalysis.IsSimilarToRotationArccos`: complex unit-modulus diagonalizability and
  real arccos-rotation similarity.
- `NumericalAnalysis.isPowerBoundedMatrix_iff_abs_lt_one_or`,
  `NumericalAnalysis.isPowerBoundedMatrix_iff_isSimilarToRotationArccos`,
  `NumericalAnalysis.isPowerBoundedMatrix_iff_isDiagModulusOneComplex`: three-way stability
  equivalence on $\mathrm{SL}_2(\mathbb{R})$.

## References

* Kevin Schäfers, Jacob Finkenrath, Michael Günther, Francesco Knechtli, *Numerical stability of
  force-gradient integrators and their Hessian-free variants in lattice QCD simulations*,
  arXiv:2506.08813 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### 1. Power-Boundedness, Complex Diagonalizability, and Planar Rotations -/

section SL2PowerBounded

/-- A $2 \times 2$ real matrix $A$ is *power-bounded* if its entries remain uniformly bounded
along all powers $A^n$ ($n \in \mathbb{N}$). -/
def IsPowerBoundedMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i j : Fin 2, |(A ^ n) i j| ≤ C

/-- Definitional unfolding of `IsPowerBoundedMatrix`. -/
lemma isPowerBoundedMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPowerBoundedMatrix A = (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i j : Fin 2, |(A ^ n) i j| ≤ C) :=
  rfl

@[simp, grind =] lemma isPowerBoundedMatrix_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPowerBoundedMatrix A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i j : Fin 2, |(A ^ n) i j| ≤ C :=
  Iff.rfl

open scoped Matrix.Norms.Operator in
/-- Equivalence between entrywise power-boundedness and uniform boundedness in the $L^\infty$
matrix operator norm. -/
lemma isPowerBoundedMatrix_iff_opNorm_le {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPowerBoundedMatrix A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C := by
  constructor
  · rintro ⟨C, hC0, hC⟩
    refine ⟨2 * C, by linarith, fun n ↦ ?_⟩
    rw [Matrix.linfty_opNorm_def]
    let B : NNReal := ⟨2 * C, by linarith⟩
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖(A ^ n) i j‖₊ : NNReal) : ℝ) ≤
      (B : ℝ)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    simp only [Fin.sum_univ_two, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, B]
    change |(A ^ n) i 0| + |(A ^ n) i 1| ≤ 2 * C
    linarith [hC n i 0, hC n i 1]
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun n i j ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_linfty_opNorm (A ^ n) i j).trans (hC n)

/-- A $2 \times 2$ real matrix $A$ is *diagonalizable over $\mathbb{C}$ with eigenvalues of
modulus $1$* if there exists $P \in \mathrm{GL}_2(\mathbb{C})$ and $\lambda_1, \lambda_2 \in
\mathbb{C}$ with $|\lambda_1| = |\lambda_2| = 1$ such that
$P^{-1} A P = \mathrm{diag}(\lambda_1, \lambda_2)$. -/
def IsDiagModulusOneComplex (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧
    ∃ l₁ l₂ : ℂ, ‖l₁‖ = 1 ∧ ‖l₂‖ = 1 ∧
      P⁻¹ * A.map Complex.ofReal * P = Matrix.diagonal ![l₁, l₂]

/-- Definitional unfolding of `IsDiagModulusOneComplex`. -/
lemma isDiagModulusOneComplex_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDiagModulusOneComplex A =
      (∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧
        ∃ l₁ l₂ : ℂ, ‖l₁‖ = 1 ∧ ‖l₂‖ = 1 ∧
          P⁻¹ * A.map Complex.ofReal * P = Matrix.diagonal ![l₁, l₂]) := rfl

/-- Standard $2 \times 2$ rotation matrix
$\begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$. -/
noncomputable def rotationMatrix2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
    else (if j = 0 then -Real.sin θ else Real.cos θ)

/-- Definitional unfolding of `rotationMatrix2`. -/
lemma rotationMatrix2_def (θ : ℝ) :
    rotationMatrix2 θ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
        else (if j = 0 then -Real.sin θ else Real.cos θ) := rfl

@[simp, grind =] lemma rotationMatrix2_apply_zero_zero (θ : ℝ) :
    rotationMatrix2 θ 0 0 = Real.cos θ := rfl

@[simp, grind =] lemma rotationMatrix2_apply_zero_one (θ : ℝ) :
    rotationMatrix2 θ 0 1 = Real.sin θ := rfl

@[simp, grind =] lemma rotationMatrix2_apply_one_zero (θ : ℝ) :
    rotationMatrix2 θ 1 0 = -Real.sin θ := rfl

@[simp, grind =] lemma rotationMatrix2_apply_one_one (θ : ℝ) :
    rotationMatrix2 θ 1 1 = Real.cos θ := rfl

/-- Half-trace bound $|\mathrm{tr}(A)/2| \le 1$ together with real similarity of $A$ to
`rotationMatrix2 (Real.arccos ((A 0 0 + A 1 1) / 2))`. -/
def IsSimilarToRotationArccos (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  |(A 0 0 + A 1 1) / 2| ≤ 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      P⁻¹ * A * P = rotationMatrix2 (Real.arccos ((A 0 0 + A 1 1) / 2))

/-- Definitional unfolding of `IsSimilarToRotationArccos`. -/
lemma isSimilarToRotationArccos_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSimilarToRotationArccos A =
      (|(A 0 0 + A 1 1) / 2| ≤ 1 ∧
        ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
          P⁻¹ * A * P = rotationMatrix2 (Real.arccos ((A 0 0 + A 1 1) / 2))) := rfl

private lemma cayley_hamilton_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ^ 2 - (A 0 0 + A 1 1) • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private lemma conj_eq_of_mul_eq {R : Type*} [Field R]
    (A B P : Matrix (Fin 2) (Fin 2) R) (hP : P.det ≠ 0) (hAP : A * P = P * B) :
    P⁻¹ * A * P = B := by
  rw [mul_assoc, hAP, Matrix.nonsing_inv_mul_cancel_left P B hP.isUnit]

private lemma eq_conj_of_mul_eq {R : Type*} [Field R]
    (A B P : Matrix (Fin 2) (Fin 2) R) (hP : P.det ≠ 0) (hAP : A * P = P * B) :
    A = P * B * P⁻¹ := by
  rw [← hAP, Matrix.mul_nonsing_inv_cancel_right P A hP.isUnit]

private lemma mul_eq_of_conj_eq {R : Type*} [Field R]
    (A B P : Matrix (Fin 2) (Fin 2) R) (hP : P.det ≠ 0) (hconj : P⁻¹ * A * P = B) :
    A * P = P * B := by
  calc
    A * P = (P * P⁻¹) * A * P := by rw [Matrix.mul_nonsing_inv P hP.isUnit, one_mul]
    _ = P * (P⁻¹ * A * P) := by simp only [mul_assoc]
    _ = P * B := by rw [hconj]

private lemma pow_conj {R : Type*} [Field R]
    (B P : Matrix (Fin 2) (Fin 2) R) (hP : P.det ≠ 0) (n : ℕ) :
    (P * B * P⁻¹) ^ n = P * B ^ n * P⁻¹ := by
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv P hP.isUnit]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      P * B ^ n * P⁻¹ * (P * B * P⁻¹)
        = P * B ^ n * (P⁻¹ * (P * B)) * P⁻¹ := by simp only [mul_assoc]
      _ = P * (B ^ n * B) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left P B hP.isUnit]
          simp only [mul_assoc]

/-! ### 2. Spectral Trichotomy and Similarity Equivalences on $\mathrm{SL}_2(\mathbb{R})$ -/

private lemma trace_pow_unbounded_of_abs_gt_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) (hp : 1 < |(A 0 0 + A 1 1) / 2|) :
    ¬ IsPowerBoundedMatrix A := by
  rintro ⟨C, hC0, hC⟩
  set p : ℝ := (A 0 0 + A 1 1) / 2
  let t : ℕ → ℝ := fun n ↦ (A ^ n) 0 0 + (A ^ n) 1 1
  have ht0 : t 0 = 2 := by
    simp only [t, pow_zero, Matrix.one_apply_eq]
    norm_num
  have ht1 : t 1 = 2 * p := by
    simp only [t, pow_one, p]
    ring
  have hsq : A ^ 2 = (2 * p) • A - 1 := by
    have hch := cayley_hamilton_two A
    rw [hdet, one_smul] at hch
    have h2p : A 0 0 + A 1 1 = 2 * p := by dsimp only [p]; ring
    rw [h2p] at hch
    calc
      A ^ 2 = (A ^ 2 - (2 * p) • A + 1) + ((2 * p) • A - 1) := by abel
      _ = (2 * p) • A - 1 := by rw [hch, zero_add]
  have hrec : ∀ n : ℕ, t (n + 2) = 2 * p * t (n + 1) - t n := by
    intro n
    have hpow : A ^ (n + 2) = (2 * p) • A ^ (n + 1) - A ^ n := by
      rw [pow_add, hsq, mul_sub, mul_one]
      refine Matrix.ext fun i j ↦ ?_
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [t, hpow, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hstep : ∀ n : ℕ, 2 ≤ |t n| ∧ |t n| + 2 * (|p| - 1) ≤ |t (n + 1)| := by
    intro n
    induction n with
    | zero =>
      rw [ht0, ht1, abs_two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact ⟨by norm_num, by linarith⟩
    | succ n ih =>
      obtain ⟨h2n, hinc⟩ := ih
      have h2n1 : 2 ≤ |t (n + 1)| := by linarith
      refine ⟨h2n1, ?_⟩
      rw [hrec]
      have htri := abs_sub_abs_le_abs_sub (2 * p * t (n + 1)) (t n)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      nlinarith
  have hlin : ∀ n : ℕ, 2 + 2 * (n : ℝ) * (|p| - 1) ≤ |t n| := by
    intro n
    induction n with
    | zero => simp [ht0]
    | succ n ih =>
      have h := (hstep n).2
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (|p| - 1))
  have hN' : C < (N : ℝ) * (|p| - 1) := (div_lt_iff₀ (by linarith)).mp hN
  have htN_ub : |t N| ≤ 2 * C := by
    have habs : |t N| ≤ |(A ^ N) 0 0| + |(A ^ N) 1 1| := abs_add_le _ _
    linarith [hC N 0 0, hC N 1 1]
  linarith [hlin N]

private lemma nilpotent_two_pow {N : Matrix (Fin 2) (Fin 2) ℝ} (hN2 : N ^ 2 = 0)
    (s : ℝ) : ∀ n : ℕ, (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N) ^ n =
      (s ^ n) • 1 + ((n : ℝ) * s ^ (n - 1)) • N
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, nilpotent_two_pow hN2 s (n + 1)]
    have hsub1 : n + 1 - 1 = n := rfl
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub1, hsub2]
    have hmul :
        ((s ^ (n + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (((n + 1 : ℕ) : ℝ) * s ^ n) • N) * (s • 1 + N) =
          (s ^ (n + 1) * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * s ^ n * s) • N +
            (((n + 1 : ℕ) : ℝ) * s ^ n) • N ^ 2 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hcoeff : s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * s ^ n * s =
        ((n + 2 : ℕ) : ℝ) * s ^ (n + 1) := by
      have hpow : s ^ n * s = s ^ (n + 1) := (pow_succ s n).symm
      rw [mul_assoc, hpow]
      push_cast
      ring
    have hpow' : s ^ (n + 1) * s = s ^ (n + 2) := (pow_succ s (n + 1)).symm
    rw [hmul, hN2, smul_zero, add_zero, hpow', hcoeff]

private lemma isPowerBoundedMatrix_of_abs_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) (hp : |(A 0 0 + A 1 1) / 2| = 1) :
    IsPowerBoundedMatrix A ↔ A = 1 ∨ A = -1 := by
  set s : ℝ := (A 0 0 + A 1 1) / 2
  have hs_pm : s = 1 ∨ s = -1 := by
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp hp with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hs2 : s ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ ↦ x ^ 2) hp
    simpa [sq_abs] using h
  set N : Matrix (Fin 2) (Fin 2) ℝ := A - s • 1
  have hA : A = s • 1 + N := by simp [N]
  have hN2 : N ^ 2 = 0 := by
    have hch := cayley_hamilton_two A
    rw [hdet] at hch
    have h2s : A 0 0 + A 1 1 = 2 * s := by dsimp only [s]; ring
    have hN_expand : N ^ 2 = A ^ 2 - (2 * s) • A + (s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hN_expand, hs2, ← h2s, hch]
  constructor
  · intro ⟨C, hC0, hC⟩
    by_cases hN0 : N = 0
    · rw [hN0, add_zero] at hA
      rcases hs_pm with hs1 | hs1
      · left; simpa [hs1] using hA
      · right; simpa [hs1] using hA
    · exfalso
      have hex : ∃ i j : Fin 2, N i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hN0 (Matrix.ext hall)
      rcases hex with ⟨i, j, hij⟩
      have hpos : 0 < |N i j| := abs_pos.mpr hij
      obtain ⟨K, hK⟩ := exists_nat_gt ((C + 1) / |N i j|)
      have hK' : C + 1 < (K : ℝ) * |N i j| := (div_lt_iff₀ hpos).mp hK
      have hpowK : (A ^ (K + 1)) i j =
          ((K + 1 : ℕ) : ℝ) * s ^ K * N i j +
            s ^ (K + 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
        rw [hA, nilpotent_two_pow hN2 s (K + 1)]
        simp [mul_assoc, add_comm]
      have hs_pow : ∀ m : ℕ, |s ^ m| = 1 := by
        intro m
        rw [abs_pow, show |s| = 1 from hp, one_pow]
      have h1_le : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp
      have hterm1 : |s ^ (K + 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        rw [abs_mul, hs_pow, one_mul]
        exact h1_le
      have hterm2 : |((K + 1 : ℕ) : ℝ) * s ^ K * N i j| = ((K + 1 : ℕ) : ℝ) * |N i j| := by
        rw [abs_mul, abs_mul, hs_pow, mul_one, abs_of_nonneg (by positivity)]
      have htri := abs_sub_abs_le_abs_sub (((K + 1 : ℕ) : ℝ) * s ^ K * N i j)
        (-(s ^ (K + 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
      rw [sub_neg_eq_add, ← hpowK, abs_neg, hterm2] at htri
      have hub : |(A ^ (K + 1)) i j| ≤ C := hC (K + 1) i j
      push_cast at htri
      nlinarith
  · rintro (rfl | rfl)
    · refine ⟨1, zero_le_one, fun n i j ↦ ?_⟩
      rw [one_pow]
      fin_cases i <;> fin_cases j <;> simp
    · refine ⟨1, zero_le_one, fun n i j ↦ ?_⟩
      rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) ℝ) n with hn | hn <;> rw [hn] <;>
        fin_cases i <;> fin_cases j <;> simp

private lemma rotationMatrix2_zero : rotationMatrix2 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma rotationMatrix2_pi : rotationMatrix2 Real.pi = -1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma similar_rotation_of_abs_lt_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) (hp : |(A 0 0 + A 1 1) / 2| < 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      P⁻¹ * A * P = rotationMatrix2 (Real.arccos ((A 0 0 + A 1 1) / 2)) := by
  set p : ℝ := (A 0 0 + A 1 1) / 2
  set θ : ℝ := Real.arccos p
  set s : ℝ := Real.sin θ
  obtain ⟨hp_gt, hp_lt⟩ := abs_lt.mp hp
  have hcos : Real.cos θ = p := Real.cos_arccos (by linarith) (by linarith)
  have hs_eq : s = Real.sqrt (1 - p ^ 2) := Real.sin_arccos p
  have hs_pos : 0 < s := by
    rw [hs_eq]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : s ^ 2 = 1 - p ^ 2 := by
    rw [hs_eq, Real.sq_sqrt (by nlinarith)]
  have htr : A 0 0 + A 1 1 = 2 * p := by dsimp only [p]; ring
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hoff_eq : A 0 1 * A 1 0 = -((A 0 0 - p) ^ 2 + s ^ 2) := by
    linear_combination -hdet' + (A 0 0 - p) * htr + hs2
  have hsq_pos : 0 < (A 0 0 - p) ^ 2 + s ^ 2 := by positivity
  have hoff_neg : A 0 1 * A 1 0 < 0 := by linarith
  have ha01 : A 0 1 ≠ 0 := left_ne_zero_of_mul hoff_neg.ne
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then A 0 1 else 0)
      else (if j = 0 then p - A 0 0 else s)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, ↓reduceIte, h10]
    rw [zero_mul, sub_zero]
    exact mul_ne_zero ha01 hs_pos.ne'
  have hAP : A * P = P * rotationMatrix2 θ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hcos, s]
    · ring
    · linear_combination -hdet' + p * htr + hs2
    · linear_combination s * htr
  exact ⟨P, hP_det, conj_eq_of_mul_eq A (rotationMatrix2 θ) P hP_det hAP⟩

private lemma diag_complex_of_similar_rotation {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsim : IsSimilarToRotationArccos A) :
    IsDiagModulusOneComplex A := by
  rcases hsim with ⟨_, P, hP, hconj⟩
  set θ : ℝ := Real.arccos ((A 0 0 + A 1 1) / 2)
  set l₁ : ℂ := ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I
  set l₂ : ℂ := ↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then Complex.I else -Complex.I)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hU_det : U.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [U, Matrix.of_apply, ↓reduceIte, h10, one_mul]
    intro h
    have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.zero_im] at him
    norm_num at him
  have hRU : (rotationMatrix2 θ).map Complex.ofReal * U = U * Matrix.diagonal ![l₁, l₂] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, l₁, l₂]
    · ring
    · ring_nf; rw [Complex.I_sq]; ring
    · ring_nf; rw [Complex.I_sq]; ring
  let PC : Matrix (Fin 2) (Fin 2) ℂ := P.map Complex.ofReal
  have hPC_det : PC.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [PC, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Matrix.det_fin_two]
    exact Complex.ofReal_ne_zero.mpr hP
  have hPU_det : (PC * U).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hPC_det hU_det
  have hA_map : A.map Complex.ofReal * PC = PC * (rotationMatrix2 θ).map Complex.ofReal := by
    have hAP : A * P = P * rotationMatrix2 θ :=
      mul_eq_of_conj_eq A (rotationMatrix2 θ) P hP hconj
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun (congr_fun hAP i) j
    simpa [PC, Matrix.mul_apply, Fin.sum_univ_two] using congr_arg Complex.ofReal hij
  have hAPU : A.map Complex.ofReal * (PC * U) = (PC * U) * Matrix.diagonal ![l₁, l₂] := by
    calc
      A.map Complex.ofReal * (PC * U)
        = (A.map Complex.ofReal * PC) * U := (mul_assoc _ _ _).symm
      _ = PC * ((rotationMatrix2 θ).map Complex.ofReal * U) := by rw [hA_map, mul_assoc]
      _ = (PC * U) * Matrix.diagonal ![l₁, l₂] := by rw [hRU, mul_assoc]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hl1 : ‖l₁‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I, hcs, Real.sqrt_one]
  have hl2 : ‖l₂‖ = 1 := by
    have hl2_eq : l₂ = ↑(Real.cos θ) + ↑(-Real.sin θ) * Complex.I := by
      simp only [l₂, Complex.ofReal_neg]
      ring
    rw [hl2_eq, Complex.norm_def, Complex.normSq_add_mul_I, neg_sq, hcs, Real.sqrt_one]
  exact ⟨PC * U, hPU_det, l₁, l₂, hl1, hl2,
    conj_eq_of_mul_eq (A.map Complex.ofReal) (Matrix.diagonal ![l₁, l₂]) (PC * U) hPU_det hAPU⟩

open scoped Matrix.Norms.Operator in
private lemma powerBounded_of_diag_complex {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : IsDiagModulusOneComplex A) :
    IsPowerBoundedMatrix A := by
  rcases hdiag with ⟨P, hP, l₁, l₂, hl1, hl2, hconj⟩
  have hAP : A.map Complex.ofReal * P = P * Matrix.diagonal ![l₁, l₂] :=
    mul_eq_of_conj_eq (A.map Complex.ofReal) (Matrix.diagonal ![l₁, l₂]) P hP hconj
  have hA_eq : A.map Complex.ofReal = P * Matrix.diagonal ![l₁, l₂] * P⁻¹ :=
    eq_conj_of_mul_eq (A.map Complex.ofReal) (Matrix.diagonal ![l₁, l₂]) P hP hAP
  have hmap_pow : ∀ m : ℕ, (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m := by
    intro m
    induction m with
    | zero =>
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c <;> simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      refine Matrix.ext fun r c ↦ ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag_pow :
      ∀ m : ℕ, (Matrix.diagonal ![l₁, l₂]) ^ m = Matrix.diagonal ![l₁ ^ m, l₂ ^ m] := by
    intro m
    induction m with
    | zero =>
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  refine ⟨‖P‖ * ‖P⁻¹‖, by positivity, fun n i j ↦ ?_⟩
  have hdiag_norm : ‖Matrix.diagonal ![l₁ ^ n, l₂ ^ n]‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    fin_cases r <;> simp [hl1, hl2]
  have hpow_eq : (A ^ n).map Complex.ofReal = P * Matrix.diagonal ![l₁ ^ n, l₂ ^ n] * P⁻¹ := by
    rw [hmap_pow n, hA_eq, pow_conj (Matrix.diagonal ![l₁, l₂]) P hP n, hdiag_pow n]
  have hentry : |(A ^ n) i j| = ‖((A ^ n).map Complex.ofReal) i j‖ := by
    simp [Complex.norm_real]
  rw [hentry]
  calc
    ‖((A ^ n).map Complex.ofReal) i j‖ ≤ ‖(A ^ n).map Complex.ofReal‖ :=
      Matrix.norm_apply_le_linfty_opNorm _ i j
    _ = ‖P * Matrix.diagonal ![l₁ ^ n, l₂ ^ n] * P⁻¹‖ := by rw [hpow_eq]
    _ ≤ ‖P * Matrix.diagonal ![l₁ ^ n, l₂ ^ n]‖ * ‖P⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖P‖ * ‖Matrix.diagonal ![l₁ ^ n, l₂ ^ n]‖ * ‖P⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖P‖ * 1 * ‖P⁻¹‖ := by gcongr
    _ = ‖P‖ * ‖P⁻¹‖ := by ring

/-- Spectral stability trichotomy on $\mathrm{SL}_2(\mathbb{R})$: a matrix $A$ with $\det A = 1$
is power-bounded if and only if $|\mathrm{tr}(A)/2| < 1$ or $A = \pm I_2$. -/
theorem isPowerBoundedMatrix_iff_abs_lt_one_or {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) :
    IsPowerBoundedMatrix A ↔ |(A 0 0 + A 1 1) / 2| < 1 ∨ A = 1 ∨ A = -1 := by
  rcases lt_trichotomy |(A 0 0 + A 1 1) / 2| 1 with hlt | heq | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · intro _
      obtain ⟨P, hP, hconj⟩ := similar_rotation_of_abs_lt_one hdet hlt
      exact powerBounded_of_diag_complex
        (diag_complex_of_similar_rotation ⟨le_of_lt hlt, P, hP, hconj⟩)
  · rw [isPowerBoundedMatrix_of_abs_eq_one hdet heq]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (lt_irrefl 1 ∘ (heq ▸ ·))⟩
  · constructor
    · intro hpb; exact absurd hpb (trace_pow_unbounded_of_abs_gt_one hdet hgt)
    · rintro (hlt | rfl | rfl)
      · linarith
      · norm_num at hgt
      · norm_num at hgt

/-- Equivalence between power-boundedness and real similarity to the arccos-rotation matrix on
$\mathrm{SL}_2(\mathbb{R})$ (Proposition 1(i) $\Leftrightarrow$ (iii) of Blanes–Casas–Murua). -/
theorem isPowerBoundedMatrix_iff_isSimilarToRotationArccos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) :
    IsPowerBoundedMatrix A ↔ IsSimilarToRotationArccos A := by
  constructor
  · intro hpb
    rcases (isPowerBoundedMatrix_iff_abs_lt_one_or hdet).mp hpb with hlt | rfl | rfl
    · obtain ⟨P, hP, hconj⟩ := similar_rotation_of_abs_lt_one hdet hlt
      exact ⟨le_of_lt hlt, P, hP, hconj⟩
    · refine ⟨by norm_num, 1, by simp, ?_⟩
      norm_num [rotationMatrix2_zero]
    · refine ⟨by norm_num, 1, by simp, ?_⟩
      norm_num [rotationMatrix2_pi]
  · intro hsim
    exact powerBounded_of_diag_complex (diag_complex_of_similar_rotation hsim)

/-- Equivalence between power-boundedness and complex diagonalizability with unit-modulus
eigenvalues on $\mathrm{SL}_2(\mathbb{R})$ (Proposition 1(i) $\Leftrightarrow$ (ii) of
Blanes–Casas–Murua). -/
theorem isPowerBoundedMatrix_iff_isDiagModulusOneComplex {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) :
    IsPowerBoundedMatrix A ↔ IsDiagModulusOneComplex A :=
  ⟨fun hpb ↦ diag_complex_of_similar_rotation
      ((isPowerBoundedMatrix_iff_isSimilarToRotationArccos hdet).mp hpb),
   powerBounded_of_diag_complex⟩

end SL2PowerBounded

end NumericalAnalysis
