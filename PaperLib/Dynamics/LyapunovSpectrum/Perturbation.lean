module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Dynamics.LyapunovSpectrum.Basic
public import PaperLib.Dynamics.LyapunovSpectrum.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Perturbations, Spectral Stability, Openness, and Lyapunov Transformations

Perturbation theory and coordinate-transformation invariance for discrete-time nonautonomous linear
systems $x(n + 1) = A(n)\,x(n)$ on $\mathbb{R}^s$ (`EuclideanSpace ℝ (Fin s)`):

1. **Additive and multiplicative perturbations**: admissible perturbation sets and balls
   (`Dynamics.IsAdmissibleAddPert`, `Dynamics.IsAdmissibleMultPert`, `Dynamics.addPertBall`,
   `Dynamics.multPertBall`), spectral neighborhoods (`Dynamics.specNbhd`), additive and
   multiplicative spectral sets and balls (`Dynamics.addSpectralSet`, `Dynamics.addSpectralBall`,
   `Dynamics.multSpectralSet`, `Dynamics.multSpectralBall`), quantitative comparison inclusions, and
   Banach-perturbation admissibility (`Dynamics.isAdmissibleMultPert_of_norm_sub_one_le`).
2. **Spectral stability, openness, and local assignability**: equivalence of additive and
   multiplicative spectral stability (`Dynamics.IsLyapSpectrumStable`,
   `Dynamics.isLyapSpectrumStable_iff_mult`) and equivalence of spectral openness and local
   assignability (`Dynamics.IsLyapSpectrumOpen`, `Dynamics.IsLyapSpectrumLocallyAssignable`,
   `Dynamics.isLyapSpectrumOpen_iff_locallyAssignable`).
3. **Lyapunov transformations and diagonal witness**: preservation of Lyapunov sequences, transition
   matrices, solutions, fundamental systems, upper Lyapunov exponents, normality, and the Lyapunov
   spectrum under Lyapunov coordinate transformations (`Dynamics.lyapTransformSeq`,
   `Dynamics.lyapSpectrum_lyapTransformSeq`), together with an explicit constant-diagonal spectrum
   witness (`Dynamics.constDiagSeq`, `Dynamics.lyapSpectrum_constDiagSeq_of_monotone`).

## Main declarations

- `Dynamics.specNbhd`, `Dynamics.IsAdmissibleAddPert`, `Dynamics.IsAdmissibleMultPert`,
  `Dynamics.isAdmissibleAddPert_iff_exists_multPert`, `Dynamics.addPertBall`,
  `Dynamics.multPertBall`, `Dynamics.addSpectralSet`, `Dynamics.addSpectralBall`,
  `Dynamics.multSpectralSet`, `Dynamics.multSpectralBall`,
  `Dynamics.bddAbove_norm_of_isAdmissibleAddPert`,
  `Dynamics.bddAbove_norm_sub_one_of_isAdmissibleMultPert`,
  `Dynamics.exists_multPert_of_mem_addPertBall`, `Dynamics.exists_addPert_of_mem_multPertBall`,
  `Dynamics.addSpectralSet_eq_multSpectralSet`, `Dynamics.addSpectralBall_subset_multSpectralBall`,
  `Dynamics.multSpectralBall_subset_addSpectralBall`,
  `Dynamics.isAdmissibleMultPert_of_norm_sub_one_le`.
- `Dynamics.IsLyapSpectrumStable`, `Dynamics.isLyapSpectrumStable_iff_mult`,
  `Dynamics.IsLyapSpectrumOpen`, `Dynamics.IsLyapSpectrumLocallyAssignable`,
  `Dynamics.isLyapSpectrumOpen_iff_locallyAssignable`, `Dynamics.isLyapSpectrumOpen_iff_add`.
- `Dynamics.lyapTransformSeq`, `Dynamics.isLyapunovSeq_lyapTransformSeq`,
  `Dynamics.transitionMatrix_lyapTransformSeq`, `Dynamics.isLinearDiscreteSol_lyapTransformSeq`,
  `Dynamics.isFSS_lyapTransformSeq`, `Dynamics.lyapExp_lyapTransform`,
  `Dynamics.isNormalFSS_lyapTransformSeq`, `Dynamics.lyapSpectrum_lyapTransformSeq`,
  `Dynamics.constDiagSeq`, `Dynamics.isLyapunovSeq_constDiagSeq`,
  `Dynamics.lyapSpectrum_constDiagSeq_of_monotone`.

## References

* Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev,
  *Lyapunov spectra behavior for linear discrete-time systems under small perturbations*,
  arXiv:2106.14691 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator

namespace Dynamics

section SequenceOperations

private lemma isLyapunovSeq_mul {s : ℕ} {X Y : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hX : IsLyapunovSeq X) (hY : IsLyapunovSeq Y) :
    IsLyapunovSeq (fun n ↦ X n * Y n) := by
  refine ⟨fun n ↦ (hX.1 n).mul (hY.1 n), ?_, ?_⟩
  · obtain ⟨MX, hMX⟩ := hX.2.1
    obtain ⟨MY, hMY⟩ := hY.2.1
    have hMX_nn : 0 ≤ MX := (norm_nonneg (X 1)).trans (hMX ⟨1, rfl⟩)
    refine ⟨MX * MY, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Matrix.l2_opNorm_mul (X n) (Y n)).trans
      (mul_le_mul (hMX ⟨n, rfl⟩) (hMY ⟨n, rfl⟩) (norm_nonneg (Y n)) hMX_nn)
  · obtain ⟨MX, hMX⟩ := hX.2.2
    obtain ⟨MY, hMY⟩ := hY.2.2
    have hMY_nn : 0 ≤ MY := (norm_nonneg (Y 1)⁻¹).trans (hMY ⟨1, rfl⟩)
    refine ⟨MY * MX, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Matrix.mul_inv_rev]
    exact (Matrix.l2_opNorm_mul (Y n)⁻¹ (X n)⁻¹).trans
      (mul_le_mul (hMY ⟨n, rfl⟩) (hMX ⟨n, rfl⟩) (norm_nonneg (X n)⁻¹) hMY_nn)

private lemma isLyapunovSeq_inv {s : ℕ} {X : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hX : IsLyapunovSeq X) :
    IsLyapunovSeq (fun n ↦ (X n)⁻¹) := by
  refine ⟨fun n ↦ Matrix.isUnit_nonsing_inv_iff.mpr (hX.1 n), hX.2.2, ?_⟩
  obtain ⟨MX, hMX⟩ := hX.2.1
  refine ⟨MX, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [Matrix.nonsing_inv_nonsing_inv (X n) ((X n).isUnit_iff_isUnit_det.mp (hX.1 n))]
  exact hMX ⟨n, rfl⟩

private lemma isLyapunovSeq_shift {s : ℕ} {X : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hX : IsLyapunovSeq X) :
    IsLyapunovSeq (fun n ↦ X (n + 1)) := by
  refine ⟨fun n ↦ hX.1 (n + 1), ?_, ?_⟩
  · obtain ⟨MX, hMX⟩ := hX.2.1
    exact ⟨MX, by rintro _ ⟨n, rfl⟩; exact hMX ⟨n + 1, rfl⟩⟩
  · obtain ⟨MX', hMX'⟩ := hX.2.2
    exact ⟨MX', by rintro _ ⟨n, rfl⟩; exact hMX' ⟨n + 1, rfl⟩⟩

private lemma norm_one_matrix_eq_one (s : ℕ) [NeZero s] :
    ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

end SequenceOperations

section SpectralPerturbations

/-- The open $\ell^\infty$ spectral neighborhood of `μ : Fin s → ℝ` of radius `δ` in the space of
monotone `s`-tuples. -/
def specNbhd {s : ℕ} (μ : Fin s → ℝ) (δ : ℝ) : Set { ν : Fin s → ℝ // Monotone ν } :=
  { ν | ∀ i : Fin s, |ν.val i - μ i| < δ }

/-- Definitional unfolding of `Dynamics.specNbhd`. -/
lemma specNbhd_def {s : ℕ} (μ : Fin s → ℝ) (δ : ℝ) :
    specNbhd μ δ = { ν | ∀ i : Fin s, |ν.val i - μ i| < δ } := rfl

/-- Membership characterization for `Dynamics.specNbhd`. -/
@[simp]
theorem mem_specNbhd_iff {s : ℕ} (μ : Fin s → ℝ) (δ : ℝ)
    (ν : { ν : Fin s → ℝ // Monotone ν }) :
    ν ∈ specNbhd μ δ ↔ ∀ i : Fin s, |ν.val i - μ i| < δ := Iff.rfl

/-- Predicate stating that `Q` is an admissible additive perturbation of `A`, i.e., `A + Q` is a
Lyapunov sequence. -/
def IsAdmissibleAddPert {s : ℕ} (A Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  IsLyapunovSeq (A + Q)

/-- Definitional unfolding of `Dynamics.IsAdmissibleAddPert`. -/
lemma isAdmissibleAddPert_def {s : ℕ} (A Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsAdmissibleAddPert A Q ↔ IsLyapunovSeq (A + Q) := Iff.rfl

/-- The zero perturbation is an admissible additive perturbation of any Lyapunov sequence. -/
@[simp]
theorem isAdmissibleAddPert_zero {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) :
    IsAdmissibleAddPert A 0 := by
  simpa [IsAdmissibleAddPert] using hA

/-- Predicate stating that `R` is an admissible multiplicative perturbation, i.e., `R` is a
Lyapunov sequence. -/
def IsAdmissibleMultPert {s : ℕ} (R : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  IsLyapunovSeq R

/-- Definitional unfolding of `Dynamics.IsAdmissibleMultPert`. -/
lemma isAdmissibleMultPert_def {s : ℕ} (R : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsAdmissibleMultPert R ↔ IsLyapunovSeq R := Iff.rfl

/-- The constant identity sequence is an admissible multiplicative perturbation. -/
@[simp]
theorem isAdmissibleMultPert_one {s : ℕ} :
    IsAdmissibleMultPert (1 : ℕ+ → Matrix (Fin s) (Fin s) ℝ) := by
  refine ⟨fun _ ↦ isUnit_one, ⟨‖(1 : Matrix (Fin s) (Fin s) ℝ)‖, ?_⟩,
    ⟨‖(1 : Matrix (Fin s) (Fin s) ℝ)‖, ?_⟩⟩
  · rintro _ ⟨_, rfl⟩; exact le_rfl
  · rintro _ ⟨_, rfl⟩; simp

/-- Characterization of admissible additive perturbations `Q` of a Lyapunov sequence `A` via
admissible multiplicative perturbations `R` satisfying $Q(n) = A(n) R(n) - A(n)$. -/
theorem isAdmissibleAddPert_iff_exists_multPert {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    (Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsAdmissibleAddPert A Q ↔
      ∃ R : ℕ+ → Matrix (Fin s) (Fin s) ℝ,
        IsAdmissibleMultPert R ∧ ∀ n : ℕ+, Q n = A n * R n - A n := by
  refine ⟨fun hQ ↦ ?_, fun ⟨R, hR, hQR⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ (A n)⁻¹ * (A n + Q n), isLyapunovSeq_mul (isLyapunovSeq_inv hA) hQ,
      fun n ↦ ?_⟩
    have hmul : A n * (A n)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A n) ((A n).isUnit_iff_isUnit_det.mp (hA.1 n))
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, add_sub_cancel_left]
  · have hsum : A + Q = fun n ↦ A n * R n := by ext n i j; simp [hQR n]
    rw [isAdmissibleAddPert_def, hsum]
    exact isLyapunovSeq_mul hA hR

/-- The ball of admissible additive perturbations `Q` of `A` with `seqSupNorm Q < δ`. -/
def addPertBall {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    Set (ℕ+ → Matrix (Fin s) (Fin s) ℝ) :=
  { Q | IsAdmissibleAddPert A Q ∧ seqSupNorm Q < δ }

/-- Definitional unfolding of `Dynamics.addPertBall`. -/
lemma addPertBall_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    addPertBall A δ = { Q | IsAdmissibleAddPert A Q ∧ seqSupNorm Q < δ } := rfl

/-- Membership characterization for `Dynamics.addPertBall`. -/
@[simp]
theorem mem_addPertBall_iff {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ)
    (Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    Q ∈ addPertBall A δ ↔ IsAdmissibleAddPert A Q ∧ seqSupNorm Q < δ := Iff.rfl

/-- The ball of admissible multiplicative perturbations `R` with
`seqSupNorm (fun n ↦ R n - 1) < δ`. -/
def multPertBall {s : ℕ} (δ : ℝ) : Set (ℕ+ → Matrix (Fin s) (Fin s) ℝ) :=
  { R | IsAdmissibleMultPert R ∧ seqSupNorm (fun n ↦ R n - 1) < δ }

/-- Definitional unfolding of `Dynamics.multPertBall`. -/
lemma multPertBall_def {s : ℕ} (δ : ℝ) :
    multPertBall (s := s) δ = { R | IsAdmissibleMultPert R ∧ seqSupNorm (fun n ↦ R n - 1) < δ } :=
  rfl

/-- Membership characterization for `Dynamics.multPertBall`. -/
@[simp]
theorem mem_multPertBall_iff {s : ℕ} (δ : ℝ) (R : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    R ∈ multPertBall δ ↔ IsAdmissibleMultPert R ∧ seqSupNorm (fun n ↦ R n - 1) < δ := Iff.rfl

/-- The set of all Lyapunov spectra attainable by admissible additive perturbations of `A`. -/
def addSpectralSet {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    Set { ν : Fin s → ℝ // Monotone ν } :=
  { ν | ∃ Q, IsAdmissibleAddPert A Q ∧ ν = lyapSpectrum (A + Q) }

/-- Definitional unfolding of `Dynamics.addSpectralSet`. -/
lemma addSpectralSet_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    addSpectralSet A = { ν | ∃ Q, IsAdmissibleAddPert A Q ∧ ν = lyapSpectrum (A + Q) } := rfl

/-- Membership characterization for `Dynamics.addSpectralSet`. -/
@[simp]
theorem mem_addSpectralSet_iff {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (ν : { ν : Fin s → ℝ // Monotone ν }) :
    ν ∈ addSpectralSet A ↔ ∃ Q, IsAdmissibleAddPert A Q ∧ ν = lyapSpectrum (A + Q) := Iff.rfl

/-- The set of Lyapunov spectra attainable by admissible additive perturbations of `A` of norm
strictly less than `δ`. -/
def addSpectralBall {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    Set { ν : Fin s → ℝ // Monotone ν } :=
  { ν | ∃ Q ∈ addPertBall A δ, ν = lyapSpectrum (A + Q) }

/-- Definitional unfolding of `Dynamics.addSpectralBall`. -/
lemma addSpectralBall_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    addSpectralBall A δ = { ν | ∃ Q ∈ addPertBall A δ, ν = lyapSpectrum (A + Q) } := rfl

/-- Membership characterization for `Dynamics.addSpectralBall`. -/
@[simp]
theorem mem_addSpectralBall_iff {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ)
    (ν : { ν : Fin s → ℝ // Monotone ν }) :
    ν ∈ addSpectralBall A δ ↔ ∃ Q ∈ addPertBall A δ, ν = lyapSpectrum (A + Q) := Iff.rfl

/-- The set of all Lyapunov spectra attainable by admissible multiplicative perturbations of `A`. -/
def multSpectralSet {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    Set { ν : Fin s → ℝ // Monotone ν } :=
  { ν | ∃ R, IsAdmissibleMultPert R ∧ ν = lyapSpectrum (fun n ↦ A n * R n) }

/-- Definitional unfolding of `Dynamics.multSpectralSet`. -/
lemma multSpectralSet_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    multSpectralSet A =
      { ν | ∃ R, IsAdmissibleMultPert R ∧ ν = lyapSpectrum (fun n ↦ A n * R n) } := rfl

/-- Membership characterization for `Dynamics.multSpectralSet`. -/
@[simp]
theorem mem_multSpectralSet_iff {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (ν : { ν : Fin s → ℝ // Monotone ν }) :
    ν ∈ multSpectralSet A ↔
      ∃ R, IsAdmissibleMultPert R ∧ ν = lyapSpectrum (fun n ↦ A n * R n) := Iff.rfl

/-- The set of Lyapunov spectra attainable by admissible multiplicative perturbations of `A` with
`seqSupNorm (fun n ↦ R n - 1) < δ`. -/
def multSpectralBall {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    Set { ν : Fin s → ℝ // Monotone ν } :=
  { ν | ∃ R ∈ multPertBall δ, ν = lyapSpectrum (fun n ↦ A n * R n) }

/-- Definitional unfolding of `Dynamics.multSpectralBall`. -/
lemma multSpectralBall_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ) :
    multSpectralBall A δ = { ν | ∃ R ∈ multPertBall δ, ν = lyapSpectrum (fun n ↦ A n * R n) } := rfl

/-- Membership characterization for `Dynamics.multSpectralBall`. -/
@[simp]
theorem mem_multSpectralBall_iff {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (δ : ℝ)
    (ν : { ν : Fin s → ℝ // Monotone ν }) :
    ν ∈ multSpectralBall A δ ↔
      ∃ R ∈ multPertBall δ, ν = lyapSpectrum (fun n ↦ A n * R n) := Iff.rfl

/-- Any admissible additive perturbation `Q` of a Lyapunov sequence `A` has uniformly bounded
operator norms. -/
theorem bddAbove_norm_of_isAdmissibleAddPert {s : ℕ}
    {A Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    (hQ : IsAdmissibleAddPert A Q) :
    BddAbove (Set.range fun n : ℕ+ ↦ ‖Q n‖) := by
  obtain ⟨M₁, hM₁⟩ := hQ.2.1
  obtain ⟨M₂, hM₂⟩ := hA.2.1
  refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc ‖Q n‖ = ‖(A + Q) n - A n‖ := by simp
    _ ≤ ‖(A + Q) n‖ + ‖A n‖ := norm_sub_le _ _
    _ ≤ M₁ + M₂ := add_le_add (hM₁ ⟨n, rfl⟩) (hM₂ ⟨n, rfl⟩)

/-- Any admissible multiplicative perturbation `R` has uniformly bounded deviation `‖R n - 1‖`. -/
theorem bddAbove_norm_sub_one_of_isAdmissibleMultPert {s : ℕ}
    {R : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hR : IsAdmissibleMultPert R) :
    BddAbove (Set.range fun n : ℕ+ ↦ ‖R n - 1‖) := by
  obtain ⟨M, hM⟩ := hR.2.1
  refine ⟨M + ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_sub_le (R n) 1).trans (add_le_add (hM ⟨n, rfl⟩) le_rfl)

/-- Every additive perturbation in `addPertBall A δ` corresponds to a multiplicative perturbation
in `multPertBall (lyapBound A * δ)`. -/
theorem exists_multPert_of_mem_addPertBall {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {δ : ℝ} {Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hQ : Q ∈ addPertBall A δ) :
    ∃ R ∈ multPertBall (lyapBound A * δ), ∀ n : ℕ+, A n + Q n = A n * R n := by
  obtain ⟨hQ_adm, hQ_sup⟩ := hQ
  let R : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ 1 + (A n)⁻¹ * Q n
  have hmul_inv : ∀ n : ℕ+, A n * (A n)⁻¹ = 1 := fun n ↦
    Matrix.mul_nonsing_inv (A n) ((A n).isUnit_iff_isUnit_det.mp (hA.1 n))
  have hinv_mul : ∀ n : ℕ+, (A n)⁻¹ * A n = 1 := fun n ↦
    Matrix.nonsing_inv_mul (A n) ((A n).isUnit_iff_isUnit_det.mp (hA.1 n))
  have hR_adm : IsAdmissibleMultPert R := by
    have hR_eq : R = fun n ↦ (A n)⁻¹ * (A n + Q n) :=
      funext fun n ↦ by simp only [R, Matrix.mul_add, hinv_mul n]
    rw [isAdmissibleMultPert_def, hR_eq]
    exact isLyapunovSeq_mul (isLyapunovSeq_inv hA) hQ_adm
  have hb_pos : 0 < lyapBound A := zero_lt_one.trans_le (one_le_lyapBound hA)
  have hsup_le : seqSupNorm (fun n ↦ R n - 1) ≤ lyapBound A * seqSupNorm Q := by
    rw [seqSupNorm_le_iff (bddAbove_norm_sub_one_of_isAdmissibleMultPert hR_adm)]
    intro n
    rw [show R n - 1 = (A n)⁻¹ * Q n by simp [R]]
    exact (Matrix.l2_opNorm_mul (A n)⁻¹ (Q n)).trans (mul_le_mul (norm_inv_le_lyapBound hA n)
      (norm_le_seqSupNorm (bddAbove_norm_of_isAdmissibleAddPert hA hQ_adm) n)
      (norm_nonneg (Q n)) hb_pos.le)
  refine ⟨R, ⟨hR_adm, hsup_le.trans_lt (mul_lt_mul_of_pos_left hQ_sup hb_pos)⟩, fun n ↦ ?_⟩
  simp [R, Matrix.mul_add, ← Matrix.mul_assoc, hmul_inv n]

/-- Every multiplicative perturbation in `multPertBall δ` corresponds to an additive perturbation
in `addPertBall A (lyapBound A * δ)`. -/
theorem exists_addPert_of_mem_multPertBall {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {δ : ℝ} {R : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hR : R ∈ multPertBall δ) :
    ∃ Q ∈ addPertBall A (lyapBound A * δ), ∀ n : ℕ+, A n * R n = A n + Q n := by
  obtain ⟨hR_adm, hR_sup⟩ := hR
  let Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ A n * (R n - 1)
  have hQ_adm : IsAdmissibleAddPert A Q := by
    have hAQ : A + Q = fun n ↦ A n * R n := by ext n i j; simp [Q, Matrix.mul_sub]
    rw [isAdmissibleAddPert_def, hAQ]
    exact isLyapunovSeq_mul hA hR_adm
  have hb_pos : 0 < lyapBound A := zero_lt_one.trans_le (one_le_lyapBound hA)
  have hsup_le : seqSupNorm Q ≤ lyapBound A * seqSupNorm (fun n ↦ R n - 1) := by
    rw [seqSupNorm_le_iff (bddAbove_norm_of_isAdmissibleAddPert hA hQ_adm)]
    intro n
    exact (Matrix.l2_opNorm_mul (A n) (R n - 1)).trans (mul_le_mul (norm_le_lyapBound hA n)
      (norm_le_seqSupNorm (bddAbove_norm_sub_one_of_isAdmissibleMultPert hR_adm) n)
      (norm_nonneg (R n - 1)) hb_pos.le)
  refine ⟨Q, ⟨hQ_adm, hsup_le.trans_lt (mul_lt_mul_of_pos_left hR_sup hb_pos)⟩, fun n ↦ ?_⟩
  simp [Q, Matrix.mul_sub]

/-- Equality of global additive and multiplicative spectral sets for a Lyapunov sequence. -/
theorem addSpectralSet_eq_multSpectralSet {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A) :
    addSpectralSet A = multSpectralSet A := by
  ext ν
  simp only [addSpectralSet, multSpectralSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨Q, hQ, hν⟩ ↦ ?_, fun ⟨R, hR, hν⟩ ↦ ?_⟩
  · obtain ⟨R, hR, hQR⟩ := (isAdmissibleAddPert_iff_exists_multPert hA Q).mp hQ
    have hsum : A + Q = fun n ↦ A n * R n := by
      ext n i j
      simp [hQR n]
    exact ⟨R, hR, hsum ▸ hν⟩
  · let Q : ℕ+ → Matrix (Fin s) (Fin s) ℝ := fun n ↦ A n * R n - A n
    have hQ : IsAdmissibleAddPert A Q :=
      (isAdmissibleAddPert_iff_exists_multPert hA Q).mpr ⟨R, hR, fun _ ↦ rfl⟩
    have hsum : A + Q = fun n ↦ A n * R n := by
      ext n i j
      simp [Q]
    exact ⟨Q, hQ, hsum.symm ▸ hν⟩

/-- Inclusion of additive spectral balls inside rescaled multiplicative spectral balls. -/
theorem addSpectralBall_subset_multSpectralBall {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A) (δ : ℝ) :
    addSpectralBall A δ ⊆ multSpectralBall A (lyapBound A * δ) := by
  rintro ν ⟨Q, hQ, rfl⟩
  obtain ⟨R, hR, hQR⟩ := exists_multPert_of_mem_addPertBall hA hQ
  have hsum : A + Q = fun n ↦ A n * R n := funext hQR
  exact ⟨R, hR, by rw [hsum]⟩

/-- Inclusion of multiplicative spectral balls inside rescaled additive spectral balls. -/
theorem multSpectralBall_subset_addSpectralBall {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A) (δ : ℝ) :
    multSpectralBall A δ ⊆ addSpectralBall A (lyapBound A * δ) := by
  rintro ν ⟨R, hR, rfl⟩
  obtain ⟨Q, hQ, hRQ⟩ := exists_addPert_of_mem_multPertBall hA hR
  have hprod : (fun n ↦ A n * R n) = A + Q := funext hRQ
  exact ⟨Q, hQ, by rw [hprod]⟩

/-- Banach small-perturbation criterion: any matrix sequence `R` with `‖R n - 1‖ ≤ r < 1` for
all `n : ℕ+` is an admissible multiplicative perturbation. -/
theorem isAdmissibleMultPert_of_norm_sub_one_le {s : ℕ} [NeZero s]
    {R : ℕ+ → Matrix (Fin s) (Fin s) ℝ} {r : ℝ} (hr : r < 1)
    (hR : ∀ n : ℕ+, ‖R n - 1‖ ≤ r) :
    IsAdmissibleMultPert R := by
  have hone : ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ = 1 := norm_one_matrix_eq_one s
  have hbanach : ∀ n : ℕ+, IsUnit (R n) ∧ ‖(R n)⁻¹‖ ≤ 1 / (1 - r) := by
    intro n
    have hprod : ‖(1 : Matrix (Fin s) (Fin s) ℝ)⁻¹‖ * ‖R n - 1‖ < 1 := by
      rw [inv_one, hone, one_mul]
      exact (hR n).trans_lt hr
    obtain ⟨hu, hinv⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hprod
    rw [add_sub_cancel] at hu hinv
    rw [inv_one, hone, one_mul] at hinv
    refine ⟨hu, hinv.trans (one_div_le_one_div_of_le (sub_pos.mpr hr) (sub_le_sub_left (hR n) 1))⟩
  refine ⟨fun n ↦ (hbanach n).1, ⟨1 + r, ?_⟩, ⟨1 / (1 - r), ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    calc ‖R n‖ = ‖1 + (R n - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ + ‖R n - 1‖ := norm_add_le _ _
      _ ≤ 1 + r := add_le_add hone.le (hR n)
  · rintro _ ⟨n, rfl⟩
    exact (hbanach n).2

end SpectralPerturbations

section StabilityAndOpenness

/-- Spectral stability of $x(n + 1) = A(n)\,x(n)$: small additive perturbations keep the perturbed
Lyapunov spectrum inside arbitrarily small $\ell^\infty$ neighborhoods of `lyapSpectrum A`. -/
def IsLyapSpectrumStable {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, addSpectralBall A δ ⊆ specNbhd (lyapSpectrum A).val ε

/-- Definitional unfolding of `Dynamics.IsLyapSpectrumStable`. -/
lemma isLyapSpectrumStable_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsLyapSpectrumStable A ↔
      ∀ ε > 0, ∃ δ > 0, addSpectralBall A δ ⊆ specNbhd (lyapSpectrum A).val ε := Iff.rfl

/-- Equivalence between additive and multiplicative spectral stability for a Lyapunov sequence. -/
theorem isLyapSpectrumStable_iff_mult {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A) :
    IsLyapSpectrumStable A ↔
      ∀ ε > 0, ∃ δ > 0, multSpectralBall A δ ⊆ specNbhd (lyapSpectrum A).val ε := by
  have hb_pos : 0 < lyapBound A := zero_lt_one.trans_le (one_le_lyapBound hA)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, hsub⟩ := h ε hε
    refine ⟨δ₀ / lyapBound A, div_pos hδ₀ hb_pos, ?_⟩
    have hmul := multSpectralBall_subset_addSpectralBall hA (δ₀ / lyapBound A)
    rw [mul_div_cancel₀ δ₀ hb_pos.ne'] at hmul
    exact hmul.trans hsub
  · obtain ⟨δ₀, hδ₀, hsub⟩ := h ε hε
    refine ⟨δ₀ / lyapBound A, div_pos hδ₀ hb_pos, ?_⟩
    have hmul := addSpectralBall_subset_multSpectralBall hA (δ₀ / lyapBound A)
    rw [mul_div_cancel₀ δ₀ hb_pos.ne'] at hmul
    exact hmul.trans hsub

/-- Spectral openness of $x(n + 1) = A(n)\,x(n)$: the multiplicative perturbation map
$R \mapsto \lambda(A R)$ is open at $R \equiv I_s$. -/
def IsLyapSpectrumOpen {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ ε > 0, ∃ γ > 0, specNbhd (lyapSpectrum A).val γ ⊆ multSpectralBall A ε

/-- Definitional unfolding of `Dynamics.IsLyapSpectrumOpen`. -/
lemma isLyapSpectrumOpen_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsLyapSpectrumOpen A ↔
      ∀ ε > 0, ∃ γ > 0, specNbhd (lyapSpectrum A).val γ ⊆ multSpectralBall A ε := Iff.rfl

/-- Local assignability of the Lyapunov spectrum under small multiplicative matrix controls. -/
def IsLyapSpectrumLocallyAssignable {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  ∀ ε > 0, ∃ γ > 0, ∀ μ ∈ specNbhd (lyapSpectrum A).val γ,
    ∃ R ∈ multPertBall ε, lyapSpectrum (fun n ↦ A n * R n) = μ

/-- Definitional unfolding of `Dynamics.IsLyapSpectrumLocallyAssignable`. -/
lemma isLyapSpectrumLocallyAssignable_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsLyapSpectrumLocallyAssignable A ↔
      ∀ ε > 0, ∃ γ > 0, ∀ μ ∈ specNbhd (lyapSpectrum A).val γ,
        ∃ R ∈ multPertBall ε, lyapSpectrum (fun n ↦ A n * R n) = μ := Iff.rfl

/-- Equivalence between spectral openness and local assignability under multiplicative controls. -/
theorem isLyapSpectrumOpen_iff_locallyAssignable {s : ℕ}
    (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsLyapSpectrumOpen A ↔ IsLyapSpectrumLocallyAssignable A := by
  simp only [IsLyapSpectrumOpen, IsLyapSpectrumLocallyAssignable, Set.subset_def,
    mem_multSpectralBall_iff, eq_comm]

/-- Equivalence between multiplicative and additive spectral openness for a Lyapunov sequence. -/
theorem isLyapSpectrumOpen_iff_add {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A) :
    IsLyapSpectrumOpen A ↔
      ∀ ε > 0, ∃ γ > 0, specNbhd (lyapSpectrum A).val γ ⊆ addSpectralBall A ε := by
  have hb_pos : 0 < lyapBound A := zero_lt_one.trans_le (one_le_lyapBound hA)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨γ, hγ, hsub⟩ := h (ε / lyapBound A) (div_pos hε hb_pos)
    have hmul := multSpectralBall_subset_addSpectralBall hA (ε / lyapBound A)
    rw [mul_div_cancel₀ ε hb_pos.ne'] at hmul
    exact ⟨γ, hγ, hsub.trans hmul⟩
  · obtain ⟨γ, hγ, hsub⟩ := h (ε / lyapBound A) (div_pos hε hb_pos)
    have hmul := addSpectralBall_subset_multSpectralBall hA (ε / lyapBound A)
    rw [mul_div_cancel₀ ε hb_pos.ne'] at hmul
    exact ⟨γ, hγ, hsub.trans hmul⟩

end StabilityAndOpenness

section LyapunovTransformations

/-- The transformed coefficient sequence $\widetilde{A}(n) = L(n + 1)\,A(n)\,L(n)^{-1}$ induced
by a time-dependent change of coordinates $y(n) = L(n)\,x(n)$. -/
noncomputable def lyapTransformSeq {s : ℕ} (L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (n : ℕ+) :
    Matrix (Fin s) (Fin s) ℝ :=
  L (n + 1) * A n * (L n)⁻¹

/-- Definitional unfolding of `Dynamics.lyapTransformSeq`. -/
lemma lyapTransformSeq_def {s : ℕ} (L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (n : ℕ+) :
    lyapTransformSeq L A n = L (n + 1) * A n * (L n)⁻¹ := rfl

/-- The identity Lyapunov transformation leaves `A` unchanged. -/
@[simp]
theorem lyapTransformSeq_one_left {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    lyapTransformSeq (1 : ℕ+ → Matrix (Fin s) (Fin s) ℝ) A = A := by
  ext n i j
  simp [lyapTransformSeq]

/-- A Lyapunov transformation maps any Lyapunov sequence `A` to a Lyapunov sequence. -/
theorem isLyapunovSeq_lyapTransformSeq {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : IsLyapunovSeq L) (hA : IsLyapunovSeq A) :
    IsLyapunovSeq (lyapTransformSeq L A) :=
  isLyapunovSeq_mul (isLyapunovSeq_mul (isLyapunovSeq_shift hL) hA) (isLyapunovSeq_inv hL)

private lemma forwardProd_lyapTransformSeq {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : ∀ n, IsUnit (L n)) (m : ℕ+) (k : ℕ) :
    forwardProd (lyapTransformSeq L A) m k =
      L ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ * forwardProd A m k * (L m)⁻¹ := by
  induction k with
  | zero =>
    have h0 : (⟨(m : ℕ) + 0, Nat.add_pos_left m.pos 0⟩ : ℕ+) = m := Subtype.ext (add_zero _)
    rw [h0, forwardProd_zero, forwardProd_zero, Matrix.mul_one,
      Matrix.mul_nonsing_inv (L m) ((L m).isUnit_iff_isUnit_det.mp (hL m))]
  | succ k ih =>
    let mk : ℕ+ := ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩
    have hmk : (⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℕ+) = mk := rfl
    have hsucc : (⟨(m : ℕ) + (k + 1), Nat.add_pos_left m.pos (k + 1)⟩ : ℕ+) = (mk + 1 : ℕ+) :=
      Subtype.ext rfl
    rw [forwardProd_succ, hmk, ih, lyapTransformSeq, hsucc, forwardProd_succ, hmk]
    have hinv : (L mk)⁻¹ * L mk = 1 :=
      Matrix.nonsing_inv_mul (L mk) ((L mk).isUnit_iff_isUnit_det.mp (hL mk))
    calc (L (mk + 1) * A mk * (L mk)⁻¹) * (L mk * forwardProd A m k * (L m)⁻¹)
        = L (mk + 1) * A mk * ((L mk)⁻¹ * L mk) * forwardProd A m k * (L m)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = L (mk + 1) * (A mk * forwardProd A m k) * (L m)⁻¹ := by
            rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Transition matrix formula for a Lyapunov transformation:
$X_{\widetilde{A}}(n, m) = L(n)\,X_A(n, m)\,L(m)^{-1}$. -/
theorem transitionMatrix_lyapTransformSeq {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : ∀ n, IsUnit (L n))
    (n m : ℕ+) :
    transitionMatrix (lyapTransformSeq L A) n m =
      L n * transitionMatrix A n m * (L m)⁻¹ := by
  rcases le_total m n with hmn | hnm
  · have hidx : (⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)),
        Nat.add_pos_left m.pos ((n : ℕ) - m)⟩ : ℕ+) = n := Subtype.ext (Nat.add_sub_of_le hmn)
    have hfp := forwardProd_lyapTransformSeq (A := A) hL m ((n : ℕ) - m)
    rw [hidx] at hfp
    simp only [transitionMatrix_def, hmn, ↓reduceIte, hfp]
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [Matrix.mul_nonsing_inv (L n) ((L n).isUnit_iff_isUnit_det.mp (hL n))]
    · have hnot : ¬ m ≤ n := not_le.mpr hlt
      have hidx : (⟨(n : ℕ) + ((m : ℕ) - (n : ℕ)),
          Nat.add_pos_left n.pos ((m : ℕ) - n)⟩ : ℕ+) = m := Subtype.ext (Nat.add_sub_of_le hnm)
      have hfp := forwardProd_lyapTransformSeq (A := A) hL n ((m : ℕ) - n)
      rw [hidx] at hfp
      simp only [transitionMatrix_def, hnot, ↓reduceIte, hfp, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv (L n) ((L n).isUnit_iff_isUnit_det.mp (hL n)),
        Matrix.mul_assoc]

private lemma toEuclideanLin_mul {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℝ)
    (v : EuclideanSpace ℝ (Fin s)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_inv_mul_self {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ}
    (hM : IsUnit M) (v : EuclideanSpace ℝ (Fin s)) :
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M v) = v := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  rw [← toEuclideanLin_mul, hinv, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- A Lyapunov transformation maps every solution `x` of `A` to a solution `n ↦ L n (x n)` of
`lyapTransformSeq L A`. -/
theorem isLinearDiscreteSol_lyapTransformSeq {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : ∀ n, IsUnit (L n))
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) :
    IsLinearDiscreteSol (lyapTransformSeq L A)
      (fun n ↦ Matrix.toEuclideanLin (L n) (x n)) := by
  intro n
  dsimp only
  rw [hx n, lyapTransformSeq, toEuclideanLin_mul, toEuclideanLin_mul,
    toEuclideanLin_inv_mul_self (hL n)]

/-- A Lyapunov transformation maps every fundamental system of solutions of `A` to a fundamental
system of solutions of `lyapTransformSeq L A`. -/
theorem isFSS_lyapTransformSeq {s : ℕ}
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : ∀ n, IsUnit (L n))
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ) :
    IsFSS (lyapTransformSeq L A) (fun i n ↦ Matrix.toEuclideanLin (L n) (Φ i n)) := by
  refine ⟨fun i ↦ isLinearDiscreteSol_lyapTransformSeq hL (hΦ.1 i), ?_⟩
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hsum : ∑ i : Fin s, c i • Φ i = 0 := by
    ext n j
    have hcn : (∑ i : Fin s, c i • Matrix.toEuclideanLin (L n) (Φ i n)) = 0 := by
      simpa using congrFun hc n
    have hmap : Matrix.toEuclideanLin (L n)⁻¹
        (∑ i : Fin s, c i • Matrix.toEuclideanLin (L n) (Φ i n)) = 0 := by
      rw [hcn, map_zero]
    simp only [map_sum, map_smul, toEuclideanLin_inv_mul_self (hL n)] at hmap
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v j) hmap
  exact Fintype.linearIndependent_iff.mp hΦ.2 c hsum

private lemma norm_toEuclideanLin_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (v : EuclideanSpace ℝ (Fin s)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin s) (n := Fin s)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm v

private lemma tendsto_const_div_pnatCast_zero (c : ℝ) :
    Tendsto (fun n : ℕ+ ↦ c / (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_atTop.mpr fun r ↦
    let ⟨k, hk⟩ := exists_nat_gt r
    ⟨⟨k + 1, Nat.succ_pos k⟩, fun _ hn ↦
      (hk.trans (by exact_mod_cast Nat.lt_succ_self k)).le.trans (Nat.cast_le.mpr hn)⟩

private lemma limsup_le_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f ≤ Filter.limsup u f := by
  have hshift : ∀ {p q : α → ℝ} {a ε : ℝ}, (∀ᶠ n in f, |q n - p n| ≤ ε) →
      (∀ᶠ n in f, p n ≤ a) → ∀ᶠ n in f, q n ≤ a + ε := fun hqp hp ↦ by
    filter_upwards [hp, hqp] with n h1 h2; linarith [(abs_le.mp h2).2]
  have hsub' : ∀ ε > 0, ∀ᶠ n in f, |u n - v n| ≤ ε := fun ε hε ↦ by
    filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  set Su : Set ℝ := { a : ℝ | ∀ᶠ n in f, u n ≤ a }
  set Sv : Set ℝ := { a : ℝ | ∀ᶠ n in f, v n ≤ a }
  have hne : Su.Nonempty ↔ Sv.Nonempty :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (h 1 zero_lt_one) ha⟩,
     fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (hsub' 1 zero_lt_one) ha⟩⟩
  have hbdd : BddBelow Su ↔ BddBelow Sv :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (hsub' 1 zero_lt_one) ha)]⟩,
     fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (h 1 zero_lt_one) ha)]⟩⟩
  by_cases hcond : Su.Nonempty ∧ BddBelow Su
  · exact le_csInf hcond.1 fun a ha ↦ le_of_forall_pos_le_add fun ε hε ↦
      csInf_le (hbdd.mp hcond.2) (hshift (h ε hε) ha)
  · have hnotv : ¬ (Sv.Nonempty ∧ BddBelow Sv) := fun hv ↦ hcond ⟨hne.mpr hv.1, hbdd.mpr hv.2⟩
    have hsInf_eq : ∀ {S : Set ℝ}, ¬ (S.Nonempty ∧ BddBelow S) → sInf S = 0 := fun {S} hS ↦
      (not_and_or.mp hS).elim
        (fun h1 ↦ by rw [Set.not_nonempty_iff_eq_empty.mp h1, Real.sInf_empty])
        Real.sInf_of_not_bddBelow
    rw [hsInf_eq hcond, hsInf_eq hnotv]

private lemma limsup_eq_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f = Filter.limsup u f :=
  le_antisymm (limsup_le_of_tendsto_abs_sub h)
    (limsup_le_of_tendsto_abs_sub fun ε hε ↦ by
      filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm])

/-- Any Lyapunov sequence `L` preserves the upper Lyapunov exponent of every sequence
`x : ℕ+ → EuclideanSpace ℝ (Fin s)`. -/
theorem lyapExp_lyapTransform {s : ℕ}
    {L : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : IsLyapunovSeq L)
    (x : ℕ+ → EuclideanSpace ℝ (Fin s)) :
    lyapExp (fun n ↦ Matrix.toEuclideanLin (L n) (x n)) = lyapExp x := by
  by_cases hs : s = 0
  · subst hs
    have hx_eq : (fun n ↦ Matrix.toEuclideanLin (L n) (x n)) = x := by
      ext n i; exact i.elim0
    rw [hx_eq]
  have hne_s : NeZero s := ⟨hs⟩
  have hb1 : 1 ≤ lyapBound L := one_le_lyapBound hL
  have hb_pos : 0 < lyapBound L := zero_lt_one.trans_le hb1
  have hlog_nn : 0 ≤ Real.log (lyapBound L) := Real.log_nonneg hb1
  refine limsup_eq_of_tendsto_abs_sub fun ε hε ↦ ?_
  filter_upwards [(tendsto_const_div_pnatCast_zero (Real.log (lyapBound L))).eventually
    (gt_mem_nhds hε)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  by_cases hxn : x n = 0
  · have hdiv_nn : 0 ≤ Real.log (lyapBound L) / (n : ℝ) := div_nonneg hlog_nn hn_pos.le
    simpa [hxn] using hdiv_nn.trans hn.le
  · have hinv_eq : Matrix.toEuclideanLin (L n)⁻¹ (Matrix.toEuclideanLin (L n) (x n)) = x n :=
      toEuclideanLin_inv_mul_self (hL.1 n) (x n)
    have hyn0 : Matrix.toEuclideanLin (L n) (x n) ≠ 0 := fun hy0 ↦
      hxn (by rw [← hinv_eq, hy0, map_zero])
    have hx_pos : 0 < ‖x n‖ := norm_pos_iff.mpr hxn
    have hy_pos : 0 < ‖Matrix.toEuclideanLin (L n) (x n)‖ := norm_pos_iff.mpr hyn0
    have hupper : ‖Matrix.toEuclideanLin (L n) (x n)‖ ≤ lyapBound L * ‖x n‖ :=
      (norm_toEuclideanLin_le (L n) (x n)).trans
        (mul_le_mul_of_nonneg_right (norm_le_lyapBound hL n) (norm_nonneg (x n)))
    have hlower : ‖x n‖ ≤ lyapBound L * ‖Matrix.toEuclideanLin (L n) (x n)‖ := by
      calc ‖x n‖ = ‖Matrix.toEuclideanLin (L n)⁻¹ (Matrix.toEuclideanLin (L n) (x n))‖ := by
            rw [hinv_eq]
        _ ≤ ‖(L n)⁻¹‖ * ‖Matrix.toEuclideanLin (L n) (x n)‖ :=
            norm_toEuclideanLin_le (L n)⁻¹ _
        _ ≤ lyapBound L * ‖Matrix.toEuclideanLin (L n) (x n)‖ :=
            mul_le_mul_of_nonneg_right (norm_inv_le_lyapBound hL n) (norm_nonneg _)
    have hlog_upper : Real.log ‖Matrix.toEuclideanLin (L n) (x n)‖ - Real.log ‖x n‖ ≤
        Real.log (lyapBound L) := by
      have h1 := (Real.log_le_log hy_pos hupper).trans_eq
        (Real.log_mul hb_pos.ne' hx_pos.ne')
      linarith
    have hlog_lower : -Real.log (lyapBound L) ≤
        Real.log ‖Matrix.toEuclideanLin (L n) (x n)‖ - Real.log ‖x n‖ := by
      have h1 := (Real.log_le_log hx_pos hlower).trans_eq
        (Real.log_mul hb_pos.ne' hy_pos.ne')
      linarith
    have habs : |Real.log ‖Matrix.toEuclideanLin (L n) (x n)‖ / (n : ℝ) -
        Real.log ‖x n‖ / (n : ℝ)| ≤ Real.log (lyapBound L) / (n : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlog_lower, hlog_upper⟩) hn_pos.le
    exact habs.trans hn.le

/-- A fundamental system of solutions `Φ` of `A` is normal if and only if its image under a
Lyapunov transformation `L` is normal for `lyapTransformSeq L A`. -/
theorem isNormalFSS_lyapTransformSeq {s : ℕ} [NeZero s]
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : IsLyapunovSeq L) (hA : IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ) :
    IsNormalFSS (lyapTransformSeq L A) (fun i n ↦ Matrix.toEuclideanLin (L n) (Φ i n)) ↔
      IsNormalFSS A Φ := by
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) :=
    fun i n ↦ Matrix.toEuclideanLin (L n) (Φ i n)
  have hLA : IsLyapunovSeq (lyapTransformSeq L A) := isLyapunovSeq_lyapTransformSeq hL hA
  have hΨ : IsFSS (lyapTransformSeq L A) Ψ := isFSS_lyapTransformSeq hL.1 hΦ
  rw [isNormalFSS_iff_isIncompressibleFSS hLA hΨ, isNormalFSS_iff_isIncompressibleFSS hA hΦ]
  have hsum : ∀ c : Fin s → ℝ,
      (∑ i : Fin s, c i • Ψ i) =
        fun n ↦ Matrix.toEuclideanLin (L n) ((∑ i : Fin s, c i • Φ i) n) :=
    fun c ↦ by ext n j; simp [Ψ, map_sum, map_smul]
  have hexp : ∀ i, lyapExp (Ψ i) = lyapExp (Φ i) := fun i ↦ lyapExp_lyapTransform hL (Φ i)
  simp_rw [isIncompressibleFSS_def, hsum, lyapExp_lyapTransform hL, hexp]

/-- Invariance of the Lyapunov spectrum under Lyapunov coordinate transformations. -/
theorem lyapSpectrum_lyapTransformSeq {s : ℕ} [NeZero s]
    {L A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hL : IsLyapunovSeq L) (hA : IsLyapunovSeq A) :
    lyapSpectrum (lyapTransformSeq L A) = lyapSpectrum A := by
  ext j
  obtain ⟨Φ, hΦ_fss, hΦ_norm⟩ := exists_isNormalFSS hA
  let Ψ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) :=
    fun i n ↦ Matrix.toEuclideanLin (L n) (Φ i n)
  have hLA : IsLyapunovSeq (lyapTransformSeq L A) := isLyapunovSeq_lyapTransformSeq hL hA
  have hΨ_fss : IsFSS (lyapTransformSeq L A) Ψ := isFSS_lyapTransformSeq hL.1 hΦ_fss
  have hΨ_norm : IsNormalFSS (lyapTransformSeq L A) Ψ :=
    (isNormalFSS_lyapTransformSeq hL hA hΦ_fss).mpr hΦ_norm
  have hexp : (fun i ↦ lyapExp (Ψ i)) = fun i ↦ lyapExp (Φ i) :=
    funext fun i ↦ lyapExp_lyapTransform hL (Φ i)
  rw [lyapSpectrum_eq_sort_of_isNormalFSS hLA hΨ_fss hΨ_norm,
    lyapSpectrum_eq_sort_of_isNormalFSS hA hΦ_fss hΦ_norm, hexp]

/-- The constant diagonal matrix sequence $A(n) \equiv \mathrm{diag}(d_0, \dots, d_{s-1})$. -/
def constDiagSeq {s : ℕ} (d : Fin s → ℝ) : ℕ+ → Matrix (Fin s) (Fin s) ℝ :=
  fun _ ↦ Matrix.diagonal d

/-- Definitional unfolding of `Dynamics.constDiagSeq`. -/
lemma constDiagSeq_def {s : ℕ} (d : Fin s → ℝ) :
    constDiagSeq d = fun _ ↦ Matrix.diagonal d := rfl

/-- Evaluation of `Dynamics.constDiagSeq`. -/
@[simp]
lemma constDiagSeq_apply {s : ℕ} (d : Fin s → ℝ) (n : ℕ+) :
    constDiagSeq d n = Matrix.diagonal d := rfl

/-- Any constant diagonal matrix sequence with nonzero diagonal entries is a Lyapunov sequence. -/
theorem isLyapunovSeq_constDiagSeq {s : ℕ} {d : Fin s → ℝ} (hd : ∀ i : Fin s, d i ≠ 0) :
    IsLyapunovSeq (constDiagSeq d) := by
  have hunit : IsUnit (Matrix.diagonal d) :=
    (Matrix.diagonal d).isUnit_iff_isUnit_det.mpr
      (by rw [Matrix.det_diagonal]; exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i))
  refine ⟨fun _ ↦ hunit, ⟨‖Matrix.diagonal d‖, ?_⟩, ⟨‖(Matrix.diagonal d)⁻¹‖, ?_⟩⟩
  · rintro _ ⟨_, rfl⟩; exact le_rfl
  · rintro _ ⟨_, rfl⟩; exact le_rfl

private noncomputable def diagSol {s : ℕ} (d : Fin s → ℝ) (i : Fin s) (n : ℕ+) :
    EuclideanSpace ℝ (Fin s) :=
  (d i) ^ ((n : ℕ) - 1) • EuclideanSpace.single i (1 : ℝ)

private lemma isFSS_diagSol {s : ℕ} {d : Fin s → ℝ} (hd : ∀ i : Fin s, d i ≠ 0) :
    IsFSS (constDiagSeq d) (diagSol d) := by
  have hsol : ∀ i, IsLinearDiscreteSol (constDiagSeq d) (diagSol d i) := by
    intro i n
    ext j
    simp only [diagSol, constDiagSeq_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    change (d i) ^ (((n + 1 : ℕ+) : ℕ) - 1) * (EuclideanSpace.single i (1 : ℝ)) j =
      d j * ((d i) ^ ((n : ℕ) - 1) * (EuclideanSpace.single i (1 : ℝ)) j)
    by_cases hji : j = i
    · subst hji
      have hn : 1 ≤ (n : ℕ) := n.pos
      have hsucc : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by
        change (n : ℕ) + 1 - 1 = (n : ℕ) - 1 + 1
        omega
      rw [hsucc, pow_succ']
      ring
    · simp [EuclideanSpace.single, hji]
  refine (isFSS_iff_linearIndependent_at (isLyapunovSeq_constDiagSeq hd).1 hsol 1).mpr ?_
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v j) hc
  simp only [diagSol, PNat.val_ofNat, Nat.sub_self, pow_zero, one_smul, PiLp.zero_apply] at hj
  simpa [EuclideanSpace.single, Pi.single_apply] using hj

private lemma lyapExp_diagSol {s : ℕ} (d : Fin s → ℝ) (i : Fin s) :
    lyapExp (diagSol d i) = Real.log |d i| := by
  have hnorm : ∀ n : ℕ+, ‖diagSol d i n‖ = |d i| ^ ((n : ℕ) - 1) := fun n ↦ by
    rw [diagSol, norm_smul, Real.norm_eq_abs, abs_pow, PiLp.norm_single, norm_one, mul_one]
  have hexp : ∀ n : ℕ+, Real.log ‖diagSol d i n‖ / (n : ℝ) =
      Real.log |d i| - Real.log |d i| / (n : ℝ) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub n.pos, Nat.cast_one]
    rw [hnorm n, Real.log_pow, hcast]
    field_simp
  have htend : Tendsto (fun n : ℕ+ ↦ Real.log ‖diagSol d i n‖ / (n : ℝ))
      atTop (nhds (Real.log |d i|)) := by
    simp_rw [hexp]
    simpa using tendsto_const_nhds.sub (tendsto_const_div_pnatCast_zero (Real.log |d i|))
  exact htend.limsup_eq

private lemma isNormalFSS_diagSol {s : ℕ} [NeZero s] {d : Fin s → ℝ} (hd : ∀ i : Fin s, d i ≠ 0) :
    IsNormalFSS (constDiagSeq d) (diagSol d) := by
  rw [isNormalFSS_iff_isIncompressibleFSS (isLyapunovSeq_constDiagSeq hd) (isFSS_diagSol hd)]
  intro c hc
  set J : Finset (Fin s) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hJ : J.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using hc)
  set M : ℝ := J.sup' hJ (fun i ↦ Real.log |d i|)
  obtain ⟨i₀, hi₀J, hi₀M⟩ := Finset.exists_mem_eq_sup' hJ (fun i ↦ Real.log |d i|)
  have hC₁_pos : 0 < |c i₀| := abs_pos.mpr (Finset.mem_filter.mp hi₀J).2
  set C₂ : ℝ := ∑ i ∈ J, |c i|
  have hC₂_pos : 0 < C₂ :=
    hC₁_pos.trans_le (Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i)) hi₀J)
  have hdi₀_eq : |d i₀| = Real.exp M := by
    change |d i₀| = Real.exp (J.sup' hJ fun i ↦ Real.log |d i|)
    rw [hi₀M, Real.exp_log (abs_pos.mpr (hd i₀))]
  have hlower : ∀ n : ℕ+, |c i₀| * (Real.exp M) ^ ((n : ℕ) - 1) ≤
      ‖(∑ i : Fin s, c i • diagSol d i) n‖ := fun n ↦ by
    have hcoord : ((∑ i : Fin s, c i • diagSol d i) n) i₀ = c i₀ * (d i₀) ^ ((n : ℕ) - 1) := by
      simp [diagSol, EuclideanSpace.single, Pi.single_apply]
    calc |c i₀| * (Real.exp M) ^ ((n : ℕ) - 1)
        = |c i₀ * (d i₀) ^ ((n : ℕ) - 1)| := by rw [abs_mul, abs_pow, hdi₀_eq]
      _ = ‖((∑ i : Fin s, c i • diagSol d i) n) i₀‖ := by rw [hcoord]; rfl
      _ ≤ ‖(∑ i : Fin s, c i • diagSol d i) n‖ := PiLp.norm_apply_le _ i₀
  have hupper : ∀ n : ℕ+, ‖(∑ i : Fin s, c i • diagSol d i) n‖ ≤
      C₂ * (Real.exp M) ^ ((n : ℕ) - 1) := fun n ↦ by
    have hsum_J : (∑ i : Fin s, c i • diagSol d i) n = ∑ i ∈ J, c i • diagSol d i n := by
      simp only [Finset.sum_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiJ ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiJ
      simp [hiJ]
    rw [hsum_J]
    refine (norm_sum_le J fun i ↦ c i • diagSol d i n).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [diagSol, norm_smul, Real.norm_eq_abs, abs_pow, PiLp.norm_single, norm_one, mul_one]
    have hle_exp : |d i| ≤ Real.exp M := by
      rw [← Real.exp_log (abs_pos.mpr (hd i))]
      exact Real.exp_le_exp.mpr (Finset.le_sup' (fun k ↦ Real.log |d k|) hi)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg (d i)) hle_exp _) (abs_nonneg (c i))
  have hlog_eq : ∀ {C : ℝ}, 0 < C → ∀ n : ℕ+,
      Real.log (C * (Real.exp M) ^ ((n : ℕ) - 1)) / (n : ℝ) =
        Real.log C / (n : ℝ) + (M - M / (n : ℝ)) := fun {C} hC n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub n.pos, Nat.cast_one]
    rw [Real.log_mul hC.ne' (pow_pos (Real.exp_pos M) _).ne', Real.log_pow, Real.log_exp, hcast]
    field_simp
  have htend_of : ∀ C : ℝ,
      Tendsto (fun n : ℕ+ ↦ C / (n : ℝ) + (M - M / (n : ℝ))) atTop (nhds M) := fun C ↦ by
    simpa using (tendsto_const_div_pnatCast_zero C).add
      (tendsto_const_nhds.sub (tendsto_const_div_pnatCast_zero M))
  have htend : Tendsto
      (fun n : ℕ+ ↦ Real.log ‖(∑ i : Fin s, c i • diagSol d i) n‖ / (n : ℝ))
      atTop (nhds M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun n : ℕ+ ↦ Real.log ‖(∑ i : Fin s, c i • diagSol d i) n‖ / (n : ℝ))
      (htend_of (Real.log |c i₀|)) (htend_of (Real.log C₂))
      (fun n ↦ by
        dsimp only
        rw [← hlog_eq hC₁_pos n]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (mul_pos hC₁_pos (pow_pos (Real.exp_pos M) _)) (hlower n))
          (Nat.cast_nonneg _))
      (fun n ↦ by
        dsimp only
        rw [← hlog_eq hC₂_pos n]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log ((mul_pos hC₁_pos (pow_pos (Real.exp_pos M) _)).trans_le (hlower n))
            (hupper n))
          (Nat.cast_nonneg _))
  rw [lyapExp_def, htend.limsup_eq]
  exact Finset.sup'_congr hJ rfl fun i _ ↦ (lyapExp_diagSol d i).symm

/-- For a constant diagonal matrix sequence `constDiagSeq d` with nonzero diagonal entries ordered
so that `i ↦ Real.log |d i|` is monotone, the Lyapunov spectrum equals `i ↦ Real.log |d i|`. -/
theorem lyapSpectrum_constDiagSeq_of_monotone {s : ℕ} {d : Fin s → ℝ}
    (hd : ∀ i : Fin s, d i ≠ 0) (hmono : Monotone fun i ↦ Real.log |d i|) :
    (lyapSpectrum (constDiagSeq d)).val = fun i ↦ Real.log |d i| := by
  by_cases hs : s = 0
  · subst hs
    exact Subsingleton.elim _ _
  have hne_s : NeZero s := ⟨hs⟩
  have hmono' : Monotone fun i ↦ lyapExp (diagSol d i) := by
    simpa [lyapExp_diagSol d] using hmono
  rw [lyapSpectrum_eq_of_isNormalFSS (isLyapunovSeq_constDiagSeq hd) (isFSS_diagSol hd)
    (isNormalFSS_diagSol hd) hmono']
  exact funext (lyapExp_diagSol d)

end LyapunovTransformations

end Dynamics
