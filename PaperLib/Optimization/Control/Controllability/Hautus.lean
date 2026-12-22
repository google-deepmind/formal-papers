module

public import TauCeti.Analysis.Matrix.Exponential.Spectrum
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Popov–Belevitch–Hautus Spectral Criteria, Feedback Invariance, and Sampled Observability

This module develops the Popov–Belevitch–Hautus (PBH) eigenvector criteria for Kalman
controllability and observability, scalar-extension and feedback invariance, matrix exponential
Kronecker-difference calculus, continuous-time exponential observability and controllability on
open intervals, and Kalman–Ho–Narendra small-step sampled-time observability:

1. **Field-extension invariance and general-field Kalman duality**: entrywise `Matrix.map` of
   Kalman controllability and observability matrices, invariance of `Matrix.IsObservable` and
   `Matrix.IsControllable` along field homomorphisms (`Matrix.isObservable_map_iff`,
   `Matrix.isControllable_map_iff`), and transpose duality over arbitrary fields
   (`Matrix.isObservable_iff_isControllable_transpose_field`,
   `Matrix.isControllable_iff_isObservable_transpose_field`).
2. **State-feedback, output-injection, and output-feedback invariance**: invariance of
   `Matrix.reachableSubmodule` and `Matrix.IsControllable` under state feedback $A \mapsto A + B K$
   and of `Matrix.unobservableSubmodule` and `Matrix.IsObservable` under output injection
   $A \mapsto A + L C$, together with static output-feedback invariance $A \mapsto A + B H C$ over
   arbitrary commutative rings.
3. **Popov–Belevitch–Hautus (PBH) eigenvector criteria**: spectral characterizations of
   `Matrix.IsObservable` and `Matrix.IsControllable` over algebraically closed fields
   (`Matrix.isObservable_iff_pbh`, `Matrix.isControllable_iff_pbh`) and over $\mathbb{R}$ via
   complexification (`Matrix.isObservable_real_iff_pbh`, `Matrix.isControllable_real_iff_pbh`).
4. **Matrix exponential Kronecker-difference calculus**: Kronecker-difference propagator
   factorization `Matrix.exp_smul_kronecker_sub` (complementing `Matrix.exp_kronecker_one`,
   `Matrix.exp_one_kronecker`, `Matrix.exp_kroneckerSum`, and `Matrix.exp_smul_kroneckerSum`) and
   right-derivative orientation `Matrix.hasDerivAt_exp_smul_right`.
5. **Continuous-time exponential observability/controllability and sampled observability**:
   vanishing-output uniqueness on open intervals `(a, b)` for observable and controllable pairs
   (`Matrix.eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo`,
   `Matrix.eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo`,
   `Matrix.eq_zero_of_vecMul_exp_smul_mul_eq_zero_on_Ioo`), Kalman–Ho–Narendra preservation of
   observability under small-step zero-order-hold sampling $\exp(-d A)$ via the Mercator logarithm
   series (`Matrix.exists_pos_forall_isObservable_exp_neg_smul`), and concrete `Fin 2` PBH
   witnesses.

## Main declarations

- `Matrix.observabilityMatrix_map`, `Matrix.controllabilityMatrix_map`,
  `Matrix.transpose_controllabilityMatrix`, `Matrix.transpose_observabilityMatrix`,
  `Matrix.isObservable_map_iff`, `Matrix.isControllable_map_iff`,
  `Matrix.isObservable_iff_isControllable_transpose_field`,
  `Matrix.isControllable_iff_isObservable_transpose_field`.
- `Matrix.reachableSubmodule_add_mul`, `Matrix.isControllable_add_mul_iff`,
  `Matrix.unobservableSubmodule_add_mul`, `Matrix.isObservable_add_mul_iff`,
  `Matrix.isControllable_add_mul_mul_iff`, `Matrix.isObservable_add_mul_mul_iff`.
- `Matrix.isObservable_iff_pbh`, `Matrix.isControllable_iff_pbh`,
  `Matrix.isObservable_real_iff_pbh`, `Matrix.isControllable_real_iff_pbh`.
- `Matrix.exp_smul_kronecker_sub`, `Matrix.hasDerivAt_exp_smul_right`.
- `Matrix.eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo`,
  `Matrix.eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo`,
  `Matrix.eq_zero_of_vecMul_exp_smul_mul_eq_zero_on_Ioo`,
  `Matrix.exists_pos_forall_isObservable_exp_neg_smul`.
- `Matrix.exists_pbh_observable_and_not_fin_two`,
  `Matrix.exists_pbh_controllable_and_not_fin_two`.

## References

* Kang-Kang Zhang, Emilia Fridman, *Using delays for prescribed-time static output feedback
  stabilization of LTI controllable and observable systems*, arXiv:2610.38417 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Field-extension invariance and general-field Kalman duality -/

section FieldExtensionAndDuality

section CommRingMap
variable {R S n m p : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]

/-- Mapping entries along a ring homomorphism commutes with `Matrix.observabilityMatrix`. -/
theorem observabilityMatrix_map (f : R →+* S) (A : Matrix n n R) (C : Matrix p n R) :
    observabilityMatrix (A.map f) (C.map f) = (observabilityMatrix A C).map f := by
  ext q j
  have hpow : (A.map f) ^ (q.1 : ℕ) = (A ^ (q.1 : ℕ)).map f := by
    simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix A (q.1 : ℕ)).symm
  simp only [observabilityMatrix_apply, map_apply, hpow, Matrix.mul_apply, map_sum, map_mul]

/-- Mapping entries along a ring homomorphism commutes with `Matrix.controllabilityMatrix`. -/
theorem controllabilityMatrix_map (f : R →+* S) (A : Matrix n n R) (B : Matrix n m R) :
    controllabilityMatrix (A.map f) (B.map f) = (controllabilityMatrix A B).map f := by
  ext i q
  have hpow : (A.map f) ^ (q.1 : ℕ) = (A ^ (q.1 : ℕ)).map f := by
    simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix A (q.1 : ℕ)).symm
  simp only [controllabilityMatrix_apply, map_apply, hpow, Matrix.mul_apply, map_sum, map_mul]

/-- Transposing `Matrix.controllabilityMatrix A B` yields `Matrix.observabilityMatrix Aᵀ Bᵀ`. -/
theorem transpose_controllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) :
    (controllabilityMatrix A B)ᵀ = observabilityMatrix Aᵀ Bᵀ := by
  ext q i
  simp only [transpose_apply, controllabilityMatrix_apply, observabilityMatrix_apply,
    ← transpose_pow, ← transpose_mul]

/-- Transposing `Matrix.observabilityMatrix A C` yields `Matrix.controllabilityMatrix Aᵀ Cᵀ`. -/
theorem transpose_observabilityMatrix (A : Matrix n n R) (C : Matrix p n R) :
    (observabilityMatrix A C)ᵀ = controllabilityMatrix Aᵀ Cᵀ := by
  rw [← transpose_inj, transpose_transpose, transpose_controllabilityMatrix, transpose_transpose,
    transpose_transpose]

end CommRingMap

section FieldInvariance
variable {K L n m p : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]

/-- Scalar-extension invariance of Kalman observability: for any ring homomorphism `f : K →+* L`
between fields, `(A.map f, C.map f)` is observable over `L` if and only if `(A, C)` is observable
over `K`. -/
theorem isObservable_map_iff [Finite p] (f : K →+* L) (A : Matrix n n K) (C : Matrix p n K) :
    IsObservable (A.map f) (C.map f) ↔ IsObservable A C := by
  have : Fintype p := Fintype.ofFinite p
  rw [← observabilityRank_eq_card_iff_isObservable, ← observabilityRank_eq_card_iff_isObservable,
    observabilityRank_eq_rank, observabilityRank_eq_rank, observabilityMatrix_map,
    Matrix.rank_map]

/-- Scalar-extension invariance of Kalman controllability: for any ring homomorphism `f : K →+* L`
between fields, `(A.map f, B.map f)` is controllable over `L` if and only if `(A, B)` is
controllable over `K`. -/
theorem isControllable_map_iff [Fintype m] (f : K →+* L) (A : Matrix n n K) (B : Matrix n m K) :
    IsControllable (A.map f) (B.map f) ↔ IsControllable A B := by
  rw [← controllabilityRank_eq_card_iff_isControllable,
    ← controllabilityRank_eq_card_iff_isControllable, controllabilityRank_eq_rank,
    controllabilityRank_eq_rank, controllabilityMatrix_map, Matrix.rank_map]

/-- General-field Kalman observability–controllability duality: over any field `K`, `(A, C)` is
observable if and only if `(Aᵀ, Cᵀ)` is controllable. -/
theorem isObservable_iff_isControllable_transpose_field [Fintype p] {A : Matrix n n K}
    {C : Matrix p n K} :
    IsObservable A C ↔ IsControllable Aᵀ Cᵀ := by
  rw [← observabilityRank_eq_card_iff_isObservable,
    ← controllabilityRank_eq_card_iff_isControllable, observabilityRank_eq_rank,
    controllabilityRank_eq_rank, ← transpose_observabilityMatrix, Matrix.rank_transpose]

/-- General-field Kalman controllability–observability duality: over any field `K`, `(A, B)` is
controllable if and only if `(Aᵀ, Bᵀ)` is observable. -/
theorem isControllable_iff_isObservable_transpose_field [Fintype m] {A : Matrix n n K}
    {B : Matrix n m K} :
    IsControllable A B ↔ IsObservable Aᵀ Bᵀ := by
  rw [isObservable_iff_isControllable_transpose_field, transpose_transpose, transpose_transpose]

end FieldInvariance

end FieldExtensionAndDuality

/-! ### 2. State-feedback, output-injection, and output-feedback invariance -/

section FeedbackInvariance
variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma reachableSubmodule_add_mul_le [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (K : Matrix m n R) :
    reachableSubmodule (A + B * K) B ≤ reachableSubmodule A B := by
  have hmem : ∀ k : ℕ, ∀ v : m → R, ((A + B * K) ^ k * B) *ᵥ v ∈ reachableSubmodule A B := by
    intro k
    induction k with
    | zero =>
      intro v
      simpa using mulVec_mem_reachableSubmodule A B v
    | succ k ih =>
      intro v
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec, add_mulVec]
      refine add_mem ?_ ?_
      · exact map_mulVecLin_reachableSubmodule_le A B ⟨_, ih v, rfl⟩
      · rw [← mulVec_mulVec]
        exact mulVec_mem_reachableSubmodule A B _
  rw [reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact hmem k v

/-- State-feedback invariance of the Kalman reachable submodule over any commutative ring:
$\mathscr{R}(A + B K, B) = \mathscr{R}(A, B)$. -/
theorem reachableSubmodule_add_mul [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (K : Matrix m n R) :
    reachableSubmodule (A + B * K) B = reachableSubmodule A B := by
  refine le_antisymm (reachableSubmodule_add_mul_le A B K) ?_
  have h := reachableSubmodule_add_mul_le (A + B * K) B (-K)
  rwa [Matrix.mul_neg, add_neg_cancel_right] at h

/-- State-feedback invariance of controllability over any commutative ring:
$(A + B K, B)$ is controllable if and only if $(A, B)$ is controllable. -/
theorem isControllable_add_mul_iff [Fintype m] {A : Matrix n n R} {B : Matrix n m R}
    (K : Matrix m n R) :
    IsControllable (A + B * K) B ↔ IsControllable A B := by
  rw [isControllable_iff, isControllable_iff, reachableSubmodule_add_mul]

private lemma le_unobservableSubmodule_add_mul [Fintype p] (A : Matrix n n R) (C : Matrix p n R)
    (L : Matrix n p R) :
    unobservableSubmodule A C ≤ unobservableSubmodule (A + L * C) C := by
  intro x hx
  rw [mem_unobservableSubmodule_iff]
  have hpow : ∀ k : ℕ, ∀ y ∈ unobservableSubmodule A C,
      (A + L * C) ^ k *ᵥ y = A ^ k *ᵥ y := by
    intro k
    induction k with
    | zero =>
      intro y _
      simp
    | succ k ih =>
      intro y hy
      have hCy : C *ᵥ y = 0 := by
        simpa using (mem_unobservableSubmodule_iff.mp hy) 0
      have hAy : A *ᵥ y ∈ unobservableSubmodule A C :=
        map_mulVecLin_unobservableSubmodule_le A C ⟨y, hy, rfl⟩
      have hLCy : (L * C) *ᵥ y = 0 := by
        rw [← mulVec_mulVec, hCy, mulVec_zero]
      rw [pow_succ, ← mulVec_mulVec, add_mulVec, hLCy, add_zero, ih (A *ᵥ y) hAy,
        mulVec_mulVec, ← pow_succ]
  intro k
  rw [← mulVec_mulVec, hpow k x hx, mulVec_mulVec]
  exact (mem_unobservableSubmodule_iff.mp hx) k

/-- Output-injection invariance of the Kalman unobservable submodule over any commutative ring:
$\mathscr{U}(A + L C, C) = \mathscr{U}(A, C)$. -/
theorem unobservableSubmodule_add_mul [Fintype p] (A : Matrix n n R) (C : Matrix p n R)
    (L : Matrix n p R) :
    unobservableSubmodule (A + L * C) C = unobservableSubmodule A C := by
  refine le_antisymm ?_ (le_unobservableSubmodule_add_mul A C L)
  have h := le_unobservableSubmodule_add_mul (A + L * C) C (-L)
  rwa [Matrix.neg_mul, add_neg_cancel_right] at h

/-- Output-injection invariance of observability over any commutative ring:
$(A + L C, C)$ is observable if and only if $(A, C)$ is observable. -/
theorem isObservable_add_mul_iff [Fintype p] {A : Matrix n n R} {C : Matrix p n R}
    (L : Matrix n p R) :
    IsObservable (A + L * C) C ↔ IsObservable A C := by
  rw [isObservable_iff, isObservable_iff, unobservableSubmodule_add_mul]

/-- Static output-feedback invariance of controllability over any commutative ring:
$(A + B H C, B)$ is controllable if and only if $(A, B)$ is controllable. -/
theorem isControllable_add_mul_mul_iff [Fintype m] [Fintype p] {A : Matrix n n R}
    {B : Matrix n m R} (H : Matrix m p R) (C : Matrix p n R) :
    IsControllable (A + B * H * C) B ↔ IsControllable A B := by
  rw [Matrix.mul_assoc B H C]
  exact isControllable_add_mul_iff (H * C)

/-- Static output-feedback invariance of observability over any commutative ring:
$(A + B H C, C)$ is observable if and only if $(A, C)$ is observable. -/
theorem isObservable_add_mul_mul_iff [Fintype m] [Fintype p] {A : Matrix n n R}
    {C : Matrix p n R} (B : Matrix n m R) (H : Matrix m p R) :
    IsObservable (A + B * H * C) C ↔ IsObservable A C :=
  isObservable_add_mul_iff (B * H)

end FeedbackInvariance

/-! ### 3. Popov–Belevitch–Hautus (PBH) eigenvector criteria -/

section PBH

section AlgClosed
variable {K n m p : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

/-- **Popov–Belevitch–Hautus (PBH) eigenvector criterion for observability** over an algebraically
closed field: `(A, C)` is observable if and only if no nonzero right eigenvector of `A` lies in the
kernel of `C`. -/
theorem isObservable_iff_pbh {A : Matrix n n K} {C : Matrix p n K} :
    IsObservable A C ↔ ∀ (lam : K) (v : n → K), v ≠ 0 → A *ᵥ v = lam • v → C *ᵥ v ≠ 0 := by
  refine ⟨fun hobs lam v hv hAv hCv ↦ hv ?_, fun hpbh ↦ ?_⟩
  · have hpow : ∀ k : ℕ, A ^ k *ᵥ v = (lam ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, mul_comm, pow_succ']
    refine isObservable_iff_forall_eq_zero.mp hobs v fun k ↦ ?_
    rw [← mulVec_mulVec, hpow k, mulVec_smul, hCv, smul_zero]
  · rw [isObservable_iff]
    by_contra hne
    let U : Submodule K (n → K) := unobservableSubmodule A C
    have _ : Nontrivial U := (Submodule.nontrivial_iff_ne_bot).mpr hne
    let fU : Module.End K U :=
      A.mulVecLin.restrict fun x hx ↦ map_mulVecLin_unobservableSubmodule_le A C ⟨x, hx, rfl⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fU
    obtain ⟨⟨v, hvU⟩, hv_eig⟩ := hlam.exists_hasEigenvector
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
    have hAv : A *ᵥ v = lam • v := congrArg Subtype.val hv_eig.apply_eq_smul
    have hCv : C *ᵥ v = 0 := by
      simpa using (mem_unobservableSubmodule_iff.mp hvU) 0
    exact hpbh lam v hv_ne hAv hCv

/-- **Popov–Belevitch–Hautus (PBH) eigenvector criterion for controllability** over an
algebraically closed field: `(A, B)` is controllable if and only if no nonzero left eigenvector
(i.e. right eigenvector of `Aᵀ`) lies in the kernel of `Bᵀ`. -/
theorem isControllable_iff_pbh [Fintype m] {A : Matrix n n K} {B : Matrix n m K} :
    IsControllable A B ↔ ∀ (lam : K) (v : n → K), v ≠ 0 → Aᵀ *ᵥ v = lam • v → Bᵀ *ᵥ v ≠ 0 := by
  rw [isControllable_iff_isObservable_transpose_field, isObservable_iff_pbh]

end AlgClosed

section RealPBH
variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Real Popov–Belevitch–Hautus (PBH) observability criterion**: for real matrices `A` and `C`,
`(A, C)` is observable over `ℝ` if and only if no nonzero complex eigenvector of
`A.map (algebraMap ℝ ℂ)` lies in the kernel of `C.map (algebraMap ℝ ℂ)`. -/
theorem isObservable_real_iff_pbh [Finite p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsObservable A C ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [← isObservable_map_iff (algebraMap ℝ ℂ) A C, isObservable_iff_pbh]

/-- **Real Popov–Belevitch–Hautus (PBH) controllability criterion**: for real matrices `A` and `B`,
`(A, B)` is controllable over `ℝ` if and only if no nonzero complex eigenvector of
`Aᵀ.map (algebraMap ℝ ℂ)` lies in the kernel of `Bᵀ.map (algebraMap ℝ ℂ)`. -/
theorem isControllable_real_iff_pbh [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsControllable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ≠ 0 → (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [← isControllable_map_iff (algebraMap ℝ ℂ) A B, isControllable_iff_pbh]
  simp only [transpose_map]

end RealPBH

end PBH

/-! ### 4. Matrix exponential Kronecker-difference calculus -/

section MatrixExponentialCalculus

/-- Matrix exponential of a scaled Kronecker difference:
`exp (t • (A ⊗ₖ 1 - 1 ⊗ₖ B)) = exp (t • A) ⊗ₖ exp ((-t) • B)`. -/
theorem exp_smul_kronecker_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (t : ℝ) (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix m m ℝ) - (1 : Matrix n n ℝ) ⊗ₖ B)) =
      NormedSpace.exp (t • A) ⊗ₖ NormedSpace.exp ((-t) • B) := by
  have heq :
      t • (A ⊗ₖ (1 : Matrix m m ℝ) - (1 : Matrix n n ℝ) ⊗ₖ B) =
        kroneckerSum (t • A) ((-t) • B) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [kroneckerSum_def]
    change t * ((A ⊗ₖ (1 : Matrix m m ℝ)) (i₁, i₂) (j₁, j₂) -
        ((1 : Matrix n n ℝ) ⊗ₖ B) (i₁, i₂) (j₁, j₂)) =
      ((t • A) ⊗ₖ (1 : Matrix m m ℝ)) (i₁, i₂) (j₁, j₂) +
        ((1 : Matrix n n ℝ) ⊗ₖ ((-t) • B)) (i₁, i₂) (j₁, j₂)
    simp only [kronecker_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq, exp_kroneckerSum]

/-- Right-multiplied matrix-exponential derivative `d/dt exp (t • A) = exp (t • A) * A` (paired
with `Matrix.hasDerivAt_exp_smul_left` whose derivative is `A * exp (t • A)`). -/
theorem hasDerivAt_exp_smul_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t :=
  hasDerivAt_exp_smul A t

end MatrixExponentialCalculus

/-! ### 5. Continuous-time interval observability/controllability and sampled observability -/

section ContinuousAndSampledObservability

private lemma hasDerivAt_mul_exp_smul_mulVec_apply {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix p n ℝ) (v : n → ℝ) (t : ℝ) (i : p) :
    HasDerivAt (fun s : ℝ ↦ (M *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) i)
      (((M * A) *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  let ev : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (M *ᵥ (X *ᵥ v)) i
      map_add' := fun X Y ↦ by simp [add_mulVec, mulVec_add]
      map_smul' := fun r X ↦ by simp [smul_mulVec, mulVec_smul] }
  open scoped Matrix.Norms.Operator in
  have hd := ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp
  have heq : ev (A * NormedSpace.exp (t • A)) = ((M * A) *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i := by
    change (M *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ v)) i = _
    rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  exact heq ▸ hd

private lemma mul_pow_mulVec_exp_smul_eq_zero_on_Ioo {n p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {v : n → ℝ} {a b : ℝ}
    (hzero : ∀ t ∈ Set.Ioo a b, C *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0) :
    ∀ (k : ℕ), ∀ t ∈ Set.Ioo a b, (C * A ^ k) *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa using hzero t ht
  | succ k ih =>
    intro t ht
    ext i
    have hd := hasDerivAt_mul_exp_smul_mulVec_apply A (C * A ^ k) v t i
    have hev : (fun s : ℝ ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) i) =ᶠ[nhds t] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ congrFun (ih s hs) i
    have hd0 :
        HasDerivAt (fun s : ℝ ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) i) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have heq := hd.unique hd0
    rwa [Matrix.mul_assoc, ← pow_succ] at heq

/-- **Continuous-time exponential observability on an open interval**: if `(A, C)` is observable
over `ℝ`, `a < b`, and `C *ᵥ (exp (t • A) *ᵥ v) = 0` for all `t ∈ Set.Ioo a b`, then `v = 0`. -/
theorem eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo {n p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {v : n → ℝ} {a b : ℝ}
    (hobs : IsObservable A C) (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, C *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0) :
    v = 0 := by
  have ht₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hk := fun k : ℕ ↦ mul_pow_mulVec_exp_smul_eq_zero_on_Ioo hzero k ((a + b) / 2) ht₀
  have hw0 : NormedSpace.exp (((a + b) / 2) • A) *ᵥ v = 0 :=
    isObservable_iff_forall_eq_zero.mp hobs _ hk
  have hinj : Function.Injective (NormedSpace.exp (((a + b) / 2) • A)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp (((a + b) / 2) • A))
  exact hinj (hw0.trans (mulVec_zero _).symm)

/-- **Continuous-time dual exponential controllability on an open interval** (`mulVec` form): if
`(A, B)` is controllable over `ℝ`, `a < b`, and `Bᵀ *ᵥ (exp (t • Aᵀ) *ᵥ v) = 0` for all
`t ∈ Set.Ioo a b`, then `v = 0`. -/
theorem eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {v : n → ℝ} {a b : ℝ} (hctrl : IsControllable A B) (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, Bᵀ *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ v) = 0) :
    v = 0 :=
  eq_zero_of_exp_smul_mulVec_eq_zero_on_Ioo
    (isControllable_iff_isObservable_transpose.mp hctrl) hab hzero

/-- **Continuous-time dual exponential controllability on an open interval** (`vecMul` form): if
`(A, B)` is controllable over `ℝ`, `a < b`, and `v ᵥ* (exp (t • A) * B) = 0` for all
`t ∈ Set.Ioo a b`, then `v = 0`. -/
theorem eq_zero_of_vecMul_exp_smul_mul_eq_zero_on_Ioo {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {v : n → ℝ} {a b : ℝ} (hctrl : IsControllable A B) (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, v ᵥ* (NormedSpace.exp (t • A) * B) = 0) :
    v = 0 := by
  refine eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo hctrl hab fun t ht ↦ ?_
  have hEq : Bᵀ *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ v) = v ᵥ* (NormedSpace.exp (t • A) * B) := by
    rw [show t • Aᵀ = (t • A)ᵀ by simp, Matrix.exp_transpose, mulVec_transpose, mulVec_transpose,
      vecMul_vecMul]
  rw [hEq, hzero t ht]

section SampledLogEigenvector
open scoped Matrix.Norms.L2Operator

private lemma exists_pos_forall_log_exp_and_ball {n : Type*} [Fintype n] [DecidableEq n]
    (Aℂ : Matrix n n ℂ) :
    ∃ dA > 0, ∀ d : ℝ, 0 < d → d < dA →
      NormedSpace.log (NormedSpace.exp ((-d) • Aℂ)) = (-d) • Aℂ ∧
        ‖(1 : Matrix n n ℂ) - NormedSpace.exp ((-d) • Aℂ)‖ < 1 := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let φ : ℝ → Matrix n n ℂ := fun d ↦ (-d) • Aℂ
  have hφ_cont : Continuous φ := continuous_id.neg.smul continuous_const
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hev_log : ∀ᶠ X : Matrix n n ℂ in nhds 0, NormedSpace.log (NormedSpace.exp X) = X :=
    NormedSpace.eventually_log_exp (Matrix n n ℂ)
  have hball_cont :
      Continuous fun X : Matrix n n ℂ ↦ ‖(1 : Matrix n n ℂ) - NormedSpace.exp X‖ :=
    (continuous_const.sub NormedSpace.exp_continuous).norm
  have hev_ball :
      ∀ᶠ X : Matrix n n ℂ in nhds 0, ‖(1 : Matrix n n ℂ) - NormedSpace.exp X‖ < 1 := by
    have h0 : ‖(1 : Matrix n n ℂ) - NormedSpace.exp (0 : Matrix n n ℂ)‖ < 1 := by simp
    exact hball_cont.tendsto 0 |>.eventually (gt_mem_nhds h0)
  have hev_d :
      ∀ᶠ d : ℝ in nhds 0,
        NormedSpace.log (NormedSpace.exp (φ d)) = φ d ∧
          ‖(1 : Matrix n n ℂ) - NormedSpace.exp (φ d)‖ < 1 :=
    (hφ_cont.tendsto' 0 0 hφ0).eventually (hev_log.and hev_ball)
  obtain ⟨dA, hdA_pos, hdA⟩ := Metric.eventually_nhds_iff.mp hev_d
  refine ⟨dA, hdA_pos, fun d hd_pos hd_lt ↦ ?_⟩
  have hdist : dist d 0 < dA := by
    rwa [Real.dist_0_eq_abs, abs_of_pos hd_pos]
  exact hdA hdist

private lemma summable_mercator_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hball : ‖(1 : Matrix n n ℂ) - M‖ < 1) :
    Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • ((1 : Matrix n n ℂ) - M) ^ (j + 1) := by
  let instQ : NormedAlgebra ℚ (Matrix n n ℂ) :=
    { __ := (inferInstance : Algebra ℚ (Matrix n n ℂ))
      norm_smul_le := fun q X ↦ by
        have hq : q • X = (q : ℂ) • X := by
          ext i k
          simp [Rat.smul_def]
        rw [hq]
        exact (norm_smul_le (q : ℂ) X).trans_eq
          (by rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]) }
  exact @NormedSpace.summable_inv_add_one_smul_one_sub_pow (Matrix n n ℂ) _ instQ
    (inferInstanceAs (CompleteSpace (n → n → ℂ))) M hball

end SampledLogEigenvector

private lemma mulVec_log_eq_smul_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (hMv : M *ᵥ v = μ • v)
    (hball : open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix n n ℂ) - M‖ < 1) :
    ∃ η : ℂ, NormedSpace.log M *ᵥ v = η • v := by
  have hsub_eig : ((1 : Matrix n n ℂ) - M) *ᵥ v = (1 - μ) • v := by
    rw [sub_mulVec, one_mulVec, hMv, sub_smul, one_smul]
  have hpow_eig : ∀ m : ℕ, ((1 : Matrix n n ℂ) - M) ^ m *ᵥ v = (1 - μ) ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hsub_eig, smul_smul, mul_comm, pow_succ']
  let term : ℕ → Matrix n n ℂ :=
    fun j ↦ ((j + 1 : ℚ)⁻¹) • ((1 : Matrix n n ℂ) - M) ^ (j + 1)
  have hsum_mat : Summable term := summable_mercator_matrix hball
  let L : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ add_mulVec X Y v
      map_smul' := fun c X ↦ smul_mulVec c X v }
  have hLcont : Continuous L := by
    change Continuous (fun X : Matrix n n ℂ ↦ X *ᵥ v)
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun X : Matrix n n ℂ ↦ ∑ k : n, X i k * v k)
    fun_prop
  have hhasSum_vec :
      HasSum (fun j : ℕ ↦ (((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)) • v)
        ((∑' j : ℕ, term j) *ᵥ v) := by
    have hmap := hsum_mat.hasSum.map L.toAddMonoidHom hLcont
    refine hmap.congr_fun fun j ↦ ?_
    change (((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)) • v = term j *ᵥ v
    dsimp only [term]
    rw [smul_mulVec, hpow_eig (j + 1), smul_assoc]
  by_cases hv : v = 0
  · refine ⟨0, ?_⟩
    simp [hv]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    have hsum_scalar : Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1) := by
      have hcoord_sum :
          HasSum (fun j : ℕ ↦ ((((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)) • v) i₀)
            (((∑' j : ℕ, term j) *ᵥ v) i₀) :=
        hhasSum_vec.map (Pi.evalAddMonoidHom (fun _ : n ↦ ℂ) i₀) (continuous_apply i₀)
      have hcoord : Summable fun j : ℕ ↦ (((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)) * v i₀ := by
        simpa [Pi.smul_apply, smul_eq_mul] using hcoord_sum.summable
      refine (hcoord.mul_right (v i₀)⁻¹).congr fun j ↦ ?_
      rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
    let c : ℂ := ∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)
    have hhasSum_smul :
        HasSum (fun j : ℕ ↦ (((j + 1 : ℚ)⁻¹) • (1 - μ) ^ (j + 1)) • v) (c • v) :=
      hsum_scalar.hasSum.smul_const v
    have htsum_eq : (∑' j : ℕ, term j) *ᵥ v = c • v :=
      hhasSum_vec.unique hhasSum_smul
    refine ⟨-c, ?_⟩
    rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow M, neg_mulVec, htsum_eq, neg_smul]

/-- **Kalman–Ho–Narendra small-step sampled-time observability**: if `(A, C)` is observable over
`ℝ`, then there exists a sampling threshold `dA > 0` such that `(exp ((-d) • A), C)` is observable
for every sampling period `d ∈ (0, dA)`. -/
theorem exists_pos_forall_isObservable_exp_neg_smul {n p : Type*} [Fintype n] [DecidableEq n]
    [Finite p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} (hobs : IsObservable A C) :
    ∃ dA > 0, ∀ d : ℝ, 0 < d → d < dA → IsObservable (NormedSpace.exp ((-d) • A)) C := by
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  obtain ⟨dA, hdA_pos, hdA⟩ := exists_pos_forall_log_exp_and_ball Aℂ
  refine ⟨dA, hdA_pos, fun d hd_pos hd_lt ↦ ?_⟩
  obtain ⟨hlog_eq, hnorm_lt⟩ := hdA d hd_pos hd_lt
  rw [isObservable_real_iff_pbh]
  intro μ v hv_ne heig
  have hsmul_map : ((-d) • A).map (algebraMap ℝ ℂ) = (-d) • Aℂ := by
    ext i j
    simp [Aℂ]
  have hexp_map :
      (NormedSpace.exp ((-d) • A)).map (algebraMap ℝ ℂ) = NormedSpace.exp ((-d) • Aℂ) := by
    rw [← hsmul_map, Complex.coe_algebraMap, ← exp_map_ofReal]
  rw [hexp_map] at heig
  obtain ⟨η, hη⟩ := mulVec_log_eq_smul_of_mulVec_eq_smul heig hnorm_lt
  rw [hlog_eq] at hη
  have hAℂ_eig : Aℂ *ᵥ v = (-(d : ℂ)⁻¹ * η) • v := by
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have h1 : (-(d : ℂ)) • (Aℂ *ᵥ v) = η • v := by
      have hφv : ((-d) • Aℂ) *ᵥ v = (-(d : ℂ)) • (Aℂ *ᵥ v) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rwa [← hφv]
    calc
      Aℂ *ᵥ v = (-(d : ℂ)⁻¹ * -(d : ℂ)) • (Aℂ *ᵥ v) := by
        rw [neg_mul_neg, inv_mul_cancel₀ hd_ne, one_smul]
      _ = (-(d : ℂ)⁻¹) • ((-(d : ℂ)) • (Aℂ *ᵥ v)) := mul_smul _ _ _
      _ = (-(d : ℂ)⁻¹) • (η • v) := by rw [h1]
      _ = (-(d : ℂ)⁻¹ * η) • v := smul_smul _ _ _
  exact isObservable_real_iff_pbh.mp hobs (-(d : ℂ)⁻¹ * η) v hv_ne hAℂ_eig

end ContinuousAndSampledObservability

/-! ### 6. Concrete `Fin 2` PBH witnesses -/

section FinTwoPBHWitnesses

/-- Concrete positive and negative `Fin 2` PBH observability witnesses over `ℝ` (certified via the
complex PBH eigenvector test). -/
theorem exists_pbh_observable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      IsObservable A C ∧
        (∀ (lam : ℂ) (v : Fin 2 → ℂ),
          v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
      ¬ IsObservable A C ∧
        ∃ (lam : ℂ) (v : Fin 2 → ℂ),
          v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v ∧ (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0) := by
  let A_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let C_pos : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hpbh_pos :
      ∀ (lam : ℂ) (v : Fin 2 → ℂ),
        v ≠ 0 → (A_pos.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
          (C_pos.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
    intro lam v hv hAv hCv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hCv 0
      simpa [C_pos, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv0 : v 0 = 0 := by
      have h1 := congrFun hAv 1
      simpa [A_pos, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hobs_pos : IsObservable A_pos C_pos := isObservable_real_iff_pbh.mpr hpbh_pos
  let A_neg : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v_neg : Fin 2 → ℂ := Pi.single 0 1
  have hv_neg : v_neg ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [v_neg] at h
  have hAv_neg : (A_neg.map (algebraMap ℝ ℂ)) *ᵥ v_neg = (1 : ℂ) • v_neg := by
    ext i
    fin_cases i <;> simp [A_neg, v_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hCv_neg : (C_pos.map (algebraMap ℝ ℂ)) *ᵥ v_neg = 0 := by
    ext i
    fin_cases i
    simp [C_pos, v_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnobs_neg : ¬ IsObservable A_neg C_pos := fun hobs ↦
    isObservable_real_iff_pbh.mp hobs 1 v_neg hv_neg hAv_neg hCv_neg
  exact ⟨⟨A_pos, C_pos, hobs_pos, hpbh_pos⟩,
    ⟨A_neg, C_pos, hnobs_neg, 1, v_neg, hv_neg, hAv_neg, hCv_neg⟩⟩

/-- Concrete positive and negative `Fin 2` PBH controllability witnesses over `ℝ` (certified via the
left-eigenvector PBH test). -/
theorem exists_pbh_controllable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsControllable A B ∧
        (∀ (lam : ℂ) (v : Fin 2 → ℂ),
          v ≠ 0 → (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
            (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ IsControllable A B ∧
        ∃ (lam : ℂ) (v : Fin 2 → ℂ),
          v ≠ 0 ∧ (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v ∧
            (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0) := by
  obtain ⟨⟨A_pos, C_pos, hobs_pos, hpbh_pos⟩,
      ⟨A_neg, C_neg, hnobs_neg, lam, v, hv, hAv, hCv⟩⟩ :=
    exists_pbh_observable_and_not_fin_two
  refine ⟨⟨A_posᵀ, C_posᵀ, isObservable_iff_isControllable_transpose.mp hobs_pos, ?_⟩,
    ⟨A_negᵀ, C_negᵀ, mt isObservable_iff_isControllable_transpose.mpr hnobs_neg,
      lam, v, hv, ?_, ?_⟩⟩
  · simpa [transpose_transpose] using hpbh_pos
  · simpa [transpose_transpose] using hAv
  · simpa [transpose_transpose] using hCv

end FinTwoPBHWitnesses

end Matrix
