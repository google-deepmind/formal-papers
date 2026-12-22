module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Control.DiscreteLyapunov.Hermitian
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Discrete-Time Stabilizability, Detectability, and PBH Criteria

This module develops discrete-time stabilizability and detectability for linear systems over `ℂ`,
the complex Popov–Belevitch–Hautus (PBH) eigenvector and rank characterizations, and
controllability and observability implications via discrete-time Hermitian Riccati iteration under
standard Lean axioms:

1. **Complex stabilizability and detectability**: `Matrix.IsComplexStabilizable` and
   `Matrix.IsComplexDetectable`, conjugate-transpose duality
   (`Matrix.isComplexDetectable_iff_isComplexStabilizable_conjTranspose`,
   `Matrix.isComplexStabilizable_iff_isComplexDetectable_conjTranspose`), state-feedback and
   output-injection invariance (`Matrix.isComplexStabilizable_add_mul_iff`,
   `Matrix.isComplexStabilizable_sub_mul_iff`, `Matrix.isComplexDetectable_add_mul_iff`,
   `Matrix.isComplexDetectable_sub_mul_iff`), and detectable Hermitian Stein stability
   (`Matrix.tendsto_pow_zero_of_le_sub_conjTranspose_mul_of_isComplexDetectable`).
2. **Controllability, observability, and PBH characterizations over `ℂ`**:
   `Matrix.IsControllable.isComplexStabilizable` proved via finite-horizon Hermitian Gramian
   steering and Loewner-monotone Riccati convergence, Kalman reachable-complement reduction to
   establish `Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose`, rank tests
   `Matrix.isComplexStabilizable_iff_forall_pbh_rank` and
   `Matrix.isComplexStabilizable_iff_forall_fromCols_rank`, dual detectability criteria
   `Matrix.isComplexDetectable_iff_forall_eigenvector` and
   `Matrix.isComplexDetectable_iff_forall_pbh_rank`, `Matrix.IsObservable.isComplexDetectable`,
   and a two-dimensional complex witness strictly separating stabilizability from controllability
   and open-loop Schur stability
   (`Matrix.isComplexStabilizable_not_isControllable_fin_two_witness`).

## Main declarations

- `Matrix.IsComplexStabilizable`, `Matrix.isComplexStabilizable_def`,
  `Matrix.isComplexStabilizable_iff`, `Matrix.IsComplexDetectable`,
  `Matrix.isComplexDetectable_def`, `Matrix.isComplexDetectable_iff`.
- `Matrix.isComplexStabilizable_of_tendsto_pow_zero`,
  `Matrix.isComplexDetectable_of_tendsto_pow_zero`,
  `Matrix.isComplexDetectable_iff_isComplexStabilizable_conjTranspose`,
  `Matrix.isComplexStabilizable_iff_isComplexDetectable_conjTranspose`,
  `Matrix.isComplexStabilizable_add_mul_iff`, `Matrix.isComplexStabilizable_sub_mul_iff`,
  `Matrix.isComplexDetectable_add_mul_iff`, `Matrix.isComplexDetectable_sub_mul_iff`,
  `Matrix.tendsto_pow_zero_of_le_sub_conjTranspose_mul_of_isComplexDetectable`.
- `Matrix.IsControllable.isComplexStabilizable`, `Matrix.IsObservable.isComplexDetectable`,
  `Matrix.isComplexStabilizable_iff_forall_eigenvector_conjTranspose`,
  `Matrix.isComplexStabilizable_iff_forall_pbh_rank`,
  `Matrix.isComplexStabilizable_iff_forall_fromCols_rank`,
  `Matrix.isComplexDetectable_iff_forall_eigenvector`,
  `Matrix.isComplexDetectable_iff_forall_pbh_rank`,
  `Matrix.isComplexStabilizable_not_isControllable_fin_two_witness`.

## References

* Chun-Yueh Chiang, Hung-Yuan Fan, *An efficient iteration for the extremal solutions of
  discrete-time algebraic Riccati equations*, arXiv:2111.08923 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix ComplexOrder

namespace Matrix

/-! ### 1. Private spectral and Hermitian order helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma tendsto_sum_complex {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℂ} {g : α → ℂ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma tendsto_matrix_mul {ι p q r : Type*} [Fintype q] {l : Filter ι}
    {f : ι → Matrix p q ℂ} {g : ι → Matrix q r ℂ} {F : Matrix p q ℂ} {G : Matrix q r ℂ}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun k ↦ f k * g k) l (𝓝 (F * G)) := by
  rw [tendsto_matrix_iff] at hf hg ⊢
  intro i j; simp only [Matrix.mul_apply]
  exact tendsto_sum_complex _ fun a _ ↦ (hf i a).mul (hg a j)

private lemma star_dotProduct_mulVec_eq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℂ) (x : p → ℂ) (y : q → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_dotProduct_conjTranspose_mul_mul {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℂ) (S : Matrix p p ℂ) (x : q → ℂ) :
    star x ⬝ᵥ ((Mᴴ * S * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_mulVec_eq,
    conjTranspose_conjTranspose]

private lemma tendsto_conjTranspose_iff {ι m n : Type*} {l : Filter ι}
    {f : ι → Matrix m n ℂ} {M : Matrix m n ℂ} :
    Tendsto (fun k ↦ (f k)ᴴ) l (𝓝 Mᴴ) ↔ Tendsto f l (𝓝 M) := by
  refine ⟨fun h ↦ tendsto_matrix_iff.mpr fun i j ↦ ?_,
    fun h ↦ tendsto_matrix_iff.mpr fun i j ↦ (continuous_star.tendsto _).comp
      (tendsto_matrix_iff.mp h j i)⟩
  have hij := (continuous_star.tendsto (Mᴴ j i)).comp (tendsto_matrix_iff.mp h j i)
  rw [show star (Mᴴ j i) = M i j from star_star (M i j)] at hij
  exact hij.congr fun k ↦ star_star (f k i j)

private lemma tendsto_pow_conjTranspose_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} :
    Tendsto (fun k : ℕ ↦ (Aᴴ) ^ k) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  simpa only [← isComplexSchurStable_iff] using isComplexSchurStable_conjTranspose_iff (A := A)

private lemma tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 :=
  isComplexSchurStable_iff.symm.trans isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one

private lemma re_star_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℂ} (hS : S.PosSemidef) (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (S *ᵥ x)).re :=
  (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg x)).1

private lemma re_star_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℂ} (hS : S.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (S *ᵥ x)).re :=
  (Complex.pos_iff.mp (hS.dotProduct_mulVec_pos hx)).1

private lemma re_star_dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

private lemma re_star_dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] {x : n → ℂ} :
    (star x ⬝ᵥ x).re = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : (0 : ℂ) ≤ star x ⬝ᵥ x := dotProduct_star_self_nonneg x
  exact dotProduct_star_self_eq_zero.mp (Complex.ext h (Complex.nonneg_iff.mp h0).2.symm)

open scoped MatrixOrder in
private lemma exists_tendsto_of_monotone_bddAbove_complex {n : Type*}
    {P : ℕ → Matrix n n ℂ} {M : Matrix n n ℂ}
    (hmono : ∀ k, P k ≤ P (k + 1)) (hbdd : ∀ k, P k ≤ M) :
    ∃ P_inf : Matrix n n ℂ, Tendsto P atTop (𝓝 P_inf) :=
  ⟨hermitianLoewnerLim P,
    tendsto_hermitianLoewnerLim (fun k ↦ Matrix.le_iff.mp (hmono k))
      (fun k ↦ Matrix.le_iff.mp (hbdd k))⟩

end PrivateHelpers

/-! ### 2. Complex stabilizability, detectability, duality, and invariance -/

section DefinitionsAndInvariance

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A complex pair `(A, B)` is **stabilizable** (`Matrix.IsComplexStabilizable`) if there exists a
complex state-feedback gain `F : Matrix m n ℂ` such that `(A - B * F) ^ k → 0` as `k → ∞`. -/
def IsComplexStabilizable [Fintype m] (A : Matrix n n ℂ) (B : Matrix n m ℂ) : Prop :=
  ∃ F : Matrix m n ℂ, Tendsto (fun k : ℕ ↦ (A - B * F) ^ k) atTop (𝓝 0)

/-- Definitional unfolding of `Matrix.IsComplexStabilizable`. -/
theorem isComplexStabilizable_def [Fintype m] (A : Matrix n n ℂ) (B : Matrix n m ℂ) :
    IsComplexStabilizable A B =
      ∃ F : Matrix m n ℂ, Tendsto (fun k : ℕ ↦ (A - B * F) ^ k) atTop (𝓝 0) := by rfl

/-- `(A, B)` is complex-stabilizable if and only if `(A - B * F) ^ k → 0` for some `F`. -/
theorem isComplexStabilizable_iff [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    IsComplexStabilizable A B ↔
      ∃ F : Matrix m n ℂ, Tendsto (fun k : ℕ ↦ (A - B * F) ^ k) atTop (𝓝 0) := by rfl

/-- Every complex Schur-stable matrix `A` (`A ^ k → 0`) forms a stabilizable pair `(A, B)` via
zero feedback `F = 0`. -/
theorem isComplexStabilizable_of_tendsto_pow_zero [Fintype m] {A : Matrix n n ℂ}
    (B : Matrix n m ℂ) (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    IsComplexStabilizable A B :=
  isComplexStabilizable_iff.mpr ⟨0, by simpa using hA⟩

/-- A complex pair `(A, C)` is **detectable** (`Matrix.IsComplexDetectable`) if there exists a
complex output-injection gain `L : Matrix n p ℂ` such that `(A - L * C) ^ k → 0` as `k → ∞`. -/
def IsComplexDetectable [Fintype p] (A : Matrix n n ℂ) (C : Matrix p n ℂ) : Prop :=
  ∃ L : Matrix n p ℂ, Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) atTop (𝓝 0)

/-- Definitional unfolding of `Matrix.IsComplexDetectable`. -/
theorem isComplexDetectable_def [Fintype p] (A : Matrix n n ℂ) (C : Matrix p n ℂ) :
    IsComplexDetectable A C =
      ∃ L : Matrix n p ℂ, Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) atTop (𝓝 0) := by rfl

/-- `(A, C)` is complex-detectable if and only if `(A - L * C) ^ k → 0` for some `L`. -/
theorem isComplexDetectable_iff [Fintype p] {A : Matrix n n ℂ} {C : Matrix p n ℂ} :
    IsComplexDetectable A C ↔
      ∃ L : Matrix n p ℂ, Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) atTop (𝓝 0) := by rfl

/-- Every complex Schur-stable matrix `A` (`A ^ k → 0`) forms a detectable pair `(A, C)` via zero
output injection `L = 0`. -/
theorem isComplexDetectable_of_tendsto_pow_zero [Fintype p] {A : Matrix n n ℂ}
    (C : Matrix p n ℂ) (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    IsComplexDetectable A C :=
  isComplexDetectable_iff.mpr ⟨0, by simpa using hA⟩

/-- **Conjugate-transpose duality**: `(A, C)` is complex-detectable if and only if `(Aᴴ, Cᴴ)` is
complex-stabilizable. -/
theorem isComplexDetectable_iff_isComplexStabilizable_conjTranspose [Fintype p]
    {A : Matrix n n ℂ} {C : Matrix p n ℂ} :
    IsComplexDetectable A C ↔ IsComplexStabilizable Aᴴ Cᴴ := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨Lᴴ, ?_⟩
    rw [show Aᴴ - Cᴴ * Lᴴ = (A - L * C)ᴴ by rw [conjTranspose_sub, conjTranspose_mul]]
    exact tendsto_pow_conjTranspose_zero_iff.mpr hL
  · rintro ⟨F, hF⟩
    refine ⟨Fᴴ, ?_⟩
    have hconj : (A - Fᴴ * C)ᴴ = Aᴴ - Cᴴ * F := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
    exact tendsto_pow_conjTranspose_zero_iff.mp (hconj ▸ hF)

/-- **Conjugate-transpose duality**: `(A, B)` is complex-stabilizable if and only if `(Aᴴ, Bᴴ)` is
complex-detectable. -/
theorem isComplexStabilizable_iff_isComplexDetectable_conjTranspose [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    IsComplexStabilizable A B ↔ IsComplexDetectable Aᴴ Bᴴ := by
  rw [isComplexDetectable_iff_isComplexStabilizable_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- **State-feedback invariance** of complex stabilizability under `A ↦ A + B * K`. -/
theorem isComplexStabilizable_add_mul_iff [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    (K : Matrix m n ℂ) :
    IsComplexStabilizable (A + B * K) B ↔ IsComplexStabilizable A B := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F - K, ?_⟩, fun ⟨F, hF⟩ ↦ ⟨F + K, ?_⟩⟩
  · rwa [show A - B * (F - K) = A + B * K - B * F by rw [Matrix.mul_sub]; abel]
  · rwa [show A + B * K - B * (F + K) = A - B * F by rw [Matrix.mul_add]; abel]

/-- **State-feedback invariance** of complex stabilizability under `A ↦ A - B * K`. -/
theorem isComplexStabilizable_sub_mul_iff [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    (K : Matrix m n ℂ) :
    IsComplexStabilizable (A - B * K) B ↔ IsComplexStabilizable A B := by
  rw [show A - B * K = A + B * (-K) by rw [Matrix.mul_neg, sub_eq_add_neg],
    isComplexStabilizable_add_mul_iff]

/-- **Output-injection invariance** of complex detectability under `A ↦ A + L * C`. -/
theorem isComplexDetectable_add_mul_iff [Fintype p] {A : Matrix n n ℂ} {C : Matrix p n ℂ}
    (L : Matrix n p ℂ) :
    IsComplexDetectable (A + L * C) C ↔ IsComplexDetectable A C := by
  rw [isComplexDetectable_iff_isComplexStabilizable_conjTranspose,
    conjTranspose_add, conjTranspose_mul, isComplexStabilizable_add_mul_iff Lᴴ,
    ← isComplexDetectable_iff_isComplexStabilizable_conjTranspose]

/-- **Output-injection invariance** of complex detectability under `A ↦ A - L * C`. -/
theorem isComplexDetectable_sub_mul_iff [Fintype p] {A : Matrix n n ℂ} {C : Matrix p n ℂ}
    (L : Matrix n p ℂ) :
    IsComplexDetectable (A - L * C) C ↔ IsComplexDetectable A C := by
  rw [show A - L * C = A + (-L) * C by rw [Matrix.neg_mul, sub_eq_add_neg],
    isComplexDetectable_add_mul_iff]

open scoped MatrixOrder in
/-- **Detectable Hermitian Stein criterion**: if `0 ≤ P` and `Cᴴ * C ≤ P - Aᴴ * P * A` in the
complex Loewner order, and `(A, C)` is complex-detectable, then `A ^ k → 0` as `k → ∞`. -/
theorem tendsto_pow_zero_of_le_sub_conjTranspose_mul_of_isComplexDetectable [Fintype p]
    {A : Matrix n n ℂ} {C : Matrix p n ℂ} {P : Matrix n n ℂ}
    (hP : 0 ≤ P) (hstein : Cᴴ * C ≤ P - Aᴴ * P * A) (hdet : IsComplexDetectable A C) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  rw [tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨z, hz_ne, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let W : Matrix n n ℂ := P - Aᴴ * P * A - Cᴴ * C
  have hpz : 0 ≤ (star z ⬝ᵥ (P *ᵥ z)).re :=
    re_star_dotProduct_mulVec_nonneg (Matrix.nonneg_iff_posSemidef.mp hP) z
  have hwz : 0 ≤ (star z ⬝ᵥ (W *ᵥ z)).re :=
    re_star_dotProduct_mulVec_nonneg (Matrix.le_iff.mp hstein) z
  have hcz_eq : star z ⬝ᵥ ((Cᴴ * C) *ᵥ z) = star (C *ᵥ z) ⬝ᵥ (C *ᵥ z) := by
    rw [← mulVec_mulVec, star_dotProduct_mulVec_eq, conjTranspose_conjTranspose]
  have hAPA : (star z ⬝ᵥ ((Aᴴ * P * A) *ᵥ z)).re = ‖μ‖ ^ 2 * (star z ⬝ᵥ (P *ᵥ z)).re := by
    rw [star_dotProduct_conjTranspose_mul_mul, hAz, mulVec_smul, star_smul, smul_dotProduct,
      dotProduct_smul]
    simp only [RCLike.star_def, smul_eq_mul]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ μ) μ, Complex.mul_conj,
      Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  have hre : (star z ⬝ᵥ (P *ᵥ z)).re =
      ‖μ‖ ^ 2 * (star z ⬝ᵥ (P *ᵥ z)).re + (star (C *ᵥ z) ⬝ᵥ (C *ᵥ z)).re +
        (star z ⬝ᵥ (W *ᵥ z)).re := by
    have hdecomp : P = Aᴴ * P * A + Cᴴ * C + W := by dsimp [W]; abel
    conv_lhs => rw [hdecomp]
    simp only [add_mulVec, dotProduct_add, Complex.add_re, hAPA, hcz_eq]
  by_contra! hμ_ge
  have hcz_nn : 0 ≤ (star (C *ᵥ z) ⬝ᵥ (C *ᵥ z)).re := re_star_dotProduct_self_nonneg (C *ᵥ z)
  have hlhs_np : (1 - ‖μ‖ ^ 2) * (star z ⬝ᵥ (P *ᵥ z)).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg μ]) hpz
  have hCz : C *ᵥ z = 0 := re_star_dotProduct_self_eq_zero_iff.mp (by linarith)
  obtain ⟨L, hL⟩ := isComplexDetectable_iff.mp hdet
  have hALC : (A - L * C) *ᵥ z = μ • z := by
    rw [sub_mulVec, ← mulVec_mulVec, hCz, mulVec_zero, sub_zero, hAz]
  have hμ_lt : ‖μ‖ < 1 := tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mp hL μ
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hALC⟩)
  linarith

end DefinitionsAndInvariance

/-! ### 3. Controllability implies complex stabilizability via Hermitian Riccati iteration -/

section ControllableRiccati

private noncomputable def riccatiHessC {n m : Type*} [Fintype n] [DecidableEq m]
    (B : Matrix n m ℂ) (P : Matrix n n ℂ) : Matrix m m ℂ :=
  1 + Bᴴ * P * B

private lemma posDef_riccatiHessC {n m : Type*} [Fintype n] [DecidableEq m]
    (B : Matrix n m ℂ) {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (riccatiHessC B P).PosDef :=
  PosDef.one.add_posSemidef (hP.conjTranspose_mul_mul_same B)

section WithFintype

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private noncomputable def complexControlGramian (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (N : ℕ) : Matrix n n ℂ :=
  ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᴴ

private lemma posDef_complexControlGramian_card_of_isControllable
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} (hctrl : IsControllable A B) :
    (complexControlGramian A B (Fintype.card n)).PosDef := by
  let d := Fintype.card n
  have hpsd : (complexControlGramian A B d).PosSemidef :=
    posSemidef_sum (Finset.range d) fun k _ ↦ by
      simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self (A ^ k * B)ᴴ
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx_ne ↦ ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun hzero ↦ hx_ne ?_
  have hsum : star x ⬝ᵥ (complexControlGramian A B d *ᵥ x) =
      ∑ k ∈ Finset.range d, star (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x)) ⬝ᵥ (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x)) := by
    simp only [complexControlGramian, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mulVec_mulVec, star_dotProduct_mulVec_eq, conjTranspose_mul, conjTranspose_pow,
      mulVec_mulVec]
  have hre_zero : ∑ k ∈ Finset.range d,
      (star (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x)) ⬝ᵥ (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x))).re = 0 := by
    have h0 : ∑ k ∈ Finset.range d,
        star (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x)) ⬝ᵥ (Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x)) = 0 :=
      hsum.symm.trans hzero.symm
    simpa [Complex.re_sum] using congrArg Complex.re h0
  have hk_zero : ∀ k ∈ Finset.range d, Bᴴ *ᵥ ((Aᴴ ^ k) *ᵥ x) = 0 := fun k hk ↦
    re_star_dotProduct_self_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ re_star_dotProduct_self_nonneg _)).mp hre_zero k hk)
  let φ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ star x ⬝ᵥ y
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hreach_le : ∀ r ≤ d, reachableSubmoduleUpTo A B r ≤ LinearMap.ker φ := by
    intro r hr
    induction r with
    | zero => rw [reachableSubmoduleUpTo_zero]; exact bot_le
    | succ r ih =>
      rw [reachableSubmoduleUpTo_succ]; refine sup_le (ih (Nat.le_of_succ_le hr)) ?_
      rintro _ ⟨w, rfl⟩
      change star x ⬝ᵥ ((A ^ r * B) *ᵥ w) = 0
      rw [star_dotProduct_mulVec_eq, conjTranspose_mul, conjTranspose_pow, ← mulVec_mulVec,
        hk_zero r (Finset.mem_range.mpr hr), star_zero, zero_dotProduct]
  have hreach_top : reachableSubmoduleUpTo A B d = ⊤ :=
    isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl
  exact dotProduct_star_self_eq_zero.mp (hreach_le d le_rfl (hreach_top ▸ Submodule.mem_top))

private noncomputable def riccatiGainC [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (P : Matrix n n ℂ) : Matrix m n ℂ :=
  (riccatiHessC B P)⁻¹ * Bᴴ * P * A

private noncomputable def riccatiBellmanC (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (P : Matrix n n ℂ) (F : Matrix m n ℂ) : Matrix n n ℂ :=
  1 + Fᴴ * F + (A - B * F)ᴴ * P * (A - B * F)

private noncomputable def riccatiStepC [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (P : Matrix n n ℂ) : Matrix n n ℂ :=
  riccatiBellmanC A B P (riccatiGainC A B P)

private lemma posSemidef_riccatiStepC [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {P : Matrix n n ℂ} (hP : P.PosSemidef) : (riccatiStepC A B P).PosSemidef := by
  dsimp [riccatiStepC, riccatiBellmanC]
  rw [add_assoc]
  exact (PosDef.one.add_posSemidef
    ((posSemidef_conjTranspose_mul_self (riccatiGainC A B P)).add
      (hP.conjTranspose_mul_mul_same (A - B * riccatiGainC A B P)))).posSemidef

private lemma riccatiBellmanC_expand [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (P : Matrix n n ℂ) (F : Matrix m n ℂ) :
    riccatiBellmanC A B P F =
      1 + Aᴴ * P * A - Aᴴ * P * B * F - Fᴴ * Bᴴ * P * A + Fᴴ * riccatiHessC B P * F := by
  dsimp [riccatiBellmanC, riccatiHessC]
  simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

private lemma riccatiGainC_identities [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    riccatiHessC B P * riccatiGainC A B P = Bᴴ * P * A ∧
      (riccatiGainC A B P)ᴴ * riccatiHessC B P = Aᴴ * P * B ∧
      riccatiStepC A B P =
        1 + Aᴴ * P * A - (riccatiGainC A B P)ᴴ * riccatiHessC B P * riccatiGainC A B P := by
  let H := riccatiHessC B P
  let K := riccatiGainC A B P
  have hH : H.PosDef := posDef_riccatiHessC B hP
  have hH_det : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  have hHK : H * K = Bᴴ * P * A := by
    dsimp [K, riccatiGainC]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc H H⁻¹,
      Matrix.mul_nonsing_inv H hH_det, Matrix.one_mul, ← Matrix.mul_assoc]
  have hKH : Kᴴ * H = Aᴴ * P * B := by
    have hc := congrArg conjTranspose hHK
    rwa [conjTranspose_mul, hH.isHermitian.eq, conjTranspose_mul, conjTranspose_mul,
      hP.isHermitian.eq, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at hc
  refine ⟨hHK, hKH, ?_⟩
  rw [riccatiStepC, riccatiBellmanC_expand]
  change 1 + Aᴴ * P * A - Aᴴ * P * B * K - Kᴴ * Bᴴ * P * A + Kᴴ * H * K =
    1 + Aᴴ * P * A - Kᴴ * H * K
  have h1 : Aᴴ * P * B * K = Kᴴ * H * K := by rw [← hKH]
  have h2 : Kᴴ * Bᴴ * P * A = Kᴴ * H * K := by
    rw [Matrix.mul_assoc Kᴴ H K, hHK]; simp only [Matrix.mul_assoc]
  rw [h1, h2]; abel

open scoped MatrixOrder in
private lemma riccatiStepC_le_riccatiBellmanC [DecidableEq m] (A : Matrix n n ℂ)
    (B : Matrix n m ℂ) {P : Matrix n n ℂ} (hP : P.PosSemidef) (F : Matrix m n ℂ) :
    riccatiStepC A B P ≤ riccatiBellmanC A B P F := by
  let H := riccatiHessC B P
  let K := riccatiGainC A B P
  obtain ⟨hHK, hKH, hstep⟩ := riccatiGainC_identities A B hP
  have hdiff : riccatiBellmanC A B P F - riccatiStepC A B P = (F - K)ᴴ * H * (F - K) := by
    rw [riccatiBellmanC_expand, hstep]
    change (1 + Aᴴ * P * A - Aᴴ * P * B * F - Fᴴ * Bᴴ * P * A + Fᴴ * H * F) -
      (1 + Aᴴ * P * A - Kᴴ * H * K) = (F - K)ᴴ * H * (F - K)
    have h1 : Aᴴ * P * B * F = Kᴴ * H * F := by rw [← hKH]
    have h2 : Fᴴ * Bᴴ * P * A = Fᴴ * H * K := by
      rw [Matrix.mul_assoc Fᴴ H K, hHK]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [Matrix.le_iff, hdiff]
  exact (posDef_riccatiHessC B hP).posSemidef.conjTranspose_mul_mul_same (F - K)

open scoped MatrixOrder in
private lemma riccatiStepC_mono [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {P₁ P₂ : Matrix n n ℂ} (hP₁ : P₁.PosSemidef) (h₁₂ : P₁ ≤ P₂) :
    riccatiStepC A B P₁ ≤ riccatiStepC A B P₂ := by
  let F₂ := riccatiGainC A B P₂
  refine (riccatiStepC_le_riccatiBellmanC A B hP₁ F₂).trans ?_
  rw [riccatiStepC, Matrix.le_iff]
  have hdiff : riccatiBellmanC A B P₂ F₂ - riccatiBellmanC A B P₁ F₂ =
      (A - B * F₂)ᴴ * (P₂ - P₁) * (A - B * F₂) := by
    dsimp [riccatiBellmanC]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hdiff]
  exact (Matrix.le_iff.mp h₁₂).conjTranspose_mul_mul_same (A - B * F₂)

private lemma le_step_cost_riccatiStepC [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (x : n → ℂ) (u : m → ℂ) :
    (star x ⬝ᵥ (riccatiStepC A B P *ᵥ x)).re ≤
      (star x ⬝ᵥ x).re + (star u ⬝ᵥ u).re +
        (star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))).re := by
  let H := riccatiHessC B P
  let K := riccatiGainC A B P
  have hH : H.PosDef := posDef_riccatiHessC B hP
  obtain ⟨hHK, _, hstep⟩ := riccatiGainC_identities A B hP
  have hquad_id :
      star x ⬝ᵥ x + star u ⬝ᵥ u + star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
        star x ⬝ᵥ (riccatiStepC A B P *ᵥ x) =
      star (u + K *ᵥ x) ⬝ᵥ (H *ᵥ (u + K *ᵥ x)) := by
    rw [hstep]
    change star x ⬝ᵥ x + star u ⬝ᵥ u + star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
      star x ⬝ᵥ ((1 + Aᴴ * P * A - Kᴴ * H * K) *ᵥ x) =
      star (u + K *ᵥ x) ⬝ᵥ (H *ᵥ (u + K *ᵥ x))
    have h1 := (star_dotProduct_conjTranspose_mul_mul A P x).symm
    have h2 := (star_dotProduct_conjTranspose_mul_mul B P u).symm
    have h4 : star (B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = star u ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by
      calc star (B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x))
          = star (Bᴴᴴ *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by rw [conjTranspose_conjTranspose]
        _ = star u ⬝ᵥ (Bᴴ *ᵥ (P *ᵥ (A *ᵥ x))) :=
            (star_dotProduct_mulVec_eq Bᴴ u (P *ᵥ (A *ᵥ x))).symm
        _ = star u ⬝ᵥ ((Bᴴ * P * A) *ᵥ x) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = star u ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by rw [← hHK, mulVec_mulVec]
    have h3 : star (A *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ u)) = star (K *ᵥ x) ⬝ᵥ (H *ᵥ u) := by
      calc star (A *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ u))
          = star (Pᴴ *ᵥ (A *ᵥ x)) ⬝ᵥ (B *ᵥ u) := star_dotProduct_mulVec_eq P (A *ᵥ x) (B *ᵥ u)
        _ = star (Bᴴ *ᵥ (P *ᵥ (A *ᵥ x))) ⬝ᵥ u := by
            rw [hP.isHermitian.eq, star_dotProduct_mulVec_eq B (P *ᵥ (A *ᵥ x)) u]
        _ = star ((Bᴴ * P * A) *ᵥ x) ⬝ᵥ u := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = star (Hᴴ *ᵥ (K *ᵥ x)) ⬝ᵥ u := by
            rw [← hHK, hH.isHermitian.eq, mulVec_mulVec]
        _ = star (K *ᵥ x) ⬝ᵥ (H *ᵥ u) := (star_dotProduct_mulVec_eq H (K *ᵥ x) u).symm
    have h5 := (star_dotProduct_conjTranspose_mul_mul K H x).symm
    have hHu : star u ⬝ᵥ (H *ᵥ u) = star u ⬝ᵥ u + star u ⬝ᵥ ((Bᴴ * P * B) *ᵥ u) := by
      dsimp [H, riccatiHessC]; rw [add_mulVec, one_mulVec, dotProduct_add]
    simp only [star_add, mulVec_add, add_mulVec, sub_mulVec, one_mulVec, add_dotProduct,
      dotProduct_add, dotProduct_sub]
    rw [h1, h2, h3, h4, ← h5, hHu]; ring
  have hnn := re_star_dotProduct_mulVec_nonneg hH.posSemidef (u + K *ᵥ x)
  rw [← hquad_id] at hnn
  simp only [Complex.sub_re, Complex.add_re] at hnn; linarith

private lemma tendsto_inv_of_tendsto_complex {q : Type*} [Fintype q] [DecidableEq q]
    {f : ℕ → Matrix q q ℂ} {M : Matrix q q ℂ} (hM : IsUnit M)
    (hf : Tendsto f atTop (𝓝 M)) :
    Tendsto (fun k ↦ (f k)⁻¹) atTop (𝓝 M⁻¹) := by
  have hM_det : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hdet_lim : Tendsto (fun k ↦ (f k).det) atTop (𝓝 M.det) :=
    ((Continuous.matrix_det continuous_id).tendsto M).comp hf
  have hadj_lim : Tendsto (fun k ↦ (f k).adjugate) atTop (𝓝 M.adjugate) :=
    ((Continuous.matrix_adjugate continuous_id).tendsto M).comp hf
  refine ((hdet_lim.inv₀ hM_det).smul hadj_lim).congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    |>.trans_eq ?_
  · rw [Matrix.inv_def, Ring.inverse_eq_inv']
  · rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- **Controllability implies complex stabilizability**: every controllable complex pair `(A, B)`
admits a stabilizing complex state-feedback gain `F : Matrix m n ℂ`. -/
theorem IsControllable.isComplexStabilizable {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    (hctrl : IsControllable A B) : IsComplexStabilizable A B := by
  classical
  open scoped MatrixOrder in
  let d : ℕ := Fintype.card n
  let W : Matrix n n ℂ := complexControlGramian A B d
  have hW : W.PosDef := posDef_complexControlGramian_card_of_isControllable hctrl
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
  let F_steer : ℕ → Matrix m n ℂ := fun j ↦
    if j < d then -(Bᴴ * (Aᴴ ^ (d - 1 - j)) * W⁻¹ * (A ^ d)) else 0
  let G_steer : ℕ → Matrix n n ℂ := fun j ↦ Nat.rec 1 (fun i Gi ↦ A * Gi + B * F_steer i) j
  let u_steer : (n → ℂ) → ℕ → m → ℂ := fun x₀ j ↦ F_steer j *ᵥ x₀
  have hxG : ∀ (x₀ : n → ℂ) (j : ℕ),
      controlTrajectory A B x₀ (u_steer x₀) j = G_steer j *ᵥ x₀ := fun x₀ j ↦ by
    induction j with
    | zero => simp [G_steer]
    | succ j ih =>
      change controlTrajectory A B x₀ (u_steer x₀) (j + 1) =
        (A * G_steer j + B * F_steer j) *ᵥ x₀
      rw [controlTrajectory_succ, ih, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hx_at_d : ∀ x₀ : n → ℂ, controlTrajectory A B x₀ (u_steer x₀) d = 0 := fun x₀ ↦ by
    rw [controlTrajectory_eq_pow_add_sum]
    let η : n → ℂ := W⁻¹ *ᵥ ((A ^ d) *ᵥ x₀)
    have hsum_eq : (∑ j ∈ Finset.range d, (A ^ (d - 1 - j) * B) *ᵥ u_steer x₀ j) = -(W *ᵥ η) := by
      have hterms : ∀ j ∈ Finset.range d,
          (A ^ (d - 1 - j) * B) *ᵥ u_steer x₀ j =
            -(((A ^ (d - 1 - j) * B) * (A ^ (d - 1 - j) * B)ᴴ) *ᵥ η) := fun j hj ↦ by
        simp only [u_steer, F_steer, Finset.mem_range.mp hj, ↓reduceIte, Matrix.neg_mulVec,
          mulVec_neg, conjTranspose_mul, conjTranspose_pow, mulVec_mulVec, Matrix.mul_assoc, η]
      rw [Finset.sum_congr rfl hterms, Finset.sum_neg_distrib, neg_inj]
      dsimp [W, complexControlGramian]
      rw [sum_mulVec]
      exact Finset.sum_range_reflect (fun k ↦ ((A ^ k * B) * (A ^ k * B)ᴴ) *ᵥ η) d
    rw [hsum_eq, show W *ᵥ η = (A ^ d) *ᵥ x₀ by
      dsimp [η]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv W hW_det, one_mulVec], add_neg_cancel]
  have hx_after_d : ∀ (x₀ : n → ℂ) (j : ℕ), d ≤ j →
      controlTrajectory A B x₀ (u_steer x₀) j = 0 := fun x₀ j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => exact hx_at_d x₀
    | succ j hjd ih =>
      have hF0 : u_steer x₀ j = 0 := by simp [u_steer, F_steer, not_lt_of_ge hjd]
      rw [controlTrajectory_succ, ih, hF0, mulVec_zero, mulVec_zero, add_zero]
  let X : ℕ → Matrix n n ℂ := fun k ↦ Nat.rec 0 (fun _ Xk ↦ riccatiStepC A B Xk) k
  have hX_psd : ∀ k : ℕ, (X k).PosSemidef := fun k ↦ by
    induction k with
    | zero => exact PosSemidef.zero
    | succ k ih => exact posSemidef_riccatiStepC A B ih
  have hX_mono : ∀ k : ℕ, X k ≤ X (k + 1) := fun k ↦ by
    induction k with
    | zero => rw [Matrix.le_iff]; simpa [X] using hX_psd 1
    | succ k ih => exact riccatiStepC_mono A B (hX_psd k) ih
  have hX_cost : ∀ (k : ℕ) (x₀ : n → ℂ) (u : ℕ → m → ℂ),
      (star x₀ ⬝ᵥ (X k *ᵥ x₀)).re ≤
        ∑ j ∈ Finset.range k,
          ((star (controlTrajectory A B x₀ u j) ⬝ᵥ controlTrajectory A B x₀ u j).re +
            (star (u j) ⬝ᵥ u j).re) := fun k ↦ by
    induction k with
    | zero => intro x₀ u; simp [X]
    | succ k ih =>
      intro x₀ u
      have hstep := le_step_cost_riccatiStepC A B (hX_psd k) x₀ (u 0)
      let u_shift : ℕ → m → ℂ := fun j ↦ u (j + 1)
      have htraj_shift : ∀ j : ℕ,
          controlTrajectory A B (A *ᵥ x₀ + B *ᵥ u 0) u_shift j =
            controlTrajectory A B x₀ u (j + 1) := fun j ↦ by
        induction j with
        | zero => simp [controlTrajectory_succ]
        | succ j ihj => rw [controlTrajectory_succ, ihj, controlTrajectory_succ]; rfl
      have hih := ih (A *ᵥ x₀ + B *ᵥ u 0) u_shift
      have hsum_succ :
          (∑ j ∈ Finset.range (k + 1),
            ((star (controlTrajectory A B x₀ u j) ⬝ᵥ controlTrajectory A B x₀ u j).re +
              (star (u j) ⬝ᵥ u j).re)) =
          ((star x₀ ⬝ᵥ x₀).re + (star (u 0) ⬝ᵥ u 0).re) +
            ∑ j ∈ Finset.range k,
              ((star (controlTrajectory A B (A *ᵥ x₀ + B *ᵥ u 0) u_shift j) ⬝ᵥ
                  controlTrajectory A B (A *ᵥ x₀ + B *ᵥ u 0) u_shift j).re +
                (star (u_shift j) ⬝ᵥ u_shift j).re) := by
        rw [Finset.sum_range_succ']
        simp only [controlTrajectory_zero, htraj_shift, u_shift, add_comm]
      change (star x₀ ⬝ᵥ (riccatiStepC A B (X k) *ᵥ x₀)).re ≤ _
      linarith
  let M₀ : Matrix n n ℂ :=
    ∑ j ∈ Finset.range d, ((G_steer j)ᴴ * G_steer j + (F_steer j)ᴴ * F_steer j)
  have hM₀_psd : M₀.PosSemidef := posSemidef_sum (Finset.range d) fun j _ ↦
    (posSemidef_conjTranspose_mul_self (G_steer j)).add
      (posSemidef_conjTranspose_mul_self (F_steer j))
  have hX_bdd : ∀ k : ℕ, X k ≤ M₀ := fun k ↦ by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (hM₀_psd.isHermitian.sub (hX_psd k).isHermitian) fun x₀ ↦ ?_
    have h1 := (Complex.nonneg_iff.mp (hM₀_psd.dotProduct_mulVec_nonneg x₀)).2.symm
    have h2 := (Complex.nonneg_iff.mp ((hX_psd k).dotProduct_mulVec_nonneg x₀)).2.symm
    rw [Complex.nonneg_iff]
    refine ⟨?_, by rw [sub_mulVec, dotProduct_sub, Complex.sub_im, h1, h2, sub_zero]⟩
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
    refine (hX_cost k x₀ (u_steer x₀)).trans ?_
    have hM₀_quad : (star x₀ ⬝ᵥ (M₀ *ᵥ x₀)).re =
        ∑ j ∈ Finset.range d,
          ((star (G_steer j *ᵥ x₀) ⬝ᵥ (G_steer j *ᵥ x₀)).re +
            (star (F_steer j *ᵥ x₀) ⬝ᵥ (F_steer j *ᵥ x₀)).re) := by
      simp only [M₀, sum_mulVec, dotProduct_sum, add_mulVec, dotProduct_add,
        Complex.re_sum, Complex.add_re, ← mulVec_mulVec, star_dotProduct_mulVec_eq,
        conjTranspose_conjTranspose]
    rw [hM₀_quad]
    let stage : ℕ → ℝ := fun j ↦
      (star (controlTrajectory A B x₀ (u_steer x₀) j) ⬝ᵥ
        controlTrajectory A B x₀ (u_steer x₀) j).re +
      (star (u_steer x₀ j) ⬝ᵥ u_steer x₀ j).re
    have hstage_eq : ∀ j : ℕ, stage j =
        (star (G_steer j *ᵥ x₀) ⬝ᵥ (G_steer j *ᵥ x₀)).re +
          (star (F_steer j *ᵥ x₀) ⬝ᵥ (F_steer j *ᵥ x₀)).re := fun j ↦ by
      simp only [stage, hxG x₀ j, u_steer]
    have hstage_zero : ∀ j : ℕ, d ≤ j → stage j = 0 := fun j hj ↦ by
      have hu0 : u_steer x₀ j = 0 := by simp [u_steer, F_steer, not_lt_of_ge hj]
      simp [stage, hx_after_d x₀ j hj, hu0]
    have hstage_nn : ∀ j : ℕ, 0 ≤ stage j := fun j ↦
      add_nonneg (re_star_dotProduct_self_nonneg _) (re_star_dotProduct_self_nonneg _)
    simp_rw [← hstage_eq]
    by_cases hkd : k ≤ d
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkd) fun j _ _ ↦ hstage_nn j
    · refine le_of_eq (Finset.sum_subset (Finset.range_mono (Nat.le_of_not_ge hkd)) ?_).symm
      intro j _ hjd
      exact hstage_zero j (Nat.le_of_not_lt fun hlt ↦ hjd (Finset.mem_range.mpr hlt))
  obtain ⟨X_inf, hX_lim⟩ := exists_tendsto_of_monotone_bddAbove_complex hX_mono hX_bdd
  have hX1 : X 1 = 1 := by
    change riccatiStepC A B 0 = 1
    dsimp [riccatiStepC, riccatiBellmanC, riccatiGainC]; simp
  have h1_le_Xinf : (1 : Matrix n n ℂ) ≤ X_inf := by
    refine ge_of_tendsto hX_lim ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← hX1]; exact (monotone_nat_of_le_succ hX_mono) hk
  have hXinf_pos : X_inf.PosDef := by
    have hadd := PosDef.one.add_posSemidef (Matrix.le_iff.mp h1_le_Xinf)
    rwa [add_sub_cancel] at hadd
  have hH_lim : Tendsto (fun k ↦ riccatiHessC B (X k)) atTop (𝓝 (riccatiHessC B X_inf)) :=
    tendsto_const_nhds.add
      (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hX_lim) tendsto_const_nhds)
  have hH_inv_lim :=
    tendsto_inv_of_tendsto_complex (posDef_riccatiHessC B hXinf_pos.posSemidef).isUnit hH_lim
  have hK_lim : Tendsto (fun k ↦ riccatiGainC A B (X k)) atTop (𝓝 (riccatiGainC A B X_inf)) :=
    tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_mul hH_inv_lim tendsto_const_nhds) hX_lim)
      tendsto_const_nhds
  have hT_lim : Tendsto (fun k ↦ A - B * riccatiGainC A B (X k)) atTop
      (𝓝 (A - B * riccatiGainC A B X_inf)) :=
    tendsto_const_nhds.sub (tendsto_matrix_mul tendsto_const_nhds hK_lim)
  have hstep_lim : Tendsto (fun k ↦ riccatiStepC A B (X k)) atTop (𝓝 (riccatiStepC A B X_inf)) :=
    (tendsto_const_nhds.add
      (tendsto_matrix_mul (tendsto_conjTranspose_iff.mpr hK_lim) hK_lim)).add
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_conjTranspose_iff.mpr hT_lim) hX_lim) hT_lim)
  have hdare : riccatiStepC A B X_inf = X_inf :=
    tendsto_nhds_unique hstep_lim (hX_lim.comp (tendsto_add_atTop_nat 1))
  let F_opt := riccatiGainC A B X_inf
  let T := A - B * F_opt
  refine isComplexStabilizable_iff.mpr
    ⟨F_opt, tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mpr fun μ hμ ↦ ?_⟩
  obtain ⟨v, hv_ne, hTv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hXv_pos : 0 < (star v ⬝ᵥ (X_inf *ᵥ v)).re := re_star_dotProduct_mulVec_pos hXinf_pos hv_ne
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    simpa using re_star_dotProduct_mulVec_pos PosDef.one hv_ne
  have hFv_nn : 0 ≤ (star v ⬝ᵥ ((F_optᴴ * F_opt) *ᵥ v)).re :=
    re_star_dotProduct_mulVec_nonneg (posSemidef_conjTranspose_mul_self F_opt) v
  have hTXTv : (star v ⬝ᵥ ((Tᴴ * X_inf * T) *ᵥ v)).re =
      ‖μ‖ ^ 2 * (star v ⬝ᵥ (X_inf *ᵥ v)).re := by
    rw [star_dotProduct_conjTranspose_mul_mul, hTv, mulVec_smul, star_smul, smul_dotProduct,
      dotProduct_smul]
    simp only [RCLike.star_def, smul_eq_mul]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ μ) μ, Complex.mul_conj,
      Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  have hdare_re : (star v ⬝ᵥ (X_inf *ᵥ v)).re =
      (star v ⬝ᵥ v).re + (star v ⬝ᵥ ((F_optᴴ * F_opt) *ᵥ v)).re +
        ‖μ‖ ^ 2 * (star v ⬝ᵥ (X_inf *ᵥ v)).re := by
    have h1 := congrArg (fun M : Matrix n n ℂ ↦ (star v ⬝ᵥ (M *ᵥ v)).re) hdare.symm
    dsimp [riccatiStepC, riccatiBellmanC, F_opt, T] at h1
    simp only [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re] at h1
    linarith [h1, hTXTv]
  have hsq_lt : ‖μ‖ ^ 2 < 1 := by nlinarith
  nlinarith [norm_nonneg μ]

end WithFintype

end ControllableRiccati

/-! ### 4. Popov–Belevitch–Hautus (PBH) spectral and rank criteria over `ℂ` -/

section PBHCriteria

private lemma toMatrix_mulVec_equivFun {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ ℂ M₁) (b₂ : Module.Basis ι₂ ℂ M₂) (f : M₁ →ₗ[ℂ] M₂) (x : M₁) :
    (LinearMap.toMatrix b₁ b₂ f) *ᵥ (b₁.equivFun x) = b₂.equivFun (f x) := by
  have := Fintype.ofFinite ι₂
  ext i
  simp only [Module.Basis.equivFun_apply]
  exact congrFun (LinearMap.toMatrix_mulVec_repr b₁ b₂ f x) i

private lemma spectrum_fromBlocks_zero₂₁_subset {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (M₁₁ : Matrix n₁ n₁ ℂ) (M₁₂ : Matrix n₁ n₂ ℂ)
    (M₂₂ : Matrix n₂ n₂ ℂ) :
    spectrum ℂ (fromBlocks M₁₁ M₁₂ 0 M₂₂) ⊆ spectrum ℂ M₁₁ ∪ spectrum ℂ M₂₂ := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  have hblk : algebraMap ℂ (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) μ - fromBlocks M₁₁ M₁₂ 0 M₂₂ =
      fromBlocks (algebraMap ℂ (Matrix n₁ n₁ ℂ) μ - M₁₁) (-M₁₂) 0
        (algebraMap ℂ (Matrix n₂ n₂ ℂ) μ - M₂₂) := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hblk, det_fromBlocks_zero₂₁, mul_eq_zero] at hμ
  rcases hμ with h₁ | h₂
  · refine Or.inl ?_
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr h₁
  · refine Or.inr ?_
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact not_not.mpr h₂

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Complex Popov–Belevitch–Hautus (PBH) eigenvector criterion for stabilizability**:
`(A, B)` is complex-stabilizable if and only if no nonzero vector `v` with `Aᴴ *ᵥ v = lam • v`
and `1 ≤ ‖lam‖` lies in the kernel of `Bᴴ`. -/
theorem isComplexStabilizable_iff_forall_eigenvector_conjTranspose [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    IsComplexStabilizable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ), 1 ≤ ‖lam‖ → v ≠ 0 → Aᴴ *ᵥ v = lam • v → Bᴴ *ᵥ v ≠ 0 := by
  refine ⟨fun hstab lam v hlam hv hAv hBv ↦ ?_, fun hpbh ↦ ?_⟩
  · obtain ⟨F, hF⟩ := isComplexStabilizable_iff.mp hstab
    have heig : (A - B * F)ᴴ *ᵥ v = lam • v := by
      rw [conjTranspose_sub, conjTranspose_mul, sub_mulVec, ← mulVec_mulVec, hBv, mulVec_zero,
        sub_zero, hAv]
    have hlt := tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mp
      (tendsto_pow_conjTranspose_zero_iff.mpr hF) lam
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩)
    linarith
  · classical
    let R₀ : Submodule ℂ (n → ℂ) := reachableSubmodule A B
    obtain ⟨W₀, hCompl⟩ := R₀.exists_isCompl
    let r₁ := Module.finrank ℂ R₀
    let r₂ := Module.finrank ℂ W₀
    let b₁ : Module.Basis (Fin r₁) ℂ R₀ := Module.finBasis ℂ R₀
    let b₂ : Module.Basis (Fin r₂) ℂ W₀ := Module.finBasis ℂ W₀
    let eProd : (R₀ × W₀) ≃ₗ[ℂ] (n → ℂ) := Submodule.prodEquivOfIsCompl R₀ W₀ hCompl
    let b : Module.Basis (Fin r₁ ⊕ Fin r₂) ℂ (n → ℂ) := (b₁.prod b₂).map eProd
    have hb_inl : ∀ i : Fin r₁, b (Sum.inl i) = (b₁ i : n → ℂ) := fun i ↦ by
      simp [b, eProd, Module.Basis.prod_apply]
    have hb_repr_of_mem_R₀ : ∀ (z : R₀) (j : Fin r₂),
        b.repr (z : n → ℂ) (Sum.inr j) = 0 := fun z j ↦ by
      rw [show (z : n → ℂ) = eProd (z, 0) by simp [eProd]]
      simp [b, Module.Basis.prod_repr_inr]
    have hb_repr_inl_of_mem_R₀ : ∀ (z : R₀) (i : Fin r₁),
        b.repr (z : n → ℂ) (Sum.inl i) = b₁.equivFun z i := fun z i ↦ by
      rw [show (z : n → ℂ) = eProd (z, 0) by simp [eProd]]
      simp [b, Module.Basis.prod_repr_inl, Module.Basis.equivFun_apply]
    let fR : Module.End ℂ R₀ :=
      A.mulVecLin.restrict fun x hx ↦ map_mulVecLin_reachableSubmodule_le A B ⟨x, hx, rfl⟩
    let gB : (m → ℂ) →ₗ[ℂ] R₀ :=
      { toFun := fun u ↦ ⟨B *ᵥ u, mulVec_mem_reachableSubmodule A B u⟩
        map_add' := fun u₁ u₂ ↦ Subtype.ext (mulVec_add B u₁ u₂)
        map_smul' := fun c u ↦ Subtype.ext (mulVec_smul B c u) }
    let A₁₁ : Matrix (Fin r₁) (Fin r₁) ℂ := LinearMap.toMatrix b₁ b₁ fR
    let B₁ : Matrix (Fin r₁) m ℂ := LinearMap.toMatrix (Pi.basisFun ℂ m) b₁ gB
    let M_A : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ :=
      LinearMap.toMatrix b b A.mulVecLin
    let A₁₂ : Matrix (Fin r₁) (Fin r₂) ℂ := of fun i j ↦ M_A (Sum.inl i) (Sum.inr j)
    let A₂₂ : Matrix (Fin r₂) (Fin r₂) ℂ := of fun i j ↦ M_A (Sum.inr i) (Sum.inr j)
    have hMA_blocks : M_A = fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
      ext (i | i) (j | j)
      · simp only [M_A, A₁₁, fromBlocks_apply₁₁, LinearMap.toMatrix_apply, mulVecLin_apply]
        rw [hb_inl j]
        change b.repr (fR (b₁ j) : n → ℂ) (Sum.inl i) = (b₁.repr (fR (b₁ j))) i
        rw [hb_repr_inl_of_mem_R₀ (fR (b₁ j)) i, Module.Basis.equivFun_apply]
      · rfl
      · simp only [M_A, fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
          mulVecLin_apply]
        rw [hb_inl j]; exact hb_repr_of_mem_R₀ (fR (b₁ j)) i
      · rfl
    have hB₁_eq : ∀ u : m → ℂ, b₁.equivFun (gB u) = B₁ *ᵥ u := fun u ↦ by
      have h := toMatrix_mulVec_equivFun (Pi.basisFun ℂ m) b₁ gB u
      have hpi : (Pi.basisFun ℂ m).equivFun u = u := by ext k; simp
      rwa [hpi, eq_comm] at h
    have hctrl₁ : IsControllable A₁₁ B₁ := by
      rw [isControllable_iff, eq_top_iff]
      intro y _
      let xR : R₀ := b₁.equivFun.symm y
      have hfpow : ∀ (k : ℕ) (z : R₀),
          b₁.equivFun ((fR ^ k) z) = (A₁₁ ^ k) *ᵥ b₁.equivFun z := by
        intro k z
        induction k with
        | zero => simp
        | succ k ih =>
          have happ : (fR ^ (k + 1)) z = fR ((fR ^ k) z) := by rw [pow_succ']; rfl
          rw [happ, pow_succ', ← mulVec_mulVec, ← ih, ← toMatrix_mulVec_equivFun b₁ b₁ fR]
      have hval : ∀ (k : ℕ) (u : m → ℂ),
          (((fR ^ k) (gB u) : R₀) : n → ℂ) = (A ^ k * B) *ᵥ u := fun k u ↦ by
        induction k with
        | zero => simp [gB]
        | succ k ih =>
          have happ : (((fR ^ (k + 1)) (gB u) : R₀) : n → ℂ) =
              A *ᵥ (((fR ^ k) (gB u) : R₀) : n → ℂ) := by rw [pow_succ']; rfl
          rw [happ, ih, pow_succ', Matrix.mul_assoc, mulVec_mulVec]
      let S : Submodule ℂ (n → ℂ) :=
        { carrier := {x : n → ℂ | ∃ hx : x ∈ R₀,
            b₁.equivFun ⟨x, hx⟩ ∈ reachableSubmodule A₁₁ B₁}
          zero_mem' := ⟨R₀.zero_mem, by
            change b₁.equivFun (0 : R₀) ∈ _
            rw [map_zero]; exact Submodule.zero_mem _⟩
          add_mem' := fun {x₁ x₂} ⟨hx₁, hm₁⟩ ⟨hx₂, hm₂⟩ ↦
            ⟨R₀.add_mem hx₁ hx₂, by
              change b₁.equivFun (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) ∈ _
              rw [map_add]; exact Submodule.add_mem _ hm₁ hm₂⟩
          smul_mem' := fun c {x} ⟨hx, hm⟩ ↦
            ⟨R₀.smul_mem c hx, by
              change b₁.equivFun (c • ⟨x, hx⟩) ∈ _
              rw [map_smul]; exact Submodule.smul_mem _ c hm⟩ }
      have hR₀_le : R₀ ≤ S := by
        dsimp [R₀]; rw [← iSup_reachableSubmoduleUpTo]
        refine iSup_le fun N ↦ ?_
        induction N with
        | zero => rw [reachableSubmoduleUpTo_zero]; exact bot_le
        | succ N ih =>
          rw [reachableSubmoduleUpTo_succ]; refine sup_le ih ?_
          rintro _ ⟨u, rfl⟩
          dsimp only [mulVecLin_apply]
          refine ⟨pow_mul_mulVec_mem_reachableSubmodule A B N u, ?_⟩
          have hsub : (⟨(A ^ N * B) *ᵥ u,
              pow_mul_mulVec_mem_reachableSubmodule A B N u⟩ : R₀) =
              (fR ^ N) (gB u) := Subtype.ext (hval N u).symm
          rw [hsub, hfpow N (gB u), hB₁_eq u, mulVec_mulVec]
          exact pow_mul_mulVec_mem_reachableSubmodule A₁₁ B₁ N u
      obtain ⟨hx_mem, hy_mem⟩ := hR₀_le xR.property
      have hsub_eq : (⟨(xR : n → ℂ), hx_mem⟩ : R₀) = xR := Subtype.ext rfl
      have hxR : b₁.equivFun xR = y := b₁.equivFun.apply_symm_apply y
      rwa [hsub_eq, hxR] at hy_mem
    obtain ⟨F₁, hF₁⟩ := isComplexStabilizable_iff.mp hctrl₁.isComplexStabilizable
    let proj₁ : (n → ℂ) →ₗ[ℂ] (Fin r₁ → ℂ) :=
      { toFun := fun x i ↦ b.repr x (Sum.inl i)
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
    let gF : (n → ℂ) →ₗ[ℂ] (m → ℂ) := F₁.mulVecLin.comp proj₁
    let F : Matrix m n ℂ := LinearMap.toMatrix (Pi.basisFun ℂ n) (Pi.basisFun ℂ m) gF
    have hF_mulVec : ∀ x : n → ℂ, F *ᵥ x = F₁ *ᵥ proj₁ x := fun x ↦ by
      have h := toMatrix_mulVec_equivFun (Pi.basisFun ℂ n) (Pi.basisFun ℂ m) gF x
      have hpi_n : (Pi.basisFun ℂ n).equivFun x = x := by ext k; simp
      have hpi_m : (Pi.basisFun ℂ m).equivFun (gF x) = gF x := by ext k; simp
      rwa [hpi_n, hpi_m] at h
    let M_cl : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ :=
      LinearMap.toMatrix b b (A - B * F).mulVecLin
    have hMcl_entry : ∀ s t : Fin r₁ ⊕ Fin r₂,
        M_cl s t = b.repr (A *ᵥ b t) s - b.repr (B *ᵥ (F *ᵥ b t)) s := fun s t ↦ by
      rw [show M_cl s t = b.repr ((A - B * F).mulVecLin (b t)) s from
        LinearMap.toMatrix_apply b b (A - B * F).mulVecLin s t]
      rw [mulVecLin_apply, sub_mulVec, ← mulVec_mulVec, map_sub, FunLike.coe_sub, Pi.sub_apply]
    have hproj_inl : ∀ j : Fin r₁, proj₁ (b (Sum.inl j)) = Pi.single j 1 := fun j ↦ by
      ext k; simp [proj₁, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hproj_inr : ∀ j : Fin r₂, proj₁ (b (Sum.inr j)) = 0 := fun j ↦ by
      ext k; simp [proj₁]
    have hMcl_blocks : M_cl = fromBlocks (A₁₁ - B₁ * F₁) A₁₂ 0 A₂₂ := by
      ext (i | i) (j | j)
      · rw [hMcl_entry, fromBlocks_apply₁₁, hF_mulVec, hproj_inl]
        have h1 : b.repr (A *ᵥ b (Sum.inl j)) (Sum.inl i) = A₁₁ i j := by
          have := congrFun (congrFun hMA_blocks (Sum.inl i)) (Sum.inl j)
          simpa [M_A, LinearMap.toMatrix_apply] using this
        have h2 : b.repr (B *ᵥ (F₁ *ᵥ Pi.single j 1)) (Sum.inl i) = (B₁ * F₁) i j := by
          have hBg : B *ᵥ (F₁ *ᵥ Pi.single j 1) = ((gB (F₁ *ᵥ Pi.single j 1) : R₀) : n → ℂ) := rfl
          rw [hBg, hb_repr_inl_of_mem_R₀, hB₁_eq, mulVec_mulVec]
          simp [mulVec_single]
        rw [h1, h2, Matrix.sub_apply]
      · rw [hMcl_entry, fromBlocks_apply₁₂, hF_mulVec, hproj_inr, mulVec_zero, mulVec_zero,
          map_zero, FunLike.coe_zero, Pi.zero_apply, sub_zero]
        dsimp [A₁₂, M_A]; rw [LinearMap.toMatrix_apply]; rfl
      · rw [hMcl_entry, fromBlocks_apply₂₁, Matrix.zero_apply, hF_mulVec, hproj_inl]
        have h1 : b.repr (A *ᵥ b (Sum.inl j)) (Sum.inr i) = 0 := by
          rw [hb_inl j]; exact hb_repr_of_mem_R₀ (fR (b₁ j)) i
        have h2 : b.repr (B *ᵥ (F₁ *ᵥ Pi.single j 1)) (Sum.inr i) = 0 :=
          hb_repr_of_mem_R₀ (gB (F₁ *ᵥ Pi.single j 1)) i
        rw [h1, h2, sub_zero]
      · rw [hMcl_entry, fromBlocks_apply₂₂, hF_mulVec, hproj_inr, mulVec_zero, mulVec_zero,
          map_zero, FunLike.coe_zero, Pi.zero_apply, sub_zero]
        dsimp [A₂₂, M_A]; rw [LinearMap.toMatrix_apply]; rfl
    have hA₂₂_spec : ∀ μ ∈ spectrum ℂ A₂₂, ‖μ‖ < 1 := by
      intro μ hμ
      have hμ_tr : μ ∈ spectrum ℂ A₂₂ᵀ := by
        rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hμ ⊢
        have htr : (algebraMap ℂ (Matrix (Fin r₂) (Fin r₂) ℂ) μ - A₂₂)ᵀ =
            algebraMap ℂ (Matrix (Fin r₂) (Fin r₂) ℂ) μ - A₂₂ᵀ := by
          rw [transpose_sub]; simp [Algebra.algebraMap_eq_smul_one]
        rwa [← htr, det_transpose]
      obtain ⟨c, hc_ne, hAc⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_tr
      let φ : (n → ℂ) →ₗ[ℂ] ℂ := b.constr ℂ (Sum.elim (0 : Fin r₁ → ℂ) c)
      let w : n → ℂ := fun k ↦ φ (Pi.single k 1)
      let v : n → ℂ := star w
      have hw_dot : ∀ x : n → ℂ, w ⬝ᵥ x = φ x := fun x ↦ by
        conv_rhs => rw [show x = ∑ k : n, x k • Pi.single k 1 by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; simp only [dotProduct, map_smul, smul_eq_mul, w, mul_comm]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
      have hv_ne : v ≠ 0 := fun hv0 ↦ hj₀ <| by
        have hw0 : w = 0 := star_eq_zero.mp hv0
        have : w ⬝ᵥ b (Sum.inr j₀) = c j₀ := by rw [hw_dot]; simp [φ]
        rw [hw0, zero_dotProduct] at this
        exact this.symm
      have hφ_R₀ : ∀ z : R₀, φ (z : n → ℂ) = 0 := fun z ↦ by
        rw [(b.sum_repr (z : n → ℂ)).symm, Fintype.sum_sum_type, map_add, map_sum, map_sum]
        have h1 : (∑ i : Fin r₁, φ (b.repr (z : n → ℂ) (Sum.inl i) • b (Sum.inl i))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [map_smul]; simp [φ]
        have h2 : (∑ j : Fin r₂, φ (b.repr (z : n → ℂ) (Sum.inr j) • b (Sum.inr j))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hb_repr_of_mem_R₀ z j, zero_smul, map_zero]
        rw [h1, h2, add_zero]
      have hφ_A : ∀ x : n → ℂ, φ (A *ᵥ x) = μ * φ x := by
        have hlin : φ.comp A.mulVecLin = μ • φ := b.ext fun s ↦ by
          rcases s with i | j
          · simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [hb_inl i]
            change φ ((fR (b₁ i) : R₀) : n → ℂ) = μ * φ (b₁ i : n → ℂ)
            rw [hφ_R₀ (fR (b₁ i)), hφ_R₀ (b₁ i), mul_zero]
          · simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [(b.sum_repr (A *ᵥ b (Sum.inr j))).symm, Fintype.sum_sum_type, map_add, map_sum,
              map_sum]
            have h1 : (∑ i : Fin r₁,
                φ (b.repr (A *ᵥ b (Sum.inr j)) (Sum.inl i) • b (Sum.inl i))) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [map_smul]; simp [φ]
            have h2 : (∑ i : Fin r₂,
                φ (b.repr (A *ᵥ b (Sum.inr j)) (Sum.inr i) • b (Sum.inr i))) =
                  (A₂₂ᵀ *ᵥ c) j := by
              simp only [map_smul, smul_eq_mul, φ, Module.Basis.constr_basis, Sum.elim_inr,
                mulVec, dotProduct, transpose_apply, A₂₂, M_A, LinearMap.toMatrix_apply,
                mulVecLin_apply, of_apply]
            rw [h1, zero_add, h2, hAc]; simp [φ]
        exact fun x ↦ LinearMap.congr_fun hlin x
      have hAt_w : Aᵀ *ᵥ w = μ • w := by
        ext k
        have hdot := hφ_A (Pi.single k 1)
        rw [← hw_dot] at hdot
        rw [mulVec_transpose]
        have hsingle : (w ᵥ* A) k = w ⬝ᵥ (A *ᵥ Pi.single k 1) := by
          rw [dotProduct_mulVec]; simp
        rw [hsingle, hdot]; rfl
      have hAh_v : Aᴴ *ᵥ v = (star μ) • v := by
        have hconj : Aᴴ *ᵥ star w = star (Aᵀ *ᵥ w) := by ext k; simp [mulVec, dotProduct]
        dsimp [v]; rw [hconj, hAt_w, star_smul]; rfl
      have hBt_w : Bᵀ *ᵥ w = 0 := by
        ext k
        have hdot : w ⬝ᵥ (B *ᵥ Pi.single k 1) = 0 := by
          rw [hw_dot]; exact hφ_R₀ (gB (Pi.single k 1))
        rw [dotProduct_mulVec] at hdot
        rw [mulVec_transpose]
        simpa using hdot
      have hBh_v : Bᴴ *ᵥ v = 0 := by
        have hconj : Bᴴ *ᵥ star w = star (Bᵀ *ᵥ w) := by ext k; simp [mulVec, dotProduct]
        dsimp [v]; rw [hconj, hBt_w, star_zero]
      by_contra! hμ_ge
      exact hpbh (star μ) v (by rwa [norm_star]) hv_ne hAh_v hBh_v
    have hMcl_lim : Tendsto (fun k : ℕ ↦ M_cl ^ k) atTop (𝓝 0) := by
      rw [tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one]
      intro μ hμ
      rw [hMcl_blocks] at hμ
      rcases spectrum_fromBlocks_zero₂₁_subset _ _ _ hμ with h₁ | h₂
      · exact tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mp hF₁ μ h₁
      · exact hA₂₂_spec μ h₂
    let P_mat : Matrix (Fin r₁ ⊕ Fin r₂) n ℂ :=
      LinearMap.toMatrix (Pi.basisFun ℂ n) b LinearMap.id
    let Q_mat : Matrix n (Fin r₁ ⊕ Fin r₂) ℂ :=
      LinearMap.toMatrix b (Pi.basisFun ℂ n) LinearMap.id
    have hQP : Q_mat * P_mat = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hPQ : P_mat * Q_mat = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hsim : A - B * F = Q_mat * M_cl * P_mat := by
      dsimp [Q_mat, P_mat, M_cl]
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
        LinearMap.comp_id]
      ext i j
      simp [mulVec_single, Matrix.mul_apply, mulVec, dotProduct]
    have hpow_sim : ∀ k : ℕ, (A - B * F) ^ k = Q_mat * (M_cl ^ k) * P_mat := fun k ↦ by
      induction k with
      | zero => simp [hQP]
      | succ k ih =>
        rw [pow_succ', ih, hsim, pow_succ']
        calc (Q_mat * M_cl * P_mat) * (Q_mat * M_cl ^ k * P_mat)
            = Q_mat * M_cl * (P_mat * Q_mat) * M_cl ^ k * P_mat := by simp only [Matrix.mul_assoc]
          _ = Q_mat * (M_cl * M_cl ^ k) * P_mat := by
              rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    refine isComplexStabilizable_iff.mpr ⟨F, ?_⟩
    let Z : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ := 0
    have hlim0 : Tendsto (fun k : ℕ ↦ Q_mat * (M_cl ^ k) * P_mat) atTop
        (𝓝 (Q_mat * Z * P_mat)) :=
      tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hMcl_lim) tendsto_const_nhds
    dsimp [Z] at hlim0
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim0
    exact hlim0.congr fun k ↦ (hpow_sim k).symm

/-- **Complex Popov–Belevitch–Hautus (PBH) row-block rank criterion for stabilizability**:
`(A, B)` is complex-stabilizable if and only if `Matrix.fromRows (Aᴴ - lam • 1) Bᴴ` has full
column rank `Fintype.card n` for every `lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem isComplexStabilizable_iff_forall_pbh_rank [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    IsComplexStabilizable A B ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ → (Matrix.fromRows (Aᴴ - lam • 1) Bᴴ).rank = Fintype.card n := by
  rw [isComplexStabilizable_iff_forall_eigenvector_conjTranspose]
  refine forall_congr' fun lam ↦ ?_
  rw [forall_comm]
  refine imp_congr_right fun _ ↦ ?_
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  constructor
  · intro h v₁ v₂ heq
    by_contra hne
    have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
    have hzero : fromRows (Aᴴ - lam • 1) Bᴴ *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, heq, sub_self]
    rw [fromRows_mulVec] at hzero
    have h1 : (Aᴴ - lam • 1) *ᵥ (v₁ - v₂) = 0 := by
      ext i; simpa using congrFun hzero (Sum.inl i)
    have h2 : Bᴴ *ᵥ (v₁ - v₂) = 0 := by ext j; simpa using congrFun hzero (Sum.inr j)
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h1
    exact h (v₁ - v₂) hsub_ne h1 h2
  · intro hinj v hv hAv hBv
    refine hv (hinj ?_)
    rw [mulVec_zero, fromRows_mulVec]
    ext (i | j)
    · simp [sub_mulVec, smul_mulVec, hAv]
    · simp [hBv]

/-- **Complex Popov–Belevitch–Hautus (PBH) column-block rank criterion for stabilizability**:
`(A, B)` is complex-stabilizable if and only if `Matrix.fromCols (A - lam • 1) B` has full row
rank `Fintype.card n` for every `lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem isComplexStabilizable_iff_forall_fromCols_rank [Fintype m]
    {A : Matrix n n ℂ} {B : Matrix n m ℂ} :
    IsComplexStabilizable A B ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ → (Matrix.fromCols (A - lam • 1) B).rank = Fintype.card n := by
  rw [isComplexStabilizable_iff_forall_pbh_rank]
  have hconj_eq : ∀ lam : ℂ,
      (Matrix.fromCols (A - lam • 1) B).rank =
        (Matrix.fromRows (Aᴴ - (star lam) • 1) Bᴴ).rank := fun lam ↦ by
    rw [← Matrix.rank_conjTranspose_of_field (Matrix.fromCols (A - lam • 1) B)]
    congr 1
    ext (i | j) k
    · by_cases hik : i = k
      · simp [hik]
      · simp [hik, Ne.symm hik]
    · rfl
  refine ⟨fun h lam hlam ↦ (hconj_eq lam).trans (h (star lam) (by rwa [norm_star])),
    fun h lam hlam ↦ ?_⟩
  have h1 := h (star lam) (by rwa [norm_star])
  rwa [hconj_eq, star_star] at h1

/-- **Complex Popov–Belevitch–Hautus (PBH) eigenvector criterion for detectability**:
`(A, C)` is complex-detectable if and only if no nonzero right eigenvector `v` of `A` with
eigenvalue `lam` satisfying `1 ≤ ‖lam‖` lies in the kernel of `C`. -/
theorem isComplexDetectable_iff_forall_eigenvector [Fintype p]
    {A : Matrix n n ℂ} {C : Matrix p n ℂ} :
    IsComplexDetectable A C ↔
      ∀ (lam : ℂ) (v : n → ℂ), 1 ≤ ‖lam‖ → v ≠ 0 → A *ᵥ v = lam • v → C *ᵥ v ≠ 0 := by
  rw [isComplexDetectable_iff_isComplexStabilizable_conjTranspose,
    isComplexStabilizable_iff_forall_eigenvector_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- **Complex Popov–Belevitch–Hautus (PBH) rank criterion for detectability**:
`(A, C)` is complex-detectable if and only if `Matrix.fromRows (A - lam • 1) C` has full column
rank `Fintype.card n` for every `lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem isComplexDetectable_iff_forall_pbh_rank [Fintype p]
    {A : Matrix n n ℂ} {C : Matrix p n ℂ} :
    IsComplexDetectable A C ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ → (Matrix.fromRows (A - lam • 1) C).rank = Fintype.card n := by
  rw [isComplexDetectable_iff_isComplexStabilizable_conjTranspose,
    isComplexStabilizable_iff_forall_pbh_rank,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- **Observability implies complex detectability**: every observable complex pair `(A, C)` admits
a stabilizing complex output-injection gain `L : Matrix n p ℂ`. -/
theorem IsObservable.isComplexDetectable [Fintype p] {A : Matrix n n ℂ} {C : Matrix p n ℂ}
    (h : IsObservable A C) : IsComplexDetectable A C := by
  rw [isComplexDetectable_iff_forall_eigenvector]
  intro lam v _ hv hAv hCv
  have hpow : ∀ k : ℕ, A ^ k *ᵥ v = (lam ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, mul_comm, pow_succ']
  refine hv (isObservable_iff_forall_eq_zero.mp h v fun k ↦ ?_)
  rw [← mulVec_mulVec, hpow k, mulVec_smul, hCv, smul_zero]

end PBHCriteria

/-! ### 5. Two-dimensional complex stabilizability witness -/

section FinTwoWitness

/-- Concrete complex `Fin 2` witness strictly separating `Matrix.IsControllable` and open-loop
Schur stability from `Matrix.IsComplexStabilizable`: `A = diagonal ![2 * I, (1 / 2) * I]` with
single input `B = (1, 0)ᵀ` has an unstable imaginary eigenvalue `2 * I` and an uncontrollable
stable imaginary eigenvalue `(1 / 2) * I`, so `(A, B)` is neither controllable nor open-loop Schur
stable, yet `(A, B)` is complex-stabilizable; meanwhile `((2 * I) • 1, 0)` is not
complex-stabilizable. -/
theorem isComplexStabilizable_not_isControllable_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, (1 / 2 : ℂ) * Complex.I]
    let B₁ : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 * Complex.I) • 1
    let B₂ : Matrix (Fin 2) (Fin 1) ℂ := 0
    (¬ IsControllable A₁ B₁ ∧ ¬ Tendsto (fun k : ℕ ↦ A₁ ^ k) atTop (𝓝 0) ∧
        IsComplexStabilizable A₁ B₁) ∧
      ¬ IsComplexStabilizable A₂ B₂ := by
  intro A₁ B₁ A₂ B₂
  let F : Matrix (Fin 1) (Fin 2) ℂ := of fun _ j ↦ if j = 0 then 2 * Complex.I else 0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hctrl
    have hpow : ∀ k : ℕ, (![0, 1] : Fin 2 → ℂ) ᵥ* (A₁ ^ k * B₁) = 0 := fun k ↦ by
      induction k with
      | zero =>
        ext j; fin_cases j; simp [B₁, vecMul, dotProduct]
      | succ k ih =>
        have hAt : (![0, 1] : Fin 2 → ℂ) ᵥ* A₁ =
            ((1 / 2 : ℂ) * Complex.I) • (![0, 1] : Fin 2 → ℂ) := by
          ext i; fin_cases i <;> simp [A₁, vecMul, dotProduct]
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hAt, Matrix.smul_vecMul, ih,
          smul_zero]
    let S : Submodule ℂ (Fin 2 → ℂ) :=
      { carrier := {y | (![0, 1] : Fin 2 → ℂ) ⬝ᵥ y = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change _ = 0; rw [dotProduct_add, ha, hb, add_zero]
        smul_mem' := fun c _ ha ↦ by change _ = 0; rw [dotProduct_smul, ha, smul_zero] }
    have hle : reachableSubmodule A₁ B₁ ≤ S := by
      rw [reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨u, rfl⟩
      change (![0, 1] : Fin 2 → ℂ) ⬝ᵥ ((A₁ ^ k * B₁) *ᵥ u) = 0
      rw [Matrix.dotProduct_mulVec, hpow k, zero_dotProduct]
    have h1 : (![0, 1] : Fin 2 → ℂ) ⬝ᵥ (Pi.single 1 1) = 0 :=
      hle (by rw [isControllable_iff.mp hctrl]; trivial)
    simp at h1
  · intro hA
    have hmem : 2 * Complex.I ∈ spectrum ℂ A₁ :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0),
          by ext i; fin_cases i <;> simp [A₁, mulVec, dotProduct]⟩
    have hlt := tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mp hA _ hmem
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hlt; norm_num at hlt
  · refine isComplexStabilizable_iff.mpr ⟨F, ?_⟩
    have hcl : A₁ - B₁ * F = diagonal ![0, (1 / 2 : ℂ) * Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, B₁, F, Matrix.mul_apply]
    rw [hcl, tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ
    obtain ⟨v, hv, hDv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
      have h0eq := congrFun hDv 0
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        zero_mul] at h0eq
      rcases mul_eq_zero.mp h0eq.symm with hμ0 | hcontra
      · rw [hμ0, norm_zero]; exact zero_lt_one
      · exact (hv0 hcontra).elim
    · have h1eq := congrFun hDv 1
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h1eq
      rw [mul_right_cancel₀ hv1 h1eq.symm, norm_mul, Complex.norm_I, mul_one]; norm_num
  · intro hstab
    obtain ⟨K, hK⟩ := isComplexStabilizable_iff.mp hstab
    rw [Matrix.zero_mul, sub_zero] at hK
    have hmem : 2 * Complex.I ∈ spectrum ℂ A₂ :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
        ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), by simp [A₂, smul_mulVec]⟩
    have hlt := tendsto_pow_zero_iff_forall_mem_spectrum_norm_lt_one.mp hK _ hmem
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hlt; norm_num at hlt

end FinTwoWitness

end Matrix
