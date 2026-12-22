module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.Analysis.Fourier.Hardy.Compact
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Block Toeplitz and Block Laurent Operators on Vector-Valued Circle Spaces

This module develops the operator-theoretic foundations of finite-multiplicity block Toeplitz
operators on the vector-valued Hardy space `H²(𝕋, ℂᵏ)` and block Laurent (multiplication)
operators on `L²(𝕋, ℂᵏ)`, together with canonical Hilbert-space sequence-space isometries onto
`ℓ²(ℕ, ℂ)` and `ℓ²(ℤ, ℂ)`:

- **Vector-valued circle spaces and matrix symbols**: `Toeplitz.HardyVecSpace`,
  `Toeplitz.CircleL2VecSpace`, `Toeplitz.CircleLinfMatrix`, and `Toeplitz.continuousMatrixToLinf`
  embedding continuous matrix symbols `C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)` into
  `L^∞(𝕋, M_k(ℂ))`.
- **Block Toeplitz calculus, diagonal index, and semicommutator compactness**:
  `Toeplitz.blockToeplitzLinf` and `Toeplitz.blockToeplitz`, linearity, Hilbert-space adjoints,
  continuity in the symbol topology, diagonal decomposition of Fredholmness and Fredholm index
  (`Toeplitz.isFredholm_blockToeplitzLinf_diagonal_iff`,
  `Toeplitz.index_blockToeplitzLinf_diagonal`), and compactness of the block Toeplitz
  semicommutator `T_A T_B - T_{AB}` when the right symbol `B` is continuous
  (`Toeplitz.isCompactOperator_blockToeplitz_comp_sub_mul`).
- **Block Laurent calculus and Gohberg--Goldberg--Kaashoek spectral theorem**:
  `Toeplitz.blockLaurentLinf`, `Toeplitz.blockLaurent`, `Toeplitz.detRange`, multiplicativity,
  invertibility when `det(f(t)) ≠ 0` everywhere, the Fredholmness characterization
  `(blockLaurent f).IsFredholm ↔ ∀ t, (f t).det ≠ 0` via localized orthogonal wave-packets on
  shrinking circle annuli, and exact equality of both the Fredholm essential spectrum and the
  full spectrum of `blockLaurent f` with `detRange f`.
- **Interleaving sequence-space isometries and unitary conjugation invariance**:
  `Toeplitz.hardyVecEquivLp` (`H²(𝕋, ℂᵏ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`), `Toeplitz.circleL2VecEquivLp`
  (`L²(𝕋, ℂᵏ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)`), and unitary conjugation preservation for Fredholmness,
  Fredholm index, spectrum, and Fredholm essential spectrum.

## Main declarations

* `Toeplitz.HardyVecSpace`, `Toeplitz.CircleL2VecSpace`, `Toeplitz.CircleLinfMatrix`,
  `Toeplitz.continuousMatrixToLinf`.
* `Toeplitz.blockToeplitzLinf`, `Toeplitz.blockToeplitz`, `Toeplitz.adjoint_blockToeplitzLinf`,
  `Toeplitz.adjoint_blockToeplitz`, `Toeplitz.continuous_blockToeplitz`,
  `Toeplitz.isFredholm_blockToeplitzLinf_diagonal_iff`,
  `Toeplitz.index_blockToeplitzLinf_diagonal`,
  `Toeplitz.isCompactOperator_blockToeplitz_comp_sub_mul`,
  `Toeplitz.isCompactOperator_blockToeplitz_comp_sub_blockToeplitz_mul`.
* `Toeplitz.blockLaurentLinf`, `Toeplitz.blockLaurent`,
  `Toeplitz.blockLaurent_isUnit_of_det_ne_zero`, `Toeplitz.detRange`,
  `Toeplitz.isFredholm_blockLaurent_iff`,
  `Toeplitz.essentialSpectrum_blockLaurent_eq_detRange`,
  `Toeplitz.spectrum_blockLaurent_eq_detRange`.
* `Toeplitz.hardyVecEquivLp`, `Toeplitz.circleL2VecEquivLp`,
  `Toeplitz.isFredholm_conj_linearIsometryEquiv`, `Toeplitz.index_conj_linearIsometryEquiv`,
  `Toeplitz.spectrum_conj_linearIsometryEquiv`,
  `Toeplitz.essentialSpectrum_conj_linearIsometryEquiv`.

## References

* Habib Ammari, Silvio Barandun, Yannick De Bruijn, Ping Liu, Clemens Thalhammer, *Spectra and
  pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
  non-Hermitian skin effect*, arXiv:2401.12626 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Toeplitz

/-! ### 1. Vector-Valued Circle Spaces and Matrix Symbol Conversion -/

/-- The `k`-component vector-valued boundary Hardy space `H²(𝕋, ℂᵏ)`, modeled as the `ℓ²` finite
product `PiLp 2 (fun _ : Fin k ↦ TauCeti.HardySpace)`. -/
abbrev HardyVecSpace (k : ℕ) : Type := PiLp 2 (fun _ : Fin k ↦ TauCeti.HardySpace)

/-- The `k`-component vector-valued square-integrable circle space `L²(𝕋, ℂᵏ)`, modeled as the
`ℓ²` finite product of `Lp ℂ 2` over normalized Haar measure on `UnitAddCircle`. -/
abbrev CircleL2VecSpace (k : ℕ) : Type :=
  PiLp 2 (fun _ : Fin k ↦ Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))

/-- Essentially bounded `(k × k)` matrix symbols on the unit circle, modeled as `(k × k)` matrices
with entries in `Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))`. -/
abbrev CircleLinfMatrix (k : ℕ) : Type :=
  Matrix (Fin k) (Fin k) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))

private def circleEntryMap {k : ℕ} (i j : Fin k) : C(Matrix (Fin k) (Fin k) ℂ, ℂ) :=
  ⟨fun M ↦ M i j, continuous_apply_apply i j⟩

/-- Embeds a continuous `(k × k)` matrix-valued symbol on `UnitAddCircle` entrywise into
`CircleLinfMatrix k` via `ContinuousMap.toLp`. -/
def continuousMatrixToLinf {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    CircleLinfMatrix k :=
  Matrix.of fun i j ↦
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j, continuous_apply_apply i j⟩ f)

/-- Definitional unfolding of `Toeplitz.continuousMatrixToLinf`. -/
theorem continuousMatrixToLinf_def {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf f = Matrix.of fun i j ↦
      ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        (ContinuousMap.comp
          ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j, continuous_apply_apply i j⟩ f) := (rfl)

@[simp] theorem continuousMatrixToLinf_apply {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (i j : Fin k) :
    continuousMatrixToLinf f i j =
      ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        (ContinuousMap.comp
          ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j, continuous_apply_apply i j⟩ f) := (rfl)

private lemma coeFn_continuousMatrixToLinf_apply {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (i j : Fin k) :
    (continuousMatrixToLinf f i j : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ f t i j :=
  ContinuousMap.coeFn_toLp (μ := AddCircle.haarAddCircle (T := 1)) (𝕜 := ℂ) (p := ∞)
    (ContinuousMap.comp (circleEntryMap i j) f)

@[simp] theorem continuousMatrixToLinf_zero {k : ℕ} :
    continuousMatrixToLinf (0 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [continuousMatrixToLinf_apply, Matrix.zero_apply]
  have h0 : ContinuousMap.comp (circleEntryMap i j) 0 = (0 : C(UnitAddCircle, ℂ)) := by
    ext t; rfl
  exact (congrArg (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ) h0).trans (map_zero _)

@[simp] theorem continuousMatrixToLinf_add {k : ℕ}
    (f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf (f + g) = continuousMatrixToLinf f + continuousMatrixToLinf g := by
  refine Matrix.ext fun i j ↦ ?_
  rw [continuousMatrixToLinf_apply, Matrix.add_apply, continuousMatrixToLinf_apply,
    continuousMatrixToLinf_apply, ← map_add]
  rfl

@[simp] theorem continuousMatrixToLinf_sub {k : ℕ}
    (f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf (f - g) = continuousMatrixToLinf f - continuousMatrixToLinf g := by
  refine Matrix.ext fun i j ↦ ?_
  rw [continuousMatrixToLinf_apply, Matrix.sub_apply, continuousMatrixToLinf_apply,
    continuousMatrixToLinf_apply, ← map_sub]
  rfl

@[simp] theorem continuousMatrixToLinf_smul {k : ℕ} (c : ℂ)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf (c • f) = c • continuousMatrixToLinf f := by
  refine Matrix.ext fun i j ↦ ?_
  rw [continuousMatrixToLinf_apply, Matrix.smul_apply, continuousMatrixToLinf_apply, ← map_smul]
  rfl

/-- Constant continuous matrix symbols convert entrywise to `Lp.const`. -/
@[simp] theorem continuousMatrixToLinf_const {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    continuousMatrixToLinf (ContinuousMap.const UnitAddCircle M) =
      Matrix.of fun i j ↦ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (M i j) := by
  refine Matrix.ext fun i j ↦ Lp.ext_iff.mpr ?_
  exact (coeFn_continuousMatrixToLinf_apply _ i j).trans (Lp.coeFn_const _ _ _).symm

/-- The identity continuous matrix symbol converts to `1 : CircleLinfMatrix k`. -/
@[simp] theorem continuousMatrixToLinf_one {k : ℕ} :
    continuousMatrixToLinf (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 1 := by
  refine Matrix.ext fun i j ↦ Lp.ext_iff.mpr ?_
  by_cases hij : i = j
  · subst hij
    filter_upwards [coeFn_continuousMatrixToLinf_apply
        (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) i i,
      Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t h1 h2
    rw [Matrix.one_apply_eq, h1, h2]; simp
  · filter_upwards [coeFn_continuousMatrixToLinf_apply
        (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) i j,
      Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t h1 h2
    rw [Matrix.one_apply_ne hij, h1, h2]; simp [Matrix.one_apply_ne hij]

private lemma lp_coeFn_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup E] (s : Finset ι) (F : ι → Lp E p μ) :
    (⇑(∑ r ∈ s, F r) : α → E) =ᵐ[μ] fun t ↦ ∑ r ∈ s, F r t := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E p μ] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | cons a s ha ih =>
    rw [Finset.sum_cons ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ r ∈ s, F r), ih] with t hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_cons ha]

/-- Entrywise `L^∞` conversion commutes with pointwise matrix multiplication. -/
@[simp] theorem continuousMatrixToLinf_mul {k : ℕ}
    (f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf (f * g) = continuousMatrixToLinf f * continuousMatrixToLinf g := by
  let μ := AddCircle.haarAddCircle (T := 1)
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  refine Lp.ext_iff.mpr ?_
  have hall : ∀ r : Fin k,
      (⇑(continuousMatrixToLinf f i r * continuousMatrixToLinf g r j) : UnitAddCircle → ℂ)
        =ᵐ[μ] fun t ↦ f t i r * g t r j := fun r ↦ by
    filter_upwards [Lp.coeFn_mul (continuousMatrixToLinf f i r) (continuousMatrixToLinf g r j),
      coeFn_continuousMatrixToLinf_apply f i r, coeFn_continuousMatrixToLinf_apply g r j]
      with t hm hf hg
    rw [hm, Pi.mul_apply, hf, hg]
  have hsum :
      (⇑(∑ r : Fin k, continuousMatrixToLinf f i r * continuousMatrixToLinf g r j) :
        UnitAddCircle → ℂ) =ᵐ[μ] fun t ↦ ∑ r : Fin k, f t i r * g t r j :=
    (lp_coeFn_sum Finset.univ
      (fun r ↦ continuousMatrixToLinf f i r * continuousMatrixToLinf g r j)).trans <|
      (Filter.eventually_all.mpr hall).mono fun t ht ↦ Finset.sum_congr rfl fun r _ ↦ ht r
  refine (coeFn_continuousMatrixToLinf_apply (f * g) i j).trans ?_
  exact (EventuallyEq.of_eq <| funext fun t ↦ by
    simp [Matrix.mul_apply]).trans hsum.symm

/-- Entrywise `L^∞` conversion commutes with pointwise conjugate transposition. -/
theorem continuousMatrixToLinf_conjTranspose {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    continuousMatrixToLinf (ContinuousMap.comp ⟨Matrix.conjTranspose, continuous_star⟩ f) =
      Matrix.of fun i j ↦ star (continuousMatrixToLinf f j i) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.of_apply]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_continuousMatrixToLinf_apply
      (ContinuousMap.comp ⟨Matrix.conjTranspose, continuous_star⟩ f) i j,
    Lp.coeFn_star (continuousMatrixToLinf f j i),
    coeFn_continuousMatrixToLinf_apply f j i] with t h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3]; rfl

/-! ### 2. Internal `PiLp 2` Block-Operator Infrastructure -/

private lemma piLp_sum_apply {H ι : Type*} [AddCommGroup H] {k : ℕ} (s : Finset ι)
    (F : ι → PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    (∑ r ∈ s, F r) i = ∑ r ∈ s, F r i := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons ha, Finset.sum_cons ha]
    exact congrArg (F a i + ·) ih

private def piLpSingleCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (i : Fin k) : H →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin k ↦ H) i

private lemma piLpSingleCLM_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (i : Fin k) (x : H) : piLpSingleCLM i x = PiLp.single 2 i x := by
  refine PiLp.ext fun j ↦ ?_
  simp [piLpSingleCLM]

private def piLpBlockCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
  ∑ i : Fin k, ∑ j : Fin k,
    piLpSingleCLM i ∘L A i j ∘L PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ H) j

private lemma piLpBlockCLM_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) (g : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    piLpBlockCLM A g i = ∑ j : Fin k, A i j (g j) := by
  simp only [piLpBlockCLM, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    piLpSingleCLM_apply]
  rw [piLp_sum_apply]
  simp_rw [piLp_sum_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hri]
  · simp

private lemma adjoint_piLpBlockCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} (A : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    ContinuousLinearMap.adjoint (piLpBlockCLM A) =
      piLpBlockCLM (Matrix.of fun i j ↦ ContinuousLinearMap.adjoint (A j i)) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  simp only [PiLp.inner_apply, piLpBlockCLM_apply, Matrix.of_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.symm

private def piLpSuccEquiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ) :
    PiLp 2 (fun _ : Fin (k + 1) ↦ H) ≃L[ℂ] H × PiLp 2 (fun _ : Fin k ↦ H) where
  toFun g := (g 0, WithLp.toLp 2 fun i : Fin k ↦ g i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := WithLp.toLp 2 (Fin.cons p.1 fun i : Fin k ↦ p.2 i)
  left_inv := fun _ ↦ PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (PiLp.ext fun _ ↦ rfl)
  continuous_toFun :=
    Continuous.prodMk
      (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin (k + 1) ↦ H) 0).continuous
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ H)).symm.continuous.comp <|
        continuous_pi fun i ↦
          (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin (k + 1) ↦ H) i.succ).continuous)
  continuous_invFun :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (k + 1) ↦ H)).symm.continuous.comp <|
      continuous_pi fun i ↦ Fin.cases continuous_fst
        (fun j ↦ (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ H) j).continuous.comp
          continuous_snd) i

private lemma piLpDiag_succ_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (d : Fin (k + 1) → (H →L[ℂ] H)) :
    (piLpSuccEquiv (H := H) k :
        PiLp 2 (fun _ : Fin (k + 1) ↦ H) →L[ℂ] H × PiLp 2 (fun _ : Fin k ↦ H)).comp
      (piLpBlockCLM (Matrix.diagonal d)) =
    ((d 0).prodMap (piLpBlockCLM (Matrix.diagonal fun i : Fin k ↦ d i.succ))).comp
      (piLpSuccEquiv (H := H) k :
        PiLp 2 (fun _ : Fin (k + 1) ↦ H) →L[ℂ] H × PiLp 2 (fun _ : Fin k ↦ H)) := by
  ext g : 1
  refine Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · change piLpBlockCLM (Matrix.diagonal d) g 0 = d 0 (g 0)
    rw [piLpBlockCLM_apply, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
    · simp
  · change piLpBlockCLM (Matrix.diagonal d) g i.succ =
      piLpBlockCLM (Matrix.diagonal fun r : Fin k ↦ d r.succ)
        (WithLp.toLp 2 fun r : Fin k ↦ g r.succ) i
    rw [piLpBlockCLM_apply, piLpBlockCLM_apply, Finset.sum_eq_single i.succ,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
    · simp
    · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
    · simp

private lemma isFredholm_piLpBlockCLM_diagonal_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] :
    ∀ {k : ℕ} (d : Fin k → (H →L[ℂ] H)),
      (piLpBlockCLM (Matrix.diagonal d)).IsFredholm ↔ ∀ i : Fin k, (d i).IsFredholm
  | 0, _ => by
    have : FiniteDimensional ℂ (PiLp 2 (fun _ : Fin 0 ↦ H)) := inferInstance
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _⟩
  | k + 1, d => by
    rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq (piLpSuccEquiv k) (piLpSuccEquiv k)
        (piLpDiag_succ_comp d),
      ContinuousLinearMap.isFredholm_prodMap_iff,
      isFredholm_piLpBlockCLM_diagonal_iff (fun i : Fin k ↦ d i.succ),
      Fin.forall_fin_succ]

private lemma index_piLpBlockCLM_diagonal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∀ {k : ℕ} (d : Fin k → (H →L[ℂ] H)),
      (∀ i : Fin k, (d i).IsFredholm) →
      (piLpBlockCLM (Matrix.diagonal d)).index = ∑ i : Fin k, (d i).index
  | 0, _, _ => by
    have : FiniteDimensional ℂ (PiLp 2 (fun _ : Fin 0 ↦ H)) := inferInstance
    rw [ContinuousLinearMap.index_eq_of_finiteDimensional]; simp
  | k + 1, d, hd => by
    let e := piLpSuccEquiv (H := H) k
    let D' := piLpBlockCLM (Matrix.diagonal fun i : Fin k ↦ d i.succ)
    have h0 : (d 0).IsFredholm := hd 0
    have hD' : D'.IsFredholm := (isFredholm_piLpBlockCLM_diagonal_iff _).mpr fun i ↦ hd i.succ
    have := h0.finite_ker; have := hD'.finite_ker
    have := h0.finite_coker; have := hD'.finite_coker
    calc (piLpBlockCLM (Matrix.diagonal d)).index
        = ((e : _ →L[ℂ] _).comp (piLpBlockCLM (Matrix.diagonal d))).index :=
            (ContinuousLinearMap.index_equiv_comp _ e).symm
      _ = (((d 0).prodMap D').comp (e : _ →L[ℂ] _)).index :=
            congrArg ContinuousLinearMap.index (piLpDiag_succ_comp d)
      _ = ((d 0).prodMap D').index := ContinuousLinearMap.index_comp_equiv _ e
      _ = (d 0).index + D'.index := ContinuousLinearMap.index_prodMap (d 0) D'
      _ = (d 0).index + ∑ i : Fin k, (d i.succ).index := by
            rw [index_piLpBlockCLM_diagonal (fun i ↦ d i.succ) (fun i ↦ hd i.succ)]
      _ = ∑ i : Fin (k + 1), (d i).index :=
            (Fin.sum_univ_succ fun i : Fin (k + 1) ↦ (d i).index).symm

/-! ### 3. Block Toeplitz Operators -/

/-- The block Toeplitz operator `T_f` on `HardyVecSpace k` with essentially bounded `(k × k)`
matrix symbol `f : CircleLinfMatrix k`, acting entrywise by `(T_f g)_i = ∑_j T_{f_{ij}}(g_j)`. -/
def blockToeplitzLinf {k : ℕ} (f : CircleLinfMatrix k) :
    HardyVecSpace k →L[ℂ] HardyVecSpace k :=
  piLpBlockCLM (Matrix.of fun i j ↦ TauCeti.toeplitz (f i j))

@[simp] theorem blockToeplitzLinf_apply {k : ℕ} (f : CircleLinfMatrix k) (g : HardyVecSpace k)
    (i : Fin k) : blockToeplitzLinf f g i = ∑ j : Fin k, TauCeti.toeplitz (f i j) (g j) :=
  piLpBlockCLM_apply _ g i

/-- The block Toeplitz operator `T_f` on `HardyVecSpace k` with continuous `(k × k)` matrix symbol
`f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)`. -/
def blockToeplitz {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    HardyVecSpace k →L[ℂ] HardyVecSpace k :=
  blockToeplitzLinf (continuousMatrixToLinf f)

/-- Definitional unfolding of `Toeplitz.blockToeplitz` via `Toeplitz.continuousMatrixToLinf`. -/
theorem blockToeplitz_def {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitz f = blockToeplitzLinf (continuousMatrixToLinf f) := (rfl)

@[simp] theorem blockToeplitz_apply {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (g : HardyVecSpace k) (i : Fin k) :
    blockToeplitz f g i = ∑ j : Fin k, TauCeti.toeplitz (continuousMatrixToLinf f i j) (g j) :=
  blockToeplitzLinf_apply (continuousMatrixToLinf f) g i

@[simp] theorem blockToeplitzLinf_zero {k : ℕ} :
    blockToeplitzLinf (0 : CircleLinfMatrix k) = 0 := by
  ext g : 1; refine PiLp.ext fun i ↦ by simp

@[simp] theorem blockToeplitzLinf_add {k : ℕ} (f₁ f₂ : CircleLinfMatrix k) :
    blockToeplitzLinf (f₁ + f₂) = blockToeplitzLinf f₁ + blockToeplitzLinf f₂ := by
  ext g : 1; refine PiLp.ext fun i ↦ by simp [Finset.sum_add_distrib]

@[simp] theorem blockToeplitzLinf_sub {k : ℕ} (f₁ f₂ : CircleLinfMatrix k) :
    blockToeplitzLinf (f₁ - f₂) = blockToeplitzLinf f₁ - blockToeplitzLinf f₂ := by
  ext g : 1; refine PiLp.ext fun i ↦ by simp [Finset.sum_sub_distrib]

@[simp] theorem blockToeplitzLinf_smul {k : ℕ} (c : ℂ) (f : CircleLinfMatrix k) :
    blockToeplitzLinf (c • f) = c • blockToeplitzLinf f := by
  ext g : 1; refine PiLp.ext fun i ↦ by simp [Finset.smul_sum]

/-- A constant `(k × k)` scalar matrix symbol acts on `HardyVecSpace k` by entrywise scalar
multiplication. -/
theorem blockToeplitzLinf_const {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (g : HardyVecSpace k)
    (i : Fin k) :
    blockToeplitzLinf
        (Matrix.of fun r s ↦ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (M r s)) g i =
      ∑ j : Fin k, M i j • g j := by simp

/-- The identity `(k × k)` matrix symbol in `L^∞` induces the identity operator on
`HardyVecSpace k`. -/
@[simp] theorem blockToeplitzLinf_one {k : ℕ} :
    blockToeplitzLinf (1 : CircleLinfMatrix k) = 1 := by
  have h1 : (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) 1 :=
    Lp.ext_iff.mpr (Lp.coeFn_one.trans (Lp.coeFn_const _ _ _).symm)
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  rw [blockToeplitzLinf_apply, one_apply_eq_self, Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, h1]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · simp

@[simp] theorem blockToeplitz_zero {k : ℕ} :
    blockToeplitz (0 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  rw [blockToeplitz_def, continuousMatrixToLinf_zero, blockToeplitzLinf_zero]

@[simp] theorem blockToeplitz_add {k : ℕ}
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitz (f₁ + f₂) = blockToeplitz f₁ + blockToeplitz f₂ := by
  rw [blockToeplitz_def, continuousMatrixToLinf_add, blockToeplitzLinf_add, ← blockToeplitz_def,
    ← blockToeplitz_def]

@[simp] theorem blockToeplitz_sub {k : ℕ}
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitz (f₁ - f₂) = blockToeplitz f₁ - blockToeplitz f₂ := by
  rw [blockToeplitz_def, continuousMatrixToLinf_sub, blockToeplitzLinf_sub, ← blockToeplitz_def,
    ← blockToeplitz_def]

@[simp] theorem blockToeplitz_smul {k : ℕ} (c : ℂ)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockToeplitz (c • f) = c • blockToeplitz f := by
  rw [blockToeplitz_def, continuousMatrixToLinf_smul, blockToeplitzLinf_smul, ← blockToeplitz_def]

/-- A constant continuous matrix symbol acts entrywise by scalar matrix multiplication on
`HardyVecSpace k`. -/
theorem blockToeplitz_const {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (g : HardyVecSpace k)
    (i : Fin k) :
    blockToeplitz (ContinuousMap.const UnitAddCircle M) g i = ∑ j : Fin k, M i j • g j := by
  rw [blockToeplitz_def, continuousMatrixToLinf_const, blockToeplitzLinf_const]

/-- The identity continuous matrix symbol induces `1` on `HardyVecSpace k`. -/
@[simp] theorem blockToeplitz_one {k : ℕ} :
    blockToeplitz (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 1 := by
  rw [blockToeplitz_def, continuousMatrixToLinf_one, blockToeplitzLinf_one]

/-- Spectral shift identity `T_{f - μ I} = T_f - μ I` for continuous matrix symbols. -/
theorem blockToeplitz_sub_smul {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (μ : ℂ) :
    blockToeplitz (f - ContinuousMap.const UnitAddCircle (μ • 1)) =
      blockToeplitz f - μ • (1 : HardyVecSpace k →L[ℂ] HardyVecSpace k) := by
  have hconst : ContinuousMap.const UnitAddCircle (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      μ • (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) := by ext t i j; rfl
  rw [hconst, blockToeplitz_sub, blockToeplitz_smul, blockToeplitz_one]

/-- The Hilbert-space adjoint of `blockToeplitzLinf f` is the block Toeplitz operator of the
pointwise conjugate-transpose symbol `(i, j) ↦ star (f j i)`. -/
@[simp] theorem adjoint_blockToeplitzLinf {k : ℕ} (f : CircleLinfMatrix k) :
    ContinuousLinearMap.adjoint (blockToeplitzLinf f) =
      blockToeplitzLinf (Matrix.of fun i j ↦ star (f j i)) := by
  unfold blockToeplitzLinf; rw [adjoint_piLpBlockCLM]
  congr 1; exact Matrix.ext fun i j ↦ by simp [TauCeti.adjoint_toeplitz]

/-- The Hilbert-space adjoint of `blockToeplitz f` is the block Toeplitz operator of the pointwise
conjugate-transpose symbol. -/
theorem adjoint_blockToeplitz {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.adjoint (blockToeplitz f) =
      blockToeplitz (ContinuousMap.comp ⟨Matrix.conjTranspose, continuous_star⟩ f) := by
  rw [blockToeplitz_def, adjoint_blockToeplitzLinf, blockToeplitz_def,
    continuousMatrixToLinf_conjTranspose]

private lemma continuous_sum {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x :=
      Continuous.add (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sum_cons ha] using h

private lemma continuous_prod {X M ι : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h : Continuous fun x ↦ f a x * ∏ i ∈ s, f i x :=
      Continuous.mul (hf a (Finset.mem_cons_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.prod_cons ha] using h

/-- The symbol map `f ↦ blockToeplitz f` is continuous from `C(UnitAddCircle, M_k(ℂ))` into the
norm-topologized bounded operators on `HardyVecSpace k`. -/
theorem continuous_blockToeplitz {k : ℕ} : Continuous (blockToeplitz (k := k)) := by
  have hentry (i j : Fin k) :
      Continuous fun f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) ↦
        piLpSingleCLM (H := TauCeti.HardySpace) i ∘L
          TauCeti.toeplitz (continuousMatrixToLinf f i j) ∘L
          PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ TauCeti.HardySpace) j := by
    let L₁ := ContinuousLinearMap.compL ℂ TauCeti.HardySpace TauCeti.HardySpace (HardyVecSpace k)
      (piLpSingleCLM i)
    let L₂ := (ContinuousLinearMap.compL ℂ (HardyVecSpace k) TauCeti.HardySpace
      (HardyVecSpace k)).flip
      (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ TauCeti.HardySpace) j)
    exact L₂.continuous.comp <| L₁.continuous.comp <| TauCeti.toeplitz.continuous.comp <|
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ).continuous.comp <|
      ContinuousMap.continuous_postcomp (circleEntryMap i j)
  change Continuous fun f ↦ ∑ i : Fin k, ∑ j : Fin k,
    piLpSingleCLM (H := TauCeti.HardySpace) i ∘L
      TauCeti.toeplitz (continuousMatrixToLinf f i j) ∘L
      PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ TauCeti.HardySpace) j
  exact continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦ hentry i j

/-- Bundles `k` scalar continuous circle symbols into a diagonal continuous `(k × k)` matrix
symbol. -/
def continuousDiagonal {k : ℕ} (d : Fin k → C(UnitAddCircle, ℂ)) :
    C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) where
  toFun t := Matrix.diagonal fun i ↦ d i t
  continuous_toFun := continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using (d i).continuous
    · simpa [Matrix.diagonal_apply_ne _ hij] using continuous_const

@[simp] theorem continuousDiagonal_apply {k : ℕ} (d : Fin k → C(UnitAddCircle, ℂ))
    (t : UnitAddCircle) : continuousDiagonal d t = Matrix.diagonal fun i ↦ d i t := (rfl)

@[simp] theorem continuousMatrixToLinf_continuousDiagonal {k : ℕ}
    (d : Fin k → C(UnitAddCircle, ℂ)) :
    continuousMatrixToLinf (continuousDiagonal d) =
      Matrix.diagonal fun i ↦
        ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [continuousMatrixToLinf_apply, Matrix.diagonal_apply_eq]
    congr 1; ext t; exact Matrix.diagonal_apply_eq (fun r ↦ d r t) i
  · rw [continuousMatrixToLinf_apply, Matrix.diagonal_apply_ne _ hij]
    have h0 : ContinuousMap.comp ⟨fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j,
        continuous_apply_apply i j⟩ (continuousDiagonal d) = (0 : C(UnitAddCircle, ℂ)) := by
      ext t; exact Matrix.diagonal_apply_ne (fun r ↦ d r t) hij
    exact (congrArg (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ) h0).trans
      (map_zero _)

/-- A diagonal `L^∞` matrix symbol acts coordinatewise by scalar Toeplitz operators. -/
theorem blockToeplitzLinf_diagonal {k : ℕ}
    (d : Fin k → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : HardyVecSpace k) (i : Fin k) :
    blockToeplitzLinf (Matrix.diagonal d) g i = TauCeti.toeplitz (d i) (g i) := by
  rw [blockToeplitzLinf_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · simp

/-- A diagonal continuous matrix symbol acts coordinatewise by scalar Toeplitz operators. -/
theorem blockToeplitz_diagonal {k : ℕ} (d : Fin k → C(UnitAddCircle, ℂ))
    (g : HardyVecSpace k) (i : Fin k) :
    blockToeplitz (continuousDiagonal d) g i =
      TauCeti.toeplitz (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i)) (g i) := by
  rw [blockToeplitz_def, continuousMatrixToLinf_continuousDiagonal, blockToeplitzLinf_diagonal]

private lemma blockToeplitzLinf_diagonal_eq_piLpBlockCLM {k : ℕ}
    (d : Fin k → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    blockToeplitzLinf (Matrix.diagonal d) =
      piLpBlockCLM (Matrix.diagonal fun i ↦ TauCeti.toeplitz (d i)) := by
  unfold blockToeplitzLinf; congr 1; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- A diagonal block Toeplitz operator is Fredholm if and only if each scalar diagonal Toeplitz
entry is Fredholm. -/
theorem isFredholm_blockToeplitzLinf_diagonal_iff {k : ℕ}
    (d : Fin k → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (blockToeplitzLinf (Matrix.diagonal d)).IsFredholm ↔
      ∀ i : Fin k, (TauCeti.toeplitz (d i)).IsFredholm := by
  rw [blockToeplitzLinf_diagonal_eq_piLpBlockCLM]; exact isFredholm_piLpBlockCLM_diagonal_iff _

/-- **Index of a diagonal block Toeplitz operator**: when every diagonal Toeplitz entry `T_{d_i}`
is Fredholm, the Fredholm index of `blockToeplitzLinf (Matrix.diagonal d)` is the sum of the
indices of its diagonal entries. -/
theorem index_blockToeplitzLinf_diagonal {k : ℕ}
    (d : Fin k → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hd : ∀ i : Fin k, (TauCeti.toeplitz (d i)).IsFredholm) :
    (blockToeplitzLinf (Matrix.diagonal d)).index =
      ∑ i : Fin k, (TauCeti.toeplitz (d i)).index := by
  rw [blockToeplitzLinf_diagonal_eq_piLpBlockCLM]; exact index_piLpBlockCLM_diagonal _ hd

/-- Continuous-symbol specialization of `isFredholm_blockToeplitzLinf_diagonal_iff`. -/
theorem isFredholm_blockToeplitz_diagonal_iff {k : ℕ} (d : Fin k → C(UnitAddCircle, ℂ)) :
    (blockToeplitz (continuousDiagonal d)).IsFredholm ↔
      ∀ i : Fin k,
        (TauCeti.toeplitz
          (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i))).IsFredholm := by
  rw [blockToeplitz_def, continuousMatrixToLinf_continuousDiagonal,
    isFredholm_blockToeplitzLinf_diagonal_iff]

/-- Continuous-symbol specialization of `index_blockToeplitzLinf_diagonal`. -/
theorem index_blockToeplitz_diagonal {k : ℕ} (d : Fin k → C(UnitAddCircle, ℂ))
    (hd : ∀ i : Fin k,
      (TauCeti.toeplitz
        (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i))).IsFredholm) :
    (blockToeplitz (continuousDiagonal d)).index =
      ∑ i : Fin k,
        (TauCeti.toeplitz
          (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (d i))).index := by
  rw [blockToeplitz_def, continuousMatrixToLinf_continuousDiagonal]
  exact index_blockToeplitzLinf_diagonal _ hd

/-- **Compactness of block Toeplitz semicommutators**: for an essentially bounded `(k × k)` matrix
symbol `a` and a continuous `(k × k)` matrix symbol `b`, the semicommutator
`T_a ∘ T_b - T_{a b}` is a compact operator on `HardyVecSpace k`. -/
theorem isCompactOperator_blockToeplitz_comp_sub_mul {k : ℕ}
    (a : CircleLinfMatrix k) (b : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    IsCompactOperator
      (blockToeplitzLinf a ∘L blockToeplitz b -
        blockToeplitzLinf (a * continuousMatrixToLinf b)) := by
  let P (j : Fin k) : HardyVecSpace k →L[ℂ] TauCeti.HardySpace :=
    PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin k ↦ TauCeti.HardySpace) j
  let S (i : Fin k) : TauCeti.HardySpace →L[ℂ] HardyVecSpace k := piLpSingleCLM i
  let C (i r j : Fin k) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    TauCeti.toeplitz (a i r) ∘L TauCeti.toeplitz (continuousMatrixToLinf b r j) -
      TauCeti.toeplitz (a i r * continuousMatrixToLinf b r j)
  have hdecomp :
      blockToeplitzLinf a ∘L blockToeplitz b - blockToeplitzLinf (a * continuousMatrixToLinf b) =
        ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, S i ∘L C i r j ∘L P j := by
    ext g : 1
    simp only [sub_apply, ContinuousLinearMap.comp_apply, sum_apply]
    refine PiLp.ext fun i ↦ ?_
    symm
    change (∑ m : Fin k, ∑ j : Fin k, ∑ r : Fin k, S m (C m r j (P j g))) i =
      blockToeplitzLinf a (blockToeplitz b g) i -
        blockToeplitzLinf (a * continuousMatrixToLinf b) g i
    rw [piLp_sum_apply]
    simp_rw [piLp_sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [blockToeplitzLinf_apply, blockToeplitzLinf_apply]
      simp only [S, P, C, piLpSingleCLM_apply, PiLp.single_eq_same, PiLp.proj_apply,
        sub_apply, ContinuousLinearMap.comp_apply, blockToeplitz_apply, Matrix.mul_apply,
        map_sum, sum_apply, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    · intro m _ hmi
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      simp [S, piLpSingleCLM_apply, Ne.symm hmi]
    · simp
  rw [hdecomp]
  refine Finset.sum_induction _ (fun T : HardyVecSpace k →L[ℂ] HardyVecSpace k ↦
      IsCompactOperator T) (fun _ _ h₁ h₂ ↦ h₁.add h₂) isCompactOperator_zero fun i _ ↦ ?_
  refine Finset.sum_induction _ (fun T : HardyVecSpace k →L[ℂ] HardyVecSpace k ↦
      IsCompactOperator T) (fun _ _ h₁ h₂ ↦ h₁.add h₂) isCompactOperator_zero fun j _ ↦ ?_
  refine Finset.sum_induction _ (fun T : HardyVecSpace k →L[ℂ] HardyVecSpace k ↦
      IsCompactOperator T) (fun _ _ h₁ h₂ ↦ h₁.add h₂) isCompactOperator_zero fun r _ ↦ ?_
  exact ((TauCeti.isCompactOperator_toeplitz_comp_sub_toeplitz_toLp (a i r)
    (ContinuousMap.comp (circleEntryMap r j) b)).comp_clm (P j)).clm_comp (S i)

/-- **Compactness of continuous-symbol block Toeplitz semicommutators**: for continuous `(k × k)`
matrix symbols `a` and `b` on `UnitAddCircle`, `blockToeplitz a ∘L blockToeplitz b -
blockToeplitz (a * b)` is compact. -/
theorem isCompactOperator_blockToeplitz_comp_sub_blockToeplitz_mul {k : ℕ}
    (a b : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    IsCompactOperator (blockToeplitz a ∘L blockToeplitz b - blockToeplitz (a * b)) := by
  rw [blockToeplitz_def a, blockToeplitz_def (a * b), continuousMatrixToLinf_mul]
  exact isCompactOperator_blockToeplitz_comp_sub_mul (continuousMatrixToLinf a) b

/-! ### 4. Block Laurent Operators and the Gohberg--Goldberg--Kaashoek Spectral Theorem -/

private lemma lp_add_smul {μ : Measure UnitAddCircle} (a b : Lp ℂ ∞ μ) (x : Lp ℂ 2 μ) :
    (a + b) • x = a • x + b • x := by
  simp only [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add, add_apply]

private lemma lp_sub_smul {μ : Measure UnitAddCircle} (a b : Lp ℂ ∞ μ) (x : Lp ℂ 2 μ) :
    (a - b) • x = a • x - b • x := by
  have hadd : a • x = (a - b) • x + b • x := by
    conv_lhs => rw [show a = (a - b) + b by abel]
    exact lp_add_smul (a - b) b x
  rw [hadd]; abel

private lemma lp_sum_smul {ι : Type*} {μ : Measure UnitAddCircle} (s : Finset ι)
    (a : ι → Lp ℂ ∞ μ) (x : Lp ℂ 2 μ) :
    (∑ r ∈ s, a r) • x = ∑ r ∈ s, a r • x := by
  induction s using Finset.cons_induction with
  | empty => simp [← Lp.multiplicationOperator_apply]
  | cons i s hi ih => rw [Finset.sum_cons hi, lp_add_smul, ih, Finset.sum_cons hi]

private lemma lp_smul_sum {ι : Type*} {μ : Measure UnitAddCircle} (a : Lp ℂ ∞ μ)
    (s : Finset ι) (x : ι → Lp ℂ 2 μ) :
    a • (∑ r ∈ s, x r) = ∑ r ∈ s, a • x r := by
  simp only [← Lp.multiplicationOperator_apply, map_sum]

private lemma lp_smul_comm {μ : Measure UnitAddCircle} (a : Lp ℂ ∞ μ) (c : ℂ) (x : Lp ℂ 2 μ) :
    a • (c • x) = c • (a • x) := by
  simp only [← Lp.multiplicationOperator_apply, map_smul]

/-- The block Laurent (multiplication) operator `L_f` on `CircleL2VecSpace k` with essentially
bounded `(k × k)` matrix symbol `f : CircleLinfMatrix k`, acting entrywise by
`(L_f g)_i = ∑_j f_{ij} • g_j`. -/
def blockLaurentLinf {k : ℕ} (f : CircleLinfMatrix k) :
    CircleL2VecSpace k →L[ℂ] CircleL2VecSpace k :=
  piLpBlockCLM (Matrix.of fun i j ↦ Lp.multiplicationOperator (f i j))

@[simp] theorem blockLaurentLinf_apply {k : ℕ} (f : CircleLinfMatrix k) (g : CircleL2VecSpace k)
    (i : Fin k) : blockLaurentLinf f g i = ∑ j : Fin k, f i j • g j := by
  unfold blockLaurentLinf
  rw [piLpBlockCLM_apply]
  simp [Lp.multiplicationOperator_apply]

/-- The block Laurent operator `L_f` on `CircleL2VecSpace k` with continuous `(k × k)` matrix
symbol `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)`. -/
def blockLaurent {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    CircleL2VecSpace k →L[ℂ] CircleL2VecSpace k :=
  blockLaurentLinf (continuousMatrixToLinf f)

/-- Definitional unfolding of `Toeplitz.blockLaurent` via `Toeplitz.continuousMatrixToLinf`. -/
theorem blockLaurent_def {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurent f = blockLaurentLinf (continuousMatrixToLinf f) := (rfl)

@[simp] theorem blockLaurent_apply {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (g : CircleL2VecSpace k) (i : Fin k) :
    blockLaurent f g i = ∑ j : Fin k, continuousMatrixToLinf f i j • g j :=
  blockLaurentLinf_apply (continuousMatrixToLinf f) g i

@[simp] theorem blockLaurentLinf_zero {k : ℕ} :
    blockLaurentLinf (0 : CircleLinfMatrix k) = 0 := by
  ext g : 1; refine PiLp.ext fun i ↦ by simp

@[simp] theorem blockLaurentLinf_add {k : ℕ} (f₁ f₂ : CircleLinfMatrix k) :
    blockLaurentLinf (f₁ + f₂) = blockLaurentLinf f₁ + blockLaurentLinf f₂ := by
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  rw [add_apply, show (blockLaurentLinf f₁ g + blockLaurentLinf f₂ g) i =
      blockLaurentLinf f₁ g i + blockLaurentLinf f₂ g i from rfl,
    blockLaurentLinf_apply, blockLaurentLinf_apply, blockLaurentLinf_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ lp_add_smul (f₁ i j) (f₂ i j) (g j)

@[simp] theorem blockLaurentLinf_sub {k : ℕ} (f₁ f₂ : CircleLinfMatrix k) :
    blockLaurentLinf (f₁ - f₂) = blockLaurentLinf f₁ - blockLaurentLinf f₂ := by
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  rw [sub_apply, show (blockLaurentLinf f₁ g - blockLaurentLinf f₂ g) i =
      blockLaurentLinf f₁ g i - blockLaurentLinf f₂ g i from rfl,
    blockLaurentLinf_apply, blockLaurentLinf_apply, blockLaurentLinf_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ lp_sub_smul (f₁ i j) (f₂ i j) (g j)

@[simp] theorem blockLaurentLinf_smul {k : ℕ} (c : ℂ) (f : CircleLinfMatrix k) :
    blockLaurentLinf (c • f) = c • blockLaurentLinf f := by
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  rw [smul_apply, show (c • blockLaurentLinf f g) i = c • (blockLaurentLinf f g i) from rfl,
    blockLaurentLinf_apply, blockLaurentLinf_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul,
    smul_apply, Lp.multiplicationOperator_apply]

/-- A constant `(k × k)` scalar matrix symbol acts on `CircleL2VecSpace k` by entrywise scalar
multiplication. -/
theorem blockLaurentLinf_const {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (g : CircleL2VecSpace k)
    (i : Fin k) :
    blockLaurentLinf
        (Matrix.of fun r s ↦ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (M r s)) g i =
      ∑ j : Fin k, M i j • g j := by
  simp only [blockLaurentLinf_apply, Matrix.of_apply, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_const, smul_apply, ContinuousLinearMap.id_apply]

/-- The identity `L^∞` matrix symbol induces the identity operator on `CircleL2VecSpace k`. -/
@[simp] theorem blockLaurentLinf_one {k : ℕ} :
    blockLaurentLinf (1 : CircleLinfMatrix k) = 1 := by
  have h1 : (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) 1 :=
    Lp.ext_iff.mpr (Lp.coeFn_one.trans (Lp.coeFn_const _ _ _).symm)
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  rw [blockLaurentLinf_apply, one_apply_eq_self, Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, h1, ← Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_const]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · simp

/-- Block Laurent operators multiply according to matrix multiplication of `L^∞` symbols. -/
theorem blockLaurentLinf_mul {k : ℕ} (a b : CircleLinfMatrix k) :
    blockLaurentLinf (a * b) = blockLaurentLinf a ∘L blockLaurentLinf b := by
  ext g : 1; refine PiLp.ext fun i ↦ ?_
  simp only [blockLaurentLinf_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply,
    lp_sum_smul, lp_smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← Lp.multiplicationOperator_apply,
    ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator (a i r)),
    Lp.multiplicationOperator_comp_multiplicationOperator]

/-- The Hilbert-space adjoint of `blockLaurentLinf f` is `blockLaurentLinf` of the pointwise
conjugate-transpose symbol. -/
@[simp] theorem adjoint_blockLaurentLinf {k : ℕ} (f : CircleLinfMatrix k) :
    ContinuousLinearMap.adjoint (blockLaurentLinf f) =
      blockLaurentLinf (Matrix.of fun i j ↦ star (f j i)) := by
  unfold blockLaurentLinf; rw [adjoint_piLpBlockCLM]
  congr 1; exact Matrix.ext fun i j ↦ by simp [Lp.adjoint_multiplicationOperator]

@[simp] theorem blockLaurent_zero {k : ℕ} :
    blockLaurent (0 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 0 := by
  rw [blockLaurent_def, continuousMatrixToLinf_zero, blockLaurentLinf_zero]

@[simp] theorem blockLaurent_add {k : ℕ}
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurent (f₁ + f₂) = blockLaurent f₁ + blockLaurent f₂ := by
  rw [blockLaurent_def, continuousMatrixToLinf_add, blockLaurentLinf_add, ← blockLaurent_def,
    ← blockLaurent_def]

@[simp] theorem blockLaurent_sub {k : ℕ}
    (f₁ f₂ : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurent (f₁ - f₂) = blockLaurent f₁ - blockLaurent f₂ := by
  rw [blockLaurent_def, continuousMatrixToLinf_sub, blockLaurentLinf_sub, ← blockLaurent_def,
    ← blockLaurent_def]

@[simp] theorem blockLaurent_smul {k : ℕ} (c : ℂ)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurent (c • f) = c • blockLaurent f := by
  rw [blockLaurent_def, continuousMatrixToLinf_smul, blockLaurentLinf_smul, ← blockLaurent_def]

/-- A constant continuous matrix symbol acts entrywise by scalar matrix multiplication on
`CircleL2VecSpace k`. -/
theorem blockLaurent_const {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (g : CircleL2VecSpace k)
    (i : Fin k) :
    blockLaurent (ContinuousMap.const UnitAddCircle M) g i = ∑ j : Fin k, M i j • g j := by
  rw [blockLaurent_def, continuousMatrixToLinf_const, blockLaurentLinf_const]

/-- The identity continuous matrix symbol induces `1` on `CircleL2VecSpace k`. -/
@[simp] theorem blockLaurent_one {k : ℕ} :
    blockLaurent (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) = 1 := by
  rw [blockLaurent_def, continuousMatrixToLinf_one, blockLaurentLinf_one]

/-- Block Laurent operators of continuous matrix symbols multiply homomorphically:
`L_{a b} = L_a ∘ L_b`. -/
theorem blockLaurent_mul {k : ℕ} (a b : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    blockLaurent (a * b) = blockLaurent a ∘L blockLaurent b := by
  rw [blockLaurent_def, continuousMatrixToLinf_mul, blockLaurentLinf_mul, ← blockLaurent_def,
    ← blockLaurent_def]

/-- Spectral shift identity `L_{f - μ I} = L_f - μ I` for continuous matrix symbols. -/
theorem blockLaurent_sub_smul {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (μ : ℂ) :
    blockLaurent (f - ContinuousMap.const UnitAddCircle (μ • 1)) =
      blockLaurent f - μ • (1 : CircleL2VecSpace k →L[ℂ] CircleL2VecSpace k) := by
  have hconst : ContinuousMap.const UnitAddCircle (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      μ • (1 : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) := by ext t i j; rfl
  rw [hconst, blockLaurent_sub, blockLaurent_smul, blockLaurent_one]

/-- The Hilbert-space adjoint of `blockLaurent f` is the block Laurent operator of the pointwise
conjugate-transpose symbol. -/
theorem adjoint_blockLaurent {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.adjoint (blockLaurent f) =
      blockLaurent (ContinuousMap.comp ⟨Matrix.conjTranspose, continuous_star⟩ f) := by
  rw [blockLaurent_def, adjoint_blockLaurentLinf, blockLaurent_def,
    continuousMatrixToLinf_conjTranspose]

private def continuousMatrixInv {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (hf : ∀ t : UnitAddCircle, (f t).det ≠ 0) :
    C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) where
  toFun t := (f t)⁻¹
  continuous_toFun := by
    have hdet : Continuous fun t : UnitAddCircle ↦ (f t).det := by
      simp_rw [Matrix.det_apply]
      refine continuous_sum _ fun σ _ ↦ Continuous.smul continuous_const ?_
      exact continuous_prod _ fun i _ ↦ (continuous_apply_apply _ _).comp f.continuous
    have hadj : Continuous fun t : UnitAddCircle ↦ (f t).adjugate := by
      refine continuous_matrix fun i j ↦ ?_
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuous_sum _ fun σ _ ↦ Continuous.smul continuous_const ?_
      refine continuous_prod _ fun r _ ↦ ?_
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply_apply _ _).comp f.continuous
    have hinv : Continuous fun t : UnitAddCircle ↦ ((f t).det)⁻¹ := Continuous.inv₀ hdet hf
    have hsmul : Continuous fun t : UnitAddCircle ↦ ((f t).det)⁻¹ • (f t).adjugate :=
      hinv.smul hadj
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv'] using hsmul

/-- If `det(f(t)) ≠ 0` for every `t ∈ UnitAddCircle`, then `blockLaurent f` is invertible in the
Banach algebra of bounded operators on `CircleL2VecSpace k`. -/
theorem blockLaurent_isUnit_of_det_ne_zero {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ))
    (hf : ∀ t : UnitAddCircle, (f t).det ≠ 0) :
    IsUnit (blockLaurent f) := by
  let g := continuousMatrixInv f hf
  have hfg : f * g = 1 := by
    ext t i j
    change (f t * (f t)⁻¹) i j = (1 : Matrix (Fin k) (Fin k) ℂ) i j
    rw [Matrix.mul_nonsing_inv _ (hf t).isUnit]
  have hgf : g * f = 1 := by
    ext t i j
    change ((f t)⁻¹ * f t) i j = (1 : Matrix (Fin k) (Fin k) ℂ) i j
    rw [Matrix.nonsing_inv_mul _ (hf t).isUnit]
  refine ⟨⟨blockLaurent f, blockLaurent g, ?_, ?_⟩, rfl⟩
  · change blockLaurent f ∘L blockLaurent g = 1; rw [← blockLaurent_mul, hfg, blockLaurent_one]
  · change blockLaurent g ∘L blockLaurent f = 1; rw [← blockLaurent_mul, hgf, blockLaurent_one]

/-- The determinant-zero spectral set `{μ ∈ ℂ | ∃ t ∈ 𝕋, det(f(t) - μ I_k) = 0}` of a continuous
`(k × k)` matrix symbol `f`. -/
def detRange {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) : Set ℂ :=
  {μ : ℂ | ∃ t : UnitAddCircle, (f t - μ • 1).det = 0}

/-- Definitional unfolding of `Toeplitz.detRange`. -/
theorem detRange_def {k : ℕ} (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    detRange f = {μ : ℂ | ∃ t : UnitAddCircle, (f t - μ • 1).det = 0} := (rfl)

@[simp, grind =]
theorem mem_detRange_iff {k : ℕ} {f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)} {μ : ℂ} :
    μ ∈ detRange f ↔ ∃ t : UnitAddCircle, (f t - μ • 1).det = 0 := Iff.rfl

/-! #### Shrinking disjoint circle annuli and Hilbert Weyl-sequence exclusion -/

private lemma not_isFredholm_of_orthonormal_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {u : ℕ → H}
    (hnorm : ∀ n : ℕ, ‖u n‖ = 1) (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0)
    (htend : Tendsto (fun n ↦ ‖T (u n)‖) atTop (𝓝 0)) : ¬ T.IsFredholm := by
  intro hF
  obtain ⟨S, hK, _⟩ := hF.exists_isCompactOperator_comp_sub_one
  let K : H →L[ℂ] H := S.comp T - 1
  have hKcpt : IsCompact (closure (K '' closedBall (0 : H) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  have hu_mem : ∀ n : ℕ, K (u n) ∈ closure (K '' closedBall (0 : H) 1) := fun n ↦
    subset_closure ⟨u n, by simp [mem_closedBall, dist_zero_right, hnorm n], rfl⟩
  obtain ⟨y, _, φ, hφ, hKφ⟩ := hKcpt.tendsto_subseq hu_mem
  have hSTφ : Tendsto (fun n ↦ S (T (u (φ n)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ S.le_opNorm (T (u (φ n)))) ?_
    simpa [mul_zero] using (htend.comp hφ.tendsto_atTop).const_mul ‖S‖
  have huφ : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 (-y)) := by
    have hdiff : Tendsto (fun n ↦ S (T (u (φ n))) - K (u (φ n))) atTop (𝓝 (0 - y)) :=
      hSTφ.sub hKφ
    rw [zero_sub] at hdiff
    refine hdiff.congr fun n ↦ ?_
    simp [K]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp huφ) (1 / 2) (by norm_num)
  have hdist_lt : ‖u (φ N) - u (φ (N + 1))‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (u (φ N)) (u (φ (N + 1)))
        ≤ dist (u (φ N)) (-y) + dist (u (φ (N + 1))) (-y) := dist_triangle_right _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))
      _ = 1 := by norm_num
  have ho : ⟪u (φ N), u (φ (N + 1))⟫_ℂ = 0 := horth (hφ (Nat.lt_succ_self N)).ne
  have hpyth : ‖u (φ N) - u (φ (N + 1))‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm (φ N), hnorm (φ (N + 1)), ho]; norm_num
  nlinarith [norm_nonneg (u (φ N) - u (φ (N + 1)))]

private def circleAnnulus (t₀ : UnitAddCircle) (n : ℕ) : Set UnitAddCircle :=
  ball t₀ ((1 : ℝ) / 2 ^ (n + 2)) \ closedBall t₀ ((1 : ℝ) / 2 ^ (n + 3))

private lemma measurableSet_circleAnnulus (t₀ : UnitAddCircle) (n : ℕ) :
    MeasurableSet (circleAnnulus t₀ n) :=
  measurableSet_ball.diff measurableSet_closedBall

private lemma disjoint_circleAnnulus_of_ne (t₀ : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (circleAnnulus t₀ m) (circleAnnulus t₀ n) := by
  have hlt (a b : ℕ) (hab : a < b) : Disjoint (circleAnnulus t₀ a) (circleAnnulus t₀ b) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hle : (1 : ℝ) / 2 ^ (b + 2) ≤ (1 : ℝ) / 2 ^ (a + 3) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact hxa.2 (mem_closedBall.mpr (hxb.1.le.trans hle))
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt m n h
  · exact absurd rfl hmn
  · exact (hlt n m h).symm

private lemma haarAddCircle_circleAnnulus (t₀ : UnitAddCircle) (n : ℕ) :
    AddCircle.haarAddCircle (T := 1) (circleAnnulus t₀ n) =
      ENNReal.ofReal ((1 : ℝ) / 2 ^ (n + 2)) := by
  have hvol : AddCircle.haarAddCircle (T := 1) = (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [hvol, circleAnnulus]
  let r₁ : ℝ := (1 : ℝ) / 2 ^ (n + 2)
  let r₂ : ℝ := (1 : ℝ) / 2 ^ (n + 3)
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂₁ : r₂ < r₁ :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hr₁_le : 2 * r₁ ≤ 1 := by
    dsimp [r₁]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hr₂_le : 2 * r₂ ≤ 1 := by linarith
  rw [measure_sdiff (closedBall_subset_ball hr₂₁) measurableSet_closedBall.nullMeasurableSet
      (measure_ne_top _ _),
    measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall,
    AddCircle.volume_closedBall, min_eq_right hr₁_le, min_eq_right hr₂_le,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; dsimp [r₁, r₂]; rw [pow_succ (2 : ℝ) (n + 2)]; ring

private lemma measureReal_circleAnnulus_pos (t₀ : UnitAddCircle) (n : ℕ) :
    0 < (AddCircle.haarAddCircle (T := 1)).real (circleAnnulus t₀ n) := by
  rw [Measure.real, haarAddCircle_circleAnnulus, ENNReal.toReal_ofReal (by positivity)]; positivity

private def circleWavePacket (t₀ : UnitAddCircle) (n : ℕ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  indicatorConstLp 2 (measurableSet_circleAnnulus t₀ n)
    (measure_ne_top (AddCircle.haarAddCircle (T := 1)) _)
    (((Real.sqrt ((AddCircle.haarAddCircle (T := 1)).real (circleAnnulus t₀ n)))⁻¹ : ℝ) : ℂ)

private lemma norm_circleWavePacket (t₀ : UnitAddCircle) (n : ℕ) :
    ‖circleWavePacket t₀ n‖ = 1 := by
  have hpos := measureReal_circleAnnulus_pos t₀ n
  have hsqrt_pos : 0 < Real.sqrt ((AddCircle.haarAddCircle (T := 1)).real (circleAnnulus t₀ n)) :=
    Real.sqrt_pos.mpr hpos
  rw [circleWavePacket, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  rw [abs_of_pos (inv_pos.mpr hsqrt_pos)]
  exact inv_mul_cancel₀ hsqrt_pos.ne'

private def circleIndTop (t₀ : UnitAddCircle) (n : ℕ) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  indicatorConstLp ∞ (measurableSet_circleAnnulus t₀ n)
    (measure_ne_top (AddCircle.haarAddCircle (T := 1)) _) (1 : ℂ)

private lemma circleIndTop_smul_wavePacket (t₀ : UnitAddCircle) (n : ℕ) :
    circleIndTop t₀ n • circleWavePacket t₀ n = circleWavePacket t₀ n := by
  rw [← Lp.multiplicationOperator_apply, Lp.ext_iff]
  have h1 : ⇑(circleIndTop t₀ n) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (circleAnnulus t₀ n).indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
  have h2 : ⇑(circleWavePacket t₀ n) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (circleAnnulus t₀ n).indicator fun _ ↦
        (((Real.sqrt ((AddCircle.haarAddCircle (T := 1)).real
          (circleAnnulus t₀ n)))⁻¹ : ℝ) : ℂ) := indicatorConstLp_coeFn
  filter_upwards [Lp.multiplicationOperator_ae (circleIndTop t₀ n) (circleWavePacket t₀ n),
    h1, h2] with x hmul hx1 hx2
  rw [hmul, hx1, hx2]
  by_cases hx : x ∈ circleAnnulus t₀ n <;> simp [hx]

private lemma star_circleIndTop_mul_of_ne (t₀ : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    star (circleIndTop t₀ m) * circleIndTop t₀ n = 0 := by
  have hdisj := disjoint_circleAnnulus_of_ne t₀ hmn
  rw [Lp.ext_iff]
  have hm_ae : ⇑(circleIndTop t₀ m) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (circleAnnulus t₀ m).indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
  have hn_ae : ⇑(circleIndTop t₀ n) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (circleAnnulus t₀ n).indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_mul (star (circleIndTop t₀ m)) (circleIndTop t₀ n),
    Lp.coeFn_star (circleIndTop t₀ m), hm_ae, hn_ae,
    Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with x hmul hstar hm hn h0
  rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hm, hn, h0, Pi.zero_apply]
  by_cases hxm : x ∈ circleAnnulus t₀ m
  · simp [Disjoint.notMem_of_mem_left hdisj hxm]
  · simp [hxm]

private lemma inner_circleWavePacket_of_ne (t₀ : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    ⟪circleWavePacket t₀ m, circleWavePacket t₀ n⟫_ℂ = 0 := by
  rw [← circleIndTop_smul_wavePacket t₀ m, ← circleIndTop_smul_wavePacket t₀ n,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator,
    ← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    star_circleIndTop_mul_of_ne t₀ hmn, Lp.multiplicationOperator_zero, zero_apply,
    inner_zero_right]

private lemma tendsto_toLp_smul_circleWavePacket (t₀ : UnitAddCircle)
    (g : C(UnitAddCircle, ℂ)) (hg0 : g t₀ = 0) :
    Tendsto (fun n : ℕ ↦
      ‖ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g •
        circleWavePacket t₀ n‖) atTop (𝓝 0) := by
  let μ := AddCircle.haarAddCircle (T := 1)
  let G := ContinuousMap.toLp ∞ μ ℂ g
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2) (half_pos hε)
  have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 ^ (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 2))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hrad : (1 : ℝ) / 2 ^ (n + 2) < δ := by
    have := hN n hn; rwa [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at this
  have hind_ae : ⇑(circleIndTop t₀ n) =ᵐ[μ] (circleAnnulus t₀ n).indicator fun _ ↦ (1 : ℂ) :=
    indicatorConstLp_coeFn
  have hbound : ‖G * circleIndTop t₀ n‖ ≤ ε / 2 := by
    refine Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_
    filter_upwards [Lp.coeFn_mul G (circleIndTop t₀ n),
      ContinuousMap.coeFn_toLp (μ := μ) (𝕜 := ℂ) (p := ∞) g, hind_ae] with x hmul hg_ae hind
    rw [hmul, Pi.mul_apply, hg_ae, hind]
    by_cases hx : x ∈ circleAnnulus t₀ n
    · rw [Set.indicator_of_mem hx, mul_one]
      have hgx := hgδ (hx.1.trans hrad)
      rw [hg0, dist_zero_right] at hgx; exact hgx.le
    · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]; exact (half_pos hε).le
  have hsmul : G • circleWavePacket t₀ n = (G * circleIndTop t₀ n) • circleWavePacket t₀ n := by
    conv_lhs => rw [← circleIndTop_smul_wavePacket t₀ n]
    simp only [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_comp_multiplicationOperator]
  calc ‖G • circleWavePacket t₀ n‖
      = ‖Lp.multiplicationOperator (G * circleIndTop t₀ n) (circleWavePacket t₀ n)‖ := by
          rw [Lp.multiplicationOperator_apply, ← hsmul]
    _ ≤ ‖G * circleIndTop t₀ n‖ * ‖circleWavePacket t₀ n‖ :=
          Lp.norm_multiplicationOperator_apply_le _ _
    _ = ‖G * circleIndTop t₀ n‖ := by rw [norm_circleWavePacket, mul_one]
    _ ≤ ε / 2 := hbound
    _ < ε := half_lt_self hε

private lemma tendsto_sum_zero {α M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a s ha ih =>
    have h : Tendsto (fun n ↦ f a n + ∑ i ∈ s, f i n) l (𝓝 (0 + 0)) :=
      (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    rw [add_zero] at h
    exact h.congr fun n ↦ (Finset.sum_cons ha).symm

/-- **Fredholmness criterion for block Laurent operators** (Gohberg--Goldberg--Kaashoek, Ch. XXIII):
for a continuous `(k × k)` matrix symbol `f` on `UnitAddCircle`, `blockLaurent f` is Fredholm on
`CircleL2VecSpace k` if and only if `det(f(t)) ≠ 0` for every `t ∈ UnitAddCircle`. -/
theorem isFredholm_blockLaurent_iff {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    (blockLaurent f).IsFredholm ↔ ∀ t : UnitAddCircle, (f t).det ≠ 0 := by
  refine ⟨fun hF t₀ ht₀ ↦ ?_,
    fun hdet ↦ (blockLaurent_isUnit_of_det_ne_zero f hdet).isWeyl.isFredholm⟩
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht₀
  let w : PiLp 2 (fun _ : Fin k ↦ ℂ) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let ξ : PiLp 2 (fun _ : Fin k ↦ ℂ) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have hξ_ker : ∀ i : Fin k, ∑ j : Fin k, f t₀ i j * ξ j = 0 := fun i ↦ by
    have hi : ∑ j : Fin k, f t₀ i j * v j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv_ker i
    calc ∑ j : Fin k, f t₀ i j * (((‖w‖⁻¹ : ℝ) : ℂ) * v j)
        = ((‖w‖⁻¹ : ℝ) : ℂ) * ∑ j : Fin k, f t₀ i j * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hi, mul_zero]
  let u : ℕ → CircleL2VecSpace k := fun n ↦
    WithLp.toLp 2 fun j : Fin k ↦ ξ j • circleWavePacket t₀ n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    have hsq : ‖u n‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖ξ j • circleWavePacket t₀ n‖ ^ 2 = ‖ξ j‖ ^ 2
      rw [norm_smul, norm_circleWavePacket, mul_one]
    nlinarith [norm_nonneg (u n), hξ_norm]
  have hu_orth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0 := fun m n hmn ↦ by
    change ⟪u m, u n⟫_ℂ = 0
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    change ⟪ξ j • circleWavePacket t₀ m, ξ j • circleWavePacket t₀ n⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, inner_circleWavePacket_of_ne t₀ hmn, mul_zero, mul_zero]
  have hu_tend : Tendsto (fun n : ℕ ↦ ‖blockLaurent f (u n)‖) atTop (𝓝 0) := by
    let μ := AddCircle.haarAddCircle (T := 1)
    have hcoord : ∀ i : Fin k,
        Tendsto (fun n : ℕ ↦ blockLaurent f (u n) i) atTop (𝓝 0) := fun i ↦ by
      let δf (j : Fin k) : C(UnitAddCircle, ℂ) :=
        ContinuousMap.comp (circleEntryMap i j) f - ContinuousMap.const UnitAddCircle (f t₀ i j)
      have hδf_eq (n : ℕ) : blockLaurent f (u n) i =
          ∑ j : Fin k, ξ j • (ContinuousMap.toLp ∞ μ ℂ (δf j) • circleWavePacket t₀ n) := by
        rw [blockLaurent_apply]
        have hzero : ∑ j : Fin k, Lp.const ∞ μ (f t₀ i j) • (ξ j • circleWavePacket t₀ n) = 0 := by
          have hrw : ∀ j : Fin k, Lp.const ∞ μ (f t₀ i j) • (ξ j • circleWavePacket t₀ n) =
              (f t₀ i j * ξ j) • circleWavePacket t₀ n := fun j ↦ by
            rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_const,
              smul_apply, ContinuousLinearMap.id_apply, mul_smul]
          simp_rw [hrw, ← Finset.sum_smul, hξ_ker i, zero_smul]
        calc ∑ j : Fin k, continuousMatrixToLinf f i j • (ξ j • circleWavePacket t₀ n)
            = ∑ j : Fin k, continuousMatrixToLinf f i j • (ξ j • circleWavePacket t₀ n) -
                ∑ j : Fin k, Lp.const ∞ μ (f t₀ i j) • (ξ j • circleWavePacket t₀ n) := by
                  rw [hzero, sub_zero]
          _ = ∑ j : Fin k, (continuousMatrixToLinf f i j - Lp.const ∞ μ (f t₀ i j)) •
                (ξ j • circleWavePacket t₀ n) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun j _ ↦ (lp_sub_smul _ _ _).symm
          _ = ∑ j : Fin k, ξ j • (ContinuousMap.toLp ∞ μ ℂ (δf j) • circleWavePacket t₀ n) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have htoLp : ContinuousMap.toLp ∞ μ ℂ (δf j) =
                      continuousMatrixToLinf f i j - Lp.const ∞ μ (f t₀ i j) := by
                    rw [map_sub, continuousMatrixToLinf_apply]; rfl
                  exact (lp_smul_comm _ _ _).trans
                    (congrArg (ξ j • ·) (congrArg (· • circleWavePacket t₀ n) htoLp.symm))
      simp_rw [hδf_eq]
      exact tendsto_sum_zero Finset.univ fun j _ ↦ by
        have h0 : Tendsto (fun n : ℕ ↦
            ContinuousMap.toLp ∞ μ ℂ (δf j) • circleWavePacket t₀ n) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr
            (tendsto_toLp_smul_circleWavePacket t₀ (δf j)
              (by change f t₀ i j - f t₀ i j = 0; exact sub_self _))
        simpa using h0.const_smul (ξ j)
    have hpi : Tendsto (fun n : ℕ ↦ blockLaurent f (u n)) atTop (𝓝 0) := by
      have hcont := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k ↦ Lp ℂ 2 μ)).symm.continuous
      have h0 := (hcont.tendsto 0).comp (tendsto_pi_nhds.mpr hcoord)
      rw [map_zero] at h0
      exact h0.congr fun n ↦ rfl
    exact tendsto_zero_iff_norm_tendsto_zero.mp hpi
  exact not_isFredholm_of_orthonormal_tendsto_zero hu_norm hu_orth hu_tend hF

/-- **Essential spectrum of a block Laurent operator** (Gohberg--Goldberg--Kaashoek, Ch. XXIII,
Cor. 2.5): the Fredholm essential spectrum of `blockLaurent f` equals `detRange f`. -/
theorem essentialSpectrum_blockLaurent_eq_detRange {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (blockLaurent f) = detRange f := by
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ← blockLaurent_sub_smul,
    isFredholm_blockLaurent_iff, mem_detRange_iff]
  push Not; rfl

/-- **Full spectrum of a block Laurent operator** (Gohberg--Goldberg--Kaashoek, Ch. XXIII,
Cor. 2.5): the spectrum of `blockLaurent f` equals `detRange f`. -/
theorem spectrum_blockLaurent_eq_detRange {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) :
    spectrum ℂ (blockLaurent f) = detRange f := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · by_contra hnot
    rw [mem_detRange_iff] at hnot; push Not at hnot
    have hu : IsUnit (blockLaurent f - μ • 1) := by
      rw [← blockLaurent_sub_smul]; exact blockLaurent_isUnit_of_det_ne_zero _ hnot
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    have heq : μ • (1 : CircleL2VecSpace k →L[ℂ] CircleL2VecSpace k) - blockLaurent f =
        -(blockLaurent f - μ • 1) := by abel
    exact hμ (heq ▸ hu.neg)
  · rw [← essentialSpectrum_blockLaurent_eq_detRange]
    exact ContinuousLinearMap.essentialSpectrum_subset_spectrum (blockLaurent f)

/-! ### 5. Interleaving Hilbert-Space Sequence Equivalences (`ℓ²(ℕ)` and `ℓ²(ℤ)`) -/

private def piLpHilbertBasis {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {k : ℕ} (e : Fin k × ι ≃ κ) :
    HilbertBasis κ ℂ (PiLp 2 (fun _ : Fin k ↦ H)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n ↦ PiLp.single 2 (e.symm n).1 (b (e.symm n).2))
    (by
      classical
      rw [orthonormal_iff_ite]; intro m n; rw [PiLp.inner_apply]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (e.symm m).1]
        · simp [b.orthonormal.1]
        · intro r _ hr; simp [Ne.symm hr]
        · simp
      · simp only [hmn, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrm : r = (e.symm m).1
        · by_cases hrn : r = (e.symm n).1
          · have h2 : (e.symm m).2 ≠ (e.symm n).2 := fun h2 ↦
              hmn (e.symm.injective (Prod.ext (hrm.symm.trans hrn) h2))
            subst hrm; simp [← hrn, b.orthonormal.2 h2]
          · simp [Ne.symm hrn]
        · simp [Ne.symm hrm])
    (by
      rw [Submodule.eq_bot_iff]; intro g hg
      refine PiLp.ext fun r ↦ ?_
      change g r = 0
      refine b.repr.injective ?_
      rw [map_zero]
      refine lp.ext (funext fun i ↦ ?_)
      change (b.repr (g r)) i = 0
      rw [HilbertBasis.repr_apply_apply]
      have hmem : PiLp.single (β := fun _ : Fin k ↦ H) 2 r (b i) ∈ Submodule.span ℂ
          (Set.range fun n : κ ↦
            PiLp.single (β := fun _ : Fin k ↦ H) 2 (e.symm n).1 (b (e.symm n).2)) :=
        Submodule.subset_span ⟨e (r, i), by simp⟩
      have h0 := (Submodule.mem_orthogonal _ g).mp hg _ hmem
      rw [PiLp.inner_apply, Finset.sum_eq_single r] at h0
      · simpa using h0
      · intro s _ hsr; simp [Ne.symm hsr]
      · simp)

private lemma piLpHilbertBasis_repr_apply {H ι κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {k : ℕ}
    (e : Fin k × ι ≃ κ) (g : PiLp 2 (fun _ : Fin k ↦ H)) (n : κ) :
    (piLpHilbertBasis b e).repr g n = b.repr (g (e.symm n).1) (e.symm n).2 := by
  rw [HilbertBasis.repr_apply_apply, piLpHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot,
    PiLp.inner_apply, Finset.sum_eq_single (e.symm n).1]
  · simp [HilbertBasis.repr_apply_apply]
  · intro r _ hr; simp [Ne.symm hr]
  · simp

private lemma repr_piLpHilbertBasis_repr_symm {H ι κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {k : ℕ}
    (e : Fin k × ι ≃ κ) (x : lp (fun _ : κ ↦ ℂ) 2) (r : Fin k) (i : ι) :
    b.repr (((piLpHilbertBasis b e).repr.symm x) r) i = x (e (r, i)) := by
  simpa using (piLpHilbertBasis_repr_apply b e ((piLpHilbertBasis b e).repr.symm x) (e (r, i))).symm

private def finProdNatEquiv {k : ℕ} (hk : 0 < k) : Fin k × ℕ ≃ ℕ where
  toFun p := p.2 * k + p.1.val
  invFun n := (⟨n % k, Nat.mod_lt n hk⟩, n / k)
  left_inv := fun ⟨⟨r, hr⟩, m⟩ ↦ by
    have hmod : (m * k + r) % k = r := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (m * k + r) / k = m := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
    exact Prod.ext (Fin.ext hmod) hdiv
  right_inv n := by simpa [mul_comm] using Nat.div_add_mod n k

private def finProdIntEquiv {k : ℕ} (hk : 0 < k) : Fin k × ℤ ≃ ℤ where
  toFun p := p.2 * (k : ℤ) + (p.1.val : ℤ)
  invFun n :=
    (⟨(n.emod (k : ℤ)).toNat, by
        have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
        have := Int.emod_nonneg n hkZ.ne'
        have := Int.emod_lt_of_pos n hkZ
        change (n % (k : ℤ)).toNat < k
        omega⟩,
      n.ediv (k : ℤ))
  left_inv := fun ⟨⟨r, hr⟩, m⟩ ↦ by
    have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    have hrk : (r : ℤ) < (k : ℤ) := Nat.cast_lt.mpr hr
    refine Prod.ext (Fin.ext ?_) ?_
    · change ((m * (k : ℤ) + (r : ℤ)) % (k : ℤ)).toNat = r
      rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrk, Int.toNat_natCast]
    · change (m * (k : ℤ) + (r : ℤ)) / (k : ℤ) = m
      rw [Int.add_comm, Int.add_mul_ediv_right _ _ hkZ.ne', Int.ediv_eq_zero_of_lt hr0 hrk,
        zero_add]
  right_inv n := by
    change (n / (k : ℤ)) * (k : ℤ) + (((n % (k : ℤ)).toNat : ℕ) : ℤ) = n
    have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    have h0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hkZ.ne'
    rw [Int.toNat_of_nonneg h0, Int.ediv_mul_add_emod]

/-- Interleaving unitary equivalence `H²(𝕋, ℂᵏ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` for `0 < k`, sending `g` to the
sequence `n ↦ (g_{n mod k})^(n / k)` in the Hardy basis. -/
def hardyVecEquivLp {k : ℕ} (hk : 0 < k) :
    HardyVecSpace k ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (piLpHilbertBasis TauCeti.hardyBasis (finProdNatEquiv hk)).repr

@[simp] theorem hardyVecEquivLp_apply {k : ℕ} (hk : 0 < k) (g : HardyVecSpace k) (n : ℕ) :
    hardyVecEquivLp hk g n = TauCeti.hardyBasis.repr (g ⟨n % k, Nat.mod_lt n hk⟩) (n / k) :=
  piLpHilbertBasis_repr_apply TauCeti.hardyBasis (finProdNatEquiv hk) g n

@[simp] theorem hardyVecEquivLp_symm_apply {k : ℕ} (hk : 0 < k)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (r : Fin k) (m : ℕ) :
    TauCeti.hardyBasis.repr ((hardyVecEquivLp hk).symm x r) m = x (m * k + r.val) :=
  repr_piLpHilbertBasis_repr_symm TauCeti.hardyBasis (finProdNatEquiv hk) x r m

/-- Interleaving unitary equivalence `L²(𝕋, ℂᵏ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)` for `0 < k`, sending `g` to the
bilateral sequence `n ↦ (g_{n mod k})^(n / k)` in the circle Fourier basis. -/
def circleL2VecEquivLp {k : ℕ} (hk : 0 < k) :
    CircleL2VecSpace k ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (piLpHilbertBasis (AddCircle.fourierBasis (T := 1)) (finProdIntEquiv hk)).repr

@[simp] theorem circleL2VecEquivLp_apply {k : ℕ} (hk : 0 < k) (g : CircleL2VecSpace k) (n : ℤ) :
    circleL2VecEquivLp hk g n =
      (AddCircle.fourierBasis (T := 1)).repr
        (g ⟨(n.emod (k : ℤ)).toNat, by
            have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
            have := Int.emod_nonneg n hkZ.ne'
            have := Int.emod_lt_of_pos n hkZ
            change (n % (k : ℤ)).toNat < k
            omega⟩)
        (n.ediv (k : ℤ)) :=
  piLpHilbertBasis_repr_apply (AddCircle.fourierBasis (T := 1)) (finProdIntEquiv hk) g n

@[simp] theorem circleL2VecEquivLp_symm_apply {k : ℕ} (hk : 0 < k)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (r : Fin k) (m : ℤ) :
    (AddCircle.fourierBasis (T := 1)).repr ((circleL2VecEquivLp hk).symm x r) m =
      x (m * (k : ℤ) + (r.val : ℤ)) :=
  repr_piLpHilbertBasis_repr_symm (AddCircle.fourierBasis (T := 1)) (finProdIntEquiv hk) x r m

/-! ### 6. Unitary Conjugation Invariance of Fredholmness, Index, and Spectra -/

section UnitaryConjugation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves Fredholmness. -/
theorem isFredholm_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).IsFredholm ↔ T.IsFredholm := by
  let eL : E ≃L[𝕜] F := e.toContinuousLinearEquiv
  change ((eL : E →L[𝕜] F) ∘L T ∘L (eL.symm : F →L[𝕜] E)).IsFredholm ↔ T.IsFredholm
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv eL.symm).equiv_comp eL⟩
  have hT : T = (eL.symm : F →L[𝕜] E) ∘L
      ((eL : E →L[𝕜] F) ∘L T ∘L (eL.symm : F →L[𝕜] E)) ∘L (eL : E →L[𝕜] F) := by ext x; simp
  exact hT ▸ (h.comp_equiv eL).equiv_comp eL.symm

/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves the Fredholm
index. -/
theorem index_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).index = T.index := by
  let eL : E ≃L[𝕜] F := e.toContinuousLinearEquiv
  change (((eL : E →L[𝕜] F).comp T).comp (eL.symm : F →L[𝕜] E)).index = T.index
  rw [ContinuousLinearMap.index_comp_equiv _ eL.symm, ContinuousLinearMap.index_equiv_comp _ eL]

private lemma isUnit_conj_linearIsometryEquiv_imp (e : E ≃ₗᵢ[𝕜] F) {A : E →L[𝕜] E}
    (hA : IsUnit A) : IsUnit ((e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E)) := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨⟨(e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E),
    (e : E →L[𝕜] F) ∘L u.inv ∘L (e.symm : F →L[𝕜] E), ?_, ?_⟩, rfl⟩
  · ext y; have h := DFunLike.congr_fun u.val_inv (e.symm y); rw [hu] at h; simpa using congrArg e h
  · ext y; have h := DFunLike.congr_fun u.inv_val (e.symm y); rw [hu] at h; simpa using congrArg e h

/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves its spectrum. -/
theorem spectrum_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) = spectrum 𝕜 T := by
  have hsub (μ : 𝕜) :
      algebraMap 𝕜 (F →L[𝕜] F) μ - ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
        (e : E →L[𝕜] F) ∘L (algebraMap 𝕜 (E →L[𝕜] E) μ - T) ∘L (e.symm : F →L[𝕜] E) := by
    ext y; simp [Algebra.algebraMap_eq_smul_one]
  ext μ; rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, hsub μ]
  refine ⟨fun h ↦ ?_, isUnit_conj_linearIsometryEquiv_imp e⟩
  have hback : algebraMap 𝕜 (E →L[𝕜] E) μ - T =
      (e.symm : F →L[𝕜] E) ∘L
        ((e : E →L[𝕜] F) ∘L (algebraMap 𝕜 (E →L[𝕜] E) μ - T) ∘L (e.symm : F →L[𝕜] E)) ∘L
        (e : E →L[𝕜] F) := by ext x; simp
  exact hback ▸ isUnit_conj_linearIsometryEquiv_imp e.symm h

/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves its Fredholm
essential spectrum. -/
theorem essentialSpectrum_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    ContinuousLinearMap.essentialSpectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      ContinuousLinearMap.essentialSpectrum 𝕜 T := by
  have hsub (μ : 𝕜) :
      ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) - μ • (1 : F →L[𝕜] F) =
        (e : E →L[𝕜] F) ∘L (T - μ • (1 : E →L[𝕜] E)) ∘L (e.symm : F →L[𝕜] E) := by ext y; simp
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_iff_not, hsub μ]
  exact isFredholm_conj_linearIsometryEquiv e (T - μ • (1 : E →L[𝕜] E))

end UnitaryConjugation

end Toeplitz
end
