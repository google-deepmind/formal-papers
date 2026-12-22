module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Finite-Dimensional Quantum Observables and Quantum Channels

This module develops finite-dimensional quantum observables (positive operator-valued measures,
sharp projection-valued measures, rank-one sharp observables, and joint-measurement compatibility),
completely positive linear maps, Choi matrices, Kraus decompositions, Stinespring isometric
dilations, quantum channels (completely positive trace-preserving maps), the channel concatenation
preorder and equivalence relation, and completely depolarizing channels on `Matrix n n ℂ`.

## Main declarations

- `QuantumInformation.IsPOVM`, `QuantumInformation.IsSharpObservable`,
  `QuantumInformation.IsRankOneSharpObservable`, `QuantumInformation.AreJointlyMeasurable`,
  `QuantumInformation.areJointlyMeasurable_iff_commute_of_isSharpObservable`,
  `QuantumInformation.exists_compatible_povm_not_commute`.
- `QuantumInformation.blockLift`, `QuantumInformation.choiMatrix`,
  `QuantumInformation.IsCPMap`,
  `QuantumInformation.isCPMap_iff_choiMatrix_posSemidef`,
  `QuantumInformation.isCPMap_iff_exists_kraus`.
- `QuantumInformation.IsQuantumChannel`, `QuantumInformation.IsQuantumChannel.exists_kraus`,
  `QuantumInformation.IsQuantumChannel.exists_isometry_partialTraceRight`,
  `QuantumInformation.ChannelPreorder`, `QuantumInformation.ChannelEquiv`,
  `QuantumInformation.channelEquivClass`, `QuantumInformation.depolarizingChannel`,
  `QuantumInformation.isQuantumChannel_depolarizingChannel`.

## References

* Arindam Mitra, Gautam Sharma, Sibasish Ghosh, *Information leak and incompatibility of
  physical context: A modified approach*, arXiv:2102.07732 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace QuantumInformation

/-! ### Private Matrix Positivity and Functional-Calculus Helpers -/

section MatrixHelpers

private lemma trace_mul_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  have hcfc : cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) B = A * B := by
    rw [cfc_id' ℝ A hA.1.isSelfAdjoint, cfc_id' ℝ B hB.1.isSelfAdjoint]
  have htr := hA.1.re_trace_cfc_mul_cfc hB.1 (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)
  rw [hcfc] at htr
  change 0 ≤ RCLike.re (A * B).trace
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

private lemma posSemidef_mul_eq_zero_of_mul_mul_conjTranspose_eq_zero {n m : Type*}
    [Fintype n] [Finite m] {P : Matrix m n ℂ} {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (h0 : P * M * Pᴴ = 0) :
    P * M = 0 := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have hMP : M * Pᴴ = 0 := by
    ext i j
    have hvec : (M * Pᴴ) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      apply hM.dotProduct_mulVec_zero_iff.mp
      have hdot : star (Pᴴ *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (Pᴴ *ᵥ Pi.single j 1) =
          star (Pi.single j (1 : ℂ)) ⬝ᵥ (P * M * Pᴴ) *ᵥ Pi.single j 1 := by
        calc star (Pᴴ *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (Pᴴ *ᵥ Pi.single j 1)
            = (star (Pi.single j (1 : ℂ)) ᵥ* Pᴴᴴ) ⬝ᵥ M *ᵥ (Pᴴ *ᵥ Pi.single j 1) := by
              rw [Matrix.star_mulVec]
          _ = (star (Pi.single j (1 : ℂ)) ᵥ* P) ⬝ᵥ M *ᵥ (Pᴴ *ᵥ Pi.single j 1) := by
              rw [conjTranspose_conjTranspose]
          _ = star (Pi.single j (1 : ℂ)) ⬝ᵥ (P * M * Pᴴ) *ᵥ Pi.single j 1 := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
      rw [hdot, h0, Matrix.zero_mulVec, dotProduct_zero]
    have hi := congrFun hvec i
    simpa [Matrix.mulVec_apply, Pi.single_apply] using hi
  have hconj := congrArg conjTranspose hMP
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hM.isHermitian.eq,
    conjTranspose_zero] using hconj

private lemma posSemidef_eq_zero_of_neg_posSemidef {n : Type*} [Finite n] {M : Matrix n n ℂ}
    (h1 : M.PosSemidef) (h2 : (-M).PosSemidef) : M = 0 := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  apply h1.re_trace_eq_zero_iff.mp
  have hle1 : 0 ≤ RCLike.re M.trace := by
    rw [h1.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using h1.eigenvalues_nonneg i
  have hle2 : 0 ≤ RCLike.re (-M).trace := by
    rw [h2.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using h2.eigenvalues_nonneg i
  rw [Matrix.trace_neg, map_neg, neg_nonneg] at hle2
  linarith

private lemma matrix_eq_of_trace_mul_eq {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (h : ∀ ρ : Matrix n n ℂ, (ρ * A).trace = (ρ * B).trace) : A = B := by
  classical
  ext i j
  have hij := h (Matrix.single j i 1)
  have hsingle (M : Matrix n n ℂ) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [ha.symm]) (by simp)]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp
  rwa [hsingle A, hsingle B] at hij

private lemma cfc_sqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} : (cfc Real.sqrt M).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]
  exact cfc_predicate Real.sqrt M

private lemma cfc_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    cfc Real.sqrt M * cfc Real.sqrt M = M := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ M) := M.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt M hcont hcont]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) M = cfc (fun x : ℝ ↦ x) M := by
    refine cfc_congr fun x hx ↦ ?_
    have hspec : spectrum ℝ M ⊆ Set.Ici 0 :=
      spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hM)
    exact Real.mul_self_sqrt (hspec hx)
  rw [hcongr, cfc_id' ℝ M hM.1.isSelfAdjoint]

end MatrixHelpers

/-! ### Quantum Observables, Sharp PVMs, Rank-One PVMs, and Compatibility -/

section Observables

section BasicPOVM

variable {Ω Ω₁ Ω₂ n : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- A quantum observable (positive operator-valued measure, POVM) on a finite-dimensional Hilbert
space with basis `n` and finite outcome set `Ω` is a family `A : Ω → Matrix n n ℂ` of positive
semidefinite matrices summing to the identity matrix `1`. -/
def IsPOVM [DecidableEq n] (A : Ω → Matrix n n ℂ) : Prop :=
  (∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1

theorem isPOVM_def [DecidableEq n] (A : Ω → Matrix n n ℂ) :
    IsPOVM A = ((∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1) := by rfl

@[simp, grind =]
theorem isPOVM_iff [DecidableEq n] {A : Ω → Matrix n n ℂ} :
    IsPOVM A ↔ (∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1 := by rfl

theorem IsPOVM.posSemidef [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    (x : Ω) : (A x).PosSemidef := hA.1 x

theorem IsPOVM.isHermitian [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    (x : Ω) : (A x).IsHermitian := (hA.1 x).isHermitian

theorem IsPOVM.sum_eq_one [DecidableEq n] {A : Ω → Matrix n n ℂ} (hA : IsPOVM A) :
    ∑ x, A x = 1 := hA.2

/-- A sharp observable (projection-valued measure, PVM) is a POVM whose effects `A x` are
idempotent (`A x * A x = A x`). -/
def IsSharpObservable [Fintype n] [DecidableEq n] (A : Ω → Matrix n n ℂ) : Prop :=
  IsPOVM A ∧ ∀ x, A x * A x = A x

theorem isSharpObservable_def [Fintype n] [DecidableEq n] (A : Ω → Matrix n n ℂ) :
    IsSharpObservable A = (IsPOVM A ∧ ∀ x, A x * A x = A x) := by rfl

@[simp, grind =]
theorem isSharpObservable_iff [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ} :
    IsSharpObservable A ↔ IsPOVM A ∧ ∀ x, A x * A x = A x := by rfl

theorem IsSharpObservable.isPOVM [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) : IsPOVM A := hA.1

theorem IsSharpObservable.mul_self [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) (x : Ω) :
    A x * A x = A x := hA.2 x

theorem IsSharpObservable.conjTranspose_eq [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A) (x : Ω) : (A x)ᴴ = A x :=
  (hA.isPOVM.isHermitian x).eq

/-- A rank-one sharp observable is a sharp observable whose projectors `A x` are rank-one
orthogonal projections `vecMulVec v (star v)` of unit vectors `v` (`star v ⬝ᵥ v = 1`). -/
def IsRankOneSharpObservable [Fintype n] [DecidableEq n] (A : Ω → Matrix n n ℂ) : Prop :=
  IsSharpObservable A ∧ ∀ x, ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ A x = vecMulVec v (star v)

theorem isRankOneSharpObservable_def [Fintype n] [DecidableEq n] (A : Ω → Matrix n n ℂ) :
    IsRankOneSharpObservable A =
      (IsSharpObservable A ∧ ∀ x, ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ A x = vecMulVec v (star v)) := by
  rfl

@[simp, grind =]
theorem isRankOneSharpObservable_iff [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ} :
    IsRankOneSharpObservable A ↔
      IsSharpObservable A ∧ ∀ x, ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ A x = vecMulVec v (star v) := by
  rfl

theorem IsRankOneSharpObservable.isSharpObservable [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : IsRankOneSharpObservable A) : IsSharpObservable A := hA.1

/-- Two observables `A : Ω₁ → Matrix n n ℂ` and `B : Ω₂ → Matrix n n ℂ` are compatible (jointly
measurable) if there exists a joint POVM `G : Ω₁ × Ω₂ → Matrix n n ℂ` whose marginals are `A`
and `B`. -/
def AreJointlyMeasurable [DecidableEq n]
    (A : Ω₁ → Matrix n n ℂ) (B : Ω₂ → Matrix n n ℂ) : Prop :=
  ∃ G : Ω₁ × Ω₂ → Matrix n n ℂ,
    IsPOVM G ∧ (∀ x, A x = ∑ y, G (x, y)) ∧ (∀ y, B y = ∑ x, G (x, y))

theorem areJointlyMeasurable_def [DecidableEq n]
    (A : Ω₁ → Matrix n n ℂ) (B : Ω₂ → Matrix n n ℂ) :
    AreJointlyMeasurable A B =
      (∃ G : Ω₁ × Ω₂ → Matrix n n ℂ,
        IsPOVM G ∧ (∀ x, A x = ∑ y, G (x, y)) ∧ (∀ y, B y = ∑ x, G (x, y))) := by rfl

@[simp, grind =]
theorem areJointlyMeasurable_iff [DecidableEq n]
    {A : Ω₁ → Matrix n n ℂ} {B : Ω₂ → Matrix n n ℂ} :
    AreJointlyMeasurable A B ↔
      ∃ G : Ω₁ × Ω₂ → Matrix n n ℂ,
        IsPOVM G ∧ (∀ x, A x = ∑ y, G (x, y)) ∧ (∀ y, B y = ∑ x, G (x, y)) := by rfl

/-- Observable compatibility is symmetric. -/
theorem AreJointlyMeasurable.symm [DecidableEq n]
    {A : Ω₁ → Matrix n n ℂ} {B : Ω₂ → Matrix n n ℂ}
    (h : AreJointlyMeasurable A B) : AreJointlyMeasurable B A := by
  obtain ⟨G, hG, hGA, hGB⟩ := h
  refine ⟨fun p ↦ G (p.2, p.1), ⟨fun p ↦ hG.posSemidef (p.2, p.1), ?_⟩, hGB, hGA⟩
  have hsum : ∑ p : Ω₂ × Ω₁, G (p.2, p.1) = ∑ p : Ω₁ × Ω₂, G p :=
    (Equiv.prodComm Ω₂ Ω₁).sum_comp G
  rw [hsum, hG.sum_eq_one]

end BasicPOVM

section ObservableTheorems

variable {Ω Ω₁ Ω₂ n : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] [Fintype n] [DecidableEq n]

/-- The Born-rule outcome weight `re Tr(ρ A(x))` is nonnegative for any positive semidefinite
matrix `ρ`. -/
theorem IsPOVM.re_trace_mul_nonneg {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (x : Ω) :
    0 ≤ (ρ * A x).trace.re :=
  re_trace_mul_nonneg_of_posSemidef hρ (hA.posSemidef x)

/-- For any Hermitian matrix `ρ`, `Tr(ρ A(x))` is real. -/
theorem IsPOVM.trace_mul_eq_ofReal_re {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (x : Ω) :
    (ρ * A x).trace = (((ρ * A x).trace.re : ℝ) : ℂ) :=
  trace_mul_eq_ofReal_re_of_isHermitian hρ (hA.isHermitian x)

/-- Summing `Tr(ρ A(x))` over all outcomes `x` recovers `Tr(ρ)`. -/
theorem IsPOVM.sum_trace_mul {A : Ω → Matrix n n ℂ} (hA : IsPOVM A) (ρ : Matrix n n ℂ) :
    ∑ x, (ρ * A x).trace = ρ.trace := by
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hA.sum_eq_one, Matrix.mul_one]

/-- For a density matrix `ρ`, the Born-rule probabilities `re Tr(ρ A(x))` sum to `1`. -/
theorem IsPOVM.sum_re_trace_mul_of_isDensityMatrix {A : Ω → Matrix n n ℂ} (hA : IsPOVM A)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ x, (ρ * A x).trace.re = 1 := by
  rw [← Complex.re_sum, hA.sum_trace_mul, hρ.trace, Complex.one_re]

/-- Distinct effects of a sharp observable (PVM) are pairwise orthogonal: `A x * A y = 0` for
`x ≠ y`. -/
theorem IsSharpObservable.mul_eq_zero_of_ne {A : Ω → Matrix n n ℂ} (hA : IsSharpObservable A)
    {x y : Ω} (hxy : x ≠ y) : A x * A y = 0 := by
  classical
  have hsub : (1 - A x - A y).PosSemidef := by
    have hsum : 1 - A x - A y = ∑ z ∈ (Finset.univ.erase x).erase y, A z := by
      have h1 : A x + ∑ z ∈ Finset.univ.erase x, A z = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ x), hA.isPOVM.sum_eq_one]
      have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      have h2 : A y + ∑ z ∈ (Finset.univ.erase x).erase y, A z =
          ∑ z ∈ Finset.univ.erase x, A z := Finset.add_sum_erase _ _ hy
      calc 1 - A x - A y = (A x + ∑ z ∈ Finset.univ.erase x, A z) - A x - A y := by rw [h1]
        _ = (A y + ∑ z ∈ (Finset.univ.erase x).erase y, A z) - A y := by
          rw [add_sub_cancel_left, h2]
        _ = ∑ z ∈ (Finset.univ.erase x).erase y, A z := add_sub_cancel_left _ _
    rw [hsum]
    exact posSemidef_sum _ fun z _ ↦ hA.isPOVM.posSemidef z
  have hneg : (-(A x * A y * A x)).PosSemidef := by
    have hconj := hsub.mul_mul_conjTranspose_same (A x)
    have hsimp : A x * (1 - A x - A y) * (A x)ᴴ = -(A x * A y * A x) := by
      rw [hA.conjTranspose_eq x, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (A x) (A x), hA.mul_self x,
        hA.mul_self x, sub_self, zero_sub]
    rwa [hsimp] at hconj
  have hpos : (A x * A y * A x).PosSemidef :=
    (hA.isPOVM.posSemidef y).mul_mul_conjTranspose_same (A x) |> fun h ↦ by
      rwa [hA.conjTranspose_eq x] at h
  have hzero : A x * A y * (A x)ᴴ = 0 := by
    rw [hA.conjTranspose_eq x]
    exact posSemidef_eq_zero_of_neg_posSemidef hpos hneg
  exact posSemidef_mul_eq_zero_of_mul_mul_conjTranspose_eq_zero (hA.isPOVM.posSemidef y) hzero

/-- Each projector `A x` of a rank-one sharp observable has unit trace. -/
theorem IsRankOneSharpObservable.trace_eq_one {A : Ω → Matrix n n ℂ}
    (hA : IsRankOneSharpObservable A) (x : Ω) : (A x).trace = 1 := by
  obtain ⟨v, hv, hAx⟩ := hA.2 x
  rw [hAx, ← hv]
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Each projector `A x` of a rank-one sharp observable is a pure-state density matrix. -/
theorem IsRankOneSharpObservable.isDensityMatrix {A : Ω → Matrix n n ℂ}
    (hA : IsRankOneSharpObservable A) (x : Ω) : (A x).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hA.isSharpObservable.isPOVM.posSemidef x, hA.trace_eq_one x⟩

/-- Sandwiching any matrix `ρ` by a rank-one sharp projector `A x` scales `A x` by `Tr(ρ A(x))`:
`A x * ρ * A x = (ρ * A x).trace • A x`. -/
theorem IsRankOneSharpObservable.mul_mul_self {A : Ω → Matrix n n ℂ}
    (hA : IsRankOneSharpObservable A) (ρ : Matrix n n ℂ) (x : Ω) :
    A x * ρ * A x = (ρ * A x).trace • A x := by
  obtain ⟨v, _, hAx⟩ := hA.2 x
  rw [hAx]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  calc ∑ k : n, (∑ l : n, v i * star (v l) * ρ l k) * (v k * star (v j))
      = ∑ k : n, ∑ l : n, v i * star (v l) * ρ l k * (v k * star (v j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul ..
    _ = ∑ l : n, ∑ k : n, v i * star (v l) * ρ l k * (v k * star (v j)) := Finset.sum_comm
    _ = (∑ l : n, ∑ k : n, ρ l k * (v k * star (v l))) * (v i * star (v j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

/-- Each projector `A x` of a rank-one sharp observable has zero von Neumann entropy. -/
theorem IsRankOneSharpObservable.vonNeumannEntropy_eq_zero {A : Ω → Matrix n n ℂ}
    (hA : IsRankOneSharpObservable A) (x : Ω) : (A x).vonNeumannEntropy = 0 := by
  obtain ⟨v, hv, hAx⟩ := hA.2 x
  let W : Matrix n (Fin 1) ℂ := Matrix.of fun i _ ↦ v i
  have hW : Wᴴ * W = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    simpa [dotProduct] using hv
  have hconj : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ = A x := by
    rw [hAx]
    ext i j
    simp [W, Matrix.mul_apply, vecMulVec_apply]
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

/-- Two sharp observables (PVMs) are compatible if and only if all of their effects pairwise
commute. -/
theorem areJointlyMeasurable_iff_commute_of_isSharpObservable
    {A : Ω₁ → Matrix n n ℂ} {B : Ω₂ → Matrix n n ℂ}
    (hA : IsSharpObservable A) (hB : IsSharpObservable B) :
    AreJointlyMeasurable A B ↔ ∀ x y, Commute (A x) (B y) := by
  classical
  refine ⟨fun ⟨G, hG, hGA, hGB⟩ x y ↦ ?_, fun hcomm ↦ ?_⟩
  · have hle (x' : Ω₁) : (A x' - G (x', y)).PosSemidef := by
      have hsum : A x' - G (x', y) = ∑ y' ∈ Finset.univ.erase y, G (x', y') := by
        rw [hGA x', ← Finset.add_sum_erase _ _ (Finset.mem_univ y), add_sub_cancel_left]
      rw [hsum]
      exact posSemidef_sum _ fun y' _ ↦ hG.posSemidef (x', y')
    have hzero_ne (x' : Ω₁) (hx' : x' ≠ x) : A x * G (x', y) = 0 := by
      have h1 : (A x * G (x', y) * (A x)ᴴ).PosSemidef :=
        (hG.posSemidef (x', y)).mul_mul_conjTranspose_same (A x)
      have h2 : (-(A x * G (x', y) * (A x)ᴴ)).PosSemidef := by
        have hconj := (hle x').mul_mul_conjTranspose_same (A x)
        have hsimp : A x * (A x' - G (x', y)) * (A x)ᴴ = -(A x * G (x', y) * (A x)ᴴ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hA.mul_eq_zero_of_ne hx'.symm, Matrix.zero_mul,
            zero_sub]
        rwa [hsimp] at hconj
      exact posSemidef_mul_eq_zero_of_mul_mul_conjTranspose_eq_zero (hG.posSemidef (x', y))
        (posSemidef_eq_zero_of_neg_posSemidef h1 h2)
    have hself : A x * G (x, y) = G (x, y) := by
      have hsum : ∑ x' : Ω₁, A x' * G (x, y) = G (x, y) := by
        rw [← Finset.sum_mul, hA.isPOVM.sum_eq_one, Matrix.one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum
      have herase : ∑ x' ∈ Finset.univ.erase x, A x' * G (x, y) = 0 := by
        refine Finset.sum_eq_zero fun x' hx' ↦ ?_
        have hne : x' ≠ x := (Finset.mem_erase.mp hx').1
        have h1 : (A x' * G (x, y) * (A x')ᴴ).PosSemidef :=
          (hG.posSemidef (x, y)).mul_mul_conjTranspose_same (A x')
        have h2 : (-(A x' * G (x, y) * (A x')ᴴ)).PosSemidef := by
          have hconj := (hle x).mul_mul_conjTranspose_same (A x')
          have hsimp : A x' * (A x - G (x, y)) * (A x')ᴴ = -(A x' * G (x, y) * (A x')ᴴ) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, hA.mul_eq_zero_of_ne hne, Matrix.zero_mul,
              zero_sub]
          rwa [hsimp] at hconj
        exact posSemidef_mul_eq_zero_of_mul_mul_conjTranspose_eq_zero (hG.posSemidef (x, y))
          (posSemidef_eq_zero_of_neg_posSemidef h1 h2)
      rwa [herase, add_zero] at hsum
    have hAB : A x * B y = G (x, y) := by
      rw [hGB y, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hself]
      have herase : ∑ x' ∈ Finset.univ.erase x, A x * G (x', y) = 0 :=
        Finset.sum_eq_zero fun x' hx' ↦ hzero_ne x' (Finset.mem_erase.mp hx').1
      rw [herase, add_zero]
    rw [Commute, SemiconjBy, hAB]
    calc G (x, y) = (G (x, y))ᴴ := (hG.isHermitian (x, y)).eq.symm
      _ = (A x * B y)ᴴ := by rw [hAB]
      _ = B y * A x := by rw [conjTranspose_mul, hA.conjTranspose_eq x, hB.conjTranspose_eq y]
  · refine ⟨fun p ↦ A p.1 * B p.2, ⟨fun p ↦ ?_, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩
    · dsimp only
      have hId : A p.1 * B p.2 = A p.1 * B p.2 * (A p.1)ᴴ := by
        rw [hA.conjTranspose_eq p.1, Matrix.mul_assoc, ← (hcomm p.1 p.2).eq, ← Matrix.mul_assoc,
          hA.mul_self p.1]
      rw [hId]
      exact (hB.isPOVM.posSemidef p.2).mul_mul_conjTranspose_same (A p.1)
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hB.isPOVM.sum_eq_one, Matrix.mul_one, hA.isPOVM.sum_eq_one]
    · dsimp only
      rw [← Finset.mul_sum, hB.isPOVM.sum_eq_one, Matrix.mul_one]
    · dsimp only
      rw [← Finset.sum_mul, hA.isPOVM.sum_eq_one, Matrix.one_mul]

/-- Unlike sharp observables (PVMs), compatible general POVMs need not commute: there exist two
compatible binary POVMs on `Fin 2` whose effects do not commute. -/
theorem exists_compatible_povm_not_commute :
    ∃ (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsPOVM A ∧ IsPOVM B ∧ AreJointlyMeasurable A B ∧ ¬Commute (A 0) (B 0) := by
  let v₀ : Fin 2 → ℂ := ![1, 0]
  let v₁ : Fin 2 → ℂ := ![0, 1]
  let w₀ : Fin 2 → ℂ := ![1, 1]
  let w₁ : Fin 2 → ℂ := ![1, -1]
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec v₀ (star v₀)
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec v₁ (star v₁)
  let F₀ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • vecMulVec w₀ (star w₀)
  let F₁ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • vecMulVec w₁ (star w₁)
  have hE₀ : E₀.PosSemidef := posSemidef_vecMulVec_self_star v₀
  have hE₁ : E₁.PosSemidef := posSemidef_vecMulVec_self_star v₁
  have hF₀ : F₀.PosSemidef := (posSemidef_vecMulVec_self_star w₀).smul (by positivity)
  have hF₁ : F₁.PosSemidef := (posSemidef_vecMulVec_self_star w₁).smul (by positivity)
  have hEsum : E₀ + E₁ = 1 := by
    ext i j
    simp only [E₀, E₁, v₀, v₁, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hFsum : F₀ + F₁ = 1 := by
    ext i j
    simp only [F₀, F₁, w₀, w₁, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, Pi.star_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  let G : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
    | (0, 0) => 0
    | (0, 1) => (2⁻¹ : ℝ) • E₀
    | (1, 0) => (2⁻¹ : ℝ) • F₀
    | (1, 1) => (2⁻¹ : ℝ) • E₁ + (2⁻¹ : ℝ) • F₁
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ ∑ y : Fin 2, G (x, y)
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ ∑ x : Fin 2, G (x, y)
  have hGpos : ∀ p : Fin 2 × Fin 2, (G p).PosSemidef := by
    rintro ⟨x, y⟩
    fin_cases x <;> fin_cases y
    · exact PosSemidef.zero
    · exact hE₀.smul (by positivity)
    · exact hF₀.smul (by positivity)
    · exact (hE₁.smul (by positivity)).add (hF₁.smul (by positivity))
  have hGsum : ∑ p : Fin 2 × Fin 2, G p = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [G]
    calc (0 + (2⁻¹ : ℝ) • E₀) + ((2⁻¹ : ℝ) • F₀ + ((2⁻¹ : ℝ) • E₁ + (2⁻¹ : ℝ) • F₁))
        = (2⁻¹ : ℝ) • (E₀ + E₁) + (2⁻¹ : ℝ) • (F₀ + F₁) := by
          simp only [smul_add]; abel
      _ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2⁻¹ : ℝ) • 1 := by rw [hEsum, hFsum]
      _ = 1 := by rw [← add_smul]; norm_num
  have hG : IsPOVM G := ⟨hGpos, hGsum⟩
  have hA : IsPOVM A := by
    refine ⟨fun x ↦ posSemidef_sum _ fun y _ ↦ hGpos (x, y), ?_⟩
    rw [← Fintype.sum_prod_type]
    exact hGsum
  have hB : IsPOVM B := by
    refine ⟨fun y ↦ posSemidef_sum _ fun x _ ↦ hGpos (x, y), ?_⟩
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hGsum
  refine ⟨A, B, hA, hB, ⟨G, hG, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun hcomm ↦ ?_⟩
  have h01 := congrFun₂ hcomm.eq 0 1
  simp only [A, B, G, E₀, F₀, v₀, w₀, Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply,
    Matrix.zero_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

end ObservableTheorems

end Observables

/-! ### Completely Positive Maps, Quantum Channels, Preorder, and Depolarizing Channels -/

section Channels

section LiftAndChoi

/-- Block amplification `id_k ⊗ Φ` of a linear map `Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` to
`k × k` block matrices `Matrix (k × n₁) (k × n₁) ℂ`. -/
def blockLift (k : Type*) {n₁ n₂ : Type*}
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) : Matrix (k × n₂) (k × n₂) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2

theorem blockLift_def (k : Type*) {n₁ n₂ : Type*}
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k Φ M =
      Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2 := by rfl

@[simp, grind =]
theorem blockLift_apply (k : Type*) {n₁ n₂ : Type*}
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) (p q : k × n₂) :
    blockLift k Φ M p q = Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2 := by rfl

@[simp]
theorem blockLift_zero (k : Type*) {n₁ n₂ : Type*}
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k (0 : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) M = 0 := by
  ext; simp

@[simp]
theorem blockLift_add (k : Type*) {n₁ n₂ : Type*}
    (Φ Ψ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k (Φ + Ψ) M = blockLift k Φ M + blockLift k Ψ M := by
  ext; simp

@[simp]
theorem blockLift_smul (k : Type*) {n₁ n₂ : Type*} (c : ℝ)
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k ((c : ℂ) • Φ) M = c • blockLift k Φ M := by
  ext; simp [Complex.real_smul]

theorem blockLift_sum (k : Type*) {ι n₁ n₂ : Type*} (s : Finset ι)
    (Φ : ι → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k (∑ i ∈ s, Φ i) M = ∑ i ∈ s, blockLift k (Φ i) M := by
  ext p q
  simp [LinearMap.sum_apply, Matrix.sum_apply]

@[simp]
theorem blockLift_id (k : Type*) {n₁ : Type*}
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k (LinearMap.id : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) M = M := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

@[simp]
theorem blockLift_comp (k : Type*) {n₁ n₂ n₃ : Type*}
    (Ψ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ)
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (M : Matrix (k × n₁) (k × n₁) ℂ) :
    blockLift k (Ψ.comp Φ) M = blockLift k Ψ (blockLift k Φ M) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

/-- The Choi matrix `(id_{n₁} ⊗ Φ)(∑_{a,b} E_{a,b} ⊗ E_{a,b})` of a linear map
`Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ`. -/
def choiMatrix {n₁ n₂ : Type*} [DecidableEq n₁]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) : Matrix (n₁ × n₂) (n₁ × n₂) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiMatrix_def {n₁ n₂ : Type*} [DecidableEq n₁]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp, grind =]
theorem choiMatrix_apply {n₁ n₂ : Type*} [DecidableEq n₁]
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (p q : n₁ × n₂) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

end LiftAndChoi

section ChannelProperties

variable {n₁ n₂ n₃ n₁' : Type*}

/-- A linear map `Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` is completely positive if all of its
finite block amplifications `blockLift (Fin k) Φ` preserve positive semidefiniteness. -/
def IsCPMap (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × n₁) (Fin k × n₁) ℂ),
    M.PosSemidef → (blockLift (Fin k) Φ M).PosSemidef

theorem isCPMap_def (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    IsCPMap Φ =
      (∀ (k : ℕ) (M : Matrix (Fin k × n₁) (Fin k × n₁) ℂ),
        M.PosSemidef → (blockLift (Fin k) Φ M).PosSemidef) := by rfl

@[simp, grind =]
theorem isCPMap_iff {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} :
    IsCPMap Φ ↔
      ∀ (k : ℕ) (M : Matrix (Fin k × n₁) (Fin k × n₁) ℂ),
        M.PosSemidef → (blockLift (Fin k) Φ M).PosSemidef := by rfl

/-- The identity map on `Matrix n₁ n₁ ℂ` is completely positive. -/
theorem isCPMap_id :
    IsCPMap (LinearMap.id : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) := by
  intro k M hM
  rwa [blockLift_id]

/-- The zero map is completely positive. -/
theorem isCPMap_zero :
    IsCPMap (0 : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) := by
  intro k M _
  rw [blockLift_zero]
  exact PosSemidef.zero

/-- Complete positivity is closed under composition. -/
theorem IsCPMap.comp {Ψ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΨ : IsCPMap Ψ) (hΦ : IsCPMap Φ) :
    IsCPMap (Ψ.comp Φ) := by
  intro k M hM
  rw [blockLift_comp]
  exact hΨ k _ (hΦ k M hM)

/-- Complete positivity is closed under addition. -/
theorem IsCPMap.add {Φ Ψ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΦ : IsCPMap Φ) (hΨ : IsCPMap Ψ) :
    IsCPMap (Φ + Ψ) := by
  intro k M hM
  rw [blockLift_add]
  exact (hΦ k M hM).add (hΨ k M hM)

/-- Complete positivity is closed under nonnegative real scalar multiplication. -/
theorem IsCPMap.smul {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΦ : IsCPMap Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCPMap ((c : ℂ) • Φ) := by
  intro k M hM
  rw [blockLift_smul]
  exact (hΦ k M hM).smul hc

/-- Complete positivity is closed under finite sums. -/
theorem isCPMap_sum {ι : Type*} (s : Finset ι)
    (Φ : ι → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ))
    (hΦ : ∀ i ∈ s, IsCPMap (Φ i)) :
    IsCPMap (∑ i ∈ s, Φ i) := by
  intro k M hM
  rw [blockLift_sum]
  exact posSemidef_sum _ fun i hi ↦ hΦ i hi k M hM

/-- The Kraus conjugation map `X ↦ K * X * Kᴴ` as a `ℂ`-linear map. -/
def krausConjLinearMap [Fintype n₁] (K : Matrix n₂ n₁ ℂ) :
    Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp, grind =]
theorem krausConjLinearMap_apply [Fintype n₁] (K : Matrix n₂ n₁ ℂ) (X : Matrix n₁ n₁ ℂ) :
    krausConjLinearMap K X = K * X * Kᴴ := by rfl

/-- Every Kraus conjugation map `X ↦ K * X * Kᴴ` is completely positive. -/
theorem isCPMap_conj [Fintype n₁] [Finite n₂] (K : Matrix n₂ n₁ ℂ) :
    IsCPMap (krausConjLinearMap K) := by
  classical
  intro k M hM
  let I_k : Matrix (Fin k) (Fin k) ℂ := 1
  have hEq : blockLift (Fin k) (krausConjLinearMap K) M =
      (I_k ⊗ₖ K) * M * (I_k ⊗ₖ K)ᴴ := by
    ext ⟨a, i₂⟩ ⟨b, j₂⟩
    simp only [I_k, blockLift_apply, krausConjLinearMap_apply, Matrix.mul_apply, Matrix.of_apply,
      conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
    have hL : ∀ j : n₁, (∑ x : Fin k, ∑ y : n₁,
        (if a = x then (1 : ℂ) else 0) * K i₂ y * M (x, y) (b, j)) =
        ∑ y : n₁, K i₂ y * M (a, y) (b, j) := fun j ↦ by
      rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
        simp [hx.symm]) (by simp)]
      simp
    have hR : (∑ x : Fin k, ∑ y : n₁,
        (∑ x₁ : Fin k, ∑ y₁ : n₁,
          (if a = x₁ then (1 : ℂ) else 0) * K i₂ y₁ * M (x₁, y₁) (x, y)) *
        star ((if b = x then (1 : ℂ) else 0) * K j₂ y)) =
        ∑ y : n₁, (∑ y₁ : n₁, K i₂ y₁ * M (a, y₁) (b, y)) * star (K j₂ y) := by
      rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
        simp [hx.symm]) (by simp)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hL y]
      simp
    rw [hR]
  rw [hEq]
  exact hM.mul_mul_conjTranspose_same (I_k ⊗ₖ K)

private lemma choiMatrix_posSemidef_of_isCPMap [Finite n₁] [DecidableEq n₁]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΦ : IsCPMap Φ) :
    (choiMatrix Φ).PosSemidef := by
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let e : n₁ ≃ Fin (Fintype.card n₁) := Fintype.equivFin n₁
  let u : Fin (Fintype.card n₁) × n₁ → ℂ := fun p ↦ if e.symm p.1 = p.2 then 1 else 0
  let E : Matrix (Fin (Fintype.card n₁) × n₁) (Fin (Fintype.card n₁) × n₁) ℂ :=
    vecMulVec u (star u)
  have hE : E.PosSemidef := posSemidef_vecMulVec_self_star u
  have hElift : choiMatrix Φ =
      (blockLift (Fin (Fintype.card n₁)) Φ E).submatrix (Prod.map e id) (Prod.map e id) := by
    ext ⟨a, i₂⟩ ⟨b, j₂⟩
    simp only [choiMatrix_apply, submatrix_apply, Prod.map_apply, id_eq, blockLift_apply]
    have hblk : (Matrix.of fun i j : n₁ ↦ E (e a, i) (e b, j)) = Matrix.single a b 1 := by
      ext i j
      simp only [E, u, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, Equiv.symm_apply_apply,
        Matrix.single_apply]
      by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
    rw [hblk]
  rw [hElift]
  exact (hΦ (Fintype.card n₁) E hE).submatrix (Prod.map e id)

private lemma exists_kraus_of_choiMatrix_posSemidef
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hC : (choiMatrix Φ).PosSemidef) :
    ∃ K : (n₁ × n₂) → Matrix n₂ n₁ ℂ, ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ := by
  classical
  let L : Matrix (n₁ × n₂) (n₁ × n₂) ℂ := cfc Real.sqrt (choiMatrix Φ)
  have hL : L.IsHermitian := cfc_sqrt_isHermitian
  have hLL : L * L = choiMatrix Φ := cfc_sqrt_mul_self hC
  let K : (n₁ × n₂) → Matrix n₂ n₁ ℂ := fun s ↦ Matrix.of fun i₂ i₁ ↦ L (i₁, i₂) s
  refine ⟨K, fun X ↦ ?_⟩
  have hX : X = ∑ a : n₁, ∑ b : n₁, X a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    have hrow (a : n₁) :
        (∑ b : n₁, X a b * if a = i ∧ b = j then (1 : ℂ) else 0) =
          if a = i then X a j else 0 := by
      by_cases ha : a = i
      · subst ha
        rw [Finset.sum_eq_single j (fun b _ hb ↦ by
          rw [ite_eq_right (fun h ↦ absurd h.2 hb), mul_zero]) (by simp)]
        simp
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    simp_rw [hrow]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ ite_eq_right ha) (by simp)]
    simp
  have hsingle (a b : n₁) : Φ (Matrix.single a b (1 : ℂ)) =
      ∑ s : n₁ × n₂, K s * Matrix.single a b (1 : ℂ) * (K s)ᴴ := by
    ext i₂ j₂
    have hCentry : (L * Lᴴ) (a, i₂) (b, j₂) = choiMatrix Φ (a, i₂) (b, j₂) := by
      rw [hL.eq, hLL]
    rw [← choiMatrix_apply Φ (a, i₂) (b, j₂), ← hCentry, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [K, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.single_apply]
    have h1 : ∀ y : n₁, (∑ x : n₁, L (x, i₂) s * if a = x ∧ b = y then (1 : ℂ) else 0) =
        if b = y then L (a, i₂) s else 0 := fun y ↦ by
      by_cases hy : b = y
      · subst hy
        simp
      · simp [hy]
    simp_rw [h1]
    simp
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, hsingle]
  rw [Finset.sum_comm]
  have hswap : ∀ y : n₁,
      (∑ x : n₁, X x y • ∑ s : n₁ × n₂, K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ) =
      ∑ s : n₁ × n₂, ∑ x : n₁, X x y • (K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ) := by
    intro y
    simp_rw [Finset.smul_sum]
    exact Finset.sum_comm
  calc ∑ y : n₁, ∑ x : n₁, X x y • ∑ s : n₁ × n₂, K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ
      = ∑ y : n₁, ∑ s : n₁ × n₂, ∑ x : n₁,
          X x y • (K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ) := by
        refine Finset.sum_congr rfl fun y _ ↦ hswap y
    _ = ∑ s : n₁ × n₂, ∑ y : n₁, ∑ x : n₁,
          X x y • (K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ) := Finset.sum_comm
    _ = ∑ s : n₁ × n₂, K s * X * (K s)ᴴ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc ∑ y : n₁, ∑ x : n₁, X x y • (K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ)
            = ∑ x : n₁, ∑ y : n₁, X x y • (K s * Matrix.single x y (1 : ℂ) * (K s)ᴴ) :=
              Finset.sum_comm
          _ = K s * (∑ x : n₁, ∑ y : n₁, X x y • Matrix.single x y (1 : ℂ)) * (K s)ᴴ := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = K s * X * (K s)ᴴ := by rw [← hX]

/-- **Choi's Theorem**: a linear map `Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` is completely
positive if and only if its Choi matrix `choiMatrix Φ` is positive semidefinite. -/
theorem isCPMap_iff_choiMatrix_posSemidef
    [Finite n₁] [DecidableEq n₁] [Finite n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} :
    IsCPMap Φ ↔ (choiMatrix Φ).PosSemidef := by
  classical
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  refine ⟨choiMatrix_posSemidef_of_isCPMap, fun hC ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_kraus_of_choiMatrix_posSemidef hC
  have hΦ : Φ = ∑ s : n₁ × n₂, krausConjLinearMap (K s) := by
    ext X i₂ j₂
    simp [hK X, LinearMap.sum_apply]
  rw [hΦ]
  exact isCPMap_sum Finset.univ _ fun s _ ↦ isCPMap_conj (K s)

/-- **Kraus Representation Theorem**: a linear map `Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` is
completely positive if and only if it admits a Kraus representation `Φ X = ∑ s, K s * X * (K s)ᴴ`.
-/
theorem isCPMap_iff_exists_kraus
    [Fintype n₁] [Fintype n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} :
    IsCPMap Φ ↔
      ∃ K : (n₁ × n₂) → Matrix n₂ n₁ ℂ, ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ := by
  classical
  rw [isCPMap_iff_choiMatrix_posSemidef]
  refine ⟨exists_kraus_of_choiMatrix_posSemidef, fun ⟨K, hK⟩ ↦ ?_⟩
  apply choiMatrix_posSemidef_of_isCPMap
  have hΦ : Φ = ∑ s : n₁ × n₂, krausConjLinearMap (K s) := by
    ext X i₂ j₂
    simp [hK X, LinearMap.sum_apply]
  rw [hΦ]
  exact isCPMap_sum Finset.univ _ fun s _ ↦ isCPMap_conj (K s)

/-- Every completely positive map preserves positive semidefiniteness. -/
theorem IsCPMap.posSemidef [Finite n₁] [Finite n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΦ : IsCPMap Φ) {X : Matrix n₁ n₁ ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΦ
  rw [hK X]
  exact posSemidef_sum _ fun s _ ↦ hX.mul_mul_conjTranspose_same (K s)

/-- Every completely positive map preserves Hermiticity. -/
theorem IsCPMap.isHermitian [Finite n₁] [Finite n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΦ : IsCPMap Φ) {X : Matrix n₁ n₁ ℂ} (hX : X.IsHermitian) :
    (Φ X).IsHermitian := by
  let _ : Fintype n₁ := Fintype.ofFinite n₁
  let _ : Fintype n₂ := Fintype.ofFinite n₂
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΦ
  rw [hK X, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- A quantum channel is a completely positive trace-preserving (CPTP) linear map
`Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ`. -/
def IsQuantumChannel [Fintype n₁] [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) : Prop :=
  IsCPMap Λ ∧ ∀ X, (Λ X).trace = X.trace

theorem isQuantumChannel_def [Fintype n₁] [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    IsQuantumChannel Λ = (IsCPMap Λ ∧ ∀ X, (Λ X).trace = X.trace) := by rfl

@[simp, grind =]
theorem isQuantumChannel_iff [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} :
    IsQuantumChannel Λ ↔ IsCPMap Λ ∧ ∀ X, (Λ X).trace = X.trace := by rfl

theorem IsQuantumChannel.isCPMap [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) : IsCPMap Λ := hΛ.1

theorem IsQuantumChannel.trace_eq [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) (X : Matrix n₁ n₁ ℂ) : (Λ X).trace = X.trace := hΛ.2 X

theorem IsQuantumChannel.posSemidef [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) {X : Matrix n₁ n₁ ℂ} (hX : X.PosSemidef) :
    (Λ X).PosSemidef := hΛ.1.posSemidef hX

theorem IsQuantumChannel.isHermitian [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) {X : Matrix n₁ n₁ ℂ} (hX : X.IsHermitian) :
    (Λ X).IsHermitian := hΛ.1.isHermitian hX

/-- A quantum channel maps every density matrix to a density matrix. -/
theorem IsQuantumChannel.isDensityMatrix [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    (Λ ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hΛ.posSemidef hρ.posSemidef, (hΛ.trace_eq ρ).trans hρ.trace⟩

/-- If the domain index type `n₁` is nonempty and `Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ` is a
quantum channel, then the codomain index type `n₂` is also nonempty. -/
theorem IsQuantumChannel.nonempty [Fintype n₁] [Fintype n₂] [Nonempty n₁]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) : Nonempty n₂ := by
  classical
  exact (hΛ.isDensityMatrix Matrix.isDensityMatrix_inv_card_smul_one).nonempty

/-- The identity linear map is a quantum channel. -/
theorem isQuantumChannel_id [Fintype n₁] :
    IsQuantumChannel (LinearMap.id : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :=
  ⟨isCPMap_id, fun _ ↦ rfl⟩

/-- The composition (concatenation) of two quantum channels is a quantum channel. -/
theorem IsQuantumChannel.comp [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {Ψ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΨ : IsQuantumChannel Ψ) (hΦ : IsQuantumChannel Φ) :
    IsQuantumChannel (Ψ.comp Φ) :=
  ⟨hΨ.1.comp hΦ.1, fun X ↦ (hΨ.2 (Φ X)).trans (hΦ.2 X)⟩

/-- Every quantum channel admits a Kraus representation `Λ X = ∑ s, K s * X * (K s)ᴴ` with
trace-preservation relation `∑ s, (K s)ᴴ * K s = 1`. -/
theorem IsQuantumChannel.exists_kraus [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ) :
    ∃ K : (n₁ × n₂) → Matrix n₂ n₁ ℂ,
      ∑ s, (K s)ᴴ * K s = 1 ∧ ∀ X, Λ X = ∑ s, K s * X * (K s)ᴴ := by
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΛ.1
  refine ⟨K, ?_, hK⟩
  apply matrix_eq_of_trace_mul_eq
  intro X
  rw [Matrix.mul_one, ← hΛ.2 X, hK X, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]

/-- Stinespring isometric dilation of a quantum channel: every quantum channel `Λ` can be written
as `Λ X = (W * X * Wᴴ).partialTraceRight` for an isometry `W` (`Wᴴ * W = 1`). -/
theorem IsQuantumChannel.exists_isometry_partialTraceRight
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ) :
    ∃ W : Matrix (n₂ × (n₁ × n₂)) n₁ ℂ,
      Wᴴ * W = 1 ∧ ∀ X, Λ X = (W * X * Wᴴ).partialTraceRight := by
  obtain ⟨K, hKsum, hK⟩ := hΛ.exists_kraus
  let W : Matrix (n₂ × (n₁ × n₂)) n₁ ℂ := Matrix.of fun p i₁ ↦ K p.2 p.1 i₁
  refine ⟨W, ?_, fun X ↦ ?_⟩
  · rw [← hKsum]
    ext i₁ j₁
    simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [hK X]
    ext i₂ j₂
    simp [W, Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.sum_apply]

/-- Channel concatenation preorder `Γ ≼ Λ`: there exists a quantum channel `Θ` such that
`Γ = Θ ∘ Λ`. -/
def ChannelPreorder [Fintype n₂] [Fintype n₁']
    (Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ) : Prop :=
  ∃ Θ : Matrix n₁' n₁' ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ, IsQuantumChannel Θ ∧ Γ = Θ.comp Λ

theorem channelPreorder_def [Fintype n₂] [Fintype n₁']
    (Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ) :
    ChannelPreorder Γ Λ =
      (∃ Θ : Matrix n₁' n₁' ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ, IsQuantumChannel Θ ∧ Γ = Θ.comp Λ) := by rfl

@[simp, grind =]
theorem channelPreorder_iff [Fintype n₂] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ} :
    ChannelPreorder Γ Λ ↔
      ∃ Θ : Matrix n₁' n₁' ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ, IsQuantumChannel Θ ∧ Γ = Θ.comp Λ := by rfl

/-- The channel concatenation preorder is reflexive. -/
theorem ChannelPreorder.refl [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    ChannelPreorder Λ Λ :=
  ⟨LinearMap.id, isQuantumChannel_id, rfl⟩

/-- The channel concatenation preorder is transitive. -/
theorem ChannelPreorder.trans [Fintype n₂] [Fintype n₃] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Ξ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ}
    (h₁ : ChannelPreorder Γ Λ) (h₂ : ChannelPreorder Λ Ξ) :
    ChannelPreorder Γ Ξ := by
  obtain ⟨Θ₁, hΘ₁, rfl⟩ := h₁
  obtain ⟨Θ₂, hΘ₂, rfl⟩ := h₂
  exact ⟨Θ₁.comp Θ₂, hΘ₁.comp hΘ₂, rfl⟩

/-- Channel concatenation equivalence `Γ ≃ Λ`: both `Γ ≼ Λ` and `Λ ≼ Γ` hold. -/
def ChannelEquiv [Fintype n₂] [Fintype n₁']
    (Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ) : Prop :=
  ChannelPreorder Γ Λ ∧ ChannelPreorder Λ Γ

theorem channelEquiv_def [Fintype n₂] [Fintype n₁']
    (Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ) :
    ChannelEquiv Γ Λ = (ChannelPreorder Γ Λ ∧ ChannelPreorder Λ Γ) := by rfl

@[simp, grind =]
theorem channelEquiv_iff [Fintype n₂] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ} :
    ChannelEquiv Γ Λ ↔ ChannelPreorder Γ Λ ∧ ChannelPreorder Λ Γ := by rfl

theorem ChannelEquiv.refl [Fintype n₂]
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    ChannelEquiv Λ Λ :=
  ⟨ChannelPreorder.refl Λ, ChannelPreorder.refl Λ⟩

theorem ChannelEquiv.symm [Fintype n₂] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ}
    (h : ChannelEquiv Γ Λ) : ChannelEquiv Λ Γ :=
  ⟨h.2, h.1⟩

theorem ChannelEquiv.trans [Fintype n₂] [Fintype n₃] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₃ n₃ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Ξ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ}
    (h₁ : ChannelEquiv Γ Λ) (h₂ : ChannelEquiv Λ Ξ) :
    ChannelEquiv Γ Ξ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- The concatenation equivalence class `[Λ]` of quantum channels with codomain `Matrix n₂ n₂ ℂ`
that are concatenation equivalent to `Λ`. -/
def channelEquivClass (n₂ : Type*) {n₁ n₁' : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₁']
    (Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ) :
    Set (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :=
  {Γ | IsQuantumChannel Γ ∧ ChannelEquiv Γ Λ}

@[simp, grind =]
theorem mem_channelEquivClass_iff [Fintype n₁] [Fintype n₂] [Fintype n₁']
    {Γ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁' n₁' ℂ} :
    Γ ∈ channelEquivClass n₂ Λ ↔ IsQuantumChannel Γ ∧ ChannelEquiv Γ Λ := by rfl

theorem self_mem_channelEquivClass [Fintype n₁] [Fintype n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hΛ : IsQuantumChannel Λ) : Λ ∈ channelEquivClass n₂ Λ :=
  ⟨hΛ, ChannelEquiv.refl Λ⟩

end ChannelProperties

section Depolarizing

/-- The completely depolarizing channel `Σ_η(T) = Tr(T) η` sending any operator `T` to `Tr(T) • η`
for a fixed target state `η`. -/
def depolarizingChannel (n₁ : Type*) [Fintype n₁] {n₂ : Type*}
    (η : Matrix n₂ n₂ ℂ) : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ where
  toFun T := T.trace • η
  map_add' S T := by rw [Matrix.trace_add, add_smul]
  map_smul' c T := by rw [Matrix.trace_smul, smul_assoc, RingHom.id_apply]

theorem depolarizingChannel_def (n₁ : Type*) [Fintype n₁] {n₂ : Type*}
    (η : Matrix n₂ n₂ ℂ) (T : Matrix n₁ n₁ ℂ) :
    depolarizingChannel n₁ η T = T.trace • η := by rfl

@[simp, grind =]
theorem depolarizingChannel_apply (n₁ : Type*) [Fintype n₁] {n₂ : Type*}
    (η : Matrix n₂ n₂ ℂ) (T : Matrix n₁ n₁ ℂ) :
    depolarizingChannel n₁ η T = T.trace • η := by rfl

/-- On any density matrix `ρ`, the completely depolarizing channel `Σ_η` outputs `η`. -/
theorem depolarizingChannel_apply_of_isDensityMatrix {n₁ n₂ : Type*} [Fintype n₁]
    {η : Matrix n₂ n₂ ℂ} {ρ : Matrix n₁ n₁ ℂ} (hρ : ρ.IsDensityMatrix) :
    depolarizingChannel n₁ η ρ = η := by
  rw [depolarizingChannel_apply, hρ.trace, one_smul]

/-- When `η` is positive semidefinite, `depolarizingChannel n₁ η` is completely positive. -/
theorem isCPMap_depolarizingChannel {n₁ n₂ : Type*} [Fintype n₁] [Finite n₂]
    {η : Matrix n₂ n₂ ℂ} (hη : η.PosSemidef) :
    IsCPMap (depolarizingChannel n₁ η) := by
  classical
  rw [isCPMap_iff_choiMatrix_posSemidef]
  have hchoi : choiMatrix (depolarizingChannel n₁ η) = (1 : Matrix n₁ n₁ ℂ) ⊗ₖ η := by
    ext ⟨a, i₂⟩ ⟨b, j₂⟩
    simp only [choiMatrix_apply, depolarizingChannel_apply, Matrix.smul_apply, smul_eq_mul,
      kroneckerMap_apply, Matrix.one_apply]
    have htr : (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
        simp
      · rw [ite_eq_right hab]
        exact Finset.sum_eq_zero fun x _ ↦ by
          by_cases hax : a = x
          · have hbx : ¬b = x := fun hbx ↦ hab (hax.trans hbx.symm)
            simp [hax, hbx]
          · simp [hax]
    rw [htr]
  rw [hchoi]
  exact PosSemidef.one.kronecker hη

/-- For any density matrix `η`, the completely depolarizing channel `depolarizingChannel n₁ η` is
a quantum channel. -/
theorem isQuantumChannel_depolarizingChannel {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {η : Matrix n₂ n₂ ℂ} (hη : η.IsDensityMatrix) :
    IsQuantumChannel (depolarizingChannel n₁ η) := by
  refine ⟨isCPMap_depolarizingChannel hη.posSemidef, fun X ↦ ?_⟩
  rw [depolarizingChannel_apply, Matrix.trace_smul, hη.trace, smul_eq_mul, mul_one]

end Depolarizing

end Channels

end QuantumInformation
