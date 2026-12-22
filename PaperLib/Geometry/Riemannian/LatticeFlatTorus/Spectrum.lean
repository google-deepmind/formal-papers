/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Isometry
public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Operators

import PaperLib.Analysis.Spectral.FormPerturbation
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Lattice Flat Tori: Real Fourier Modes, Eigenvalues, Multiplicities, and Continuity

Computes under standard Lean axioms the complete Laplace–Beltrami spectrum of
`UnitAddTorus.LatticeFlatTorus hB` (`T_B = ℝ^d / Bℤ^d`), proves combinatorial Courant–Fischer,
scaling, multiplicity parity, eigenvalue multiplicity counts, and spectral continuity on
`GL_d(ℝ)`, and evaluates rectangular, cubical, and hexagonal 2-torus examples.

## Main declarations

* Modes & eigenfunctions: `UnitAddTorus.cosFourierMode`, `UnitAddTorus.sinFourierMode`,
  `UnitAddTorus.posHalfLattice`, `UnitAddTorus.latticeFreq`, `UnitAddTorus.latticeTrigMode`,
  `UnitAddTorus.neg_laplaceBeltrami_{cosFourierMode,sinFourierMode,latticeTrigMode}`.
* Orthonormality & Parseval: `UnitAddTorus.integral_mul_latticeTrigMode`,
  `UnitAddTorus.orthonormal_latticeTrigMode`, `UnitAddTorus.latticeTrigHilbertBasis`,
  `UnitAddTorus.hasSum_sq_fourierCoeff_latticeTorus`, `UnitAddTorus.hasSum_massForm_latticeTorus`,
  `UnitAddTorus.hasSum_dirichletForm_latticeTorus`.
* Spectral identification & Courant–Fischer: `UnitAddTorus.latticeFreq_ge_mul_norm_sq`,
  `UnitAddTorus.finite_latticeFreq_le`, `UnitAddTorus.exists_bijection_latticeFreq_monotone`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_eq_of_bijection`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_eq_sInf_finset`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_one_eq_sInf`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_smul`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_two_mul_add_one`,
  `UnitAddTorus.ncard_laplaceEigenvalue_eq_latticeFreq_eq`.
* Sublevel certificates, continuity, examples:
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition`,
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus`,
  `UnitAddTorus.continuousOn_laplaceEigenvalue_latticeTorus`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_{diagonal_one,one_one,hexLatticeMatrix_one}`,
  `UnitAddTorus.ncard_laplaceEigenvalue_latticeTorus_{one_one,hexLatticeMatrix_one}`.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Matrix MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Pointwise Real Topology

namespace UnitAddTorus

/-! ### Real Fourier modes and lexicographic positive half-lattice -/

section RealFourierModes

private def freqLinear (d : ℕ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, (2 * Real.pi * (n i : ℝ)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

private lemma freqLinear_apply (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    freqLinear d n y = 2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * y.ofLp i := by
  simp only [freqLinear, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by change (2 * Real.pi * (n i : ℝ)) * y.ofLp i = _; ring

private lemma mFourier_ofEuclidean (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier n (ofEuclidean d y) =
      Complex.exp (↑(freqLinear d n y) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ofEuclidean_apply,
    AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]; congr 1; rw [freqLinear_apply]; push_cast
  simp only [div_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma mFourier_ofEuclidean_re (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier n (ofEuclidean d y)).re = Real.cos (freqLinear d n y) := by
  rw [mFourier_ofEuclidean, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma mFourier_ofEuclidean_im (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier n (ofEuclidean d y)).im = Real.sin (freqLinear d n y) := by
  rw [mFourier_ofEuclidean, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Smooth real cosine Fourier mode `z ↦ Re(mFourier n z)` on `UnitAddTorus (Fin d)`. -/
def cosFourierMode (d : ℕ) (n : Fin d → ℤ) : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯ :=
  ⟨fun z ↦ (UnitAddTorus.mFourier n z).re, contMDiff_iff_contDiff_comp_ofEuclidean.mpr <| by
    rw [show ((fun z : UnitAddTorus (Fin d) ↦ (UnitAddTorus.mFourier n z).re) ∘
        ofEuclidean d) = fun y ↦ Real.cos (freqLinear d n y) from
      funext (mFourier_ofEuclidean_re d n)]
    exact Real.contDiff_cos.comp (freqLinear d n).contDiff⟩

/-- Unfolding formula for `UnitAddTorus.cosFourierMode`. -/
theorem cosFourierMode_def (d : ℕ) (n : Fin d → ℤ) :
    (cosFourierMode d n : UnitAddTorus (Fin d) → ℝ) = fun z ↦ (UnitAddTorus.mFourier n z).re :=
  (rfl)

/-- Pointwise evaluation of `UnitAddTorus.cosFourierMode`. -/
@[simp] theorem cosFourierMode_apply (d : ℕ) (n : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    cosFourierMode d n z = (UnitAddTorus.mFourier n z).re := (rfl)

/-- Smooth real sine Fourier mode `z ↦ Im(mFourier n z)` on `UnitAddTorus (Fin d)`. -/
def sinFourierMode (d : ℕ) (n : Fin d → ℤ) : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯ :=
  ⟨fun z ↦ (UnitAddTorus.mFourier n z).im, contMDiff_iff_contDiff_comp_ofEuclidean.mpr <| by
    rw [show ((fun z : UnitAddTorus (Fin d) ↦ (UnitAddTorus.mFourier n z).im) ∘
        ofEuclidean d) = fun y ↦ Real.sin (freqLinear d n y) from
      funext (mFourier_ofEuclidean_im d n)]
    exact Real.contDiff_sin.comp (freqLinear d n).contDiff⟩

/-- Unfolding formula for `UnitAddTorus.sinFourierMode`. -/
theorem sinFourierMode_def (d : ℕ) (n : Fin d → ℤ) :
    (sinFourierMode d n : UnitAddTorus (Fin d) → ℝ) = fun z ↦ (UnitAddTorus.mFourier n z).im :=
  (rfl)

/-- Pointwise evaluation of `UnitAddTorus.sinFourierMode`. -/
@[simp] theorem sinFourierMode_apply (d : ℕ) (n : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    sinFourierMode d n z = (UnitAddTorus.mFourier n z).im := (rfl)

/-- Lifting `cosFourierMode d n` along `ofEuclidean d` gives `cos (2π ∑ i, n_i y_i)`. -/
theorem cosFourierMode_ofEuclidean (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    cosFourierMode d n (ofEuclidean d y) =
      Real.cos (2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * y.ofLp i) := by
  rw [cosFourierMode_apply, mFourier_ofEuclidean_re, freqLinear_apply]

/-- Lifting `sinFourierMode d n` along `ofEuclidean d` gives `sin (2π ∑ i, n_i y_i)`. -/
theorem sinFourierMode_ofEuclidean (d : ℕ) (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    sinFourierMode d n (ofEuclidean d y) =
      Real.sin (2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * y.ofLp i) := by
  rw [sinFourierMode_apply, mFourier_ofEuclidean_im, freqLinear_apply]

@[simp] theorem cosFourierMode_zero (d : ℕ) : cosFourierMode d 0 = 1 := by
  ext z; simp [UnitAddTorus.mFourier_zero]

@[simp] theorem sinFourierMode_zero (d : ℕ) : sinFourierMode d 0 = 0 := by
  ext z; simp [UnitAddTorus.mFourier_zero]

@[simp] theorem cosFourierMode_neg (d : ℕ) (n : Fin d → ℤ) :
    cosFourierMode d (-n) = cosFourierMode d n := by ext z; simp [UnitAddTorus.mFourier_neg]

@[simp] theorem sinFourierMode_neg (d : ℕ) (n : Fin d → ℤ) :
    sinFourierMode d (-n) = -sinFourierMode d n := by ext z; simp [UnitAddTorus.mFourier_neg]

/-- Lexicographic positive half-lattice in `Fin d → ℤ`. -/
def posHalfLattice (d : ℕ) : Set (Fin d → ℤ) :=
  {n : Fin d → ℤ | ∃ i : Fin d, (∀ j < i, n j = 0) ∧ 0 < n i}

/-- Unfolding formula for `UnitAddTorus.posHalfLattice`. -/
theorem posHalfLattice_def (d : ℕ) :
    posHalfLattice d = {n : Fin d → ℤ | ∃ i : Fin d, (∀ j < i, n j = 0) ∧ 0 < n i} := (rfl)

/-- Membership characterization for `UnitAddTorus.posHalfLattice`. -/
theorem mem_posHalfLattice_iff (d : ℕ) (n : Fin d → ℤ) :
    n ∈ posHalfLattice d ↔ ∃ i : Fin d, (∀ j < i, n j = 0) ∧ 0 < n i := Iff.rfl

/-- Decidability of membership in `UnitAddTorus.posHalfLattice`. -/
instance instDecidableMemPosHalfLattice (d : ℕ) (n : Fin d → ℤ) :
    Decidable (n ∈ posHalfLattice d) :=
  decidable_of_iff (∃ i : Fin d, (∀ j < i, n j = 0) ∧ 0 < n i) (mem_posHalfLattice_iff d n).symm

@[simp] theorem zero_notMem_posHalfLattice (d : ℕ) : (0 : Fin d → ℤ) ∉ posHalfLattice d := by
  rintro ⟨_, _, hi⟩; simp at hi

/-- If `n ∈ posHalfLattice d`, then `-n ∉ posHalfLattice d`. -/
theorem neg_notMem_posHalfLattice {d : ℕ} {n : Fin d → ℤ} (hn : n ∈ posHalfLattice d) :
    -n ∉ posHalfLattice d := by
  rcases hn with ⟨i₁, hi₁, hpos₁⟩; rintro ⟨i₂, hi₂, hpos₂⟩
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have := hi₂ i₁ h; simp only [Pi.neg_apply, neg_eq_zero] at this; omega
  · simp only [Pi.neg_apply] at hpos₂; omega
  · have := hi₁ i₂ h; simp only [Pi.neg_apply] at hpos₂; omega

/-- `posHalfLattice d` and `-posHalfLattice d` are disjoint. -/
theorem posHalfLattice_disjoint_neg (d : ℕ) : Disjoint (posHalfLattice d) (-posHalfLattice d) :=
  Set.disjoint_left.mpr fun _ hn hneg ↦ neg_notMem_posHalfLattice hneg (by simpa using hn)

/-- Every `n : Fin d → ℤ` is either `0`, in `posHalfLattice d`, or in `-posHalfLattice d`. -/
theorem eq_zero_or_mem_posHalfLattice_or_neg_mem {d : ℕ} (n : Fin d → ℤ) :
    n = 0 ∨ n ∈ posHalfLattice d ∨ -n ∈ posHalfLattice d := by
  by_cases hn : n = 0; · exact Or.inl hn
  right; obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let S := Finset.univ.filter (n · ≠ 0)
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := S.min' hSne
  have hi₀ : n i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have h0 (j : Fin d) (hj : j < i₀) : n j = 0 := by_contra fun h ↦
    (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)).not_gt hj
  rcases lt_or_gt_of_ne hi₀ with hneg | hpos
  · exact Or.inr ⟨i₀, fun j hj ↦ by simp [h0 j hj], by simp; omega⟩
  · exact Or.inl ⟨i₀, h0, hpos⟩

/-- For `n ≠ 0`, `-n ∈ posHalfLattice d ↔ n ∉ posHalfLattice d`. -/
theorem neg_mem_posHalfLattice_iff {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) :
    -n ∈ posHalfLattice d ↔ n ∉ posHalfLattice d :=
  ⟨fun hneg hpos ↦ neg_notMem_posHalfLattice hpos hneg,
   fun hnot ↦ (eq_zero_or_mem_posHalfLattice_or_neg_mem n).resolve_left hn |>.resolve_left hnot⟩

end RealFourierModes

/-! ### Dual lattice frequencies, normalized trigonometric modes, and eigenfunctions -/

section LatticeFrequenciesAndModes

variable {d : ℕ}

/-- The dual lattice eigenvalue frequency `4π² ‖B⁻ᵀ n‖²` for `n : Fin d → ℤ`. -/
def latticeFreq (B : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ))‖ ^ 2

/-- Unfolding formula for `UnitAddTorus.latticeFreq`. -/
theorem latticeFreq_def (B : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℤ) :
    latticeFreq B n = 4 * Real.pi ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ))‖ ^ 2 :=
  (rfl)

/-- Quadratic-form formula `latticeFreq B n = 4π² n ⬝ᵥ (dualGram B *ᵥ n)`. -/
theorem latticeFreq_eq_dotProduct (B : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℤ) :
    latticeFreq B n =
      4 * Real.pi ^ 2 * ((fun i ↦ (n i : ℝ)) ⬝ᵥ (dualGram B *ᵥ fun i ↦ (n i : ℝ))) := by
  rw [latticeFreq_def, dotProduct_dualGram_mulVec]

/-- Every lattice frequency is nonnegative. -/
theorem latticeFreq_nonneg (B : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℤ) :
    0 ≤ latticeFreq B n := by rw [latticeFreq_def]; positivity

@[simp] theorem latticeFreq_zero (B : Matrix (Fin d) (Fin d) ℝ) : latticeFreq B 0 = 0 := by
  rw [latticeFreq_def, show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 from by ext; simp,
    Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero]; ring

@[simp] theorem latticeFreq_neg (B : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℤ) :
    latticeFreq B (-n) = latticeFreq B n := by
  rw [latticeFreq_def, latticeFreq_def,
    show (fun i ↦ ((-n) i : ℝ)) = -(fun i ↦ (n i : ℝ)) from by ext i; simp,
    Matrix.mulVec_neg, WithLp.toLp_neg, norm_neg]

/-- Scaling law for `latticeFreq` under `B ↦ c • B` (`c ≠ 0`). -/
theorem latticeFreq_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (n : Fin d → ℤ) : latticeFreq (c • B) n = (c ^ 2)⁻¹ * latticeFreq B n := by
  rw [latticeFreq_eq_dotProduct, latticeFreq_eq_dotProduct, dualGram_smul hB hc,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- For invertible `B` and `n ≠ 0`, `latticeFreq B n` is strictly positive. -/
theorem latticeFreq_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {n : Fin d → ℤ}
    (hn : n ≠ 0) : 0 < latticeFreq B n := by
  rw [latticeFreq_eq_dotProduct]
  have hpos := (posDef_dualGram hB).dotProduct_mulVec_pos
    (fun h0 ↦ hn (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h0 i)))
  simp only [star_trivial] at hpos; exact mul_pos (by positivity) hpos

/-- For invertible `B`, `latticeFreq B n = 0 ↔ n = 0`. -/
@[simp] theorem latticeFreq_eq_zero_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) : latticeFreq B n = 0 ↔ n = 0 :=
  ⟨fun h0 ↦ by by_contra hn; exact (latticeFreq_pos hB hn).ne' h0, fun h0 ↦ by simp [h0]⟩

private def liftSmooth {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯ :=
  ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
    u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩

/-- `L²(vol_{g_B})`-normalized real trigonometric eigenmode `ϕ_n` on `LatticeFlatTorus hB`. -/
def latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (n : Fin d → ℤ) :
    C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯ :=
  if n = 0 then Real.sqrt |B.det|⁻¹ • (1 : C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯)
  else if n ∈ posHalfLattice d then Real.sqrt (2 / |B.det|) • liftSmooth hB (cosFourierMode d n)
  else Real.sqrt (2 / |B.det|) • liftSmooth hB (sinFourierMode d n)

/-- Pointwise evaluation of `UnitAddTorus.latticeTrigMode`. -/
@[simp] theorem latticeTrigMode_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (z : LatticeFlatTorus hB) :
    latticeTrigMode hB n z = if n = 0 then Real.sqrt |B.det|⁻¹
      else if n ∈ posHalfLattice d then
        Real.sqrt (2 / |B.det|) * cosFourierMode d n z.ofWithMetric
      else Real.sqrt (2 / |B.det|) * sinFourierMode d n z.ofWithMetric := by
  by_cases h0 : n = 0
  · simp [latticeTrigMode, h0]
  · by_cases hpos : n ∈ posHalfLattice d <;>
    · simp only [latticeTrigMode, h0, hpos, ↓reduceIte, liftSmooth]; rfl

/-- Unfolding formula for `UnitAddTorus.latticeTrigMode`. -/
theorem latticeTrigMode_def {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (n : Fin d → ℤ) :
    (latticeTrigMode hB n : LatticeFlatTorus hB → ℝ) = if n = 0 then fun _ ↦ Real.sqrt |B.det|⁻¹
      else if n ∈ posHalfLattice d then
        fun z ↦ Real.sqrt (2 / |B.det|) * cosFourierMode d n z.ofWithMetric
      else fun z ↦ Real.sqrt (2 / |B.det|) * sinFourierMode d n z.ofWithMetric := by
  ext z; split_ifs <;> simp [*]

/-- Pointwise evaluation of `latticeTrigMode hB 0`. -/
theorem latticeTrigMode_zero_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (z : LatticeFlatTorus hB) : latticeTrigMode hB 0 z = Real.sqrt |B.det|⁻¹ := by simp

/-- Pointwise evaluation of `latticeTrigMode hB n` when `n ∈ posHalfLattice d`. -/
theorem latticeTrigMode_apply_of_mem_posHalfLattice {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {n : Fin d → ℤ} (hn : n ∈ posHalfLattice d) (z : LatticeFlatTorus hB) :
    latticeTrigMode hB n z = Real.sqrt (2 / |B.det|) * cosFourierMode d n z.ofWithMetric := by
  have hne : n ≠ 0 := by rintro rfl; exact zero_notMem_posHalfLattice d hn
  simp [hne, hn]

/-- Pointwise evaluation of `latticeTrigMode hB n` when `-n ∈ posHalfLattice d`. -/
theorem latticeTrigMode_apply_of_neg_mem_posHalfLattice {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {n : Fin d → ℤ} (hn : -n ∈ posHalfLattice d) (z : LatticeFlatTorus hB) :
    latticeTrigMode hB n z = Real.sqrt (2 / |B.det|) * sinFourierMode d n z.ofWithMetric := by
  have hne : n ≠ 0 := by rintro rfl; simp at hn
  simp [hne, (neg_mem_posHalfLattice_iff hne).1 hn]

private lemma fderiv_snd_comp_freqLinear (d : ℕ) (n : Fin d → ℤ) {g g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ t : ℝ, HasDerivAt g (g₁ t) t) (hg₂ : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t)
    (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fderiv ℝ (fun x ↦ g (freqLinear d n x))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      4 * Real.pi ^ 2 * (n i : ℝ) * (n j : ℝ) * g₂ (freqLinear d n y) := by
  let L := freqLinear d n
  have hfd1 : fderiv ℝ (fun x ↦ g (L x)) = fun x ↦ g₁ (L x) • L := by
    ext x v; have h1 := ((hg₁ (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ g (L x)) x = g₁ (L x) • L at h1; rw [h1]
  have h2 : HasFDerivAt (fun x ↦ g₁ (L x)) (g₂ (L y) • L) y :=
    (hg₂ (L y)).comp_hasFDerivAt y L.hasFDerivAt
  rw [hfd1, (h2.smul_const L).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, L, freqLinear_apply,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

private lemma neg_laplaceBeltrami_trig {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) {u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯} {g g₁ : ℝ → ℝ}
    (hg₁ : ∀ t, HasDerivAt g (g₁ t) t) (hg₂ : ∀ t, HasDerivAt g₁ (-g t) t)
    (hu : ∀ y : EuclideanSpace ℝ (Fin d), u (ofEuclidean d y) = g (freqLinear d n y))
    (z : LatticeFlatTorus hB) :
    -laplaceBeltrami (TorusModel d)
        ((u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) z =
      latticeFreq B n * u z.ofWithMetric := by
  obtain ⟨y, hy⟩ := surjective_ofEuclidean d z.ofWithMetric
  have hz : z = WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y) :=
    WithMetric.ofWithMetric_injective (by simpa using hy.symm)
  subst hz
  rw [laplaceBeltrami_latticeTorus_eq_sum hB
    ((u.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)).contMDiffAt,
    show ((u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) ∘
        WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d =
      fun x ↦ g (freqLinear d n x) from funext fun x ↦ hu x]
  simp_rw [fderiv_snd_comp_freqLinear d n hg₁ hg₂, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [latticeFreq_eq_dotProduct]
  simp only [← dualGram_def, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, ← hu y]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Eigenfunction equation for `cosFourierMode d n` on `LatticeFlatTorus hB`. -/
theorem neg_laplaceBeltrami_cosFourierMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (z : LatticeFlatTorus hB) :
    -laplaceBeltrami (TorusModel d)
        ((cosFourierMode d n : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) z =
      latticeFreq B n * cosFourierMode d n z.ofWithMetric :=
  neg_laplaceBeltrami_trig hB n Real.hasDerivAt_cos (fun t ↦ (Real.hasDerivAt_sin t).neg)
    (fun y ↦ by rw [cosFourierMode_ofEuclidean, freqLinear_apply]) z

/-- Eigenfunction equation for `sinFourierMode d n` on `LatticeFlatTorus hB`. -/
theorem neg_laplaceBeltrami_sinFourierMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (z : LatticeFlatTorus hB) :
    -laplaceBeltrami (TorusModel d)
        ((sinFourierMode d n : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) z =
      latticeFreq B n * sinFourierMode d n z.ofWithMetric :=
  neg_laplaceBeltrami_trig hB n Real.hasDerivAt_sin Real.hasDerivAt_cos
    (fun y ↦ by rw [sinFourierMode_ofEuclidean, freqLinear_apply]) z

/-- Eigenfunction equation for `latticeTrigMode hB n`: `-Δ_{g_B}(ϕ_n) = latticeFreq B n * ϕ_n`. -/
theorem neg_laplaceBeltrami_latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (z : LatticeFlatTorus hB) :
    -laplaceBeltrami (TorusModel d) (latticeTrigMode hB n : LatticeFlatTorus hB → ℝ) z =
      latticeFreq B n * latticeTrigMode hB n z := by
  have hsmul (c : ℝ) (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
      -laplaceBeltrami (TorusModel d)
          (c • ((u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric)) z =
        c * -laplaceBeltrami (TorusModel d)
          ((u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) z := by
    rw [TauCeti.Manifold.laplaceBeltrami_smul (TorusModel d) c
      ((u.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)) z]; ring
  by_cases h0 : n = 0
  · subst h0
    have hf : (latticeTrigMode hB 0 : LatticeFlatTorus hB → ℝ) =
        Real.sqrt |B.det|⁻¹ • fun _ : LatticeFlatTorus hB ↦ (1 : ℝ) := by ext w; simp
    rw [hf, TauCeti.Manifold.laplaceBeltrami_smul (TorusModel d) _ (contMDiff_const (n := 2)) z,
      TauCeti.Manifold.laplaceBeltrami_const]; simp
  · by_cases hpos : n ∈ posHalfLattice d
    · have hf : (latticeTrigMode hB n : LatticeFlatTorus hB → ℝ) = Real.sqrt (2 / |B.det|) •
          ((cosFourierMode d n : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) := by
        ext w; simp [h0, hpos]
      nth_rw 1 [hf]; rw [hsmul, neg_laplaceBeltrami_cosFourierMode hB n z,
        latticeTrigMode_apply_of_mem_posHalfLattice hB hpos]; ring
    · have hf : (latticeTrigMode hB n : LatticeFlatTorus hB → ℝ) = Real.sqrt (2 / |B.det|) •
          ((sinFourierMode d n : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric) := by
        ext w; simp [h0, hpos]
      nth_rw 1 [hf]; rw [hsmul, neg_laplaceBeltrami_sinFourierMode hB n z,
        latticeTrigMode_apply, ite_eq_right h0, ite_eq_right hpos]; ring

end LatticeFrequenciesAndModes

/-! ### Orthonormality, Parseval's identity, and Sobolev `H¹` diagonalization -/

section OrthonormalityAndParseval

variable {d : ℕ}

private lemma integrable_mFourier (n : Fin d → ℤ) :
    Integrable (fun z : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier n z) volume :=
  (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_smoothTorus (f : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    Integrable (fun z : UnitAddTorus (Fin d) ↦ f z) volume :=
  (map_continuous f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_mFourier_haar (n : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier n x = if n = 0 then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 n
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, one_apply,
    map_one, mul_one, eq_comm (a := (0 : Fin d → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]; rfl

private lemma integral_cosFourierMode (n : Fin d → ℤ) :
    ∫ z : UnitAddTorus (Fin d), cosFourierMode d n z = if n = 0 then 1 else 0 := by
  have h := congrArg Complex.reCLM (integral_mFourier_haar n)
  rw [← Complex.reCLM.integral_comp_comm (integrable_mFourier n)] at h
  change ∫ z : UnitAddTorus (Fin d), cosFourierMode d n z = _ at h; rw [h]; split_ifs <;> simp

private lemma integral_sinFourierMode (n : Fin d → ℤ) :
    ∫ z : UnitAddTorus (Fin d), sinFourierMode d n z = 0 := by
  have h := congrArg Complex.imCLM (integral_mFourier_haar n)
  rw [← Complex.imCLM.integral_comp_comm (integrable_mFourier n)] at h
  change ∫ z : UnitAddTorus (Fin d), sinFourierMode d n z = _ at h; rw [h]; split_ifs <;> simp

private lemma integral_cos_mul_cos (n m : Fin d → ℤ) :
    ∫ z : UnitAddTorus (Fin d), cosFourierMode d n z * cosFourierMode d m z =
      ((if n + m = 0 then (1 : ℝ) else 0) + (if n - m = 0 then 1 else 0)) / 2 := by
  rw [show (fun z : UnitAddTorus (Fin d) ↦ cosFourierMode d n z * cosFourierMode d m z) =
      fun z ↦ (cosFourierMode d (n + m) z + cosFourierMode d (n - m) z) / 2 from funext fun z ↦
        by simp [UnitAddTorus.mFourier_add, sub_eq_add_neg, UnitAddTorus.mFourier_neg]; ring,
    integral_div, integral_add (integrable_smoothTorus _) (integrable_smoothTorus _),
    integral_cosFourierMode, integral_cosFourierMode]

private lemma integral_sin_mul_sin (n m : Fin d → ℤ) :
    ∫ z : UnitAddTorus (Fin d), sinFourierMode d n z * sinFourierMode d m z =
      ((if n - m = 0 then (1 : ℝ) else 0) - (if n + m = 0 then 1 else 0)) / 2 := by
  rw [show (fun z : UnitAddTorus (Fin d) ↦ sinFourierMode d n z * sinFourierMode d m z) =
      fun z ↦ (cosFourierMode d (n - m) z - cosFourierMode d (n + m) z) / 2 from funext fun z ↦
        by simp [UnitAddTorus.mFourier_add, sub_eq_add_neg, UnitAddTorus.mFourier_neg]; ring,
    integral_div, integral_sub (integrable_smoothTorus _) (integrable_smoothTorus _),
    integral_cosFourierMode, integral_cosFourierMode]

private lemma integral_cos_mul_sin (n m : Fin d → ℤ) :
    ∫ z : UnitAddTorus (Fin d), cosFourierMode d n z * sinFourierMode d m z = 0 := by
  rw [show (fun z : UnitAddTorus (Fin d) ↦ cosFourierMode d n z * sinFourierMode d m z) =
      fun z ↦ (sinFourierMode d (n + m) z - sinFourierMode d (n - m) z) / 2 from funext fun z ↦
        by simp [UnitAddTorus.mFourier_add, sub_eq_add_neg, UnitAddTorus.mFourier_neg],
    integral_div, integral_sub (integrable_smoothTorus _) (integrable_smoothTorus _),
    integral_sinFourierMode, integral_sinFourierMode, sub_self, zero_div]

private lemma integral_sqrt_two_div_mul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (f g : UnitAddTorus (Fin d) → ℝ) :
    ∫ z : UnitAddTorus (Fin d),
        (Real.sqrt (2 / |B.det|) * f z) * (Real.sqrt (2 / |B.det|) * g z) =
      (2 / |B.det|) * ∫ z : UnitAddTorus (Fin d), f z * g z := by
  have hsq : Real.sqrt (2 / |B.det|) * Real.sqrt (2 / |B.det|) = 2 / |B.det| :=
    Real.mul_self_sqrt (by positivity)
  simp_rw [mul_mul_mul_comm (Real.sqrt (2 / |B.det|)) _ (Real.sqrt (2 / |B.det|)), hsq,
    integral_const_mul]

/-- `L²(vol_{g_B})`-orthonormality of `latticeTrigMode hB` in integral form. -/
theorem integral_mul_latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n m : Fin d → ℤ) :
    ∫ z : LatticeFlatTorus hB, latticeTrigMode hB n z * latticeTrigMode hB m z
        ∂TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) =
      if n = m then 1 else 0 := by
  rw [integral_riemannianVolume_latticeTorus hB, smul_eq_mul]
  have hdet : 0 < |B.det| := abs_pos.mpr hB
  have h0_nz {k : Fin d → ℤ} (hk : k ≠ 0) :
      ∫ z : UnitAddTorus (Fin d),
        latticeTrigMode hB 0 (WithMetric.toWithMetric (latticeFlatMetric hB) z) *
          latticeTrigMode hB k (WithMetric.toWithMetric (latticeFlatMetric hB) z) = 0 := by
    rcases (eq_zero_or_mem_posHalfLattice_or_neg_mem k).resolve_left hk with h | h
    · simp only [latticeTrigMode_zero_apply, latticeTrigMode_apply_of_mem_posHalfLattice hB h,
        ← mul_assoc, integral_const_mul, integral_cosFourierMode,
        ite_eq_right_iff.mpr (absurd · hk), mul_zero]
    · simp only [latticeTrigMode_zero_apply, latticeTrigMode_apply_of_neg_mem_posHalfLattice hB h,
        ← mul_assoc, integral_const_mul, integral_sinFourierMode, mul_zero]
  by_cases hn0 : n = 0
  · subst hn0; by_cases hm0 : m = 0
    · subst hm0; simp only [↓reduceIte, latticeTrigMode_zero_apply, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← sq, Real.sq_sqrt (inv_nonneg.mpr hdet.le),
        mul_inv_cancel₀ hdet.ne']
    · rw [ite_eq_right (Ne.symm hm0), h0_nz hm0, mul_zero]
  · by_cases hm0 : m = 0
    · subst hm0; simp_rw [mul_comm (latticeTrigMode hB n _)]
      rw [ite_eq_right hn0, h0_nz hn0, mul_zero]
    · rcases (eq_zero_or_mem_posHalfLattice_or_neg_mem n).resolve_left hn0 with hn_p | hn_n <;>
        rcases (eq_zero_or_mem_posHalfLattice_or_neg_mem m).resolve_left hm0 with hm_p | hm_n
      · have hsum : n + m ≠ 0 := fun h0 ↦
          neg_notMem_posHalfLattice hm_p ((eq_neg_of_add_eq_zero_left h0) ▸ hn_p)
        simp only [latticeTrigMode_apply_of_mem_posHalfLattice hB hn_p,
          latticeTrigMode_apply_of_mem_posHalfLattice hB hm_p, integral_sqrt_two_div_mul hB,
          integral_cos_mul_cos, hsum, ↓reduceIte, zero_add]
        by_cases hnm : n = m
        · subst hnm; simp only [sub_self, ↓reduceIte]; field_simp [hdet.ne']
        · simp [hnm, sub_ne_zero.mpr hnm]
      · rw [ite_eq_right (by rintro rfl; exact neg_notMem_posHalfLattice hn_p hm_n)]
        simp only [latticeTrigMode_apply_of_mem_posHalfLattice hB hn_p,
          latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hm_n,
          integral_sqrt_two_div_mul hB, integral_cos_mul_sin, mul_zero]
      · simp_rw [mul_comm (latticeTrigMode hB n _)]
        rw [ite_eq_right (by rintro rfl; exact neg_notMem_posHalfLattice hm_p hn_n)]
        simp only [latticeTrigMode_apply_of_mem_posHalfLattice hB hm_p,
          latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hn_n,
          integral_sqrt_two_div_mul hB, integral_cos_mul_sin, mul_zero]
      · have hsum : n + m ≠ 0 := fun h0 ↦
          neg_notMem_posHalfLattice hn_n ((eq_neg_of_add_eq_zero_right h0) ▸ hm_n)
        simp only [latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hn_n,
          latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hm_n, integral_sqrt_two_div_mul hB,
          integral_sin_mul_sin, hsum, ↓reduceIte, sub_zero]
        by_cases hnm : n = m
        · subst hnm; simp only [sub_self, ↓reduceIte]; field_simp [hdet.ne']
        · simp [hnm, sub_ne_zero.mpr hnm]

/-- Orthonormality of `latticeTrigMode hB` in
`Lp ℝ 2 (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB))`. -/
theorem orthonormal_latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Orthonormal ℝ (fun n : Fin d → ℤ ↦
      ContinuousMap.toLp (E :=
        ℝ) 2 (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)) ℝ
        (ContinuousMap.ofClass (latticeTrigMode hB n))) := by
  rw [orthonormal_iff_ite]; intro n m; rw [ContinuousMap.inner_toLp]
  simp only [conj_trivial, mul_comm]; exact integral_mul_latticeTrigMode hB n m

private lemma orthogonal_latticeTrigMode_eq_bot {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    (Submodule.span ℝ (Set.range fun n : Fin d → ℤ ↦ ContinuousMap.toLp (E := ℝ) 2
      (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)) ℝ
      (ContinuousMap.ofClass (latticeTrigMode hB n))))ᗮ = ⊥ := by
  let μB := TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)
  rw [Submodule.eq_bot_iff]; intro y hy
  let g : UnitAddTorus (Fin d) → ℝ := fun z ↦ y (WithMetric.toWithMetric (latticeFlatMetric hB) z)
  have hdet : 0 < |B.det| := abs_pos.mpr hB
  have hmap : MemLp (y : LatticeFlatTorus hB → ℝ) 2
      (Measure.map (WithMetric.toWithMetric (latticeFlatMetric hB)) volume) :=
    (Lp.memLp y).of_measure_le_smul (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hdet).ne') (by
      rw [riemannianVolume_latticeTorus_eq hB, smul_smul, ← ENNReal.ofReal_inv_of_pos hdet,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet.le), inv_mul_cancel₀ hdet.ne',
        ENNReal.ofReal_one, one_smul])
  have hg_memLp : MemLp g 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (memLp_map_measure_iff hmap.aestronglyMeasurable
      (by simpa only [WithMetric.coe_homeomorph_symm] using (WithMetric.homeomorph
        (latticeFlatMetric hB)).symm.measurableEmbedding.measurable.aemeasurable)).mp hmap
  have hint_g (n : Fin d → ℤ) : ∫ z : UnitAddTorus (Fin d),
      latticeTrigMode hB n (WithMetric.toWithMetric (latticeFlatMetric hB) z) * g z = 0 := by
    have hortho := (Submodule.mem_orthogonal _ _).mp hy _ (Submodule.subset_span ⟨n, rfl⟩)
    have hae : (fun z : LatticeFlatTorus hB ↦ inner ℝ (ContinuousMap.toLp (E := ℝ) 2 μB ℝ
          (ContinuousMap.ofClass (latticeTrigMode hB n)) z) (y z)) =ᵐ[μB]
        fun z : LatticeFlatTorus hB ↦ latticeTrigMode hB n z * y z := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (E := ℝ) μB (𝕜 := ℝ)
        (ContinuousMap.ofClass (latticeTrigMode hB n))] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [L2.inner_def, integral_congr_ae hae, integral_riemannianVolume_latticeTorus hB,
      smul_eq_mul] at hortho
    exact (mul_eq_zero.mp hortho).resolve_left hdet.ne'
  have hsq2 : Real.sqrt (2 / |B.det|) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos_zero (n : Fin d → ℤ) :
      ∫ z : UnitAddTorus (Fin d), cosFourierMode d n z * g z = 0 := by
    rcases eq_zero_or_mem_posHalfLattice_or_neg_mem n with rfl | hn | hn
    · have h0 := hint_g 0; simp only [latticeTrigMode_zero_apply, integral_const_mul] at h0
      simpa using (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (inv_pos.mpr hdet)).ne'
    · have h1 := hint_g n; simp only [latticeTrigMode_apply_of_mem_posHalfLattice hB hn,
        mul_assoc, integral_const_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left hsq2
    · have h1 := hint_g (-n); simp only [latticeTrigMode_apply_of_mem_posHalfLattice hB hn,
        cosFourierMode_neg, mul_assoc, integral_const_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hsq2
  have hsin_zero (n : Fin d → ℤ) :
      ∫ z : UnitAddTorus (Fin d), sinFourierMode d n z * g z = 0 := by
    rcases eq_zero_or_mem_posHalfLattice_or_neg_mem n with rfl | hn | hn
    · simp
    · have hnn : -(-n) ∈ posHalfLattice d := by simpa using hn
      have h1 := hint_g (-n); simp only [latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hnn,
        sinFourierMode_neg, ContMDiffMap.coe_neg, Pi.neg_apply, mul_neg, neg_mul, integral_neg,
        mul_assoc, integral_const_mul, neg_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hsq2
    · have h1 := hint_g n; simp only [latticeTrigMode_apply_of_neg_mem_posHalfLattice hB hn,
        mul_assoc, integral_const_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left hsq2
  let gC : UnitAddTorus (Fin d) → ℂ := fun z ↦ (g z : ℂ)
  have hgC_mem : MemLp gC 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) :=
    Complex.ofRealCLM.comp_memLp' (by rwa [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle])
  let GLp := hgC_mem.toLp gC
  have hae_glp : (GLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] gC := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact MemLp.coeFn_toLp hgC_mem
  have hmfc_zero (n : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (GLp : UnitAddTorus (Fin d) → ℂ) n = 0 := by
    have hae : (fun z : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier (-n) z • GLp z) =ᵐ[
        volume] fun z ↦ UnitAddTorus.mFourier (-n) z * (g z : ℂ) := by
      filter_upwards [hae_glp] with z hz; rw [hz, smul_eq_mul]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hae]
    have hF : Integrable (fun z ↦ UnitAddTorus.mFourier (-n) z * (g z : ℂ)) :=
      (Complex.ofRealCLM.integrable_comp (hg_memLp.integrable one_le_two)).bdd_mul
        (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦
          ((UnitAddTorus.mFourier (-n)).norm_coe_le_norm z).trans_eq UnitAddTorus.mFourier_norm)
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF]
      simpa [UnitAddTorus.mFourier_neg] using hcos_zero n
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hF]
      simpa [UnitAddTorus.mFourier_neg, neg_mul, integral_neg] using hsin_zero n
  have hint_g_sq0 : ∫ t : UnitAddTorus (Fin d), g t ^ 2 = 0 := by
    have h0 : HasSum (fun _ : Fin d → ℤ ↦ (0 : ℝ))
        (∫ t : UnitAddTorus (Fin d), ‖(GLp : UnitAddTorus (Fin d) → ℂ) t‖ ^ 2
          ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle)) := by
      convert UnitAddTorus.hasSum_sq_mFourierCoeff GLp using 2 with n; simp [hmfc_zero n]
    have hint_glp0 :
        ∫ t : UnitAddTorus (Fin d), ‖(GLp : UnitAddTorus (Fin d) → ℂ) t‖ ^ 2 = 0 := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h0.unique hasSum_zero
    have hae_sq : (fun t : UnitAddTorus (Fin d) ↦ ‖(GLp : UnitAddTorus (Fin d) → ℂ) t‖ ^ 2) =ᵐ[
        volume] fun t ↦ g t ^ 2 := by
      filter_upwards [hae_glp] with t ht; simp [ht, gC, Real.norm_eq_abs, sq_abs]
    rwa [integral_congr_ae hae_sq] at hint_glp0
  have hnorm_y0 : ‖y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, show (fun z : LatticeFlatTorus hB ↦
        inner ℝ (y z) (y z)) = fun z ↦ y z ^ 2 from funext fun z ↦ by simp,
      integral_riemannianVolume_latticeTorus hB, smul_eq_mul]
    change |B.det| * ∫ z : UnitAddTorus (Fin d), g z ^ 2 = 0; rw [hint_g_sq0, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_y0)

/-- The `L²(vol_{g_B})`-orthonormal Hilbert basis of `LatticeFlatTorus hB`. -/
def latticeTrigHilbertBasis {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    HilbertBasis (Fin d → ℤ) ℝ
      (Lp ℝ 2 (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_latticeTrigMode hB)
    (orthogonal_latticeTrigMode_eq_bot hB)

/-- Evaluation of `UnitAddTorus.latticeTrigHilbertBasis` on `n : Fin d → ℤ`. -/
@[simp] theorem coe_latticeTrigHilbertBasis {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) :
    latticeTrigHilbertBasis hB n = ContinuousMap.toLp (E := ℝ) 2
      (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)) ℝ
      (ContinuousMap.ofClass (latticeTrigMode hB n)) := by simp [latticeTrigHilbertBasis]

/-- Parseval's identity in `L²(vol_{g_B})` for `latticeTrigMode hB`. -/
theorem hasSum_sq_fourierCoeff_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (f : Lp ℝ 2 (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB))) :
    HasSum (fun n : Fin d → ℤ ↦ ⟪ContinuousMap.toLp (E := ℝ) 2
      (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)) ℝ
      (ContinuousMap.ofClass (latticeTrigMode hB n)), f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
  have h := (latticeTrigHilbertBasis hB).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_; rw [coe_latticeTrigHilbertBasis, real_inner_comm f _, sq]

/-- Parseval identity for the mass form of `w ∈ SobolevH1 (TorusModel d) (LatticeFlatTorus hB)`. -/
theorem hasSum_massForm_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (w : SobolevH1 (TorusModel d) (LatticeFlatTorus hB)) :
    HasSum (fun n : Fin d → ℤ ↦
      SobolevH1.massForm (SobolevH1.ofSmooth (latticeTrigMode hB n)) w ^ 2)
      (SobolevH1.massForm w w) := by
  simp_rw [SobolevH1.massForm_apply, SobolevH1.toLp_ofSmooth, real_inner_self_eq_norm_sq]
  exact hasSum_sq_fourierCoeff_latticeTorus hB (SobolevH1.toLp w)

private lemma dirichletForm_latticeTrigMode_right {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (w : SobolevH1 (TorusModel d) (LatticeFlatTorus hB)) :
    SobolevH1.dirichletForm w (SobolevH1.ofSmooth (latticeTrigMode hB n)) =
      latticeFreq B n * SobolevH1.massForm (SobolevH1.ofSmooth (latticeTrigMode hB n)) w := by
  rw [SobolevH1.dirichletForm_ofSmooth_right, SobolevH1.massForm_apply, SobolevH1.toLp_ofSmooth,
    real_inner_comm, ← SobolevH1.toLp_ofSmooth, SobolevH1.inner_toLp_ofSmooth_right,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [neg_laplaceBeltrami_latticeTrigMode hB n z]; ring)

private lemma inner_H1_latticeTrigMode_right {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) (w : SobolevH1 (TorusModel d) (LatticeFlatTorus hB)) :
    ⟪w, SobolevH1.ofSmooth (latticeTrigMode hB n)⟫_ℝ = (1 + latticeFreq B n) *
      SobolevH1.massForm (SobolevH1.ofSmooth (latticeTrigMode hB n)) w := by
  rw [show ⟪w, SobolevH1.ofSmooth (latticeTrigMode hB n)⟫_ℝ =
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth (latticeTrigMode hB n)) +
        SobolevH1.massForm w (SobolevH1.ofSmooth (latticeTrigMode hB n)) from by
    rw [SobolevH1.dirichletForm_apply, SobolevH1.massForm_apply]; ring,
    dirichletForm_latticeTrigMode_right, SobolevH1.massForm_comm]; ring

private lemma orthonormal_H1_latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Orthonormal ℝ (fun n : Fin d → ℤ ↦
      (Real.sqrt (1 + latticeFreq B n))⁻¹ • SobolevH1.ofSmooth (latticeTrigMode hB n)) := by
  rw [orthonormal_iff_ite]; intro n m
  rw [inner_smul_left, inner_smul_right, inner_H1_latticeTrigMode_right hB m,
    SobolevH1.massForm_apply, SobolevH1.toLp_ofSmooth, SobolevH1.toLp_ofSmooth,
    (orthonormal_iff_ite.mp (orthonormal_latticeTrigMode hB)) m n]
  by_cases hnm : n = m
  · subst hnm
    have hp : 0 < 1 + latticeFreq B n := add_pos_of_pos_of_nonneg one_pos (latticeFreq_nonneg B n)
    simp only [↓reduceIte, mul_one, conj_trivial]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp [hnm, Ne.symm hnm]

private lemma orthogonal_H1_latticeTrigMode_eq_bot {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    (Submodule.span ℝ (Set.range fun n : Fin d → ℤ ↦
      (Real.sqrt (1 + latticeFreq B n))⁻¹ • SobolevH1.ofSmooth (latticeTrigMode hB n)))ᗮ =
      ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  have hmem : SobolevH1.toLp w ∈ (Submodule.span ℝ (Set.range fun n : Fin d → ℤ ↦
      ContinuousMap.toLp (E :=
        ℝ) 2 (TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB)) ℝ
        (ContinuousMap.ofClass (latticeTrigMode hB n))))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨n, rfl⟩ := h
      have h1 := (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [inner_smul_left, conj_trivial, real_inner_comm, inner_H1_latticeTrigMode_right hB n w,
        SobolevH1.massForm_apply, SobolevH1.toLp_ofSmooth] at h1
      have hp : 0 < 1 + latticeFreq B n :=
        add_pos_of_pos_of_nonneg one_pos (latticeFreq_nonneg B n)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
        (inv_ne_zero (Real.sqrt_pos.mpr hp).ne'))).resolve_left hp.ne'
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
  rw [orthogonal_latticeTrigMode_eq_bot hB, Submodule.mem_bot] at hmem
  exact SobolevH1.toLp_injective (by simpa using hmem)

/-- Diagonalization of the Sobolev `H¹` Dirichlet form on `LatticeFlatTorus hB` in
`latticeTrigMode`. -/
theorem hasSum_dirichletForm_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (w : SobolevH1 (TorusModel d) (LatticeFlatTorus hB)) :
    HasSum (fun n : Fin d → ℤ ↦
      latticeFreq B n * SobolevH1.massForm (SobolevH1.ofSmooth (latticeTrigMode hB n)) w ^ 2)
      (SobolevH1.dirichletForm w w) := by
  let bH1 := HilbertBasis.mkOfOrthogonalEqBot (orthonormal_H1_latticeTrigMode hB)
    (orthogonal_H1_latticeTrigMode_eq_bot hB)
  have hH1 : HasSum (fun n : Fin d → ℤ ↦ (1 + latticeFreq B n) *
      SobolevH1.massForm (SobolevH1.ofSmooth (latticeTrigMode hB n)) w ^ 2) (‖w‖ ^ 2) := by
    refine (real_inner_self_eq_norm_sq w ▸ bH1.hasSum_inner_mul_inner w w).congr_fun fun n ↦ ?_
    have hcoe : bH1 n = (Real.sqrt (1 + latticeFreq B n))⁻¹ •
        SobolevH1.ofSmooth (latticeTrigMode hB n) := by simp [bH1]
    rw [real_inner_comm (bH1 n) w, ← sq, hcoe, inner_smul_left, conj_trivial,
      real_inner_comm w _, inner_H1_latticeTrigMode_right hB n w]
    have hp : 0 < 1 + latticeFreq B n := add_pos_of_pos_of_nonneg one_pos (latticeFreq_nonneg B n)
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp.le]; field_simp [hp.ne']
  have hsub := hH1.sub (hasSum_massForm_latticeTorus hB w)
  rw [SobolevH1.norm_sq_eq_dirichletForm_add, ← real_inner_self_eq_norm_sq,
    ← SobolevH1.massForm_apply, add_sub_cancel_right] at hsub
  exact hsub.congr_fun fun n ↦ by ring

end OrthonormalityAndParseval

/-! ### Coercivity, finite sublevel sets, monotone bijection, and spectral identification -/

section SpectralIdentification

variable {d : ℕ}

private lemma norm_mulVecEuclideanCLM_le_frob (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖mulVecEuclideanCLM M‖ ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, M i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, M i j ^ 2) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, M i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, hsq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [mulVecEuclideanCLM_ofLp, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Coercivity of `latticeFreq B`: there exists `c > 0` with `c * ∑ i, n_i² ≤ latticeFreq B n`. -/
theorem latticeFreq_ge_mul_norm_sq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∃ c > 0, ∀ n : Fin d → ℤ, c * ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ latticeFreq B n := by
  let C : ℝ := 1 + ‖mulVecEuclideanCLM Bᵀ‖ ^ 2; have hC : 0 < C := by positivity
  refine ⟨4 * Real.pi ^ 2 / C, by positivity, fun n ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (n i : ℝ))
  have hv_sq : ∑ i : Fin d, (n i : ℝ) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
  have hv_eq : v = mulVecEuclideanCLM Bᵀ (mulVecEuclideanCLM B⁻¹ᵀ v) := by
    ext i; simp only [mulVecEuclideanCLM_ofLp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one, one_mulVec]
  have h1 : ‖v‖ ≤ ‖mulVecEuclideanCLM Bᵀ‖ * ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ := by
    nth_rw 1 [hv_eq]; exact (mulVecEuclideanCLM Bᵀ).le_opNorm _
  have hnorm_le : ‖v‖ ^ 2 ≤ C * ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans <| by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hv_sq, latticeFreq_def, show WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ)) =
      mulVecEuclideanCLM B⁻¹ᵀ v from by ext i; simp [mulVecEuclideanCLM_ofLp, v],
    div_mul_eq_mul_div, div_le_iff₀ hC]; nlinarith [sq_nonneg Real.pi]

/-- Every sublevel set `{n : Fin d → ℤ | latticeFreq B n ≤ R}` is finite when `B.det ≠ 0`. -/
theorem finite_latticeFreq_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (R : ℝ) :
    {n : Fin d → ℤ | latticeFreq B n ≤ R}.Finite := by
  obtain ⟨c, hc_pos, hc⟩ := latticeFreq_ge_mul_norm_sq hB
  let M : ℤ := ↑(Nat.ceil (max 0 (R / c)))
  refine (Set.Finite.pi fun _ : Fin d ↦ (Finset.Icc (-M) M).finite_toSet).subset fun n hn i _ ↦ ?_
  have hsq : (n i : ℝ) ^ 2 ≤ max 0 (R / c) :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j : ℝ)) (Finset.mem_univ i)).trans
      (((le_div_iff₀' hc_pos).mpr ((hc n).trans hn)).trans (le_max_right _ _))
  have habs_int : |n i| ≤ n i ^ 2 := by
    rcases eq_or_ne (n i) 0 with h0 | hne; · simp [h0]
    simpa [← sq, sq_abs] using mul_le_mul_of_nonneg_left (Int.one_le_abs hne) (abs_nonneg (n i))
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp <| by
    exact_mod_cast ((show (|n i| : ℝ) ≤ (n i : ℝ) ^ 2 by exact_mod_cast habs_int).trans
      (hsq.trans (Nat.le_ceil _)))))

private lemma exists_equiv_nat_monotone {α : Type*} [Countable α] [Infinite α]
    (f : α → ℝ) (hf : ∀ R : ℝ, {x : α | f x ≤ R}.Finite) :
    ∃ σ : ℕ ≃ α, Monotone (f ∘ σ) := by
  classical
  let e := Encodable.ofCountable α
  let key : α → Lex (ℝ × ℕ) := fun x ↦ toLex (f x, e.encode x)
  have hkey : Injective key := fun _ _ h ↦
    e.encode_injective (congrArg (fun p : Lex (ℝ × ℕ) ↦ (ofLex p).2) h)
  let below : α → Finset α := fun y ↦ (hf (f y)).toFinset.filter (fun x ↦ key x < key y)
  have hmem {x y} : x ∈ below y ↔ key x < key y := by
    simp only [below, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Prod.Lex.toLex_lt_toLex.mp h).elim le_of_lt (·.1.le), h⟩⟩
  let rank : α → ℕ := fun y ↦ (below y).card
  have hlt {x y} (h : key x < key y) : rank x < rank y := Finset.card_lt_card <|
    Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hz ↦ hmem.mpr ((hmem.mp hz).trans h),
      fun heq ↦ (lt_irrefl _) (hmem.mp (heq ▸ hmem.mpr h))⟩
  have hinj : Injective rank := fun x y hxy ↦ (lt_trichotomy (key x) (key y)).elim
    (fun h ↦ absurd hxy (hlt h).ne) (·.elim (fun h ↦ hkey h) fun h ↦ absurd hxy (hlt h).ne')
  have hpred (y : α) (hy : 0 < rank y) : ∃ m : α, rank m = rank y - 1 := by
    obtain ⟨m, hm_bel, hm_max⟩ := Finset.exists_max_image (below y) key (Finset.card_pos.mp hy)
    have heq : below m = (below y).erase m := by
      ext z; rw [Finset.mem_erase, hmem, hmem]
      exact ⟨fun h ↦ ⟨fun e' ↦ (lt_irrefl _) (e' ▸ h), h.trans (hmem.mp hm_bel)⟩,
        fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (hm_max z (hmem.mpr h2)) (fun e' ↦ h1 (hkey e'))⟩
    exact ⟨m, by
      change (below m).card = (below y).card - 1; rw [heq, Finset.card_erase_of_mem hm_bel]⟩
  have hsurj : Surjective rank := fun k ↦ by
    obtain ⟨_, ⟨y, rfl⟩, _⟩ := (Set.infinite_range_of_injective hinj).exists_gt k
    have hstep (n : ℕ) : ∀ y : α, rank y = k + n → ∃ x : α, rank x = k := by
      induction n with
      | zero => exact fun y hy0 ↦ ⟨y, by simpa using hy0⟩
      | succ n ih => exact fun y _ ↦ let ⟨m, hm⟩ := hpred y (by omega); ih m (by omega)
    exact hstep (rank y - k) y (by omega)
  let σ : ℕ ≃ α := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).symm
  refine ⟨σ, fun j k hjk ↦ ?_⟩
  rcases eq_or_lt_of_le hjk with rfl | hlt_jk; · rfl
  have hj : rank (σ j) = j := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).right_inv j
  have hk : rank (σ k) = k := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).right_inv k
  have hrank_lt : rank (σ j) < rank (σ k) := by rw [hj, hk]; exact hlt_jk
  rcases lt_trichotomy (key (σ j)) (key (σ k)) with h | heq | h
  · exact (Prod.Lex.toLex_lt_toLex.mp h).elim le_of_lt (·.1.le)
  · exact absurd (congrArg rank (hkey heq)) hrank_lt.ne
  · exact absurd (hlt h) hrank_lt.not_gt

private lemma exists_paired_bijection_latticeFreq_monotone (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∃ σ : ℕ ≃ (Fin d → ℤ), Monotone (latticeFreq B ∘ σ) ∧
      σ 0 = 0 ∧ ∀ m : ℕ, σ (2 * m + 2) = -σ (2 * m + 1) := by
  have _ : Infinite (posHalfLattice d) := Infinite.of_injective
    (fun k : ℕ ↦ (⟨fun i ↦ if i = ⟨0, hd⟩ then (k : ℤ) + 1 else 0,
      ⟨⟨0, hd⟩, fun j hj ↦ absurd hj (Nat.not_lt_zero j.val), by simp⟩⟩ : posHalfLattice d))
    fun k₁ k₂ h ↦ by
      have h0 := congrArg (fun x : posHalfLattice d ↦ x.val ⟨0, hd⟩) h; simp at h0; omega
  obtain ⟨σ_pos, hσ_pos⟩ := exists_equiv_nat_monotone
    (fun n : posHalfLattice d ↦ latticeFreq B n.val)
    fun R ↦ (finite_latticeFreq_le hB R).preimage Subtype.coe_injective.injOn
  let toFun : ℕ → (Fin d → ℤ)
    | 0 => 0
    | k + 1 => if k % 2 = 0 then (σ_pos (k / 2)).val else -(σ_pos (k / 2)).val
  let invFun : (Fin d → ℤ) → ℕ := fun n ↦ if hn : n = 0 then 0
    else if hpos : n ∈ posHalfLattice d then 2 * (σ_pos.symm ⟨n, hpos⟩) + 1
    else 2 * (σ_pos.symm ⟨-n, (neg_mem_posHalfLattice_iff hn).2 hpos⟩) + 2
  have hleft : LeftInverse invFun toFun := fun k ↦ by
    rcases k with _ | k; · simp [toFun, invFun]
    have hmem := (σ_pos (k / 2)).property
    have hne : (σ_pos (k / 2)).val ≠ 0 := fun h0 ↦ zero_notMem_posHalfLattice d (h0 ▸ hmem)
    simp only [toFun]; split_ifs with hmod
    · simp only [invFun, hne, ↓reduceDIte, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]; omega
    · simp only [invFun, neg_ne_zero.mpr hne, ↓reduceDIte, neg_notMem_posHalfLattice hmem,
        neg_neg, Subtype.coe_eta, Equiv.symm_apply_apply]; omega
  have hright : RightInverse invFun toFun := fun n ↦ by
    dsimp only [invFun]; split_ifs with hn hpos
    · exact hn.symm
    · simp [toFun, show (2 * (σ_pos.symm ⟨n, hpos⟩)) / 2 = σ_pos.symm ⟨n, hpos⟩ by omega]
    · simp [toFun, show (2 * (σ_pos.symm ⟨-n, (neg_mem_posHalfLattice_iff hn).2 hpos⟩) + 1) / 2 =
        σ_pos.symm ⟨-n, (neg_mem_posHalfLattice_iff hn).2 hpos⟩ by omega]
  let σ : ℕ ≃ (Fin d → ℤ) := ⟨toFun, invFun, hleft, hright⟩
  have h21 (m : ℕ) : σ (2 * m + 1) = (σ_pos m).val := by
    change toFun (2 * m + 1) = _; simp [toFun, show (2 * m) / 2 = m by omega]
  have h22 (m : ℕ) : σ (2 * m + 2) = -(σ_pos m).val := by
    change toFun (2 * m + 2) = _; simp [toFun, show (2 * m + 1) / 2 = m by omega]
  refine ⟨σ, monotone_nat_of_le_succ fun k ↦ ?_, rfl, fun m ↦ by rw [h21 m, h22 m]⟩
  rcases k with _ | k
  · change latticeFreq B (σ 0) ≤ latticeFreq B (σ 1)
    rw [show σ 0 = 0 from rfl, latticeFreq_zero]; exact latticeFreq_nonneg B _
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 = 2 * m + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        Function.comp_apply, Function.comp_apply, h21 m, h22 m, latticeFreq_neg]
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
        Function.comp_apply, Function.comp_apply, h22 m, h21 (m + 1), latticeFreq_neg]
      exact hσ_pos (Nat.le_succ m)

/-- Existence of a frequency-monotone bijection `ℕ ≃ (Fin d → ℤ)` when `1 ≤ d` and `B.det ≠ 0`. -/
theorem exists_bijection_latticeFreq_monotone (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    ∃ σ : ℕ ≃ (Fin d → ℤ), Monotone (latticeFreq B ∘ σ) :=
  let ⟨σ, hσ, _⟩ := exists_paired_bijection_latticeFreq_monotone hd hB; ⟨σ, hσ⟩

private lemma genEigenspace_latticeTrigMode {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (n : Fin d → ℤ) :
    SobolevH1.ofSmooth (latticeTrigMode hB n) ∈ (SobolevH1.dirichletForm (I := TorusModel d)
      (M := LatticeFlatTorus hB)).toBilinForm.genEigenspace (SobolevH1.massForm (I := TorusModel d)
      (M := LatticeFlatTorus hB)).toBilinForm ⊤ (latticeFreq B n) :=
  ⟨Submodule.mem_top, fun v _ ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [SobolevH1.dirichletForm_comm, dirichletForm_latticeTrigMode_right hB n v,
      SobolevH1.massForm_comm]⟩

/-- **Exact spectral identification for `LatticeFlatTorus hB`**: for a frequency-monotone bijection
`σ : ℕ ≃ (Fin d → ℤ)`, `λ_k(T_B) = latticeFreq B (σ k)`. -/
theorem laplaceEigenvalue_latticeTorus_eq_of_bijection
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (σ : ℕ ≃ (Fin d → ℤ))
    (hσ : Monotone (latticeFreq B ∘ σ)) (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k = latticeFreq B (σ k) := by
  rw [TauCeti.Manifold.laplaceEigenvalue_def]
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    SobolevH1.isPosDefOn_massForm (fun i j hij ↦ hσ hij)
    (fun i ↦ genEigenspace_latticeTrigMode hB (σ i.val)) (fun i j ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, SobolevH1.massForm_ofSmooth]
      rw [integral_mul_latticeTrigMode hB]; simp [σ.apply_eq_iff_eq, Fin.ext_iff])
    fun v _ hvo ↦ ?_
  simp only [ContinuousLinearMap.toBilinForm_apply]
  refine hasSum_le (fun n ↦ ?_) ((hasSum_massForm_latticeTorus hB v).mul_left _)
    (hasSum_dirichletForm_latticeTorus hB v)
  by_cases hlt : σ.symm n < k
  · have hvo' := hvo ⟨σ.symm n, hlt⟩
    simp only [ContinuousLinearMap.toBilinForm_apply, Fin.val_castSucc] at hvo'
    rw [σ.apply_symm_apply] at hvo'; simp [hvo']
  · exact mul_le_mul_of_nonneg_right (by simpa using hσ (Nat.le_of_not_lt hlt)) (sq_nonneg _)

end SpectralIdentification

/-! ### Combinatorial Courant–Fischer, scaling, degeneracies, and multiplicities -/

section CombinatorialCourantFischer

variable {d : ℕ}

/-- Any `(k + 1)`-element finset of lattice vectors gives an upper bound on `λ_k(T_B)`. -/
theorem laplaceEigenvalue_latticeTorus_le_of_finset {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {k : ℕ} {E : Finset (Fin d → ℤ)} (hE : E.card = k + 1)
    (hEn : E.Nonempty) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤ E.sup' hEn (latticeFreq B) := by
  let a := (SobolevH1.dirichletForm (I := TorusModel d) (M := LatticeFlatTorus hB)).toBilinForm
  let b := (SobolevH1.massForm (I := TorusModel d) (M := LatticeFlatTorus hB)).toBilinForm
  let equivE := E.equivFinOfCardEq hE
  let e : Fin (k + 1) → SobolevH1 (TorusModel d) (LatticeFlatTorus hB) :=
    fun i ↦ SobolevH1.ofSmooth (latticeTrigMode hB (equivE.symm i).val)
  have hortho_b (i j) : b (e i) (e j) = if i = j then 1 else 0 := by
    simp only [b, ContinuousLinearMap.toBilinForm_apply, e, SobolevH1.massForm_ofSmooth]
    rw [integral_mul_latticeTrigMode hB]; simp [equivE.symm.apply_eq_iff_eq]
  have hle := LinearMap.BilinForm.courantFischer_le_of_diag e (fun _ ↦ Submodule.mem_top)
    (fun i h0 ↦ by have h1 := hortho_b i i; simp [h0] at h1) SobolevH1.isPosDefOn_massForm
    (fun i j hij ↦ by
      change b (e i) (e j) = 0; rw [hortho_b i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij])
    (fun i j hij ↦ by
      have h1 := (genEigenspace_latticeTrigMode hB (equivE.symm i).val).2 (e j) Submodule.mem_top
      change a (e i) (e j) = latticeFreq B (equivE.symm i).val * b (e i) (e j) at h1
      rw [h1, hortho_b i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero])
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (SobolevH1.dirichletForm_isNonnegOn (I := TorusModel d) (M := LatticeFlatTorus hB))
      (SobolevH1.isPosDefOn_massForm (I := TorusModel d) (M := LatticeFlatTorus hB)) k)
  rw [← TauCeti.Manifold.laplaceEigenvalue_def] at hle
  refine hle.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  rw [LinearMap.BilinForm.rayleighQuotient_eq_of_mem_genEigenspace
    (genEigenspace_latticeTrigMode hB (equivE.symm i).val) (by rw [hortho_b i i]; simp)]
  exact Finset.le_sup' (latticeFreq B) (equivE.symm i).property

/-- Existence of an optimal `(k + 1)`-element finset attaining `λ_k(T_B)` together with the
complement lower bound. -/
theorem exists_finset_card_eq_succ_latticeFreq_le_laplaceEigenvalue (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (k : ℕ) :
    ∃ (E : Finset (Fin d → ℤ)) (hEn : E.Nonempty), E.card = k + 1 ∧
      E.sup' hEn (latticeFreq B) = laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ∧
      ∀ n ∉ E, laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤ latticeFreq B n := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  let E : Finset (Fin d → ℤ) := (Finset.range (k + 1)).image σ
  have hEn : E.Nonempty := ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_range.mpr (by omega))⟩
  have heq_k := laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k
  refine ⟨E, hEn, by rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range], by
    rw [heq_k]; refine le_antisymm (Finset.sup'_le hEn _ fun n hn ↦ ?_)
      (Finset.le_sup' (latticeFreq B)
        (Finset.mem_image_of_mem σ (Finset.mem_range.mpr (by omega))))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hσ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), fun n hn ↦ ?_⟩
  rw [heq_k]
  have hnot : σ.symm n ∉ Finset.range (k + 1) := fun hmem ↦
    hn (Finset.mem_image.mpr ⟨σ.symm n, hmem, σ.apply_symm_apply n⟩)
  rw [Finset.mem_range, not_lt] at hnot
  simpa using hσ (Nat.le_trans (Nat.le_succ k) hnot)

/-- Combinatorial Courant–Fischer `IsLeast` characterization of `λ_k(T_B)`. -/
theorem isLeast_laplaceEigenvalue_latticeTorus_finset (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    IsLeast
      {r : ℝ | ∃ (E : Finset (Fin d → ℤ)) (hEn : E.Nonempty),
        E.card = k + 1 ∧ E.sup' hEn (latticeFreq B) = r}
      (laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k) :=
  let ⟨E, hEn, hcard, hsup, _⟩ :=
    exists_finset_card_eq_succ_latticeFreq_le_laplaceEigenvalue hd hB k
  ⟨⟨E, hEn, hcard, hsup⟩,
    fun _ ⟨_, hFn, hFcard, heq⟩ ↦ heq ▸ laplaceEigenvalue_latticeTorus_le_of_finset hB hFcard hFn⟩

/-- Combinatorial Courant–Fischer `sInf` formula for `λ_k(T_B)`. -/
theorem laplaceEigenvalue_latticeTorus_eq_sInf_finset (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k =
      sInf {r : ℝ | ∃ (E : Finset (Fin d → ℤ)) (hEn : E.Nonempty),
        E.card = k + 1 ∧ E.sup' hEn (latticeFreq B) = r} :=
  (isLeast_laplaceEigenvalue_latticeTorus_finset hd hB k).csInf_eq.symm

/-- Lower bound for the first nonzero eigenvalue: `λ₁(T_B) ≤ latticeFreq B n` for all `n ≠ 0`. -/
theorem laplaceEigenvalue_latticeTorus_one_le {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {n : Fin d → ℤ} (hn : n ≠ 0) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 ≤ latticeFreq B n := by
  have hEn : ({0, n} : Finset (Fin d → ℤ)).Nonempty := ⟨0, Finset.mem_insert_self 0 {n}⟩
  refine (laplaceEigenvalue_latticeTorus_le_of_finset hB (Finset.card_pair hn.symm)
    hEn).trans_eq ?_
  refine le_antisymm (Finset.sup'_le hEn _ fun m hm ↦ ?_)
    (Finset.le_sup' (latticeFreq B) (Finset.mem_insert_of_mem (Finset.mem_singleton_self n)))
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · rw [latticeFreq_zero]; exact latticeFreq_nonneg B n
  · rw [Finset.mem_singleton.mp hm']

/-- Attainment of `λ₁(T_B)` by a nonzero dual lattice vector `n ≠ 0`. -/
theorem exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    ∃ n : Fin d → ℤ, n ≠ 0 ∧
      latticeFreq B n = laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 := by
  obtain ⟨σ, hσ, hσ0, _⟩ := exists_paired_bijection_latticeFreq_monotone hd hB
  exact ⟨σ 1, fun h0 ↦ by have h := σ.injective (h0.trans hσ0.symm); omega,
    (laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ 1).symm⟩

/-- `sInf` characterization of `λ₁(T_B)` over nonzero dual lattice vectors. -/
theorem laplaceEigenvalue_latticeTorus_one_eq_sInf (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 =
      sInf {r : ℝ | ∃ n : Fin d → ℤ, n ≠ 0 ∧ latticeFreq B n = r} := by
  obtain ⟨n₀, hn₀, hfreq₀⟩ := exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one hd hB
  have his : IsLeast {r : ℝ | ∃ n : Fin d → ℤ, n ≠ 0 ∧ latticeFreq B n = r}
      (laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1) :=
    ⟨⟨n₀, hn₀, hfreq₀⟩, fun _ ⟨_, hn, heq⟩ ↦ heq ▸ laplaceEigenvalue_latticeTorus_one_le hB hn⟩
  exact his.csInf_eq.symm

/-- Equivalence characterizing lower bounds on `λ₁(T_B)` via nonzero lattice vectors. -/
theorem le_laplaceEigenvalue_latticeTorus_one_iff (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (μ : ℝ) :
    (∀ n : Fin d → ℤ, n ≠ 0 → μ ≤ latticeFreq B n) ↔
      μ ≤ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 := by
  refine ⟨fun h ↦ ?_, fun h n hn ↦ h.trans (laplaceEigenvalue_latticeTorus_one_le hB hn)⟩
  obtain ⟨n₀, hn₀, hfreq₀⟩ := exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one hd hB
  exact hfreq₀ ▸ h n₀ hn₀

/-- Scaling law for Laplace–Beltrami eigenvalues: `λ_k(T_{cB}) = c⁻² λ_k(T_B)`. -/
theorem laplaceEigenvalue_latticeTorus_smul (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hcB : (c • B).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero d hc) hB)
    (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hcB) k =
      (c ^ 2)⁻¹ * laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  have hσ_c : Monotone (latticeFreq (c • B) ∘ σ) := fun j k hjk ↦ by
    simp only [Function.comp_apply, latticeFreq_smul hB hc]
    exact mul_le_mul_of_nonneg_left (hσ hjk) (inv_nonneg.mpr (sq_nonneg c))
  rw [laplaceEigenvalue_latticeTorus_eq_of_bijection hcB σ hσ_c k,
    laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k, latticeFreq_smul hB hc]

/-- Strict positivity of `λ₁(T_B)` when `1 ≤ d` and `B.det ≠ 0`. -/
theorem laplaceEigenvalue_latticeTorus_one_pos (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : 0 < laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 1 := by
  obtain ⟨n, hn, hfreq⟩ := exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one hd hB
  exact hfreq ▸ latticeFreq_pos hB hn

/-- Paired degeneracy of nonzero eigenvalues: `λ_{2m + 1}(T_B) = λ_{2m + 2}(T_B)`. -/
theorem laplaceEigenvalue_latticeTorus_two_mul_add_one (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (m : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) (2 * m + 1) =
      laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) (2 * m + 2) := by
  obtain ⟨σ, hσ, _, hpair⟩ := exists_paired_bijection_latticeFreq_monotone hd hB
  rw [laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ (2 * m + 1),
    laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ (2 * m + 2), hpair m, latticeFreq_neg]

/-- Every strictly positive eigenvalue level set `{n | latticeFreq B n = μ}` has even
cardinality. -/
theorem even_ncard_latticeFreq_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) : Even {n : Fin d → ℤ | latticeFreq B n = μ}.ncard := by
  let S : Set (Fin d → ℤ) := {n | latticeFreq B n = μ}
  let Spos : Set (Fin d → ℤ) := {n | n ∈ posHalfLattice d ∧ latticeFreq B n = μ}
  have hSpos_fin : Spos.Finite := (finite_latticeFreq_le hB μ).subset fun _ hn ↦ le_of_eq hn.2
  have hdecomp : S = Spos ∪ (Neg.neg '' Spos) := by
    ext n; refine ⟨fun hn ↦ ?_, ?_⟩
    · have hnne : n ≠ 0 := by rintro rfl; change latticeFreq B 0 = μ at hn; simp at hn; linarith
      rcases (eq_zero_or_mem_posHalfLattice_or_neg_mem n).resolve_left hnne with hpos | hneg
      · exact Or.inl ⟨hpos, hn⟩
      · exact Or.inr ⟨-n, ⟨hneg, by simpa [S, latticeFreq_neg] using hn⟩, neg_neg n⟩
    · rintro (⟨_, hn⟩ | ⟨m, ⟨_, hm⟩, rfl⟩) <;> [exact hn; simpa [S, latticeFreq_neg] using hm]
  have hdisj : Disjoint Spos (Neg.neg '' Spos) := Set.disjoint_left.mpr fun _ hn ⟨_, hm, heq⟩ ↦
    neg_notMem_posHalfLattice hm.1 (heq ▸ hn.1)
  refine ⟨Spos.ncard, ?_⟩; change S.ncard = Spos.ncard + Spos.ncard
  rw [hdecomp, Set.ncard_union_eq hdisj hSpos_fin (hSpos_fin.image Neg.neg),
    Set.ncard_image_of_injective Spos neg_injective]

/-- Multiplicity equality: `#{k | λ_k(T_B) = μ} = #{n | latticeFreq B n = μ}`. -/
theorem ncard_laplaceEigenvalue_eq_latticeFreq_eq (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (μ : ℝ) :
    {k : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k = μ}.ncard =
      {n : Fin d → ℤ | latticeFreq B n = μ}.ncard := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  have hset : {k : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k = μ} =
      σ.symm '' {n : Fin d → ℤ | latticeFreq B n = μ} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_image,
      laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k]
    exact ⟨fun hk ↦ ⟨σ k, hk, σ.symm_apply_apply k⟩,
      fun ⟨_, hn, hkn⟩ ↦ by rwa [← hkn, σ.apply_symm_apply]⟩
  rw [hset, Set.ncard_image_of_injective _ σ.symm.injective]

end CombinatorialCourantFischer

/-! ### Sublevel partition certificate and continuity on `GL_d(ℝ)` -/

section SublevelPartitionAndContinuity

variable {d : ℕ}

/-- **Sublevel partition spectral certificate**: if disjoint finite sets `S_lt`, `S_eq` partition
`{n | latticeFreq B n ≤ μ}`, then `λ_k(T_B) = μ` for `S_lt.card ≤ k < S_lt.card + S_eq.card`. -/
theorem laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {μ : ℝ}
    {S_lt S_eq : Finset (Fin d → ℤ)} (hdisj : Disjoint S_lt S_eq)
    (hlt : ∀ n ∈ S_lt, latticeFreq B n < μ) (heq : ∀ n ∈ S_eq, latticeFreq B n = μ)
    (hgt : ∀ n, n ∉ S_lt → n ∉ S_eq → μ < latticeFreq B n)
    {k : ℕ} (hk_lo : S_lt.card ≤ k) (hk_hi : k < S_lt.card + S_eq.card) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k = μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq
      (show k + 1 ≤ (S_lt ∪ S_eq).card by rw [Finset.card_union_of_disjoint hdisj]; omega)
    have hEn : E.Nonempty := Finset.card_pos.mp (by omega)
    exact (laplaceEigenvalue_latticeTorus_le_of_finset hB hEcard hEn).trans <|
      Finset.sup'_le hEn _ fun n hn ↦
        (Finset.mem_union.mp (hEsub hn)).elim (fun h ↦ (hlt n h).le) (fun h ↦ (heq n h).le)
  · obtain ⟨E, _, hEcard, hEsup, _⟩ :=
      exists_finset_card_eq_succ_latticeFreq_le_laplaceEigenvalue hd hB k
    have hnot_sub : ¬ E ⊆ S_lt := fun hsub ↦ by have := Finset.card_le_card hsub; omega
    obtain ⟨n₀, hn₀E, hn₀_lt⟩ := Finset.not_subset.mp hnot_sub
    have hμ_le : μ ≤ latticeFreq B n₀ := by
      by_cases h : n₀ ∈ S_eq <;> [exact (heq n₀ h).ge; exact (hgt n₀ hn₀_lt h).le]
    exact hμ_le.trans (hEsup ▸ Finset.le_sup' (latticeFreq B) hn₀E)

/-- Under the sublevel partition hypotheses, the multiplicity of `μ` equals `S_eq.card`. -/
theorem ncard_laplaceEigenvalue_eq_of_sublevel_partition (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {μ : ℝ} {S_lt S_eq : Finset (Fin d → ℤ)}
    (hlt : ∀ n ∈ S_lt, latticeFreq B n < μ) (heq : ∀ n ∈ S_eq, latticeFreq B n = μ)
    (hgt : ∀ n, n ∉ S_lt → n ∉ S_eq → μ < latticeFreq B n) :
    {j : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) j = μ}.ncard = S_eq.card := by
  rw [ncard_laplaceEigenvalue_eq_latticeFreq_eq hd hB μ]
  have hset : {n : Fin d → ℤ | latticeFreq B n = μ} = (S_eq : Set (Fin d → ℤ)) := by
    ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun hn ↦ ?_, heq n⟩; by_contra hnot; by_cases hlt_m : n ∈ S_lt
    · exact (hlt n hlt_m).ne hn
    · exact (hgt n hlt_m hnot).ne' hn
  rw [hset, Set.ncard_coe_finset]

private lemma tendsto_matrix_inv {ι : Type*} {l : Filter ι} {B : ι → Matrix (Fin d) (Fin d) ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.det ≠ 0) (hlim : Tendsto B l (nhds B₀)) :
    Tendsto (fun i ↦ (B i)⁻¹) l (nhds B₀⁻¹) := by
  have hdet_inv : Tendsto (fun i ↦ (B i).det⁻¹) l (nhds B₀.det⁻¹) :=
    ((NormedField.continuousAt_inv.mpr hB₀).tendsto).comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp hlim)
  have hadj_lim : Tendsto (fun i ↦ (B i).adjugate) l (nhds B₀.adjugate) :=
    continuous_id.matrix_adjugate.continuousAt.tendsto.comp hlim
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using hdet_inv.smul hadj_lim

private lemma laplaceEigenvalue_finZero {B : Matrix (Fin 0) (Fin 0) ℝ} (hB : B.det ≠ 0) (k : ℕ) :
    laplaceEigenvalue (TorusModel 0) (LatticeFlatTorus hB) k = 0 := by
  rcases k with _ | k
  · exact TauCeti.Manifold.laplaceEigenvalue_zero
  · rw [TauCeti.Manifold.laplaceEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
    have hempty : ((SobolevH1.dirichletForm (I := TorusModel 0)
        (M := LatticeFlatTorus hB)).toBilinForm.courantFischerSet
        (SobolevH1.massForm (I := TorusModel 0) (M := LatticeFlatTorus hB)).toBilinForm
        ⊤ (k + 1)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro r ⟨W, ⟨_, _, hDimW⟩, _⟩
      let _ : Subsingleton (LatticeFlatTorus hB) :=
        (WithMetric.homeomorph (latticeFlatMetric hB)).injective.subsingleton
      let span1 : Submodule ℝ (SobolevH1 (TorusModel 0) (LatticeFlatTorus hB)) :=
        Submodule.span ℝ {SobolevH1.ofSmooth 1}
      have htop : span1 = ⊤ := eq_top_iff.mpr fun w _ ↦
        SobolevH1.induction_on w (Submodule.isClosed_of_finiteDimensional span1) fun u ↦ by
          have hu : u = (u (WithMetric.toWithMetric (latticeFlatMetric hB) 0)) • 1 := by
            ext z; simp [Subsingleton.elim z (WithMetric.toWithMetric (latticeFlatMetric hB) 0)]
          rw [hu, map_smul]; exact Submodule.smul_mem span1 _ (Submodule.subset_span rfl)
      have := Submodule.finrank_mono (show W ≤ span1 from htop ▸ le_top)
      have : Module.finrank ℝ span1 ≤ 1 := (finrank_span_le_card _).trans (by simp); omega
    rw [hempty, Real.sInf_empty]

private lemma laplaceEigenvalue_latticeTorus_le_of_freq_bound (hd : 1 ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ n : Fin d → ℤ, latticeFreq A n ≤ c * latticeFreq B n)
    (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hA) k ≤
      c * laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k := by
  obtain ⟨E, hEn, hcard, hsup, _⟩ :=
    exists_finset_card_eq_succ_latticeFreq_le_laplaceEigenvalue hd hB k
  refine (laplaceEigenvalue_latticeTorus_le_of_finset hA hcard hEn).trans ?_
  rw [← hsup]; exact Finset.sup'_le hEn _ fun n hn ↦
    (hle n).trans (mul_le_mul_of_nonneg_left (Finset.le_sup' (latticeFreq B) hn) hc)

/-- **Spectral continuity with respect to the lattice matrix**: if `B i → B₀` with `B₀.det ≠ 0`
and `(B i).det ≠ 0`, then `λ_k(T_{B_i}) → λ_k(T_{B₀})` for every `k : ℕ`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus {ι : Type*} {l : Filter ι}
    {B : ι → Matrix (Fin d) (Fin d) ℝ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).det ≠ 0) (hB₀ : B₀.det ≠ 0) (hlim : Tendsto B l (nhds B₀)) (k : ℕ) :
    Tendsto (fun i ↦ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus (hB i)) k) l
      (nhds (laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k)) := by
  by_cases hd0 : d = 0
  · subst hd0; simp_rw [laplaceEigenvalue_finZero]; exact tendsto_const_nhds
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hinv_lim : Tendsto (fun i ↦ (B i)⁻¹) l (nhds B₀⁻¹) := tendsto_matrix_inv hB₀ hlim
    let δ : ι → ℝ := fun i ↦
      Real.sqrt (∑ r : Fin d, ∑ s : Fin d, (((B i)⁻¹ᵀ - B₀⁻¹ᵀ) * B₀ᵀ) r s ^ 2)
    have hδ_lim : Tendsto δ l (nhds 0) := by
      have hentry (r s : Fin d) :
          Tendsto (fun i ↦ (((B i)⁻¹ᵀ - B₀⁻¹ᵀ) * B₀ᵀ) r s) l (nhds 0) := by
        have hcomp (r' s' : Fin d) : Tendsto (fun i ↦ (B i)⁻¹ r' s') l (nhds (B₀⁻¹ r' s')) :=
          (Continuous.continuousAt ((continuous_apply s').comp (continuous_apply r') :
            Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M r' s')).tendsto.comp hinv_lim
        have hsum : Tendsto (fun i ↦ ∑ q : Fin d, ((B i)⁻¹ q r - B₀⁻¹ q r) * B₀ s q) l
            (nhds (∑ q : Fin d, (B₀⁻¹ q r - B₀⁻¹ q r) * B₀ s q)) :=
          tendsto_finsetSum Finset.univ fun q _ ↦ ((hcomp q r).sub tendsto_const_nhds).mul_const _
        simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply] using hsum
      have hsq_lim : Tendsto (fun i ↦ ∑ r : Fin d, ∑ s : Fin d,
          (((B i)⁻¹ᵀ - B₀⁻¹ᵀ) * B₀ᵀ) r s ^ 2) l (nhds 0) := by
        simpa using tendsto_finsetSum Finset.univ fun r _ ↦
          tendsto_finsetSum Finset.univ fun s _ ↦ (hentry r s).pow 2
      simpa [δ, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    have hcomp_bound (i : ι) (hδi : δ i ≤ 1 / 2) (n : Fin d → ℤ) :
        (1 - δ i) ^ 2 * latticeFreq B₀ n ≤ latticeFreq (B i) n ∧
          latticeFreq (B i) n ≤ (1 + δ i) ^ 2 * latticeFreq B₀ n := by
      let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (n j : ℝ))
      let w₀ := mulVecEuclideanCLM B₀⁻¹ᵀ v; let w := mulVecEuclideanCLM (B i)⁻¹ᵀ v
      have hw_diff : w - w₀ = mulVecEuclideanCLM (((B i)⁻¹ᵀ - B₀⁻¹ᵀ) * B₀ᵀ) w₀ := by
        ext j; have hv_w₀ : B₀ᵀ *ᵥ (B₀⁻¹ᵀ *ᵥ v.ofLp) = v.ofLp := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul B₀ (isUnit_iff_ne_zero.mpr hB₀), Matrix.transpose_one,
            one_mulVec]
        simp only [w, w₀, PiLp.sub_apply, mulVecEuclideanCLM_ofLp, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec, hv_w₀]; rfl
      have hnorm_diff : ‖w - w₀‖ ≤ δ i * ‖w₀‖ := hw_diff ▸ ((mulVecEuclideanCLM _).le_opNorm w₀)
        |>.trans (mul_le_mul_of_nonneg_right (norm_mulVecEuclideanCLM_le_frob _) (norm_nonneg _))
      have hup : ‖w‖ ≤ (1 + δ i) * ‖w₀‖ := (show ‖w‖ = ‖w₀ + (w - w₀)‖ by rw [add_sub_cancel]) ▸
        (norm_add_le _ _).trans (by linarith)
      have hlo : (1 - δ i) * ‖w₀‖ ≤ ‖w‖ := by
        have : ‖w₀‖ ≤ ‖w‖ + ‖w - w₀‖ := by simpa using norm_sub_le w (w - w₀)
        linarith
      have hup_sq : ‖w‖ ^ 2 ≤ (1 + δ i) ^ 2 * ‖w₀‖ ^ 2 :=
        mul_pow (1 + δ i) ‖w₀‖ 2 ▸ pow_le_pow_left₀ (norm_nonneg _) hup 2
      have hlo_sq : (1 - δ i) ^ 2 * ‖w₀‖ ^ 2 ≤ ‖w‖ ^ 2 := mul_pow (1 - δ i) ‖w₀‖ 2 ▸
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hlo 2
      rw [latticeFreq_def, latticeFreq_def,
        show WithLp.toLp 2 ((B i)⁻¹ᵀ *ᵥ fun j ↦ (n j : ℝ)) = w from by
          ext j; simp [mulVecEuclideanCLM_ofLp, w, v],
        show WithLp.toLp 2 (B₀⁻¹ᵀ *ᵥ fun j ↦ (n j : ℝ)) = w₀ from by
          ext j; simp [mulVecEuclideanCLM_ofLp, w₀, v]]
      exact ⟨by nlinarith [sq_nonneg Real.pi], by nlinarith [sq_nonneg Real.pi]⟩
    have hbounds : ∀ᶠ i in l,
        (1 - δ i) ^ 2 * laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k ≤
          laplaceEigenvalue (TorusModel d) (LatticeFlatTorus (hB i)) k ∧
        laplaceEigenvalue (TorusModel d) (LatticeFlatTorus (hB i)) k ≤
          (1 + δ i) ^ 2 * laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k := by
      filter_upwards [hδ_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hδi
      have hbnd := hcomp_bound i hδi; have h1m : 0 < (1 - δ i) ^ 2 := pow_pos (by linarith) 2
      have hlo := mul_le_mul_of_nonneg_left (laplaceEigenvalue_latticeTorus_le_of_freq_bound hd
        hB₀ (hB i) (inv_nonneg.mpr h1m.le)
        (fun n ↦ by rw [inv_mul_eq_div, le_div_iff₀' h1m]; exact (hbnd n).1) k) h1m.le
      rw [← mul_assoc, mul_inv_cancel₀ h1m.ne', one_mul] at hlo
      exact ⟨hlo, laplaceEigenvalue_latticeTorus_le_of_freq_bound hd (hB i) hB₀ (sq_nonneg _)
        (fun n ↦ (hbnd n).2) k⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).pow 2).mul_const _)
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hδ_lim).pow 2).mul_const _)
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Continuity of `B ↦ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k` on
`{B : Matrix (Fin d) (Fin d) ℝ | B.det ≠ 0}`. -/
theorem continuousOn_laplaceEigenvalue_latticeTorus (d k : ℕ) :
    ContinuousOn
      (fun B : Matrix (Fin d) (Fin d) ℝ ↦
        if hB : B.det ≠ 0 then laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k else 0)
      {B : Matrix (Fin d) (Fin d) ℝ | B.det ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro B₀
  have hfun (B : {B : Matrix (Fin d) (Fin d) ℝ // B.det ≠ 0}) :
      ({B | B.det ≠ 0}.domRestrict fun B : Matrix (Fin d) (Fin d) ℝ ↦
        if hB : B.det ≠ 0 then laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k else 0) B =
      laplaceEigenvalue (TorusModel d) (LatticeFlatTorus B.property) k := by
    rw [Set.domRestrict_apply]; split_ifs with h <;> [rfl; exact absurd B.property h]
  have ht := tendsto_laplaceEigenvalue_latticeTorus
    (fun B : {B : Matrix (Fin d) (Fin d) ℝ // B.det ≠ 0} ↦ B.property)
    B₀.property continuous_subtypeVal.continuousAt k
  rw [ContinuousAt, hfun B₀]; exact ht.congr fun B ↦ (hfun B).symm

end SublevelPartitionAndContinuity

/-! ### Concrete rectangular, unit-cubical, and hexagonal 2-torus examples -/

section RectHexExamples

/-- Explicit dual lattice frequency formula for a nonsingular diagonal matrix. -/
theorem latticeFreq_diagonal {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, ℓ i ≠ 0) (n : Fin d → ℤ) :
    latticeFreq (Matrix.diagonal ℓ) n =
      4 * Real.pi ^ 2 * ∑ i : Fin d, (n i : ℝ) ^ 2 / ℓ i ^ 2 := by
  rw [latticeFreq_eq_dotProduct, dualGram_diagonal hℓ]; congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First nonzero eigenvalue of a rectangular torus `Matrix.diagonal ℓ` (`1 ≤ d`, `0 < ℓ i`). -/
theorem laplaceEigenvalue_latticeTorus_diagonal_one {d : ℕ} (hd : 1 ≤ d) {ℓ : Fin d → ℝ}
    (hℓ : ∀ i, 0 < ℓ i)
    (hdiag : (Matrix.diagonal ℓ).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hℓ i).ne') :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hdiag) 1 = 4 * Real.pi ^ 2 /
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i : Fin d ↦ ℓ i ^ 2) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  set M := Finset.univ.sup' hne (fun i : Fin d ↦ ℓ i ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (sq_pos_of_pos (hℓ ⟨0, hd⟩))
    (Finset.le_sup' (fun i : Fin d ↦ ℓ i ^ 2) (Finset.mem_univ ⟨0, hd⟩))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ ℓ i ^ 2)
  refine le_antisymm ?_ ?_
  · let n₀ : Fin d → ℤ := Pi.single i₀ 1
    refine (laplaceEigenvalue_latticeTorus_one_le hdiag (n := n₀)
      (fun h ↦ by have := congrFun h i₀; simp [n₀] at this)).trans_eq ?_
    rw [latticeFreq_diagonal fun i ↦ (hℓ i).ne', Finset.sum_eq_single i₀
      (fun j _ hji ↦ by simp [n₀, Pi.single_eq_of_ne hji]) (by simp)]
    simp [n₀, ← hi₀, div_eq_mul_inv]; ring
  · rw [← le_laplaceEigenvalue_latticeTorus_one_iff hd hdiag]; intro n hn
    rw [latticeFreq_diagonal fun i ↦ (hℓ i).ne']
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hj1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |n j| := Int.one_le_abs hj; exact_mod_cast (by nlinarith [sq_abs (n j)])
    have hterm : M⁻¹ ≤ (n j : ℝ) ^ 2 / ℓ j ^ 2 :=
      (((inv_le_inv₀ hM_pos (sq_pos_of_pos (hℓ j))).mpr (Finset.le_sup' (fun i ↦ ℓ i ^ 2)
        (Finset.mem_univ j))).trans_eq (one_div _).symm).trans
          (div_le_div_of_nonneg_right hj1 (sq_nonneg _))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hterm.trans (Finset.single_le_sum
      (f := fun i : Fin d ↦ (n i : ℝ) ^ 2 / ℓ i ^ 2) (fun i _ ↦ by positivity)
      (Finset.mem_univ j))) (by positivity)

/-- First nonzero Laplace–Beltrami eigenvalue of the unit flat `d`-torus (`B = 1`, `1 ≤ d`):
`λ₁(T_{I_d}) = 4π²`. -/
theorem laplaceEigenvalue_latticeTorus_one_one {d : ℕ} (hd : 1 ≤ d) :
    laplaceEigenvalue (TorusModel d)
        (LatticeFlatTorus (B := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)) 1 = 4 * Real.pi ^ 2 := by
  have hdiag : (Matrix.diagonal fun _ : Fin d ↦ (1 : ℝ)).det ≠ 0 := by simp
  simpa only [Matrix.diagonal_one, one_pow, Finset.sup'_const, div_one] using
    laplaceEigenvalue_latticeTorus_diagonal_one hd (ℓ := fun _ : Fin d ↦ (1 : ℝ))
      (fun _ ↦ one_pos) hdiag

/-- Multiplicity of `4π²` on the unit flat `d`-torus (`B = 1`, `1 ≤ d`) is `2 * d`. -/
theorem ncard_laplaceEigenvalue_latticeTorus_one_one {d : ℕ} (hd : 1 ≤ d) :
    {k : ℕ | laplaceEigenvalue (TorusModel d)
      (LatticeFlatTorus (B := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)) k =
      4 * Real.pi ^ 2}.ncard = 2 * d := by
  have hB : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
  rw [ncard_laplaceEigenvalue_eq_latticeFreq_eq hd hB (4 * Real.pi ^ 2)]
  let f : Fin d × Bool → (Fin d → ℤ) := fun p ↦ if p.2 then Pi.single p.1 1 else -Pi.single p.1 1
  have hinj : Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    have hi := congrFun h i₁; by_cases hij : i₁ = i₂
    · subst hij; cases b₁ <;> cases b₂ <;> simp [f] at hi ⊢
    · cases b₁ <;> cases b₂ <;> simp [f, Pi.single_eq_of_ne hij] at hi
  have hset : {n : Fin d → ℤ | latticeFreq (1 : Matrix (Fin d) (Fin d) ℝ) n = 4 * Real.pi ^ 2} =
      Set.range f := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_range, latticeFreq_eq_dotProduct, dualGram_one,
      Matrix.one_mulVec, dotProduct, ← sq]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hsum : ∑ i : Fin d, n i ^ 2 = 1 := Int.cast_injective (α := ℝ) (by
        push_cast; exact mul_left_cancel₀ (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
          (by simpa using h))
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by by_contra hall; push Not at hall; simp [hall] at hsum
      have hsq1 (m : ℤ) (hm : m ≠ 0) : 1 ≤ m ^ 2 := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm; nlinarith [sq_abs m]
      have hj0 : ∀ j ≠ i, n j = 0 := fun j hji ↦ by_contra fun hj ↦ by
        have := Finset.add_le_sum (fun k _ ↦ sq_nonneg (n k))
          (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
        have := hsq1 (n i) hi; have := hsq1 (n j) hj; omega
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hj0 j hji]) (by simp)] at hsum
      rcases sq_eq_one_iff.mp hsum with h1 | h1
      · exact ⟨(i, true), funext fun j ↦ by by_cases hji : j = i <;> simp [f, hji, h1, hj0]⟩
      · exact ⟨(i, false), funext fun j ↦ by by_cases hji : j = i <;> simp [f, hji, h1, hj0]⟩
    · rintro ⟨⟨i, b⟩, rfl⟩; cases b <;> (
        simp only [f, ↓reduceIte, Bool.false_eq_true, Pi.neg_apply, Int.cast_neg, neg_sq]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
        simp)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]; ring

private lemma dualGram_hexLatticeMatrix :
    dualGram hexLatticeMatrix = (1 / Real.sqrt 3) • Matrix.of ![![2, -1], ![-1, 2]] := by
  have hHex : hexLatticeMatrix.det ≠ 0 := by rw [det_hexLatticeMatrix]; exact one_ne_zero
  set a : ℝ := Real.sqrt (2 / Real.sqrt 3); set b : ℝ := Real.sqrt 3
  have ha2 : a ^ 2 = 2 / b := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb0 : b ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hgram : hexLatticeMatrixᵀ * hexLatticeMatrix =
      (2 / b) • Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [hexLatticeMatrix_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue]
    · calc (a * 1) * (a * 1) + (a * 0) * (a * 0) = a ^ 2 := by ring
        _ = (2 / b) * 1 := by rw [ha2]; ring
    · calc (a * 1) * (a * (1 / 2)) + (a * 0) * (a * (b / 2)) = a ^ 2 * (1 / 2) := by ring
        _ = (2 / b) * (1 / 2) := by rw [ha2]
    · calc (a * (1 / 2)) * (a * 1) + (a * (b / 2)) * (a * 0) = a ^ 2 * (1 / 2) := by ring
        _ = (2 / b) * (1 / 2) := by rw [ha2]
    · calc (a * (1 / 2)) * (a * (1 / 2)) + (a * (b / 2)) * (a * (b / 2))
          = a ^ 2 * ((1 + b ^ 2) / 4) := by ring
        _ = (2 / b) * 1 := by rw [ha2, hb2]; norm_num
  let G₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / b) • Matrix.of ![![2, -1], ![-1, 2]]
  have hmul : G₀ * (hexLatticeMatrixᵀ * hexLatticeMatrix) = 1 := by
    rw [hgram]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [G₀, Matrix.of_apply, smul_eq_mul] <;> field_simp [hb0] <;> linarith [hb2]
  rw [← Matrix.one_mul (dualGram hexLatticeMatrix), ← hmul, Matrix.mul_assoc,
    mul_transpose_mul_dualGram hHex, Matrix.mul_one]

/-- Explicit dual lattice frequency formula on the hexagonal 2-torus `LatticeFlatTorus hHex`. -/
theorem latticeFreq_hexLatticeMatrix (n : Fin 2 → ℤ) :
    latticeFreq hexLatticeMatrix n =
      8 * Real.pi ^ 2 / Real.sqrt 3 *
        ((n 0 : ℝ) ^ 2 - (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2) := by
  rw [latticeFreq_eq_dotProduct, dualGram_hexLatticeMatrix, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]; ring

/-- First nonzero Laplace–Beltrami eigenvalue of the unit-area hexagonal 2-torus:
`λ₁ = 8π² / √3`. -/
theorem laplaceEigenvalue_latticeTorus_hexLatticeMatrix_one
    (hHex : hexLatticeMatrix.det ≠ 0 := by rw [det_hexLatticeMatrix]; exact one_ne_zero) :
    laplaceEigenvalue (TorusModel 2) (LatticeFlatTorus hHex) 1 = 8 * Real.pi ^ 2 / Real.sqrt 3 := by
  refine le_antisymm ?_ ?_
  · let n₀ : Fin 2 → ℤ := ![1, 0]
    refine (laplaceEigenvalue_latticeTorus_one_le hHex (n := n₀)
      (fun h ↦ by have := congrFun h 0; simp [n₀] at this)).trans_eq ?_
    rw [latticeFreq_hexLatticeMatrix]; simp [n₀]
  · rw [← le_laplaceEigenvalue_latticeTorus_one_iff (by omega) hHex]; intro n hn
    rw [latticeFreq_hexLatticeMatrix]
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by_contra fun hall ↦ by
      push Not at hall; exact hn (funext fun i ↦ by fin_cases i <;> simp [hall])
    have hquad : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 - (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
      have hpos : 0 < (n 0 - n 1) ^ 2 + n 0 ^ 2 + n 1 ^ 2 := by
        rcases hne with h0 | h1 <;> positivity
      exact_mod_cast (show 1 ≤ n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2 by
        have h2 : 2 * (n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2) =
            (n 0 - n 1) ^ 2 + n 0 ^ 2 + n 1 ^ 2 := by ring
        omega)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hquad (by positivity)

/-- Multiplicity of `λ₁ = 8π² / √3` on the unit-area hexagonal 2-torus is `6`. -/
theorem ncard_laplaceEigenvalue_latticeTorus_hexLatticeMatrix_one
    (hHex : hexLatticeMatrix.det ≠ 0 := by rw [det_hexLatticeMatrix]; exact one_ne_zero) :
    {k : ℕ | laplaceEigenvalue (TorusModel 2) (LatticeFlatTorus hHex) k =
      8 * Real.pi ^ 2 / Real.sqrt 3}.ncard = 6 := by
  rw [ncard_laplaceEigenvalue_eq_latticeFreq_eq (by omega) hHex (8 * Real.pi ^ 2 / Real.sqrt 3)]
  let S : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}
  have hset : {n : Fin 2 → ℤ | latticeFreq hexLatticeMatrix n = 8 * Real.pi ^ 2 / Real.sqrt 3} =
      (S : Set (Fin 2 → ℤ)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
    rw [latticeFreq_hexLatticeMatrix]
    have hcoef_ne : (8 * Real.pi ^ 2 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num⟩
    have hint : n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2 = 1 := Int.cast_injective (α := ℝ) (by
      push_cast; exact mul_left_cancel₀ hcoef_ne (by simpa using h))
    have h2 : (n 0 - n 1) ^ 2 + n 0 ^ 2 + n 1 ^ 2 = 2 := by linarith
    obtain ⟨h0l, h0u, h1l, h1u⟩ : -1 ≤ n 0 ∧ n 0 ≤ 1 ∧ -1 ≤ n 1 ∧ n 1 ≤ 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (n 0 - n 1), sq_nonneg (n 0), sq_nonneg (n 1)]
    rw [show n = ![n 0, n 1] from funext fun i ↦ by fin_cases i <;> rfl]
    interval_cases a : n 0 <;> interval_cases b : n 1 <;> first | omega | simp_all
  rw [hset, Set.ncard_coe_finset]; decide

end RectHexExamples

end UnitAddTorus
