/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Spectrum
public import PaperLib.Geometry.Sphere.CapVolume

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lattice Flat Tori: Ellipsoid Lattice-Point Remainder and Weyl's Asymptotic Law

Establishes under standard Lean axioms the Weyl constant `UnitAddTorus.weylConstant`, the
spectral counting function `UnitAddTorus.latticeCountingFun` of the lattice flat torus
`UnitAddTorus.LatticeFlatTorus hB`, an explicit cube-tiling remainder bound for dual lattice points
in ellipsoids, and Weyl's asymptotic law for both the eigenvalue counting function and the ordered
Laplace–Beltrami eigenvalues, together with volume-normalization scale invariance and `d = 1, 2`
specializations.

## Main declarations

* Weyl constant: `UnitAddTorus.weylConstant`, `UnitAddTorus.weylConstant_def`,
  `UnitAddTorus.weylConstant_pos`, `UnitAddTorus.weylConstant_eq_gamma`,
  `UnitAddTorus.weylConstant_one`, `UnitAddTorus.weylConstant_two`,
  `UnitAddTorus.weylConstant_three`.
* Counting function & spectral order bridge: `UnitAddTorus.latticeCountingFun`,
  `UnitAddTorus.latticeCountingFun_def`, `UnitAddTorus.latticeCountingFun_eq_card_finset`,
  `UnitAddTorus.latticeCountingFun_mono`, `UnitAddTorus.latticeCountingFun_eq_zero_of_neg`,
  `UnitAddTorus.monotone_laplaceEigenvalue_latticeTorus`,
  `UnitAddTorus.ncard_laplaceEigenvalue_le_eq_latticeCountingFun`,
  `UnitAddTorus.succ_le_latticeCountingFun_laplaceEigenvalue`,
  `UnitAddTorus.latticeCountingFun_le_of_lt_laplaceEigenvalue`.
* Ellipsoid lattice-point remainder & counting asymptotics:
  `UnitAddTorus.volume_real_closedBall_euclideanSpace_of_pos`,
  `UnitAddTorus.latticeCountingFun_two_sided_bounds`,
  `UnitAddTorus.abs_latticeCountingFun_sub_le`,
  `UnitAddTorus.tendsto_latticeCountingFun_div_rpow`.
* Weyl's asymptotic law, scale invariance, and specializations:
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus_atTop`,
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus_div_rpow`,
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus_div_rpow_volume`,
  `UnitAddTorus.laplaceEigenvalue_mul_totalVolume_rpow_smul`,
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus_fin_one`,
  `UnitAddTorus.tendsto_laplaceEigenvalue_latticeTorus_fin_two`,
  `UnitAddTorus.tendsto_latticeCountingFun_div_fin_two`.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti TauCeti.Manifold
open scoped Manifold Real Topology

namespace UnitAddTorus

/-! ### The Euclidean Weyl constant -/

section WeylConstant

/-- The `d`-dimensional Weyl constant `4 * ω_d ^ (-(2 : ℝ) / d)`, where `ω_d` is the Euclidean
unit-ball volume `Metric.unitBallVolume d`. -/
def weylConstant (d : ℕ) : ℝ :=
  4 * (Metric.unitBallVolume d) ^ (-(2 : ℝ) / d)

/-- Definitional unfolding of `UnitAddTorus.weylConstant`. -/
theorem weylConstant_def (d : ℕ) :
    weylConstant d = 4 * (Metric.unitBallVolume d) ^ (-(2 : ℝ) / d) := (rfl)

/-- For every dimension `d`, `UnitAddTorus.weylConstant d` is strictly positive. -/
theorem weylConstant_pos (d : ℕ) : 0 < weylConstant d :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (Metric.unitBallVolume_pos d) _)

/-- Gamma-function formula for the Weyl constant in every positive dimension `d ≥ 1`:
`weylConstant d = 4 * Γ(d / 2 + 1) ^ (2 / d) / π`. -/
theorem weylConstant_eq_gamma {d : ℕ} (hd : 1 ≤ d) :
    weylConstant d = 4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ ((2 : ℝ) / d) / Real.pi := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_pow : (Real.pi ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) = Real.pi := by
    rw [← Real.rpow_mul Real.pi_pos.le,
      show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp [hd_ne], Real.rpow_one]
  have hball_pos : 0 < Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  rw [weylConstant_def, Metric.unitBallVolume_def, neg_div, Real.rpow_neg hball_pos.le,
    ← Real.inv_rpow hball_pos.le, inv_div,
    Real.div_rpow hgam_pos.le (Real.rpow_pos_of_pos Real.pi_pos _).le, hpi_pow]
  ring

/-- In dimension `1`, the Weyl constant equals `1`. -/
@[simp, grind =]
theorem weylConstant_one : weylConstant 1 = 1 := by
  rw [weylConstant_def, Metric.unitBallVolume_one, Nat.cast_one, div_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- In dimension `2`, the Weyl constant equals `4 / π`. -/
@[simp, grind =]
theorem weylConstant_two : weylConstant 2 = 4 / Real.pi := by
  rw [weylConstant_def, Metric.unitBallVolume_two, Nat.cast_ofNat,
    show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

private lemma unitBallVolume_three : Metric.unitBallVolume 3 = 4 * Real.pi / 3 := by
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Nat.cast_ofNat, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hP : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [Nat.cast_ofNat, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [Metric.unitBallVolume_def, hP, hG]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- In dimension `3`, the Weyl constant equals `4 * (3 / (4π)) ^ (2 / 3)`. -/
@[simp, grind =]
theorem weylConstant_three : weylConstant 3 = 4 * (3 / (4 * Real.pi)) ^ ((2 : ℝ) / 3) := by
  rw [weylConstant_def, unitBallVolume_three, Nat.cast_ofNat, neg_div,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

end WeylConstant

/-! ### Eigenvalue counting function and spectral order bridge -/

section CountingFunction

/-- The eigenvalue counting function `N_B(r) = #{n : Fin d → ℤ | latticeFreq B n ≤ r}` of the
lattice flat torus `LatticeFlatTorus hB`. -/
def latticeCountingFun {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : ℕ :=
  ({n : Fin d → ℤ | latticeFreq B n ≤ r}).ncard

/-- Definitional unfolding of `UnitAddTorus.latticeCountingFun`. -/
theorem latticeCountingFun_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    latticeCountingFun B r = ({n : Fin d → ℤ | latticeFreq B n ≤ r}).ncard := (rfl)

/-- For invertible `B`, `latticeCountingFun B r` equals the `Finset.card` of the finite sublevel
set `{n | latticeFreq B n ≤ r}`. -/
theorem latticeCountingFun_eq_card_finset {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (r : ℝ) :
    latticeCountingFun B r = (finite_latticeFreq_le hB r).toFinset.card := by
  rw [latticeCountingFun_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Monotonicity of `UnitAddTorus.latticeCountingFun B` in the threshold `r` when `B.det ≠ 0`. -/
theorem latticeCountingFun_mono {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : latticeCountingFun B r₁ ≤ latticeCountingFun B r₂ := by
  rw [latticeCountingFun_def, latticeCountingFun_def]
  exact Set.ncard_le_ncard (fun _ hn ↦ le_trans hn h) (finite_latticeFreq_le hB r₂)

/-- For any strictly negative threshold `r < 0`, `latticeCountingFun B r = 0`. -/
theorem latticeCountingFun_eq_zero_of_neg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : r < 0) : latticeCountingFun B r = 0 := by
  rw [latticeCountingFun_def, show {n : Fin d → ℤ | latticeFreq B n ≤ r} = ∅ from by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hr (latticeFreq_nonneg B n), Set.ncard_empty]

/-- Monotonicity of `k ↦ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k` for `d ≥ 1` and
`B.det ≠ 0`. -/
theorem monotone_laplaceEigenvalue_latticeTorus {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Monotone (laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB)) := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  intro j k hjk
  rw [laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ j,
    laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k]
  exact hσ hjk

/-- Sublevel cardinality equality: `#{k | λ_k(T_B) ≤ r} = latticeCountingFun B r`. -/
theorem ncard_laplaceEigenvalue_le_eq_latticeCountingFun {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (r : ℝ) :
    {k : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤ r}.ncard =
      latticeCountingFun B r := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  have hset : {k : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤ r} =
      σ.symm '' {n : Fin d → ℤ | latticeFreq B n ≤ r} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image,
      laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k]
    exact ⟨fun hk ↦ ⟨σ k, hk, σ.symm_apply_apply k⟩,
      fun ⟨_, hn, hkn⟩ ↦ by rwa [← hkn, σ.apply_symm_apply]⟩
  rw [latticeCountingFun_def, hset, Set.ncard_image_of_injective _ σ.symm.injective]

/-- Lower bound on `latticeCountingFun` at `λ_k(T_B)`: `k + 1 ≤ latticeCountingFun B (λ_k)`. -/
theorem succ_le_latticeCountingFun_laplaceEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (k : ℕ) :
    k + 1 ≤ latticeCountingFun B (laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k) := by
  obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
  rw [latticeCountingFun_eq_card_finset hB,
    laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k]
  have hsub : (Finset.range (k + 1)).image σ ⊆
      (finite_latticeFreq_le hB (latticeFreq B (σ k))).toFinset := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    rw [Set.Finite.mem_toFinset]
    exact hσ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card hsub

/-- Upper bound on `latticeCountingFun` below `λ_k(T_B)`: if `r < λ_k(T_B)`, then
`latticeCountingFun B r ≤ k`. -/
theorem latticeCountingFun_le_of_lt_laplaceEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {k : ℕ} {r : ℝ}
    (hr : r < laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k) :
    latticeCountingFun B r ≤ k := by
  rw [← ncard_laplaceEigenvalue_le_eq_latticeCountingFun hd hB r]
  have hsub : {j : ℕ | laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) j ≤ r} ⊆
      (Finset.range k : Set ℕ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hjk
    push Not at hjk
    exact absurd (le_trans (monotone_laplaceEigenvalue_latticeTorus hd hB hjk) hj)
      (not_le_of_gt hr)
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
    (by rw [Set.ncard_coe_finset, Finset.card_range])

end CountingFunction

/-! ### Ellipsoid lattice-point remainder bounds and counting asymptotics -/

section EllipsoidCounting

/-- For any positive radius `r > 0`, the real Lebesgue volume of `Metric.closedBall 0 r` in
`EuclideanSpace ℝ (Fin d)` equals `Metric.unitBallVolume d * r ^ d`. -/
theorem volume_real_closedBall_euclideanSpace_of_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      Metric.unitBallVolume d * r ^ d := by
  rw [Measure.addHaar_real_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) hr.le,
    finrank_euclideanSpace_fin, Metric.volume_real_unitBall_euclideanSpace, mul_comm]

private def intCube (d : ℕ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (n i : ℝ) ≤ x.ofLp i ∧ x.ofLp i < (n i : ℝ) + 1}

private lemma measurableSet_intCube (d : ℕ) (n : Fin d → ℤ) : MeasurableSet (intCube d n) := by
  have hbox : MeasurableSet (Set.univ.pi fun i : Fin d ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : intCube d n =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)) := by
    ext x; simp [intCube]
  rw [hpre]
  exact hbox.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

private lemma volume_intCube (d : ℕ) (n : Fin d → ℤ) : volume (intCube d n) = 1 := by
  have hpre := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (s := intCube d n) (measurableSet_intCube d n).nullMeasurableSet
  have hset : WithLp.toLp 2 ⁻¹' intCube d n =
      Set.univ.pi fun i : Fin d ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1) := by
    ext x; simp [intCube]
  rw [hset, MeasureTheory.volume_pi, Measure.pi_pi] at hpre
  simpa [Real.volume_Ico] using hpre.symm

private lemma mem_intCube_floor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ intCube d (fun i ↦ ⌊x.ofLp i⌋) := fun i ↦
  ⟨Int.floor_le (x.ofLp i), Int.lt_floor_add_one (x.ofLp i)⟩

private lemma pairwise_disjoint_intCube (d : ℕ) :
    Pairwise fun n m ↦ Disjoint (intCube d n) (intCube d m) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hxn hxm
  apply hnm
  ext i
  have h1 : ⌊x.ofLp i⌋ = n i := Int.floor_eq_iff.mpr (hxn i)
  have h2 : ⌊x.ofLp i⌋ = m i := Int.floor_eq_iff.mpr (hxm i)
  exact h1.symm.trans h2

private lemma norm_sub_le_sqrt_of_mem_intCube {d : ℕ} {n : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ intCube d n) :
    ‖x - WithLp.toLp 2 (fun i ↦ (n i : ℝ))‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun j ↦ (n j : ℝ))) i‖ ^ 2
      ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ?_
    _ = (d : ℝ) := by simp
  have hcoord := hx i
  have habs : |x.ofLp i - (n i : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change ‖x.ofLp i - (n i : ℝ)‖ ^ 2 ≤ 1
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (x.ofLp i - (n i : ℝ))]

private lemma det_mulVecEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (mulVecEuclideanCLM M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) = M.det := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hconj : (mulVecEuclideanCLM M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (e : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ Matrix.mulVecLin M ∘ₗ
        (e.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) := by
    ext x i; simp [e, mulVecEuclideanCLM_ofLp]; rfl
  rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin]

private lemma norm_mulVecEuclideanCLM_inv_transpose_pos {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    0 < ‖mulVecEuclideanCLM B⁻¹ᵀ‖ := by
  by_contra hle
  push Not at hle
  have h0 : ‖mulVecEuclideanCLM B⁻¹ᵀ‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hclm : mulVecEuclideanCLM B⁻¹ᵀ = 0 := norm_eq_zero.mp h0
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hmul : B⁻¹ᵀ *ᵥ e0.ofLp = 0 := by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      (f e0).ofLp) hclm
    simpa [mulVecEuclideanCLM_ofLp] using this
  have hid : e0.ofLp = 0 := by
    calc e0.ofLp = (Bᵀ * B⁻¹ᵀ) *ᵥ e0.ofLp := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
            Matrix.transpose_one, one_mulVec]
      _ = Bᵀ *ᵥ (B⁻¹ᵀ *ᵥ e0.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hval := congrFun hid ⟨0, hd⟩
  simp [e0] at hval

private lemma latticeFreq_le_iff_norm_mulVec_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hlam : 0 < lam) (n : Fin d → ℤ) :
    latticeFreq B n ≤ lam ↔
      ‖mulVecEuclideanCLM B⁻¹ᵀ (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ ≤
        Real.sqrt lam / (2 * Real.pi) := by
  let y := mulVecEuclideanCLM B⁻¹ᵀ (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))
  have hy_eq : WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (n i : ℝ)) = y := by
    ext i; simp [y, mulVecEuclideanCLM_ofLp]
  rw [latticeFreq_def, hy_eq,
    show 4 * Real.pi ^ 2 * ‖y‖ ^ 2 = (2 * Real.pi * ‖y‖) ^ 2 by ring,
    ← Real.sq_sqrt hlam.le,
    sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (Real.sqrt_nonneg _),
    Real.sq_sqrt hlam.le, mul_comm (2 * Real.pi) ‖y‖, le_div_iff₀ (by positivity)]

/-- **Two-sided ellipsoid lattice-point counting bounds**: for `1 ≤ d`, `B.det ≠ 0`, and
`lam > 0`, letting `R = √lam / (2π)` and `ρ_B = √d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖`,
`ω_d |det B| (max (R - ρ_B) 0)^d ≤ N_B(lam) ≤ ω_d |det B| (R + ρ_B)^d`. -/
theorem latticeCountingFun_two_sided_bounds {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    Metric.unitBallVolume d * |B.det| *
        (max (Real.sqrt lam / (2 * Real.pi) - Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖) 0) ^ d ≤
      (latticeCountingFun B lam : ℝ) ∧
    (latticeCountingFun B lam : ℝ) ≤
      Metric.unitBallVolume d * |B.det| *
        (Real.sqrt lam / (2 * Real.pi) + Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖) ^ d := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := mulVecEuclideanCLM B⁻¹ᵀ
  let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := mulVecEuclideanCLM Bᵀ
  have hST : ∀ x, S (T x) = x := fun x ↦ by
    ext i
    simp only [S, T, mulVecEuclideanCLM_ofLp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one, one_mulVec]
  have hTS : ∀ x, T (S x) = x := fun x ↦ by
    ext i
    simp only [S, T, mulVecEuclideanCLM_ofLp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one, one_mulVec]
  let eT : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofContinuousLinearMap T S (ContinuousLinearMap.ext hTS)
      (ContinuousLinearMap.ext hST)
  let P : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ T '' intCube d n
  have hP_meas : ∀ n, MeasurableSet (P n) := fun n ↦ by
    have himg : P n = eT.symm ⁻¹' intCube d n := by
      change (eT : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' intCube d n =
        eT.symm ⁻¹' intCube d n
      exact eT.image_eq_preimage_symm (intCube d n)
    rw [himg]
    exact (measurableSet_intCube d n).preimage eT.symm.continuous.measurable
  have hP_disj : Pairwise fun n m ↦ Disjoint (P n) (P m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
    have hx : x₁ = x₂ := by rw [← hST x₁, ← hST x₂, hy₁, hy₂]
    exact Set.disjoint_left.mp (pairwise_disjoint_intCube d hnm) hx₁ (hx ▸ hx₂)
  have hdet_T : |LinearMap.det (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d))| = |B.det|⁻¹ := by
    change |LinearMap.det (mulVecEuclideanCLM B⁻¹ᵀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d))| = |B.det|⁻¹
    rw [det_mulVecEuclideanCLM, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, abs_inv]
  have hP_vol : ∀ n, volume (P n) = ENNReal.ofReal |B.det|⁻¹ := fun n ↦ by
    rw [Measure.addHaar_image_continuousLinearMap volume T (intCube d n), hdet_T,
      volume_intCube d n, mul_one]
  let F : Finset (Fin d → ℤ) := (finite_latticeFreq_le hB lam).toFinset
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n ∈ F, P n
  have hU_vol : volume.real U = (latticeCountingFun B lam : ℝ) * |B.det|⁻¹ := by
    have hvol : volume U = ∑ n ∈ F, volume (P n) :=
      measure_biUnion_finset (fun _ _ _ _ hne ↦ hP_disj hne) fun n _ ↦ hP_meas n
    rw [Measure.real_def, hvol]
    simp_rw [hP_vol]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
      ← latticeCountingFun_eq_card_finset hB lam]
  let R : ℝ := Real.sqrt lam / (2 * Real.pi)
  let ρ : ℝ := Real.sqrt d * ‖T‖
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hlam) (by positivity)
  have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hB
  have hP_diff : ∀ (n : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)}, x ∈ intCube d n →
      ‖T x - T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ ≤ ρ := by
    intro n x hx
    rw [← map_sub]
    calc ‖T (x - WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖
        ≤ ‖T‖ * ‖x - WithLp.toLp 2 (fun i ↦ (n i : ℝ))‖ := T.le_opNorm _
      _ ≤ ‖T‖ * Real.sqrt d :=
          mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_of_mem_intCube hx) (norm_nonneg _)
      _ = ρ := mul_comm _ _
  have hU_sub : U ⊆ Metric.closedBall 0 (R + ρ) := by
    intro y hy
    simp only [U, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨n, hnF, x, hxQ, rfl⟩ := hy
    have hvn : ‖T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ ≤ R :=
      (latticeFreq_le_iff_norm_mulVec_le hlam n).mp
        ((Set.Finite.mem_toFinset (finite_latticeFreq_le hB lam)).mp hnF)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖T x‖ = ‖T (WithLp.toLp 2 (fun i ↦ (n i : ℝ))) +
          (T x - T (WithLp.toLp 2 (fun i ↦ (n i : ℝ))))‖ := by rw [add_sub_cancel]
      _ ≤ ‖T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ +
          ‖T x - T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ := norm_add_le _ _
      _ ≤ R + ρ := add_le_add hvn (hP_diff n hxQ)
  have hU_fin : volume U ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hU_sub)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + ρ)).measure_lt_top).ne
  have h_upper :
      (latticeCountingFun B lam : ℝ) ≤ Metric.unitBallVolume d * |B.det| * (R + ρ) ^ d := by
    have hle := measureReal_mono (μ := volume) hU_sub
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + ρ)).measure_lt_top.ne
    rw [hU_vol, volume_real_closedBall_euclideanSpace_of_pos d (by linarith)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hdet_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hdet_pos.ne', mul_one] at hmul
    exact hmul.trans_eq (by ring)
  have h_lower : Metric.unitBallVolume d * |B.det| * (max (R - ρ) 0) ^ d ≤
      (latticeCountingFun B lam : ℝ) := by
    by_cases hRp : R - ρ ≤ 0
    · rw [max_eq_right hRp, zero_pow (by omega : d ≠ 0), mul_zero]
      exact Nat.cast_nonneg _
    · push Not at hRp
      rw [max_eq_left hRp.le]
      have hsub_U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R - ρ) ⊆ U := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        let x := S y
        let n : Fin d → ℤ := fun i ↦ ⌊x.ofLp i⌋
        have hxQ : x ∈ intCube d n := mem_intCube_floor x
        have hy_eq : T x = y := hTS y
        have hvn : ‖T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ ≤ R := by
          calc ‖T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖
              = ‖T x - (T x - T (WithLp.toLp 2 (fun i ↦ (n i : ℝ))))‖ := by rw [sub_sub_cancel]
            _ ≤ ‖T x‖ + ‖T x - T (WithLp.toLp 2 (fun i ↦ (n i : ℝ)))‖ := norm_sub_le _ _
            _ ≤ (R - ρ) + ρ := add_le_add (hy_eq ▸ hy) (hP_diff n hxQ)
            _ = R := by ring
        have hnF : n ∈ F := (Set.Finite.mem_toFinset (finite_latticeFreq_le hB lam)).mpr
          ((latticeFreq_le_iff_norm_mulVec_le hlam n).mpr hvn)
        simp only [U, Set.mem_iUnion, exists_prop]
        exact ⟨n, hnF, x, hxQ, hy_eq⟩
      have hle := measureReal_mono hsub_U hU_fin
      rw [hU_vol, volume_real_closedBall_euclideanSpace_of_pos d hRp] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hdet_pos.le
      rw [mul_assoc (latticeCountingFun B lam : ℝ), inv_mul_cancel₀ hdet_pos.ne', mul_one] at hmul
      exact (by ring : Metric.unitBallVolume d * |B.det| * (R - ρ) ^ d =
        Metric.unitBallVolume d * (R - ρ) ^ d * |B.det|).trans_le hmul
  exact ⟨h_lower, h_upper⟩

private lemma pow_sub_pow_le_nat_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * (b - a) * b ^ (d - 1) := by
  rw [← geom_sum₂_mul b a d]
  have hsum : ∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i) ≤
      (d : ℝ) * b ^ (d - 1) := by
    calc ∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)
        ≤ ∑ _ ∈ Finset.range d, b ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (d - 1 - i)
              ≤ b ^ i * b ^ (d - 1 - i) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ ha hab _) (pow_nonneg (ha.trans hab) _)
            _ = b ^ (i + (d - 1 - i)) := (pow_add b _ _).symm
            _ = b ^ (d - 1) := by rw [Nat.add_sub_of_le hid]
      _ = (d : ℝ) * b ^ (d - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)) * (b - a)
      ≤ ((d : ℝ) * b ^ (d - 1)) * (b - a) :=
        mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)
    _ = (d : ℝ) * (b - a) * b ^ (d - 1) := by ring

/-- **Explicit ellipsoid lattice-point remainder bound**: for `1 ≤ d`, `B.det ≠ 0`, and
`lam ≥ (2π ρ_B)²` with `ρ_B = √d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖` and `R = √lam / (2π)`,
`|N_B(lam) - ω_d |det B| (2π)^{-d} lam^{d/2}| ≤ d ω_d |det B| ρ_B (R + ρ_B)^{d-1}`. -/
theorem abs_latticeCountingFun_sub_le {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {lam : ℝ}
    (hlam : (2 * Real.pi * (Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖)) ^ 2 ≤ lam) :
    |(latticeCountingFun B lam : ℝ) -
        Metric.unitBallVolume d * |B.det| * (2 * Real.pi) ^ (-(d : ℤ)) * lam ^ ((d : ℝ) / 2)| ≤
      (d : ℝ) * Metric.unitBallVolume d * |B.det| *
        (Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖) *
        (Real.sqrt lam / (2 * Real.pi) + Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖) ^ (d - 1) := by
  let ρ : ℝ := Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖
  have hρ_pos : 0 < ρ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      (norm_mulVecEuclideanCLM_inv_transpose_pos hd hB)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (sq_pos_of_pos (by positivity)) hlam
  let R : ℝ := Real.sqrt lam / (2 * Real.pi)
  have hρ_le_R : ρ ≤ R := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc 2 * Real.pi * ρ
        = Real.sqrt ((2 * Real.pi * ρ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam
  have hR_sub_nn : 0 ≤ R - ρ := sub_nonneg.mpr hρ_le_R
  have hbounds := latticeCountingFun_two_sided_bounds hd hB hlam_pos
  rw [max_eq_left hR_sub_nn] at hbounds
  have hR_pow : (Real.sqrt lam / (2 * Real.pi)) ^ d =
      (2 * Real.pi) ^ (-(d : ℤ)) * lam ^ ((d : ℝ) / 2) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast (2 * Real.pi) d, ← _root_.zpow_neg,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hlam_pos.le, mul_comm]
    congr 2
    ring
  have hV_nn : 0 ≤ Metric.unitBallVolume d * |B.det| :=
    mul_nonneg (Metric.unitBallVolume_pos d).le (abs_nonneg _)
  have h_diff_up : (R + ρ) ^ d - R ^ d ≤ (d : ℝ) * ρ * (R + ρ) ^ (d - 1) := by
    have h := pow_sub_pow_le_nat_mul_sub (show 0 ≤ R by positivity)
      (le_add_of_nonneg_right hρ_pos.le) d
    rwa [add_sub_cancel_left] at h
  have h_diff_dn : R ^ d - (R - ρ) ^ d ≤ (d : ℝ) * ρ * (R + ρ) ^ (d - 1) := by
    have h1 := pow_sub_pow_le_nat_mul_sub hR_sub_nn
      (sub_le_self R hρ_pos.le : R - ρ ≤ R) d
    have h2 : R ^ (d - 1) ≤ (R + ρ) ^ (d - 1) :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by positivity))
        (le_add_of_nonneg_right hρ_pos.le) _
    calc R ^ d - (R - ρ) ^ d
        ≤ (d : ℝ) * (R - (R - ρ)) * R ^ (d - 1) := h1
      _ = (d : ℝ) * ρ * R ^ (d - 1) := by ring
      _ ≤ (d : ℝ) * ρ * (R + ρ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d) hρ_pos.le)
  rw [mul_assoc (Metric.unitBallVolume d * |B.det|), ← hR_pow]
  rw [abs_le]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left h_diff_dn hV_nn
    linarith [hbounds.1]
  · have hmul := mul_le_mul_of_nonneg_left h_diff_up hV_nn
    linarith [hbounds.2]

/-- **Weyl counting asymptotic law** for `LatticeFlatTorus hB`: for `1 ≤ d` and `B.det ≠ 0`,
`N_B(lam) / lam^(d/2) → (ω_d / (2π)^d) * |det B|` as `lam → +∞`. -/
theorem tendsto_latticeCountingFun_div_rpow {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun lam : ℝ ↦ (latticeCountingFun B lam : ℝ) / lam ^ ((d : ℝ) / 2))
      Filter.atTop (nhds (Metric.unitBallVolume d / (2 * Real.pi) ^ d * |B.det|)) := by
  let ρ : ℝ := Real.sqrt d * ‖mulVecEuclideanCLM B⁻¹ᵀ‖
  let L : ℝ := Metric.unitBallVolume d / (2 * Real.pi) ^ d * |B.det|
  let K : ℝ := (d : ℝ) * Metric.unitBallVolume d * |B.det| * ρ / Real.pi ^ (d - 1)
  have hK_tend : Tendsto (fun lam : ℝ ↦ K * lam ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  have hbound : ∀ᶠ lam in atTop,
      |(latticeCountingFun B lam : ℝ) / lam ^ ((d : ℝ) / 2) - L| ≤
        K * lam ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max 1 ((2 * Real.pi * ρ) ^ 2))] with lam hlam
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam1
    have hlam_rho : (2 * Real.pi * ρ) ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
    have hpow_pos : 0 < lam ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hlam_pos _
    have hL_eq : L * lam ^ ((d : ℝ) / 2) =
        Metric.unitBallVolume d * |B.det| * (2 * Real.pi) ^ (-(d : ℤ)) * lam ^ ((d : ℝ) / 2) := by
      rw [show L = Metric.unitBallVolume d * |B.det| * ((2 * Real.pi) ^ d)⁻¹ by
        simp only [L]; ring, ← zpow_natCast (2 * Real.pi) d, ← _root_.zpow_neg]
    have hrem := abs_latticeCountingFun_sub_le hd hB hlam_rho
    have hR_le : Real.sqrt lam / (2 * Real.pi) + ρ ≤ Real.sqrt lam / Real.pi := by
      have hρ_le : ρ ≤ Real.sqrt lam / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        calc 2 * Real.pi * ρ
            = Real.sqrt ((2 * Real.pi * ρ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam_rho
      have hhalf : Real.sqrt lam / (2 * Real.pi) + Real.sqrt lam / (2 * Real.pi) =
          Real.sqrt lam / Real.pi := by ring
      linarith
    have hpow_le : (Real.sqrt lam / (2 * Real.pi) + ρ) ^ (d - 1) ≤
        (Real.sqrt lam) ^ (d - 1) / Real.pi ^ (d - 1) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hR_le _
    have hlam_rpow : (Real.sqrt lam) ^ (d - 1) / lam ^ ((d : ℝ) / 2) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
        ← Real.rpow_sub hlam_pos, Nat.cast_sub hd, Nat.cast_one]
      congr 1; ring
    have hcoeff_nn : 0 ≤ (d : ℝ) * Metric.unitBallVolume d * |B.det| * ρ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Metric.unitBallVolume_pos d).le)
        (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    calc |(latticeCountingFun B lam : ℝ) / lam ^ ((d : ℝ) / 2) - L|
        = |((latticeCountingFun B lam : ℝ) - L * lam ^ ((d : ℝ) / 2)) /
            lam ^ ((d : ℝ) / 2)| := by
          rw [sub_div, mul_div_cancel_right₀ _ hpow_pos.ne']
      _ = |(latticeCountingFun B lam : ℝ) - L * lam ^ ((d : ℝ) / 2)| /
            lam ^ ((d : ℝ) / 2) := by
          rw [abs_div, abs_of_pos hpow_pos]
      _ ≤ ((d : ℝ) * Metric.unitBallVolume d * |B.det| * ρ *
            (Real.sqrt lam / (2 * Real.pi) + ρ) ^ (d - 1)) / lam ^ ((d : ℝ) / 2) := by
          rw [hL_eq]
          exact div_le_div_of_nonneg_right hrem hpow_pos.le
      _ ≤ ((d : ℝ) * Metric.unitBallVolume d * |B.det| * ρ *
            ((Real.sqrt lam) ^ (d - 1) / Real.pi ^ (d - 1))) / lam ^ ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn) hpow_pos.le
      _ = K * ((Real.sqrt lam) ^ (d - 1) / lam ^ ((d : ℝ) / 2)) := by
          simp only [K]; ring
      _ = K * lam ^ (-(1 / 2 : ℝ)) := by rw [hlam_rpow]
  have hlo : Tendsto (fun lam : ℝ ↦ L - K * lam ^ (-(1 / 2 : ℝ))) atTop (nhds L) := by
    simpa using tendsto_const_nhds.sub hK_tend
  have hhi : Tendsto (fun lam : ℝ ↦ L + K * lam ^ (-(1 / 2 : ℝ))) atTop (nhds L) := by
    simpa using tendsto_const_nhds.add hK_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbound.mono fun _ h ↦ by linarith [(abs_le.mp h).1])
    (hbound.mono fun _ h ↦ by linarith [(abs_le.mp h).2])

end EllipsoidCounting

/-! ### Weyl's asymptotic law for eigenvalues, scale invariance, and `d = 1, 2` specializations -/

section WeylLaw

/-- Divergence of the Laplace–Beltrami eigenvalues of `LatticeFlatTorus hB` (`1 ≤ d`, `B.det ≠ 0`):
`λ_k(T_B) → +∞` as `k → ∞`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus_atTop {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨latticeCountingFun B M, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := succ_le_latticeCountingFun_laplaceEigenvalue hd hB k
  have h2 := latticeCountingFun_mono hB hlt.le
  omega

/-- **Weyl's asymptotic law** for `LatticeFlatTorus hB`: for `1 ≤ d` and `B.det ≠ 0`,
`λ_k(T_B) * |det B|^(2/d) / k^(2/d) → weylConstant d * π²` as `k → ∞`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus_div_rpow {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
        laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k * |B.det| ^ ((2 : ℝ) / d) /
          (k : ℝ) ^ ((2 : ℝ) / d))
      Filter.atTop (nhds (weylConstant d * Real.pi ^ 2)) := by
  let lam : ℕ → ℝ := fun k ↦ laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k
  let C : ℝ := Metric.unitBallVolume d / (2 * Real.pi) ^ d * |B.det|
  have hC_pos : 0 < C := by
    have := abs_pos.mpr hB
    have := Metric.unitBallVolume_pos d
    positivity
  have hlam_top : Tendsto lam atTop atTop :=
    tendsto_laplaceEigenvalue_latticeTorus_atTop hd hB
  have hN_lam : Tendsto (fun k : ℕ ↦
      (latticeCountingFun B (lam k) : ℝ) / (lam k) ^ ((d : ℝ) / 2)) atTop (nhds C) :=
    (tendsto_latticeCountingFun_div_rpow hd hB).comp hlam_top
  have hlam_sub_top : Tendsto (fun k : ℕ ↦ lam k - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using hlam_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hN_sub_pre : Tendsto (fun k : ℕ ↦
      (latticeCountingFun B (lam k - 1) : ℝ) / (lam k - 1) ^ ((d : ℝ) / 2)) atTop (nhds C) :=
    (tendsto_latticeCountingFun_div_rpow hd hB).comp hlam_sub_top
  have h_ratio : Tendsto (fun k : ℕ ↦ (lam k - 1) / lam k) atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / lam k) atTop (nhds 1) := by
      simpa only [sub_zero, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlam_top)
    refine h1.congr' ?_
    filter_upwards [hlam_top.eventually_gt_atTop 0] with k hk
    field_simp [hk.ne']
  have h_ratio_pow :
      Tendsto (fun k : ℕ ↦ ((lam k - 1) / lam k) ^ ((d : ℝ) / 2)) atTop (nhds 1) := by
    simpa using (h_ratio.rpow_const (Or.inl one_ne_zero))
  have hN_sub : Tendsto (fun k : ℕ ↦
      (latticeCountingFun B (lam k - 1) : ℝ) / (lam k) ^ ((d : ℝ) / 2)) atTop (nhds C) := by
    have hmul : Tendsto (fun k : ℕ ↦
        ((latticeCountingFun B (lam k - 1) : ℝ) / (lam k - 1) ^ ((d : ℝ) / 2)) *
          ((lam k - 1) / lam k) ^ ((d : ℝ) / 2)) atTop (nhds (C * 1)) :=
      hN_sub_pre.mul h_ratio_pow
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hlam_top.eventually_gt_atTop 1] with k hk
    have hsub_pos : 0 < lam k - 1 := sub_pos.mpr hk
    have hsub_rpow_ne : (lam k - 1) ^ ((d : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hsub_pos _).ne'
    rw [Real.div_rpow hsub_pos.le (lt_trans zero_lt_one hk).le]
    field_simp [hsub_rpow_ne]
  have h_inv_C : Tendsto (fun k : ℕ ↦ (k : ℝ) / (lam k) ^ ((d : ℝ) / 2)) atTop (nhds C) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hN_sub hN_lam ?_ ?_
    · filter_upwards [hlam_top.eventually_gt_atTop 0] with k hk
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (latticeCountingFun_le_of_lt_laplaceEigenvalue hd hB (by linarith)))
        (Real.rpow_pos_of_pos hk _).le
    · filter_upwards [hlam_top.eventually_gt_atTop 0] with k hk
      have hk_le : (k : ℝ) ≤ (latticeCountingFun B (lam k) : ℝ) := by
        exact_mod_cast (Nat.le_trans (Nat.le_succ k)
          (succ_le_latticeCountingFun_laplaceEigenvalue hd hB k))
      exact div_le_div_of_nonneg_right hk_le (Real.rpow_pos_of_pos hk _).le
  have h_recip : Tendsto (fun k : ℕ ↦ (lam k) ^ ((d : ℝ) / 2) / (k : ℝ)) atTop (nhds C⁻¹) := by
    simpa [inv_div] using h_inv_C.inv₀ hC_pos.ne'
  have h_rpow : Tendsto (fun k : ℕ ↦ ((lam k) ^ ((d : ℝ) / 2) / (k : ℝ)) ^ ((2 : ℝ) / d))
      atTop (nhds (C⁻¹ ^ ((2 : ℝ) / d))) :=
    h_recip.rpow_const (Or.inl (inv_ne_zero hC_pos.ne'))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_final : Tendsto (fun k : ℕ ↦
      ((lam k) ^ ((d : ℝ) / 2) / (k : ℝ)) ^ ((2 : ℝ) / d) * |B.det| ^ ((2 : ℝ) / d))
      atTop (nhds (C⁻¹ ^ ((2 : ℝ) / d) * |B.det| ^ ((2 : ℝ) / d))) :=
    h_rpow.mul_const _
  have hlim_eq :
      C⁻¹ ^ ((2 : ℝ) / d) * |B.det| ^ ((2 : ℝ) / d) = weylConstant d * Real.pi ^ 2 := by
    have hdet_pos : 0 < |B.det| := abs_pos.mpr hB
    have hω_pos : 0 < Metric.unitBallVolume d := Metric.unitBallVolume_pos d
    have h2pi_pow : ((2 * Real.pi) ^ (d : ℕ)) ^ ((2 : ℝ) / d) = 4 * Real.pi ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * ((2 : ℝ) / d) = 2 by field_simp [hd_ne], Real.rpow_two]
      ring
    rw [show C⁻¹ = (2 * Real.pi) ^ d / (Metric.unitBallVolume d * |B.det|) by
        simp only [C]; field_simp [hω_pos.ne', hdet_pos.ne', Real.pi_ne_zero],
      Real.div_rpow (by positivity) (by positivity), h2pi_pow,
      Real.mul_rpow hω_pos.le hdet_pos.le, weylConstant_def, neg_div,
      Real.rpow_neg hω_pos.le]
    have h1 : (Metric.unitBallVolume d) ^ ((2 : ℝ) / d) ≠ 0 :=
      (Real.rpow_pos_of_pos hω_pos _).ne'
    have h2 : |B.det| ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos hdet_pos _).ne'
    field_simp [h1, h2]
  rw [hlim_eq] at h_final
  refine h_final.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlam_top.eventually_gt_atTop 0] with k hk1 hk_lam
  have hlam_pow : ((lam k) ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) = lam k := by
    rw [← Real.rpow_mul hk_lam.le,
      show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp [hd_ne], Real.rpow_one]
  rw [Real.div_rpow (Real.rpow_nonneg hk_lam.le _) (Nat.cast_nonneg k), hlam_pow]
  ring

/-- Volume form of **Weyl's asymptotic law**: for `1 ≤ d` and `B.det ≠ 0`,
`λ_k(T_B) * vol(T_B)^(2/d) / k^(2/d) → weylConstant d * π²` as `k → ∞`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus_div_rpow_volume {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
        laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
          (TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB)) ^ ((2 : ℝ) / d) /
          (k : ℝ) ^ ((2 : ℝ) / d))
      Filter.atTop (nhds (weylConstant d * Real.pi ^ 2)) := by
  simpa only [riemannianTotalVolume_latticeFlatTorus hB] using
    tendsto_laplaceEigenvalue_latticeTorus_div_rpow hd hB

/-- **Scale invariance of normalized eigenvalues**: for `1 ≤ d`, `B.det ≠ 0`, and `c ≠ 0`,
`λ_k(T_{cB}) * vol(T_{cB})^(2/d) = λ_k(T_B) * vol(T_B)^(2/d)`. -/
theorem laplaceEigenvalue_mul_totalVolume_rpow_smul {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hcB : (c • B).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero d hc) hB)
    (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hcB) k *
        TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hcB) ^ ((2 : ℝ) / d) =
      laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
        TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB) ^ ((2 : ℝ) / d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemannianTotalVolume_latticeFlatTorus hcB, riemannianTotalVolume_latticeFlatTorus hB,
    laplaceEigenvalue_latticeTorus_smul hd hB hc hcB k, Matrix.det_smul, Fintype.card_fin,
    abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg c) d) (abs_nonneg B.det),
    ← Real.rpow_natCast |c| d, ← Real.rpow_mul (abs_nonneg c),
    show (d : ℝ) * ((2 : ℝ) / d) = 2 by field_simp [hd_ne], Real.rpow_two, sq_abs]
  field_simp [hc]

/-- **1D Weyl law** on `LatticeFlatTorus hB`: for `B : Matrix (Fin 1) (Fin 1) ℝ` with `B.det ≠ 0`,
`λ_k(T_B) * |det B|² / k² → π²`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus_fin_one
    {B : Matrix (Fin 1) (Fin 1) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
        laplaceEigenvalue (TorusModel 1) (LatticeFlatTorus hB) k * |B.det| ^ 2 / (k : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2)) := by
  simpa only [Nat.cast_one, div_one, Real.rpow_two, weylConstant_one, one_mul] using
    tendsto_laplaceEigenvalue_latticeTorus_div_rpow (d := 1) le_rfl hB

/-- **2D Weyl law** on `LatticeFlatTorus hB`: for `B : Matrix (Fin 2) (Fin 2) ℝ` with `B.det ≠ 0`,
`λ_k(T_B) * |det B| / k → 4π`. -/
theorem tendsto_laplaceEigenvalue_latticeTorus_fin_two
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦
        laplaceEigenvalue (TorusModel 2) (LatticeFlatTorus hB) k * |B.det| / (k : ℝ))
      Filter.atTop (nhds (4 * Real.pi)) := by
  have hlim : weylConstant 2 * Real.pi ^ 2 = 4 * Real.pi := by
    rw [weylConstant_two]; field_simp [Real.pi_ne_zero]
  simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, hlim] using
    tendsto_laplaceEigenvalue_latticeTorus_div_rpow (d := 2) (by omega) hB

/-- **2D Gauss circle / lattice counting law** on `LatticeFlatTorus hB`: for
`B : Matrix (Fin 2) (Fin 2) ℝ` with `B.det ≠ 0`, `N_B(lam) / lam → |det B| / (4π)`. -/
theorem tendsto_latticeCountingFun_div_fin_two
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    Filter.Tendsto (fun lam : ℝ ↦ (latticeCountingFun B lam : ℝ) / lam)
      Filter.atTop (nhds (|B.det| / (4 * Real.pi))) := by
  have hlim : Metric.unitBallVolume 2 / (2 * Real.pi) ^ 2 * |B.det| =
      |B.det| / (4 * Real.pi) := by
    rw [Metric.unitBallVolume_two]; field_simp [Real.pi_ne_zero]; ring
  simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, hlim] using
    tendsto_latticeCountingFun_div_rpow (d := 2) (by omega) hB

end WeylLaw

end UnitAddTorus
