/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The Distance Normalized Laplacian, Variational Bounds, and Complete-Graph Rigidity

This module develops `SimpleGraph.normDistLapMatrix` (`D^{\mathcal{L}}(G)`) of a finite simple
graph `G` with the Moore–Penrose convention at zero-transmission vertices, together with
`SimpleGraph.sqrtTransmissionMatrix` (`T^{1/2}`), `SimpleGraph.invSqrtTransmissionMatrix`
(`T^{-1/2}`), `SimpleGraph.distLapMatrix` (`D^L(G)`), unconditional congruence factorizations,
`[0, 2]` spectral enclosure, ascending eigenvalues `SimpleGraph.normDistLapEigenvalue` (`∂_i^L(G)`),
spectral radius `SimpleGraph.normDistLapSpectralRadius`, Rayleigh quotients `normDistLapRayleigh`
and `normDistLapDualRayleigh`, harmonic eigenvectors and Courant–Fischer characterizations, trace
bounds, connected-component monotonicity, complete-graph rigidity, and explicit benchmarks.

## Main declarations

- **Scaling & distance Laplacian**: `sqrtTransmissionMatrix`, `invSqrtTransmissionMatrix`,
  `distLapMatrix`, `@[simp]` entry/action/bot API, `isSymm_*`, `isHermitian_*`, `Iso.reindex_*`,
  projection identities, and `two_mul_dotProduct_distLapMatrix_mulVec`.
- **Distance normalized Laplacian**: `normDistLapMatrix`, `@[simp]` entry/bot API, `isSymm_*`,
  `isHermitian_*`, `Iso.reindex_normDistLapMatrix`, `trace_normDistLapMatrix`,
  `normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul`,
  `sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap`,
  `normDistLapMatrix_mulVec_sqrtTransmission_eq_zero`,
  `dotProduct_normDistLapMatrix_mulVec_sqrtTransmission`.
- **Spectrum & Rayleigh quotients**: `dotProduct_distLapMatrix_mulVec_eq_half_sum`,
  `dotProduct_normDistLapMatrix_mulVec_eq_half_sum`, `posSemidef_normDistLapMatrix`,
  `dotProduct_normDistLapMatrix_mulVec_le_two_mul`, `normDistLapEigenvalue` (`_def`, `_mono`,
  `_nonneg`, `_le_two`, `_zero`, `Iso.*`, `sum_normDistLapEigenvalue_eq_trace`),
  `normDistLapSpectralRadius`, `normDistLapRayleigh`, `normDistLapDualRayleigh`,
  `normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two`,
  `normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission`,
  `normDistLapRayleigh_le_normDistLapSpectralRadius`.
- **Variational characterizations, bounds & rigidity**:
  `Connected.exists_harmonicEigenvector_normDistLapEigenvalue`,
  `Connected.exists_harmonicEigenvector_normDistLapSpectralRadius`,
  `Connected.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero`,
  `Connected.normDistLapEigenvalue_one_eq_sInf`,
  `Connected.normDistLapSpectralRadius_eq_sSup_orthog`,
  `Connected.normDistLapSpectralRadius_eq_sSup`,
  `Connected.two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh`,
  `normDistLapEigenvalue_top_of_pos`, `normDistLapSpectralRadius_top`,
  `normDistLapEigenvalue_one_le_card_div_card_sub_one`,
  `Connected.card_div_card_sub_one_le_normDistLapSpectralRadius`,
  `normDistLapSpectralRadius_ge_induce_component`,
  `normDistLapSpectralRadius_gt_of_not_connected_of_ne_bot`,
  `normDistLapSpectralRadius_eq_card_div_sub_one_iff_eq_top`, and finite benchmarks.

## References

* Jacob Johnston, Michael Tait, *Extremal values for the spectral radius of the normalized
  distance Laplacian*, arXiv:2302.11459 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Transmission Scaling Matrices and the Distance Laplacian -/

section ScalingAndDistLap

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma Iso.reindex_diagonal_transmission {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (f : ℕ → ℝ) :
    (Matrix.diagonal fun v ↦ f (G.transmission v)).reindex e e =
      Matrix.diagonal fun w ↦ f (H.transmission w) := by
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; have h := e.transmission_eq ((e : V ≃ W).symm u)
    rw [show e ((e : V ≃ W).symm u) = u from e.apply_symm_apply u] at h; simp [h]
  · simp [huv]

/-- The diagonal matrix `T^{1/2}` whose `(v, v)`-entry is `√(Tr_G(v))`. -/
noncomputable def sqrtTransmissionMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (G.transmission v)

theorem sqrtTransmissionMatrix_def (G : SimpleGraph V) :
    G.sqrtTransmissionMatrix = Matrix.diagonal fun v ↦ Real.sqrt (G.transmission v) := rfl

@[simp, grind =] theorem sqrtTransmissionMatrix_apply_self (G : SimpleGraph V) (u : V) :
    G.sqrtTransmissionMatrix u u = Real.sqrt (G.transmission u) := by
  simp [sqrtTransmissionMatrix_def]

@[simp, grind =] theorem sqrtTransmissionMatrix_apply_of_ne (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) : G.sqrtTransmissionMatrix u v = 0 := by simp [sqrtTransmissionMatrix_def, h]

@[simp, grind =] theorem sqrtTransmissionMatrix_mulVec_apply (G : SimpleGraph V) (x : V → ℝ)
    (v : V) : (G.sqrtTransmissionMatrix *ᵥ x) v = Real.sqrt (G.transmission v) * x v := by
  rw [sqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

theorem isSymm_sqrtTransmissionMatrix (G : SimpleGraph V) :
    G.sqrtTransmissionMatrix.IsSymm := Matrix.diagonal_transpose _

theorem isHermitian_sqrtTransmissionMatrix (G : SimpleGraph V) :
    G.sqrtTransmissionMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

@[simp] theorem sqrtTransmissionMatrix_bot : (⊥ : SimpleGraph V).sqrtTransmissionMatrix = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

theorem Iso.reindex_sqrtTransmissionMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.sqrtTransmissionMatrix.reindex e e = H.sqrtTransmissionMatrix :=
  e.reindex_diagonal_transmission fun n ↦ Real.sqrt n

/-- The Moore–Penrose inverse square-root transmission matrix `T^{-1/2}`. -/
noncomputable def invSqrtTransmissionMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (G.transmission v))⁻¹

theorem invSqrtTransmissionMatrix_def (G : SimpleGraph V) :
    G.invSqrtTransmissionMatrix = Matrix.diagonal fun v ↦ (Real.sqrt (G.transmission v))⁻¹ := rfl

@[simp, grind =] theorem invSqrtTransmissionMatrix_apply_self (G : SimpleGraph V) (u : V) :
    G.invSqrtTransmissionMatrix u u = (Real.sqrt (G.transmission u))⁻¹ := by
  simp [invSqrtTransmissionMatrix_def]

@[simp, grind =] theorem invSqrtTransmissionMatrix_apply_of_ne (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) : G.invSqrtTransmissionMatrix u v = 0 := by simp [invSqrtTransmissionMatrix_def, h]

@[simp, grind =] theorem invSqrtTransmissionMatrix_mulVec_apply (G : SimpleGraph V) (x : V → ℝ)
    (v : V) : (G.invSqrtTransmissionMatrix *ᵥ x) v = (Real.sqrt (G.transmission v))⁻¹ * x v := by
  rw [invSqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

theorem isSymm_invSqrtTransmissionMatrix (G : SimpleGraph V) :
    G.invSqrtTransmissionMatrix.IsSymm := Matrix.diagonal_transpose _

theorem isHermitian_invSqrtTransmissionMatrix (G : SimpleGraph V) :
    G.invSqrtTransmissionMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

@[simp] theorem invSqrtTransmissionMatrix_bot :
    (⊥ : SimpleGraph V).invSqrtTransmissionMatrix = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

theorem Iso.reindex_invSqrtTransmissionMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.invSqrtTransmissionMatrix.reindex e e = H.invSqrtTransmissionMatrix :=
  e.reindex_diagonal_transmission fun n ↦ (Real.sqrt n)⁻¹

/-- `T^{1/2} * T^{-1/2}` projects onto positive-transmission vertices. -/
theorem sqrtTransmissionMatrix_mul_invSqrtTransmissionMatrix (G : SimpleGraph V) :
    G.sqrtTransmissionMatrix * G.invSqrtTransmissionMatrix =
      Matrix.diagonal fun v ↦ if G.transmission v = 0 then (0 : ℝ) else 1 := by
  rw [sqrtTransmissionMatrix_def, invSqrtTransmissionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : G.transmission v = 0 <;> simp [hv]

/-- `T^{-1/2} * T^{1/2}` projects onto positive-transmission vertices. -/
theorem invSqrtTransmissionMatrix_mul_sqrtTransmissionMatrix (G : SimpleGraph V) :
    G.invSqrtTransmissionMatrix * G.sqrtTransmissionMatrix =
      Matrix.diagonal fun v ↦ if G.transmission v = 0 then (0 : ℝ) else 1 := by
  rw [invSqrtTransmissionMatrix_def, sqrtTransmissionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : G.transmission v = 0 <;> simp [hv]

/-- The *distance Laplacian matrix* `D^L(G) = Tr(G) - D(G)` of a finite simple graph `G`. -/
noncomputable def distLapMatrix (G : SimpleGraph V) (R : Type*) [Sub R] [Zero R] [NatCast R] :
    Matrix V V R := G.transmissionMatrix R - G.distanceMatrix R

theorem distLapMatrix_def (G : SimpleGraph V) (R : Type*) [Sub R] [Zero R] [NatCast R] :
    G.distLapMatrix R = G.transmissionMatrix R - G.distanceMatrix R := rfl

@[simp, grind =] theorem distLapMatrix_apply_self (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] (v : V) : G.distLapMatrix R v v = (G.transmission v : R) := by
  simp [distLapMatrix_def]

@[simp, grind =] theorem distLapMatrix_apply_of_ne (G : SimpleGraph V) (R : Type*)
    [AddGroupWithOne R] {u v : V} (h : u ≠ v) :
    G.distLapMatrix R u v = -(G.dist u v : R) := by simp [distLapMatrix_def, h]

@[simp] theorem distLapMatrix_bot (R : Type*) [AddGroupWithOne R] :
    (⊥ : SimpleGraph V).distLapMatrix R = 0 := by ext u v; by_cases h : u = v <;> simp [h]

theorem isSymm_distLapMatrix (G : SimpleGraph V) (R : Type*) [Sub R] [Zero R] [NatCast R] :
    (G.distLapMatrix R).IsSymm := by
  rw [distLapMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, (G.isSymm_transmissionMatrix R).eq,
    (G.isSymm_distanceMatrix R).eq]

theorem isHermitian_distLapMatrix (G : SimpleGraph V) (R : Type*) [NonAssocRing R] [StarRing R] :
    (G.distLapMatrix R).IsHermitian :=
  (G.isHermitian_transmissionMatrix R).sub (G.isHermitian_distanceMatrix R)

theorem Iso.reindex_distLapMatrix {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [Sub R] [Zero R] [NatCast R] :
    (G.distLapMatrix R).reindex e e = H.distLapMatrix R := by
  ext u v
  simpa only [distLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
    using congrArg₂ (· - ·) (congrFun (congrFun (e.reindex_transmissionMatrix R) u) v)
      (congrFun (congrFun (e.reindex_distanceMatrix R) u) v)

/-- Split coordinate action of `G.distLapMatrix R`. -/
theorem distLapMatrix_mulVec_apply_split (G : SimpleGraph V) {R : Type*} [NonAssocRing R]
    (v : V) (x : V → R) :
    (G.distLapMatrix R *ᵥ x) v =
      (G.transmission v : R) * x v - ∑ u : V, (G.dist u v : R) * x u := by
  rw [distLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, transmissionMatrix_def,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [distanceMatrix_apply, G.dist_comm]

/-- Combined coordinate action of `G.distLapMatrix R`. -/
theorem distLapMatrix_mulVec_apply (G : SimpleGraph V) {R : Type*} [NonAssocRing R]
    (v : V) (x : V → R) :
    (G.distLapMatrix R *ᵥ x) v = ∑ u : V, (G.dist u v : R) * (x v - x u) := by
  rw [distLapMatrix_mulVec_apply_split, transmission_def, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm, mul_sub]

/-- Division-free quadratic-form identity for `G.distLapMatrix R`. -/
theorem two_mul_dotProduct_distLapMatrix_mulVec (G : SimpleGraph V) {R : Type*} [CommRing R]
    (y : V → R) :
    2 * (y ⬝ᵥ (G.distLapMatrix R *ᵥ y)) =
      ∑ u : V, ∑ v : V, (G.dist u v : R) * (y u - y v) ^ 2 := by
  have hdot : y ⬝ᵥ (G.distLapMatrix R *ᵥ y) =
      ∑ v : V, ∑ u : V, (G.dist u v : R) * (y v * (y v - y u)) := by
    simp only [dotProduct, distLapMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [two_mul, hdot]; conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [G.dist_comm (u := v) (v := u)]; ring

end ScalingAndDistLap

/-! ### 2. The Distance Normalized Laplacian Matrix and Factorizations -/

section NormDistLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *distance normalized Laplacian matrix* `D^{\mathcal{L}}(G)` with the Moore–Penrose
convention at zero-transmission vertices. -/
noncomputable def normDistLapMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then (if G.transmission u = 0 then 0 else 1)
    else -(G.dist u v : ℝ) / Real.sqrt ((G.transmission u : ℝ) * G.transmission v)

theorem normDistLapMatrix_def (G : SimpleGraph V) :
    G.normDistLapMatrix = Matrix.of fun u v ↦
      if u = v then (if G.transmission u = 0 then 0 else 1)
      else -(G.dist u v : ℝ) / Real.sqrt ((G.transmission u : ℝ) * G.transmission v) := rfl

@[simp, grind =] theorem normDistLapMatrix_apply_self (G : SimpleGraph V) (u : V) :
    G.normDistLapMatrix u u = if G.transmission u = 0 then 0 else 1 := by
  simp [normDistLapMatrix_def]

theorem normDistLapMatrix_apply_self_of_transmission_eq_zero (G : SimpleGraph V) {u : V}
    (h : G.transmission u = 0) : G.normDistLapMatrix u u = 0 := by simp [h]

theorem normDistLapMatrix_apply_self_of_transmission_pos (G : SimpleGraph V) {u : V}
    (h : 0 < G.transmission u) : G.normDistLapMatrix u u = 1 := by simp [h.ne']

@[simp, grind =] theorem normDistLapMatrix_apply_of_ne (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) :
    G.normDistLapMatrix u v =
      -(G.dist u v : ℝ) / Real.sqrt ((G.transmission u : ℝ) * G.transmission v) := by
  simp [normDistLapMatrix_def, h]

theorem normDistLapMatrix_apply_of_ne_eq_div_mul (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    G.normDistLapMatrix u v =
      -(G.dist u v : ℝ) / (Real.sqrt (G.transmission u) * Real.sqrt (G.transmission v)) := by
  rw [normDistLapMatrix_apply_of_ne G h, Real.sqrt_mul (Nat.cast_nonneg _)]

@[simp] theorem normDistLapMatrix_bot : (⊥ : SimpleGraph V).normDistLapMatrix = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

theorem isSymm_normDistLapMatrix (G : SimpleGraph V) : G.normDistLapMatrix.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply]; by_cases huv : u = v
  · subst huv; rfl
  · rw [G.normDistLapMatrix_apply_of_ne (Ne.symm huv), G.normDistLapMatrix_apply_of_ne huv,
      G.dist_comm, mul_comm]

theorem isHermitian_normDistLapMatrix (G : SimpleGraph V) : G.normDistLapMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_normDistLapMatrix]

/-- Graph isomorphisms conjugate `G.normDistLapMatrix` to `H.normDistLapMatrix`. -/
theorem Iso.reindex_normDistLapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.normDistLapMatrix.reindex e e = H.normDistLapMatrix := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hu : H.transmission u = G.transmission (e.symm u) := by
    have h := e.transmission_eq (e.symm u); rwa [e.apply_symm_apply] at h
  have hv : H.transmission v = G.transmission (e.symm v) := by
    have h := e.transmission_eq (e.symm v); rwa [e.apply_symm_apply] at h
  change G.normDistLapMatrix (e.symm u) (e.symm v) = H.normDistLapMatrix u v
  by_cases huv : u = v
  · subst huv; rw [G.normDistLapMatrix_apply_self, H.normDistLapMatrix_apply_self, hu]
  · have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    have hd : G.dist (e.symm u) (e.symm v) = H.dist u v := by
      have h0 := e.dist_eq (e.symm u) (e.symm v)
      simp only [e.apply_symm_apply] at h0; exact h0.symm
    rw [G.normDistLapMatrix_apply_of_ne huv', H.normDistLapMatrix_apply_of_ne huv, hu, hv, hd]

/-- The trace of `G.normDistLapMatrix` counts vertices of positive transmission. -/
theorem trace_normDistLapMatrix (G : SimpleGraph V) :
    G.normDistLapMatrix.trace = ∑ v : V, if G.transmission v = 0 then (0 : ℝ) else 1 := by
  simp [Matrix.trace]

omit [DecidableEq V] in
private lemma dist_eq_zero_of_transmission_eq_zero (G : SimpleGraph V) {u v : V}
    (h : G.transmission u = 0 ∨ G.transmission v = 0) : G.dist u v = 0 := by
  have hle : ∀ a b : V, G.dist a b ≤ G.transmission a := fun a b ↦
    Finset.single_le_sum (f := fun w ↦ G.dist a w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
  rcases h with hu | hv
  · exact Nat.eq_zero_of_le_zero (hu ▸ hle u v)
  · rw [G.dist_comm]; exact Nat.eq_zero_of_le_zero (hv ▸ hle v u)

/-- Unconditional congruence factorization `D^{\mathcal{L}}(G) = T^{-1/2} D^L(G) T^{-1/2}`. -/
theorem normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul (G : SimpleGraph V) :
    G.normDistLapMatrix =
      G.invSqrtTransmissionMatrix * G.distLapMatrix ℝ * G.invSqrtTransmissionMatrix := by
  ext u v; rw [invSqrtTransmissionMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; rw [normDistLapMatrix_apply_self, distLapMatrix_apply_self]
    by_cases htr : G.transmission u = 0
    · simp [htr]
    · have hpos : (0 : ℝ) < G.transmission u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htr)
      have hsq := Real.mul_self_sqrt hpos.le
      simp only [htr, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith
  · rw [normDistLapMatrix_apply_of_ne_eq_div_mul G huv, distLapMatrix_apply_of_ne G ℝ huv]; ring

/-- Unconditional inverse congruence `T^{1/2} D^{\mathcal{L}}(G) T^{1/2} = D^L(G)`. -/
theorem sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap (G : SimpleGraph V) :
    G.sqrtTransmissionMatrix * G.normDistLapMatrix * G.sqrtTransmissionMatrix =
      G.distLapMatrix ℝ := by
  ext u v; rw [sqrtTransmissionMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; rw [normDistLapMatrix_apply_self, distLapMatrix_apply_self]
    by_cases htr : G.transmission u = 0
    · simp [htr]
    · simp only [htr, ↓reduceIte, mul_one]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  · rw [normDistLapMatrix_apply_of_ne_eq_div_mul G huv, distLapMatrix_apply_of_ne G ℝ huv]
    by_cases htr : G.transmission u = 0 ∨ G.transmission v = 0
    · rcases htr with h0 | h0 <;> simp [h0, G.dist_eq_zero_of_transmission_eq_zero]
    · push Not at htr
      have hu := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htr.1))).ne'
      have hv := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htr.2))).ne'
      field_simp [hu, hv]

/-- The vector `v ↦ √(Tr_G(v))` always lies in the kernel of `G.normDistLapMatrix`. -/
theorem normDistLapMatrix_mulVec_sqrtTransmission_eq_zero (G : SimpleGraph V) :
    G.normDistLapMatrix *ᵥ (fun v ↦ Real.sqrt (G.transmission v)) = 0 := by
  let c : V → ℝ := fun v ↦ if G.transmission v = 0 then 0 else 1
  have hinv : G.invSqrtTransmissionMatrix *ᵥ (fun v ↦ Real.sqrt (G.transmission v)) = c := by
    ext v; rw [invSqrtTransmissionMatrix_mulVec_apply]
    by_cases hv : G.transmission v = 0 <;> simp [c, hv]
  have hlap : G.distLapMatrix ℝ *ᵥ c = 0 := by
    ext v; rw [distLapMatrix_mulVec_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases htr : G.transmission u = 0 ∨ G.transmission v = 0
    · simp [G.dist_eq_zero_of_transmission_eq_zero htr]
    · push Not at htr; simp [c, htr.1, htr.2]
  rw [G.normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, hlap, Matrix.mulVec_zero]

/-- Change-of-variables identity `(T^{1/2} y)ᵀ D^{\mathcal{L}} (T^{1/2} y) = yᵀ D^L y`. -/
theorem dotProduct_normDistLapMatrix_mulVec_sqrtTransmission (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct (G.sqrtTransmissionMatrix *ᵥ y)
        (G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y)) =
      dotProduct y (G.distLapMatrix ℝ *ᵥ y) := by
  calc dotProduct (G.sqrtTransmissionMatrix *ᵥ y)
          (G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y))
      = dotProduct (y ᵥ* G.sqrtTransmissionMatrix)
          (G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y)) := by
        rw [← Matrix.vecMul_transpose, G.isSymm_sqrtTransmissionMatrix.eq]
    _ = dotProduct y (G.sqrtTransmissionMatrix *ᵥ
          (G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y))) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct y (G.distLapMatrix ℝ *ᵥ y) := by
        have hfac := G.sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfac]

end NormDistLapMatrix

/-! ### 3. Quadratic Forms, Spectrum, and Normalized-Laplacian Rayleigh Quotients -/

section QuadraticAndSpectrum

variable {V : Type*} [Fintype V]

section MatrixQuad

variable [DecidableEq V]

private lemma dotProduct_sqrtTransmissionMatrix_mulVec_self (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct (G.sqrtTransmissionMatrix *ᵥ y) (G.sqrtTransmissionMatrix *ᵥ y) =
      ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [sqrtTransmissionMatrix_mulVec_apply]
  calc Real.sqrt (G.transmission v) * y v * (Real.sqrt (G.transmission v) * y v)
      = y v ^ 2 * (Real.sqrt (G.transmission v) * Real.sqrt (G.transmission v)) := by ring
    _ = y v ^ 2 * (G.transmission v : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Half-sum quadratic-form identity for `G.distLapMatrix R`. -/
theorem dotProduct_distLapMatrix_mulVec_eq_half_sum (G : SimpleGraph V) {R : Type*} [Field R]
    [CharZero R] (y : V → R) :
    dotProduct y (G.distLapMatrix R *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : R) * (y u - y v) ^ 2 := by
  rw [← G.two_mul_dotProduct_distLapMatrix_mulVec y, ← mul_assoc, inv_mul_cancel₀ two_ne_zero,
    one_mul]

/-- Half-sum quadratic-form identity for `G.normDistLapMatrix`. -/
theorem dotProduct_normDistLapMatrix_mulVec_eq_half_sum (G : SimpleGraph V) (x : V → ℝ) :
    dotProduct x (G.normDistLapMatrix *ᵥ x) =
      2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) *
        (x u / Real.sqrt (G.transmission u) - x v / Real.sqrt (G.transmission v)) ^ 2 := by
  have hquad : dotProduct x (G.normDistLapMatrix *ᵥ x) =
      dotProduct (G.invSqrtTransmissionMatrix *ᵥ x)
        (G.distLapMatrix ℝ *ᵥ (G.invSqrtTransmissionMatrix *ᵥ x)) := by
    calc dotProduct x (G.normDistLapMatrix *ᵥ x)
        = dotProduct x (G.invSqrtTransmissionMatrix *ᵥ
            (G.distLapMatrix ℝ *ᵥ (G.invSqrtTransmissionMatrix *ᵥ x))) := by
          rw [G.normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* G.invSqrtTransmissionMatrix)
            (G.distLapMatrix ℝ *ᵥ (G.invSqrtTransmissionMatrix *ᵥ x)) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (G.invSqrtTransmissionMatrix *ᵥ x)
            (G.distLapMatrix ℝ *ᵥ (G.invSqrtTransmissionMatrix *ᵥ x)) := by
          rw [← Matrix.mulVec_transpose, G.isSymm_invSqrtTransmissionMatrix.eq]
  rw [hquad, G.dotProduct_distLapMatrix_mulVec_eq_half_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [invSqrtTransmissionMatrix_mulVec_apply, div_eq_inv_mul]

/-- Nonnegativity of the quadratic form of `G.normDistLapMatrix`. -/
theorem dotProduct_normDistLapMatrix_mulVec_nonneg (G : SimpleGraph V) (x : V → ℝ) :
    0 ≤ dotProduct x (G.normDistLapMatrix *ᵥ x) := by
  rw [G.dotProduct_normDistLapMatrix_mulVec_eq_half_sum]; positivity

/-- Positive semidefiniteness of `G.normDistLapMatrix`. -/
theorem posSemidef_normDistLapMatrix (G : SimpleGraph V) : G.normDistLapMatrix.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.isHermitian_normDistLapMatrix fun x ↦ by
    rw [star_trivial]; exact G.dotProduct_normDistLapMatrix_mulVec_nonneg x

/-- Universal Rayleigh upper bound `xᵀ D^{\mathcal{L}}(G) x ≤ 2 xᵀ x`. -/
theorem dotProduct_normDistLapMatrix_mulVec_le_two_mul (G : SimpleGraph V) (x : V → ℝ) :
    dotProduct x (G.normDistLapMatrix *ᵥ x) ≤ 2 * dotProduct x x := by
  rw [G.dotProduct_normDistLapMatrix_mulVec_eq_half_sum]
  let f : V → ℝ := fun u ↦ x u / Real.sqrt (G.transmission u)
  have hterm : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (f u - f v) ^ 2 ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (2 * f u ^ 2 + 2 * f v ^ 2) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f u + f v)]) (Nat.cast_nonneg _)
  have hsymm : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f v ^ 2 =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f u ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [G.dist_comm]
  have hadd : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (2 * f u ^ 2 + 2 * f v ^ 2) =
      4 * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f u ^ 2 := by
    have hsep : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (2 * f u ^ 2 + 2 * f v ^ 2) =
        2 * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f u ^ 2 +
          2 * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f v ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsingle : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * f u ^ 2 ≤ dotProduct x x := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← transmission_def]
    by_cases htr : G.transmission u = 0
    · simp [htr, mul_self_nonneg]
    · have hpos : (0 : ℝ) < G.transmission u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htr)
      simp only [f]
      rw [sq, div_mul_div_comm, Real.mul_self_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
  linarith [mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

end MatrixQuad

private lemma normDistLapMatrix_congr_decEq (G : SimpleGraph V) (d₁ d₂ : DecidableEq V) :
    @normDistLapMatrix V _ d₁ G = @normDistLapMatrix V _ d₂ G := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

private lemma eigenvaluesInc_normDistLapMatrix_congr_decEq (G : SimpleGraph V)
    (d₁ d₂ : DecidableEq V) :
    @Matrix.IsHermitian.eigenvaluesInc ℝ V _ _ d₁ (@normDistLapMatrix V _ d₁ G)
        (@isHermitian_normDistLapMatrix V _ d₁ G) =
      @Matrix.IsHermitian.eigenvaluesInc ℝ V _ _ d₂ (@normDistLapMatrix V _ d₂ G)
        (@isHermitian_normDistLapMatrix V _ d₂ G) := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

/-- The `i`-th ascending eigenvalue `∂_i^L(G)` of `G.normDistLapMatrix`. -/
noncomputable def normDistLapEigenvalue (G : SimpleGraph V) (i : Fin (Fintype.card V)) : ℝ := by
  classical exact G.isHermitian_normDistLapMatrix.eigenvaluesInc i

theorem normDistLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    G.normDistLapEigenvalue i = G.isHermitian_normDistLapMatrix.eigenvaluesInc i := by
  unfold normDistLapEigenvalue
  exact congrFun (eigenvaluesInc_normDistLapMatrix_congr_decEq G _ _) i

theorem normDistLapEigenvalue_mono (G : SimpleGraph V) : Monotone G.normDistLapEigenvalue := by
  classical
  intro i j hij; rw [normDistLapEigenvalue_def, normDistLapEigenvalue_def]
  exact G.isHermitian_normDistLapMatrix.eigenvaluesInc_mono hij

theorem normDistLapEigenvalue_nonneg (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    0 ≤ G.normDistLapEigenvalue i := by
  classical
  rw [normDistLapEigenvalue_def]; exact G.posSemidef_normDistLapMatrix.eigenvaluesInc_nonneg i

/-- Every distance normalized Laplacian eigenvalue is at most `2`. -/
theorem normDistLapEigenvalue_le_two (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    G.normDistLapEigenvalue i ≤ 2 := by
  classical
  rw [normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev
  let b := G.isHermitian_normDistLapMatrix.eigenvectorBasis
  have hre : G.isHermitian_normDistLapMatrix.eigenvalues₀ i.rev =
      dotProduct (⇑(b j)) (G.normDistLapMatrix *ᵥ ⇑(b j)) := by
    have heq := G.isHermitian_normDistLapMatrix.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [← G.isHermitian_normDistLapMatrix.eigenvalues_apply_equivOfCardEq i.rev]; exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  rw [hre]
  exact (G.dotProduct_normDistLapMatrix_mulVec_le_two_mul _).trans_eq (by rw [hnorm, mul_one])

/-- The smallest distance normalized Laplacian eigenvalue on any nonempty finite graph is `0`. -/
theorem normDistLapEigenvalue_zero [Nonempty V] (G : SimpleGraph V) :
    G.normDistLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  refine le_antisymm ?_ (G.normDistLapEigenvalue_nonneg _)
  rw [normDistLapEigenvalue_def]
  by_cases htr : ∃ v₀ : V, G.transmission v₀ ≠ 0
  · obtain ⟨v₀, hv₀⟩ := htr
    have hx : (fun v ↦ Real.sqrt (G.transmission v)) ≠ 0 := fun h0 ↦
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv₀))).ne' (congrFun h0 v₀)
    have hray : Matrix.rayleighQuotient G.normDistLapMatrix
        (fun v ↦ Real.sqrt (G.transmission v)) = 0 := by
      rw [Matrix.rayleighQuotient_def, G.normDistLapMatrix_mulVec_sqrtTransmission_eq_zero,
        dotProduct_zero, zero_div]
    exact hray ▸ G.isHermitian_normDistLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hx
  · push Not at htr
    have hmat0 : G.normDistLapMatrix = 0 := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [htr u]
      · simp [normDistLapMatrix_apply_of_ne G huv, htr u]
    have hx : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have hx0 := congrFun h0 ‹Nonempty V›.some; norm_num at hx0
    have hray : Matrix.rayleighQuotient G.normDistLapMatrix (fun _ ↦ 1) = 0 := by
      rw [Matrix.rayleighQuotient_def, hmat0, Matrix.zero_mulVec, dotProduct_zero, zero_div]
    exact hray ▸ G.isHermitian_normDistLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hx

/-- Graph-isomorphism invariance of `SimpleGraph.normDistLapEigenvalue`. -/
theorem Iso.normDistLapEigenvalue_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (i : Fin (Fintype.card W)) :
    H.normDistLapEigenvalue i =
      G.normDistLapEigenvalue (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  classical
  rw [normDistLapEigenvalue_def, normDistLapEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_congr e.reindex_normDistLapMatrix.symm
      H.isHermitian_normDistLapMatrix (G.isHermitian_normDistLapMatrix.reindex e.toEquiv)]
  exact G.isHermitian_normDistLapMatrix.eigenvaluesInc_reindex e.toEquiv i

/-- Trace formula: the eigenvalue sum counts vertices of positive transmission. -/
theorem sum_normDistLapEigenvalue_eq_trace (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), G.normDistLapEigenvalue i =
      ∑ v : V, if G.transmission v = 0 then (0 : ℝ) else 1 := by
  classical
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h1 : ∑ i : Fin (Fintype.card V), G.normDistLapEigenvalue i =
      ∑ i : Fin (Fintype.card V), G.isHermitian_normDistLapMatrix.eigenvalues₀ i := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def, Fin.revPerm_apply,
      Fin.rev_rev]
  have h2 : ∑ i : Fin (Fintype.card V), G.isHermitian_normDistLapMatrix.eigenvalues₀ i =
      ∑ v : V, G.isHermitian_normDistLapMatrix.eigenvalues v :=
    Fintype.sum_equiv e _ _ fun i ↦
      (G.isHermitian_normDistLapMatrix.eigenvalues_apply_equivOfCardEq i).symm
  have htr := G.isHermitian_normDistLapMatrix.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr; rw [h1, h2, ← htr, G.trace_normDistLapMatrix]

/-- The *distance normalized Laplacian spectral radius* of a finite simple graph `G`. -/
noncomputable def normDistLapSpectralRadius (G : SimpleGraph V) : ℝ := by
  classical exact G.normDistLapMatrix.realSpectralRadius

theorem normDistLapSpectralRadius_def [DecidableEq V] (G : SimpleGraph V) :
    G.normDistLapSpectralRadius = G.normDistLapMatrix.realSpectralRadius := by
  unfold normDistLapSpectralRadius
  exact congrArg Matrix.realSpectralRadius (normDistLapMatrix_congr_decEq G _ _)

theorem normDistLapSpectralRadius_nonneg (G : SimpleGraph V) :
    0 ≤ G.normDistLapSpectralRadius := by
  classical rw [normDistLapSpectralRadius_def]; exact G.normDistLapMatrix.realSpectralRadius_nonneg

@[simp] theorem normDistLapSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.normDistLapSpectralRadius = 0 := by
  classical rw [normDistLapSpectralRadius_def]; exact G.normDistLapMatrix.realSpectralRadius_isEmpty

@[simp] theorem normDistLapSpectralRadius_bot :
    (⊥ : SimpleGraph V).normDistLapSpectralRadius = 0 := by
  classical
  rw [normDistLapSpectralRadius_def, normDistLapMatrix_bot, Matrix.realSpectralRadius_zero]

theorem normDistLapSpectralRadius_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.normDistLapSpectralRadius = 0 := by
  classical
  have hzero : G.normDistLapMatrix = 0 := by
    ext u v; rw [Subsingleton.elim v u, normDistLapMatrix_apply_self,
      G.transmission_eq_zero_of_subsingleton u]; simp
  rw [normDistLapSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty vertex type, `G.normDistLapSpectralRadius` equals the top eigenvalue. -/
theorem normDistLapSpectralRadius_eq_last_eigenvalue [Nonempty V] (G : SimpleGraph V) :
    G.normDistLapSpectralRadius =
      G.normDistLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  classical
  rw [normDistLapSpectralRadius_def,
    G.isSymm_normDistLapMatrix.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
  have hmin_nn : 0 ≤ G.isSymm_normDistLapMatrix.minEigenvalue := by
    rw [Matrix.IsSymm.minEigenvalue_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    rw [← e.apply_symm_apply v,
      G.isHermitian_normDistLapMatrix.eigenvalues_apply_equivOfCardEq (e.symm v)]
    exact G.posSemidef_normDistLapMatrix.eigenvalues₀_nonneg _
  have hmax_eq : G.isSymm_normDistLapMatrix.maxEigenvalue =
      G.normDistLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [G.isSymm_normDistLapMatrix.maxEigenvalue_eq_eigenvalues₀_zero, normDistLapEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    congr 1; exact Fin.ext (by simp only [Fin.val_rev]; omega)
  have hmax_nn : 0 ≤ G.isSymm_normDistLapMatrix.maxEigenvalue :=
    hmax_eq ▸ G.normDistLapEigenvalue_nonneg _
  rw [max_eq_left (by linarith), hmax_eq]

theorem normDistLapSpectralRadius_eq_maxEigenvalue [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.normDistLapSpectralRadius = G.isSymm_normDistLapMatrix.maxEigenvalue := by
  rw [G.normDistLapSpectralRadius_eq_last_eigenvalue,
    G.isSymm_normDistLapMatrix.maxEigenvalue_eq_eigenvalues₀_zero, normDistLapEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_def]
  congr 1; exact Fin.ext (by simp only [Fin.val_rev]; omega)

theorem Iso.normDistLapSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.normDistLapSpectralRadius = H.normDistLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [normDistLapSpectralRadius_isEmpty, normDistLapSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [G.normDistLapSpectralRadius_eq_last_eigenvalue,
      H.normDistLapSpectralRadius_eq_last_eigenvalue, e.normDistLapEigenvalue_eq]
    congr 1; exact Fin.ext (by simp [Fintype.card_congr e.toEquiv])

theorem normDistLapSpectralRadius_le_two (G : SimpleGraph V) : G.normDistLapSpectralRadius ≤ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [normDistLapSpectralRadius_isEmpty]; norm_num
  · rw [G.normDistLapSpectralRadius_eq_last_eigenvalue]; exact G.normDistLapEigenvalue_le_two _

/-- The *distance normalized Laplacian Rayleigh quotient* of `G` at `y : V → ℝ`. -/
noncomputable def normDistLapRayleigh (G : SimpleGraph V) (y : V → ℝ) : ℝ :=
  (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2) /
    ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)

theorem normDistLapRayleigh_def (G : SimpleGraph V) (y : V → ℝ) :
    G.normDistLapRayleigh y =
      (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := rfl

private lemma rayleigh_smul_aux (G : SimpleGraph V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) (s : ℝ) :
    (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * ((c • y) u + s * (c • y) v) ^ 2) /
        ∑ v : V, (c • y) v ^ 2 * (G.transmission v : ℝ) =
      (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + s * y v) ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  have hnum : 2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * ((c • y) u + s * (c • y) v) ^ 2 =
      c ^ 2 * (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + s * y v) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : ∑ v : V, (c • y) v ^ 2 * (G.transmission v : ℝ) =
      c ^ 2 * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem normDistLapRayleigh_smul (G : SimpleGraph V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    G.normDistLapRayleigh (c • y) = G.normDistLapRayleigh y := by
  simpa only [normDistLapRayleigh_def, sub_eq_add_neg, neg_one_mul] using
    rayleigh_smul_aux G hc y (-1)

theorem normDistLapRayleigh_nonneg (G : SimpleGraph V) (y : V → ℝ) :
    0 ≤ G.normDistLapRayleigh y := by rw [normDistLapRayleigh_def]; positivity

/-- The *dual distance normalized Laplacian Rayleigh quotient* of `G` at `y : V → ℝ`. -/
noncomputable def normDistLapDualRayleigh (G : SimpleGraph V) (y : V → ℝ) : ℝ :=
  (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2) /
    ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)

theorem normDistLapDualRayleigh_def (G : SimpleGraph V) (y : V → ℝ) :
    G.normDistLapDualRayleigh y =
      (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := rfl

theorem normDistLapDualRayleigh_smul (G : SimpleGraph V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    G.normDistLapDualRayleigh (c • y) = G.normDistLapDualRayleigh y := by
  simpa only [normDistLapDualRayleigh_def, one_mul] using rayleigh_smul_aux G hc y 1

theorem normDistLapDualRayleigh_nonneg (G : SimpleGraph V) (y : V → ℝ) :
    0 ≤ G.normDistLapDualRayleigh y := by rw [normDistLapDualRayleigh_def]; positivity

/-- Complementarity identity `R_L(y) + R_Q(y) = 2` whenever `0 < ∑ v, y v ^ 2 * Tr_G(v)`. -/
theorem normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two (G : SimpleGraph V) {y : V → ℝ}
    (hy : 0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)) :
    G.normDistLapRayleigh y + G.normDistLapDualRayleigh y = 2 := by
  rw [normDistLapRayleigh_def, normDistLapDualRayleigh_def, ← add_div, div_eq_iff hy.ne']
  have hsum : 2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 +
        2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2 =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * y u ^ 2 +
        ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * y v ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * y u ^ 2 =
      ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_mul, transmission_def, Nat.cast_sum, mul_comm]
  have h2 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * y v ^ 2 =
      ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul, transmission_def, Nat.cast_sum, mul_comm]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
  rw [hsum, h1, h2]; ring

/-- Bridge relating `G.normDistLapRayleigh y` to `Matrix.rayleighQuotient`. -/
theorem normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission [DecidableEq V]
    (G : SimpleGraph V) (y : V → ℝ) :
    G.normDistLapRayleigh y =
      Matrix.rayleighQuotient G.normDistLapMatrix (G.sqrtTransmissionMatrix *ᵥ y) := by
  rw [normDistLapRayleigh_def, Matrix.rayleighQuotient_def,
    G.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission,
    G.dotProduct_distLapMatrix_mulVec_eq_half_sum, G.dotProduct_sqrtTransmissionMatrix_mulVec_self]

/-- Universal upper bound `G.normDistLapRayleigh y ≤ G.normDistLapSpectralRadius`. -/
theorem normDistLapRayleigh_le_normDistLapSpectralRadius (G : SimpleGraph V) (y : V → ℝ) :
    G.normDistLapRayleigh y ≤ G.normDistLapSpectralRadius := by
  by_cases hden : ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) = 0
  · rw [normDistLapRayleigh_def, hden, div_zero]; exact G.normDistLapSpectralRadius_nonneg
  · classical
    have : Nonempty V := by by_contra h; rw [not_nonempty_iff] at h; simp at hden
    rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission,
      G.normDistLapSpectralRadius_eq_last_eigenvalue, G.normDistLapEigenvalue_def]
    have hx_ne : G.sqrtTransmissionMatrix *ᵥ y ≠ 0 := fun hx0 ↦ hden <| by
      have hdot := G.dotProduct_sqrtTransmissionMatrix_mulVec_self y
      rw [hx0, dotProduct_zero] at hdot; exact hdot.symm
    exact G.isHermitian_normDistLapMatrix.rayleighQuotient_le_eigenvaluesInc_last hx_ne

end QuadraticAndSpectrum

/-! ### 4. Harmonic Eigenvectors and Courant–Fischer Characterizations -/

section HarmonicAndCourantFischer

variable {V : Type*} [Fintype V]

private lemma Connected.normDistLapMatrix_mulVec_eq_zero_iff_exists_smul [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {x : V → ℝ}
    (hx : G.normDistLapMatrix *ᵥ x = 0) :
    ∃ c : ℝ, x = c • fun v ↦ Real.sqrt (G.transmission v) := by
  have hzero : dotProduct x (G.normDistLapMatrix *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [G.dotProduct_normDistLapMatrix_mulVec_eq_half_sum, mul_eq_zero] at hzero
  have hsum0 := hzero.resolve_left (by norm_num)
  have hterm0 : ∀ u v : V, (G.dist u v : ℝ) *
      (x u / Real.sqrt (G.transmission u) - x v / Real.sqrt (G.transmission v)) ^ 2 = 0 :=
    fun u v ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).mp hsum0 u (Finset.mem_univ u))
      v (Finset.mem_univ v)
  let v₀ : V := hG.nonempty.some
  let t : V → ℝ := fun v ↦ Real.sqrt (G.transmission v)
  have ht_pos : ∀ v : V, 0 < t v := fun v ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos v))
  refine ⟨x v₀ / t v₀, funext fun v ↦ ?_⟩; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hv : v = v₀
  · subst hv; exact (div_mul_cancel₀ _ (ht_pos v₀).ne').symm
  · have hd : (G.dist v₀ v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hG.pos_dist_of_ne (Ne.symm hv))).ne'
    have hdiv : x v / t v = x v₀ / t v₀ := (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hterm0 v₀ v)).resolve_left hd))).symm
    exact (div_eq_iff (ht_pos v).ne').mp hdiv

private lemma Connected.eigenvectorBasis_last_eq_smul_sqrtTransmission [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let k_last : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∃ c : ℝ, c ≠ 0 ∧ (b k_last).ofLp = c • fun v ↦ Real.sqrt (G.transmission v) := by
  intro hT b k_last
  have heig0 : G.isHermitian_normDistLapMatrix.eigenvalues₀ k_last = 0 := by
    rw [← G.isHermitian_normDistLapMatrix.eigenvaluesInc_rev_eq_eigenvalues₀ k_last,
      show k_last.rev = ⟨0, Fintype.card_pos⟩ from
        Fin.ext (by simp only [Fin.val_rev, k_last]; omega),
      ← G.normDistLapEigenvalue_def, G.normDistLapEigenvalue_zero]
  have hlin : G.normDistLapMatrix.toEuclideanLin (b k_last) = 0 := by
    have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k_last
    change G.normDistLapMatrix.toEuclideanLin (b k_last) =
      G.isHermitian_normDistLapMatrix.eigenvalues₀ k_last • b k_last at ha
    rw [ha, heig0, zero_smul]
  have hmul : G.normDistLapMatrix *ᵥ (b k_last).ofLp = 0 := by
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hlin
  obtain ⟨c, hc⟩ := hG.normDistLapMatrix_mulVec_eq_zero_iff_exists_smul hmul
  refine ⟨c, fun hc0 ↦ ?_, hc⟩
  have hb0 : b k_last = 0 := WithLp.ofLp_injective 2 (by simp [hc, hc0])
  have hnorm := b.orthonormal.1 k_last; rw [hb0, norm_zero] at hnorm; norm_num at hnorm

private lemma sum_mul_transmission_eq_dotProduct_sqrtTransmission [DecidableEq V]
    (G : SimpleGraph V) (y : V → ℝ) :
    ∑ v : V, y v * (G.transmission v : ℝ) =
      dotProduct (G.sqrtTransmissionMatrix *ᵥ y) (fun v ↦ Real.sqrt (G.transmission v)) :=
  Finset.sum_congr rfl fun v _ ↦ by
    calc y v * (G.transmission v : ℝ)
        = y v * (Real.sqrt (G.transmission v) * Real.sqrt (G.transmission v)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = (G.sqrtTransmissionMatrix *ᵥ y) v * Real.sqrt (G.transmission v) := by
          rw [sqrtTransmissionMatrix_mulVec_apply]; ring

private lemma inner_withLp_eq_dotProduct {α : Type*} [Fintype α] (u : EuclideanSpace ℝ α)
    (x : α → ℝ) : ⟪u, WithLp.toLp 2 x⟫_ℝ = dotProduct x u.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]

/-- Existence of a harmonic eigenvector attaining `G.normDistLapEigenvalue i` for `0 < i.1`. -/
theorem Connected.exists_harmonicEigenvector_normDistLapEigenvalue [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (i : Fin (Fintype.card V)) (hi : 0 < i.val) :
    ∃ y : V → ℝ, y ≠ 0 ∧
      G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
        G.normDistLapEigenvalue i • (G.sqrtTransmissionMatrix *ᵥ y) ∧
      G.normDistLapRayleigh y = G.normDistLapEigenvalue i ∧
      ∑ v : V, y v * (G.transmission v : ℝ) = 0 := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k_last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨c, hc_ne, hblast⟩ := hG.eigenvectorBasis_last_eq_smul_sqrtTransmission
  let k : Fin (Fintype.card V) := i.rev
  have hk_ne : k ≠ k_last := fun heq ↦ by
    have hval := congrArg Fin.val heq
    simp only [k, Fin.val_rev, k_last] at hval; have := i.isLt; omega
  let x : V → ℝ := (b k).ofLp
  let y : V → ℝ := G.invSqrtTransmissionMatrix *ᵥ x
  have ht_pos : ∀ v : V, 0 < Real.sqrt (G.transmission v) := fun v ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos v))
  have hxy : G.sqrtTransmissionMatrix *ᵥ y = x := by
    ext v; simp only [y]; rw [sqrtTransmissionMatrix_mulVec_apply,
      invSqrtTransmissionMatrix_mulVec_apply, mul_inv_cancel_left₀ (ht_pos v).ne']
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hnorm := b.orthonormal.1 k
    have hb0 : b k = 0 := WithLp.ofLp_injective 2 (by simpa [x] using hx0)
    rw [hb0, norm_zero] at hnorm; norm_num at hnorm
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by rw [← hxy, hy0, Matrix.mulVec_zero])
  have heig : G.normDistLapMatrix *ᵥ x = G.normDistLapEigenvalue i • x := by
    have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k
    change G.normDistLapMatrix.toEuclideanLin (b k) =
      G.isHermitian_normDistLapMatrix.eigenvalues₀ k • b k at ha
    rw [show G.isHermitian_normDistLapMatrix.eigenvalues₀ k = G.normDistLapEigenvalue i by
      rw [G.normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]] at ha
    simpa only [x, Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp ha
  have hx1 : dotProduct x x = 1 := by
    have hinner : inner ℝ (b k) (b k) = dotProduct x x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have hray : G.normDistLapRayleigh y = G.normDistLapEigenvalue i := by
    rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission, hxy,
      Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, hx1, mul_one, div_one]
  have hsum : ∑ v : V, y v * (G.transmission v : ℝ) = 0 := by
    have horth : ⟪b k_last, b k⟫_ℝ = 0 := b.orthonormal.2 hk_ne.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hblast, dotProduct_smul,
      smul_eq_mul] at horth
    rw [G.sum_mul_transmission_eq_dotProduct_sqrtTransmission, hxy]
    exact (mul_eq_zero.mp horth).resolve_left hc_ne
  exact ⟨y, hy_ne, hxy.symm ▸ heig, hray, hsum⟩

/-- Existence of a harmonic eigenvector attaining `G.normDistLapSpectralRadius`. -/
theorem Connected.exists_harmonicEigenvector_normDistLapSpectralRadius [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ y : V → ℝ, y ≠ 0 ∧
      G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
        G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y) ∧
      G.normDistLapRayleigh y = G.normDistLapSpectralRadius ∧
      ∑ v : V, y v * (G.transmission v : ℝ) = 0 := by
  have hi : 0 < Fintype.card V - 1 := by have := Fintype.one_lt_card (α := V); omega
  rw [G.normDistLapSpectralRadius_eq_last_eigenvalue]
  exact hG.exists_harmonicEigenvector_normDistLapEigenvalue
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ hi

/-- Variational lower bound for `∂_2^L(G)` on harmonic vectors orthogonal to `G.transmission`. -/
theorem Connected.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (hsum : ∑ v : V, y v * (G.transmission v : ℝ) = 0) :
    G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤ G.normDistLapRayleigh y := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k_last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨c, _, hblast⟩ := hG.eigenvectorBasis_last_eq_smul_sqrtTransmission
  let x : V → ℝ := G.sqrtTransmissionMatrix *ᵥ y
  let xe : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hden_pos : 0 < dotProduct x x := by
    rw [G.dotProduct_sqrtTransmissionMatrix_mulVec_self]; obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀) (Nat.cast_pos.mpr (hG.transmission_pos v₀)))
      <| Finset.single_le_sum (f := fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  have hrepr_last : b.repr xe k_last = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, inner_withLp_eq_dotProduct, hblast, dotProduct_smul,
      smul_eq_mul, ← G.sum_mul_transmission_eq_dotProduct_sqrtTransmission y, hsum, mul_zero]
  have hnorm_sq : ∑ k : Fin (Fintype.card V), ‖b.repr xe k‖ ^ 2 = dotProduct x x := by
    have hsq := b.sum_sq_norm_inner_right xe; simp_rw [← b.repr_apply_apply] at hsq
    rw [hsq, EuclideanSpace.norm_sq_eq]; simp only [xe, Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← sq, sq_abs, sq]
  have hquad_exp : dotProduct x (G.normDistLapMatrix *ᵥ x) =
      ∑ k : Fin (Fintype.card V),
        G.isHermitian_normDistLapMatrix.eigenvalues₀ k * ‖b.repr xe k‖ ^ 2 := by
    have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace xe
    have hinner : RCLike.re ⟪G.normDistLapMatrix.toEuclideanLin xe, xe⟫_ℝ =
        dotProduct x (G.normDistLapMatrix *ᵥ x) := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, xe]
    exact hinner ▸ hre
  have hge : G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ * dotProduct x x ≤
      dotProduct x (G.normDistLapMatrix *ᵥ x) := by
    rw [← hnorm_sq, Finset.mul_sum, hquad_exp]; refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = k_last
    · subst hk; simp [hrepr_last]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [G.normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
      refine G.isHermitian_normDistLapMatrix.eigenvalues₀_antitone ?_
      have hk_lt : k.val < Fintype.card V - 1 := by
        have hk2 := k.isLt; have hne : k.val ≠ k_last.val := fun h ↦ hk (Fin.ext h)
        simp only [k_last] at hne; omega
      rw [Fin.le_def, Fin.val_rev]; dsimp; omega
  rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission, Matrix.rayleighQuotient_def]
  exact (le_div_iff₀ hden_pos).mpr hge

/-- Courant–Fischer infimum characterization of `∂_2^L(G)`. -/
theorem Connected.normDistLapEigenvalue_one_eq_sInf [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
      sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
        G.normDistLapRayleigh y = r} := by
  classical
  symm; apply IsLeast.csInf_eq
  refine ⟨?_, fun _ ⟨y, hy, hsum, hEq⟩ ↦
    hEq ▸ hG.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero hy hsum⟩
  obtain ⟨y, hy, _, hray, hsum⟩ :=
    hG.exists_harmonicEigenvector_normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ Nat.zero_lt_one
  exact ⟨y, hy, hsum, hray⟩

/-- Courant–Fischer orthogonal supremum characterization of `G.normDistLapSpectralRadius`. -/
theorem Connected.normDistLapSpectralRadius_eq_sSup_orthog [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapSpectralRadius =
      sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
        G.normDistLapRayleigh y = r} := by
  classical
  symm; apply IsGreatest.csSup_eq
  refine ⟨?_, fun _ ⟨y, _, _, hEq⟩ ↦ hEq ▸ G.normDistLapRayleigh_le_normDistLapSpectralRadius y⟩
  obtain ⟨y, hy, _, hray, hsum⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
  exact ⟨y, hy, hsum, hray⟩

/-- Global Rayleigh supremum characterization of `G.normDistLapSpectralRadius`. -/
theorem Connected.normDistLapSpectralRadius_eq_sSup [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapSpectralRadius =
      sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapRayleigh y = r} := by
  classical
  symm; apply IsGreatest.csSup_eq
  refine ⟨?_, fun _ ⟨y, _, hEq⟩ ↦ hEq ▸ G.normDistLapRayleigh_le_normDistLapSpectralRadius y⟩
  obtain ⟨y, hy, _, hray, _⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
  exact ⟨y, hy, hray⟩

/-- Dual variational identity `2 - ρ = inf_{y ≠ 0} R_Q(y)`. -/
theorem Connected.two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 - G.normDistLapSpectralRadius =
      sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapDualRayleigh y = r} := by
  classical
  have hden_pos : ∀ {y : V → ℝ}, y ≠ 0 → 0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
    intro y hy; obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀) (Nat.cast_pos.mpr (hG.transmission_pos v₀)))
      <| Finset.single_le_sum (f := fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  symm; apply IsLeast.csInf_eq
  refine ⟨?_, fun _ ⟨y, hy, hEq⟩ ↦ ?_⟩
  · obtain ⟨y, hy, _, hray, _⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
    exact ⟨y, hy, by
      linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two (hden_pos hy)]⟩
  · linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two (hden_pos hy),
      G.normDistLapRayleigh_le_normDistLapSpectralRadius y]

end HarmonicAndCourantFischer

/-! ### 5. Trace Bounds, Connected Components, Complete-Graph Rigidity, and Witnesses -/

section ComponentHelpers

private lemma exists_walk_induce_component {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) {u v : V} (p : G.Walk u v) (hu : u ∈ c.supp) :
    ∃ hv : v ∈ c.supp, ∃ q : (G.induce c.supp).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨hu, .nil, rfl⟩
  | @cons a b d hadj q ih =>
    have hb : b ∈ c.supp := c.mem_supp_of_adj_mem_supp hu hadj
    obtain ⟨hd, q', hlen⟩ := ih hb
    have hadj' : (G.induce c.supp).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hadj
    exact ⟨hd, .cons hadj' q', by simp [hlen]⟩

private lemma induce_component_dist_eq {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (hv : v ∈ c.supp) :
    (G.induce c.supp).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hu hv).exists_walk_length_eq_dist
    obtain ⟨_, q, hlen⟩ := exists_walk_induce_component c p hu
    exact ((G.induce c.supp).dist_le q).trans_eq (hlen.trans hp)
  · obtain ⟨q, hq⟩ := c.connected_toSimpleGraph.exists_walk_length_eq_dist ⟨u, hu⟩ ⟨v, hv⟩
    exact (G.dist_le (q.map (Embedding.induce c.supp).toHom)).trans_eq
      ((Walk.length_map _ _).trans hq)

private lemma dist_eq_zero_of_mem_supp_of_notMem {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (hv : v ∉ c.supp) : G.dist u v = 0 := by
  refine dist_eq_zero_of_not_reachable fun hr ↦ hv ?_
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢; exact (ConnectedComponent.sound hr).symm.trans hu

end ComponentHelpers

section BoundsAndRigidity

variable {V : Type*} [Fintype V]

private lemma card_erase_zero_fin (hn : 2 ≤ Fintype.card V) :
    ((Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card V))).card : ℝ) =
      (Fintype.card V : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]

private lemma Connected.sum_erase_zero_normDistLapEigenvalue {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card V)), G.normDistLapEigenvalue i =
      (Fintype.card V : ℝ) := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let S := Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card V))
  rw [← zero_add (∑ i ∈ S, G.normDistLapEigenvalue i), ← G.normDistLapEigenvalue_zero,
    Finset.add_sum_erase Finset.univ G.normDistLapEigenvalue (Finset.mem_univ _),
    G.sum_normDistLapEigenvalue_eq_trace]
  have h1 : ∀ v : V, (if G.transmission v = 0 then (0 : ℝ) else 1) = 1 := fun v ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (hG.transmission_pos v).ne'
  simp [h1]

private lemma normDistLapRayleigh_top_eq_of_sum_mul_transmission_eq_zero [Nontrivial V]
    {y : V → ℝ} (hy : y ≠ 0)
    (hsum : ∑ v : V, y v * ((⊤ : SimpleGraph V).transmission v : ℝ) = 0) :
    (⊤ : SimpleGraph V).normDistLapRayleigh y =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have htr : ∀ v : V, ((⊤ : SimpleGraph V).transmission v : ℝ) = (Fintype.card V : ℝ) - 1 :=
    fun v ↦ by rw [transmission_top, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hy_sum : ∑ v : V, y v = 0 := ((mul_eq_zero.mp (by
    rw [Finset.sum_mul]; simpa only [htr] using hsum)).resolve_right hsub_pos.ne')
  have hy_sq_pos : 0 < ∑ v : V, y v ^ 2 := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (sq_pos_iff.mpr hv₀) <|
      Finset.single_le_sum (f := fun v ↦ y v ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀)
  have hnum : 2⁻¹ * ∑ u : V, ∑ v : V, ((⊤ : SimpleGraph V).dist u v : ℝ) * (y u - y v) ^ 2 =
      (Fintype.card V : ℝ) * ∑ v : V, y v ^ 2 := by
    have hdist : ∑ u : V, ∑ v : V, ((⊤ : SimpleGraph V).dist u v : ℝ) * (y u - y v) ^ 2 =
        ∑ u : V, ∑ v : V, (y u - y v) ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        by_cases huv : u = v <;> simp [huv, dist_top_of_ne]
    have hexp : ∑ u : V, ∑ v : V, (y u - y v) ^ 2 =
        2 * (Fintype.card V : ℝ) * ∑ v : V, y v ^ 2 - 2 * (∑ u : V, y u) * (∑ v : V, y v) := by
      have h1 : ∑ u : V, ∑ v : V, (y u - y v) ^ 2 =
          ∑ u : V, ∑ v : V, (y u ^ 2 - 2 * y u * y v + y v ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hdist, hexp, hy_sum]; ring
  have hden : ∑ v : V, y v ^ 2 * ((⊤ : SimpleGraph V).transmission v : ℝ) =
      ((Fintype.card V : ℝ) - 1) * ∑ v : V, y v ^ 2 := by
    simp only [htr, ← Finset.sum_mul, mul_comm]
  rw [normDistLapRayleigh_def, hnum, hden, mul_div_mul_right _ _ hy_sq_pos.ne']

/-- Positive-index distance normalized Laplacian eigenvalues of `⊤` equal `|V| / (|V| - 1)`. -/
theorem normDistLapEigenvalue_top_of_pos (i : Fin (Fintype.card V)) (hi : 0 < i.val) :
    (⊤ : SimpleGraph V).normDistLapEigenvalue i =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have hcard : 1 < Fintype.card V := by have := i.isLt; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hconn := connected_top (V := V)
  have h1 : (⊤ : SimpleGraph V).normDistLapEigenvalue ⟨1, hcard⟩ =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    obtain ⟨y, hy, _, hray, hsum⟩ :=
      hconn.exists_harmonicEigenvector_normDistLapEigenvalue ⟨1, hcard⟩ Nat.zero_lt_one
    exact hray ▸ normDistLapRayleigh_top_eq_of_sum_mul_transmission_eq_zero hy hsum
  have hlast : (⊤ : SimpleGraph V).normDistLapEigenvalue
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    obtain ⟨y, hy, _, hray, hsum⟩ := hconn.exists_harmonicEigenvector_normDistLapSpectralRadius
    rw [← (⊤ : SimpleGraph V).normDistLapSpectralRadius_eq_last_eigenvalue, ← hray]
    exact normDistLapRayleigh_top_eq_of_sum_mul_transmission_eq_zero hy hsum
  linarith [(⊤ : SimpleGraph V).normDistLapEigenvalue_mono
    (Fin.le_def.mpr (by dsimp; omega) : ⟨1, hcard⟩ ≤ i),
    (⊤ : SimpleGraph V).normDistLapEigenvalue_mono
      (Fin.le_def.mpr (by have := i.isLt; dsimp; omega) :
        i ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)]

/-- On `2 ≤ Fintype.card V`, `(⊤ : SimpleGraph V)` has spectral radius `|V| / (|V| - 1)`. -/
theorem normDistLapSpectralRadius_top (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).normDistLapSpectralRadius =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [(⊤ : SimpleGraph V).normDistLapSpectralRadius_eq_last_eigenvalue]
  exact normDistLapEigenvalue_top_of_pos _ (by dsimp; omega)

/-- Universal upper bound `∂_2^L(G) ≤ |V| / (|V| - 1)` for every graph on `≥ 2` vertices. -/
theorem normDistLapEigenvalue_one_le_card_div_card_sub_one (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) :
    G.normDistLapEigenvalue ⟨1, hn⟩ ≤ (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  let S := Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card V))
  have hlow : ((Fintype.card V : ℝ) - 1) * G.normDistLapEigenvalue ⟨1, hn⟩ ≤
      ∑ i ∈ S, G.normDistLapEigenvalue i := by
    rw [← card_erase_zero_fin hn, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ G.normDistLapEigenvalue_mono ?_
    have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    exact Fin.le_def.mpr (by dsimp; omega)
  have htr : ∑ i ∈ S, G.normDistLapEigenvalue i ≤ (Fintype.card V : ℝ) := by
    rw [← zero_add (∑ i ∈ S, G.normDistLapEigenvalue i), ← G.normDistLapEigenvalue_zero,
      Finset.add_sum_erase Finset.univ G.normDistLapEigenvalue (Finset.mem_univ _),
      G.sum_normDistLapEigenvalue_eq_trace]
    calc (∑ v : V, if G.transmission v = 0 then (0 : ℝ) else 1)
        ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
      _ = (Fintype.card V : ℝ) := by simp
  rw [le_div_iff₀ hsub_pos, mul_comm]; linarith

/-- Universal lower bound `|V| / (|V| - 1) ≤ G.normDistLapSpectralRadius` for connected graphs. -/
theorem Connected.card_div_card_sub_one_le_normDistLapSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ G.normDistLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  let S := Finset.univ.erase (⟨0, by omega⟩ : Fin (Fintype.card V))
  have hup : ∑ i ∈ S, G.normDistLapEigenvalue i ≤
      ((Fintype.card V : ℝ) - 1) * G.normDistLapSpectralRadius := by
    calc ∑ i ∈ S, G.normDistLapEigenvalue i
        ≤ ∑ _i ∈ S, G.normDistLapSpectralRadius := Finset.sum_le_sum fun i _ ↦ by
          rw [G.normDistLapSpectralRadius_eq_last_eigenvalue]
          exact G.normDistLapEigenvalue_mono (Fin.le_def.mpr (by have := i.isLt; dsimp; omega))
      _ = ((Fintype.card V : ℝ) - 1) * G.normDistLapSpectralRadius := by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase_zero_fin hn]
  rw [div_le_iff₀ hsub_pos, mul_comm]; linarith [hG.sum_erase_zero_normDistLapEigenvalue hn]

private lemma induce_component_transmission_eq {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c.supp] {u : V} (hu : u ∈ c.supp) :
    (G.induce c.supp).transmission ⟨u, hu⟩ = G.transmission u := by
  let s : Finset V := (Finset.univ : Finset c.supp).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ∑ v : V, G.dist u v = ∑ v ∈ s, G.dist u v :=
    (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ dist_eq_zero_of_mem_supp_of_notMem c hu
      fun hvc ↦ hv (Finset.mem_map.mpr ⟨⟨v, hvc⟩, Finset.mem_univ _, rfl⟩)).symm
  rw [transmission_def, transmission_def, hsub, Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ induce_component_dist_eq c hu v.property

/-- **Connected-component spectral monotonicity**: any connected component has spectral radius at
most `G.normDistLapSpectralRadius`. -/
theorem normDistLapSpectralRadius_ge_induce_component (G : SimpleGraph V)
    (c : G.ConnectedComponent) [Fintype c.supp] :
    (G.induce c.supp).normDistLapSpectralRadius ≤ G.normDistLapSpectralRadius := by
  classical
  rcases subsingleton_or_nontrivial c.supp with hsub | hnt
  · rw [normDistLapSpectralRadius_subsingleton]; exact G.normDistLapSpectralRadius_nonneg
  · obtain ⟨y₀, -, _, hray₀, _⟩ :=
      c.connected_toSimpleGraph.exists_harmonicEigenvector_normDistLapSpectralRadius
    let y : V → ℝ := fun v ↦ if hv : v ∈ c.supp then y₀ ⟨v, hv⟩ else 0
    have hy_neg : ∀ z, z ∉ c.supp → y z = 0 := fun z hz ↦ dite_eq_right_iff.mpr (absurd · hz)
    have hy_pos : ∀ z : c.supp, y z.val = y₀ z := fun z ↦ by
      dsimp only [y]; split_ifs with h
      · exact congrArg y₀ (Subtype.ext rfl)
      · exact absurd z.property h
    let s : Finset V := (Finset.univ : Finset c.supp).map ⟨Subtype.val, Subtype.val_injective⟩
    have hmems : ∀ v : V, v ∈ s ↔ v ∈ c.supp := fun v ↦
      ⟨fun h ↦ by obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_map.mp h; exact hw,
       fun hv ↦ Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩⟩
    have hnum : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
        ∑ u : c.supp, ∑ v : c.supp, ((G.induce c.supp).dist u v : ℝ) * (y₀ u - y₀ v) ^ 2 := by
      have hout : ∀ u : V, u ∉ s → ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 :=
        fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
          by_cases hv : v ∈ c.supp
          · simp [(G.dist_comm (u := u) (v := v)) ▸
              dist_eq_zero_of_mem_supp_of_notMem c hv ((hmems u).not.mp hu)]
          · simp [hy_neg u ((hmems u).not.mp hu), hy_neg v hv]
      have hsub1 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 =
          ∑ u ∈ s, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ s) fun _ _ hu ↦ hout _ hu).symm
      rw [hsub1, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsub2 : ∑ v : V, (G.dist u.val v : ℝ) * (y u.val - y v) ^ 2 =
          ∑ v ∈ s, (G.dist u.val v : ℝ) * (y u.val - y v) ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ by
          simp [dist_eq_zero_of_mem_supp_of_notMem c u.property ((hmems v).not.mp hv)]).symm
      rw [hsub2, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp [hy_pos u, hy_pos v, induce_component_dist_eq c u.property v.property]
    have hden : ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) =
        ∑ v : c.supp, y₀ v ^ 2 * ((G.induce c.supp).transmission v : ℝ) := by
      have hsub : ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) =
          ∑ v ∈ s, y v ^ 2 * (G.transmission v : ℝ) :=
        (Finset.sum_subset (Finset.subset_univ s)
          fun v _ hv ↦ by simp [hy_neg v ((hmems v).not.mp hv)]).symm
      rw [hsub, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp [hy_pos v, induce_component_transmission_eq c v.property]
    calc (G.induce c.supp).normDistLapSpectralRadius
        = (G.induce c.supp).normDistLapRayleigh y₀ := hray₀.symm
      _ = G.normDistLapRayleigh y := by
          rw [normDistLapRayleigh_def, normDistLapRayleigh_def, hnum, hden]
      _ ≤ G.normDistLapSpectralRadius := G.normDistLapRayleigh_le_normDistLapSpectralRadius y

/-- Strict spectral bound for disconnected non-edgeless graphs: if `2 ≤ Fintype.card V`,
`¬ G.Connected`, and `G ≠ ⊥`, then `|V| / (|V| - 1) < G.normDistLapSpectralRadius`. -/
theorem normDistLapSpectralRadius_gt_of_not_connected_of_ne_bot (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (hnc : ¬ G.Connected) (hne : G ≠ ⊥) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) < G.normDistLapSpectralRadius := by
  classical
  have hadj : ∃ u v : V, G.Adj u v := by by_contra! hno; apply hne; ext a b; simp [hno a b]
  obtain ⟨u, v, huv⟩ := hadj
  let c : G.ConnectedComponent := G.connectedComponentMk u
  have hnt : Nontrivial c.supp :=
    ⟨⟨⟨u, rfl⟩, ⟨v, c.mem_supp_of_adj_mem_supp rfl huv⟩,
      fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h)⟩⟩
  have hk_ge : 2 ≤ Fintype.card c.supp := Fintype.one_lt_card
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ c.supp := by
    by_contra! hall; have : Nonempty V := ⟨u⟩
    exact hnc ⟨fun a b ↦ c.reachable_of_mem_supp (hall a) (hall b)⟩
  let s : Finset V := (Finset.univ : Finset c.supp).map ⟨Subtype.val, Subtype.val_injective⟩
  have hk_lt : Fintype.card c.supp < Fintype.card V := by
    rw [← Finset.card_univ (α := c.supp), ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by
        obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp (h.symm ▸ Finset.mem_univ w); exact hw hz⟩
  have hstrict : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) <
      (Fintype.card c.supp : ℝ) / ((Fintype.card c.supp : ℝ) - 1) := by
    have hn_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hk_r : (2 : ℝ) ≤ Fintype.card c.supp := by exact_mod_cast hk_ge
    have hlt_r : (Fintype.card c.supp : ℝ) < Fintype.card V := by exact_mod_cast hk_lt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hc_conn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  exact hstrict.trans_le
    ((hc_conn.card_div_card_sub_one_le_normDistLapSpectralRadius hk_ge).trans
      (G.normDistLapSpectralRadius_ge_induce_component c))

private lemma Connected.eq_top_of_normDistLapSpectralRadius_eq {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (heq : G.normDistLapSpectralRadius = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) :
    G = ⊤ := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let μ : ℝ := (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_ne : μ ≠ 0 := div_ne_zero hn_pos.ne' hsub_pos.ne'
  let S := Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))
  have hsum_eq : ∑ i ∈ S, G.normDistLapEigenvalue i = ∑ _i ∈ S, μ := by
    rw [hG.sum_erase_zero_normDistLapEigenvalue hn, Finset.sum_const, nsmul_eq_mul,
      card_erase_zero_fin hn]
    exact (mul_div_cancel₀ _ hsub_pos.ne').symm
  have heig_all : ∀ i : Fin (Fintype.card V), 0 < i.val → G.normDistLapEigenvalue i = μ := by
    intro i hi
    have hiS : i ∈ S :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi.ne' (congrArg Fin.val h), Finset.mem_univ i⟩
    have hle : ∀ j ∈ S, G.normDistLapEigenvalue j ≤ μ := fun j _ ↦ by
      dsimp only [μ]; rw [← heq, G.normDistLapSpectralRadius_eq_last_eigenvalue]
      exact G.normDistLapEigenvalue_mono (Fin.le_def.mpr (by have := j.isLt; dsimp; omega))
    by_contra hne_i
    exact (Finset.sum_lt_sum hle ⟨i, hiS, lt_of_le_of_ne (hle i hiS) hne_i⟩).ne hsum_eq
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k_last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨c, _, hblast⟩ := hG.eigenvectorBasis_last_eq_smul_sqrtTransmission
  let t : V → ℝ := fun v ↦ Real.sqrt (G.transmission v)
  have hmul_orthog : ∀ x : V → ℝ, dotProduct x t = 0 → G.normDistLapMatrix *ᵥ x = μ • x := by
    intro x hx; let xe : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hrepr_last : b.repr xe k_last = 0 := by
      rw [OrthonormalBasis.repr_apply_apply, inner_withLp_eq_dotProduct, hblast, dotProduct_smul,
        smul_eq_mul, hx, mul_zero]
    have hlin : G.normDistLapMatrix.toEuclideanLin xe = μ • xe := by
      conv_lhs => rw [← b.sum_repr xe]
      rw [map_sum]
      have hterm : ∑ k : Fin (Fintype.card V),
          G.normDistLapMatrix.toEuclideanLin (b.repr xe k • b k) =
            ∑ k : Fin (Fintype.card V), μ • (b.repr xe k • b k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]
        by_cases hk : k = k_last
        · subst hk; simp [hrepr_last]
        · have hk_lt : k.val < Fintype.card V - 1 := by
            have hk2 := k.isLt; have hne : k.val ≠ k_last.val := fun h ↦ hk (Fin.ext h)
            simp only [k_last] at hne; omega
          have hrev := heig_all k.rev (by rw [Fin.val_rev]; omega)
          rw [G.normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
            Fin.rev_rev] at hrev
          have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k
          change G.normDistLapMatrix.toEuclideanLin (b k) =
            G.isHermitian_normDistLapMatrix.eigenvalues₀ k • b k at ha
          rw [ha, hrev, smul_comm]
      rw [hterm, ← Finset.smul_sum, b.sum_repr xe]
    simpa only [xe, Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp hlin
  let S_tr : ℝ := dotProduct t t
  have hS_tr_pos : 0 < S_tr := by
    have hS_tr_eq : S_tr = ∑ v : V, (G.transmission v : ℝ) :=
      Finset.sum_congr rfl fun v _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hS_tr_eq]; obtain ⟨u₀⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (hG.transmission_pos u₀)) <|
      Finset.single_le_sum (f := fun v ↦ (G.transmission v : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ u₀)
  have hmul_single : ∀ u : V, G.normDistLapMatrix *ᵥ Pi.single u (1 : ℝ) =
      μ • (Pi.single u (1 : ℝ) - (t u / S_tr) • t) := fun u ↦ by
    let x : V → ℝ := Pi.single u (1 : ℝ) - (t u / S_tr) • t
    have hx_orth : dotProduct x t = 0 := by
      simp only [x, sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul, S_tr]
      rw [div_mul_cancel₀ _ hS_tr_pos.ne', sub_self]
    calc G.normDistLapMatrix *ᵥ Pi.single u (1 : ℝ)
        = G.normDistLapMatrix *ᵥ x + (t u / S_tr) • (G.normDistLapMatrix *ᵥ t) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]; simp [x]
      _ = μ • x := by
          rw [hmul_orthog x hx_orth, G.normDistLapMatrix_mulVec_sqrtTransmission_eq_zero,
            smul_zero, add_zero]
  have htr_const : ∀ u : V, (G.transmission u : ℝ) = S_tr / (Fintype.card V : ℝ) := fun u ↦ by
    have hcoord := congrFun (hmul_single u) u
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      G.normDistLapMatrix_apply_self_of_transmission_pos (hG.transmission_pos u),
      Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul] at hcoord
    have h1 : (1 - (G.transmission u : ℝ) / S_tr) * μ = 1 := by
      have htsq : t u * t u = (G.transmission u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc (1 - (G.transmission u : ℝ) / S_tr) * μ
          = μ * (1 - t u / S_tr * t u) := by
            rw [mul_comm]; congr 2; rw [div_mul_eq_mul_div, htsq]
        _ = 1 := hcoord.symm
    have hratio : 1 - (G.transmission u : ℝ) / S_tr =
        ((Fintype.card V : ℝ) - 1) / Fintype.card V := by
      apply mul_right_cancel₀ hμ_ne; rw [h1]; simp only [μ]; field_simp [hn_pos.ne', hsub_pos.ne']
    have hfrac : (G.transmission u : ℝ) / S_tr = 1 / (Fintype.card V : ℝ) := by
      have : 1 - ((Fintype.card V : ℝ) - 1) / Fintype.card V = 1 / (Fintype.card V : ℝ) := by
        field_simp [hn_pos.ne']; ring
      linarith
    rw [eq_div_iff hn_pos.ne', ← div_mul_cancel₀ (G.transmission u : ℝ) hS_tr_pos.ne', hfrac]
    field_simp [hn_pos.ne']
  have hdist_const : ∀ u v : V, u ≠ v →
      (G.dist v u : ℝ) = S_tr / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    intro u v huv
    have hcoord := congrFun (hmul_single u) v
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      G.normDistLapMatrix_apply_of_ne_eq_div_mul huv.symm, Pi.smul_apply, Pi.sub_apply,
      Pi.single_eq_of_ne huv.symm, smul_eq_mul, zero_sub, mul_neg] at hcoord
    have ht_v_pos : 0 < t v := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos v))
    have ht_u_pos : 0 < t u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos u))
    have hneg : (G.dist v u : ℝ) / (t v * t u) = μ * (t u / S_tr * t v) := by
      dsimp only [t] at *; rw [← neg_inj, ← neg_div]; exact hcoord
    rw [← div_mul_cancel₀ (G.dist v u : ℝ) (mul_ne_zero ht_v_pos.ne' ht_u_pos.ne'), hneg]
    have hmul : μ * (t u / S_tr * t v) * (t v * t u) =
        μ * ((t v * t v) * (t u * t u)) / S_tr := by ring
    rw [hmul, Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _),
      htr_const v, htr_const u]
    simp only [μ]; field_simp [hS_tr_pos.ne', hn_pos.ne', hsub_pos.ne']
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, huv₀⟩ := hG.preconnected.exists_adj_of_nontrivial u₀
  have hS_val : S_tr / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) = 1 := by
    have h1 := hdist_const u₀ v₀ (G.ne_of_adj huv₀)
    rwa [dist_eq_one_iff_adj.mpr huv₀.symm, Nat.cast_one, eq_comm] at h1
  ext u v; refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩
  have hd1 : G.dist v u = 1 := by exact_mod_cast (hdist_const u v huv).trans hS_val
  exact (dist_eq_one_iff_adj.mp hd1).symm

/-- **Complete-graph rigidity (without connectivity assumption)**: on any finite vertex type with
`2 ≤ Fintype.card V`, `G.normDistLapSpectralRadius = |V| / (|V| - 1)` iff `G = ⊤`. -/
theorem normDistLapSpectralRadius_eq_card_div_sub_one_iff_eq_top (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun htop ↦ htop ▸ normDistLapSpectralRadius_top hn⟩
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hpos_val : 0 < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_pos (Nat.cast_pos.mpr (by omega)) hsub_pos
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by rw [hbot, normDistLapSpectralRadius_bot] at heq; linarith
  have hconn : G.Connected := by
    by_contra hnc
    linarith [G.normDistLapSpectralRadius_gt_of_not_connected_of_ne_bot hn hnc hne_bot]
  exact hconn.eq_top_of_normDistLapSpectralRadius_eq hn heq

/-! #### Benchmark Witnesses -/

/-- The complete graph `K₁` has normalized distance Laplacian spectral radius `0`. -/
theorem normDistLapSpectralRadius_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).normDistLapSpectralRadius = 0 :=
  normDistLapSpectralRadius_subsingleton _

/-- The complete graph `K₂` has normalized distance Laplacian spectral radius `2`. -/
theorem normDistLapSpectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normDistLapSpectralRadius = 2 := by
  rw [normDistLapSpectralRadius_top (by simp), Fintype.card_fin]; norm_num

/-- The complete graph `K₃` has normalized distance Laplacian spectral radius `3 / 2`. -/
theorem normDistLapSpectralRadius_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).normDistLapSpectralRadius = 3 / 2 := by
  rw [normDistLapSpectralRadius_top (by simp), Fintype.card_fin]; norm_num

/-- The edgeless graph `⊥ : SimpleGraph (Fin 2)` has second eigenvalue `0`. -/
theorem normDistLapEigenvalue_bot_fin_two_one :
    (⊥ : SimpleGraph (Fin 2)).normDistLapEigenvalue 1 = 0 := by
  have hle : (⊥ : SimpleGraph (Fin 2)).normDistLapEigenvalue 1 ≤
      (⊥ : SimpleGraph (Fin 2)).normDistLapSpectralRadius := by
    rw [(⊥ : SimpleGraph (Fin 2)).normDistLapSpectralRadius_eq_last_eigenvalue]; exact le_rfl
  rw [normDistLapSpectralRadius_bot] at hle
  exact le_antisymm hle ((⊥ : SimpleGraph (Fin 2)).normDistLapEigenvalue_nonneg 1)

/-- The non-complete path `P₃` satisfies `3 / 2 < ρ(P₃)`. -/
theorem normDistLapSpectralRadius_pathGraph_three_gt :
    (3 / 2 : ℝ) < (pathGraph 3).normDistLapSpectralRadius := by
  have hge := (connected_pathGraph_add_one 2).card_div_card_sub_one_le_normDistLapSpectralRadius
    (by simp : 2 ≤ Fintype.card (Fin 3))
  have hne : pathGraph 3 ≠ ⊤ := fun heq ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    rw [← heq] at hadj; simp [pathGraph_adj] at hadj
  have hneq := mt (normDistLapSpectralRadius_eq_card_div_sub_one_iff_eq_top _ (by simp)).mp hne
  have hval : (Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) - 1) = 3 / 2 := by
    rw [Fintype.card_fin]; norm_num
  rw [hval] at hge hneq; exact lt_of_le_of_ne hge (Ne.symm hneq)

/-- Disconnected non-edgeless witness on `Fin 3` satisfying `3 / 2 < ρ(G)`. -/
theorem exists_not_connected_ne_bot_gt_fin_three :
    ∃ G : SimpleGraph (Fin 3), ¬ G.Connected ∧ G ≠ ⊥ ∧
      (3 / 2 : ℝ) < G.normDistLapSpectralRadius := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  have hnc : ¬ G.Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc 0 2
    have hend : ∀ {a b : Fin 3}, G.Walk a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b q; induction q with
      | nil => exact id
      | cons hab _ ih => intro _; rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ih (by simp)
    rcases hend p (Or.inl rfl) with h | h <;> cases h
  have hne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩; rw [hbot] at hadj; exact hadj
  have hgt := G.normDistLapSpectralRadius_gt_of_not_connected_of_ne_bot (by simp) hnc hne
  have hval : (Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) - 1) = 3 / 2 := by
    rw [Fintype.card_fin]; norm_num
  exact ⟨G, hnc, hne, hval ▸ hgt⟩

end BoundsAndRigidity

end SimpleGraph
