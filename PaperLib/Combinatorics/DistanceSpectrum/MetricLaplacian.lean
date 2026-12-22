/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Topology.MetricSpace.NegativeType.Basic

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normalized Distance Laplacians of Finite Metric Spaces

For finite pseudometric and metric spaces `(X, d)`, this module develops vertex transmissions
`Metric.transmission` (`t_X(u)`), maximum transmission `Metric.maxTransmission` (`t_max(X)`),
minimum pairwise separation `Metric.minSepDist` (`δ(X)`), the diagonal transmission scaling
matrices `Metric.transmissionMatrix` (`T(X)`), `Metric.sqrtTransmissionMatrix` (`T(X)^{1/2}`), and
`Metric.invSqrtTransmissionMatrix` (`T(X)^{-1/2}`), the distance Laplacian `Metric.distLapMatrix`
(`D^L(X)`), and the normalized distance Laplacian `Metric.normDistLapMatrix` (`𝓓^𝓛(X)`), together
with its ascending eigenvalues `Metric.normDistLapEigenvalue` (`∂_i(X)`) and spectral gap
`Metric.normDistLapSpectralGap` (`∂_2(X)`), built on top of `Metric.distMatrix` from
`PaperLib.Topology.MetricSpace.NegativeType.Basic`.

## Main declarations

- **Transmissions & minimum separation**: `transmission`, `maxTransmission`, `minSepDist`, with
  `@[simp]` empty/subsingleton evaluations, attainment, positivity, comparison bounds, and
  `IsometryEquiv` invariance.
- **Distance & Laplacian matrices**: `distMatrix_self`, `isHermitian_distMatrix`,
  `reindex_distMatrix_isometryEquiv`, `transmissionMatrix`, `sqrtTransmissionMatrix`,
  `invSqrtTransmissionMatrix`, `distLapMatrix`, `normDistLapMatrix`, congruence factorizations
  `normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul` and
  `sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap`, sum-of-squares identities,
  constant-vector kernel `dotProduct_distLapMatrix_mulVec_eq_zero_iff_const`, positive
  semidefiniteness, and `[0, 2]` Rayleigh bounds.
- **Eigenvalues & spectral gap**: `normDistLapEigenvalue` (`_def`, `_mono`, `_nonneg`, `_le_two`,
  `_zero`, `_congr_isometryEquiv`, `sum_normDistLapEigenvalue_eq_trace`), `normDistLapSpectralGap`
  (`_def`, `_eq_eigenvalue_one`, `_subsingleton`, `_congr_isometryEquiv`, `_pos`,
  `isLeast_pos_normDistLapEigenvalue`).
- **Concrete benchmarks**: `minSepDist_eq_maxTransmission_of_card_eq_two`,
  `normDistLapSpectralGap_of_card_eq_two`, `collinearThreeSet`, `card_collinearThreeSet`,
  `fintype_card_collinearThreeSet`, `minSepDist_collinearThreeSet`,
  `maxTransmission_collinearThreeSet`.

## References

* Hitesh Kumar, Kamal Lochan Patra, *Spectral gap of the normalized distance Laplacian*,
  arXiv:2608.10629 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Metric

/-! ### 1. Transmissions, Maximum Transmission, and Minimum Separation -/

section DistInvariants

/-- The *transmission* `t_X(u) = ∑ v, dist u v` of a point `u` in a finite type `X` with `Dist`. -/
noncomputable def transmission (X : Type*) [Fintype X] [Dist X] (u : X) : ℝ :=
  ∑ v : X, dist u v

theorem transmission_def (X : Type*) [Fintype X] [Dist X] (u : X) :
    transmission X u = ∑ v : X, dist u v := rfl

/-- The *maximum transmission* `t_max(X) = max_{u ∈ X} t_X(u)` (`0` when `X` is empty). -/
noncomputable def maxTransmission (X : Type*) [Fintype X] [Dist X] : ℝ :=
  if h : (Finset.univ : Finset X).Nonempty then Finset.univ.sup' h (transmission X) else 0

theorem maxTransmission_def (X : Type*) [Fintype X] [Dist X] :
    maxTransmission X =
      if h : (Finset.univ : Finset X).Nonempty then Finset.univ.sup' h (transmission X) else 0 :=
  rfl

@[simp] theorem maxTransmission_isEmpty (X : Type*) [Fintype X] [Dist X] [IsEmpty X] :
    maxTransmission X = 0 := by
  simp [maxTransmission_def]

/-- Every point's transmission is bounded above by `maxTransmission X`. -/
theorem transmission_le_maxTransmission {X : Type*} [Fintype X] [Dist X] (u : X) :
    transmission X u ≤ maxTransmission X := by
  have h : (Finset.univ : Finset X).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [maxTransmission_def]; simp only [h, ↓reduceDIte]
  exact Finset.le_sup' (transmission X) (Finset.mem_univ u)

/-- On a nonempty finite space `X`, some point attains `maxTransmission X`. -/
theorem exists_transmission_eq_maxTransmission (X : Type*) [Fintype X] [Dist X] [Nonempty X] :
    ∃ u : X, transmission X u = maxTransmission X := by
  rw [maxTransmission_def]; simp only [Finset.univ_nonempty, ↓reduceDIte]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (transmission X)
  exact ⟨u, hu.symm⟩

/-- The *minimum pairwise separation* `δ(X) = min_{u ≠ v} dist u v` (`0` when `|X| ≤ 1`). -/
noncomputable def minSepDist (X : Type*) [Fintype X] [Dist X] : ℝ :=
  if h : (Finset.univ : Finset X).offDiag.Nonempty then
    (Finset.univ : Finset X).offDiag.inf' h (fun p ↦ dist p.1 p.2)
  else 0

theorem minSepDist_def (X : Type*) [Fintype X] [Dist X] :
    minSepDist X = if h : (Finset.univ : Finset X).offDiag.Nonempty then
      (Finset.univ : Finset X).offDiag.inf' h (fun p ↦ dist p.1 p.2) else 0 := rfl

@[simp] theorem minSepDist_subsingleton (X : Type*) [Fintype X] [Dist X] [Subsingleton X] :
    minSepDist X = 0 := by
  have hnot : ¬ (Finset.univ : Finset X).offDiag.Nonempty := by
    rintro ⟨⟨u, v⟩, hp⟩
    exact (Finset.mem_offDiag.mp hp).2.2 (Subsingleton.elim u v)
  rw [minSepDist_def]; simp only [hnot, ↓reduceDIte]

/-- For any distinct points `u ≠ v` in `X`, `minSepDist X ≤ dist u v`. -/
theorem minSepDist_le_dist {X : Type*} [Fintype X] [Dist X] {u v : X} (h : u ≠ v) :
    minSepDist X ≤ dist u v := by
  have hmem : (u, v) ∈ (Finset.univ : Finset X).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, h⟩
  have hne : (Finset.univ : Finset X).offDiag.Nonempty := ⟨(u, v), hmem⟩
  rw [minSepDist_def]; simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun p ↦ dist p.1 p.2) hmem

/-- On a nontrivial finite space `X`, `c ≤ minSepDist X` iff `c ≤ dist u v` for all `u ≠ v`. -/
theorem le_minSepDist_iff {X : Type*} [Fintype X] [Dist X] [Nontrivial X] {c : ℝ} :
    c ≤ minSepDist X ↔ ∀ u v : X, u ≠ v → c ≤ dist u v := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne X
  have hne : (Finset.univ : Finset X).offDiag.Nonempty :=
    ⟨(u₀, v₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv₀⟩⟩
  rw [minSepDist_def]; simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
  exact ⟨fun h u v huv ↦
      h (u, v) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩),
    fun h ⟨u, v⟩ hp ↦ h u v (Finset.mem_offDiag.mp hp).2.2⟩

/-- On a nontrivial finite space `X`, some pair of distinct points attains `minSepDist X`. -/
theorem exists_ne_dist_eq_minSepDist (X : Type*) [Fintype X] [Dist X] [Nontrivial X] :
    ∃ u v : X, u ≠ v ∧ dist u v = minSepDist X := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne X
  have hne : (Finset.univ : Finset X).offDiag.Nonempty :=
    ⟨(u₀, v₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv₀⟩⟩
  rw [minSepDist_def]; simp only [hne, ↓reduceDIte]
  obtain ⟨⟨u, v⟩, hp, heq⟩ := Finset.exists_mem_eq_inf' hne (fun p ↦ dist p.1 p.2)
  exact ⟨u, v, (Finset.mem_offDiag.mp hp).2.2, heq.symm⟩

end DistInvariants

section PseudoMetricInvariants

section Implicit

variable {X : Type*} [Fintype X] [PseudoMetricSpace X]

@[simp] theorem transmission_subsingleton [Subsingleton X] (u : X) : transmission X u = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim v u, dist_self]

/-- Every pairwise distance from `u` is bounded above by `transmission X u`. -/
theorem dist_le_transmission (u v : X) : dist u v ≤ transmission X u := by
  rw [transmission_def]
  exact Finset.single_le_sum (f := fun w ↦ dist u w) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ v)

private lemma dist_eq_zero_of_transmission_eq_zero {u v : X}
    (h : transmission X u = 0 ∨ transmission X v = 0) : dist u v = 0 := by
  rcases h with hu | hv
  · exact le_antisymm (hu ▸ dist_le_transmission u v) dist_nonneg
  · rw [dist_comm]; exact le_antisymm (hv ▸ dist_le_transmission v u) dist_nonneg

/-- Nonnegativity of vertex transmissions on a finite pseudometric space. -/
theorem transmission_nonneg (u : X) : 0 ≤ transmission X u :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Isometric equivalences preserve vertex transmissions. -/
theorem transmission_congr_isometryEquiv {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (u : X) : transmission Y (e u) = transmission X u := by
  rw [transmission_def, transmission_def, ← Equiv.sum_comp e.toEquiv]
  exact Finset.sum_congr rfl fun v _ ↦ e.dist_eq u v

/-- Isometric equivalences preserve `maxTransmission`. -/
theorem maxTransmission_congr_isometryEquiv {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : maxTransmission X = maxTransmission Y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty Y := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty Y := hX.map e
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu⟩ := exists_transmission_eq_maxTransmission X
      rw [← hu, ← transmission_congr_isometryEquiv e u]
      exact transmission_le_maxTransmission (e u)
    · obtain ⟨v, hv⟩ := exists_transmission_eq_maxTransmission Y
      rw [← hv, ← transmission_congr_isometryEquiv e.symm v]
      exact transmission_le_maxTransmission (e.symm v)

/-- On a nontrivial finite pseudometric space, `minSepDist X ≤ transmission X u`. -/
theorem minSepDist_le_transmission [Nontrivial X] (u : X) : minSepDist X ≤ transmission X u := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact (minSepDist_le_dist hv.symm).trans (dist_le_transmission u v)

/-- Isometric equivalences preserve `minSepDist`. -/
theorem minSepDist_congr_isometryEquiv {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minSepDist X = minSepDist Y := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have : Subsingleton Y := e.toEquiv.symm.subsingleton; simp
  · have : Nontrivial Y := e.toEquiv.symm.nontrivial
    refine le_antisymm ?_ ?_
    · obtain ⟨u, v, huv, heq⟩ := exists_ne_dist_eq_minSepDist Y
      rw [← heq, ← e.symm.dist_eq u v]
      exact minSepDist_le_dist fun h ↦ huv (e.symm.injective h)
    · obtain ⟨u, v, huv, heq⟩ := exists_ne_dist_eq_minSepDist X
      rw [← heq, ← e.dist_eq u v]
      exact minSepDist_le_dist fun h ↦ huv (e.injective h)

end Implicit

section Explicit

variable (X : Type*) [Fintype X] [PseudoMetricSpace X]

/-- Nonnegativity of `maxTransmission` on a finite pseudometric space. -/
theorem maxTransmission_nonneg : 0 ≤ maxTransmission X := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨u⟩⟩
  · simp
  · exact (transmission_nonneg u).trans (transmission_le_maxTransmission u)

@[simp] theorem maxTransmission_subsingleton [Subsingleton X] : maxTransmission X = 0 := by
  rcases isEmpty_or_nonempty X with h | h
  · simp
  · refine le_antisymm ?_ (maxTransmission_nonneg X)
    rw [maxTransmission_def]; simp only [Finset.univ_nonempty, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun v _ ↦ (transmission_subsingleton v).le

/-- Nonnegativity of `minSepDist` on a finite pseudometric space. -/
theorem minSepDist_nonneg : 0 ≤ minSepDist X := by
  rcases subsingleton_or_nontrivial X with h | h
  · simp
  · obtain ⟨u, v, _, heq⟩ := exists_ne_dist_eq_minSepDist X
    exact heq ▸ dist_nonneg

/-- On a nontrivial finite pseudometric space, `minSepDist X ≤ maxTransmission X`. -/
theorem minSepDist_le_maxTransmission [Nontrivial X] : minSepDist X ≤ maxTransmission X := by
  obtain ⟨u⟩ := (inferInstance : Nonempty X)
  exact (minSepDist_le_transmission u).trans (transmission_le_maxTransmission u)

end Explicit

end PseudoMetricInvariants

section MetricInvariants

/-- On a nontrivial finite metric space, every point has strictly positive transmission. -/
theorem transmission_pos {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] (u : X) :
    0 < transmission X u := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact lt_of_lt_of_le (dist_pos.mpr hv.symm) (dist_le_transmission u v)

/-- On a nontrivial finite metric space, `0 < maxTransmission X`. -/
theorem maxTransmission_pos (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    0 < maxTransmission X := by
  obtain ⟨u⟩ := (inferInstance : Nonempty X)
  exact (transmission_pos u).trans_le (transmission_le_maxTransmission u)

/-- On a nontrivial finite metric space, `0 < minSepDist X`. -/
theorem minSepDist_pos (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    0 < minSepDist X := by
  obtain ⟨u, v, huv, heq⟩ := exists_ne_dist_eq_minSepDist X
  exact heq ▸ dist_pos.mpr huv

end MetricInvariants

/-! ### 2. Distance, Transmission, Distance Laplacian, and Normalized Distance Laplacian Matrices -/

section DistMatrix

/-- Diagonal entries of `distMatrix X` vanish on any pseudometric space. -/
theorem distMatrix_self {X : Type*} [PseudoMetricSpace X] (u : X) :
    distMatrix X u u = 0 := by simp

/-- Hermiticity of `distMatrix X` on any pseudometric space. -/
theorem isHermitian_distMatrix (X : Type*) [PseudoMetricSpace X] : (distMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_distMatrix X).eq]

/-- Isometric equivalences conjugate `distMatrix X` to `distMatrix Y`. -/
theorem reindex_distMatrix_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : (distMatrix X).reindex e.toEquiv e.toEquiv = distMatrix Y := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, distMatrix_apply]
  exact e.symm.dist_eq u v

end DistMatrix

section ScalingAndLaplacianDefs

variable (X : Type*) [Fintype X] [DecidableEq X] [Dist X]

/-- The diagonal *transmission matrix* `T(X) = diag(t_X(u))_{u ∈ X}`. -/
noncomputable def transmissionMatrix : Matrix X X ℝ :=
  Matrix.diagonal (transmission X)

theorem transmissionMatrix_def : transmissionMatrix X = Matrix.diagonal (transmission X) := rfl

@[simp, grind =] theorem transmissionMatrix_apply_self (u : X) :
    transmissionMatrix X u u = transmission X u := by simp [transmissionMatrix_def]

@[simp, grind =] theorem transmissionMatrix_apply_of_ne {u v : X} (h : u ≠ v) :
    transmissionMatrix X u v = 0 := by simp [transmissionMatrix_def, h]

@[simp, grind =] theorem transmissionMatrix_mulVec_apply (x : X → ℝ) (u : X) :
    (transmissionMatrix X *ᵥ x) u = transmission X u * x u := by
  rw [transmissionMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `transmissionMatrix X`. -/
theorem isSymm_transmissionMatrix : (transmissionMatrix X).IsSymm :=
  Matrix.diagonal_transpose _

/-- Hermiticity of `transmissionMatrix X`. -/
theorem isHermitian_transmissionMatrix : (transmissionMatrix X).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

/-- The diagonal square-root transmission matrix `T(X)^{1/2} = diag(√t_X(u))_{u ∈ X}`. -/
noncomputable def sqrtTransmissionMatrix : Matrix X X ℝ :=
  Matrix.diagonal fun u ↦ Real.sqrt (transmission X u)

theorem sqrtTransmissionMatrix_def :
    sqrtTransmissionMatrix X = Matrix.diagonal fun u ↦ Real.sqrt (transmission X u) := rfl

@[simp, grind =] theorem sqrtTransmissionMatrix_apply_self (u : X) :
    sqrtTransmissionMatrix X u u = Real.sqrt (transmission X u) := by
  simp [sqrtTransmissionMatrix_def]

@[simp, grind =] theorem sqrtTransmissionMatrix_apply_of_ne {u v : X} (h : u ≠ v) :
    sqrtTransmissionMatrix X u v = 0 := by simp [sqrtTransmissionMatrix_def, h]

@[simp, grind =] theorem sqrtTransmissionMatrix_mulVec_apply (x : X → ℝ) (u : X) :
    (sqrtTransmissionMatrix X *ᵥ x) u = Real.sqrt (transmission X u) * x u := by
  rw [sqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `sqrtTransmissionMatrix X`. -/
theorem isSymm_sqrtTransmissionMatrix : (sqrtTransmissionMatrix X).IsSymm :=
  Matrix.diagonal_transpose _

/-- Hermiticity of `sqrtTransmissionMatrix X`. -/
theorem isHermitian_sqrtTransmissionMatrix : (sqrtTransmissionMatrix X).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

/-- The Moore–Penrose inverse square-root transmission matrix `T(X)^{-1/2}`. -/
noncomputable def invSqrtTransmissionMatrix : Matrix X X ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (transmission X u))⁻¹

theorem invSqrtTransmissionMatrix_def :
    invSqrtTransmissionMatrix X = Matrix.diagonal fun u ↦ (Real.sqrt (transmission X u))⁻¹ := rfl

@[simp, grind =] theorem invSqrtTransmissionMatrix_apply_self (u : X) :
    invSqrtTransmissionMatrix X u u = (Real.sqrt (transmission X u))⁻¹ := by
  simp [invSqrtTransmissionMatrix_def]

@[simp, grind =] theorem invSqrtTransmissionMatrix_apply_of_ne {u v : X} (h : u ≠ v) :
    invSqrtTransmissionMatrix X u v = 0 := by simp [invSqrtTransmissionMatrix_def, h]

@[simp, grind =] theorem invSqrtTransmissionMatrix_mulVec_apply (x : X → ℝ) (u : X) :
    (invSqrtTransmissionMatrix X *ᵥ x) u = (Real.sqrt (transmission X u))⁻¹ * x u := by
  rw [invSqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

/-- Symmetry of `invSqrtTransmissionMatrix X`. -/
theorem isSymm_invSqrtTransmissionMatrix : (invSqrtTransmissionMatrix X).IsSymm :=
  Matrix.diagonal_transpose _

/-- Hermiticity of `invSqrtTransmissionMatrix X`. -/
theorem isHermitian_invSqrtTransmissionMatrix : (invSqrtTransmissionMatrix X).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

/-- The *normalized distance Laplacian matrix* `𝓓^𝓛(X)` with the Moore–Penrose convention at
zero-transmission points. -/
noncomputable def normDistLapMatrix : Matrix X X ℝ :=
  Matrix.of fun u v ↦
    if u = v then (if transmission X u = 0 then 0 else 1)
    else -dist u v / Real.sqrt (transmission X u * transmission X v)

theorem normDistLapMatrix_def :
    normDistLapMatrix X = Matrix.of fun u v ↦
      if u = v then (if transmission X u = 0 then 0 else 1)
      else -dist u v / Real.sqrt (transmission X u * transmission X v) := rfl

@[simp, grind =] theorem normDistLapMatrix_apply_self (u : X) :
    normDistLapMatrix X u u = if transmission X u = 0 then 0 else 1 := by
  simp [normDistLapMatrix_def]

@[simp, grind =] theorem normDistLapMatrix_apply_of_ne {u v : X} (h : u ≠ v) :
    normDistLapMatrix X u v = -dist u v / Real.sqrt (transmission X u * transmission X v) := by
  simp [normDistLapMatrix_def, h]

/-- The trace of `normDistLapMatrix X` counts points with nonzero transmission. -/
theorem trace_normDistLapMatrix :
    (normDistLapMatrix X).trace = ∑ u : X, if transmission X u = 0 then (0 : ℝ) else 1 := by
  simp [Matrix.trace]

end ScalingAndLaplacianDefs

section PseudoMetricMatrices

section Explicit

variable (X : Type*) [Fintype X] [DecidableEq X] [PseudoMetricSpace X]

/-- The *distance Laplacian matrix* `D^L(X) = T(X) - 𝓓(X)`. -/
noncomputable def distLapMatrix : Matrix X X ℝ :=
  transmissionMatrix X - distMatrix X

theorem distLapMatrix_def : distLapMatrix X = transmissionMatrix X - distMatrix X := rfl

@[simp, grind =] theorem distLapMatrix_apply_of_ne {u v : X} (h : u ≠ v) :
    distLapMatrix X u v = -dist u v := by
  simp [distLapMatrix_def, h]

/-- `T(X)^{1/2} * T(X)^{-1/2}` projects onto positive-transmission points. -/
theorem sqrtTransmissionMatrix_mul_invSqrtTransmissionMatrix :
    sqrtTransmissionMatrix X * invSqrtTransmissionMatrix X =
      Matrix.diagonal fun u ↦ if transmission X u = 0 then (0 : ℝ) else 1 := by
  rw [sqrtTransmissionMatrix_def, invSqrtTransmissionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext u
  by_cases hu : transmission X u = 0
  · simp [hu]
  · have hpos : 0 < transmission X u := lt_of_le_of_ne (transmission_nonneg u) (Ne.symm hu)
    simp [hu, (Real.sqrt_pos.mpr hpos).ne']

/-- `T(X)^{-1/2} * T(X)^{1/2}` projects onto positive-transmission points. -/
theorem invSqrtTransmissionMatrix_mul_sqrtTransmissionMatrix :
    invSqrtTransmissionMatrix X * sqrtTransmissionMatrix X =
      Matrix.diagonal fun u ↦ if transmission X u = 0 then (0 : ℝ) else 1 := by
  rw [invSqrtTransmissionMatrix_def, sqrtTransmissionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext u
  by_cases hu : transmission X u = 0
  · simp [hu]
  · have hpos : 0 < transmission X u := lt_of_le_of_ne (transmission_nonneg u) (Ne.symm hu)
    simp [hu, (Real.sqrt_pos.mpr hpos).ne']

@[simp, grind =] theorem distLapMatrix_apply_self (u : X) :
    distLapMatrix X u u = transmission X u := by simp [distLapMatrix_def]

/-- Symmetry of `distLapMatrix X` on any finite pseudometric space. -/
theorem isSymm_distLapMatrix : (distLapMatrix X).IsSymm := by
  rw [distLapMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, (isSymm_transmissionMatrix X).eq,
    (isSymm_distMatrix X).eq]

/-- Hermiticity of `distLapMatrix X` on any finite pseudometric space. -/
theorem isHermitian_distLapMatrix : (distLapMatrix X).IsHermitian :=
  (isHermitian_transmissionMatrix X).sub (isHermitian_distMatrix X)

/-- Symmetry of `normDistLapMatrix X` on any finite pseudometric space. -/
theorem isSymm_normDistLapMatrix : (normDistLapMatrix X).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [normDistLapMatrix_apply_of_ne X (Ne.symm huv), normDistLapMatrix_apply_of_ne X huv,
      dist_comm v u, mul_comm]

/-- Hermiticity of `normDistLapMatrix X` on any finite pseudometric space. -/
theorem isHermitian_normDistLapMatrix : (normDistLapMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_normDistLapMatrix X).eq]

end Explicit

section Implicit

variable {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]

private lemma reindex_diagonal_transmission {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (f : ℝ → ℝ) :
    (Matrix.diagonal fun u ↦ f (transmission X u)).reindex e.toEquiv e.toEquiv =
      Matrix.diagonal fun v ↦ f (transmission Y v) := by
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    have h := transmission_congr_isometryEquiv e (e.symm u); rw [e.apply_symm_apply] at h
    simp only [↓reduceIte]; exact congrArg f h.symm
  · simp [huv]

/-- Isometric equivalences conjugate `transmissionMatrix X` to `transmissionMatrix Y`. -/
theorem reindex_transmissionMatrix_isometryEquiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (transmissionMatrix X).reindex e.toEquiv e.toEquiv = transmissionMatrix Y :=
  reindex_diagonal_transmission e id

/-- Isometric equivalences conjugate `sqrtTransmissionMatrix X` to `sqrtTransmissionMatrix Y`. -/
theorem reindex_sqrtTransmissionMatrix_isometryEquiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (sqrtTransmissionMatrix X).reindex e.toEquiv e.toEquiv = sqrtTransmissionMatrix Y :=
  reindex_diagonal_transmission e Real.sqrt

/-- Isometric equivalences conjugate `invSqrtTransmissionMatrix X` to
`invSqrtTransmissionMatrix Y`. -/
theorem reindex_invSqrtTransmissionMatrix_isometryEquiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (invSqrtTransmissionMatrix X).reindex e.toEquiv e.toEquiv = invSqrtTransmissionMatrix Y :=
  reindex_diagonal_transmission e fun t ↦ (Real.sqrt t)⁻¹

/-- Isometric equivalences conjugate `distLapMatrix X` to `distLapMatrix Y`. -/
theorem reindex_distLapMatrix_isometryEquiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (distLapMatrix X).reindex e.toEquiv e.toEquiv = distLapMatrix Y := by
  ext u v
  simpa only [distLapMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
    using congrArg₂ (· - ·)
      (congrFun (congrFun (reindex_transmissionMatrix_isometryEquiv e) u) v)
      (congrFun (congrFun (reindex_distMatrix_isometryEquiv e) u) v)

/-- Coordinate action of `distLapMatrix X` as a difference sum. -/
theorem distLapMatrix_mulVec_apply (x : X → ℝ) (v : X) :
    (distLapMatrix X *ᵥ x) v = ∑ u : X, dist u v * (x v - x u) := by
  rw [distLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, transmissionMatrix_mulVec_apply,
    transmission_def, Finset.sum_mul, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [distMatrix_apply, dist_comm v u, mul_sub]

/-- Division-free sum-of-squares identity `2 * (x ⬝ᵥ D^L(X) *ᵥ x) = ∑ u, v, d(u,v)(x_u - x_v)²`. -/
theorem two_mul_dotProduct_distLapMatrix_mulVec (x : X → ℝ) :
    2 * dotProduct x (distLapMatrix X *ᵥ x) =
      ∑ u : X, ∑ v : X, dist u v * (x u - x v) ^ 2 := by
  have hdot : dotProduct x (distLapMatrix X *ᵥ x) =
      ∑ v : X, ∑ u : X, dist u v * (x v * (x v - x u)) := by
    simp only [dotProduct, distLapMatrix_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [two_mul, hdot]; conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm v u]; ring

/-- Half-sum quadratic-form identity for `distLapMatrix X`. -/
theorem dotProduct_distLapMatrix_mulVec_eq_half_sum (x : X → ℝ) :
    dotProduct x (distLapMatrix X *ᵥ x) =
      2⁻¹ * ∑ u : X, ∑ v : X, dist u v * (x u - x v) ^ 2 := by
  rw [← two_mul_dotProduct_distLapMatrix_mulVec x, ← mul_assoc, inv_mul_cancel₀ two_ne_zero,
    one_mul]

/-- Nonnegativity of the quadratic form of `distLapMatrix X`. -/
theorem dotProduct_distLapMatrix_mulVec_nonneg (x : X → ℝ) :
    0 ≤ dotProduct x (distLapMatrix X *ᵥ x) := by
  rw [dotProduct_distLapMatrix_mulVec_eq_half_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg dist_nonneg (sq_nonneg _))

/-- Off-diagonal entries of `normDistLapMatrix X` factored via `√t_X(u) * √t_X(v)`. -/
theorem normDistLapMatrix_apply_of_ne_eq_div_mul {u v : X} (h : u ≠ v) :
    normDistLapMatrix X u v =
      -dist u v / (Real.sqrt (transmission X u) * Real.sqrt (transmission X v)) := by
  rw [normDistLapMatrix_apply_of_ne X h, Real.sqrt_mul (transmission_nonneg u)]

/-- Isometric equivalences conjugate `normDistLapMatrix X` to `normDistLapMatrix Y`. -/
theorem reindex_normDistLapMatrix_isometryEquiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (normDistLapMatrix X).reindex e.toEquiv e.toEquiv = normDistLapMatrix Y := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hu : transmission Y u = transmission X (e.symm u) := by
    have h := transmission_congr_isometryEquiv e (e.symm u); rwa [e.apply_symm_apply] at h
  have hv : transmission Y v = transmission X (e.symm v) := by
    have h := transmission_congr_isometryEquiv e (e.symm v); rwa [e.apply_symm_apply] at h
  change normDistLapMatrix X (e.symm u) (e.symm v) = normDistLapMatrix Y u v
  by_cases huv : u = v
  · subst huv; rw [normDistLapMatrix_apply_self, normDistLapMatrix_apply_self, hu]
  · have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    rw [normDistLapMatrix_apply_of_ne X huv', normDistLapMatrix_apply_of_ne Y huv, hu, hv,
      e.symm.dist_eq u v]

end Implicit

section Factorizations

variable (X : Type*) [Fintype X] [DecidableEq X] [PseudoMetricSpace X]

/-- Positive semidefiniteness of `distLapMatrix X`. -/
theorem posSemidef_distLapMatrix : (distLapMatrix X).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_distLapMatrix X) fun x ↦ by
    rw [star_trivial]; exact dotProduct_distLapMatrix_mulVec_nonneg x

/-- Unconditional congruence factorization `𝓓^𝓛(X) = T(X)^{-1/2} D^L(X) T(X)^{-1/2}`. -/
theorem normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul :
    normDistLapMatrix X =
      invSqrtTransmissionMatrix X * distLapMatrix X * invSqrtTransmissionMatrix X := by
  ext u v; rw [invSqrtTransmissionMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; rw [normDistLapMatrix_apply_self, distLapMatrix_apply_self]
    by_cases htr : transmission X u = 0
    · simp [htr]
    · have hpos : 0 < transmission X u := lt_of_le_of_ne (transmission_nonneg u) (Ne.symm htr)
      have hsq := Real.mul_self_sqrt hpos.le
      simp only [htr, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith
  · rw [normDistLapMatrix_apply_of_ne_eq_div_mul huv, distLapMatrix_apply_of_ne X huv]; ring

/-- Unconditional inverse congruence `T(X)^{1/2} 𝓓^𝓛(X) T(X)^{1/2} = D^L(X)`. -/
theorem sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap :
    sqrtTransmissionMatrix X * normDistLapMatrix X * sqrtTransmissionMatrix X =
      distLapMatrix X := by
  ext u v; rw [sqrtTransmissionMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; rw [normDistLapMatrix_apply_self, distLapMatrix_apply_self]
    by_cases htr : transmission X u = 0
    · simp [htr]
    · simp only [htr, ↓reduceIte, mul_one]; exact Real.mul_self_sqrt (transmission_nonneg u)
  · rw [normDistLapMatrix_apply_of_ne_eq_div_mul huv, distLapMatrix_apply_of_ne X huv]
    by_cases htr : transmission X u = 0 ∨ transmission X v = 0
    · rcases htr with h0 | h0 <;> simp [h0, dist_eq_zero_of_transmission_eq_zero]
    · push Not at htr
      have hu := (Real.sqrt_pos.mpr (lt_of_le_of_ne (transmission_nonneg u) (Ne.symm htr.1))).ne'
      have hv := (Real.sqrt_pos.mpr (lt_of_le_of_ne (transmission_nonneg v) (Ne.symm htr.2))).ne'
      field_simp [hu, hv]

/-- The vector `u ↦ √t_X(u)` always lies in the kernel of `normDistLapMatrix X`. -/
theorem normDistLapMatrix_mulVec_sqrtTransmission_eq_zero :
    normDistLapMatrix X *ᵥ (fun u ↦ Real.sqrt (transmission X u)) = 0 := by
  let c : X → ℝ := fun u ↦ if transmission X u = 0 then 0 else 1
  have hinv : invSqrtTransmissionMatrix X *ᵥ (fun u ↦ Real.sqrt (transmission X u)) = c := by
    ext u; rw [invSqrtTransmissionMatrix_mulVec_apply]
    by_cases hu : transmission X u = 0
    · simp [c, hu]
    · have hpos : 0 < transmission X u := lt_of_le_of_ne (transmission_nonneg u) (Ne.symm hu)
      simp [c, hu, (Real.sqrt_pos.mpr hpos).ne']
  have hlap : distLapMatrix X *ᵥ c = 0 := by
    ext v; rw [distLapMatrix_mulVec_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases htr : transmission X u = 0 ∨ transmission X v = 0
    · simp [dist_eq_zero_of_transmission_eq_zero htr]
    · push Not at htr; simp [c, htr.1, htr.2]
  rw [normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, hlap, Matrix.mulVec_zero]

end Factorizations

section NormQuad

variable {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]

/-- Change-of-variables identity `(T(X)^{1/2} y)ᵀ 𝓓^𝓛(X) (T(X)^{1/2} y) = yᵀ D^L(X) y`. -/
theorem dotProduct_normDistLapMatrix_mulVec_sqrtTransmission (y : X → ℝ) :
    dotProduct (sqrtTransmissionMatrix X *ᵥ y)
        (normDistLapMatrix X *ᵥ (sqrtTransmissionMatrix X *ᵥ y)) =
      dotProduct y (distLapMatrix X *ᵥ y) := by
  calc dotProduct (sqrtTransmissionMatrix X *ᵥ y)
          (normDistLapMatrix X *ᵥ (sqrtTransmissionMatrix X *ᵥ y))
      = dotProduct (y ᵥ* sqrtTransmissionMatrix X)
          (normDistLapMatrix X *ᵥ (sqrtTransmissionMatrix X *ᵥ y)) := by
        rw [← Matrix.vecMul_transpose, (isSymm_sqrtTransmissionMatrix X).eq]
    _ = dotProduct y (sqrtTransmissionMatrix X *ᵥ
          (normDistLapMatrix X *ᵥ (sqrtTransmissionMatrix X *ᵥ y))) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct y (distLapMatrix X *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          sqrtTransmission_mul_normDistLap_mul_sqrtTransmission_eq_distLap]

/-- Half-sum quadratic-form identity for `normDistLapMatrix X`. -/
theorem dotProduct_normDistLapMatrix_mulVec_eq_half_sum (x : X → ℝ) :
    dotProduct x (normDistLapMatrix X *ᵥ x) =
      2⁻¹ * ∑ u : X, ∑ v : X, dist u v *
        (x u / Real.sqrt (transmission X u) - x v / Real.sqrt (transmission X v)) ^ 2 := by
  have hquad : dotProduct x (normDistLapMatrix X *ᵥ x) =
      dotProduct (invSqrtTransmissionMatrix X *ᵥ x)
        (distLapMatrix X *ᵥ (invSqrtTransmissionMatrix X *ᵥ x)) := by
    calc dotProduct x (normDistLapMatrix X *ᵥ x)
        = dotProduct x (invSqrtTransmissionMatrix X *ᵥ
            (distLapMatrix X *ᵥ (invSqrtTransmissionMatrix X *ᵥ x))) := by
          rw [normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* invSqrtTransmissionMatrix X)
            (distLapMatrix X *ᵥ (invSqrtTransmissionMatrix X *ᵥ x)) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (invSqrtTransmissionMatrix X *ᵥ x)
            (distLapMatrix X *ᵥ (invSqrtTransmissionMatrix X *ᵥ x)) := by
          rw [← Matrix.mulVec_transpose, (isSymm_invSqrtTransmissionMatrix X).eq]
  rw [hquad, dotProduct_distLapMatrix_mulVec_eq_half_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [invSqrtTransmissionMatrix_mulVec_apply, div_eq_inv_mul]

/-- Nonnegativity of the quadratic form of `normDistLapMatrix X`. -/
theorem dotProduct_normDistLapMatrix_mulVec_nonneg (x : X → ℝ) :
    0 ≤ dotProduct x (normDistLapMatrix X *ᵥ x) := by
  rw [dotProduct_normDistLapMatrix_mulVec_eq_half_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg dist_nonneg (sq_nonneg _))

/-- Universal Rayleigh upper bound `xᵀ 𝓓^𝓛(X) x ≤ 2 (xᵀ x)`. -/
theorem dotProduct_normDistLapMatrix_mulVec_le_two_mul (x : X → ℝ) :
    dotProduct x (normDistLapMatrix X *ᵥ x) ≤ 2 * dotProduct x x := by
  rw [dotProduct_normDistLapMatrix_mulVec_eq_half_sum]
  let f : X → ℝ := fun u ↦ x u / Real.sqrt (transmission X u)
  have hterm : ∑ u : X, ∑ v : X, dist u v * (f u - f v) ^ 2 ≤
      ∑ u : X, ∑ v : X, dist u v * (2 * f u ^ 2 + 2 * f v ^ 2) :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f u + f v)]) dist_nonneg
  have hsymm : ∑ u : X, ∑ v : X, dist u v * f v ^ 2 =
      ∑ u : X, ∑ v : X, dist u v * f u ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [dist_comm]
  have hadd : ∑ u : X, ∑ v : X, dist u v * (2 * f u ^ 2 + 2 * f v ^ 2) =
      4 * ∑ u : X, ∑ v : X, dist u v * f u ^ 2 := by
    have hsep : ∑ u : X, ∑ v : X, dist u v * (2 * f u ^ 2 + 2 * f v ^ 2) =
        2 * ∑ u : X, ∑ v : X, dist u v * f u ^ 2 +
          2 * ∑ u : X, ∑ v : X, dist u v * f v ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsingle : ∑ u : X, ∑ v : X, dist u v * f u ^ 2 ≤ dotProduct x x := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← transmission_def]
    by_cases htr : transmission X u = 0
    · simp [htr, mul_self_nonneg]
    · have hpos : 0 < transmission X u := lt_of_le_of_ne (transmission_nonneg u) (Ne.symm htr)
      simp only [f]
      rw [sq, div_mul_div_comm, Real.mul_self_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
  linarith [mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

end NormQuad

/-- Positive semidefiniteness of `normDistLapMatrix X`. -/
theorem posSemidef_normDistLapMatrix (X : Type*) [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] : (normDistLapMatrix X).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_normDistLapMatrix X) fun x ↦ by
    rw [star_trivial]; exact dotProduct_normDistLapMatrix_mulVec_nonneg x

end PseudoMetricMatrices

section MetricKernel

/-- On any finite metric space `X`, `x ⬝ᵥ D^L(X) *ᵥ x = 0` iff `x` is a constant vector. -/
theorem dotProduct_distLapMatrix_mulVec_eq_zero_iff_const {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] (x : X → ℝ) :
    dotProduct x (distLapMatrix X *ᵥ x) = 0 ↔ ∃ c : ℝ, ∀ u : X, x u = c := by
  rw [dotProduct_distLapMatrix_mulVec_eq_half_sum, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ Or.inr (Finset.sum_eq_zero fun u _ ↦
    Finset.sum_eq_zero fun v _ ↦ by simp [hc u, hc v])⟩
  have hsum := h.resolve_left (by norm_num)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨u₀⟩⟩
  · exact ⟨0, fun u ↦ isEmptyElim u⟩
  · refine ⟨x u₀, fun u ↦ ?_⟩
    by_cases hu : u = u₀
    · subst hu; rfl
    · have hu_sum := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        Finset.sum_nonneg fun z _ ↦ mul_nonneg dist_nonneg (sq_nonneg _)).mp hsum u
        (Finset.mem_univ u)
      have huv := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg dist_nonneg (sq_nonneg _)).mp hu_sum u₀ (Finset.mem_univ u₀)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp huv).resolve_left (dist_pos.mpr hu).ne'))

/-- On a nontrivial finite metric space, the kernel of `normDistLapMatrix X` is spanned by
`u ↦ √t_X(u)`. -/
theorem normDistLapMatrix_mulVec_eq_zero_iff {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] [Nontrivial X] (x : X → ℝ) :
    normDistLapMatrix X *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • fun u ↦ Real.sqrt (transmission X u) := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ by
    rw [hc, Matrix.mulVec_smul, normDistLapMatrix_mulVec_sqrtTransmission_eq_zero, smul_zero]⟩
  have hzero : dotProduct x (normDistLapMatrix X *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  have hquad : dotProduct (invSqrtTransmissionMatrix X *ᵥ x)
      (distLapMatrix X *ᵥ (invSqrtTransmissionMatrix X *ᵥ x)) = 0 := by
    rw [dotProduct_distLapMatrix_mulVec_eq_half_sum]
    simpa only [dotProduct_normDistLapMatrix_mulVec_eq_half_sum,
      invSqrtTransmissionMatrix_mulVec_apply, div_eq_inv_mul] using hzero
  obtain ⟨c, hc⟩ := (dotProduct_distLapMatrix_mulVec_eq_zero_iff_const _).mp hquad
  refine ⟨c, funext fun u ↦ ?_⟩
  have hu_pos : 0 < Real.sqrt (transmission X u) := Real.sqrt_pos.mpr (transmission_pos u)
  have hcu := hc u
  rw [invSqrtTransmissionMatrix_mulVec_apply] at hcu
  rw [Pi.smul_apply, smul_eq_mul, ← hcu, mul_comm _ (Real.sqrt (transmission X u)), ← mul_assoc,
    mul_inv_cancel₀ hu_pos.ne', one_mul]

end MetricKernel

/-! ### 3. Ascending Eigenvalues and Normalized Distance Laplacian Spectral Gap -/

section Spectrum

private lemma eigenvaluesInc_normDistLapMatrix_congr_decEq {X : Type*} [Fintype X]
    [PseudoMetricSpace X] (d₁ d₂ : DecidableEq X) :
    @Matrix.IsHermitian.eigenvaluesInc ℝ X _ _ d₁ (@normDistLapMatrix X _ d₁ _)
        (@isHermitian_normDistLapMatrix X _ d₁ _) =
      @Matrix.IsHermitian.eigenvaluesInc ℝ X _ _ d₂ (@normDistLapMatrix X _ d₂ _)
        (@isHermitian_normDistLapMatrix X _ d₂ _) := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

/-- The `i`-th ascending eigenvalue `∂_i(X)` of `normDistLapMatrix X` on a finite pseudometric
space `X`. -/
noncomputable def normDistLapEigenvalue (X : Type*) [Fintype X] [PseudoMetricSpace X]
    (i : Fin (Fintype.card X)) : ℝ := by
  classical exact (isHermitian_normDistLapMatrix X).eigenvaluesInc i

theorem normDistLapEigenvalue_def (X : Type*) [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (i : Fin (Fintype.card X)) :
    normDistLapEigenvalue X i = (isHermitian_normDistLapMatrix X).eigenvaluesInc i := by
  unfold normDistLapEigenvalue
  exact congrFun (eigenvaluesInc_normDistLapMatrix_congr_decEq _ _) i

/-- Ascending monotonicity of `normDistLapEigenvalue X`. -/
theorem normDistLapEigenvalue_mono (X : Type*) [Fintype X] [PseudoMetricSpace X] :
    Monotone (normDistLapEigenvalue X) := by
  classical
  intro i j hij; rw [normDistLapEigenvalue_def, normDistLapEigenvalue_def]
  exact (isHermitian_normDistLapMatrix X).eigenvaluesInc_mono hij

/-- Every normalized distance Laplacian eigenvalue is nonnegative. -/
theorem normDistLapEigenvalue_nonneg (X : Type*) [Fintype X] [PseudoMetricSpace X]
    (i : Fin (Fintype.card X)) : 0 ≤ normDistLapEigenvalue X i := by
  classical
  rw [normDistLapEigenvalue_def]
  exact (posSemidef_normDistLapMatrix X).eigenvaluesInc_nonneg i

/-- Every normalized distance Laplacian eigenvalue is at most `2`. -/
theorem normDistLapEigenvalue_le_two (X : Type*) [Fintype X] [PseudoMetricSpace X]
    (i : Fin (Fintype.card X)) : normDistLapEigenvalue X i ≤ 2 := by
  classical
  rw [normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  let j : X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X)) i.rev
  let b := (isHermitian_normDistLapMatrix X).eigenvectorBasis
  have hre : (isHermitian_normDistLapMatrix X).eigenvalues₀ i.rev =
      dotProduct (⇑(b j)) (normDistLapMatrix X *ᵥ ⇑(b j)) := by
    have heq := (isHermitian_normDistLapMatrix X).eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [← (isHermitian_normDistLapMatrix X).eigenvalues_apply_equivOfCardEq i.rev]; exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  rw [hre]
  exact (dotProduct_normDistLapMatrix_mulVec_le_two_mul _).trans_eq (by rw [hnorm, mul_one])

/-- On any nonempty finite pseudometric space `X`, the smallest eigenvalue `∂_1(X)` is `0`. -/
theorem normDistLapEigenvalue_zero (X : Type*) [Fintype X] [PseudoMetricSpace X] [Nonempty X] :
    normDistLapEigenvalue X ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  refine le_antisymm ?_ (normDistLapEigenvalue_nonneg X _)
  rw [normDistLapEigenvalue_def]
  by_cases htr : ∃ u₀ : X, transmission X u₀ ≠ 0
  · obtain ⟨u₀, hu₀⟩ := htr
    have hpos : 0 < transmission X u₀ := lt_of_le_of_ne (transmission_nonneg u₀) (Ne.symm hu₀)
    have hx : (fun u ↦ Real.sqrt (transmission X u)) ≠ 0 := fun h0 ↦
      (Real.sqrt_pos.mpr hpos).ne' (congrFun h0 u₀)
    have hray : Matrix.rayleighQuotient (normDistLapMatrix X)
        (fun u ↦ Real.sqrt (transmission X u)) = 0 := by
      rw [Matrix.rayleighQuotient_def, normDistLapMatrix_mulVec_sqrtTransmission_eq_zero,
        dotProduct_zero, zero_div]
    exact hray ▸ (isHermitian_normDistLapMatrix X).eigenvaluesInc_zero_le_rayleighQuotient hx
  · push Not at htr
    have hmat0 : normDistLapMatrix X = 0 := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [htr u]
      · simp [normDistLapMatrix_apply_of_ne X huv, htr u]
    have hx : (fun _ : X ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have hx0 := congrFun h0 ‹Nonempty X›.some; norm_num at hx0
    have hray : Matrix.rayleighQuotient (normDistLapMatrix X) (fun _ ↦ 1) = 0 := by
      rw [Matrix.rayleighQuotient_def, hmat0, Matrix.zero_mulVec, dotProduct_zero, zero_div]
    exact hray ▸ (isHermitian_normDistLapMatrix X).eigenvaluesInc_zero_le_rayleighQuotient hx

/-- Isometric-equivalence invariance of `normDistLapEigenvalue`. -/
theorem normDistLapEigenvalue_congr_isometryEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (i : Fin (Fintype.card Y)) :
    normDistLapEigenvalue Y i =
      normDistLapEigenvalue X (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  classical
  rw [normDistLapEigenvalue_def, normDistLapEigenvalue_def,
    Matrix.IsHermitian.eigenvaluesInc_congr (reindex_normDistLapMatrix_isometryEquiv e).symm
      (isHermitian_normDistLapMatrix Y) ((isHermitian_normDistLapMatrix X).reindex e.toEquiv)]
  exact (isHermitian_normDistLapMatrix X).eigenvaluesInc_reindex e.toEquiv i

/-- Trace identity: the sum of eigenvalues of `normDistLapMatrix X` counts points of nonzero
transmission. -/
theorem sum_normDistLapEigenvalue_eq_trace (X : Type*) [Fintype X] [PseudoMetricSpace X] :
    ∑ i : Fin (Fintype.card X), normDistLapEigenvalue X i =
      ∑ u : X, if transmission X u = 0 then (0 : ℝ) else 1 := by
  classical
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h1 : ∑ i : Fin (Fintype.card X), normDistLapEigenvalue X i =
      ∑ i : Fin (Fintype.card X), (isHermitian_normDistLapMatrix X).eigenvalues₀ i := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [normDistLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def, Fin.revPerm_apply,
      Fin.rev_rev]
  have h2 : ∑ i : Fin (Fintype.card X), (isHermitian_normDistLapMatrix X).eigenvalues₀ i =
      ∑ u : X, (isHermitian_normDistLapMatrix X).eigenvalues u :=
    Fintype.sum_equiv e _ _ fun i ↦
      ((isHermitian_normDistLapMatrix X).eigenvalues_apply_equivOfCardEq i).symm
  have htr := (isHermitian_normDistLapMatrix X).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [h1, h2, ← htr, trace_normDistLapMatrix]

/-- The *normalized distance Laplacian spectral gap* `∂_2(X)` (`0` if `|X| ≤ 1`). -/
noncomputable def normDistLapSpectralGap (X : Type*) [Fintype X] [PseudoMetricSpace X] : ℝ :=
  if h : 2 ≤ Fintype.card X then normDistLapEigenvalue X ⟨1, h⟩ else 0

theorem normDistLapSpectralGap_def (X : Type*) [Fintype X] [PseudoMetricSpace X] :
    normDistLapSpectralGap X =
      if h : 2 ≤ Fintype.card X then normDistLapEigenvalue X ⟨1, h⟩ else 0 := rfl

/-- When `2 ≤ Fintype.card X`, `normDistLapSpectralGap X` equals
`normDistLapEigenvalue X ⟨1, h⟩`. -/
theorem normDistLapSpectralGap_eq_eigenvalue_one {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (h : 2 ≤ Fintype.card X) :
    normDistLapSpectralGap X = normDistLapEigenvalue X ⟨1, h⟩ := by
  rw [normDistLapSpectralGap_def]; simp only [h, ↓reduceDIte]

@[simp] theorem normDistLapSpectralGap_subsingleton (X : Type*) [Fintype X] [PseudoMetricSpace X]
    [Subsingleton X] : normDistLapSpectralGap X = 0 := by
  have hnot : ¬ 2 ≤ Fintype.card X := by
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton X›; omega
  rw [normDistLapSpectralGap_def]; simp only [hnot, ↓reduceDIte]

/-- Nonnegativity of `normDistLapSpectralGap X`. -/
theorem normDistLapSpectralGap_nonneg (X : Type*) [Fintype X] [PseudoMetricSpace X] :
    0 ≤ normDistLapSpectralGap X := by
  rw [normDistLapSpectralGap_def]
  split_ifs with h
  · exact normDistLapEigenvalue_nonneg X ⟨1, h⟩
  · exact le_rfl

/-- Upper bound `normDistLapSpectralGap X ≤ 2`. -/
theorem normDistLapSpectralGap_le_two (X : Type*) [Fintype X] [PseudoMetricSpace X] :
    normDistLapSpectralGap X ≤ 2 := by
  rw [normDistLapSpectralGap_def]
  split_ifs with h
  · exact normDistLapEigenvalue_le_two X ⟨1, h⟩
  · norm_num

/-- Isometric-equivalence invariance of `normDistLapSpectralGap`. -/
theorem normDistLapSpectralGap_congr_isometryEquiv {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    normDistLapSpectralGap X = normDistLapSpectralGap Y := by
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e.toEquiv
  by_cases h : 2 ≤ Fintype.card X
  · have hY : 2 ≤ Fintype.card Y := hcard ▸ h
    rw [normDistLapSpectralGap_eq_eigenvalue_one h, normDistLapSpectralGap_eq_eigenvalue_one hY,
      normDistLapEigenvalue_congr_isometryEquiv e]
    rfl
  · have hY : ¬ 2 ≤ Fintype.card Y := hcard ▸ h
    rw [normDistLapSpectralGap_def, normDistLapSpectralGap_def]
    simp only [h, hY, ↓reduceDIte]

/-- On any nontrivial finite metric space `X`, the spectral gap `∂_2(X)` is strictly positive. -/
theorem normDistLapSpectralGap_pos (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    0 < normDistLapSpectralGap X := by
  classical
  have hn : 2 ≤ Fintype.card X := Fintype.one_lt_card
  rw [normDistLapSpectralGap_eq_eigenvalue_one hn]
  refine lt_of_le_of_ne (normDistLapEigenvalue_nonneg X ⟨1, hn⟩) fun h0 ↦ ?_
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normDistLapMatrix X)
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k₀ : Fin (Fintype.card X) := (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card X)).rev
  let k₁ : Fin (Fintype.card X) := (⟨1, hn⟩ : Fin (Fintype.card X)).rev
  have hne : k₀ ≠ k₁ := fun h ↦ by
    have := congrArg Fin.val (Fin.rev_injective h); dsimp at this; omega
  have hker : ∀ i : Fin (Fintype.card X), normDistLapEigenvalue X i = 0 →
      ∃ c : ℝ, (b i.rev).ofLp = c • fun u ↦ Real.sqrt (transmission X u) := by
    intro i hi
    have heig0 : (isHermitian_normDistLapMatrix X).eigenvalues₀ i.rev = 0 := by
      rw [← (isHermitian_normDistLapMatrix X).eigenvaluesInc_def, ← normDistLapEigenvalue_def, hi]
    have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace i.rev
    change (normDistLapMatrix X).toEuclideanLin (b i.rev) =
      (isHermitian_normDistLapMatrix X).eigenvalues₀ i.rev • b i.rev at ha
    rw [heig0, zero_smul] at ha
    have hmul : normDistLapMatrix X *ᵥ (b i.rev).ofLp = 0 := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp ha
    exact (normDistLapMatrix_mulVec_eq_zero_iff _).mp hmul
  obtain ⟨c₀, hc₀⟩ := hker ⟨0, Fintype.card_pos⟩ (normDistLapEigenvalue_zero X)
  obtain ⟨c₁, hc₁⟩ := hker ⟨1, hn⟩ h0.symm
  have horth : ⟪b k₀, b k₁⟫_ℝ = 0 := b.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc₀, hc₁, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_comm c₁, ← mul_assoc] at horth
  have htau_pos : 0 < dotProduct (fun u ↦ Real.sqrt (transmission X u))
      (fun u ↦ Real.sqrt (transmission X u)) := by
    obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
    exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (transmission_pos u₀))
      (Real.sqrt_pos.mpr (transmission_pos u₀))) <|
      Finset.single_le_sum (f := fun u ↦ Real.sqrt (transmission X u) *
        Real.sqrt (transmission X u)) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ u₀)
  rcases mul_eq_zero.mp horth with hc₀_tau | hc₁0
  · have hc₀0 : c₀ = 0 := (mul_eq_zero.mp hc₀_tau).resolve_right htau_pos.ne'
    have hb0 : b k₀ = 0 := WithLp.ofLp_injective 2
      (by change (b k₀).ofLp = 0; rw [hc₀, hc₀0, zero_smul])
    have hnorm := b.orthonormal.1 k₀; rw [hb0, norm_zero] at hnorm; norm_num at hnorm
  · have hb0 : b k₁ = 0 := WithLp.ofLp_injective 2
      (by change (b k₁).ofLp = 0; rw [hc₁, hc₁0, zero_smul])
    have hnorm := b.orthonormal.1 k₁; rw [hb0, norm_zero] at hnorm; norm_num at hnorm

/-- On any nontrivial finite metric space `X`, `normDistLapSpectralGap X` is the least strictly
positive eigenvalue of `normDistLapMatrix X`. -/
theorem isLeast_pos_normDistLapEigenvalue (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    IsLeast {μ : ℝ | (∃ i, normDistLapEigenvalue X i = μ) ∧ 0 < μ}
      (normDistLapSpectralGap X) := by
  have hn : 2 ≤ Fintype.card X := Fintype.one_lt_card
  refine ⟨⟨⟨⟨1, hn⟩, (normDistLapSpectralGap_eq_eigenvalue_one hn).symm⟩,
    normDistLapSpectralGap_pos X⟩, fun μ ⟨⟨i, hi_eq⟩, hpos⟩ ↦ ?_⟩
  rw [← hi_eq] at hpos ⊢
  rw [normDistLapSpectralGap_eq_eigenvalue_one hn]
  have hi_ne : i.val ≠ 0 := fun hi0 ↦ by
    have hi_eq0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rw [hi_eq0, normDistLapEigenvalue_zero X] at hpos
    exact lt_irrefl 0 hpos
  exact normDistLapEigenvalue_mono X (Fin.le_def.mpr (by dsimp; omega))

end Spectrum

/-! ### 4. Concrete Finite-Metric Benchmarks -/

section Benchmarks

private lemma transmission_eq_of_card_eq_two {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (hcard : Fintype.card X = 2) {u v : X} (huv : u ≠ v) :
    transmission X u = dist u v := by
  classical
  have huniv : (Finset.univ : Finset X) = {u, v} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard, Finset.card_pair huv])).symm
  rw [transmission_def, huniv, Finset.sum_pair huv, dist_self, zero_add]

/-- Every `2`-point pseudometric space satisfies `minSepDist X = maxTransmission X`. -/
theorem minSepDist_eq_maxTransmission_of_card_eq_two (X : Type*) [Fintype X]
    [PseudoMetricSpace X] (hcard : Fintype.card X = 2) :
    minSepDist X = maxTransmission X := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hmin⟩ := exists_ne_dist_eq_minSepDist X
  rw [← hmin]
  refine le_antisymm (by rw [← transmission_eq_of_card_eq_two hcard huv]; exact
      transmission_le_maxTransmission u) ?_
  obtain ⟨w, hw⟩ := exists_transmission_eq_maxTransmission X
  rw [← hw]
  classical
  have hmem : w ∈ ({u, v} : Finset X) := by
    have huniv : (Finset.univ : Finset X) = {u, v} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard, Finset.card_pair huv])).symm
    exact huniv ▸ Finset.mem_univ w
  rcases Finset.mem_insert.mp hmem with rfl | hwv
  · rw [transmission_eq_of_card_eq_two hcard huv]
  · rw [Finset.mem_singleton.mp hwv, transmission_eq_of_card_eq_two hcard huv.symm, dist_comm]

/-- Every `2`-point metric space has normalized distance Laplacian spectral gap `2`. -/
theorem normDistLapSpectralGap_of_card_eq_two (X : Type*) [Fintype X] [MetricSpace X]
    (hcard : Fintype.card X = 2) :
    normDistLapSpectralGap X = 2 := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htr := sum_normDistLapEigenvalue_eq_trace X
  have hrhs : (∑ u : X, if transmission X u = 0 then (0 : ℝ) else 1) = 2 := by
    have hne : ∀ u : X, transmission X u ≠ 0 := fun u ↦ (transmission_pos u).ne'
    simp [hne, hcard]
  have hlhs : ∑ i : Fin (Fintype.card X), normDistLapEigenvalue X i =
      normDistLapEigenvalue X ⟨0, by omega⟩ + normDistLapEigenvalue X ⟨1, by omega⟩ := by
    let e : Fin 2 ≃ Fin (Fintype.card X) := finCongr hcard.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    rfl
  rw [hlhs, hrhs, normDistLapEigenvalue_zero X, zero_add] at htr
  rw [normDistLapSpectralGap_eq_eigenvalue_one (by omega), htr]

/-- The collinear `3`-point subset `{0, 1, 2} ⊂ ℝ`. -/
noncomputable def collinearThreeSet : Finset ℝ := {0, 1, 2}

theorem collinearThreeSet_def : collinearThreeSet = ({0, 1, 2} : Finset ℝ) := rfl

@[simp, grind =] theorem card_collinearThreeSet : collinearThreeSet.card = 3 := by
  rw [collinearThreeSet_def]; norm_num

/-- The collinear `3`-point metric subspace `{0, 1, 2} ⊂ ℝ` has cardinality `3`. -/
theorem fintype_card_collinearThreeSet : Fintype.card collinearThreeSet = 3 := by
  simp

private instance instNontrivialCollinearThreeSet : Nontrivial collinearThreeSet :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [fintype_card_collinearThreeSet]; decide)

/-- The collinear `3`-point metric subspace `{0, 1, 2} ⊂ ℝ` has minimum separation `1`. -/
theorem minSepDist_collinearThreeSet : minSepDist collinearThreeSet = 1 := by
  let x₀ : collinearThreeSet := ⟨0, by simp [collinearThreeSet_def]⟩
  let x₁ : collinearThreeSet := ⟨1, by simp [collinearThreeSet_def]⟩
  have hle : minSepDist collinearThreeSet ≤ 1 := by
    have hne : x₀ ≠ x₁ := fun h ↦ by
      have hv := congrArg Subtype.val h; norm_num [x₀, x₁] at hv
    refine (minSepDist_le_dist hne).trans_eq ?_
    change dist (0 : ℝ) 1 = 1
    rw [Real.dist_eq]; norm_num
  refine le_antisymm hle (le_minSepDist_iff.mpr fun u v huv ↦ ?_)
  have hu : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by
    simpa [collinearThreeSet_def] using u.property
  have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by
    simpa [collinearThreeSet_def] using v.property
  have hne : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
  change (1 : ℝ) ≤ dist u.val v.val
  rw [Real.dist_eq]
  rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2 <;>
    simp_all <;> norm_num

/-- The collinear `3`-point metric subspace `{0, 1, 2} ⊂ ℝ` has maximum transmission `3`. -/
theorem maxTransmission_collinearThreeSet : maxTransmission collinearThreeSet = 3 := by
  have htr : ∀ u : collinearThreeSet,
      transmission collinearThreeSet u = |u.val - 0| + |u.val - 1| + |u.val - 2| := fun u ↦ by
    let a : ℝ := u.val
    change transmission collinearThreeSet u = |a - 0| + |a - 1| + |a - 2|
    rw [transmission_def]
    have hdist : ∀ v : collinearThreeSet, dist u v = |a - v.val| := fun v ↦ rfl
    simp_rw [hdist, Finset.sum_coe_sort collinearThreeSet (fun v ↦ |a - v|), collinearThreeSet_def]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    ring
  let x₀ : collinearThreeSet := ⟨0, by simp [collinearThreeSet_def]⟩
  have hx₀ : transmission collinearThreeSet x₀ = 3 := by
    rw [htr x₀]; norm_num [x₀]
  refine le_antisymm ?_ (hx₀ ▸ transmission_le_maxTransmission x₀)
  obtain ⟨u, hu⟩ := exists_transmission_eq_maxTransmission collinearThreeSet
  rw [← hu, htr u]
  have hum : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by
    simpa [collinearThreeSet_def] using u.property
  rcases hum with h | h | h <;> rw [h] <;> norm_num

end Benchmarks

end Metric
