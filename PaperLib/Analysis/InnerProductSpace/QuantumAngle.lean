module

public import PaperLib.Geometry.GeometricStructures.QuadricProjective
public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import Mathlib.Topology.Algebra.Projectivization

import TauCeti.Topology.Algebra.Projectivization

/-!
# Projective Quantum Angle, Fubini–Study Metric, and `α`-Level Sets

On the projectivization `ℙ 𝕜 V` of a normed inner product space `V` over `𝕜` (`RCLike 𝕜`, without
assuming completeness or finite-dimensionality of `V`), every ray admits unit-norm representatives
unique up to unit-norm scalars. This module develops:

1. **Projective overlap, orthogonality, and quantum angle**: `Projectivization.overlap`,
   `Projectivization.IsOrthogonal`, `Projectivization.quantumAngle`, representative formulas,
   endpoint characterizations, trigonometric identities, and chordal-distance bridges.
2. **Fubini–Study metric and quotient continuity**: the three-vector Hermitian addition inequality
   `norm_inner_mul_sub_sqrt_le_norm_inner`, `quantumAngle_triangle`, quotient continuity of
   `overlap` and `quantumAngle`, `isOpen_iff_quantumAngle`, and `QuantumAngle.instMetricSpace`.
3. **Functoriality under linear and conjugate-linear isometries, subspaces, and `ℂ^{n+1}`**:
   invariance under `V →ₗᵢ[𝕜] W`, `V ≃ₗᵢ[𝕜] W`, `V →ₗᵢ⋆[ℂ] W`, `V ≃ₗᵢ⋆[ℂ] W` (via polarization
   `inner_map_starLinearIsometry`), bundled projective equivalences/homeomorphisms, submodule
   inclusions `M.subtypeₗᵢ`, and identification with `TauCeti.ComplexProjectiveSpace` on
   `EuclideanSpace ℂ (Fin (n + 1))`.
4. **Projective `α`-sets, Galois polarity, compactness, and Wigner symmetries**: `alphaSet`,
   `doubleAlphaSet`, polarity closure, closedness and finite-dimensional subspace compactness,
   bijection equivariance, `IsWignerSymmetry`, and witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Projectivization.overlap`, `Projectivization.IsOrthogonal`, `Projectivization.quantumAngle`,
  `Projectivization.chordalDist_eq_sqrt_overlap`,
  `Projectivization.chordalDist_eq_two_mul_sin_quantumAngle_div_two`.
- `Projectivization.norm_inner_mul_sub_sqrt_le_norm_inner`,
  `Projectivization.quantumAngle_triangle`, `Projectivization.continuous_overlap`,
  `Projectivization.continuous_quantumAngle`, `Projectivization.isClosed_setOf_quantumAngle_eq`,
  `Projectivization.isOpen_iff_quantumAngle`, `Projectivization.QuantumAngle.instMetricSpace`,
  `Projectivization.QuantumAngle.dist_eq_quantumAngle`.
- `Projectivization.mapLinearIsometryEquiv`, `Projectivization.mapLinearIsometryHomeomorph`,
  `Projectivization.inner_map_starLinearIsometry`,
  `Projectivization.norm_inner_map_starLinearIsometry`,
  `Projectivization.inner_map_starLinearIsometryEquiv`,
  `Projectivization.norm_inner_map_starLinearIsometryEquiv`,
  `Projectivization.mapStarLinearIsometryEquiv`, `Projectivization.mapStarLinearIsometryHomeomorph`,
  `Projectivization.range_map_subtype`, `Projectivization.isCompact_projectivization`,
  `Projectivization.overlap_homeomorphComplexProjectiveSpace`,
  `Projectivization.quantumAngle_homeomorphComplexProjectiveSpace`.
- `Projectivization.alphaSet`, `Projectivization.doubleAlphaSet`,
  `Projectivization.alphaSet_doubleAlphaSet`, `Projectivization.doubleAlphaSet_doubleAlphaSet`,
  `Projectivization.isClosed_alphaSet`,
  `Projectivization.isCompact_alphaSet_of_subset_projectivization`,
  `Projectivization.image_alphaSet_of_bij`, `Projectivization.image_doubleAlphaSet_of_bij`,
  `Projectivization.IsWignerSymmetry`, `Projectivization.quantumAngle_euclidean_basis_zero_one`,
  `Projectivization.quantumAngle_euclidean_basis_zero_superposition`,
  `Projectivization.alphaSet_pi_div_two_singleton_euclidean_basis_zero`,
  `Projectivization.exists_isOrthogonal_and_not_isOrthogonal_euclidean_two`,
  `Projectivization.exists_isWignerSymmetry_and_not_isWignerSymmetry_euclidean_two`.

## References

* György Pál Gehér, Michiya Mori, *The structure of maps on the space of all quantum pure states
  that preserve a fixed quantum angle*, arXiv:2102.05780 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization InnerProductSpace

namespace Projectivization

/-! ### Projective overlap modulus, orthogonality, and quantum angle -/

section OverlapAndAngle

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The projective overlap modulus `κ(p, q) = ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ ∈ [0, 1]`. -/
noncomputable def overlap (p q : ℙ 𝕜 V) : ℝ := ‖⟪p.unitRep, q.unitRep⟫_𝕜‖

/-- Unfolding equation for `Projectivization.overlap`. -/
theorem overlap_def (p q : ℙ 𝕜 V) : overlap p q = ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ := by rfl

/-- Formula for `Projectivization.overlap` in terms of arbitrary nonzero representatives. -/
theorem overlap_mk {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    overlap (mk 𝕜 v hv) (mk 𝕜 w hw) = ‖⟪v, w⟫_𝕜‖ / (‖v‖ * ‖w‖) := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' 𝕜 (mk 𝕜 v hv).unitRep v (unitRep_ne_zero _) hv).mp (mk_unitRep _)
  obtain ⟨b, hb⟩ := (mk_eq_mk_iff' 𝕜 (mk 𝕜 w hw).unitRep w (unitRep_ne_zero _) hw).mp (mk_unitRep _)
  have ha_norm : ‖a‖ = ‖v‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← norm_smul, ha, norm_unitRep])
  have hb_norm : ‖b‖ = ‖w‖⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← norm_smul, hb, norm_unitRep])
  rw [overlap_def, ← ha, ← hb, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, ha_norm, hb_norm, div_eq_mul_inv, mul_inv]
  ring

/-- Formula for `Projectivization.overlap` on unit-norm representatives. -/
@[simp, grind =] theorem overlap_mk_of_norm_eq_one {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) : overlap (mk 𝕜 v hv) (mk 𝕜 w hw) = ‖⟪v, w⟫_𝕜‖ := by
  rw [overlap_mk, hv1, hw1, mul_one, div_one]

/-- The projective overlap modulus is symmetric. -/
theorem overlap_comm (p q : ℙ 𝕜 V) : overlap p q = overlap q p := by
  rw [overlap_def, overlap_def, norm_inner_symm]

/-- The projective overlap modulus is nonnegative. -/
theorem overlap_nonneg (p q : ℙ 𝕜 V) : 0 ≤ overlap p q := norm_nonneg _

/-- The projective overlap modulus is bounded above by `1`. -/
theorem overlap_le_one (p q : ℙ 𝕜 V) : overlap p q ≤ 1 := by
  calc overlap p q ≤ ‖p.unitRep‖ * ‖q.unitRep‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [norm_unitRep, norm_unitRep, mul_one]

/-- The overlap of any projective point with itself is `1`. -/
@[simp, grind =] theorem overlap_self (p : ℙ 𝕜 V) : overlap p p = 1 := by
  rw [overlap_def, inner_self_eq_norm_sq_to_K, norm_unitRep]; simp

/-- Two projective points have overlap `1` if and only if they are equal. -/
@[simp, grind =] theorem overlap_eq_one_iff {p q : ℙ 𝕜 V} : overlap p q = 1 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ overlap_self p⟩
  have hcs : ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ = ‖p.unitRep‖ * ‖q.unitRep‖ := by
    rw [← overlap_def, h, norm_unitRep, norm_unitRep, mul_one]
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff p.unitRep_ne_zero q.unitRep_ne_zero).mp hcs
  rw [← p.mk_unitRep, ← q.mk_unitRep]
  exact ((mk_eq_mk_iff' 𝕜 _ _ _ _).mpr ⟨r, hr.symm⟩).symm

/-- `overlap p q = 0` if and only if `⟪p.rep, q.rep⟫_𝕜 = 0`. -/
theorem overlap_eq_zero_iff_inner_rep_eq_zero {p q : ℙ 𝕜 V} :
    overlap p q = 0 ↔ ⟪p.rep, q.rep⟫_𝕜 = 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep, overlap_mk]
  rw [div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left
    (mul_ne_zero (norm_ne_zero_iff.mpr p.rep_ne_zero) (norm_ne_zero_iff.mpr q.rep_ne_zero))

/-- Two projective points `p, q : ℙ 𝕜 V` are orthogonal if `⟪p.rep, q.rep⟫_𝕜 = 0`. -/
def IsOrthogonal (p q : ℙ 𝕜 V) : Prop := ⟪p.rep, q.rep⟫_𝕜 = 0

/-- Unfolding equation for `Projectivization.IsOrthogonal`. -/
theorem isOrthogonal_def (p q : ℙ 𝕜 V) : IsOrthogonal p q = (⟪p.rep, q.rep⟫_𝕜 = 0) := by rfl

/-- Two projective points are orthogonal if and only if their overlap modulus vanishes. -/
theorem isOrthogonal_iff_overlap_eq_zero {p q : ℙ 𝕜 V} : IsOrthogonal p q ↔ overlap p q = 0 :=
  overlap_eq_zero_iff_inner_rep_eq_zero.symm

/-- The overlap modulus of `p` and `q` vanishes if and only if `p` and `q` are orthogonal. -/
@[simp, grind =] theorem overlap_eq_zero_iff {p q : ℙ 𝕜 V} : overlap p q = 0 ↔ IsOrthogonal p q :=
  overlap_eq_zero_iff_inner_rep_eq_zero

/-- Orthogonality of `[v]` and `[w]` is equivalent to `⟪v, w⟫_𝕜 = 0`. -/
@[simp, grind =] theorem isOrthogonal_mk_iff {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    IsOrthogonal (mk 𝕜 v hv) (mk 𝕜 w hw) ↔ ⟪v, w⟫_𝕜 = 0 := by
  rw [← overlap_eq_zero_iff, overlap_mk, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left (mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hw))

/-- Projective orthogonality is symmetric. -/
@[symm] theorem IsOrthogonal.symm {p q : ℙ 𝕜 V} (h : IsOrthogonal p q) : IsOrthogonal q p := by
  rwa [← overlap_eq_zero_iff, overlap_comm, overlap_eq_zero_iff]

/-- Commutativity of `Projectivization.IsOrthogonal`. -/
theorem isOrthogonal_comm {p q : ℙ 𝕜 V} : IsOrthogonal p q ↔ IsOrthogonal q p :=
  ⟨IsOrthogonal.symm, IsOrthogonal.symm⟩

/-- No projective point is orthogonal to itself. -/
@[simp] theorem not_isOrthogonal_self (p : ℙ 𝕜 V) : ¬ IsOrthogonal p p := by
  rw [isOrthogonal_def, inner_self_eq_zero]; exact p.rep_ne_zero

/-- The Fubini–Study quantum angle `∡(p, q) = arccos(overlap p q) ∈ [0, π / 2]`. -/
noncomputable def quantumAngle (p q : ℙ 𝕜 V) : ℝ := Real.arccos (overlap p q)

/-- Unfolding equation for `Projectivization.quantumAngle`. -/
theorem quantumAngle_def (p q : ℙ 𝕜 V) : quantumAngle p q = Real.arccos (overlap p q) := by rfl

/-- Formula for `Projectivization.quantumAngle` on arbitrary nonzero representatives. -/
theorem quantumAngle_mk {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    quantumAngle (mk 𝕜 v hv) (mk 𝕜 w hw) = Real.arccos (‖⟪v, w⟫_𝕜‖ / (‖v‖ * ‖w‖)) := by
  rw [quantumAngle_def, overlap_mk]

/-- Formula for `Projectivization.quantumAngle` on unit-norm representatives. -/
@[simp, grind =] theorem quantumAngle_mk_of_norm_eq_one {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) :
    quantumAngle (mk 𝕜 v hv) (mk 𝕜 w hw) = Real.arccos ‖⟪v, w⟫_𝕜‖ := by
  rw [quantumAngle_def, overlap_mk_of_norm_eq_one hv hw hv1 hw1]

/-- The quantum angle is symmetric. -/
theorem quantumAngle_comm (p q : ℙ 𝕜 V) : quantumAngle p q = quantumAngle q p := by
  rw [quantumAngle_def, quantumAngle_def, overlap_comm]

/-- The quantum angle is nonnegative. -/
theorem quantumAngle_nonneg (p q : ℙ 𝕜 V) : 0 ≤ quantumAngle p q := Real.arccos_nonneg _

/-- The quantum angle is at most `π / 2`. -/
theorem quantumAngle_le_pi_div_two (p q : ℙ 𝕜 V) : quantumAngle p q ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (overlap_nonneg p q)

/-- The quantum angle of a projective point with itself is `0`. -/
@[simp, grind =] theorem quantumAngle_self (p : ℙ 𝕜 V) : quantumAngle p p = 0 := by
  rw [quantumAngle_def, overlap_self, Real.arccos_one]

/-- The quantum angle between `p` and `q` vanishes if and only if `p = q`. -/
@[simp, grind =] theorem quantumAngle_eq_zero_iff {p q : ℙ 𝕜 V} : quantumAngle p q = 0 ↔ p = q := by
  rw [quantumAngle_def, Real.arccos_eq_zero, (overlap_le_one p q).ge_iff_eq', eq_comm,
    overlap_eq_one_iff]

/-- The quantum angle between `p` and `q` equals `π / 2` iff `p` and `q` are orthogonal. -/
@[simp, grind =] theorem quantumAngle_eq_pi_div_two_iff {p q : ℙ 𝕜 V} :
    quantumAngle p q = Real.pi / 2 ↔ IsOrthogonal p q := by
  rw [quantumAngle_def, Real.arccos_eq_pi_div_two, overlap_eq_zero_iff]

/-- For `α ∈ [0, π / 2]`, `quantumAngle p q = α` if and only if `overlap p q = cos α`. -/
theorem quantumAngle_eq_iff_overlap_eq {p q : ℙ 𝕜 V} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ Real.pi / 2) : quantumAngle p q = α ↔ overlap p q = Real.cos α := by
  have hαπ : α ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, quantumAngle_def, Real.cos_arccos (by linarith [overlap_nonneg p q])
      (overlap_le_one p q)]
  · rw [quantumAngle_def, h, Real.arccos_cos hα₀ hαπ]

/-- Cosine of the quantum angle recovers the overlap modulus. -/
@[simp, grind =] theorem cos_quantumAngle (p q : ℙ 𝕜 V) :
    Real.cos (quantumAngle p q) = overlap p q :=
  Real.cos_arccos (by linarith [overlap_nonneg p q]) (overlap_le_one p q)

/-- Sine of the quantum angle equals `√(1 - overlap p q ^ 2)`. -/
theorem sin_quantumAngle (p q : ℙ 𝕜 V) : Real.sin (quantumAngle p q) = √(1 - overlap p q ^ 2) :=
  Real.sin_arccos (overlap p q)

/-- The projective chordal distance satisfies `chordalDist p q = √(2 * (1 - overlap p q))`. -/
theorem chordalDist_eq_sqrt_overlap (p q : ℙ 𝕜 V) :
    p.chordalDist q = √(2 * (1 - overlap p q)) := by
  rw [chordalDist_eq_sInf_unitScalar, overlap_def]
  set u := p.unitRep; set w := q.unitRep; set z := ⟪u, w⟫_𝕜
  have hu : ‖u‖ = 1 := norm_unitRep p
  have hw : ‖w‖ = 1 := norm_unitRep q
  have hne : {r : ℝ | ∃ ζ : 𝕜, ‖ζ‖ = 1 ∧ r = ‖ζ • u - w‖}.Nonempty :=
    ⟨‖(1 : 𝕜) • u - w‖, 1, norm_one, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ ζ : 𝕜, ‖ζ‖ = 1 ∧ r = ‖ζ • u - w‖} :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · by_cases hz : z = 0
    · refine (csInf_le hbdd ⟨1, norm_one, rfl⟩).trans ?_
      have hsq : ‖(1 : 𝕜) • u - w‖ ^ 2 = 2 * (1 - ‖z‖) := by
        rw [one_smul, norm_sub_sq (𝕜 := 𝕜), hu, hw, show ⟪u, w⟫_𝕜 = z from rfl, hz]; simp; ring
      rw [← Real.sqrt_sq (norm_nonneg ((1 : 𝕜) • u - w)), hsq]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hzc_ne : ((‖z‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hz_pos.ne'
      let ζ₀ : 𝕜 := z / ((‖z‖ : ℝ) : 𝕜)
      have hζ₀ : ‖ζ₀‖ = 1 := by simp [ζ₀, norm_div, div_self hz_pos.ne']
      refine (csInf_le hbdd ⟨ζ₀, hζ₀, rfl⟩).trans ?_
      have hinner : ⟪ζ₀ • u, w⟫_𝕜 = ((‖z‖ : ℝ) : 𝕜) := by
        rw [inner_smul_left, show ⟪u, w⟫_𝕜 = z from rfl]
        simp only [ζ₀, map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul]
        rw [sq, mul_div_cancel_right₀ _ hzc_ne]
      have hsq : ‖ζ₀ • u - w‖ ^ 2 = 2 * (1 - ‖z‖) := by
        rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, hζ₀, hu, hw, one_mul, hinner, RCLike.ofReal_re]
        ring
      rw [← Real.sqrt_sq (norm_nonneg (ζ₀ • u - w)), hsq]
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hre : RCLike.re ⟪ζ • u, w⟫_𝕜 ≤ ‖z‖ :=
      (RCLike.re_le_norm _).trans (by
        rw [inner_smul_left, show ⟪u, w⟫_𝕜 = z from rfl, norm_mul, RCLike.norm_conj, hζ, one_mul])
    have hsq : 2 * (1 - ‖z‖) ≤ ‖ζ • u - w‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, hζ, hu, hw, one_mul]; linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Chordal-to-geodesic bridge: `chordalDist p q = 2 * sin (quantumAngle p q / 2)`. -/
theorem chordalDist_eq_two_mul_sin_quantumAngle_div_two (p q : ℙ 𝕜 V) :
    p.chordalDist q = 2 * Real.sin (quantumAngle p q / 2) := by
  have h0 : 0 ≤ quantumAngle p q := quantumAngle_nonneg p q
  have hpi : quantumAngle p q ≤ 2 * Real.pi :=
    (quantumAngle_le_pi_div_two p q).trans (by linarith [Real.pi_pos])
  calc p.chordalDist q
      = √(2 * (1 - Real.cos (quantumAngle p q))) := by
        rw [chordalDist_eq_sqrt_overlap, ← cos_quantumAngle]
    _ = √(2 ^ 2 * ((1 - Real.cos (quantumAngle p q)) / 2)) := by congr 1; ring
    _ = √(2 ^ 2) * √((1 - Real.cos (quantumAngle p q)) / 2) := Real.sqrt_mul (by positivity) _
    _ = 2 * Real.sin (quantumAngle p q / 2) := by
        rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), Real.sin_half_eq_sqrt h0 hpi]

end OverlapAndAngle

/-! ### Fubini–Study metric and quotient continuity -/

section MetricAndTopology

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Three-vector Hermitian cosine-addition inequality for unit vectors `u, v, w : V`. -/
theorem norm_inner_mul_sub_sqrt_le_norm_inner {u v w : V}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ - √(1 - ‖⟪u, v⟫_𝕜‖ ^ 2) * √(1 - ‖⟪v, w⟫_𝕜‖ ^ 2) ≤ ‖⟪u, w⟫_𝕜‖ := by
  let u' : V := u - ⟪v, u⟫_𝕜 • v
  let w' : V := w - ⟪v, w⟫_𝕜 • v
  have hvv : ⟪v, v⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvu' : ⟪v, u'⟫_𝕜 = 0 := by rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hvw' : ⟪v, w'⟫_𝕜 = 0 := by rw [inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hu'v : ⟪u', v⟫_𝕜 = 0 := inner_eq_zero_symm.mp hvu'
  have hu_norm : ‖u'‖ = √(1 - ‖⟪u, v⟫_𝕜‖ ^ 2) := by
    have hpyth : ‖⟪v, u⟫_𝕜 • v + u'‖ ^ 2 = ‖⟪v, u⟫_𝕜 • v‖ ^ 2 + ‖u'‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, hvu', mul_zero, map_zero, mul_zero, add_zero]
    rw [add_sub_cancel, hu, norm_smul, hv, mul_one, norm_inner_symm] at hpyth
    rw [← Real.sqrt_sq (norm_nonneg u'), show ‖u'‖ ^ 2 = 1 - ‖⟪u, v⟫_𝕜‖ ^ 2 by linarith]
  have hw_norm : ‖w'‖ = √(1 - ‖⟪v, w⟫_𝕜‖ ^ 2) := by
    have hpyth : ‖⟪v, w⟫_𝕜 • v + w'‖ ^ 2 = ‖⟪v, w⟫_𝕜 • v‖ ^ 2 + ‖w'‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), inner_smul_left, hvw', mul_zero, map_zero, mul_zero, add_zero]
    rw [add_sub_cancel, hw, norm_smul, hv, mul_one] at hpyth
    rw [← Real.sqrt_sq (norm_nonneg w'), show ‖w'‖ ^ 2 = 1 - ‖⟪v, w⟫_𝕜‖ ^ 2 by linarith]
  have hdecomp : ⟪u, w⟫_𝕜 = ⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 + ⟪u', w'⟫_𝕜 := by
    have hu_eq : u = ⟪v, u⟫_𝕜 • v + u' := (add_sub_cancel _ _).symm
    have hw_eq : w = ⟪v, w⟫_𝕜 • v + w' := (add_sub_cancel _ _).symm
    conv_lhs => rw [hu_eq, hw_eq]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hvv, hvw', hu'v, inner_conj_symm]
    ring
  have hprod : ⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜 = ⟪u, w⟫_𝕜 - ⟪u', w'⟫_𝕜 := eq_sub_of_add_eq hdecomp.symm
  have htri : ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ ≤ ‖⟪u, w⟫_𝕜‖ + ‖u'‖ * ‖w'‖ := by
    calc ‖⟪u, v⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ = ‖⟪u, v⟫_𝕜 * ⟪v, w⟫_𝕜‖ := (norm_mul _ _).symm
      _ = ‖⟪u, w⟫_𝕜 - ⟪u', w'⟫_𝕜‖ := by rw [hprod]
      _ ≤ ‖⟪u, w⟫_𝕜‖ + ‖⟪u', w'⟫_𝕜‖ := norm_sub_le _ _
      _ ≤ ‖⟪u, w⟫_𝕜‖ + ‖u'‖ * ‖w'‖ := by gcongr; exact norm_inner_le_norm _ _
  rw [← hu_norm, ← hw_norm]; linarith

/-- Triangle inequality for the quantum angle on `ℙ 𝕜 V`. -/
theorem quantumAngle_triangle (p q r : ℙ 𝕜 V) :
    quantumAngle p r ≤ quantumAngle p q + quantumAngle q r := by
  have hineq := norm_inner_mul_sub_sqrt_le_norm_inner (𝕜 := 𝕜)
    (norm_unitRep p) (norm_unitRep q) (norm_unitRep r)
  simp only [← overlap_def] at hineq
  rw [← sin_quantumAngle p q, ← sin_quantumAngle q r, ← cos_quantumAngle p q,
    ← cos_quantumAngle q r, ← cos_quantumAngle p r, ← Real.cos_add] at hineq
  have hpr_pi : quantumAngle p r ≤ Real.pi :=
    (quantumAngle_le_pi_div_two p r).trans (by linarith [Real.pi_pos])
  have hsum_0 : 0 ≤ quantumAngle p q + quantumAngle q r :=
    add_nonneg (quantumAngle_nonneg p q) (quantumAngle_nonneg q r)
  have hsum_pi : quantumAngle p q + quantumAngle q r ≤ Real.pi := by
    linarith [quantumAngle_le_pi_div_two p q, quantumAngle_le_pi_div_two q r]
  have harc := Real.arccos_le_arccos hineq
  rwa [Real.arccos_cos (quantumAngle_nonneg p r) hpr_pi, Real.arccos_cos hsum_0 hsum_pi] at harc

/-- Joint continuity of `Projectivization.overlap` in the projective quotient topology. -/
@[continuity, fun_prop]
theorem continuous_overlap : Continuous fun x : ℙ 𝕜 V × ℙ 𝕜 V ↦ overlap x.1 x.2 := by
  have hq := (isOpenQuotientMap_mk' (K := 𝕜) (V := V)).prodMap
    (isOpenQuotientMap_mk' (K := 𝕜) (V := V))
  rw [← hq.continuous_comp_iff]
  have heq : (fun x : ℙ 𝕜 V × ℙ 𝕜 V ↦ overlap x.1 x.2) ∘ Prod.map (mk' 𝕜) (mk' 𝕜) =
      fun y : {v : V // v ≠ 0} × {v : V // v ≠ 0} ↦ ‖⟪y.1.val, y.2.val⟫_𝕜‖ /
          (‖y.1.val‖ * ‖y.2.val‖) := by
    ext y; simp [mk'_eq_mk, overlap_mk]
  rw [heq]
  have h1 : Continuous fun y : {v : V // v ≠ 0} × {v : V // v ≠ 0} ↦ y.1.val :=
    continuous_subtypeVal.comp continuous_fst
  have h2 : Continuous fun y : {v : V // v ≠ 0} × {v : V // v ≠ 0} ↦ y.2.val :=
    continuous_subtypeVal.comp continuous_snd
  exact (h1.inner h2).norm.div (h1.norm.mul h2.norm) fun y ↦
    mul_ne_zero (norm_ne_zero_iff.mpr y.1.property) (norm_ne_zero_iff.mpr y.2.property)

/-- Joint continuity of `Projectivization.quantumAngle` in the projective quotient topology. -/
@[continuity, fun_prop] theorem continuous_quantumAngle :
    Continuous fun x : ℙ 𝕜 V × ℙ 𝕜 V ↦ quantumAngle x.1 x.2 :=
  Real.continuous_arccos.comp continuous_overlap

/-- Every `α`-level sphere `{p : ℙ 𝕜 V | quantumAngle p q = α}` around `q` is closed in `ℙ 𝕜 V`. -/
theorem isClosed_setOf_quantumAngle_eq (q : ℙ 𝕜 V) (α : ℝ) :
    IsClosed {p : ℙ 𝕜 V | quantumAngle p q = α} := by
  have hpair : Continuous fun p : ℙ 𝕜 V ↦ (p, q) :=
    Continuous.prodMk (f := fun p : ℙ 𝕜 V ↦ p) (g := fun _ : ℙ 𝕜 V ↦ q)
      continuous_id' continuous_const
  have hclosed := (isClosed_singleton (x := α)).preimage
    ((continuous_quantumAngle (𝕜 := 𝕜) (V := V)).comp hpair)
  have hset : {p : ℙ 𝕜 V | quantumAngle p q = α} =
      ((fun x : ℙ 𝕜 V × ℙ 𝕜 V ↦ quantumAngle x.1 x.2) ∘ fun p : ℙ 𝕜 V ↦ (p, q)) ⁻¹' {α} := by
    ext p; simp
  rw [hset]
  exact hclosed

/-- The projective quotient topology on `ℙ 𝕜 V` coincides with the metric topology generated by
`quantumAngle`-balls. -/
theorem isOpen_iff_quantumAngle (s : Set (ℙ 𝕜 V)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, quantumAngle p q < ε → q ∈ s := by
  constructor
  · intro hs p hp
    have hpre : IsOpen (mk' 𝕜 ⁻¹' s) := hs.preimage continuous_mk'
    have hmem : (⟨p.unitRep, p.unitRep_ne_zero⟩ : {v : V // v ≠ 0}) ∈ mk' 𝕜 ⁻¹' s := by
      simpa [mk'_eq_mk] using hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre ⟨p.unitRep, p.unitRep_ne_zero⟩ hmem
    have hg : Continuous fun θ : ℝ ↦ 2 * Real.sin (θ / 2) := by fun_prop
    have hnhds : (fun θ : ℝ ↦ 2 * Real.sin (θ / 2)) ⁻¹' Set.Iio δ ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Iio.preimage hg).mem_nhds (by simp [hδ])
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have hcd : q.chordalDist p < δ := by
      rw [chordalDist_comm, chordalDist_eq_two_mul_sin_quantumAngle_div_two]
      refine hεball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (quantumAngle_nonneg p q)]
      exact hq
    obtain ⟨ζ, hζ, hdist⟩ := exists_unit_scalar_chordalDist_eq q p
    have hv0 : ζ • q.unitRep ≠ 0 :=
      smul_ne_zero (norm_ne_zero_iff.mp (hζ.symm ▸ one_ne_zero)) q.unitRep_ne_zero
    have hsub : dist (⟨ζ • q.unitRep, hv0⟩ : {v : V // v ≠ 0})
        ⟨p.unitRep, p.unitRep_ne_zero⟩ < δ := by rwa [Subtype.dist_eq, dist_eq_norm, ← hdist]
    have hmk_mem : mk' 𝕜 ⟨ζ • q.unitRep, hv0⟩ ∈ s := hball hsub
    have hmk_eq : mk' 𝕜 ⟨ζ • q.unitRep, hv0⟩ = q := by
      rw [mk'_eq_mk]
      exact ((mk_eq_mk_iff' 𝕜 _ _ hv0 q.unitRep_ne_zero).mpr ⟨ζ, rfl⟩).trans q.mk_unitRep
    rwa [hmk_eq] at hmk_mem
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨ε, hε, hball⟩ := h p hp
    have hpair : Continuous fun q : ℙ 𝕜 V ↦ (p, q) :=
      Continuous.prodMk (f := fun _ : ℙ 𝕜 V ↦ p) (g := fun q : ℙ 𝕜 V ↦ q)
        continuous_const continuous_id'
    have hopen : IsOpen {q : ℙ 𝕜 V | quantumAngle p q < ε} :=
      isOpen_Iio.preimage (continuous_quantumAngle.comp hpair)
    exact Filter.mem_of_superset (hopen.mem_nhds (by simpa using hε)) hball

namespace QuantumAngle

/-- The Fubini–Study `MetricSpace` structure on `ℙ 𝕜 V`, scoped in `Projectivization.QuantumAngle`,
whose underlying topology agrees definitionally with `Projectivization.instTopologicalSpace`. -/
noncomputable scoped instance instMetricSpace : MetricSpace (ℙ 𝕜 V) :=
  MetricSpace.ofDistTopology quantumAngle quantumAngle_self quantumAngle_comm
    quantumAngle_triangle isOpen_iff_quantumAngle (fun _ _ h ↦ quantumAngle_eq_zero_iff.mp h)

/-- In `Projectivization.QuantumAngle`, `dist` is definitionally `Projectivization.quantumAngle`. -/
@[simp, grind =] theorem dist_eq_quantumAngle (p q : ℙ 𝕜 V) : dist p q = quantumAngle p q := by rfl

end QuantumAngle
end MetricAndTopology

/-! ### Functoriality under linear isometries, conjugate-linear isometries, and subspaces -/

section LinearIsometryFunctorial
variable {𝕜 V W U : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

/-- Any `𝕜`-linear isometry `f : V →ₗᵢ[𝕜] W` preserves `Projectivization.overlap`. -/
@[simp, grind =] theorem overlap_map_linearIsometry (f : V →ₗᵢ[𝕜] W) (p q : ℙ 𝕜 V) :
    overlap (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) = overlap p q := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  rw [map_mk, map_mk, overlap_mk, overlap_mk, f.coe_toLinearMap, f.inner_map_map,
    f.norm_map, f.norm_map]

/-- Any `𝕜`-linear isometry `f : V →ₗᵢ[𝕜] W` preserves `Projectivization.quantumAngle`. -/
@[simp, grind =] theorem quantumAngle_map_linearIsometry (f : V →ₗᵢ[𝕜] W) (p q : ℙ 𝕜 V) :
    quantumAngle (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) =
      quantumAngle p q := by rw [quantumAngle_def, quantumAngle_def, overlap_map_linearIsometry]

/-- Any `𝕜`-linear isometry `f : V →ₗᵢ[𝕜] W` preserves `Projectivization.IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_map_linearIsometry_iff (f : V →ₗᵢ[𝕜] W) {p q : ℙ 𝕜 V} :
    IsOrthogonal (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) ↔
      IsOrthogonal p q := by
  rw [← overlap_eq_zero_iff, ← overlap_eq_zero_iff, overlap_map_linearIsometry]

/-- Any `𝕜`-linear isometric equivalence `e : V ≃ₗᵢ[𝕜] W` preserves `Projectivization.overlap`. -/
@[simp, grind =] theorem overlap_map_linearIsometryEquiv (e : V ≃ₗᵢ[𝕜] W) (p q : ℙ 𝕜 V) :
    overlap (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) = overlap p q :=
  overlap_map_linearIsometry e.toLinearIsometry p q

/-- Any `𝕜`-linear isometric equivalence `e : V ≃ₗᵢ[𝕜] W` preserves `quantumAngle`. -/
@[simp, grind =] theorem quantumAngle_map_linearIsometryEquiv (e : V ≃ₗᵢ[𝕜] W) (p q : ℙ 𝕜 V) :
    quantumAngle (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) =
      quantumAngle p q := quantumAngle_map_linearIsometry e.toLinearIsometry p q

/-- Any `𝕜`-linear isometric equivalence `e : V ≃ₗᵢ[𝕜] W` preserves `IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_map_linearIsometryEquiv_iff (e : V ≃ₗᵢ[𝕜] W) {p q : ℙ 𝕜 V} :
    IsOrthogonal (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) ↔
      IsOrthogonal p q := isOrthogonal_map_linearIsometry_iff e.toLinearIsometry

/-- The projective bijection `ℙ 𝕜 V ≃ ℙ 𝕜 W` induced by `e : V ≃ₗᵢ[𝕜] W`. -/
def mapLinearIsometryEquiv (e : V ≃ₗᵢ[𝕜] W) : ℙ 𝕜 V ≃ ℙ 𝕜 W where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv p := by induction p using ind with | h v hv => simp [map_mk]
  right_inv q := by induction q using ind with | h w hw => simp [map_mk]

/-- Unfolding equation for `Projectivization.mapLinearIsometryEquiv`. -/
theorem mapLinearIsometryEquiv_def (e : V ≃ₗᵢ[𝕜] W) :
    ⇑(mapLinearIsometryEquiv e) = map e.toLinearMap e.injective := by rfl

/-- Evaluation of `Projectivization.mapLinearIsometryEquiv`. -/
@[simp, grind =] theorem mapLinearIsometryEquiv_apply (e : V ≃ₗᵢ[𝕜] W) (p : ℙ 𝕜 V) :
    mapLinearIsometryEquiv e p = map e.toLinearMap e.injective p := by rfl

/-- Inverse of `Projectivization.mapLinearIsometryEquiv`. -/
@[simp, grind =] theorem mapLinearIsometryEquiv_symm (e : V ≃ₗᵢ[𝕜] W) :
    (mapLinearIsometryEquiv e).symm = mapLinearIsometryEquiv e.symm := by rfl

/-- Identity law for `Projectivization.mapLinearIsometryEquiv`. -/
@[simp] theorem mapLinearIsometryEquiv_refl :
    mapLinearIsometryEquiv (LinearIsometryEquiv.refl 𝕜 V) = Equiv.refl (ℙ 𝕜 V) :=
  Equiv.ext (congrFun map_id)

/-- Composition law for `Projectivization.mapLinearIsometryEquiv`. -/
theorem mapLinearIsometryEquiv_trans (e₁ : V ≃ₗᵢ[𝕜] W) (e₂ : W ≃ₗᵢ[𝕜] U) :
    mapLinearIsometryEquiv (e₁.trans e₂) =
      (mapLinearIsometryEquiv e₁).trans (mapLinearIsometryEquiv e₂) :=
  Equiv.ext (ind fun _ _ ↦ rfl)

/-- The projective homeomorphism `ℙ 𝕜 V ≃ₜ ℙ 𝕜 W` induced by `e : V ≃ₗᵢ[𝕜] W`. -/
def mapLinearIsometryHomeomorph (e : V ≃ₗᵢ[𝕜] W) : ℙ 𝕜 V ≃ₜ ℙ 𝕜 W where
  toEquiv := mapLinearIsometryEquiv e
  continuous_toFun := continuous_map e.injective e.continuous
  continuous_invFun := continuous_map e.symm.injective e.symm.continuous

/-- Unfolding equation for `Projectivization.mapLinearIsometryHomeomorph`. -/
theorem mapLinearIsometryHomeomorph_def (e : V ≃ₗᵢ[𝕜] W) :
    ⇑(mapLinearIsometryHomeomorph e) = map e.toLinearMap e.injective := by rfl

/-- Underlying equivalence of `Projectivization.mapLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapLinearIsometryHomeomorph_toEquiv (e : V ≃ₗᵢ[𝕜] W) :
    (mapLinearIsometryHomeomorph e).toEquiv = mapLinearIsometryEquiv e := by rfl

/-- Evaluation of `Projectivization.mapLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapLinearIsometryHomeomorph_apply (e : V ≃ₗᵢ[𝕜] W) (p : ℙ 𝕜 V) :
    mapLinearIsometryHomeomorph e p = map e.toLinearMap e.injective p := by rfl

/-- Inverse of `Projectivization.mapLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapLinearIsometryHomeomorph_symm (e : V ≃ₗᵢ[𝕜] W) :
    (mapLinearIsometryHomeomorph e).symm = mapLinearIsometryHomeomorph e.symm := by rfl

/-- Identity law for `Projectivization.mapLinearIsometryHomeomorph`. -/
@[simp] theorem mapLinearIsometryHomeomorph_refl :
    mapLinearIsometryHomeomorph (LinearIsometryEquiv.refl 𝕜 V) = Homeomorph.refl (ℙ 𝕜 V) :=
  Homeomorph.ext (congrFun map_id)

/-- Composition law for `Projectivization.mapLinearIsometryHomeomorph`. -/
theorem mapLinearIsometryHomeomorph_trans (e₁ : V ≃ₗᵢ[𝕜] W) (e₂ : W ≃ₗᵢ[𝕜] U) :
    mapLinearIsometryHomeomorph (e₁.trans e₂) =
      (mapLinearIsometryHomeomorph e₁).trans (mapLinearIsometryHomeomorph e₂) :=
  Homeomorph.ext (ind fun _ _ ↦ rfl)

end LinearIsometryFunctorial

section StarLinearIsometryFunctorial
variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- Polarization over `ℂ` for conjugate-linear isometries: `⟪f v, f w⟫_ℂ = star ⟪v, w⟫_ℂ`. -/
@[simp] theorem inner_map_starLinearIsometry (f : V →ₗᵢ⋆[ℂ] W) (v w : V) :
    ⟪f v, f w⟫_ℂ = star ⟪v, w⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (f v) (f w), inner_eq_sum_norm_sq_div_four v w]
  have hadd : ‖f v + f w‖ = ‖v + w‖ := by rw [← f.map_add, f.norm_map]
  have hsub : ‖f v - f w‖ = ‖v - w‖ := by rw [← f.map_sub, f.norm_map]
  have hI1 : ‖f v - (RCLike.I : ℂ) • f w‖ = ‖v + (RCLike.I : ℂ) • w‖ := by
    have hmap : f (v + (RCLike.I : ℂ) • w) = f v - (RCLike.I : ℂ) • f w := by
      rw [f.map_add, f.map_smulₛₗ, RCLike.conj_I, neg_smul, sub_eq_add_neg]
    rw [← hmap, f.norm_map]
  have hI2 : ‖f v + (RCLike.I : ℂ) • f w‖ = ‖v - (RCLike.I : ℂ) • w‖ := by
    have hmap : f (v - (RCLike.I : ℂ) • w) = f v + (RCLike.I : ℂ) • f w := by
      rw [f.map_sub, f.map_smulₛₗ, RCLike.conj_I, neg_smul, sub_neg_eq_add]
    rw [← hmap, f.norm_map]
  rw [hadd, hsub, hI1, hI2]
  change _ = (starRingEnd ℂ) _
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, RCLike.conj_ofReal, RCLike.conj_I,
    map_ofNat]
  ring

/-- A conjugate-linear isometry over `ℂ` preserves the modulus of the inner product. -/
theorem norm_inner_map_starLinearIsometry (f : V →ₗᵢ⋆[ℂ] W) (v w : V) :
    ‖⟪f v, f w⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖ := by rw [inner_map_starLinearIsometry, norm_star]

/-- Polarization over `ℂ` for conjugate-linear isometric equivalences. -/
@[simp] theorem inner_map_starLinearIsometryEquiv (e : V ≃ₗᵢ⋆[ℂ] W) (v w : V) :
    ⟪e v, e w⟫_ℂ = star ⟪v, w⟫_ℂ := inner_map_starLinearIsometry e.toLinearIsometry v w

/-- A conjugate-linear isometric equivalence over `ℂ` preserves the inner-product modulus. -/
theorem norm_inner_map_starLinearIsometryEquiv (e : V ≃ₗᵢ⋆[ℂ] W) (v w : V) :
    ‖⟪e v, e w⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖ := norm_inner_map_starLinearIsometry e.toLinearIsometry v w

/-- Any conjugate-linear isometry `f : V →ₗᵢ⋆[ℂ] W` preserves `Projectivization.overlap`. -/
@[simp, grind =] theorem overlap_map_starLinearIsometry (f : V →ₗᵢ⋆[ℂ] W) (p q : ℙ ℂ V) :
    overlap (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) = overlap p q := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  rw [map_mk, map_mk, overlap_mk, overlap_mk, f.coe_toLinearMap,
    norm_inner_map_starLinearIsometry, f.norm_map, f.norm_map]

/-- Any conjugate-linear isometry `f : V →ₗᵢ⋆[ℂ] W` preserves `Projectivization.quantumAngle`. -/
@[simp, grind =] theorem quantumAngle_map_starLinearIsometry (f : V →ₗᵢ⋆[ℂ] W) (p q : ℙ ℂ V) :
    quantumAngle (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) =
      quantumAngle p q := by rw [quantumAngle_def, quantumAngle_def, overlap_map_starLinearIsometry]

/-- Any conjugate-linear isometry `f : V →ₗᵢ⋆[ℂ] W` preserves `Projectivization.IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_map_starLinearIsometry_iff (f : V →ₗᵢ⋆[ℂ] W) {p q : ℙ ℂ V} :
    IsOrthogonal (map f.toLinearMap f.injective p) (map f.toLinearMap f.injective q) ↔
      IsOrthogonal p q := by
  rw [← overlap_eq_zero_iff, ← overlap_eq_zero_iff, overlap_map_starLinearIsometry]

/-- Any conjugate-linear isometric equivalence `e : V ≃ₗᵢ⋆[ℂ] W` preserves `overlap`. -/
@[simp, grind =] theorem overlap_map_starLinearIsometryEquiv (e : V ≃ₗᵢ⋆[ℂ] W) (p q : ℙ ℂ V) :
    overlap (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) = overlap p q :=
  overlap_map_starLinearIsometry e.toLinearIsometry p q

/-- Any conjugate-linear isometric equivalence `e : V ≃ₗᵢ⋆[ℂ] W` preserves `quantumAngle`. -/
@[simp, grind =] theorem quantumAngle_map_starLinearIsometryEquiv (e : V ≃ₗᵢ⋆[ℂ] W) (p q : ℙ ℂ V) :
    quantumAngle (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) =
      quantumAngle p q := quantumAngle_map_starLinearIsometry e.toLinearIsometry p q

/-- Any conjugate-linear isometric equivalence `e : V ≃ₗᵢ⋆[ℂ] W` preserves `IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_map_starLinearIsometryEquiv_iff (e : V ≃ₗᵢ⋆[ℂ] W)
    {p q : ℙ ℂ V} :
    IsOrthogonal (map e.toLinearMap e.injective p) (map e.toLinearMap e.injective q) ↔
      IsOrthogonal p q := isOrthogonal_map_starLinearIsometry_iff e.toLinearIsometry

/-- The projective bijection `ℙ ℂ V ≃ ℙ ℂ W` induced by `e : V ≃ₗᵢ⋆[ℂ] W`. -/
noncomputable def mapStarLinearIsometryEquiv (e : V ≃ₗᵢ⋆[ℂ] W) : ℙ ℂ V ≃ ℙ ℂ W where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv p := by induction p using ind with | h v hv => simp [map_mk]
  right_inv q := by induction q using ind with | h w hw => simp [map_mk]

/-- Unfolding equation for `Projectivization.mapStarLinearIsometryEquiv`. -/
theorem mapStarLinearIsometryEquiv_def (e : V ≃ₗᵢ⋆[ℂ] W) :
    ⇑(mapStarLinearIsometryEquiv e) = map e.toLinearMap e.injective := by rfl

/-- Evaluation of `Projectivization.mapStarLinearIsometryEquiv`. -/
@[simp, grind =] theorem mapStarLinearIsometryEquiv_apply (e : V ≃ₗᵢ⋆[ℂ] W) (p : ℙ ℂ V) :
    mapStarLinearIsometryEquiv e p = map e.toLinearMap e.injective p := by rfl

/-- Inverse of `Projectivization.mapStarLinearIsometryEquiv`. -/
@[simp, grind =] theorem mapStarLinearIsometryEquiv_symm (e : V ≃ₗᵢ⋆[ℂ] W) :
    (mapStarLinearIsometryEquiv e).symm = mapStarLinearIsometryEquiv e.symm := by rfl

/-- The projective homeomorphism `ℙ ℂ V ≃ₜ ℙ ℂ W` induced by `e : V ≃ₗᵢ⋆[ℂ] W`. -/
noncomputable def mapStarLinearIsometryHomeomorph (e : V ≃ₗᵢ⋆[ℂ] W) : ℙ ℂ V ≃ₜ ℙ ℂ W where
  toEquiv := mapStarLinearIsometryEquiv e
  continuous_toFun := continuous_map e.injective e.continuous
  continuous_invFun := continuous_map e.symm.injective e.symm.continuous

/-- Unfolding equation for `Projectivization.mapStarLinearIsometryHomeomorph`. -/
theorem mapStarLinearIsometryHomeomorph_def (e : V ≃ₗᵢ⋆[ℂ] W) :
    ⇑(mapStarLinearIsometryHomeomorph e) = map e.toLinearMap e.injective := by rfl

/-- Underlying equivalence of `Projectivization.mapStarLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapStarLinearIsometryHomeomorph_toEquiv (e : V ≃ₗᵢ⋆[ℂ] W) :
    (mapStarLinearIsometryHomeomorph e).toEquiv = mapStarLinearIsometryEquiv e := by rfl

/-- Evaluation of `Projectivization.mapStarLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapStarLinearIsometryHomeomorph_apply (e : V ≃ₗᵢ⋆[ℂ] W) (p : ℙ ℂ V) :
    mapStarLinearIsometryHomeomorph e p = map e.toLinearMap e.injective p := by rfl

/-- Inverse of `Projectivization.mapStarLinearIsometryHomeomorph`. -/
@[simp, grind =] theorem mapStarLinearIsometryHomeomorph_symm (e : V ≃ₗᵢ⋆[ℂ] W) :
    (mapStarLinearIsometryHomeomorph e).symm = mapStarLinearIsometryHomeomorph e.symm := by rfl

end StarLinearIsometryFunctorial

section SubmoduleInclusion
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Submodule inclusion `M.subtype` preserves `Projectivization.overlap`. -/
@[simp, grind =] theorem overlap_map_subtype (M : Submodule 𝕜 V) {hf : Function.Injective M.subtype}
    (p q : ℙ 𝕜 M) : overlap (map M.subtype hf p) (map M.subtype hf q) = overlap p q :=
  overlap_map_linearIsometry M.subtypeₗᵢ p q

/-- Submodule inclusion `M.subtype` preserves `Projectivization.quantumAngle`. -/
@[simp, grind =] theorem quantumAngle_map_subtype (M : Submodule 𝕜 V)
    {hf : Function.Injective M.subtype} (p q : ℙ 𝕜 M) :
    quantumAngle (map M.subtype hf p) (map M.subtype hf q) = quantumAngle p q :=
  quantumAngle_map_linearIsometry M.subtypeₗᵢ p q

/-- Submodule inclusion `M.subtype` preserves `Projectivization.IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_map_subtype_iff (M : Submodule 𝕜 V)
    {hf : Function.Injective M.subtype} {p q : ℙ 𝕜 M} :
    IsOrthogonal (map M.subtype hf p) (map M.subtype hf q) ↔ IsOrthogonal p q :=
  isOrthogonal_map_linearIsometry_iff M.subtypeₗᵢ

/-- The range of `map M.subtype` on `ℙ 𝕜 M` equals `(M.projectivization : Set (ℙ 𝕜 V))`. -/
@[simp, grind =] theorem range_map_subtype (M : Submodule 𝕜 V) {hf : Function.Injective M.subtype} :
    Set.range (map M.subtype hf) = (M.projectivization : Set (ℙ 𝕜 V)) := by
  ext p; induction p using ind with | h v hv =>
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
  refine ⟨?_, fun hvM ↦ ⟨mk 𝕜 ⟨v, hvM⟩ fun h ↦ hv (congrArg Subtype.val h), rfl⟩⟩
  rintro ⟨q, hq⟩; induction q using ind with | h u hu =>
  rw [map_mk] at hq
  obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' 𝕜 v u hv (map_zero M.subtype ▸ hf.ne hu)).mp hq.symm
  exact M.smul_mem c u.property

/-- The projectivization of any finite-dimensional submodule `M ≤ V` is compact in `ℙ 𝕜 V`. -/
theorem isCompact_projectivization (M : Submodule 𝕜 V) [FiniteDimensional 𝕜 M] :
    IsCompact (M.projectivization : Set (ℙ 𝕜 V)) := by
  rw [← range_map_subtype M (hf := M.subtype_injective)]
  exact isCompact_range (continuous_map M.subtype_injective continuous_subtypeVal)
end SubmoduleInclusion

section EuclideanCoordinateBridge

/-- Under the canonical homeomorphism `ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) ≃ₜ ℂℙ^n`,
`Projectivization.overlap` agrees with `TauCeti.ComplexProjectiveSpace.innerNorm`. -/
@[simp, grind =] theorem overlap_homeomorphComplexProjectiveSpace (n : ℕ)
    (p q : ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1)))) :
    TauCeti.ComplexProjectiveSpace.innerNorm
      (homeomorphComplexProjectiveSpace n p) (homeomorphComplexProjectiveSpace n q) =
        overlap p q := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  rw [homeomorphComplexProjectiveSpace_apply, homeomorphComplexProjectiveSpace_apply,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk, overlap_mk, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul, RCLike.norm_conj, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg v), Real.norm_of_nonneg (norm_nonneg w)]
  ring

/-- Under the canonical homeomorphism `ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) ≃ₜ ℂℙ^n`,
`Projectivization.quantumAngle` agrees with `TauCeti.ComplexProjectiveSpace.fubiniStudyDist`. -/
@[simp, grind =] theorem quantumAngle_homeomorphComplexProjectiveSpace (n : ℕ)
    (p q : ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1)))) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist
      (homeomorphComplexProjectiveSpace n p) (homeomorphComplexProjectiveSpace n q) =
        quantumAngle p q := by
  rw [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    overlap_homeomorphComplexProjectiveSpace, quantumAngle_def]

end EuclideanCoordinateBridge

/-! ### Projective `α`-sets, Galois polarity, compactness, and Wigner symmetries -/

section AlphaSets

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The projective `α`-set `S^{⟨α⟩} = {p : ℙ 𝕜 V | ∀ q ∈ S, quantumAngle p q = α}` of `S`. -/
def alphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) : Set (ℙ 𝕜 V) := {p | ∀ q ∈ S, quantumAngle p q = α}

/-- Unfolding equation for `Projectivization.alphaSet`. -/
theorem alphaSet_def (α : ℝ) (S : Set (ℙ 𝕜 V)) :
    alphaSet α S = {p | ∀ q ∈ S, quantumAngle p q = α} := by rfl

/-- Membership characterization for `Projectivization.alphaSet`. -/
@[simp, grind =] theorem mem_alphaSet_iff {α : ℝ} {S : Set (ℙ 𝕜 V)} {p : ℙ 𝕜 V} :
    p ∈ alphaSet α S ↔ ∀ q ∈ S, quantumAngle p q = α := by rfl

/-- The double `α`-set `S^{⟨⟨α⟩⟩} = (S^{⟨α⟩})^{⟨α⟩}` of `S ⊆ ℙ 𝕜 V`. -/
def doubleAlphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) : Set (ℙ 𝕜 V) := alphaSet α (alphaSet α S)

/-- Unfolding equation for `Projectivization.doubleAlphaSet`. -/
theorem doubleAlphaSet_def (α : ℝ) (S : Set (ℙ 𝕜 V)) :
    doubleAlphaSet α S = alphaSet α (alphaSet α S) := by rfl

/-- Membership characterization for `Projectivization.doubleAlphaSet`. -/
@[simp, grind =] theorem mem_doubleAlphaSet_iff {α : ℝ} {S : Set (ℙ 𝕜 V)} {p : ℙ 𝕜 V} :
    p ∈ doubleAlphaSet α S ↔ ∀ q ∈ alphaSet α S, quantumAngle p q = α := by rfl

/-- The `α`-set of the empty set is the entire projective space. -/
@[simp] theorem alphaSet_empty (α : ℝ) : alphaSet α (∅ : Set (ℙ 𝕜 V)) = Set.univ := by ext p; simp

/-- The `α`-set of a singleton `{q}` is the `α`-level sphere around `q`. -/
theorem alphaSet_singleton (α : ℝ) (q : ℙ 𝕜 V) :
    alphaSet α ({q} : Set (ℙ 𝕜 V)) = {p | quantumAngle p q = α} := by ext p; simp

/-- `alphaSet α` turns binary unions into intersections. -/
theorem alphaSet_union (α : ℝ) (S₁ S₂ : Set (ℙ 𝕜 V)) :
    alphaSet α (S₁ ∪ S₂) = alphaSet α S₁ ∩ alphaSet α S₂ := by ext p; simp [or_imp, forall_and]

/-- `alphaSet α` is antitone with respect to set inclusion. -/
@[gcongr] theorem alphaSet_anti {α : ℝ} {S₁ S₂ : Set (ℙ 𝕜 V)} (h : S₁ ⊆ S₂) :
    alphaSet α S₂ ⊆ alphaSet α S₁ := fun _ hp q hq ↦ hp q (h hq)

/-- `doubleAlphaSet α` is monotone with respect to set inclusion. -/
@[gcongr] theorem doubleAlphaSet_mono {α : ℝ} {S₁ S₂ : Set (ℙ 𝕜 V)} (h : S₁ ⊆ S₂) :
    doubleAlphaSet α S₁ ⊆ doubleAlphaSet α S₂ := alphaSet_anti (alphaSet_anti h)

/-- Extensive law for the symmetric Galois polarity: `S ⊆ doubleAlphaSet α S`. -/
theorem subset_doubleAlphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) : S ⊆ doubleAlphaSet α S :=
  fun p hp q hq ↦ (quantumAngle_comm p q).trans (hq p hp)

/-- Triple-application identity `(S^{⟨⟨α⟩⟩})^{⟨α⟩} = S^{⟨α⟩}`. -/
@[simp, grind =] theorem alphaSet_doubleAlphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) :
    alphaSet α (doubleAlphaSet α S) = alphaSet α S :=
  Set.Subset.antisymm (alphaSet_anti (subset_doubleAlphaSet α S))
    (subset_doubleAlphaSet α (alphaSet α S))

/-- Idempotence of the double `α`-set closure operator: `(S^{⟨⟨α⟩⟩})^{⟨⟨α⟩⟩} = S^{⟨⟨α⟩⟩}`. -/
@[simp, grind =] theorem doubleAlphaSet_doubleAlphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) :
    doubleAlphaSet α (doubleAlphaSet α S) = doubleAlphaSet α S := by
  rw [doubleAlphaSet_def, alphaSet_doubleAlphaSet, ← doubleAlphaSet_def]

/-- Every projective `α`-set `alphaSet α S` is closed in `ℙ 𝕜 V`. -/
theorem isClosed_alphaSet (α : ℝ) (S : Set (ℙ 𝕜 V)) : IsClosed (alphaSet α S) := by
  have heq : alphaSet α S = ⋂ q ∈ S, {p : ℙ 𝕜 V | quantumAngle p q = α} := by ext p; simp
  rw [heq]; exact isClosed_biInter fun q _ ↦ isClosed_setOf_quantumAngle_eq q α

/-- Any `α`-set contained in the projectivization of a finite-dimensional submodule `M ≤ V` is
compact. -/
theorem isCompact_alphaSet_of_subset_projectivization {α : ℝ} {S : Set (ℙ 𝕜 V)}
    (M : Submodule 𝕜 V) [FiniteDimensional 𝕜 M]
    (h : alphaSet α S ⊆ (M.projectivization : Set (ℙ 𝕜 V))) : IsCompact (alphaSet α S) :=
  (isCompact_projectivization M).of_isClosed_subset (isClosed_alphaSet α S) h

/-- Equivariance of `alphaSet α` under any bijection preserving `quantumAngle · · = α`. -/
theorem image_alphaSet_of_bij {φ : ℙ 𝕜 V → ℙ 𝕜 W} {α : ℝ} (hφ : Function.Bijective φ)
    (hα : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) (S : Set (ℙ 𝕜 V)) :
    φ '' alphaSet α S = alphaSet α (φ '' S) := by
  ext r; obtain ⟨p, rfl⟩ := hφ.surjective r; simp [hφ.injective.mem_set_image, hα]

/-- Equivariance of `doubleAlphaSet α` under any bijection preserving `quantumAngle · · = α`. -/
theorem image_doubleAlphaSet_of_bij {φ : ℙ 𝕜 V → ℙ 𝕜 W} {α : ℝ} (hφ : Function.Bijective φ)
    (hα : ∀ p q, quantumAngle (φ p) (φ q) = α ↔ quantumAngle p q = α) (S : Set (ℙ 𝕜 V)) :
    φ '' doubleAlphaSet α S = doubleAlphaSet α (φ '' S) := by
  rw [doubleAlphaSet_def, doubleAlphaSet_def, image_alphaSet_of_bij hφ hα,
    image_alphaSet_of_bij hφ hα]

end AlphaSets

section WignerSymmetry
variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- A map `φ : ℙ ℂ H → ℙ ℂ K` is a Wigner symmetry if it is induced on projectivizations either by
`U : H ≃ₗᵢ[ℂ] K` (unitary) or by `U : H ≃ₗᵢ⋆[ℂ] K` (antiunitary). -/
def IsWignerSymmetry (φ : ℙ ℂ H → ℙ ℂ K) : Prop :=
  (∃ U : H ≃ₗᵢ[ℂ] K, φ = map U.toLinearMap U.injective) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] K, φ = map U.toLinearMap U.injective)

/-- Unfolding equation for `Projectivization.IsWignerSymmetry`. -/
theorem isWignerSymmetry_def (φ : ℙ ℂ H → ℙ ℂ K) :
    IsWignerSymmetry φ =
      ((∃ U : H ≃ₗᵢ[ℂ] K, φ = map U.toLinearMap U.injective) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] K, φ = map U.toLinearMap U.injective)) := by rfl

/-- Characterization of `Projectivization.IsWignerSymmetry`. -/
theorem isWignerSymmetry_iff {φ : ℙ ℂ H → ℙ ℂ K} :
    IsWignerSymmetry φ ↔
      (∃ U : H ≃ₗᵢ[ℂ] K, φ = map U.toLinearMap U.injective) ∨
        (∃ U : H ≃ₗᵢ⋆[ℂ] K, φ = map U.toLinearMap U.injective) := by rfl

/-- Every Wigner symmetry is bijective. -/
theorem IsWignerSymmetry.bijective {φ : ℙ ℂ H → ℙ ℂ K} (hφ : IsWignerSymmetry φ) :
    Function.Bijective φ := by
  rcases hφ with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · exact (mapLinearIsometryEquiv U).bijective
  · exact (mapStarLinearIsometryEquiv U).bijective

/-- Every Wigner symmetry preserves `Projectivization.overlap`. -/
theorem IsWignerSymmetry.overlap_eq {φ : ℙ ℂ H → ℙ ℂ K} (hφ : IsWignerSymmetry φ)
    (p q : ℙ ℂ H) : overlap (φ p) (φ q) = overlap p q := by
  rcases hφ with ⟨U, rfl⟩ | ⟨U, rfl⟩ <;> simp

/-- Every Wigner symmetry preserves `Projectivization.quantumAngle`. -/
theorem IsWignerSymmetry.quantumAngle_eq {φ : ℙ ℂ H → ℙ ℂ K} (hφ : IsWignerSymmetry φ)
    (p q : ℙ ℂ H) : quantumAngle (φ p) (φ q) = quantumAngle p q := by
  rw [quantumAngle_def, quantumAngle_def, hφ.overlap_eq]

/-- Every Wigner symmetry commutes with `alphaSet α`. -/
theorem IsWignerSymmetry.image_alphaSet {φ : ℙ ℂ H → ℙ ℂ K} (hφ : IsWignerSymmetry φ)
    (α : ℝ) (S : Set (ℙ ℂ H)) : φ '' alphaSet α S = alphaSet α (φ '' S) :=
  image_alphaSet_of_bij hφ.bijective (fun p q ↦ by rw [hφ.quantumAngle_eq]) S

/-- Every Wigner symmetry commutes with `doubleAlphaSet α`. -/
theorem IsWignerSymmetry.image_doubleAlphaSet {φ : ℙ ℂ H → ℙ ℂ K} (hφ : IsWignerSymmetry φ)
    (α : ℝ) (S : Set (ℙ ℂ H)) : φ '' doubleAlphaSet α S = doubleAlphaSet α (φ '' S) :=
  image_doubleAlphaSet_of_bij hφ.bijective (fun p q ↦ by rw [hφ.quantumAngle_eq]) S

/-- The identity map on `ℙ ℂ H` is a Wigner symmetry. -/
theorem IsWignerSymmetry.id : IsWignerSymmetry (id : ℙ ℂ H → ℙ ℂ H) :=
  Or.inl ⟨LinearIsometryEquiv.refl ℂ H, map_id.symm⟩

/-- Wigner symmetries are closed under composition. -/
theorem IsWignerSymmetry.comp {ψ : ℙ ℂ K → ℙ ℂ L} {φ : ℙ ℂ H → ℙ ℂ K}
    (hψ : IsWignerSymmetry ψ) (hφ : IsWignerSymmetry φ) : IsWignerSymmetry (ψ ∘ φ) := by
  rcases hφ with ⟨U₁, rfl⟩ | ⟨U₁, rfl⟩ <;> rcases hψ with ⟨U₂, rfl⟩ | ⟨U₂, rfl⟩
  · exact Or.inl ⟨U₁.trans U₂, (map_comp U₁.toLinearMap U₁.injective
      U₂.toLinearMap U₂.injective).symm⟩
  · exact Or.inr ⟨U₁.trans U₂, (map_comp U₁.toLinearMap U₁.injective
      U₂.toLinearMap U₂.injective).symm⟩
  · exact Or.inr ⟨U₁.trans U₂, (map_comp U₁.toLinearMap U₁.injective
      U₂.toLinearMap U₂.injective).symm⟩
  · exact Or.inl ⟨U₁.trans U₂, (map_comp U₁.toLinearMap U₁.injective
      U₂.toLinearMap U₂.injective).symm⟩

/-- If `e : ℙ ℂ H ≃ ℙ ℂ K` is a Wigner symmetry, then so is `e.symm`. -/
theorem IsWignerSymmetry.symm_of_equiv {e : ℙ ℂ H ≃ ℙ ℂ K} (he : IsWignerSymmetry e) :
    IsWignerSymmetry e.symm := by
  rcases he with ⟨U, hU⟩ | ⟨U, hU⟩
  · have heq : e = mapLinearIsometryEquiv U := Equiv.ext (congrFun hU)
    exact Or.inl ⟨U.symm, by rw [heq, mapLinearIsometryEquiv_symm]; rfl⟩
  · have heq : e = mapStarLinearIsometryEquiv U := Equiv.ext (congrFun hU)
    exact Or.inr ⟨U.symm, by rw [heq, mapStarLinearIsometryEquiv_symm]; rfl⟩

end WignerSymmetry

/-! ### Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private lemma norm_euclidean_single_complex (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp [PiLp.norm_single]

/-- On `EuclideanSpace ℂ (Fin 2)`, `[e₀]` and `[e₁]` have quantum angle `π / 2`. -/
theorem quantumAngle_euclidean_basis_zero_one :
    quantumAngle
      (mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp))
      (mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)) = Real.pi / 2 := by
  rw [quantumAngle_eq_pi_div_two_iff, isOrthogonal_mk_iff]
  simp

/-- On `EuclideanSpace ℂ (Fin 2)`, `[e₀]` and `[(√2)⁻¹ • (e₀ + e₁)]` have quantum angle `π / 4`. -/
theorem quantumAngle_euclidean_basis_zero_superposition :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    have hsup : ((√2 : ℝ) : ℂ)⁻¹ • (e₀ + e₁) ≠ 0 := by
      refine smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) fun h0 ↦ ?_
      have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
      simp [e₀, e₁] at h00
    quantumAngle (mk ℂ e₀ (by simp [e₀])) (mk ℂ (((√2 : ℝ) : ℂ)⁻¹ • (e₀ + e₁)) hsup) =
      Real.pi / 4 := by
  intro e₀ e₁ hsup
  rw [quantumAngle_eq_iff_overlap_eq (by positivity) (by linarith [Real.pi_pos])]
  have he : mk ℂ (((√2 : ℝ) : ℂ)⁻¹ • (e₀ + e₁)) hsup =
      mk ℂ (e₀ + e₁) (right_ne_zero_of_smul hsup) :=
    (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨((√2 : ℝ) : ℂ)⁻¹, rfl⟩
  rw [he, overlap_mk, Real.cos_pi_div_four]
  have hinner : ⟪e₀, e₀ + e₁⟫_ℂ = 1 := by simp [e₀, e₁]
  have hnorm_sum : ‖e₀ + e₁‖ = √2 := by
    rw [PiLp.norm_eq_of_L2]; simp [e₀, e₁, Fin.sum_univ_two]; norm_num
  rw [hinner, norm_one, norm_euclidean_single_complex 0, hnorm_sum, one_mul, one_div]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp; linarith

/-- On `EuclideanSpace ℂ (Fin 2)`, the `(π / 2)`-set of `{[e₀]}` is `{[e₁]}`. -/
theorem alphaSet_pi_div_two_singleton_euclidean_basis_zero :
    alphaSet (Real.pi / 2)
      ({mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp)} :
        Set (ℙ ℂ (EuclideanSpace ℂ (Fin 2)))) =
      {mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)} := by
  ext p; induction p using ind with | h v hv =>
  rw [alphaSet_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    quantumAngle_eq_pi_div_two_iff, isOrthogonal_comm, isOrthogonal_mk_iff]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [mk_eq_mk_iff']
  refine ⟨fun hv0 ↦ ⟨v 1, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  ext i; fin_cases i
  · simp [hv0]
  · simp

/-- Positive and negative witnesses for `IsOrthogonal` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isOrthogonal_and_not_isOrthogonal_euclidean_two :
    (∃ p q : ℙ ℂ (EuclideanSpace ℂ (Fin 2)), IsOrthogonal p q) ∧
      (∃ p q : ℙ ℂ (EuclideanSpace ℂ (Fin 2)), ¬ IsOrthogonal p q) := by
  let p₀ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp)
  let p₁ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)
  exact ⟨⟨p₀, p₁, quantumAngle_eq_pi_div_two_iff.mp quantumAngle_euclidean_basis_zero_one⟩,
    ⟨p₀, p₀, not_isOrthogonal_self p₀⟩⟩

/-- Positive and negative witnesses for `IsWignerSymmetry` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isWignerSymmetry_and_not_isWignerSymmetry_euclidean_two :
    (∃ φ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → ℙ ℂ (EuclideanSpace ℂ (Fin 2)),
      IsWignerSymmetry φ) ∧
    (∃ ψ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → ℙ ℂ (EuclideanSpace ℂ (Fin 2)),
      ¬ IsWignerSymmetry ψ) := by
  let p₀ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (by simp)
  let p₁ : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) :=
    mk ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp)
  refine ⟨⟨id, IsWignerSymmetry.id⟩, ⟨fun _ ↦ p₀, fun h ↦ ?_⟩⟩
  have horth : IsOrthogonal p₀ p₁ :=
    quantumAngle_eq_pi_div_two_iff.mp quantumAngle_euclidean_basis_zero_one
  have heq : p₀ = p₁ := h.bijective.injective rfl
  rw [heq] at horth; exact not_isOrthogonal_self p₁ horth

end Witnesses
end Projectivization
