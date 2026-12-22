module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import TauCeti.Data.Matrix.DotProduct

/-!
# Euclidean Unit-Sphere Extremization, Planar Harmonics, and Two-by-Two Eigenvalues

Foundational real Euclidean unit-sphere extremization over `I → ℝ` with the standard dot product
`x ⬝ᵥ y`, planar `n`-th harmonic maxima on the unit circle, and closed-form extremal eigenvalues
for real symmetric `2 × 2` matrices. Reuses `Matrix.dotProduct_self_nonneg` from
`TauCeti.Data.Matrix.DotProduct` and `Matrix.IsSymm.maxEigenvalue` /
`Matrix.IsSymm.minEigenvalue` from
`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`.

## Main declarations

* `PaperLib.Matrix.unitDotSphere`: Euclidean unit sphere `{x : I → ℝ | x ⬝ᵥ x = 1}`, coordinate
  forms on `Fin 2` and `Fin 3`, bridge to `Metric.sphere (0 : EuclideanSpace ℝ I) 1`, compactness,
  closedness, nonemptiness, antipodal/orthogonal invariance, and Cauchy–Schwarz dot-product
  inequalities (`PaperLib.Matrix.sq_dotProduct_le_dotProduct_mul`,
  `PaperLib.Matrix.abs_dotProduct_le_sqrt_mul_sqrt`,
  `PaperLib.Matrix.dotProduct_le_sqrt_of_mem_unitDotSphere`).
* `PaperLib.Matrix.isGreatest_image_dotProduct_unitDotSphere`,
  `PaperLib.Matrix.isGreatest_image_abs_dotProduct_unitDotSphere`,
  `PaperLib.Matrix.isLeast_image_dotProduct_unitDotSphere` (with `sSup`/`sInf` forms): linear
  extrema on `PaperLib.Matrix.unitDotSphere I`.
* `PaperLib.Matrix.IsSymm.isGreatest_image_dotProduct_mulVec_unitDotSphere`,
  `PaperLib.Matrix.IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere` (with `sSup`/`sInf`
  forms): Rayleigh-quotient extrema of real symmetric matrices on
  `PaperLib.Matrix.unitDotSphere I`.
* `PaperLib.Matrix.isGreatest_range_cos_sin_mul`, `PaperLib.Matrix.isLeast_range_cos_sin_mul`,
  `PaperLib.Matrix.isGreatest_range_abs_cos_sin_mul`: `n`-th harmonic extrema on `ℝ`, with
  algebraic degree-2 and degree-3 planar harmonic corollaries on
  `{a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}`.
* `PaperLib.Matrix.IsSymm.maxEigenvalue_fin_two`, `PaperLib.Matrix.IsSymm.minEigenvalue_fin_two`,
  `PaperLib.Matrix.IsSymm.isGreatest_dotProduct_mulVec_circle_fin_two`,
  `PaperLib.Matrix.IsSymm.isLeast_dotProduct_mulVec_circle_fin_two` (with `sSup`/`sInf` forms):
  closed-form `2 × 2` symmetric extremal eigenvalues and unit-circle quadratic-form extrema.
* `PaperLib.Matrix.exists_mem_unitDotSphere_fin_two`,
  `PaperLib.Matrix.exists_notMem_unitDotSphere_fin_two`: nontrivial witnesses on `Fin 2`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Euclidean Unit Sphere and Dot-Product Cauchy–Schwarz -/

section UnitDotSphere

/-- The **Euclidean unit sphere** in `I → ℝ`, consisting of vectors `x` with `x ⬝ᵥ x = 1`. -/
def unitDotSphere (I : Type*) [Fintype I] : Set (I → ℝ) := {x | x ⬝ᵥ x = 1}

/-- Definitional unfolding of `PaperLib.Matrix.unitDotSphere`. -/
theorem unitDotSphere_def (I : Type*) [Fintype I] :
    unitDotSphere I = {x : I → ℝ | x ⬝ᵥ x = 1} := by rfl

variable {I : Type*} [Fintype I]

/-- Membership characterization for `PaperLib.Matrix.unitDotSphere`. -/
@[simp, grind =]
theorem mem_unitDotSphere_iff {x : I → ℝ} : x ∈ unitDotSphere I ↔ x ⬝ᵥ x = 1 := by exact Iff.rfl

/-- Coordinate characterization of `PaperLib.Matrix.unitDotSphere (Fin 2)`. -/
theorem mem_unitDotSphere_fin_two_iff {x : Fin 2 → ℝ} :
    x ∈ unitDotSphere (Fin 2) ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  simp only [mem_unitDotSphere_iff, dotProduct, Fin.sum_univ_two, sq]

/-- Coordinate characterization of `PaperLib.Matrix.unitDotSphere (Fin 3)`. -/
theorem mem_unitDotSphere_fin_three_iff {x : Fin 3 → ℝ} :
    x ∈ unitDotSphere (Fin 3) ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  simp only [mem_unitDotSphere_iff, dotProduct, Fin.sum_univ_three, sq]

/-- Set equality identifying `PaperLib.Matrix.unitDotSphere (Fin 2)` with the algebraic unit
circle. -/
theorem unitDotSphere_fin_two_eq :
    unitDotSphere (Fin 2) = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} :=
  Set.ext fun _ ↦ mem_unitDotSphere_fin_two_iff

/-- Bridge between `Metric.sphere 0 1` in `EuclideanSpace ℝ I` and
`PaperLib.Matrix.unitDotSphere I`. -/
theorem toLp_mem_sphere_iff_mem_unitDotSphere {x : I → ℝ} :
    WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 ↔ x ∈ unitDotSphere I := by
  rw [Metric.mem_sphere, dist_zero_right, mem_unitDotSphere_iff]
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]
  exact ⟨fun h ↦ by rw [← hsq, h, one_pow],
    fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 x), hsq.trans h]⟩

/-- `PaperLib.Matrix.unitDotSphere I` is compact in the product topology on `I → ℝ`. -/
theorem isCompact_unitDotSphere : IsCompact (unitDotSphere I) := by
  have himg : WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℝ I) 1 = unitDotSphere I := by
    ext x
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ toLp_mem_sphere_iff_mem_unitDotSphere.mp hy,
      fun hx ↦ ⟨WithLp.toLp 2 x, toLp_mem_sphere_iff_mem_unitDotSphere.mpr hx, rfl⟩⟩
  rw [← himg]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℝ))

/-- `PaperLib.Matrix.unitDotSphere I` is closed in `I → ℝ`. -/
theorem isClosed_unitDotSphere : IsClosed (unitDotSphere I) := isCompact_unitDotSphere.isClosed

/-- Every standard basis vector `Pi.single i 1` lies in `PaperLib.Matrix.unitDotSphere I`. -/
theorem single_one_mem_unitDotSphere [DecidableEq I] (i : I) :
    Pi.single i (1 : ℝ) ∈ unitDotSphere I := by
  simp [dotProduct, Pi.single_apply]

/-- For every nonempty finite index type `I`, `PaperLib.Matrix.unitDotSphere I` is nonempty. -/
theorem nonempty_unitDotSphere [Nonempty I] : (unitDotSphere I).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨Pi.single i 1, single_one_mem_unitDotSphere i⟩

/-- Antipodal invariance of `PaperLib.Matrix.unitDotSphere I`: `-x` is unit iff `x` is unit. -/
theorem neg_mem_unitDotSphere_iff {x : I → ℝ} : -x ∈ unitDotSphere I ↔ x ∈ unitDotSphere I := by
  simp only [mem_unitDotSphere_iff, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Every element of `PaperLib.Matrix.unitDotSphere I` is nonzero. -/
theorem ne_zero_of_mem_unitDotSphere {x : I → ℝ} (hx : x ∈ unitDotSphere I) : x ≠ 0 := by
  intro h0
  rw [mem_unitDotSphere_iff, h0, zero_dotProduct] at hx
  exact zero_ne_one hx

/-- Any matrix `Q` satisfying `Qᵀ * Q = 1` preserves membership in
`PaperLib.Matrix.unitDotSphere I`. -/
theorem mulVec_mem_unitDotSphere_iff_of_transpose_mul_self [DecidableEq I] {Q : Matrix I I ℝ}
    (hQ : Qᵀ * Q = 1) (x : I → ℝ) :
    Q *ᵥ x ∈ unitDotSphere I ↔ x ∈ unitDotSphere I := by
  simp only [mem_unitDotSphere_iff]
  have hdot : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
        = (x ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ x) := by rw [vecMul_transpose]
      _ = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := by rw [← dotProduct_mulVec]
      _ = x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hQ, one_mulVec]
  rw [hdot]

/-- Every real orthogonal matrix (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`) maps
`PaperLib.Matrix.unitDotSphere I` onto itself. -/
theorem image_mulVec_unitDotSphere_of_orthogonal [DecidableEq I] {Q : Matrix I I ℝ}
    (hQl : Qᵀ * Q = 1) (hQr : Q * Qᵀ = 1) :
    (Q *ᵥ ·) '' unitDotSphere I = unitDotSphere I := by
  ext y
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQl x).mpr hx,
    fun hy ↦ ?_⟩
  have hQT : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa only [transpose_transpose] using hQr
  refine ⟨Qᵀ *ᵥ y, (mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQT y).mpr hy, ?_⟩
  dsimp only
  rw [mulVec_mulVec, hQr, one_mulVec]

/-- Squared Cauchy–Schwarz inequality for dot products over any strictly ordered commutative
ring: `(u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)`. -/
theorem sq_dotProduct_le_dotProduct_mul {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (u v : I → R) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Square-root Cauchy–Schwarz inequality: `|u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v)`. -/
theorem abs_dotProduct_le_sqrt_mul_sqrt (u v : I → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt (sq_dotProduct_le_dotProduct_mul u v)

/-- For any unit vector `x ∈ PaperLib.Matrix.unitDotSphere I`, `|v ⬝ᵥ x| ≤ √(v ⬝ᵥ v)`. -/
theorem abs_dotProduct_le_sqrt_of_mem_unitDotSphere {v x : I → ℝ} (hx : x ∈ unitDotSphere I) :
    |v ⬝ᵥ x| ≤ Real.sqrt (v ⬝ᵥ v) := by
  have h := abs_dotProduct_le_sqrt_mul_sqrt v x
  rwa [mem_unitDotSphere_iff.mp hx, Real.sqrt_one, mul_one] at h

/-- For any unit vector `x ∈ PaperLib.Matrix.unitDotSphere I`, `v ⬝ᵥ x ≤ √(v ⬝ᵥ v)`. -/
theorem dotProduct_le_sqrt_of_mem_unitDotSphere {v x : I → ℝ} (hx : x ∈ unitDotSphere I) :
    v ⬝ᵥ x ≤ Real.sqrt (v ⬝ᵥ v) :=
  (le_abs_self _).trans (abs_dotProduct_le_sqrt_of_mem_unitDotSphere hx)

end UnitDotSphere

/-! ### Linear Maximization on `unitDotSphere` -/

section LinearMax

variable {I : Type*} [Fintype I]

private lemma dotProduct_self_pos_of_ne_zero {v : I → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv

/-- Scaling any nonzero vector `v : I → ℝ` by `(√(v ⬝ᵥ v))⁻¹` yields a unit vector in
`PaperLib.Matrix.unitDotSphere I`. -/
theorem smul_inv_sqrt_dotProduct_mem_unitDotSphere {v : I → ℝ} (hv : v ≠ 0) :
    (Real.sqrt (v ⬝ᵥ v))⁻¹ • v ∈ unitDotSphere I := by
  have hvpos := dotProduct_self_pos_of_ne_zero hv
  rw [mem_unitDotSphere_iff, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  set r := Real.sqrt (v ⬝ᵥ v)
  have hsq : v ⬝ᵥ v = r ^ 2 := (Real.sq_sqrt hvpos.le).symm
  have hne : r ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  rw [hsq]; field_simp [hne]

variable [Nonempty I]

/-- The maximum of `x ↦ v ⬝ᵥ x` over `PaperLib.Matrix.unitDotSphere I` is attained and
equals `√(v ⬝ᵥ v)`. -/
theorem isGreatest_image_dotProduct_unitDotSphere (v : I → ℝ) :
    IsGreatest ((fun x ↦ v ⬝ᵥ x) '' unitDotSphere I) (Real.sqrt (v ⬝ᵥ v)) := by
  refine ⟨?_, fun _ ⟨x, hx, h⟩ ↦ h ▸ dotProduct_le_sqrt_of_mem_unitDotSphere hx⟩
  by_cases hv : v = 0
  · subst hv; obtain ⟨x, hx⟩ := nonempty_unitDotSphere (I := I); exact ⟨x, hx, by simp⟩
  · refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v, smul_inv_sqrt_dotProduct_mem_unitDotSphere hv, ?_⟩
    have hvpos := dotProduct_self_pos_of_ne_zero hv
    dsimp only; rw [dotProduct_smul, smul_eq_mul]
    set r := Real.sqrt (v ⬝ᵥ v)
    have hsq : v ⬝ᵥ v = r ^ 2 := (Real.sq_sqrt hvpos.le).symm
    have hne : r ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
    rw [hsq]; field_simp [hne]

/-- Closed-form supremum of `x ↦ v ⬝ᵥ x` over `PaperLib.Matrix.unitDotSphere I`. -/
theorem sSup_image_dotProduct_unitDotSphere (v : I → ℝ) :
    sSup ((fun x ↦ v ⬝ᵥ x) '' unitDotSphere I) = Real.sqrt (v ⬝ᵥ v) :=
  (isGreatest_image_dotProduct_unitDotSphere v).csSup_eq

/-- The maximum of `x ↦ |v ⬝ᵥ x|` over `PaperLib.Matrix.unitDotSphere I` is attained and
equals `√(v ⬝ᵥ v)`. -/
theorem isGreatest_image_abs_dotProduct_unitDotSphere (v : I → ℝ) :
    IsGreatest ((fun x ↦ |v ⬝ᵥ x|) '' unitDotSphere I) (Real.sqrt (v ⬝ᵥ v)) := by
  refine ⟨?_, fun _ ⟨x, hx, h⟩ ↦ h ▸ abs_dotProduct_le_sqrt_of_mem_unitDotSphere hx⟩
  obtain ⟨x, hx, hval⟩ := (isGreatest_image_dotProduct_unitDotSphere v).1
  dsimp only at hval
  exact ⟨x, hx, by dsimp only; rw [hval, abs_of_nonneg (Real.sqrt_nonneg _)]⟩

/-- Closed-form supremum of `x ↦ |v ⬝ᵥ x|` over `PaperLib.Matrix.unitDotSphere I`. -/
theorem sSup_image_abs_dotProduct_unitDotSphere (v : I → ℝ) :
    sSup ((fun x ↦ |v ⬝ᵥ x|) '' unitDotSphere I) = Real.sqrt (v ⬝ᵥ v) :=
  (isGreatest_image_abs_dotProduct_unitDotSphere v).csSup_eq

/-- The minimum of `x ↦ v ⬝ᵥ x` over `PaperLib.Matrix.unitDotSphere I` is attained and
equals `-√(v ⬝ᵥ v)`. -/
theorem isLeast_image_dotProduct_unitDotSphere (v : I → ℝ) :
    IsLeast ((fun x ↦ v ⬝ᵥ x) '' unitDotSphere I) (-Real.sqrt (v ⬝ᵥ v)) := by
  refine ⟨?_, fun _ ⟨x, hx, h⟩ ↦
    h ▸ neg_le_of_abs_le (abs_dotProduct_le_sqrt_of_mem_unitDotSphere hx)⟩
  obtain ⟨x, hx, hval⟩ := (isGreatest_image_dotProduct_unitDotSphere v).1
  dsimp only at hval
  exact ⟨-x, neg_mem_unitDotSphere_iff.mpr hx, by dsimp only; rw [dotProduct_neg, hval]⟩

/-- Closed-form infimum of `x ↦ v ⬝ᵥ x` over `PaperLib.Matrix.unitDotSphere I`. -/
theorem sInf_image_dotProduct_unitDotSphere (v : I → ℝ) :
    sInf ((fun x ↦ v ⬝ᵥ x) '' unitDotSphere I) = -Real.sqrt (v ⬝ᵥ v) :=
  (isLeast_image_dotProduct_unitDotSphere v).csInf_eq

end LinearMax

/-! ### Rayleigh-Quotient Extrema on `unitDotSphere` -/

section RayleighSphere

variable {I : Type*} [Fintype I] [Nonempty I] {A : Matrix I I ℝ}

/-- The maximum of `x ↦ x ⬝ᵥ A *ᵥ x` over `PaperLib.Matrix.unitDotSphere I` is attained and
equals `hA.maxEigenvalue`. -/
theorem IsSymm.isGreatest_image_dotProduct_mulVec_unitDotSphere (hA : A.IsSymm) :
    IsGreatest ((fun x ↦ x ⬝ᵥ A *ᵥ x) '' unitDotSphere I) hA.maxEigenvalue := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    exact ⟨v, hv1, by dsimp only; rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hA.dotProduct_mulVec_le_maxEigenvalue_mul x
    rwa [mem_unitDotSphere_iff.mp hx, mul_one] at h

/-- Closed-form supremum of `x ↦ x ⬝ᵥ A *ᵥ x` over `PaperLib.Matrix.unitDotSphere I`. -/
theorem IsSymm.sSup_image_dotProduct_mulVec_unitDotSphere (hA : A.IsSymm) :
    sSup ((fun x ↦ x ⬝ᵥ A *ᵥ x) '' unitDotSphere I) = hA.maxEigenvalue :=
  (IsSymm.isGreatest_image_dotProduct_mulVec_unitDotSphere hA).csSup_eq

/-- The minimum of `x ↦ x ⬝ᵥ A *ᵥ x` over `PaperLib.Matrix.unitDotSphere I` is attained and
equals `hA.minEigenvalue`. -/
theorem IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere (hA : A.IsSymm) :
    IsLeast ((fun x ↦ x ⬝ᵥ A *ᵥ x) '' unitDotSphere I) hA.minEigenvalue := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    exact ⟨v, hv1, by dsimp only; rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hA.minEigenvalue_mul_dotProduct_le x
    rwa [mem_unitDotSphere_iff.mp hx, mul_one] at h

/-- Closed-form infimum of `x ↦ x ⬝ᵥ A *ᵥ x` over `PaperLib.Matrix.unitDotSphere I`. -/
theorem IsSymm.sInf_image_dotProduct_mulVec_unitDotSphere (hA : A.IsSymm) :
    sInf ((fun x ↦ x ⬝ᵥ A *ᵥ x) '' unitDotSphere I) = hA.minEigenvalue :=
  (IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere hA).csInf_eq

end RayleighSphere

/-! ### Planar Harmonic Extrema on the Unit Circle -/

section PlanarHarmonics

private lemma exists_cos_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = x ∧ Real.sin φ = y := by
  have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_lo hx_hi
  have hsin : Real.sin (Real.arccos x) = |y| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, hcos, by rw [hsin, abs_of_nonneg hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, hcos],
      by rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hy), neg_neg]⟩

private lemma image_circle_eq_range_cos_sin (f : (Fin 2 → ℝ) → ℝ) :
    f '' {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1} =
      Set.range fun θ : ℝ ↦ f ![Real.cos θ, Real.sin θ] := by
  ext y
  refine ⟨?_, fun ⟨θ, h⟩ ↦ ⟨![Real.cos θ, Real.sin θ], Real.cos_sq_add_sin_sq θ, h⟩⟩
  rintro ⟨a, ha, rfl⟩
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin_eq ha
  exact ⟨θ, congrArg f (by ext i; fin_cases i <;> assumption)⟩

private lemma abs_cos_sin_comb_le (c s α : ℝ) :
    |c * Real.cos α + s * Real.sin α| ≤ Real.sqrt (c ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hcs := Real.cos_sq_add_sin_sq α
  nlinarith [sq_nonneg (c * Real.sin α - s * Real.cos α)]

private lemma cos_two_mul_nat_eq (θ : ℝ) :
    Real.cos ((2 : ℕ) * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
  push_cast; rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq θ]

private lemma sin_two_mul_nat_eq (θ : ℝ) :
    Real.sin ((2 : ℕ) * θ) = 2 * Real.cos θ * Real.sin θ := by
  push_cast; rw [Real.sin_two_mul]; ring

private lemma cos_three_mul_eq (θ : ℝ) :
    Real.cos (3 * θ) = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by
  rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination Real.cos θ * Real.cos_sq_add_sin_sq θ

private lemma sin_three_mul_eq (θ : ℝ) :
    Real.sin (3 * θ) = 3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3 := by
  rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination Real.sin θ * Real.cos_sq_add_sin_sq θ

/-- For any nonzero natural harmonic order `n ≠ 0` and real coefficients `c, s`, the maximum of
`θ ↦ c * cos (n * θ) + s * sin (n * θ)` over `ℝ` is attained and equals `√(c² + s²)`. -/
theorem isGreatest_range_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    IsGreatest (Set.range fun θ : ℝ ↦ c * Real.cos (n * θ) + s * Real.sin (n * θ))
      (Real.sqrt (c ^ 2 + s ^ 2)) := by
  refine ⟨?_, fun _ ⟨θ, h⟩ ↦ h ▸ (le_abs_self _).trans (abs_cos_sin_comb_le c s (n * θ))⟩
  by_cases hr : c ^ 2 + s ^ 2 = 0
  · have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg s]
    have hs : s = 0 := by nlinarith [sq_nonneg c, sq_nonneg s]
    exact ⟨0, by simp [hc, hs]⟩
  · have hr_pos : 0 < c ^ 2 + s ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    set r := Real.sqrt (c ^ 2 + s ^ 2)
    have hr_gt : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hsq : r ^ 2 = c ^ 2 + s ^ 2 := Real.sq_sqrt hr_pos.le
    have hunit : (c / r) ^ 2 + (s / r) ^ 2 = 1 := by field_simp [hr_gt.ne']; linarith
    obtain ⟨φ, hc, hs⟩ := exists_cos_sin_eq hunit
    refine ⟨φ / n, ?_⟩
    dsimp only; rw [mul_div_cancel₀ φ (Nat.cast_ne_zero.mpr hn), hc, hs]
    field_simp [hr_gt.ne']; linarith

/-- Closed-form supremum of `θ ↦ c * cos (n * θ) + s * sin (n * θ)` over `ℝ` for `n ≠ 0`. -/
theorem sSup_range_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    sSup (Set.range fun θ : ℝ ↦ c * Real.cos (n * θ) + s * Real.sin (n * θ)) =
      Real.sqrt (c ^ 2 + s ^ 2) :=
  (isGreatest_range_cos_sin_mul hn c s).csSup_eq

/-- For any nonzero natural harmonic order `n ≠ 0` and real coefficients `c, s`, the minimum of
`θ ↦ c * cos (n * θ) + s * sin (n * θ)` over `ℝ` is attained and equals `-√(c² + s²)`. -/
theorem isLeast_range_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    IsLeast (Set.range fun θ : ℝ ↦ c * Real.cos (n * θ) + s * Real.sin (n * θ))
      (-Real.sqrt (c ^ 2 + s ^ 2)) := by
  have hneg := isGreatest_range_cos_sin_mul hn (-c) (-s)
  refine ⟨?_, fun _ ⟨θ, h⟩ ↦ h ▸ neg_le_of_abs_le (abs_cos_sin_comb_le c s (n * θ))⟩
  obtain ⟨θ, hθ⟩ := hneg.1
  dsimp only at hθ
  rw [show (-c) ^ 2 + (-s) ^ 2 = c ^ 2 + s ^ 2 by ring] at hθ
  exact ⟨θ, by dsimp only; linarith⟩

/-- Closed-form infimum of `θ ↦ c * cos (n * θ) + s * sin (n * θ)` over `ℝ` for `n ≠ 0`. -/
theorem sInf_range_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    sInf (Set.range fun θ : ℝ ↦ c * Real.cos (n * θ) + s * Real.sin (n * θ)) =
      -Real.sqrt (c ^ 2 + s ^ 2) :=
  (isLeast_range_cos_sin_mul hn c s).csInf_eq

/-- For any nonzero natural harmonic order `n ≠ 0` and real coefficients `c, s`, the maximum of
`θ ↦ |c * cos (n * θ) + s * sin (n * θ)|` over `ℝ` is attained and equals `√(c² + s²)`. -/
theorem isGreatest_range_abs_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    IsGreatest (Set.range fun θ : ℝ ↦ |c * Real.cos (n * θ) + s * Real.sin (n * θ)|)
      (Real.sqrt (c ^ 2 + s ^ 2)) := by
  refine ⟨?_, fun _ ⟨θ, h⟩ ↦ h ▸ abs_cos_sin_comb_le c s (n * θ)⟩
  obtain ⟨θ, hθ⟩ := (isGreatest_range_cos_sin_mul hn c s).1
  dsimp only at hθ
  exact ⟨θ, by dsimp only; rw [hθ, abs_of_nonneg (Real.sqrt_nonneg _)]⟩

/-- Closed-form supremum of `θ ↦ |c * cos (n * θ) + s * sin (n * θ)|` over `ℝ` for `n ≠ 0`. -/
theorem sSup_range_abs_cos_sin_mul {n : ℕ} (hn : n ≠ 0) (c s : ℝ) :
    sSup (Set.range fun θ : ℝ ↦ |c * Real.cos (n * θ) + s * Real.sin (n * θ)|) =
      Real.sqrt (c ^ 2 + s ^ 2) :=
  (isGreatest_range_abs_cos_sin_mul hn c s).csSup_eq

/-- Degree-2 planar harmonic maximum on `{a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}`:
`|c * (a 0 ^ 2 - a 1 ^ 2) + s * (2 * a 0 * a 1)|` attains maximum `√(c² + s²)`. -/
theorem isGreatest_abs_planar_deg2_harmonic_circle (c s : ℝ) :
    IsGreatest
      ((fun a : Fin 2 → ℝ ↦ |c * (a 0 ^ 2 - a 1 ^ 2) + s * (2 * a 0 * a 1)|) ''
        {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1})
      (Real.sqrt (c ^ 2 + s ^ 2)) := by
  rw [image_circle_eq_range_cos_sin]
  simpa only [cons_val_zero, cons_val_one, ← cos_two_mul_nat_eq,
    ← sin_two_mul_nat_eq] using isGreatest_range_abs_cos_sin_mul (n := 2) two_ne_zero c s

/-- Closed-form supremum of `|c * (a 0 ^ 2 - a 1 ^ 2) + s * (2 * a 0 * a 1)|` on the unit
circle `{a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}`. -/
theorem sSup_abs_planar_deg2_harmonic_circle (c s : ℝ) :
    sSup ((fun a : Fin 2 → ℝ ↦ |c * (a 0 ^ 2 - a 1 ^ 2) + s * (2 * a 0 * a 1)|) ''
      {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}) = Real.sqrt (c ^ 2 + s ^ 2) :=
  (isGreatest_abs_planar_deg2_harmonic_circle c s).csSup_eq

/-- Degree-3 planar harmonic maximum on `{a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}`:
`|c * (a 0 ^ 3 - 3 * a 0 * a 1 ^ 2) + s * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3)|` attains maximum
`√(c² + s²)`. -/
theorem isGreatest_abs_planar_deg3_harmonic_circle (c s : ℝ) :
    IsGreatest
      ((fun a : Fin 2 → ℝ ↦
        |c * (a 0 ^ 3 - 3 * a 0 * a 1 ^ 2) + s * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3)|) ''
        {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1})
      (Real.sqrt (c ^ 2 + s ^ 2)) := by
  rw [image_circle_eq_range_cos_sin]
  have hfun : (fun θ : ℝ ↦
      |c * (Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2) +
        s * (3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3)|) =
      (fun θ : ℝ ↦ |c * Real.cos ((3 : ℕ) * θ) + s * Real.sin ((3 : ℕ) * θ)|) := by
    funext θ; norm_num [cos_three_mul_eq, sin_three_mul_eq]
  simpa only [cons_val_zero, cons_val_one, hfun] using
    isGreatest_range_abs_cos_sin_mul (n := 3) (by decide) c s

/-- Closed-form supremum of
`|c * (a 0 ^ 3 - 3 * a 0 * a 1 ^ 2) + s * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3)|` on the unit circle. -/
theorem sSup_abs_planar_deg3_harmonic_circle (c s : ℝ) :
    sSup ((fun a : Fin 2 → ℝ ↦
      |c * (a 0 ^ 3 - 3 * a 0 * a 1 ^ 2) + s * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3)|) ''
      {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}) = Real.sqrt (c ^ 2 + s ^ 2) :=
  (isGreatest_abs_planar_deg3_harmonic_circle c s).csSup_eq

/-- Reordered difference form of the degree-3 planar harmonic maximum on the unit circle:
`|c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3) - s * (3 * a 0 * a 1 ^ 2 - a 0 ^ 3)|` attains maximum
`√(c² + s²)`. -/
theorem isGreatest_abs_planar_deg3_harmonic_sub_circle (c s : ℝ) :
    IsGreatest
      ((fun a : Fin 2 → ℝ ↦
        |c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3) - s * (3 * a 0 * a 1 ^ 2 - a 0 ^ 3)|) ''
        {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1})
      (Real.sqrt (c ^ 2 + s ^ 2)) := by
  have heq : (fun a : Fin 2 → ℝ ↦
      |c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3) - s * (3 * a 0 * a 1 ^ 2 - a 0 ^ 3)|) =
      (fun a : Fin 2 → ℝ ↦
        |s * (a 0 ^ 3 - 3 * a 0 * a 1 ^ 2) + c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3)|) := by
    funext a; congr 1; ring
  rw [heq, add_comm (c ^ 2) (s ^ 2)]
  exact isGreatest_abs_planar_deg3_harmonic_circle s c

/-- Closed-form supremum of
`|c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3) - s * (3 * a 0 * a 1 ^ 2 - a 0 ^ 3)|` on the unit circle. -/
theorem sSup_abs_planar_deg3_harmonic_sub_circle (c s : ℝ) :
    sSup ((fun a : Fin 2 → ℝ ↦
      |c * (3 * a 0 ^ 2 * a 1 - a 1 ^ 3) - s * (3 * a 0 * a 1 ^ 2 - a 0 ^ 3)|) ''
      {a : Fin 2 → ℝ | a 0 ^ 2 + a 1 ^ 2 = 1}) = Real.sqrt (c ^ 2 + s ^ 2) :=
  (isGreatest_abs_planar_deg3_harmonic_sub_circle c s).csSup_eq

end PlanarHarmonics

/-! ### Closed-Form `2 × 2` Real Symmetric Extremal Eigenvalues -/

section FinTwoEigenvalues

private lemma IsSymm.dotProduct_mulVec_cos_sin_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (θ : ℝ) :
    ![Real.cos θ, Real.sin θ] ⬝ᵥ M *ᵥ ![Real.cos θ, Real.sin θ] =
      (M 0 0 + M 1 1) / 2 +
        ((M 0 0 - M 1 1) / 2 * Real.cos ((2 : ℕ) * θ) +
          M 0 1 * Real.sin ((2 : ℕ) * θ)) := by
  have hsym : M 1 0 = M 0 1 := by simpa [transpose_apply] using congrFun (congrFun hM.eq 0) 1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, cons_val_zero, cons_val_one, hsym]
  rw [cos_two_mul_nat_eq, sin_two_mul_nat_eq]
  linear_combination ((M 0 0 + M 1 1) / 2) * Real.cos_sq_add_sin_sq θ

private lemma sqrt_half_diff_sq_add_sq (a b d : ℝ) :
    Real.sqrt (((a - b) / 2) ^ 2 + d ^ 2) = Real.sqrt ((a - b) ^ 2 + 4 * d ^ 2) / 2 := by
  have hinner : ((a - b) / 2) ^ 2 + d ^ 2 = ((a - b) ^ 2 + 4 * d ^ 2) / 4 := by ring
  rw [hinner, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Maximum of `x ↦ x ⬝ᵥ M *ᵥ x` of a real symmetric `2 × 2` matrix `M` over the unit circle
`{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}`. -/
theorem IsSymm.isGreatest_dotProduct_mulVec_circle_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) :
    IsGreatest
      ((fun x : Fin 2 → ℝ ↦ x ⬝ᵥ M *ᵥ x) '' {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1})
      ((M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2) := by
  rw [image_circle_eq_range_cos_sin]
  have hmax := isGreatest_range_cos_sin_mul (n := 2) two_ne_zero ((M 0 0 - M 1 1) / 2) (M 0 1)
  have hsqrt := sqrt_half_diff_sq_add_sq (M 0 0) (M 1 1) (M 0 1)
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := hmax.1
    dsimp only at hθ
    exact ⟨θ, by
      dsimp only
      rw [IsSymm.dotProduct_mulVec_cos_sin_fin_two hM θ, hθ, hsqrt]
      ring⟩
  · rintro _ ⟨θ, rfl⟩
    have hle : (M 0 0 - M 1 1) / 2 * Real.cos ((2 : ℕ) * θ) + M 0 1 * Real.sin ((2 : ℕ) * θ) ≤
        Real.sqrt (((M 0 0 - M 1 1) / 2) ^ 2 + M 0 1 ^ 2) := hmax.2 ⟨θ, rfl⟩
    dsimp only; rw [IsSymm.dotProduct_mulVec_cos_sin_fin_two hM θ]; linarith [hsqrt]

/-- Closed-form supremum of `x ↦ x ⬝ᵥ M *ᵥ x` over `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}` for
a real symmetric `2 × 2` matrix `M`. -/
theorem IsSymm.sSup_dotProduct_mulVec_circle_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) :
    sSup ((fun x : Fin 2 → ℝ ↦ x ⬝ᵥ M *ᵥ x) '' {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}) =
      (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 :=
  (IsSymm.isGreatest_dotProduct_mulVec_circle_fin_two hM).csSup_eq

/-- Minimum of `x ↦ x ⬝ᵥ M *ᵥ x` of a real symmetric `2 × 2` matrix `M` over the unit circle
`{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}`. -/
theorem IsSymm.isLeast_dotProduct_mulVec_circle_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) :
    IsLeast
      ((fun x : Fin 2 → ℝ ↦ x ⬝ᵥ M *ᵥ x) '' {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1})
      ((M 0 0 + M 1 1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2) := by
  rw [image_circle_eq_range_cos_sin]
  have hmin := isLeast_range_cos_sin_mul (n := 2) two_ne_zero ((M 0 0 - M 1 1) / 2) (M 0 1)
  have hsqrt := sqrt_half_diff_sq_add_sq (M 0 0) (M 1 1) (M 0 1)
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := hmin.1
    dsimp only at hθ
    exact ⟨θ, by
      dsimp only
      rw [IsSymm.dotProduct_mulVec_cos_sin_fin_two hM θ, hθ, hsqrt]
      ring⟩
  · rintro _ ⟨θ, rfl⟩
    have hle : -Real.sqrt (((M 0 0 - M 1 1) / 2) ^ 2 + M 0 1 ^ 2) ≤
        (M 0 0 - M 1 1) / 2 * Real.cos ((2 : ℕ) * θ) + M 0 1 * Real.sin ((2 : ℕ) * θ) :=
      hmin.2 ⟨θ, rfl⟩
    dsimp only; rw [IsSymm.dotProduct_mulVec_cos_sin_fin_two hM θ]; linarith [hsqrt]

/-- Closed-form infimum of `x ↦ x ⬝ᵥ M *ᵥ x` over `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}` for
a real symmetric `2 × 2` matrix `M`. -/
theorem IsSymm.sInf_dotProduct_mulVec_circle_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) :
    sInf ((fun x : Fin 2 → ℝ ↦ x ⬝ᵥ M *ᵥ x) '' {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}) =
      (M 0 0 + M 1 1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 :=
  (IsSymm.isLeast_dotProduct_mulVec_circle_fin_two hM).csInf_eq

/-- Closed-form largest eigenvalue of a real symmetric `2 × 2` matrix:
`λ_max(M) = (M 0 0 + M 1 1 + √((M 0 0 - M 1 1)² + 4 * M 0 1²)) / 2`. -/
theorem IsSymm.maxEigenvalue_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    hM.maxEigenvalue =
      (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 := by
  have h1 := IsSymm.isGreatest_image_dotProduct_mulVec_unitDotSphere hM
  rw [unitDotSphere_fin_two_eq] at h1
  exact h1.unique (IsSymm.isGreatest_dotProduct_mulVec_circle_fin_two hM)

/-- Closed-form smallest eigenvalue of a real symmetric `2 × 2` matrix:
`λ_min(M) = (M 0 0 + M 1 1 - √((M 0 0 - M 1 1)² + 4 * M 0 1²)) / 2`. -/
theorem IsSymm.minEigenvalue_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue =
      (M 0 0 + M 1 1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 := by
  have h1 := IsSymm.isLeast_image_dotProduct_mulVec_unitDotSphere hM
  rw [unitDotSphere_fin_two_eq] at h1
  exact h1.unique (IsSymm.isLeast_dotProduct_mulVec_circle_fin_two hM)

end FinTwoEigenvalues

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for `PaperLib.Matrix.unitDotSphere (Fin 2)` using `![3 / 5, 4 / 5]`. -/
theorem exists_mem_unitDotSphere_fin_two : ∃ x : Fin 2 → ℝ, x ∈ unitDotSphere (Fin 2) :=
  ⟨![(3 : ℝ) / 5, 4 / 5], by rw [mem_unitDotSphere_fin_two_iff]; norm_num⟩

/-- Negative witness for `PaperLib.Matrix.unitDotSphere (Fin 2)` using the nonzero vector
`![1, 1]`. -/
theorem exists_notMem_unitDotSphere_fin_two : ∃ x : Fin 2 → ℝ, x ∉ unitDotSphere (Fin 2) :=
  ⟨![(1 : ℝ), 1], by rw [mem_unitDotSphere_fin_two_iff]; norm_num⟩

-- Non-diagonal witness for `PaperLib.Matrix.IsSymm.maxEigenvalue_fin_two` and
-- `PaperLib.Matrix.IsSymm.minEigenvalue_fin_two`: `![![1, 2], ![2, 1]]` has off-diagonal entry
-- `2 ≠ 0`, `maxEigenvalue = 3`, and `minEigenvalue = -1`.
example :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm),
      M = _root_.Matrix.of ![![(1 : ℝ), 2], ![2, 1]] ∧
      M 0 1 ≠ 0 ∧ hM.maxEigenvalue = 3 ∧ hM.minEigenvalue = -1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have h16 : Real.sqrt (((1 : ℝ) - 1) ^ 2 + 4 * (2 : ℝ) ^ 2) = 4 := by
    rw [show ((1 : ℝ) - 1) ^ 2 + 4 * 2 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨M, hM, rfl, by simp [M], ?_, ?_⟩
  · rw [IsSymm.maxEigenvalue_fin_two hM]
    simp only [M, of_apply, cons_val_zero, cons_val_one, h16]
    norm_num
  · rw [IsSymm.minEigenvalue_fin_two hM]
    simp only [M, of_apply, cons_val_zero, cons_val_one, h16]
    norm_num

end Witnesses

end PaperLib.Matrix
