module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Planar Gauge Normalization, Squared-Distance Compaction, and 4-Anchor TDOA Trilateration

Reusable Euclidean planar distance-geometry and trilateration infrastructure on
`EuclideanSpace ℝ (Fin 2)`:

* **Planar rigid-motion gauge normalization**: bundled direct planar rigid motions
  `EuclideanGeometry.planarRotAffine` and gauge normalization placing any two planar points
  `p₀, p₁` at `0` and `(dist p₀ p₁, 0)` (with optional upper half-plane reflection for a third
  point).
* **Squared-distance compaction matrices**: the double-centered squared-distance compaction matrix
  `EuclideanGeometry.compactionMatrix` and displacement matrix `EuclideanGeometry.dispMatrix`,
  bilinear factorization `compactionMatrix(d²) = -2 • (dispMatrix r * (dispMatrix s)ᵀ)`,
  rank upper bound `≤ 2`, and exact rank `= 2` characterization under non-collinearity.
* **4-anchor unknown-offset TDOA trilateration**: closed-form `3 × 3` linear system
  `EuclideanGeometry.tdoaTrilaterationMatrix` / `EuclideanGeometry.tdoaTrilaterationRhs`,
  `EuclideanGeometry.trilaterateTDOAFourAnchors`, exact recovery and uniqueness under
  `det ≠ 0`, and non-collinear `det ≠ 0` and `det = 0` witnesses.

## Main declarations

* `EuclideanGeometry.planarRotAffine`,
  `EuclideanGeometry.exists_planarRotAffine_map_zero_and_apply_one_eq_zero`,
  `EuclideanGeometry.exists_affineIsometryEquiv_map_zero_and_apply_one_eq_zero`.
* `EuclideanGeometry.compactionMatrix`, `EuclideanGeometry.dispMatrix`,
  `EuclideanGeometry.compactionMatrix_distSq_apply`,
  `EuclideanGeometry.compactionMatrix_distSq_eq_smul_mul`,
  `EuclideanGeometry.rank_compactionMatrix_distSq_le_two`,
  `EuclideanGeometry.rank_dispMatrix_eq_two_iff_not_collinear`,
  `EuclideanGeometry.rank_compactionMatrix_distSq_eq_two`.
* `EuclideanGeometry.tdoaTrilaterationMatrix`, `EuclideanGeometry.tdoaTrilaterationRhs`,
  `EuclideanGeometry.tdoaTrilateration_mulVec_eq`,
  `EuclideanGeometry.trilaterateTDOAFourAnchors`,
  `EuclideanGeometry.trilaterateTDOAFourAnchors_eq_self`,
  `EuclideanGeometry.eq_of_tdoa_dist_sq_fourAnchors`,
  `EuclideanGeometry.exists_tdoaTrilaterationMatrix_det_ne_zero`,
  `EuclideanGeometry.exists_tdoaTrilaterationMatrix_det_eq_zero`.

## References

* Luca Ferranti, Kalle Åström, Magnus Oskarsson, Jani Boutellier, Juho Kannala, *Homotopy
  Continuation for Sensor Networks Self-Calibration*, arXiv:2108.00667 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Real InnerProductSpace Matrix EuclideanSpace

namespace EuclideanGeometry

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]; simp

/-! ### Section 1: Planar Rigid-Motion Gauge Normalization -/

section PlanarGauge

/-- Direct planar rigid motion `x ↦ v + planarRot θ x` on `EuclideanSpace ℝ (Fin 2)`, bundled as
an `AffineIsometryEquiv`. -/
noncomputable def planarRotAffine (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planarRot θ).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v)

/-- Definitional unfolding of `EuclideanGeometry.planarRotAffine`. -/
theorem planarRotAffine_def (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planarRotAffine v θ =
      (planarRot θ).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) v) := by
  rfl

@[simp, grind =]
theorem planarRotAffine_apply (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotAffine v θ x = v + planarRot θ x := by
  rfl

@[simp, grind =]
theorem planarRotAffine_symm_apply (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (planarRotAffine v θ).symm y = planarRot (-θ) (y - v) := by
  rw [AffineIsometryEquiv.symm_apply_eq, planarRotAffine_apply, ← planarRot_add,
    add_neg_cancel, planarRot_zero]
  simp

@[simp]
theorem planarRotAffine_linearIsometryEquiv (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    (planarRotAffine v θ).linearIsometryEquiv = planarRot θ := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  have h := (planarRotAffine v θ).map_vsub x 0
  simpa [vsub_eq_sub] using h

/-- Direct planar rigid motions `planarRotAffine v θ` preserve the signed planar cross product
of two edge vectors `p₁ - p₀` and `p₂ - p₀`. -/
theorem planarCross_planarRotAffine (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross (planarRotAffine v θ p₁ - planarRotAffine v θ p₀)
        (planarRotAffine v θ p₂ - planarRotAffine v θ p₀) =
      planarCross (p₁ - p₀) (p₂ - p₀) := by
  simp only [planarRotAffine_apply, add_sub_add_left_eq_sub, ← map_sub, planarCross_planarRot]

/-- Rigid-motion gauge normalization via `planarRotAffine`: for any two planar points `p₀, p₁`,
there exist `v` and `θ` such that `planarRotAffine v θ` sends `p₀` to `0` and `p₁` to
`(dist p₀ p₁, 0)`. -/
theorem exists_planarRotAffine_map_zero_and_apply_one_eq_zero
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      planarRotAffine v θ p₀ = 0 ∧
        (planarRotAffine v θ p₁) 1 = 0 ∧
        (planarRotAffine v θ p₁) 0 = dist p₀ p₁ := by
  let w : EuclideanSpace ℝ (Fin 2) := p₁ - p₀
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![dist p₀ p₁, 0]
  have hnorm : ‖w‖ = ‖u‖ := by
    have hu_sq : ‖u‖ ^ 2 = dist p₀ p₁ ^ 2 := by
      rw [fin2_norm_sq_eq]
      simp [u]
    have hu : ‖u‖ = dist p₀ p₁ := by nlinarith [norm_nonneg u, dist_nonneg (x := p₀) (y := p₁)]
    rw [hu, ← dist_eq_norm, dist_comm]
  let θ : ℝ := (stdPlanarOrientation.oangle w u).toReal
  have hrot : planarRot θ w = u := by
    rw [planarRot_def, Real.Angle.coe_toReal, Orientation.rotation_oangle_eq_iff_norm_eq]
    exact hnorm
  refine ⟨-(planarRot θ p₀), θ, ?_, ?_, ?_⟩
  · simp
  · have hp1 : planarRotAffine (-(planarRot θ p₀)) θ p₁ = u := by
      simp only [planarRotAffine_apply, neg_add_eq_sub, ← map_sub]
      exact hrot
    rw [hp1]
    simp [u]
  · have hp1 : planarRotAffine (-(planarRot θ p₀)) θ p₁ = u := by
      simp only [planarRotAffine_apply, neg_add_eq_sub, ← map_sub]
      exact hrot
    rw [hp1]
    simp [u]

/-- Planar rigid-motion gauge normalization: any two points `p₀, p₁` in `EuclideanSpace ℝ (Fin 2)`
can be carried by an affine isometry equivalence `g` to `0` and `(dist p₀ p₁, 0)`. -/
theorem exists_affineIsometryEquiv_map_zero_and_apply_one_eq_zero
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      g p₀ = 0 ∧ (g p₁) 1 = 0 ∧ (g p₁) 0 = dist p₀ p₁ := by
  obtain ⟨v, θ, h0, h1, h2⟩ := exists_planarRotAffine_map_zero_and_apply_one_eq_zero p₀ p₁
  exact ⟨planarRotAffine v θ, h0, h1, h2⟩

private noncomputable def reflectAxisX :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1]
  invFun v := WithLp.toLp 2 ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖WithLp.toLp 2 ![v 0, -v 1]‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 ![v 0, -v 1]‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [fin2_norm_sq_eq, fin2_norm_sq_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, -v 1]), norm_nonneg v]

/-- Three-point planar Euclidean gauge normalization: any three points `p₀, p₁, p₂` can be mapped by
an affine isometry equivalence `g` so that `g p₀ = 0`, `g p₁ = (dist p₀ p₁, 0)`, and
`0 ≤ (g p₂) 1`. -/
theorem exists_affineIsometryEquiv_gauge_three
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      g p₀ = 0 ∧ (g p₁) 1 = 0 ∧ (g p₁) 0 = dist p₀ p₁ ∧ 0 ≤ (g p₂) 1 := by
  obtain ⟨g₀, h0, h1, h2⟩ := exists_affineIsometryEquiv_map_zero_and_apply_one_eq_zero p₀ p₁
  rcases le_total 0 ((g₀ p₂) 1) with hge | hle
  · exact ⟨g₀, h0, h1, h2, hge⟩
  · refine ⟨g₀.trans reflectAxisX.toAffineIsometryEquiv, ?_, ?_, ?_, ?_⟩
    · simp [h0, reflectAxisX]
    · simp [h1, reflectAxisX]
    · simp [h2, reflectAxisX]
    · simp [reflectAxisX, hle]

end PlanarGauge

/-! ### Section 2: Squared-Distance Compaction Matrix -/

section CompactionMatrix

/-- The double-centered squared-distance compaction matrix of an `(m + 1) × (n + 1)` matrix
`dSq`, with `(i, j)` entry `dSq (i + 1) (j + 1) - dSq 0 (j + 1) - dSq (i + 1) 0 + dSq 0 0`. -/
def compactionMatrix {m n : ℕ} (dSq : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ dSq i.succ j.succ - dSq 0 j.succ - dSq i.succ 0 + dSq 0 0

/-- Definitional unfolding of `EuclideanGeometry.compactionMatrix`. -/
theorem compactionMatrix_def {m n : ℕ} (dSq : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    compactionMatrix dSq =
      Matrix.of fun i j ↦ dSq i.succ j.succ - dSq 0 j.succ - dSq i.succ 0 + dSq 0 0 := by
  rfl

@[simp, grind =]
theorem compactionMatrix_apply {m n : ℕ} (dSq : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (i : Fin m) (j : Fin n) :
    compactionMatrix dSq i j = dSq i.succ j.succ - dSq 0 j.succ - dSq i.succ 0 + dSq 0 0 := by
  rfl

/-- The `k × 2` displacement matrix whose `i`-th row is `p (i + 1) - p 0`. -/
def dispMatrix {k : ℕ} (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin k) (Fin 2) ℝ :=
  Matrix.of fun i c ↦ (p i.succ - p 0) c

/-- Definitional unfolding of `EuclideanGeometry.dispMatrix`. -/
theorem dispMatrix_def {k : ℕ} (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    dispMatrix p = Matrix.of fun i c ↦ (p i.succ - p 0) c := by
  rfl

@[simp, grind =]
theorem dispMatrix_apply {k : ℕ} (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin k) (c : Fin 2) :
    dispMatrix p i c = (p i.succ - p 0) c := by
  rfl

/-- Entrywise inner-product formula for the compaction matrix of pairwise squared Euclidean
distances `dist (r i) (s j) ^ 2`. -/
theorem compactionMatrix_distSq_apply {m n : ℕ}
    (r : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin m) (j : Fin n) :
    compactionMatrix (Matrix.of fun a b ↦ dist (r a) (s b) ^ 2) i j =
      -2 * inner ℝ (r i.succ - r 0) (s j.succ - s 0) := by
  simp only [compactionMatrix_apply, Matrix.of_apply, dist_eq_norm, norm_sub_sq_real,
    inner_sub_left, inner_sub_right]
  ring

/-- Bilinear matrix factorization of the squared-distance compaction matrix:
`compactionMatrix (distSq r s) = (-2 : ℝ) • (dispMatrix r * (dispMatrix s)ᵀ)`. -/
theorem compactionMatrix_distSq_eq_smul_mul {m n : ℕ}
    (r : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    compactionMatrix (Matrix.of fun i j ↦ dist (r i) (s j) ^ 2) =
      (-2 : ℝ) • (dispMatrix r * (dispMatrix s)ᵀ) := by
  ext i j
  rw [compactionMatrix_distSq_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply, dispMatrix_apply,
    dispMatrix_apply, dispMatrix_apply, dispMatrix_apply, fin2_inner_eq]

/-- The squared-distance compaction matrix of any two planar point families has rank at most `2`. -/
theorem rank_compactionMatrix_distSq_le_two {m n : ℕ}
    (r : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (s j) ^ 2)).rank ≤ 2 := by
  rw [compactionMatrix_distSq_eq_smul_mul, Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨(-2 : ℝ) • dispMatrix r, (dispMatrix s)ᵀ, ?_⟩
  rw [Matrix.smul_mul]

/-- The displacement matrix `dispMatrix p` has rank `2` if and only if `Set.range p` is not
collinear. -/
theorem rank_dispMatrix_eq_two_iff_not_collinear {k : ℕ}
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    (dispMatrix p).rank = 2 ↔ ¬ Collinear ℝ (Set.range p) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hrow : ∀ i : Fin k, (dispMatrix p).row i = e (p i.succ - p 0) := fun i ↦ by
    ext c
    rfl
  have hspan_v : vectorSpan ℝ (Set.range p) =
      Submodule.span ℝ (Set.range fun i : Fin k ↦ p i.succ - p 0) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ p 0]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
      simp
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.succ, rfl⟩
  have hspan_e : Submodule.map (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ))
      (vectorSpan ℝ (Set.range p)) = Submodule.span ℝ (Set.range (dispMatrix p).row) := by
    rw [hspan_v, Submodule.map_span, ← Set.range_comp]
    rfl
  have hrank : (dispMatrix p).rank = Module.finrank ℝ (vectorSpan ℝ (Set.range p)) := by
    rw [← Matrix.finrank_span_range_row, ← hspan_e, e.finrank_map_eq]
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 2 := by
    have h := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    rwa [finrank_euclideanSpace_fin] at h
  rw [collinear_iff_finrank_le_one, hrank]
  omega

/-- If both `r` and `s` are non-collinear planar configurations, then the squared-distance
compaction matrix has rank exactly `2`. -/
theorem rank_compactionMatrix_distSq_eq_two {m n : ℕ}
    {r : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    (hr : ¬ Collinear ℝ (Set.range r)) (hs : ¬ Collinear ℝ (Set.range s)) :
    (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (s j) ^ 2)).rank = 2 := by
  have hle := rank_compactionMatrix_distSq_le_two r s
  have hdisp_r : (dispMatrix r).rank = 2 :=
    (rank_dispMatrix_eq_two_iff_not_collinear r).mpr hr
  have hdisp_s : ((dispMatrix s)ᵀ).rank = 2 := by
    rw [Matrix.rank_transpose]
    exact (rank_dispMatrix_eq_two_iff_not_collinear s).mpr hs
  have hge_prod : 2 ≤ (dispMatrix r * (dispMatrix s)ᵀ).rank := by
    have h := Matrix.rank_mul_ge (dispMatrix r) (dispMatrix s)ᵀ
    rw [hdisp_r, hdisp_s, Fintype.card_fin] at h
    omega
  have hge : 2 ≤ (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (s j) ^ 2)).rank := by
    rw [compactionMatrix_distSq_eq_smul_mul,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    exact hge_prod
  omega

/-- Concrete non-collinear compaction rank witness: the standard right-triangle configuration
has squared-distance compaction matrix of rank `2`. -/
theorem exists_compactionMatrix_rank_eq_two :
    ∃ r : Fin 3 → EuclideanSpace ℝ (Fin 2),
      ¬ Collinear ℝ (Set.range r) ∧
      (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (r j) ^ 2)).rank = 2 := by
  let r : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hr : ¬ Collinear ℝ (Set.range r) := by
    rw [← affineIndependent_iff_not_collinear, ← planarCross_ne_zero_iff_affineIndependent]
    simp [planarCross_def]
  exact ⟨r, hr, rank_compactionMatrix_distSq_eq_two hr hr⟩

/-- Concrete collinear rank-drop witness: three distinct collinear points have squared-distance
compaction matrix of rank strictly less than `2`. -/
theorem exists_compactionMatrix_collinear_rank_lt_two :
    ∃ r : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Collinear ℝ (Set.range r) ∧
      (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (r j) ^ 2)).rank < 2 := by
  let r : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
  have hr : Collinear ℝ (Set.range r) := by
    by_contra hnc
    rw [← affineIndependent_iff_not_collinear, ← planarCross_ne_zero_iff_affineIndependent] at hnc
    simp [planarCross_def] at hnc
  have hne2 : (dispMatrix r).rank ≠ 2 :=
    (rank_dispMatrix_eq_two_iff_not_collinear r).not.mpr (not_not.mpr hr)
  have hdisp_lt : (dispMatrix r).rank < 2 :=
    lt_of_le_of_ne (Matrix.rank_le_width _) hne2
  have hrank_lt : (compactionMatrix (Matrix.of fun i j ↦ dist (r i) (r j) ^ 2)).rank < 2 := by
    rw [compactionMatrix_distSq_eq_smul_mul,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    exact (Matrix.rank_mul_le_left _ _).trans_lt hdisp_lt
  exact ⟨r, hr, hrank_lt⟩

end CompactionMatrix

/-! ### Section 3: 4-Anchor Unknown-Offset TDOA Trilateration -/

section TDOATrilateration

/-- The `3 × 3` linear system matrix for 4-anchor unknown-offset planar TDOA trilateration, with
row `i : Fin 3` equal to
`![2 * (r i.succ 0 - r 0 0), 2 * (r i.succ 1 - r 0 1), -2 * (p i.succ - p 0)]`. -/
def tdoaTrilaterationMatrix (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i : Fin 3 ↦
    ![2 * (r i.succ 0 - r 0 0), 2 * (r i.succ 1 - r 0 1), -2 * (p i.succ - p 0)]

/-- Definitional unfolding of `EuclideanGeometry.tdoaTrilaterationMatrix`. -/
theorem tdoaTrilaterationMatrix_def (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ) :
    tdoaTrilaterationMatrix r p = Matrix.of fun i : Fin 3 ↦
      ![2 * (r i.succ 0 - r 0 0), 2 * (r i.succ 1 - r 0 1), -2 * (p i.succ - p 0)] := by
  rfl

@[simp, grind =]
theorem tdoaTrilaterationMatrix_apply (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ)
    (i : Fin 3) :
    tdoaTrilaterationMatrix r p i =
      ![2 * (r i.succ 0 - r 0 0), 2 * (r i.succ 1 - r 0 1), -2 * (p i.succ - p 0)] := by
  rfl

/-- The right-hand side vector in `Fin 3 → ℝ` for 4-anchor unknown-offset planar TDOA
trilateration, with entry `i` equal to `‖r i.succ‖ ^ 2 - ‖r 0‖ ^ 2 - (p i.succ ^ 2 - p 0 ^ 2)`. -/
noncomputable def tdoaTrilaterationRhs (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  fun i ↦ ‖r i.succ‖ ^ 2 - ‖r 0‖ ^ 2 - (p i.succ ^ 2 - p 0 ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.tdoaTrilaterationRhs`. -/
theorem tdoaTrilaterationRhs_def (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ) :
    tdoaTrilaterationRhs r p =
      fun i ↦ ‖r i.succ‖ ^ 2 - ‖r 0‖ ^ 2 - (p i.succ ^ 2 - p 0 ^ 2) := by
  rfl

@[simp, grind =]
theorem tdoaTrilaterationRhs_apply (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ)
    (i : Fin 3) :
    tdoaTrilaterationRhs r p i = ‖r i.succ‖ ^ 2 - ‖r 0‖ ^ 2 - (p i.succ ^ 2 - p 0 ^ 2) := by
  rfl

/-- Any planar target `s` and clock offset `o` satisfying the squared pseudorange equations
`dist (r i) s ^ 2 = (p i - o) ^ 2` for `i : Fin 4` solves the `3 × 3` linear system
`tdoaTrilaterationMatrix r p *ᵥ ![s 0, s 1, o] = tdoaTrilaterationRhs r p`. -/
theorem tdoaTrilateration_mulVec_eq {r : Fin 4 → EuclideanSpace ℝ (Fin 2)} {p : Fin 4 → ℝ}
    {s : EuclideanSpace ℝ (Fin 2)} {o : ℝ}
    (h : ∀ i : Fin 4, dist (r i) s ^ 2 = (p i - o) ^ 2) :
    tdoaTrilaterationMatrix r p *ᵥ ![s 0, s 1, o] = tdoaTrilaterationRhs r p := by
  ext i
  have hsucc := h i.succ
  have hzero := h 0
  rw [fin2_dist_sq_eq] at hsucc hzero
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [tdoaTrilaterationMatrix_apply, tdoaTrilaterationRhs_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, fin2_norm_sq_eq]
  linear_combination hzero - hsucc

/-- Closed-form `3 × 3` linear-solve TDOA trilateration of position and offset from four planar
anchors `r` and pseudoranges `p`. -/
noncomputable def trilaterateTDOAFourAnchors (r : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (p : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  let sol := (tdoaTrilaterationMatrix r p)⁻¹ *ᵥ tdoaTrilaterationRhs r p
  (WithLp.toLp 2 ![sol 0, sol 1], sol 2)

/-- Definitional unfolding of `EuclideanGeometry.trilaterateTDOAFourAnchors`. -/
theorem trilaterateTDOAFourAnchors_def (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ) :
    trilaterateTDOAFourAnchors r p =
      (WithLp.toLp 2
        ![((tdoaTrilaterationMatrix r p)⁻¹ *ᵥ tdoaTrilaterationRhs r p) 0,
          ((tdoaTrilaterationMatrix r p)⁻¹ *ᵥ tdoaTrilaterationRhs r p) 1],
        ((tdoaTrilaterationMatrix r p)⁻¹ *ᵥ tdoaTrilaterationRhs r p) 2) := by
  rfl

/-- Exact recovery of planar position `s` and offset `o` from 4-anchor squared pseudorange
measurements whenever `tdoaTrilaterationMatrix r p` is nonsingular (`det ≠ 0`). -/
theorem trilaterateTDOAFourAnchors_eq_self {r : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {p : Fin 4 → ℝ} {s : EuclideanSpace ℝ (Fin 2)} {o : ℝ}
    (hdet : (tdoaTrilaterationMatrix r p).det ≠ 0)
    (h : ∀ i : Fin 4, dist (r i) s ^ 2 = (p i - o) ^ 2) :
    trilaterateTDOAFourAnchors r p = (s, o) := by
  have hsol : (tdoaTrilaterationMatrix r p)⁻¹ *ᵥ tdoaTrilaterationRhs r p = ![s 0, s 1, o] := by
    rw [← tdoaTrilateration_mulVec_eq h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [trilaterateTDOAFourAnchors_def, hsol]
  refine Prod.ext ?_ rfl
  ext c
  fin_cases c <;> simp

/-- Uniqueness of planar position `s` and offset `o` satisfying 4-anchor squared pseudorange
equations whenever `(tdoaTrilaterationMatrix r p).det ≠ 0`. -/
theorem eq_of_tdoa_dist_sq_fourAnchors {r : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {p : Fin 4 → ℝ} {s₁ s₂ : EuclideanSpace ℝ (Fin 2)} {o₁ o₂ : ℝ}
    (hdet : (tdoaTrilaterationMatrix r p).det ≠ 0)
    (h₁ : ∀ i : Fin 4, dist (r i) s₁ ^ 2 = (p i - o₁) ^ 2)
    (h₂ : ∀ i : Fin 4, dist (r i) s₂ ^ 2 = (p i - o₂) ^ 2) :
    s₁ = s₂ ∧ o₁ = o₂ := by
  have hpair : (s₁, o₁) = (s₂, o₂) :=
    (trilaterateTDOAFourAnchors_eq_self hdet h₁).symm.trans
      (trilaterateTDOAFourAnchors_eq_self hdet h₂)
  exact Prod.ext_iff.mp hpair

/-- Positive 4-anchor witness with nonsingular TDOA matrix (`det ≠ 0`) and exact recovery. -/
theorem exists_tdoaTrilaterationMatrix_det_ne_zero :
    ∃ (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ)
      (s : EuclideanSpace ℝ (Fin 2)) (o : ℝ),
      (tdoaTrilaterationMatrix r p).det ≠ 0 ∧
      (∀ i : Fin 4, dist (r i) s ^ 2 = (p i - o) ^ 2) ∧
      trilaterateTDOAFourAnchors r p = (s, o) := by
  let r : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 4],
      WithLp.toLp 2 ![3, 4]]
  let p : Fin 4 → ℝ := ![1, 4, 5, 6]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let o : ℝ := 1
  have hdet : (tdoaTrilaterationMatrix r p).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [tdoaTrilaterationMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, r, p]
    norm_num
  have hdist : ∀ i : Fin 4, dist (r i) s ^ 2 = (p i - o) ^ 2 := fun i ↦ by
    rw [fin2_dist_sq_eq]
    fin_cases i <;> simp [r, p, s, o] <;> norm_num
  exact ⟨r, p, s, o, hdet, hdist, trilaterateTDOAFourAnchors_eq_self hdet hdist⟩

/-- Negative 4-anchor witness: non-collinear rectangle anchors with singular TDOA matrix
(`det = 0`) and two distinct `(s, o)` solutions sharing the same squared pseudoranges. -/
theorem exists_tdoaTrilaterationMatrix_det_eq_zero :
    ∃ (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p : Fin 4 → ℝ)
      (s₁ s₂ : EuclideanSpace ℝ (Fin 2)) (o₁ o₂ : ℝ),
      ¬ Collinear ℝ (Set.range r) ∧
      (tdoaTrilaterationMatrix r p).det = 0 ∧
      (∀ i : Fin 4, dist (r i) s₁ ^ 2 = (p i - o₁) ^ 2) ∧
      (∀ i : Fin 4, dist (r i) s₂ ^ 2 = (p i - o₂) ^ 2) ∧
      s₁ ≠ s₂ ∧ o₁ ≠ o₂ := by
  let r : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![0, 4],
      WithLp.toLp 2 ![6, 4]]
  let p : Fin 4 → ℝ := ![3, 3, 5, 5]
  let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let s₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  have hnc : ¬ Collinear ℝ (Set.range r) := by
    intro hc
    have hsub : Collinear ℝ ({r 0, r 1, r 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hc.subset <| by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    exact (planarCross_ne_zero_iff_not_collinear (r 0) (r 1) (r 2)).mp
      (by
        dsimp only [r]
        rw [planarCross_def]
        norm_num)
      hsub
  have hdet : (tdoaTrilaterationMatrix r p).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [tdoaTrilaterationMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, r, p]
    norm_num
  have h1 : ∀ i : Fin 4, dist (r i) s₁ ^ 2 = (p i - 0) ^ 2 := fun i ↦ by
    rw [fin2_dist_sq_eq]
    fin_cases i <;> simp [r, p, s₁] <;> norm_num
  have h2 : ∀ i : Fin 4, dist (r i) s₂ ^ 2 = (p i - 8) ^ 2 := fun i ↦ by
    rw [fin2_dist_sq_eq]
    fin_cases i <;> simp [r, p, s₂] <;> norm_num
  have hs : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [s₁, s₂] at this
  exact ⟨r, p, s₁, s₂, 0, 8, hnc, hdet, h1, h2, hs, by norm_num⟩

end TDOATrilateration

end EuclideanGeometry
