module

public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Grassmannian Fiber Measures, Radon Transform $R_{j,1}$, and Projection Volumes

This module constructs the canonical invariant fiber probability measure $\nu_j^u$ on the
Grassmannian fiber $\mathrm{Gr}_{j,n}^u = \{E \in \mathrm{Gr}_{j,n} : u \in E\}$, develops the
Grassmannian Radon transform $R_{j,1}$ with its $O(n)$-equivariance, continuity, and spherical
averaging identity, defines the unit-ball volume $\kappa_r$, and builds the $j$-dimensional
projection volume $\mathrm{vol}_j(K \mid E)$ of convex bodies:

1. **Canonical Euclidean unit-ball volume $\kappa_r$ (`ConvexBody.unitBallVol`)**:
   real Lebesgue volume of the unit ball in `EuclideanSpace ℝ (Fin r)`, with values at `r = 0, 1`,
   positivity, closed-ball identity, and spherical surface area formula
   `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ = n * unitBallVol n`.
2. **Grassmannian fibers and invariant fiber measure $\nu_j^u$**:
   - `MeasureTheory.grassmannFiber n j u := {P | P.1 u = u}` (closedness, antipodal symmetry).
   - `MeasureTheory.orthBlockEmbed`: block-diagonal embedding $O(n - 1) \hookrightarrow O(n)$
     fixing $e_0$, and `MeasureTheory.orthOfSphereVec` choosing an orthogonal matrix mapping
     $e_0 \mapsto u$.
   - `MeasureTheory.grassmannFiberEmbed`: embedding $\mathrm{Gr}_{j-1, n-1} \to \mathrm{Gr}_{j,n}^u$
     sending $E' \mapsto Q_u(\mathbb{R} e_0 \oplus E')$.
   - `MeasureTheory.grassmannFiberMeasure`: probability measure $\nu_j^u$ supported on
     `grassmannFiber n j u`, identified with both the $O(n - 1)$-orbit pushforward and the
     `grassmannFiberEmbed` pushforward of `grassmannianMeasure (n - 1) (j - 1)`, with
     $O(n)$-equivariance, antipodal invariance, stabilizer-invariant uniqueness, and weak
     continuity in $u \in S^{n-1}$.
3. **Grassmannian Radon transform $R_{j,1}$ (`MeasureTheory.grassmannRadonToOne`)**:
   averaging a function on $\mathrm{Gr}_{j,n}$ over $\nu_j^u$, with evenness, linearity,
   monotonicity, $O(n)$-equivariance, continuity, and double-fibration spherical averaging against
   `TauCeti.Probability.uniformSphereMeasure` and `volume.toSphere`.
4. **Projection volume $\mathrm{vol}_j(K \mid E)$ (`ConvexBody.projVol`)**:
   $j$-dimensional volume of the orthogonal projection of a convex body `K` onto
   `LinearMap.range P.1.toLinearMap`, with nonnegativity, monotonicity, translation invariance,
   positive $j$-homogeneity, central reflection invariance, $O(n)$-invariance, closed-ball formula,
   positivity on nonempty-interior bodies, Hausdorff and Grassmannian continuity, and planar
   witnesses for `n = 2, j = 1`.

## Main declarations

- `ConvexBody.unitBallVol`, `ConvexBody.unitBallVol_def`, `ConvexBody.unitBallVol_zero`,
  `ConvexBody.unitBallVol_one`, `ConvexBody.unitBallVol_pos`,
  `ConvexBody.unitBallVol_eq_closedBall`, `ConvexBody.toSphere_volume_real_univ`.
- `MeasureTheory.grassmannFiber`, `MeasureTheory.grassmannFiber_def`,
  `MeasureTheory.mem_grassmannFiber_iff`, `MeasureTheory.isClosed_grassmannFiber`,
  `MeasureTheory.mem_grassmannFiber_neg_iff`.
- `MeasureTheory.orthBlockEmbed`, `MeasureTheory.orthOfSphereVec`,
  `MeasureTheory.grassmannFiberEmbed`, `MeasureTheory.grassmannFiberMeasure`,
  `MeasureTheory.grassmannFiberMeasure_def`,
  `MeasureTheory.grassmannFiberMeasure_eq_map_grassmannFiberEmbed`,
  `MeasureTheory.instIsProbabilityMeasureGrassmannFiberMeasure`,
  `MeasureTheory.ae_mem_grassmannFiber_grassmannFiberMeasure`,
  `MeasureTheory.map_orthConjProj_grassmannFiberMeasure`,
  `MeasureTheory.grassmannFiberMeasure_neg`,
  `MeasureTheory.eq_grassmannFiberMeasure_of_stabInvariant`,
  `MeasureTheory.continuous_integral_grassmannFiberMeasure`.
- `MeasureTheory.grassmannRadonToOne`, `MeasureTheory.grassmannRadonToOne_def`,
  `MeasureTheory.grassmannRadonToOne_neg`, `MeasureTheory.grassmannRadonToOne_const`,
  `MeasureTheory.grassmannRadonToOne_add`, `MeasureTheory.grassmannRadonToOne_smul`,
  `MeasureTheory.grassmannRadonToOne_mono`, `MeasureTheory.grassmannRadonToOne_orthConjProj`,
  `MeasureTheory.continuous_grassmannRadonToOne`,
  `MeasureTheory.integral_grassmannRadonToOne_eq_integral_grassmannianMeasure`,
  `MeasureTheory.toSphere_integral_grassmannRadonToOne_eq_integral_grassmannianMeasure`.
- `ConvexBody.projVol`, `ConvexBody.projVol_def`, `ConvexBody.projVol_nonneg`,
  `ConvexBody.projVol_mono`, `ConvexBody.projVol_vadd`, `ConvexBody.projVol_smul`,
  `ConvexBody.projVol_neg`, `ConvexBody.projVol_orth`, `ConvexBody.projVol_closedBall`,
  `ConvexBody.projVol_pos_of_nonempty_interior`, `ConvexBody.continuous_projVol_left`,
  `ConvexBody.continuous_projVol_right`, `ConvexBody.projVol_unitBall_two_one`,
  `ConvexBody.grassmannRadonToOne_projVol_unitBall_two_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix Pointwise

/-! ### 1. Canonical Euclidean Unit-Ball Volume $\kappa_r$ -/

namespace ConvexBody

section UnitBallVol

/-- Canonical volume $\kappa_r = \mathrm{vol}_r(B_2^r)$ of the open unit ball in
`EuclideanSpace ℝ (Fin r)`. -/
@[expose] def unitBallVol (r : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin r))).real
    (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1)

/-- Definitional unfolding of `ConvexBody.unitBallVol`. -/
theorem unitBallVol_def (r : ℕ) :
    unitBallVol r =
      (volume : Measure (EuclideanSpace ℝ (Fin r))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1) := rfl

/-- The $0$-dimensional unit-ball volume is $\kappa_0 = 1$. -/
@[simp, grind =]
theorem unitBallVol_zero : unitBallVol 0 = 1 := by
  rw [unitBallVol_def, TauCeti.volume_real_unitBall]; simp

/-- The $1$-dimensional unit-ball volume is $\kappa_1 = 2$. -/
@[simp, grind =]
theorem unitBallVol_one : unitBallVol 1 = 2 := by
  rw [unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hG, ← Real.sqrt_eq_rpow]; field_simp

/-- For every dimension `r : ℕ`, the unit-ball volume $\kappa_r$ is strictly positive. -/
theorem unitBallVol_pos (r : ℕ) : 0 < unitBallVol r := by
  rw [unitBallVol_def, TauCeti.volume_real_unitBall]; positivity

/-- The unit-ball volume $\kappa_r$ equals the real volume of the closed unit ball in `ℝ^r`. -/
theorem unitBallVol_eq_closedBall (r : ℕ) :
    unitBallVol r =
      (volume : Measure (EuclideanSpace ℝ (Fin r))).real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) := by
  rw [unitBallVol_def, Measure.real, Measure.real,
    Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin r)) zero_le_one,
    one_pow, ENNReal.ofReal_one, one_mul]

/-- The real surface area of the unit sphere $S^{n-1} \subset \mathbb{R}^n$ equals $n \kappa_n$. -/
theorem toSphere_volume_real_univ (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ =
      (n : ℝ) * unitBallVol n := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, unitBallVol_def]

end UnitBallVol

end ConvexBody

/-! ### 2. Grassmannian Fiber $\mathrm{Gr}_{j,n}^u$ and Stabilizer Block Embedding -/

namespace MeasureTheory

section GrassmannFiber

/-- The Grassmannian fiber $\mathrm{Gr}_{j,n}^u = \{P \in \mathrm{Gr}_{j,n} : P u = u\}$
consisting of rank-`j` orthogonal projections whose range contains `u`. -/
@[expose] def grassmannFiber (n j : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    Set (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :=
  {P | P.val u = u}

/-- Definitional unfolding of `MeasureTheory.grassmannFiber`. -/
theorem grassmannFiber_def (n j : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    grassmannFiber n j u = {P | P.val u = u} := rfl

/-- Membership criterion for `MeasureTheory.grassmannFiber`. -/
@[simp, grind =]
theorem mem_grassmannFiber_iff {n j : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j} :
    P ∈ grassmannFiber n j u ↔ P.val u = u := Iff.rfl

/-- Every Grassmannian fiber `grassmannFiber n j u` is closed in `projectionGrassmannian`. -/
theorem isClosed_grassmannFiber (n j : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    IsClosed (grassmannFiber n j u) :=
  isClosed_eq ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).continuous.comp
    continuous_subtypeVal) continuous_const

/-- Antipodal invariance of the Grassmannian fiber: $u \in E \iff -u \in E$. -/
@[grind =]
theorem mem_grassmannFiber_neg_iff {n j : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j} :
    P ∈ grassmannFiber n j (-u) ↔ P ∈ grassmannFiber n j u := by
  simp only [mem_grassmannFiber_iff, map_neg, neg_inj]

/-- Equivariance of Grassmannian fibers under orthogonal conjugation. -/
theorem orthConjProj_mem_grassmannFiber_iff {n j : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {u : EuclideanSpace ℝ (Fin n)}
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j} :
    orthConjProj Q P ∈ grassmannFiber n j (orthToLinearIsometryEquiv Q u) ↔
      P ∈ grassmannFiber n j u := by
  simp only [mem_grassmannFiber_iff, orthConjProj_apply, LinearIsometryEquiv.symm_apply_apply]
  exact ⟨fun h ↦ (orthToLinearIsometryEquiv Q).injective h, fun h ↦ congrArg _ h⟩

end GrassmannFiber

section StabilizerBlockEmbed

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]

private lemma fin_pred_lt {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) : i.val - 1 < n - 1 := by omega

private lemma fin_pred_succ_eq {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)

private lemma fin_eq_zero_mk {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i.val = 0) :
    i = ⟨0, hn⟩ := Fin.ext hi

private lemma fin_ne_zero_mk {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i.val ≠ 0) :
    i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h)

private lemma orthToLinearIsometryEquiv_mul_apply {n : ℕ}
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthToLinearIsometryEquiv (Q₁ * Q₂) x =
      orthToLinearIsometryEquiv Q₁ (orthToLinearIsometryEquiv Q₂ x) := by rw [map_mul]; rfl

private lemma sum_fin_nonzero {n : ℕ} {f : Fin n → ℝ} (h0 : ∀ i : Fin n, i.val = 0 → f i = 0) :
    ∑ i : Fin n, f i = ∑ m : Fin (n - 1), f ⟨m.val + 1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val = 0),
    Finset.sum_eq_zero (fun i hi ↦ h0 i (Finset.mem_filter.mp hi).2), zero_add]
  symm
  exact Finset.sum_nbij (fun m : Fin (n - 1) ↦ (⟨m.val + 1, by omega⟩ : Fin n))
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun m₁ _ m₂ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun i hi ↦ ⟨⟨i.val - 1, fin_pred_lt i (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
      fin_pred_succ_eq i (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ rfl)

private def blockOneMatrix {n : ℕ} (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val = 0 then if j.val = 0 then 1 else 0
    else if hj : j.val = 0 then 0
    else A ⟨i.val - 1, fin_pred_lt i hi⟩ ⟨j.val - 1, fin_pred_lt j hj⟩

private lemma blockOneMatrix_one {n : ℕ} :
    blockOneMatrix (n := n) (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) = 1 := by
  ext i j; simp only [blockOneMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [hj, Fin.ext (by omega : i.val = j.val)]
  · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi, hj, show i ≠ j from fun h ↦ hi (h.symm ▸ hj)]
  · have hiff : (⟨i.val - 1, fin_pred_lt i hi⟩ : Fin (n - 1)) =
        ⟨j.val - 1, fin_pred_lt j hj⟩ ↔ i = j := by simp only [Fin.ext_iff]; omega
    by_cases h : i = j <;> simp [hi, hj, h, mt hiff.mp]

private lemma blockOneMatrix_transpose {n : ℕ} (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    (blockOneMatrix (n := n) A)ᵀ = blockOneMatrix (n := n) Aᵀ :=
  Matrix.ext fun i j ↦ by
    simp only [blockOneMatrix, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]

private lemma blockOneMatrix_mul {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    blockOneMatrix (n := n) (A * B) =
      blockOneMatrix (n := n) A * blockOneMatrix (n := n) B := by
  ext i j; simp only [Matrix.mul_apply, blockOneMatrix, Matrix.of_apply]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single_of_mem (⟨0, hn⟩ : Fin n) (Finset.mem_univ _)]
    · simp
    · intro k _ hk; simp [show k.val ≠ 0 from fun h ↦ hk (Fin.ext h)]
  · by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceDIte]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k.val = 0 <;> simp [hk]
    · simp only [hi, hj, ↓reduceDIte]; symm
      rw [sum_fin_nonzero (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Canonical block-diagonal embedding `O(n - 1) →* O(n)` sending `Q'` to `1 ⊕ Q'`, fixing the
first standard basis vector `e₀ = EuclideanSpace.single ⟨0, hn⟩ 1`. -/
def orthBlockEmbed {n : ℕ} (hn : 1 ≤ n) :
    Matrix.orthogonalGroup (Fin (n - 1)) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun Q' :=
    ⟨blockOneMatrix (n := n) Q'.val, by
      rw [Matrix.mem_orthogonalGroup_iff, blockOneMatrix_transpose, ← blockOneMatrix_mul hn,
        (Matrix.mem_orthogonalGroup_iff _ _).mp Q'.property, blockOneMatrix_one]⟩
  map_one' := Subtype.ext blockOneMatrix_one
  map_mul' Q₁ Q₂ := Subtype.ext (blockOneMatrix_mul hn Q₁.val Q₂.val)

private lemma coe_orthBlockEmbed {n : ℕ} (hn : 1 ≤ n)
    (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    (orthBlockEmbed hn Q' : Matrix (Fin n) (Fin n) ℝ) = blockOneMatrix (n := n) Q'.val := rfl

/-- Continuity of `MeasureTheory.orthBlockEmbed`. -/
@[continuity, fun_prop]
theorem continuous_orthBlockEmbed {n : ℕ} (hn : 1 ≤ n) : Continuous (orthBlockEmbed hn) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦ blockOneMatrix (n := n) Q'.val
  rw [show (fun Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦ blockOneMatrix (n := n) Q'.val) =
    fun Q' ↦ Matrix.of fun i j ↦ if hi : i.val = 0 then if j.val = 0 then (1 : ℝ) else 0
      else if hj : j.val = 0 then 0 else Q'.val ⟨i.val - 1, fin_pred_lt i hi⟩
        ⟨j.val - 1, fin_pred_lt j hj⟩ from rfl, continuous_matrixOf]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]; exact continuous_const
  · by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceDIte]; exact continuous_const
    · simp only [hi, hj, ↓reduceDIte]; exact continuous_subtypeVal.matrix_elem _ _

/-- Measurability of `MeasureTheory.orthBlockEmbed`. -/
@[fun_prop]
theorem measurable_orthBlockEmbed {n : ℕ} (hn : 1 ≤ n) : Measurable (orthBlockEmbed hn) :=
  (continuous_orthBlockEmbed hn).measurable

/-- `orthBlockEmbed hn` is injective. -/
theorem orthBlockEmbed_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (orthBlockEmbed hn) := fun _ _ h ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
  simpa [coe_orthBlockEmbed, blockOneMatrix] using
    congrArg (fun M : Matrix.orthogonalGroup (Fin n) ℝ ↦
      M.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) h

/-- Every matrix in the image of `orthBlockEmbed hn` fixes the first standard basis vector
`e₀ = EuclideanSpace.single ⟨0, hn⟩ 1`. -/
theorem orthToLinearIsometryEquiv_orthBlockEmbed_single_zero {n : ℕ} (hn : 1 ≤ n)
    (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) :
    orthToLinearIsometryEquiv (orthBlockEmbed hn Q')
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) =
      EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  rw [orthToLinearIsometryEquiv_single]; apply WithLp.ofLp_injective 2; funext i
  simp only [Matrix.col_apply, coe_orthBlockEmbed, blockOneMatrix, Matrix.of_apply,
    EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hi : i.val = 0 <;> simp [hi, fin_eq_zero_mk hn, fin_ne_zero_mk hn]

/-- Every orthogonal matrix `Q ∈ O(n)` fixing `e₀` lies in the image of `orthBlockEmbed hn`. -/
theorem exists_orthBlockEmbed_of_fix_single_zero {n : ℕ} (hn : 1 ≤ n)
    {Q : Matrix.orthogonalGroup (Fin n) ℝ}
    (hQ : orthToLinearIsometryEquiv Q (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) =
      EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) :
    ∃ Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ, orthBlockEmbed hn Q' = Q := by
  let e0 : Fin n := ⟨0, hn⟩
  have hcol0 : ∀ i : Fin n, Q.val i e0 = if i.val = 0 then 1 else 0 := fun i ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hQ
    rw [orthToLinearIsometryEquiv_single] at h1
    simp only [Matrix.col_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply] at h1
    by_cases hi : i.val = 0
    · rw [fin_eq_zero_mk hn hi] at h1 ⊢; simpa [e0] using h1
    · rw [ite_eq_right hi]; simpa [e0, fin_ne_zero_mk hn hi] using h1
  have hQinv : orthToLinearIsometryEquiv Q⁻¹ (EuclideanSpace.single e0 (1 : ℝ)) =
      EuclideanSpace.single e0 (1 : ℝ) := (orthToLinearIsometryEquiv Q).injective <| by
    rw [← orthToLinearIsometryEquiv_mul_apply, mul_inv_cancel, map_one, hQ]; rfl
  have hrow0 : ∀ j : Fin n, Q.val e0 j = if j.val = 0 then 1 else 0 := fun j ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) hQinv
    rw [orthToLinearIsometryEquiv_single] at h1; change Q.val e0 j = _ at h1
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply] at h1
    by_cases hj : j.val = 0
    · rw [fin_eq_zero_mk hn hj] at h1 ⊢; simpa [e0] using h1
    · rw [ite_eq_right hj]; simpa [e0, fin_ne_zero_mk hn hj] using h1
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j ↦ Q.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  have hblock : blockOneMatrix (n := n) A = Q.val := by
    ext i j; simp only [blockOneMatrix, Matrix.of_apply, A]
    by_cases hi : i.val = 0
    · rw [fin_eq_zero_mk hn hi]; simp [e0, hrow0 j]
    · by_cases hj : j.val = 0
      · rw [fin_eq_zero_mk hn hj]; simp [e0, hcol0 i, hi]
      · simp only [hi, hj, ↓reduceDIte, fin_pred_succ_eq i hi, fin_pred_succ_eq j hj]
  have hA_orth : A ∈ Matrix.orthogonalGroup (Fin (n - 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hmul : blockOneMatrix (n := n) (A * Aᵀ) = 1 := by
      rw [blockOneMatrix_mul hn, ← blockOneMatrix_transpose, hblock]
      exact (Matrix.mem_orthogonalGroup_iff _ _).mp Q.property
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) hmul
    simp only [blockOneMatrix, Matrix.of_apply, Matrix.one_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel] at hij
    have hiff : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]; omega
    rw [Matrix.one_apply]; by_cases h : i = j <;> simp_all [mt hiff.mp]
  exact ⟨⟨A, hA_orth⟩, Subtype.ext hblock⟩

private def tailEmbed {n : ℕ} :
    EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.val = 0 then 0 else x.ofLp ⟨i.val - 1, fin_pred_lt i hi⟩
  map_add' _ _ := by apply WithLp.ofLp_injective 2; funext i; by_cases hi : i.val = 0 <;> simp [hi]
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; funext i; by_cases hi : i.val = 0 <;> simp [hi]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    change ∑ i : Fin n, ‖if hi : i.val = 0 then (0 : ℝ)
      else x.ofLp ⟨i.val - 1, fin_pred_lt i hi⟩‖ ^ 2 = ∑ m : Fin (n - 1), ‖x.ofLp m‖ ^ 2
    rw [sum_fin_nonzero (fun i hi ↦ by simp [hi])]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma tailEmbed_apply_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin n) :
    (tailEmbed x).ofLp i =
      if hi : i.val = 0 then 0 else x.ofLp ⟨i.val - 1, fin_pred_lt i hi⟩ := rfl

private lemma orthBlockEmbed_tailEmbed {n : ℕ} (hn : 1 ≤ n)
    (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ) (x : EuclideanSpace ℝ (Fin (n - 1))) :
    orthToLinearIsometryEquiv (orthBlockEmbed hn Q') (tailEmbed x) =
      tailEmbed (orthToLinearIsometryEquiv Q' x) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [orthToLinearIsometryEquiv_apply, tailEmbed_apply_ofLp]
  simp only [Matrix.mulVec, dotProduct, coe_orthBlockEmbed, blockOneMatrix, Matrix.of_apply,
    tailEmbed_apply_ofLp]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k.val = 0 <;> simp [hk]
  · simp only [hi, ↓reduceDIte, orthToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [sum_fin_nonzero (fun k hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma tailEmbed_adjoint_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (m : Fin (n - 1)) :
    (tailEmbed.toContinuousLinearMap.adjoint x).ofLp m = x.ofLp ⟨m.val + 1, by omega⟩ := by
  have hinner : ⟪tailEmbed.toContinuousLinearMap.adjoint x, EuclideanSpace.single m (1 : ℝ)⟫_ℝ =
      ⟪x, tailEmbed (EuclideanSpace.single m (1 : ℝ))⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [EuclideanSpace.inner_single_right] at hinner
  simp only [starRingEnd_apply, star_trivial, one_mul] at hinner; rw [hinner]
  have hsingle : tailEmbed (EuclideanSpace.single m (1 : ℝ)) =
      EuclideanSpace.single (⟨m.val + 1, by omega⟩ : Fin n) (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; funext i
    rw [tailEmbed_apply_ofLp]; simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    by_cases hi : i.val = 0
    · simp [hi, show i ≠ ⟨m.val + 1, by omega⟩ from fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega]
    · have hiff : (⟨i.val - 1, fin_pred_lt i hi⟩ : Fin (n - 1)) = m ↔
          i = ⟨m.val + 1, by omega⟩ := by simp only [Fin.ext_iff]; omega
      by_cases h : i = ⟨m.val + 1, by omega⟩ <;> simp [hi, h, mt hiff.mp]
  rw [hsingle, EuclideanSpace.inner_single_right]; simp

private lemma tailEmbed_adjoint_comp_tailEmbed {n : ℕ} :
    tailEmbed.toContinuousLinearMap.adjoint.comp tailEmbed.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n - 1))) :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (funext fun m ↦ by
    change (tailEmbed.toContinuousLinearMap.adjoint (tailEmbed x)).ofLp m = x.ofLp m
    rw [tailEmbed_adjoint_apply, tailEmbed_apply_ofLp]; simp)

private lemma tailEmbed_adjoint_single_zero {n : ℕ} (hn : 1 ≤ n) :
    tailEmbed.toContinuousLinearMap.adjoint
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 0 :=
  WithLp.ofLp_injective 2 (funext fun m ↦ by
    rw [tailEmbed_adjoint_apply]; simp [EuclideanSpace.single, Fin.ext_iff])

private lemma stdCoordProj_one_apply_ofLp {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((stdCoordProj n 1 hn).val x).ofLp i = if i.val = 0 then x.ofLp ⟨0, hn⟩ else 0 := by
  rw [stdCoordProj_apply_ofLp]
  by_cases hi : i.val = 0
  · simp [fin_eq_zero_mk hn hi]
  · simp [hi, show ¬ i.val < 1 by omega]

private lemma stdCoordProj_one_eq_inner_smul {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (stdCoordProj n 1 hn).val x =
      x.ofLp ⟨0, hn⟩ • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [stdCoordProj_one_apply_ofLp hn, PiLp.smul_apply, smul_eq_mul]
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hi : i.val = 0 <;> simp [hi, fin_eq_zero_mk hn, fin_ne_zero_mk hn]

private def liftCoordProjCLM {n j : ℕ} (hn : 1 ≤ n)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (stdCoordProj n 1 hn).val +
    (tailEmbed.toContinuousLinearMap.comp (P'.val.comp tailEmbed.toContinuousLinearMap.adjoint))

private lemma liftCoordProjCLM_mem {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    liftCoordProjCLM (by omega : 1 ≤ n) P' ∈
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j := by
  have hn : 1 ≤ n := by omega
  let Q0 := (stdCoordProj n 1 hn).val
  let T := tailEmbed (n := n).toContinuousLinearMap
  have hQ0_self : IsSelfAdjoint Q0 := (stdCoordProj n 1 hn).property.1
  have hT_comp : T.adjoint.comp T = ContinuousLinearMap.id ℝ _ := tailEmbed_adjoint_comp_tailEmbed
  have hQ0_T : Q0.comp T = 0 := ContinuousLinearMap.ext fun y ↦
    WithLp.ofLp_injective 2 (funext fun i ↦ by
      change (Q0 (tailEmbed y)).ofLp i = 0
      rw [stdCoordProj_one_apply_ofLp hn, tailEmbed_apply_ofLp]
      by_cases hi : i.val = 0 <;> simp [hi])
  have hTadj_Q0 : T.adjoint.comp Q0 = 0 := by
    have := congrArg ContinuousLinearMap.adjoint hQ0_T
    rwa [ContinuousLinearMap.adjoint_comp, hQ0_self.adjoint_eq, map_zero] at this
  refine ⟨hQ0_self.add ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      (show P'.val.adjoint = P'.val from P'.property.1), ContinuousLinearMap.comp_assoc]
  · change (Q0 + T.comp (P'.val.comp T.adjoint)) * (Q0 + T.comp (P'.val.comp T.adjoint)) =
      Q0 + T.comp (P'.val.comp T.adjoint)
    have hc1 : Q0.comp (T.comp (P'.val.comp T.adjoint)) = 0 := by
      rw [← ContinuousLinearMap.comp_assoc Q0 T, hQ0_T, ContinuousLinearMap.zero_comp]
    have hc2 : (T.comp (P'.val.comp T.adjoint)).comp Q0 = 0 := by
      rw [ContinuousLinearMap.comp_assoc T, ContinuousLinearMap.comp_assoc P'.val, hTadj_Q0,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    have hc3 : (T.comp (P'.val.comp T.adjoint)).comp (T.comp (P'.val.comp T.adjoint)) =
        T.comp (P'.val.comp T.adjoint) := by
      rw [ContinuousLinearMap.comp_assoc T, ContinuousLinearMap.comp_assoc P'.val,
        ← ContinuousLinearMap.comp_assoc T.adjoint T, hT_comp, ContinuousLinearMap.id_comp,
        ← ContinuousLinearMap.comp_assoc P'.val P'.val, (show P'.val.comp P'.val =
            P'.val from P'.property.2.1.eq)]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, hc1, hc2, hc3, add_zero, zero_add]
    rw [show Q0.comp Q0 = Q0 from (stdCoordProj n 1 hn).property.2.1.eq]
  · change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (Q0 + T.comp (P'.val.comp T.adjoint)).toLinearMap = (j : ℝ)
    rw [ContinuousLinearMap.toLinearMap_add, map_add,
      show LinearMap.trace ℝ _ Q0.toLinearMap = 1 by simpa using (stdCoordProj n 1 hn).property.2.2,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc,
      ← ContinuousLinearMap.toLinearMap_comp, hT_comp]
    change 1 + LinearMap.trace ℝ _ (P'.val.toLinearMap.comp LinearMap.id) = (j : ℝ)
    rw [LinearMap.comp_id, P'.property.2.2, Nat.cast_sub hj1, Nat.cast_one]; ring

private def liftCoordProj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j :=
  ⟨liftCoordProjCLM (by omega) P', liftCoordProjCLM_mem hj1 hjn P'⟩

private lemma liftCoordProj_stdCoordProj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    liftCoordProj hj1 hjn (stdCoordProj (n - 1) (j - 1) (by omega)) = stdCoordProj n j hjn := by
  have hn : 1 ≤ n := by omega
  refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_))
  change ((stdCoordProj n 1 hn).val x + tailEmbed ((stdCoordProj (n - 1) (j - 1)
      (by omega)).val (tailEmbed.toContinuousLinearMap.adjoint x))).ofLp i =
    ((stdCoordProj n j hjn).val x).ofLp i
  rw [PiLp.add_apply, stdCoordProj_one_apply_ofLp hn, tailEmbed_apply_ofLp, stdCoordProj_apply_ofLp]
  by_cases hi : i.val = 0
  · rw [fin_eq_zero_mk hn hi]; simp [show (0 : ℕ) < j by omega]
  · simp only [hi, ↓reduceIte, ↓reduceDIte, zero_add, stdCoordProj_apply_ofLp,
      tailEmbed_adjoint_apply, fin_pred_succ_eq i hi]
    have hiff : i.val - 1 < j - 1 ↔ i.val < j := by omega
    by_cases hlt : i.val < j <;> simp [hlt, hiff.mpr, mt hiff.mp]

private lemma orthConjProj_orthBlockEmbed_liftCoordProj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    orthConjProj (orthBlockEmbed (by omega) Q') (liftCoordProj hj1 hjn P') =
      liftCoordProj hj1 hjn (orthConjProj Q' P') := by
  have hn : 1 ≤ n := by omega
  let U := orthToLinearIsometryEquiv (orthBlockEmbed hn Q')
  let U' := orthToLinearIsometryEquiv Q'
  let T := tailEmbed (n := n).toContinuousLinearMap
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hUe0 : U e0 = e0 := orthToLinearIsometryEquiv_orthBlockEmbed_single_zero hn Q'
  have hUinve0 : U.symm e0 = e0 := U.injective (by rw [U.apply_symm_apply, hUe0])
  have hU_tail : ∀ y, U (tailEmbed y) = tailEmbed (U' y) := orthBlockEmbed_tailEmbed hn Q'
  have hTadj_Uinv : ∀ x, T.adjoint (U.symm x) = U'.symm (T.adjoint x) := fun x ↦
    ext_inner_right ℝ fun y ↦ calc
      ⟪T.adjoint (U.symm x), y⟫_ℝ = ⟪U.symm x, T y⟫_ℝ := T.adjoint_inner_left _ _
      _ = ⟪x, U (T y)⟫_ℝ := U.symm.inner_map_eq_flip _ _
      _ = ⟪x, T (U' y)⟫_ℝ := by rw [show U (T y) = T (U' y) from hU_tail y]
      _ = ⟪T.adjoint x, U' y⟫_ℝ := (T.adjoint_inner_left _ _).symm
      _ = ⟪U'.symm (T.adjoint x), y⟫_ℝ := (U'.symm.inner_map_eq_flip _ _).symm
  have hQ0_inner : ∀ x : EuclideanSpace ℝ (Fin n),
      (stdCoordProj n 1 hn).val x = ⟪e0, x⟫_ℝ • e0 := fun x ↦ by
    rw [stdCoordProj_one_eq_inner_smul hn, EuclideanSpace.inner_single_left]; simp [e0]
  refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  change U ((stdCoordProj n 1 hn).val (U.symm x) + tailEmbed (P'.val (T.adjoint (U.symm x)))) =
    (stdCoordProj n 1 hn).val x + tailEmbed (U' (P'.val (U'.symm (T.adjoint x))))
  rw [map_add, hQ0_inner, hQ0_inner, map_smul, hUe0, hU_tail, hTadj_Uinv,
    ← hUinve0, U.symm.inner_map_map, hUinve0]

private lemma continuous_liftCoordProj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Continuous (liftCoordProj (n := n) (j := j) hj1 hjn) :=
  continuous_induced_rng.2 <| continuous_const.add <|
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - 1)))
      (EuclideanSpace ℝ (Fin n))) tailEmbed.toContinuousLinearMap).continuous.comp <|
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n - 1)))
        (EuclideanSpace ℝ (Fin (n - 1)))).flip
        tailEmbed.toContinuousLinearMap.adjoint).continuous.comp continuous_subtypeVal

private lemma exists_liftCoordProj_of_mem_fiber_e0 {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j}
    (hP : P ∈ grassmannFiber n j (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))) :
    ∃ P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1),
      liftCoordProj hj1 hjn P' = P := by
  have hn : 1 ≤ n := by omega
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let T := tailEmbed (n := n).toContinuousLinearMap
  have hPe0 : P.val e0 = e0 := hP
  have hP_tail_eq : ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      T (T.adjoint (P.val (tailEmbed y))) = P.val (tailEmbed y) := fun y ↦ by
    apply WithLp.ofLp_injective 2; funext i
    change (tailEmbed (T.adjoint (P.val (tailEmbed y)))).ofLp i = (P.val (tailEmbed y)).ofLp i
    rw [tailEmbed_apply_ofLp]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]; rw [fin_eq_zero_mk hn hi]
      have hsym : ⟪P.val e0, tailEmbed y⟫_ℝ = ⟪e0, P.val (tailEmbed y)⟫_ℝ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.property.1) e0 (tailEmbed y)
      rw [hPe0, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
        tailEmbed_apply_ofLp] at hsym
      simpa using hsym
    · simp only [hi, ↓reduceDIte]
      change (T.adjoint (P.val (tailEmbed y))).ofLp ⟨i.val - 1, fin_pred_lt i hi⟩ = _
      rw [tailEmbed_adjoint_apply, fin_pred_succ_eq i hi]
  let A : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    T.adjoint.comp (P.val.comp T)
  have hdecomp : P.val = (stdCoordProj n 1 hn).val + T.comp (A.comp T.adjoint) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsplit : x = (stdCoordProj n 1 hn).val x + T (T.adjoint x) := by
      apply WithLp.ofLp_injective 2; funext i
      rw [PiLp.add_apply, stdCoordProj_one_apply_ofLp hn]
      change x.ofLp i = (if i.val = 0 then x.ofLp ⟨0, hn⟩ else 0) + (tailEmbed (T.adjoint x)).ofLp i
      rw [tailEmbed_apply_ofLp]
      by_cases hi : i.val = 0
      · rw [fin_eq_zero_mk hn hi]; simp
      · simp only [hi, ↓reduceIte, ↓reduceDIte, zero_add]
        change x.ofLp i = (T.adjoint x).ofLp ⟨i.val - 1, fin_pred_lt i hi⟩
        rw [tailEmbed_adjoint_apply, fin_pred_succ_eq i hi]
    conv_lhs => rw [hsplit, map_add, stdCoordProj_one_eq_inner_smul hn, map_smul, hPe0,
      ← stdCoordProj_one_eq_inner_smul hn]
    change (stdCoordProj n 1 hn).val x + P.val (tailEmbed (T.adjoint x)) =
      (stdCoordProj n 1 hn).val x + T (T.adjoint (P.val (tailEmbed (T.adjoint x))))
    rw [hP_tail_eq (T.adjoint x)]
  have hA_mem : A ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1) := by
    refine ⟨?_, ContinuousLinearMap.ext fun y ↦ ?_, ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        (show P.val.adjoint = P.val from P.property.1), ContinuousLinearMap.comp_assoc]
    · change T.adjoint (P.val (T (T.adjoint (P.val (tailEmbed y))))) =
        T.adjoint (P.val (tailEmbed y))
      rw [hP_tail_eq y, show P.val (P.val (tailEmbed y)) = P.val (tailEmbed y) from
        congr($(P.property.2.1.eq) (tailEmbed y))]
    · have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) P.val.toLinearMap =
          1 + LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n - 1))) A.toLinearMap := by
        conv_lhs => rw [hdecomp]
        rw [ContinuousLinearMap.toLinearMap_add, map_add,
          show LinearMap.trace ℝ _ (stdCoordProj n 1 hn).val.toLinearMap = 1 by
            simpa using (stdCoordProj n 1 hn).property.2.2,
          ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
          ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc,
          ← ContinuousLinearMap.toLinearMap_comp, tailEmbed_adjoint_comp_tailEmbed]
        change 1 + LinearMap.trace ℝ _ (A.toLinearMap.comp LinearMap.id) = _
        rw [LinearMap.comp_id]
      have hPj := P.property.2.2
      rw [htr] at hPj; rw [Nat.cast_sub hj1, Nat.cast_one]; linarith
  exact ⟨⟨A, hA_mem⟩, Subtype.ext hdecomp.symm⟩

end StabilizerBlockEmbed

/-! ### 3. Canonical Fiber Embedding and Invariant Fiber Probability Measure $\nu_j^u$ -/

section GrassmannFiberMeasure

/-- Existence of an orthogonal matrix `Q ∈ O(n)` sending `e₀` to any unit vector `u ∈ S^{n-1}`. -/
theorem exists_orth_apply_single_zero {n : ℕ} (hn : 1 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      orthToLinearIsometryEquiv Q (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = u.val := by
  obtain ⟨T, hT⟩ := Convex.exists_linearIsometryEquiv_apply_eq (by
    rw [norm_euclideanSingle_one, mem_sphere_zero_iff_norm.mp u.property] :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = ‖(u : EuclideanSpace ℝ (Fin n))‖)
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective n T
  exact ⟨Q, by rw [hQ, hT]⟩

/-- Chosen orthogonal matrix `Q_u ∈ O(n)` sending `e₀ = EuclideanSpace.single ⟨0, hn⟩ 1` to `u`.
All measure-theoretic constructions below are proved completely independent of this choice. -/
def orthOfSphereVec {n : ℕ} (hn : 1 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Matrix.orthogonalGroup (Fin n) ℝ :=
  Classical.choose (exists_orth_apply_single_zero hn u)

/-- `orthOfSphereVec hn u` maps `e₀` to `u`. -/
theorem orthToLinearIsometryEquiv_orthOfSphereVec {n : ℕ} (hn : 1 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthToLinearIsometryEquiv (orthOfSphereVec hn u)
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = u.val :=
  Classical.choose_spec (exists_orth_apply_single_zero hn u)

/-- Action of an orthogonal matrix `Q ∈ O(n)` on the unit sphere `S^{n-1}`. -/
@[expose] def orthSphereAction {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨orthToLinearIsometryEquiv Q u.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp
        u.property]⟩

@[simp, grind =]
theorem coe_orthSphereAction {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (orthSphereAction Q u : EuclideanSpace ℝ (Fin n)) = orthToLinearIsometryEquiv Q u.val := rfl

/-- Canonical fiber embedding $\mathrm{Gr}_{j-1, n-1} \to \mathrm{Gr}_{j, n}^u$, lifting a
`(j - 1)`-plane in `ℝ^{n-1}` into `ℝ e₀ ⊕ ℝ^{n-1}` and rotating `e₀ ↦ u` via `orthOfSphereVec`. -/
def grassmannFiberEmbed {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j :=
  orthConjProj (orthOfSphereVec (by omega) u) (liftCoordProj hj1 hjn P')

/-- Continuity of `MeasureTheory.grassmannFiberEmbed`. -/
@[continuity, fun_prop]
theorem continuous_grassmannFiberEmbed {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Continuous (grassmannFiberEmbed hj1 hjn u) :=
  (continuous_orthConjProj_right _).comp (continuous_liftCoordProj hj1 hjn)

/-- Measurability of `MeasureTheory.grassmannFiberEmbed`. -/
@[fun_prop]
theorem measurable_grassmannFiberEmbed {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Measurable (grassmannFiberEmbed hj1 hjn u) :=
  (continuous_grassmannFiberEmbed hj1 hjn u).measurable

/-- Every image of `grassmannFiberEmbed hj1 hjn u` lies in the fiber `grassmannFiber n j u`. -/
theorem grassmannFiberEmbed_mem_grassmannFiber {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P' : projectionGrassmannian (EuclideanSpace ℝ (Fin (n - 1))) (j - 1)) :
    grassmannFiberEmbed hj1 hjn u P' ∈ grassmannFiber n j u.val := by
  have hn : 1 ≤ n := by omega
  rw [grassmannFiberEmbed, ← orthToLinearIsometryEquiv_orthOfSphereVec hn u,
    orthConjProj_mem_grassmannFiber_iff, mem_grassmannFiber_iff]
  change (stdCoordProj n 1 hn).val (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) +
      tailEmbed (P'.val (tailEmbed.toContinuousLinearMap.adjoint
        (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)))) =
    EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  rw [tailEmbed_adjoint_single_zero hn, map_zero, map_zero, add_zero]
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
  rw [stdCoordProj_one_apply_ofLp hn]
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hi : i.val = 0 <;> simp [hi, fin_eq_zero_mk hn, fin_ne_zero_mk hn]

/-- Canonical invariant fiber probability measure $\nu_j^u$ on
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j`, supported on `grassmannFiber n j u`. -/
@[expose] def grassmannFiberMeasure (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Measure (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :=
  (orthogonalHaarProbMeasure (n - 1)).map fun Q' ↦
    orthConjProj (orthOfSphereVec (by omega) u * orthBlockEmbed (by omega) Q')
      (stdCoordProj n j hjn)

/-- Definitional unfolding of `MeasureTheory.grassmannFiberMeasure`. -/
theorem grassmannFiberMeasure_def (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannFiberMeasure n j hj1 hjn u = (orthogonalHaarProbMeasure (n - 1)).map fun Q' ↦
      orthConjProj (orthOfSphereVec (by omega) u * orthBlockEmbed (by omega) Q')
        (stdCoordProj n j hjn) := rfl

/-- The orbit pushforward `grassmannFiberMeasure` coincides with the pushforward of
`grassmannianMeasure (n - 1) (j - 1)` along `grassmannFiberEmbed`. -/
theorem grassmannFiberMeasure_eq_map_grassmannFiberEmbed (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannFiberMeasure n j hj1 hjn u =
      (grassmannianMeasure (n - 1) (j - 1) (by omega)).map (grassmannFiberEmbed hj1 hjn u) := by
  rw [grassmannFiberMeasure_def, grassmannianMeasure_def,
    Measure.map_map (measurable_grassmannFiberEmbed hj1 hjn u) (measurable_orthConjProj_left _)]
  congr 1; funext Q'; simp only [Function.comp_apply, grassmannFiberEmbed, orthConjProj_mul]
  rw [← orthConjProj_orthBlockEmbed_liftCoordProj hj1 hjn Q', liftCoordProj_stdCoordProj hj1 hjn]

/-- `grassmannFiberMeasure n j hj1 hjn u` is a probability measure. -/
instance instIsProbabilityMeasureGrassmannFiberMeasure (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsProbabilityMeasure (grassmannFiberMeasure n j hj1 hjn u) := by
  rw [grassmannFiberMeasure_eq_map_grassmannFiberEmbed]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_grassmannFiberEmbed hj1 hjn u).aemeasurable).2 inferInstance

/-- `grassmannFiberMeasure n j hj1 hjn u` is supported on the fiber `grassmannFiber n j u`:
almost every `P` satisfies `P.1 u = u`. -/
theorem ae_mem_grassmannFiber_grassmannFiberMeasure (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∀ᵐ P ∂grassmannFiberMeasure n j hj1 hjn u, P.val (u : EuclideanSpace ℝ (Fin n)) = u.val := by
  rw [grassmannFiberMeasure_eq_map_grassmannFiberEmbed,
    ae_map_iff (measurable_grassmannFiberEmbed hj1 hjn u).aemeasurable
      (isClosed_grassmannFiber n j u.val).measurableSet]
  exact Filter.Eventually.of_forall fun P' ↦ grassmannFiberEmbed_mem_grassmannFiber hj1 hjn u P'

/-- Independence of `grassmannFiberMeasure` from the chosen orthogonal matrix `R` sending `e₀` to
`u`. -/
theorem grassmannFiberMeasure_eq_map_of_apply_single_zero (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {R : Matrix.orthogonalGroup (Fin n) ℝ}
    (hR : orthToLinearIsometryEquiv R (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) =
      u.val) :
    grassmannFiberMeasure n j hj1 hjn u =
      (orthogonalHaarProbMeasure (n - 1)).map fun Q' ↦
        orthConjProj (R * orthBlockEmbed (by omega) Q') (stdCoordProj n j hjn) := by
  have hn : 1 ≤ n := by omega
  have hfix : orthToLinearIsometryEquiv (R⁻¹ * orthOfSphereVec hn u)
      (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
    rw [orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_orthOfSphereVec, ← hR,
      ← orthToLinearIsometryEquiv_mul_apply, inv_mul_cancel, map_one]; rfl
  obtain ⟨S', hS'⟩ := exists_orthBlockEmbed_of_fix_single_zero hn hfix
  have hQu : orthOfSphereVec hn u = R * orthBlockEmbed hn S' := by
    rw [hS', ← mul_assoc, mul_inv_cancel, one_mul]
  rw [grassmannFiberMeasure_def]
  have hfn : (fun Q' ↦ orthConjProj (orthOfSphereVec hn u * orthBlockEmbed hn Q')
        (stdCoordProj n j hjn)) =
      (fun Q' ↦ orthConjProj (R * orthBlockEmbed hn Q') (stdCoordProj n j hjn)) ∘ (S' * ·) :=
    funext fun Q' ↦ by simp only [Function.comp_apply, hQu, mul_assoc, ← map_mul]
  have hmeasR : Measurable fun Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      orthConjProj (R * orthBlockEmbed hn Q') (stdCoordProj n j hjn) :=
    (measurable_orthConjProj_left _).comp
      ((measurable_const_mul R).comp (measurable_orthBlockEmbed hn))
  rw [hfn, ← Measure.map_map hmeasR (measurable_const_mul S'), map_mul_left_eq_self]

/-- **$O(n)$-equivariance of `grassmannFiberMeasure`**: pushing $\nu_j^u$ forward by
`orthConjProj Q` yields $\nu_j^{Qu}$. -/
theorem map_orthConjProj_grassmannFiberMeasure (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (grassmannFiberMeasure n j hj1 hjn u).map (orthConjProj Q) =
      grassmannFiberMeasure n j hj1 hjn (orthSphereAction Q u) := by
  have hn : 1 ≤ n := by omega
  have hmeas : Measurable fun Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
      orthConjProj (orthOfSphereVec hn u * orthBlockEmbed hn Q') (stdCoordProj n j hjn) :=
    (measurable_orthConjProj_left _).comp
      ((measurable_const_mul _).comp (measurable_orthBlockEmbed hn))
  rw [grassmannFiberMeasure_def, Measure.map_map (measurable_orthConjProj_right Q) hmeas]
  have hQu : orthToLinearIsometryEquiv (Q * orthOfSphereVec hn u)
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = (orthSphereAction Q u).val := by
    rw [orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_orthOfSphereVec]; rfl
  rw [grassmannFiberMeasure_eq_map_of_apply_single_zero n j hj1 hjn (orthSphereAction Q u) hQu]
  congr 1; funext Q'; simp only [Function.comp_apply, ← orthConjProj_mul, mul_assoc]

/-- Antipodal invariance of the fiber measure: $\nu_j^{-u} = \nu_j^u$. -/
theorem grassmannFiberMeasure_neg (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannFiberMeasure n j hj1 hjn (-u) = grassmannFiberMeasure n j hj1 hjn u := by
  let negI : Matrix.orthogonalGroup (Fin n) ℝ := ⟨-1, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
      neg_mul_neg, one_mul]⟩
  have hneg_act : ∀ x : EuclideanSpace ℝ (Fin n),
      orthToLinearIsometryEquiv negI x = -x := fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
    rw [orthToLinearIsometryEquiv_apply]
    change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = -x.ofLp i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  have hconj_id : orthConjProj (k := j) negI = id := funext fun P ↦
    Subtype.ext <| ContinuousLinearMap.ext fun x ↦ by
      have hinv : (orthToLinearIsometryEquiv negI).symm x = -x :=
        (orthToLinearIsometryEquiv negI).injective <| by
          rw [LinearIsometryEquiv.apply_symm_apply, hneg_act, neg_neg]
      simp [orthConjProj_apply, hneg_act, hinv]
  have hmap := map_orthConjProj_grassmannFiberMeasure n j hj1 hjn negI u
  rw [show orthSphereAction negI u = -u from Subtype.ext (hneg_act u.val), hconj_id, Measure.map_id]
    at hmap
  exact hmap.symm

/-- **Uniqueness of the stabilizer-invariant fiber probability measure**: any probability measure
`μ` on `projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j` supported on `grassmannFiber n j u`
and invariant under every `Q ∈ O(n)` fixing `u` equals `grassmannFiberMeasure n j hj1 hjn u`. -/
theorem eq_grassmannFiberMeasure_of_stabInvariant (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (μ : Measure (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j))
    [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ P ∂μ, P ∈ grassmannFiber n j u.val)
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      orthToLinearIsometryEquiv Q u.val = u.val → μ.map (orthConjProj Q) = μ) :
    μ = grassmannFiberMeasure n j hj1 hjn u := by
  have hn : 1 ≤ n := by omega
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let Qu := orthOfSphereVec hn u; let γ := orthogonalHaarProbMeasure (n - 1)
  let P₀ := stdCoordProj n j hjn
  have hQu_inv : orthToLinearIsometryEquiv Qu⁻¹ u.val = e0 :=
      (orthToLinearIsometryEquiv Qu).injective
    (by rw [← orthToLinearIsometryEquiv_mul_apply, mul_inv_cancel, map_one,
      orthToLinearIsometryEquiv_orthOfSphereVec]; rfl)
  ext s hs
  let g : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ≥0∞ :=
    s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  let act : Matrix.orthogonalGroup (Fin (n - 1)) ℝ → Matrix.orthogonalGroup (Fin n) ℝ :=
    fun Q' ↦ Qu * orthBlockEmbed hn Q' * Qu⁻¹
  let F : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ≥0∞ :=
    fun p ↦ g (orthConjProj (act p.1) p.2)
  have hF : Measurable F := hg.comp ((measurable_orthConjProj n j).comp
    ((((continuous_const.mul (continuous_orthBlockEmbed hn)).mul
      continuous_const).measurable).prodMap measurable_id))
  have hLHS : ∫⁻ Q', ∫⁻ P, F (Q', P) ∂μ ∂γ = μ s := by
    have hinner : ∀ Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ,
        ∫⁻ P, F (Q', P) ∂μ = μ s := fun Q' ↦ by
      have hfix : orthToLinearIsometryEquiv (act Q') u.val = u.val := by
        rw [show act Q' = Qu * orthBlockEmbed hn Q' * Qu⁻¹ from rfl,
          orthToLinearIsometryEquiv_mul_apply, orthToLinearIsometryEquiv_mul_apply, hQu_inv,
          orthToLinearIsometryEquiv_orthBlockEmbed_single_zero,
          orthToLinearIsometryEquiv_orthOfSphereVec]
      change ∫⁻ P, g (orthConjProj (act Q') P) ∂μ = μ s
      rw [← lintegral_map hg (measurable_orthConjProj_right (act Q')), hinv (act Q') hfix]
      exact lintegral_indicator_one hs
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ P, ∫⁻ Q', F (Q', P) ∂γ ∂μ = grassmannFiberMeasure n j hj1 hjn u s := by
    have hinner : ∀ᵐ P ∂μ, ∫⁻ Q', F (Q', P) ∂γ = grassmannFiberMeasure n j hj1 hjn u s := by
      filter_upwards [hsupp] with P hP
      have hP0 : orthConjProj Qu⁻¹ P ∈ grassmannFiber n j e0 := by
        rw [← hQu_inv, orthConjProj_mem_grassmannFiber_iff]; exact hP
      obtain ⟨P', hP'⟩ := exists_liftCoordProj_of_mem_fiber_e0 hj1 hjn hP0
      obtain ⟨R', hR'⟩ := exists_orthConjProj_eq (stdCoordProj (n - 1) (j - 1) (by omega)) P'
      have hP_eq : P = orthConjProj (Qu * orthBlockEmbed hn R') P₀ := by
        have h1 : orthConjProj Qu⁻¹ P = orthConjProj (orthBlockEmbed hn R') P₀ := by
          rw [← hP', ← hR', ← orthConjProj_orthBlockEmbed_liftCoordProj hj1 hjn R',
            liftCoordProj_stdCoordProj hj1 hjn]
        calc P = orthConjProj Qu (orthConjProj Qu⁻¹ P) := (orthConjProj_orthConjProj_inv Qu P).symm
          _ = orthConjProj Qu (orthConjProj (orthBlockEmbed hn R') P₀) := by rw [h1]
          _ = orthConjProj (Qu * orthBlockEmbed hn R') P₀ := (orthConjProj_mul _ _ _).symm
      have hmeas_map : Measurable fun Q' : Matrix.orthogonalGroup (Fin (n - 1)) ℝ ↦
          orthConjProj (Qu * orthBlockEmbed hn Q') P₀ :=
        (measurable_orthConjProj_left P₀).comp
          ((measurable_const_mul Qu).comp (measurable_orthBlockEmbed hn))
      have heq_fn : (fun Q' ↦ F (Q', P)) =
          fun Q' ↦ g (orthConjProj (Qu * orthBlockEmbed hn (Q' * R')) P₀) := funext fun Q' ↦ by
        simp only [F, act, hP_eq, ← orthConjProj_mul, map_mul, mul_assoc, inv_mul_cancel_left]
      rw [heq_fn, lintegral_mul_right_eq_self
          (fun Q' ↦ g (orthConjProj (Qu * orthBlockEmbed hn Q') P₀)) R',
        ← lintegral_map hg hmeas_map, ← grassmannFiberMeasure_def n j hj1 hjn u]
      exact lintegral_indicator_one hs
    rw [lintegral_congr_ae hinner]; simp
  have hfub := (lintegral_prod (μ := γ) (ν := μ) F hF.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := μ) F hF.aemeasurable)
  rwa [hLHS, hRHS] at hfub

private lemma isQuotientMap_orth_apply_single_zero {n : ℕ} (hn : 1 ≤ n) :
    Topology.IsQuotientMap
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        orthSphereAction Q ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), by
          rw [mem_sphere_zero_iff_norm, norm_euclideanSingle_one]⟩) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun u ↦ let ⟨Q, hQ⟩ := exists_orth_apply_single_zero hn u; ⟨Q, Subtype.ext hQ⟩)
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))).continuous.comp
      (continuous_orthToLinearIsometryEquiv n)).subtype_mk _)

/-- **Weak continuity of the fiber measure in `u`**: for every continuous function
`f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ`, the fiber average
`u ↦ ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u` is continuous on the unit sphere `S^{n-1}`. -/
theorem continuous_integral_grassmannFiberMeasure {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ} (hf : Continuous f) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u := by
  have hn : 1 ≤ n := by omega
  let e0_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_euclideanSingle_one]⟩
  refine ((isQuotientMap_orth_apply_single_zero hn).continuous_iff
    (g := fun u ↦ ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u)).mpr ?_
  have hcomp : ((fun u ↦ ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u) ∘
        fun Q ↦ orthSphereAction Q e0_sph) =
      fun Q ↦ ∫ P, f (orthConjProj Q P) ∂grassmannFiberMeasure n j hj1 hjn e0_sph :=
    funext fun Q ↦ by
      rw [Function.comp_apply, ← map_orthConjProj_grassmannFiberMeasure n j hj1 hjn Q e0_sph,
        integral_map (measurable_orthConjProj_right Q).aemeasurable hf.aestronglyMeasurable]
  rw [hcomp]
  have : CompactSpace (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :=
    isCompact_iff_compactSpace.mp (isCompact_projectionGrassmannian (E := EuclideanSpace ℝ (Fin n)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (s := (Set.univ : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j))) hf.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun Q ↦ (hf.comp (continuous_orthConjProj_right Q)).aestronglyMeasurable)
    (fun Q ↦ Filter.Eventually.of_forall fun P ↦ hC (orthConjProj Q P) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun P ↦ hf.comp (continuous_orthConjProj_left P))

end GrassmannFiberMeasure

/-! ### 4. Grassmannian Radon Transform $R_{j,1}$ and Double-Fibration Averaging -/

section GrassmannRadonToOne

/-- The Grassmannian Radon transform $R_{j,1} : C(\mathrm{Gr}_{j,n}) \to C(S^{n-1})$,
mapping `f` to its fiber average `(R_{j,1} f)(u) = ∫ P, f P ∂ν_j^u`. -/
@[expose] def grassmannRadonToOne (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u

/-- Definitional unfolding of `MeasureTheory.grassmannRadonToOne`. -/
theorem grassmannRadonToOne_def (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n j hj1 hjn f u = ∫ P, f P ∂grassmannFiberMeasure n j hj1 hjn u := rfl

/-- Evenness of $R_{j,1} f$ on the unit sphere: `(R_{j,1} f)(-u) = (R_{j,1} f)(u)`. -/
@[simp, grind =]
theorem grassmannRadonToOne_neg (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n j hj1 hjn f (-u) = grassmannRadonToOne n j hj1 hjn f u := by
  rw [grassmannRadonToOne_def, grassmannRadonToOne_def, grassmannFiberMeasure_neg]

/-- $R_{j,1}$ preserves constant functions. -/
@[simp]
theorem grassmannRadonToOne_const (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (c : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n j hj1 hjn (fun _ ↦ c) u = c := by
  rw [grassmannRadonToOne_def, integral_const, probReal_univ, one_smul]

/-- Additivity of $R_{j,1}$ for integrable functions. -/
theorem grassmannRadonToOne_add (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f g : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Integrable f (grassmannFiberMeasure n j hj1 hjn u))
    (hg : Integrable g (grassmannFiberMeasure n j hj1 hjn u)) :
    grassmannRadonToOne n j hj1 hjn (fun P ↦ f P + g P) u =
      grassmannRadonToOne n j hj1 hjn f u + grassmannRadonToOne n j hj1 hjn g u :=
  integral_add hf hg

/-- Scalar homogeneity of $R_{j,1}$. -/
theorem grassmannRadonToOne_smul (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (c : ℝ)
    (f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    grassmannRadonToOne n j hj1 hjn (fun P ↦ c * f P) u =
      c * grassmannRadonToOne n j hj1 hjn f u := integral_const_mul c f

/-- Monotonicity of $R_{j,1}$ for integrable functions with `f ≤ g`. -/
theorem grassmannRadonToOne_mono (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f g : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Integrable f (grassmannFiberMeasure n j hj1 hjn u))
    (hg : Integrable g (grassmannFiberMeasure n j hj1 hjn u)) (hfg : ∀ P, f P ≤ g P) :
    grassmannRadonToOne n j hj1 hjn f u ≤ grassmannRadonToOne n j hj1 hjn g u :=
  integral_mono hf hg hfg

/-- **$O(n)$-equivariance of $R_{j,1}$**:
`(R_{j,1} (f ∘ orthConjProj Q))(u) = (R_{j,1} f)(Q u)` for every `Q ∈ O(n)`. -/
theorem grassmannRadonToOne_orthConjProj (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ}
    (hf : AEStronglyMeasurable f (grassmannFiberMeasure n j hj1 hjn (orthSphereAction Q u))) :
    grassmannRadonToOne n j hj1 hjn (fun P ↦ f (orthConjProj Q P)) u =
      grassmannRadonToOne n j hj1 hjn f (orthSphereAction Q u) := by
  have hmap := map_orthConjProj_grassmannFiberMeasure n j hj1 hjn Q u
  rw [grassmannRadonToOne_def, grassmannRadonToOne_def, ← hmap,
    integral_map (measurable_orthConjProj_right Q).aemeasurable (hmap.symm ▸ hf)]

/-- Continuity of $R_{j,1} f$ on $S^{n-1}$ for every continuous function `f` on `Gr_{j,n}`. -/
@[continuity, fun_prop]
theorem continuous_grassmannRadonToOne (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ} (hf : Continuous f) :
    Continuous (grassmannRadonToOne n j hj1 hjn f) :=
  continuous_integral_grassmannFiberMeasure hj1 hjn hf

/-- **Double-fibration spherical averaging identity** (uniform probability sphere measure):
for `1 ≤ j ≤ n` and every continuous `f : Gr_{j,n} → ℝ`,
`∫ u ∈ S^{n-1}, (R_{j,1} f)(u) dσ_unif(u) = ∫ P ∈ Gr_{j,n}, f(P) dν_{j,n}(P)`. -/
theorem integral_grassmannRadonToOne_eq_integral_grassmannianMeasure
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ} (hf : Continuous f) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        grassmannRadonToOne n j hj1 hjn f u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ P, f P ∂grassmannianMeasure n j hjn := by
  have hn : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have : CompactSpace (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :=
    isCompact_iff_compactSpace.mp (isCompact_projectionGrassmannian (E := EuclideanSpace ℝ (Fin n)))
  let γ := orthogonalHaarProbMeasure n
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let F : Matrix.orthogonalGroup (Fin n) ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun p ↦ grassmannRadonToOne n j hj1 hjn f (orthSphereAction p.1 p.2)
  have hact_cont : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ orthSphereAction p.1 p.2 :=
    (((continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hF_int : Integrable F (γ.prod σ) :=
    ((continuous_grassmannRadonToOne n j hj1 hjn hf).comp hact_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace F)
  have hLHS : ∫ Q, ∫ u, F (Q, u) ∂σ ∂γ = ∫ u, grassmannRadonToOne n j hj1 hjn f u ∂σ := by
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫ u, F (Q, u) ∂σ = ∫ u, grassmannRadonToOne n j hj1 hjn f u ∂σ := fun Q ↦ by
      have hmeasQ : Measurable (orthSphereAction Q) :=
        (((orthToLinearIsometryEquiv Q).continuous.comp
          continuous_subtypeVal).subtype_mk _).measurable
      have hmapQ : σ.map (orthSphereAction Q) = σ :=
        (orthToLinearIsometryEquiv Q).map_uniformSphereMeasure
      change ∫ u, grassmannRadonToOne n j hj1 hjn f (orthSphereAction Q u) ∂σ = _
      rw [← integral_map hmeasQ.aemeasurable
          (continuous_grassmannRadonToOne n j hj1 hjn hf).aestronglyMeasurable, hmapQ]
    simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]
  have hRHS : ∫ u, ∫ Q, F (Q, u) ∂γ ∂σ = ∫ P, f P ∂grassmannianMeasure n j hjn := by
    have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ Q, F (Q, u) ∂γ = ∫ P, f P ∂grassmannianMeasure n j hjn := fun u ↦ by
      let ν := grassmannFiberMeasure n j hj1 hjn u
      let G : Matrix.orthogonalGroup (Fin n) ℝ ×
          projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ :=
        fun p ↦ f (orthConjProj p.1 p.2)
      have hG_int : Integrable G (γ.prod ν) :=
        (hf.comp (continuous_orthConjProj n j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace G)
      have h1 : ∫ Q, F (Q, u) ∂γ = ∫ Q, ∫ P, G (Q, P) ∂ν ∂γ :=
        integral_congr_ae (Filter.Eventually.of_forall fun Q ↦
          (grassmannRadonToOne_orthConjProj n j hj1 hjn Q u hf.aestronglyMeasurable).symm)
      rw [h1, integral_integral_swap hG_int]
      have h2 : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j,
          ∫ Q, G (Q, P) ∂γ = ∫ P', f P' ∂grassmannianMeasure n j hjn := fun P ↦ by
        obtain ⟨R, rfl⟩ := exists_orthConjProj_eq (stdCoordProj n j hjn) P
        change ∫ Q, f (orthConjProj Q (orthConjProj R (stdCoordProj n j hjn))) ∂γ = _
        simp_rw [← orthConjProj_mul]
        rw [integral_mul_right_eq_self (fun Q ↦ f (orthConjProj Q (stdCoordProj n j hjn))) R,
          grassmannianMeasure_def,
          integral_map (measurable_orthConjProj_left _).aemeasurable hf.aestronglyMeasurable]
      simp_rw [h2]; rw [integral_const, probReal_univ, one_smul]
    simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]
  rw [← hLHS, integral_integral_swap hF_int, hRHS]

/-- **Double-fibration spherical averaging identity** (surface measure `volume.toSphere`):
for `1 ≤ j ≤ n` and every continuous `f : Gr_{j,n} → ℝ`,
`(n * κ_n)⁻¹ * ∫ u ∈ S^{n-1}, (R_{j,1} f)(u) dσ(u) = ∫ P ∈ Gr_{j,n}, f(P) dν_{j,n}(P)`. -/
theorem toSphere_integral_grassmannRadonToOne_eq_integral_grassmannianMeasure
    (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j → ℝ} (hf : Continuous f) :
    ((n : ℝ) * ConvexBody.unitBallVol n)⁻¹ *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          grassmannRadonToOne n j hj1 hjn f u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ P, f P ∂grassmannianMeasure n j hjn := by
  rw [← integral_grassmannRadonToOne_eq_integral_grassmannianMeasure n j hj1 hjn hf,
    TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul]
  congr 1; rw [ENNReal.toReal_inv, ← Measure.real, ConvexBody.toSphere_volume_real_univ n]

end GrassmannRadonToOne

end MeasureTheory

/-! ### 5. Projection Volume $\mathrm{vol}_j(K \mid E)$ of Convex Bodies -/

namespace ConvexBody

section ProjVol

private lemma isCompact_projImage {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    IsCompact (Subtype.val ⁻¹' (P.val '' (K : Set (EuclideanSpace ℝ (Fin n)))) :
      Set (LinearMap.range P.val.toLinearMap)) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] LinearMap.range P.val.toLinearMap :=
    P.val.codRestrict (LinearMap.range P.val.toLinearMap) fun x ↦ ⟨x, rfl⟩
  have heq : (Subtype.val ⁻¹' (P.val '' (K : Set (EuclideanSpace ℝ (Fin n)))) :
      Set (LinearMap.range P.val.toLinearMap)) = L '' (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.ext fun _ ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  rw [heq]; exact K.isCompact.image L.continuous

/-- The $j$-dimensional projection volume $\mathrm{vol}_j(K \mid E)$ of a convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin n))` onto the `j`-dimensional subspace
`LinearMap.range P.1.toLinearMap` represented by `P ∈ projectionGrassmannian`. -/
@[expose] def projVol {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) : ℝ :=
  (volume : Measure (LinearMap.range P.val.toLinearMap)).real
    (Subtype.val ⁻¹' (P.val '' (K : Set (EuclideanSpace ℝ (Fin n)))))

/-- Definitional unfolding of `ConvexBody.projVol`. -/
theorem projVol_def {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    K.projVol P = (volume : Measure (LinearMap.range P.val.toLinearMap)).real
      (Subtype.val ⁻¹' (P.val '' (K : Set (EuclideanSpace ℝ (Fin n))))) := rfl

/-- Projection volume is nonnegative. -/
theorem projVol_nonneg {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    0 ≤ K.projVol P := measureReal_nonneg

/-- Projection volume is monotone with respect to inclusion of convex bodies. -/
theorem projVol_mono {n j : ℕ} {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hKL : K ≤ L)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) : K.projVol P ≤ L.projVol P :=
  measureReal_mono (fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hKL hx, hxy⟩)
    (isCompact_projImage L P).measure_lt_top.ne

/-- Projection volume is invariant under translating the convex body:
`(x +ᵥ K).projVol P = K.projVol P`. -/
@[simp, grind =]
theorem projVol_vadd {n j : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    (x +ᵥ K).projVol P = K.projVol P := by
  rw [projVol_def, projVol_def]
  let w : LinearMap.range P.val.toLinearMap := ⟨P.val x, ⟨x, rfl⟩⟩
  have htrans : (Subtype.val ⁻¹' (P.val '' ((x +ᵥ K : ConvexBody _) : Set _)) :
      Set (LinearMap.range P.val.toLinearMap)) =
      w +ᵥ (Subtype.val ⁻¹' (P.val '' (K : Set _)) : Set (LinearMap.range P.val.toLinearMap)) :=
    Set.ext fun _ ↦
      ⟨by rintro ⟨_, hz, hzy⟩; rw [coe_vadd] at hz; rcases hz with ⟨a, ha, rfl⟩
          exact ⟨⟨P.val a, ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, Subtype.ext (by simpa [w, map_add] using hzy)⟩,
       by rintro ⟨_, ⟨a, ha, hza⟩, rfl⟩
          exact ⟨x + a, by rw [coe_vadd]; exact ⟨a, ha, rfl⟩, by simp [w, map_add, hza]⟩⟩
  rw [htrans, Measure.real, Measure.real, measure_vadd]

/-- Projection volume is positively `j`-homogeneous in `K`:
for `0 ≤ c`, `(c • K).projVol P = c ^ j * K.projVol P`. -/
theorem projVol_smul {n j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    (c • K).projVol P = c ^ j * K.projVol P := by
  rw [projVol_def, projVol_def]
  have hsmul : (Subtype.val ⁻¹' (P.val '' ((c • K : ConvexBody _) : Set _)) :
      Set (LinearMap.range P.val.toLinearMap)) =
      c • (Subtype.val ⁻¹' (P.val '' (K : Set _)) : Set (LinearMap.range P.val.toLinearMap)) :=
    Set.ext fun _ ↦
      ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, hzy⟩
          exact ⟨⟨P.val a, ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, Subtype.ext (by simpa [map_smul] using hzy)⟩,
       by rintro ⟨_, ⟨a, ha, hza⟩, rfl⟩
          exact ⟨c • a, smul_mem_smul_set ha, by simp [map_smul, hza]⟩⟩
  rw [hsmul, Measure.real, Measure.real, Measure.addHaar_smul volume c,
    finrank_range_of_mem_projectionGrassmannian P.property, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hc j)]

/-- Projection volume is invariant under central reflection: `(-K).projVol P = K.projVol P`. -/
@[simp, grind =]
theorem projVol_neg {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    (-K).projVol P = K.projVol P := by
  rw [projVol_def, projVol_def]
  have hneg : (Subtype.val ⁻¹' (P.val '' ((-K : ConvexBody _) : Set _)) :
      Set (LinearMap.range P.val.toLinearMap)) =
      -(Subtype.val ⁻¹' (P.val '' (K : Set _)) : Set (LinearMap.range P.val.toLinearMap)) :=
    Set.ext fun _ ↦
      ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨-z, hz, by simpa [map_neg, neg_eq_iff_eq_neg] using hzy⟩,
       fun ⟨z, hz, hzy⟩ ↦ ⟨-z, by simpa using hz, by simpa [map_neg] using congrArg Neg.neg hzy⟩⟩
  rw [hneg, Measure.real, Measure.real, Measure.measure_neg]

/-- **$O(n)$-invariance of projection volume**:
`(K.map (orthToLinearIsometryEquiv Q).toContinuousLinearMap).projVol (orthConjProj Q P) =
K.projVol P`. -/
theorem projVol_orth {n j : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    (K.map (orthToLinearIsometryEquiv Q).toContinuousLinearMap).projVol (orthConjProj Q P) =
      K.projVol P := by
  rw [projVol_def, projVol_def]
  let U := orthToLinearIsometryEquiv Q
  let W₁ := LinearMap.range P.val.toLinearMap
  let W₂ := LinearMap.range (orthConjProj Q P).val.toLinearMap
  have hmem₂ : ∀ y : W₁, U y.val ∈ W₂ := fun y ↦ by
    rw [show W₂ = W₁.map U.toLinearMap from range_orthConjProj Q P]; exact ⟨y.val, y.property, rfl⟩
  have hmem₁ : ∀ z : W₂, U.symm z.val ∈ W₁ := fun z ↦ by
    rcases ((range_orthConjProj Q P) ▸ z.property : z.val ∈ W₁.map U.toLinearMap) with ⟨y, hy, hyz⟩
    have hyz' : U y = z.val := hyz; rwa [← hyz', U.symm_apply_apply]
  let e : W₁ ≃ₗᵢ[ℝ] W₂ :=
    { toFun := fun y ↦ ⟨U y.val, hmem₂ y⟩, invFun := fun z ↦ ⟨U.symm z.val, hmem₁ z⟩
      left_inv := fun y ↦ Subtype.ext (U.symm_apply_apply y.val)
      right_inv := fun z ↦ Subtype.ext (U.apply_symm_apply z.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _)
      norm_map' := fun y ↦ U.norm_map y.val }
  have hpre : e.symm.toMeasurableEquiv ⁻¹' (Subtype.val ⁻¹' (P.val '' (K : Set _)) : Set W₁) =
      (Subtype.val ⁻¹' ((orthConjProj Q P).val '' (K.map U.toContinuousLinearMap : Set _)) :
        Set W₂) := by
    ext z; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, coe_map,
      Set.mem_image, orthConjProj_apply]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨x, hx, ?_⟩⟩
    · change U (P.val (U.symm (U x))) = z.val
      rw [U.symm_apply_apply, show P.val x = U.symm z.val from hxz, U.apply_symm_apply]
    · change P.val x = U.symm z.val
      have hxz' : U (P.val (U.symm (U x))) = z.val := hxz
      rw [U.symm_apply_apply] at hxz'; exact U.injective (by rw [U.apply_symm_apply, hxz'])
  rw [← hpre, Measure.real, Measure.real,
    e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv)]

/-- Exact projection volume of a closed ball:
`(closedBall x hr).projVol P = unitBallVol j * r ^ j`. -/
theorem projVol_closedBall {n j : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    (closedBall x _ hr).projVol P = unitBallVol j * r ^ j := by
  rw [projVol_def, coe_closedBall]
  let W := LinearMap.range P.val.toLinearMap
  have hPstar : P.val = W.starProjection :=
    (starProjection_range_eq_self_of_mem_projectionGrassmannian P.property).symm
  have hball : (Subtype.val ⁻¹' (P.val '' Metric.closedBall x r) : Set W) =
      Metric.closedBall (⟨P.val x, ⟨x, rfl⟩⟩ : W) r := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ (by
        rw [← hzy, ← map_sub, hPstar]; exact W.norm_starProjection_apply_le (z - x) :
        ‖(y : EuclideanSpace ℝ (Fin n)) - P.val x‖ ≤ ‖z - x‖).trans hz,
      fun hy ↦ ⟨x + ((y : EuclideanSpace ℝ (Fin n)) - P.val x),
        by simpa [add_sub_cancel_left] using hy, ?_⟩⟩
    have hPy : P.val y.val = y.val := by
        rw [hPstar]; exact Submodule.starProjection_eq_self_iff.mpr y.property
    rw [map_add, map_sub, hPy, show P.val (P.val x) =
        P.val x from congr($(P.property.2.1.eq) x)]; abel
  rw [hball, Measure.addHaar_real_closedBall volume _ hr, TauCeti.volume_real_unitBall,
    unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    finrank_range_of_mem_projectionGrassmannian P.property, mul_comm]

/-- A convex body with nonempty interior has strictly positive $j$-dimensional projection volume
onto every $j$-plane `P`. -/
theorem projVol_pos_of_nonempty_interior {n j : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    0 < K.projVol P := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hle : closedBall x _ hr_pos.le ≤ K := by
    change (closedBall x _ hr_pos.le : Set (EuclideanSpace ℝ (Fin n))) ⊆ _; rwa [coe_closedBall]
  calc (0 : ℝ) < unitBallVol j * r ^ j := mul_pos (unitBallVol_pos j) (pow_pos hr_pos j)
    _ = (closedBall x _ hr_pos.le).projVol P := (projVol_closedBall x hr_pos.le P).symm
    _ ≤ K.projVol P := projVol_mono hle P

private lemma continuous_volume_real_convexBody {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Continuous fun K : ConvexBody V ↦ (volume : Measure V).real (K : Set V) := by
  rw [continuous_iff_continuousAt]; intro K; rw [Metric.continuousAt_iff]; intro ε hε
  have hupper_tendsto : Tendsto (fun r : ℝ ↦ (volume : Measure V).real
      (Metric.cthickening r (K : Set V))) (𝓝 0) (𝓝 ((volume : Measure V).real (K : Set V))) :=
    (ENNReal.continuousAt_toReal K.isCompact.measure_lt_top.ne).tendsto.comp
      (tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure V)) K.isCompact)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hupper_tendsto ε hε
  have hvol_upper : ∀ L : ConvexBody V, dist L K < δ₁ / 2 →
      (volume : Measure V).real (L : Set V) < (volume : Measure V).real (K : Set V) + ε := by
    intro L hLK
    have hsub_thick : (L : Set V) ⊆ Metric.cthickening (δ₁ / 2) (K : Set V) := fun y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hLK
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty K.nonempty
          L.isCompact.isBounded K.isCompact.isBounded)
      exact Metric.mem_cthickening_of_dist_le y z (δ₁ / 2) (K : Set V) hz hyz.le
    have hm := measureReal_mono (μ := (volume : Measure V)) hsub_thick
      (K.isCompact.isBounded.cthickening.measure_lt_top.ne)
    have hclose := hδ₁ (x := δ₁ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; exact half_lt_self hδ₁_pos)
    rw [Real.dist_eq, abs_lt] at hclose; linarith
  by_cases hint : (interior (K : Set V)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have h0 : Continuous fun t : ℝ ↦ (1 - t) ^ Module.finrank ℝ V *
        (volume : Measure V).real (K : Set V) := by fun_prop
    obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using h0.tendsto 0) ε hε
    let t := min (t₀ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos ht₀_pos) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_lt_t0 : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
    refine ⟨min (δ₁ / 2) (t * r₀), lt_min (half_pos hδ₁_pos) (mul_pos ht_pos hr₀_pos),
      fun L hLK ↦ ?_⟩
    have hLK_tr0 : dist L K < t * r₀ := lt_of_lt_of_le hLK (min_le_right _ _)
    have hshrink_eq : (fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V) =
        x₀ +ᵥ ((1 - t) • ((-x₀) +ᵥ (K : Set V))) := by
      ext z; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨(1 - t) • (-x₀ + y), ⟨-x₀ + y, ⟨y, hy, rfl⟩, rfl⟩,
          by rw [← hz]; abel_nf⟩,
        fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hz⟩ ↦ ⟨y, hy, by rw [← hz]; abel_nf⟩⟩
    have hsub_shrink : (fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V) ⊆ (L : Set V) := by
      let S : ConvexBody V :=
        ⟨(fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V), by
          rw [hshrink_eq]; exact ((K.convex.translate (-x₀)).smul (1 - t)).translate x₀,
          K.isCompact.image (by fun_prop), K.nonempty.image _⟩
      change S ≤ L; rw [ConvexBody.le_iff_forall_supportFun_le]; intro f
      rw [ConvexBody.supportFun_le_iff]; rintro _ ⟨y, hy, rfl⟩
      have hK_supp : f y ≤ K.supportFun f := K.apply_le_supportFun f hy
      have hball_supp : f x₀ + r₀ * ‖f‖ ≤ K.supportFun f := by
        have hle : ConvexBody.closedBall x₀ _ hr₀_pos.le ≤ K := by
          change (ConvexBody.closedBall x₀ _ hr₀_pos.le : Set V) ⊆ _
          rwa [ConvexBody.coe_closedBall]
        rw [← ConvexBody.supportFun_closedBall x₀ hr₀_pos.le f]
        exact ConvexBody.le_iff_forall_supportFun_le.mp hle f
      have hKL_supp : K.supportFun f - L.supportFun f ≤ t * r₀ * ‖f‖ := by
        rw [sub_le_iff_le_add']; refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
        obtain ⟨z, hz, hxz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
          (by rwa [dist_comm] at hLK_tr0)
          (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
            K.isCompact.isBounded L.isCompact.isBounded)
        have hfx : f x = f z + f (x - z) := by rw [map_sub]; ring
        have hbound : f (x - z) ≤ t * r₀ * ‖f‖ :=
          (le_abs_self _).trans <| (f.le_opNorm (x - z)).trans <| by
            rw [mul_comm (t * r₀)]
            exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxz.le) (norm_nonneg f)
        linarith [L.apply_le_supportFun f hz]
      rw [map_add, map_smul, map_sub, smul_eq_mul]; nlinarith
    have hvol_img : (volume : Measure V).real
        ((fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V)) =
        (1 - t) ^ Module.finrank ℝ V * (volume : Measure V).real (K : Set V) := by
      rw [hshrink_eq, Measure.real, Measure.real, measure_vadd, Measure.addHaar_smul volume (1 - t),
        measure_vadd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_nonneg (pow_nonneg (by linarith) _)]
    have hm : (1 - t) ^ Module.finrank ℝ V * (volume : Measure V).real (K : Set V) ≤
        (volume : Measure V).real (L : Set V) :=
      hvol_img ▸ measureReal_mono hsub_shrink L.isCompact.measure_lt_top.ne
    have hclose := ht₀ (x := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_t0)
    rw [Real.dist_eq, abs_lt] at hclose
    have hup := hvol_upper L (lt_of_lt_of_le hLK (min_le_left _ _))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · have hvolK : (volume : Measure V).real (K : Set V) = 0 := by
      rw [Measure.real, K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hint), ENNReal.toReal_zero]
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun L hLK ↦ ?_⟩
    have hup := hvol_upper L hLK
    rw [Real.dist_eq, hvolK, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private lemma continuous_convexBody_map_clm {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) :
    Continuous fun K : ConvexBody V ↦ K.map T := by
  rw [Metric.continuous_iff]; intro K ε hε
  refine ⟨ε / (‖T‖ + 1), div_pos hε (by positivity), fun L hLK ↦ ?_⟩
  have hstep : ∀ (A B : ConvexBody V), dist A B < ε / (‖T‖ + 1) →
      ∀ y ∈ (A.map T : Set W), ∃ z ∈ (B.map T : Set W), dist y z ≤ ‖T‖ * (ε / (‖T‖ + 1)) := by
    intro A B hAB y hy; rw [coe_map] at hy; rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hAB
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded)
    refine ⟨T w, by rw [coe_map]; exact ⟨w, hw, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (T.le_opNorm (x - w)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxw.le) (norm_nonneg T))
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (hstep L K hLK) (hstep K L (by rwa [dist_comm]))) ?_
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith

private lemma continuous_convexBody_map_left {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (K : ConvexBody V) :
    Continuous fun T : V →L[ℝ] W ↦ K.map T := by
  rw [Metric.continuous_iff]; intro T ε hε
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : V)
  let R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_bound : ∀ x ∈ K, ‖x‖ ≤ R' := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)
  refine ⟨ε / (2 * R'), by positivity, fun S hST ↦ ?_⟩
  have hpt : ∀ x ∈ K, dist (S x) (T x) ≤ ε / 2 := fun x hx ↦ by
    rw [dist_eq_norm, show S x - T x = (S - T) x from (sub_apply S T x).symm]
    calc ‖(S - T) x‖ ≤ ‖S - T‖ * ‖x‖ := (S - T).le_opNorm x
      _ ≤ (ε / (2 * R')) * R' := mul_le_mul (by simpa [dist_eq_norm] using hST.le)
          (hK_bound x hx) (norm_nonneg x) (by positivity)
      _ = ε / 2 := by field_simp
  refine lt_of_le_of_lt
    (Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_) (half_lt_self hε)
  · intro _ hy; rw [coe_map] at hy; rcases hy with ⟨x, hx, rfl⟩
    exact ⟨T x, by rw [coe_map]; exact ⟨x, hx, rfl⟩, hpt x hx⟩
  · intro _ hz; rw [coe_map] at hz; rcases hz with ⟨x, hx, rfl⟩
    exact ⟨S x, by rw [coe_map]; exact ⟨x, hx, rfl⟩, by rw [dist_comm]; exact hpt x hx⟩

/-- Continuity of projection volume `K ↦ K.projVol P` in the Hausdorff metric on `ConvexBody`. -/
@[continuity, fun_prop]
theorem continuous_projVol_left {n j : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    Continuous fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ K.projVol P := by
  let W := LinearMap.range P.val.toLinearMap
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] W := P.val.codRestrict W fun x ↦ ⟨x, rfl⟩
  have hfn : (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ K.projVol P) =
      (fun L : ConvexBody W ↦ (volume : Measure W).real (L : Set W)) ∘ (fun K ↦ K.map T) :=
    funext fun K ↦ by
      rw [Function.comp_apply, projVol_def, coe_map]; congr 1
      exact Set.ext fun _ ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  rw [hfn]
  exact (continuous_volume_real_convexBody (V := W)).comp (continuous_convexBody_map_clm T)

/-- Continuity of projection volume `P ↦ K.projVol P` on `projectionGrassmannian`. -/
@[continuity, fun_prop]
theorem continuous_projVol_right {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Continuous fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j ↦ K.projVol P := by
  by_cases hjn : j ≤ n
  · let P₀ := stdCoordProj n j hjn
    have hq : Topology.IsQuotientMap
        (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthConjProj Q P₀) :=
      Topology.IsQuotientMap.of_surjective_continuous
        (fun P ↦ exists_orthConjProj_eq P₀ P) (continuous_orthConjProj_left P₀)
    refine (hq.continuous_iff (g := fun P ↦ K.projVol P)).mpr ?_
    have hcomp : ((fun P ↦ K.projVol P) ∘ fun Q ↦ orthConjProj Q P₀) =
        fun Q ↦ (K.map (orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap).projVol P₀ :=
      funext fun Q ↦ by simpa using (projVol_orth Q⁻¹ K (orthConjProj Q P₀)).symm
    rw [hcomp]
    exact (continuous_projVol_left P₀).comp ((continuous_convexBody_map_left K).comp
      ((continuous_orthToLinearIsometryEquiv n).comp continuous_inv))
  · have : IsEmpty (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :=
      ⟨fun P ↦ hjn (by
        simpa [finrank_euclideanSpace_fin] using le_finrank_of_mem_projectionGrassmannian
            P.property)⟩
    exact continuous_of_discreteTopology

end ProjVol

/-! ### 6. Concrete Planar Witnesses (`n = 2, j = 1`) -/

section PlanarWitnesses

/-- Concrete planar witness: the $1$-dimensional projection volume of the unit disk in
$\mathbb{R}^2$ onto any line `P ∈ Gr_{1,2}` equals `2`. -/
theorem projVol_unitBall_two_one (P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).projVol P = 2 := by
  rw [projVol_closedBall, unitBallVol_one, one_pow, mul_one]

/-- Concrete planar Radon witness: the Grassmannian Radon transform $R_{1,1}$ of the unit-disk
$1$-dimensional projection volume equals `2` at every unit direction `u ∈ S^1`. -/
theorem grassmannRadonToOne_projVol_unitBall_two_one
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    grassmannRadonToOne 2 1 le_rfl (by decide)
      (fun P ↦ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).projVol P) u = 2 := by
  simp_rw [projVol_unitBall_two_one]; exact grassmannRadonToOne_const 2 1 le_rfl (by decide) 2 u

end PlanarWitnesses

end ConvexBody
