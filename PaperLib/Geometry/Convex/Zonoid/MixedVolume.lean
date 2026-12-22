module

public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.Zonoid.AffineZonoid
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import PaperLib.Geometry.Convex.MixedVolume.Basic
import PaperLib.Geometry.Convex.MixedVolume.Polynomial
import TauCeti.Order.Hom.PowersetCard

/-!
# Mixed Volumes of Segments and the Shephard–McMullen Zonotope Volume Formula

This module develops the mixed-volume and Lebesgue-volume calculus of bundled line segments and
zonotopes in `EuclideanSpace ℝ (Fin n)`:

- **Linear-map determinant equivariance** (`ConvexBody.mixedVolume_map`,
  `ConvexBody.mixedVolume_map_linearMap`): simultaneous pushforward of `n` convex bodies under any
  linear endomorphism scales `ConvexBody.mixedVolume` by `|det T|`.
- **Origin-segment and general-segment determinant formulas** (`ConvexBody.colMatrix`,
  `ConvexBody.mixedVolume_segment_origin`, `ConvexBody.mixedVolume_segment`):
  $$V([p_1, q_1], \dots, [p_n, q_n]) = \frac{1}{n!} |\det(q_1 - p_1, \dots, q_n - p_n)|.$$
- **Cauchy–Shephard multilinearity expansion** (`ConvexBody.mixedVolume_zonotope`,
  `ConvexBody.mixedVolume_vadd_zonotope`): expansion of the mixed volume of `n` zonotopes as
  `(n!)⁻¹` times the sum of absolute determinants over the Cartesian product of index sets.
- **Parallel-segment degeneracy** (`ConvexBody.mixedVolume_eq_zero_of_parallel_segments`): mixed
  volume vanishes whenever two distinct slots hold parallel line segments.
- **Shephard–McMullen zonotope volume formula and concrete evaluations**
  (`ConvexBody.volume_zonotope_fin`, `ConvexBody.volume_zonotope`,
  `ConvexBody.volume_zonotope_fin_two`, `ConvexBody.volume_zonotope_fin_three`,
  `ConvexBody.volume_zonotope_eq_zero_of_card_lt`, `ConvexBody.volume_zonotope_fin_self`,
  `ConvexBody.volume_parallelogram_fin_two`, `ConvexBody.volume_regularHexagon_zonotope`,
  `ConvexBody.volume_parallelepiped_fin_three`,
  `ConvexBody.volume_fourGeneratorZonohedron_fin_three`): expression of zonotope volume as the sum
  of absolute Plücker maximal minors (`TauCeti.plucker`) and ordered $2 \times 2$ / $3 \times 3$
  determinants, together with degenerate, parallelotope, planar, and spatial evaluations.

Note that the set-level bridge `ConvexBody.mixedVolume_eq_convex_mixedVolume` is canonically owned
by `PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure`.

## Main declarations

- `ConvexBody.mixedVolume_map`, `ConvexBody.mixedVolume_map_linearMap`: determinant equivariance of
  `ConvexBody.mixedVolume` under continuous and bare linear endomorphisms.
- `ConvexBody.colMatrix`, `ConvexBody.mixedVolume_segment_origin`,
  `ConvexBody.mixedVolume_segment`: column matrix of `n` vectors and determinant formula for mixed
  volumes of line segments.
- `ConvexBody.mixedVolume_zonotope`, `ConvexBody.mixedVolume_vadd_zonotope`: Cauchy–Shephard
  multilinearity expansion for mixed volumes of zonotopes and translated zonotopes.
- `ConvexBody.mixedVolume_eq_zero_of_parallel_segments`: vanishing of mixed volume when two distinct
  slots are parallel segments.
- `ConvexBody.plucker_eq_det_colMatrix`, `ConvexBody.volume_zonotope_fin`,
  `ConvexBody.volume_vadd_zonotope_fin`, `ConvexBody.volume_zonotope`,
  `ConvexBody.volume_vadd_zonotope`, `ConvexBody.volume_zonotope_fin_two`,
  `ConvexBody.volume_zonotope_fin_three`, `ConvexBody.volume_zonotope_eq_zero_of_card_lt`,
  `ConvexBody.volume_zonotope_fin_self`: Shephard–McMullen zonotope volume formulas and corollaries.
- `ConvexBody.volume_parallelogram_fin_two`, `ConvexBody.volume_regularHexagon_zonotope`,
  `ConvexBody.volume_parallelepiped_fin_three`,
  `ConvexBody.volume_fourGeneratorZonohedron_fin_three`: low-dimensional volume evaluations.

## References

* Gennadiy Averkov, Ivan Soprunov, *An Algebraic-Combinatorial Proof of a Bézout-Type Inequality
  for Mixed Volumes of Three-Dimensional Zonoids*, arXiv:2409.18928 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Linear-map determinant equivariance of mixed volume -/

section LinearMapEquivariance

private lemma mixedVolume_eq_convex {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume K = Convex.mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [mixedVolume_def, Convex.mixedVolume_def, one_div]
  exact congrArg _ (Finset.sum_congr rfl fun I _ ↦ by rw [Convex.coe_finset_sum_convexBody])

/-- Applying a continuous linear endomorphism `T` to every argument of `ConvexBody.mixedVolume`
scales the mixed volume by `|LinearMap.det T.toLinearMap|`. -/
theorem mixedVolume_map {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ (K i).map T) = |LinearMap.det T.toLinearMap| * mixedVolume K := by
  rw [mixedVolume_eq_convex, mixedVolume_eq_convex]
  have himg : (fun i ↦ ((K i).map T : Set (EuclideanSpace ℝ (Fin n)))) =
      fun i ↦ T.toLinearMap '' (K i : Set (EuclideanSpace ℝ (Fin n))) :=
    funext fun i ↦ coe_map T (K i)
  rw [himg, Convex.mixedVolume_image_linearMap]

/-- Applying a linear endomorphism `φ` of `EuclideanSpace ℝ (Fin n)` to every argument of
`ConvexBody.mixedVolume` scales the mixed volume by `|LinearMap.det φ|`. -/
theorem mixedVolume_map_linearMap {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ (K i).map φ.toContinuousLinearMap) =
      |LinearMap.det φ| * mixedVolume K := by
  simpa using mixedVolume_map φ.toContinuousLinearMap K

end LinearMapEquivariance

/-! ### Section 2: Column matrix and mixed volume of line segments -/

section SegmentMixedVolume

/-- The `n × n` matrix whose `c`-th column is the vector `v c` in standard coordinates:
`colMatrix v r c = v c r`. -/
def colMatrix {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ v c r

/-- Definitional unfolding of `ConvexBody.colMatrix`. -/
theorem colMatrix_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    colMatrix v = Matrix.of fun r c ↦ v c r := (rfl)

@[simp, grind =]
theorem colMatrix_apply {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (r c : Fin n) :
    colMatrix v r c = v c r := (rfl)

private lemma det_colMatrix_eq_zero_of_parallel {n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin n)} {a b : Fin n} (hab : a ≠ b)
    {w : EuclideanSpace ℝ (Fin n)} {la lb : ℝ} (ha : v a = la • w) (hb : v b = lb • w) :
    (colMatrix v).det = 0 := by
  let v₁ : Fin n → EuclideanSpace ℝ (Fin n) := Function.update (Function.update v a w) b w
  have hv_eq : colMatrix v =
      ((colMatrix v₁).updateCol a (la • fun r ↦ w r)).updateCol b (lb • fun r ↦ w r) := by
    ext r c
    by_cases hcb : c = b
    · subst hcb; simp [hb]
    · by_cases hca : c = a
      · subst hca; simp [hcb, ha]
      · simp [v₁, hcb, hca]
  have h1 : colMatrix v₁ = (colMatrix v₁).updateCol a (fun r ↦ w r) := by
    ext r c
    by_cases hca : c = a
    · subst hca; simp [v₁, hab]
    · simp [hca]
  rw [hv_eq, Matrix.det_updateCol_smul,
    show ((colMatrix v₁).updateCol a (la • fun r ↦ w r)).updateCol b (fun r ↦ w r) =
      (colMatrix v₁).updateCol a (la • fun r ↦ w r) by
        ext r c
        by_cases hcb : c = b
        · subst hcb; simp [v₁, hab.symm]
        · simp [hcb],
    Matrix.det_updateCol_smul, ← h1]
  have hzero : (colMatrix v₁).det = 0 :=
    Matrix.det_zero_of_column_eq hab (fun r ↦ by simp [v₁, hab])
  rw [hzero, mul_zero, mul_zero]

private lemma volumeReal_zonotope_single {n : ℕ} (I : Finset (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope I (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) :
          Set (EuclideanSpace ℝ (Fin n))) =
      if I = Finset.univ then 1 else 0 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let lam : Fin n → ℝ := fun j ↦ if j ∈ I then 1 else 0
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦ by dsimp only [lam]; split_ifs <;> norm_num
  have hcarrier : (zonotope I e : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ Set.Icc 0 (lam j)} := by
    ext x
    rw [coe_zonotope, Convex.mem_zonotope_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩ j
      have hcoord : (∑ i ∈ I, c i • e i) j = if j ∈ I then c j else 0 := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [e]
      rw [hcoord]
      by_cases hj : j ∈ I
      · simpa [lam, hj] using hc j hj
      · simp [lam, hj]
    · intro hx
      refine ⟨fun i ↦ x i, fun i hi ↦ ?_, ?_⟩
      · simpa [lam, hi] using hx i
      · ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [e, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq]
        by_cases hj : j ∈ I
        · simp [hj]
        · have hxj := hx j
          simp only [lam, hj, ↓reduceIte, Set.Icc_self, Set.mem_singleton_iff] at hxj
          simp [hj, hxj]
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ Set.Icc 0 (lam j)} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        (Set.univ.pi fun j : Fin n ↦ Set.Icc 0 (lam j)) := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
  have hvol_box : (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x j ∈ Set.Icc 0 (lam j)} =
      ∏ j : Fin n, lam j := by
    rw [Measure.real, hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]
    change (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun j : Fin n ↦ Set.Icc 0 (lam j))).toReal = ∏ j : Fin n, lam j
    rw [Measure.pi_pi]
    simp_rw [Real.volume_Icc, sub_zero]
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hlam j)
  rw [hcarrier, hvol_box]
  by_cases hI : I = Finset.univ
  · subst hI; simp [lam]
  · simp only [hI, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ I := by
      by_contra h; push Not at h; exact hI (Finset.eq_univ_iff_forall.mpr h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [lam, hj])

private lemma mixedVolume_segment_single (n : ℕ) :
    mixedVolume (fun i : Fin n ↦ segment 0 (EuclideanSpace.single i (1 : ℝ))) =
      (n.factorial : ℝ)⁻¹ := by
  rw [mixedVolume_def, one_div]
  have hsum : (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((∑ i ∈ I, segment 0 (EuclideanSpace.single i (1 : ℝ)) :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) = 1 := by
    have hcongr : ∀ I : Finset (Fin n),
        ((∑ i ∈ I, segment 0 (EuclideanSpace.single i (1 : ℝ)) :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
        (zonotope I (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) :
          Set (EuclideanSpace ℝ (Fin n))) :=
      fun I ↦ congrArg SetLike.coe (zonotope_eq_sum_segment I _).symm
    simp_rw [hcongr, volumeReal_zonotope_single]
    rw [Finset.sum_eq_single Finset.univ (fun I _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hsum, mul_one]

/-- **Mixed volume of origin-anchored line segments**:
$$V([0, v_1], \dots, [0, v_n]) = \frac{1}{n!} |\det(v_1, \dots, v_n)|.$$ -/
theorem mixedVolume_segment_origin {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    mixedVolume (fun i : Fin n ↦ segment 0 (v i)) =
      (n.factorial : ℝ)⁻¹ * |(colMatrix v).det| := by
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := b.constr ℝ v
  have hb_eq : ∀ i : Fin n, b i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hφ_b : ∀ i : Fin n, φ (EuclideanSpace.single i (1 : ℝ)) = v i := fun i ↦ by
    rw [← hb_eq i]; exact b.constr_basis ℝ v i
  have hseg : (fun i : Fin n ↦ segment 0 (v i)) =
      fun i : Fin n ↦ (segment 0 (EuclideanSpace.single i (1 : ℝ))).map
        φ.toContinuousLinearMap := by
    funext i
    rw [map_segment, map_zero]
    exact congrArg (segment 0) (hφ_b i).symm
  have hmat : LinearMap.toMatrix b b φ = colMatrix v := by
    ext r c
    rw [LinearMap.toMatrix_apply, colMatrix_apply, b.constr_basis ℝ v c]
    simp [b]
  have hdet : LinearMap.det φ = (colMatrix v).det := by
    rw [← LinearMap.det_toMatrix b φ, hmat]
  rw [hseg, mixedVolume_map_linearMap, hdet, mixedVolume_segment_single, mul_comm]

/-- **Mixed volume of arbitrary line segments**:
$$V([p_1, q_1], \dots, [p_n, q_n]) = \frac{1}{n!} |\det(q_1 - p_1, \dots, q_n - p_n)|.$$ -/
theorem mixedVolume_segment {n : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin n)) :
    mixedVolume (fun i : Fin n ↦ segment (p i) (q i)) =
      (n.factorial : ℝ)⁻¹ * |(colMatrix (fun i ↦ q i - p i)).det| := by
  have heq : (fun i : Fin n ↦ segment (p i) (q i)) =
      fun i : Fin n ↦ p i +ᵥ segment 0 (q i - p i) :=
    funext fun i ↦ segment_eq_vadd_origin (p i) (q i)
  rw [heq, mixedVolume_vadd, mixedVolume_segment_origin]

end SegmentMixedVolume

/-! ### Section 3: Cauchy–Shephard multilinearity expansion for zonotopes -/

section ZonotopeMultilinearity

private lemma mixedVolume_update_finset_sum {n : ℕ} {α : Type*}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (s : Finset α) (F : α → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update K i (∑ a ∈ s, F a)) =
      ∑ a ∈ s, mixedVolume (Function.update K i (F a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mixedVolume_update_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mixedVolume_update_add, ih]

private lemma mixedVolume_finset_sum_slots {n : ℕ} {ι : Fin n → Type*}
    (s : ∀ r, Finset (ι r))
    (F : ∀ r, ι r → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun r ↦ ∑ x ∈ s r, F r x) =
      ∑ f ∈ Fintype.piFinset s, mixedVolume (fun r ↦ F r (f r)) := by
  classical
  suffices h : ∀ (T : Finset (Fin n)) (s' : ∀ r, Finset (ι r)),
      (∀ r, r ∉ T → ∃ a, s' r = {a}) →
      mixedVolume (fun r ↦ ∑ x ∈ s' r, F r x) =
        ∑ f ∈ Fintype.piFinset s', mixedVolume (fun r ↦ F r (f r)) from
    h Finset.univ s fun r hr ↦ absurd (Finset.mem_univ r) hr
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro s' hs'
    choose g hg using fun r ↦ hs' r (Finset.notMem_empty r)
    have hs_eq : s' = fun r ↦ {g r} := funext hg
    subst hs_eq
    simp [Fintype.piFinset_singleton]
  | insert i t hit ih =>
    intro s' hs'
    have hupd_self : (fun r ↦ ∑ x ∈ s' r, F r x) =
        Function.update (fun r ↦ ∑ x ∈ s' r, F r x) i (∑ x ∈ s' i, F i x) := by
      funext r
      by_cases hr : r = i
      · subst hr; simp
      · simp [hr]
    rw [hupd_self, mixedVolume_update_finset_sum]
    have hstep : ∀ a ∈ s' i,
        mixedVolume (Function.update (fun r ↦ ∑ x ∈ s' r, F r x) i (F i a)) =
          ∑ f ∈ {f ∈ Fintype.piFinset s' | f i = a}, mixedVolume (fun r ↦ F r (f r)) := by
      intro a ha
      let s'' : ∀ r, Finset (ι r) := Function.update s' i {a}
      have hfun : Function.update (fun r ↦ ∑ x ∈ s' r, F r x) i (F i a) =
          fun r ↦ ∑ x ∈ s'' r, F r x := by
        funext r
        by_cases hr : r = i
        · subst hr; simp [s'']
        · simp [s'', hr]
      have hs'' : ∀ r, r ∉ t → ∃ b, s'' r = {b} := by
        intro r hrt
        by_cases hr : r = i
        · subst hr; exact ⟨a, by simp [s'']⟩
        · simp only [s'', Function.update_of_ne hr]
          exact hs' r (by simp [hrt, hr])
      rw [hfun, ih s'' hs'', ← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq s' i ha]
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_fiberwise_of_maps_to (fun f hf ↦ Fintype.mem_piFinset.mp hf i) _

/-- **Cauchy–Shephard multilinearity expansion for mixed volumes of zonotopes**:
$$V\bigl(Z(s_1, v_1), \dots, Z(s_n, v_n)\bigr)
  = \frac{1}{n!} \sum_{f \in \prod_r s_r} |\det(v_{1, f(1)}, \dots, v_{n, f(n)})|.$$ -/
theorem mixedVolume_zonotope {n : ℕ} {ι : Fin n → Type*}
    (s : ∀ r, Finset (ι r)) (v : ∀ r, ι r → EuclideanSpace ℝ (Fin n)) :
    mixedVolume (fun r : Fin n ↦ zonotope (s r) (v r)) =
      (n.factorial : ℝ)⁻¹ *
        ∑ f ∈ Fintype.piFinset s, |(colMatrix (fun r ↦ v r (f r))).det| := by
  have heq : (fun r : Fin n ↦ zonotope (s r) (v r)) =
      fun r : Fin n ↦ ∑ x ∈ s r, segment 0 (v r x) :=
    funext fun r ↦ zonotope_eq_sum_segment (s r) (v r)
  rw [heq, mixedVolume_finset_sum_slots, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ ↦ mixedVolume_segment_origin (fun r ↦ v r (f r))

/-- **Cauchy–Shephard multilinearity expansion for translated zonotopes**:
translating each zonotope `zonotope (s r) (v r)` by `t r` leaves the mixed volume unchanged. -/
theorem mixedVolume_vadd_zonotope {n : ℕ} {ι : Fin n → Type*}
    (t : Fin n → EuclideanSpace ℝ (Fin n))
    (s : ∀ r, Finset (ι r)) (v : ∀ r, ι r → EuclideanSpace ℝ (Fin n)) :
    mixedVolume (fun r : Fin n ↦ t r +ᵥ zonotope (s r) (v r)) =
      (n.factorial : ℝ)⁻¹ *
        ∑ f ∈ Fintype.piFinset s, |(colMatrix (fun r ↦ v r (f r))).det| := by
  rw [mixedVolume_vadd, mixedVolume_zonotope]

end ZonotopeMultilinearity

/-! ### Section 4: Vanishing of mixed volume on parallel line segments -/

section ParallelSegments

private lemma le_vadd_zonotope_cube {n : ℕ} (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ (t : EuclideanSpace ℝ (Fin n)) (R : ℝ),
      A ≤ t +ᵥ zonotope Finset.univ
        ((2 * R) • fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) := by
  let R : ℝ := dist A 0 + 1
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  let t : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ ↦ -R)
  refine ⟨t, R, SetLike.coe_subset_coe.mp fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ dist A 0 := by
    have hinf := Metric.infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top (L := 0))
    have hx0 : Metric.infDist x ((0 : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) = ‖x‖ := by
      change Metric.infDist x ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = ‖x‖
      rw [Metric.infDist_singleton, dist_zero_right]
    rwa [hausdorffDist_coe, hx0] at hinf
  rw [coe_vadd, coe_zonotope, Set.mem_vadd_set]
  refine ⟨-t + x, Convex.mem_zonotope_iff.mpr ⟨fun j ↦ (x j + R) / (2 * R), fun j _ ↦ ?_, ?_⟩,
    by rw [vadd_eq_add]; abel⟩
  · have hxj : |x j| ≤ R := (PiLp.norm_apply_le x j).trans (by linarith)
    have hbounds := abs_le.mp hxj
    exact ⟨div_nonneg (by linarith [hbounds.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [hbounds.2])⟩
  · ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [t, PiLp.continuousLinearEquiv_symm_apply, Pi.smul_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      PiLp.add_apply, PiLp.neg_apply, neg_neg, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hR_pos.ne']
    ring

/-- **Parallel-segment degeneracy of mixed volume**: if two distinct slots `a ≠ b` of
`K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))` hold parallel line segments
`[pa, pa + la • w]` and `[pb, pb + lb • w]`, then `mixedVolume K = 0`. -/
theorem mixedVolume_eq_zero_of_parallel_segments {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) {a b : Fin n} (hab : a ≠ b)
    {w pa pb : EuclideanSpace ℝ (Fin n)} {la lb : ℝ}
    (ha : K a = segment pa (pa + la • w)) (hb : K b = segment pb (pb + lb • w)) :
    mixedVolume K = 0 := by
  choose t R hle using fun i ↦ le_vadd_zonotope_cube (K i)
  let s : Fin n → Finset (Fin n) := fun r ↦
    if r = a then {a} else if r = b then {b} else Finset.univ
  let t' : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦
    if r = a then pa else if r = b then pb else t r
  let v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) := fun r j ↦
    if r = a then la • w
    else if r = b then lb • w
    else (2 * R r) • EuclideanSpace.single j (1 : ℝ)
  have hdom : ∀ r : Fin n, K r ≤ t' r +ᵥ zonotope (s r) (v r) := by
    intro r
    by_cases hra : r = a
    · subst hra
      rw [ha, segment_eq_vadd_origin, add_sub_cancel_left]
      simp [s, t', v, zonotope_singleton]
    · by_cases hrb : r = b
      · subst hrb
        rw [hb, segment_eq_vadd_origin, add_sub_cancel_left]
        simp [s, t', v, hra, zonotope_singleton]
      · simpa [s, t', v, hra, hrb, Pi.smul_def] using hle r
  have hupper : mixedVolume (fun r ↦ t' r +ᵥ zonotope (s r) (v r)) = 0 := by
    rw [mixedVolume_vadd_zonotope]
    suffices hsum : (∑ f ∈ Fintype.piFinset s, |(colMatrix (fun r ↦ v r (f r))).det|) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hdet0 : (colMatrix (fun r ↦ v r (f r))).det = 0 :=
      det_colMatrix_eq_zero_of_parallel hab (w := w) (la := la) (lb := lb)
        (by simp [v]) (by simp [v, hab.symm])
    rw [hdet0, abs_zero]
  exact le_antisymm ((mixedVolume_mono hdom).trans_eq hupper) (mixedVolume_nonneg K)

end ParallelSegments

/-! ### Section 5: Shephard–McMullen zonotope volume formula and evaluations -/

section ZonotopeVolume

private lemma sum_subtype_eq_sum_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (g : α → ℝ) :
    (∑ x : {x : α // p x}, g x.val) = ∑ x ∈ Finset.univ.filter p, g x :=
  Finset.sum_bij (fun x _ ↦ x.val)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Bridge identifying the Plücker maximal minor `TauCeti.plucker (fun r j ↦ v j r) S` with the
determinant of the column matrix along the strictly increasing enumeration of `S`. -/
theorem plucker_eq_det_colMatrix {n : ℕ} {ι : Type*} [LinearOrder ι]
    (v : ι → EuclideanSpace ℝ (Fin n)) (S : Set.powersetCard ι n) :
    TauCeti.plucker (fun r j ↦ v j r) S =
      (colMatrix (fun c ↦ v (Set.powersetCard.ofFinEmbEquiv.symm S c))).det := by
  rw [TauCeti.plucker_apply, colMatrix_def]

private lemma abs_det_colMatrix_comp_emb {n : ℕ} {α : Type*} [LinearOrder α]
    (v : α → EuclideanSpace ℝ (Fin n)) (e : Fin n ↪ α) :
    |(colMatrix (v ∘ e)).det| =
      |TauCeti.plucker (fun r j ↦ v j r) (Set.powersetCard.ofFinEmb n α e)| := by
  let A : Matrix (Fin n) α ℝ := Matrix.of fun r j ↦ v j r
  obtain ⟨σ, hσ⟩ := Matrix.exists_det_submatrix_eq_sign_mul_plucker A e
  have hsub : A.submatrix id e = colMatrix (v ∘ e) := by ext r c; rfl
  have hrow : A.row = fun r j ↦ v j r := by ext r j; rfl
  rw [← hsub, hσ, hrow, abs_mul]
  rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]

private lemma card_filter_ofFinEmb_eq_factorial {n : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (S : Set.powersetCard α n) :
    (Finset.univ.filter (fun e : Fin n ↪ α ↦ Set.powersetCard.ofFinEmb n α e = S)).card =
      n.factorial := by
  classical
  let e_S : Fin n ↪ α := (Set.powersetCard.ofFinEmbEquiv.symm S).toEmbedding
  let φ : Equiv.Perm (Fin n) → Fin n ↪ α := fun σ ↦ σ.toEmbedding.trans e_S
  have hφ_inj : Function.Injective φ := fun σ₁ σ₂ h ↦
    Equiv.ext fun i ↦ e_S.injective (DFunLike.congr_fun h i)
  have himg : Finset.univ.image φ =
      Finset.univ.filter (fun e : Fin n ↪ α ↦ Set.powersetCard.ofFinEmb n α e = S) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨σ, rfl⟩
      apply Subtype.ext; ext x
      simp only [φ, Set.powersetCard.val_ofFinEmb, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      have hmem : ∀ y : α, (∃ a : Fin n, e_S (σ a) = y) ↔ (∃ b : Fin n, e_S b = y) := fun y ↦
        ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨σ.symm b, by simpa using hb⟩⟩
      rw [hmem]
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).trans
        (Set.powersetCard.mem_coe_iff.symm)
    · intro he
      have hmem : ∀ i : Fin n, ∃ j : Fin n, e_S j = e i := fun i ↦ by
        have hi : e i ∈ S := by
          rw [← he, Set.powersetCard.mem_ofFinEmb_iff_mem_range]
          exact ⟨i, rfl⟩
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S (e i)).mpr hi
      choose τ hτ using hmem
      have hτ_inj : Function.Injective τ := fun i₁ i₂ h ↦
        e.injective ((hτ i₁).symm.trans ((congrArg e_S h).trans (hτ i₂)))
      refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), ?_⟩
      ext i
      exact hτ i
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private lemma volume_zonotope_univ {n : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    (v : α → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ S : Set.powersetCard α n, |TauCeti.plucker (fun r j ↦ v j r) S| := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset : (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin 0))) =
        Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := (zonotope Finset.univ v).nonempty
      rwa [Subsingleton.elim x y]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
      rw [Measure.real]
      have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 0)).measure_preimage_equiv (Set.univ : Set (Fin 0 → ℝ))
      have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1; simp
      simpa [hpi] using congrArg ENNReal.toReal h1
    have hcard : (Finset.univ : Finset (Set.powersetCard α 0)) = {⟨∅, rfl⟩} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      exact Finset.card_eq_zero.mp (Set.powersetCard.card_eq S)
    rw [hset, hvol, hcard, Finset.sum_singleton, TauCeti.plucker_fin_zero, abs_one]
  · rw [← mixedVolume_const hn (zonotope Finset.univ v), mixedVolume_zonotope,
      Fintype.piFinset_univ]
    have hsplit : (∑ f : Fin n → α, |(colMatrix (fun r ↦ v (f r))).det|) =
        ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin n → α) → Prop),
          |(colMatrix (v ∘ f)).det| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : Function.Injective f
      · simp [hf, Function.comp_def]
      · simp only [Function.Injective] at hf; push Not at hf
        obtain ⟨a, b, hfab, hab⟩ := hf
        have hdet : (colMatrix (fun r ↦ v (f r))).det = 0 :=
          Matrix.det_zero_of_column_eq hab (fun r ↦ by simp [hfab])
        simp [show ¬Function.Injective f from fun h ↦ hab (h hfab), hdet]
    have hemb : (∑ f ∈ Finset.univ.filter (Function.Injective : (Fin n → α) → Prop),
        |(colMatrix (v ∘ f)).det|) =
        ∑ e : Fin n ↪ α, |(colMatrix (v ∘ e)).det| := by
      rw [← sum_subtype_eq_sum_filter Function.Injective (fun f ↦ |(colMatrix (v ∘ f)).det|)]
      exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin n) α) _ _ fun _ ↦ rfl
    rw [hsplit, hemb]
    simp_rw [abs_det_colMatrix_comp_emb]
    have hfib : (∑ e : Fin n ↪ α,
          |TauCeti.plucker (fun r j ↦ v j r) (Set.powersetCard.ofFinEmb n α e)|) =
        ∑ S : Set.powersetCard α n,
          (n.factorial : ℝ) * |TauCeti.plucker (fun r j ↦ v j r) S| := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := Set.powersetCard.ofFinEmb n α) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcongr : (∑ e ∈ Finset.univ.filter (fun e ↦ Set.powersetCard.ofFinEmb n α e = S),
            |TauCeti.plucker (fun r j ↦ v j r) (Set.powersetCard.ofFinEmb n α e)|) =
          ∑ _e ∈ Finset.univ.filter (fun e ↦ Set.powersetCard.ofFinEmb n α e = S),
            |TauCeti.plucker (fun r j ↦ v j r) S| :=
        Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      rw [hcongr, Finset.sum_const, card_filter_ofFinEmb_eq_factorial, nsmul_eq_mul]
    rw [hfib, ← Finset.mul_sum,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- **Shephard–McMullen zonotope volume formula** on `Fin m`:
$$\mathrm{vol}_n\bigl(Z(\{1, \dots, m\}, v)\bigr)
  = \sum_{S \in \binom{\{1, \dots, m\}}{n}} |\det(v_S)|.$$ -/
theorem volume_zonotope_fin {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ S : Set.powersetCard (Fin m) n, |TauCeti.plucker (fun r j ↦ v j r) S| :=
  volume_zonotope_univ v

/-- Translated **Shephard–McMullen zonotope volume formula** on `Fin m`. -/
theorem volume_vadd_zonotope_fin {n m : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t +ᵥ zonotope Finset.univ v : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ S : Set.powersetCard (Fin m) n, |TauCeti.plucker (fun r j ↦ v j r) S| := by
  rw [coe_vadd, Measure.real, measure_vadd, ← Measure.real, volume_zonotope_fin]

/-- **Shephard–McMullen zonotope volume formula** over an arbitrary finite index set `s : Finset ι`
in a linearly ordered index type `ι`. -/
theorem volume_zonotope {n : ℕ} {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope s v : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ S : Set.powersetCard s n, |TauCeti.plucker (fun r (j : s) ↦ v j.val r) S| := by
  have heq : zonotope s v = zonotope (Finset.univ : Finset s) (fun j : s ↦ v j.val) := by
    rw [zonotope_eq_sum_segment, zonotope_eq_sum_segment,
      ← Finset.sum_coe_sort s (fun x ↦ segment 0 (v x))]
  rw [heq, volume_zonotope_univ]

/-- Translated **Shephard–McMullen zonotope volume formula** over a finite index set `s : Finset ι`
in a linearly ordered index type `ι`. -/
theorem volume_vadd_zonotope {n : ℕ} {ι : Type*} [LinearOrder ι]
    (t : EuclideanSpace ℝ (Fin n)) (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t +ᵥ zonotope s v : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ S : Set.powersetCard s n, |TauCeti.plucker (fun r (j : s) ↦ v j.val r) S| := by
  rw [coe_vadd, Measure.real, measure_vadd, ← Measure.real, volume_zonotope]

/-- Planar (`n = 2`) **Shephard–McMullen zonotope area formula** over ordered pairs `i < j` in
`Fin m`. -/
theorem volume_zonotope_fin_two {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin 2))) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |(colMatrix ![v i, v j]).det| := by
  rw [volume_zonotope_fin]
  let ltPairEquiv : {p : Fin m × Fin m // p.1 < p.2} ≃ (Fin 2 ↪o Fin m) :=
    { toFun := fun p ↦ OrderEmbedding.ofStrictMono ![p.val.1, p.val.2]
        (Fin.strictMono_iff_lt_succ.2 fun a ↦ by fin_cases a; exact p.property)
      invFun := fun e ↦ ⟨(e 0, e 1), e.strictMono (by decide)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun e ↦ by ext a; fin_cases a <;> rfl }
  rw [← Fintype.sum_equiv (ltPairEquiv.trans Set.powersetCard.ofFinEmbEquiv)
    (fun p ↦ |(colMatrix ![v p.val.1, v p.val.2]).det|)
    (fun S ↦ |TauCeti.plucker (fun r j ↦ v j r) S|) fun p ↦ by
      rw [plucker_eq_det_colMatrix, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 3; funext c; fin_cases c <;> rfl]
  rw [sum_subtype_eq_sum_filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
      (fun p ↦ |(colMatrix ![v p.1, v p.2]).det|),
    Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm

/-- Spatial (`n = 3`) **Shephard–McMullen zonotope volume formula** over ordered triples
`i < j < k` in `Fin m`:
$$\mathrm{vol}_3\bigl(Z(\{1, \dots, m\}, v)\bigr)
  = \sum_{0 \le i < j < k < m} |\det(v_i, v_j, v_k)|.$$ -/
theorem volume_zonotope_fin_three {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin 3))) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
        |(colMatrix ![v i, v j, v k]).det| := by
  rw [volume_zonotope_fin]
  rw [← Fintype.sum_equiv Set.powersetCard.ofLtTriple
    (fun t ↦ |(colMatrix ![v t.val.1, v t.val.2.1, v t.val.2.2]).det|)
    (fun S ↦ |TauCeti.plucker (fun r j ↦ v j r) S|) fun t ↦ by
      let e : Fin 3 ↪o Fin m := OrderEmbedding.ofStrictMono ![t.val.1, t.val.2.1, t.val.2.2]
        (Fin.strictMono_iff_lt_succ.2 fun a ↦ by fin_cases a; exacts [t.property.1, t.property.2])
      have hS : Set.powersetCard.ofLtTriple t = Set.powersetCard.ofFinEmbEquiv e := by
        apply Subtype.ext; ext x
        rw [Set.powersetCard.val_ofLtTriple]
        have hmem : x ∈ (Set.powersetCard.ofFinEmbEquiv e : Finset (Fin m)) ↔
            ∃ a : Fin 3, e a = x := by
          rw [Set.powersetCard.mem_coe_iff,
            ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, Equiv.symm_apply_apply]
          rfl
        rw [hmem]
        simp [e, Fin.exists_fin_succ, eq_comm]
      rw [hS, plucker_eq_det_colMatrix, Equiv.symm_apply_apply]
      congr 3; funext c; fin_cases c <;> simp [e]]
  rw [sum_subtype_eq_sum_filter (fun t : Fin m × Fin m × Fin m ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
      (fun t ↦ |(colMatrix ![v t.1, v t.2.1, v t.2.2]).det|),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, Finset.sum_filter]
  · simp [hij]

/-- **Degenerate zonotope volume**: if `s.card < n`, then `zonotope s v` has $n$-dimensional
Lebesgue volume `0`. -/
theorem volume_zonotope_eq_zero_of_card_lt {n : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.card < n) (v : ι → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope s v : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  have heq : zonotope s v = zonotope Finset.univ (fun k : Fin s.card ↦ v (e k).val) := by
    rw [zonotope_eq_sum_segment, zonotope_eq_sum_segment,
      ← Finset.sum_coe_sort s (fun x ↦ segment 0 (v x))]
    exact (Equiv.sum_comp e fun x : s ↦ segment 0 (v x.val)).symm
  rw [heq, volume_zonotope_fin]
  have hempty : IsEmpty (Set.powersetCard (Fin s.card) n) := by
    rw [← not_nonempty_iff, Set.powersetCard.nonempty_iff, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_le]
    omega
  simp

/-- **Parallelotope volume**: for `n` generator vectors `v : Fin n → EuclideanSpace ℝ (Fin n)`, the
zonotope `zonotope Finset.univ v` has $n$-dimensional volume `|(colMatrix v).det|`. -/
theorem volume_zonotope_fin_self {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (zonotope Finset.univ v : Set (EuclideanSpace ℝ (Fin n))) =
      |(colMatrix v).det| := by
  rw [volume_zonotope_fin]
  let idEmb : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding
  let S₀ : Set.powersetCard (Fin n) n := Set.powersetCard.ofFinEmbEquiv idEmb
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin n) n)) = {S₀} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    have hcardS : S.val.card = Fintype.card (Fin n) := by
      rw [Set.powersetCard.card_eq, Fintype.card_fin]
    have hcardS₀ : S₀.val.card = Fintype.card (Fin n) := by
      rw [Set.powersetCard.card_eq, Fintype.card_fin]
    rw [Finset.eq_univ_of_card S.val hcardS, Finset.eq_univ_of_card S₀.val hcardS₀]
  rw [huniv, Finset.sum_singleton, plucker_eq_det_colMatrix,
    show S₀ = Set.powersetCard.ofFinEmbEquiv idEmb from rfl, Equiv.symm_apply_apply]
  rfl

/-! ### Low-dimensional concrete zonotope volume evaluations -/

/-- **Planar parallelogram area**: for `u, w ∈ ℝ²`, the parallelogram `[0, u] + [0, w]` has area
`|u 0 * w 1 - u 1 * w 0|`. -/
theorem volume_parallelogram_fin_two (u w : EuclideanSpace ℝ (Fin 2)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((segment 0 u + segment 0 w : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
      |u 0 * w 1 - u 1 * w 0| := by
  have heq : segment 0 u + segment 0 w = zonotope Finset.univ ![u, w] := by
    rw [zonotope_eq_sum_segment, Fin.sum_univ_two]; rfl
  rw [heq, volume_zonotope_fin_self, Matrix.det_fin_two]
  simp only [colMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1; ring

/-- **Planar unit-edge regular hexagon area**: the zonotope `[0, v₁] + [0, v₂] + [0, v₃]` in `ℝ²`
generated by `v₁ = (1, 0)`, `v₂ = (1/2, √3/2)`, and `v₃ = (-1/2, √3/2)` has area `3 * √3 / 2`. -/
theorem volume_regularHexagon_zonotope :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((segment 0 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) +
          segment 0 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, Real.sqrt 3 / 2]) +
          segment 0 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1 / 2, Real.sqrt 3 / 2]) :
            ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
      3 * Real.sqrt 3 / 2 := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, Real.sqrt 3 / 2]
  let v₃ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1 / 2, Real.sqrt 3 / 2]
  have heq : segment 0 v₁ + segment 0 v₂ + segment 0 v₃ = zonotope Finset.univ ![v₁, v₂, v₃] := by
    rw [zonotope_eq_sum_segment, Fin.sum_univ_three]; rfl
  change (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
    ((segment 0 v₁ + segment 0 v₂ + segment 0 v₃ : ConvexBody _) : Set _) = _
  rw [heq, volume_zonotope_fin_two, Fin.sum_univ_three]
  have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
  have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
  rw [hf0, hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  have hsqrt : 0 < Real.sqrt 3 / 2 := by positivity
  simp only [Matrix.det_fin_two, colMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, v₁, v₂, v₃,
    PiLp.continuousLinearEquiv_symm_apply]
  rw [show 1 * (Real.sqrt 3 / 2) - 1 / 2 * 0 = Real.sqrt 3 / 2 by ring,
    show 1 * (Real.sqrt 3 / 2) - -1 / 2 * 0 = Real.sqrt 3 / 2 by ring,
    show 1 / 2 * (Real.sqrt 3 / 2) - -1 / 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 / 2 by ring,
    abs_of_pos hsqrt]
  ring

/-- **Spatial parallelepiped volume**: for `v₁, v₂, v₃ ∈ ℝ³`, the parallelepiped
`[0, v₁] + [0, v₂] + [0, v₃]` has volume `|(colMatrix ![v₁, v₂, v₃]).det|`. -/
theorem volume_parallelepiped_fin_three (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        ((segment 0 v₁ + segment 0 v₂ + segment 0 v₃ : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
      |(colMatrix ![v₁, v₂, v₃]).det| := by
  have heq : segment 0 v₁ + segment 0 v₂ + segment 0 v₃ = zonotope Finset.univ ![v₁, v₂, v₃] := by
    rw [zonotope_eq_sum_segment, Fin.sum_univ_three]; rfl
  rw [heq, volume_zonotope_fin_self]

/-- **Spatial four-generator zonohedron volume**: in `ℝ³`, the zonohedron
`[0, e₀] + [0, e₁] + [0, e₂] + [0, (1, 1, 1)]` has volume `4`. -/
theorem volume_fourGeneratorZonohedron_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        ((segment 0 (EuclideanSpace.single 0 1) +
          segment 0 (EuclideanSpace.single 1 1) +
          segment 0 (EuclideanSpace.single 2 1) +
          segment 0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 1]) :
            ConvexBody (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) = 4 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let d : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 1]
  have heq : segment 0 e₀ + segment 0 e₁ + segment 0 e₂ + segment 0 d =
      zonotope Finset.univ ![e₀, e₁, e₂, d] := by
    rw [zonotope_eq_sum_segment, Fin.sum_univ_four]; rfl
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
    ((segment 0 e₀ + segment 0 e₁ + segment 0 e₂ + segment 0 d : ConvexBody _) : Set _) = 4
  rw [heq, volume_zonotope_fin_three, Fin.sum_univ_four]
  have hf0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have hf2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have hf3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  rw [hf0]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty,
    hf1, hf2, hf3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hd012 : (colMatrix ![e₀, e₁, e₂]).det = 1 := by
    rw [Matrix.det_fin_three]; simp [colMatrix_apply, e₀, e₁, e₂]
  have hd013 : (colMatrix ![e₀, e₁, d]).det = 1 := by
    rw [Matrix.det_fin_three]; simp [colMatrix_apply, e₀, e₁, d]
  have hd023 : (colMatrix ![e₀, e₂, d]).det = -1 := by
    rw [Matrix.det_fin_three]; simp [colMatrix_apply, e₀, e₂, d]
  have hd123 : (colMatrix ![e₁, e₂, d]).det = 1 := by
    rw [Matrix.det_fin_three]; simp [colMatrix_apply, e₁, e₂, d]
  rw [hd012, hd013, hd023, hd123]
  norm_num

end ZonotopeVolume

end ConvexBody

end
