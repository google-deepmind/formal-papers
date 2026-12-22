module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange

import PaperLib.AlgebraicTopology.Disk.Symmetry

/-!
# Algebraic Mapping Degree on Spheres: Orthogonal Parity, Coincidence, and Free Actions

Building on `PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange`, this module
develops geometric and topological applications of algebraic mapping degree on spheres:

1. **Orthogonal determinant and antipodal parity**: for every linear isometry equivalence `L` of
   `ℝ^{n+1}`, `sphereIntDegree L.diskBoundaryMap.hom = SignType.sign (det L)`; hyperplane
   reflections have degree `-1`; and the antipodal involution `diskBoundaryNeg (n + 1)` has degree
   `(-1) ^ (n + 1)`.
2. **Fixed-point, antipodal-coincidence, and free-action theorems**: fixed-point-free self-maps are
   homotopic to the antipodal map (degree `(-1) ^ (n + 1)`), maps avoiding `-x` are homotopic to
   the identity (degree `1`), every self-map of `S^{2m}` fixes or negates a point, and every group
   acting freely by homeomorphisms on `S^{2m}` embeds via degree into `ℤˣ` and hence has
   cardinality at most `2`.
3. **Even vs. odd sphere dichotomy witnesses**: explicit degree and fixed-point-free witnesses on
   `S^2` versus `S^1`.

## Main declarations

- `TauCeti.sphereIntDegree_diskBoundaryMap`, `TauCeti.sphereDegree_diskBoundaryMap`,
  `TauCeti.sphereIntDegree_diskBoundaryMap_eq_one_or_neg_one`,
  `TauCeti.sphereIntDegree_reflection_hyperplane`,
  `TauCeti.sphereIntDegree_reflection_orthogonal_span`,
  `TauCeti.sphereDegree_reflection_orthogonal_span`, `TauCeti.sphereIntDegree_diskBoundaryNeg`,
  `TauCeti.sphereDegree_diskBoundaryNeg`: orthogonal determinant, reflection, and antipodal parity
  formulas.
- `TauCeti.nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.sphereDegree_eq_one_of_forall_ne_diskBoundaryNeg`,
  `TauCeti.exists_eq_diskBoundaryNeg_of_sphereIntDegree_ne_one`,
  `TauCeti.nonempty_homotopy_diskBoundaryNeg_of_forall_ne`,
  `TauCeti.sphereIntDegree_eq_neg_one_pow_of_forall_ne`,
  `TauCeti.sphereDegree_eq_neg_one_pow_of_forall_ne`,
  `TauCeti.exists_fixed_of_sphereIntDegree_ne_neg_one_pow`: homotopy, antipodal-coincidence, and
  fixed-point criteria on `S^n`.
- `TauCeti.exists_fixed_or_diskBoundaryNeg_even`, `TauCeti.exists_fixed_or_neg_sphere_even`:
  fixed-or-antipodal theorems on even-dimensional spheres.
- `TauCeti.homeomorphSphereIntDegreeUnitsHom`, `TauCeti.homeomorphSphereIntDegreeUnitsHom_def`,
  `TauCeti.coe_homeomorphSphereIntDegreeUnitsHom_apply`,
  `TauCeti.injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free`,
  `TauCeti.finite_of_free_homeomorph_even_sphere`,
  `TauCeti.natCard_le_two_of_free_homeomorph_even_sphere`,
  `TauCeti.finite_of_free_action_even_sphere`, `TauCeti.natCard_le_two_of_free_action_even_sphere`:
  degree homomorphism on `Homeomorph` and cardinality bound `≤ 2` for free actions on `S^{2m}`.
- `TauCeti.sphereIntDegree_id_two`, `TauCeti.sphereIntDegree_diskBoundaryNeg_three`,
  `TauCeti.forall_diskBoundaryNeg_three_ne_self`, `TauCeti.sphereIntDegree_diskBoundaryNeg_two`,
  `TauCeti.forall_diskBoundaryNeg_two_ne_self`: non-vacuity and sharpness witnesses on `S^2` and
  `S^1`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module

universe w u

namespace TauCeti

/-! ### Orthogonal transformations, hyperplane reflections, and antipodal parity -/

section Orthogonal

/-- **Degree of an orthogonal transformation.** Restricting a linear isometry equivalence `L` of
`ℝ^{n+1}` to `TopCat.sphere n` produces a map of integral degree `SignType.sign (det L)`. -/
@[simp]
theorem sphereIntDegree_diskBoundaryMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom =
      SignType.sign (LinearMap.det L.toLinearMap) := by
  let M : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w, 0} ℤ)
  let fS : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
    TopCat.ofHom (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom
  have hmap : (reducedSingularHomologyFunctor M n).map fS =
      (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • 𝟙 _ :=
    reducedSingularHomologyFunctor_map_diskBoundaryMap.{w} M L
  refine (sphereIntDegree_def (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans <|
    (sphereDegree_def ℤ (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans ?_
  dsimp only
  change (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫
    (reducedSingularHomologyFunctor M n).map fS ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : ℤ))).down = _
  rw [hmap, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
  have hsmul : (((SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • 𝟙 M)
      (ULift.up (1 : ℤ))).down = (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) • (1 : ℤ) := rfl
  rw [hsmul, smul_eq_mul, mul_one]

/-- Over any ring `R`, the sphere restriction of `L : ℝ^{n+1} ≃ₗᵢ[ℝ] ℝ^{n+1}` has degree
`(SignType.sign (det L) : R)`. -/
@[simp]
theorem sphereDegree_diskBoundaryMap (R : Type u) [Ring R] {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDegree R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom =
      (SignType.sign (LinearMap.det L.toLinearMap) : R) :=
  (sphereDegree_eq_intCast R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom).trans <| by
    rw [sphereIntDegree_diskBoundaryMap]
    exact SignType.map_cast (Int.castRingHom R) _

/-- The integral degree of an orthogonal transformation on `S^n` is `1` or `-1`. -/
theorem sphereIntDegree_diskBoundaryMap_eq_one_or_neg_one {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom = 1 ∨
      sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom = -1 := by
  let hL : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n :=
    TopCat.homeoOfIso (L.diskBoundaryIso.{w} : TopCat.sphere.{w} n ≅ TopCat.sphere.{w} n)
  have heq : hL.toContinuousMap =
      (LinearIsometryEquiv.diskBoundaryMap.{w} L).hom := by
    ext s
    exact ULift.ext (Subtype.ext ((L.coe_diskBoundaryIso_hom_apply_down s).trans
      (L.coe_diskBoundaryMap_apply_down s).symm))
  exact heq ▸ sphereIntDegree_homeomorph_eq_one_or_neg_one hL

/-- **Hyperplane reflections have integral degree `-1`.** For any subspace `K` of
`EuclideanSpace ℝ (Fin (n + 1))` of codimension `1` (`finrank ℝ Kᗮ = 1`), the reflection
`K.reflection` restricts to a map of degree `-1` on `S^n`. -/
theorem sphereIntDegree_reflection_hyperplane {n : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hK : Module.finrank ℝ Kᗮ = 1) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} K.reflection).hom = -1 := by
  rw [sphereIntDegree_diskBoundaryMap]
  have hdet : LinearMap.det K.reflection.toLinearMap = -1 := by simp [hK]
  rw [hdet]
  norm_num

/-- For any nonzero vector `v` in `ℝ^{n+1}`, reflection across the orthogonal hyperplane `(ℝ ∙ v)ᗮ`
has integral degree `-1` on `S^n`. -/
theorem sphereIntDegree_reflection_orthogonal_span {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereIntDegree (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom =
      -1 := by
  refine sphereIntDegree_reflection_hyperplane (ℝ ∙ v)ᗮ ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv]

/-- Over any ring `R`, reflection across `(ℝ ∙ v)ᗮ` (`v ≠ 0`) has `R`-degree `-1` on `S^n`. -/
theorem sphereDegree_reflection_orthogonal_span (R : Type u) [Ring R] {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereDegree R (n := n) (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom =
      -1 :=
  (sphereDegree_eq_intCast R (n := n)
    (LinearIsometryEquiv.diskBoundaryMap.{w} (ℝ ∙ v)ᗮ.reflection).hom).trans <| by
      rw [sphereIntDegree_reflection_orthogonal_span hv, Int.cast_neg, Int.cast_one]

/-- **Degree of the antipodal involution.** The antipodal map `diskBoundaryNeg (n + 1)` on
`TopCat.sphere n` has integral degree `(-1) ^ (n + 1)`. -/
@[simp]
theorem sphereIntDegree_diskBoundaryNeg (n : ℕ) :
    sphereIntDegree (n := n) (diskBoundaryNeg.{w} (n + 1)).hom = (-1 : ℤ) ^ (n + 1) := by
  rw [← LinearIsometryEquiv.diskBoundaryMap_neg, sphereIntDegree_diskBoundaryMap,
    det_neg_euclideanSpace_fin (n + 1)]
  simp [sign_pow]

/-- Over any ring `R`, the antipodal involution `diskBoundaryNeg (n + 1)` on `TopCat.sphere n` has
`R`-degree `(-1) ^ (n + 1)`. -/
@[simp]
theorem sphereDegree_diskBoundaryNeg (R : Type u) [Ring R] (n : ℕ) :
    sphereDegree R (n := n) (diskBoundaryNeg.{w} (n + 1)).hom = (-1 : R) ^ (n + 1) :=
  (sphereDegree_eq_intCast R (n := n) (diskBoundaryNeg.{w} (n + 1)).hom).trans <| by
    rw [sphereIntDegree_diskBoundaryNeg, Int.cast_pow, Int.cast_neg, Int.cast_one]

end Orthogonal

/-! ### Fixed-point, antipodal-coincidence, and free-action theorems -/

section CoincidenceAndFreeActions

private lemma segment_ne_zero_of_ne_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ -u) (t : unitInterval) :
    (1 - (t : ℝ)) • v + (t : ℝ) • u ≠ 0 := by
  intro h0
  have h1 : (1 - (t : ℝ)) • v = (t : ℝ) • (-u) := by
    rw [smul_neg, ← sub_eq_zero]
    simpa [sub_eq_add_neg] using h0
  have hnorm : |1 - (t : ℝ)| = |(t : ℝ)| := by
    simpa [norm_smul, hu, hv, Real.norm_eq_abs] using congrArg norm h1
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have h2 := congrArg ((2 : ℝ) • ·) h1
  rw [smul_smul, smul_smul, ht] at h2
  norm_num at h2
  exact huv h2

/-- **Homotopy to the identity when `-x` is avoided.** If `f : S^n → S^n` satisfies
`f x ≠ -x` (`diskBoundaryNeg (n + 1) x`) for all `x`, then `f` is homotopic to the identity map. -/
theorem nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    Nonempty (f.Homotopy (ContinuousMap.id (TopCat.sphere.{w} n))) := by
  let seg : unitInterval × TopCat.sphere.{w} n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ (1 - (p.1 : ℝ)) • (f p.2).down.val + (p.1 : ℝ) • p.2.down.val
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp
        (continuous_uliftDown.comp (f.continuous.comp continuous_snd)))).add
      ((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)))
  have hseg_ne (p : unitInterval × TopCat.sphere.{w} n) : seg p ≠ 0 :=
    segment_ne_zero_of_ne_neg
      (mem_sphere_zero_iff_norm.1 p.2.down.property)
      (mem_sphere_zero_iff_norm.1 (f p.2).down.property)
      (fun h ↦ hf p.2 <| ULift.ext <|
        (Subtype.ext h).trans (diskBoundaryNeg_apply_down p.2).symm)
      p.1
  let H₀ := normalizeToSphere seg hseg_cont hseg_ne
  refine ⟨
    { toFun := fun p ↦ ULift.up (H₀ p)
      continuous_toFun := continuous_uliftUp.comp H₀.continuous
      map_zero_left := fun x ↦ ULift.ext <| Subtype.ext <| by
        rw [coe_normalizeToSphere_apply]
        simp [seg, NormedSpace.normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.1 (f x).down.property)]
      map_one_left := fun x ↦ ULift.ext <| Subtype.ext <| by
        rw [coe_normalizeToSphere_apply]
        simp [seg, NormedSpace.normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.1 x.down.property)] }⟩

/-- If `f x ≠ -x` for all `x ∈ S^n`, then `sphereIntDegree f = 1`. -/
theorem sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    sphereIntDegree f = 1 := by
  obtain ⟨H⟩ := nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg hf
  rw [sphereIntDegree_eq_of_homotopy H, sphereIntDegree_id]

/-- Over any ring `R`, if `f x ≠ -x` for all `x ∈ S^n`, then `sphereDegree R f = 1`. -/
theorem sphereDegree_eq_one_of_forall_ne_diskBoundaryNeg (R : Type u) [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : ∀ x, f x ≠ diskBoundaryNeg.{w} (n + 1) x) :
    sphereDegree R f = 1 := by
  rw [sphereDegree_eq_intCast, sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg hf, Int.cast_one]

/-- **Antipodal coincidence criterion.** If `sphereIntDegree f ≠ 1`, then there exists `x ∈ S^n`
with `f x = -x`. -/
theorem exists_eq_diskBoundaryNeg_of_sphereIntDegree_ne_one {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : sphereIntDegree f ≠ 1) :
    ∃ x : TopCat.sphere.{w} n, f x = diskBoundaryNeg.{w} (n + 1) x := by
  by_contra! h
  exact hf (sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg h)

/-- **Homotopy to the antipodal map when fixed-point-free.** If `f x ≠ x` for all `x ∈ S^n`, then
`f` is homotopic to `diskBoundaryNeg (n + 1)`. -/
theorem nonempty_homotopy_diskBoundaryNeg_of_forall_ne {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    Nonempty (f.Homotopy ((diskBoundaryNeg.{w} (n + 1)).hom :
      C(TopCat.sphere.{w} n, TopCat.sphere.{w} n))) := by
  let α : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n) := (diskBoundaryNeg.{w} (n + 1)).hom
  have hα_inv (y : TopCat.sphere.{w} n) : α (α y) = y :=
    diskBoundaryNeg_diskBoundaryNeg_apply y
  have hαf : ∀ x, (α.comp f) x ≠ diskBoundaryNeg.{w} (n + 1) x := fun x h ↦
    hf x <| by
      have h' := congrArg α h
      exact (hα_inv (f x)).symm.trans (h'.trans (hα_inv x))
  obtain ⟨H⟩ := nonempty_homotopy_id_of_forall_ne_diskBoundaryNeg hαf
  have H' := (ContinuousMap.Homotopy.refl α).comp H
  have hleft : α.comp (α.comp f) = f := ContinuousMap.ext fun x ↦ hα_inv (f x)
  have hright : α.comp (ContinuousMap.id (TopCat.sphere.{w} n)) = α := ContinuousMap.comp_id α
  rw [hleft, hright] at H'
  exact ⟨H'⟩

/-- If `f x ≠ x` for all `x ∈ S^n`, then `sphereIntDegree f = (-1) ^ (n + 1)`. -/
theorem sphereIntDegree_eq_neg_one_pow_of_forall_ne {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    sphereIntDegree f = (-1 : ℤ) ^ (n + 1) := by
  obtain ⟨H⟩ := nonempty_homotopy_diskBoundaryNeg_of_forall_ne hf
  exact (sphereIntDegree_eq_of_homotopy H).trans (sphereIntDegree_diskBoundaryNeg n)

/-- Over any ring `R`, if `f x ≠ x` for all `x ∈ S^n`, then `sphereDegree R f = (-1) ^ (n + 1)`. -/
theorem sphereDegree_eq_neg_one_pow_of_forall_ne (R : Type u) [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ∀ x, f x ≠ x) :
    sphereDegree R f = (-1 : R) ^ (n + 1) := by
  rw [sphereDegree_eq_intCast, sphereIntDegree_eq_neg_one_pow_of_forall_ne hf, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **Fixed-point criterion on spheres.** If `sphereIntDegree f ≠ (-1) ^ (n + 1)`, then `f` admits
a fixed point on `S^n`. -/
theorem exists_fixed_of_sphereIntDegree_ne_neg_one_pow {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)}
    (hf : sphereIntDegree f ≠ (-1 : ℤ) ^ (n + 1)) :
    ∃ x : TopCat.sphere.{w} n, f x = x := by
  by_contra! h
  exact hf (sphereIntDegree_eq_neg_one_pow_of_forall_ne h)

/-- **Fixed-or-antipodal theorem on even-dimensional spheres (`TopCat.sphere (2 * m)`).** Every
continuous self-map `f` of `TopCat.sphere (2 * m)` admits a point `x` with `f x = x` or
`f x = -x`. -/
theorem exists_fixed_or_diskBoundaryNeg_even {m : ℕ}
    (f : C(TopCat.sphere.{w} (2 * m), TopCat.sphere.{w} (2 * m))) :
    ∃ x : TopCat.sphere.{w} (2 * m), f x = x ∨ f x = diskBoundaryNeg.{w} (2 * m + 1) x := by
  by_contra! h
  have h1 : sphereIntDegree f = (-1 : ℤ) ^ (2 * m + 1) :=
    sphereIntDegree_eq_neg_one_pow_of_forall_ne fun x ↦ (h x).1
  have h2 : sphereIntDegree f = 1 :=
    sphereIntDegree_eq_one_of_forall_ne_diskBoundaryNeg fun x ↦ (h x).2
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  linarith

/-- **Fixed-or-antipodal theorem on `Metric.sphere` in `ℝ^{2m+1}`.** Every continuous self-map `f`
of the Euclidean unit `2m`-sphere admits `x` with `f x = x` or `f x = -x`. -/
theorem exists_fixed_or_neg_sphere_even {m : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1)) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, f x = x ∨ f x = -x := by
  let e : TopCat.sphere.{0} (2 * m) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 :=
    Homeomorph.ulift
  let g : C(TopCat.sphere.{0} (2 * m), TopCat.sphere.{0} (2 * m)) :=
    e.symm.toContinuousMap.comp (f.comp e.toContinuousMap)
  obtain ⟨y, hy | hy⟩ := exists_fixed_or_diskBoundaryNeg_even g
  · exact ⟨e y, Or.inl (e.symm.injective hy)⟩
  · refine ⟨e y, Or.inr ?_⟩
    have h1 : f (e y) = e (diskBoundaryNeg.{0} (2 * m + 1) y) := by
      have h' := congrArg e hy
      exact (e.apply_symm_apply (f (e y))).symm.trans h'
    exact h1.trans (diskBoundaryNeg_apply_down y)

/-- The group homomorphism `(TopCat.sphere n ≃ₜ TopCat.sphere n) →* ℤˣ` sending each
self-homeomorphism of `S^n` to its integral mapping degree in `ℤˣ = {1, -1}`. -/
def homeomorphSphereIntDegreeUnitsHom {n : ℕ} :
    (TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) →* ℤˣ where
  toFun e := (isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit
  map_one' := by
    ext
    exact ((isUnit_sphereDegree_homotopyEquiv ℤ
      (1 : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n).toHomotopyEquiv).unit_spec).trans
        (sphereDegree_id ℤ n)
  map_mul' e₁ e₂ := by
    ext
    rw [Units.val_mul,
      (isUnit_sphereDegree_homotopyEquiv ℤ (e₁ * e₂).toHomotopyEquiv).unit_spec,
      (isUnit_sphereDegree_homotopyEquiv ℤ e₁.toHomotopyEquiv).unit_spec,
      (isUnit_sphereDegree_homotopyEquiv ℤ e₂.toHomotopyEquiv).unit_spec]
    have hmul : ((e₁ * e₂ : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n).toHomotopyEquiv.toFun :
        C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) =
        e₁.toContinuousMap.comp e₂.toContinuousMap := rfl
    exact (congrArg (sphereDegree ℤ) hmul).trans (sphereDegree_comp_comm ℤ _ _)

/-- Explicit definition of `TauCeti.homeomorphSphereIntDegreeUnitsHom`. -/
theorem homeomorphSphereIntDegreeUnitsHom_def {n : ℕ}
    (e : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) :
    homeomorphSphereIntDegreeUnitsHom e =
      (isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit :=
  (rfl)

/-- Coercing `TauCeti.homeomorphSphereIntDegreeUnitsHom e` to `ℤ` recovers
`sphereIntDegree e.toContinuousMap`. -/
@[simp]
theorem coe_homeomorphSphereIntDegreeUnitsHom_apply {n : ℕ}
    (e : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) :
    (homeomorphSphereIntDegreeUnitsHom e : ℤ) =
      sphereIntDegree e.toContinuousMap :=
  ((isUnit_sphereDegree_homotopyEquiv ℤ e.toHomotopyEquiv).unit_spec).trans
    (sphereIntDegree_def _).symm

/-- **Injectivity of degree on free homeomorphism actions on even spheres.** If a group `G` acts
freely by homeomorphisms on `TopCat.sphere (2 * m)` via `ρ : G →* (S^{2m} ≃ₜ S^{2m})`, then the
composite degree homomorphism `G →* ℤˣ` is injective. -/
theorem injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Function.Injective (homeomorphSphereIntDegreeUnitsHom.comp ρ) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  have hdeg1 : sphereIntDegree (ρ g).toContinuousMap = 1 := by
    have hv := congrArg Units.val hg
    rwa [MonoidHom.comp_apply, coe_homeomorphSphereIntDegreeUnitsHom_apply, Units.val_one] at hv
  have hdeg_neg : sphereIntDegree (ρ g).toContinuousMap = (-1 : ℤ) ^ (2 * m + 1) :=
    sphereIntDegree_eq_neg_one_pow_of_forall_ne (hfree g hg1)
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  linarith

/-- Any group acting freely by homeomorphisms on `TopCat.sphere (2 * m)` is finite. -/
theorem finite_of_free_homeomorph_even_sphere {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Finite G :=
  Finite.of_injective _ (injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free hfree)

/-- **Bound on free group actions on even spheres.** Any group `G` acting freely by homeomorphisms
on `TopCat.sphere (2 * m)` has cardinality `Nat.card G ≤ 2`. -/
theorem natCard_le_two_of_free_homeomorph_even_sphere {G : Type*} [Group G] {m : ℕ}
    {ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m))}
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), ρ g x ≠ x) :
    Nat.card G ≤ 2 := by
  have : Finite G := finite_of_free_homeomorph_even_sphere hfree
  have hle := Nat.card_le_card_of_injective _
    (injective_homeomorphSphereIntDegreeUnitsHom_comp_of_free hfree)
  have hcard : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact hle.trans_eq hcard

/-- `MulAction` form of finiteness for free continuous group actions on `TopCat.sphere (2 * m)`. -/
theorem finite_of_free_action_even_sphere {G : Type*} [Group G] {m : ℕ}
    [MulAction G (TopCat.sphere.{w} (2 * m))]
    [ContinuousConstSMul G (TopCat.sphere.{w} (2 * m))]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), g • x ≠ x) :
    Finite G :=
  let ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m)) :=
    { toFun := Homeomorph.smul
      map_one' := Homeomorph.ext (one_smul G)
      map_mul' g₁ g₂ := Homeomorph.ext (mul_smul g₁ g₂) }
  finite_of_free_homeomorph_even_sphere (ρ := ρ) hfree

/-- `MulAction` form of the `Nat.card G ≤ 2` bound for free continuous group actions on
`TopCat.sphere (2 * m)`. -/
theorem natCard_le_two_of_free_action_even_sphere {G : Type*} [Group G] {m : ℕ}
    [MulAction G (TopCat.sphere.{w} (2 * m))]
    [ContinuousConstSMul G (TopCat.sphere.{w} (2 * m))]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : TopCat.sphere.{w} (2 * m), g • x ≠ x) :
    Nat.card G ≤ 2 :=
  let ρ : G →* (TopCat.sphere.{w} (2 * m) ≃ₜ TopCat.sphere.{w} (2 * m)) :=
    { toFun := Homeomorph.smul
      map_one' := Homeomorph.ext (one_smul G)
      map_mul' g₁ g₂ := Homeomorph.ext (mul_smul g₁ g₂) }
  natCard_le_two_of_free_homeomorph_even_sphere (ρ := ρ) hfree

end CoincidenceAndFreeActions

/-! ### Non-vacuity and sharpness witnesses on `S^2` vs. `S^1` -/

section Witnesses

/-- Positive witness on `S^2`: `deg(id_{S^2}) = 1`. -/
theorem sphereIntDegree_id_two :
    sphereIntDegree (ContinuousMap.id (TopCat.sphere.{w} 2)) = 1 :=
  sphereIntDegree_id 2

/-- Negative witness on `S^2`: the antipodal involution on `S^2 = ∂D^3` has integral degree `-1`. -/
theorem sphereIntDegree_diskBoundaryNeg_three :
    sphereIntDegree (n := 2) (diskBoundaryNeg.{w} 3).hom = -1 := by
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- The antipodal involution on `S^2` is fixed-point-free. -/
theorem forall_diskBoundaryNeg_three_ne_self (x : TopCat.sphere.{w} 2) :
    diskBoundaryNeg.{w} 3 x ≠ x :=
  not_isFixedPt_diskBoundaryNeg x

/-- Odd-sphere sharpness witness on `S^1`: the antipodal involution on `S^1 = ∂D^2` has integral
degree `1`. -/
theorem sphereIntDegree_diskBoundaryNeg_two :
    sphereIntDegree (n := 1) (diskBoundaryNeg.{w} 2).hom = 1 := by
  rw [sphereIntDegree_diskBoundaryNeg]
  norm_num

/-- The antipodal involution on `S^1` has degree `1` yet is fixed-point-free, showing that the
even-dimension hypothesis on `S^{2m}` is sharp. -/
theorem forall_diskBoundaryNeg_two_ne_self (x : TopCat.sphere.{w} 1) :
    diskBoundaryNeg.{w} 2 x ≠ x :=
  not_isFixedPt_diskBoundaryNeg x

end Witnesses

end TauCeti
