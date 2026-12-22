module

public import PaperLib.Geometry.Integral.HadwigerEuler
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Hadwiger Euler Characteristic on the 3D Convex Ring

Construction (under standard Lean axioms) of Hadwiger's Euler characteristic on the
three-dimensional convex ring $\mathcal{R}(\mathbb{R}^3)$ (`EuclideanSpace ℝ (Fin 3)`) via
Groemer--Hadwiger hyperplane-sweep inclusion--exclusion over the two-dimensional Euler
characteristic `hadwigerEuler`: spatial point coordinates (`spatialPt`), vertical two-dimensional
cross-sections (`slice3D`), slice Euler function (`sliceEuler3D`), and 3D Hadwiger Euler
characteristic (`hadwigerEuler3D`) with nerve identity, valuation additivity, rigid-motion
invariance, closed-ball evaluation, and concrete non-vacuity and negative witnesses.

## Main declarations

- `IntegralGeometry.spatialPt`, `IntegralGeometry.spatialPt_def`,
  `IntegralGeometry.spatialPt_apply_zero`, `IntegralGeometry.spatialPt_apply_one`,
  `IntegralGeometry.spatialPt_apply_two`, `IntegralGeometry.spatialPt_eta`,
  `IntegralGeometry.continuous_spatialPt`
- `IntegralGeometry.slice3D`, `IntegralGeometry.slice3D_def`, `IntegralGeometry.mem_slice3D`,
  `IntegralGeometry.slice3D_empty`, `IntegralGeometry.slice3D_biUnion`,
  `IntegralGeometry.slice3D_biInter`, `IntegralGeometry.isCompact_slice3D`,
  `IntegralGeometry.convex_slice3D`, `IntegralGeometry.isConvexRing2D_slice3D`,
  `IntegralGeometry.slice3D_vadd`
- `IntegralGeometry.sliceEuler3D`, `IntegralGeometry.sliceEuler3D_def`,
  `IntegralGeometry.sliceEuler3D_of_isCompact_convex`,
  `IntegralGeometry.hasFiniteLeftJumps_sliceEuler3D_of_isCompact_convex`,
  `IntegralGeometry.sliceEuler3D_biUnion_eq_sum`,
  `IntegralGeometry.hasFiniteLeftJumps_sliceEuler3D`
- `IntegralGeometry.hadwigerEuler3D`, `IntegralGeometry.hadwigerEuler3D_def`,
  `IntegralGeometry.hadwigerEuler3D_empty`, `IntegralGeometry.hadwigerEuler3D_of_isCompact_convex`,
  `IntegralGeometry.hadwigerEuler3D_of_isCompact_convex_nonempty`,
  `IntegralGeometry.hadwigerEuler3D_singleton`, `IntegralGeometry.hadwigerEuler3D_closedBall`,
  `IntegralGeometry.hadwigerEuler3D_biUnion_eq_nerve`,
  `IntegralGeometry.hadwigerEuler3D_sUnion_eq_nerve`,
  `IntegralGeometry.hadwigerEuler3D_union_add_inter`,
  `IntegralGeometry.hadwigerEuler3D_union_of_disjoint`,
  `IntegralGeometry.hadwigerEuler3D_vadd`,
  `IntegralGeometry.hadwigerEuler3D_image_affineIsometryEquiv`,
  `IntegralGeometry.hadwigerEuler3D_image_linearIsometryEquiv`
- `IntegralGeometry.hadwigerEuler3D_unitBall`,
  `IntegralGeometry.hadwigerEuler3D_two_disjoint_balls`,
  `IntegralGeometry.not_isConvexRing_ball_fin_three`

## References

* Rhoslyn Coles, Myfanwy E. Evans, *Can solvents tie knots? Helical folds of biopolymers in
  liquid environments*, arXiv:2412.20181 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace IntegralGeometry

open Filter Set
open scoped Topology Pointwise

/-! ### Section 1: 3D Spatial Point Helpers -/

section SpatialGeometry

/-- Canonical point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def spatialPt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

lemma spatialPt_def (x y z : ℝ) : spatialPt x y z = !₂[x, y, z] := by rfl

@[simp, grind =]
theorem spatialPt_apply_zero (x y z : ℝ) : spatialPt x y z 0 = x := by rfl

@[simp, grind =]
theorem spatialPt_apply_one (x y z : ℝ) : spatialPt x y z 1 = y := by rfl

@[simp, grind =]
theorem spatialPt_apply_two (x y z : ℝ) : spatialPt x y z 2 = z := by rfl

@[simp, grind =]
theorem spatialPt_eta (p : EuclideanSpace ℝ (Fin 3)) :
    spatialPt (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

@[continuity, fun_prop]
theorem continuous_spatialPt :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ spatialPt p.1 p.2.1 p.2.2) := by
  rw [show (fun q : ℝ × ℝ × ℝ ↦ spatialPt q.1 q.2.1 q.2.2) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun q : ℝ × ℝ × ℝ ↦ ![q.1, q.2.1, q.2.2]) by
    ext q i; fin_cases i <;> rfl]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd)

end SpatialGeometry

/-! ### Section 2: 3D Vertical Slices -/

section Slice3D

/-- Vertical planar slice `{(y, z) | (t, y, z) ∈ K}` of a spatial set `K` along `x = t`. -/
def slice3D (K : Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | spatialPt t (p 0) (p 1) ∈ K}

lemma slice3D_def (K : Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    slice3D K t = {p | spatialPt t (p 0) (p 1) ∈ K} := by rfl

@[simp, grind =]
theorem mem_slice3D {K : Set (EuclideanSpace ℝ (Fin 3))} {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ slice3D K t ↔ spatialPt t (p 0) (p 1) ∈ K := by rfl

@[simp, grind =]
theorem slice3D_empty (t : ℝ) :
    slice3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) t = ∅ := by rfl

theorem slice3D_biUnion {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    slice3D (⋃ i ∈ s, F i) t = ⋃ i ∈ s, slice3D (F i) t := by
  ext; simp

theorem slice3D_biInter {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    slice3D (⋂ i ∈ s, F i) t = ⋂ i ∈ s, slice3D (F i) t := by
  ext; simp

private lemma isometry_sliceEmbed (t : ℝ) :
    Isometry (fun p : EuclideanSpace ℝ (Fin 2) ↦ spatialPt t (p 0) (p 1)) := by
  refine Isometry.of_dist_eq fun p₁ p₂ ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Vertical slicing preserves compactness. -/
theorem isCompact_slice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact C) (t : ℝ) :
    IsCompact (slice3D C t) :=
  (isometry_sliceEmbed t).isClosedEmbedding.isCompact_preimage hc

/-- Vertical slicing preserves convexity. -/
theorem convex_slice3D {C : Set (EuclideanSpace ℝ (Fin 3))} (hcv : Convex ℝ C) (t : ℝ) :
    Convex ℝ (slice3D C t) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hpt : spatialPt t ((a • p₁ + b • p₂) 0) ((a • p₁ + b • p₂) 1) =
      a • spatialPt t (p₁ 0) (p₁ 1) + b • spatialPt t (p₂ 0) (p₂ 1) := by
    ext i; fin_cases i
    · change t = a * t + b * t; linear_combination -t * hab
    · rfl
    · rfl
  change spatialPt t ((a • p₁ + b • p₂) 0) ((a • p₁ + b • p₂) 1) ∈ C
  rw [hpt]
  exact hcv hp₁ hp₂ ha hb hab

/-- Vertical slices of sets in the 3D convex ring lie in the 2D convex ring. -/
theorem isConvexRing2D_slice3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) (t : ℝ) : IsConvexRing2D (slice3D K t) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [slice3D_biUnion]
  exact isConvexRing_biUnion s (fun C ↦ slice3D C t) fun C hC ↦
    isConvexRing_of_isCompact_convex (isCompact_slice3D (hs C hC).1 t)
      (convex_slice3D (hs C hC).2 t)

/-- Vertical slicing commutes with translations up to planar translation by `(v 1, v 2)`. -/
theorem slice3D_vadd (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    slice3D (v +ᵥ K) t = planarPt (v 1) (v 2) +ᵥ slice3D K (t - v 0) := by
  ext p
  simp only [mem_slice3D, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨q, hq, hqeq⟩ ↦ ⟨planarPt (q 1) (q 2), ?_, ?_⟩,
    fun ⟨r, hr, hreq⟩ ↦ ⟨spatialPt (t - v 0) (r 0) (r 1), hr, ?_⟩⟩
  · have h0 : v 0 + q 0 = t := by simpa using congrArg (fun u ↦ u 0) hqeq
    rwa [show spatialPt (t - v 0) (planarPt (q 1) (q 2) 0) (planarPt (q 1) (q 2) 1) = q by
      ext i; fin_cases i <;> [change t - v 0 = q 0; rfl; rfl]; linarith]
  · ext i; fin_cases i
    · simpa using congrArg (fun u ↦ u 1) hqeq
    · simpa using congrArg (fun u ↦ u 2) hqeq
  · ext i; fin_cases i
    · change v 0 + (t - v 0) = t; ring
    · simpa using congrArg (fun u ↦ u 0) hreq
    · simpa using congrArg (fun u ↦ u 1) hreq

end Slice3D

/-! ### Section 3: 3D Slice Euler Characteristic -/

section SliceEuler3D

private lemma biInter_isCompact_convex_3d {ι : Type*} {s I : Finset ι}
    {F : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i))
    (hI : I ∈ s.powerset.filter Finset.Nonempty) :
    IsCompact (⋂ i ∈ I, F i) ∧ Convex ℝ (⋂ i ∈ I, F i) := by
  rcases Finset.mem_filter.mp hI with ⟨hIpow, i₀, hi₀⟩
  have hsub := Finset.mem_powerset.mp hIpow
  exact ⟨(hF i₀ (hsub hi₀)).1.of_isClosed_subset
      (isClosed_biInter fun i hi ↦ (hF i (hsub hi)).1.isClosed) (Set.biInter_subset_of_mem hi₀),
    convex_iInter fun i ↦ convex_iInter fun hi ↦ (hF i (hsub hi)).2⟩

private lemma isCompact_convex_projX3D {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C) :
    IsCompact ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C) ∧
      Convex ℝ ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C) :=
  ⟨hc.image (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous,
    hcv.linear_image (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap⟩

/-- Planar Hadwiger Euler characteristic of the vertical slice `slice3D K t`. -/
noncomputable def sliceEuler3D (K : Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) : ℤ :=
  hadwigerEuler (slice3D K t)

lemma sliceEuler3D_def (K : Set (EuclideanSpace ℝ (Fin 3))) (t : ℝ) :
    sliceEuler3D K t = hadwigerEuler (slice3D K t) := by rfl

/-- On a compact convex set `C ⊆ ℝ³`, `sliceEuler3D C` is the indicator of its `x₀`-projection. -/
theorem sliceEuler3D_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (t : ℝ) :
    sliceEuler3D C t =
      ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) t := by
  rw [sliceEuler3D_def,
    hadwigerEuler_of_isCompact_convex (isCompact_slice3D hc t) (convex_slice3D hcv t)]
  by_cases hne : (slice3D C t).Nonempty
  · have ht : t ∈ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C :=
      let ⟨p, hp⟩ := hne; ⟨spatialPt t (p 0) (p 1), hp, rfl⟩
    rw [nonemptyIndicator_of_nonempty hne, Set.indicator_of_mem ht]
  · have ht : t ∉ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C := fun ⟨p, hp, h⟩ ↦
      hne ⟨planarPt (p 1) (p 2), by simpa [← h] using hp⟩
    rw [nonemptyIndicator_of_not_nonempty hne, Set.indicator_of_notMem ht]

/-- `sliceEuler3D C` has finite left jumps for every compact convex `C ⊆ ℝ³`. -/
theorem hasFiniteLeftJumps_sliceEuler3D_of_isCompact_convex
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact C) (hcv : Convex ℝ C) :
    HasFiniteLeftJumps (sliceEuler3D C) := by
  rw [show sliceEuler3D C =
      ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) from
    funext (sliceEuler3D_of_isCompact_convex hc hcv)]
  obtain ⟨hc', hcv'⟩ := isCompact_convex_projX3D hc hcv
  exact hasFiniteLeftJumps_indicator_of_isCompact_convex hc' hcv'

/-- Inclusion--exclusion formula for `sliceEuler3D` on a finite union of compact convex sets. -/
theorem sliceEuler3D_biUnion_eq_sum {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) (t : ℝ) :
    sliceEuler3D (⋃ i ∈ s, F i) t = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * sliceEuler3D (⋂ i ∈ I, F i) t := by
  rw [sliceEuler3D_def, slice3D_biUnion,
    hadwigerEuler_biUnion_eq_nerve s (fun i ↦ slice3D (F i) t)
      fun i hi ↦ ⟨isCompact_slice3D (hF i hi).1 t, convex_slice3D (hF i hi).2 t⟩]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_3d hF hI
  rw [sliceEuler3D_def, hadwigerEuler_of_isCompact_convex (isCompact_slice3D hc t)
    (convex_slice3D hcv t), slice3D_biInter]

/-- Every set in the 3D convex ring has `sliceEuler3D K` with finite left jumps. -/
theorem hasFiniteLeftJumps_sliceEuler3D {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K) : HasFiniteLeftJumps (sliceEuler3D K) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show sliceEuler3D (⋃ C ∈ s, C) = fun t ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * sliceEuler3D (⋂ C ∈ I, C) t from
    funext (sliceEuler3D_biUnion_eq_sum s id hs)]
  exact hasFiniteLeftJumps_finset_sum _ _ fun I hI ↦
    let ⟨hc, hcv⟩ := biInter_isCompact_convex_3d hs hI
    (hasFiniteLeftJumps_sliceEuler3D_of_isCompact_convex hc hcv).smul _

end SliceEuler3D

/-! ### Section 4: 3D Hadwiger Euler Characteristic `hadwigerEuler3D` -/

section HadwigerEuler3D

private lemma nonemptyIndicator_congr {α β : Type*} {S : Set α} {T : Set β}
    (h : S.Nonempty ↔ T.Nonempty) : nonemptyIndicator S = nonemptyIndicator T := by
  by_cases hT : T.Nonempty
  · rw [nonemptyIndicator_of_nonempty (h.mpr hT), nonemptyIndicator_of_nonempty hT]
  · rw [nonemptyIndicator_of_not_nonempty (mt h.mp hT), nonemptyIndicator_of_not_nonempty hT]

/-- 3D Hadwiger Euler characteristic via vertical-slice left-jump sum. -/
noncomputable def hadwigerEuler3D (K : Set (EuclideanSpace ℝ (Fin 3))) : ℤ :=
  leftJumpSum (sliceEuler3D K)

lemma hadwigerEuler3D_def (K : Set (EuclideanSpace ℝ (Fin 3))) :
    hadwigerEuler3D K = leftJumpSum (sliceEuler3D K) := by rfl

@[simp, grind =]
theorem hadwigerEuler3D_empty :
    hadwigerEuler3D (∅ : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  rw [hadwigerEuler3D_def, show sliceEuler3D ∅ = fun _ ↦ 0 from funext fun t ↦ by
    simp [sliceEuler3D_def], leftJumpSum_const]

/-- On a compact convex set `C ⊆ ℝ³`, `hadwigerEuler3D C` equals `nonemptyIndicator C`. -/
theorem hadwigerEuler3D_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C) : hadwigerEuler3D C = nonemptyIndicator C := by
  rw [hadwigerEuler3D_def, show sliceEuler3D C =
      ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) from
    funext (sliceEuler3D_of_isCompact_convex hc hcv), ← eulerChar1D_def]
  obtain ⟨hc', hcv'⟩ := isCompact_convex_projX3D hc hcv
  rw [eulerChar1D_of_isCompact_convex hc' hcv']
  exact nonemptyIndicator_congr Set.image_nonempty

/-- Every nonempty compact convex set in `ℝ³` has `hadwigerEuler3D C = 1`. -/
theorem hadwigerEuler3D_of_isCompact_convex_nonempty {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty) : hadwigerEuler3D C = 1 := by
  rw [hadwigerEuler3D_of_isCompact_convex hc hcv, nonemptyIndicator_of_nonempty hne]

@[simp, grind =]
theorem hadwigerEuler3D_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    hadwigerEuler3D ({p} : Set (EuclideanSpace ℝ (Fin 3))) = 1 :=
  hadwigerEuler3D_of_isCompact_convex_nonempty isCompact_singleton (convex_singleton p)
    (Set.singleton_nonempty p)

/-- Every closed ball of radius `r ≥ 0` in `ℝ³` has `hadwigerEuler3D = 1`. -/
theorem hadwigerEuler3D_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    hadwigerEuler3D (Metric.closedBall x r) = 1 :=
  hadwigerEuler3D_of_isCompact_convex_nonempty (isCompact_closedBall x r) (convex_closedBall x r)
    (Metric.nonempty_closedBall.mpr hr)

/-- Exact indexed Nerve / inclusion--exclusion formula for `hadwigerEuler3D`. -/
theorem hadwigerEuler3D_biUnion_eq_nerve {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    hadwigerEuler3D (⋃ i ∈ s, F i) = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ i ∈ I, F i) := by
  rw [hadwigerEuler3D_def, funext (sliceEuler3D_biUnion_eq_sum s F hF), leftJumpSum_finset_sum]
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_3d hF hI
    rw [leftJumpSum_smul _ (hasFiniteLeftJumps_sliceEuler3D_of_isCompact_convex hc hcv)]
    exact congrArg _ (hadwigerEuler3D_of_isCompact_convex hc hcv)
  · intro I hI
    obtain ⟨hc, hcv⟩ := biInter_isCompact_convex_3d hF hI
    exact (hasFiniteLeftJumps_sliceEuler3D_of_isCompact_convex hc hcv).smul _

/-- Exact unindexed Nerve / inclusion--exclusion formula for `hadwigerEuler3D`. -/
theorem hadwigerEuler3D_sUnion_eq_nerve (s : Finset (Set (EuclideanSpace ℝ (Fin 3))))
    (hs : ∀ C ∈ s, IsCompact C ∧ Convex ℝ C) :
    hadwigerEuler3D (⋃ C ∈ s, C) = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ C ∈ I, C) :=
  hadwigerEuler3D_biUnion_eq_nerve s id hs

/-- Valuation additivity of `hadwigerEuler3D` on `IsConvexRing`. -/
theorem hadwigerEuler3D_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    hadwigerEuler3D (A ∪ B) + hadwigerEuler3D (A ∩ B) =
      hadwigerEuler3D A + hadwigerEuler3D B := by
  simp only [hadwigerEuler3D_def]
  rw [← leftJumpSum_add (hasFiniteLeftJumps_sliceEuler3D (hA.union hB))
        (hasFiniteLeftJumps_sliceEuler3D (hA.inter hB)),
      ← leftJumpSum_add (hasFiniteLeftJumps_sliceEuler3D hA)
        (hasFiniteLeftJumps_sliceEuler3D hB)]
  exact congrArg leftJumpSum (funext fun t ↦
    hadwigerEuler_union_add_inter (isConvexRing2D_slice3D hA t)
      (isConvexRing2D_slice3D hB t))

/-- Disjoint additivity of `hadwigerEuler3D` on `IsConvexRing`. -/
theorem hadwigerEuler3D_union_of_disjoint {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) (hd : Disjoint A B) :
    hadwigerEuler3D (A ∪ B) = hadwigerEuler3D A + hadwigerEuler3D B := by
  have h := hadwigerEuler3D_union_add_inter hA hB
  rw [hd.inter_eq, hadwigerEuler3D_empty, add_zero] at h
  exact h

/-- Unconditional translation invariance of `hadwigerEuler3D`. -/
@[simp, grind =]
theorem hadwigerEuler3D_vadd (v : EuclideanSpace ℝ (Fin 3))
    (K : Set (EuclideanSpace ℝ (Fin 3))) :
    hadwigerEuler3D (v +ᵥ K) = hadwigerEuler3D K := by
  rw [hadwigerEuler3D_def, hadwigerEuler3D_def,
    show sliceEuler3D (v +ᵥ K) = fun t ↦ sliceEuler3D K (t - v 0) from
      funext fun t ↦ by
        rw [sliceEuler3D_def, slice3D_vadd, hadwigerEuler_vadd, ← sliceEuler3D_def],
    leftJumpSum_translate]

/-- Rigid-motion invariance of `hadwigerEuler3D` under affine isometric equivalences. -/
theorem hadwigerEuler3D_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    hadwigerEuler3D (e '' K) = hadwigerEuler3D K := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [Set.image_iUnion₂, hadwigerEuler3D_biUnion_eq_nerve s (fun C ↦ e '' C)
      (fun C hC ↦ ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩),
    hadwigerEuler3D_sUnion_eq_nerve s hs]
  refine Finset.sum_congr rfl fun I _ ↦ congrArg _ (nonemptyIndicator_congr ?_)
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, Set.mem_iInter₂.mpr fun C hC ↦ by
      rcases Set.mem_iInter₂.mp hx C hC with ⟨y, hy, hyx⟩; simpa [← hyx] using hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, Set.mem_iInter₂.mpr fun C hC ↦ ⟨x, Set.mem_iInter₂.mp hx C hC, rfl⟩⟩⟩

/-- Orthogonal invariance of `hadwigerEuler3D` under linear isometric equivalences. -/
theorem hadwigerEuler3D_image_linearIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    hadwigerEuler3D (e '' K) = hadwigerEuler3D K :=
  hadwigerEuler3D_image_affineIsometryEquiv hK e.toAffineIsometryEquiv

end HadwigerEuler3D

/-! ### Section 5: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Non-vacuity witness: the closed unit ball in `ℝ³` has `hadwigerEuler3D = 1`. -/
theorem hadwigerEuler3D_unitBall :
    hadwigerEuler3D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 :=
  hadwigerEuler3D_closedBall 0 zero_le_one

/-- Non-vacuity witness: two disjoint closed unit balls in `ℝ³` have `hadwigerEuler3D = 2`. -/
theorem hadwigerEuler3D_two_disjoint_balls :
    hadwigerEuler3D
      (Metric.closedBall (spatialPt 0 0 0) 1 ∪ Metric.closedBall (spatialPt 4 0 0) 1) = 2 := by
  have hdisj : Disjoint (Metric.closedBall (spatialPt 0 0 0) 1)
      (Metric.closedBall (spatialPt 4 0 0) 1) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      have hd : dist (spatialPt 0 0 0) (spatialPt 4 0 0) ≤ 2 := by
        calc dist (spatialPt 0 0 0) (spatialPt 4 0 0)
            ≤ dist (spatialPt 0 0 0) p + dist p (spatialPt 4 0 0) := dist_triangle _ _ _
          _ ≤ 1 + 1 := add_le_add (by simpa [dist_comm] using h1) h2
          _ = 2 := by norm_num
      have h4 : dist (spatialPt 0 0 0) (spatialPt 4 0 0) = 4 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [Real.dist_eq]
      linarith
  rw [hadwigerEuler3D_union_of_disjoint (isConvexRing_closedBall _ _)
      (isConvexRing_closedBall _ _) hdisj,
    hadwigerEuler3D_closedBall _ zero_le_one, hadwigerEuler3D_closedBall _ zero_le_one]
  norm_num

/-- Negative witness: the open unit ball in `ℝ³` is not closed, hence not in `IsConvexRing`. -/
theorem not_isConvexRing_ball_fin_three :
    ¬IsConvexRing (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have hmem : spatialPt 1 0 0 ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (1 : ℝ) ≠ 0)]
    simp [Metric.mem_closedBall, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [h.isClosed.closure_eq] at hmem
  simp [Metric.mem_ball, EuclideanSpace.norm_eq, Fin.sum_univ_three] at hmem

end Witnesses

end IntegralGeometry
