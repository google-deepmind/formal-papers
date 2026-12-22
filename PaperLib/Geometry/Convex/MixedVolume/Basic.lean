module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.Polar
import PaperLib.Geometry.Convex.RegularPolytope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Minkowski Mixed Volumes: Polarization, Continuity, and Polytope Pyramid Formula

Foundational infrastructure for Minkowski mixed volumes on `EuclideanSpace ℝ (Fin n)`:
polarization definition (`Convex.mixedVolume`, `Convex.mixedVolumePair`, `Convex.facetShadow`),
elementary invariances (dimension `0` and `1`, permutation symmetry, translation, linear maps,
linear isometries, reflection, uniform scaling), Hausdorff continuity of `volume.real` and
`Convex.mixedVolume`, polytope approximation and H-representation, facet shadow algebra, the
polytope pyramid volume formula (`Convex.volumeReal_eq_sum_innerSupportFun_mul_facetShadow`), and
the directional upper bound on polytope volume variation.

## Main declarations

- `Convex.mixedVolume`, `Convex.mixedVolumePair`, `Convex.facetShadow`
- `Convex.mixedVolume_fin_zero`, `Convex.mixedVolume_fin_one`, `Convex.mixedVolume_comp_equiv`,
  `Convex.mixedVolumePair_comm`, `Convex.mixedVolume_vadd`, `Convex.mixedVolume_image_linearMap`,
  `Convex.mixedVolume_image_linearIsometryEquiv`, `Convex.mixedVolume_neg`,
  `Convex.mixedVolume_smul_const`
- `Convex.continuous_volumeReal_convexBody`, `Convex.continuous_mixedVolume`,
  `Convex.exists_polytope_subset_dist_le`, `Convex.exists_polytope_pair_subset_dist_le`,
  `Convex.polarization_extract_symmetric`
- `Convex.facetShadow_convexBody_add`, `Convex.facetShadow_convexBody_smul`,
  `Convex.facetShadow_convexBody_finset_sum`,
  `Convex.volumeReal_eq_sum_innerSupportFun_mul_facetShadow`, `Convex.volumeReal_add_smul_upper`
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Core definitions and elementary invariances -/

/-- The Minkowski mixed volume of an `n`-tuple of subsets of `EuclideanSpace ℝ (Fin n)`,
defined by polarization of `volume.real`. -/
noncomputable def mixedVolume {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ *
    ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * volume.real (∑ i ∈ I, K i)

/-- Definitional unfolding of `Convex.mixedVolume`. -/
theorem mixedVolume_def {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume K = (Nat.factorial n : ℝ)⁻¹ *
      ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * volume.real (∑ i ∈ I, K i) := (rfl)

/-- The binary mixed volume $V(K[k], L[n - k])$ placing `K` in the first `k` slots and `L` in
the remaining slots. -/
noncomputable def mixedVolumePair {n : ℕ} (k : ℕ)
    (K L : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  mixedVolume (fun i : Fin n ↦ if (i : ℕ) < k then K else L)

/-- Definitional unfolding of `Convex.mixedVolumePair`. -/
theorem mixedVolumePair_def {n : ℕ} (k : ℕ) (K L : Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolumePair k K L =
      mixedVolume (fun i : Fin n ↦ if (i : ℕ) < k then K else L) := (rfl)

/-- The orthogonal projection onto `(ℝ ∙ u)ᗮ` of the supporting face of `S` in direction `u`. -/
def facetShadow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (S : Set E) : Set (ℝ ∙ u)ᗮ :=
  {y : (ℝ ∙ u)ᗮ | ∃ t : ℝ, (y : E) + t • u ∈ S ∧ ∀ z ∈ S, ⟪z, u⟫ ≤ t}

/-- Definitional unfolding of `Convex.facetShadow`. -/
theorem facetShadow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (S : Set E) :
    facetShadow u S = {y : (ℝ ∙ u)ᗮ | ∃ t : ℝ, (y : E) + t • u ∈ S ∧ ∀ z ∈ S, ⟪z, u⟫ ≤ t} :=
  (rfl)

/-- Membership characterization for `Convex.facetShadow`. -/
@[simp, grind =]
theorem mem_facetShadow_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {S : Set E} {y : (ℝ ∙ u)ᗮ} :
    y ∈ facetShadow u S ↔ ∃ t : ℝ, (y : E) + t • u ∈ S ∧ ∀ z ∈ S, ⟪z, u⟫ ≤ t := Iff.rfl

private lemma finset_sum_vadd_set {ι E : Type*} [AddCommGroup E] (I : Finset ι)
    (v : ι → E) (K : ι → Set E) :
    ∑ i ∈ I, (v i +ᵥ K i) = (∑ i ∈ I, v i) +ᵥ (∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, vadd_add_vadd_comm]

private lemma finset_sum_image_linearMap {ι E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (I : Finset ι) (T : E →ₗ[ℝ] F) (K : ι → Set E) :
    ∑ i ∈ I, (T '' K i) = T '' (∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; change ({0} : Set F) = T '' ({0} : Set E); simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; ext y
    simp only [Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨x₁ + x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, map_add T x₁ x₂⟩
    · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨T x₁, ⟨x₁, hx₁, rfl⟩, T x₂, ⟨x₂, hx₂, rfl⟩, (map_add T x₁ x₂).symm⟩

/-- In dimension `0`, the mixed volume of any `0`-tuple is `1`. -/
@[simp]
theorem mixedVolume_fin_zero (K : Fin 0 → Set (EuclideanSpace ℝ (Fin 0))) :
    mixedVolume K = 1 := by
  rw [mixedVolume_def]
  have hvol : volume.real ({0} : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [show ({0} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ from
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0, Measure.real]
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 0)).measure_preimage_equiv (Set.univ : Set (Fin 0 → ℝ))
    have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1; simp
    simpa [hpi] using congrArg ENNReal.toReal h1
  have hsum : (∑ I : Finset (Fin 0), (-1 : ℝ) ^ (0 - I.card) * volume.real (∑ i ∈ I, K i)) =
      volume.real ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
    · simp only [Finset.card_empty, tsub_self, pow_zero, one_mul, Finset.sum_empty]; rfl
    · exact fun b _ hb ↦ absurd (Subsingleton.elim b ∅) hb
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hsum, hvol]; simp

/-- In dimension `1`, the mixed volume of a `1`-tuple equals the volume of its unique entry. -/
@[simp]
theorem mixedVolume_fin_one (K : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))) :
    mixedVolume K = volume.real (K 0) := by
  rw [mixedVolume_def, show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
    Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
  have hzero : volume.real (0 : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    change volume.real ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0; simp [Measure.real]
  simp [hzero]

/-- `Convex.mixedVolume` is invariant under permuting its arguments. -/
theorem mixedVolume_comp_equiv {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (e : Equiv.Perm (Fin n)) :
    mixedVolume (K ∘ e) = mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun I ↦ ?_
  simp [Equiv.finsetCongr_apply, Finset.sum_map]

/-- Binary mixed volumes satisfy $V(K[k], L[n - k]) = V(L[n - k], K[k])$ for `k ≤ n`. -/
theorem mixedVolumePair_comm {n k : ℕ} (hk : k ≤ n)
    (K L : Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolumePair k K L = mixedVolumePair (n - k) L K := by
  rw [mixedVolumePair_def, mixedVolumePair_def, ← mixedVolume_comp_equiv _ Fin.revPerm]
  congr 1; ext i; simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  by_cases h : (i : ℕ) < n - k
  · simp [h, show ¬ n - ((i : ℕ) + 1) < k by omega]
  · simp [h, show n - ((i : ℕ) + 1) < k by omega]

/-- `Convex.mixedVolume` is invariant under translating each argument independently. -/
theorem mixedVolume_vadd {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ v i +ᵥ K i) = mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [finset_sum_vadd_set, Measure.real, measure_vadd, ← Measure.real]

/-- Applying a linear map `T` to every argument scales `Convex.mixedVolume` by `|T.det|`. -/
theorem mixedVolume_image_linearMap {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ T '' K i) = |LinearMap.det T| * mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def, ← mul_assoc, mul_comm |LinearMap.det T|, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [finset_sum_image_linearMap I T K, Measure.real, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]; ring

/-- `Convex.mixedVolume` is invariant under linear isometry equivalences. -/
theorem mixedVolume_image_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ U '' K i) = mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsum : ∑ i ∈ I, (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' K i =
      (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' (∑ i ∈ I, K i) :=
    finset_sum_image_linearMap I U.toLinearEquiv.toLinearMap K
  have hpre : (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' (∑ i ∈ I, K i) =
      U.symm.toHomeomorph.toMeasurableEquiv ⁻¹' (∑ i ∈ I, K i) :=
    U.toEquiv.image_eq_preimage_symm _
  rw [hsum, Measure.real, hpre,
    U.symm.measurePreserving.measure_preimage_equiv (∑ i ∈ I, K i), ← Measure.real]

/-- `Convex.mixedVolume` is invariant under simultaneous reflection `K i ↦ -K i`. -/
theorem mixedVolume_neg {n : ℕ} (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ -K i) = mixedVolume K := by
  simpa [Set.mem_neg, show ∀ i, ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) ''
    K i) = -K i from fun i ↦ by ext; simp [Set.mem_neg]] using
    mixedVolume_image_linearIsometryEquiv
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) K

/-- Uniform nonnegative scaling multiplies `Convex.mixedVolume` by `r ^ n`. -/
theorem mixedVolume_smul_const {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (K : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ r • K i) = r ^ n * mixedVolume K := by
  have h := mixedVolume_image_linearMap (r • LinearMap.id :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) K
  have himg : ∀ i, ((r • LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) '' K i) = r • K i := fun i ↦ by ext; simp [Set.mem_smul_set]
  have hdet : |LinearMap.det (r • LinearMap.id :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = r ^ n := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hr n)]
  simpa [himg, hdet, abs_of_nonneg hr] using h

/-! ### Hausdorff continuity of volume and mixed volume -/

private lemma coe_finset_sum_convexBody {ι E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] (I : Finset ι) (K : ι → ConvexBody E) :
    ((∑ i ∈ I, K i : ConvexBody E) : Set E) = ∑ i ∈ I, (K i : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ConvexBody.coe_add, ih]

private lemma volumeReal_convexBody_upper_semicontinuous {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ConvexBody (EuclideanSpace ℝ (Fin n)), dist L K < δ →
      volume.real (L : Set (EuclideanSpace ℝ (Fin n))) <
        volume.real (K : Set (EuclideanSpace ℝ (Fin n))) + ε := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : ℕ → Set E := fun m ↦ {x : E | infDist x (K : Set E) ≤ ((m : ℝ) + 1)⁻¹}
  have hA_meas : ∀ m, NullMeasurableSet (A m) volume := fun m ↦
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet.nullMeasurableSet
  have hA_anti : Antitone A := fun m₁ m₂ hm x hx ↦
    hx.trans (inv_anti₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hm 1))
  have hA0_ne_top : volume (A 0) ≠ ∞ := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp K.isCompact.isBounded
    have hsub : A 0 ⊆ Metric.closedBall (0 : E) (max R 0 + 2) := fun x hx ↦ by
      simp only [A, mem_ofPred_eq, Nat.cast_zero, zero_add, inv_one] at hx
      obtain ⟨y, hyK, hy⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
      have hyR : ‖y‖ ≤ max R 0 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hR hyK).trans (le_max_left R 0)
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
      linarith [show ‖x - y‖ ≤ 1 by rwa [← dist_eq_norm, ← hy]]
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hiInter : (⋂ m : ℕ, A m) = (K : Set E) := by
    ext x; simp only [mem_iInter, A, mem_ofPred_eq]
    refine ⟨fun hx ↦ (K.isCompact.isClosed.mem_iff_infDist_zero K.nonempty).mpr <|
      le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) infDist_nonneg,
      fun hx m ↦ by rw [infDist_zero_of_mem hx]; positivity⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr; rw [one_div] at hm; linarith [hx m]
  have htend : Tendsto (fun m ↦ volume.real (A m)) atTop (𝓝 (volume.real (K : Set E))) := by
    have ht := tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, hA0_ne_top⟩
    rw [hiInter] at ht
    exact (ENNReal.continuousAt_toReal K.isCompact.measure_lt_top.ne).tendsto.comp ht
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨((m : ℝ) + 1)⁻¹, by positivity, fun L hLK ↦ ?_⟩
  have hle : volume.real (L : Set E) ≤ volume.real (A m) := measureReal_mono (fun x hx ↦
    (infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded
      L.nonempty K.nonempty L.isCompact.isBounded K.isCompact.isBounded)).trans hLK.le)
    ((measure_mono (hA_anti (Nat.zero_le m))).trans_lt hA0_ne_top.lt_top).ne
  linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hm m le_rfl)).2]

private lemma volumeReal_convexBody_lower_semicontinuous {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ConvexBody (EuclideanSpace ℝ (Fin n)), dist L K < δ →
      volume.real (K : Set (EuclideanSpace ℝ (Fin n))) - ε <
        volume.real (L : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  by_cases hint : (interior (K : Set E)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hcb : Metric.closedBall x₀ (r / 2) ⊆ (K : Set E) :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hr2 : 0 < r / 2 := half_pos hr
    have htend : Tendsto (fun t : ℝ ↦ t ^ n * volume.real (K : Set E)) (𝓝 1)
        (𝓝 (volume.real (K : Set E))) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ n * volume.real (K : Set E)) :=
        (continuous_pow n).mul continuous_const
      simpa using hc.tendsto 1
    obtain ⟨η, hη, hη_lt⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    let t : ℝ := max (1 / 2) (1 - η / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt_one : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_vol : volume.real (K : Set E) - ε < t ^ n * volume.real (K : Set E) := by
      have hdist_t : dist t 1 < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_one), neg_sub]
        linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2)]
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hη_lt hdist_t)).1]
    refine ⟨(1 - t) * (r / 2), mul_pos (sub_pos.mpr ht_lt_one) hr2, fun L hLK ↦ ?_⟩
    let K' : ConvexBody E := ConvexBody.singleton (-x₀) + K
    let L' : ConvexBody E := ConvexBody.singleton (-x₀) + L
    have htr : ∀ A : ConvexBody E, ((ConvexBody.singleton (-x₀) + A : ConvexBody E) : Set E) =
        (-x₀) +ᵥ (A : Set E) := fun A ↦ by
      ext x; simp only [ConvexBody.coe_add, ConvexBody.coe_singleton, Set.mem_add,
        Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨_, rfl, y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨-x₀, rfl, y, hy, h⟩⟩
    have hball' : ConvexBody.closedBall (0 : E) _ hr2.le ≤ K' := fun x hx ↦ by
      rw [ConvexBody.mem_closedBall, dist_zero_right] at hx
      change x ∈ (K' : Set E); rw [ConvexBody.coe_add, ConvexBody.coe_singleton]
      exact ⟨-x₀, rfl, x₀ + x, hcb (by simpa [Metric.mem_closedBall, dist_eq_norm]), by abel_nf⟩
    have hdist' : dist L' K' < (1 - t) * (r / 2) := by
      simpa [K', L', ConvexBody.dist_singleton_add] using hLK
    have hsub_t : (t • K' : ConvexBody E) ≤ L' := by
      rw [ConvexBody.le_iff_forall_supportFun_le]; intro f
      rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg ht_pos.le]
      by_cases hf : f = 0
      · simp [hf, ConvexBody.supportFun_zero_right]
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
        let g : StrongDual ℝ E := ‖f‖⁻¹ • f
        have hgn : ‖g‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le), inv_mul_cancel₀ hfn.ne']
        have hK'g : r / 2 ≤ K'.supportFun g := by
          have h1 := (ConvexBody.le_iff_forall_supportFun_le.mp hball') g
          rwa [ConvexBody.supportFun_closedBall 0 hr2.le g, map_zero, zero_add, hgn, mul_one] at h1
        have hdiff : |L'.supportFun g - K'.supportFun g| ≤ dist L' K' := by
          have h1 := BoundedContinuousFunction.norm_coe_le_norm
            (ConvexBody.radstromEmbedding L' - ConvexBody.radstromEmbedding K')
            ⟨g, by simp [Metric.mem_closedBall, hgn]⟩
          rwa [← dist_eq_norm, ConvexBody.isometry_radstromEmbedding.dist_eq,
            FunLike.coe_sub, Pi.sub_apply, ConvexBody.radstromEmbedding_apply,
            ConvexBody.radstromEmbedding_apply, Real.norm_eq_abs] at h1
        have htg : t * K'.supportFun g ≤ L'.supportFun g := by
          have hle2 := mul_le_mul_of_nonneg_left hK'g (sub_nonneg.mpr ht_lt_one.le)
          linarith [(abs_le.mp hdiff).1, hdist']
        rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne'],
          ConvexBody.supportFun_smul_of_nonneg K' g hfn.le,
          ConvexBody.supportFun_smul_of_nonneg L' g hfn.le]; nlinarith
    have hvol_le : t ^ n * volume.real (K : Set E) ≤ volume.real (L : Set E) := by
      have h1 := measureReal_mono (μ := volume)
        (fun x hx ↦ hsub_t (by rwa [← SetLike.mem_coe, ConvexBody.coe_smul]))
        (L'.isCompact.measure_lt_top (μ := volume)).ne
      rwa [Measure.real, Measure.addHaar_smul_of_nonneg volume ht_pos.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ht_pos.le n), ← Measure.real,
        htr K, htr L, Measure.real, Measure.real, measure_vadd, measure_vadd] at h1
    exact ht_vol.trans_le hvol_le
  · have hzero : volume.real (K : Set E) = 0 := by
      rw [Measure.real, K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hint), ENNReal.toReal_zero]
    exact ⟨1, zero_lt_one, fun L _ ↦ by
      linarith [measureReal_nonneg (μ := volume) (s := (L : Set E))]⟩

/-- Volume is continuous on `ConvexBody (EuclideanSpace ℝ (Fin n))` with respect to the Hausdorff
metric. -/
theorem continuous_volumeReal_convexBody {n : ℕ} :
    Continuous (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [continuous_iff_continuousAt]; intro K; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hup⟩ := volumeReal_convexBody_upper_semicontinuous K hε
  obtain ⟨δ₂, hδ₂, hlo⟩ := volumeReal_convexBody_lower_semicontinuous K hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun L hL ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlo L (lt_of_lt_of_le hL (min_le_right _ _))],
    by linarith [hup L (lt_of_lt_of_le hL (min_le_left _ _))]⟩

private lemma continuous_finset_sum_of_continuous {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `Convex.mixedVolume` is jointly continuous on `Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))`
with respect to the Hausdorff metric. -/
theorem continuous_mixedVolume {n : ℕ} :
    Continuous (fun K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hfun : (fun K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n))))) =
      fun K ↦ (Nat.factorial n : ℝ)⁻¹ * ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
        volume.real ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) := by
    ext K; rw [mixedVolume_def]; congr 1
    exact Finset.sum_congr rfl fun I _ ↦ by rw [coe_finset_sum_convexBody]
  rw [hfun]
  exact continuous_const.mul (continuous_finset_sum_of_continuous _ _ fun I _ ↦
    continuous_const.mul (continuous_volumeReal_convexBody.comp
      (continuous_finset_sum_of_continuous I (fun (i : Fin n) (K : Fin n → _) ↦ K i)
        fun i _ ↦ continuous_apply i)))

/-- Every convex body in `EuclideanSpace ℝ (Fin n)` admits an inscribed polytope within Hausdorff
distance `ε`. -/
theorem exists_polytope_subset_dist_le {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody (EuclideanSpace ℝ (Fin n)),
      IsPolytope (P : Set (EuclideanSpace ℝ (Fin n))) ∧
      (P : Set (EuclideanSpace ℝ (Fin n))) ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      dist P K ≤ ε := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨S, hScov⟩ := K.isCompact.elim_finite_subcover
    (fun x : (K : Set E) ↦ Metric.ball (x : E) ε) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  let S' : Finset E := insert x₀ (S.image Subtype.val)
  have hS'_sub : (S' : Set E) ⊆ (K : Set E) := fun x hx ↦ by
    simp only [S', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with rfl | ⟨y, _, rfl⟩
    · exact hx₀
    · exact y.property
  let P : ConvexBody E := ⟨convexHull ℝ (S' : Set E), convex_convexHull ℝ _,
    S'.finite_toSet.isCompact_convexHull ℝ,
    (Finset.coe_nonempty.mpr (Finset.insert_nonempty _ _)).convexHull⟩
  have hPK : (P : Set E) ⊆ (K : Set E) := convexHull_min hS'_sub K.convex
  refine ⟨P, ⟨S', rfl⟩, hPK, Metric.hausdorffDist_le_of_mem_dist hε.le
    (fun x hxP ↦ ⟨x, hPK hxP, by simp [hε.le]⟩) fun y hyK ↦ ?_⟩
  obtain ⟨s, hsS, hys⟩ := Set.mem_iUnion₂.mp (hScov hyK)
  exact ⟨(s : E), subset_convexHull ℝ (S' : Set E) (by simp [S', hsS]), (Metric.mem_ball.mp hys).le⟩

/-- Any ordered pair of convex bodies `K ≤ L` admits an ordered pair of polytopes `P ≤ Q`
approximating `K` and `L` within Hausdorff distance `ε`. -/
theorem exists_polytope_pair_subset_dist_le {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hKL : K ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : ConvexBody (EuclideanSpace ℝ (Fin n)),
      IsPolytope (P : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsPolytope (Q : Set (EuclideanSpace ℝ (Fin n))) ∧ P ≤ Q ∧
      dist P K ≤ ε ∧ dist Q L ≤ ε := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨P, ⟨SP, hSP⟩, hPK, hPK_dist⟩ := exists_polytope_subset_dist_le K hε
  obtain ⟨Q₀, ⟨SQ, hSQ⟩, hQL, hQL_dist⟩ := exists_polytope_subset_dist_le L hε
  let S : Finset E := SP ∪ SQ
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at h
    have := Q₀.nonempty; rw [← hSQ, h.2] at this; simp at this
  have hS_sub : (S : Set E) ⊆ (L : Set E) := fun x hx ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact hKL (hPK (hSP ▸ subset_convexHull ℝ (SP : Set E) hx))
    · exact hQL (hSQ ▸ subset_convexHull ℝ (SQ : Set E) hx)
  let Q : ConvexBody E := ⟨convexHull ℝ (S : Set E), convex_convexHull ℝ _,
    S.finite_toSet.isCompact_convexHull ℝ, (Finset.coe_nonempty.mpr hS_ne).convexHull⟩
  have hQL' : (Q : Set E) ⊆ (L : Set E) := convexHull_min hS_sub L.convex
  refine ⟨P, Q, ⟨SP, hSP⟩, ⟨S, rfl⟩,
    show (P : Set E) ⊆ (Q : Set E) from hSP ▸ convexHull_mono (by simp [S]), hPK_dist,
    Metric.hausdorffDist_le_of_mem_dist hε.le
      (fun x hxQ ↦ ⟨x, hQL' hxQ, by simp [hε.le]⟩) fun y hyL ↦ ?_⟩
  have hle : infDist y (Q : Set E) ≤ ε :=
    (infDist_le_infDist_of_subset (hSQ ▸ convexHull_mono (by simp [S])) Q₀.nonempty).trans <|
    (infDist_le_hausdorffDist_of_mem hyL (hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty
      Q₀.nonempty L.isCompact.isBounded Q₀.isCompact.isBounded)).trans
      (by rw [Metric.hausdorffDist_comm]; exact hQL_dist)
  obtain ⟨x, hxQ, hxy⟩ := Q.isCompact.exists_infDist_eq_dist Q.nonempty y
  exact ⟨x, hxQ, hxy ▸ hle⟩

/-! ### Polarization combinatorics -/

private lemma sum_filter_subset_neg_one_pow {n : ℕ} (S : Finset (Fin n)) :
    (∑ I : Finset (Fin n) with S ⊆ I, (-1 : ℝ) ^ (n - I.card)) =
      if S = Finset.univ then 1 else 0 := by
  classical
  by_cases hS : S = Finset.univ
  · subst hS
    simp only [ite_true]
    have hfilt : (Finset.univ.filter fun I : Finset (Fin n) ↦ Finset.univ ⊆ I) = {Finset.univ} := by
      ext I; simp [Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton]; simp
  · simp only [hS, ite_false]
    let T : Finset (Fin n) := Finset.univ \ S
    have hT_ne : T.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hT; apply hS; ext i
      simp only [Finset.mem_univ, iff_true]; by_contra hi
      exact Finset.notMem_empty i (hT ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
    have hbij : (∑ I : Finset (Fin n) with S ⊆ I, (-1 : ℝ) ^ (n - I.card)) =
        ∑ J ∈ T.powerset, (-1 : ℝ) ^ (T.card - J.card) := by
      refine Finset.sum_bij (fun I _ ↦ I \ S)
        (fun I _ ↦ Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
        (fun I₁ hI₁ I₂ hI₂ heq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₁).2,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI₂).2, heq])
        (fun J hJ ↦ ⟨S ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left
            (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hJ))⟩)
        fun I hI ↦ ?_
      have hSI : S ⊆ I := (Finset.mem_filter.mp hI).2
      have hcardT : T.card = n - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have hcardJ : (I \ S).card = I.card - S.card := Finset.card_sdiff_of_subset hSI
      have hle1 : S.card ≤ I.card := Finset.card_le_card hSI
      have hle2 : I.card ≤ n := by simpa using Finset.card_le_univ I
      congr 1; omega
    rw [hbij]
    have hpow := Finset.sum_powerset_apply_card (x := T) (f := fun k ↦ (-1 : ℝ) ^ (T.card - k))
    have hbin : (∑ k ∈ Finset.range (T.card + 1), (T.card.choose k : ℝ) * (-1 : ℝ) ^ (T.card - k)) =
        ((1 : ℝ) + (-1 : ℝ)) ^ T.card := by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_eq : (∑ J ∈ T.powerset, (-1 : ℝ) ^ (T.card - J.card)) =
        ∑ k ∈ Finset.range (T.card + 1), (T.card.choose k : ℝ) * (-1 : ℝ) ^ (T.card - k) := by
      simpa [nsmul_eq_mul, mul_comm] using hpow
    rw [hsum_eq, hbin]; simp [hT_ne.card_pos.ne']

/-- Polarization recovers a symmetric `n`-ary functional `Φ` from its subset-sum evaluations. -/
theorem polarization_extract_symmetric {n : ℕ} {α : Type*}
    (Φ : (Fin n → α) → ℝ) (hΦ_symm : ∀ (K : Fin n → α) (e : Equiv.Perm (Fin n)), Φ (K ∘ e) = Φ K)
    (F : Finset (Fin n) → ℝ) (K : Fin n → α)
    (hF : ∀ I : Finset (Fin n),
      F I = ∑ f : Fin n → Fin n, (∏ a : Fin n, if f a ∈ I then (1 : ℝ) else 0) * Φ (K ∘ f)) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * F I = Φ K := by
  classical
  have hprod : ∀ (I : Finset (Fin n)) (f : Fin n → Fin n),
      (∏ a : Fin n, if f a ∈ I then (1 : ℝ) else 0) =
        if Finset.univ.image f ⊆ I then (1 : ℝ) else 0 := fun I f ↦ by
    by_cases hsub : Finset.univ.image f ⊆ I
    · simp only [hsub, ite_true]
      exact Finset.prod_eq_one fun a _ ↦ by
        simp [hsub (Finset.mem_image_of_mem f (Finset.mem_univ a))]
    · simp only [hsub, ite_false]
      rw [Finset.subset_iff] at hsub; push Not at hsub
      obtain ⟨b, hb, hbI⟩ := hsub; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hbI])
  have hsum : (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) * F I) =
      ∑ f : Fin n → Fin n, (if Finset.univ.image f = Finset.univ then Φ (K ∘ f) else 0) := by
    simp_rw [hF, hprod, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsplit : (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n - I.card) *
        ((if Finset.univ.image f ⊆ I then (1 : ℝ) else 0) * Φ (K ∘ f))) =
        (∑ I : Finset (Fin n) with Finset.univ.image f ⊆ I,
          (-1 : ℝ) ^ (n - I.card)) * Φ (K ∘ f) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun I _ ↦ by by_cases h : Finset.univ.image f ⊆ I <;> simp [h]
    rw [hsplit, sum_filter_subset_neg_one_pow]
    by_cases h : Finset.univ.image f = Finset.univ <;> simp [h]
  rw [hsum, ← Finset.sum_filter]
  have hbij_sum : (∑ f ∈ Finset.univ.filter
      (fun f : Fin n → Fin n ↦ Finset.univ.image f = Finset.univ), Φ (K ∘ f)) =
      ∑ e : Equiv.Perm (Fin n), Φ (K ∘ e) :=
    (Finset.sum_bij (fun (e : Equiv.Perm (Fin n)) _ ↦ (e : Fin n → Fin n))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.symm b, e.apply_symm_apply b⟩⟩)
      (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
      (fun f hf ↦ by
        have hsurj : Function.Surjective f := fun b ↦ by
          have hm := (Finset.mem_filter.mp hf).2.symm ▸ Finset.mem_univ b
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
          exact ⟨a, ha⟩
        exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
          Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl).symm
  rw [hbij_sum]
  simp_rw [hΦ_symm K]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-! ### Supporting faces, H-representation, pyramid volume, and first variation -/

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E))
    {u : E} (hu : u ≠ 0) : 0 < K.innerSupportFun u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : ((r / 2) / ‖u‖) • u ∈ (K : Set E) := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]; linarith
  have hle := K.inner_le_innerSupportFun u hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq, mul_div_assoc,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hu)] at hle
  exact (mul_pos (half_pos hr) (norm_pos_iff.mpr hu)).trans_le hle

private lemma innerSupportFun_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  simp only [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]

private lemma innerSupportFun_smul_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  simp only [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hc]

private lemma innerSupportFun_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (K : ι → ConvexBody E) (u : E) :
    (∑ i ∈ s, K i).innerSupportFun u = ∑ i ∈ s, (K i).innerSupportFun u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerSupportFun_add, ih]

private lemma inner_orthogonal_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ) (t : ℝ) : ⟪(y : E) + t • u, u⟫ = t := by
  have hy : ⟪(y : E), u⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [inner_add_left, hy, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
    mul_one]

private lemma orthogonal_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    ((ℝ ∙ u)ᗮ.starProjection x : E) + ⟪x, u⟫ • u = x := by
  have hsub := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal] at hsub
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
  have hx : ((ℝ ∙ u)ᗮ.starProjection x : E) + t • u = x := by rw [ht]; abel
  have ht_eq : t = ⟪x, u⟫ := by
    rw [← hx, inner_orthogonal_add_smul hu ⟨_, Submodule.starProjection_apply_mem _ x⟩ t]
  rwa [← ht_eq]

/-- For a convex body `K` and a unit vector `u`, membership in `facetShadow u K` is equivalent
to `(y : E) + K.innerSupportFun u • u ∈ K`. -/
theorem mem_facetShadow_convexBody_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {u : E} (hu : ‖u‖ = 1) {y : (ℝ ∙ u)ᗮ} :
    y ∈ facetShadow u (K : Set E) ↔ (y : E) + K.innerSupportFun u • u ∈ (K : Set E) := by
  rw [mem_facetShadow_iff]
  refine ⟨fun ⟨t, ht_mem, ht_max⟩ ↦ ?_,
    fun hy ↦ ⟨K.innerSupportFun u, hy, fun z hz ↦ K.inner_le_innerSupportFun u hz⟩⟩
  have ht_eq : t = K.innerSupportFun u := le_antisymm
    (by simpa [inner_orthogonal_add_smul hu y t] using K.inner_le_innerSupportFun u ht_mem)
    (K.innerSupportFun_le_iff.mpr ht_max)
  rwa [← ht_eq]

/-- The facet shadow of a convex body in any unit direction is nonempty. -/
theorem facetShadow_convexBody_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    (facetShadow u (K : Set E)).Nonempty := by
  obtain ⟨x, hxK, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  exact ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩,
    (mem_facetShadow_convexBody_iff hu).mpr (by rw [← hxu, orthogonal_decomp hu x]; exact hxK)⟩

/-- The facet shadow of a convex body in any unit direction is convex. -/
theorem facetShadow_convexBody_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    Convex ℝ (facetShadow u (K : Set E)) := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
  rw [mem_facetShadow_convexBody_iff hu] at hy₁ hy₂ ⊢
  have hcomb : ((a • y₁ + b • y₂ : (ℝ ∙ u)ᗮ) : E) + K.innerSupportFun u • u =
      a • ((y₁ : E) + K.innerSupportFun u • u) + b • ((y₂ : E) + K.innerSupportFun u • u) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_mul, hab, one_mul]
  rw [hcomb]; exact K.convex hy₁ hy₂ ha hb hab

/-- The facet shadow of a convex body in any unit direction is compact. -/
theorem facetShadow_convexBody_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    IsCompact (facetShadow u (K : Set E)) := by
  have heq : facetShadow u (K : Set E) =
      (fun y : (ℝ ∙ u)ᗮ ↦ (y : E) + K.innerSupportFun u • u) ⁻¹' (K : Set E) := by
    ext y; exact mem_facetShadow_convexBody_iff hu
  rw [heq]
  exact (Isometry.of_dist_eq fun _ _ ↦ by
    simp [dist_add_right, Subtype.dist_eq]).isClosedEmbedding.isCompact_preimage K.isCompact

/-- Facet shadows commute with Minkowski addition of convex bodies. -/
theorem facetShadow_convexBody_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K L : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    facetShadow u ((K + L : ConvexBody E) : Set E) =
      facetShadow u (K : Set E) + facetShadow u (L : Set E) := by
  ext y; rw [mem_facetShadow_convexBody_iff hu, Set.mem_add]
  constructor
  · intro hy; rw [ConvexBody.coe_add, Set.mem_add] at hy
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := hy
    have hle1 := K.inner_le_innerSupportFun u hx₁; have hle2 := L.inner_le_innerSupportFun u hx₂
    have hsum_inner : ⟪x₁, u⟫ + ⟪x₂, u⟫ = K.innerSupportFun u + L.innerSupportFun u := by
      rw [← inner_add_left, hsum, inner_orthogonal_add_smul hu y, innerSupportFun_add]
    have hx₁_eq : ((ℝ ∙ u)ᗮ.starProjection x₁ : E) + K.innerSupportFun u • u = x₁ :=
      (by linarith : ⟪x₁, u⟫ = K.innerSupportFun u) ▸ orthogonal_decomp hu x₁
    have hx₂_eq : ((ℝ ∙ u)ᗮ.starProjection x₂ : E) + L.innerSupportFun u • u = x₂ :=
      (by linarith : ⟪x₂, u⟫ = L.innerSupportFun u) ▸ orthogonal_decomp hu x₂
    refine ⟨⟨_, Submodule.starProjection_apply_mem _ x₁⟩,
      (mem_facetShadow_convexBody_iff hu).mpr (hx₁_eq.symm ▸ hx₁),
      ⟨_, Submodule.starProjection_apply_mem _ x₂⟩,
      (mem_facetShadow_convexBody_iff hu).mpr (hx₂_eq.symm ▸ hx₂),
      Subtype.ext (add_right_cancel (b := (K + L).innerSupportFun u • u) <| by
        change ((ℝ ∙ u)ᗮ.starProjection x₁ : E) + (ℝ ∙ u)ᗮ.starProjection x₂ +
          (K + L).innerSupportFun u • u = (y : E) + (K + L).innerSupportFun u • u
        rw [innerSupportFun_add, add_smul, add_add_add_comm, hx₁_eq, hx₂_eq, hsum,
          innerSupportFun_add, add_smul])⟩
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [mem_facetShadow_convexBody_iff hu] at hy₁ hy₂; rw [ConvexBody.coe_add, Set.mem_add]
    exact ⟨(y₁ : E) + K.innerSupportFun u • u, hy₁, (y₂ : E) + L.innerSupportFun u • u, hy₂, by
      rw [Submodule.coe_add, innerSupportFun_add, add_smul]; abel⟩

/-- Facet shadows commute with nonnegative scalar multiplication of convex bodies. -/
theorem facetShadow_convexBody_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E)
    {u : E} (hu : ‖u‖ = 1) :
    facetShadow u ((c • K : ConvexBody E) : Set E) = c • facetShadow u (K : Set E) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · ext y; rw [mem_facetShadow_convexBody_iff hu, innerSupportFun_smul_of_nonneg le_rfl, zero_mul,
      zero_smul, add_zero, ConvexBody.coe_smul, zero_smul_set K.nonempty,
      zero_smul_set (facetShadow_convexBody_nonempty K hu)]
    change (y : E) ∈ ({0} : Set E) ↔ y ∈ ({0} : Set (ℝ ∙ u)ᗮ)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
  · ext y; rw [mem_facetShadow_convexBody_iff hu, innerSupportFun_smul_of_nonneg hc_pos.le,
      ConvexBody.coe_smul, Set.mem_smul_set, Set.mem_smul_set]
    refine ⟨fun ⟨x, hxK, hcx⟩ ↦ ⟨c⁻¹ • y, (mem_facetShadow_convexBody_iff hu).mpr ?_,
      by simp [smul_smul, mul_inv_cancel₀ hc_pos.ne']⟩,
      fun ⟨y₀, hy₀, hy⟩ ↦ ⟨(y₀ : E) + K.innerSupportFun u • u,
        (mem_facetShadow_convexBody_iff hu).mp hy₀, by
          rw [← hy, smul_add, Submodule.coe_smul, smul_smul]⟩⟩
    rwa [show ((c⁻¹ • y : (ℝ ∙ u)ᗮ) : E) + K.innerSupportFun u • u = x from
      smul_right_injective E hc_pos.ne' <| by
        change c • (((c⁻¹ • y : (ℝ ∙ u)ᗮ) : E) + K.innerSupportFun u • u) = c • x
        rw [smul_add, Submodule.coe_smul, smul_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne',
          one_smul, hcx]]

/-- Facet shadows commute with finite Minkowski sums of convex bodies. -/
theorem facetShadow_convexBody_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (K : ι → ConvexBody E)
    {u : E} (hu : ‖u‖ = 1) :
    facetShadow u ((∑ i ∈ s, K i : ConvexBody E) : Set E) =
      ∑ i ∈ s, facetShadow u (K i : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y; rw [Finset.sum_empty, Finset.sum_empty, mem_facetShadow_convexBody_iff hu,
      ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero, zero_smul,
      add_zero]
    change (y : E) ∈ ({0} : Set E) ↔ y ∈ ({0} : Set (ℝ ∙ u)ᗮ)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, facetShadow_convexBody_add _ _ hu, ih]

/-- Every full-dimensional polytope admits a finite set of unit outer normals giving its
half-space representation. -/
theorem exists_unit_finset_hrep_of_polytope {n : ℕ}
    (P : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hP : IsPolytope (P : Set (EuclideanSpace ℝ (Fin n))))
    (hint : (interior (P : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin n)), (∀ u ∈ U, ‖u‖ = 1) ∧
      (P : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ u ∈ U, ⟪x, u⟫ ≤ P.innerSupportFun u} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨S, hS⟩ := hP
  have hV_fin : ((P : Set E).extremePoints ℝ).Finite :=
    S.finite_toSet.subset (hS ▸ extremePoints_convexHull_subset)
  let V : Finset E := hV_fin.toFinset
  have hV_coe : (V : Set E) = (P : Set E).extremePoints ℝ := hV_fin.coe_toFinset
  have hV_ne' : V.Nonempty :=
    Finset.coe_nonempty.mp (hV_coe ▸ P.isCompact.extremePoints_nonempty P.nonempty)
  let c : E := V.centroid ℝ id
  let P' : Set E := (-c) +ᵥ (P : Set E)
  have hP'_poly : IsPolytope P' := by
    rw [show P' = (fun x ↦ x + (-c)) '' (P : Set E) by
      ext; simp only [P', Set.mem_vadd_set, Set.mem_image, vadd_eq_add, add_comm]]
    exact IsPolytope.translate ⟨S, hS⟩ (-c)
  have hP'_full : IsFullDimensional P' := by
    rw [isFullDimensional_iff, eq_top_iff]; intro x _; obtain ⟨y, hy⟩ := hint
    rw [(P.convex.vadd (-c)).interior_nonempty_iff_affineSpan_eq_top.mp
      ⟨(-c) +ᵥ y, by rw [interior_vadd]; exact ⟨y, hy, rfl⟩⟩]; trivial
  have hP'_cent : HasCentroidAtOrigin P' := by
    let V' : Finset E := V.image (fun x ↦ (-c) +ᵥ x)
    have hV'_ne : V'.Nonempty := hV_ne'.image _
    have hV'_ext : (V' : Set E) = P'.extremePoints ℝ := by
      rw [Finset.coe_image, hV_coe]; ext x
      simp only [Set.mem_image, P', mem_extremePoints, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨y, ⟨hyP, hyext⟩, rfl⟩
        refine ⟨⟨y, hyP, rfl⟩,
          fun z₁ ⟨y₁, hy₁, hz₁⟩ z₂ ⟨y₂, hy₂, hz₂⟩ ⟨a, b, ha, hb, hab, hc'⟩ ↦ ?_⟩
        subst hz₁; subst hz₂
        have ⟨h1, h2⟩ := hyext y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, add_left_cancel <| by
          have h := hc'; rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h⟩
        exact ⟨congrArg (-c + ·) h1, congrArg (-c + ·) h2⟩
      · rintro ⟨⟨y, hyP, rfl⟩, hxext⟩
        refine ⟨y, ⟨hyP, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hc'⟩ ↦ ?_⟩, rfl⟩
        have ⟨h1, h2⟩ := hxext (-c + y₁) ⟨y₁, hy₁, rfl⟩ (-c + y₂) ⟨y₂, hy₂, rfl⟩
          ⟨a, b, ha, hb, hab, by rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
            one_smul, hc']⟩
        exact ⟨add_left_cancel h1, add_left_cancel h2⟩
    have hV'_cent : V'.centroid ℝ id = 0 := by
      have hinj : Set.InjOn (fun x : E ↦ (-c) +ᵥ x) (V : Set E) := fun _ _ _ _ h ↦ add_left_cancel h
      have hcardV' : V'.card = V.card := Finset.card_image_of_injOn hinj
      rw [V'.centroid_eq_centerMass hV'_ne,
        Finset.centerMass_eq_of_sum_1 V' id
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ V' hV'_ne),
        Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ h)]
      simp only [Finset.centroidWeights_apply, hcardV', id_eq, vadd_eq_add,
        smul_add, Finset.sum_add_distrib, Finset.sum_const, smul_neg]
      have hc_eq : ∑ x ∈ V, ((V.card : ℝ)⁻¹ • x) = c := by
        simpa only [Finset.centroidWeights_apply, id_eq] using
          (Finset.centerMass_eq_of_sum_1 V id
            (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ V hV_ne')).symm.trans
            (V.centroid_eq_centerMass hV_ne' id).symm
      rw [hc_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hV_ne'.card_pos.ne'), one_smul, neg_add_cancel]
    exact ⟨V', hV'_ne, hV'_ext, hV'_cent⟩
  obtain ⟨⟨W, hW⟩, _, _, _⟩ := isPolytope_oneSidedPolar hP'_poly hP'_full hP'_cent
  have hP'_eq_W : P' = {x : E | ∀ w ∈ W, ⟪x, w⟫ ≤ 1} := by
    rw [← oneSidedPolar_oneSidedPolar_of_polytope_centroid hP'_poly hP'_cent, ← hW,
      InnerProductSpace.oneSidedPolar_convexHull]
    ext x; simp [InnerProductSpace.mem_oneSidedPolar, real_inner_comm]
  let U : Finset E := (W.filter (· ≠ 0)).image (fun w ↦ ‖w‖⁻¹ • w)
  refine ⟨U, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Finset.mem_filter.mp hw).2)]
  · ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hx u _ ↦ P.inner_le_innerSupportFun u hx, fun hx ↦ ?_⟩
    have hx' : (-c) +ᵥ x ∈ P' := by
      rw [hP'_eq_W]; intro w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hsup_le : P.innerSupportFun (‖w‖⁻¹ • w) ≤ ‖w‖⁻¹ + ⟪c, ‖w‖⁻¹ • w⟫ := by
          rw [P.innerSupportFun_le_iff]; intro z hzP
          have hz' : (-c) +ᵥ z ∈ P' := Set.vadd_mem_vadd_set hzP
          have hzw := (hP'_eq_W ▸ hz') w hw
          rw [vadd_eq_add, inner_add_left, inner_neg_left] at hzw
          rw [real_inner_smul_right, real_inner_smul_right]
          linarith [mul_le_mul_of_nonneg_left (by linarith : ⟪z, w⟫ ≤ 1 + ⟪c, w⟫)
            (inv_nonneg.mpr hw_pos.le)]
        have hxu := (hx (‖w‖⁻¹ • w) (Finset.mem_image.mpr
          ⟨w, Finset.mem_filter.mpr ⟨hw, hw0⟩, rfl⟩)).trans hsup_le
        rw [real_inner_smul_right, real_inner_smul_right] at hxu
        have hmul := mul_le_mul_of_nonneg_left hxu hw_pos.le
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, one_mul] at hmul
        rw [vadd_eq_add, inner_add_left, inner_neg_left]; linarith
    obtain ⟨y, hyP, hyx⟩ := Set.mem_vadd_set.mp hx'
    exact (add_left_cancel hyx : y = x) ▸ hyP

/-- **Polytope pyramid volume formula**: if a convex body `P` in `EuclideanSpace ℝ (Fin (n + 1))`
contains `0` in its interior and is cut out by the finite family of unit outer normals `U`, then
its volume is the sum of the volumes of the pyramids from `0` over its facets. -/
theorem volumeReal_eq_sum_innerSupportFun_mul_facetShadow {n : ℕ}
    (P : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (P : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ P.innerSupportFun u}) :
    volume.real (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((n + 1 : ℝ))⁻¹ *
        ∑ u ∈ U, P.innerSupportFun u *
          volume.real (facetShadow u (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hpos : ∀ u ∈ U, 0 < P.innerSupportFun u := fun u hu ↦
    innerSupportFun_pos_of_zero_mem_interior h0 (fun h ↦ by have := hU_unit u hu; simp [h] at this)
  let C : E → Set E := fun u ↦
    {z : E | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ (P : Set E), ⟪x, u⟫ = P.innerSupportFun u ∧ z = t • x}
  have hC_conv : ∀ u ∈ U, Convex ℝ (C u) := fun u _ z₁ ⟨t₁, ht₁, x₁, hx₁P, hx₁u, hz₁⟩
      z₂ ⟨t₂, ht₂, x₂, hx₂P, hx₂u, hz₂⟩ a b ha hb hab ↦ by
    subst hz₁; subst hz₂; let s : ℝ := a * t₁ + b * t₂
    have hs0 : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    rcases hs0.eq_or_lt with hs_zero | hs_pos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, x₁, hx₁P, hx₁u, by
        simp [smul_smul, show a * t₁ = 0 by nlinarith [ht₁.1, ht₂.1],
          show b * t₂ = 0 by nlinarith [ht₁.1, ht₂.1]]⟩
    · refine ⟨s, ⟨hs0, by nlinarith [ht₁.2, ht₂.2]⟩, (a * t₁ / s) • x₁ + (b * t₂ / s) • x₂,
        P.convex hx₁P hx₂P (div_nonneg (mul_nonneg ha ht₁.1) hs0)
          (div_nonneg (mul_nonneg hb ht₂.1) hs0) (by rw [← add_div, div_self hs_pos.ne']),
        by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx₁u, hx₂u, ← add_mul,
          ← add_div, div_self hs_pos.ne', one_mul],
        by simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne']⟩
  have hU_ne : U.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
      ((show (P : Set E) = Set.univ by rw [hU_rep, h]; ext; simp) ▸ P.isCompact.isBounded)
    have he0 := hR (Set.mem_univ (EuclideanSpace.single 0 (max R 0 + 1)))
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity)] at he0; linarith [le_max_left R 0]
  have hcov : (P : Set E) = ⋃ u : U, C u.val := by
    ext x; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hxP ↦ ?_, fun ⟨_, _, t, ⟨ht0, ht1⟩, y, hyP, _, hxy⟩ ↦
      hxy ▸ (by simpa using P.convex (interior_subset h0) hyP (sub_nonneg.mpr ht1) ht0 (by ring))⟩
    by_cases hx0 : x = 0
    · subst hx0; obtain ⟨u, huU⟩ := hU_ne
      obtain ⟨y, hyP, hyu⟩ := P.exists_mem_inner_eq_innerSupportFun u
      exact ⟨u, huU, 0, ⟨le_rfl, zero_le_one⟩, y, hyP, hyu, by simp⟩
    · let ratio : E → ℝ := fun u ↦ ⟪x, u⟫ / P.innerSupportFun u
      obtain ⟨u₀, hu₀U, hu₀_max⟩ := U.exists_max_image ratio hU_ne
      have hM_pos : 0 < ratio u₀ := by
        by_contra hle; push Not at hle
        have hall : ∀ t : ℝ, 0 ≤ t → t • x ∈ (P : Set E) := fun t ht ↦ hU_rep.symm ▸ fun u hu ↦ by
          have hxu : ⟪x, u⟫ ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg ((hu₀_max u hu).trans hle) (hpos u hu).le
            rwa [div_mul_cancel₀ _ (hpos u hu).ne'] at this
          rw [real_inner_smul_left]
          exact (mul_nonpos_of_nonneg_of_nonpos ht hxu).trans (hpos u hu).le
        obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp P.isCompact.isBounded
        have hmem := hR (hall ((max R 0 + 1) / ‖x‖) (by positivity))
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)] at hmem; linarith [le_max_left R 0]
      refine ⟨u₀, hu₀U, ratio u₀, ⟨hM_pos.le,
        (div_le_one (hpos u₀ hu₀U)).mpr (P.inner_le_innerSupportFun u₀ hxP)⟩,
        (ratio u₀)⁻¹ • x,
        hU_rep.symm ▸ fun u hu ↦ ?_,
        (by rw [real_inner_smul_left, inv_mul_eq_iff_eq_mul₀ hM_pos.ne']
            simp [ratio, div_mul_cancel₀ _ (hpos u₀ hu₀U).ne']),
        by rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]⟩
      rw [real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (hu₀_max u hu) (hpos u hu).le
      rw [mul_div_cancel₀ _ (hpos u hu).ne'] at h1
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)).trans_eq (by
        rw [mul_comm (P.innerSupportFun u), ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul])
  have hdisj : Pairwise (Function.onFun Disjoint fun u : U ↦ interior (C u.val)) := by
    intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_iff]; intro z ⟨hz₁, hz₂⟩
    let v : E := (P.innerSupportFun u₁.val)⁻¹ • u₁.val - (P.innerSupportFun u₂.val)⁻¹ • u₂.val
    have hsub : interior (C u₁.val) ∩ interior (C u₂.val) ⊆ {w : E | ⟪w, v⟫ = 0} := by
      intro w ⟨hw₁, hw₂⟩
      obtain ⟨t₁, ht₁, x₁, hx₁P, hx₁u, rfl⟩ := interior_subset hw₁
      obtain ⟨t₂, ht₂, x₂, hx₂P, hx₂u, hEq⟩ := interior_subset hw₂
      have h1 : ⟪t₁ • x₁, (P.innerSupportFun u₁.val)⁻¹ • u₁.val⟫ = t₁ := by
        rw [real_inner_smul_left, real_inner_smul_right, hx₁u, inv_mul_cancel₀
            (hpos u₁.val u₁.property).ne',
          mul_one]
      have h2 : ⟪t₁ • x₁, (P.innerSupportFun u₂.val)⁻¹ • u₂.val⟫ = t₂ := by
        rw [hEq, real_inner_smul_left, real_inner_smul_right, hx₂u,
          inv_mul_cancel₀ (hpos u₂.val u₂.property).ne', mul_one]
      have hle1 : t₂ ≤ t₁ := by
        rw [← h2, real_inner_smul_left, real_inner_smul_right]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (P.inner_le_innerSupportFun u₂.val hx₁P)
          (inv_nonneg.mpr (hpos u₂.val u₂.property).le)) ht₁.1).trans_eq
          (by rw [inv_mul_cancel₀ (hpos u₂.val u₂.property).ne', mul_one])
      have hle2 : t₁ ≤ t₂ := by
        rw [← h1, hEq, real_inner_smul_left, real_inner_smul_right]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (P.inner_le_innerSupportFun u₁.val hx₂P)
          (inv_nonneg.mpr (hpos u₁.val u₁.property).le)) ht₂.1).trans_eq
          (by rw [inv_mul_cancel₀ (hpos u₁.val u₁.property).ne', mul_one])
      rw [mem_ofPred_eq, inner_sub_right, h1, h2, le_antisymm hle2 hle1, sub_self]
    have hv_ne : v ≠ 0 := fun hv ↦ by
      have heq := sub_eq_zero.mp hv; have hnorm := congrArg norm heq
      rw [norm_smul, norm_smul, hU_unit u₁.val u₁.property, hU_unit u₂.val u₂.property, mul_one,
          mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr (hpos u₁.val u₁.property).le),
        Real.norm_of_nonneg (inv_nonneg.mpr (hpos u₂.val u₂.property).le)] at hnorm
      rw [hnorm] at heq
      exact hne (Subtype.ext (smul_right_injective E (inv_ne_zero
          (hpos u₂.val u₂.property).ne') heq))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hz₁, hz₂⟩)
    have hz1 : ⟪z + ((r / 2) / ‖v‖) • v, v⟫ = 0 := hsub <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]; linarith
    rw [inner_add_left, show ⟪z, v⟫ = 0 from hsub ⟨hz₁, hz₂⟩, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq, mul_div_assoc,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hv_ne)] at hz1
    exact (mul_pos (half_pos hr) (norm_pos_iff.mpr hv_ne)).ne' hz1
  have hC_vol : ∀ u ∈ U, volume (C u) =
      ENNReal.ofReal (((n + 1 : ℝ))⁻¹ * P.innerSupportFun u) *
        volume (facetShadow u (P : Set E)) := fun u huU ↦ by
    have hu1 : ‖u‖ = 1 := hU_unit u huU; have hpu : 0 < P.innerSupportFun u := hpos u huU
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection u hu1
      ((hC_conv u huU).nullMeasurableSet volume)]
    have hslice : ∀ t ∈ Ioo 0 (P.innerSupportFun u),
        {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ C u} =
          (t / P.innerSupportFun u) • facetShadow u (P : Set E) := fun t ht ↦ by
      ext y; simp only [mem_ofPred_eq, Set.mem_smul_set]
      refine ⟨fun ⟨s, hs, x, hxP, hxu, hEq⟩ ↦ ?_, fun ⟨y₀, hy₀, hy_eq⟩ ↦
        ⟨t / P.innerSupportFun u, ⟨(div_pos ht.1 hpu).le, (div_le_one hpu).mpr ht.2.le⟩,
          (y₀ : E) + P.innerSupportFun u • u, (mem_facetShadow_convexBody_iff hu1).mp hy₀,
          inner_orthogonal_add_smul hu1 y₀ _, by
            rw [← hy_eq, smul_add, Submodule.coe_smul, smul_smul,
              div_mul_cancel₀ _ hpu.ne']⟩⟩
      have hs_eq : s = t / P.innerSupportFun u := (eq_div_iff hpu.ne').mpr <| by
        have h := congrArg (fun a ↦ ⟪a, u⟫) hEq
        rwa [inner_orthogonal_add_smul hu1 y t, real_inner_smul_left, hxu, eq_comm] at h
      have hs_pos : 0 < s := hs_eq ▸ div_pos ht.1 hpu
      refine ⟨s⁻¹ • y, (mem_facetShadow_convexBody_iff hu1).mpr ?_,
        by rw [hs_eq, smul_smul, mul_inv_cancel₀ (div_pos ht.1 hpu).ne', one_smul]⟩
      rwa [show ((s⁻¹ • y : (ℝ ∙ u)ᗮ) : E) + P.innerSupportFun u • u = x from
        smul_right_injective E hs_pos.ne' <| by
          change s • (((s⁻¹ • y : (ℝ ∙ u)ᗮ) : E) + P.innerSupportFun u • u) = s • x
          rw [smul_add, Submodule.coe_smul, smul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne',
            one_smul, ← hEq, hs_eq, div_mul_cancel₀ _ hpu.ne']]
    have hout : ∀ t ∉ Icc 0 (P.innerSupportFun u),
        {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ C u} = ∅ := fun t ht ↦ by
      ext y; simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, x, _, hxu, hEq⟩
      have ht_eq : t = s * P.innerSupportFun u := by
        have h := congrArg (fun a ↦ ⟪a, u⟫) hEq
        rwa [inner_orthogonal_add_smul hu1 y t, real_inner_smul_left, hxu] at h
      exact ht ⟨ht_eq ▸ mul_nonneg hs.1 hpu.le, ht_eq ▸ mul_le_of_le_one_left hpu.le hs.2⟩
    have hae : (fun t : ℝ ↦ volume {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ C u}) =ᵐ[volume]
        (Ioo 0 (P.innerSupportFun u)).indicator (fun t ↦
          ENNReal.ofReal ((t / P.innerSupportFun u) ^ n) * volume (facetShadow u (P : Set E))) := by
      filter_upwards [compl_mem_ae_iff.mpr
        (((Set.finite_singleton (P.innerSupportFun u)).insert (0 : ℝ)).measure_zero volume)]
        with t ht
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      by_cases htI : t ∈ Ioo 0 (P.innerSupportFun u)
      · rw [Set.indicator_of_mem htI, hslice t htI,
          Measure.addHaar_smul_of_nonneg volume (div_pos htI.1 hpu).le,
          show finrank ℝ (ℝ ∙ u)ᗮ = n by
            have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
            rw [finrank_euclideanSpace_fin,
              finrank_span_singleton (fun h ↦ by simp [h] at hu1)] at h1; omega]
      · rw [Set.indicator_of_notMem htI, hout t (fun ⟨h0t, htp⟩ ↦
          htI ⟨lt_of_le_of_ne h0t (Ne.symm ht.1), lt_of_le_of_ne htp ht.2⟩), measure_empty]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (by fun_prop)]
    congr 1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦
        pow_nonneg (div_pos ht.1 hpu).le n)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hpu.le]
    simp_rw [div_pow, div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow]
    congr 1; field_simp [hpu.ne']; ring
  have hsum_vol : volume (P : Set E) = ∑ u ∈ U, volume (C u) := by
    rw [hcov, TauCeti.addHaar_iUnion_of_convex (fun u : U ↦ hC_conv u.val u.property) hdisj,
      tsum_fintype, Finset.sum_coe_sort U (fun u ↦ volume (C u))]
  rw [Measure.real, hsum_vol, ENNReal.toReal_sum (fun u huU ↦
    ((measure_mono fun z hz ↦ hcov.symm ▸ Set.mem_iUnion.mpr ⟨⟨u, huU⟩, hz⟩).trans_lt
      (P.isCompact.measure_lt_top (μ := volume))).ne), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u huU ↦ ?_
  rw [hC_vol u huU, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hpos u huU).le), ← Measure.real]; ring

/-- If `∑ j, P j` contains `0` in its interior and is cut out by the finite set of unit outer
normals `U`, then every nonnegative Minkowski linear combination `∑ j, c j • P j` is also cut out
by the same normal set `U`. -/
theorem hrep_sum_smul_of_hrep_sum {n m : ℕ}
    (P : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((∑ j : Fin m, P j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : ((∑ j : Fin m, P j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ (∑ j : Fin m, P j).innerSupportFun u})
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ((∑ j : Fin m, c j • P j : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ (∑ j : Fin m, c j • P j).innerSupportFun u} := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Q : ConvexBody E := ∑ j : Fin m, P j
  let Pc : ConvexBody E := ∑ j : Fin m, c j • P j
  have hQ_pos : ∀ {w : E}, w ≠ 0 → 0 < Q.innerSupportFun w :=
    fun hw ↦ innerSupportFun_pos_of_zero_mem_interior h0 hw
  let W : Finset E := U.image (fun u ↦ (Q.innerSupportFun u)⁻¹ • u)
  have hQ_eq_pol : (Q : Set E) = InnerProductSpace.oneSidedPolar (W : Set E) := by
    rw [hU_rep]; ext x
    simp only [W, mem_ofPred_eq, InnerProductSpace.mem_oneSidedPolar, Finset.mem_coe,
      Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun hx u hu ↦ ?_, fun hx u hu ↦ ?_⟩ <;>
      have hpu : 0 < Q.innerSupportFun u :=
        hQ_pos (fun h ↦ by have := hU_unit u hu; simp [h] at this)
    · rw [real_inner_smul_left, real_inner_comm]
      exact (mul_le_mul_of_nonneg_left (hx u hu) (inv_nonneg.mpr hpu.le)).trans_eq
        (inv_mul_cancel₀ hpu.ne')
    · have h1 := hx u hu; rw [real_inner_smul_left, real_inner_comm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpu.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpu.ne', one_mul, mul_one] at h2
  have hpolQ : InnerProductSpace.oneSidedPolar (Q : Set E) =
      convexHull ℝ (insert (0 : E) (W : Set E)) := by
    rw [hQ_eq_pol, InnerProductSpace.oneSidedPolar_oneSidedPolar]
    exact ((W.finite_toSet.insert 0).isCompact_convexHull ℝ).isClosed.closure_eq
  ext x; simp only [mem_ofPred_eq]
  refine ⟨fun hx u _ ↦ Pc.inner_le_innerSupportFun u hx, fun hx ↦ ?_⟩
  have hle_sing : ConvexBody.singleton x ≤ Pc := by
    rw [ConvexBody.le_iff_forall_supportFun_le]; intro f
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    rw [((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      show (ConvexBody.singleton x).innerSupportFun w = ⟪x, w⟫ by
        rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
          csSup_singleton]]
    by_cases hw : w = 0
    · simp only [show (InnerProductSpace.toDual ℝ E).symm f = 0 from hw, hw,
        inner_zero_right, Pc.innerSupportFun_zero, le_rfl]
    · have hQw : 0 < Q.innerSupportFun w := hQ_pos hw
      have hmem_pol : (Q.innerSupportFun w)⁻¹ • w ∈
          InnerProductSpace.oneSidedPolar (Q : Set E) := by
        rw [InnerProductSpace.mem_oneSidedPolar]; intro z hz
        rw [real_inner_smul_right]
        exact (mul_le_mul_of_nonneg_left (Q.inner_le_innerSupportFun w hz)
          (inv_nonneg.mpr hQw.le)).trans_eq (inv_mul_cancel₀ hQw.ne')
      rw [hpolQ, show insert (0 : E) (W : Set E) = ((insert (0 : E) W : Finset E) : Set E) by simp,
        Finset.convexHull_eq] at hmem_pol
      obtain ⟨α, hα0, hα1, hαeq⟩ := hmem_pol
      let lam : E → ℝ := fun v ↦ Q.innerSupportFun w * α v
      have hsum_w : ∑ v ∈ W, lam v • v = w := by
        have h1 := congrArg (fun z : E ↦ Q.innerSupportFun w • z) hαeq
        rw [Finset.centerMass_eq_of_sum_1 _ id hα1, smul_smul, mul_inv_cancel₀ hQw.ne', one_smul,
          Finset.smul_sum] at h1
        refine Eq.trans ?_ h1
        by_cases h0W : (0 : E) ∈ W
        · simp only [Finset.insert_eq_of_mem h0W, id_eq, lam, smul_smul]
        · rw [Finset.sum_insert h0W]; simp [lam, smul_smul]
      have hW_mem : ∀ v ∈ W, ∃ u ∈ U, v = (Q.innerSupportFun u)⁻¹ • u ∧
          0 < Q.innerSupportFun u := fun v hv ↦ by
        obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨u, huU, rfl, hQ_pos (fun h ↦ by have := hU_unit u huU; simp [h] at this)⟩
      have hlam_nonneg : ∀ v ∈ W, 0 ≤ lam v := fun v hv ↦
        mul_nonneg hQw.le (hα0 v (Finset.mem_insert_of_mem hv))
      have hsub_body : ∀ (K : ConvexBody E), K.innerSupportFun w ≤
          ∑ v ∈ W, lam v * K.innerSupportFun v := fun K ↦ by
        obtain ⟨z, hzK, hzw⟩ := K.exists_mem_inner_eq_innerSupportFun w
        rw [← hzw, ← hsum_w, inner_sum]
        exact Finset.sum_le_sum fun v hv ↦ by
          rw [real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun v hzK) (hlam_nonneg v hv)
      have hQv : ∀ v ∈ W, Q.innerSupportFun v = 1 := fun v hv ↦ by
        obtain ⟨u, _, rfl, hpu⟩ := hW_mem v hv
        rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, map_smul,
          ConvexBody.supportFun_smul_of_nonneg _ _ (inv_nonneg.mpr hpu.le),
          ← ConvexBody.innerSupportFun_eq_supportFun_toDual, inv_mul_cancel₀ hpu.ne']
      have hQ_sum_le : ∑ v ∈ W, lam v * Q.innerSupportFun v ≤ Q.innerSupportFun w := by
        calc ∑ v ∈ W, lam v * Q.innerSupportFun v = Q.innerSupportFun w * ∑ v ∈ W, α v := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv ↦ by rw [hQv v hv, mul_one]
          _ ≤ Q.innerSupportFun w * 1 := mul_le_mul_of_nonneg_left
              (hα1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 0 W)
                (fun y hy _ ↦ hα0 y hy)) hQw.le
          _ = Q.innerSupportFun w := mul_one _
      have hQ_eq : ∑ j : Fin m, (∑ v ∈ W, lam v * (P j).innerSupportFun v -
          (P j).innerSupportFun w) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm, ← innerSupportFun_finset_sum,
          show ∑ v ∈ W, ∑ j : Fin m, lam v * (P j).innerSupportFun v =
            ∑ v ∈ W, lam v * Q.innerSupportFun v from
            Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum, ← innerSupportFun_finset_sum]]
        exact sub_eq_zero.mpr (le_antisymm hQ_sum_le (hsub_body Q))
      have hPj_eq : ∀ j : Fin m, (P j).innerSupportFun w =
          ∑ v ∈ W, lam v * (P j).innerSupportFun v := fun j ↦ by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          sub_nonneg.mpr (hsub_body (P k))).mp hQ_eq j (Finset.mem_univ j)]
      have hPc_eq : Pc.innerSupportFun w = ∑ v ∈ W, lam v * Pc.innerSupportFun v := by
        simp only [Pc, innerSupportFun_finset_sum, innerSupportFun_smul_of_nonneg (hc _)]
        simp_rw [hPj_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hPc_eq, ← hsum_w, inner_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [real_inner_smul_right]; refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg v hv)
      obtain ⟨u, huU, rfl, hpu⟩ := hW_mem v hv
      rw [real_inner_smul_right, ConvexBody.innerSupportFun_eq_supportFun_toDual (K := Pc),
        map_smul, ConvexBody.supportFun_smul_of_nonneg _ _ (inv_nonneg.mpr hpu.le),
        ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
      exact mul_le_mul_of_nonneg_left (hx u huU) (inv_nonneg.mpr hpu.le)
  exact hle_sing (Set.mem_singleton x)

/-- Upper bound on the one-sided directional derivative of volume at a polytope `Q` in direction `P`
when both `Q` and `P` contain `0` in their interiors. -/
theorem volumeReal_add_smul_upper {n : ℕ}
    (Q : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (h0Q : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (U : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (hU_unit : ∀ u ∈ U, ‖u‖ = 1)
    (hU_rep : (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u})
    (P : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (h0P : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (P : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
      (volume.real ((Q + t • P : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) -
        volume.real (Q : Set (EuclideanSpace ℝ (Fin (n + 1))))) / t ≤
        (∑ u ∈ U, P.innerSupportFun u *
          volume.real (facetShadow u (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))))) + ε := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hP_pos : ∀ u ∈ U, 0 < P.innerSupportFun u := fun u hu ↦
    innerSupportFun_pos_of_zero_mem_interior h0P (fun h ↦ by have := hU_unit u hu; simp [h] at this)
  have hQ_pos : ∀ v ∈ U, 0 < Q.innerSupportFun v := fun v hv ↦
    innerSupportFun_pos_of_zero_mem_interior h0Q (fun h ↦ by have := hU_unit v hv; simp [h] at this)
  let Qt : ℝ → Set E := fun t ↦
    {x : E | ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u + t * P.innerSupportFun u}
  have hQt_sub : ∀ {t : ℝ}, 0 ≤ t → ((Q + t • P : ConvexBody E) : Set E) ⊆ Qt t :=
    fun {t} ht x hx u hu ↦ by
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, Set.mem_add] at hx
      obtain ⟨q, hq, _, ⟨p, hp, rfl⟩, rfl⟩ := hx; rw [inner_add_left, real_inner_smul_left]
      exact add_le_add (Q.inner_le_innerSupportFun u hq)
        (mul_le_mul_of_nonneg_left (P.inner_le_innerSupportFun u hp) ht)
  let M : ℝ := 1 + ∑ v ∈ U, P.innerSupportFun v / Q.innerSupportFun v
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun v hv ↦
    div_nonneg (hP_pos v hv).le (hQ_pos v hv).le)
  have hQt_sub_MQ : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → Qt r ⊆ M • (Q : Set E) := fun {r} hr hr1 x hx ↦ by
    refine ⟨M⁻¹ • x, hU_rep.symm ▸ fun v hv ↦ ?_,
      by dsimp only; rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]⟩
    rw [real_inner_smul_left]
    have hterm : P.innerSupportFun v / Q.innerSupportFun v ≤ M - 1 := by
      linarith [Finset.single_le_sum (f := fun w ↦ P.innerSupportFun w / Q.innerSupportFun w)
        (fun w hw ↦ div_nonneg (hP_pos w hw).le (hQ_pos w hw).le) hv]
    have hmul := mul_le_mul_of_nonneg_right hterm (hQ_pos v hv).le
    rw [div_mul_cancel₀ _ (hQ_pos v hv).ne'] at hmul
    have hrP := mul_le_of_le_one_left (hP_pos v hv).le hr1
    exact (mul_le_mul_of_nonneg_left
      (by linarith [hx v hv] : ⟪x, v⟫ ≤ M * Q.innerSupportFun v)
      (inv_nonneg.mpr hM_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul])
  have hQt_cl : ∀ r : ℝ, IsClosed (Qt r) := fun r ↦ by
    rw [show Qt r = ⋂ v ∈ U, {x : E | ⟪x, v⟫ ≤ Q.innerSupportFun v + r * P.innerSupportFun v} by
      ext; simp [Qt]]
    exact isClosed_biInter fun _ _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hupper_u : ∀ u ∈ U, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) (min δ 1),
      volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} / t ≤
        P.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) +
          ε / ((U.card : ℝ) + 1) := fun u huU ↦ by
    have hu1 : ‖u‖ = 1 := hU_unit u huU; have hpu : 0 < P.innerSupportFun u := hP_pos u huU
    let proj : E → (ℝ ∙ u)ᗮ := fun x ↦
      ⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩
    have hproj_eq : ∀ (y : (ℝ ∙ u)ᗮ) (s : ℝ), proj ((y : E) + s • u) = y :=
      fun y s ↦ Subtype.ext <| by
        change (ℝ ∙ u)ᗮ.starProjection ((y : E) + s • u) = (y : E)
        rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
          Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    let Au : ℕ → Set E := fun m ↦ Qt ((m : ℝ) + 1)⁻¹ ∩ {x : E | Q.innerSupportFun u ≤ ⟪x, u⟫}
    let Bu : ℕ → Set (ℝ ∙ u)ᗮ := fun m ↦ proj '' Au m
    have hBu_cpt : ∀ m, IsCompact (Bu m) := fun m ↦
      ((Q.isCompact.smul M).of_isClosed_subset ((hQt_cl _).inter (isClosed_le continuous_const
        (continuous_id.inner continuous_const))) ((Set.inter_subset_left).trans
          (hQt_sub_MQ (by positivity) (inv_le_one_of_one_le₀ (by linarith))))).image
        (Continuous.subtype_mk (ContinuousLinearMap.continuous _) _)
    have hBu_anti : Antitone Bu := fun m₁ m₂ hm ↦ Set.image_mono fun x ⟨hx1, hx2⟩ ↦
      ⟨fun v hv ↦ (hx1 v hv).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hm 1)) (hP_pos v hv).le) _), hx2⟩
    have hiInter : (⋂ m : ℕ, Bu m) = facetShadow u (Q : Set E) := by
      ext y; simp only [mem_iInter, mem_facetShadow_convexBody_iff hu1]
      refine ⟨fun hy ↦ hU_rep.symm ▸ fun v hv ↦ le_of_forall_pos_le_add fun η hη ↦ ?_, fun hy m ↦
        ⟨(y : E) + Q.innerSupportFun u • u, ⟨fun v hv ↦ (Q.inner_le_innerSupportFun v hy).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (hP_pos v hv).le)),
          by change Q.innerSupportFun u ≤ ⟪(y : E) + Q.innerSupportFun u • u, u⟫
             rw [inner_orthogonal_add_smul hu1 y]⟩, hproj_eq y _⟩⟩
      have hC_pos : 0 < P.innerSupportFun u * ‖v‖ + P.innerSupportFun v := by
        have := hP_pos v hv; positivity
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hη hC_pos)
      obtain ⟨x, ⟨hxQ, hxu⟩, hpx⟩ := hy m
      have hxy : (y : E) + ⟪x, u⟫ • u = x := by
        rw [(congrArg Subtype.val hpx).symm, orthogonal_decomp hu1 x]
      have hdiff : ⟪(y : E) + Q.innerSupportFun u • u, v⟫ - ⟪x, v⟫ ≤
          ((m : ℝ) + 1)⁻¹ * P.innerSupportFun u * ‖v‖ := by
        rw [← hxy, ← inner_sub_left,
          show ((y : E) + Q.innerSupportFun u • u) - ((y : E) + ⟪x, u⟫ • u) =
            (Q.innerSupportFun u - ⟪x, u⟫) • u by rw [sub_smul]; abel, real_inner_smul_left]
        calc (Q.innerSupportFun u - ⟪x, u⟫) * ⟪u, v⟫
            ≤ |(Q.innerSupportFun u - ⟪x, u⟫) * ⟪u, v⟫| := le_abs_self _
          _ = |⟪x, u⟫ - Q.innerSupportFun u| * |⟪u, v⟫| := by rw [abs_mul, abs_sub_comm]
          _ ≤ (((m : ℝ) + 1)⁻¹ * P.innerSupportFun u) * (‖u‖ * ‖v‖) :=
              mul_le_mul (by rw [abs_of_nonneg (sub_nonneg.mpr hxu)]; linarith [hxQ u huU])
                (abs_real_inner_le_norm u v) (abs_nonneg _) (by positivity)
          _ = ((m : ℝ) + 1)⁻¹ * P.innerSupportFun u * ‖v‖ := by rw [hu1, one_mul]
      have h2 : ((m : ℝ) + 1)⁻¹ * (P.innerSupportFun u * ‖v‖ + P.innerSupportFun v) < η := by
        rw [one_div] at hm
        exact (mul_lt_mul_of_pos_right hm hC_pos).trans_eq (div_mul_cancel₀ η hC_pos.ne')
      linarith [hxQ v hv]
    have htend : Tendsto (fun m ↦ volume.real (Bu m)) atTop
        (𝓝 (volume.real (facetShadow u (Q : Set E)))) := by
      have ht := tendsto_measure_iInter_atTop (μ := (volume : Measure (ℝ ∙ u)ᗮ))
        (fun m ↦ (hBu_cpt m).measurableSet.nullMeasurableSet)
        hBu_anti ⟨0, ((hBu_cpt 0).measure_lt_top (μ := volume)).ne⟩
      rw [hiInter] at ht
      exact (ENNReal.continuousAt_toReal
        ((facetShadow_convexBody_isCompact Q hu1).measure_lt_top (μ := volume)).ne).tendsto.comp ht
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend _
      (by positivity : 0 < ε / (((U.card : ℝ) + 1) * P.innerSupportFun u))
    refine ⟨((m : ℝ) + 1)⁻¹, by positivity, fun t ht ↦ ?_⟩
    have ht_lt : t < ((m : ℝ) + 1)⁻¹ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have hM_meas : NullMeasurableSet {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} volume :=
      ((hQt_cl t).measurableSet.inter (isOpen_lt (continuous_const : Continuous (fun _ : E ↦
        Q.innerSupportFun u))
        (continuous_id.inner continuous_const)).measurableSet).nullMeasurableSet
    have hvol_le : volume {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} ≤
        ENNReal.ofReal (t * P.innerSupportFun u) * volume (Bu m) := by
      rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection u hu1 hM_meas]
      calc ∫⁻ s, volume {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈
              {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫}}
          ≤ ∫⁻ s, (Ioc (Q.innerSupportFun u)
              (Q.innerSupportFun u + t * P.innerSupportFun u)).indicator
              (fun _ ↦ volume (Bu m)) s := lintegral_mono fun s ↦ by
            by_cases hs :
                s ∈ Ioc (Q.innerSupportFun u) (Q.innerSupportFun u + t * P.innerSupportFun u)
            · rw [Set.indicator_of_mem hs]
              exact measure_mono fun y hy ↦ ⟨(y : E) + s • u, ⟨fun v hv ↦ (hy.1 v hv).trans
                (add_le_add_right (mul_le_mul_of_nonneg_right ht_lt.le (hP_pos v hv).le) _),
                by change Q.innerSupportFun u ≤ ⟪(y : E) + s • u, u⟫
                   rw [inner_orthogonal_add_smul hu1 y]; exact hs.1.le⟩, hproj_eq y s⟩
            · rw [Set.indicator_of_notMem hs, show {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈
                  {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫}} = ∅ by
                ext y; simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hy1, hy2⟩; rw [inner_orthogonal_add_smul hu1 y s] at hy2
                have hyu := hy1 u huU; rw [inner_orthogonal_add_smul hu1 y s] at hyu
                exact hs ⟨hy2, hyu⟩, measure_empty]
        _ = ENNReal.ofReal (t * P.innerSupportFun u) * volume (Bu m) := by
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
              add_sub_cancel_left, mul_comm]
    have hvol_real : volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} ≤
        t * P.innerSupportFun u * volume.real (Bu m) := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hBu_cpt m).measure_lt_top.ne) hvol_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ht.1.le hpu.le),
        ← Measure.real, ← Measure.real] at h1
    have hdiv : volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} / t ≤
        P.innerSupportFun u * volume.real (Bu m) := (div_le_iff₀ ht.1).mpr (by linarith)
    have hmul_lt := mul_lt_mul_of_pos_left
      (by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hm m le_rfl)).2] :
        volume.real (Bu m) < volume.real (facetShadow u (Q : Set E)) +
          ε / (((U.card : ℝ) + 1) * P.innerSupportFun u)) hpu
    have heq_eps : P.innerSupportFun u * (ε / (((U.card : ℝ) + 1) * P.innerSupportFun u)) =
        ε / ((U.card : ℝ) + 1) := by field_simp [hpu.ne']
    linarith
  choose δ_up hδ_up_pos hδ_up using hupper_u
  let δ : ℝ := (insert 1 (U.attach.image fun u ↦ δ_up u.val u.property)).min'
      (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha'; exact hδ_up_pos u.val u.property
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have ht1 : t ≤ 1 := ht.2.le.trans (Finset.min'_le _ _ (Finset.mem_insert_self 1 _))
  have hsub_up : ((Q + t • P : ConvexBody E) : Set E) ⊆
      (Q : Set E) ∪ ⋃ u ∈ U, {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} := fun x hx ↦ by
    by_cases hxQ : x ∈ (Q : Set E)
    · exact Or.inl hxQ
    · rw [hU_rep] at hxQ; change ¬ ∀ u ∈ U, ⟪x, u⟫ ≤ Q.innerSupportFun u at hxQ
      push Not at hxQ; obtain ⟨u, huU, hxu⟩ := hxQ
      exact Or.inr (Set.mem_biUnion huU ⟨hQt_sub ht.1.le hx, hxu⟩)
  have hQt_fin : volume (Qt t) < ∞ :=
    ((Q.isCompact.smul M).of_isClosed_subset (hQt_cl t) (hQt_sub_MQ ht.1.le ht1)).measure_lt_top
  have hvol_le : volume.real ((Q + t • P : ConvexBody E) : Set E) ≤
      volume.real (Q : Set E) + ∑ u ∈ U, volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} :=
    (measureReal_mono hsub_up ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨Q.isCompact.measure_lt_top, (measure_biUnion_finset_le U _).trans_lt (ENNReal.sum_lt_top.mpr
        fun u _ ↦ (measure_mono (Set.sep_subset (Qt t) _)).trans_lt hQt_fin)⟩)).ne).trans
      ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le U _) _))
  have hdiv_le : (volume.real ((Q + t • P : ConvexBody E) : Set E) - volume.real (Q : Set E)) / t ≤
      ∑ u ∈ U, volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} / t := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (by linarith) ht.1.le
  have hsum_le : ∑ u ∈ U, volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} / t ≤
      (∑ u ∈ U, P.innerSupportFun u * volume.real (facetShadow u (Q : Set E))) +
        (U.card : ℝ) * (ε / ((U.card : ℝ) + 1)) := by
    calc ∑ u ∈ U, volume.real {x ∈ Qt t | Q.innerSupportFun u < ⟪x, u⟫} / t
        ≤ ∑ u ∈ U, (P.innerSupportFun u * volume.real (facetShadow u (Q : Set E)) +
            ε / ((U.card : ℝ) + 1)) := Finset.sum_le_sum fun u hu ↦
          hδ_up u hu t ⟨ht.1, lt_min (ht.2.trans_le (Finset.min'_le _ _
            (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)))) (ht.2.trans_le
              (Finset.min'_le _ _ (Finset.mem_insert_self 1 _)))⟩
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard_lt : (U.card : ℝ) * (ε / ((U.card : ℝ) + 1)) ≤ ε := by
    have h1 : (U.card : ℝ) / ((U.card : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [show (U.card : ℝ) * (ε / ((U.card : ℝ) + 1)) =
      ((U.card : ℝ) / ((U.card : ℝ) + 1)) * ε by ring]
  linarith

end Convex
