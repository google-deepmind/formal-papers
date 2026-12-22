module

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Central Hyperplane Section Volumes and Parallel Section Maximality

Foundational theory of the $(n - 1)$-dimensional central hyperplane section volume functional
$V_K(x) = \mathrm{vol}_{(\mathbb{R} x)^\perp}(K \cap (\mathbb{R} x)^\perp)$ for subsets and
centered symmetric convex bodies $K$ in a finite-dimensional real inner product space $E$:

- **Central hyperplane section volume (`Convex.centralSectionVolume`)**:
  invariance under spanning-line equivalence, negation, nonzero scaling, and linear isometric
  equivalences; coincidence with `volume.real K` at `x = 0`; finiteness, strict positivity, and
  uniform lower/upper bounds on nonzero directions for any `Convex.IsCenteredSymmetricConvexBody`.
- **Parallel hyperplane section maximality**: via Brunn's concavity principle
  (`Convex.volumeReal_hyperplaneSection_le_centralSectionVolume`,
  `Convex.volumeReal_unitHyperplaneSection_le_centralSectionVolume`), together with exact
  identifications against `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure
  (`Convex.hausdorffMeasureReal_inter_hyperplane_eq`,
  `Convex.hausdorffMeasureReal_inter_vadd_orthogonal_eq`,
  `Convex.centralSectionVolume_eq_hausdorffMeasureReal`,
  `Convex.hausdorffMeasureReal_inter_hyperplane_le_centralSectionVolume`).

## Main declarations

- `Convex.volume_real_univ_of_subsingleton`: `volume.real (univ : Set F) = 1` for a subsingleton
  real inner product space `F`.
- `Convex.centralSectionVolume`, `Convex.centralSectionVolume_def`,
  `Convex.centralSectionVolume_nonneg`, `Convex.centralSectionVolume_congr_span`,
  `Convex.centralSectionVolume_neg`, `Convex.centralSectionVolume_smul`,
  `Convex.centralSectionVolume_image_linearIsometryEquiv`, `Convex.centralSectionVolume_zero`,
  `Convex.volume_centralSection_ne_top`, `Convex.centralSectionVolume_pos`,
  `Convex.centralSectionVolume_bounds`.
- `Convex.volumeReal_hyperplaneSection_le_centralSectionVolume`,
  `Convex.volumeReal_unitHyperplaneSection_le_centralSectionVolume`,
  `Convex.hausdorffMeasureReal_inter_hyperplane_eq`,
  `Convex.hausdorffMeasureReal_inter_vadd_orthogonal_eq`,
  `Convex.centralSectionVolume_eq_hausdorffMeasureReal`,
  `Convex.hausdorffMeasureReal_inter_hyperplane_le_centralSectionVolume`.

## References

* Joseph Kalarickal, David Rotunno, Salil Singh, Tomasz Tkocz, *Convexity properties of sections
  of 1-symmetric bodies and Rademacher sums*, arXiv:2312.13922 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace Convex

/-! ### Private orthogonal-complement helpers -/

private noncomputable def orthogonalComplementIso {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E ≃ₗᵢ[ℝ] F) (x : E) : (ℝ ∙ x)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ Φ x)ᗮ where
  toLinearEquiv :=
    { toFun := fun y ↦ ⟨Φ y, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Φ.inner_map_map]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩
      invFun := fun z ↦ ⟨Φ.symm z, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
          ← Φ.inner_map_map x (Φ.symm z), Φ.apply_symm_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property⟩
      left_inv := fun y ↦ Subtype.ext (Φ.symm_apply_apply y)
      right_inv := fun z ↦ Subtype.ext (Φ.apply_symm_apply z)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Φ.map_add y₁ y₂)
      map_smul' := fun c y ↦ Subtype.ext (Φ.map_smul c y) }
  norm_map' := fun y ↦ Φ.norm_map y

private lemma isCenteredSymmetricConvexBody_preimage_hyperplane {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    IsCenteredSymmetricConvexBody {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hopen : IsOpen ((ℝ ∙ x)ᗮ.subtypeL ⁻¹' interior K) :=
    isOpen_interior.preimage (ℝ ∙ x)ᗮ.subtypeL.continuous
  have hsub : (ℝ ∙ x)ᗮ.subtypeL ⁻¹' interior K ⊆ {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} :=
    fun _ hy ↦ interior_subset (s := K) hy
  refine ⟨hK.convex.linear_preimage (ℝ ∙ x)ᗮ.subtype,
    hK.isClosed.preimage (ℝ ∙ x)ᗮ.subtypeL.continuous,
    (isBounded_closedBall (x := (0 : (ℝ ∙ x)ᗮ)) (r := R)).subset fun y hy ↦ by
      simpa [mem_closedBall_zero_iff] using hR hy,
    interior_maximal hsub hopen (by simpa using hK.zero_mem_interior),
    fun y hy ↦ hK.neg_mem hy⟩

/-- The `0`-dimensional Haar volume of the whole space in a subsingleton real inner product space
equals `1`. -/
theorem volume_real_univ_of_subsingleton {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Subsingleton F] : volume.real (univ : Set F) = 1 := by
  let b : OrthonormalBasis (Fin 0) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr Module.finrank_zero_of_subsingleton)
  rw [measureReal_def, ← (preimage_univ : b.repr ⁻¹' univ = univ),
    b.measurePreserving_repr.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    _root_.volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_univ 0),
    ENNReal.toReal_one]

/-! ### Central Hyperplane Section Volumes and Parallel Section Maximality -/

section CentralSectionVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $(n - 1)$-dimensional Euclidean volume of the central hyperplane section $K \cap x^\perp$
for $K \subseteq E$ and $x \in E$. At $x = 0$, $(\mathbb{R} \cdot 0)^\perp = \top$, giving
`volume.real K`. -/
noncomputable def centralSectionVolume (K : Set E) (x : E) : ℝ :=
  volume.real {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K}

/-- Definitional unfolding of `Convex.centralSectionVolume`. -/
theorem centralSectionVolume_def (K : Set E) (x : E) :
    centralSectionVolume K x = volume.real {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} := rfl

/-- `centralSectionVolume` is always nonnegative. -/
theorem centralSectionVolume_nonneg (K : Set E) (x : E) : 0 ≤ centralSectionVolume K x :=
  measureReal_nonneg

/-- `centralSectionVolume` depends only on the line spanned by `x`. -/
theorem centralSectionVolume_congr_span (K : Set E) {u v : E} (hspan : (ℝ ∙ u) = (ℝ ∙ v)) :
    centralSectionVolume K u = centralSectionVolume K v := by
  let e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    LinearIsometryEquiv.ofEq _ _ (congrArg Submodule.orthogonal hspan)
  have hpre : e.toMeasurableEquiv ⁻¹' {y : (ℝ ∙ v)ᗮ | (y : E) ∈ K} =
      {y : (ℝ ∙ u)ᗮ | (y : E) ∈ K} := by ext y; rfl
  rw [centralSectionVolume_def, centralSectionVolume_def, ← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage_equiv]

/-- `centralSectionVolume` is invariant under negation of the normal vector. -/
@[simp, grind =]
theorem centralSectionVolume_neg (K : Set E) (x : E) :
    centralSectionVolume K (-x) = centralSectionVolume K x := by
  refine centralSectionVolume_congr_span K ?_
  ext y; simp only [Submodule.mem_span_singleton, smul_neg]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩⟩

/-- `centralSectionVolume` is invariant under nonzero scalar multiples of the normal vector. -/
@[simp, grind =]
theorem centralSectionVolume_smul (K : Set E) {c : ℝ} (hc : c ≠ 0) (x : E) :
    centralSectionVolume K (c • x) = centralSectionVolume K x :=
  centralSectionVolume_congr_span K (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) x)

/-- Linear isometric equivalences preserve `centralSectionVolume`. -/
@[simp, grind =]
theorem centralSectionVolume_image_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (Φ : E ≃ₗᵢ[ℝ] F) (K : Set E) (x : E) :
    centralSectionVolume (Φ '' K) (Φ x) = centralSectionVolume K x := by
  let e := orthogonalComplementIso Φ x
  have hpre : e.toMeasurableEquiv ⁻¹' {z : (ℝ ∙ Φ x)ᗮ | (z : F) ∈ Φ '' K} =
      {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_image, LinearIsometryEquiv.coe_toMeasurableEquiv]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ by rwa [← Φ.injective hae], fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [centralSectionVolume_def, centralSectionVolume_def, ← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage_equiv]

/-- At `x = 0`, `centralSectionVolume K 0` equals `volume.real K`. -/
theorem centralSectionVolume_zero (K : Set E) : centralSectionVolume K 0 = volume.real K := by
  let e : (ℝ ∙ (0 : E))ᗮ ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofTop E _ (by ext y; simp)
  have hpre : e.toMeasurableEquiv ⁻¹' K = {y : (ℝ ∙ (0 : E))ᗮ | (y : E) ∈ K} := by ext y; rfl
  rw [centralSectionVolume_def, ← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage_equiv]

/-- Every central hyperplane section of a centered symmetric convex body has finite measure. -/
theorem volume_centralSection_ne_top {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    volume {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} ≠ ⊤ :=
  (isCenteredSymmetricConvexBody_preimage_hyperplane hK x).isBounded.measure_lt_top.ne

/-- Every central hyperplane section of a centered symmetric convex body has strictly positive
real volume. -/
theorem centralSectionVolume_pos {K : Set E} (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    0 < centralSectionVolume K x := by
  have hsec := isCenteredSymmetricConvexBody_preimage_hyperplane hK x
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hsec.mem_nhds_zero
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : (ℝ ∙ x)ᗮ) hr_pos)
      (measure_mono hr_sub)).ne' (volume_centralSection_ne_top hK x)

/-- Uniform positive lower and upper bounds on `centralSectionVolume K x` across all nonzero
directions `x ≠ 0` for a centered symmetric convex body `K`. -/
theorem centralSectionVolume_bounds {K : Set E} (hK : IsCenteredSymmetricConvexBody K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : E, x ≠ 0 → c ≤ centralSectionVolume K x ∧ centralSectionVolume K x ≤ C := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK.mem_nhds_zero
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : K ⊆ closedBall (0 : E) R :=
    hR₀_sub.trans (closedBall_subset_closedBall (le_max_left _ _))
  set m := Module.finrank ℝ E - 1
  rcases eq_or_ne m 0 with hm | hm
  · refine ⟨1, 1, one_pos, one_pos, fun x hx ↦ ?_⟩
    have : Subsingleton (ℝ ∙ x)ᗮ := Module.finrank_zero_iff.mp
      ((Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx).trans hm)
    have huniv : {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} = univ :=
      Subsingleton.eq_univ_of_nonempty ⟨0, by simpa using hK.zero_mem⟩
    rw [centralSectionVolume_def, huniv, volume_real_univ_of_subsingleton]
    exact ⟨le_rfl, le_rfl⟩
  · have hω : 0 < Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
    let r' : ℝ := r / 2; have hr'_pos : 0 < r' := half_pos hr_pos
    refine ⟨r' ^ m * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)),
        R ^ m * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)),
        mul_pos (pow_pos hr'_pos _) hω, mul_pos (pow_pos hR_pos _) hω, fun x hx ↦ ?_⟩
    have hdim : Module.finrank ℝ (ℝ ∙ x)ᗮ = m :=
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx
    have : Nontrivial (ℝ ∙ x)ᗮ := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.pos_of_ne_zero hm)
    have hsub1 : closedBall (0 : (ℝ ∙ x)ᗮ) r' ⊆ {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} := fun y hy ↦
      hr_sub (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hr_pos)))
    have hsub2 : {y : (ℝ ∙ x)ᗮ | (y : E) ∈ K} ⊆ closedBall (0 : (ℝ ∙ x)ᗮ) R := fun y hy ↦ by
      rw [mem_closedBall_zero_iff]; exact mem_closedBall_zero_iff.mp (hR_sub hy)
    have hball_vol (ρ : ℝ) (hρ : 0 ≤ ρ) : volume.real (closedBall (0 : (ℝ ∙ x)ᗮ) ρ) =
        ρ ^ m * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) := by
      rw [measureReal_def, InnerProductSpace.volume_closedBall, hdim, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal hω.le]
    rw [← hball_vol r' hr'_pos.le, ← hball_vol R hR_pos.le, centralSectionVolume_def]
    exact ⟨measureReal_mono hsub1 (volume_centralSection_ne_top hK x),
      measureReal_mono hsub2 measure_closedBall_lt_top.ne⟩

/-- **Central section maximality** (among parallel affine sections): for a centered symmetric
convex body `K`, any vector `x`, and any height `t : ℝ`, the parallel hyperplane section at
`t • x` has volume at most `centralSectionVolume K x`. -/
theorem volumeReal_hyperplaneSection_le_centralSectionVolume {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (x : E) (t : ℝ) :
    volume.real {y : (ℝ ∙ x)ᗮ | (y : E) + t • x ∈ K} ≤ centralSectionVolume K x := by
  by_cases hx : x = 0
  · subst hx; simp [centralSectionVolume_def]
  let e : E := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hspan : (ℝ ∙ x) = (ℝ ∙ e) :=
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hx))) x).symm
  let iso : (ℝ ∙ x)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ :=
    LinearIsometryEquiv.ofEq _ _ (congrArg Submodule.orthogonal hspan)
  let s : ℝ := t * ‖x‖
  have htx : t • x = s • e := by
    dsimp only [s, e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]
  have hpre : iso.toMeasurableEquiv ⁻¹' {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ K} =
      {y : (ℝ ∙ x)ᗮ | (y : E) + t • x ∈ K} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, htx]; rfl
  rw [← hpre, measureReal_def, iso.measurePreserving.measure_preimage_equiv,
    ← measureReal_def, centralSectionVolume_congr_span K hspan, centralSectionVolume_def]
  rcases eq_or_ne (Module.finrank ℝ E - 1) 0 with hm | hm
  · have : Subsingleton (ℝ ∙ e)ᗮ := Module.finrank_zero_iff.mp
      ((Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
        (norm_ne_zero_iff.mp (he ▸ one_ne_zero))).trans hm)
    exact measureReal_mono (fun y _ ↦ by simpa [Subsingleton.elim y 0] using hK.zero_mem)
      (volume_centralSection_ne_top hK e)
  · by_cases hne : {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ K}.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hs_mem : s ∈ (fun z ↦ ⟪e, z⟫_ℝ) '' K :=
        ⟨(y₀ : E) + s • e, hy₀, TauCeti.inner_add_smul e he y₀ s⟩
      have hns_mem : -s ∈ (fun z ↦ ⟪e, z⟫_ℝ) '' K :=
        ⟨-((y₀ : E) + s • e), hK.neg_mem hy₀, by
          dsimp only; rw [inner_neg_right, TauCeti.inner_add_smul e he y₀ s]⟩
      have hbm := Convex.mul_volume_hyperplaneSection_rpow_add_mul_volume_hyperplaneSection_rpow_le
        hK.convex he hs_mem hns_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hsym : volume {y : (ℝ ∙ e)ᗮ | (y : E) + (-s) • e ∈ K} =
          volume {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ K} := by
        let negIso := LinearIsometryEquiv.neg ℝ (E := (ℝ ∙ e)ᗮ)
        have hneg_pre : negIso.toMeasurableEquiv ⁻¹' {y : (ℝ ∙ e)ᗮ | (y : E) + s • e ∈ K} =
            {y : (ℝ ∙ e)ᗮ | (y : E) + (-s) • e ∈ K} := by
          ext y; simp only [mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.coe_toMeasurableEquiv]
          change -(y : E) + s • e ∈ K ↔ (y : E) + (-s) • e ∈ K
          rw [show -(y : E) + s • e = -((y : E) + (-s) • e) by rw [neg_smul, neg_add, neg_neg],
            hK.neg_mem_iff]
        rw [← hneg_pre, negIso.measurePreserving.measure_preimage_equiv]
      have h0 : ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) * (-s)) • e = 0 := by ring_nf; simp
      rw [hsym, h0, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hbm
      have hr_pos : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ := by
        positivity [Nat.pos_of_ne_zero hm]
      exact ENNReal.toReal_mono (volume_centralSection_ne_top hK e)
        (by simpa [add_zero] using (ENNReal.rpow_le_rpow_iff hr_pos).mp hbm)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]; exact measureReal_nonneg

/-- Central section maximality specialized to a unit direction `e` (`‖e‖ = 1`). -/
theorem volumeReal_unitHyperplaneSection_le_centralSectionVolume {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) {e : E} (_he : ‖e‖ = 1) (t : ℝ) :
    volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} ≤ centralSectionVolume K e :=
  volumeReal_hyperplaneSection_le_centralSectionVolume hK e t

/-- The `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure of `{z ∈ K | ⟪x, z⟫_ℝ = t}`
equals the `(ℝ ∙ x)ᗮ`-volume of `{y ∈ (ℝ ∙ x)ᗮ | y + (t / ‖x‖^2) • x ∈ K}` for `x ≠ 0`. -/
theorem hausdorffMeasureReal_inter_hyperplane_eq (K : Set E) {x : E} (hx : x ≠ 0) (t : ℝ) :
    (μHE[Module.finrank ℝ E - 1] : Measure E).real {z : E | z ∈ K ∧ ⟪x, z⟫_ℝ = t} =
      volume.real {y : (ℝ ∙ x)ᗮ | (y : E) + (t / ‖x‖ ^ 2) • x ∈ K} := by
  let p : E := (t / ‖x‖ ^ 2) • x
  let f : (ℝ ∙ x)ᗮ → E := fun y ↦ (y : E) + p
  have hf_iso : Isometry f := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    simp [f, dist_add_right, Subtype.dist_eq]
  have himg : f '' {y : (ℝ ∙ x)ᗮ | (y : E) + p ∈ K} = {z : E | z ∈ K ∧ ⟪x, z⟫_ℝ = t} := by
    ext z; simp only [mem_image, mem_ofPred_eq, f]; constructor
    · rintro ⟨y, hyK, rfl⟩; refine ⟨hyK, ?_⟩
      rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
        zero_add,
        inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ t (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    · rintro ⟨hzK, hxz⟩
      have hzp : z - p ∈ (ℝ ∙ x)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hxz,
          inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ t (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self]
      refine ⟨⟨z - p, hzp⟩, by simpa using hzK, by simp⟩
  have hdim : Module.finrank ℝ (ℝ ∙ x)ᗮ = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx
  rw [measureReal_def, ← himg, hf_iso.euclideanHausdorffMeasure_image, ← hdim,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← measureReal_def]

/-- For `x ≠ 0`, the `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure of the translated
hyperplane section `K ∩ ((t • x) +ᵥ (ℝ ∙ x)ᗮ)` equals
`volume.real {y : (ℝ ∙ x)ᗮ | (y : E) + t • x ∈ K}`. -/
theorem hausdorffMeasureReal_inter_vadd_orthogonal_eq (K : Set E) {x : E} (hx : x ≠ 0) (t : ℝ) :
    (μHE[Module.finrank ℝ E - 1] : Measure E).real
        (K ∩ ((t • x) +ᵥ ((ℝ ∙ x)ᗮ : Set E))) =
      volume.real {y : (ℝ ∙ x)ᗮ | (y : E) + t • x ∈ K} := by
  have hset :
      K ∩ ((t • x) +ᵥ ((ℝ ∙ x)ᗮ : Set E)) = {z : E | z ∈ K ∧ ⟪x, z⟫_ℝ = t * ‖x‖ ^ 2} := by
    ext z
    simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right,
      inner_smul_right, real_inner_self_eq_norm_sq, mem_ofPred_eq]
    constructor
    · rintro ⟨hzK, hxz⟩; exact ⟨hzK, by linarith⟩
    · rintro ⟨hzK, hxz⟩; exact ⟨hzK, by linarith⟩
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [hset, hausdorffMeasureReal_inter_hyperplane_eq K hx (t * ‖x‖ ^ 2),
    mul_div_cancel_right₀ t hnorm]

/-- For `x ≠ 0`, `centralSectionVolume K x` equals the `(finrank ℝ E - 1)`-dimensional Euclidean
Hausdorff measure of `{z ∈ K | ⟪x, z⟫_ℝ = 0}`. -/
theorem centralSectionVolume_eq_hausdorffMeasureReal (K : Set E) {x : E} (hx : x ≠ 0) :
    centralSectionVolume K x =
      (μHE[Module.finrank ℝ E - 1] : Measure E).real {z : E | z ∈ K ∧ ⟪x, z⟫_ℝ = 0} := by
  rw [hausdorffMeasureReal_inter_hyperplane_eq K hx 0]; simp [centralSectionVolume_def]

/-- **Central section maximality** in terms of `(finrank ℝ E - 1)`-dimensional Euclidean Hausdorff
measure: for a centered symmetric convex body `K`, `x ≠ 0`, and any `t : ℝ`,
`μHE[n - 1] {z ∈ K | ⟪x, z⟫_ℝ = t} ≤ centralSectionVolume K x`. -/
theorem hausdorffMeasureReal_inter_hyperplane_le_centralSectionVolume {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) {x : E} (hx : x ≠ 0) (t : ℝ) :
    (μHE[Module.finrank ℝ E - 1] : Measure E).real {z : E | z ∈ K ∧ ⟪x, z⟫_ℝ = t} ≤
      centralSectionVolume K x := by
  rw [hausdorffMeasureReal_inter_hyperplane_eq K hx t]
  exact volumeReal_hyperplaneSection_le_centralSectionVolume hK x (t / ‖x‖ ^ 2)

end CentralSectionVolume

end Convex
