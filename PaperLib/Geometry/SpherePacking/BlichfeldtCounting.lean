module

public import PaperLib.Geometry.SpherePacking.PlanarHexCovering

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Blichfeldt Lattice Averaging and Covolume Density Bounds

General Blichfeldt averaging over an additive fundamental domain, specialization to Euclidean
`ZSpan` lattices and homothetic basis dilations, planar hexagonal lattice point-counting bounds,
and lattice sphere-packing covolume density bounds.

## Main declarations

- **Blichfeldt averaging (`MeasureTheory`)**:
  `MeasureTheory.IsAddFundamentalDomain.lintegral_encard_inter_add`,
  `MeasureTheory.IsAddFundamentalDomain.exists_mem_finite_and_div_le_ncard`.
- **Euclidean `ZSpan` lattice counting (`EuclideanGeometry`)**:
  `EuclideanGeometry.volume_pos_zspan_fundamentalDomain`,
  `EuclideanGeometry.volume_lt_top_zspan_fundamentalDomain`,
  `EuclideanGeometry.isAddFundamentalDomain_zspan`,
  `EuclideanGeometry.exists_zspan_shift_ncard_ge`,
  `EuclideanGeometry.volume_real_zspan_fundamentalDomain_smul`,
  `EuclideanGeometry.exists_separated_points_in_of_zspan`.
- **Planar hexagonal lattice specialization**:
  `EuclideanGeometry.exists_scaledPlanarHexLattice_shift_ncard_ge`,
  `EuclideanGeometry.exists_separated_points_planar`.
- **Lattice sphere-packing density bounds and witnesses**:
  `EuclideanGeometry.volume_unitBall_le_volume_zspan_fundamentalDomain`,
  `EuclideanGeometry.latticePackingDensity`,
  `EuclideanGeometry.latticePackingDensity_def`,
  `EuclideanGeometry.unitBall_div_fundamentalDomain_le_latticePackingDensity`,
  `EuclideanGeometry.latticePackingDensity_le_one`,
  `EuclideanGeometry.latticePackingDensity_pos`,
  `EuclideanGeometry.isSpherePacking_span_int_range_planarHexBasis`,
  `EuclideanGeometry.pi_div_two_mul_sqrt_three_le_latticePackingDensity_two`,
  `EuclideanGeometry.exists_not_isSpherePacking_zspan_fin_two`,
  `EuclideanGeometry.volume_zspan_fundamentalDomain_basisFun_lt_unitBall`.

## References

* N. Filonov, *On the P\'olya conjecture for the Neumann problem in planar convex domains*,
  arXiv:2309.01432 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section BlichfeldtAveraging

open scoped ENNReal Pointwise

variable {E : Type*} [AddGroup E] [MeasurableSpace E]
  {G : AddSubgroup E} [Countable G] {F : Set E} {μ : Measure E}
  [MeasurableConstVAdd G E] [VAddInvariantMeasure G E μ]

omit [MeasurableSpace E] in
private theorem encard_inter_add_eq (G : AddSubgroup E) (Ω : Set E) (b : E) :
    (Ω ∩ ((· + b) '' (G : Set E))).encard =
      ({g : G | (g : E) + b ∈ Ω}).encard := by
  have himg : Ω ∩ ((· + b) '' (G : Set E)) =
      (fun g : G ↦ (g : E) + b) '' {g : G | (g : E) + b ∈ Ω} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxΩ, g, hgG, rfl⟩
      exact ⟨⟨g, hgG⟩, hxΩ, rfl⟩
    · rintro ⟨⟨g, hgG⟩, hxΩ, rfl⟩
      exact ⟨hxΩ, g, hgG, rfl⟩
  rw [himg]
  exact Function.Injective.encard_image (fun g₁ g₂ h ↦ Subtype.ext (add_right_cancel h)) _

omit [Countable G] in
private theorem measurableSet_add_mem (g : G) {Ω : Set E} (hΩ : MeasurableSet Ω) :
    MeasurableSet {b : E | (g : E) + b ∈ Ω} := by
  have heq : {b : E | (g : E) + b ∈ Ω} = (g +ᵥ ·) ⁻¹' Ω := rfl
  rw [heq]
  exact hΩ.preimage (measurable_const_vadd g)

/-- **Blichfeldt Lattice Averaging Identity**: for a measurable set `Ω` and a countable additive
subgroup `G` with fundamental domain `F` for a `G`-invariant measure `μ`, integrating the
cardinality of `Ω ∩ (G + b)` over `b ∈ F` yields `μ Ω`. -/
theorem IsAddFundamentalDomain.lintegral_encard_inter_add
    (hF : IsAddFundamentalDomain G F μ) {Ω : Set E} (hΩm : MeasurableSet Ω) :
    ∫⁻ b in F, ((Ω ∩ ((· + b) '' (G : Set E))).encard : ℝ≥0∞) ∂μ = μ Ω := by
  simp_rw [encard_inter_add_eq]
  rw [lintegral_encard_setOf_eq_tsum (μ.restrict F) (fun g ↦ measurableSet_add_mem g hΩm)]
  have hset : ∀ g : G, {b : E | (g : E) + b ∈ Ω} = (-g) +ᵥ Ω := fun g ↦ by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, AddSubgroup.vadd_def, vadd_eq_add,
      AddSubgroup.coe_neg]
    exact ⟨fun hb ↦ ⟨(g : E) + b, hb, neg_add_cancel_left (g : E) b⟩,
      fun ⟨x, hx, hxb⟩ ↦ hxb ▸ (add_neg_cancel_left (g : E) x).symm ▸ hx⟩
  have hterm : ∀ g : G, (μ.restrict F) {b : E | (g : E) + b ∈ Ω} = μ (((-g) +ᵥ Ω) ∩ F) :=
    fun g ↦ by rw [Measure.restrict_apply (measurableSet_add_mem g hΩm), hset g]
  simp_rw [hterm]
  exact ((Equiv.neg G).tsum_eq (fun g : G ↦ μ ((g +ᵥ Ω) ∩ F))).trans
    (hF.measure_eq_tsum Ω).symm

/-- **Blichfeldt's Finite-Intersection Lower Bound**: if `Ω` and `F` have finite `μ`-measure and
`0 < μ F`, then some translate `G + b` (`b ∈ F`) meets `Ω` in finitely many points and at least
`μ.real Ω / μ.real F` points. -/
theorem IsAddFundamentalDomain.exists_mem_finite_and_div_le_ncard
    (hF : IsAddFundamentalDomain G F μ) {Ω : Set E} (hΩm : MeasurableSet Ω)
    (hΩfin : μ Ω < ⊤) (hFpos : 0 < μ F) (hFfin : μ F < ⊤) :
    ∃ b ∈ F, (Ω ∩ ((· + b) '' (G : Set E))).Finite ∧
      μ.real Ω / μ.real F ≤ ((Ω ∩ ((· + b) '' (G : Set E))).ncard : ℝ) := by
  let N : E → Set E := fun b ↦ Ω ∩ ((· + b) '' (G : Set E))
  have hmeas_enn : Measurable fun b : E ↦ ((N b).encard : ℝ≥0∞) := by
    have hfun : (fun b : E ↦ ((N b).encard : ℝ≥0∞)) =
        fun b ↦ ∑' g : G, Set.indicator {x : E | (g : E) + x ∈ Ω} (fun _ ↦ (1 : ℝ≥0∞)) b := by
      ext b
      simp only [N, encard_inter_add_eq, ← ENNReal.tsum_indicator_one]
      exact tsum_congr fun g ↦ by simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [hfun]
    exact Measurable.tsum fun g ↦
      measurable_const.indicator (measurableSet_add_mem g hΩm)
  have hint : ∫⁻ b in F, ((N b).encard : ℝ≥0∞) ∂μ = μ Ω :=
    hF.lintegral_encard_inter_add hΩm
  have hae_fin : ∀ᵐ b ∂(μ.restrict F), ((N b).encard : ℝ≥0∞) < ⊤ :=
    ae_lt_top hmeas_enn (hint.symm ▸ hΩfin.ne)
  have hFreal_pos : 0 < μ.real F := ENNReal.toReal_pos hFpos.ne' hFfin.ne
  by_cases hΩzero : μ.real Ω = 0
  · have hex : ∃ b ∈ F, ((N b).encard : ℝ≥0∞) < ⊤ := by
      by_contra hnone
      push Not at hnone
      have hsub : F ⊆ {b : E | ¬ ((N b).encard : ℝ≥0∞) < ⊤} := fun b hb ↦ by
        simp only [Set.mem_ofPred_eq, not_lt, top_le_iff]
        exact top_le_iff.mp (hnone b hb)
      have hzero : (μ.restrict F) {b : E | ¬ ((N b).encard : ℝ≥0∞) < ⊤} = 0 :=
        ae_iff.mp hae_fin
      have hF0 : μ F = 0 := by
        rw [← Measure.restrict_apply_self]
        exact measure_mono_null hsub hzero
      exact hFpos.ne' hF0
    rcases hex with ⟨b, hbF, hbfin⟩
    have hfin : (N b).Finite := Set.encard_lt_top_iff.mp (by simpa using hbfin)
    refine ⟨b, hbF, hfin, ?_⟩
    rw [hΩzero, zero_div]
    exact Nat.cast_nonneg _
  · have hΩreal_pos : 0 < μ.real Ω := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hΩzero)
    have hdiv_pos : 0 < μ.real Ω / μ.real F := div_pos hΩreal_pos hFreal_pos
    let k : ℕ := Nat.ceil (μ.real Ω / μ.real F)
    have hk_pos : 0 < k := Nat.ceil_pos.mpr hdiv_pos
    by_contra hnone
    push Not at hnone
    have hae_le : ∀ᵐ b ∂(μ.restrict F), ((N b).encard : ℝ≥0∞) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by
      have hsub : ∀ᵐ b ∂(μ.restrict F), b ∈ F ∧ ((N b).encard : ℝ≥0∞) < ⊤ :=
        (ae_restrict_mem₀ hF.nullMeasurableSet).and hae_fin
      refine hsub.mono fun b ⟨hbF, hbfin⟩ ↦ ?_
      have hfin : (N b).Finite := Set.encard_lt_top_iff.mp (by simpa using hbfin)
      have hlt : ((N b).ncard : ℝ) < μ.real Ω / μ.real F := hnone b hbF hfin
      have hlt_k : (N b).ncard < k := Nat.lt_ceil.mpr hlt
      have hle_m : (N b).ncard ≤ k - 1 := Nat.le_sub_one_of_lt hlt_k
      rw [← hfin.cast_ncard_eq]
      exact_mod_cast hle_m
    have hint_le : μ Ω ≤ ((k - 1 : ℕ) : ℝ≥0∞) * μ F := by
      calc μ Ω = ∫⁻ b in F, ((N b).encard : ℝ≥0∞) ∂μ := hint.symm
        _ ≤ ∫⁻ _ in F, ((k - 1 : ℕ) : ℝ≥0∞) ∂μ := lintegral_mono_ae hae_le
        _ = ((k - 1 : ℕ) : ℝ≥0∞) * μ F := by
          rw [setLIntegral_const, mul_comm]
    have hreal_le : μ.real Ω ≤ ((k - 1 : ℕ) : ℝ) * μ.real F := by
      have hne : ((k - 1 : ℕ) : ℝ≥0∞) * μ F ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin.ne
      have htoReal := ENNReal.toReal_mono hne hint_le
      rwa [← Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real] at htoReal
    have hk_lt : ((k - 1 : ℕ) : ℝ) < μ.real Ω / μ.real F := by
      have hk1 : (k : ℝ) - 1 < μ.real Ω / μ.real F := by
        linarith [Nat.ceil_lt_add_one hdiv_pos.le]
      rwa [Nat.cast_sub hk_pos, Nat.cast_one]
    have hstrict : ((k - 1 : ℕ) : ℝ) * μ.real F < μ.real Ω :=
      (lt_div_iff₀ hFreal_pos).mp hk_lt
    linarith

end BlichfeldtAveraging

end MeasureTheory

namespace EuclideanGeometry

open scoped Pointwise

/-! ### Euclidean `ZSpan` lattice specialization -/

section ZSpanBlichfeldt

/-- The fundamental domain of any `ℝ`-basis of `ℝ^d` has positive Lebesgue volume. -/
theorem volume_pos_zspan_fundamentalDomain {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    0 < MeasureTheory.volume (ZSpan.fundamentalDomain v) :=
  pos_iff_ne_zero.mpr (ZSpan.measure_fundamentalDomain_ne_zero v)

/-- The fundamental domain of any `ℝ`-basis of `ℝ^d` has finite Lebesgue volume. -/
theorem volume_lt_top_zspan_fundamentalDomain {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.volume (ZSpan.fundamentalDomain v) < ⊤ :=
  (ZSpan.fundamentalDomain_isBounded v).measure_lt_top

/-- `ZSpan.fundamentalDomain v` is an additive fundamental domain for the `ℤ`-span of `v`. -/
theorem isAddFundamentalDomain_zspan {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.IsAddFundamentalDomain (Submodule.span ℤ (Set.range v)).toAddSubgroup
      (ZSpan.fundamentalDomain v) MeasureTheory.volume :=
  ZSpan.isAddFundamentalDomain' v MeasureTheory.volume

/-- **Euclidean `ZSpan` Blichfeldt Shift Bound**: for any measurable `Ω ⊆ ℝ^d` of finite volume
and basis `v`, some shift `b ∈ ZSpan.fundamentalDomain v` meets `Ω` in finitely many lattice points
and at least `volume.real Ω / volume.real (ZSpan.fundamentalDomain v)` points. -/
theorem exists_zspan_shift_ncard_ge {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩfin : MeasureTheory.volume Ω < ⊤) :
    ∃ b ∈ ZSpan.fundamentalDomain v,
      (Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range v) : Set _))).Finite ∧
      MeasureTheory.volume.real Ω / MeasureTheory.volume.real (ZSpan.fundamentalDomain v) ≤
        ((Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range v) : Set _))).ncard : ℝ) := by
  let _ : Countable (Submodule.span ℤ (Set.range v)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range v)))
  exact (isAddFundamentalDomain_zspan v).exists_mem_finite_and_div_le_ncard hΩm hΩfin
    (volume_pos_zspan_fundamentalDomain v) (volume_lt_top_zspan_fundamentalDomain v)

/-- Scaling every vector of a basis `v` of `ℝ^d` by `r > 0` multiplies the covolume by `r ^ d`. -/
theorem volume_real_zspan_fundamentalDomain_smul {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real
        (ZSpan.fundamentalDomain (v.unitsSMul fun _ ↦ Units.mk0 r hr.ne')) =
      r ^ d * MeasureTheory.volume.real (ZSpan.fundamentalDomain v) := by
  let w : Fin d → ℝˣ := fun _ ↦ Units.mk0 r hr.ne'
  rw [ZSpan.measureReal_fundamentalDomain (v.unitsSMul w) MeasureTheory.volume v,
    Module.Basis.det_apply]
  have hmat : v.toMatrix (v.unitsSMul w) = Matrix.diagonal (fun _ : Fin d ↦ r) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
      Units.val_mk0, map_smul, Module.Basis.repr_self, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    abs_of_nonneg (pow_nonneg hr.le d)]

private theorem coe_span_int_range_unitsSMul {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    (Submodule.span ℤ (Set.range (v.unitsSMul fun _ ↦ Units.mk0 r hr.ne')) :
      Set (EuclideanSpace ℝ (Fin d))) =
      r • (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_smul_set, Submodule.mem_span_range_iff_exists_fun,
    Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨∑ i, z i • v i, ⟨z, rfl⟩, ?_⟩
    simp only [Finset.smul_sum, smul_comm r]
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by simp only [Finset.smul_sum, smul_comm r]⟩

/-- **Separated Lattice Points in Measurable Sets**: if the `ℤ`-span of `v` is a unit-radius
sphere packing in `ℝ^d`, `r > 0`, and `Ω ⊆ ℝ^d` is measurable of finite volume, then `Ω` contains
`l ≥ volume.real Ω / (r ^ d * volume.real (ZSpan.fundamentalDomain v))` points at pairwise distance
at least `2 * r`. -/
theorem exists_separated_points_in_of_zspan {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hv : IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩfin : MeasureTheory.volume Ω < ⊤) :
    ∃ (l : ℕ) (x : Fin l → EuclideanSpace ℝ (Fin d)),
      (∀ i, x i ∈ Ω) ∧
      (∀ i j, i ≠ j → 2 * r ≤ dist (x i) (x j)) ∧
      MeasureTheory.volume.real Ω /
          (r ^ d * MeasureTheory.volume.real (ZSpan.fundamentalDomain v)) ≤ (l : ℝ) := by
  let vr := v.unitsSMul fun _ ↦ Units.mk0 r hr.ne'
  obtain ⟨b, _, hfin, hcard⟩ := exists_zspan_shift_ncard_ge vr hΩm hΩfin
  rw [volume_real_zspan_fundamentalDomain_smul v hr] at hcard
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range vr) : Set (EuclideanSpace ℝ (Fin d))))
  have hpack_vr : IsSpherePacking r
      (Submodule.span ℤ (Set.range vr) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_span_int_range_unitsSMul v hr]
    simpa only [mul_one] using hv.image_smul hr
  have hpack_S : IsSpherePacking r S :=
    (hpack_vr.image_isometry (isometry_add_right b)).mono Set.inter_subset_right
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin d))) = S := hfin.coe_toFinset
  have hF_card : F.card = S.ncard := by rw [← hF_coe, Set.ncard_coe_finset]
  let σ : Fin S.ncard ≃ F := (Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans hF_card)).symm
  refine ⟨S.ncard, fun i ↦ (σ i : EuclideanSpace ℝ (Fin d)), ?_, ?_, hcard⟩
  · intro i
    have hi : (σ i : EuclideanSpace ℝ (Fin d)) ∈ S := hfin.mem_toFinset.mp (σ i).property
    exact hi.1
  · intro i j hij
    have hi : (σ i : EuclideanSpace ℝ (Fin d)) ∈ S := hfin.mem_toFinset.mp (σ i).property
    have hj : (σ j : EuclideanSpace ℝ (Fin d)) ∈ S := hfin.mem_toFinset.mp (σ j).property
    have hne : (σ i : EuclideanSpace ℝ (Fin d)) ≠ (σ j : EuclideanSpace ℝ (Fin d)) :=
      fun h ↦ hij (σ.injective (Subtype.ext h))
    exact hpack_S.dist_le hi hj hne

end ZSpanBlichfeldt

/-! ### Planar hexagonal lattice specialization -/

section PlanarHexBlichfeldt

private theorem volume_real_planarHexFundamentalDomain :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain planarHexBasis) = 2 * Real.sqrt 3 := by
  rw [← planarHexFundamentalDomain_def, MeasureTheory.measureReal_def,
    volume_planarHexFundamentalDomain, ENNReal.toReal_ofReal (by positivity)]

private theorem span_int_range_planarHexBasis_smul {r : ℝ} (hr : 0 < r) :
    (Submodule.span ℤ (Set.range (planarHexBasis.unitsSMul fun _ ↦ Units.mk0 r hr.ne')) :
      Set (EuclideanSpace ℝ (Fin 2))) = scaledPlanarHexLattice (2 * r) := by
  rw [coe_span_int_range_unitsSMul planarHexBasis hr, coe_span_int_range_planarHexBasis,
    scaledPlanarHexLattice_eq_smul, show 2 * r / 2 = r by ring]

/-- **Planar Hexagonal Blichfeldt Shift Bound**: for `r > 0` and measurable `Ω ⊆ ℝ²` of finite
volume, some shift of `scaledPlanarHexLattice (2 * r)` meets `Ω` in finitely many points and at
least `volume.real Ω / (2 * √3 * r ^ 2)` points. -/
theorem exists_scaledPlanarHexLattice_shift_ncard_ge {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩm : MeasurableSet Ω) (hΩfin : MeasureTheory.volume Ω < ⊤) :
    ∃ b : EuclideanSpace ℝ (Fin 2),
      (Ω ∩ ((· + b) '' scaledPlanarHexLattice (2 * r))).Finite ∧
      MeasureTheory.volume.real Ω / (2 * Real.sqrt 3 * r ^ 2) ≤
        ((Ω ∩ ((· + b) '' scaledPlanarHexLattice (2 * r))).ncard : ℝ) := by
  let vr := planarHexBasis.unitsSMul fun _ ↦ Units.mk0 r hr.ne'
  obtain ⟨b, _, hfin, hcard⟩ := exists_zspan_shift_ncard_ge vr hΩm hΩfin
  rw [span_int_range_planarHexBasis_smul hr] at hfin hcard
  rw [volume_real_zspan_fundamentalDomain_smul planarHexBasis hr,
    volume_real_planarHexFundamentalDomain] at hcard
  refine ⟨b, hfin, ?_⟩
  rwa [show 2 * Real.sqrt 3 * r ^ 2 = r ^ 2 * (2 * Real.sqrt 3) by ring]

/-- **Planar Separated Points**: for `r > 0` and measurable `Ω ⊆ ℝ²` of finite volume, `Ω`
contains `l ≥ volume.real Ω / (2 * √3 * r ^ 2)` points at pairwise distance at least `2 * r`. -/
theorem exists_separated_points_planar {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩm : MeasurableSet Ω) (hΩfin : MeasureTheory.volume Ω < ⊤) :
    ∃ (l : ℕ) (x : Fin l → EuclideanSpace ℝ (Fin 2)),
      (∀ i, x i ∈ Ω) ∧
      (∀ i j, i ≠ j → 2 * r ≤ dist (x i) (x j)) ∧
      MeasureTheory.volume.real Ω / (2 * Real.sqrt 3 * r ^ 2) ≤ (l : ℝ) := by
  have hpack : IsSpherePacking 1
      (Submodule.span ℤ (Set.range planarHexBasis) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_span_int_range_planarHexBasis]
    exact isSpherePacking_planarHexLattice
  obtain ⟨l, x, hxΩ, hxdist, hl⟩ :=
    exists_separated_points_in_of_zspan planarHexBasis hpack hr hΩm hΩfin
  rw [volume_real_planarHexFundamentalDomain] at hl
  refine ⟨l, x, hxΩ, hxdist, ?_⟩
  rwa [show 2 * Real.sqrt 3 * r ^ 2 = r ^ 2 * (2 * Real.sqrt 3) by ring]

end PlanarHexBlichfeldt

/-! ### Lattice sphere-packing covolume density bounds -/

section LatticePackingDensity

/-- **Unit-Ball vs Covolume Inequality**: for any basis `v` of `ℝ^d` whose `ℤ`-span is a
unit-radius sphere packing, the volume of the unit open ball is at most the covolume
`volume (ZSpan.fundamentalDomain v)`. -/
theorem volume_unitBall_le_volume_zspan_fundamentalDomain {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hv : IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d)))) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      MeasureTheory.volume (ZSpan.fundamentalDomain v) := by
  let _ : Countable (Submodule.span ℤ (Set.range v)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range v)))
  let hF := isAddFundamentalDomain_zspan v
  refine hF.measure_le_of_pairwise_disjoint measurableSet_ball.nullMeasurableSet ?_
  intro g₁ g₂ hne
  dsimp only [Function.onFun]
  refine Disjoint.aedisjoint ?_
  rw [Set.disjoint_left]
  rintro x ⟨hx₁, _⟩ ⟨hx₂, _⟩
  rw [Set.mem_vadd_set] at hx₁ hx₂
  rcases hx₁ with ⟨y₁, hy₁, hxy₁⟩
  rcases hx₂ with ⟨y₂, hy₂, hxy₂⟩
  rw [AddSubgroup.vadd_def, vadd_eq_add] at hxy₁ hxy₂
  have hd₁ : dist x (g₁ : EuclideanSpace ℝ (Fin d)) < 1 := by
    rw [← hxy₁, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hy₁
  have hd₂ : dist x (g₂ : EuclideanSpace ℝ (Fin d)) < 1 := by
    rw [← hxy₂, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hy₂
  have htri : dist (g₁ : EuclideanSpace ℝ (Fin d)) (g₂ : EuclideanSpace ℝ (Fin d)) < 2 := by
    calc dist (g₁ : EuclideanSpace ℝ (Fin d)) (g₂ : EuclideanSpace ℝ (Fin d))
        ≤ dist (g₁ : EuclideanSpace ℝ (Fin d)) x +
            dist x (g₂ : EuclideanSpace ℝ (Fin d)) := dist_triangle _ x _
      _ = dist x (g₁ : EuclideanSpace ℝ (Fin d)) +
            dist x (g₂ : EuclideanSpace ℝ (Fin d)) := by rw [dist_comm]
      _ < 1 + 1 := add_lt_add hd₁ hd₂
      _ = 2 := by norm_num
  have hpack : 2 * 1 ≤ dist (g₁ : EuclideanSpace ℝ (Fin d)) (g₂ : EuclideanSpace ℝ (Fin d)) :=
    hv.dist_le g₁.property g₂.property fun h ↦ hne (Subtype.ext h)
  linarith

/-- The supremum of unit-ball sphere packing densities over all lattice bases in `ℝ^d`. -/
noncomputable def latticePackingDensity (d : ℕ) : ℝ :=
  sSup {ρ : ℝ | ∃ v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) ∧
      ρ = MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        MeasureTheory.volume.real (ZSpan.fundamentalDomain v)}

theorem latticePackingDensity_def (d : ℕ) :
    latticePackingDensity d =
      sSup {ρ : ℝ | ∃ v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) ∧
          ρ = MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
            MeasureTheory.volume.real (ZSpan.fundamentalDomain v)} := rfl

private theorem latticePackingDensity_set_le_one {d : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ {ρ : ℝ | ∃ v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) ∧
        ρ = MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
          MeasureTheory.volume.real (ZSpan.fundamentalDomain v)}) : ρ ≤ 1 := by
  rcases hρ with ⟨v, hv, rfl⟩
  have hFpos : 0 < MeasureTheory.volume.real (ZSpan.fundamentalDomain v) :=
    ENNReal.toReal_pos (volume_pos_zspan_fundamentalDomain v).ne'
      (volume_lt_top_zspan_fundamentalDomain v).ne
  have hle : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      MeasureTheory.volume.real (ZSpan.fundamentalDomain v) :=
    ENNReal.toReal_mono (volume_lt_top_zspan_fundamentalDomain v).ne
      (volume_unitBall_le_volume_zspan_fundamentalDomain v hv)
  exact (div_le_one hFpos).mpr hle

private theorem bddAbove_latticePackingDensity_set (d : ℕ) :
    BddAbove {ρ : ℝ | ∃ v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d))) ∧
        ρ = MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
          MeasureTheory.volume.real (ZSpan.fundamentalDomain v)} :=
  ⟨1, fun _ hρ ↦ latticePackingDensity_set_le_one hρ⟩

/-- Every unit-radius sphere-packing lattice in `ℝ^d` has density at most
`latticePackingDensity d`. -/
theorem unitBall_div_fundamentalDomain_le_latticePackingDensity {d : ℕ}
    (v : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hv : IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin d)))) :
    MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        MeasureTheory.volume.real (ZSpan.fundamentalDomain v) ≤
      latticePackingDensity d :=
  le_csSup (bddAbove_latticePackingDensity_set d) ⟨v, hv, rfl⟩

/-- The lattice sphere packing density in `ℝ^d` is at most `1`. -/
theorem latticePackingDensity_le_one (d : ℕ) : latticePackingDensity d ≤ 1 :=
  Real.sSup_le (fun _ hρ ↦ latticePackingDensity_set_le_one hρ) (by norm_num)

private noncomputable def stdTwoScaledBasis (d : ℕ) :
    Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.unitsSMul fun _ ↦ Units.mk0 2 (by norm_num)

private theorem isSpherePacking_stdTwoScaledBasis (d : ℕ) :
    IsSpherePacking 1 (Submodule.span ℤ (Set.range (stdTwoScaledBasis d)) :
      Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isSpherePacking_iff]
  refine ⟨by norm_num, fun x hx y hy hxy ↦ ?_⟩
  have hsub : x - y ∈ Submodule.span ℤ (Set.range (stdTwoScaledBasis d)) :=
    Submodule.sub_mem _ hx hy
  rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hsub with ⟨z, hz⟩
  have hne : z ≠ 0 := by
    intro hz0
    apply hxy
    apply sub_eq_zero.mp
    rw [← hz, hz0]
    simp
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, z i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hne (funext hnone)
  have hcoord : (x - y) i₀ = 2 * (z i₀ : ℝ) := by
    rw [← hz, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin d,
        ((z j • stdTwoScaledBasis d j : EuclideanSpace ℝ (Fin d)).ofLp i₀) =
          if j = i₀ then 2 * (z i₀ : ℝ) else 0 := by
      intro j
      simp only [stdTwoScaledBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        ← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_toBasis]
      change (z j : ℝ) * (2 * (PiLp.basisFun 2 ℝ (Fin d) j : EuclideanSpace ℝ (Fin d)) i₀) = _
      rw [PiLp.basisFun_apply]
      by_cases hij : j = i₀
      · subst hij; simp [mul_comm]
      · simp [hij, Ne.symm hij]
    simp [hterm]
  have habs : (1 : ℤ) ≤ |z i₀| := Int.one_le_abs hi₀
  have hreal : (2 : ℝ) ≤ |(x - y) i₀| := by
    rw [hcoord, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have habs' : (1 : ℝ) ≤ |(z i₀ : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast habs
    linarith
  have hnorm : |(x - y) i₀| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i₀
  dsimp only
  rw [dist_eq_norm]
  linarith

/-- For every dimension `d : ℕ`, the lattice sphere packing density is strictly positive. -/
theorem latticePackingDensity_pos (d : ℕ) : 0 < latticePackingDensity d := by
  have hball_pos : 0 < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hball_lt_top : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have hball_real : 0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  have hdom_real : 0 < MeasureTheory.volume.real
      (ZSpan.fundamentalDomain (stdTwoScaledBasis d)) :=
    ENNReal.toReal_pos (volume_pos_zspan_fundamentalDomain _).ne'
      (volume_lt_top_zspan_fundamentalDomain _).ne
  have hpos : 0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
      MeasureTheory.volume.real (ZSpan.fundamentalDomain (stdTwoScaledBasis d)) :=
    div_pos hball_real hdom_real
  exact hpos.trans_le (unitBall_div_fundamentalDomain_le_latticePackingDensity
    (stdTwoScaledBasis d) (isSpherePacking_stdTwoScaledBasis d))

end LatticePackingDensity

/-! ### Non-vacuity and sharpness witnesses on `ℝ²` -/

section Witnesses

/-- Positive witness in `ℝ²`: the `ℤ`-span of `planarHexBasis` is a unit-radius sphere packing.
-/
theorem isSpherePacking_span_int_range_planarHexBasis :
    IsSpherePacking 1
      (Submodule.span ℤ (Set.range planarHexBasis) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_span_int_range_planarHexBasis]
  exact isSpherePacking_planarHexLattice

/-- Positive lower bound in `ℝ²`: the planar hexagonal lattice witnesses
`π / (2 * √3) ≤ latticePackingDensity 2`. -/
theorem pi_div_two_mul_sqrt_three_le_latticePackingDensity_two :
    Real.pi / (2 * Real.sqrt 3) ≤ latticePackingDensity 2 := by
  have hle := unitBall_div_fundamentalDomain_le_latticePackingDensity planarHexBasis
    isSpherePacking_span_int_range_planarHexBasis
  have hball : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Real.pi := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  rwa [hball, volume_real_planarHexFundamentalDomain] at hle

/-- Negative witness in `ℝ²`: the standard orthonormal basis generates `ℤ²`, which is not a
unit-radius sphere packing. -/
theorem exists_not_isSpherePacking_zspan_fin_two :
    ∃ v : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, fun h ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) :
        Set (EuclideanSpace ℝ (Fin 2))) := Submodule.zero_mem _
  have hv0 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 ∈
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) :
        Set (EuclideanSpace ℝ (Fin 2))) := Submodule.subset_span ⟨0, rfl⟩
  have hne : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0
  have hdist := h.dist_le hv0 h0 hne
  have hnorm : dist ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) 0 = 1 := by
    rw [dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  linarith

/-- Sharpness witness in `ℝ²`: without `IsSpherePacking 1`, the standard `ℤ²` fundamental domain
has strictly smaller volume than the unit open disk (`1 < π`). -/
theorem volume_zspan_fundamentalDomain_basisFun_lt_unitBall :
    MeasureTheory.volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) <
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hpre : WithLp.toLp 2 ⁻¹' ZSpan.fundamentalDomain b =
      ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 2)) := by
    ext c
    simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, b, EuclideanSpace.basisFun_toBasis]
    rfl
  have hdom : MeasureTheory.volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet, hpre,
      ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  rw [hdom, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff Real.pi_pos]
  linarith [Real.pi_gt_three]

end Witnesses

end EuclideanGeometry
