module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Asymptotic Volumes and Brunn–Minkowski Concavity for Newton–Okounkov Bodies

Building on `VolumeAsymptotics.Series`, this module proves the Khovanskii–Lazarsfeld–Mustaţă
asymptotic volume theorem (in both graded-semigroup and graded-linear-series forms), verifies the
Euclidean volume `(d!)⁻¹` of the standard coordinate simplex via the lexicographic flag valuation
on `MvPolynomial (Fin d) k`, and establishes Brunn–Minkowski `1 / d`-concavity and log-concavity
for pointed-cone fiber slices and Newton–Okounkov bodies.

## Main declarations

* `AddSubmonoid.finite_gradedLevel_of_isBounded`,
  `AddSubmonoid.isBoundedUnder_ncard_gradedLevel_div_pow`,
  `AddSubmonoid.isCoboundedUnder_ncard_gradedLevel_div_pow`,
  `AddSubmonoid.limsup_ncard_gradedLevel_div_pow_le_volume_real`,
  `AddSubmonoid.limsup_ennreal_ncard_gradedLevel_div_pow_le_volume`,
  `AddSubmonoid.tendsto_ncard_gradedLevel_div_pow_volume_real`.
* `AlgebraValuation.tendsto_finrank_div_pow_div_factorial_of_addEquiv`,
  `AlgebraValuation.tendsto_finrank_div_pow_div_factorial`.
* `MvPolynomial.seriesNewtonOkounkovBody_restrictTotalDegree_lexFlagValuation`,
  `MvPolynomial.tendsto_finrank_restrictTotalDegree_div_pow_div_factorial`,
  `MvPolynomial.volume_real_stdSimplex_eq_inv_factorial`,
  `MvPolynomial.volume_stdSimplex_eq_one_div_factorial`.
* `PointedCone.fiberSlice`, `PointedCone.fiberSlice_def`, `PointedCone.mem_fiberSlice_iff`,
  `PointedCone.zero_mem_fiberSlice_zero`, `PointedCone.smul_fiberSlice_subset`,
  `PointedCone.fiberSlice_add_subset`, `PointedCone.smul_fiberSlice_add_smul_fiberSlice_subset`,
  `PointedCone.convex_fiberSlice`, `PointedCone.fiberSlice_mono`,
  `PointedCone.nullMeasurableSet_fiberSlice`, `PointedCone.mul_volume_rpow_fiberSlice_add_le`,
  `PointedCone.volume_rpow_fiberSlice_add_le`,
  `PointedCone.mul_volume_real_rpow_fiberSlice_add_le`,
  `PointedCone.volume_rpow_mul_volume_rpow_fiberSlice_le`,
  `PointedCone.volume_real_rpow_mul_volume_real_rpow_fiberSlice_le`.
* `AddSubmonoid.newtonOkounkovBody_eq_fiberSlice_closure_okounkovCone`,
  `AddSubmonoid.volume_rpow_newtonOkounkovBody_add_le`,
  `AddSubmonoid.volume_real_rpow_newtonOkounkovBody_add_le`,
  `AddSubmonoid.volume_real_rpow_newtonOkounkovBody_add_le_of_isBounded`,
  `AlgebraValuation.gradedLevel_seriesSemigroup_add_subset_of_mul_le`,
  `AlgebraValuation.volume_real_rpow_seriesNewtonOkounkovBody_add_le`.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

/-! ### 1. Khovanskii–Lazarsfeld–Mustaţă Asymptotic Volume Theorem -/

private noncomputable abbrev stdIntLattice (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

private noncomputable abbrev latticeInter {d : ℕ} (K : Set (Fin d → ℝ)) (m : ℕ) : Set (Fin d → ℝ) :=
  K ∩ (m : ℝ)⁻¹ • (stdIntLattice d : Set (Fin d → ℝ))

private lemma intPiCastAddHom_injective (d : ℕ) : Function.Injective (intPiCastAddHom d) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

private lemma range_intPiCastAddHom_eq_zspan (d : ℕ) :
    Set.range (intPiCastAddHom d) = (stdIntLattice d : Set (Fin d → ℝ)) := by
  ext v; rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom]
  refine ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx ▸ intPiCastAddHom_apply d x i⟩, fun h ↦ ?_⟩
  choose x hx using h; exact ⟨x, funext fun i ↦ (intPiCastAddHom_apply d x i).trans (hx i)⟩

private lemma exists_sub_of_closure_eq_top {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {S : AddSubmonoid M} {φ : M →+ G} (hgen : AddSubgroup.closure (φ '' (S : Set M)) = ⊤) (z : G) :
    ∃ a ∈ S, ∃ b ∈ S, φ a - φ b = z := by
  let H : AddSubgroup G := {
    carrier := {w | ∃ a ∈ S, ∃ b ∈ S, φ a - φ b = w}
    zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
    add_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦ ⟨a₁ + a₂, S.add_mem ha₁ ha₂,
      b₁ + b₂, S.add_mem hb₁ hb₂, by rw [map_add, map_add, add_sub_add_comm, h₁, h₂]⟩
    neg_mem' := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← h, neg_sub]⟩ }
  have hle : AddSubgroup.closure (φ '' (S : Set M)) ≤ H := (AddSubgroup.closure_le H).mpr
    fun _ ⟨a, ha, h⟩ ↦ ⟨a, ha, 0, S.zero_mem, by rw [map_zero, sub_zero, h]⟩
  exact (SetLike.ext_iff.mp (top_unique (hgen ▸ hle)) z).mpr trivial

private lemma tendsto_lattice_inter_card_div_pow {d : ℕ} {K : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded K) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    Tendsto (fun m : ℕ ↦ (Nat.card ↑(latticeInter K m) : ℝ) / (m : ℝ) ^ d)
      atTop (nhds (volume.real K)) := by
  simpa using tendsto_card_div_pow_atTop_volume K hbdd hcl.measurableSet (hconv.addHaar_frontier _)
namespace AddSubmonoid
section VolumeAsymptotics
private lemma scaledLevel_subset_prod {M E α : Type*} [AddCommMonoid M] [AddCommMonoid E]
    [Module ℝ E] (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {t : Finset α} {f : α → ℕ}
    (hf : ∀ j ∈ t, 1 ≤ f j) {i : α} (hi : i ∈ t) :
    S.scaledLevel ι (f i) ⊆ S.scaledLevel ι (∏ j ∈ t, f j) := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f hi; have hp : 0 < ∏ j ∈ t, f j := Finset.prod_pos hf
  rw [hk, mul_comm]; exact S.scaledLevel_subset_mul ι (hf i hi)
    (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega)
section UpperBound
variable {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
private noncomputable abbrev zBody (S : AddSubmonoid ((Fin d → ℤ) × ℕ)) : Set (Fin d → ℝ) :=
  S.newtonOkounkovBody (intPiCastAddHom d)

private lemma finite_and_ncard_le_natCard_inter
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) {m : ℕ} (hm : 1 ≤ m) :
    (S.gradedLevel m).Finite ∧ (S.gradedLevel m).ncard ≤ Nat.card ↑(latticeInter (zBody S) m) := by
  have hminv : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hfin_inter : (latticeInter (zBody S) m).Finite := by
    rw [latticeInter, ← Submodule.coe_pointwise_smul, ZSpan.smul _ hminv]
    exact ZSpan.setFinite_inter _ (S.isBounded_newtonOkounkovBody hbdd)
  let φ : (Fin d → ℤ) → (Fin d → ℝ) := fun x ↦ (m : ℝ)⁻¹ • intPiCastAddHom d x
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    intPiCastAddHom_injective d (smul_right_injective (Fin d → ℝ) hminv hxy)
  have hmaps : MapsTo φ (S.gradedLevel m) (latticeInter (zBody S) m) := fun x hx ↦
    ⟨S.rescaledPoints_subset_newtonOkounkovBody _
      (S.scaledLevel_subset_rescaledPoints _ hm (mem_scaledLevel_iff.mpr ⟨x, hx, rfl⟩)),
      range_intPiCastAddHom_eq_zspan d ▸ smul_mem_smul_set ⟨x, rfl⟩⟩
  refine ⟨(hfin_inter.preimage hφ_inj.injOn).subset hmaps, ?_⟩
  rw [← Set.ncard_image_of_injective _ hφ_inj, ← Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hmaps.image_subset hfin_inter

/-- Bounded `S.rescaledPoints (intPiCastAddHom d)` implies `(S.gradedLevel m).Finite` (`1 ≤ m`). -/
theorem finite_gradedLevel_of_isBounded
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) {m : ℕ} (hm : 1 ≤ m) :
    (S.gradedLevel m).Finite := (finite_and_ncard_le_natCard_inter hbdd hm).1

private lemma tendsto_body_lattice_card_div_pow
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    Tendsto (fun m : ℕ ↦ (Nat.card ↑(latticeInter (zBody S) m) : ℝ) / (m : ℝ) ^ d)
      atTop (nhds (volume.real (zBody S))) :=
  tendsto_lattice_inter_card_div_pow (S.isBounded_newtonOkounkovBody hbdd)
    (S.isClosed_newtonOkounkovBody _) (S.convex_newtonOkounkovBody _)

private lemma eventually_div_pow_le
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d) ≤ᶠ[atTop]
      fun m : ℕ ↦ (Nat.card ↑(latticeInter (zBody S) m) : ℝ) / (m : ℝ) ^ d := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  gcongr; exact (finite_and_ncard_le_natCard_inter hbdd hm).2

/-- Bounded `S.rescaledPoints (intPiCastAddHom d)` bounds `|(S)_m| / m ^ d` above along `atTop`. -/
theorem isBoundedUnder_ncard_gradedLevel_div_pow
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d) :=
  (tendsto_body_lattice_card_div_pow hbdd).isBoundedUnder_le.mono_le (eventually_div_pow_le hbdd)

/-- The ratio `|(S)_m| / m ^ d` is cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_ncard_gradedLevel_div_pow :
    IsCoboundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ by positivity)

/-- **Asymptotic upper bound (`ℝ`)**: `limsup |(S)_m| / m ^ d ≤ volume.real (Δ(S))`. -/
theorem limsup_ncard_gradedLevel_div_pow_le_volume_real
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    limsup (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d) atTop ≤
      volume.real (S.newtonOkounkovBody (intPiCastAddHom d)) := by
  rw [← (tendsto_body_lattice_card_div_pow hbdd).limsup_eq]
  exact limsup_le_limsup (eventually_div_pow_le hbdd) isCoboundedUnder_ncard_gradedLevel_div_pow
    (tendsto_body_lattice_card_div_pow hbdd).isBoundedUnder_le

/-- **Asymptotic lattice-point upper bound (`ℝ≥0∞`)**: `limsup |(S)_m| / m ^ d ≤ volume (Δ(S))`. -/
theorem limsup_ennreal_ncard_gradedLevel_div_pow_le_volume
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    limsup (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ≥0∞) / (m : ℝ≥0∞) ^ d) atTop ≤
      volume (S.newtonOkounkovBody (intPiCastAddHom d)) := by
  let g : ℕ → ℝ := fun m ↦ (Nat.card ↑(latticeInter (zBody S) m) : ℝ) / (m : ℝ) ^ d
  have hfin : volume (zBody S) ≠ ⊤ := (S.isBounded_newtonOkounkovBody hbdd).measure_lt_top.ne
  have hg_enn : Tendsto (fun m ↦ ENNReal.ofReal (g m)) atTop (nhds (volume (zBody S))) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal hfin] using
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_body_lattice_card_div_pow hbdd)
  rw [← hg_enn.limsup_eq]; refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1, eventually_div_pow_le hbdd] with m hm hle
  rw [show ((S.gradedLevel m).ncard : ℝ≥0∞) / (m : ℝ≥0∞) ^ d =
      ENNReal.ofReal (((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d) by
    rw [ENNReal.ofReal_div_of_pos (pow_pos (Nat.cast_pos.mpr hm) d), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]]
  exact ENNReal.ofReal_le_ofReal hle

private lemma exists_level_volume_gt
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b < volume.real (S.newtonOkounkovBody (intPiCastAddHom d))) :
    ∃ q : ℕ, 1 ≤ q ∧ b < volume.real (convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q)) := by
  classical
  set ι := intPiCastAddHom d; set Δ := S.newtonOkounkovBody ι; set C₀ := S.newtonOkounkovCore ι
  have hvol_pos : 0 < volume Δ := pos_iff_ne_zero.mpr fun h0 ↦ by
    have := lt_of_le_of_lt hb0 hb; simp [Measure.real, h0] at this
  have haff_Δ : affineSpan ℝ Δ = ⊤ :=
    ((S.convex_newtonOkounkovBody ι).addHaar_pos_iff_affineSpan_eq_top).mp hvol_pos
  have haff_C₀ : affineSpan ℝ C₀ = ⊤ := top_unique (haff_Δ ▸ affineSpan_le.mpr
    ((S.newtonOkounkovBody_def ι).trans_subset (closure_minimal (subset_affineSpan ℝ C₀)
      (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ C₀)))))
  obtain ⟨p₀, hp₀⟩ :=
    ((S.convex_newtonOkounkovCore ι).interior_nonempty_iff_affineSpan_eq_top).mpr haff_C₀
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨k₀, hb_lam⟩ := ((tendsto_order.mp (by
    simpa only [one_pow, one_mul] using (h1.pow d).mul_const (volume.real Δ))).1 b hb).exists
  let lam : ℝ := 1 - 1 / ((k₀ : ℝ) + 2); have hlam1 : lam < 1 := sub_lt_self 1 (by positivity)
  have hlam0 : 0 < lam := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k₀]))
  let K₀ : Set (Fin d → ℝ) := ((1 - lam) • p₀) +ᵥ (lam • Δ)
  have hK₀_sub : K₀ ⊆ interior C₀ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact
      (S.convex_newtonOkounkovCore ι).combo_interior_closure_mem_interior hp₀
        ((S.newtonOkounkovBody_def ι) ▸ hx) (sub_pos.mpr hlam1) hlam0.le (sub_add_cancel 1 lam)
  have hK₀_vol : volume.real K₀ = lam ^ d * volume.real Δ := by
    rw [measureReal_def, measure_vadd, Measure.addHaar_smul_of_nonneg volume hlam0.le]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam0.le d), ← measureReal_def]
  have hcover : interior C₀ ⊆
      ⋃ q : {q : ℕ // 1 ≤ q}, interior (convexHull ℝ (S.scaledLevel ι q.val)) := fun z hz ↦ by
    obtain ⟨B_aff, hzB, hBC⟩ :=
      exists_mem_interior_convexHull_affineBasis (isOpen_interior.mem_nhds hz)
    let hfin_B := Set.finite_range B_aff; let Rf : Finset (Fin d → ℝ) := hfin_B.toFinset
    have hRf : ∀ u : Rf, ∃ q : ℕ, 1 ≤ q ∧ u.val ∈ convexHull ℝ (S.scaledLevel ι q) := fun u ↦ by
      have huC : u.val ∈ S.newtonOkounkovCore ι := ((subset_convexHull ℝ _).trans
        (hBC.trans interior_subset)) (hfin_B.mem_toFinset.mp u.property)
      rw [S.newtonOkounkovCore_eq_iUnion_convexHull ι, mem_iUnion₂] at huC
      obtain ⟨q, hq, huq⟩ := huC; exact ⟨q, hq, huq⟩
    choose qf hqf1 hqf_mem using hRf
    refine mem_iUnion.mpr ⟨⟨∏ u : Rf, qf u, Nat.succ_le_of_lt (Finset.prod_pos fun u _ ↦ hqf1 u)⟩,
      interior_mono (convexHull_min (fun v hv ↦ ?_) (convex_convexHull ℝ _)) hzB⟩
    let u : Rf := ⟨v, hfin_B.mem_toFinset.mpr hv⟩
    exact convexHull_mono (S.scaledLevel_subset_prod ι (fun w _ ↦ hqf1 w) (Finset.mem_univ u))
      (hqf_mem u)
  obtain ⟨t, ht⟩ := (((S.isCompact_newtonOkounkovBody hbdd).smul lam).vadd
    ((1 - lam) • p₀)).elim_finite_subcover _ (fun _ ↦ isOpen_interior) (hK₀_sub.trans hcover)
  let q : ℕ := ∏ i ∈ t, i.val; have hq1 : 1 ≤ q :=
      Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ i.property)
  have hK₀_P : K₀ ⊆ convexHull ℝ (S.scaledLevel ι q) := ht.trans (iUnion₂_subset fun i hit ↦
    interior_subset.trans (convexHull_mono (S.scaledLevel_subset_prod ι
        (fun j _ ↦ j.property) hit)))
  have hP_fin : volume (convexHull ℝ (S.scaledLevel ι q)) ≠ ⊤ := ne_top_of_le_ne_top
    (S.isBounded_newtonOkounkovBody hbdd).measure_lt_top.ne (measure_mono
      ((S.newtonOkounkovCore_def ι ▸ convexHull_mono (S.scaledLevel_subset_rescaledPoints ι hq1)
        ).trans (S.newtonOkounkovCore_subset_newtonOkounkovBody ι)))
  exact ⟨q, hq1, hb_lam.trans_le (hK₀_vol ▸ measureReal_mono hK₀_P hP_fin)⟩

private lemma exists_conductor_of_finset_level (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤)
    {q : ℕ} (hq : 1 ≤ q) (B : Finset (Fin d → ℤ)) (hBS : ∀ a ∈ B, a ∈ S.gradedLevel q) :
    ∃ (m₀ : ℕ) (shift : ℕ → Fin d → ℤ), ∀ r < q, ∀ s ≥ 1, ∀ x : Fin d → ℤ,
      ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x ∈
        convexHull ℝ ((q : ℝ)⁻¹ • (intPiCastAddHom d '' (B : Set (Fin d → ℤ)))) →
      x + shift r ∈ S.gradedLevel (s * q + m₀ + r) := by
  classical let φ : (Fin d → ℤ) × ℕ →+ (Fin d → ℤ) × ℤ :=
    { toFun p := (p.1, p.2), map_zero' := rfl, map_add' _ _ := by ext <;> simp }
  have hφ_inj : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.ext_iff.mp h).1 (Nat.cast_injective (Prod.ext_iff.mp h).2)
  have hgen' : AddSubgroup.closure (φ '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤ :=
    (funext fun ⟨_, _⟩ ↦ rfl : (φ : _ → _) = Prod.map id (Nat.cast : ℕ → ℤ)).symm ▸ hgen
  let R : Fin d → ℤ := fun i ↦ ∑ a ∈ B, |a i|; let M : ℤ := (B.card : ℤ) * (q : ℤ)
  let hfin_Ω := (Set.Finite.pi' fun i ↦ Set.finite_Icc (-R i) (R i)).prod (Set.finite_Icc 0 M)
  let Ωf : Finset ((Fin d → ℤ) × ℤ) := hfin_Ω.toFinset
  choose g hgS h hhS hgh using fun z : (Fin d → ℤ) × ℤ ↦ exists_sub_of_closure_eq_top hgen' z
  choose cp hcpS cm hcmS hcpm using fun r : ℕ ↦ exists_sub_of_closure_eq_top hgen' (0, (r : ℤ))
  let h_star := ∑ z ∈ Ωf, h z; let base_all := h_star + ∑ r' ∈ Finset.range q, cm r'
  let dr_pair := fun r ↦ h_star + cp r + ∑ r' ∈ (Finset.range q).erase r, cm r'
  refine ⟨base_all.2, fun r ↦ (dr_pair r).1, fun r hr s hs x hxP ↦ ?_⟩
  have hxP' : (s : ℝ)⁻¹ • intPiCastAddHom d x ∈
      convexHull ℝ ((B.image (intPiCastAddHom d) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    rw [convexHull_smul] at hxP; obtain ⟨u, hu, heq⟩ := hxP
    have hsq : ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x = (q : ℝ)⁻¹ • (s : ℝ)⁻¹ •
      intPiCastAddHom d x := by rw [Nat.cast_mul, mul_inv, mul_comm, smul_smul]
    simpa [Finset.coe_image, ← smul_right_injective _ (inv_ne_zero (by positivity : (q : ℝ) ≠ 0))
      (heq.trans hsq)] using hu
  obtain ⟨w_img, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hxP'
  rw [Finset.sum_image (fun _ _ _ _ h' ↦ intPiCastAddHom_injective d h')] at hw_sum hw_comb
  let α : (Fin d → ℤ) → ℝ := fun a ↦ (s : ℝ) * w_img (intPiCastAddHom d a)
  have hα_nn : ∀ a ∈ B, 0 ≤ α a := fun a ha ↦
    mul_nonneg (Nat.cast_nonneg s) (hw_nn _ (Finset.mem_image_of_mem _ ha))
  have hα_sum : ∑ a ∈ B, α a = (s : ℝ) := by simp only [α, ← Finset.mul_sum, hw_sum, mul_one]
  have hα_vec : ∑ a ∈ B, α a • intPiCastAddHom d a = intPiCastAddHom d x := by
    simpa only [Finset.smul_sum, smul_inv_smul₀ (by positivity : (s : ℝ) ≠ 0), α, mul_smul] using
      congrArg ((s : ℝ) • ·) hw_comb
  let y_vec : Fin d → ℤ := ∑ a ∈ B, (⌊α a⌋₊ : ℤ) • a; let y_deg : ℕ := (∑ a ∈ B, ⌊α a⌋₊) * q
  have hy_memS : (y_vec, y_deg) ∈ S := by
    have hsumS : ∑ a ∈ B, ⌊α a⌋₊ • (a, q) ∈ S := S.sum_mem fun a ha ↦ S.nsmul_mem (hBS a ha) _
    rwa [show ∑ a ∈ B, ⌊α a⌋₊ • (a, q) = (y_vec, y_deg) by
      ext i <;> simp [y_vec, y_deg, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul]]
      at hsumS
  let y_rem : (Fin d → ℤ) × ℤ := (x - y_vec, (s : ℤ) * (q : ℤ) - (y_deg : ℤ))
  have hy_rem_Ω : y_rem ∈ Ωf := by
    rw [hfin_Ω.mem_toFinset]
    have hreal_snd : (y_rem.2 : ℝ) = (∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ))) * (q : ℝ) := by
      rw [Finset.sum_sub_distrib, hα_sum]; simp [y_rem, y_deg, sub_mul]
    refine ⟨fun i ↦ abs_le.mp ?_, ?_, ?_⟩
    · have hi := congrFun hα_vec i
      simp only [Finset.sum_apply, Pi.smul_apply, intPiCastAddHom_apply, smul_eq_mul] at hi
      have hy_i : ((y_vec i : ℤ) : ℝ) = ∑ a ∈ B, (⌊α a⌋₊ : ℝ) * a i := by simp [y_vec, zsmul_eq_mul]
      have hreal_fst : ((x i - y_vec i : ℤ) : ℝ) = ∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ)) * (a i : ℝ) := by
        rw [Int.cast_sub, ← hi, hy_i, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (sub_mul _ _ _).symm
      have habs : |((x i - y_vec i : ℤ) : ℝ)| ≤ R i := by
        rw [hreal_fst]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [R, Int.cast_sum, Int.cast_abs, abs_mul]; refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (hα_nn a ha)))]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Nat.lt_floor_add_one (α a)])
      exact_mod_cast habs
    · exact_mod_cast hreal_snd ▸ mul_nonneg (Finset.sum_nonneg fun a ha ↦ sub_nonneg.mpr
        (Nat.floor_le (hα_nn a ha))) (Nat.cast_nonneg q)
    · have hsum_le : ∑ a ∈ B, (α a - (⌊α a⌋₊ : ℝ)) ≤ (B.card : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum
          (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ by linarith [Nat.lt_floor_add_one (α a)]
      have hle_M : (y_rem.2 : ℝ) ≤ M := by
        rw [hreal_snd]; simpa only [M, Int.cast_mul, Int.cast_natCast] using
          mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg q)
      exact_mod_cast hle_M
  let elem := (y_vec, y_deg) + (g y_rem + ∑ z ∈ Ωf.erase y_rem, h z) +
    (cp r + ∑ r' ∈ (Finset.range q).erase r, cm r')
  have helemS : elem ∈ S := S.add_mem (S.add_mem hy_memS (S.add_mem (hgS y_rem)
    (S.sum_mem fun z _ ↦ hhS z))) (S.add_mem (hcpS r) (S.sum_mem fun r' _ ↦ hcmS r'))
  suffices hφ_eq : φ elem = φ (x + (dr_pair r).1, s * q + base_all.2 + r) by
    exact mem_gradedLevel_iff.mpr (hφ_inj hφ_eq ▸ helemS)
  have hsum_h : φ (h y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z) = φ h_star := by
    rw [Finset.add_sum_erase Ωf (fun z ↦ φ (h z)) hy_rem_Ω, ← map_sum]
  have hsum_cm := Finset.add_sum_erase _ (fun r' ↦ φ (cm r')) (Finset.mem_range.mpr hr)
  have hdr_eq : φ (dr_pair r) = φ base_all + (0, (r : ℤ)) := by
    have h1 : φ (dr_pair r) = φ h_star + (φ (cm r) + ∑ r' ∈ (Finset.range q).erase r, φ (cm r')) +
        (φ (cp r) - φ (cm r)) := by simp only [dr_pair, map_add, map_sum]; abel
    rw [h1, hsum_cm, hcpm r]; simp [base_all, map_add, map_sum]
  have hrem_eq : φ (g y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z) = y_rem + φ h_star :=
    calc φ (g y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z)
        = (φ (g y_rem) - φ (h y_rem)) + (φ (h y_rem) + ∑ z ∈ Ωf.erase y_rem, φ (h z)) := by abel
      _ = y_rem + φ h_star := by rw [hgh y_rem, hsum_h]
  have helem_φ : φ elem = φ (y_vec, y_deg) + (y_rem + φ (dr_pair r)) := by
    simp only [elem, dr_pair, map_add, map_sum, hrem_eq]; abel
  rw [helem_φ, hdr_eq]; ext i
  · have hdr1 := congrFun (congrArg Prod.fst hdr_eq) i; simp only [φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero] at hdr1
    change y_vec i + ((x i - y_vec i) + (base_all.1 i + 0)) = x i + (dr_pair r).1 i; linarith
  · change (y_deg : ℤ) + (((s : ℤ) * (q : ℤ) - (y_deg : ℤ)) + ((base_all.2 : ℤ) + (r : ℤ))) =
      ((s * q + base_all.2 + r : ℕ) : ℤ); push_cast; ring
end UpperBound
private lemma tendsto_mul_div_div_self (m₀ q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun m : ℕ ↦ ((q * ((m - m₀) / q) : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
  have hlow : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m₀ + q : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := ((m₀ + q : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (m₀ + q + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : m ≤ q * ((m - m₀) / q) + (m₀ + q) := by
      have := Nat.mod_lt (m - m₀) (by omega : 0 < q); have := Nat.div_add_mod (m - m₀) q; omega
    have hcast : (m : ℝ) ≤ ((q * ((m - m₀) / q) : ℕ) : ℝ) + ((m₀ + q : ℕ) : ℝ) := mod_cast hnat
    rw [one_sub_div hm_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  · filter_upwards [eventually_ge_atTop 1] with m hm; exact (div_le_one (Nat.cast_pos.mpr hm)).mpr
      (by exact_mod_cast (Nat.mul_div_le (m - m₀) q).trans (Nat.sub_le m m₀))

/-- **Khovanskii–Lazarsfeld–Mustaţă asymptotic volume theorem (semigroup form)**: bounded rescaled
points and group generation of `(Fin d → ℤ) × ℤ` imply `|(S)_m| / m ^ d → volume.real (Δ(S))`. -/
theorem tendsto_ncard_gradedLevel_div_pow_volume_real {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d)))
    (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set ((Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d)
      atTop (nhds (volume.real (S.newtonOkounkovBody (intPiCastAddHom d)))) := by
  classical refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge b 0 with hb_neg | hb0
    · exact Eventually.of_forall fun m ↦ hb_neg.trans_le (by positivity)
    obtain ⟨q, hq1, hb_P⟩ := exists_level_volume_gt hbdd hb0 hb
    let hfin_q := S.finite_gradedLevel_of_isBounded hbdd hq1; let B := hfin_q.toFinset
    have hB_coe : (B : Set (Fin d → ℤ)) = S.gradedLevel q := hfin_q.coe_toFinset
    obtain ⟨m₀, shift, hshift⟩ :=
      exists_conductor_of_finset_level hgen hq1 B (fun _ ha ↦ hfin_q.mem_toFinset.mp ha)
    let P : Set (Fin d → ℝ) := convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q)
    have hP_compact : IsCompact P := ((by rw [scaledLevel_def, ← hB_coe]; exact
      (B.finite_toSet.image _).smul_set : (S.scaledLevel _ q).Finite)).isCompact_convexHull ℝ
    have hP_card := tendsto_lattice_inter_card_div_pow hP_compact.isBounded hP_compact.isClosed
      (convex_convexHull ℝ _); let qm : ℕ → ℕ := fun m ↦ q * ((m - m₀) / q)
    have hsq_atTop : Tendsto qm atTop atTop := tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr
      ⟨N + m₀ + q, fun m hm ↦ by
        dsimp only [qm]; have := Nat.mod_lt (m - m₀) (by omega : 0 < q)
        have := Nat.div_add_mod (m - m₀) q; omega⟩
    have hlow_tendsto : Tendsto (fun m : ℕ ↦ ((Nat.card ↑(latticeInter P (qm m)) : ℝ) /
        (qm m : ℝ) ^ d) * ((qm m : ℝ) / (m : ℝ)) ^ d) atTop (nhds (volume.real P)) := by
      simpa only [Function.comp_def, one_pow, mul_one] using
        (hP_card.comp hsq_atTop).mul ((tendsto_mul_div_div_self m₀ q hq1).pow d)
    filter_upwards [(tendsto_order.mp hlow_tendsto).1 b hb_P, eventually_ge_atTop (m₀ + q)] with
      m hm_gt hm_ge; refine hm_gt.trans_le ?_
    let s : ℕ := (m - m₀) / q; let r : ℕ := (m - m₀) % q; let L_s := latticeInter P (q * s)
    have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
    have hr_lt : r < q := Nat.mod_lt (m - m₀) (by omega)
    have hqs_eq : q * s = s * q := Nat.mul_comm q s; have hm_eq : s * q + m₀ + r = m := by
      rw [← hqs_eq]; dsimp only [s, r]; have := Nat.div_add_mod (m - m₀) q; omega
    have hqs_pos : (0 : ℝ) < ((q * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hcard_le : Nat.card ↑L_s ≤ (S.gradedLevel m).ncard := by
      have hmem_z (v : ↑L_s) : ∃ x, ((q * s : ℕ) : ℝ)⁻¹ • intPiCastAddHom d x = v.val := by
        obtain ⟨u, huL, huv⟩ := v.property.2; rw [← range_intPiCastAddHom_eq_zspan d] at huL
        obtain ⟨x, rfl⟩ := huL; exact ⟨x, huv⟩
      choose xz hxz using hmem_z; let ψ : ↑L_s → Fin d → ℤ := fun v ↦ xz v + shift r
      have hψ_inj : Function.Injective ψ := fun v₁ v₂ hv ↦ Subtype.ext <| by
        rw [← hxz v₁, ← hxz v₂, add_right_cancel hv]
      have himg_sub : Set.range ψ ⊆ S.gradedLevel m := by
        rintro _ ⟨v, rfl⟩; have hvP : ((s * q : ℕ) : ℝ)⁻¹ • intPiCastAddHom d (xz v) ∈
            convexHull ℝ ((q : ℝ)⁻¹ • (intPiCastAddHom d '' (B : Set (Fin d → ℤ)))) := by
          rw [← hqs_eq, hB_coe, ← scaledLevel_def, hxz v]; exact v.property.1
        simpa only [ψ, hm_eq] using hshift r hr_lt s hs1 (xz v) hvP
      rw [← Set.ncard_univ, ← Set.ncard_image_of_injective Set.univ hψ_inj, Set.image_univ]
      exact Set.ncard_le_ncard himg_sub (S.finite_gradedLevel_of_isBounded hbdd (by omega))
    change ((Nat.card ↑L_s : ℝ) / ((q * s : ℕ) : ℝ) ^ d) * (((q * s : ℕ) : ℝ) / (m : ℝ)) ^ d ≤
      ((S.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero d hqs_pos.ne')]; gcongr
  · filter_upwards [(tendsto_order.mp (tendsto_body_lattice_card_div_pow hbdd)).2 b hb,
      eventually_div_pow_le hbdd] with m hm_lt hm_le using lt_of_le_of_lt hm_le hm_lt
end VolumeAsymptotics
end AddSubmonoid
namespace AlgebraValuation
section SeriesVolume
/-- **KLM volume theorem** along `e : Γ ≃+ (Fin d → ℤ)`: `finrank / (m ^ d / d!) → d! * vol(Δ)`. -/
theorem tendsto_finrank_div_pow_div_factorial_of_addEquiv
    {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {d : ℕ}
    (v : AlgebraValuation k A Γ) (W : ℕ → Submodule k A) [IsGradedLinearSeries W]
    (e : Γ ≃+ (Fin d → ℤ)) (hv : v.HasOneDimLeaves)
    (hfin : ∀ m : ℕ, 1 ≤ m → FiniteDimensional k (W m)) (hbdd : Bornology.IsBounded
      ((v.seriesSemigroup W).rescaledPoints ((intPiCastAddHom d).comp e.toAddMonoidHom)))
    (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ (Module.finrank k (W m) : ℝ) / ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (nhds ((Nat.factorial d : ℝ) * volume.real
        (v.seriesNewtonOkounkovBody W ((intPiCastAddHom d).comp e.toAddMonoidHom)))) := by
  let S' := (v.seriesSemigroup W).map (e.toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))
  have hbdd' : Bornology.IsBounded (S'.rescaledPoints (intPiCastAddHom d)) :=
    (AddSubmonoid.rescaledPoints_map_prodMap (v.seriesSemigroup W) e.toAddMonoidHom
      (intPiCastAddHom d)).symm ▸ hbdd
  have hgen' : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ))) = ⊤ := by
    let E_eq : Γ × ℤ ≃+ (Fin d → ℤ) × ℤ := e.prodCongr (AddEquiv.refl ℤ)
    refine top_unique fun y _ ↦ ?_
    have himg := AddSubgroup.mem_map_of_mem E_eq.toAddMonoidHom (hgen ▸ trivial : E_eq.symm y ∈
      AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))))
    rw [AddMonoidHom.map_closure] at himg; have hset : E_eq.toAddMonoidHom ''
        (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))) =
        Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ)) := by
      ext ⟨u, z⟩; simp only [S', AddSubmonoid.coe_map, ← image_comp]
      exact exists_congr fun ⟨_, _⟩ ↦ Iff.rfl
    have heval : E_eq.toAddMonoidHom (E_eq.symm y) = y := E_eq.apply_symm_apply y
    rwa [hset, heval] at himg
  have hlim := S'.tendsto_ncard_gradedLevel_div_pow_volume_real hbdd' hgen'
  rw [(AddSubmonoid.newtonOkounkovBody_map_prodMap (v.seriesSemigroup W)
      e.toAddMonoidHom (intPiCastAddHom d)).trans (v.seriesNewtonOkounkovBody_def W _).symm] at hlim
  refine (hlim.const_mul (Nat.factorial d : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm; have hfd := hfin m hm
  have hcard_eq : (S'.gradedLevel m).ncard = Module.finrank k (W m) := by
    rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom,
      Set.ncard_image_of_injective _ e.injective]
    exact v.ncard_gradedLevel_seriesSemigroup_eq_finrank W hv m
  rw [hcard_eq, div_div_eq_mul_div, mul_comm (Module.finrank k (W m) : ℝ), mul_div_assoc]

/-- Direct `Lex (Fin d → ℤ)` specialization of the KLM volume theorem for graded linear series. -/
theorem tendsto_finrank_div_pow_div_factorial {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {d : ℕ} (v : AlgebraValuation k A (Lex (Fin d → ℤ))) (W : ℕ → Submodule k A)
    [IsGradedLinearSeries W] (hv : v.HasOneDimLeaves)
    (hfin : ∀ m : ℕ, 1 ≤ m → FiniteDimensional k (W m))
    (hbdd : Bornology.IsBounded ((v.seriesSemigroup W).rescaledPoints
      ((intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom)))
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.seriesSemigroup W : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ (Module.finrank k (W m) : ℝ) / ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (nhds ((Nat.factorial d : ℝ) * volume.real (v.seriesNewtonOkounkovBody W
        ((intPiCastAddHom d).comp (lexPiToPiIntAddEquiv d).toAddMonoidHom)))) :=
  v.tendsto_finrank_div_pow_div_factorial_of_addEquiv W (lexPiToPiIntAddEquiv d) hv hfin hbdd hgen
end SeriesVolume
end AlgebraValuation
namespace MvPolynomial
section SimplexVolumeVerification
private def natToIntPiAddHom (d : ℕ) : (Fin d → ℕ) →+ (Fin d → ℤ) :=
  ⟨⟨fun u i ↦ u i, funext fun _ ↦ Nat.cast_zero⟩, fun u v ↦ funext fun i ↦ Nat.cast_add (u i) (v i)⟩

private lemma mapped_seriesSemigroup_restrictTotalDegree_eq (k : Type*) [Field k] (d : ℕ) :
    (((lexFlagValuation k d).seriesSemigroup (fun m ↦ restrictTotalDegree (Fin d) k m)).map
      ((lexFinsuppToPiIntAddEquiv d).toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))) =
      (AddSubmonoid.stdSimplexSemigroup d 1).map ((natToIntPiAddHom d).prodMap (.id ℕ)) := by
  ext ⟨u, m⟩; simp only [AddSubmonoid.mem_map, Prod.ext_iff,
    AlgebraValuation.mem_seriesSemigroup_iff, AddSubmonoid.mem_stdSimplexSemigroup_iff, one_mul]
  constructor
  · rintro ⟨⟨x, n⟩, ⟨f, hf_deg, hvf⟩, hux, rfl⟩
    obtain ⟨α, hα_supp, hmin, _⟩ := exists_min_lexExponent k d
      ((lexFlagValuation k d).map_ne_top_iff.mp (hvf ▸ WithTop.coe_ne_top))
    have hx_eq : x = lexExponent d α := WithTop.coe_eq_coe.mp (hvf.symm.trans hmin)
    refine ⟨(fun i ↦ α i, n), ?_, by rw [← hux]; ext i; simp [natToIntPiAddHom, hx_eq], rfl⟩
    have hdeg_le : α.sum (fun _ e ↦ e) ≤ n := (Finset.le_sup
      (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hα_supp).trans
        ((mem_restrictTotalDegree _ _ _).mp hf_deg)
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg_le
  · rintro ⟨⟨w, n⟩, hw_sum, hwu, rfl⟩; let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm w
    have hα : ∀ i : Fin d, α i = w i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply w)
    refine ⟨(lexExponent d α, n), ⟨monomial α 1, ?_, lexFlagValuation_monomial k d α one_ne_zero⟩,
      by rw [← hwu]; ext i; simp [natToIntPiAddHom, hα], rfl⟩
    rw [mem_restrictTotalDegree]; refine (totalDegree_monomial_le α (1 : k)).trans ?_
    change (α.sum fun _ e ↦ e) ≤ n
    rw [Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]; simpa only [hα] using hw_sum

/-- Under `lexFlagValuation k d`, `restrictTotalDegree` has standard coordinate-simplex body. -/
theorem seriesNewtonOkounkovBody_restrictTotalDegree_lexFlagValuation (k : Type*) [Field k]
    (d : ℕ) : (lexFlagValuation k d).seriesNewtonOkounkovBody
      (fun m ↦ restrictTotalDegree (Fin d) k m) (lexPiCastAddHom d) =
      {v : Fin d → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1} := by
  have hcomp_nat : (intPiCastAddHom d).comp (natToIntPiAddHom d) = natPiCastAddHom d := by
    ext u i; simp [natToIntPiAddHom]
  rw [AlgebraValuation.seriesNewtonOkounkovBody_def, lexPiCastAddHom_def,
    ← AddSubmonoid.newtonOkounkovBody_map_prodMap,
    mapped_seriesSemigroup_restrictTotalDegree_eq k d, AddSubmonoid.newtonOkounkovBody_map_prodMap,
    hcomp_nat, AddSubmonoid.newtonOkounkovBody_stdSimplexSemigroup d 1, Nat.cast_one]

private lemma tendsto_choose_div_pow_div_factorial (d : ℕ) :
    Tendsto (fun m : ℕ ↦ ((Nat.choose (m + d) d : ℕ) : ℝ) / ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (nhds 1) := by
  have hprod : Tendsto (fun m : ℕ ↦ ∏ j ∈ Finset.range d, ((1 : ℝ) + ((d - j : ℕ) : ℝ) / (m : ℝ)))
      atTop (nhds 1) := by
    nth_rw 2 [show (1 : ℝ) = ∏ _j ∈ Finset.range d, (1 : ℝ) from Finset.prod_const_one.symm]
    refine tendsto_finsetProd (Finset.range d) fun j _ ↦ ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ((d - j : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc_nat : d.factorial * (m + d).choose d = ∏ j ∈ Finset.range d, (m + (d - j)) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose (m + d) d, Nat.descFactorial_eq_prod_range]
    exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  have hdesc_r : (Nat.factorial d : ℝ) * ((Nat.choose (m + d) d : ℕ) : ℝ) =
      ∏ j ∈ Finset.range d, ((m : ℝ) + ((d - j : ℕ) : ℝ)) := mod_cast hdesc_nat
  rw [div_div_eq_mul_div, mul_comm ((Nat.choose (m + d) d : ℕ) : ℝ), hdesc_r,
    show (m : ℝ) ^ d = ∏ _j ∈ Finset.range d, (m : ℝ) by simp, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [add_div, div_self hm0]

/-- On `MvPolynomial (Fin d) k`, `finrank (restrictTotalDegree m) / (m ^ d / d!) → d! * vol`. -/
theorem tendsto_finrank_restrictTotalDegree_div_pow_div_factorial (k : Type*) [Field k] (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (Module.finrank k (restrictTotalDegree (Fin d) k m) : ℝ) /
      ((m : ℝ) ^ d / (Nat.factorial d : ℝ))) atTop (nhds ((Nat.factorial d : ℝ) *
        volume.real {v : Fin d → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1})) := by
  let S := (lexFlagValuation k d).seriesSemigroup (fun m ↦ restrictTotalDegree (Fin d) k m)
  have hbdd : Bornology.IsBounded (S.rescaledPoints (lexPiCastAddHom d)) := by
    refine ((TauCeti.isCompact_coordinateSimplex (Fin d)).isBounded).subset ?_
    have hbody := seriesNewtonOkounkovBody_restrictTotalDegree_lexFlagValuation k d
    rw [AlgebraValuation.seriesNewtonOkounkovBody_def] at hbody
    exact (S.rescaledPoints_subset_newtonOkounkovBody (lexPiCastAddHom d)).trans
      (hbody.trans_subset fun x hx ↦ (TauCeti.mem_coordinateSimplex (Fin d) x).mpr hx)
  let H := AddSubgroup.closure
    (Prod.map id (Nat.cast : ℕ → ℤ) '' (S : Set (Lex (Fin d →₀ ℤ) × ℕ)))
  have hgen : H = ⊤ := by
    have h01 : ((0 : Lex (Fin d →₀ ℤ)), (1 : ℤ)) ∈ H := AddSubgroup.subset_closure
      ⟨(0, 1), (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
        ⟨1, by rw [mem_restrictTotalDegree]; simp, (lexFlagValuation k d).map_one⟩, rfl⟩
    have hei : ∀ i : Fin d, (lexExponent d (Finsupp.single i 1), (0 : ℤ)) ∈ H := fun i ↦ by
      have hi1 : (lexExponent d (Finsupp.single i 1), (1 : ℤ)) ∈ H := AddSubgroup.subset_closure
        ⟨(lexExponent d (Finsupp.single i 1), 1),
          (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
            ⟨X i, by rw [mem_restrictTotalDegree]; simp, lexFlagValuation_X k d i⟩, rfl⟩
      simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using H.sub_mem hi1 h01
    refine top_unique fun ⟨x, z⟩ _ ↦ ?_
    have hx_sum : x = ∑ i : Fin d, ofLex x i • lexExponent d (Finsupp.single i 1) := by
      apply ofLex.injective; ext j
      change FunLike.evalLinearMap ℤ (Fin d →₀ ℤ) j (ofLex x) =
        FunLike.evalLinearMap ℤ (Fin d →₀ ℤ) j
          (∑ i : Fin d, ofLex x i • ofLex (lexExponent d (Finsupp.single i 1)))
      rw [map_sum]; simp [Finsupp.single_apply]
    have hx0 : (x, (0 : ℤ)) ∈ H := by
      have hmem := H.sum_mem fun i (_ : i ∈ Finset.univ) ↦ H.zsmul_mem (hei i) (ofLex x i)
      rwa [show (∑ i : Fin d, ofLex x i • (lexExponent d (Finsupp.single i 1), (0 : ℤ))) = (x, 0)
        from Prod.ext (by rw [Prod.fst_sum]; exact hx_sum.symm) (by simp [Prod.snd_sum])] at hmem
    have h0z : ((0 : Lex (Fin d →₀ ℤ)), z) ∈ H := by simpa [Prod.ext_iff] using H.zsmul_mem h01 z
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using H.add_mem hx0 h0z
  simpa only [← lexPiCastAddHom_def,
    seriesNewtonOkounkovBody_restrictTotalDegree_lexFlagValuation k d] using
    (lexFlagValuation k d).tendsto_finrank_div_pow_div_factorial_of_addEquiv
      (fun m ↦ restrictTotalDegree (Fin d) k m) (lexFinsuppToPiIntAddEquiv d)
      (hasOneDimLeaves_lexFlagValuation k d) (fun _ _ ↦ inferInstance) hbdd hgen

/-- Euclidean volume `(d!)⁻¹` of the standard coordinate simplex in `Fin d → ℝ` via KLM on `ℚ`. -/
theorem volume_real_stdSimplex_eq_inv_factorial (d : ℕ) :
    volume.real {v : Fin d → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1} = (Nat.factorial d : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| tendsto_nhds_unique
    (tendsto_finrank_restrictTotalDegree_div_pow_div_factorial ℚ d)
    (by simpa only [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] using
      tendsto_choose_div_pow_div_factorial d)

/-- Extended-nonnegative Euclidean volume `1 / d!` of the standard coordinate simplex. -/
theorem volume_stdSimplex_eq_one_div_factorial (d : ℕ) :
    volume {v : Fin d → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1} = 1 / (Nat.factorial d : ℝ≥0∞) := by
  let Δ : Set (Fin d → ℝ) := {v : Fin d → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}
  have hfin : volume Δ ≠ ⊤ := ne_top_of_le_ne_top
    (TauCeti.isCompact_coordinateSimplex (Fin d)).isBounded.measure_lt_top.ne
    (measure_mono fun x hx ↦ (TauCeti.mem_coordinateSimplex (Fin d) x).mpr hx)
  have hofReal := congrArg ENNReal.ofReal (volume_real_stdSimplex_eq_inv_factorial d)
  rwa [measureReal_def, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_inv_of_pos
    (Nat.cast_pos.mpr (Nat.factorial_pos d)), ENNReal.ofReal_natCast, ← one_div] at hofReal
end SimplexVolumeVerification
end MvPolynomial

/-! ### 2. Brunn–Minkowski Concavity of Cone Slices and Newton–Okounkov Volumes -/

namespace PointedCone
section FiberSliceAlgebraic
variable {K E F : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
  [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F] (C : PointedCone K (E × F))
/-- The fiber slice `{x : E | (x, ξ) ∈ C}` of a pointed cone `C : PointedCone K (E × F)`. -/
def fiberSlice (ξ : F) : Set E := {x : E | (x, ξ) ∈ C}

/-- Definitional unfolding of `C.fiberSlice ξ` as `{x : E | (x, ξ) ∈ C}`. -/
theorem fiberSlice_def (ξ : F) : C.fiberSlice ξ = {x : E | (x, ξ) ∈ C} := rfl

/-- Membership in `C.fiberSlice ξ` holds iff `(x, ξ) ∈ C`. -/
@[simp, grind =] theorem mem_fiberSlice_iff {ξ : F} {x : E} :
    x ∈ C.fiberSlice ξ ↔ (x, ξ) ∈ C := Iff.rfl

/-- The origin belongs to the degree-zero fiber slice `C.fiberSlice 0`. -/
theorem zero_mem_fiberSlice_zero : (0 : E) ∈ C.fiberSlice 0 := C.zero_mem

/-- Nonnegative scalar dilation maps `C.fiberSlice ξ` into `C.fiberSlice (a • ξ)`. -/
theorem smul_fiberSlice_subset {a : K} (ha : 0 ≤ a) (ξ : F) :
    a • C.fiberSlice ξ ⊆ C.fiberSlice (a • ξ) := fun _ ⟨_, hx, h⟩ ↦ h ▸ C.smul_mem ha hx

/-- Minkowski addition of `C.fiberSlice ξ` and `C.fiberSlice η` lands in `C.fiberSlice (ξ + η)`. -/
theorem fiberSlice_add_subset (ξ η : F) : C.fiberSlice ξ + C.fiberSlice η ⊆ C.fiberSlice (ξ + η) :=
  fun _ ⟨_, hx, _, hy, h⟩ ↦ h ▸ C.add_mem hx hy

/-- Weighted slice Minkowski inclusion `a • slice ξ + b • slice η ⊆ slice (a • ξ + b • η)`. -/
theorem smul_fiberSlice_add_smul_fiberSlice_subset {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (ξ η : F) :
    a • C.fiberSlice ξ + b • C.fiberSlice η ⊆ C.fiberSlice (a • ξ + b • η) :=
  (add_subset_add (C.smul_fiberSlice_subset ha ξ) (C.smul_fiberSlice_subset hb η)).trans
    (C.fiberSlice_add_subset (a • ξ) (b • η))

/-- Every fiber slice `C.fiberSlice ξ` of a pointed cone `C : PointedCone K (E × F)` is convex. -/
theorem convex_fiberSlice (ξ : F) : Convex K (C.fiberSlice ξ) := fun x hx y hy a b ha hb hab ↦ by
  simpa only [← add_smul, hab, one_smul] using C.smul_fiberSlice_add_smul_fiberSlice_subset ha hb ξ
    ξ ⟨a • x, smul_mem_smul_set hx, b • y, smul_mem_smul_set hy, rfl⟩
end FiberSliceAlgebraic
/-- Taking fiber slices at `ξ` is monotone in the pointed cone `C`. -/
@[gcongr] theorem fiberSlice_mono {K E F : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [AddCommMonoid E] [Module K E] [AddCommMonoid F] [Module K F] {C₁ C₂ : PointedCone K (E × F)}
    (h : C₁ ≤ C₂) (ξ : F) : C₁.fiberSlice ξ ⊆ C₂.fiberSlice ξ := fun _ hx ↦ h hx
section FiberSliceMeasure
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommMonoid F] [Module ℝ F] (C : PointedCone ℝ (E × F))
/-- Every fiber slice of a pointed cone in `E × F` is Lebesgue null-measurable. -/
theorem nullMeasurableSet_fiberSlice (ξ : F) : NullMeasurableSet (C.fiberSlice ξ) volume :=
  (C.convex_fiberSlice ξ).nullMeasurableSet volume

/-- **Brunn–Minkowski `1 / d`-concavity of pointed-cone fiber slices (`ℝ≥0∞`)** (`finrank ≠ 0`). -/
theorem mul_volume_rpow_fiberSlice_add_le (hd : Module.finrank ℝ E ≠ 0) {ξ η : F}
    (hξ : (C.fiberSlice ξ).Nonempty) (hη : (C.fiberSlice η).Nonempty) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ENNReal.ofReal a * volume (C.fiberSlice ξ) ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal b * volume (C.fiberSlice η) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (C.fiberSlice (a • ξ + b • η)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
  (TauCeti.mul_volume_rpow_add_mul_volume_rpow_le hd hξ hη
    (C.nullMeasurableSet_fiberSlice η) ha hb).trans (ENNReal.rpow_le_rpow
      (measure_mono (C.smul_fiberSlice_add_smul_fiberSlice_subset ha hb ξ η)) (by positivity))

/-- Unweighted `1 / d`-superadditivity of pointed-cone fiber slice volumes in `ℝ≥0∞`. -/
theorem volume_rpow_fiberSlice_add_le (hd : Module.finrank ℝ E ≠ 0) {ξ η : F}
    (hξ : (C.fiberSlice ξ).Nonempty) (hη : (C.fiberSlice η).Nonempty) :
    volume (C.fiberSlice ξ) ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      volume (C.fiberSlice η) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (C.fiberSlice (ξ + η)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  simpa only [ENNReal.ofReal_one, one_mul, one_smul] using
    C.mul_volume_rpow_fiberSlice_add_le hd hξ hη zero_le_one zero_le_one

/-- Real **Brunn–Minkowski `1 / d`-concavity of cone fiber slices** under finite target volume. -/
theorem mul_volume_real_rpow_fiberSlice_add_le (hd : Module.finrank ℝ E ≠ 0) {ξ η : F}
    (hξ : (C.fiberSlice ξ).Nonempty) (hη : (C.fiberSlice η).Nonempty) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfin : volume (C.fiberSlice (a • ξ + b • η)) ≠ ⊤) :
    a * volume.real (C.fiberSlice ξ) ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      b * volume.real (C.fiberSlice η) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume.real (C.fiberSlice (a • ξ + b • η)) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  have hsub := C.smul_fiberSlice_add_smul_fiberSlice_subset ha hb ξ η
  exact (TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hd hξ hη
    (C.nullMeasurableSet_fiberSlice η) ha hb
    (ne_top_of_le_ne_top hfin (measure_mono hsub))).trans
    (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hsub hfin) (by positivity))

/-- **Log-concavity of pointed-cone fiber slice volumes (`ℝ≥0∞`)** for `0 < θ < 1`. -/
theorem volume_rpow_mul_volume_rpow_fiberSlice_le {ξ η : F} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    volume (C.fiberSlice ξ) ^ (1 - θ) * volume (C.fiberSlice η) ^ θ ≤
      volume (C.fiberSlice ((1 - θ) • ξ + θ • η)) :=
  (TauCeti.volume_rpow_mul_volume_rpow_le
    (C.nullMeasurableSet_fiberSlice η) hθ₀ hθ₁).trans (measure_mono
      (C.smul_fiberSlice_add_smul_fiberSlice_subset (sub_nonneg.mpr hθ₁.le) hθ₀.le ξ η))

/-- Real-valued **log-concavity of pointed-cone fiber slice volumes** under finite target volume. -/
theorem volume_real_rpow_mul_volume_real_rpow_fiberSlice_le {ξ η : F} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hfin : volume (C.fiberSlice ((1 - θ) • ξ + θ • η)) ≠ ⊤) :
    volume.real (C.fiberSlice ξ) ^ (1 - θ) * volume.real (C.fiberSlice η) ^ θ ≤
      volume.real (C.fiberSlice ((1 - θ) • ξ + θ • η)) := by
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def] using
    ENNReal.toReal_mono hfin (C.volume_rpow_mul_volume_rpow_fiberSlice_le hθ₀ hθ₁)
end FiberSliceMeasure
end PointedCone
namespace AddSubmonoid
/-- Height-one cone slice: `S.newtonOkounkovBody ι = (S.okounkovCone ι).closure.fiberSlice 1`. -/
theorem newtonOkounkovBody_eq_fiberSlice_closure_okounkovCone
    {M E : Type*} [AddCommMonoid M] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovBody ι = (S.okounkovCone ι).closure.fiberSlice 1 := by
  rw [S.newtonOkounkovBody_eq_slice_closure_okounkovCone ι, PointedCone.fiberSlice_def]; rfl
section BodyBrunnMinkowski
variable {d : ℕ} {S₁ S₂ S₃ : AddSubmonoid ((Fin d → ℤ) × ℕ)}
private lemma volume_rpow_add_subset_pi_le (hd : 1 ≤ d) {A B C : Set (Fin d → ℝ)}
    (hAn : A.Nonempty) (hA : MeasurableSet A) (hBn : B.Nonempty) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hsub : A + B ⊆ C) :
    volume A ^ ((d : ℝ)⁻¹) + volume B ^ ((d : ℝ)⁻¹) ≤ volume C ^ ((d : ℝ)⁻¹) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have he_mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hvol : ∀ s : Set (Fin d → ℝ), MeasurableSet s → volume (e '' s) = volume s := fun s hs ↦ by
    rw [e.image_eq_preimage_symm]; exact he_mp.measure_preimage hs.nullMeasurableSet
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hBM := TauCeti.volume_rpow_add_volume_rpow_le (by omega) (hAn.image e)
    (hBn.image e) (e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hB).nullMeasurableSet
  have himg : e '' A + e '' B ⊆ e '' C := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, hsub ⟨a, ha, b, hb, rfl⟩, map_add e a b⟩
  have hle := hBM.trans (ENNReal.rpow_le_rpow (measure_mono himg) (by positivity))
  rwa [hvol A hA, hvol B hB, hvol C hC, hdim] at hle

/-- **Brunn–Minkowski superadditivity of Newton–Okounkov body volumes (`ℝ≥0∞`)** for `1 ≤ d`. -/
theorem volume_rpow_newtonOkounkovBody_add_le (hd : 1 ≤ d)
    (hadd : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m)
    (hne₁ : (S₁.newtonOkounkovBody (intPiCastAddHom d)).Nonempty)
    (hne₂ : (S₂.newtonOkounkovBody (intPiCastAddHom d)).Nonempty) :
    volume (S₁.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) +
      volume (S₂.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) ≤
        volume (S₃.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) :=
  volume_rpow_add_subset_pi_le hd hne₁ (S₁.isClosed_newtonOkounkovBody _).measurableSet hne₂
    (S₂.isClosed_newtonOkounkovBody _).measurableSet
    (S₃.isClosed_newtonOkounkovBody _).measurableSet (newtonOkounkovBody_add_subset _ hadd)

/-- Real **Brunn–Minkowski superadditivity of Newton–Okounkov body volumes** (`vol(Δ(S₃)) ≠ ⊤`). -/
theorem volume_real_rpow_newtonOkounkovBody_add_le (hd : 1 ≤ d)
    (hadd : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m)
    (hne₁ : (S₁.newtonOkounkovBody (intPiCastAddHom d)).Nonempty)
    (hne₂ : (S₂.newtonOkounkovBody (intPiCastAddHom d)).Nonempty)
    (hfin : volume (S₃.newtonOkounkovBody (intPiCastAddHom d)) ≠ ⊤) :
    volume.real (S₁.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) +
      volume.real (S₂.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) ≤
        volume.real (S₃.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) := by
  have h := volume_rpow_newtonOkounkovBody_add_le hd hadd hne₁ hne₂
  have hrpow_fin := ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹) hfin
  simpa only [ENNReal.toReal_add (ne_top_of_le_ne_top hrpow_fin (le_self_add.trans h))
    (ne_top_of_le_ne_top hrpow_fin (le_add_self.trans h)), ← ENNReal.toReal_rpow,
    measureReal_def] using ENNReal.toReal_mono hrpow_fin h

/-- Real **Brunn–Minkowski superadditivity of Newton–Okounkov volumes** under bounded `S₃`. -/
theorem volume_real_rpow_newtonOkounkovBody_add_le_of_isBounded (hd : 1 ≤ d)
    (hadd : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m)
    (hne₁ : (S₁.newtonOkounkovBody (intPiCastAddHom d)).Nonempty)
    (hne₂ : (S₂.newtonOkounkovBody (intPiCastAddHom d)).Nonempty)
    (hbdd : Bornology.IsBounded (S₃.rescaledPoints (intPiCastAddHom d))) :
    volume.real (S₁.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) +
      volume.real (S₂.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) ≤
        volume.real (S₃.newtonOkounkovBody (intPiCastAddHom d)) ^ ((d : ℝ)⁻¹) :=
  volume_real_rpow_newtonOkounkovBody_add_le hd hadd hne₁ hne₂
    (S₃.isBounded_newtonOkounkovBody hbdd).measure_lt_top.ne
end BodyBrunnMinkowski
end AddSubmonoid
namespace AlgebraValuation
section SeriesBrunnMinkowski
variable {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AlgebraValuation k A Γ)
  {W₁ W₂ W₃ : ℕ → Submodule k A} [IsGradedLinearSeries W₁] [IsGradedLinearSeries W₂]
  [IsGradedLinearSeries W₃]
/-- Product inclusion `W₁ m * W₂ m ≤ W₃ m` induces Minkowski inclusion on `(seriesSemigroup)_m`. -/
theorem gradedLevel_seriesSemigroup_add_subset_of_mul_le {m : ℕ} (hmul : W₁ m * W₂ m ≤ W₃ m) :
    (v.seriesSemigroup W₁).gradedLevel m + (v.seriesSemigroup W₂).gradedLevel m ⊆
      (v.seriesSemigroup W₃).gradedLevel m := by
  rintro _ ⟨_, h₁, _, h₂, rfl⟩
  rw [AddSubmonoid.mem_gradedLevel_iff, AlgebraValuation.mem_seriesSemigroup_iff] at h₁ h₂ ⊢
  obtain ⟨f, hf, hvf⟩ := h₁; obtain ⟨g, hg, hvg⟩ := h₂
  exact ⟨f * g, hmul (Submodule.mul_mem_mul hf hg), by rw [v.map_mul, hvf, hvg, ← WithTop.coe_add]⟩

/-- **Lazarsfeld–Mustaţă volume superadditivity** under `W₁ m * W₂ m ≤ W₃ m` for `1 ≤ m`. -/
theorem volume_real_rpow_seriesNewtonOkounkovBody_add_le {d : ℕ} (hd : 1 ≤ d)
    (e : Γ →+ (Fin d → ℤ)) (hmul : ∀ m : ℕ, 1 ≤ m → W₁ m * W₂ m ≤ W₃ m)
    (hne₁ : (v.seriesNewtonOkounkovBody W₁ ((intPiCastAddHom d).comp e)).Nonempty)
    (hne₂ : (v.seriesNewtonOkounkovBody W₂ ((intPiCastAddHom d).comp e)).Nonempty)
    (hfin : volume (v.seriesNewtonOkounkovBody W₃ ((intPiCastAddHom d).comp e)) ≠ ⊤) :
    volume.real (v.seriesNewtonOkounkovBody W₁ ((intPiCastAddHom d).comp e)) ^ ((d : ℝ)⁻¹) +
      volume.real (v.seriesNewtonOkounkovBody W₂ ((intPiCastAddHom d).comp e)) ^ ((d : ℝ)⁻¹) ≤
        volume.real (v.seriesNewtonOkounkovBody W₃ ((intPiCastAddHom d).comp e)) ^ ((d : ℝ)⁻¹) := by
  let mapS := fun S : AddSubmonoid (Γ × ℕ) ↦ S.map (e.prodMap (AddMonoidHom.id ℕ))
  have hadd (m : ℕ) (hm : 1 ≤ m) :
      (mapS (v.seriesSemigroup W₁)).gradedLevel m + (mapS (v.seriesSemigroup W₂)).gradedLevel m ⊆
        (mapS (v.seriesSemigroup W₃)).gradedLevel m := by
    simp only [mapS, AddSubmonoid.gradedLevel_map_prodMap, ← Set.image_add]
    exact Set.image_mono (v.gradedLevel_seriesSemigroup_add_subset_of_mul_le (hmul m hm))
  have hb (W : ℕ → Submodule k A) [IsGradedLinearSeries W] :
      (mapS (v.seriesSemigroup W)).newtonOkounkovBody (intPiCastAddHom d) =
        v.seriesNewtonOkounkovBody W ((intPiCastAddHom d).comp e) :=
    (AddSubmonoid.newtonOkounkovBody_map_prodMap _ e (intPiCastAddHom d)).trans
      (v.seriesNewtonOkounkovBody_def W _).symm
  simpa only [hb] using AddSubmonoid.volume_real_rpow_newtonOkounkovBody_add_le hd hadd
    ((hb W₁).symm ▸ hne₁) ((hb W₂).symm ▸ hne₂) ((hb W₃).symm ▸ hfin)
end SeriesBrunnMinkowski
end AlgebraValuation
