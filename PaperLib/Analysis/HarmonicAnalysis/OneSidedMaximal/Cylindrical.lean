module

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Continuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.DecreasingRearrangement
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Cylindrical Tensor Extensions for One-Sided Maximal Operators and Weak-$L^p$ Integration

Foundational cylindrical tensor extension theory for the continuous forward one-sided
Hardy–Littlewood maximal operator on `EuclideanSpace ℝ (Fin d)` and the finite-measure weak-$L^p$
distribution integral inequality:
1. Coordinate prefix projections (`firstCoordProj`) and cylindrical lifts (`cylindricalLift`),
   Borel measurability, and preservation of local integrability
   (`locallyIntegrable_cylindricalLift`).
2. Exact invariance of the two-weight one-sided Muckenhoupt characteristic under cylindrical tensor
   extensions (`oneSidedMuckenhouptConst_cylindrical`).
3. Weak-type $(p, p)$ operator norm comparison (`oneSidedMaximalWeakOpNorm_cylindrical`) and
   unboundedness transfer (`oneSidedMaximalWeakOpNorm_cylindrical_eq_top`) across dimensions
   $1 \le k \le d$.
4. Finite-measure weak-$L^p$ distribution integral inequality
   (`lintegral_le_of_eLorentzNorm_top_right`).

## Main declarations

* `MeasureTheory.firstCoordProj`, `MeasureTheory.cylindricalLift`,
  `MeasureTheory.firstCoordProj_def`, `MeasureTheory.firstCoordProj_apply`,
  `MeasureTheory.cylindricalLift_def`, `MeasureTheory.cylindricalLift_apply`,
  `MeasureTheory.measurable_firstCoordProj`, `MeasureTheory.Measurable.cylindricalLift`,
  `MeasureTheory.locallyIntegrable_cylindricalLift`,
  `MeasureTheory.oneSidedMuckenhouptConst_cylindrical`,
  `MeasureTheory.oneSidedMaximalWeakOpNorm_cylindrical`,
  `MeasureTheory.oneSidedMaximalWeakOpNorm_cylindrical_eq_top`, and
  `MeasureTheory.lintegral_le_of_eLorentzNorm_top_right`.

## References

* Dinghuai Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher
  Dimensions*, arXiv:2609.08975 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Coordinate Prefix Projections and Cylindrical Tensor Lifts -/

section CylindricalLift

/-- Coordinate projection from `EuclideanSpace ℝ (Fin d)` onto the first `k` coordinates
`EuclideanSpace ℝ (Fin k)` for `k ≤ d`. -/
def firstCoordProj {k d : ℕ} (hkd : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j : Fin k ↦ x (Fin.castLE hkd j)

/-- Cylindrical tensor lift of `g : EuclideanSpace ℝ (Fin k) → α` to
`EuclideanSpace ℝ (Fin d)` for `k ≤ d`. -/
def cylindricalLift {k d : ℕ} {α : Type*} (hkd : k ≤ d) (g : EuclideanSpace ℝ (Fin k) → α)
    (x : EuclideanSpace ℝ (Fin d)) : α := g (firstCoordProj hkd x)

/-- Definitional unfolding of `MeasureTheory.firstCoordProj`. -/
theorem firstCoordProj_def {k d : ℕ} (hkd : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    firstCoordProj hkd x = WithLp.toLp 2 fun j : Fin k ↦ x (Fin.castLE hkd j) := by rfl

@[simp, grind =]
theorem firstCoordProj_apply {k d : ℕ} (hkd : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    firstCoordProj hkd x j = x (Fin.castLE hkd j) := by rfl

/-- Definitional unfolding of `MeasureTheory.cylindricalLift`. -/
theorem cylindricalLift_def {k d : ℕ} {α : Type*} (hkd : k ≤ d)
    (g : EuclideanSpace ℝ (Fin k) → α) (x : EuclideanSpace ℝ (Fin d)) :
    cylindricalLift hkd g x = g (firstCoordProj hkd x) := by rfl

@[simp, grind =]
theorem cylindricalLift_apply {k d : ℕ} {α : Type*} (hkd : k ≤ d)
    (g : EuclideanSpace ℝ (Fin k) → α) (x : EuclideanSpace ℝ (Fin d)) :
    cylindricalLift hkd g x = g (firstCoordProj hkd x) := by rfl

private lemma continuous_firstCoordProj {k d : ℕ} (hkd : k ≤ d) :
    Continuous (firstCoordProj hkd) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp (continuous_pi fun j ↦
    (continuous_apply (Fin.castLE hkd j)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))

/-- Borel measurability of `firstCoordProj hkd`. -/
@[fun_prop]
theorem measurable_firstCoordProj {k d : ℕ} (hkd : k ≤ d) : Measurable (firstCoordProj hkd) :=
  (continuous_firstCoordProj hkd).measurable

/-- Borel measurability of `cylindricalLift hkd g` when `g` is measurable. -/
@[fun_prop]
theorem Measurable.cylindricalLift {k d : ℕ} {α : Type*} [MeasurableSpace α]
    {hkd : k ≤ d} {g : EuclideanSpace ℝ (Fin k) → α} (hg : Measurable g) :
    Measurable (cylindricalLift hkd g) := hg.comp (measurable_firstCoordProj hkd)

private def splitIndexEquiv {k d : ℕ} (hkd : k ≤ d) : Fin k ⊕ Fin (d - k) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkd))

private def splitEquiv {k d : ℕ} (hkd : k ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.trans <|
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (splitIndexEquiv hkd)).symm.trans <|
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (d - k) ↦ ℝ)).trans
        ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (Fin (d - k) → ℝ)))

private lemma splitEquiv_fst {k d : ℕ} (hkd : k ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    (splitEquiv hkd x).1 = firstCoordProj hkd x :=
  (WithLp.equiv 2 (Fin k → ℝ)).injective (funext fun _ ↦ congrArg x (Fin.ext rfl))

private lemma splitEquiv_preimage_cubePos {k d : ℕ} (hkd : k ≤ d) (a : EuclideanSpace ℝ (Fin d))
    (h : ℝ) : splitEquiv hkd ⁻¹' (oneSidedCubePos (splitEquiv hkd a).1 h ×ˢ
      oneSidedCubePos (splitEquiv hkd a).2 h) = oneSidedCubePos a h := by
  ext y; simp only [mem_preimage, mem_prod, mem_oneSidedCubePos]
  refine ⟨fun ⟨hy1, hy2⟩ idx ↦ ?_, fun hy ↦ ⟨fun j ↦ hy _, fun i ↦ hy _⟩⟩
  rcases (splitIndexEquiv hkd).surjective idx with ⟨b, rfl⟩
  rcases b with j | i <;> [exact hy1 j; exact hy2 i]

private lemma splitEquiv_preimage_cubeNeg {k d : ℕ} (hkd : k ≤ d) (a : EuclideanSpace ℝ (Fin d))
    (h : ℝ) : splitEquiv hkd ⁻¹' (oneSidedCubeNeg (splitEquiv hkd a).1 h ×ˢ
      oneSidedCubeNeg (splitEquiv hkd a).2 h) = oneSidedCubeNeg a h := by
  ext y; simp only [mem_preimage, mem_prod, mem_oneSidedCubeNeg]
  refine ⟨fun ⟨hy1, hy2⟩ idx ↦ ?_, fun hy ↦ ⟨fun j ↦ hy _, fun i ↦ hy _⟩⟩
  rcases (splitIndexEquiv hkd).surjective idx with ⟨b, rfl⟩
  rcases b with j | i <;> [exact hy1 j; exact hy2 i]

private lemma measurePreserving_splitEquiv {k d : ℕ} (hkd : k ≤ d) :
    MeasurePreserving (splitEquiv hkd) volume (volume.prod volume) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm.prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d - k))).symm).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (d - k) ↦ (volume : Measure ℝ))).comp
      (((volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) (splitIndexEquiv hkd)).symm
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (splitIndexEquiv hkd))).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))))

private lemma continuous_splitEquiv {k d : ℕ} (hkd : k ≤ d) : Continuous (splitEquiv hkd) :=
  Continuous.prodMk ((continuous_firstCoordProj hkd).congr fun x ↦ (splitEquiv_fst hkd x).symm)
    ((PiLp.continuous_toLp 2 (fun _ : Fin (d - k) ↦ ℝ)).comp (continuous_pi fun i ↦
      (continuous_apply (splitIndexEquiv hkd (.inr i))).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))))

/-- Local integrability of `cylindricalLift hkd g` with respect to `volume` when `g` is locally
integrable. -/
theorem locallyIntegrable_cylindricalLift {k d : ℕ} (hkd : k ≤ d)
    {E : Type*} [NormedAddCommGroup E] {g : EuclideanSpace ℝ (Fin k) → E}
    (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (cylindricalLift hkd g) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  let K₁ := Prod.fst '' ((splitEquiv hkd) '' K); let K₂ := Prod.snd '' ((splitEquiv hkd) '' K)
  have hΦK : IsCompact ((splitEquiv hkd) '' K) := hK.image (continuous_splitEquiv hkd)
  have : IsFiniteMeasure (volume.restrict K₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hΦK.image continuous_snd).measure_lt_top⟩
  have hint_prod : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦ g p.1)
      (K₁ ×ˢ K₂) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hg.integrableOn_isCompact (hΦK.image continuous_fst)).comp_fst (volume.restrict K₂)
  have hcomp := ((measurePreserving_splitEquiv hkd).integrableOn_comp_preimage
    (splitEquiv hkd).measurableEmbedding).2 (hint_prod.mono_set Set.subset_prod)
  rw [(splitEquiv hkd).preimage_image K] at hcomp
  exact hcomp.congr_fun (fun x _ ↦ by
    change g (splitEquiv hkd x).1 = g (firstCoordProj hkd x); rw [splitEquiv_fst]) hK.measurableSet

private lemma lintegral_prod_fst_le_setLIntegral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    (u : α → ℝ≥0∞) {A : Set α} (hA : MeasurableSet A) {B : Set β} (hB : MeasurableSet B) :
    (∫⁻ x in A, u x ∂μ) * ν B ≤ ∫⁻ p in A ×ˢ B, u p.1 ∂(μ.prod ν) := by
  rw [← lintegral_indicator hA, ← lintegral_indicator (hA.prod hB),
    ← iSup_lintegral_measurable_le_eq_lintegral (A.indicator u), ENNReal.iSup_mul]
  refine iSup_le fun g ↦ ?_; rw [ENNReal.iSup_mul]; refine iSup_le fun hg ↦ ?_
  rw [ENNReal.iSup_mul]; refine iSup_le fun hgu ↦ ?_
  calc (∫⁻ x, g x ∂μ) * ν B
      = ∫⁻ p : α × β, g p.1 * B.indicator (fun _ ↦ 1) p.2 ∂(μ.prod ν) := by
        rw [lintegral_prod_mul hg.aemeasurable (measurable_const.indicator hB).aemeasurable,
          lintegral_indicator hB, setLIntegral_one]
    _ ≤ ∫⁻ p : α × β, (A ×ˢ B).indicator (fun p : α × β ↦ u p.1) p ∂(μ.prod ν) := by
        refine lintegral_mono fun ⟨x, y⟩ ↦ ?_; by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
        · simpa [hx, hy] using hgu x
        · simp [hy]
        · have hgx : g x = 0 := le_antisymm (by simpa [hx] using hgu x) zero_le
          simp [hx, hy, hgx]
        · simp [hy]

private lemma setLIntegral_cylindricalLift_prod {k d : ℕ} (hkd : k ≤ d)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    {S : Set (EuclideanSpace ℝ (Fin d))} {S₁ : Set (EuclideanSpace ℝ (Fin k))}
    (hS₁ : MeasurableSet S₁) {S₂ : Set (EuclideanSpace ℝ (Fin (d - k)))}
    (hS₂ : MeasurableSet S₂) (hpre : (splitEquiv hkd).symm ⁻¹' S = S₁ ×ˢ S₂) :
    ∫⁻ y in S, cylindricalLift hkd u y ∂volume = (∫⁻ y' in S₁, u y' ∂volume) * volume S₂ := by
  rw [← (measurePreserving_splitEquiv hkd).symm.setLIntegral_comp_preimage_emb
    (splitEquiv hkd).symm.measurableEmbedding (fun y ↦ cylindricalLift hkd u y) _, hpre]
  simp_rw [fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦ show
    cylindricalLift hkd u ((splitEquiv hkd).symm p) = u p.1 from by
      rw [cylindricalLift_apply, ← splitEquiv_fst hkd ((splitEquiv hkd).symm p),
        (splitEquiv hkd).apply_symm_apply]]
  rw [← lintegral_indicator (hS₁.prod hS₂), show (S₁ ×ˢ S₂).indicator
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦ u p.1) =
      fun p ↦ S₁.indicator u p.1 * S₂.indicator (fun _ ↦ 1) p.2 from by
        ext ⟨y', y''⟩; by_cases hy' : y' ∈ S₁ <;> by_cases hy'' : y'' ∈ S₂ <;> simp [hy', hy''],
    lintegral_prod_mul (hu.indicator hS₁).aemeasurable
      (measurable_const.indicator hS₂).aemeasurable, lintegral_indicator hS₁,
    lintegral_indicator hS₂, setLIntegral_one]

private lemma setLIntegral_cylindricalLift_cubePos {k d : ℕ} (hkd : k ≤ d)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    (a : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y in oneSidedCubePos a h, cylindricalLift hkd u y ∂volume =
      (∫⁻ y' in oneSidedCubePos (firstCoordProj hkd a) h, u y' ∂volume) *
        ENNReal.ofReal h ^ (d - k) := by
  rw [setLIntegral_cylindricalLift_prod hkd hu (measurableSet_oneSidedCubePos _ h)
    (measurableSet_oneSidedCubePos _ h) (by
      ext p; have hp := ((splitEquiv hkd).apply_symm_apply p).symm
      rw [mem_preimage, ← splitEquiv_preimage_cubePos hkd a h, mem_preimage, ← hp,
        splitEquiv_fst hkd a]), volume_oneSidedCubePos _ hh.le]

private lemma setLIntegral_cylindricalLift_cubeNeg {k d : ℕ} (hkd : k ≤ d)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    (a : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y in oneSidedCubeNeg a h, cylindricalLift hkd u y ∂volume =
      (∫⁻ y' in oneSidedCubeNeg (firstCoordProj hkd a) h, u y' ∂volume) *
        ENNReal.ofReal h ^ (d - k) := by
  rw [setLIntegral_cylindricalLift_prod hkd hu (measurableSet_oneSidedCubeNeg _ h)
    (measurableSet_oneSidedCubeNeg _ h) (by
      ext p; have hp := ((splitEquiv hkd).apply_symm_apply p).symm
      rw [mem_preimage, ← splitEquiv_preimage_cubeNeg hkd a h, mem_preimage, ← hp,
        splitEquiv_fst hkd a]), volume_oneSidedCubeNeg _ hh.le]

/-- Exact invariance of the two-weight one-sided Muckenhoupt characteristic under cylindrical
tensor extension from `EuclideanSpace ℝ (Fin k)` to `EuclideanSpace ℝ (Fin d)` for
`1 ≤ k ≤ d`. -/
theorem oneSidedMuckenhouptConst_cylindrical {k d : ℕ} (_hk : 1 ≤ k) (hkd : k ≤ d)
    {p : ℝ} (hp : 1 < p) {w v : EuclideanSpace ℝ (Fin k) → ℝ≥0∞}
    (hw : Measurable w) (hv : Measurable v) :
    oneSidedMuckenhouptConst d p (cylindricalLift hkd w) (cylindricalLift hkd v) =
      oneSidedMuckenhouptConst k p w v := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hdual_meas : Measurable (oneSidedDualWeight p v) := by
    rw [show oneSidedDualWeight p v = fun x ↦ v x ^ (-(1 / (p - 1))) from
      funext (oneSidedDualWeight_def p v)]
    exact hv.pow_const _
  have hterm : ∀ (a : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 < h →
      ((∫⁻ y in oneSidedCubeNeg a h, cylindricalLift hkd w y ∂volume) *
        (∫⁻ y in oneSidedCubePos a h,
          oneSidedDualWeight p (cylindricalLift hkd v) y ∂volume) ^ (p - 1)) /
        ENNReal.ofReal h ^ (d * p : ℝ) =
      ((∫⁻ y' in oneSidedCubeNeg (firstCoordProj hkd a) h, w y' ∂volume) *
        (∫⁻ y' in oneSidedCubePos (firstCoordProj hkd a) h,
          oneSidedDualWeight p v y' ∂volume) ^ (p - 1)) /
        ENNReal.ofReal h ^ (k * p : ℝ) := by
    intro a h hh; have hr0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh).ne'
    rw [setLIntegral_cylindricalLift_cubeNeg hkd hw a hh,
      show oneSidedDualWeight p (cylindricalLift hkd v) =
        cylindricalLift hkd (oneSidedDualWeight p v) from by
          ext y; simp only [oneSidedDualWeight_def, cylindricalLift_apply],
      setLIntegral_cylindricalLift_cubePos hkd hdual_meas a hh,
      ENNReal.mul_rpow_of_nonneg _ _ hp1.le, mul_mul_mul_comm,
      show ENNReal.ofReal h ^ (d - k) * (ENNReal.ofReal h ^ (d - k)) ^ (p - 1) =
        ENNReal.ofReal h ^ (((d - k : ℕ) : ℝ) * p) from by
          rw [← ENNReal.rpow_natCast (ENNReal.ofReal h) (d - k), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top]; congr 1; ring,
      show ENNReal.ofReal h ^ (d * p : ℝ) =
        ENNReal.ofReal h ^ (k * p : ℝ) * ENNReal.ofReal h ^ (((d - k : ℕ) : ℝ) * p) from by
          rw [← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top]; congr 1
          rw [Nat.cast_sub hkd, sub_mul, add_sub_cancel],
      ENNReal.mul_div_mul_right _ _
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hh) ENNReal.ofReal_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0.le)
          ENNReal.ofReal_ne_top)]
  rw [oneSidedMuckenhouptConst_def, oneSidedMuckenhouptConst_def]
  refine le_antisymm (iSup₂_le fun a h ↦ iSup_le fun hh ↦ by
      rw [hterm a hh]; exact le_iSup₂_of_le (firstCoordProj hkd a) h (le_iSup_of_le hh le_rfl))
    (iSup₂_le fun a' h ↦ iSup_le fun hh ↦ le_iSup₂_of_le ((splitEquiv hkd).symm (a', 0)) h
      (le_iSup_of_le hh (by rw [hterm ((splitEquiv hkd).symm (a', 0)) hh, show
        firstCoordProj hkd ((splitEquiv hkd).symm (a', 0)) = a' from by
          rw [← splitEquiv_fst hkd _, (splitEquiv hkd).apply_symm_apply]])))

private lemma map_splitEquiv_withDensity {k d : ℕ} (hkd : k ≤ d)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    Measure.map (splitEquiv hkd) (volume.withDensity (cylindricalLift hkd u)) =
      (volume.withDensity u).prod volume := by
  let Φ := splitEquiv hkd
  rw [MeasurableEquiv.map_withDensity Φ volume (cylindricalLift hkd u),
    (measurePreserving_splitEquiv hkd).map_eq,
    show (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦
      cylindricalLift hkd u (Φ.symm p)) = fun p ↦ u p.1 from by
        ext p; rw [cylindricalLift_apply, ← splitEquiv_fst hkd (Φ.symm p), Φ.apply_symm_apply]]
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.prod_apply hS,
    lintegral_withDensity_eq_lintegral_mul volume hu (measurable_measure_prodMk_left hS),
    lintegral_prod (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦
      S.indicator (fun q ↦ u q.1) p) ((hu.comp measurable_fst).indicator hS).aemeasurable]
  refine lintegral_congr fun x' ↦ ?_
  rw [show (fun x'' ↦ S.indicator (fun p : EuclideanSpace ℝ (Fin k) ×
      EuclideanSpace ℝ (Fin (d - k)) ↦ u p.1) (x', x'')) =
      fun x'' ↦ u x' * (Prod.mk x' ⁻¹' S).indicator (fun _ ↦ 1) x'' from by
        ext x''; by_cases hx : (x', x'') ∈ S <;> simp [hx],
    lintegral_const_mul _ (measurable_const.indicator (hS.preimage measurable_prodMk_left)),
    lintegral_indicator (hS.preimage measurable_prodMk_left), setLIntegral_one, Pi.mul_apply]

private lemma eLpNorm_cylindricalTestFun {k d : ℕ} (hkd : k ≤ d)
    {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (v : EuclideanSpace ℝ (Fin k) → ℝ≥0∞)
    (hv : Measurable v) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.withDensity v)) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
      (oneSidedCubePos (0 : EuclideanSpace ℝ (Fin (d - k))) (2 * R)).indicator
        (fun _ ↦ (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)) * f (splitEquiv hkd x).1)
        (splitEquiv hkd x).2)
      (ENNReal.ofReal p) (volume.withDensity (cylindricalLift hkd v)) =
    eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  let Q₂ : Set (EuclideanSpace ℝ (Fin (d - k))) := oneSidedCubePos 0 (2 * R)
  let c : ℝ := (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)); have hc_pos : 0 < c := by positivity
  let G : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) → ℝ :=
    (Set.univ ×ˢ Q₂).indicator (fun q ↦ c * f q.1)
  have hG_meas : AEStronglyMeasurable G ((volume.withDensity v).prod volume) :=
    (hf_meas.comp_fst.const_mul c).indicator
      (MeasurableSet.univ.prod (measurableSet_oneSidedCubePos 0 (2 * R)))
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      Q₂.indicator (fun _ ↦ c * f (splitEquiv hkd x).1) (splitEquiv hkd x).2) =
      G ∘ splitEquiv hkd from by ext x; by_cases hx : (splitEquiv hkd x).2 ∈ Q₂ <;> simp [G, hx],
    eLpNorm_comp_measurePreserving hG_meas
      ⟨(splitEquiv hkd).measurable, map_splitEquiv_withDensity hkd hv⟩]
  have hpow_eq : eLpNorm G (ENNReal.ofReal p) ((volume.withDensity v).prod volume) ^ p =
      eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hG_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal hp0.le]
    simp_rw [fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k)) ↦ show
      ‖G q‖ₑ ^ p = (ENNReal.ofReal c ^ p * ‖f q.1‖ₑ ^ p) * Q₂.indicator (fun _ ↦ 1) q.2 from by
        by_cases hx'' : q.2 ∈ Q₂
        · simp [G, hx'', Real.eNorm_of_nonneg hc_pos.le, ENNReal.mul_rpow_of_nonneg, hp0.le]
        · simp [G, hx'', ENNReal.zero_rpow_of_pos hp0]]
    rw [lintegral_prod_mul ((hf_meas.eNorm.pow_const p).const_mul _)
      (measurable_const.indicator (measurableSet_oneSidedCubePos 0 (2 * R))).aemeasurable,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      lintegral_indicator (measurableSet_oneSidedCubePos 0 (2 * R)), setLIntegral_one,
      volume_oneSidedCubePos 0 (by positivity : 0 ≤ 2 * R), mul_assoc, mul_left_comm,
      show ENNReal.ofReal c ^ p * ENNReal.ofReal (2 * R) ^ (d - k) = 1 from by
        rw [← ENNReal.rpow_natCast (ENNReal.ofReal (2 * R)) (d - k),
          ENNReal.ofReal_rpow_of_pos hc_pos, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * R),
          show -(((d - k : ℕ) : ℝ) / p) * p + ((d - k : ℕ) : ℝ) = 0 by
            field_simp [hp0.ne']; ring, Real.rpow_zero, ENNReal.ofReal_one], mul_one]
  have h1 := ENNReal.rpow_le_rpow hpow_eq.le (one_div_pos.2 hp0).le
  have h2 := ENNReal.rpow_le_rpow hpow_eq.ge (one_div_pos.2 hp0).le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at h1 h2; exact le_antisymm h1 h2

private lemma truncOneSidedMaximal_le_cylindricalTestFun {k d : ℕ} (hkd : k ≤ d)
    {p R : ℝ} (hR : 0 < R) (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx1 : (splitEquiv hkd x).2 ∈ oneSidedCubePos 0 R) :
    ENNReal.ofReal ((2 * R) ^ (-(((d - k : ℕ) : ℝ) / p))) *
        truncOneSidedMaximal k R f (splitEquiv hkd x).1 ≤
      oneSidedMaximal d (fun y : EuclideanSpace ℝ (Fin d) ↦
        (oneSidedCubePos (0 : EuclideanSpace ℝ (Fin (d - k))) (2 * R)).indicator
          (fun _ ↦ (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)) * f (splitEquiv hkd y).1)
          (splitEquiv hkd y).2) x := by
  let Φ := splitEquiv hkd; let Q₂ := oneSidedCubePos (0 : EuclideanSpace ℝ (Fin (d - k))) (2 * R)
  let c : ℝ := (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)); have hc_pos : 0 < c := by positivity
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Q₂.indicator (fun _ ↦ c * f (Φ y).1) (Φ y).2
  rw [truncOneSidedMaximal_def, ENNReal.mul_iSup]; refine iSup_le fun h ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hh ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun _ ↦ ?_
  have hsub : oneSidedCubePos (Φ x).1 h ×ˢ oneSidedCubePos (Φ x).2 h ⊆
      oneSidedCubePos (Φ x).1 h ×ˢ Q₂ := fun ⟨_, _⟩ ⟨hy', hy''⟩ ↦
    ⟨hy', mem_oneSidedCubePos.2 fun i ↦
      ⟨(mem_oneSidedCubePos.1 hx1 i).1.trans (mem_oneSidedCubePos.1 hy'' i).1,
        by linarith [(mem_oneSidedCubePos.1 hx1 i).2, (mem_oneSidedCubePos.1 hy'' i).2]⟩⟩
  have hint_ge : (ENNReal.ofReal c * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume) *
      ENNReal.ofReal h ^ (d - k) ≤ ∫⁻ y in oneSidedCubePos x h, ‖F y‖ₑ ∂volume := by
    have hcongr : ∫⁻ q in oneSidedCubePos (Φ x).1 h ×ˢ oneSidedCubePos (Φ x).2 h,
        ‖F (Φ.symm q)‖ₑ ∂(volume.prod volume) =
        ∫⁻ q in oneSidedCubePos (Φ x).1 h ×ˢ oneSidedCubePos (Φ x).2 h,
        ENNReal.ofReal c * ‖f q.1‖ₑ ∂(volume.prod volume) :=
      setLIntegral_congr_fun ((measurableSet_oneSidedCubePos _ h).prod
        (measurableSet_oneSidedCubePos _ h)) fun q hq ↦ by
          change ‖Q₂.indicator (fun _ ↦ c * f (Φ (Φ.symm q)).1) (Φ (Φ.symm q)).2‖ₑ =
            ENNReal.ofReal c * ‖f q.1‖ₑ
          rw [Φ.apply_symm_apply, indicator_of_mem (hsub hq).2, eNorm_mul,
            Real.eNorm_of_nonneg hc_pos.le]
    rw [← (measurePreserving_splitEquiv hkd).symm.setLIntegral_comp_preimage_emb
      Φ.symm.measurableEmbedding (fun y ↦ ‖F y‖ₑ) _, show Φ.symm ⁻¹' oneSidedCubePos x h =
        oneSidedCubePos (Φ x).1 h ×ˢ oneSidedCubePos (Φ x).2 h from by
          ext q; have hq := (Φ.apply_symm_apply q).symm
          rw [mem_preimage, ← splitEquiv_preimage_cubePos hkd x h, mem_preimage, ← hq],
      hcongr, ← volume_oneSidedCubePos (Φ x).2 hh.le,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_prod_fst_le_setLIntegral volume volume
      (fun y' ↦ ENNReal.ofReal c * ‖f y'‖ₑ) (measurableSet_oneSidedCubePos (Φ x).1 h)
      (measurableSet_oneSidedCubePos (Φ x).2 h)
  have hc_h : ENNReal.ofReal c *
        ((ENNReal.ofReal h)⁻¹ ^ k * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume) =
      ((ENNReal.ofReal h)⁻¹ ^ k * (ENNReal.ofReal h)⁻¹ ^ (d - k)) *
        ((ENNReal.ofReal c * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume) *
          ENNReal.ofReal h ^ (d - k)) := by
    rw [show ((ENNReal.ofReal h)⁻¹ ^ k * (ENNReal.ofReal h)⁻¹ ^ (d - k)) *
        ((ENNReal.ofReal c * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume) *
          ENNReal.ofReal h ^ (d - k)) =
        ((ENNReal.ofReal h)⁻¹ ^ k *
          (ENNReal.ofReal c * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume)) *
          ((ENNReal.ofReal h)⁻¹ ^ (d - k) * ENNReal.ofReal h ^ (d - k)) from by ring,
      ← mul_pow, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top,
      one_pow, mul_one]; ring
  calc ENNReal.ofReal c *
        ((ENNReal.ofReal h)⁻¹ ^ k * ∫⁻ y' in oneSidedCubePos (Φ x).1 h, ‖f y'‖ₑ ∂volume)
      ≤ (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖F y‖ₑ ∂volume := by
        rw [hc_h, ← pow_add, Nat.add_sub_cancel' hkd]; gcongr
    _ ≤ oneSidedMaximal d F x := by rw [oneSidedMaximal_def]; exact le_iSup₂_of_le h hh le_rfl

private lemma eLorentzNorm_trunc_le_cylindricalTestFun {k d : ℕ} (hkd : k ≤ d)
    {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (w : EuclideanSpace ℝ (Fin k) → ℝ≥0∞)
    (hw : Measurable w) (f : EuclideanSpace ℝ (Fin k) → ℝ) :
    ENNReal.ofReal (2 ^ (-(((d - k : ℕ) : ℝ) / p))) *
        eLorentzNorm (truncOneSidedMaximal k R f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
      eLorentzNorm (oneSidedMaximal d (fun y : EuclideanSpace ℝ (Fin d) ↦
        (oneSidedCubePos (0 : EuclideanSpace ℝ (Fin (d - k))) (2 * R)).indicator
          (fun _ ↦ (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)) * f (splitEquiv hkd y).1)
          (splitEquiv hkd y).2))
        (ENNReal.ofReal p) ∞ (volume.withDensity (cylindricalLift hkd w)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  let Φ := splitEquiv hkd; let wLift := cylindricalLift hkd w
  let c : ℝ := (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)); have hc_pos : 0 < c := by positivity
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (oneSidedCubePos 0 (2 * R)).indicator (fun _ ↦ c * f (Φ y).1) (Φ y).2
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv, ENNReal.mul_iSup]
  refine iSup_le fun t ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun ht ↦ ?_
  let t' : ℝ := c * t; have ht' : 0 < t' := mul_pos hc_pos ht
  let E_k :=
    {x' : EuclideanSpace ℝ (Fin k) | ENNReal.ofReal t < ‖truncOneSidedMaximal k R f x'‖ₑ}
  let E_d := {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t' < ‖oneSidedMaximal d F x‖ₑ}
  have hmeas_d : (volume.withDensity w) E_k * ENNReal.ofReal R ^ (d - k) ≤
      (volume.withDensity wLift) E_d := by
    rw [← volume_oneSidedCubePos 0 hR.le, ← Measure.prod_prod, ← map_splitEquiv_withDensity hkd hw,
      Measure.map_apply Φ.measurable ((measurableSet_lt measurable_const
        (measurable_truncOneSidedMaximal hR f).eNorm).prod (measurableSet_oneSidedCubePos 0 R))]
    refine measure_mono fun x ⟨hxk, hx1⟩ ↦ ?_
    simp only [E_d, mem_ofPred_eq, eNorm_eq_self] at hxk hx1 ⊢
    have hmul := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hc_pos).ne'
      ENNReal.ofReal_ne_top).2 hxk
    rw [← ENNReal.ofReal_mul hc_pos.le] at hmul
    exact hmul.trans_le (truncOneSidedMaximal_le_cylindricalTestFun hkd hR f x hx1)
  have hpow_d : (volume.withDensity w) E_k ^ (1 / p) *
      ENNReal.ofReal (R ^ (((d - k : ℕ) : ℝ) / p)) ≤ (volume.withDensity wLift) E_d ^ (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_pos hR (p := ((d - k : ℕ) : ℝ) / p),
      ← mul_one_div ((d - k : ℕ) : ℝ) p, ENNReal.rpow_mul, ENNReal.rpow_natCast,
      ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp0).le]
    exact ENNReal.rpow_le_rpow hmeas_d (one_div_pos.2 hp0).le
  have hconst_prod : ENNReal.ofReal (2 ^ (-(((d - k : ℕ) : ℝ) / p))) * ENNReal.ofReal t =
      ENNReal.ofReal t' * ENNReal.ofReal (R ^ (((d - k : ℕ) : ℝ) / p)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [t', c]; rw [Real.mul_rpow two_pos.le hR.le, show
      2 ^ (-(((d - k : ℕ) : ℝ) / p)) * t = 2 ^ (-(((d - k : ℕ) : ℝ) / p)) *
        (R ^ (-(((d - k : ℕ) : ℝ) / p)) * R ^ (((d - k : ℕ) : ℝ) / p)) * t from by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one]]; ring
  calc ENNReal.ofReal (2 ^ (-(((d - k : ℕ) : ℝ) / p))) *
        (ENNReal.ofReal t * (volume.withDensity w) E_k ^ (1 / p))
      ≤ ENNReal.ofReal t' * (volume.withDensity wLift) E_d ^ (1 / p) := by
        rw [← mul_assoc, hconst_prod, mul_assoc,
          mul_comm (ENNReal.ofReal (R ^ (((d - k : ℕ) : ℝ) / p)))]; gcongr
    _ ≤ ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s *
          (volume.withDensity wLift) {x | ENNReal.ofReal s < ‖oneSidedMaximal d F x‖ₑ} ^ (1 / p) :=
        le_iSup₂_of_le t' ht' le_rfl

/-- Cylindrical tensor comparison of weak-type `(p, p)` operator norms from
`EuclideanSpace ℝ (Fin k)` to `EuclideanSpace ℝ (Fin d)` for `1 ≤ k ≤ d`. -/
theorem oneSidedMaximalWeakOpNorm_cylindrical {k d : ℕ} (_hk : 1 ≤ k) (hkd : k ≤ d)
    {p : ℝ} (hp : 1 < p) {w v : EuclideanSpace ℝ (Fin k) → ℝ≥0∞}
    (hw : Measurable w) (hv : Measurable v) :
    oneSidedMaximalWeakOpNorm k p w v ≤
      ENNReal.ofReal (2 ^ ((d - k : ℝ) / p)) *
        oneSidedMaximalWeakOpNorm d p (cylindricalLift hkd w) (cylindricalLift hkd v) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  let wLift := cylindricalLift hkd w; let vLift := cylindricalLift hkd v
  rw [oneSidedMaximalWeakOpNorm_le_iff]; intro f hf hf0
  have hstep : ∀ n : ℕ,
      eLorentzNorm (truncOneSidedMaximal k (n + 1 : ℕ) f) (ENNReal.ofReal p) ∞
        (volume.withDensity w) ≤
      ENNReal.ofReal (2 ^ ((d - k : ℝ) / p)) * oneSidedMaximalWeakOpNorm d p wLift vLift *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) := by
    intro n; let R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (oneSidedCubePos 0 (2 * R)).indicator
        (fun _ ↦ (2 * R) ^ (-(((d - k : ℕ) : ℝ) / p)) * f (splitEquiv hkd x).1)
        (splitEquiv hkd x).2
    have hF_eLp := eLpNorm_cylindricalTestFun hkd hp hR v hv hf.aestronglyMeasurable
    have hF_mem : MemLp F (ENNReal.ofReal p) (volume.withDensity vLift) :=
      (memLp_iff_eLpNorm_of_ne_zero hq0).2 (hF_eLp ▸ hf.eLpNorm_lt_top)
    have hF_ne : eLpNorm F (ENNReal.ofReal p) (volume.withDensity vLift) ≠ 0 := hF_eLp ▸ hf0
    have hweak_F : eLorentzNorm (oneSidedMaximal d F) (ENNReal.ofReal p) ∞
        (volume.withDensity wLift) ≤
        oneSidedMaximalWeakOpNorm d p wLift vLift *
          eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) := by
      have hdiv_eq : (eLorentzNorm (oneSidedMaximal d F) (ENNReal.ofReal p) ∞
          (volume.withDensity wLift) /
          eLpNorm F (ENNReal.ofReal p) (volume.withDensity vLift)) *
          eLpNorm F (ENNReal.ofReal p) (volume.withDensity vLift) =
          eLorentzNorm (oneSidedMaximal d F) (ENNReal.ofReal p) ∞ (volume.withDensity wLift) :=
        ENNReal.div_mul_cancel hF_ne hF_mem.eLpNorm_lt_top.ne
      rw [← hF_eLp, ← hdiv_eq, oneSidedMaximalWeakOpNorm_def]
      exact mul_le_mul_left (le_iSup₂_of_le F hF_mem (le_iSup_of_le hF_ne le_rfl) :
        _ ≤ ⨆ f, ⨆ (_ : MemLp f (ENNReal.ofReal p) (volume.withDensity vLift)),
          ⨆ (_ : eLpNorm f (ENNReal.ofReal p) (volume.withDensity vLift) ≠ 0),
            eLorentzNorm (oneSidedMaximal d f) (ENNReal.ofReal p) ∞ (volume.withDensity wLift) /
              eLpNorm f (ENNReal.ofReal p) (volume.withDensity vLift)) _
    have hcancel_c : ENNReal.ofReal (2 ^ ((d - k : ℝ) / p)) *
        ENNReal.ofReal (2 ^ (-(((d - k : ℕ) : ℝ) / p))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, Nat.cast_sub hkd,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [show ((n + 1 : ℕ) : ℝ) = R from by simp [R], ← one_mul (eLorentzNorm _ _ _ _),
      ← hcancel_c, mul_assoc, mul_assoc]
    exact mul_le_mul_right ((eLorentzNorm_trunc_le_cylindricalTestFun hkd hp hR w hw f).trans
      hweak_F) _
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv]
  refine iSup₂_le fun t ht ↦ ?_
  have hunion : {x' | ENNReal.ofReal t < ‖oneSidedMaximal k f x'‖ₑ} =
      ⋃ n : ℕ, {x' | ENNReal.ofReal t < ‖truncOneSidedMaximal k (n + 1 : ℕ) f x'‖ₑ} := by
    ext x'; simp only [mem_ofPred_eq, eNorm_eq_self, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
      hn.trans_le (truncOneSidedMaximal_le_oneSidedMaximal k _ f x')⟩
    rw [← iSup_truncOneSidedMaximal_nat_eq k f x', lt_iSup_iff] at hx
    obtain ⟨n, hn⟩ := hx; exact ⟨n, hn.trans_le (truncOneSidedMaximal_mono_radius k (by simp) f x')⟩
  have hmono_set : Monotone fun n : ℕ ↦
      {x' | ENNReal.ofReal t < ‖truncOneSidedMaximal k (n + 1 : ℕ) f x'‖ₑ} :=
    fun _ _ hmn _ hx ↦ hx.trans_le (truncOneSidedMaximal_mono_radius k (by gcongr) _ _)
  rw [hunion, hmono_set.measure_iUnion, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp0),
    ENNReal.mul_iSup]
  refine iSup_le fun n ↦ le_trans (by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 ENNReal.ofReal_ne_top, hqinv]
    exact le_iSup₂_of_le t ht le_rfl) (hstep n)

/-- Unboundedness transfer under cylindrical tensor extension: if `oneSidedMaximalWeakOpNorm k p w v
= ∞`, then `oneSidedMaximalWeakOpNorm d p (cylindricalLift hkd w) (cylindricalLift hkd v) = ∞`. -/
theorem oneSidedMaximalWeakOpNorm_cylindrical_eq_top {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {p : ℝ} (hp : 1 < p) {w v : EuclideanSpace ℝ (Fin k) → ℝ≥0∞}
    (hw : Measurable w) (hv : Measurable v)
    (htop : oneSidedMaximalWeakOpNorm k p w v = ∞) :
    oneSidedMaximalWeakOpNorm d p (cylindricalLift hkd w) (cylindricalLift hkd v) = ∞ := by
  have hle := oneSidedMaximalWeakOpNorm_cylindrical hk hkd hp hw hv
  rw [htop, top_le_iff] at hle; by_contra hne
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne hle

end CylindricalLift

/-! ### 2. Finite-Measure Weak-$L^p$ Distribution Integral Inequality -/

section WeakDistributionIntegral

/-- General finite-measure weak-`L^p` distribution integral bound: for `1 < p` and a measurable
function `u : α → ℝ≥0∞` on a measure space with `μ Set.univ ≤ M < ∞`,
`∫⁻ x, u x ∂μ ≤ ENNReal.ofReal (p / (p - 1)) * eLorentzNorm u (ENNReal.ofReal p) ∞ μ *
M ^ ((p - 1) / p)`. -/
theorem lintegral_le_of_eLorentzNorm_top_right {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {M : ℝ≥0∞} (hM : μ Set.univ ≤ M) (hMtop : M ≠ ∞)
    {p : ℝ} (hp : 1 < p) {u : α → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLorentzNorm u (ENNReal.ofReal p) ∞ μ *
        M ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  let W : ℝ≥0∞ := eLorentzNorm u (ENNReal.ofReal p) ∞ μ
  have hrearr_le : ∀ s : ℝ, 0 < s →
      μ.decreasingRearrangement u s ≤ W * ENNReal.ofReal (s ^ (-1 / p)) := fun s hs ↦ by
    have hsup : ENNReal.ofReal s ^ (1 / p) * μ.decreasingRearrangement u s ≤ W := by
      simpa [W, eNorm_eq_self, hqinv] using (eLorentzNorm_top_right u
        (ENNReal.ofReal_pos.2 hp0).ne' μ).ge.trans' (le_iSup₂_of_le s hs le_rfl)
    calc μ.decreasingRearrangement u s ≤ (ENNReal.ofReal s ^ (1 / p))⁻¹ * W := by
          rw [← one_mul (μ.decreasingRearrangement u s), ← ENNReal.inv_mul_cancel
            (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le ENNReal.ofReal_ne_top),
            mul_assoc]; gcongr
      _ = W * ENNReal.ofReal (s ^ (-1 / p)) := by
          rw [← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hs, neg_div, mul_comm]
  rw [← μ.lintegral_decreasingRearrangement hu.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi ENNReal.toReal_nonneg,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s hs ↦
      le_antisymm (μ.decreasingRearrangement_le_iff.2
        ((measure_mono (subset_univ _)).trans hM |>.trans_eq (ENNReal.ofReal_toReal hMtop).symm
          |>.trans (ENNReal.ofReal_le_ofReal hs.le))) zero_le,
    lintegral_zero, add_zero, ← setLIntegral_congr Ioo_ae_eq_Ioc]
  calc ∫⁻ s in Ioo (0 : ℝ) M.toReal, μ.decreasingRearrangement u s
      ≤ W * ENNReal.ofReal (M.toReal ^ (-1 / p + 1) / (-1 / p + 1)) := by
        rw [← TauCeti.lintegral_ofReal_rpow_Ioo (by rw [neg_div]; linarith [(div_lt_one hp0).2 hp])
          ENNReal.toReal_nonneg, ← lintegral_const_mul _ (by fun_prop)]
        exact setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hrearr_le s hs.1
    _ = ENNReal.ofReal (p / (p - 1)) * W * M ^ ((p - 1) / p) := by
        rw [show M.toReal ^ (-1 / p + 1) / (-1 / p + 1) =
            (p / (p - 1)) * M.toReal ^ ((p - 1) / p) from by
              rw [show (-1 : ℝ) / p + 1 = (p - 1) / p by field_simp [hp0.ne']; ring,
                div_div_eq_mul_div, mul_comm, ← div_mul_eq_mul_div],
          ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hMtop]; ring

end WeakDistributionIntegral

end MeasureTheory
