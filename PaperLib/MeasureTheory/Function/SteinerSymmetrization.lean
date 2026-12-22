module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement1D
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Functional Steiner Symmetrization in the First Coordinate and Burton's Slice-Decay Estimate

Horizontal functional Steiner symmetrization on `EuclideanSpace ℝ (Fin 2)` (rearranging along
`x 0` via `TauCeti.schwarzRearrangement` while holding `x 1` fixed) on horizontal-fiber domains
`Ω = {x | x 1 ∈ T}` (in particular the upper half-plane `{x | x 1 ∈ Set.Ioi 0}`):

1. **Symmetry, monotonicity, and slice homogeneity** (`steinerSymmFirstENN`, `steinerSymmFirst`):
   nonnegativity, horizontal reflection symmetry, monotonicity on `[0, ∞)` (under finite axis
   value) and unconditional monotonicity on `(0, ∞)` for measurable slices, vanishing on zero
   slices, and commutation with `{x | x 1 ∈ T}` indicators and nonnegative `x 1`-weights.
2. **Measurability, equimeasurability, and `a.e.` finiteness**: Borel and `a.e.` measurability,
   slicewise and global equimeasurability on `{x | x 1 ∈ T}`, and `a.e.` finiteness for `Lᵖ(Ω)`
   (`0 < p < ∞`, including `L¹` and `L²`).
3. **`Lᵖ` norm and vertically weighted moment preservation**: invariance of `eLpNorm`, `MemLp`,
   `L¹`/`L²` integrals, and `∫ x in Ω, w (x 1) * steinerSymmFirst f x = ∫ x in Ω, w (x 1) * f x`.
4. **Riesz–Steiner nonlocal energy inequality**: `lintegral` and Bochner `integral` inequalities on
   `Ω × Ω` for kernels whose horizontal profiles are nonnegative, even, and antitone on `[0, ∞)`
   (or `(0, ∞)` for `x₂ ≠ y₂`).
5. **Burton's slice-decay inequality** (`IsSteinerSymmFirst`,
   `eLpNorm_indicator_slab_le_of_isSteinerSymmFirst`): slab `Lᵖ(Ω)` bound with factor
   `(r / (|x₁| + r)) ^ (1 / p.toReal)` (`0 < r < |x₁|`) and `|x₁| ^ (-1 / (2 * p.toReal))` at
   `r = √|x₁|` (`1 < |x₁|`), plus shifted-rectangle, strict-Riesz, and axis-sharpness witnesses.

## Main declarations

* `MeasureTheory.steinerSymmFirstENN`, `MeasureTheory.steinerSymmFirst`,
  `MeasureTheory.steinerSymmFirst_nonneg`, `MeasureTheory.steinerSymmFirst_neg_first`,
  `MeasureTheory.steinerSymmFirst_antitone_first`,
  `MeasureTheory.steinerSymmFirst_antitone_pos_first`,
  `MeasureTheory.steinerSymmFirst_eq_zero_of_eq_zero_slice`.
* `MeasureTheory.measurable_steinerSymmFirstENN`, `MeasureTheory.aemeasurable_steinerSymmFirstENN`,
  `MeasureTheory.measurable_steinerSymmFirst`,
  `MeasureTheory.aestronglyMeasurable_steinerSymmFirst`,
  `MeasureTheory.equimeasurable_slice_steinerSymmFirstENN`,
  `MeasureTheory.equimeasurable_steinerSymmFirstENN_restrict`,
  `MeasureTheory.ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp`.
* `MeasureTheory.eLpNorm_steinerSymmFirst`, `MeasureTheory.memLp_steinerSymmFirst`,
  `MeasureTheory.integrableOn_weight_mul_steinerSymmFirst`,
  `MeasureTheory.integral_weight_mul_steinerSymmFirst`.
* `MeasureTheory.lintegral_riesz_steinerSymmFirstENN_le`,
  `MeasureTheory.integral_riesz_steinerSymmFirst_le`.
* `MeasureTheory.IsSteinerSymmFirst`, `MeasureTheory.isSteinerSymmFirst_steinerSymmFirst`,
  `MeasureTheory.eLpNorm_indicator_slab_le_of_isSteinerSymmFirst`,
  `MeasureTheory.eLpNorm_indicator_sqrt_slab_le_of_isSteinerSymmFirst`,
  `MeasureTheory.eLpNorm_indicator_slab_steinerSymmFirst_le`,
  `MeasureTheory.exists_shifted_rect_steinerSymmFirst_witness`,
  `MeasureTheory.exists_integral_riesz_steinerSymmFirst_strict`,
  `MeasureTheory.exists_not_isSteinerSymmFirst_steinerSymmFirst`.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public noncomputable section
open Filter Metric Set Topology
open scoped ENNReal
namespace MeasureTheory
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Coordinate Product Equivalence on `EuclideanSpace ℝ (Fin 2)` -/
private lemma fin2_eta (x : E2) : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl

private def swapFin2Equiv : ℝ × ℝ ≃ᵐ E2 :=
  (MeasurableEquiv.prodComm.trans MeasurableEquiv.finTwoArrow.symm).trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma swapFin2Equiv_apply (p : ℝ × ℝ) : swapFin2Equiv p = !₂[p.2, p.1] := rfl

private lemma measurable_fin2_fst : Measurable fun x : E2 ↦ x 0 :=
  measurable_snd.comp swapFin2Equiv.symm.measurable

private lemma measurable_fin2_snd : Measurable fun x : E2 ↦ x 1 :=
  measurable_fst.comp swapFin2Equiv.symm.measurable

private lemma measurePreserving_swapFin2Equiv :
    MeasurePreserving swapFin2Equiv (volume.prod volume) volume := by
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]; exact (volume_preserving_finTwoArrow ℝ).symm
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (h2.comp Measure.measurePreserving_swap)

private lemma measurePreserving_swapFin2Equiv_restrict (T : Set ℝ) :
    MeasurePreserving swapFin2Equiv ((volume.restrict T).prod volume)
      (volume.restrict {x : E2 | x 1 ∈ T}) := by
  refine ⟨swapFin2Equiv.measurable, ?_⟩
  have hpre : swapFin2Equiv ⁻¹' {x : E2 | x 1 ∈ T} = T ×ˢ univ := by
    ext ⟨x₂, x₁⟩; simp [swapFin2Equiv_apply]
  rw [Measure.restrict_prod_eq_prod_univ, ← hpre, ← swapFin2Equiv.restrict_map,
    measurePreserving_swapFin2Equiv.map_eq]

private lemma lintegral_restrict_snd_mem (T : Set ℝ) {g : E2 → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict {x | x 1 ∈ T})) :
    (∫⁻ x in {x | x 1 ∈ T}, g x) = ∫⁻ x₂ in T, ∫⁻ x₁ : ℝ, g !₂[x₁, x₂] := by
  have hmp := measurePreserving_swapFin2Equiv_restrict T
  rw [← hmp.lintegral_comp_emb swapFin2Equiv.measurableEmbedding g]
  exact lintegral_prod (fun p ↦ g (swapFin2Equiv p))
    (hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)

private lemma quasiMeasurePreserving_snd_restrict (T : Set ℝ) :
    QuasiMeasurePreserving (fun x : E2 ↦ x 1)
      (volume.restrict {x | x 1 ∈ T}) (volume.restrict T) :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_swapFin2Equiv_restrict T).symm.quasiMeasurePreserving

/-! ### 1. Definitions, Symmetry, Monotonicity, and Slice Homogeneity -/

/-- **Horizontal functional Steiner symmetrization (`ℝ≥0∞`-valued)** on `EuclideanSpace ℝ (Fin 2)`:
applies `TauCeti.schwarzRearrangement` along `x 0` while holding `x 1` fixed. -/
def steinerSymmFirstENN (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  TauCeti.schwarzRearrangement (volume : Measure ℝ) (fun t : ℝ ↦ f !₂[t, x 1]) (x 0)

/-- Definitional unfolding of `MeasureTheory.steinerSymmFirstENN`. -/
theorem steinerSymmFirstENN_def (f : E2 → ℝ≥0∞) (x : E2) :
    steinerSymmFirstENN f x =
      TauCeti.schwarzRearrangement (volume : Measure ℝ) (fun t : ℝ ↦ f !₂[t, x 1]) (x 0) :=
  (rfl)

/-- **Horizontal functional Steiner symmetrization (`ℝ`-valued)** on `EuclideanSpace ℝ (Fin 2)`:
`(steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x).toReal`. -/
def steinerSymmFirst (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x).toReal

/-- Definitional unfolding of `MeasureTheory.steinerSymmFirst`. -/
theorem steinerSymmFirst_def (f : E2 → ℝ) (x : E2) :
    steinerSymmFirst f x = (steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x).toReal := (rfl)

/-- Coordinate evaluation of `steinerSymmFirstENN` at `!₂[x₁, x₂]`. -/
theorem steinerSymmFirstENN_mk (f : E2 → ℝ≥0∞) (x₁ x₂ : ℝ) :
    steinerSymmFirstENN f !₂[x₁, x₂] =
      TauCeti.schwarzRearrangement (volume : Measure ℝ) (fun t : ℝ ↦ f !₂[t, x₂]) x₁ := (rfl)

/-- Coordinate evaluation of `steinerSymmFirst` at `!₂[x₁, x₂]`. -/
theorem steinerSymmFirst_mk (f : E2 → ℝ) (x₁ x₂ : ℝ) :
    steinerSymmFirst f !₂[x₁, x₂] =
      (TauCeti.schwarzRearrangement (volume : Measure ℝ)
        (fun t : ℝ ↦ ENNReal.ofReal (f !₂[t, x₂])) x₁).toReal := (rfl)

/-- Strict superlevel set characterization of `steinerSymmFirstENN`. -/
theorem lt_steinerSymmFirstENN_iff {f : E2 → ℝ≥0∞} {x : E2} {t : ℝ≥0∞} :
    t < steinerSymmFirstENN f x ↔
      volume (ball (0 : ℝ) ‖x 0‖) < volume {s : ℝ | t < f !₂[s, x 1]} :=
  TauCeti.lt_schwarzRearrangement_iff volume

@[simp]
theorem steinerSymmFirstENN_zero : steinerSymmFirstENN (0 : E2 → ℝ≥0∞) = 0 :=
  funext fun _ ↦
    nonpos_iff_eq_zero.1 (le_of_not_gt fun h ↦ by rw [lt_steinerSymmFirstENN_iff] at h; simp at h)

@[simp]
theorem steinerSymmFirst_zero : steinerSymmFirst (0 : E2 → ℝ) = 0 := by
  ext x; rw [steinerSymmFirst_def]
  have hz : (fun y : E2 ↦ ENNReal.ofReal ((0 : E2 → ℝ) y)) = 0 := by ext; simp
  rw [hz, steinerSymmFirstENN_zero, Pi.zero_apply, ENNReal.toReal_zero, Pi.zero_apply]

/-- `steinerSymmFirst f` is nonnegative everywhere. -/
theorem steinerSymmFirst_nonneg (f : E2 → ℝ) (x : E2) : 0 ≤ steinerSymmFirst f x :=
  ENNReal.toReal_nonneg

/-- Horizontal reflection symmetry of `steinerSymmFirstENN`. -/
@[simp, grind =]
theorem steinerSymmFirstENN_neg_first (f : E2 → ℝ≥0∞) (x₁ x₂ : ℝ) :
    steinerSymmFirstENN f !₂[-x₁, x₂] = steinerSymmFirstENN f !₂[x₁, x₂] :=
  TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ (norm_neg x₁)

/-- Horizontal reflection symmetry of `steinerSymmFirst`. -/
@[simp, grind =]
theorem steinerSymmFirst_neg_first (f : E2 → ℝ) (x₁ x₂ : ℝ) :
    steinerSymmFirst f !₂[-x₁, x₂] = steinerSymmFirst f !₂[x₁, x₂] := by
  rw [steinerSymmFirst_def, steinerSymmFirst_def, steinerSymmFirstENN_neg_first]

@[simp]
theorem steinerSymmFirstENN_abs_first (f : E2 → ℝ≥0∞) (x₁ x₂ : ℝ) :
    steinerSymmFirstENN f !₂[|x₁|, x₂] = steinerSymmFirstENN f !₂[x₁, x₂] :=
  TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ (by change ‖|x₁|‖ = ‖x₁‖; simp)

@[simp]
theorem steinerSymmFirst_abs_first (f : E2 → ℝ) (x₁ x₂ : ℝ) :
    steinerSymmFirst f !₂[|x₁|, x₂] = steinerSymmFirst f !₂[x₁, x₂] := by
  rw [steinerSymmFirst_def, steinerSymmFirst_def, steinerSymmFirstENN_abs_first]

/-- Idempotence of `steinerSymmFirstENN`. -/
@[simp]
theorem steinerSymmFirstENN_idem (f : E2 → ℝ≥0∞) :
    steinerSymmFirstENN (steinerSymmFirstENN f) = steinerSymmFirstENN f := by
  ext x; rw [steinerSymmFirstENN_def, steinerSymmFirstENN_def]
  exact TauCeti.schwarzRearrangement_schwarzRearrangement volume (fun s : ℝ ↦ f !₂[s, x 1]) ▸ rfl

/-- `steinerSymmFirstENN` is unconditionally nonincreasing on `[0, ∞)` in the first coordinate. -/
theorem steinerSymmFirstENN_antitone_first (f : E2 → ℝ≥0∞) {x₂ a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    steinerSymmFirstENN f !₂[b, x₂] ≤ steinerSymmFirstENN f !₂[a, x₂] := by
  refine TauCeti.schwarzRearrangement_le_of_norm_le volume _ ?_
  change ‖a‖ ≤ ‖b‖; rwa [Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans hab)]

/-- When `steinerSymmFirstENN (ENNReal.ofReal ∘ f) !₂[a, x₂] ≠ ∞`, `steinerSymmFirst f` is
nonincreasing from `a` to `b` for `0 ≤ a ≤ b`. -/
theorem steinerSymmFirst_antitone_first (f : E2 → ℝ) {x₂ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfin : steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) !₂[a, x₂] ≠ ∞) :
    steinerSymmFirst f !₂[b, x₂] ≤ steinerSymmFirst f !₂[a, x₂] :=
  ENNReal.toReal_mono hfin (steinerSymmFirstENN_antitone_first _ ha hab)

/-- On any horizontal slice `x₂` where `t ↦ f !₂[t, x₂]` is Lebesgue `a.e.` measurable,
`steinerSymmFirst f` is unconditionally nonincreasing on `(0, ∞)` (`0 < a ≤ b`). -/
theorem steinerSymmFirst_antitone_pos_first {f : E2 → ℝ} {x₂ a b : ℝ}
    (hf : AEMeasurable (fun t : ℝ ↦ f !₂[t, x₂]) volume) (ha : 0 < a) (hab : a ≤ b) :
    steinerSymmFirst f !₂[b, x₂] ≤ steinerSymmFirst f !₂[a, x₂] := by
  let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (f !₂[t, x₂])
  rcases eq_or_ne (steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) !₂[a, x₂]) ∞ with htop | hfin
  · have hA_top : ∀ n : ℕ, volume {t : ℝ | (n : ℝ≥0∞) < G t} = ∞ := by
      by_contra hnot; push Not at hnot; obtain ⟨n₀, hn₀⟩ := hnot
      let A : ℕ → Set ℝ := fun n ↦ {t : ℝ | (n : ℝ≥0∞) < G t}
      have hA_nm : ∀ n, NullMeasurableSet (A n) volume := fun _ ↦
        (ENNReal.measurable_ofReal.comp_aemeasurable hf).nullMeasurable measurableSet_Ioi
      have hA_anti : Antitone A := fun _ _ hmn _ (ht : _ < G _) ↦
        lt_of_le_of_lt (Nat.cast_le.2 hmn) ht
      have hA_inter : ⋂ n : ℕ, A n = ∅ := by
        ext t; simp only [A, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hall
        exact ENNReal.ofReal_ne_top (top_le_iff.1
          (ENNReal.iSup_natCast ▸ iSup_le fun n ↦ (hall n).le))
      have htend := tendsto_measure_iInter_atTop hA_nm hA_anti ⟨n₀, hn₀⟩
      rw [hA_inter, measure_empty] at htend
      exact (measure_ball_pos volume (0 : ℝ) (by simpa [abs_of_pos ha] using ha)).not_ge
        (ge_of_tendsto' htend fun n ↦
          (lt_steinerSymmFirstENN_iff.1 (htop ▸ ENNReal.natCast_lt_top n)).le)
    have hb_top : steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) !₂[b, x₂] = ∞ :=
      top_le_iff.1 (ENNReal.iSup_natCast ▸ iSup_le fun n ↦
        (lt_steinerSymmFirstENN_iff.2 (by
          change volume (ball (0 : ℝ) ‖b‖) < volume {s : ℝ | (n : ℝ≥0∞) < G s}
          rw [hA_top n]; exact measure_ball_lt_top)).le)
    simp [steinerSymmFirst_def, htop, hb_top]
  · exact steinerSymmFirst_antitone_first f ha.le hab hfin

/-- If `f` vanishes identically along slice `x₂`, then `steinerSymmFirst f !₂[x₁, x₂] = 0`. -/
theorem steinerSymmFirst_eq_zero_of_eq_zero_slice {f : E2 → ℝ} {x₂ : ℝ}
    (h0 : ∀ t : ℝ, f !₂[t, x₂] = 0) (x₁ : ℝ) : steinerSymmFirst f !₂[x₁, x₂] = 0 := by
  have hslice : (fun t : ℝ ↦ ENNReal.ofReal (f !₂[t, x₂])) =
      fun t : ℝ ↦ (0 : E2 → ℝ≥0∞) !₂[t, x₂] := by ext t; simp [h0 t]
  rw [steinerSymmFirst_mk, hslice, ← steinerSymmFirstENN_mk,
    steinerSymmFirstENN_zero, Pi.zero_apply, ENNReal.toReal_zero]

/-- Indicator of `{x | x 1 ∈ T}` commutes with `steinerSymmFirstENN`. -/
theorem steinerSymmFirstENN_indicator_snd_mem (T : Set ℝ) (f : E2 → ℝ≥0∞) :
    steinerSymmFirstENN ({x | x 1 ∈ T}.indicator f) =
      {x | x 1 ∈ T}.indicator (steinerSymmFirstENN f) := by
  ext x; by_cases hx : x 1 ∈ T
  · have hmem : x ∈ {y : E2 | y 1 ∈ T} := hx
    rw [indicator_of_mem hmem, steinerSymmFirstENN_def, steinerSymmFirstENN_def]
    congr 2; ext t
    have ht : !₂[t, x 1] ∈ {y : E2 | y 1 ∈ T} := hx; exact indicator_of_mem ht f
  · have hmem : x ∉ {y : E2 | y 1 ∈ T} := hx
    rw [indicator_of_notMem hmem, steinerSymmFirstENN_def]
    have hzero : (fun t : ℝ ↦ ({y : E2 | y 1 ∈ T}).indicator f !₂[t, x 1]) =
        fun t : ℝ ↦ (0 : E2 → ℝ≥0∞) !₂[t, x 1] := funext fun t ↦ by
      have ht : !₂[t, x 1] ∉ {y : E2 | y 1 ∈ T} := hx; exact indicator_of_notMem ht f
    rw [hzero, ← steinerSymmFirstENN_def, steinerSymmFirstENN_zero, Pi.zero_apply]

/-- Indicator of `{x | x 1 ∈ T}` commutes with `steinerSymmFirst`. -/
theorem steinerSymmFirst_indicator_snd_mem (T : Set ℝ) (f : E2 → ℝ) :
    steinerSymmFirst ({x | x 1 ∈ T}.indicator f) =
      {x | x 1 ∈ T}.indicator (steinerSymmFirst f) := by
  ext x; by_cases hx : x 1 ∈ T
  · have hmem : x ∈ {y : E2 | y 1 ∈ T} := hx
    rw [indicator_of_mem hmem, steinerSymmFirst_def, steinerSymmFirst_def]
    have hfun : (fun y : E2 ↦ ENNReal.ofReal (({z | z 1 ∈ T}).indicator f y)) =
        ({z | z 1 ∈ T}).indicator (fun y ↦ ENNReal.ofReal (f y)) := by
      ext y; by_cases hy : y 1 ∈ T <;> simp [hy]
    rw [hfun, steinerSymmFirstENN_indicator_snd_mem, indicator_of_mem hmem]
  · have hmem : x ∉ {y : E2 | y 1 ∈ T} := hx
    rw [indicator_of_notMem hmem, ← fin2_eta x]
    refine steinerSymmFirst_eq_zero_of_eq_zero_slice (fun t ↦ ?_) (x 0)
    have ht : !₂[t, x 1] ∉ {y : E2 | y 1 ∈ T} := hx; exact indicator_of_notMem ht f

/-- Multiplying by a finite constant `c : ℝ≥0∞` (`c ≠ ∞`) commutes with `steinerSymmFirstENN`. -/
theorem steinerSymmFirstENN_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : E2 → ℝ≥0∞) (x : E2) :
    steinerSymmFirstENN (fun y ↦ c * f y) x = c * steinerSymmFirstENN f x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]; exact congrFun steinerSymmFirstENN_zero x
  · refine eq_of_forall_lt_iff fun s ↦ ?_
    have hdiv : ∀ u : ℝ≥0∞, s < c * u ↔ s / c < u := fun u ↦ by
      rw [mul_comm, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)]
    simp only [hdiv, lt_steinerSymmFirstENN_iff]

/-- Nonnegative `x 1`-dependent weights commute pointwise with `steinerSymmFirst`. -/
theorem steinerSymmFirst_weight_mul_eq {w : ℝ → ℝ} (f : E2 → ℝ) {x : E2} (hw : 0 ≤ w (x 1)) :
    steinerSymmFirst (fun y ↦ w (y 1) * f y) x = w (x 1) * steinerSymmFirst f x := by
  rw [steinerSymmFirst_def, steinerSymmFirst_def]
  have hslice : (fun t : ℝ ↦ ENNReal.ofReal (w (!₂[t, x 1] 1) * f !₂[t, x 1])) =
      fun t : ℝ ↦ ENNReal.ofReal (w (x 1)) * ENNReal.ofReal (f !₂[t, x 1]) :=
    funext fun _ ↦ ENNReal.ofReal_mul hw
  have heq : steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (w (y 1) * f y)) x =
      ENNReal.ofReal (w (x 1)) * steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x := by
    rw [steinerSymmFirstENN_def, hslice, ← steinerSymmFirstENN_def
      (fun y ↦ ENNReal.ofReal (w (x 1)) * ENNReal.ofReal (f y)) x,
      steinerSymmFirstENN_const_mul ENNReal.ofReal_ne_top]
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]

/-! ### 2. Measurability, Slice/Global Equimeasurability, and `a.e.` Finiteness -/

/-- Borel measurability of `steinerSymmFirstENN f` for Borel measurable `f`. -/
@[fun_prop]
theorem measurable_steinerSymmFirstENN {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (steinerSymmFirstENN f) := by
  refine measurable_of_Ioi fun c ↦ ?_
  rw [show steinerSymmFirstENN f ⁻¹' Ioi c = {x : E2 |
        volume (ball (0 : ℝ) ‖x 0‖) < volume {t : ℝ | c < f !₂[t, x 1]}} from
      Set.ext fun _ ↦ lt_steinerSymmFirstENN_iff]
  exact measurableSet_lt
    ((Monotone.measurable fun _ _ hrs ↦ measure_mono (ball_subset_ball hrs)).comp
      (continuous_norm.measurable.comp measurable_fin2_fst))
    ((measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
      (measurableSet_lt measurable_const (hf.comp swapFin2Equiv.measurable))).comp
      measurable_fin2_snd)

/-- Borel measurability of `steinerSymmFirst f` for Borel measurable `f`. -/
@[fun_prop]
theorem measurable_steinerSymmFirst {f : E2 → ℝ} (hf : Measurable f) :
    Measurable (steinerSymmFirst f) :=
  ENNReal.measurable_toReal.comp
    (measurable_steinerSymmFirstENN (ENNReal.measurable_ofReal.comp hf))

/-- Almost-everywhere monotonicity of `steinerSymmFirstENN` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem steinerSymmFirstENN_mono_ae_restrict (T : Set ℝ) {f g : E2 → ℝ≥0∞}
    (h : f ≤ᵐ[volume.restrict {x | x 1 ∈ T}] g) :
    steinerSymmFirstENN f ≤ᵐ[volume.restrict {x | x 1 ∈ T}] steinerSymmFirstENN g := by
  have hslice : ∀ᵐ x₂ ∂volume.restrict T,
      ∀ x₁ : ℝ, steinerSymmFirstENN f !₂[x₁, x₂] ≤ steinerSymmFirstENN g !₂[x₁, x₂] :=
    (Measure.ae_ae_of_ae_prod
      ((measurePreserving_swapFin2Equiv_restrict T).quasiMeasurePreserving.ae h)).mono
      fun _ hx₂ x₁ ↦ TauCeti.schwarzRearrangement_mono_ae volume hx₂ x₁
  filter_upwards [(quasiMeasurePreserving_snd_restrict T).ae hslice] with x hx
  simpa only [fin2_eta] using hx (x 0)

/-- Almost-everywhere congruence of `steinerSymmFirstENN` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem steinerSymmFirstENN_congr_ae_restrict (T : Set ℝ) {f g : E2 → ℝ≥0∞}
    (h : f =ᵐ[volume.restrict {x | x 1 ∈ T}] g) :
    steinerSymmFirstENN f =ᵐ[volume.restrict {x | x 1 ∈ T}] steinerSymmFirstENN g :=
  (steinerSymmFirstENN_mono_ae_restrict T h.le).antisymm
    (steinerSymmFirstENN_mono_ae_restrict T h.symm.le)

/-- Almost-everywhere congruence of `steinerSymmFirst` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem steinerSymmFirst_congr_ae_restrict (T : Set ℝ) {f g : E2 → ℝ}
    (h : f =ᵐ[volume.restrict {x | x 1 ∈ T}] g) :
    steinerSymmFirst f =ᵐ[volume.restrict {x | x 1 ∈ T}] steinerSymmFirst g :=
  (steinerSymmFirstENN_congr_ae_restrict T
    (h.mono fun _ hy ↦ congrArg ENNReal.ofReal hy)).mono fun _ hx ↦ congrArg ENNReal.toReal hx

private lemma exists_measurable_ae_eq_restrict (T : Set ℝ) {α : Type*} [MeasurableSpace α]
    {f : E2 → α} (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) :
    ∃ F : E2 → α, Measurable F ∧ f =ᵐ[volume.restrict {x | x 1 ∈ T}] F := by
  have hmp := measurePreserving_swapFin2Equiv_restrict T
  have hfp := hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine ⟨hfp.mk (f ∘ swapFin2Equiv) ∘ swapFin2Equiv.symm,
    hfp.measurable_mk.comp swapFin2Equiv.symm.measurable, ?_⟩
  filter_upwards [hmp.symm.quasiMeasurePreserving.ae hfp.ae_eq_mk] with x hx
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hx

/-- `a.e.` measurability of `steinerSymmFirstENN f` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem aemeasurable_steinerSymmFirstENN_restrict (T : Set ℝ) {f : E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) :
    AEMeasurable (steinerSymmFirstENN f) (volume.restrict {x | x 1 ∈ T}) := by
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_ae_eq_restrict T hf
  exact (measurable_steinerSymmFirstENN hFm).aemeasurable.congr
    (steinerSymmFirstENN_congr_ae_restrict T hFeq).symm

/-- Global `a.e.` measurability of `steinerSymmFirstENN f`. -/
theorem aemeasurable_steinerSymmFirstENN {f : E2 → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable (steinerSymmFirstENN f) volume := by
  simpa using aemeasurable_steinerSymmFirstENN_restrict univ (by simpa using hf)

/-- `a.e.` measurability of `steinerSymmFirst f` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem aemeasurable_steinerSymmFirst_restrict (T : Set ℝ) {f : E2 → ℝ}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) :
    AEMeasurable (steinerSymmFirst f) (volume.restrict {x | x 1 ∈ T}) :=
  ENNReal.measurable_toReal.comp_aemeasurable
    (aemeasurable_steinerSymmFirstENN_restrict T (ENNReal.measurable_ofReal.comp_aemeasurable hf))

/-- `a.e.` strong measurability of `steinerSymmFirst f` on `volume.restrict {x | x 1 ∈ T}`. -/
theorem aestronglyMeasurable_steinerSymmFirst_restrict (T : Set ℝ) {f : E2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict {x | x 1 ∈ T})) :
    AEStronglyMeasurable (steinerSymmFirst f) (volume.restrict {x | x 1 ∈ T}) :=
  (aemeasurable_steinerSymmFirst_restrict T hf.aemeasurable).aestronglyMeasurable

/-- Global `a.e.` strong measurability of `steinerSymmFirst f`. -/
theorem aestronglyMeasurable_steinerSymmFirst {f : E2 → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (steinerSymmFirst f) volume := by
  simpa using aestronglyMeasurable_steinerSymmFirst_restrict univ (by simpa using hf)

/-- **Slice equimeasurability**: on every horizontal line `x 1 = x₂`, `steinerSymmFirstENN f`
is equimeasurable with `f` with respect to 1D Lebesgue measure. -/
theorem equimeasurable_slice_steinerSymmFirstENN (f : E2 → ℝ≥0∞) (x₂ : ℝ) :
    Equimeasurable (fun x₁ : ℝ ↦ steinerSymmFirstENN f !₂[x₁, x₂]) volume
      (fun x₁ : ℝ ↦ f !₂[x₁, x₂]) volume :=
  equimeasurable_iff.2 fun c ↦
    TauCeti.addHaar_setOf_lt_schwarzRearrangement volume (fun t : ℝ ↦ f !₂[t, x₂]) c

/-- **Global equimeasurability on horizontal-fiber domains** `{x | x 1 ∈ T}`. -/
theorem equimeasurable_steinerSymmFirstENN_restrict (T : Set ℝ) {f : E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) :
    Equimeasurable (steinerSymmFirstENN f) (volume.restrict {x | x 1 ∈ T})
      f (volume.restrict {x | x 1 ∈ T}) := by
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_ae_eq_restrict T hf
  refine Equimeasurable.congr_ae (steinerSymmFirstENN_congr_ae_restrict T hFeq).symm hFeq.symm ?_
  rw [equimeasurable_iff]; intro c
  let S₁ : Set E2 := {x | c < steinerSymmFirstENN F x}; let S₂ : Set E2 := {x | c < F x}
  have hSm : MeasurableSet S₁ :=
    measurableSet_lt measurable_const (measurable_steinerSymmFirstENN hFm)
  have hFm_lt : MeasurableSet S₂ := measurableSet_lt measurable_const hFm
  rw [← lintegral_indicator_one hSm, ← lintegral_indicator_one hFm_lt,
    lintegral_restrict_snd_mem T (g := S₁.indicator 1)
      (measurable_const.indicator hSm).aemeasurable,
    lintegral_restrict_snd_mem T (g := S₂.indicator 1)
      (measurable_const.indicator hFm_lt).aemeasurable]
  refine lintegral_congr fun x₂ ↦ ?_
  have hs1 : ∀ x₁ : ℝ, S₁.indicator (1 : E2 → ℝ≥0∞) !₂[x₁, x₂] =
      ({x₁ : ℝ | c < steinerSymmFirstENN F !₂[x₁, x₂]}).indicator 1 x₁ := fun x₁ ↦ by
    by_cases h : c < steinerSymmFirstENN F !₂[x₁, x₂] <;> simp [S₁, h]
  have hs2 : ∀ x₁ : ℝ, S₂.indicator (1 : E2 → ℝ≥0∞) !₂[x₁, x₂] =
      ({x₁ : ℝ | c < F !₂[x₁, x₂]}).indicator 1 x₁ := fun x₁ ↦ by
    by_cases h : c < F !₂[x₁, x₂] <;> simp [S₂, h]
  have hm_mk : Measurable fun x₁ : ℝ ↦ (!₂[x₁, x₂] : E2) :=
    swapFin2Equiv.measurable.comp (measurable_const.prodMk measurable_id)
  have hm1 : MeasurableSet {x₁ : ℝ | c < steinerSymmFirstENN F !₂[x₁, x₂]} :=
    measurableSet_lt measurable_const ((measurable_steinerSymmFirstENN hFm).comp hm_mk)
  have hm2 : MeasurableSet {x₁ : ℝ | c < F !₂[x₁, x₂]} :=
    measurableSet_lt measurable_const (hFm.comp hm_mk)
  simp_rw [hs1, hs2]; rw [lintegral_indicator_one hm1, lintegral_indicator_one hm2]
  exact (equimeasurable_slice_steinerSymmFirstENN F x₂).measure_setOf_lt_eq c

/-- `p`-th power lower integral invariance of `steinerSymmFirstENN` on `{x | x 1 ∈ T}`. -/
theorem setLIntegral_rpow_steinerSymmFirstENN (T : Set ℝ) {f : E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x in {x | x 1 ∈ T}, steinerSymmFirstENN f x ^ p = ∫⁻ x in {x | x 1 ∈ T}, f x ^ p :=
  (equimeasurable_steinerSymmFirstENN_restrict T hf).lintegral_rpow_eq
    (aemeasurable_steinerSymmFirstENN_restrict T hf) hf hp

/-- `eLpNorm` invariance of `steinerSymmFirstENN` on `{x | x 1 ∈ T}` for all `p ∈ [0, ∞]`. -/
theorem eLpNorm_steinerSymmFirstENN_restrict (T : Set ℝ) {f : E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T})) (p : ℝ≥0∞) :
    eLpNorm (steinerSymmFirstENN f) p (volume.restrict {x | x 1 ∈ T}) =
      eLpNorm f p (volume.restrict {x | x 1 ∈ T}) :=
  (equimeasurable_steinerSymmFirstENN_restrict T hf).eLpNorm_eq
    (aemeasurable_steinerSymmFirstENN_restrict T hf) hf p

/-- **Almost-everywhere finiteness of `steinerSymmFirstENN (ENNReal.ofReal ∘ f)`** for any
`f ∈ Lᵖ({x | x 1 ∈ T})` with `0 < p < ∞`. -/
theorem ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp {T : Set ℝ} {f : E2 → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hf : MemLp f p (volume.restrict {x | x 1 ∈ T})) :
    ∀ᵐ x ∂volume.restrict {x | x 1 ∈ T},
      steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x < ∞ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hf_ofReal : AEMeasurable (fun y : E2 ↦ ENNReal.ofReal (f y))
      (volume.restrict {x | x 1 ∈ T}) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable
  have heLp := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable] at heLp
  have hle : (∫⁻ x in {x | x 1 ∈ T},
      steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x ^ p.toReal) < ∞ := by
    rw [setLIntegral_rpow_steinerSymmFirstENN T hf_ofReal hq]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hq.le)
      ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq)).1 heLp)
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (f x))
  filter_upwards [ae_lt_top' ((aemeasurable_steinerSymmFirstENN_restrict T hf_ofReal).pow_const
    p.toReal) hle.ne] with x hx
  by_contra htop; rw [not_lt, top_le_iff] at htop
  exact hx.ne (by rw [htop, ENNReal.top_rpow_of_pos hq])

/-- Almost-everywhere finiteness of `steinerSymmFirstENN (ENNReal.ofReal ∘ f)` for `L¹`. -/
theorem ae_steinerSymmFirstENN_ofReal_lt_top_of_integrableOn {T : Set ℝ} {f : E2 → ℝ}
    (hf : IntegrableOn f {x | x 1 ∈ T} volume) :
    ∀ᵐ x ∂volume.restrict {x | x 1 ∈ T},
      steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x < ∞ :=
  ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp one_ne_zero ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hf)

/-- Almost-everywhere finiteness of `steinerSymmFirstENN (ENNReal.ofReal ∘ f)` for `L²`. -/
theorem ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp_two {T : Set ℝ} {f : E2 → ℝ}
    (hf : MemLp f 2 (volume.restrict {x | x 1 ∈ T})) :
    ∀ᵐ x ∂volume.restrict {x | x 1 ∈ T},
      steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) x < ∞ :=
  ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top hf

/-! ### 3. `Lᵖ` Norm Preservation and Weighted `x 1`-Integral Preservation -/

/-- **`Lᵖ` seminorm preservation under horizontal Steiner symmetrization** (`1 ≤ p < ∞`). -/
theorem eLpNorm_steinerSymmFirst {T : Set ℝ} {f : E2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hf : MemLp f p (volume.restrict {x | x 1 ∈ T})) :
    eLpNorm (steinerSymmFirst f) p (volume.restrict {x | x 1 ∈ T}) =
      eLpNorm f p (volume.restrict {x | x 1 ∈ T}) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hofReal_eq : (fun y : E2 ↦ ENNReal.ofReal (f y)) =ᵐ[volume.restrict {x | x 1 ∈ T}]
      fun y ↦ ‖f y‖ₑ :=
    hf_nn.mono fun y hy ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
  have hen_ae : (fun x ↦ ‖steinerSymmFirst f x‖ₑ) =ᵐ[volume.restrict {x | x 1 ∈ T}]
      fun x ↦ ‖steinerSymmFirstENN (fun y ↦ ‖f y‖ₑ) x‖ₑ := by
    filter_upwards [ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp hp0 hptop hf,
      steinerSymmFirstENN_congr_ae_restrict T hofReal_eq] with x hxfin hxeq
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (steinerSymmFirst_nonneg f x),
      steinerSymmFirst_def, ENNReal.ofReal_toReal hxfin.ne]; exact hxeq
  calc eLpNorm (steinerSymmFirst f) p (volume.restrict {x | x 1 ∈ T})
      = eLpNorm (steinerSymmFirstENN (fun y ↦ ‖f y‖ₑ)) p (volume.restrict {x | x 1 ∈ T}) :=
          eLpNorm_congr_eNorm_ae
            (aestronglyMeasurable_steinerSymmFirst_restrict T hf.aestronglyMeasurable)
            (aemeasurable_steinerSymmFirstENN_restrict T
              hf.aestronglyMeasurable.eNorm).aestronglyMeasurable hen_ae
    _ = eLpNorm (fun y ↦ ‖f y‖ₑ) p (volume.restrict {x | x 1 ∈ T}) :=
          eLpNorm_steinerSymmFirstENN_restrict T hf.aestronglyMeasurable.eNorm p
    _ = eLpNorm f p (volume.restrict {x | x 1 ∈ T}) := eLpNorm_eNorm f hf.aestronglyMeasurable

/-- **`Lᵖ` membership preservation under horizontal Steiner symmetrization** (`1 ≤ p < ∞`). -/
theorem memLp_steinerSymmFirst {T : Set ℝ} {f : E2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hf : MemLp f p (volume.restrict {x | x 1 ∈ T})) :
    MemLp (steinerSymmFirst f) p (volume.restrict {x | x 1 ∈ T}) := by
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp),
    eLpNorm_steinerSymmFirst hp hptop hf_nn hf]
  exact hf.eLpNorm_lt_top

/-- `IntegrableOn` preservation under horizontal Steiner symmetrization. -/
theorem integrableOn_steinerSymmFirst {T : Set ℝ} {f : E2 → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f) (hf : IntegrableOn f {x | x 1 ∈ T} volume) :
    IntegrableOn (steinerSymmFirst f) {x | x 1 ∈ T} volume :=
  memLp_one_iff_integrable.1
    (memLp_steinerSymmFirst le_rfl ENNReal.one_ne_top hf_nn (memLp_one_iff_integrable.2 hf))

/-- Bochner `L¹` integral preservation on `{x | x 1 ∈ T}` under `steinerSymmFirst`. -/
theorem setIntegral_steinerSymmFirst {T : Set ℝ} {f : E2 → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f) (hf : IntegrableOn f {x | x 1 ∈ T} volume) :
    ∫ x in {x | x 1 ∈ T}, steinerSymmFirst f x = ∫ x in {x | x 1 ∈ T}, f x := by
  have hs_int := integrableOn_steinerSymmFirst hf_nn hf
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (steinerSymmFirst_nonneg f))
      hs_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hf_nn hf.aestronglyMeasurable]
  congr 1
  have hlhs : (∫⁻ x in {x | x 1 ∈ T}, ENNReal.ofReal (steinerSymmFirst f x)) =
      eLpNorm (steinerSymmFirst f) 1 (volume.restrict {x | x 1 ∈ T}) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hs_int.aestronglyMeasurable]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (steinerSymmFirst_nonneg f x)]
  have hrhs : (∫⁻ x in {x | x 1 ∈ T}, ENNReal.ofReal (f x)) =
      eLpNorm f 1 (volume.restrict {x | x 1 ∈ T}) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact lintegral_congr_ae (hf_nn.mono fun x hx ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx])
  rw [hlhs, hrhs, eLpNorm_steinerSymmFirst le_rfl ENNReal.one_ne_top hf_nn
    (memLp_one_iff_integrable.2 hf)]

/-- Bochner `L²` square-integral preservation on `{x | x 1 ∈ T}` under `steinerSymmFirst`. -/
theorem setIntegral_sq_steinerSymmFirst {T : Set ℝ} {f : E2 → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hf : MemLp f 2 (volume.restrict {x | x 1 ∈ T})) :
    ∫ x in {x | x 1 ∈ T}, (steinerSymmFirst f x) ^ 2 = ∫ x in {x | x 1 ∈ T}, (f x) ^ 2 := by
  have hs := memLp_steinerSymmFirst one_le_two ENNReal.ofNat_ne_top hf_nn hf
  have hsq : ∀ g : E2 → ℝ, AEStronglyMeasurable g (volume.restrict {x | x 1 ∈ T}) →
      (∫⁻ x in {x | x 1 ∈ T}, ENNReal.ofReal (g x ^ 2)) =
        eLpNorm g 2 (volume.restrict {x | x 1 ∈ T}) ^ (2 : ℝ) := fun g hg ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
      ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← sq_abs (g x), ← Real.rpow_two |g x|,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hs.aestronglyMeasurable.pow 2),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hf.aestronglyMeasurable.pow 2),
    hsq _ hs.aestronglyMeasurable, hsq _ hf.aestronglyMeasurable,
    eLpNorm_steinerSymmFirst one_le_two ENNReal.ofNat_ne_top hf_nn hf]

/-- **Integrability preservation for vertically weighted moments** on `Ω = {x | x 1 ∈ T}`. -/
theorem integrableOn_weight_mul_steinerSymmFirst {T : Set ℝ} (hT : MeasurableSet T) {w : ℝ → ℝ}
    (hw : ∀ t ∈ T, 0 ≤ w t) {f : E2 → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hint : IntegrableOn (fun x ↦ w (x 1) * f x) {x | x 1 ∈ T} volume) :
    IntegrableOn (fun x ↦ w (x 1) * steinerSymmFirst f x) {x | x 1 ∈ T} volume := by
  have hw_ae : ∀ᵐ x ∂volume.restrict {x : E2 | x 1 ∈ T}, 0 ≤ w (x 1) :=
    (ae_restrict_mem (hT.preimage measurable_fin2_snd)).mono fun x hx ↦ hw (x 1) hx
  exact (integrableOn_steinerSymmFirst
    ((hw_ae.and hf_nn).mono fun _ ⟨hwx, hfx⟩ ↦ mul_nonneg hwx hfx) hint).congr_fun_ae
    (hw_ae.mono fun _ hwx ↦ steinerSymmFirst_weight_mul_eq f hwx)

/-- **Weighted `x 1`-integral preservation under horizontal Steiner symmetrization**. -/
theorem integral_weight_mul_steinerSymmFirst {T : Set ℝ} (hT : MeasurableSet T) {w : ℝ → ℝ}
    (hw : ∀ t ∈ T, 0 ≤ w t) {f : E2 → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hint : IntegrableOn (fun x ↦ w (x 1) * f x) {x | x 1 ∈ T} volume) :
    ∫ x in {x | x 1 ∈ T}, w (x 1) * steinerSymmFirst f x = ∫ x in {x | x 1 ∈ T}, w (x 1) * f x := by
  have hw_ae : ∀ᵐ x ∂volume.restrict {x : E2 | x 1 ∈ T}, 0 ≤ w (x 1) :=
    (ae_restrict_mem (hT.preimage measurable_fin2_snd)).mono fun x hx ↦ hw (x 1) hx
  rw [← setIntegral_steinerSymmFirst
    ((hw_ae.and hf_nn).mono fun _ ⟨hwx, hfx⟩ ↦ mul_nonneg hwx hfx) hint]
  exact integral_congr_ae (hw_ae.mono fun _ hwx ↦ (steinerSymmFirst_weight_mul_eq f hwx).symm)

/-! ### 4. Riesz–Steiner Nonlocal Energy Inequality -/

private lemma measurable_of_even_antitoneOn_Ioi {ψ : ℝ → ℝ≥0∞}
    (heven : ∀ t : ℝ, ψ (-t) = ψ t) (hanti : AntitoneOn ψ (Ioi 0)) : Measurable ψ := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ if 0 < t then ψ t else ∞
  have hg_anti : Antitone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with hb ha ha
    · exact hanti (mem_Ioi.2 ha) (mem_Ioi.2 hb) hab
    · exact le_top
    · exact absurd (ha.trans_le hab) hb
    · exact le_rfl
  rw [show ψ = ({0} : Set ℝ).piecewise (fun _ ↦ ψ 0) (fun t ↦ g |t|) from funext fun t ↦ by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hval : ψ |t| = ψ t := by
        rcases lt_or_gt_of_ne ht0 with hlt | hgt
        · rw [abs_of_neg hlt, heven]
        · rw [abs_of_pos hgt]
      simp [Set.piecewise, ht0, g, abs_pos.2 ht0, hval]]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const
    (hg_anti.measurable.comp continuous_abs.measurable)

/-- Any even function `ψ : ℝ → ℝ≥0∞` that is antitone on `(0, ∞)` agrees `volume`-almost
everywhere with its 1D Schwarz rearrangement. -/
theorem schwarzRearrangement_ae_eq_of_even_antitoneOn_Ioi {ψ : ℝ → ℝ≥0∞}
    (heven : ∀ t : ℝ, ψ (-t) = ψ t) (hanti : AntitoneOn ψ (Ioi 0)) :
    ψ =ᵐ[volume] TauCeti.schwarzRearrangement volume ψ := by
  have hset_ae : ∀ c : ℝ≥0∞,
      {x : ℝ | c < ψ x} =ᵐ[volume] {x : ℝ | c < TauCeti.schwarzRearrangement volume ψ x} := by
    intro c
    let S : Set ℝ := {x : ℝ | c < ψ x}; let P : Set ℝ := {r : ℝ | 0 < r ∧ c < ψ r}
    have hSP : ∀ {x : ℝ}, x ≠ 0 → (x ∈ S ↔ |x| ∈ P) := fun {x} hx0 ↦ by
      have hval : ψ |x| = ψ x := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · rw [abs_of_neg hlt, heven]
        · rw [abs_of_pos hgt]
      simp [S, P, abs_pos.2 hx0, hval]
    rw [setOf_lt_schwarzRearrangement_real]
    change S =ᵐ[volume] eball (0 : ℝ) (volume S / 2)
    rcases eq_empty_or_nonempty P with hP0 | hPne
    · have hvol0 : volume S = 0 := measure_mono_null
        (fun x hx ↦ by by_contra hx0; exact hP0.subset ((hSP hx0).1 hx)) (measure_singleton 0)
      rw [hvol0, ENNReal.zero_div, Metric.eball_zero]; exact ae_eq_empty.2 hvol0
    · by_cases hbdd : BddAbove P
      · set R := sSup P; have hPne' : P.Nonempty := hPne; obtain ⟨r₀, hr₀⟩ := hPne
        have hRpos : 0 < R := hr₀.1.trans_le (le_csSup hbdd hr₀)
        have hsub1 : Ioo (-R) R \ {0} ⊆ S := fun x ⟨hxI, hx0⟩ ↦ by
          obtain ⟨r, hrP, hxr⟩ := (lt_csSup_iff hbdd hPne').1 (abs_lt.2 hxI)
          exact (hSP hx0).2 ⟨abs_pos.2 hx0,
            hrP.2.trans_le (hanti (mem_Ioi.2 (abs_pos.2 hx0)) (mem_Ioi.2 hrP.1) hxr.le)⟩
        have hsub2 : S ⊆ Icc (-R) R := fun x hx ↦ by
          by_cases hx0 : x = 0; · simp [hx0, hRpos.le]
          · exact abs_le.1 (le_csSup hbdd ((hSP hx0).1 hx))
        have hIoo_diff : (Ioo (-R) R \ {0} : Set ℝ) =ᵐ[volume] Ioo (-R) R :=
          ae_eq_set.2 ⟨measure_mono_null (fun _ h ↦ h.2 h.1.1) measure_empty,
            measure_mono_null (fun _ ⟨_, hnot⟩ ↦ by
              by_contra hx0; exact hnot ⟨‹_›, hx0⟩) (measure_singleton 0)⟩
        have hS_ae : S =ᵐ[volume] Ioo (-R) R :=
          (hsub2.eventuallySubset.trans Ioo_ae_eq_Icc.symm.subset).antisymm
            (hIoo_diff.symm.subset.trans hsub1.eventuallySubset)
        rw [measure_congr hS_ae, Real.volume_Ioo, show R - -R = 2 * R by ring,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos two_pos,
          mul_div_cancel_left₀ R two_ne_zero]
        have heball : eball (0 : ℝ) (ENNReal.ofReal R) = Ioo (-R) R := by
          ext x; rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_lt_ofReal_iff hRpos, abs_lt, mem_Ioo]
        rwa [heball]
      · have hS_univ : S =ᵐ[volume] univ := ae_eq_univ.2 (measure_mono_null
          (compl_subset_comm.2 fun x hx0 ↦ by
            obtain ⟨r, hrP, hxr⟩ := not_bddAbove_iff.1 hbdd |x|
            exact (hSP hx0).2 ⟨abs_pos.2 hx0,
              hrP.2.trans_le (hanti (mem_Ioi.2 (abs_pos.2 hx0)) (mem_Ioi.2 hrP.1) hxr.le)⟩)
          (measure_singleton 0))
        rw [measure_congr hS_univ, Real.volume_univ,
          ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, Metric.eball_top]
        exact hS_univ
  have hall : ∀ᵐ x ∂volume, ∀ q : ℚ, 0 < q →
      (ENNReal.ofReal (q : ℝ) < ψ x ↔
        ENNReal.ofReal (q : ℝ) < TauCeti.schwarzRearrangement volume ψ x) :=
    ae_all_iff.2 fun q ↦ if hq : 0 < q then
        (hset_ae (ENNReal.ofReal (q : ℝ))).mono fun _ hx _ ↦ hx
      else .of_forall fun _ h ↦ absurd h hq
  filter_upwards [hall] with x hx
  have hle_of : ∀ {a b : ℝ≥0∞},
      (∀ q : ℚ, 0 < q → ENNReal.ofReal (q : ℝ) < a → ENNReal.ofReal (q : ℝ) < b) → a ≤ b := by
    intro a b hab; refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    exact h1.not_ge (hab q (Rat.cast_pos.1 (ENNReal.ofReal_pos.1 (zero_le.trans_lt h1))) h2).le
  exact le_antisymm (hle_of fun q hq ↦ (hx q hq).1) (hle_of fun q hq ↦ (hx q hq).2)

private lemma lintegral_double_restrict_snd_mem (T : Set ℝ) {Φ : E2 × E2 → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    (∫⁻ x in {x | x 1 ∈ T}, ∫⁻ y in {y | y 1 ∈ T}, Φ (x, y)) =
      ∫⁻ x₂ in T, ∫⁻ y₂ in T, ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, Φ (!₂[x₁, x₂], !₂[y₁, y₂]) := by
  have hmp := measurePreserving_swapFin2Equiv_restrict T
  have h_inner_m : Measurable fun x : E2 ↦ ∫⁻ y in {y | y 1 ∈ T}, Φ (x, y) := by
    have hm1 : Measurable fun x : E2 ↦
        ∫⁻ q : ℝ × ℝ, Φ (x, swapFin2Equiv q) ∂((volume.restrict T).prod volume) :=
      (hΦ.comp (measurable_fst.prodMk
        (swapFin2Equiv.measurable.comp measurable_snd))).lintegral_prod_right'
    rwa [show (fun x : E2 ↦ ∫⁻ q : ℝ × ℝ, Φ (x, swapFin2Equiv q) ∂((volume.restrict T).prod volume))
        = fun x ↦ ∫⁻ y in {y | y 1 ∈ T}, Φ (x, y) from
      funext fun x ↦ hmp.lintegral_comp_emb swapFin2Equiv.measurableEmbedding (fun y ↦ Φ (x, y))]
      at hm1
  rw [lintegral_restrict_snd_mem T (g := fun x ↦ ∫⁻ y in {y | y 1 ∈ T}, Φ (x, y))
    h_inner_m.aemeasurable]
  refine lintegral_congr fun x₂ ↦ ?_
  simp_rw [show ∀ x₁ : ℝ, (∫⁻ y in {y | y 1 ∈ T}, Φ (!₂[x₁, x₂], y)) =
      ∫⁻ y₂ in T, ∫⁻ y₁ : ℝ, Φ (!₂[x₁, x₂], !₂[y₁, y₂]) from fun x₁ ↦
    lintegral_restrict_snd_mem T (g := fun y ↦ Φ (!₂[x₁, x₂], y))
      (hΦ.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  have hm3 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Φ (!₂[q.1.1, x₂], !₂[q.2, q.1.2]) :=
    hΦ.comp ((swapFin2Equiv.measurable.comp
      (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (swapFin2Equiv.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact lintegral_lintegral_swap hm3.lintegral_prod_right'.aemeasurable

/-- **Riesz–Steiner lower-integral inequality (`x₂ ≠ y₂` off-diagonal hypothesis)**. -/
theorem lintegral_riesz_steinerSymmFirstENN_le_of_ne {T : Set ℝ} (hT : MeasurableSet T)
    {f g : E2 → ℝ≥0∞} {K : E2 → E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T}))
    (hg : AEMeasurable g (volume.restrict {x | x 1 ∈ T}))
    (hK : Measurable (Function.uncurry K))
    (hK_slice : ∀ x₂ ∈ T, ∀ y₂ ∈ T, x₂ ≠ y₂ →
      ∃ k : ℝ → ℝ≥0∞, (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ioi 0) ∧
        ∀ x₁ y₁ : ℝ, K !₂[x₁, x₂] !₂[y₁, y₂] = k (x₁ - y₁)) :
    (∫⁻ x in {x | x 1 ∈ T}, ∫⁻ y in {y | y 1 ∈ T}, f x * K x y * g y) ≤
      ∫⁻ x in {x | x 1 ∈ T}, ∫⁻ y in {y | y 1 ∈ T},
        steinerSymmFirstENN f x * K x y * steinerSymmFirstENN g y := by
  let μΩ := (volume : Measure E2).restrict {x | x 1 ∈ T}
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_ae_eq_restrict T hf
  obtain ⟨G, hGm, hGeq⟩ := exists_measurable_ae_eq_restrict T hg
  have hcongr_prod : ∀ {u v U V : E2 → ℝ≥0∞}, Measurable U → Measurable V → u =ᵐ[μΩ] U →
      v =ᵐ[μΩ] V → (∫⁻ x, ∫⁻ y, u x * K x y * v y ∂μΩ ∂μΩ) =
        ∫⁻ x, ∫⁻ y, U x * K x y * V y ∂μΩ ∂μΩ := fun {u v U V} hUm hVm hu hv ↦ by
    have h_ae : (fun p : E2 × E2 ↦ u p.1 * K p.1 p.2 * v p.2) =ᵐ[μΩ.prod μΩ]
        fun p ↦ U p.1 * K p.1 p.2 * V p.2 :=
      ((Measure.quasiMeasurePreserving_fst.ae hu).and
        (Measure.quasiMeasurePreserving_snd.ae hv)).mono fun p ⟨h1, h2⟩ ↦
          congrArg₂ (· * K p.1 p.2 * ·) h1 h2
    have hm_rhs : Measurable fun p : E2 × E2 ↦ U p.1 * K p.1 p.2 * V p.2 :=
      ((hUm.comp measurable_fst).mul hK).mul (hVm.comp measurable_snd)
    rw [← lintegral_prod _ (hm_rhs.aemeasurable.congr h_ae.symm),
      lintegral_congr_ae h_ae, lintegral_prod _ hm_rhs.aemeasurable]
  change (∫⁻ x, ∫⁻ y, f x * K x y * g y ∂μΩ ∂μΩ) ≤
    ∫⁻ x, ∫⁻ y, steinerSymmFirstENN f x * K x y * steinerSymmFirstENN g y ∂μΩ ∂μΩ
  rw [hcongr_prod hFm hGm hFeq hGeq,
    hcongr_prod (measurable_steinerSymmFirstENN hFm) (measurable_steinerSymmFirstENN hGm)
      (steinerSymmFirstENN_congr_ae_restrict T hFeq)
      (steinerSymmFirstENN_congr_ae_restrict T hGeq),
    lintegral_double_restrict_snd_mem T (Φ := fun p ↦ F p.1 * K p.1 p.2 * G p.2)
      (((hFm.comp measurable_fst).mul hK).mul (hGm.comp measurable_snd)),
    lintegral_double_restrict_snd_mem T
      (Φ := fun p ↦ steinerSymmFirstENN F p.1 * K p.1 p.2 * steinerSymmFirstENN G p.2)
      ((((measurable_steinerSymmFirstENN hFm).comp measurable_fst).mul hK).mul
        ((measurable_steinerSymmFirstENN hGm).comp measurable_snd))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hT] with x₂ hx₂
  have hne_ae : ∀ᵐ y₂ ∂volume.restrict T, x₂ ≠ y₂ := by
    rw [ae_iff]
    have hsub : {y₂ : ℝ | ¬ x₂ ≠ y₂} ⊆ ({x₂} : Set ℝ) := fun _ hy₂ ↦ (not_not.1 hy₂).symm
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le T _).trans
      ((measure_mono hsub).trans_eq (measure_singleton x₂)))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hT, hne_ae] with y₂ hy₂ hne
  obtain ⟨k, hk_even, hk_anti, hk_eq⟩ := hK_slice x₂ hx₂ y₂ hy₂ hne
  simp_rw [hk_eq]
  have hm_fx : Measurable fun x₁ : ℝ ↦ F !₂[x₁, x₂] :=
    hFm.comp (swapFin2Equiv.measurable.comp (measurable_const.prodMk measurable_id))
  have hm_gy : Measurable fun y₁ : ℝ ↦ G !₂[y₁, y₂] :=
    hGm.comp (swapFin2Equiv.measurable.comp (measurable_const.prodMk measurable_id))
  refine (lintegral_riesz_1d hm_fx.aemeasurable
    (measurable_of_even_antitoneOn_Ioi hk_even hk_anti).aemeasurable
    hm_gy.aemeasurable).trans_eq ?_
  refine lintegral_congr fun x₁ ↦ lintegral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
    x₁).quasiMeasurePreserving.ae_eq_comp
    (schwarzRearrangement_ae_eq_of_even_antitoneOn_Ioi hk_even hk_anti).symm] with y₁ hy₁
  simp only [Function.comp_apply] at hy₁; rw [hy₁]; rfl

/-- **Riesz–Steiner lower-integral inequality** on `Ω = {x | x 1 ∈ T}`. -/
theorem lintegral_riesz_steinerSymmFirstENN_le {T : Set ℝ} (hT : MeasurableSet T)
    {f g : E2 → ℝ≥0∞} {K : E2 → E2 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict {x | x 1 ∈ T}))
    (hg : AEMeasurable g (volume.restrict {x | x 1 ∈ T}))
    (hK : Measurable (Function.uncurry K))
    (hK_slice : ∀ x₂ ∈ T, ∀ y₂ ∈ T,
      ∃ k : ℝ → ℝ≥0∞, (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ici 0) ∧
        ∀ x₁ y₁ : ℝ, K !₂[x₁, x₂] !₂[y₁, y₂] = k (x₁ - y₁)) :
    (∫⁻ x in {x | x 1 ∈ T}, ∫⁻ y in {y | y 1 ∈ T}, f x * K x y * g y) ≤
      ∫⁻ x in {x | x 1 ∈ T}, ∫⁻ y in {y | y 1 ∈ T},
        steinerSymmFirstENN f x * K x y * steinerSymmFirstENN g y :=
  lintegral_riesz_steinerSymmFirstENN_le_of_ne hT hf hg hK fun x₂ hx₂ y₂ hy₂ _ ↦
    let ⟨k, hk1, hk2, hk3⟩ := hK_slice x₂ hx₂ y₂ hy₂
    ⟨k, hk1, hk2.mono Ioi_subset_Ici_self, hk3⟩

/-- **Bochner Riesz–Steiner energy inequality (`x₂ ≠ y₂` off-diagonal hypothesis)**. -/
theorem integral_riesz_steinerSymmFirst_le_of_ne {T : Set ℝ} (hT : MeasurableSet T)
    {f : E2 → ℝ} {K : E2 → E2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict {x | x 1 ∈ T}))
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f)
    (hf_fin : ∀ᵐ x ∂volume.restrict {x | x 1 ∈ T},
      steinerSymmFirstENN (fun z ↦ ENNReal.ofReal (f z)) x < ∞)
    (hK : Measurable (Function.uncurry K))
    (hK_slice : ∀ x₂ ∈ T, ∀ y₂ ∈ T, x₂ ≠ y₂ →
      ∃ k : ℝ → ℝ, (∀ t, 0 ≤ k t) ∧ (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ioi 0) ∧
        ∀ x₁ y₁ : ℝ, K !₂[x₁, x₂] !₂[y₁, y₂] = k (x₁ - y₁))
    (hint_rhs : Integrable (fun p : E2 × E2 ↦
        steinerSymmFirst f p.1 * K p.1 p.2 * steinerSymmFirst f p.2)
      ((volume.restrict {x | x 1 ∈ T}).prod (volume.restrict {x | x 1 ∈ T}))) :
    Integrable (fun p : E2 × E2 ↦ f p.1 * K p.1 p.2 * f p.2)
      ((volume.restrict {x | x 1 ∈ T}).prod (volume.restrict {x | x 1 ∈ T})) ∧
    (∫ x in {x | x 1 ∈ T}, ∫ y in {y | y 1 ∈ T}, f x * K x y * f y) ≤
      ∫ x in {x | x 1 ∈ T}, ∫ y in {y | y 1 ∈ T},
        steinerSymmFirst f x * K x y * steinerSymmFirst f y := by
  let μΩ := (volume : Measure E2).restrict {x | x 1 ∈ T}
  have hΩ : MeasurableSet {x : E2 | x 1 ∈ T} := hT.preimage measurable_fin2_snd
  have hK_nn_ae : ∀ᵐ p : E2 × E2 ∂μΩ.prod μΩ, 0 ≤ K p.1 p.2 := by
    have hne_ae : ∀ᵐ p : E2 × E2 ∂μΩ.prod μΩ, p.1 1 ≠ p.2 1 := by
      rw [ae_iff, show {p : E2 × E2 | ¬ p.1 1 ≠ p.2 1} = {p | p.1 1 = p.2 1} from
        Set.ext fun _ ↦ not_not]
      have hdiag_m : MeasurableSet {p : E2 × E2 | p.1 1 = p.2 1} :=
        measurableSet_eq_fun (measurable_fin2_snd.comp measurable_fst)
          (measurable_fin2_snd.comp measurable_snd)
      rw [Measure.prod_apply hdiag_m]
      have h0 : ∀ x : E2, μΩ (Prod.mk x ⁻¹' {p : E2 × E2 | p.1 1 = p.2 1}) = 0 := fun x ↦ by
        have hpre : swapFin2Equiv ⁻¹' {y : E2 | x 1 = y 1} = ({x 1} : Set ℝ) ×ˢ univ := by
          ext ⟨y₂, y₁⟩; simp [swapFin2Equiv_apply, eq_comm]
        have hvol0 : volume {y : E2 | x 1 = y 1} = 0 := by
          rw [← measurePreserving_swapFin2Equiv.map_eq,
            Measure.map_apply swapFin2Equiv.measurable
              (measurableSet_eq_fun measurable_const measurable_fin2_snd),
            hpre, Measure.prod_prod, measure_singleton, zero_mul]
        exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq hvol0)
      simp only [h0, lintegral_zero]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩ), hne_ae] with p hp1 hp2 hne
    obtain ⟨k, hk_nn, -, -, hk_eq⟩ := hK_slice (p.1 1) hp1 (p.2 1) hp2 hne
    rw [← fin2_eta p.1, ← fin2_eta p.2, hk_eq]; exact hk_nn _
  let fENN : E2 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
  let KENN : E2 → E2 → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (K x y)
  have hfENN_m : AEMeasurable fENN μΩ := ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
  have hlin_le := lintegral_riesz_steinerSymmFirstENN_le_of_ne hT (K := KENN) hfENN_m hfENN_m
    (ENNReal.measurable_ofReal.comp hK) fun x₂ hx₂ y₂ hy₂ hne ↦ by
      obtain ⟨k, _, hk_even, hk_anti, hk_eq⟩ := hK_slice x₂ hx₂ y₂ hy₂ hne
      exact ⟨fun t ↦ ENNReal.ofReal (k t), fun t ↦ by simp [hk_even t],
        fun _ ha _ hb hab ↦ ENNReal.ofReal_le_ofReal (hk_anti ha hb hab),
        fun x₁ y₁ ↦ by simp [KENN, hk_eq]⟩
  have hprod_ofReal : ∀ {u : E2 → ℝ} {U : E2 → ℝ≥0∞}, AEMeasurable U μΩ → (0 ≤ᵐ[μΩ] u) →
      (∀ᵐ x ∂μΩ, ENNReal.ofReal (u x) = U x) →
      (∫⁻ x, ∫⁻ y, U x * KENN x y * U y ∂μΩ ∂μΩ) =
        ∫⁻ p, ENNReal.ofReal (u p.1 * K p.1 p.2 * u p.2) ∂(μΩ.prod μΩ) := by
    intro u U hUm hu_nn huU
    have hm_prod : AEMeasurable (fun p : E2 × E2 ↦ U p.1 * KENN p.1 p.2 * U p.2) (μΩ.prod μΩ) :=
      (((hUm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (ENNReal.measurable_ofReal.comp hK).aemeasurable).mul
        (hUm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    rw [← lintegral_prod _ hm_prod]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_nn,
      Measure.quasiMeasurePreserving_fst.ae huU, hK_nn_ae,
      Measure.quasiMeasurePreserving_snd.ae huU] with p hp_nn hp1 hpK hp2
    rw [ENNReal.ofReal_mul (mul_nonneg hp_nn hpK), ENNReal.ofReal_mul hp_nn, hp1, hp2]
  have hrhs_prod := hprod_ofReal (u := steinerSymmFirst f)
    (aemeasurable_steinerSymmFirstENN_restrict T hfENN_m) (.of_forall (steinerSymmFirst_nonneg f))
    (hf_fin.mono fun x hx ↦ by rw [steinerSymmFirst_def, ENNReal.ofReal_toReal hx.ne])
  have hlhs_prod := hprod_ofReal (u := f) hfENN_m hf_nn (.of_forall fun _ ↦ rfl)
  have hnn_rhs : 0 ≤ᵐ[μΩ.prod μΩ] fun p : E2 × E2 ↦
      steinerSymmFirst f p.1 * K p.1 p.2 * steinerSymmFirst f p.2 :=
    hK_nn_ae.mono fun p hpK ↦ mul_nonneg (mul_nonneg (steinerSymmFirst_nonneg f p.1) hpK)
      (steinerSymmFirst_nonneg f p.2)
  have hnn_lhs : 0 ≤ᵐ[μΩ.prod μΩ] fun p : E2 × E2 ↦ f p.1 * K p.1 p.2 * f p.2 :=
    ((Measure.quasiMeasurePreserving_fst.ae hf_nn).and
      (hK_nn_ae.and (Measure.quasiMeasurePreserving_snd.ae hf_nn))).mono
      fun _ ⟨hp1, hpK, hp2⟩ ↦ mul_nonneg (mul_nonneg hp1 hpK) hp2
  have hrhs_lt_top := (hasFiniteIntegral_iff_ofReal hnn_rhs).1 hint_rhs.hasFiniteIntegral
  have hint_lhs : Integrable (fun p : E2 × E2 ↦ f p.1 * K p.1 p.2 * f p.2) (μΩ.prod μΩ) :=
    ⟨((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        hK.aestronglyMeasurable).mul
        (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd),
      (hasFiniteIntegral_iff_ofReal hnn_lhs).2
        (lt_of_le_of_lt (hlhs_prod ▸ hrhs_prod ▸ hlin_le) hrhs_lt_top)⟩
  refine ⟨hint_lhs, ?_⟩
  change (∫ x, ∫ y, f x * K x y * f y ∂μΩ ∂μΩ) ≤
    ∫ x, ∫ y, steinerSymmFirst f x * K x y * steinerSymmFirst f y ∂μΩ ∂μΩ
  rw [← integral_prod _ hint_lhs, ← integral_prod _ hint_rhs,
    integral_eq_lintegral_of_nonneg_ae hnn_lhs hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_rhs hint_rhs.aestronglyMeasurable]
  exact ENNReal.toReal_mono hrhs_lt_top.ne (hlhs_prod ▸ hrhs_prod ▸ hlin_le)

/-- **Bochner Riesz–Steiner energy inequality** on `Ω = {x | x 1 ∈ T}`. -/
theorem integral_riesz_steinerSymmFirst_le {T : Set ℝ} (hT : MeasurableSet T) {f : E2 → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hf : MemLp f p (volume.restrict {x | x 1 ∈ T}))
    (hf_nn : 0 ≤ᵐ[volume.restrict {x | x 1 ∈ T}] f) {K : E2 → E2 → ℝ}
    (hK : Measurable (Function.uncurry K))
    (hK_slice : ∀ x₂ ∈ T, ∀ y₂ ∈ T,
      ∃ k : ℝ → ℝ, (∀ t, 0 ≤ k t) ∧ (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ici 0) ∧
        ∀ x₁ y₁ : ℝ, K !₂[x₁, x₂] !₂[y₁, y₂] = k (x₁ - y₁))
    (hint_rhs : Integrable (fun q : E2 × E2 ↦
        steinerSymmFirst f q.1 * K q.1 q.2 * steinerSymmFirst f q.2)
      ((volume.restrict {x | x 1 ∈ T}).prod (volume.restrict {x | x 1 ∈ T}))) :
    Integrable (fun q : E2 × E2 ↦ f q.1 * K q.1 q.2 * f q.2)
      ((volume.restrict {x | x 1 ∈ T}).prod (volume.restrict {x | x 1 ∈ T})) ∧
    (∫ x in {x | x 1 ∈ T}, ∫ y in {y | y 1 ∈ T}, f x * K x y * f y) ≤
      ∫ x in {x | x 1 ∈ T}, ∫ y in {y | y 1 ∈ T},
        steinerSymmFirst f x * K x y * steinerSymmFirst f y :=
  integral_riesz_steinerSymmFirst_le_of_ne hT hf.aestronglyMeasurable hf_nn
    (ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp (zero_lt_one.trans_le hp).ne' hptop hf) hK
    (fun x₂ hx₂ y₂ hy₂ _ ↦ let ⟨k, hk1, hk2, hk3, hk4⟩ := hK_slice x₂ hx₂ y₂ hy₂
      ⟨k, hk1, hk2, hk3.mono Ioi_subset_Ici_self, hk4⟩) hint_rhs

/-! ### 5. Burton's Slice-Decay Inequality for Steiner-Symmetric Functions -/

/-- A function `f : EuclideanSpace ℝ (Fin 2) → ℝ` is **Steiner symmetric in the first coordinate**
if it is everywhere nonnegative, even in `x₁`, and nonincreasing in `x₁` on `[0, ∞)` on each
horizontal slice `x₂`. -/
def IsSteinerSymmFirst (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x₁ x₂, f !₂[-x₁, x₂] = f !₂[x₁, x₂]) ∧
    (∀ x₂ a b, 0 ≤ a → a ≤ b → f !₂[b, x₂] ≤ f !₂[a, x₂])

/-- Definitional unfolding of `MeasureTheory.IsSteinerSymmFirst`. -/
theorem isSteinerSymmFirst_def (f : E2 → ℝ) :
    IsSteinerSymmFirst f = ((∀ x, 0 ≤ f x) ∧ (∀ x₁ x₂, f !₂[-x₁, x₂] = f !₂[x₁, x₂]) ∧
      (∀ x₂ a b, 0 ≤ a → a ≤ b → f !₂[b, x₂] ≤ f !₂[a, x₂])) := (rfl)

/-- Equivalence characterization of `MeasureTheory.IsSteinerSymmFirst`. -/
@[simp, grind =]
theorem isSteinerSymmFirst_iff {f : E2 → ℝ} :
    IsSteinerSymmFirst f ↔ (∀ x, 0 ≤ f x) ∧ (∀ x₁ x₂, f !₂[-x₁, x₂] = f !₂[x₁, x₂]) ∧
      (∀ x₂ a b, 0 ≤ a → a ≤ b → f !₂[b, x₂] ≤ f !₂[a, x₂]) := Iff.rfl

/-- Whenever `steinerSymmFirstENN (ENNReal.ofReal ∘ f)` is finite along `x 0 = 0`,
`steinerSymmFirst f` satisfies `IsSteinerSymmFirst` everywhere. -/
theorem isSteinerSymmFirst_steinerSymmFirst {f : E2 → ℝ}
    (hfin : ∀ x₂ : ℝ, steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (f y)) !₂[0, x₂] ≠ ∞) :
    IsSteinerSymmFirst (steinerSymmFirst f) :=
  ⟨steinerSymmFirst_nonneg f, steinerSymmFirst_neg_first f, fun x₂ _ _ ha hab ↦
    steinerSymmFirst_antitone_first f ha hab
      (ne_top_of_le_ne_top (hfin x₂) (steinerSymmFirstENN_antitone_first _ le_rfl ha))⟩

/-- If every horizontal slice of `f` is bounded above, `IsSteinerSymmFirst (steinerSymmFirst f)`
holds unconditionally. -/
theorem isSteinerSymmFirst_steinerSymmFirst_of_bddAbove {f : E2 → ℝ}
    (hbdd : ∀ x₂ : ℝ, BddAbove (range fun t : ℝ ↦ f !₂[t, x₂])) :
    IsSteinerSymmFirst (steinerSymmFirst f) := by
  refine isSteinerSymmFirst_steinerSymmFirst fun x₂ ↦ ?_
  obtain ⟨M, hM⟩ := hbdd x₂
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  rw [steinerSymmFirstENN_mk, TauCeti.schwarzRearrangement_apply_zero]
  exact essSup_le_of_ae_le _ (.of_forall fun t ↦ ENNReal.ofReal_le_ofReal (hM ⟨t, rfl⟩))

private lemma setLIntegral_slab_le_of_even_antitoneOn_Ioi {g : ℝ → ℝ≥0∞}
    (heven : ∀ t : ℝ, g (-t) = g t) (hanti : AntitoneOn g (Ioi 0))
    {x₁ r : ℝ} (hr : 0 < r) (hrx : r < |x₁|) :
    (∫⁻ t in {t : ℝ | |t - x₁| < r}, g t) ≤ ENNReal.ofReal (r / (|x₁| + r)) * ∫⁻ t : ℝ, g t := by
  set a := |x₁|; have har : 0 < a - r := sub_pos.2 hrx
  have hneg_Ioo : ∀ u v : ℝ, (∫⁻ t in Ioo (-v) (-u), g t) = ∫⁻ t in Ioo u v, g t := fun u v ↦ by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun t ↦ ?_
    have hm : -t ∈ Ioo (-v) (-u) ↔ t ∈ Ioo u v := by
      simp only [mem_Ioo]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Ioo u v
    · simp [ht, hm.2 ht, heven]
    · simp [ht, mt hm.1 ht]
  have hslab_abs : (∫⁻ t in {t : ℝ | |t - x₁| < r}, g t) = ∫⁻ t in Ioo (a - r) (a + r), g t := by
    have hIoo : ∀ c : ℝ, {t : ℝ | |t - c| < r} = Ioo (c - r) (c + r) := fun c ↦ by
      ext t; simp only [mem_ofPred_eq, abs_lt, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rcases le_or_gt 0 x₁ with hx₁ | hx₁
    · rw [hIoo x₁, show a = x₁ from abs_of_nonneg hx₁]
    · rw [hIoo x₁, show a = -x₁ from abs_of_neg hx₁]
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using hneg_Ioo (-x₁ - r) (-x₁ + r)
  rw [hslab_abs]
  set I : ℝ≥0∞ := ∫⁻ t in Ioo (a - r) (a + r), g t
  have hI_le : I ≤ ENNReal.ofReal (2 * r) * g (a - r) :=
    (setLIntegral_mono' measurableSet_Ioo fun _ ht ↦
      hanti (mem_Ioi.2 har) (mem_Ioi.2 (har.trans ht.1)) ht.1.le).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioo, show (a + r) - (a - r) = 2 * r by ring,
        mul_comm])
  have hmid_ge : ENNReal.ofReal (a - r) * g (a - r) ≤ ∫⁻ t in Ioo 0 (a - r), g t := by
    calc ENNReal.ofReal (a - r) * g (a - r)
        = ∫⁻ _ in Ioo 0 (a - r), g (a - r) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∫⁻ t in Ioo 0 (a - r), g t :=
          setLIntegral_mono' measurableSet_Ioo fun _ ht ↦
            hanti (mem_Ioi.2 ht.1) (mem_Ioi.2 har) ht.2.le
  let J₁ := Ioo (-(a + r)) (-(a - r)); let J₂ := Ioo (-(a - r)) 0
  let J₃ := Ioo 0 (a - r); let J₄ := Ioo (a - r) (a + r)
  have hd12 : Disjoint J₁ J₂ := Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hd123 : Disjoint (J₁ ∪ J₂) J₃ := Set.disjoint_left.2 fun _ h12 h3 ↦ by
    rcases h12 with h1 | h2
    · linarith [h1.2, h3.1, har]
    · linarith [h2.2, h3.1]
  have hd1234 : Disjoint (J₁ ∪ J₂ ∪ J₃) J₄ := Set.disjoint_left.2 fun _ h123 h4 ↦ by
    rcases h123 with (h1 | h2) | h3
    · linarith [h1.2, h4.1, har]
    · linarith [h2.2, h4.1, har]
    · linarith [h3.2, h4.1]
  have hfull_ge : ENNReal.ofReal (2 * (a - r)) * g (a - r) + 2 * I ≤ ∫⁻ t : ℝ, g t := by
    calc ENNReal.ofReal (2 * (a - r)) * g (a - r) + 2 * I
        = I + ENNReal.ofReal (a - r) * g (a - r) + ENNReal.ofReal (a - r) * g (a - r) + I := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
      _ ≤ (∫⁻ t in J₁, g t) + (∫⁻ t in J₂, g t) + (∫⁻ t in J₃, g t) + (∫⁻ t in J₄, g t) := by
          rw [show (∫⁻ t in J₁, g t) = I from hneg_Ioo (a - r) (a + r),
            show (∫⁻ t in J₂, g t) = ∫⁻ t in J₃, g t by simpa [J₂, J₃] using hneg_Ioo 0 (a - r)]
          gcongr
      _ = ∫⁻ t in J₁ ∪ J₂ ∪ J₃ ∪ J₄, g t := by
          rw [lintegral_union measurableSet_Ioo hd1234,
            lintegral_union measurableSet_Ioo hd123, lintegral_union measurableSet_Ioo hd12]
      _ ≤ ∫⁻ t : ℝ, g t := (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ g)
  have hmul_le : ENNReal.ofReal (a + r) * I ≤ ENNReal.ofReal r * ∫⁻ t : ℝ, g t := by
    calc ENNReal.ofReal (a + r) * I
        = ENNReal.ofReal (a - r) * I + ENNReal.ofReal (2 * r) * I := by
          rw [show a + r = (a - r) + 2 * r by ring,
            ENNReal.ofReal_add har.le (by positivity), add_mul]
      _ ≤ ENNReal.ofReal (a - r) * (ENNReal.ofReal (2 * r) * g (a - r)) +
            ENNReal.ofReal (2 * r) * I := by gcongr
      _ = ENNReal.ofReal r * (ENNReal.ofReal (2 * (a - r)) * g (a - r) + 2 * I) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul har.le,
            show (a - r) * (2 * r) = r * (2 * (a - r)) by ring, ENNReal.ofReal_mul hr.le]
          simp_rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
      _ ≤ ENNReal.ofReal r * ∫⁻ t : ℝ, g t := by gcongr
  have hapr_pos : 0 < a + r := by linarith
  calc I = (ENNReal.ofReal (a + r))⁻¹ * (ENNReal.ofReal (a + r) * I) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hapr_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (a + r))⁻¹ * (ENNReal.ofReal r * ∫⁻ t : ℝ, g t) := by gcongr
    _ = ENNReal.ofReal (r / (a + r)) * ∫⁻ t : ℝ, g t := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hapr_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hapr_pos.le), inv_mul_eq_div]

private lemma sqrt_slab_factor_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {x₁ : ℝ} (hx₁ : 1 < |x₁|) :
    0 < √(|x₁|) ∧ √(|x₁|) < |x₁| ∧
      (√(|x₁|) / (|x₁| + √(|x₁|))) ^ (1 / p.toReal) ≤ |x₁| ^ (-1 / (2 * p.toReal)) := by
  have ha_pos : 0 < |x₁| := zero_lt_one.trans hx₁
  have hr_pos : 0 < √(|x₁|) := Real.sqrt_pos.2 ha_pos
  refine ⟨hr_pos, (Real.sqrt_lt_sqrt ha_pos.le (by nlinarith)).trans_eq (Real.sqrt_sq ha_pos.le),
    ?_⟩
  have hdiv_le : √(|x₁|) / (|x₁| + √(|x₁|)) ≤ |x₁| ^ (-(1 / 2 : ℝ)) := by
    calc √(|x₁|) / (|x₁| + √(|x₁|))
        ≤ √(|x₁|) / |x₁| := div_le_div_of_nonneg_left hr_pos.le ha_pos (by linarith)
      _ = (√(|x₁|))⁻¹ := by
          conv_lhs => arg 2; rw [← Real.mul_self_sqrt ha_pos.le]
          rw [div_mul_eq_div_div, div_self hr_pos.ne', one_div]
      _ = |x₁| ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le]
  calc (√(|x₁|) / (|x₁| + √(|x₁|))) ^ (1 / p.toReal)
      ≤ (|x₁| ^ (-(1 / 2 : ℝ))) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (div_nonneg hr_pos.le (by linarith)) hdiv_le
          (one_div_nonneg.2 (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop).le)
    _ = |x₁| ^ (-1 / (2 * p.toReal)) := by rw [← Real.rpow_mul ha_pos.le]; congr 1; ring

/-- General Burton horizontal slab `Lᵖ` decay bound assuming slicewise `(0, ∞)`-monotonicity
for `(volume.restrict T)`-almost every `y₂`. -/
theorem eLpNorm_indicator_slab_le_of_antitone_pos {T : Set ℝ} {f : E2 → ℝ}
    (hf_even : ∀ y₁ y₂ : ℝ, f !₂[-y₁, y₂] = f !₂[y₁, y₂])
    (hf_anti : ∀ᵐ y₂ ∂volume.restrict T,
      ∀ a b : ℝ, 0 < a → a ≤ b → |f !₂[b, y₂]| ≤ |f !₂[a, y₂]|)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {x₁ r : ℝ} (hr : 0 < r) (hrx : r < |x₁|) :
    eLpNorm ({y : E2 | |y 0 - x₁| < r}.indicator f) p (volume.restrict {x | x 1 ∈ T}) ≤
      ENNReal.ofReal ((r / (|x₁| + r)) ^ (1 / p.toReal)) *
        eLpNorm f p (volume.restrict {x | x 1 ∈ T}) := by
  let Ω : Set E2 := {x | x 1 ∈ T}; let S : Set E2 := {y | |y 0 - x₁| < r}
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hc_pos : 0 < (r / (|x₁| + r)) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (div_pos hr (by linarith [abs_nonneg x₁])) _
  by_cases hf_meas : AEStronglyMeasurable f (volume.restrict Ω)
  · have hS_meas : MeasurableSet S := measurableSet_lt
      (continuous_abs.measurable.comp (measurable_fin2_fst.sub measurable_const)) measurable_const
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hf_meas.indicator hS_meas),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas]
    simp_rw [show ∀ y : E2, ‖S.indicator f y‖ₑ ^ p.toReal =
        S.indicator (fun z ↦ ‖f z‖ₑ ^ p.toReal) y from fun y ↦ by
      by_cases hy : y ∈ S <;> simp [hy, ENNReal.zero_rpow_of_pos hq]]
    have hlint_le : (∫⁻ y in Ω, S.indicator (fun z ↦ ‖f z‖ₑ ^ p.toReal) y) ≤
        ENNReal.ofReal (r / (|x₁| + r)) * ∫⁻ y in Ω, ‖f y‖ₑ ^ p.toReal := by
      rw [lintegral_restrict_snd_mem T (g := S.indicator (fun z ↦ ‖f z‖ₑ ^ p.toReal))
          ((hf_meas.eNorm.pow_const p.toReal).indicator hS_meas),
        lintegral_restrict_snd_mem T (g := fun z ↦ ‖f z‖ₑ ^ p.toReal)
          (hf_meas.eNorm.pow_const p.toReal),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hf_anti] with y₂ hy₂
      let g : ℝ → ℝ≥0∞ := fun t ↦ ‖f !₂[t, y₂]‖ₑ ^ p.toReal
      have hslice_ind : ∀ y₁ : ℝ, S.indicator (fun z ↦ ‖f z‖ₑ ^ p.toReal) !₂[y₁, y₂] =
          ({t : ℝ | |t - x₁| < r}).indicator g y₁ := fun y₁ ↦ by
        have hm : !₂[y₁, y₂] ∈ S ↔ y₁ ∈ {t : ℝ | |t - x₁| < r} := Iff.rfl
        by_cases h : y₁ ∈ {t : ℝ | |t - x₁| < r} <;> simp [h, hm, g]
      have hsub_m : MeasurableSet {t : ℝ | |t - x₁| < r} :=
        measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
          measurable_const
      simp_rw [hslice_ind]; rw [lintegral_indicator hsub_m]
      exact setLIntegral_slab_le_of_even_antitoneOn_Ioi (fun t ↦ by simp [hf_even t y₂])
        (fun a ha b _ hab ↦ ENNReal.rpow_le_rpow (by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hy₂ a b (mem_Ioi.1 ha) hab)) hq.le) hr hrx
    calc (∫⁻ y in Ω, S.indicator (fun z ↦ ‖f z‖ₑ ^ p.toReal) y) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal (r / (|x₁| + r)) * ∫⁻ y in Ω, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hlint_le (one_div_pos.2 hq).le
      _ = ENNReal.ofReal ((r / (|x₁| + r)) ^ (1 / p.toReal)) *
            (∫⁻ y in Ω, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq).le,
            ENNReal.ofReal_rpow_of_pos (div_pos hr (by linarith [abs_nonneg x₁]))]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf_meas,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']; exact le_top

/-- **Burton's slice-decay inequality (`eLpNorm_indicator_slab_le_of_isSteinerSymmFirst`)**. -/
theorem eLpNorm_indicator_slab_le_of_isSteinerSymmFirst {T : Set ℝ} {f : E2 → ℝ}
    (hf : IsSteinerSymmFirst f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {x₁ r : ℝ}
    (hr : 0 < r) (hrx : r < |x₁|) :
    eLpNorm ({y : E2 | |y 0 - x₁| < r}.indicator f) p (volume.restrict {x | x 1 ∈ T}) ≤
      ENNReal.ofReal ((r / (|x₁| + r)) ^ (1 / p.toReal)) *
        eLpNorm f p (volume.restrict {x | x 1 ∈ T}) :=
  eLpNorm_indicator_slab_le_of_antitone_pos hf.2.1
    (.of_forall fun y₂ a b ha hab ↦ by
      rw [abs_of_nonneg (hf.1 _), abs_of_nonneg (hf.1 _)]; exact hf.2.2 y₂ a b ha.le hab)
    hp hptop hr hrx

/-- **Burton's square-root slab `Lᵖ` decay corollary (`r = √|x₁|`, `1 < |x₁|`)**. -/
theorem eLpNorm_indicator_sqrt_slab_le_of_isSteinerSymmFirst {T : Set ℝ} {f : E2 → ℝ}
    (hf : IsSteinerSymmFirst f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {x₁ : ℝ}
    (hx₁ : 1 < |x₁|) :
    eLpNorm ({y : E2 | |y 0 - x₁| < √(|x₁|)}.indicator f) p (volume.restrict {x | x 1 ∈ T}) ≤
      ENNReal.ofReal (|x₁| ^ (-1 / (2 * p.toReal))) *
        eLpNorm f p (volume.restrict {x | x 1 ∈ T}) := by
  obtain ⟨hr_pos, hr_lt, hfac⟩ := sqrt_slab_factor_le hp hptop hx₁
  exact (eLpNorm_indicator_slab_le_of_isSteinerSymmFirst hf hp hptop hr_pos hr_lt).trans (by gcongr)

/-- **Burton's slab `Lᵖ` decay directly for `steinerSymmFirst f`** (no `L∞` assumption on `f`). -/
theorem eLpNorm_indicator_slab_steinerSymmFirst_le {T : Set ℝ} {f : E2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict {x | x 1 ∈ T})) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {x₁ r : ℝ} (hr : 0 < r) (hrx : r < |x₁|) :
    eLpNorm ({y : E2 | |y 0 - x₁| < r}.indicator (steinerSymmFirst f)) p
        (volume.restrict {x | x 1 ∈ T}) ≤
      ENNReal.ofReal ((r / (|x₁| + r)) ^ (1 / p.toReal)) *
        eLpNorm (steinerSymmFirst f) p (volume.restrict {x | x 1 ∈ T}) := by
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_ae_eq_restrict T hf.aemeasurable
  have hs_eq := steinerSymmFirst_congr_ae_restrict T hFeq
  have hind_eq : ({y : E2 | |y 0 - x₁| < r}).indicator (steinerSymmFirst f)
      =ᵐ[volume.restrict {x | x 1 ∈ T}]
      ({y : E2 | |y 0 - x₁| < r}).indicator (steinerSymmFirst F) :=
    hs_eq.mono fun y hy ↦ by by_cases h : y ∈ {z : E2 | |z 0 - x₁| < r} <;> simp [h, hy]
  rw [eLpNorm_congr_ae hind_eq, eLpNorm_congr_ae hs_eq]
  refine eLpNorm_indicator_slab_le_of_antitone_pos (steinerSymmFirst_neg_first F)
    (.of_forall fun y₂ a b ha hab ↦ ?_) hp hptop hr hrx
  rw [abs_of_nonneg (steinerSymmFirst_nonneg F _), abs_of_nonneg (steinerSymmFirst_nonneg F _)]
  exact steinerSymmFirst_antitone_pos_first
    (hFm.comp (swapFin2Equiv.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable
    ha hab

/-- **Burton's square-root slab `Lᵖ` decay directly for `steinerSymmFirst f`**. -/
theorem eLpNorm_indicator_sqrt_slab_steinerSymmFirst_le {T : Set ℝ} {f : E2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict {x | x 1 ∈ T})) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {x₁ : ℝ} (hx₁ : 1 < |x₁|) :
    eLpNorm ({y : E2 | |y 0 - x₁| < √(|x₁|)}.indicator (steinerSymmFirst f)) p
        (volume.restrict {x | x 1 ∈ T}) ≤
      ENNReal.ofReal (|x₁| ^ (-1 / (2 * p.toReal))) *
        eLpNorm (steinerSymmFirst f) p (volume.restrict {x | x 1 ∈ T}) := by
  obtain ⟨hr_pos, hr_lt, hfac⟩ := sqrt_slab_factor_le hp hptop hx₁
  exact (eLpNorm_indicator_slab_steinerSymmFirst_le hf hp hptop hr_pos hr_lt).trans (by gcongr)

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

private lemma measurableSet_prodSlice (S V : Set ℝ) (hS : MeasurableSet S) (hV : MeasurableSet V) :
    MeasurableSet {x : E2 | x 0 ∈ S ∧ x 1 ∈ V} :=
  (hS.preimage measurable_fin2_fst).inter (hV.preimage measurable_fin2_snd)

private lemma volume_prodSlice (S V : Set ℝ) (hS : MeasurableSet S) (hV : MeasurableSet V) :
    volume {x : E2 | x 0 ∈ S ∧ x 1 ∈ V} = volume S * volume V := by
  have hpre : swapFin2Equiv ⁻¹' {x : E2 | x 0 ∈ S ∧ x 1 ∈ V} = V ×ˢ S := by
    ext ⟨x₂, x₁⟩; simp [swapFin2Equiv_apply, and_comm]
  rw [← measurePreserving_swapFin2Equiv.map_eq,
    Measure.map_apply swapFin2Equiv.measurable (measurableSet_prodSlice S V hS hV), hpre,
    Measure.prod_prod, mul_comm]

private lemma steinerSymmFirst_prodSlice_indicator (S V : Set ℝ) {r : ℝ} (hr : 0 < r)
    (hvol : volume S = ENNReal.ofReal (2 * r)) :
    steinerSymmFirst ({x : E2 | x 0 ∈ S ∧ x 1 ∈ V}.indicator 1) =
      ({x : E2 | x 0 ∈ Ioo (-r) r ∧ x 1 ∈ V}).indicator 1 := by
  ext x; by_cases hx2 : x 1 ∈ V
  · have hslice : (fun t : ℝ ↦ ENNReal.ofReal
        (({y : E2 | y 0 ∈ S ∧ y 1 ∈ V}).indicator (1 : E2 → ℝ) !₂[t, x 1])) = S.indicator 1 := by
      ext t; by_cases ht : t ∈ S <;> simp [ht, hx2]
    have h0 : {y : ℝ | (0 : ℝ≥0∞) < S.indicator (1 : ℝ → ℝ≥0∞) y} = S := by
      ext y; by_cases hy : y ∈ S <;> simp [hy]
    have hrearr : TauCeti.schwarzRearrangement volume (S.indicator (1 : ℝ → ℝ≥0∞)) =
        (eball (0 : ℝ) (volume S / 2)).indicator 1 := by
      have h := setOf_lt_schwarzRearrangement_real (S.indicator (1 : ℝ → ℝ≥0∞)) 0
      rw [h0, TauCeti.setOf_lt_schwarzRearrangement, h0] at h
      exact (TauCeti.schwarzRearrangement_indicator volume S 1).trans (h ▸ rfl)
    have hdiv : volume S / 2 = ENNReal.ofReal r := by
      rw [hvol, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos two_pos,
        mul_div_cancel_left₀ r two_ne_zero]
    have heb : eball (0 : ℝ) (ENNReal.ofReal r) = Ioo (-r) r := by
      ext t; rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff hr, abs_lt, mem_Ioo]
    rw [steinerSymmFirst_def, steinerSymmFirstENN_def, hslice, hrearr, hdiv, heb]
    by_cases hx0 : x 0 ∈ Ioo (-r) r
    · rw [indicator_of_mem hx0,
        indicator_of_mem (⟨hx0, hx2⟩ : x ∈ {y : E2 | y 0 ∈ Ioo (-r) r ∧ y 1 ∈ V})]; simp
    · rw [indicator_of_notMem hx0,
        indicator_of_notMem (fun h : x ∈ {y : E2 | y 0 ∈ Ioo (-r) r ∧ y 1 ∈ V} ↦ hx0 h.1),
        ENNReal.toReal_zero]
  · rw [← fin2_eta x,
      steinerSymmFirst_eq_zero_of_eq_zero_slice (fun t ↦ indicator_of_notMem (by simp [hx2]) _)]
    exact (indicator_of_notMem (by simp [hx2]) _).symm

private lemma integral_indicator_one_eq {A : Set E2} (hA : MeasurableSet A) (μ : Measure E2) :
    ∫ x, A.indicator (1 : E2 → ℝ) x ∂μ = (μ A).toReal := by
  change ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = (μ A).toReal
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]

private lemma integrable_indicator_one {E : Set E2} (hEm : MeasurableSet E) {μ : Measure E2}
    (hfin : μ E ≠ ∞) : Integrable (E.indicator (1 : E2 → ℝ)) μ := by
  have hEm1 : Measurable (E.indicator (1 : E2 → ℝ)) := measurable_const.indicator hEm
  rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_one_eq_lintegral_eNorm hEm1.aestronglyMeasurable,
    show (fun x : E2 ↦ ‖E.indicator (1 : E2 → ℝ) x‖ₑ) = E.indicator 1 from funext fun x ↦ by
      by_cases hx : x ∈ E <;> simp [hx], lintegral_indicator_one hEm]
  exact hfin.lt_top

/-- **Positive non-vacuity witness on the upper half-plane `{x | x 1 ∈ Ioi 0}`**: the indicator of
`(2, 4) × (1, 3)` is non-Steiner-symmetric, symmetrizes to `(-1, 1) × (1, 3)`, and has positive
finite `L²` norm and vertical moment preserved by `steinerSymmFirst`. -/
theorem exists_shifted_rect_steinerSymmFirst_witness :
    let U : Set E2 := {x | x 1 ∈ Ioi 0}
    ∃ f : E2 → ℝ,
      ¬ IsSteinerSymmFirst f ∧ IsSteinerSymmFirst (steinerSymmFirst f) ∧
      0 < eLpNorm f 2 (volume.restrict U) ∧ eLpNorm f 2 (volume.restrict U) < ∞ ∧
      eLpNorm (steinerSymmFirst f) 2 (volume.restrict U) = eLpNorm f 2 (volume.restrict U) ∧
      IntegrableOn (fun x ↦ x 1 * f x) U volume ∧ 0 < (∫ x in U, x 1 * f x) ∧
      (∫ x in U, x 1 * steinerSymmFirst f x) = ∫ x in U, x 1 * f x := by
  intro U
  let R₁ : Set E2 := {x | x 0 ∈ Ioo (2 : ℝ) 4 ∧ x 1 ∈ Ioo (1 : ℝ) 3}
  let f : E2 → ℝ := R₁.indicator 1
  have hR₁m : MeasurableSet R₁ :=
    measurableSet_prodSlice _ _ measurableSet_Ioo measurableSet_Ioo
  have hvol_U : volume.restrict U R₁ = 4 := by
    have hsub : R₁ ⊆ U := fun _ hx ↦ zero_lt_one.trans hx.2.1
    rw [Measure.restrict_apply hR₁m, inter_eq_left.2 hsub,
      volume_prodSlice _ _ measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hf_meas : Measurable f := measurable_const.indicator hR₁m
  have heLp_f : eLpNorm f 2 (volume.restrict U) = 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf_meas.aestronglyMeasurable, ENNReal.toReal_ofNat,
      show (fun x : E2 ↦ ‖f x‖ₑ ^ (2 : ℝ)) = R₁.indicator 1 from funext fun x ↦ by
        by_cases hx : x ∈ R₁ <;> simp [f, hx],
      lintegral_indicator_one hR₁m, hvol_U, show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
      one_div, ENNReal.rpow_rpow_inv two_ne_zero]
  have hf_nn : 0 ≤ᵐ[volume.restrict U] f :=
    .of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hwf_eq : (fun x : E2 ↦ x 1 * f x) = R₁.indicator (fun x ↦ x 1) := by
    ext x; by_cases hx : x ∈ R₁ <;> simp [f, hx]
  have hwf_int : IntegrableOn (fun x ↦ x 1 * f x) U volume := by
    rw [hwf_eq]
    have hbdd : ∀ x : E2, ‖R₁.indicator (fun y ↦ y 1) x‖ₑ ≤ 3 * R₁.indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ R₁
      · simp only [indicator_of_mem hx, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (zero_lt_one.trans hx.2.1)]
        exact (ENNReal.ofReal_le_ofReal hx.2.2.le).trans_eq (by norm_num)
      · simp [hx]
    refine ⟨(measurable_fin2_snd.indicator hR₁m).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono hbdd) ?_⟩
    have hm1 : Measurable (R₁.indicator (1 : E2 → ℝ≥0∞)) := measurable_const.indicator hR₁m
    rw [lintegral_const_mul _ hm1, lintegral_indicator_one hR₁m, hvol_U]; norm_num
  have hwf_pos : 0 < ∫ x in U, x 1 * f x := by
    have hnn : 0 ≤ᵐ[volume.restrict U] fun x : E2 ↦ x 1 * f x := by
      rw [hwf_eq]
      exact .of_forall fun x ↦ indicator_nonneg
        (fun y (hy : y ∈ R₁) ↦ (zero_lt_one.trans hy.2.1).le) x
    rw [integral_eq_lintegral_of_nonneg_ae hnn hwf_int.aestronglyMeasurable]
    refine ENNReal.toReal_pos ?_ ((hasFiniteIntegral_iff_ofReal hnn).1 hwf_int.hasFiniteIntegral).ne
    have hge : ∀ x : E2, R₁.indicator (1 : E2 → ℝ≥0∞) x ≤ ENNReal.ofReal (x 1 * f x) := fun x ↦ by
      by_cases hx : x ∈ R₁
      · simp only [f, indicator_of_mem hx, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hx.2.1.le
      · simp [f, hx]
    exact (lt_of_lt_of_le (by rw [lintegral_indicator_one hR₁m, hvol_U]; norm_num)
      (lintegral_mono hge)).ne'
  refine ⟨f, fun h ↦ by
      have heq := h.2.1 3 2
      have hpos : f !₂[3, 2] = 1 := indicator_of_mem (by simp [R₁]; norm_num) _
      have hneg : f !₂[-3, 2] = 0 := indicator_of_notMem (by simp [R₁]; norm_num) _
      linarith,
    isSteinerSymmFirst_steinerSymmFirst_of_bddAbove fun x₂ ↦
      ⟨1, by rintro _ ⟨t, rfl⟩; by_cases h : !₂[t, x₂] ∈ R₁ <;> simp [f, h]⟩,
    by rw [heLp_f]; norm_num, by rw [heLp_f]; norm_num,
    eLpNorm_steinerSymmFirst one_le_two ENNReal.ofNat_ne_top hf_nn
      (by rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, heLp_f]; norm_num),
    hwf_int, hwf_pos,
    integral_weight_mul_steinerSymmFirst measurableSet_Ioi (fun _ ht ↦ ht.le) hf_nn hwf_int⟩

/-- **Strict-inequality witness for the Bochner Riesz–Steiner energy inequality** on the upper
half-plane `{x | x 1 ∈ Ioi 0}`. -/
theorem exists_integral_riesz_steinerSymmFirst_strict :
    let U : Set E2 := {x | x 1 ∈ Ioi 0}
    ∃ (f : E2 → ℝ) (K : E2 → E2 → ℝ),
      MemLp f 1 (volume.restrict U) ∧ Measurable (Function.uncurry K) ∧
      (∀ x₂ ∈ Ioi (0 : ℝ), ∀ y₂ ∈ Ioi (0 : ℝ),
        ∃ k : ℝ → ℝ, (∀ t, 0 ≤ k t) ∧ (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ici 0) ∧
          ∀ x₁ y₁ : ℝ, K !₂[x₁, x₂] !₂[y₁, y₂] = k (x₁ - y₁)) ∧
      (∫ x in U, ∫ y in U, f x * K x y * f y) <
        ∫ x in U, ∫ y in U, steinerSymmFirst f x * K x y * steinerSymmFirst f y := by
  intro U
  let S_x : Set ℝ := Ioo (-4 : ℝ) (-3) ∪ Ioo 3 4
  let A : Set E2 := {x | x 0 ∈ S_x ∧ x 1 ∈ Ioo (1 : ℝ) 2}
  let A₁ : Set E2 := {x | x 0 ∈ Ioo (-4 : ℝ) (-3) ∧ x 1 ∈ Ioo (1 : ℝ) 2}
  let A₂ : Set E2 := {x | x 0 ∈ Ioo (3 : ℝ) 4 ∧ x 1 ∈ Ioo (1 : ℝ) 2}
  let B : Set E2 := {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (1 : ℝ) 2}
  let f : E2 → ℝ := A.indicator 1; let k : ℝ → ℝ := (Ioo (-2 : ℝ) 2).indicator 1
  let K : E2 → E2 → ℝ := fun x y ↦ k (x 0 - y 0)
  have hAm : MeasurableSet A := measurableSet_prodSlice _ _
    (measurableSet_Ioo.union measurableSet_Ioo) measurableSet_Ioo
  have hA₁m : MeasurableSet A₁ := measurableSet_prodSlice _ _ measurableSet_Ioo measurableSet_Ioo
  have hA₂m : MeasurableSet A₂ := measurableSet_prodSlice _ _ measurableSet_Ioo measurableSet_Ioo
  have hBm : MeasurableSet B := measurableSet_prodSlice _ _ measurableSet_Ioo measurableSet_Ioo
  have hvol_Sx : volume S_x = 2 := by
    rw [measure_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]; norm_num
  have hvol_U_eq : ∀ {S : Set ℝ} (hS : MeasurableSet S),
      volume.restrict U {x | x 0 ∈ S ∧ x 1 ∈ Ioo (1 : ℝ) 2} = volume S := fun {S} hS ↦ by
    have hsub : {x : E2 | x 0 ∈ S ∧ x 1 ∈ Ioo (1 : ℝ) 2} ⊆ U :=
      fun _ hx ↦ zero_lt_one.trans hx.2.1
    rw [Measure.restrict_apply (measurableSet_prodSlice S (Ioo 1 2) hS measurableSet_Ioo),
      inter_eq_left.2 hsub, volume_prodSlice S (Ioo 1 2) hS measurableSet_Ioo, Real.volume_Ioo]
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hvol_A : volume.restrict U A = 2 :=
    (hvol_U_eq (measurableSet_Ioo.union measurableSet_Ioo)).trans hvol_Sx
  have hvol_A₁ : volume.restrict U A₁ = 1 := by
    rw [hvol_U_eq measurableSet_Ioo, Real.volume_Ioo]; norm_num
  have hvol_A₂ : volume.restrict U A₂ = 1 := by
    rw [hvol_U_eq measurableSet_Ioo, Real.volume_Ioo]; norm_num
  have hvol_B : volume.restrict U B = 2 := by
    rw [hvol_U_eq measurableSet_Ioo, Real.volume_Ioo]; norm_num
  have hKm : Measurable (Function.uncurry K) :=
    (measurable_const.indicator measurableSet_Ioo).comp
      ((measurable_fin2_fst.comp measurable_fst).sub (measurable_fin2_fst.comp measurable_snd))
  have hk_props : (∀ t, 0 ≤ k t) ∧ (∀ t, k (-t) = k t) ∧ AntitoneOn k (Ici 0) := by
    refine ⟨fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t, fun t ↦ ?_,
      fun a ha b _ hab ↦ ?_⟩
    · have hm : -t ∈ Ioo (-2 : ℝ) 2 ↔ t ∈ Ioo (-2 : ℝ) 2 := by
        simp only [mem_Ioo]; constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
      by_cases ht : t ∈ Ioo (-2 : ℝ) 2
      · simp [k, ht, hm.2 ht]
      · simp [k, ht, mt hm.1 ht]
    · by_cases hb2 : b < 2
      · simp [k, show b ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [mem_Ici.1 ha], hb2⟩,
          show a ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [mem_Ici.1 ha], hab.trans_lt hb2⟩]
      · dsimp only [k]; rw [indicator_of_notMem (fun h : b ∈ Ioo (-2 : ℝ) 2 ↦ hb2 h.2)]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) a
  have hrhs_eq : (∫ x in U, ∫ y in U, steinerSymmFirst f x * K x y * steinerSymmFirst f y) = 4 := by
    rw [show steinerSymmFirst f = B.indicator 1 from
      steinerSymmFirst_prodSlice_indicator S_x (Ioo 1 2) zero_lt_one (by rw [hvol_Sx]; norm_num)]
    have hpt : ∀ x y : E2, B.indicator (1 : E2 → ℝ) x * K x y * B.indicator 1 y =
        B.indicator 1 x * B.indicator 1 y := fun x y ↦ by
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · simp [hx, hy, K, k, show x 0 - y 0 ∈ Ioo (-2 : ℝ) 2 from
          ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩]
      · simp [hy]
      · simp [hx]
      · simp [hx]
    simp_rw [hpt, integral_const_mul, integral_indicator_one_eq hBm, hvol_B, integral_mul_const,
      integral_indicator_one_eq hBm, hvol_B]; norm_num
  have hlhs_eq : (∫ x in U, ∫ y in U, f x * K x y * f y) = 2 := by
    have hpt : ∀ x y : E2, f x * K x y * f y =
        A₁.indicator (1 : E2 → ℝ) x * A₁.indicator 1 y +
        A₂.indicator (1 : E2 → ℝ) x * A₂.indicator 1 y := fun x y ↦ by
      by_cases hx1 : x ∈ A₁
      · have hxA : x ∈ A := ⟨Or.inl hx1.1, hx1.2⟩
        have hx2 : x ∉ A₂ := fun h ↦ by linarith [hx1.1.2, h.1.1]
        by_cases hy1 : y ∈ A₁
        · have hyA : y ∈ A := ⟨Or.inl hy1.1, hy1.2⟩
          simp [f, hxA, hyA, hx1, hx2, hy1, K, k, show x 0 - y 0 ∈ Ioo (-2 : ℝ) 2 from
            ⟨by linarith [hx1.1.1, hy1.1.2], by linarith [hx1.1.2, hy1.1.1]⟩]
        · by_cases hy2 : y ∈ A₂
          · have hyA : y ∈ A := ⟨Or.inr hy2.1, hy2.2⟩
            simp [f, hxA, hyA, hx1, hx2, hy1, K, k,
              show x 0 - y 0 ∉ Ioo (-2 : ℝ) 2 from fun h ↦ by linarith [hx1.1.2, hy2.1.1, h.1]]
          · simp [f, show y ∉ A from fun h ↦ h.1.elim (fun h1 ↦ hy1 ⟨h1, h.2⟩)
              (fun h2 ↦ hy2 ⟨h2, h.2⟩), hy1, hy2]
      · by_cases hx2 : x ∈ A₂
        · have hxA : x ∈ A := ⟨Or.inr hx2.1, hx2.2⟩
          by_cases hy2 : y ∈ A₂
          · have hyA : y ∈ A := ⟨Or.inr hy2.1, hy2.2⟩
            simp [f, hxA, hyA, hx1, hx2, hy2, K, k, show x 0 - y 0 ∈ Ioo (-2 : ℝ) 2 from
              ⟨by linarith [hx2.1.1, hy2.1.2], by linarith [hx2.1.2, hy2.1.1]⟩]
          · by_cases hy1 : y ∈ A₁
            · have hyA : y ∈ A := ⟨Or.inl hy1.1, hy1.2⟩
              simp [f, hxA, hyA, hx1, hx2, hy2, K, k,
                show x 0 - y 0 ∉ Ioo (-2 : ℝ) 2 from fun h ↦ by linarith [hx2.1.1, hy1.1.2, h.2]]
            · simp [f, show y ∉ A from fun h ↦ h.1.elim (fun h1 ↦ hy1 ⟨h1, h.2⟩)
                (fun h2 ↦ hy2 ⟨h2, h.2⟩), hy1, hy2]
        · simp [f, show x ∉ A from fun h ↦ h.1.elim (fun h1 ↦ hx1 ⟨h1, h.2⟩)
            (fun h2 ↦ hx2 ⟨h2, h.2⟩), hx1, hx2]
    have hI1 := integrable_indicator_one hA₁m (by rw [hvol_A₁]; norm_num)
    have hI2 := integrable_indicator_one hA₂m (by rw [hvol_A₂]; norm_num)
    simp_rw [hpt, show ∀ x : E2, (∫ y in U, A₁.indicator (1 : E2 → ℝ) x * A₁.indicator 1 y +
          A₂.indicator (1 : E2 → ℝ) x * A₂.indicator 1 y) = A₁.indicator 1 x + A₂.indicator 1 x
      from fun x ↦ by
        rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator_one_eq hA₁m, integral_indicator_one_eq hA₂m,
          hvol_A₁, hvol_A₂]; norm_num]
    rw [integral_add hI1 hI2, integral_indicator_one_eq hA₁m, integral_indicator_one_eq hA₂m,
      hvol_A₁, hvol_A₂]; norm_num
  exact ⟨f, K, memLp_one_iff_integrable.2 (integrable_indicator_one hAm (by rw [hvol_A]; norm_num)),
    hKm, fun _ _ _ _ ↦ ⟨k, hk_props.1, hk_props.2.1, hk_props.2.2, fun _ _ ↦ rfl⟩, by linarith⟩

/-- **Sharpness witness for axis finiteness in `isSteinerSymmFirst_steinerSymmFirst`**:
`u(x) = |x 0|⁻¹` on `0 < |x 0| < 1` satisfies `steinerSymmFirst u !₂[0, 0] = 0 <
steinerSymmFirst u !₂[1 / 4, 0]`, so `¬ IsSteinerSymmFirst (steinerSymmFirst u)`. -/
theorem exists_not_isSteinerSymmFirst_steinerSymmFirst :
    ∃ u : E2 → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ ¬ IsSteinerSymmFirst (steinerSymmFirst u) := by
  let S₀ : Set E2 := {x | 0 < |x 0| ∧ |x 0| < 1}
  let u : E2 → ℝ := S₀.indicator fun x ↦ |x 0|⁻¹
  have hUm : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fin2_fst)).inter
      (measurableSet_lt (continuous_abs.measurable.comp measurable_fin2_fst) measurable_const)
  refine ⟨u, ((continuous_abs.measurable.comp measurable_fin2_fst).inv).indicator hUm,
    fun x ↦ indicator_nonneg (fun y _ ↦ inv_nonneg.2 (abs_nonneg (y 0))) x, fun hsymm ↦ ?_⟩
  have hu_pos : ∀ {s : ℝ}, 0 < s → s < 1 → u !₂[s, 0] = s⁻¹ := fun {s} hs0 hs1 ↦ by
    have hm : (!₂[s, (0 : ℝ)] : E2) ∈ S₀ := by
      change 0 < |s| ∧ |s| < 1; rw [abs_of_pos hs0]; exact ⟨hs0, hs1⟩
    dsimp only [u]; rw [indicator_of_mem hm]; change |s|⁻¹ = s⁻¹; rw [abs_of_pos hs0]
  have h0_top : steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (u y)) !₂[0, 0] = ∞ := by
    refine top_le_iff.1 (ENNReal.iSup_natCast ▸ iSup_le fun n ↦
      (lt_steinerSymmFirstENN_iff.2 ?_).le)
    rw [show volume (ball (0 : ℝ) ‖(!₂[(0 : ℝ), 0] : E2) 0‖) = 0 by
      change volume (ball (0 : ℝ) ‖(0 : ℝ)‖) = 0; simp]
    let δ : ℝ := ((n : ℝ) + 2)⁻¹
    have hδ0 : 0 < δ := inv_pos.2 (by positivity)
    have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsub : Ioo 0 δ ⊆ {s : ℝ | (n : ℝ≥0∞) < ENNReal.ofReal (u !₂[s, 0])} := fun s hs ↦ by
      have := inv_strictAnti₀ hs.1 hs.2; have : δ⁻¹ = (n : ℝ) + 2 := inv_inv _
      rw [mem_ofPred_eq, hu_pos hs.1 (hs.2.trans hδ1), ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hs.1)).2 (by linarith)
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 hδ0)
      (measure_mono hsub)
  have hball_q : volume (ball (0 : ℝ) ‖(!₂[(1 / 4 : ℝ), 0] : E2) 0‖) = ENNReal.ofReal (1 / 2) := by
    change volume (ball (0 : ℝ) ‖(1 / 4 : ℝ)‖) = ENNReal.ofReal (1 / 2)
    rw [Real.volume_ball]; norm_num
  have hq_ge : (1 : ℝ≥0∞) ≤ steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (u y)) !₂[1 / 4, 0] :=
    le_of_forall_lt fun t ht ↦ lt_steinerSymmFirstENN_iff.2 (by
      rw [hball_q]
      have hsub : Ioo (0 : ℝ) 1 ⊆ {s : ℝ | t < ENNReal.ofReal (u !₂[s, 0])} := fun s hs ↦ by
        rw [mem_ofPred_eq, hu_pos hs.1 hs.2]
        exact ht.trans_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
          ((one_le_inv₀ hs.1).2 hs.2.le))
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub))
  have hq_le : steinerSymmFirstENN (fun y ↦ ENNReal.ofReal (u y)) !₂[1 / 4, 0] ≤ 4 :=
    le_of_not_gt fun hgt ↦ by
      rw [lt_steinerSymmFirstENN_iff, hball_q] at hgt
      have hsub : {s : ℝ | (4 : ℝ≥0∞) < ENNReal.ofReal (u !₂[s, 0])} ⊆ Icc (-1 / 4) (1 / 4) := by
        intro s hs; rw [mem_ofPred_eq] at hs
        by_cases hmem : (!₂[s, (0 : ℝ)] : E2) ∈ S₀
        · have hs_pos : 0 < |s| := hmem.1
          have hu_val : u !₂[s, 0] = |s|⁻¹ := by dsimp only [u]; exact indicator_of_mem hmem _
          rw [hu_val, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hs_pos)] at hs
          have habs := abs_le.1 (show |s| ≤ 1 / 4 by
            linarith [(lt_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hs_pos).1 hs])
          exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
        · have hu0 : u !₂[s, 0] = 0 := by dsimp only [u]; exact indicator_of_notMem hmem _
          simp [hu0] at hs
      exact hgt.not_ge ((measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; ring_nf))
  have hval_0 : steinerSymmFirst u !₂[0, 0] = 0 := by simp [steinerSymmFirst_def, h0_top]
  have hval_q : 1 ≤ steinerSymmFirst u !₂[1 / 4, 0] := by
    rw [steinerSymmFirst_def]
    exact ENNReal.toReal_one ▸ ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) hq_le) hq_ge
  linarith [hsymm.2.2 0 0 (1 / 4) le_rfl (by norm_num)]

end MeasureTheory
