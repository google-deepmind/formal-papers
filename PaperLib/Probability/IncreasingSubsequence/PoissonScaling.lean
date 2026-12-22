module

public import PaperLib.Probability.IncreasingSubsequence.PoissonLIS

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Homogeneous Planar Poisson LIS Scaling, Burke Upper Bound, and Superadditivity

Canonical homogeneous planar Poisson point-process longest increasing subsequence law
(`ProbabilityTheory.unitSquarePoissonLaw`), mean length `ProbabilityTheory.homogPoissonLISMean`,
affine rectangle law and expectation scaling invariance, monotone acceptance coupling, the
Burke-stationarity upper bound `homogPoissonLISMean T ≤ 2 * T`, and box superadditivity.

## Main declarations

- `ProbabilityTheory.unitSquarePoissonLaw`, `ProbabilityTheory.unitSquarePoissonLaw_def`,
  `ProbabilityTheory.isPoissonRandomMeasure_unitSquarePoissonLaw`.
- `ProbabilityTheory.homogPoissonLISMean`, `ProbabilityTheory.homogPoissonLISMean_def`,
  `ProbabilityTheory.measurePointLIS_eq_zero_of_bad`, `ProbabilityTheory.homogPoissonLISMean_zero`,
  `ProbabilityTheory.homogPoissonLISMean_nonneg`, `ProbabilityTheory.homogPoissonLISMean_le_sq`,
  `ProbabilityTheory.homogPoissonLISMean_mono`.
- `ProbabilityTheory.hasLaw_measurePointLIS_of_restrict_eq`,
  `ProbabilityTheory.integral_measurePointLIS_eq_homog`,
  `ProbabilityTheory.variance_measurePointLIS_le_homog`.
- `ProbabilityTheory.boxGridLIS_congr_weights`,
  `ProbabilityTheory.measureReal_ge_one_of_isPoisson`,
  `ProbabilityTheory.hasLaw_bool_of_measureReal_true`.
- `ProbabilityTheory.homogPoissonLISMean_le_two_mul`,
  `ProbabilityTheory.homogPoissonLISMean_add_le`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Canonical Homogeneous Poisson Law, Scaling, and Monotonicity -/

section HomogLawAndScaling

private lemma volume_unitSquareIco :
    (volume : Measure (ℝ × ℝ)) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num

private lemma isFiniteMeasure_unitSquare (r : ℝ≥0) :
    IsFiniteMeasure ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict
      (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, volume_unitSquareIco, mul_one]
  exact ENNReal.coe_lt_top

/-- Canonical homogeneous Poisson random measure law of rate `r : ℝ≥0` on `[0, 1) × [0, 1)`. -/
noncomputable def unitSquarePoissonLaw (r : ℝ≥0) : Measure (Measure (ℝ × ℝ)) :=
  ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict
    (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)).finitePoissonLawOf

/-- Definitional equality for `unitSquarePoissonLaw`. -/
theorem unitSquarePoissonLaw_def (r : ℝ≥0) :
    unitSquarePoissonLaw r =
      ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict
        (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)).finitePoissonLawOf := by
  rw [unitSquarePoissonLaw.eq_def]

instance instIsProbabilityMeasureUnitSquarePoissonLaw (r : ℝ≥0) :
    IsProbabilityMeasure (unitSquarePoissonLaw r) := by
  have := isFiniteMeasure_unitSquare r
  rw [unitSquarePoissonLaw_def]
  infer_instance

/-- The canonical measure `unitSquarePoissonLaw r` makes `id` a Poisson random measure of
intensity `r • volume|_{[0, 1)^2}`. -/
theorem isPoissonRandomMeasure_unitSquarePoissonLaw (r : ℝ≥0) :
    IsPoissonRandomMeasure (unitSquarePoissonLaw r) id
      ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) := by
  have := isFiniteMeasure_unitSquare r
  rw [unitSquarePoissonLaw_def]
  exact isPoissonRandomMeasure_finitePoissonLawOf _

/-- Mean longest increasing subsequence length `homogPoissonLISMean T` of a homogeneous planar
Poisson point process of rate `(max T 0)^2` on `[0, 1) × [0, 1)`. -/
noncomputable def homogPoissonLISMean (T : ℝ) : ℝ :=
  ∫ μ, (measurePointLIS μ 0 1 0 1 : ℝ) ∂(unitSquarePoissonLaw (Real.toNNReal ((max T 0) ^ 2)))

/-- Definitional equality for `homogPoissonLISMean`. -/
theorem homogPoissonLISMean_def (T : ℝ) :
    homogPoissonLISMean T =
      ∫ μ, (measurePointLIS μ 0 1 0 1 : ℝ)
        ∂(unitSquarePoissonLaw (Real.toNNReal ((max T 0) ^ 2))) := by
  rw [homogPoissonLISMean.eq_def]

/-- Degenerate rectangles satisfy `measurePointLIS μ a b c d = 0`. -/
theorem measurePointLIS_eq_zero_of_bad (μ : Measure (ℝ × ℝ)) {a b c d : ℝ}
    (h : b ≤ a ∨ d ≤ c) : measurePointLIS μ a b c d = 0 := by
  rw [measurePointLIS_def]
  refine Nat.le_zero.mp (ciSup_le fun m ↦ ?_)
  rw [rectGridLIS_def]
  refine (boxGridLIS_le_sum _ 0 (2 ^ m) 0 (2 ^ m)).trans ?_
  have hemp : ∀ i j, planarGridCell a b c d (2 ^ m) (2 ^ m) i j = ∅ := fun i j ↦
    planarGridCell_eq_empty_of_bad (h.elim Or.inl (fun hcd ↦ Or.inr (Or.inl hcd)))
  simp [hemp]

/-- `homogPoissonLISMean 0 = 0`. -/
@[simp]
theorem homogPoissonLISMean_zero : homogPoissonLISMean 0 = 0 := by
  rw [homogPoissonLISMean_def]
  simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero]
  rw [unitSquarePoissonLaw_def, ENNReal.coe_zero, zero_smul, Measure.finitePoissonLawOf_zero,
    MeasureTheory.integral_dirac' _ 0 (measurable_measurePointLIS 0 1 0 1).stronglyMeasurable]
  have h0 : measurePointLIS (0 : Measure (ℝ × ℝ)) 0 1 0 1 = 0 :=
    Nat.le_zero.mp ((measurePointLIS_le_natFloor (by simp)).trans_eq (by simp))
  simp [h0]

/-- Nonnegativity `0 ≤ homogPoissonLISMean T`. -/
theorem homogPoissonLISMean_nonneg (T : ℝ) : 0 ≤ homogPoissonLISMean T := by
  rw [homogPoissonLISMean_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Quadratic total-count bound `homogPoissonLISMean T ≤ T ^ 2` for `0 ≤ T`. -/
theorem homogPoissonLISMean_le_sq {T : ℝ} (hT : 0 ≤ T) : homogPoissonLISMean T ≤ T ^ 2 := by
  let r : ℝ≥0 := Real.toNNReal (T ^ 2)
  have hr : (r : ℝ) = T ^ 2 := Real.coe_toNNReal (T ^ 2) (sq_nonneg T)
  have hrm : Real.toNNReal ((max T 0) ^ 2) = r := by simp [r, max_eq_left hT]
  let P := unitSquarePoissonLaw r
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let Λ := (r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀
  have hN := isPoissonRandomMeasure_unitSquarePoissonLaw r
  have hB₀ : MeasurableSet B₀ := measurableSet_Ico.prod measurableSet_Ico
  have hΛB₀ : Λ B₀ < ∞ := by
    rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top
  have hint_lis : Integrable (fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ 0 1 0 1 : ℝ)) P :=
    (memLp_measurePointLIS_of_isPoisson hN hΛB₀).integrable one_le_two
  have hint_cnt : Integrable (fun μ : Measure (ℝ × ℝ) ↦ (⌊(μ B₀).toNNReal⌋₊ : ℝ)) P :=
    (memLp_natFloor_of_isPoisson hN hB₀ hΛB₀).integrable one_le_two
  have hae : (fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ 0 1 0 1 : ℝ)) ≤ᵐ[P]
      fun μ ↦ (⌊(μ B₀).toNNReal⌋₊ : ℝ) := by
    filter_upwards [hN.ae_lt_top hB₀ hΛB₀] with μ hμ
    exact Nat.cast_le.mpr (measurePointLIS_le_natFloor hμ)
  have hLaw := hN.hasLaw_natFloor hB₀ hΛB₀
  have hΛ_nn : (Λ B₀).toNNReal = r := by
    have : Λ B₀ = (r : ℝ≥0∞) := by
      rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul, volume_unitSquareIco, mul_one]
    rw [this, ENNReal.toNNReal_coe]
  have hint_eq : ∫ μ, (⌊(μ B₀).toNNReal⌋₊ : ℝ) ∂P = (r : ℝ) := by
    have hc := hLaw.integral_comp (f := fun k : ℕ ↦ (k : ℝ))
      (measurable_from_top.aestronglyMeasurable)
    change ∫ μ, (⌊(μ B₀).toNNReal⌋₊ : ℝ) ∂P = ∫ k : ℕ, (k : ℝ) ∂poissonMeasure (Λ B₀).toNNReal
      at hc
    rw [hc, hΛ_nn, integral_natCast_poissonMeasure]
  calc homogPoissonLISMean T
      = ∫ μ, (measurePointLIS μ 0 1 0 1 : ℝ) ∂P := by rw [homogPoissonLISMean_def, hrm]
    _ ≤ ∫ μ, (⌊(μ B₀).toNNReal⌋₊ : ℝ) ∂P := integral_mono_ae hint_lis hint_cnt hae
    _ = (r : ℝ) := hint_eq
    _ = T ^ 2 := hr

private lemma map_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    (μ.restrict (f ⁻¹' S)).map f = (μ.map f).restrict S := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA),
    Measure.restrict_apply hA, Measure.map_apply hf (hA.inter hS), Set.preimage_inter]

private lemma map_volume_affine1D {x₀ sx : ℝ} (hsx : 0 < sx) :
    (volume : Measure ℝ).map (fun x ↦ x₀ + sx * x) = ENNReal.ofReal sx⁻¹ • volume := by
  have heq : (fun x : ℝ ↦ x₀ + sx * x) = (fun u : ℝ ↦ x₀ + u) ∘ (fun x : ℝ ↦ sx * x) := rfl
  rw [heq, ← Measure.map_map (measurable_const_add x₀) (measurable_const_mul sx),
    Real.map_volume_mul_left hsx.ne', abs_of_pos (inv_pos.mpr hsx),
    Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
    MeasureTheory.map_add_left_eq_self]

private lemma measurable_measurePointLIS_nat (a b c d : ℝ) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ a b c d) := by
  refine measurable_to_countable' fun k ↦ ?_
  have heq : (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ a b c d) ⁻¹' {k} =
      (fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ a b c d : ℝ)) ⁻¹' {(k : ℝ)} := by
    ext μ; simp
  rw [heq]
  exact (measurableSet_singleton (k : ℝ)).preimage (measurable_measurePointLIS a b c d)

/-- Positive affine rectangle law invariance: for any Poisson random measure `N` on `ℝ × ℝ` whose
intensity restricts to `ENNReal.ofReal r • volume|_{[a, b) × [c, d)}` (`a < b`, `c < d`, `0 ≤ r`),
`measurePointLIS (N ω) a b c d` has the same distribution as `measurePointLIS μ 0 1 0 1` under
`unitSquarePoissonLaw (Real.toNNReal (r * (b - a) * (d - c)))`. -/
theorem hasLaw_measurePointLIS_of_restrict_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d r : ℝ}
    (hab : a < b) (hcd : c < d) (hr : 0 ≤ r)
    (hΛ : Λ.restrict (Ico a b ×ˢ Ico c d) =
      ENNReal.ofReal r • (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d)) :
    HasLaw (fun ω ↦ measurePointLIS (N ω) a b c d)
      ((unitSquarePoissonLaw (Real.toNNReal (r * (b - a) * (d - c)))).map
        (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ 0 1 0 1)) P := by
  let B : Set (ℝ × ℝ) := Ico a b ×ˢ Ico c d
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have hB₀ : MeasurableSet B₀ := measurableSet_Ico.prod measurableSet_Ico
  let sx : ℝ := (b - a)⁻¹
  let sy : ℝ := (d - c)⁻¹
  have hsx : 0 < sx := inv_pos.mpr (sub_pos.mpr hab)
  have hsy : 0 < sy := inv_pos.mpr (sub_pos.mpr hcd)
  let x₀ : ℝ := -a * sx
  let y₀ : ℝ := -c * sy
  let ψ₁ : ℝ → ℝ := fun x ↦ x₀ + sx * x
  let ψ₂ : ℝ → ℝ := fun y ↦ y₀ + sy * y
  let ψ : ℝ × ℝ → ℝ × ℝ := Prod.map ψ₁ ψ₂
  have hψ₁ : Measurable ψ₁ := measurable_const.add (measurable_const.mul measurable_id)
  have hψ₂ : Measurable ψ₂ := measurable_const.add (measurable_const.mul measurable_id)
  have hψ : Measurable ψ := hψ₁.prodMap hψ₂
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hdc_ne : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  have hxa : x₀ + sx * a = 0 := by dsimp [x₀, sx]; ring
  have hxb : x₀ + sx * b = 1 := by dsimp [x₀, sx]; field_simp [hba_ne]; ring
  have hyc : y₀ + sy * c = 0 := by dsimp [y₀, sy]; ring
  have hyd : y₀ + sy * d = 1 := by dsimp [y₀, sy]; field_simp [hdc_ne]; ring
  have hpre : ψ ⁻¹' B₀ = B := by
    ext ⟨x, y⟩
    simp only [ψ, ψ₁, ψ₂, B, B₀, mem_preimage, Prod.map_apply, mem_prod, mem_Ico]
    have hx0 : 0 ≤ x₀ + sx * x ↔ a ≤ x := by
      rw [show x₀ + sx * x = (x - a) * sx by dsimp [x₀]; ring]
      exact ⟨fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_left h hsx),
        fun h ↦ mul_nonneg (sub_nonneg.mpr h) hsx.le⟩
    have hx1 : x₀ + sx * x < 1 ↔ x < b := by
      rw [← sub_lt_zero (a := x₀ + sx * x) (b := 1),
        show x₀ + sx * x - 1 = (x - b) * sx by dsimp [x₀, sx]; field_simp [hba_ne]; ring,
        ← sub_lt_zero (a := x) (b := b)]
      exact ⟨fun h ↦ neg_of_mul_neg_left h hsx.le, fun h ↦ mul_neg_of_neg_of_pos h hsx⟩
    have hy0 : 0 ≤ y₀ + sy * y ↔ c ≤ y := by
      rw [show y₀ + sy * y = (y - c) * sy by dsimp [y₀]; ring]
      exact ⟨fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_left h hsy),
        fun h ↦ mul_nonneg (sub_nonneg.mpr h) hsy.le⟩
    have hy1 : y₀ + sy * y < 1 ↔ y < d := by
      rw [← sub_lt_zero (a := y₀ + sy * y) (b := 1),
        show y₀ + sy * y - 1 = (y - d) * sy by dsimp [y₀, sy]; field_simp [hdc_ne]; ring,
        ← sub_lt_zero (a := y) (b := d)]
      exact ⟨fun h ↦ neg_of_mul_neg_left h hsy.le, fun h ↦ mul_neg_of_neg_of_pos h hsy⟩
    tauto
  let r₀ : ℝ≥0 := Real.toNNReal (r * (b - a) * (d - c))
  have hvol_map : ((volume : Measure (ℝ × ℝ)).restrict B).map ψ =
      ENNReal.ofReal ((b - a) * (d - c)) • (volume : Measure (ℝ × ℝ)).restrict B₀ := by
    rw [← hpre, map_restrict_preimage _ hψ hB₀, Measure.volume_eq_prod,
      ← Measure.map_prod_map _ _ hψ₁ hψ₂, map_volume_affine1D hsx, map_volume_affine1D hsy,
      show sx⁻¹ = b - a by simp [sx], show sy⁻¹ = d - c by simp [sy],
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), Measure.restrict_smul]
  have hΛ_map : (Λ.restrict B).map ψ = (r₀ : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀ := by
    rw [hΛ, Measure.map_smul _ hψ.aemeasurable, hvol_map, smul_smul, ← ENNReal.ofReal_mul hr,
      show r * ((b - a) * (d - c)) = r * (b - a) * (d - c) by ring,
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hab.le))
      (sub_nonneg.mpr hcd.le))]
  let N' : Ω → Measure (ℝ × ℝ) := fun ω ↦ ((N ω).restrict B).map ψ
  have hN' : IsPoissonRandomMeasure P N'
      ((r₀ : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀) := by
    simpa only [hΛ_map] using (hN.restrict hB).map hψ
  have := isFiniteMeasure_unitSquare r₀
  have hLawN' : HasLaw N' (unitSquarePoissonLaw r₀) P := by
    simpa only [Measure.restrict_univ, unitSquarePoissonLaw_def] using
      hasLaw_restrict_finitePoissonLawOf hN' MeasurableSet.univ (measure_lt_top _ _)
  have heq_lis : (fun ω ↦ measurePointLIS (N ω) a b c d) =
      (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ 0 1 0 1) ∘ N' := by
    funext ω
    change _ = measurePointLIS (((N ω).restrict B).map ψ) 0 1 0 1
    have haff := measurePointLIS_map_affine ((N ω).restrict B) a b c d (x₀ := x₀) (y₀ := y₀)
      hsx hsy
    rw [hxa, hxb, hyc, hyd] at haff
    change measurePointLIS (((N ω).restrict B).map ψ) 0 1 0 1 =
      measurePointLIS ((N ω).restrict B) a b c d at haff
    rw [haff, measurePointLIS_restrict_box]
  rw [heq_lis]
  exact HasLaw.comp ⟨(measurable_measurePointLIS_nat 0 1 0 1).aemeasurable, rfl⟩ hLawN'

/-- Exact rectangle expectation identity: if `N` is a Poisson random measure whose intensity
restricts to `ENNReal.ofReal r • volume|_{[a, b) × [c, d)}` (`a < b`, `c < d`, `0 ≤ r`), then
`E[measurePointLIS (N ω) a b c d] = homogPoissonLISMean (√(r * (b - a) * (d - c)))`. -/
theorem integral_measurePointLIS_eq_homog {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d r : ℝ}
    (hab : a < b) (hcd : c < d) (hr : 0 ≤ r)
    (hΛ : Λ.restrict (Ico a b ×ˢ Ico c d) =
      ENNReal.ofReal r • (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d)) :
    ∫ ω, (measurePointLIS (N ω) a b c d : ℝ) ∂P =
      homogPoissonLISMean (Real.sqrt (r * (b - a) * (d - c))) := by
  let r₀ : ℝ≥0 := Real.toNNReal (r * (b - a) * (d - c))
  have hLaw := hasLaw_measurePointLIS_of_restrict_eq hN hab hcd hr hΛ
  have hT_nonneg : 0 ≤ Real.sqrt (r * (b - a) * (d - c)) := Real.sqrt_nonneg _
  have harea : 0 ≤ r * (b - a) * (d - c) :=
    mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hab.le)) (sub_nonneg.mpr hcd.le)
  have hr₀ : Real.toNNReal ((max (Real.sqrt (r * (b - a) * (d - c))) 0) ^ 2) = r₀ := by
    rw [max_eq_left hT_nonneg, Real.sq_sqrt harea]
  have h1 := hLaw.integral_comp (f := (Nat.cast : ℕ → ℝ)) measurable_from_top.aestronglyMeasurable
  have h2 := MeasureTheory.integral_map
    (measurable_measurePointLIS_nat 0 1 0 1).aemeasurable measurable_from_top.aestronglyMeasurable
    (μ := unitSquarePoissonLaw r₀) (f := (Nat.cast : ℕ → ℝ))
  rw [homogPoissonLISMean_def, hr₀]
  change ∫ ω, ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ measurePointLIS (N ω) a b c d) ω ∂P = _ at h1
  change ∫ k : ℕ, (k : ℝ) ∂((unitSquarePoissonLaw r₀).map
      (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ 0 1 0 1)) =
    ∫ μ, (measurePointLIS μ 0 1 0 1 : ℝ) ∂unitSquarePoissonLaw r₀ at h2
  exact h1.trans h2

/-- Rectangle Efron–Stein variance bound in terms of `homogPoissonLISMean`. -/
theorem variance_measurePointLIS_le_homog {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d r : ℝ}
    (hab : a < b) (hcd : c < d) (hr : 0 ≤ r)
    (hΛ : Λ.restrict (Ico a b ×ˢ Ico c d) =
      ENNReal.ofReal r • (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d)) :
    variance (fun ω ↦ (measurePointLIS (N ω) a b c d : ℝ)) P ≤
      homogPoissonLISMean (Real.sqrt (r * (b - a) * (d - c))) := by
  let B := Ico a b ×ˢ Ico c d
  have hΛB : Λ B < ∞ := by
    have : Λ B = ENNReal.ofReal r * volume B := by
      rw [← Measure.restrict_apply_self, hΛ, smul_apply, Measure.restrict_apply_self, smul_eq_mul]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact (variance_measurePointLIS_le_of_isPoisson hN hΛB).trans_eq
    (integral_measurePointLIS_eq_homog hN hab hcd hr hΛ)

/-- Monotonicity `homogPoissonLISMean s ≤ homogPoissonLISMean t` for `s ≤ t` via Poisson
acceptance coupling (`Acceptance.exists_monotone_coupling`). -/
theorem homogPoissonLISMean_mono {s t : ℝ} (hst : s ≤ t) :
    homogPoissonLISMean s ≤ homogPoissonLISMean t := by
  let r₁ : ℝ≥0 := Real.toNNReal ((max s 0) ^ 2)
  let r₂ : ℝ≥0 := Real.toNNReal ((max t 0) ^ 2)
  have hle_max : max s 0 ≤ max t 0 := max_le_max hst le_rfl
  have hle_sq : (max s 0) ^ 2 ≤ (max t 0) ^ 2 :=
    sq_le_sq' (by linarith [le_max_right s 0, le_max_right t 0]) hle_max
  have hr : r₁ ≤ r₂ := Real.toNNReal_mono hle_sq
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hB₀ : MeasurableSet B₀ := measurableSet_Ico.prod measurableSet_Ico
  let Λ₀ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict B₀
  have hΛ₀_fin : IsFiniteMeasure Λ₀ := ⟨by
    rw [Measure.restrict_apply_univ, volume_unitSquareIco]; exact ENNReal.one_lt_top⟩
  let Λprod : Measure ((ℝ × ℝ) × ℝ≥0) := Λ₀.prod nnvolume
  have hM : IsPoissonRandomMeasure Λprod.poissonLaw id Λprod :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Λprod.laplaceFunctional_poissonLaw hf
  obtain ⟨N₁, N₂, hN₁, hN₂, hle⟩ := hM.exists_monotone_coupling
    (f := fun _ : ℝ × ℝ ↦ (r₁ : ℝ≥0∞)) (g := fun _ : ℝ × ℝ ↦ (r₂ : ℝ≥0∞))
    measurable_const measurable_const (fun _ ↦ ENNReal.coe_le_coe.mpr hr)
  rw [MeasureTheory.withDensity_const] at hN₁ hN₂
  have hLaw₁ := hasLaw_restrict_finitePoissonLawOf hN₁ MeasurableSet.univ (by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top)
  have hLaw₂ := hasLaw_restrict_finitePoissonLawOf hN₂ MeasurableSet.univ (by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top)
  simp only [Measure.restrict_univ] at hLaw₁ hLaw₂
  have heq₁ : ∫ ω, (measurePointLIS (N₁ ω) 0 1 0 1 : ℝ) ∂Λprod.poissonLaw =
      homogPoissonLISMean s := by
    have hc := hLaw₁.integral_comp (f := fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ 0 1 0 1 : ℝ))
      (measurable_measurePointLIS 0 1 0 1).aestronglyMeasurable
    dsimp only [Function.comp_apply, r₁, Λ₀, B₀] at hc
    rw [homogPoissonLISMean_def, unitSquarePoissonLaw_def]
    exact hc
  have heq₂ : ∫ ω, (measurePointLIS (N₂ ω) 0 1 0 1 : ℝ) ∂Λprod.poissonLaw =
      homogPoissonLISMean t := by
    have hc := hLaw₂.integral_comp (f := fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ 0 1 0 1 : ℝ))
      (measurable_measurePointLIS 0 1 0 1).aestronglyMeasurable
    dsimp only [Function.comp_apply, r₂, Λ₀, B₀] at hc
    rw [homogPoissonLISMean_def, unitSquarePoissonLaw_def]
    exact hc
  have hΛ₁B₀ : ((r₁ : ℝ≥0∞) • Λ₀) B₀ < ∞ := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top
  have hΛ₂B₀ : ((r₂ : ℝ≥0∞) • Λ₀) B₀ < ∞ := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top
  rw [← heq₁, ← heq₂]
  refine integral_mono_ae
    ((memLp_measurePointLIS_of_isPoisson hN₁ hΛ₁B₀).integrable one_le_two)
    ((memLp_measurePointLIS_of_isPoisson hN₂ hΛ₂B₀).integrable one_le_two) ?_
  filter_upwards [hN₂.ae_lt_top hB₀ hΛ₂B₀] with ω hlt
  exact Nat.cast_le.mpr (measurePointLIS_mono (hle ω) hlt)

end HomogLawAndScaling

/-! ### Bernoulli Grid Coupling, Burke Upper Bound, and Superadditivity -/

section UpperBoundAndSuperadditivity

/-- Congruence of `boxGridLIS` for site weights agreeing on `[i₀, m) × [j₀, n)`. -/
theorem boxGridLIS_congr_weights {W₁ W₂ : ℕ → ℕ → ℕ} {i₀ m j₀ n : ℕ}
    (h : ∀ i ∈ Finset.Ico i₀ m, ∀ j ∈ Finset.Ico j₀ n, W₁ i j = W₂ i j) :
    boxGridLIS W₁ i₀ m j₀ n = boxGridLIS W₂ i₀ m j₀ n := by
  rw [boxGridLIS_eq_sup_chain, boxGridLIS_eq_sup_chain]
  refine Finset.sup_congr rfl fun S hS ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_product.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hq)
  exact h q.1 hq'.1 q.2 hq'.2

/-- Cell non-emptiness probability `P(N A ≥ 1) = 1 - exp(-(Λ A).toReal)` for a Poisson random
measure `N` on a finite-intensity measurable set `A`. -/
theorem measureReal_ge_one_of_isPoisson {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hΛA : Λ A < ∞) :
    P.real {ω | 1 ≤ N ω A} = 1 - Real.exp (-(Λ A).toReal) := by
  have := hN.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, (1 ≤ N ω A ↔ ⌊(N ω A).toNNReal⌋₊ ≠ 0) := by
    filter_upwards [hN.ae_natCast_natFloor_eq hA hΛA] with ω hω
    conv_lhs => rw [← hω]
    exact ⟨fun h h0 ↦ by simp [h0] at h,
      fun h0 ↦ by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)⟩
  have hcongr : P.real {ω | 1 ≤ N ω A} = P.real {ω | ⌊(N ω A).toNNReal⌋₊ ≠ 0} :=
    measureReal_congr (Filter.eventuallyEqSet_iff.mpr hae)
  have hLaw := hN.hasLaw_natFloor hA hΛA
  have hmeas_fl : Measurable (fun ω ↦ ⌊(N ω A).toNNReal⌋₊) :=
    Nat.measurable_floor.comp ((Measure.measurable_coe hA).comp hN.measurable).ennreal_toNNReal
  have hmap_ne : P.real {ω | ⌊(N ω A).toNNReal⌋₊ ≠ 0} =
      (poissonMeasure (Λ A).toNNReal).real {k : ℕ | k ≠ 0} := by
    have hne : MeasurableSet {k : ℕ | k ≠ 0} := (MeasurableSet.singleton 0).compl
    rw [← hLaw.map_eq, Measure.real, Measure.real, Measure.map_apply hmeas_fl hne]
    rfl
  have hcompl : (poissonMeasure (Λ A).toNNReal).real {k : ℕ | k ≠ 0} =
      1 - (poissonMeasure (Λ A).toNNReal).real {0} := by
    rw [show {k : ℕ | k ≠ 0} = ({0} : Set ℕ)ᶜ by ext k; simp,
      measureReal_compl (MeasurableSet.singleton 0), probReal_univ]
  rw [hcongr, hmap_ne, hcompl, poissonMeasure_real_singleton_zero,
    ← ENNReal.coe_toReal, ENNReal.coe_toNNReal hΛA.ne]

/-- Characterization of `HasLaw Z (bernoulliMeasure true false q) P` via `P(Z = true) = q`. -/
theorem hasLaw_bool_of_measureReal_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Bool} (hZ : Measurable Z) {q : unitInterval}
    (hq : P.real {ω | Z ω = true} = (q : ℝ)) :
    HasLaw Z (bernoulliMeasure true false q) P := by
  refine ⟨hZ.aemeasurable, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro b
  have hreal : (P.map Z).real {b} = (bernoulliMeasure true false q).real {b} := by
    rw [Measure.real, Measure.map_apply hZ (MeasurableSet.singleton b), ← Measure.real]
    cases b
    · have hcompl : Z ⁻¹' {false} = (Z ⁻¹' {true})ᶜ := by ext ω; cases Z ω <;> simp
      rw [hcompl, measureReal_compl (hZ (MeasurableSet.singleton true))]
      have h1 : Z ⁻¹' {true} = {ω | Z ω = true} := rfl
      rw [h1, hq]
      simp
    · change P.real {ω | Z ω = true} = _
      rw [hq]
      simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Z) {b}),
    ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliMeasure true false q) {b}),
    ← Measure.real, ← Measure.real, hreal]

private lemma unitSquare_cell_measure (r : ℝ≥0) (N : ℕ) (hN : 1 ≤ N) {i j : ℕ}
    (hi : i < N) (hj : j < N) :
    ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1))
        (planarGridCell 0 1 0 1 N N i j) =
      ENNReal.ofReal ((r : ℝ) / (N : ℝ) ^ 2) := by
  have hsub := planarGridCell_subset (a := (0 : ℝ)) (b := 1) (c := 0) (d := 1) hi hj
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico),
    inter_eq_left.mpr hsub, planarGridCell_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdx : 0 + ((i : ℝ) + 1) * (1 - 0) / N - (0 + (i : ℝ) * (1 - 0) / N) = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']; ring
  have hdy : 0 + ((j : ℝ) + 1) * (1 - 0) / N - (0 + (j : ℝ) * (1 - 0) / N) = (N : ℝ)⁻¹ := by
    field_simp [hNpos.ne']; ring
  rw [hdx, hdy, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  field_simp [hNpos.ne']

private lemma integral_rectGridLIS_unitSquare_le_two_mul {T : ℝ} (hT : 0 < T) {m : ℕ}
    (hm : T ≤ ((2 ^ m : ℕ) : ℝ)) :
    ∫ μ, (rectGridLIS μ 0 1 0 1 (2 ^ m) (2 ^ m) : ℝ)
        ∂(unitSquarePoissonLaw (Real.toNNReal (T ^ 2))) ≤ 2 * T := by
  let N : ℕ := 2 ^ m
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let r : ℝ≥0 := Real.toNNReal (T ^ 2)
  have hr : (r : ℝ) = T ^ 2 := Real.coe_toNNReal (T ^ 2) (sq_nonneg T)
  let P := unitSquarePoissonLaw r
  have hN_prm := isPoissonRandomMeasure_unitSquarePoissonLaw r
  let δv : ℝ := T / N
  have hδ0 : 0 ≤ δv := div_nonneg hT.le hNpos.le
  have hδ1 : δv ≤ 1 := (div_le_one hNpos).mpr hm
  have hδpos : 0 < δv := div_pos hT hNpos
  let δ : unitInterval := ⟨δv, hδ0, hδ1⟩
  let pv : ℝ := 1 - Real.exp (-δv ^ 2)
  have hp0 : 0 ≤ pv := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δv)))
  have hp_le : pv ≤ δv ^ 2 := by
    have h := Real.add_one_le_exp (-δv ^ 2)
    linarith
  have hp1 : pv ≤ 1 := hp_le.trans ((sq_le_one_iff₀ hδ0).mpr hδ1)
  let p_I : unitInterval := ⟨pv, hp0, hp1⟩
  let qv : ℝ := pv / δv ^ 2
  have hq0 : 0 ≤ qv := div_nonneg hp0 (sq_nonneg δv)
  have hq1 : qv ≤ 1 := (div_le_one (sq_pos_of_pos hδpos)).mpr hp_le
  let q_I : unitInterval := ⟨qv, hq0, hq1⟩
  let Z : Fin N → Fin N → Measure (ℝ × ℝ) → Bool := fun i j μ ↦
    if 1 ≤ μ (planarGridCell 0 1 0 1 N N i.val j.val) then true else false
  have hZ_meas : ∀ i j, Measurable (Z i j) := fun i j ↦
    Measurable.ite (measurableSet_Ici.preimage (Measure.measurable_coe
      (measurableSet_planarGridCell 0 1 0 1 N N i.val j.val))) measurable_const measurable_const
  have hZ_law : ∀ i j, HasLaw (Z i j) (bernoulliMeasure true false p_I) P := fun i j ↦ by
    refine hasLaw_bool_of_measureReal_true (hZ_meas i j) ?_
    have heq_set : {μ : Measure (ℝ × ℝ) | Z i j μ = true} =
        {μ : Measure (ℝ × ℝ) | 1 ≤ μ (planarGridCell 0 1 0 1 N N i.val j.val)} := by
      ext μ; simp [Z]
    have hcell := unitSquare_cell_measure r N hN1 i.isLt j.isLt
    have hΛ_lt : ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict
        (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) (planarGridCell 0 1 0 1 N N i.val j.val) < ∞ := by
      rw [hcell]; exact ENNReal.ofReal_lt_top
    rw [heq_set]
    change P.real {μ : Measure (ℝ × ℝ) |
      1 ≤ id μ (planarGridCell 0 1 0 1 N N i.val j.val)} = (p_I : ℝ)
    rw [measureReal_ge_one_of_isPoisson hN_prm
      (measurableSet_planarGridCell 0 1 0 1 N N i.val j.val) hΛ_lt, hcell,
      ENNReal.toReal_ofReal (by positivity), hr]
    change 1 - Real.exp (-(T ^ 2 / (N : ℝ) ^ 2)) = pv
    dsimp [pv, δv]
    rw [div_pow]
  have hZ_ind : iIndepFun (fun p : Fin N × Fin N ↦ Z p.1 p.2) P := by
    have hEv := hN_prm.iIndepFun_eval
      (fun p : Fin N × Fin N ↦ measurableSet_planarGridCell 0 1 0 1 N N p.1.val p.2.val)
      (pairwise_disjoint_planarGridCell 0 1 0 1 N N)
    exact hEv.comp (fun _ ↦ fun t : ℝ≥0∞ ↦ if 1 ≤ t then true else false)
      (fun _ ↦ measurable_const.ite measurableSet_Ici measurable_const)
  have hZ_pi := hZ_ind.hasLaw_pi (fun p : Fin N × Fin N ↦ hZ_law p.1 p.2)
  let α := burkeEdgeProb (unitInterval.toNNReal δ)
  let pw := burkeWeightProb δ
  let ι := Fin N ⊕ Fin N ⊕ (Fin N × Fin N)
  let μι : ι → Measure (Bool × Bool) := Sum.elim
    (fun _ ↦ (bernoulliMeasure true false α).prod (bernoulliMeasure true false 0))
    (Sum.elim
      (fun _ ↦ (bernoulliMeasure true false α).prod (bernoulliMeasure true false 0))
      (fun _ ↦ (bernoulliMeasure true false q_I).prod (bernoulliMeasure true false pw)))
  have : ∀ s : ι, IsProbabilityMeasure (μι s) := fun s ↦ by
    rcases s with i | j | ⟨i, j⟩ <;> dsimp [μι] <;> infer_instance
  let P' : Measure (ι → Bool × Bool) := Measure.pi μι
  let A0 : Fin N → (ι → Bool × Bool) → Bool := fun i ω ↦ (ω (.inl i)).1
  let B0 : Fin N → (ι → Bool × Bool) → Bool := fun j ω ↦ (ω (.inr (.inl j))).1
  let W : Fin N → Fin N → (ι → Bool × Bool) → Bool := fun i j ω ↦ (ω (.inr (.inr (i, j)))).2
  let Wp : Fin N → Fin N → (ι → Bool × Bool) → Bool :=
    fun i j ω ↦ (ω (.inr (.inr (i, j)))).1 && (ω (.inr (.inr (i, j)))).2
  have hInd_pi : iIndepFun (fun s (ω : ι → Bool × Bool) ↦ ω s) P' :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hA0_law : ∀ i, HasLaw (A0 i) (bernoulliMeasure true false α) P' := fun i ↦ by
    have hmp := (measurePreserving_fst (μ := bernoulliMeasure true false α)
      (ν := bernoulliMeasure true false 0)).comp (measurePreserving_eval μι (.inl i))
    exact hmp.hasLaw
  have hB0_law : ∀ j, HasLaw (B0 j) (bernoulliMeasure true false α) P' := fun j ↦ by
    have hmp := (measurePreserving_fst (μ := bernoulliMeasure true false α)
      (ν := bernoulliMeasure true false 0)).comp (measurePreserving_eval μι (.inr (.inl j)))
    exact hmp.hasLaw
  have hW_law : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false pw) P' := fun i j ↦ by
    have hmp := (measurePreserving_snd (μ := bernoulliMeasure true false q_I)
      (ν := bernoulliMeasure true false pw)).comp
      (measurePreserving_eval μι (.inr (.inr (i, j))))
    exact hmp.hasLaw
  have hWp_law : ∀ i j, HasLaw (Wp i j) (bernoulliMeasure true false p_I) P' := fun i j ↦ by
    refine hasLaw_bool_of_measureReal_true (measurable_of_finite _) ?_
    have hmp := measurePreserving_eval μι (.inr (.inr (i, j)))
    have hset : {ω : ι → Bool × Bool | Wp i j ω = true} =
        (fun ω ↦ ω (.inr (.inr (i, j)))) ⁻¹' {(true, true)} := by
      ext ω; simp [Wp, Prod.ext_iff]
    rw [hset, MeasurePreserving.measureReal_preimage hmp
      (MeasurableSet.singleton _).nullMeasurableSet]
    dsimp [μι]
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    simp [q_I, pw, p_I, qv, δ, δv, hδpos.ne']
  have hWp_ind : iIndepFun (fun p : Fin N × Fin N ↦ Wp p.1 p.2) P' := by
    have hinj : Function.Injective (fun p : Fin N × Fin N ↦ (.inr (.inr p) : ι)) :=
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    exact (hInd_pi.precomp hinj).comp (fun _ p ↦ p.1 && p.2) (fun _ ↦ measurable_of_finite _)
  have hWp_pi := hWp_ind.hasLaw_pi (fun p : Fin N × Fin N ↦ hWp_law p.1 p.2)
  have hABW_ind : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin N × Fin N ↦ W q.1 q.2))) P' := by
    let g : ∀ s : ι, Bool × Bool → Bool :=
      Sum.elim (fun _ p ↦ p.1) (Sum.elim (fun _ p ↦ p.1) (fun _ p ↦ p.2))
    convert hInd_pi.comp g (fun _ ↦ measurable_of_finite _) using 1
    funext s ω
    rcases s with i | j | ⟨i, j⟩ <;> rfl
  let f : (Fin N × Fin N → Bool) → ℝ := fun X ↦
    (boxGridLIS (fun i j ↦ if h : i < N ∧ j < N then (X (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0)
      0 N 0 N : ℝ)
  have hf_meas : Measurable f := measurable_boxGridLIS_bool N N
  have hrect_eq : ∫ μ, (rectGridLIS μ 0 1 0 1 N N : ℝ) ∂P =
      ∫ X, f X ∂(Measure.pi fun _ : Fin N × Fin N ↦ bernoulliMeasure true false p_I) := by
    have hcomp : (fun μ : Measure (ℝ × ℝ) ↦ (rectGridLIS μ 0 1 0 1 N N : ℝ)) =
        f ∘ (fun μ (p : Fin N × Fin N) ↦ Z p.1 p.2 μ) := by
      funext μ
      simp only [Function.comp_apply, f, rectGridLIS_def, Nat.cast_inj]
      refine boxGridLIS_congr_weights fun i hi j hj ↦ ?_
      have hiN : i < N := (Finset.mem_Ico.mp hi).2
      have hjN : j < N := (Finset.mem_Ico.mp hj).2
      simp only [hiN, hjN, and_self, ↓reduceDIte, Z]
      split_ifs <;> rfl
    rw [hcomp]
    exact hZ_pi.integral_comp hf_meas.aestronglyMeasurable
  have hWp_eq : ∫ ω, f (fun p ↦ Wp p.1 p.2 ω) ∂P' =
      ∫ X, f X ∂(Measure.pi fun _ : Fin N × Fin N ↦ bernoulliMeasure true false p_I) :=
    hWp_pi.integral_comp hf_meas.aestronglyMeasurable
  have hle_pt : ∀ ω : ι → Bool × Bool,
      f (fun p ↦ Wp p.1 p.2 ω) ≤
        (statGridAux
          (fun i ↦ if h : i < N then A0 ⟨i, h⟩ ω else false)
          (fun j ↦ if h : j < N then B0 ⟨j, h⟩ ω else false)
          (fun i j ↦ if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) N N : ℝ) := by
    intro ω
    dsimp only [f]
    exact_mod_cast
      ((boxGridLIS_mono_weights (fun i j ↦ by
        split_ifs with h
        · exact (by decide : ∀ a b : Bool, (a && b).toNat ≤ b.toNat) _ _
        · exact le_rfl) 0 N 0 N).trans
      (boxGridLIS_le_statGridAux
        (fun i ↦ if h : i < N then A0 ⟨i, h⟩ ω else false)
        (fun j ↦ if h : j < N then B0 ⟨j, h⟩ ω else false)
        (fun i j ↦ if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) N N))
  have hstat_eq := integral_statGridAux_burke_eq N δ A0 B0 W hA0_law hB0_law hW_law hABW_ind
  have hburke_le : 2 * (N : ℝ) * (δ : ℝ) / (1 + (δ : ℝ)) ≤ 2 * T := by
    have hmul : (N : ℝ) * (δ : ℝ) = T := by
      change (N : ℝ) * (T / N) = T; field_simp [hNpos.ne']
    rw [mul_assoc, hmul]
    exact div_le_self (by positivity) (by linarith [unitInterval.nonneg δ])
  calc ∫ μ, (rectGridLIS μ 0 1 0 1 N N : ℝ) ∂P
      = ∫ ω, f (fun p ↦ Wp p.1 p.2 ω) ∂P' := hrect_eq.trans hWp_eq.symm
    _ ≤ ∫ ω, (statGridAux
          (fun i ↦ if h : i < N then A0 ⟨i, h⟩ ω else false)
          (fun j ↦ if h : j < N then B0 ⟨j, h⟩ ω else false)
          (fun i j ↦ if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) N N : ℝ) ∂P' :=
        integral_mono (hWp_pi.integrable_comp (Integrable.of_finite (f := f)))
          Integrable.of_finite hle_pt
    _ = 2 * (N : ℝ) * (δ : ℝ) / (1 + (δ : ℝ)) := hstat_eq
    _ ≤ 2 * T := hburke_le

/-- Burke upper bound: for every `T ≥ 0`, `homogPoissonLISMean T ≤ 2 * T`. -/
theorem homogPoissonLISMean_le_two_mul {T : ℝ} (hT : 0 ≤ T) : homogPoissonLISMean T ≤ 2 * T := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp
  let r : ℝ≥0 := Real.toNNReal (T ^ 2)
  have hrm : Real.toNNReal ((max T 0) ^ 2) = r := by simp [r, max_eq_left hTpos.le]
  let P := unitSquarePoissonLaw r
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hΛB₀ : ((r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀) B₀ < ∞ := by
    rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top
  have htend := integral_rectGridLIS_tendsto_of_isPoisson
    (isPoissonRandomMeasure_unitSquarePoissonLaw r) hΛB₀
  have hev : ∀ᶠ m : ℕ in atTop,
      ∫ μ, (rectGridLIS μ 0 1 0 1 (2 ^ m) (2 ^ m) : ℝ) ∂P ≤ 2 * T := by
    refine Filter.eventually_atTop.mpr ⟨⌈T⌉₊, fun m hm ↦ ?_⟩
    have hT_le : T ≤ ((2 ^ m : ℕ) : ℝ) := by
      calc T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
        _ ≤ (m : ℝ) := Nat.cast_le.mpr hm
        _ ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    exact integral_rectGridLIS_unitSquare_le_two_mul hTpos hT_le
  rw [homogPoissonLISMean_def, hrm]
  exact le_of_tendsto htend hev

/-- Superadditivity of `homogPoissonLISMean`: for `0 ≤ s` and `0 ≤ t`,
`homogPoissonLISMean s + homogPoissonLISMean t ≤ homogPoissonLISMean (s + t)`. -/
theorem homogPoissonLISMean_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    homogPoissonLISMean s + homogPoissonLISMean t ≤ homogPoissonLISMean (s + t) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hst : 0 < s + t := add_pos hs_pos ht_pos
  let r : ℝ≥0 := Real.toNNReal ((s + t) ^ 2)
  have hr : (r : ℝ) = (s + t) ^ 2 := Real.coe_toNNReal ((s + t) ^ 2) (sq_nonneg _)
  have hrm : Real.toNNReal ((max (s + t) 0) ^ 2) = r := by simp [r, max_eq_left hst.le]
  let P := unitSquarePoissonLaw r
  let B₀ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  let Λ := (r : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict B₀
  have : IsFiniteMeasure Λ := isFiniteMeasure_unitSquare r
  have hN := isPoissonRandomMeasure_unitSquarePoissonLaw r
  have hB₀ : MeasurableSet B₀ := measurableSet_Ico.prod measurableSet_Ico
  have hΛB₀ : Λ B₀ < ∞ := by
    rw [smul_apply, Measure.restrict_apply_self, smul_eq_mul, volume_unitSquareIco, mul_one]
    exact ENNReal.coe_lt_top
  let u : ℝ := s / (s + t)
  have hu0 : 0 < u := div_pos hs_pos hst
  have hu1 : u < 1 := (div_lt_one hst).mpr (by linarith)
  let B₁ : Set (ℝ × ℝ) := Ico 0 u ×ˢ Ico 0 u
  let B₂ : Set (ℝ × ℝ) := Ico u 1 ×ˢ Ico u 1
  have hB₁_sub : B₁ ⊆ B₀ := prod_mono (Ico_subset_Ico_right hu1.le) (Ico_subset_Ico_right hu1.le)
  have hB₂_sub : B₂ ⊆ B₀ := prod_mono (Ico_subset_Ico_left hu0.le) (Ico_subset_Ico_left hu0.le)
  have hmeas_sup : MeasurableSet {μ : Measure (ℝ × ℝ) |
      measurePointLIS μ 0 u 0 u + measurePointLIS μ u 1 u 1 ≤ measurePointLIS μ 0 1 0 1} := by
    let φ : Measure (ℝ × ℝ) → ℝ := fun μ ↦
      (measurePointLIS μ 0 u 0 u : ℝ) + (measurePointLIS μ u 1 u 1 : ℝ) -
        (measurePointLIS μ 0 1 0 1 : ℝ)
    have hφ : Measurable φ :=
      ((measurable_measurePointLIS 0 u 0 u).add (measurable_measurePointLIS u 1 u 1)).sub
        (measurable_measurePointLIS 0 1 0 1)
    have heq : {μ : Measure (ℝ × ℝ) |
        measurePointLIS μ 0 u 0 u + measurePointLIS μ u 1 u 1 ≤ measurePointLIS μ 0 1 0 1} =
        φ ⁻¹' Iic 0 := by
      ext μ
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos, φ]
      norm_cast
    rw [heq]
    exact measurableSet_Iic.preimage hφ
  have hae : ∀ᵐ μ ∂P,
      (measurePointLIS μ 0 u 0 u : ℝ) + (measurePointLIS μ u 1 u 1 : ℝ) ≤
        (measurePointLIS μ 0 1 0 1 : ℝ) := by
    have h := ae_of_forall_sum_dirac_finitePoissonLawOf Λ hmeas_sup fun n x ↦
      measurePointLIS_add_le_of_sum_dirac Finset.univ x hB₁_sub hB₂_sub le_rfl le_rfl
    refine h.mono fun μ hμ ↦ ?_
    exact_mod_cast hμ
  have hΛ_B₁ : Λ.restrict B₁ =
      ENNReal.ofReal (r : ℝ) • (volume : Measure (ℝ × ℝ)).restrict B₁ := by
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hB₁_sub,
      ENNReal.ofReal_coe_nnreal]
  have hΛ_B₂ : Λ.restrict B₂ =
      ENNReal.ofReal (r : ℝ) • (volume : Measure (ℝ × ℝ)).restrict B₂ := by
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hB₂_sub,
      ENNReal.ofReal_coe_nnreal]
  have hE₁ : ∫ μ, (measurePointLIS μ 0 u 0 u : ℝ) ∂P = homogPoissonLISMean s := by
    have h1 := integral_measurePointLIS_eq_homog hN hu0 hu0 r.coe_nonneg hΛ_B₁
    dsimp only [id_eq] at h1
    rw [h1]
    have heq : (r : ℝ) * (u - 0) * (u - 0) = s ^ 2 := by
      rw [hr]; dsimp [u]; field_simp [hst.ne']; ring
    rw [heq, Real.sqrt_sq hs_pos.le]
  have hE₂ : ∫ μ, (measurePointLIS μ u 1 u 1 : ℝ) ∂P = homogPoissonLISMean t := by
    have h1 := integral_measurePointLIS_eq_homog hN hu1 hu1 r.coe_nonneg hΛ_B₂
    dsimp only [id_eq] at h1
    rw [h1]
    have heq : (r : ℝ) * (1 - u) * (1 - u) = t ^ 2 := by
      rw [hr]; dsimp [u]; field_simp [hst.ne']; ring
    rw [heq, Real.sqrt_sq ht_pos.le]
  have hΛB₁_lt : Λ B₁ < ∞ := lt_of_le_of_lt (measure_mono hB₁_sub) hΛB₀
  have hΛB₂_lt : Λ B₂ < ∞ := lt_of_le_of_lt (measure_mono hB₂_sub) hΛB₀
  have hint₁ : Integrable (fun μ ↦ (measurePointLIS μ 0 u 0 u : ℝ)) P :=
    (memLp_measurePointLIS_of_isPoisson hN hΛB₁_lt).integrable one_le_two
  have hint₂ : Integrable (fun μ ↦ (measurePointLIS μ u 1 u 1 : ℝ)) P :=
    (memLp_measurePointLIS_of_isPoisson hN hΛB₂_lt).integrable one_le_two
  have hint₀ : Integrable (fun μ ↦ (measurePointLIS μ 0 1 0 1 : ℝ)) P :=
    (memLp_measurePointLIS_of_isPoisson hN hΛB₀).integrable one_le_two
  calc homogPoissonLISMean s + homogPoissonLISMean t
      = ∫ μ, (measurePointLIS μ 0 u 0 u : ℝ) ∂P + ∫ μ, (measurePointLIS μ u 1 u 1 : ℝ) ∂P := by
          rw [hE₁, hE₂]
    _ = ∫ μ, ((measurePointLIS μ 0 u 0 u : ℝ) + (measurePointLIS μ u 1 u 1 : ℝ)) ∂P :=
          (integral_add hint₁ hint₂).symm
    _ ≤ ∫ μ, (measurePointLIS μ 0 1 0 1 : ℝ) ∂P :=
          integral_mono_ae (hint₁.add hint₂) hint₀ hae
    _ = homogPoissonLISMean (s + t) := by rw [homogPoissonLISMean_def, hrm]

end UpperBoundAndSuperadditivity

end ProbabilityTheory
