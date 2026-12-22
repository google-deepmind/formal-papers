module

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hardy–Littlewood–Pólya Comparison and Homogeneity of Quasi-Arithmetic Means

This module establishes the perspective-function strict convexity/concavity equivalences, the
Hardy–Littlewood–Pólya harmonic-mean comparison theorem for quasi-arithmetic means, and the
classification of positively homogeneous quasi-arithmetic means on `(0, ∞)` as power means:

1. **Perspective Strict Convexity and Concavity**: `MeasureTheory.strictConvexOn_perspective_iff`
   and `MeasureTheory.strictConcaveOn_perspective_iff` prove that `f : ℝ → ℝ` is strictly convex
   (respectively, strictly concave) on `(0, ∞)` if and only if its 1D perspective `t ↦ t * f t⁻¹`
   is strictly convex (respectively, strictly concave) on `(0, ∞)`.
2. **Hardy–Littlewood–Pólya Harmonic-Mean Comparison**: for a continuous, strictly monotone (or
   strictly antitone) generator `g` on a nondegenerate convex interval `I ⊆ (0, ∞)` and
   `J := Inv.inv '' I`:
   - `MeasureTheory.quasiArithmeticMeanOn_ge_harmonic_iff`: universal domination
     `powerMean μ (-1) f ≤ quasiArithmeticMeanOn g I f μ` holds across all nonzero finite
     measure spaces if and only if `u ↦ g u⁻¹` is convex on `J` (when `g` is strictly
     increasing) or concave on `J` (when `g` is strictly decreasing).
   - `MeasureTheory.quasiArithmeticMeanOn_ge_harmonic_and_eq_iff` and
     `MeasureTheory.quasiArithmeticMean_ge_harmonic_and_eq_iff`: universal domination together with
     the `μ`-a.e. constancy equality criterion holds if and only if `u ↦ g u⁻¹` is strictly convex
     on `J` (when `g` is strictly increasing) or strictly concave on `J` (when `g` is strictly
     decreasing).
3. **Positively Homogeneous Quasi-Arithmetic Means**:
   - `MeasureTheory.powerMean_const_mul`: positive homogeneity of degree `1` for `powerMean μ p`.
   - `MeasureTheory.quasiArithmeticMean_eq_powerMean_of_generator`: any affine-power or
     affine-logarithmic generator `a * g_p + b` (`a ≠ 0`) generates `powerMean μ p`.
   - `MeasureTheory.quasiArithmeticMean_homogeneous_iff`: `List.TFAE` equivalence between
     measure-theoretic positive homogeneity, binary scaling invariance, and representation by a
     logarithmic (`p = 0`) or power (`p ≠ 0`) generator `t ↦ a * t ^ p + b` (`a ≠ 0`).
4. **Concrete Witnesses**: `MeasureTheory.harmonic_comparison_id_log_inv_witness` instantiates the
   comparison theorem on the arithmetic (`id`), geometric (`Real.log`), and harmonic (`Inv.inv`)
   generators.

## Main declarations

* Perspective equivalences: `MeasureTheory.strictConvexOn_perspective_iff`,
  `MeasureTheory.strictConcaveOn_perspective_iff`.
* Harmonic-mean comparison: `MeasureTheory.quasiArithmeticMeanOn_ge_harmonic_iff`,
  `MeasureTheory.quasiArithmeticMeanOn_ge_harmonic_and_eq_iff`,
  `MeasureTheory.quasiArithmeticMean_ge_harmonic_iff`,
  `MeasureTheory.quasiArithmeticMean_ge_harmonic_and_eq_iff`.
* Positive homogeneity classification: `MeasureTheory.powerMean_const_mul`,
  `MeasureTheory.quasiArithmeticMean_eq_powerMean_of_generator`,
  `MeasureTheory.quasiArithmeticMean_homogeneous_iff`.
* Concrete witnesses: `MeasureTheory.harmonic_comparison_id_log_inv_witness`.

## References

* Daniel Lazarev, *A Structural Characterization of Entropy Functionals*, arXiv:2608.13917
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

universe u

/-! ### 1. Perspective-Function Strict Convexity and Concavity Equivalences -/

section PerspectiveEquiv

private lemma strictConvexOn_perspective_fwd {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * f t⁻¹) := by
  refine ⟨convex_Ioi 0, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  let w : ℝ := a * u + b * v
  have hw0 : 0 < w := by positivity
  let μ₁ : ℝ := a * u / w
  let μ₂ : ℝ := b * v / w
  have hμ₁ : 0 < μ₁ := by positivity
  have hμ₂ : 0 < μ₂ := by positivity
  have hμ : μ₁ + μ₂ = 1 := by
    dsimp [μ₁, μ₂]
    rw [← add_div, div_self hw0.ne']
  have huv_inv : u⁻¹ ≠ v⁻¹ := inv_injective.ne huv
  have h_comb : μ₁ • u⁻¹ + μ₂ • v⁻¹ = w⁻¹ := by
    simp only [μ₁, μ₂, smul_eq_mul]
    field_simp [hu0.ne', hv0.ne', hw0.ne']
    rw [hab]
  have hlt := hf.2 (inv_pos.mpr hu0) (inv_pos.mpr hv0) huv_inv hμ₁ hμ₂ hμ
  rw [h_comb] at hlt
  simp only [smul_eq_mul] at hlt ⊢
  have hmul := mul_lt_mul_of_pos_left hlt hw0
  have hrhs : w * (a * u / w * f u⁻¹ + b * v / w * f v⁻¹) =
      a * (u * f u⁻¹) + b * (v * f v⁻¹) := by
    field_simp [hw0.ne']
  rwa [hrhs] at hmul

/-- A function `f : ℝ → ℝ` is strictly convex on `(0, ∞)` if and only if its 1D perspective
`t ↦ t * f t⁻¹` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_perspective_iff (f : ℝ → ℝ) :
    StrictConvexOn ℝ (Set.Ioi 0) f ↔ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * f t⁻¹) := by
  refine ⟨strictConvexOn_perspective_fwd, fun h ↦ ?_⟩
  refine (strictConvexOn_perspective_fwd h).congr fun t ht ↦ ?_
  have ht0 : t ≠ 0 := ne_of_gt ht
  dsimp only
  rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

/-- A function `f : ℝ → ℝ` is strictly concave on `(0, ∞)` if and only if its 1D perspective
`t ↦ t * f t⁻¹` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_perspective_iff (f : ℝ → ℝ) :
    StrictConcaveOn ℝ (Set.Ioi 0) f ↔ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ t * f t⁻¹) := by
  have h_neg : (fun t ↦ t * (-f) t⁻¹) = -(fun t ↦ t * f t⁻¹) := by
    ext t
    simp [mul_neg]
  have h_equiv : StrictConvexOn ℝ (Set.Ioi 0) (-f) ↔
      StrictConvexOn ℝ (Set.Ioi 0) (-(fun t ↦ t * f t⁻¹)) := by
    rw [← h_neg]
    exact strictConvexOn_perspective_iff (-f)
  refine ⟨fun hf ↦ ?_, fun hp ↦ ?_⟩
  · have hp_conv : StrictConvexOn ℝ (Set.Ioi 0) (-(fun t ↦ t * f t⁻¹)) := h_equiv.mp hf.neg
    simpa only [neg_neg] using hp_conv.neg
  · have hf_conv : StrictConvexOn ℝ (Set.Ioi 0) (-f) := h_equiv.mpr hp.neg
    simpa only [neg_neg] using hf_conv.neg

end PerspectiveEquiv

/-! ### 2. Hardy–Littlewood–Pólya Harmonic-Mean Comparison -/

section HarmonicComparisonHelpers

private lemma qam_cmp_measureReal_univ_ne_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [NeZero μ] [IsFiniteMeasure μ] : μ.real Set.univ ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr ⟨NeZero.ne _, measure_ne_top μ _⟩

private lemma quasiArithmeticMean_eq_quasiArithmeticMeanOn {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (f : α → ℝ) (μ : Measure α) :
    quasiArithmeticMean g f μ = quasiArithmeticMeanOn g (Set.Ioi 0) f μ :=
  rfl

private lemma convex_inv_image_of_convex {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_sub : I ⊆ Set.Ioi 0) : Convex ℝ (Inv.inv '' I) := by
  refine convex_iff_forall_pos.mpr ?_
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  have ht₁_pos : 0 < t₁ := hI_sub ht₁
  have ht₂_pos : 0 < t₂ := hI_sub ht₂
  let w : ℝ := a * t₁⁻¹ + b * t₂⁻¹
  have hw_pos : 0 < w := by positivity
  let μ₁ : ℝ := a * t₁⁻¹ / w
  let μ₂ : ℝ := b * t₂⁻¹ / w
  have hμ₁ : 0 ≤ μ₁ := by positivity
  have hμ₂ : 0 ≤ μ₂ := by positivity
  have hμ : μ₁ + μ₂ = 1 := by
    dsimp [μ₁, μ₂]
    rw [← add_div, div_self hw_pos.ne']
  have hw_inv_eq : μ₁ • t₁ + μ₂ • t₂ = w⁻¹ := by
    simp only [μ₁, μ₂, smul_eq_mul]
    field_simp [ht₁_pos.ne', ht₂_pos.ne', hw_pos.ne']
    rw [hab]
  have hw_inv_mem : w⁻¹ ∈ I := hw_inv_eq ▸ hI_conv ht₁ ht₂ hμ₁ hμ₂ hμ
  refine ⟨w⁻¹, hw_inv_mem, ?_⟩
  simp only [w, smul_eq_mul, inv_inv]

private lemma mem_inv_image_iff {I : Set ℝ} (hI_sub : I ⊆ Set.Ioi 0) {u : ℝ} :
    u ∈ Inv.inv '' I ↔ 0 < u ∧ u⁻¹ ∈ I := by
  refine ⟨?_, fun ⟨_, hu⟩ ↦ ⟨u⁻¹, hu, inv_inv u⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨inv_pos.mpr (hI_sub ht), by rwa [inv_inv]⟩

private lemma inv_image_Ioi_zero : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact inv_pos.mpr ht

private lemma not_strictMonoOn_and_strictAntiOn {I : Set ℝ} (hI : I.Nontrivial)
    {g : ℝ → ℝ} (hmono : StrictMonoOn g I) (hanti : StrictAntiOn g I) : False := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hI
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact (hmono hx hy hlt).not_gt (hanti hx hy hlt)
  · exact (hmono hy hx hlt).not_gt (hanti hy hx hlt)

private noncomputable def twoPointBoolMeasure (lam : ℝ) : Measure Bool :=
  (ENNReal.ofReal lam) • Measure.dirac true + (ENNReal.ofReal (1 - lam)) • Measure.dirac false

private lemma twoPointBoolMeasure_univ {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    twoPointBoolMeasure lam Set.univ = 1 := by
  rw [twoPointBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hlam0 (sub_nonneg.mpr hlam1), add_sub_cancel, ENNReal.ofReal_one]

private lemma twoPointBoolMeasure_neZero {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    NeZero (twoPointBoolMeasure lam) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : twoPointBoolMeasure lam Set.univ = 0 := by rw [h]; rfl
  rw [twoPointBoolMeasure_univ hlam0 hlam1] at h1
  exact one_ne_zero h1

private lemma twoPointBoolMeasure_isFiniteMeasure {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsFiniteMeasure (twoPointBoolMeasure lam) := by
  refine ⟨?_⟩
  rw [twoPointBoolMeasure_univ hlam0 hlam1]
  exact ENNReal.one_lt_top

private lemma twoPointBoolMeasure_real_univ {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (twoPointBoolMeasure lam).real Set.univ = 1 := by
  rw [measureReal_def, twoPointBoolMeasure_univ hlam0 hlam1, ENNReal.toReal_one]

private lemma twoPointBoolMeasure_integral {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (φ : Bool → ℝ) :
    ∫ b : Bool, φ b ∂(twoPointBoolMeasure lam) = lam * φ true + (1 - lam) * φ false := by
  have h1 : IsFiniteMeasure ((ENNReal.ofReal lam) • (Measure.dirac true : Measure Bool)) :=
    ⟨by simp⟩
  have h2 : IsFiniteMeasure ((ENNReal.ofReal (1 - lam)) • (Measure.dirac false : Measure Bool)) :=
    ⟨by simp⟩
  rw [twoPointBoolMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hlam0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlam1)]

private lemma twoPointBoolMeasure_quasiArithmeticMean (g : ℝ → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x y : ℝ) :
    quasiArithmeticMean g (fun b ↦ if b then x else y) (twoPointBoolMeasure lam) =
      Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) := by
  rw [quasiArithmeticMean_def, twoPointBoolMeasure_real_univ hlam0 hlam1, inv_one, one_mul,
    twoPointBoolMeasure_integral hlam0 hlam1]
  simp

private lemma twoPointBoolMeasure_harmonicMean
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x y : ℝ) :
    powerMean (twoPointBoolMeasure lam) (-1) (fun b ↦ if b then x else y) =
      (lam * x⁻¹ + (1 - lam) * y⁻¹)⁻¹ := by
  rw [powerMean_harmonic_eq, twoPointBoolMeasure_real_univ hlam0 hlam1, inv_one, one_mul,
    twoPointBoolMeasure_integral hlam0 hlam1]
  simp

private lemma twoPointBoolMeasure_not_ae_const {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f : Bool → ℝ} (hne : f true ≠ f false) :
    ¬ ∃ c : ℝ, f =ᵐ[twoPointBoolMeasure lam] fun _ ↦ c := by
  rintro ⟨c, hfc⟩
  rw [EventuallyEq, ae_iff] at hfc
  have h_true : f true = c := by
    by_contra ht
    have hle : ENNReal.ofReal lam ≤ twoPointBoolMeasure lam {b | ¬ f b = c} := by
      calc ENNReal.ofReal lam
          = twoPointBoolMeasure lam {true} := by simp [twoPointBoolMeasure]
        _ ≤ twoPointBoolMeasure lam {b | ¬ f b = c} :=
          measure_mono (Set.singleton_subset_iff.mpr ht)
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have h_false : f false = c := by
    by_contra hf
    have hle : ENNReal.ofReal (1 - lam) ≤ twoPointBoolMeasure lam {b | ¬ f b = c} := by
      calc ENNReal.ofReal (1 - lam)
          = twoPointBoolMeasure lam {false} := by simp [twoPointBoolMeasure]
        _ ≤ twoPointBoolMeasure lam {b | ¬ f b = c} :=
          measure_mono (Set.singleton_subset_iff.mpr hf)
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  exact hne (h_true.trans h_false.symm)

private def uliftBoolEquiv : ULift.{u, 0} Bool ≃ᵐ Bool :=
  MeasurableEquiv.ulift

private noncomputable def twoPointULiftMeasure (lam : ℝ) : Measure (ULift.{u, 0} Bool) :=
  (twoPointBoolMeasure lam).map uliftBoolEquiv.{u}.symm

private lemma twoPointULiftMeasure_neZero {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    NeZero (twoPointULiftMeasure.{u} lam) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : twoPointULiftMeasure.{u} lam Set.univ = 0 := by rw [h]; rfl
  rw [twoPointULiftMeasure, Measure.map_apply uliftBoolEquiv.{u}.symm.measurable
    MeasurableSet.univ, Set.preimage_univ, twoPointBoolMeasure_univ hlam0 hlam1] at h0
  exact one_ne_zero h0

private lemma twoPointULiftMeasure_isFiniteMeasure {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsFiniteMeasure (twoPointULiftMeasure.{u} lam) := by
  have := twoPointBoolMeasure_isFiniteMeasure hlam0 hlam1
  dsimp only [twoPointULiftMeasure]
  exact Measure.isFiniteMeasure_map (twoPointBoolMeasure lam) uliftBoolEquiv.{u}.symm

private lemma twoPointULiftMeasure_real_univ {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (twoPointULiftMeasure.{u} lam).real Set.univ = 1 := by
  rw [measureReal_def, twoPointULiftMeasure,
    Measure.map_apply uliftBoolEquiv.{u}.symm.measurable MeasurableSet.univ, Set.preimage_univ,
    ← measureReal_def, twoPointBoolMeasure_real_univ hlam0 hlam1]

private lemma twoPointULiftMeasure_integral_eq {lam : ℝ} (φ : Bool → ℝ) :
    ∫ b : ULift.{u, 0} Bool, φ b.down ∂(twoPointULiftMeasure.{u} lam) =
      ∫ b : Bool, φ b ∂(twoPointBoolMeasure lam) := by
  rw [twoPointULiftMeasure, integral_map_equiv]
  rfl

private lemma twoPointULiftMeasure_quasiArithmeticMeanOn (g : ℝ → ℝ) (I : Set ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x y : ℝ) :
    quasiArithmeticMeanOn g I (fun b : ULift.{u, 0} Bool ↦ if b.down then x else y)
        (twoPointULiftMeasure.{u} lam) =
      quasiArithmeticMeanOn g I (fun b : Bool ↦ if b then x else y)
        (twoPointBoolMeasure lam) := by
  rw [quasiArithmeticMeanOn_def, quasiArithmeticMeanOn_def,
    twoPointULiftMeasure_real_univ hlam0 hlam1, twoPointBoolMeasure_real_univ hlam0 hlam1]
  congr 2
  exact twoPointULiftMeasure_integral_eq (fun b ↦ g (if b then x else y))

private lemma twoPointULiftMeasure_quasiArithmeticMean (g : ℝ → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x y : ℝ) :
    quasiArithmeticMean g (fun b : ULift.{u, 0} Bool ↦ if b.down then x else y)
        (twoPointULiftMeasure.{u} lam) =
      quasiArithmeticMean g (fun b : Bool ↦ if b then x else y) (twoPointBoolMeasure lam) :=
  twoPointULiftMeasure_quasiArithmeticMeanOn g (Set.Ioi 0) hlam0 hlam1 x y

private lemma twoPointULiftMeasure_harmonicMean
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x y : ℝ) :
    powerMean (twoPointULiftMeasure.{u} lam) (-1)
        (fun b : ULift.{u, 0} Bool ↦ if b.down then x else y) =
      powerMean (twoPointBoolMeasure lam) (-1) (fun b : Bool ↦ if b then x else y) := by
  rw [powerMean_harmonic_eq, powerMean_harmonic_eq, twoPointULiftMeasure_real_univ hlam0 hlam1,
    twoPointBoolMeasure_real_univ hlam0 hlam1]
  congr 3
  exact twoPointULiftMeasure_integral_eq (fun b ↦ (if b then x else y)⁻¹)

private lemma twoPointULiftMeasure_not_ae_const {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {x y : ℝ} (hne : x ≠ y) :
    ¬ ∃ c : ℝ, (fun b : ULift.{u, 0} Bool ↦ if b.down then x else y) =ᵐ[
      twoPointULiftMeasure.{u} lam] fun _ ↦ c := by
  rintro ⟨c, hfc⟩
  rw [EventuallyEq, ae_iff] at hfc
  have h_true : x = c := by
    by_contra ht
    have h_meas : twoPointULiftMeasure.{u} lam (ULift.down ⁻¹' {true}) = ENNReal.ofReal lam := by
      rw [twoPointULiftMeasure,
        Measure.map_apply uliftBoolEquiv.{u}.symm.measurable MeasurableSet.of_discrete]
      have h_pre : uliftBoolEquiv.{u}.symm ⁻¹' (ULift.down ⁻¹' ({true} : Set Bool)) =
          {true} := by
        ext b
        rfl
      rw [h_pre]
      simp [twoPointBoolMeasure]
    have hle : ENNReal.ofReal lam ≤
        twoPointULiftMeasure.{u} lam {b : ULift.{u, 0} Bool | ¬ (if b.down then x else y) = c} := by
      rw [← h_meas]
      exact measure_mono fun b hb ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
        simpa [hb] using ht
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have h_false : y = c := by
    by_contra hf
    have h_meas :
        twoPointULiftMeasure.{u} lam (ULift.down ⁻¹' {false}) = ENNReal.ofReal (1 - lam) := by
      rw [twoPointULiftMeasure,
        Measure.map_apply uliftBoolEquiv.{u}.symm.measurable MeasurableSet.of_discrete]
      have h_pre : uliftBoolEquiv.{u}.symm ⁻¹' (ULift.down ⁻¹' ({false} : Set Bool)) =
          {false} := by
        ext b
        rfl
      rw [h_pre]
      simp [twoPointBoolMeasure]
    have hle : ENNReal.ofReal (1 - lam) ≤
        twoPointULiftMeasure.{u} lam {b : ULift.{u, 0} Bool | ¬ (if b.down then x else y) = c} := by
      rw [← h_meas]
      exact measure_mono fun b hb ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
        simpa [hb] using hf
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  exact hne (h_true.trans h_false.symm)

private lemma harmonic_comparison_bridge {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioi 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (f : α → ℝ) (hf_mem : ∀ᵐ x ∂μ, f x ∈ I) (hf_inv_int : Integrable (fun x ↦ (f x)⁻¹) μ)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    let w : α → ℝ := fun x ↦ (f x)⁻¹
    (∀ᵐ x ∂μ, w x ∈ Inv.inv '' I) ∧
      Integrable (fun x ↦ g (w x)⁻¹) μ ∧
      powerMean μ (-1) f ∈ I ∧
      quasiArithmeticMeanOn g I f μ ∈ I ∧
      g (powerMean μ (-1) f) = g (⨍ x, w x ∂μ)⁻¹ ∧
      g (quasiArithmeticMeanOn g I f μ) = ⨍ x, g (w x)⁻¹ ∂μ ∧
      (w =ᵐ[μ] Function.const α (⨍ x, w x ∂μ) ↔ ∃ c ∈ I, f =ᵐ[μ] fun _ ↦ c) := by
  intro w
  have hw_mem : ∀ᵐ x ∂μ, w x ∈ Inv.inv '' I := hf_mem.mono fun x hx ↦ ⟨f x, hx, rfl⟩
  have hm_mem : (⨍ x, w x ∂μ) ∈ Inv.inv '' I :=
    PaperLib.Convex.average_mem_real (convex_inv_image_of_convex hI_conv hI_sub) hw_mem hf_inv_int
  obtain ⟨_, hm_inv_mem⟩ := (mem_inv_image_iff hI_sub).mp hm_mem
  have hpm_eq : powerMean μ (-1) f = (⨍ x, w x ∂μ)⁻¹ := by
    rw [powerMean_harmonic_eq, average_eq, smul_eq_mul]
  have hpm_mem : powerMean μ (-1) f ∈ I := hpm_eq ▸ hm_inv_mem
  have hg_pm : g (powerMean μ (-1) f) = g (⨍ x, w x ∂μ)⁻¹ := by rw [hpm_eq]
  have hhw_ae : (fun x ↦ g (w x)⁻¹) =ᵐ[μ] fun x ↦ g (f x) :=
    hf_mem.mono fun x _ ↦ by dsimp [w]; rw [inv_inv]
  have hhw_int : Integrable (fun x ↦ g (w x)⁻¹) μ := hgf_int.congr hhw_ae.symm
  have hqam_mem : quasiArithmeticMeanOn g I f μ ∈ I :=
    quasiArithmeticMeanOn_mem_of_mem_ae hI_conv hg_cont hf_mem hgf_int
  have hg_qam : g (quasiArithmeticMeanOn g I f μ) = ⨍ x, g (w x)⁻¹ ∂μ := by
    rw [map_quasiArithmeticMeanOn hI_conv hg_cont hf_mem hgf_int,
      average_congr hhw_ae, average_eq, smul_eq_mul]
  refine ⟨hw_mem, hhw_int, hpm_mem, hqam_mem, hg_pm, hg_qam, ⟨fun hw_const ↦ ?_, ?_⟩⟩
  · refine ⟨(⨍ x, w x ∂μ)⁻¹, hm_inv_mem, ?_⟩
    filter_upwards [hw_const] with x hx
    change (f x)⁻¹ = ⨍ y, w y ∂μ at hx
    rw [← hx, inv_inv]
  · rintro ⟨c, _, hfc⟩
    have hw_c : w =ᵐ[μ] fun _ ↦ c⁻¹ := hfc.mono fun _ hx ↦ by simp [w, hx]
    have hm_c : ⨍ x, w x ∂μ = c⁻¹ := by rw [average_congr hw_c, average_const]
    exact hw_c.mono fun x hx ↦ by simp [Function.const, hm_c, hx]

private lemma harmonic_comparison_bool_test
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioi 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    {u₁ u₂ lam : ℝ} (hu₁ : u₁ ∈ Inv.inv '' I) (hu₂ : u₂ ∈ Inv.inv '' I)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let μ := twoPointBoolMeasure lam
    let f : Bool → ℝ := fun b ↦ if b then u₁⁻¹ else u₂⁻¹
    (∀ᵐ b ∂μ, f b ∈ I) ∧
      Integrable (fun b ↦ (f b)⁻¹) μ ∧
      Integrable (fun b ↦ g (f b)) μ ∧
      powerMean μ (-1) f ∈ I ∧
      quasiArithmeticMeanOn g I f μ ∈ I ∧
      g (powerMean μ (-1) f) = g (lam * u₁ + (1 - lam) * u₂)⁻¹ ∧
      g (quasiArithmeticMeanOn g I f μ) = lam * g u₁⁻¹ + (1 - lam) * g u₂⁻¹ ∧
      (u₁ ≠ u₂ → ¬ ∃ c ∈ I, f =ᵐ[μ] fun _ ↦ c) := by
  intro μ f
  obtain ⟨_, hu₁_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₁
  obtain ⟨_, hu₂_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₂
  have hμ_ne : NeZero μ := twoPointBoolMeasure_neZero hlam0.le hlam1.le
  have hμ_fin : IsFiniteMeasure μ := twoPointBoolMeasure_isFiniteMeasure hlam0.le hlam1.le
  have hf_mem : ∀ᵐ b ∂μ, f b ∈ I :=
    Eventually.of_forall fun b ↦ by cases b <;> assumption
  have hf_inv_int : Integrable (fun b ↦ (f b)⁻¹) μ := Integrable.of_finite
  have hgf_int : Integrable (fun b ↦ g (f b)) μ := Integrable.of_finite
  have hcomb_mem : lam * u₁ + (1 - lam) * u₂ ∈ Inv.inv '' I := by
    simpa only [smul_eq_mul] using
      convex_inv_image_of_convex hI_conv hI_sub hu₁ hu₂ hlam0.le (sub_nonneg.mpr hlam1.le)
        (add_sub_cancel lam 1)
  obtain ⟨_, hcomb_inv_mem⟩ := (mem_inv_image_iff hI_sub).mp hcomb_mem
  have hpm_eq : powerMean μ (-1) f = (lam * u₁ + (1 - lam) * u₂)⁻¹ := by
    rw [twoPointBoolMeasure_harmonicMean hlam0.le hlam1.le, inv_inv, inv_inv]
  have hpm_mem : powerMean μ (-1) f ∈ I := hpm_eq ▸ hcomb_inv_mem
  have hqam_mem : quasiArithmeticMeanOn g I f μ ∈ I :=
    quasiArithmeticMeanOn_mem_of_mem_ae hI_conv hg_cont hf_mem hgf_int
  have hqam_eq : g (quasiArithmeticMeanOn g I f μ) = lam * g u₁⁻¹ + (1 - lam) * g u₂⁻¹ := by
    rw [map_quasiArithmeticMeanOn hI_conv hg_cont hf_mem hgf_int,
      twoPointBoolMeasure_real_univ hlam0.le hlam1.le, inv_one, one_mul,
      twoPointBoolMeasure_integral hlam0.le hlam1.le]
    simp [f]
  refine ⟨hf_mem, hf_inv_int, hgf_int, hpm_mem, hqam_mem, congrArg g hpm_eq, hqam_eq, ?_⟩
  intro hu_ne ⟨c, _, hfc⟩
  exact twoPointBoolMeasure_not_ae_const hlam0 hlam1 (inv_injective.ne hu_ne) ⟨c, hfc⟩

end HarmonicComparisonHelpers

section HarmonicComparisonTheorems

/-- **Hardy–Littlewood–Pólya harmonic-mean comparison (weak inequality)**: for a continuous,
strictly monotone (or strictly antitone) generator `g` on a nondegenerate convex set
`I ⊆ Set.Ioi 0` with `J := Inv.inv '' I`, universal harmonic-mean domination
`powerMean μ (-1) f ≤ quasiArithmeticMeanOn g I f μ` holds across all nonzero finite measure
spaces if and only if `u ↦ g u⁻¹` is convex on `J` (when `g` is strictly increasing) or concave on
`J` (when `g` is strictly decreasing). -/
theorem quasiArithmeticMeanOn_ge_harmonic_iff
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioi 0)
    (hI_nontriv : I.Nontrivial)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I) :
    (∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [NeZero μ] [IsFiniteMeasure μ]
      (f : α → ℝ), (∀ᵐ x ∂μ, f x ∈ I) → Integrable (fun x ↦ (f x)⁻¹) μ →
      Integrable (fun x ↦ g (f x)) μ →
      powerMean μ (-1) f ≤ quasiArithmeticMeanOn g I f μ) ↔
      @ite Prop (StrictMonoOn g I) (Classical.propDecidable _)
        (ConvexOn ℝ (Inv.inv '' I) (fun u ↦ g u⁻¹))
        (ConcaveOn ℝ (Inv.inv '' I) (fun u ↦ g u⁻¹)) := by
  classical
  have hJ_conv : Convex ℝ (Inv.inv '' I) := convex_inv_image_of_convex hI_conv hI_sub
  by_cases hg_inc : StrictMonoOn g I
  · rw [ite_eq_left hg_inc]
    refine ⟨fun h_all ↦ ⟨hJ_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩,
        fun hconv α _ μ _ _ f hf_mem hf_inv_int hgf_int ↦ ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simp
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · obtain rfl : a = 1 := by linarith
          simp
        · obtain rfl : b = 1 - a := by linarith
          have ha_lt : a < 1 := by linarith
          have hμ_ne : NeZero (twoPointBoolMeasure a) :=
            twoPointBoolMeasure_neZero ha_pos.le ha_lt.le
          have hμ_fin : IsFiniteMeasure (twoPointBoolMeasure a) :=
            twoPointBoolMeasure_isFiniteMeasure ha_pos.le ha_lt.le
          have hμ'_ne : NeZero (twoPointULiftMeasure.{u} a) :=
            twoPointULiftMeasure_neZero ha_pos.le ha_lt.le
          have hμ'_fin : IsFiniteMeasure (twoPointULiftMeasure.{u} a) :=
            twoPointULiftMeasure_isFiniteMeasure ha_pos.le ha_lt.le
          obtain ⟨_, _, _, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
            harmonic_comparison_bool_test hI_conv hI_sub hg_cont hu₁ hu₂ ha_pos ha_lt
          obtain ⟨_, hu₁_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₁
          obtain ⟨_, hu₂_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₂
          have h_le' := h_all (ULift.{u, 0} Bool) (twoPointULiftMeasure.{u} a)
            (fun b ↦ if b.down then u₁⁻¹ else u₂⁻¹)
            (Eventually.of_forall fun b ↦ by cases b.down <;> assumption)
            Integrable.of_finite Integrable.of_finite
          rw [twoPointULiftMeasure_harmonicMean ha_pos.le ha_lt.le,
            twoPointULiftMeasure_quasiArithmeticMeanOn g I ha_pos.le ha_lt.le] at h_le'
          have hg_le := (hg_inc.le_iff_le hpm_mem hqam_mem).mpr h_le'
          rw [hg_pm, hg_qam] at hg_le
          simpa only [smul_eq_mul] using hg_le
    · obtain ⟨hw_mem, hhw_int, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
        harmonic_comparison_bridge μ hI_conv hI_sub hg_cont f hf_mem hf_inv_int hgf_int
      have h_jen := PaperLib.ConvexOn.map_average_le_real hconv hw_mem hf_inv_int hhw_int
      rw [← hg_pm, ← hg_qam] at h_jen
      exact (hg_inc.le_iff_le hpm_mem hqam_mem).mp h_jen
  · have hg_dec : StrictAntiOn g I := hg_mono.resolve_left hg_inc
    have h_not_inc : ¬ StrictMonoOn g I := fun h ↦
      not_strictMonoOn_and_strictAntiOn hI_nontriv h hg_dec
    rw [ite_eq_right h_not_inc]
    refine ⟨fun h_all ↦ ⟨hJ_conv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩,
        fun hconc α _ μ _ _ f hf_mem hf_inv_int hgf_int ↦ ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simp
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · obtain rfl : a = 1 := by linarith
          simp
        · obtain rfl : b = 1 - a := by linarith
          have ha_lt : a < 1 := by linarith
          have hμ_ne : NeZero (twoPointBoolMeasure a) :=
            twoPointBoolMeasure_neZero ha_pos.le ha_lt.le
          have hμ_fin : IsFiniteMeasure (twoPointBoolMeasure a) :=
            twoPointBoolMeasure_isFiniteMeasure ha_pos.le ha_lt.le
          have hμ'_ne : NeZero (twoPointULiftMeasure.{u} a) :=
            twoPointULiftMeasure_neZero ha_pos.le ha_lt.le
          have hμ'_fin : IsFiniteMeasure (twoPointULiftMeasure.{u} a) :=
            twoPointULiftMeasure_isFiniteMeasure ha_pos.le ha_lt.le
          obtain ⟨_, _, _, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
            harmonic_comparison_bool_test hI_conv hI_sub hg_cont hu₁ hu₂ ha_pos ha_lt
          obtain ⟨_, hu₁_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₁
          obtain ⟨_, hu₂_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₂
          have h_le' := h_all (ULift.{u, 0} Bool) (twoPointULiftMeasure.{u} a)
            (fun b ↦ if b.down then u₁⁻¹ else u₂⁻¹)
            (Eventually.of_forall fun b ↦ by cases b.down <;> assumption)
            Integrable.of_finite Integrable.of_finite
          rw [twoPointULiftMeasure_harmonicMean ha_pos.le ha_lt.le,
            twoPointULiftMeasure_quasiArithmeticMeanOn g I ha_pos.le ha_lt.le] at h_le'
          have hg_le := (hg_dec.le_iff_ge hqam_mem hpm_mem).mpr h_le'
          rw [hg_pm, hg_qam] at hg_le
          simpa only [smul_eq_mul] using hg_le
    · obtain ⟨hw_mem, hhw_int, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
        harmonic_comparison_bridge μ hI_conv hI_sub hg_cont f hf_mem hf_inv_int hgf_int
      have h_jen := PaperLib.ConcaveOn.le_map_average_real hconc hw_mem hf_inv_int hhw_int
      rw [← hg_pm, ← hg_qam] at h_jen
      exact (hg_dec.le_iff_ge hqam_mem hpm_mem).mp h_jen

/-- **Hardy–Littlewood–Pólya harmonic-mean comparison (strict convexity and equality criterion)**:
for a continuous, strictly monotone (or strictly antitone) generator `g` on a nondegenerate convex
set `I ⊆ Set.Ioi 0` with `J := Inv.inv '' I`, `u ↦ g u⁻¹` is strictly convex on `J` (when `g` is
strictly increasing) or strictly concave on `J` (when `g` is strictly decreasing) if and only if
`powerMean μ (-1) f ≤ quasiArithmeticMeanOn g I f μ` holds across all nonzero finite measure
spaces with equality if and only if `f` is `μ`-a.e. equal to a constant in `I`. -/
theorem quasiArithmeticMeanOn_ge_harmonic_and_eq_iff
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioi 0)
    (hI_nontriv : I.Nontrivial)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g I)
    (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I) :
    @ite Prop (StrictMonoOn g I) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Inv.inv '' I) (fun u ↦ g u⁻¹))
        (StrictConcaveOn ℝ (Inv.inv '' I) (fun u ↦ g u⁻¹)) ↔
      ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [NeZero μ] [IsFiniteMeasure μ]
        (f : α → ℝ), (∀ᵐ x ∂μ, f x ∈ I) → Integrable (fun x ↦ (f x)⁻¹) μ →
        Integrable (fun x ↦ g (f x)) μ →
        powerMean μ (-1) f ≤ quasiArithmeticMeanOn g I f μ ∧
          (quasiArithmeticMeanOn g I f μ = powerMean μ (-1) f ↔
            ∃ c ∈ I, f =ᵐ[μ] fun _ ↦ c) := by
  classical
  have hJ_conv : Convex ℝ (Inv.inv '' I) := convex_inv_image_of_convex hI_conv hI_sub
  by_cases hg_inc : StrictMonoOn g I
  · rw [ite_eq_left hg_inc]
    refine ⟨fun hsconv α _ μ _ _ f hf_mem hf_inv_int hgf_int ↦ ?_,
        fun h_all ↦ ⟨hJ_conv, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩⟩
    · obtain ⟨hw_mem, hhw_int, hpm_mem, hqam_mem, hg_pm, hg_qam, hw_const_iff⟩ :=
        harmonic_comparison_bridge μ hI_conv hI_sub hg_cont f hf_mem hf_inv_int hgf_int
      have h_jen :=
        PaperLib.ConvexOn.map_average_le_real hsconv.convexOn hw_mem hf_inv_int hhw_int
      have h_eq :=
        PaperLib.StrictConvexOn.map_average_eq_iff_real hsconv hw_mem hf_inv_int hhw_int
      rw [← hg_pm, ← hg_qam] at h_jen h_eq
      refine ⟨(hg_inc.le_iff_le hpm_mem hqam_mem).mp h_jen, ?_⟩
      rw [← hg_inc.injOn.eq_iff hqam_mem hpm_mem, h_eq, hw_const_iff]
    · obtain rfl : b = 1 - a := by linarith
      have ha_lt : a < 1 := by linarith
      have hμ_ne : NeZero (twoPointBoolMeasure a) := twoPointBoolMeasure_neZero ha.le ha_lt.le
      have hμ_fin : IsFiniteMeasure (twoPointBoolMeasure a) :=
        twoPointBoolMeasure_isFiniteMeasure ha.le ha_lt.le
      have hμ'_ne : NeZero (twoPointULiftMeasure.{u} a) :=
        twoPointULiftMeasure_neZero ha.le ha_lt.le
      have hμ'_fin : IsFiniteMeasure (twoPointULiftMeasure.{u} a) :=
        twoPointULiftMeasure_isFiniteMeasure ha.le ha_lt.le
      obtain ⟨_, _, _, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
        harmonic_comparison_bool_test hI_conv hI_sub hg_cont hu₁ hu₂ ha ha_lt
      obtain ⟨_, hu₁_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₁
      obtain ⟨_, hu₂_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₂
      obtain ⟨h_le', h_eq_iff'⟩ := h_all (ULift.{u, 0} Bool) (twoPointULiftMeasure.{u} a)
        (fun b ↦ if b.down then u₁⁻¹ else u₂⁻¹)
        (Eventually.of_forall fun b ↦ by cases b.down <;> assumption)
        Integrable.of_finite Integrable.of_finite
      rw [twoPointULiftMeasure_harmonicMean ha.le ha_lt.le,
        twoPointULiftMeasure_quasiArithmeticMeanOn g I ha.le ha_lt.le] at h_le' h_eq_iff'
      have h_ne : quasiArithmeticMeanOn g I (fun b ↦ if b then u₁⁻¹ else u₂⁻¹)
          (twoPointBoolMeasure a) ≠
          powerMean (twoPointBoolMeasure a) (-1) (fun b ↦ if b then u₁⁻¹ else u₂⁻¹) := by
        intro h_eq_bm
        obtain ⟨c, _, hfc⟩ := h_eq_iff'.mp h_eq_bm
        exact twoPointULiftMeasure_not_ae_const ha ha_lt (inv_injective.ne hne) ⟨c, hfc⟩
      have hg_lt := hg_inc hpm_mem hqam_mem (lt_of_le_of_ne h_le' h_ne.symm)
      rw [hg_pm, hg_qam] at hg_lt
      simpa only [smul_eq_mul] using hg_lt
  · have hg_dec : StrictAntiOn g I := hg_mono.resolve_left hg_inc
    have h_not_inc : ¬ StrictMonoOn g I := fun h ↦
      not_strictMonoOn_and_strictAntiOn hI_nontriv h hg_dec
    rw [ite_eq_right h_not_inc]
    refine ⟨fun hsconc α _ μ _ _ f hf_mem hf_inv_int hgf_int ↦ ?_,
        fun h_all ↦ ⟨hJ_conv, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩⟩
    · obtain ⟨hw_mem, hhw_int, hpm_mem, hqam_mem, hg_pm, hg_qam, hw_const_iff⟩ :=
        harmonic_comparison_bridge μ hI_conv hI_sub hg_cont f hf_mem hf_inv_int hgf_int
      have h_jen :=
        PaperLib.ConcaveOn.le_map_average_real hsconc.concaveOn hw_mem hf_inv_int hhw_int
      have h_eq :=
        PaperLib.StrictConcaveOn.map_average_eq_iff_real hsconc hw_mem hf_inv_int hhw_int
      rw [← hg_pm, ← hg_qam] at h_jen h_eq
      refine ⟨(hg_dec.le_iff_ge hqam_mem hpm_mem).mp h_jen, ?_⟩
      rw [← hg_dec.injOn.eq_iff hqam_mem hpm_mem, h_eq, hw_const_iff]
    · obtain rfl : b = 1 - a := by linarith
      have ha_lt : a < 1 := by linarith
      have hμ_ne : NeZero (twoPointBoolMeasure a) := twoPointBoolMeasure_neZero ha.le ha_lt.le
      have hμ_fin : IsFiniteMeasure (twoPointBoolMeasure a) :=
        twoPointBoolMeasure_isFiniteMeasure ha.le ha_lt.le
      have hμ'_ne : NeZero (twoPointULiftMeasure.{u} a) :=
        twoPointULiftMeasure_neZero ha.le ha_lt.le
      have hμ'_fin : IsFiniteMeasure (twoPointULiftMeasure.{u} a) :=
        twoPointULiftMeasure_isFiniteMeasure ha.le ha_lt.le
      obtain ⟨_, _, _, hpm_mem, hqam_mem, hg_pm, hg_qam, _⟩ :=
        harmonic_comparison_bool_test hI_conv hI_sub hg_cont hu₁ hu₂ ha ha_lt
      obtain ⟨_, hu₁_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₁
      obtain ⟨_, hu₂_mem⟩ := (mem_inv_image_iff hI_sub).mp hu₂
      obtain ⟨h_le', h_eq_iff'⟩ := h_all (ULift.{u, 0} Bool) (twoPointULiftMeasure.{u} a)
        (fun b ↦ if b.down then u₁⁻¹ else u₂⁻¹)
        (Eventually.of_forall fun b ↦ by cases b.down <;> assumption)
        Integrable.of_finite Integrable.of_finite
      rw [twoPointULiftMeasure_harmonicMean ha.le ha_lt.le,
        twoPointULiftMeasure_quasiArithmeticMeanOn g I ha.le ha_lt.le] at h_le' h_eq_iff'
      have h_ne : quasiArithmeticMeanOn g I (fun b ↦ if b then u₁⁻¹ else u₂⁻¹)
          (twoPointBoolMeasure a) ≠
          powerMean (twoPointBoolMeasure a) (-1) (fun b ↦ if b then u₁⁻¹ else u₂⁻¹) := by
        intro h_eq_bm
        obtain ⟨c, _, hfc⟩ := h_eq_iff'.mp h_eq_bm
        exact twoPointULiftMeasure_not_ae_const ha ha_lt (inv_injective.ne hne) ⟨c, hfc⟩
      have hg_lt := hg_dec hpm_mem hqam_mem (lt_of_le_of_ne h_le' h_ne.symm)
      rw [hg_pm, hg_qam] at hg_lt
      simpa only [smul_eq_mul] using hg_lt

/-- Specialization of `quasiArithmeticMeanOn_ge_harmonic_iff` to `I = Set.Ioi 0` and
`quasiArithmeticMean`. -/
theorem quasiArithmeticMean_ge_harmonic_iff {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    (∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [NeZero μ] [IsFiniteMeasure μ]
      (f : α → ℝ), (∀ᵐ x ∂μ, 0 < f x) → Integrable (fun x ↦ (f x)⁻¹) μ →
      Integrable (fun x ↦ g (f x)) μ →
      powerMean μ (-1) f ≤ quasiArithmeticMean g f μ) ↔
      @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
        (ConvexOn ℝ (Set.Ioi 0) (fun u ↦ g u⁻¹))
        (ConcaveOn ℝ (Set.Ioi 0) (fun u ↦ g u⁻¹)) := by
  have hI_nontriv : (Set.Ioi (0 : ℝ)).Nontrivial := ⟨1, one_pos, 2, two_pos, by norm_num⟩
  have h := quasiArithmeticMeanOn_ge_harmonic_iff.{u} (convex_Ioi 0) Subset.rfl hI_nontriv
    hg_cont hg_mono
  rw [inv_image_Ioi_zero] at h
  simp_rw [quasiArithmeticMean_eq_quasiArithmeticMeanOn]
  exact h

/-- Specialization of `quasiArithmeticMeanOn_ge_harmonic_and_eq_iff` to `I = Set.Ioi 0` and
`quasiArithmeticMean`. -/
theorem quasiArithmeticMean_ge_harmonic_and_eq_iff {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Set.Ioi 0) (fun u ↦ g u⁻¹))
        (StrictConcaveOn ℝ (Set.Ioi 0) (fun u ↦ g u⁻¹)) ↔
      ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [NeZero μ] [IsFiniteMeasure μ]
        (f : α → ℝ), (∀ᵐ x ∂μ, 0 < f x) → Integrable (fun x ↦ (f x)⁻¹) μ →
        Integrable (fun x ↦ g (f x)) μ →
        powerMean μ (-1) f ≤ quasiArithmeticMean g f μ ∧
          (quasiArithmeticMean g f μ = powerMean μ (-1) f ↔
            ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c) := by
  have hI_nontriv : (Set.Ioi (0 : ℝ)).Nontrivial := ⟨1, one_pos, 2, two_pos, by norm_num⟩
  have h := quasiArithmeticMeanOn_ge_harmonic_and_eq_iff.{u} (convex_Ioi 0) Subset.rfl
    hI_nontriv hg_cont hg_mono
  rw [inv_image_Ioi_zero] at h
  simp_rw [quasiArithmeticMean_eq_quasiArithmeticMeanOn]
  exact h

end HarmonicComparisonTheorems

/-! ### 3. Classification of Positively Homogeneous Quasi-Arithmetic Means -/

section HomogeneityClassification

/-- Positive homogeneity of degree `1` for `powerMean μ p`: for every `c > 0` and `μ`-a.e.
positive integrable `f`, `powerMean μ p (fun x ↦ c * f x) = c * powerMean μ p f`. -/
theorem powerMean_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] (p : ℝ) {c : ℝ} (hc : 0 < c) {f : α → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x)
    (hf_int : if p = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ p) μ) :
    powerMean μ p (fun x ↦ c * f x) = c * powerMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte] at hf_int
    rw [powerMean_zero, powerMean_zero, average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    have h_log_ae : (fun x ↦ Real.log (c * f x)) =ᵐ[μ] fun x ↦ Real.log c + Real.log (f x) :=
      hf_pos.mono fun _ hx ↦ Real.log_mul hc.ne' hx.ne'
    rw [integral_congr_ae h_log_ae, integral_add (integrable_const (Real.log c)) hf_int,
      integral_const, smul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (qam_cmp_measureReal_univ_ne_zero μ), one_mul, Real.exp_add, Real.exp_log hc]
  · simp only [hp, ↓reduceIte] at hf_int
    rw [powerMean_of_ne_zero hp, powerMean_of_ne_zero hp]
    have h_pow_ae : (fun x ↦ (c * f x) ^ p) =ᵐ[μ] fun x ↦ c ^ p * f x ^ p :=
      hf_pos.mono fun _ hx ↦ Real.mul_rpow hc.le hx.le
    rw [integral_congr_ae h_pow_ae, integral_const_mul]
    have h_arg : (μ.real Set.univ)⁻¹ * (c ^ p * ∫ x, f x ^ p ∂μ) =
        c ^ p * ((μ.real Set.univ)⁻¹ * ∫ x, f x ^ p ∂μ) := by
      ring
    have h_nn1 : 0 ≤ c ^ p := Real.rpow_nonneg hc.le p
    have h_nn2 : 0 ≤ (μ.real Set.univ)⁻¹ * ∫ x, f x ^ p ∂μ :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg_of_ae (hf_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le p))
    rw [h_arg, Real.mul_rpow h_nn1 h_nn2, Real.rpow_rpow_inv hc.le hp]

private lemma integrable_powerGen_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : ℝ → ℝ} {a b p : ℝ} (ha : a ≠ 0)
    (hg : ∀ t > 0, g t = if p = 0 then a * Real.log t + b else a * t ^ p + b)
    {f : α → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    if p = 0 then Integrable (fun x ↦ Real.log (f x)) μ
    else Integrable (fun x ↦ f x ^ p) μ := by
  have h_base_int : Integrable (fun x ↦ a⁻¹ * (g (f x) - b)) μ :=
    (hgf_int.sub (integrable_const b)).const_mul a⁻¹
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    refine h_base_int.congr ?_
    filter_upwards [hf_pos] with x hx
    have hgx := hg (f x) hx
    simp only [hp, ↓reduceIte] at hgx
    rw [hgx]
    field_simp [ha]
    ring
  · simp only [hp, ↓reduceIte]
    refine h_base_int.congr ?_
    filter_upwards [hf_pos] with x hx
    have hgx := hg (f x) hx
    simp only [hp, ↓reduceIte] at hgx
    rw [hgx]
    field_simp [ha]
    ring

/-- Any generator on `(0, ∞)` of the form `a * Real.log t + b` (`p = 0`) or `a * t ^ p + b`
(`p ≠ 0`) with `a ≠ 0` generates `powerMean μ p`. -/
theorem quasiArithmeticMean_eq_powerMean_of_generator
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ] [IsFiniteMeasure μ]
    {g : ℝ → ℝ} {a b p : ℝ} (ha : a ≠ 0)
    (hg : ∀ t > 0, g t = if p = 0 then a * Real.log t + b else a * t ^ p + b)
    {f : α → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    quasiArithmeticMean g f μ = powerMean μ p f := by
  let gp : ℝ → ℝ := fun t ↦ if p = 0 then Real.log t else t ^ p
  have hgp_int := integrable_powerGen_of_integrable ha hg hf_pos hgf_int
  have h_eqOn : Set.EqOn g (fun t ↦ a * gp t + b) (Set.Ioi 0) := by
    intro t ht
    rw [hg t ht]
    by_cases hp : p = 0 <;> simp [gp, hp]
  rw [quasiArithmeticMean_congr_gen h_eqOn hf_pos]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte] at hgp_int
    have hgp_int' : Integrable (fun x ↦ gp (f x)) μ := by simpa [gp] using hgp_int
    have h_log_mono : StrictMonoOn gp (Set.Ioi 0) ∨ StrictAntiOn gp (Set.Ioi 0) :=
      Or.inl fun _ hx _ _ hxy ↦ by simpa [gp] using Real.log_lt_log hx hxy
    rw [quasiArithmeticMean_affine h_log_mono ha hgp_int',
      powerMean_zero_eq_quasiArithmeticMean]
    exact quasiArithmeticMean_congr_gen (fun _ _ ↦ by simp [gp]) hf_pos
  · simp only [hp, ↓reduceIte] at hgp_int
    have hgp_int' : Integrable (fun x ↦ gp (f x)) μ := by simpa [gp, hp] using hgp_int
    have h_pow_mono : StrictMonoOn gp (Set.Ioi 0) ∨ StrictAntiOn gp (Set.Ioi 0) := by
      rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
      · exact Or.inr fun _ hx _ hy hxy ↦ by
          simpa [gp, hp] using Real.strictAntiOn_rpow_Ioi_of_exponent_neg hp_neg hx hy hxy
      · exact Or.inl fun _ hx _ hy hxy ↦ by
          simpa [gp, hp] using
            (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp_pos).mono
              Set.Ioi_subset_Ici_self hx hy hxy
    rw [quasiArithmeticMean_affine h_pow_mono ha hgp_int',
      powerMean_eq_quasiArithmeticMean hp hf_pos hgp_int]
    exact quasiArithmeticMean_congr_gen (fun _ _ ↦ by simp [gp, hp]) hf_pos

private lemma jensen_on_interval_affine_of_pos {J : Set ℝ} {ψ : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ J) {u₀ : ℝ} (hu₀ : u₀ ∈ J) (hu₀_pos : 0 < u₀)
    (hψ : ∀ x ∈ J, ∀ y ∈ J, ∀ lam : ℝ, 0 < lam → lam < 1 →
      ψ (lam * x + (1 - lam) * y) = lam * ψ x + (1 - lam) * ψ y) :
    ∀ u ∈ J, ψ u = ((ψ u₀ - ψ 0) / u₀) * u + ψ 0 := by
  intro u hu
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · let lam : ℝ := u₀ / (u₀ - u)
    have hden : 0 < u₀ - u := sub_pos.mpr (hu_neg.trans hu₀_pos)
    have hlam0 : 0 < lam := div_pos hu₀_pos hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    have hcomb : lam * u + (1 - lam) * u₀ = 0 := by
      dsimp [lam]
      field_simp [hden.ne']
      ring
    have hj := hψ u hu u₀ hu₀ lam hlam0 hlam1
    rw [hcomb] at hj
    have hsolve : lam * ψ u = lam * (((ψ u₀ - ψ 0) / u₀) * u + ψ 0) := by
      calc lam * ψ u = ψ 0 - (1 - lam) * ψ u₀ := by linarith
        _ = lam * (((ψ u₀ - ψ 0) / u₀) * u + ψ 0) := by
          dsimp [lam]
          field_simp [hu₀_pos.ne', hden.ne']
          ring
    exact mul_left_cancel₀ hlam0.ne' hsolve
  · ring
  · rcases lt_trichotomy u u₀ with huu₀ | rfl | hu₀u
    · let lam : ℝ := u / u₀
      have hlam0 : 0 < lam := div_pos hu_pos hu₀_pos
      have hlam1 : lam < 1 := (div_lt_one hu₀_pos).mpr huu₀
      have hcomb : lam * u₀ + (1 - lam) * 0 = u := by
        dsimp [lam]
        field_simp [hu₀_pos.ne']
        ring
      have hj := hψ u₀ hu₀ 0 h0 lam hlam0 hlam1
      rw [hcomb] at hj
      rw [hj]
      dsimp [lam]
      field_simp [hu₀_pos.ne']
      ring
    · field_simp [hu₀_pos.ne']
      ring
    · let lam : ℝ := u₀ / u
      have hlam0 : 0 < lam := div_pos hu₀_pos hu_pos
      have hlam1 : lam < 1 := (div_lt_one hu_pos).mpr hu₀u
      have hcomb : lam * u + (1 - lam) * 0 = u₀ := by
        dsimp [lam]
        field_simp [hu_pos.ne']
        ring
      have hj := hψ u hu 0 h0 lam hlam0 hlam1
      rw [hcomb] at hj
      have hsolve : lam * ψ u = lam * (((ψ u₀ - ψ 0) / u₀) * u + ψ 0) := by
        calc lam * ψ u = ψ u₀ - (1 - lam) * ψ 0 := by linarith
          _ = lam * (((ψ u₀ - ψ 0) / u₀) * u + ψ 0) := by
            dsimp [lam]
            field_simp [hu₀_pos.ne', hu_pos.ne']
            ring
      exact mul_left_cancel₀ hlam0.ne' hsolve

private lemma jensen_on_interval_affine {J : Set ℝ} {ψ : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ J) {u₀ : ℝ} (hu₀ : u₀ ∈ J) (hu₀_ne : u₀ ≠ 0)
    (hψ : ∀ x ∈ J, ∀ y ∈ J, ∀ lam : ℝ, 0 < lam → lam < 1 →
      ψ (lam * x + (1 - lam) * y) = lam * ψ x + (1 - lam) * ψ y) :
    ∀ u ∈ J, ψ u = ((ψ u₀ - ψ 0) / u₀) * u + ψ 0 := by
  rcases lt_or_gt_of_ne hu₀_ne with hu₀_neg | hu₀_pos
  · let J' : Set ℝ := Neg.neg '' J
    let ψ' : ℝ → ℝ := fun v ↦ ψ (-v)
    have h0' : (0 : ℝ) ∈ J' := ⟨0, h0, neg_zero⟩
    have hu₀' : -u₀ ∈ J' := ⟨u₀, hu₀, rfl⟩
    have hψ' : ∀ x ∈ J', ∀ y ∈ J', ∀ lam : ℝ, 0 < lam → lam < 1 →
        ψ' (lam * x + (1 - lam) * y) = lam * ψ' x + (1 - lam) * ψ' y := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ lam hlam0 hlam1
      have harg : -(lam * -x + (1 - lam) * -y) = lam * x + (1 - lam) * y := by ring
      dsimp only [ψ']
      rw [neg_neg, neg_neg, harg]
      exact hψ x hx y hy lam hlam0 hlam1
    have haff := jensen_on_interval_affine_of_pos h0' hu₀' (neg_pos.mpr hu₀_neg) hψ'
    intro u hu
    have hu_eq := haff (-u) ⟨u, hu, rfl⟩
    dsimp only [ψ'] at hu_eq
    rw [neg_neg, neg_zero] at hu_eq
    rw [hu_eq]
    field_simp [hu₀_ne]
  · exact jensen_on_interval_affine_of_pos h0 hu₀ hu₀_pos hψ

private lemma continuous_additive_eq_mul_one {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_add : ∀ s t : ℝ, F (s + t) = F s + F t) (s : ℝ) :
    F s = s * F 1 := by
  let fHom : ℝ →+ ℝ := AddMonoidHom.mk' F hF_add
  have h := map_real_smul fHom hF_cont s 1
  change F (s • 1) = s • F 1 at h
  simpa only [smul_eq_mul, mul_one] using h

private lemma binary_scaling_invariant_classification {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hb : ∀ x y lam c : ℝ, 0 < x → 0 < y → 0 < lam → lam < 1 → 0 < c →
      Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) =
        c * Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y)) :
    ∃ (a b p : ℝ), a ≠ 0 ∧
      ∀ t > 0, g t = if p = 0 then a * Real.log t + b else a * t ^ p + b := by
  let g₁ : ℝ → ℝ := fun t ↦ g t - g 1
  have hg_inj : Set.InjOn g (Set.Ioi 0) := hg_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hg₁_cont : ContinuousOn g₁ (Set.Ioi 0) := hg_cont.sub continuousOn_const
  have hg₁_mono : StrictMonoOn g₁ (Set.Ioi 0) ∨ StrictAntiOn g₁ (Set.Ioi 0) :=
    hg_mono.elim (fun h ↦ Or.inl fun _ hx _ hy hxy ↦ sub_lt_sub_right (h hx hy hxy) (g 1))
      (fun h ↦ Or.inr fun _ hx _ hy hxy ↦ sub_lt_sub_right (h hx hy hxy) (g 1))
  have hg₁_inj : Set.InjOn g₁ (Set.Ioi 0) := hg₁_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hg₁_one : g₁ 1 = 0 := sub_self (g 1)
  have hImg_conv : Convex ℝ (g '' Set.Ioi 0) :=
    ((convex_Ioi 0).isPreconnected.image g hg_cont).convex
  let J : Set ℝ := g₁ '' Set.Ioi 0
  have hJ_conv : Convex ℝ J := ((convex_Ioi 0).isPreconnected.image g₁ hg₁_cont).convex
  have hg₁_hom : ∀ x y lam c : ℝ, 0 < x → 0 < y → 0 < lam → lam < 1 → 0 < c →
      Real.invOnSet g₁ (Set.Ioi 0) (lam * g₁ (c * x) + (1 - lam) * g₁ (c * y)) =
        c * Real.invOnSet g₁ (Set.Ioi 0) (lam * g₁ x + (1 - lam) * g₁ y) := by
    intro x y lam c hx hy hlam0 hlam1 hc
    have hmem1 : lam * g (c * x) + (1 - lam) * g (c * y) ∈ g '' Set.Ioi 0 := by
      simpa only [smul_eq_mul] using
        hImg_conv ⟨c * x, mul_pos hc hx, rfl⟩ ⟨c * y, mul_pos hc hy, rfl⟩
          hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
    obtain ⟨z₁, hz₁_pos, hz₁_eq⟩ := hmem1
    have hmem2 : lam * g x + (1 - lam) * g y ∈ g '' Set.Ioi 0 := by
      simpa only [smul_eq_mul] using
        hImg_conv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
    obtain ⟨z₂, hz₂_pos, hz₂_eq⟩ := hmem2
    have h_arg1 : lam * g₁ (c * x) + (1 - lam) * g₁ (c * y) = g₁ z₁ := by
      simp only [g₁]
      linarith [hz₁_eq]
    have h_arg2 : lam * g₁ x + (1 - lam) * g₁ y = g₁ z₂ := by
      simp only [g₁]
      linarith [hz₂_eq]
    rw [h_arg1, h_arg2, Real.invOnSet_apply_of_injOn hg₁_inj hz₁_pos,
      Real.invOnSet_apply_of_injOn hg₁_inj hz₂_pos]
    have hb_xy := hb x y lam c hx hy hlam0 hlam1 hc
    rw [← hz₁_eq, ← hz₂_eq, Real.invOnSet_apply_of_injOn hg_inj hz₁_pos,
      Real.invOnSet_apply_of_injOn hg_inj hz₂_pos] at hb_xy
    exact hb_xy
  let ψ : ℝ → ℝ → ℝ := fun c u ↦ g₁ (c * Real.invOnSet g₁ (Set.Ioi 0) u)
  have hψ_jensen : ∀ c : ℝ, 0 < c → ∀ u₁ ∈ J, ∀ u₂ ∈ J, ∀ lam : ℝ, 0 < lam → lam < 1 →
      ψ c (lam * u₁ + (1 - lam) * u₂) = lam * ψ c u₁ + (1 - lam) * ψ c u₂ := by
    rintro c hc _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ lam hlam0 hlam1
    have hψ1 : ψ c (g₁ x₁) = g₁ (c * x₁) := by
      dsimp [ψ]
      rw [Real.invOnSet_apply_of_injOn hg₁_inj hx₁]
    have hψ2 : ψ c (g₁ x₂) = g₁ (c * x₂) := by
      dsimp [ψ]
      rw [Real.invOnSet_apply_of_injOn hg₁_inj hx₂]
    have hmem : lam * g₁ (c * x₁) + (1 - lam) * g₁ (c * x₂) ∈ J := by
      simpa only [smul_eq_mul] using
        hJ_conv ⟨c * x₁, mul_pos hc hx₁, rfl⟩ ⟨c * x₂, mul_pos hc hx₂, rfl⟩
          hlam0.le (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)
    rw [hψ1, hψ2, ← Real.apply_invOnSet_of_mem_image hmem,
      hg₁_hom x₁ x₂ lam c hx₁ hx₂ hlam0 hlam1 hc]
  have h0_mem : (0 : ℝ) ∈ J := ⟨1, one_pos, hg₁_one⟩
  let u₀ : ℝ := g₁ 2
  have hu₀_mem : u₀ ∈ J := ⟨2, two_pos, rfl⟩
  have hu₀_ne : u₀ ≠ 0 := by
    dsimp [u₀]
    rw [← hg₁_one]
    exact hg₁_inj.ne two_pos one_pos (by norm_num)
  have hψ_zero : ∀ c : ℝ, 0 < c → ψ c 0 = g₁ c := by
    intro c _
    have hinv0 : Real.invOnSet g₁ (Set.Ioi 0) 0 = 1 := by
      calc Real.invOnSet g₁ (Set.Ioi 0) 0
          = Real.invOnSet g₁ (Set.Ioi 0) (g₁ 1) := by rw [hg₁_one]
        _ = 1 := Real.invOnSet_apply_of_injOn hg₁_inj one_pos
    dsimp [ψ]
    rw [hinv0, mul_one]
  let α : ℝ → ℝ := fun c ↦ (ψ c u₀ - g₁ c) / u₀
  have h_func : ∀ c x : ℝ, 0 < c → 0 < x → g₁ (c * x) = α c * g₁ x + g₁ c := by
    intro c x hc hx
    have haff := jensen_on_interval_affine h0_mem hu₀_mem hu₀_ne (hψ_jensen c hc) (g₁ x)
      ⟨x, hx, rfl⟩
    rw [hψ_zero c hc] at haff
    have hψx : ψ c (g₁ x) = g₁ (c * x) := by
      dsimp [ψ]
      rw [Real.invOnSet_apply_of_injOn hg₁_inj hx]
    rwa [hψx] at haff
  have hα_pos : ∀ c : ℝ, 0 < c → 0 < α c := by
    intro c hc
    have h12 : g₁ (c * 2) - g₁ (c * 1) = α c * u₀ := by
      rw [h_func c 2 hc two_pos, h_func c 1 hc one_pos, hg₁_one, mul_zero, zero_add]
      ring
    rcases hg₁_mono with hg₁ | hg₁
    · have hlt1 : 0 < g₁ (c * 2) - g₁ (c * 1) :=
        sub_pos.mpr (hg₁ (mul_pos hc one_pos) (mul_pos hc two_pos) (by linarith))
      have hlt2 : 0 < u₀ := by
        dsimp [u₀]
        rw [← hg₁_one]
        exact hg₁ one_pos two_pos one_lt_two
      rw [h12] at hlt1
      nlinarith
    · have hlt1 : g₁ (c * 2) - g₁ (c * 1) < 0 :=
        sub_neg.mpr (hg₁ (mul_pos hc one_pos) (mul_pos hc two_pos) (by linarith))
      have hlt2 : u₀ < 0 := by
        dsimp [u₀]
        rw [← hg₁_one]
        exact hg₁ one_pos two_pos one_lt_two
      rw [h12] at hlt1
      nlinarith
  let k : ℝ := (α 2 - 1) / u₀
  have hα_eq : ∀ c : ℝ, 0 < c → α c = 1 + k * g₁ c := by
    intro c hc
    have hsymm : α c * g₁ 2 + g₁ c = α 2 * g₁ c + g₁ 2 := by
      rw [← h_func c 2 hc two_pos, ← h_func 2 c two_pos hc, mul_comm c 2]
    dsimp [k, u₀]
    change g₁ 2 ≠ 0 at hu₀_ne
    field_simp [hu₀_ne]
    linarith
  by_cases hk : k = 0
  · let F : ℝ → ℝ := fun s ↦ g₁ (Real.exp s)
    have hF_cont : Continuous F :=
      hg₁_cont.comp_continuous Real.continuous_exp (fun s ↦ Real.exp_pos s)
    have hF_add : ∀ s t : ℝ, F (s + t) = F s + F t := by
      intro s t
      dsimp [F]
      rw [Real.exp_add, h_func (Real.exp s) (Real.exp t) (Real.exp_pos s) (Real.exp_pos t),
        hα_eq (Real.exp s) (Real.exp_pos s), hk, zero_mul, add_zero, one_mul, add_comm]
    have hF_lin : ∀ s : ℝ, F s = s * F 1 := continuous_additive_eq_mul_one hF_cont hF_add
    have ha_ne : F 1 ≠ 0 := by
      dsimp [F]
      rw [← hg₁_one]
      exact hg₁_inj.ne (Real.exp_pos 1) one_pos (Real.one_lt_exp_iff.mpr one_pos).ne'
    refine ⟨F 1, g 1, 0, ha_ne, fun t ht ↦ ?_⟩
    simp only [↓reduceIte]
    have ht_eq : g₁ t = F 1 * Real.log t := by
      calc g₁ t = g₁ (Real.exp (Real.log t)) := by rw [Real.exp_log ht]
        _ = F (Real.log t) := rfl
        _ = Real.log t * F 1 := hF_lin (Real.log t)
        _ = F 1 * Real.log t := mul_comm _ _
    have hg_split : g t = g₁ t + g 1 := by simp [g₁]
    rw [hg_split, ht_eq]
  · let Φ : ℝ → ℝ := fun t ↦ 1 + k * g₁ t
    have hΦ_pos : ∀ t : ℝ, 0 < t → 0 < Φ t := fun t ht ↦ by
      dsimp [Φ]
      rw [← hα_eq t ht]
      exact hα_pos t ht
    have hΦ_cont : ContinuousOn Φ (Set.Ioi 0) :=
      continuousOn_const.add (continuousOn_const.mul hg₁_cont)
    have hΦ_mul : ∀ c x : ℝ, 0 < c → 0 < x → Φ (c * x) = Φ c * Φ x := by
      intro c x hc hx
      dsimp [Φ]
      rw [h_func c x hc hx, hα_eq c hc]
      ring
    let F : ℝ → ℝ := fun s ↦ Real.log (Φ (Real.exp s))
    have hF_cont : Continuous F :=
      (hΦ_cont.comp_continuous Real.continuous_exp (fun s ↦ Real.exp_pos s)).log
        (fun s ↦ (hΦ_pos (Real.exp s) (Real.exp_pos s)).ne')
    have hF_add : ∀ s t : ℝ, F (s + t) = F s + F t := by
      intro s t
      dsimp [F]
      rw [Real.exp_add, hΦ_mul (Real.exp s) (Real.exp t) (Real.exp_pos s) (Real.exp_pos t),
        Real.log_mul (hΦ_pos (Real.exp s) (Real.exp_pos s)).ne'
          (hΦ_pos (Real.exp t) (Real.exp_pos t)).ne']
    have hF_lin : ∀ s : ℝ, F s = s * F 1 := continuous_additive_eq_mul_one hF_cont hF_add
    set p : ℝ := F 1
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h_exp1 : Φ (Real.exp 1) = 1 := by
        calc Φ (Real.exp 1) = Real.exp (Real.log (Φ (Real.exp 1))) :=
              (Real.exp_log (hΦ_pos (Real.exp 1) (Real.exp_pos 1))).symm
          _ = Real.exp p := rfl
          _ = Real.exp 0 := by rw [hp0]
          _ = 1 := Real.exp_zero
      have h_one : Φ 1 = 1 := by simp [Φ, hg₁_one]
      have h_g1_eq : g₁ (Real.exp 1) = g₁ 1 := by
        have h12 : 1 + k * g₁ (Real.exp 1) = 1 + k * g₁ 1 := h_exp1.trans h_one.symm
        exact mul_left_cancel₀ hk (add_left_cancel h12)
      exact (Real.one_lt_exp_iff.mpr one_pos).ne' (hg₁_inj (Real.exp_pos 1) one_pos h_g1_eq)
    refine ⟨k⁻¹, g 1 - k⁻¹, p, inv_ne_zero hk, fun t ht ↦ ?_⟩
    simp only [hp_ne, ↓reduceIte]
    have hΦ_pow : Φ t = t ^ p := by
      calc Φ t = Real.exp (Real.log (Φ (Real.exp (Real.log t)))) := by
            rw [Real.exp_log ht, Real.exp_log (hΦ_pos t ht)]
        _ = Real.exp (F (Real.log t)) := rfl
        _ = Real.exp (Real.log t * p) := by rw [hF_lin (Real.log t)]
        _ = t ^ p := (Real.rpow_def_of_pos ht p).symm
    have hg_split : g t = k⁻¹ * Φ t + (g 1 - k⁻¹) := by
      dsimp [Φ, g₁]
      field_simp [hk]
      ring
    rw [hg_split, hΦ_pow]

/-- **Classification of positively homogeneous quasi-arithmetic means**: for a continuous,
strictly monotone (or strictly antitone) generator `g : ℝ → ℝ` on `(0, ∞)`, positive homogeneity
of `quasiArithmeticMean g` across all nonzero finite measure spaces, binary scaling invariance,
and representation of `g` on `(0, ∞)` by `a * Real.log t + b` or `a * t ^ p + b` (`a ≠ 0`) are
equivalent. -/
theorem quasiArithmeticMean_homogeneous_iff {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    List.TFAE
      [∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [NeZero μ] [IsFiniteMeasure μ]
        (c : ℝ), 0 < c → ∀ (f : α → ℝ), (∀ᵐ x ∂μ, 0 < f x) →
        Integrable (fun x ↦ g (f x)) μ → Integrable (fun x ↦ g (c * f x)) μ →
        quasiArithmeticMean g (fun x ↦ c * f x) μ = c * quasiArithmeticMean g f μ,
       ∀ x y lam c : ℝ, 0 < x → 0 < y → 0 < lam → lam < 1 → 0 < c →
        Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) =
          c * Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y),
       ∃ (a b p : ℝ), a ≠ 0 ∧
        ∀ t > 0, g t = if p = 0 then a * Real.log t + b else a * t ^ p + b] := by
  tfae_have 1 → 2 := by
    intro h_all x y lam c hx hy hlam0 hlam1 hc
    let μ : Measure (ULift.{u, 0} Bool) := twoPointULiftMeasure.{u} lam
    have hμ_ne : NeZero μ := twoPointULiftMeasure_neZero hlam0.le hlam1.le
    have hμ_fin : IsFiniteMeasure μ := twoPointULiftMeasure_isFiniteMeasure hlam0.le hlam1.le
    let f : ULift.{u, 0} Bool → ℝ := fun b ↦ if b.down then x else y
    have hf_pos : ∀ᵐ b ∂μ, 0 < f b :=
      Eventually.of_forall fun b ↦ by cases hb : b.down <;> simp [f, hb, hx, hy]
    have h_eq := h_all (ULift.{u, 0} Bool) μ c hc f hf_pos Integrable.of_finite Integrable.of_finite
    have hcf_eq : (fun b ↦ c * f b) = fun b ↦ if b.down then c * x else c * y := by
      ext b
      cases hb : b.down <;> simp [f, hb]
    rw [hcf_eq, twoPointULiftMeasure_quasiArithmeticMean g hlam0.le hlam1.le (c * x) (c * y),
      twoPointULiftMeasure_quasiArithmeticMean g hlam0.le hlam1.le x y,
      twoPointBoolMeasure_quasiArithmeticMean g hlam0.le hlam1.le (c * x) (c * y),
      twoPointBoolMeasure_quasiArithmeticMean g hlam0.le hlam1.le x y] at h_eq
    exact h_eq
  tfae_have 2 → 3 := binary_scaling_invariant_classification hg_cont hg_mono
  tfae_have 3 → 1 := by
    rintro ⟨a, b, p, ha, hg⟩ α _ μ _ _ c hc f hf_pos hgf_int hgcf_int
    have hcf_pos : ∀ᵐ x ∂μ, 0 < c * f x := hf_pos.mono fun _ hx ↦ mul_pos hc hx
    have hgp_int := integrable_powerGen_of_integrable ha hg hf_pos hgf_int
    rw [quasiArithmeticMean_eq_powerMean_of_generator ha hg hf_pos hgf_int,
      quasiArithmeticMean_eq_powerMean_of_generator ha hg hcf_pos hgcf_int,
      powerMean_const_mul p hc hf_pos hgp_int]
  tfae_finish

end HomogeneityClassification

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete harmonic-mean comparison witnesses on `(0, ∞)` and `Bool`:
1. For `g(t) = t` (`id`), `u ↦ u⁻¹` is strictly convex on `(0, ∞)` and `quasiArithmeticMean id`
   universally dominates `fun μ f ↦ powerMean μ (-1) f` with equality iff `f` is `μ`-a.e. constant.
2. For `g(t) = Real.log t`, `u ↦ Real.log u⁻¹` is strictly convex on `(0, ∞)` and
   `quasiArithmeticMean Real.log` (`= fun μ f ↦ powerMean μ 0 f`) universally dominates
   `fun μ f ↦ powerMean μ (-1) f` with equality iff `f` is `μ`-a.e. constant.
3. For `g(t) = t⁻¹`, `u ↦ (u⁻¹)⁻¹ = u` is concave on `(0, ∞)` so
   `powerMean μ (-1) f ≤ quasiArithmeticMean (fun t ↦ t⁻¹) f μ` holds universally, while
   `u ↦ (u⁻¹)⁻¹` is not strictly concave and equality holds for the non-constant function
   `f = (1, 2)` on `Bool`. -/
theorem harmonic_comparison_id_log_inv_witness :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u ↦ (id u⁻¹ : ℝ)) ∧
      StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u ↦ Real.log u⁻¹) ∧
      ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u⁻¹)⁻¹) ∧
      ¬ StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u⁻¹)⁻¹) ∧
      (let μ : Measure Bool :=
         (ENNReal.ofReal (1 / 2)) • Measure.dirac true +
           (ENNReal.ofReal (1 - 1 / 2)) • Measure.dirac false
       let f : Bool → ℝ := fun b ↦ if b then 1 else 2
       quasiArithmeticMean (fun t ↦ t⁻¹) f μ = powerMean μ (-1) f ∧
         ¬ ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c) := by
  have h_inv_sconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u⁻¹) := by
    have h_sq : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (2 : ℝ)) :=
      (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 2)).subset
        Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine ((strictConvexOn_perspective_iff _).mp h_sq).congr fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    dsimp only
    rw [Real.inv_rpow hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hu0.ne']
  have h_log_sconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u ↦ Real.log u⁻¹) :=
    strictConcaveOn_log_Ioi.neg.congr fun u _ ↦ (Real.log_inv u).symm
  have h_id_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u⁻¹)⁻¹) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [inv_inv, smul_eq_mul, le_refl]
  have h_not_sconc : ¬ StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u⁻¹)⁻¹) := by
    intro hsconc
    have hlt := hsconc.2 one_pos two_pos (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [inv_inv, smul_eq_mul] at hlt
    linarith
  refine ⟨h_inv_sconv, h_log_sconv, h_id_conc, h_not_sconc, ?_⟩
  intro μ f
  have hμ_eq : μ = twoPointBoolMeasure (1 / 2) := rfl
  rw [hμ_eq]
  have hμ_ne : NeZero (twoPointBoolMeasure (1 / 2)) :=
    twoPointBoolMeasure_neZero (by norm_num) (by norm_num)
  have hμ_fin : IsFiniteMeasure (twoPointBoolMeasure (1 / 2)) :=
    twoPointBoolMeasure_isFiniteMeasure (by norm_num) (by norm_num)
  have hf_pos : ∀ᵐ b ∂twoPointBoolMeasure (1 / 2), 0 < f b :=
    Eventually.of_forall fun b ↦ by cases b <;> norm_num [f]
  have h_gen : ∀ t > 0, (t⁻¹ : ℝ) =
      if (-1 : ℝ) = 0 then 1 * Real.log t + 0 else 1 * t ^ (-1 : ℝ) + 0 := by
    intro t _
    norm_num [Real.rpow_neg_one]
  refine ⟨quasiArithmeticMean_eq_powerMean_of_generator one_ne_zero h_gen hf_pos
      Integrable.of_finite, ?_⟩
  rintro ⟨c, _, hfc⟩
  exact twoPointBoolMeasure_not_ae_const (by norm_num) (by norm_num)
    (by norm_num [f] : f true ≠ f false) ⟨c, hfc⟩

end Witnesses

end MeasureTheory
