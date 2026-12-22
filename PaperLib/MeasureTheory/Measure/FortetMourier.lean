module

public import PaperLib.MeasureTheory.Measure.BoundedLipschitz
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The Fortet–Mourier Normed Space of Signed Measures

Develops the Fortet–Mourier (bounded-Lipschitz dual) normed space
`MeasureTheory.FortetMourierMeasure X` of finite signed Borel measures on a metric space `X`,
its partial order and Jordan decomposition, dual norm estimates against total variation,
lower semicontinuity of total variation, closedness of the positive cone, and continuous linear
pushforward and bounded-density operators, all proved under standard Lean axioms.

## Main declarations

- **Core carrier & Jordan/TV operations**: `MeasureTheory.FortetMourierMeasure`,
  `MeasureTheory.FortetMourierMeasure.ofSignedMeasure`,
  `MeasureTheory.FortetMourierMeasure.toRadonSignedMeasure`,
  `MeasureTheory.FortetMourierMeasure.ofRadonSignedMeasure`,
  `MeasureTheory.FortetMourierMeasure.ofMeasure`,
  `MeasureTheory.FortetMourierMeasure.ofFiniteMeasure`,
  `MeasureTheory.FortetMourierMeasure.dirac`,
  `MeasureTheory.FortetMourierMeasure.integral`,
  `MeasureTheory.FortetMourierMeasure.tvNorm`,
  `MeasureTheory.FortetMourierMeasure.posPart`,
  `MeasureTheory.FortetMourierMeasure.negPart`,
  `MeasureTheory.FortetMourierMeasure.map`,
  `MeasureTheory.FortetMourierMeasure.withDensityBounded`.
- **Fortet–Mourier normed space & positive cone**:
  `MeasureTheory.FortetMourierMeasure.instNormedAddCommGroup`,
  `MeasureTheory.FortetMourierMeasure.instNormedSpace`,
  `MeasureTheory.FortetMourierMeasure.instMeasurableSpace`,
  `MeasureTheory.FortetMourierMeasure.instBorelSpace`,
  `MeasureTheory.FortetMourierMeasure.abs_integral_boundedLipschitz_le`,
  `MeasureTheory.FortetMourierMeasure.norm_le_tvNorm`,
  `MeasureTheory.FortetMourierMeasure.norm_eq_tvNorm_of_nonneg`,
  `MeasureTheory.FortetMourierMeasure.tvNorm_eq_sSup_boundedLipschitz`,
  `MeasureTheory.FortetMourierMeasure.lowerSemicontinuous_tvNorm`,
  `MeasureTheory.FortetMourierMeasure.isClosed_nonneg`.
- **Continuous linear operators**:
  `MeasureTheory.FortetMourierMeasure.mapCLM`,
  `MeasureTheory.FortetMourierMeasure.withDensityBoundedCLM`,
  `MeasureTheory.FortetMourierMeasure.evalBLCLM`,
  `MeasureTheory.FortetMourierMeasure.ofRadonCLM`.

Following V. I. Bogachev,
*Measure Theory*, Vol. II, Chapter 8; R. M. Dudley, *Convergence of Baire measures*, Studia Math.
27 (1966, 251–268; C. Düll, P. Gwiazda, A. Marciniak-Czochra, and J. Skrzeczkowski, *Spaces of
Measures and their Applications to Structured Population Models*, Cambridge University Press, 2021).

- `def:mt-fm-signed-measure-space` — `MeasureTheory.FortetMourierMeasure`,
  `MeasureTheory.FortetMourierMeasure.integral`, `MeasureTheory.FortetMourierMeasure.tvNorm`,
  `MeasureTheory.FortetMourierMeasure.posPart`, `MeasureTheory.FortetMourierMeasure.negPart`.
- `thm:mt-fm-norm-and-cone` — `MeasureTheory.FortetMourierMeasure.instNormedAddCommGroup`,
  `MeasureTheory.FortetMourierMeasure.instNormedSpace`,
  `MeasureTheory.FortetMourierMeasure.abs_integral_boundedLipschitz_le`,
  `MeasureTheory.FortetMourierMeasure.norm_le_tvNorm`,
  `MeasureTheory.FortetMourierMeasure.norm_eq_tvNorm_of_nonneg`,
  `MeasureTheory.FortetMourierMeasure.tvNorm_eq_sSup_boundedLipschitz`,
  `MeasureTheory.FortetMourierMeasure.lowerSemicontinuous_tvNorm`,
  `MeasureTheory.FortetMourierMeasure.isClosed_nonneg`.
- `thm:mt-fm-operations` — `MeasureTheory.FortetMourierMeasure.map`,
  `MeasureTheory.FortetMourierMeasure.mapCLM`,
  `MeasureTheory.FortetMourierMeasure.withDensityBounded`,
  `MeasureTheory.FortetMourierMeasure.withDensityBoundedCLM`,
  `MeasureTheory.FortetMourierMeasure.norm_withDensityBounded_boundedLipschitz_le`.

## References

* Sander C. Hille, Rainey Lyons, Adrian Muntean, *Invariance properties of the solution operator
  for measure-valued semilinear transport equations*, arXiv:2501.18026 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

universe u v

namespace MeasureTheory

/-- Finite signed measures on `X`, equipped on Borel metric spaces with the dual Fortet–Mourier
(bounded-Lipschitz) norm. -/
structure FortetMourierMeasure (X : Type u) [MeasurableSpace X] where
  /-- Underlying `SignedMeasure X`. -/
  toSignedMeasure : SignedMeasure X

namespace FortetMourierMeasure

section MeasurableSpace

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

@[ext]
theorem ext {μ ν : FortetMourierMeasure X} (h : μ.toSignedMeasure = ν.toSignedMeasure) :
    μ = ν := by
  cases μ; cases ν; congr

/-- Wrap a `SignedMeasure X` as a `FortetMourierMeasure X`. -/
@[expose] def ofSignedMeasure (μ : SignedMeasure X) : FortetMourierMeasure X := ⟨μ⟩

theorem ofSignedMeasure_def (μ : SignedMeasure X) : ofSignedMeasure μ = ⟨μ⟩ := rfl

@[simp, grind =]
theorem toSignedMeasure_ofSignedMeasure (μ : SignedMeasure X) :
    (ofSignedMeasure μ).toSignedMeasure = μ := rfl

@[simp, grind =]
theorem ofSignedMeasure_toSignedMeasure (μ : FortetMourierMeasure X) :
    ofSignedMeasure μ.toSignedMeasure = μ := rfl

/-- View a `FortetMourierMeasure X` in the total-variation Banach lattice
`RadonSignedMeasure X`. -/
@[expose] def toRadonSignedMeasure (μ : FortetMourierMeasure X) : RadonSignedMeasure X :=
  RadonSignedMeasure.ofSignedMeasure μ.toSignedMeasure

theorem toRadonSignedMeasure_def (μ : FortetMourierMeasure X) :
    μ.toRadonSignedMeasure = RadonSignedMeasure.ofSignedMeasure μ.toSignedMeasure := rfl

@[simp, grind =]
theorem toSignedMeasure_toRadonSignedMeasure (μ : FortetMourierMeasure X) :
    μ.toRadonSignedMeasure.toSignedMeasure = μ.toSignedMeasure := by
  rw [toRadonSignedMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]

/-- View a `RadonSignedMeasure X` as a `FortetMourierMeasure X`. -/
@[expose] def ofRadonSignedMeasure (μ : RadonSignedMeasure X) : FortetMourierMeasure X :=
  ofSignedMeasure μ.toSignedMeasure

theorem ofRadonSignedMeasure_def (μ : RadonSignedMeasure X) :
    ofRadonSignedMeasure μ = ofSignedMeasure μ.toSignedMeasure := rfl

@[simp, grind =]
theorem toRadonSignedMeasure_ofRadonSignedMeasure (μ : RadonSignedMeasure X) :
    (ofRadonSignedMeasure μ).toRadonSignedMeasure = μ := by
  rw [ofRadonSignedMeasure_def, toRadonSignedMeasure_def, toSignedMeasure_ofSignedMeasure,
    RadonSignedMeasure.ofSignedMeasure_toSignedMeasure]

@[simp, grind =]
theorem ofRadonSignedMeasure_toRadonSignedMeasure (μ : FortetMourierMeasure X) :
    ofRadonSignedMeasure μ.toRadonSignedMeasure = μ := by
  rw [ofRadonSignedMeasure_def, toSignedMeasure_toRadonSignedMeasure,
    ofSignedMeasure_toSignedMeasure]

/-- Set-evaluation `FunLike` instance on `FortetMourierMeasure X`. -/
instance instFunLike : FunLike (FortetMourierMeasure X) (Set X) ℝ where
  coe μ := ⇑μ.toSignedMeasure
  coe_injective _ _ h := ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem coe_toSignedMeasure (μ : FortetMourierMeasure X) (s : Set X) :
    μ.toSignedMeasure s = μ s := rfl

@[simp, grind =]
theorem ofSignedMeasure_apply (μ : SignedMeasure X) (s : Set X) :
    ofSignedMeasure μ s = μ s := rfl

@[simp, grind =]
theorem toRadonSignedMeasure_apply (μ : FortetMourierMeasure X) (s : Set X) :
    μ.toRadonSignedMeasure s = μ s := by
  rw [toRadonSignedMeasure_def, RadonSignedMeasure.ofSignedMeasure_apply, coe_toSignedMeasure]

@[simp, grind =]
theorem ofRadonSignedMeasure_apply (μ : RadonSignedMeasure X) (s : Set X) :
    ofRadonSignedMeasure μ s = μ s := by
  rw [ofRadonSignedMeasure_def, ofSignedMeasure_apply, RadonSignedMeasure.coe_toSignedMeasure]

theorem ext_of_forall_measurableSet {μ ν : FortetMourierMeasure X}
    (h : ∀ s : Set X, MeasurableSet s → μ s = ν s) : μ = ν :=
  ext (VectorMeasure.ext h)

/-- Embed a finite positive measure into `FortetMourierMeasure X`. -/
@[expose] def ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] : FortetMourierMeasure X :=
  ofSignedMeasure ρ.toSignedMeasure

theorem ofMeasure_def (ρ : Measure X) [IsFiniteMeasure ρ] :
    ofMeasure ρ = ofSignedMeasure ρ.toSignedMeasure := rfl

@[simp]
theorem ofMeasure_apply {ρ : Measure X} [IsFiniteMeasure ρ] {s : Set X} (hs : MeasurableSet s) :
    ofMeasure ρ s = ρ.real s := by
  rw [ofMeasure_def, ofSignedMeasure_apply]
  exact Measure.toSignedMeasure_apply_measurable hs

@[simp, grind =]
theorem toRadonSignedMeasure_ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] :
    (ofMeasure ρ).toRadonSignedMeasure = RadonSignedMeasure.ofMeasure ρ := by
  rw [toRadonSignedMeasure_def, ofMeasure_def, RadonSignedMeasure.ofMeasure_def]; rfl

/-- Embed a bundled `FiniteMeasure X` into `FortetMourierMeasure X`. -/
@[expose] def ofFiniteMeasure (ρ : FiniteMeasure X) : FortetMourierMeasure X :=
  ofMeasure (ρ : Measure X)

theorem ofFiniteMeasure_def (ρ : FiniteMeasure X) :
    ofFiniteMeasure ρ = ofMeasure (ρ : Measure X) := rfl

@[simp]
theorem ofFiniteMeasure_apply (ρ : FiniteMeasure X) {s : Set X} (hs : MeasurableSet s) :
    ofFiniteMeasure ρ s = (ρ : Measure X).real s :=
  ofMeasure_apply hs

theorem injective_ofFiniteMeasure : Function.Injective (ofFiniteMeasure (X := X)) := by
  intro ρ₁ ρ₂ h
  ext s hs
  have hs' : ofFiniteMeasure ρ₁ s = ofFiniteMeasure ρ₂ s := congrArg (· s) h
  rw [ofFiniteMeasure_apply ρ₁ hs, ofFiniteMeasure_apply ρ₂ hs, measureReal_def,
    measureReal_def, ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hs'
  exact mod_cast hs'

/-- Dirac point mass as an element of `FortetMourierMeasure X`. -/
@[expose] def dirac (x : X) : FortetMourierMeasure X := ofMeasure (Measure.dirac x)

theorem dirac_def (x : X) : dirac x = ofMeasure (Measure.dirac x) := rfl

@[simp]
theorem dirac_apply (x : X) {s : Set X} (hs : MeasurableSet s) :
    dirac x s = s.indicator 1 x := by
  have h : (dirac x).toRadonSignedMeasure = RadonSignedMeasure.dirac x := by
    rw [dirac_def, toRadonSignedMeasure_ofMeasure, RadonSignedMeasure.dirac_def]
  rw [← toRadonSignedMeasure_apply, h, RadonSignedMeasure.dirac_apply x hs]

/-- Additive commutative group structure on `FortetMourierMeasure X`. -/
instance instAddCommGroup : AddCommGroup (FortetMourierMeasure X) where
  zero := ⟨0⟩
  add μ ν := ⟨μ.toSignedMeasure + ν.toSignedMeasure⟩
  neg μ := ⟨-μ.toSignedMeasure⟩
  sub μ ν := ⟨μ.toSignedMeasure - ν.toSignedMeasure⟩
  nsmul n μ := ⟨n • μ.toSignedMeasure⟩
  zsmul z μ := ⟨z • μ.toSignedMeasure⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n μ := ext (by
    change (Int.ofNat n.succ) • μ.toSignedMeasure =
      (Int.ofNat n) • μ.toSignedMeasure + μ.toSignedMeasure
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n μ := ext (by
    change (Int.negSucc n) • μ.toSignedMeasure = -((Int.ofNat n.succ) • μ.toSignedMeasure)
    rw [negSucc_zsmul]; rfl)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Real vector space structure on `FortetMourierMeasure X`. -/
instance instModule : Module ℝ (FortetMourierMeasure X) where
  smul c μ := ⟨c • μ.toSignedMeasure⟩
  one_smul _ := ext (one_smul ℝ _)
  mul_smul a b _ := ext (mul_smul a b _)
  smul_zero a := ext (smul_zero a)
  smul_add a _ _ := ext (smul_add a _ _)
  add_smul a b _ := ext (add_smul a b _)
  zero_smul _ := ext (zero_smul ℝ _)

@[simp, grind =] theorem toSignedMeasure_zero :
    (0 : FortetMourierMeasure X).toSignedMeasure = 0 := rfl

@[simp, grind =] theorem toSignedMeasure_add (μ ν : FortetMourierMeasure X) :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := rfl

@[simp, grind =] theorem toSignedMeasure_neg (μ : FortetMourierMeasure X) :
    (-μ).toSignedMeasure = -μ.toSignedMeasure := rfl

@[simp, grind =] theorem toSignedMeasure_sub (μ ν : FortetMourierMeasure X) :
    (μ - ν).toSignedMeasure = μ.toSignedMeasure - ν.toSignedMeasure := rfl

@[simp, grind =] theorem toSignedMeasure_smul (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).toSignedMeasure = c • μ.toSignedMeasure := rfl

@[simp, grind =] theorem zero_apply (s : Set X) : (0 : FortetMourierMeasure X) s = 0 := rfl

@[simp, grind =] theorem add_apply (μ ν : FortetMourierMeasure X) (s : Set X) :
    (μ + ν) s = μ s + ν s := rfl

@[simp, grind =] theorem neg_apply (μ : FortetMourierMeasure X) (s : Set X) : (-μ) s = -μ s := rfl

@[simp, grind =] theorem sub_apply (μ ν : FortetMourierMeasure X) (s : Set X) :
    (μ - ν) s = μ s - ν s := rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (μ : FortetMourierMeasure X) (s : Set X) :
    (c • μ) s = c * μ s := rfl

@[simp, grind =] theorem toRadonSignedMeasure_zero :
    (0 : FortetMourierMeasure X).toRadonSignedMeasure = 0 := by ext s; simp

@[simp, grind =] theorem toRadonSignedMeasure_add (μ ν : FortetMourierMeasure X) :
    (μ + ν).toRadonSignedMeasure = μ.toRadonSignedMeasure + ν.toRadonSignedMeasure := by
  ext s; simp

@[simp, grind =] theorem toRadonSignedMeasure_neg (μ : FortetMourierMeasure X) :
    (-μ).toRadonSignedMeasure = -μ.toRadonSignedMeasure := by ext s; simp

@[simp, grind =] theorem toRadonSignedMeasure_sub (μ ν : FortetMourierMeasure X) :
    (μ - ν).toRadonSignedMeasure = μ.toRadonSignedMeasure - ν.toRadonSignedMeasure := by
  ext s; simp

@[simp, grind =] theorem toRadonSignedMeasure_smul (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).toRadonSignedMeasure = c • μ.toRadonSignedMeasure := by ext s; simp

@[simp, grind =] theorem ofRadonSignedMeasure_zero :
    ofRadonSignedMeasure (0 : RadonSignedMeasure X) = 0 := by
  ext s hs; simp

@[simp, grind =] theorem ofRadonSignedMeasure_add (μ ν : RadonSignedMeasure X) :
    ofRadonSignedMeasure (μ + ν) = ofRadonSignedMeasure μ + ofRadonSignedMeasure ν := by
  ext s hs; simp

@[simp, grind =] theorem ofRadonSignedMeasure_neg (μ : RadonSignedMeasure X) :
    ofRadonSignedMeasure (-μ) = -ofRadonSignedMeasure μ := by
  ext s hs; simp

@[simp, grind =] theorem ofRadonSignedMeasure_sub (μ ν : RadonSignedMeasure X) :
    ofRadonSignedMeasure (μ - ν) = ofRadonSignedMeasure μ - ofRadonSignedMeasure ν := by
  ext s hs; simp

@[simp, grind =] theorem ofRadonSignedMeasure_smul (c : ℝ) (μ : RadonSignedMeasure X) :
    ofRadonSignedMeasure (c • μ) = c • ofRadonSignedMeasure μ := by
  ext s hs; simp

@[simp]
theorem ofFiniteMeasure_zero : ofFiniteMeasure (0 : FiniteMeasure X) = 0 :=
  ext_of_forall_measurableSet fun _ hs ↦ by simp [hs]

theorem ofFiniteMeasure_smul (c : ℝ≥0) (ρ : FiniteMeasure X) :
    ofFiniteMeasure (c • ρ) = (c : ℝ) • ofFiniteMeasure ρ :=
  ext_of_forall_measurableSet fun _ hs ↦ by simp [hs, measureReal_def, ENNReal.toReal_mul]

/-- Integration pairing of `μ : FortetMourierMeasure X` with `f : X → ℝ` via its Jordan parts. -/
@[expose] def integral (μ : FortetMourierMeasure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
    ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart

theorem integral_def (μ : FortetMourierMeasure X) (f : X → ℝ) :
    μ.integral f = ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := rfl

/-- Total variation norm functional on `FortetMourierMeasure X`. -/
@[expose] def tvNorm (μ : FortetMourierMeasure X) : ℝ :=
  ‖RadonSignedMeasure.ofSignedMeasure μ.toSignedMeasure‖

theorem tvNorm_def (μ : FortetMourierMeasure X) :
    μ.tvNorm = ‖RadonSignedMeasure.ofSignedMeasure μ.toSignedMeasure‖ := rfl

@[simp, grind =]
theorem norm_toRadonSignedMeasure (μ : FortetMourierMeasure X) :
    ‖μ.toRadonSignedMeasure‖ = μ.tvNorm := rfl

theorem tvNorm_nonneg (μ : FortetMourierMeasure X) : 0 ≤ μ.tvNorm := norm_nonneg _

@[simp, grind =] theorem tvNorm_zero : (0 : FortetMourierMeasure X).tvNorm = 0 := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_zero, norm_zero]

@[simp, grind =] theorem tvNorm_neg (μ : FortetMourierMeasure X) : (-μ).tvNorm = μ.tvNorm := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_neg, norm_neg, norm_toRadonSignedMeasure]

theorem tvNorm_add_le (μ ν : FortetMourierMeasure X) : (μ + ν).tvNorm ≤ μ.tvNorm + ν.tvNorm := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_add]; exact norm_add_le _ _

@[simp, grind =] theorem tvNorm_smul (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).tvNorm = |c| * μ.tvNorm := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_smul, norm_smul, Real.norm_eq_abs,
    norm_toRadonSignedMeasure]

@[simp] theorem tvNorm_ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] :
    (ofMeasure ρ).tvNorm = ρ.real Set.univ := by
  rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_ofMeasure,
    RadonSignedMeasure.norm_ofMeasure]

@[simp] theorem tvNorm_ofFiniteMeasure (ρ : FiniteMeasure X) :
    (ofFiniteMeasure ρ).tvNorm = (ρ : Measure X).real Set.univ :=
  tvNorm_ofMeasure (ρ : Measure X)

@[simp] theorem tvNorm_dirac (x : X) : (dirac x).tvNorm = 1 := by
  rw [dirac_def, tvNorm_ofMeasure, measureReal_def]; simp

/-- Setwise partial order on `FortetMourierMeasure X` over measurable sets. -/
instance instPartialOrder : PartialOrder (FortetMourierMeasure X) :=
  PartialOrder.lift toRadonSignedMeasure fun _ _ h ↦
    ext (by simpa using congrArg RadonSignedMeasure.toSignedMeasure h)

@[simp, grind =]
theorem le_iff {μ ν : FortetMourierMeasure X} :
    μ ≤ ν ↔ ∀ s : Set X, MeasurableSet s → μ s ≤ ν s := by
  change μ.toRadonSignedMeasure ≤ ν.toRadonSignedMeasure ↔ _
  simp [RadonSignedMeasure.le_iff]

theorem nonneg_iff {μ : FortetMourierMeasure X} :
    0 ≤ μ ↔ ∀ s : Set X, MeasurableSet s → 0 ≤ μ s := by
  simp

theorem ofMeasure_nonneg (ρ : Measure X) [IsFiniteMeasure ρ] : 0 ≤ ofMeasure ρ :=
  nonneg_iff.mpr fun _ hs ↦ by rw [ofMeasure_apply hs]; exact measureReal_nonneg

theorem ofFiniteMeasure_nonneg (ρ : FiniteMeasure X) : 0 ≤ ofFiniteMeasure ρ :=
  ofMeasure_nonneg (ρ : Measure X)

theorem add_nonneg {μ ν : FortetMourierMeasure X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) : 0 ≤ μ + ν :=
  nonneg_iff.mpr fun s hs ↦ by
    rw [add_apply]; exact _root_.add_nonneg (nonneg_iff.mp hμ s hs) (nonneg_iff.mp hν s hs)

theorem smul_nonneg {c : ℝ} {μ : FortetMourierMeasure X} (hc : 0 ≤ c) (hμ : 0 ≤ μ) :
    0 ≤ c • μ :=
  nonneg_iff.mpr fun s hs ↦ by
    rw [smul_apply]; exact mul_nonneg hc (nonneg_iff.mp hμ s hs)

/-- Positive Jordan part of a `FortetMourierMeasure X`. -/
@[expose] def posPart (μ : FortetMourierMeasure X) : FortetMourierMeasure X :=
  ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart

/-- Negative Jordan part of a `FortetMourierMeasure X`. -/
@[expose] def negPart (μ : FortetMourierMeasure X) : FortetMourierMeasure X :=
  ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart

theorem posPart_def (μ : FortetMourierMeasure X) :
    μ.posPart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart := rfl

theorem negPart_def (μ : FortetMourierMeasure X) :
    μ.negPart = ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart := rfl

theorem posPart_nonneg (μ : FortetMourierMeasure X) : 0 ≤ μ.posPart := ofMeasure_nonneg _

theorem negPart_nonneg (μ : FortetMourierMeasure X) : 0 ≤ μ.negPart := ofMeasure_nonneg _

theorem posPart_sub_negPart (μ : FortetMourierMeasure X) : μ.posPart - μ.negPart = μ := by
  apply ext
  change μ.toSignedMeasure.toJordanDecomposition.toSignedMeasure = μ.toSignedMeasure
  exact μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition

private theorem apply_eq_posPart_sub_negPart (μ : FortetMourierMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    μ s = μ.toSignedMeasure.toJordanDecomposition.posPart.real s -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real s := by
  conv_lhs =>
    change μ.toSignedMeasure s
    rw [← μ.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
  change (μ.toSignedMeasure.toJordanDecomposition.posPart.toSignedMeasure -
    μ.toSignedMeasure.toJordanDecomposition.negPart.toSignedMeasure) s = _
  rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def]

theorem tvNorm_eq_posPart_add_negPart (μ : FortetMourierMeasure X) :
    μ.tvNorm = μ.posPart Set.univ + μ.negPart Set.univ := by
  rw [tvNorm_def, RadonSignedMeasure.norm_ofSignedMeasure, SignedMeasure.radonNorm_def,
    SignedMeasure.totalVariation, measureReal_add_apply, posPart_def, negPart_def,
    ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ]

/-- If `0 ≤ μ`, then the negative Jordan part of `μ` vanishes. -/
theorem negPart_eq_zero_of_nonneg {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  have hrad : 0 ≤ μ.toRadonSignedMeasure :=
    RadonSignedMeasure.nonneg_iff.mpr fun s hs ↦ by
      rw [toRadonSignedMeasure_apply]; exact nonneg_iff.mp hμ s hs
  simpa using RadonSignedMeasure.negPart_eq_zero_of_nonneg hrad

theorem posPart_eq_self_of_nonneg {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) : μ.posPart = μ := by
  have hneg0 : μ.negPart = 0 := ext_of_forall_measurableSet fun s hs ↦ by
    rw [negPart_def, ofMeasure_apply hs, negPart_eq_zero_of_nonneg hμ, measureReal_zero,
      Pi.zero_apply, zero_apply]
  simpa [hneg0] using posPart_sub_negPart μ

theorem negPart_eq_zero_iff {μ : FortetMourierMeasure X} : μ.negPart = 0 ↔ 0 ≤ μ := by
  constructor
  · intro h
    rw [← posPart_sub_negPart μ, h, sub_zero]
    exact μ.posPart_nonneg
  · intro hμ
    exact ext_of_forall_measurableSet fun s hs ↦ by
      rw [negPart_def, ofMeasure_apply hs, negPart_eq_zero_of_nonneg hμ,
        measureReal_zero, Pi.zero_apply, zero_apply]

/-- For `0 ≤ μ`, the total variation equals `μ Set.univ`. -/
theorem tvNorm_eq_apply_univ_of_nonneg {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    μ.tvNorm = μ Set.univ := by
  have hneg0 : μ.negPart = 0 := negPart_eq_zero_iff.mpr hμ
  rw [tvNorm_eq_posPart_add_negPart, posPart_eq_self_of_nonneg hμ, hneg0, zero_apply, add_zero]

private theorem integrable_of_meas_bdd {ρ : Measure X} [IsFiniteMeasure ρ] {f : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) : Integrable f ρ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private theorem integral_eq_vectorMeasure {μ : FortetMourierMeasure X} {f : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    μ.integral f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] :=
  (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
    (integrable_of_meas_bdd hf_meas hf_bdd)).symm

@[simp, grind =]
theorem integral_zero (f : X → ℝ) : (0 : FortetMourierMeasure X).integral f = 0 := by
  rw [integral_def, toSignedMeasure_zero, SignedMeasure.toJordanDecomposition_zero]
  simp

@[simp, grind =]
theorem integral_neg (μ : FortetMourierMeasure X) (f : X → ℝ) :
    (-μ).integral f = -μ.integral f := by
  rw [integral_def, integral_def, toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart, neg_sub]

theorem integral_add {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (μ ν : FortetMourierMeasure X) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  rw [integral_eq_vectorMeasure hf_meas hf_bdd, integral_eq_vectorMeasure hf_meas hf_bdd,
    integral_eq_vectorMeasure hf_meas hf_bdd, toSignedMeasure_add,
    VectorMeasure.integral_add_vectorMeasure (integrable_of_meas_bdd hf_meas hf_bdd)
      (integrable_of_meas_bdd hf_meas hf_bdd)]

theorem integral_sub {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (μ ν : FortetMourierMeasure X) :
    (μ - ν).integral f = μ.integral f - ν.integral f := by
  rw [sub_eq_add_neg, integral_add hf_meas hf_bdd, integral_neg, sub_eq_add_neg]

theorem integral_smul {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).integral f = c * μ.integral f := by
  rw [integral_eq_vectorMeasure hf_meas hf_bdd, integral_eq_vectorMeasure hf_meas hf_bdd,
    toSignedMeasure_smul, VectorMeasure.integral_smul_vectorMeasure_mul]

theorem integral_add_right (μ : FortetMourierMeasure X) {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    μ.integral (f + g) = μ.integral f + μ.integral g := by
  rw [integral_def, integral_def, integral_def]
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add (integrable_of_meas_bdd hf_meas hf_bdd)
      (integrable_of_meas_bdd hg_meas hg_bdd),
    MeasureTheory.integral_add (integrable_of_meas_bdd hf_meas hf_bdd)
      (integrable_of_meas_bdd hg_meas hg_bdd)]
  ring

theorem integral_smul_right (μ : FortetMourierMeasure X) (c : ℝ) (f : X → ℝ) :
    μ.integral (fun x ↦ c * f x) = c * μ.integral f := by
  rw [integral_def, integral_def, integral_const_mul, integral_const_mul]; ring

theorem integral_neg_right (μ : FortetMourierMeasure X) (f : X → ℝ) :
    μ.integral (fun x ↦ -f x) = -μ.integral f := by
  simpa using μ.integral_smul_right (-1) f

@[simp]
theorem integral_ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] (f : X → ℝ) :
    (ofMeasure ρ).integral f = ∫ x, f x ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [integral_def, ofMeasure_def, toSignedMeasure_ofSignedMeasure, hjd]; simp

@[simp]
theorem integral_ofFiniteMeasure (ρ : FiniteMeasure X) (f : X → ℝ) :
    (ofFiniteMeasure ρ).integral f = ∫ x, f x ∂(ρ : Measure X) :=
  integral_ofMeasure (ρ : Measure X) f

@[simp]
theorem integral_dirac {x : X} {f : X → ℝ} (hf : Measurable f) :
    (dirac x).integral f = f x := by
  rw [dirac_def, integral_ofMeasure, MeasureTheory.integral_dirac' f x hf.stronglyMeasurable]

@[simp]
theorem integral_const (μ : FortetMourierMeasure X) (c : ℝ) :
    μ.integral (fun _ ↦ c) = c * μ Set.univ := by
  rw [integral_def, MeasureTheory.integral_const, MeasureTheory.integral_const,
    apply_eq_posPart_sub_negPart μ MeasurableSet.univ]
  simp only [smul_eq_mul]; ring

theorem integral_nonneg_of_nonneg {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.integral f := by
  rw [integral_def, negPart_eq_zero_of_nonneg hμ, MeasureTheory.integral_zero_measure, sub_zero]
  exact integral_nonneg hf

theorem integral_mono_of_le {μ ν : FortetMourierMeasure X} (hμν : μ ≤ ν) {f : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hf0 : ∀ x, 0 ≤ f x) :
    μ.integral f ≤ ν.integral f := by
  have hdiff : 0 ≤ ν - μ := nonneg_iff.mpr fun s hs ↦ by
    rw [sub_apply]; exact sub_nonneg.mpr (le_iff.mp hμν s hs)
  have h0 : 0 ≤ (ν - μ).integral f := integral_nonneg_of_nonneg hdiff hf0
  rwa [integral_sub hf_meas hf_bdd, sub_nonneg] at h0

/-- Total-variation bound `|μ.integral f| ≤ μ.tvNorm * C` for uniformly bounded `f`. -/
theorem abs_integral_le_tvNorm_mul (μ : FortetMourierMeasure X) {f : X → ℝ} {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ x, |f x| ≤ C) :
    |μ.integral f| ≤ μ.tvNorm * C := by
  have hbd (ρ : Measure X) [IsFiniteMeasure ρ] : ‖∫ x, f x ∂ρ‖ ≤ C * ρ.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hsum : μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ = μ.tvNorm := by
    rw [tvNorm_eq_posPart_add_negPart, posPart_def, negPart_def,
      ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ]
  have _ := hC₀
  calc |μ.integral f|
      ≤ ‖∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart‖ +
          ‖∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart‖ := by
        rw [integral_def, ← Real.norm_eq_abs]; exact norm_sub_le _ _
    _ ≤ C * μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
          C * μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ :=
        add_le_add (hbd _) (hbd _)
    _ = μ.tvNorm * C := by rw [← mul_add, hsum, mul_comm]

/-- Pushforward of a `FortetMourierMeasure X` along a measurable map `Φ : X → Y`. -/
@[expose] def map {Φ : X → Y} (_hΦ : Measurable Φ) (μ : FortetMourierMeasure X) :
    FortetMourierMeasure Y :=
  ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.map Φ) -
    ofMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.map Φ)

theorem map_def {Φ : X → Y} (hΦ : Measurable Φ) (μ : FortetMourierMeasure X) :
    μ.map hΦ = ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.map Φ) -
      ofMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.map Φ) := rfl

@[simp]
theorem map_apply {Φ : X → Y} (hΦ : Measurable Φ) (μ : FortetMourierMeasure X) {s : Set Y}
    (hs : MeasurableSet s) :
    μ.map hΦ s = μ (Φ ⁻¹' s) := by
  rw [map_def, sub_apply, ofMeasure_apply hs, ofMeasure_apply hs,
    measureReal_def, Measure.map_apply hΦ hs, measureReal_def, Measure.map_apply hΦ hs,
    ← measureReal_def, ← measureReal_def, apply_eq_posPart_sub_negPart μ (hΦ hs)]

@[simp]
theorem map_add {Φ : X → Y} (hΦ : Measurable Φ) (μ ν : FortetMourierMeasure X) :
    (μ + ν).map hΦ = μ.map hΦ + ν.map hΦ :=
  ext_of_forall_measurableSet fun _ hs ↦ by simp [hs]

@[simp]
theorem map_smul {Φ : X → Y} (hΦ : Measurable Φ) (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).map hΦ = c • μ.map hΦ :=
  ext_of_forall_measurableSet fun _ hs ↦ by simp [hs]

/-- Change-of-variables formula for `FortetMourierMeasure.map` against bounded measurable `f`. -/
theorem integral_map {Φ : X → Y} (hΦ : Measurable Φ) (μ : FortetMourierMeasure X) {f : Y → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) :
    (μ.map hΦ).integral f = μ.integral (f ∘ Φ) := by
  rw [map_def, integral_sub hf_meas hf_bdd, integral_ofMeasure, integral_ofMeasure,
    MeasureTheory.integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable,
    MeasureTheory.integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable, integral_def]
  rfl

/-- Pushforward contracts total variation: `(μ.map hΦ).tvNorm ≤ μ.tvNorm`. -/
theorem tvNorm_map_le {Φ : X → Y} (hΦ : Measurable Φ) (μ : FortetMourierMeasure X) :
    (μ.map hΦ).tvNorm ≤ μ.tvNorm := by
  rw [map_def]
  calc (ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.map Φ) -
          ofMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.map Φ)).tvNorm
      ≤ (ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.map Φ)).tvNorm +
          (ofMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.map Φ)).tvNorm := by
        simpa [sub_eq_add_neg] using
          tvNorm_add_le (ofMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.map Φ))
            (-ofMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.map Φ))
    _ = μ.tvNorm := by
        simp only [tvNorm_ofMeasure, measureReal_def, Measure.map_apply hΦ MeasurableSet.univ,
          preimage_univ]
        rw [← measureReal_def, ← measureReal_def, tvNorm_eq_posPart_add_negPart, posPart_def,
          negPart_def, ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ]

/-- Pushforward preserves nonnegativity of signed measures. -/
theorem map_nonneg {Φ : X → Y} (hΦ : Measurable Φ) {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    0 ≤ μ.map hΦ :=
  nonneg_iff.mpr fun _ hs ↦ by rw [map_apply hΦ μ hs]; exact nonneg_iff.mp hμ _ (hΦ hs)

/-- Multiplication of `μ : FortetMourierMeasure X` by a bounded measurable real density `g`. -/
@[expose] def withDensityBounded (g : X → ℝ) (_hg_meas : Measurable g)
    (_hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ : FortetMourierMeasure X) : FortetMourierMeasure X :=
  ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g -
    μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g)

theorem withDensityBounded_def (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ : FortetMourierMeasure X) :
    μ.withDensityBounded g hg_meas hg_bdd =
      ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g -
        μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g) := rfl

@[simp]
theorem withDensityBounded_apply (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ : FortetMourierMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    μ.withDensityBounded g hg_meas hg_bdd s =
      ∫ x in s, g x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x in s, g x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by
  rw [withDensityBounded_def, ofSignedMeasure_apply]
  change (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g) s -
    (μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g) s = _
  rw [withDensityᵥ_apply (integrable_of_meas_bdd hg_meas hg_bdd) hs,
    withDensityᵥ_apply (integrable_of_meas_bdd hg_meas hg_bdd) hs]

private theorem integral_ofSignedMeasure_withDensityᵥ_nonneg {ρ : Measure X} [IsFiniteMeasure ρ]
    {h : X → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) (f : X → ℝ) :
    (ofSignedMeasure (ρ.withDensityᵥ h)).integral f = ∫ x, h x * f x ∂ρ := by
  have hh_int : Integrable h ρ := integrable_of_meas_bdd hh_meas hh_bdd
  let ν : Measure X := ρ.withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hh_int.hasFiniteIntegral
  have heq : ofSignedMeasure (ρ.withDensityᵥ h) = ofMeasure ν := by
    refine ext_of_forall_measurableSet fun s hs ↦ ?_
    rw [ofSignedMeasure_apply, withDensityᵥ_apply hh_int hs, ofMeasure_apply hs,
      measureReal_def, withDensity_apply _ hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg)
        hh_meas.aestronglyMeasurable.restrict]
  rw [heq, integral_ofMeasure,
    integral_withDensity_eq_integral_toReal_smul hh_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hh_nonneg x), smul_eq_mul]

/-- Integration against `μ.withDensityBounded g` multiplies the test function by `g`. -/
theorem integral_withDensityBounded {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ : FortetMourierMeasure X) {f : X → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    (μ.withDensityBounded g hg_meas hg_bdd).integral f = μ.integral (fun x ↦ g x * f x) := by
  have ⟨Cg, hCg⟩ := hg_bdd
  let gpos : X → ℝ := fun x ↦ max (g x) 0
  let gneg : X → ℝ := fun x ↦ max (-g x) 0
  have hgpos_m : Measurable gpos := hg_meas.max measurable_const
  have hgneg_m : Measurable gneg := hg_meas.neg.max measurable_const
  have hgpos_b : ∃ C, ∀ x, |gpos x| ≤ C :=
    ⟨max Cg 0, fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (le_trans (le_abs_self _) (hCg x)) le_rfl⟩
  have hgneg_b : ∃ C, ∀ x, |gneg x| ≤ C :=
    ⟨max Cg 0, fun x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (le_trans (neg_le_abs _) (hCg x)) le_rfl⟩
  have hg_split : g = gpos - gneg := funext fun x ↦ by
    simp only [Pi.sub_apply, gpos, gneg]
    rcases le_total 0 (g x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have ⟨Cf, hCf⟩ := hf_bdd
  have ⟨C₁, hC₁⟩ := hgpos_b
  have ⟨C₂, hC₂⟩ := hgneg_b
  have hρ (ρ : Measure X) [IsFiniteMeasure ρ] :
      (ofSignedMeasure (ρ.withDensityᵥ g)).integral f = ∫ x, g x * f x ∂ρ := by
    have hsplit : ofSignedMeasure (ρ.withDensityᵥ g) =
        ofSignedMeasure (ρ.withDensityᵥ gpos) - ofSignedMeasure (ρ.withDensityᵥ gneg) := by
      apply ext
      change ρ.withDensityᵥ g = ρ.withDensityᵥ gpos - ρ.withDensityᵥ gneg
      rw [hg_split]
      exact withDensityᵥ_sub (integrable_of_meas_bdd hgpos_m hgpos_b)
        (integrable_of_meas_bdd hgneg_m hgneg_b)
    have hint1 : Integrable (fun x ↦ gpos x * f x) ρ :=
      integrable_of_meas_bdd (hgpos_m.mul hf_meas)
        ⟨|C₁| * |Cf|, fun x ↦ by
          rw [abs_mul]
          exact mul_le_mul (le_trans (hC₁ x) (le_abs_self _))
            (le_trans (hCf x) (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)⟩
    have hint2 : Integrable (fun x ↦ gneg x * f x) ρ :=
      integrable_of_meas_bdd (hgneg_m.mul hf_meas)
        ⟨|C₂| * |Cf|, fun x ↦ by
          rw [abs_mul]
          exact mul_le_mul (le_trans (hC₂ x) (le_abs_self _))
            (le_trans (hCf x) (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)⟩
    rw [hsplit, integral_sub hf_meas hf_bdd,
      integral_ofSignedMeasure_withDensityᵥ_nonneg hgpos_m (fun _ ↦ le_max_right _ _) hgpos_b,
      integral_ofSignedMeasure_withDensityᵥ_nonneg hgneg_m (fun _ ↦ le_max_right _ _) hgneg_b,
      ← MeasureTheory.integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx : g x = gpos x - gneg x := congrFun hg_split x
    simp only [hx]; ring
  have hwd : μ.withDensityBounded g hg_meas hg_bdd =
      ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g) -
        ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g) := rfl
  rw [hwd, integral_sub hf_meas hf_bdd, hρ, hρ, integral_def]

/-- Total variation bound `(μ.withDensityBounded g ...).tvNorm ≤ C * μ.tvNorm`. -/
theorem tvNorm_withDensityBounded_le {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, |g x| ≤ C)
    (μ : FortetMourierMeasure X) :
    (μ.withDensityBounded g hg_meas hg_bdd).tvNorm ≤ C * μ.tvNorm := by
  have hρ (ρ : Measure X) [IsFiniteMeasure ρ] :
      (ofSignedMeasure (ρ.withDensityᵥ g)).tvNorm ≤ C * ρ.real Set.univ := by
    rw [tvNorm_def, toSignedMeasure_ofSignedMeasure, RadonSignedMeasure.norm_ofSignedMeasure,
      ← measureIota_def, radonNorm_measureIota_eq_integral_abs
        (integrable_of_meas_bdd hg_meas hg_bdd)]
    calc ∫ x, |g x| ∂ρ
        ≤ ‖∫ x, |g x| ∂ρ‖ := le_abs_self _
      _ ≤ C * ρ.real Set.univ := norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact hC x)
  have _ := hC₀
  have hwd : μ.withDensityBounded g hg_meas hg_bdd =
      ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g) +
        (-ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g)) := by
    rw [← sub_eq_add_neg]; rfl
  calc (μ.withDensityBounded g hg_meas hg_bdd).tvNorm
      ≤ (ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g)).tvNorm +
          (ofSignedMeasure
            (μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g)).tvNorm := by
        rw [hwd]; simpa using tvNorm_add_le
          (ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.posPart.withDensityᵥ g))
          (-ofSignedMeasure (μ.toSignedMeasure.toJordanDecomposition.negPart.withDensityᵥ g))
    _ ≤ C * μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
          C * μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ :=
        add_le_add (hρ _) (hρ _)
    _ = C * μ.tvNorm := by
        rw [← mul_add, tvNorm_eq_posPart_add_negPart, posPart_def, negPart_def,
          ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ]

/-- Linearity in the measure for `withDensityBounded`: addition. -/
theorem withDensityBounded_add (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ ν : FortetMourierMeasure X) :
    (μ + ν).withDensityBounded g hg_meas hg_bdd =
      μ.withDensityBounded g hg_meas hg_bdd + ν.withDensityBounded g hg_meas hg_bdd := by
  refine ext_of_forall_measurableSet fun s hs ↦ ?_
  have hint_ind : ∀ ρ : FortetMourierMeasure X,
      ρ.withDensityBounded g hg_meas hg_bdd s = ρ.integral (s.indicator g) := fun ρ ↦ by
    rw [withDensityBounded_apply _ _ _ _ hs, integral_def, ← integral_indicator hs,
      ← integral_indicator hs]
  obtain ⟨C, hC⟩ := hg_bdd
  have hmeas_ind : Measurable (s.indicator g) := hg_meas.indicator hs
  have hbdd_ind : ∃ C', ∀ x, |s.indicator g x| ≤ C' := ⟨max C 0, fun x ↦ by
    by_cases hx : x ∈ s
    · simpa [hx] using (hC x).trans (le_max_left C 0)
    · simp [hx]⟩
  rw [add_apply, hint_ind, hint_ind, hint_ind, integral_add hmeas_ind hbdd_ind]

/-- Linearity in the measure for `withDensityBounded`: scalar multiplication. -/
theorem withDensityBounded_smul (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (c : ℝ) (μ : FortetMourierMeasure X) :
    (c • μ).withDensityBounded g hg_meas hg_bdd =
      c • μ.withDensityBounded g hg_meas hg_bdd := by
  refine ext_of_forall_measurableSet fun s hs ↦ ?_
  have hint_ind : ∀ ρ : FortetMourierMeasure X,
      ρ.withDensityBounded g hg_meas hg_bdd s = ρ.integral (s.indicator g) := fun ρ ↦ by
    rw [withDensityBounded_apply _ _ _ _ hs, integral_def, ← integral_indicator hs,
      ← integral_indicator hs]
  obtain ⟨C, hC⟩ := hg_bdd
  have hmeas_ind : Measurable (s.indicator g) := hg_meas.indicator hs
  have hbdd_ind : ∃ C', ∀ x, |s.indicator g x| ≤ C' := ⟨max C 0, fun x ↦ by
    by_cases hx : x ∈ s
    · simpa [hx] using (hC x).trans (le_max_left C 0)
    · simp [hx]⟩
  rw [smul_apply, hint_ind, hint_ind, integral_smul hmeas_ind hbdd_ind]

/-- Bounded-density multiplication preserves nonnegativity when `0 ≤ g` and `0 ≤ μ`. -/
theorem withDensityBounded_nonneg {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (hg0 : ∀ x, 0 ≤ g x)
    {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    0 ≤ μ.withDensityBounded g hg_meas hg_bdd := by
  refine nonneg_iff.mpr fun s hs ↦ ?_
  rw [withDensityBounded_apply _ _ _ _ hs, negPart_eq_zero_of_nonneg hμ]
  simp only [Measure.restrict_zero, integral_zero_measure, sub_zero]
  exact setIntegral_nonneg hs fun x _ ↦ hg0 x

end MeasurableSpace

section Metric

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

/-- Fortet–Mourier norm functional `sSup {r | ∃ f, ‖f‖_∞ ≤ 1 ∧ |f|_Lip ≤ 1 ∧ μ.integral f = r}`. -/
@[expose] def fmNorm (μ : FortetMourierMeasure X) : ℝ :=
  sSup {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
    ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ f.lipConst ≤ 1 ∧ μ.integral f = r}

private theorem fmNormSet_nonempty (μ : FortetMourierMeasure X) :
    ({r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
      ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ f.lipConst ≤ 1 ∧ μ.integral f = r}).Nonempty :=
  ⟨0, 0, by simp, by simp, by
    rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
    simp [integral_def]⟩

private theorem fmNormSet_bddAbove_tvNorm (μ : FortetMourierMeasure X) :
    ∀ r ∈ {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
      ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ f.lipConst ≤ 1 ∧ μ.integral f = r}, r ≤ μ.tvNorm := by
  rintro _ ⟨f, hf₁, -, rfl⟩
  calc μ.integral f ≤ |μ.integral f| := le_abs_self _
    _ ≤ μ.tvNorm * 1 := μ.abs_integral_le_tvNorm_mul zero_le_one fun x ↦
        (by simpa [Real.norm_eq_abs] using
          (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans hf₁)
    _ = μ.tvNorm := mul_one _

theorem fmNorm_nonneg (μ : FortetMourierMeasure X) : 0 ≤ fmNorm μ :=
  le_csSup ⟨μ.tvNorm, fmNormSet_bddAbove_tvNorm μ⟩ ⟨0, by simp, by simp, by
    rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
    simp [integral_def]⟩

theorem abs_integral_le_fmNorm (μ : FortetMourierMeasure X) {f : BoundedLipschitzMap X ℝ}
    (hf₁ : ‖f.toBoundedContinuousFunction‖ ≤ 1) (hf₂ : f.lipConst ≤ 1) :
    |μ.integral f| ≤ fmNorm μ := by
  have hbdd : BddAbove {r : ℝ | ∃ g : BoundedLipschitzMap X ℝ,
      ‖g.toBoundedContinuousFunction‖ ≤ 1 ∧ g.lipConst ≤ 1 ∧ μ.integral g = r} :=
    ⟨μ.tvNorm, fmNormSet_bddAbove_tvNorm μ⟩
  rcases le_total 0 (μ.integral f) with h | h
  · rw [abs_of_nonneg h]
    exact le_csSup hbdd ⟨f, hf₁, hf₂, rfl⟩
  · rw [abs_of_nonpos h, ← μ.integral_neg_right, fmNorm]
    exact le_csSup hbdd ⟨-f, by simpa using hf₁, by simpa using hf₂, rfl⟩

theorem fmNorm_le_iff {μ : FortetMourierMeasure X} {M : ℝ} :
    fmNorm μ ≤ M ↔ ∀ f : BoundedLipschitzMap X ℝ,
      ‖f.toBoundedContinuousFunction‖ ≤ 1 → f.lipConst ≤ 1 → |μ.integral f| ≤ M :=
  ⟨fun h _ hf₁ hf₂ ↦ (abs_integral_le_fmNorm μ hf₁ hf₂).trans h,
   fun h ↦ csSup_le (fmNormSet_nonempty μ) fun _ ⟨f, hf₁, hf₂, hr⟩ ↦
     hr ▸ (le_abs_self _).trans (h f hf₁ hf₂)⟩

end Metric

section MetricBorel

variable {X : Type u} {Y : Type v}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Bounded Lipschitz functions separate finite signed Borel measures on any metric space. -/
theorem eq_zero_of_forall_integral_boundedLipschitz_eq_zero {μ : FortetMourierMeasure X}
    (h : ∀ f : BoundedLipschitzMap X ℝ, μ.integral f = 0) : μ = 0 := by
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hclosed : ∀ F : Set X, IsClosed F → μp F = μn F := by
    intro F hF
    have hδ : ∀ k : ℕ, 0 < (1 : ℝ) / (k + 1) := fun _ ↦ Nat.one_div_pos_of_nat
    have heq : ∀ k : ℕ,
        ∫ x, (thickenedIndicator (hδ k) F x : ℝ) ∂μp =
          ∫ x, (thickenedIndicator (hδ k) F x : ℝ) ∂μn := fun k ↦
      sub_eq_zero.mp (h (BoundedLipschitzMap.thickenedIndicator (hδ k) F))
    have hp := tendsto_integral_thickenedIndicator_of_isClosed μp hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hn := tendsto_integral_thickenedIndicator_of_isClosed μn hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    simp_rw [heq] at hp
    have hreal : μp.real F = μn.real F := tendsto_nhds_unique hp hn
    rw [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
    exact hreal
  have hpm : μp = μn := by
    refine ext_of_generate_finite _ ?_ isPiSystem_isClosed ?_ (hclosed univ isClosed_univ)
    · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
    · exact fun F hF ↦ hclosed F hF
  apply ext_of_forall_measurableSet
  intro s hs
  rw [apply_eq_posPart_sub_negPart μ hs, zero_apply]
  change μp.real s - μn.real s = 0
  rw [hpm, sub_self]

/-- Fortet–Mourier normed additive commutative group structure on `FortetMourierMeasure X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FortetMourierMeasure X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fmNorm
      map_zero' := le_antisymm
        (fmNorm_le_iff.mpr fun _ _ _ ↦ by simp) (fmNorm_nonneg 0)
      add_le' := fun μ ν ↦
        fmNorm_le_iff.mpr fun f hf₁ hf₂ ↦ by
          rw [integral_add f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩]
          exact (abs_add_le _ _).trans
            (add_le_add (abs_integral_le_fmNorm μ hf₁ hf₂) (abs_integral_le_fmNorm ν hf₁ hf₂))
      neg' := fun μ ↦ le_antisymm
        (fmNorm_le_iff.mpr fun f hf₁ hf₂ ↦ by
          rw [integral_neg, abs_neg]; exact abs_integral_le_fmNorm μ hf₁ hf₂)
        (fmNorm_le_iff.mpr fun f hf₁ hf₂ ↦ by
          simpa [integral_neg, abs_neg] using abs_integral_le_fmNorm (-μ) hf₁ hf₂)
      eq_zero_of_map_eq_zero' := fun μ h0 ↦
        eq_zero_of_forall_integral_boundedLipschitz_eq_zero fun f ↦ by
          rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
          · have hf : f = 0 := norm_le_zero_iff.mp hf0.symm.le
            subst hf
            rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
            simp [integral_def]
          · have hg₁ : ‖(‖f‖⁻¹ • f).toBoundedContinuousFunction‖ ≤ 1 := by
              rw [BoundedLipschitzMap.toBoundedContinuousFunction_smul, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hf_pos]
              exact inv_mul_le_iff₀ hf_pos |>.mpr
                (by simpa using f.norm_toBoundedContinuousFunction_le)
            have hg₂ : (‖f‖⁻¹ • f).lipConst ≤ 1 := by
              rw [BoundedLipschitzMap.lipConst_smul, abs_inv, abs_of_pos hf_pos]
              exact inv_mul_le_iff₀ hf_pos |>.mpr (by simpa using f.lipConst_le_norm)
            have hgi : |μ.integral ⇑(‖f‖⁻¹ • f)| ≤ 0 :=
              h0 ▸ abs_integral_le_fmNorm μ hg₁ hg₂
            have hzero : ‖f‖⁻¹ * μ.integral f = 0 := by
              have hmul : μ.integral ⇑(‖f‖⁻¹ • f) = ‖f‖⁻¹ * μ.integral f := by
                rw [show (⇑(‖f‖⁻¹ • f) : X → ℝ) = fun x ↦ ‖f‖⁻¹ * f x from
                  funext fun x ↦ BoundedLipschitzMap.smul_apply _ _ x]
                exact μ.integral_smul_right ‖f‖⁻¹ f
              exact hmul ▸ abs_nonpos_iff.mp hgi
            exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hf_pos.ne') }

/-- Fortet–Mourier real normed space structure on `FortetMourierMeasure X`. -/
instance instNormedSpace : NormedSpace ℝ (FortetMourierMeasure X) where
  norm_smul_le c μ := fmNorm_le_iff.mpr fun f hf₁ hf₂ ↦ by
    rw [integral_smul f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩,
      abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_fmNorm μ hf₁ hf₂) (abs_nonneg c)

/-- Borel measurable space on `FortetMourierMeasure X` generated by the Fortet–Mourier topology. -/
instance instMeasurableSpace : MeasurableSpace (FortetMourierMeasure X) :=
  borel (FortetMourierMeasure X)

instance instBorelSpace : BorelSpace (FortetMourierMeasure X) := ⟨rfl⟩

theorem norm_def (μ : FortetMourierMeasure X) :
    ‖μ‖ = sSup {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
      ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ f.lipConst ≤ 1 ∧ μ.integral f = r} := rfl

theorem norm_le_iff {μ : FortetMourierMeasure X} {M : ℝ} (_hM : 0 ≤ M) :
    ‖μ‖ ≤ M ↔ ∀ f : BoundedLipschitzMap X ℝ, ‖f‖ ≤ 1 → |μ.integral f| ≤ M := by
  change fmNorm μ ≤ M ↔ _
  simpa [BoundedLipschitzMap.norm_le_iff] using fmNorm_le_iff (μ := μ) (M := M)

/-- Duality bound `|μ.integral f| ≤ ‖μ‖ * ‖f‖` for every `f : BoundedLipschitzMap X ℝ`. -/
theorem abs_integral_boundedLipschitz_le (μ : FortetMourierMeasure X)
    (f : BoundedLipschitzMap X ℝ) :
    |μ.integral f| ≤ ‖μ‖ * ‖f‖ := by
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
  · have hf : f = 0 := norm_le_zero_iff.mp hf0.symm.le
    subst hf
    rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
    simp [integral_def]
  · have hg : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
    have hb := (norm_le_iff (norm_nonneg μ)).mp le_rfl (‖f‖⁻¹ • f) hg
    have hmul : μ.integral ⇑(‖f‖⁻¹ • f) = ‖f‖⁻¹ * μ.integral f := by
      rw [show (⇑(‖f‖⁻¹ • f) : X → ℝ) = fun x ↦ ‖f‖⁻¹ * f x from
        funext fun x ↦ BoundedLipschitzMap.smul_apply _ _ x]
      exact μ.integral_smul_right ‖f‖⁻¹ f
    rw [hmul, abs_mul, abs_inv, abs_of_pos hf_pos, inv_mul_le_iff₀ hf_pos] at hb
    linarith

@[simp]
theorem integral_add_boundedLipschitz (μ ν : FortetMourierMeasure X)
    (f : BoundedLipschitzMap X ℝ) :
    (μ + ν).integral f = μ.integral f + ν.integral f :=
  integral_add f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩ μ ν

@[simp]
theorem integral_sub_boundedLipschitz (μ ν : FortetMourierMeasure X)
    (f : BoundedLipschitzMap X ℝ) :
    (μ - ν).integral f = μ.integral f - ν.integral f :=
  integral_sub f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩ μ ν

@[simp]
theorem integral_smul_boundedLipschitz (c : ℝ) (μ : FortetMourierMeasure X)
    (f : BoundedLipschitzMap X ℝ) :
    (c • μ).integral f = c * μ.integral f :=
  integral_smul f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩ c μ

theorem continuous_integral_boundedLipschitz (f : BoundedLipschitzMap X ℝ) :
    Continuous (fun μ : FortetMourierMeasure X ↦ μ.integral f) :=
  (LipschitzWith.of_dist_le_mul (K := ‖f‖₊) fun μ ν ↦ by
    rw [Real.dist_eq, ← integral_sub_boundedLipschitz, dist_eq_norm, coe_nnNorm, mul_comm]
    exact abs_integral_boundedLipschitz_le (μ - ν) f).continuous

/-- Continuous evaluation functional `μ ↦ μ.integral f` on `FortetMourierMeasure X`. -/
@[expose] def evalBLCLM (f : BoundedLipschitzMap X ℝ) : FortetMourierMeasure X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ μ.integral f
      map_add' := fun μ ν ↦ integral_add_boundedLipschitz μ ν f
      map_smul' := fun c μ ↦ by simp }
    ‖f‖ (fun μ ↦ by simpa [mul_comm] using abs_integral_boundedLipschitz_le μ f)

theorem evalBLCLM_def (f : BoundedLipschitzMap X ℝ) :
    evalBLCLM f = LinearMap.mkContinuous
      { toFun := fun μ ↦ μ.integral f
        map_add' := fun μ ν ↦ integral_add_boundedLipschitz μ ν f
        map_smul' := fun c μ ↦ by simp }
      ‖f‖ (fun μ ↦ by simpa [mul_comm] using abs_integral_boundedLipschitz_le μ f) := rfl

@[simp, grind =]
theorem evalBLCLM_apply (f : BoundedLipschitzMap X ℝ) (μ : FortetMourierMeasure X) :
    evalBLCLM f μ = μ.integral f := rfl

theorem opNorm_evalBLCLM_le (f : BoundedLipschitzMap X ℝ) : ‖evalBLCLM f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- The Fortet–Mourier norm is bounded above by the total-variation norm. -/
theorem norm_le_tvNorm (μ : FortetMourierMeasure X) : ‖μ‖ ≤ μ.tvNorm :=
  csSup_le (fmNormSet_nonempty μ) (fmNormSet_bddAbove_tvNorm μ)

/-- Canonical norm-contractive inclusion `RadonSignedMeasure X →L[ℝ] FortetMourierMeasure X`. -/
@[expose] def ofRadonCLM : RadonSignedMeasure X →L[ℝ] FortetMourierMeasure X :=
  LinearMap.mkContinuous
    { toFun := ofRadonSignedMeasure
      map_add' := ofRadonSignedMeasure_add
      map_smul' := ofRadonSignedMeasure_smul }
    1 (fun μ ↦ by
      rw [one_mul]
      calc ‖ofRadonSignedMeasure μ‖ ≤ (ofRadonSignedMeasure μ).tvNorm := norm_le_tvNorm _
        _ = ‖μ‖ := by rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_ofRadonSignedMeasure])

theorem ofRadonCLM_def :
    (ofRadonCLM (X := X)) = LinearMap.mkContinuous
      { toFun := ofRadonSignedMeasure
        map_add' := ofRadonSignedMeasure_add
        map_smul' := ofRadonSignedMeasure_smul }
      1 (fun μ ↦ by
        rw [one_mul]
        calc ‖ofRadonSignedMeasure μ‖ ≤ (ofRadonSignedMeasure μ).tvNorm := norm_le_tvNorm _
          _ = ‖μ‖ := by
            rw [← norm_toRadonSignedMeasure, toRadonSignedMeasure_ofRadonSignedMeasure]) :=
  rfl

@[simp, grind =]
theorem ofRadonCLM_apply (μ : RadonSignedMeasure X) :
    ofRadonCLM μ = ofRadonSignedMeasure μ := rfl

theorem opNorm_ofRadonCLM_le_one : ‖(ofRadonCLM (X := X))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On the nonnegative cone `0 ≤ μ`, the Fortet–Mourier norm coincides with total variation. -/
theorem norm_eq_tvNorm_of_nonneg {μ : FortetMourierMeasure X} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ.tvNorm := by
  refine le_antisymm (norm_le_tvNorm μ) ?_
  rw [tvNorm_eq_apply_univ_of_nonneg hμ]
  have hc : ‖BoundedLipschitzMap.const X (1 : ℝ)‖ ≤ 1 := by
    simpa using BoundedLipschitzMap.norm_const_le (X := X) (1 : ℝ)
  have h1 := (norm_le_iff (norm_nonneg μ)).mp le_rfl (BoundedLipschitzMap.const X 1) hc
  have h0 : 0 ≤ μ Set.univ := nonneg_iff.mp hμ Set.univ MeasurableSet.univ
  have hint : μ.integral (BoundedLipschitzMap.const X 1) = μ Set.univ := by
    rw [show (⇑(BoundedLipschitzMap.const X (1 : ℝ)) : X → ℝ) = fun _ ↦ 1 from
      funext fun _ ↦ rfl]
    simp
  rwa [hint, abs_of_nonneg h0] at h1

@[simp]
theorem norm_ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] :
    ‖ofMeasure ρ‖ = ρ.real Set.univ := by
  rw [norm_eq_tvNorm_of_nonneg (ofMeasure_nonneg ρ), tvNorm_ofMeasure]

@[simp]
theorem norm_ofFiniteMeasure (ρ : FiniteMeasure X) :
    ‖ofFiniteMeasure ρ‖ = (ρ : Measure X).real Set.univ :=
  norm_ofMeasure (ρ : Measure X)

@[simp]
theorem norm_dirac (x : X) : ‖dirac x‖ = 1 := by
  rw [dirac_def, norm_ofMeasure, measureReal_def]; simp

/-- Variational representation of total variation over sup-norm unit bounded Lipschitz maps. -/
theorem tvNorm_eq_sSup_boundedLipschitz (μ : FortetMourierMeasure X) :
    μ.tvNorm = sSup {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
      ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ μ.integral f = r} := by
  let S : Set ℝ := {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
    ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ μ.integral f = r}
  have hne : S.Nonempty := ⟨0, 0, by simp, by
    rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
    simp [integral_def]⟩
  have hbdd_tv : ∀ r ∈ S, r ≤ μ.tvNorm := fun _ ⟨f, hf, hr⟩ ↦ hr ▸ (le_abs_self _).trans
    ((μ.abs_integral_le_tvNorm_mul zero_le_one fun x ↦ by
      simpa [Real.norm_eq_abs] using
        (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans hf).trans_eq (mul_one _))
  refine le_antisymm ?_ (csSup_le hne hbdd_tv)
  have hbdd : BddAbove S := ⟨μ.tvNorm, hbdd_tv⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  let hms := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  let A := hms.nullSet
  have hA : MeasurableSet A := hms.measurableSet_nullSet
  have hμpA : μp A = 0 := hms.measure_nullSet
  have hμnAc : μn Aᶜ = 0 := hms.measure_compl_nullSet
  have hε4 : (ENNReal.ofReal (ε / 4)) ≠ 0 := by positivity
  obtain ⟨F₁, hF₁Ac, hF₁c, hF₁⟩ :=
    MeasurableSet.exists_isClosed_sdiff_lt (μ := μp) hA.compl (measure_ne_top _ _) hε4
  obtain ⟨F₂, hF₂A, hF₂c, hF₂⟩ :=
    MeasurableSet.exists_isClosed_sdiff_lt (μ := μn) hA (measure_ne_top _ _) hε4
  have hμnF₁ : μn.real F₁ = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    exact measure_mono_null hF₁Ac hμnAc
  have hμpF₂ : μp.real F₂ = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    exact measure_mono_null hF₂A hμpA
  have hμp_univ : μp.real Set.univ ≤ μp.real F₁ + ε / 4 := by
    have hu : μp.real Set.univ = μp.real Aᶜ := by
      have : Set.univ = A ∪ Aᶜ := (union_compl_self A).symm
      rw [this, measureReal_union disjoint_compl_right hA.compl,
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hμpA, zero_add]
    have hs : μp.real Aᶜ = μp.real F₁ + μp.real (Aᶜ \ F₁) := by
      conv_lhs => rw [← union_sdiff_cancel hF₁Ac]
      exact measureReal_union disjoint_sdiff_self_right (hA.compl.diff hF₁c.measurableSet)
    have hd : μp.real (Aᶜ \ F₁) ≤ ε / 4 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF₁.le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    linarith
  have hμn_univ : μn.real Set.univ ≤ μn.real F₂ + ε / 4 := by
    have hu : μn.real Set.univ = μn.real A := by
      have : Set.univ = A ∪ Aᶜ := (union_compl_self A).symm
      rw [this, measureReal_union disjoint_compl_right hA.compl,
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hμnAc, add_zero]
    have hs : μn.real A = μn.real F₂ + μn.real (A \ F₂) := by
      conv_lhs => rw [← union_sdiff_cancel hF₂A]
      exact measureReal_union disjoint_sdiff_self_right (hA.diff hF₂c.measurableSet)
    have hd : μn.real (A \ F₂) ≤ ε / 4 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF₂.le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    linarith
  have hδ : ∀ k : ℕ, 0 < (1 : ℝ) / (k + 1) := fun _ ↦ Nat.one_div_pos_of_nat
  let φ : ℕ → BoundedLipschitzMap X ℝ := fun k ↦
    BoundedLipschitzMap.thickenedIndicator (hδ k) F₁ -
      BoundedLipschitzMap.thickenedIndicator (hδ k) F₂
  have hφ_norm : ∀ k, ‖(φ k).toBoundedContinuousFunction‖ ≤ 1 := fun k ↦ by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x
    have h10 : (0 : ℝ) ≤ thickenedIndicator (hδ k) F₁ x := NNReal.coe_nonneg _
    have h11 : (thickenedIndicator (hδ k) F₁ x : ℝ) ≤ 1 :=
      mod_cast thickenedIndicator_le_one (hδ k) F₁ x
    have h20 : (0 : ℝ) ≤ thickenedIndicator (hδ k) F₂ x := NNReal.coe_nonneg _
    have h21 : (thickenedIndicator (hδ k) F₂ x : ℝ) ≤ 1 :=
      mod_cast thickenedIndicator_le_one (hδ k) F₂ x
    change |(thickenedIndicator (hδ k) F₁ x : ℝ) - (thickenedIndicator (hδ k) F₂ x : ℝ)| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hconv : Tendsto (fun k ↦ μ.integral (φ k)) atTop (𝓝 (μp.real F₁ + μn.real F₂)) := by
    have hp₁ := tendsto_integral_thickenedIndicator_of_isClosed μp hF₁c hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hp₂ := tendsto_integral_thickenedIndicator_of_isClosed μp hF₂c hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hn₁ := tendsto_integral_thickenedIndicator_of_isClosed μn hF₁c hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hn₂ := tendsto_integral_thickenedIndicator_of_isClosed μn hF₂c hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (hp₁.sub hp₂).sub (hn₁.sub hn₂)
    rw [hμpF₂, hμnF₁, sub_zero, zero_sub, sub_neg_eq_add] at hlim
    refine hlim.congr fun k ↦ ?_
    simp only [φ, integral_def]
    have hsub : (fun x ↦ (BoundedLipschitzMap.thickenedIndicator (hδ k) F₁ -
        BoundedLipschitzMap.thickenedIndicator (hδ k) F₂) x) =
        fun x ↦ (thickenedIndicator (hδ k) F₁ x : ℝ) -
          (thickenedIndicator (hδ k) F₂ x : ℝ) := funext fun x ↦ by
      simp [BoundedLipschitzMap.sub_apply]
    rw [hsub, MeasureTheory.integral_sub (integrable_thickenedIndicator F₁ (hδ k))
        (integrable_thickenedIndicator F₂ (hδ k)),
      MeasureTheory.integral_sub (integrable_thickenedIndicator F₁ (hδ k))
        (integrable_thickenedIndicator F₂ (hδ k))]
  obtain ⟨k, hk⟩ := (hconv.eventually
    (Ioi_mem_nhds (a := μp.real F₁ + μn.real F₂ - ε / 2) (by linarith))).exists
  have hk_lt : μp.real F₁ + μn.real F₂ - ε / 2 < μ.integral (φ k) := hk
  have hksup : μ.integral (φ k) ≤ sSup S := le_csSup hbdd ⟨φ k, hφ_norm k, rfl⟩
  have htv : μ.tvNorm = μp.real Set.univ + μn.real Set.univ := by
    rw [tvNorm_eq_posPart_add_negPart, posPart_def, negPart_def,
      ofMeasure_apply MeasurableSet.univ, ofMeasure_apply MeasurableSet.univ]
  linarith

/-- Lower semicontinuity of total variation on `FortetMourierMeasure X`. -/
theorem lowerSemicontinuous_tvNorm :
    LowerSemicontinuous (FortetMourierMeasure.tvNorm (X := X)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have heq : (FortetMourierMeasure.tvNorm (X := X)) ⁻¹' Ioi y =
      ⋃ (f : BoundedLipschitzMap X ℝ) (_ : ‖f.toBoundedContinuousFunction‖ ≤ 1),
        (fun μ : FortetMourierMeasure X ↦ μ.integral f) ⁻¹' Ioi y := by
    ext μ
    simp only [mem_preimage, mem_Ioi, mem_iUnion]
    have hbdd : BddAbove {r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
        ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ μ.integral f = r} :=
      ⟨μ.tvNorm, fun _ ⟨f, hf, hr⟩ ↦ hr ▸ (le_abs_self _).trans
        ((μ.abs_integral_le_tvNorm_mul zero_le_one fun x ↦ by
          simpa [Real.norm_eq_abs] using
            (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans hf).trans_eq (mul_one _))⟩
    have hne : ({r : ℝ | ∃ f : BoundedLipschitzMap X ℝ,
        ‖f.toBoundedContinuousFunction‖ ≤ 1 ∧ μ.integral f = r}).Nonempty :=
      ⟨0, 0, by simp, by
        rw [show (⇑(0 : BoundedLipschitzMap X ℝ) : X → ℝ) = 0 from funext fun _ ↦ rfl]
        simp [integral_def]⟩
    rw [tvNorm_eq_sSup_boundedLipschitz, lt_csSup_iff hbdd hne]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hy⟩ ↦ ⟨f, hf, hy⟩,
      fun ⟨f, hf, hy⟩ ↦ ⟨μ.integral f, ⟨f, hf, rfl⟩, hy⟩⟩
  rw [heq]
  exact isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦
    isOpen_Ioi.preimage (continuous_integral_boundedLipschitz f)

/-- Dual characterization of nonnegativity via nonnegative bounded Lipschitz test functions. -/
theorem nonneg_iff_forall_integral_boundedLipschitz (μ : FortetMourierMeasure X) :
    0 ≤ μ ↔ ∀ f : BoundedLipschitzMap X ℝ, (∀ x, 0 ≤ f x) → 0 ≤ μ.integral f := by
  constructor
  · intro hμ f hf
    exact integral_nonneg_of_nonneg hμ hf
  · intro h
    refine nonneg_iff.mpr fun s hs ↦ ?_
    let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
    let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
    have hclosed : ∀ F : Set X, IsClosed F → 0 ≤ μ F := by
      intro F hF
      have hδ : ∀ k : ℕ, 0 < (1 : ℝ) / (k + 1) := fun _ ↦ Nat.one_div_pos_of_nat
      have hp := tendsto_integral_thickenedIndicator_of_isClosed μp hF hδ
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hn := tendsto_integral_thickenedIndicator_of_isClosed μn hF hδ
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim : Tendsto (fun k ↦ μ.integral (BoundedLipschitzMap.thickenedIndicator (hδ k) F))
          atTop (𝓝 (μp.real F - μn.real F)) := hp.sub hn
      have hge := ge_of_tendsto hlim (Eventually.of_forall fun k ↦
        h (BoundedLipschitzMap.thickenedIndicator (hδ k) F) fun x ↦ NNReal.coe_nonneg _)
      rwa [← apply_eq_posPart_sub_negPart μ hF.measurableSet] at hge
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨F, hFs, hFc, hF⟩ :=
      MeasurableSet.exists_isClosed_sdiff_lt (μ := μn) hs (measure_ne_top _ _)
        (by positivity : ENNReal.ofReal ε ≠ 0)
    have hsplit : μ s = μ F + μ (s \ F) := by
      change μ.toSignedMeasure s = μ.toSignedMeasure F + μ.toSignedMeasure (s \ F)
      conv_lhs => rw [← union_sdiff_cancel hFs]
      exact VectorMeasure.of_union disjoint_sdiff_self_right hFc.measurableSet
        (hs.diff hFc.measurableSet)
    have hdiff : -ε ≤ μ (s \ F) := by
      rw [apply_eq_posPart_sub_negPart μ (hs.diff hFc.measurableSet)]
      have hp0 : 0 ≤ μp.real (s \ F) := measureReal_nonneg
      have hnε : μn.real (s \ F) ≤ ε :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF.le).trans_eq (ENNReal.toReal_ofReal hε.le)
      linarith
    have hF0 := hclosed F hFc
    linarith

/-- The cone `{μ : FortetMourierMeasure X | 0 ≤ μ}` is closed in the Fortet–Mourier norm. -/
theorem isClosed_nonneg : IsClosed {μ : FortetMourierMeasure X | 0 ≤ μ} := by
  have heq : {μ : FortetMourierMeasure X | 0 ≤ μ} =
      ⋂ (f : BoundedLipschitzMap X ℝ) (_ : ∀ x, 0 ≤ f x),
        (fun μ : FortetMourierMeasure X ↦ μ.integral f) ⁻¹' Ici 0 := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
    exact nonneg_iff_forall_integral_boundedLipschitz μ
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_Ici.preimage (continuous_integral_boundedLipschitz f)

/-- Pushforward norm estimate `‖μ.map hΦ‖ ≤ max 1 K * ‖μ‖` under a `K`-Lipschitz map `Φ`. -/
theorem norm_map_lipschitz_le {Φ : X → Y} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (μ : FortetMourierMeasure X) :
    ‖μ.map hΦ.continuous.measurable‖ ≤ max 1 (K : ℝ) * ‖μ‖ := by
  refine (norm_le_iff (by positivity)).mpr fun f hf ↦ ?_
  rw [integral_map hΦ.continuous.measurable μ f.continuous.measurable
    ⟨‖f‖, fun y ↦ f.norm_apply_le y⟩]
  change |μ.integral (f.compLipschitz hΦ)| ≤ max 1 (K : ℝ) * ‖μ‖
  calc |μ.integral (f.compLipschitz hΦ)|
      ≤ ‖μ‖ * ‖f.compLipschitz hΦ‖ := abs_integral_boundedLipschitz_le μ (f.compLipschitz hΦ)
    _ ≤ ‖μ‖ * (max 1 (K : ℝ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (f.norm_compLipschitz_le hΦ) (norm_nonneg μ)
    _ ≤ ‖μ‖ * (max 1 (K : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hf (le_trans zero_le_one (le_max_left _ _))) (norm_nonneg μ)
    _ = max 1 (K : ℝ) * ‖μ‖ := by ring

/-- Continuous linear pushforward operator induced by a `K`-Lipschitz map `Φ : X → Y`. -/
@[expose] def mapCLM {Φ : X → Y} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    FortetMourierMeasure X →L[ℝ] FortetMourierMeasure Y :=
  LinearMap.mkContinuous
    { toFun := map hΦ.continuous.measurable
      map_add' := map_add hΦ.continuous.measurable
      map_smul' := map_smul hΦ.continuous.measurable }
    (max 1 (K : ℝ)) (norm_map_lipschitz_le hΦ)

theorem mapCLM_def {Φ : X → Y} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    mapCLM hΦ = LinearMap.mkContinuous
      { toFun := map hΦ.continuous.measurable
        map_add' := map_add hΦ.continuous.measurable
        map_smul' := map_smul hΦ.continuous.measurable }
      (max 1 (K : ℝ)) (norm_map_lipschitz_le hΦ) := rfl

@[simp, grind =]
theorem mapCLM_apply {Φ : X → Y} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (μ : FortetMourierMeasure X) :
    mapCLM hΦ μ = μ.map hΦ.continuous.measurable := rfl

theorem opNorm_mapCLM_le {Φ : X → Y} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    ‖mapCLM hΦ‖ ≤ max 1 (K : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _

/-- Bounded-Lipschitz density estimate `‖μ.withDensityBounded g ...‖ ≤ 2 * ‖g‖ * ‖μ‖`. -/
theorem norm_withDensityBounded_boundedLipschitz_le (g : BoundedLipschitzMap X ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (μ : FortetMourierMeasure X) :
    ‖μ.withDensityBounded g hg_meas hg_bdd‖ ≤ 2 * ‖g‖ * ‖μ‖ := by
  refine (norm_le_iff (by positivity)).mpr fun f hf ↦ ?_
  rw [integral_withDensityBounded hg_meas hg_bdd μ f.continuous.measurable
    ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩]
  change |μ.integral (g * f)| ≤ 2 * ‖g‖ * ‖μ‖
  calc |μ.integral (g * f)|
      ≤ ‖μ‖ * ‖g * f‖ := abs_integral_boundedLipschitz_le μ (g * f)
    _ ≤ ‖μ‖ * (2 * ‖g‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (BoundedLipschitzMap.norm_mul_le_two_mul g f) (norm_nonneg μ)
    _ ≤ ‖μ‖ * (2 * ‖g‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hf (by positivity)) (norm_nonneg μ)
    _ = 2 * ‖g‖ * ‖μ‖ := by ring

/-- Continuous linear density-multiplication operator `μ ↦ g ⋅ μ` for `g : BoundedLipschitzMap`. -/
@[expose] def withDensityBoundedCLM (g : BoundedLipschitzMap X ℝ) :
    FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X :=
  LinearMap.mkContinuous
    { toFun := withDensityBounded g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩
      map_add' := withDensityBounded_add g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩
      map_smul' :=
        withDensityBounded_smul g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩ }
    (2 * ‖g‖) (norm_withDensityBounded_boundedLipschitz_le g g.continuous.measurable
      ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩)

theorem withDensityBoundedCLM_def (g : BoundedLipschitzMap X ℝ) :
    withDensityBoundedCLM g = LinearMap.mkContinuous
      { toFun := withDensityBounded g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩
        map_add' :=
          withDensityBounded_add g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩
        map_smul' :=
          withDensityBounded_smul g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩ }
      (2 * ‖g‖) (norm_withDensityBounded_boundedLipschitz_le g g.continuous.measurable
        ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩) := rfl

@[simp, grind =]
theorem withDensityBoundedCLM_apply (g : BoundedLipschitzMap X ℝ) (μ : FortetMourierMeasure X) :
    withDensityBoundedCLM g μ =
      μ.withDensityBounded g g.continuous.measurable ⟨‖g‖, fun x ↦ g.norm_apply_le x⟩ := rfl

theorem opNorm_withDensityBoundedCLM_le (g : BoundedLipschitzMap X ℝ) :
    ‖withDensityBoundedCLM g‖ ≤ 2 * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end MetricBorel

end FortetMourierMeasure

end MeasureTheory

