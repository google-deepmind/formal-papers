module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuum Gibbs Specifications, Pair Potentials, and DLR Measures

Foundational theory for continuum Gibbs point processes with nonnegative (`ℝ≥0∞`-valued, allowing
hard-core `⊤`) pair potentials on `ProbabilityTheory.PointConfig S`, with canonical activity
`z : ℝ≥0` and inverse temperature `β : ℝ≥0` matching `poissonConfigMeasure`.

## Main declarations
- `IsSymmetricPairPotential`, `IsFiniteRangePotential`, `expNegENNReal`, `mayerFun`.
- `insertionPairEnergy`, `insertionBoltzmannFactor`, `internalPairEnergy`, `boundaryPairEnergy`,
  `windowPairHamiltonian`, `windowBoltzmannWeight`, `windowPairHamiltonian_insertPt`,
  `windowBoltzmannWeight_insertPt`, `windowPairHamiltonian_concat_of_subset`,
  `windowBoltzmannWeight_concat_of_subset`, and joint measurability theorems.
- `windowPartitionFun`, `windowPartitionFunReal`, `gibbsSpecMeasure`, `lintegral_gibbsSpecMeasure`,
  `isProbabilityMeasure_gibbsSpecMeasure`, `gibbsSpecMeasure_le_exp_mul_windowPoisson`,
  `lintegral_gibbsSpecMeasure_consistency`.
- `IsContinuumGibbsMeasure`, `isContinuumGibbsMeasure_iff`, `isContinuumGibbsMeasure_iff_integral`,
  `isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta`,
  `isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_potential`.
-/
public section
noncomputable section

open Bornology Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Pair potential predicates -/

section PairPotentialPredicates
variable {S : Type*}

/-- A pair potential `φ : S → S → ℝ≥0∞` is symmetric if `φ x y = φ y x` for all `x, y : S`. -/
def IsSymmetricPairPotential (φ : S → S → ℝ≥0∞) : Prop := ∀ x y, φ x y = φ y x

@[grind =] theorem isSymmetricPairPotential_iff {φ : S → S → ℝ≥0∞} :
    IsSymmetricPairPotential φ ↔ ∀ x y, φ x y = φ y x := Iff.rfl

theorem IsSymmetricPairPotential.symm {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (x y : S) : φ x y = φ y x := hφ x y

@[simp] theorem isSymmetricPairPotential_zero (S : Type*) :
    IsSymmetricPairPotential (fun _ _ : S ↦ (0 : ℝ≥0∞)) := fun _ _ ↦ rfl

theorem isSymmetricPairPotential_const (c : ℝ≥0∞) :
    IsSymmetricPairPotential (fun _ _ : S ↦ c) := fun _ _ ↦ rfl

theorem IsSymmetricPairPotential.add {φ₁ φ₂ : S → S → ℝ≥0∞} (h₁ : IsSymmetricPairPotential φ₁)
    (h₂ : IsSymmetricPairPotential φ₂) : IsSymmetricPairPotential (fun x y ↦ φ₁ x y + φ₂ x y) :=
  fun x y ↦ by dsimp only; rw [h₁ x y, h₂ x y]

theorem IsSymmetricPairPotential.const_mul {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (c : ℝ≥0∞) : IsSymmetricPairPotential (fun x y ↦ c * φ x y) :=
  fun x y ↦ by dsimp only; rw [hφ x y]

/-- A pair potential `φ` on a pseudometric space has finite range `r` if `φ x y = 0` for
`r < dist x y`. -/
def IsFiniteRangePotential [PseudoMetricSpace S] (φ : S → S → ℝ≥0∞) (r : ℝ) : Prop :=
  ∀ x y, r < dist x y → φ x y = 0

@[grind =] theorem isFiniteRangePotential_iff [PseudoMetricSpace S] {φ : S → S → ℝ≥0∞} {r : ℝ} :
    IsFiniteRangePotential φ r ↔ ∀ x y, r < dist x y → φ x y = 0 := Iff.rfl

theorem IsFiniteRangePotential.mono [PseudoMetricSpace S] {φ : S → S → ℝ≥0∞} {r r' : ℝ}
    (hrr' : r ≤ r') (hφ : IsFiniteRangePotential φ r) : IsFiniteRangePotential φ r' :=
  fun x y hxy ↦ hφ x y (hrr'.trans_lt hxy)

@[simp] theorem isFiniteRangePotential_zero [PseudoMetricSpace S] (r : ℝ) :
    IsFiniteRangePotential (fun _ _ : S ↦ (0 : ℝ≥0∞)) r := fun _ _ _ ↦ rfl

end PairPotentialPredicates

/-! ### Extended negative exponential and Mayer function -/

section ExpNegAndMayer

/-- Extended negative exponential `t ↦ exp(-t)` in `ℝ≥0∞`, coerced from `ENNReal.expNeg` (with
value `0` at `⊤`). -/
def expNegENNReal (t : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.expNeg t : ℝ≥0∞)

theorem expNegENNReal_def (t : ℝ≥0∞) : expNegENNReal t = (ENNReal.expNeg t : ℝ≥0∞) := (rfl)

/-- Piecewise real-exponential characterization of `expNegENNReal`, returning `0` at `⊤`. -/
theorem expNegENNReal_eq_ite (t : ℝ≥0∞) :
    expNegENNReal t = if t = ⊤ then 0 else ENNReal.ofReal (Real.exp (-t.toReal)) := by
  cases t <;> simp [expNegENNReal_def, ENNReal.ofReal]

@[simp, grind =] theorem expNegENNReal_zero : expNegENNReal 0 = 1 := by simp [expNegENNReal_def]

@[simp, grind =] theorem expNegENNReal_top : expNegENNReal ⊤ = 0 := by simp [expNegENNReal_def]

@[simp, grind =] theorem expNegENNReal_coe (x : ℝ≥0) :
    expNegENNReal (x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(x : ℝ))) := by
  simp [expNegENNReal_def, ENNReal.ofReal]

theorem expNegENNReal_ofReal {x : ℝ} (hx : 0 ≤ x) :
    expNegENNReal (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, expNegENNReal_coe, Real.coe_toNNReal x hx]

theorem expNegENNReal_le_one (t : ℝ≥0∞) : expNegENNReal t ≤ 1 :=
  ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one t)

theorem expNegENNReal_ne_top (t : ℝ≥0∞) : expNegENNReal t ≠ ⊤ := ENNReal.coe_ne_top

@[simp, grind =] theorem expNegENNReal_eq_zero_iff {t : ℝ≥0∞} : expNegENNReal t = 0 ↔ t = ⊤ := by
  simp [expNegENNReal_def]

@[simp, grind =] theorem expNegENNReal_pos_iff {t : ℝ≥0∞} : 0 < expNegENNReal t ↔ t ≠ ⊤ := by
  rw [pos_iff_ne_zero, ne_eq, expNegENNReal_eq_zero_iff]

theorem expNegENNReal_antitone : Antitone expNegENNReal :=
  fun _ _ h ↦ ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg h)

theorem expNegENNReal_add (a b : ℝ≥0∞) :
    expNegENNReal (a + b) = expNegENNReal a * expNegENNReal b := by simp [expNegENNReal_def]

theorem expNegENNReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    expNegENNReal (∑ i ∈ s, f i) = ∏ i ∈ s, expNegENNReal (f i) := by
  simp [expNegENNReal_def, ENNReal.expNeg_sum]

theorem expNegENNReal_tsum {ι : Type*} (f : ι → ℝ≥0∞) :
    expNegENNReal (∑' i, f i) = ∏' i, expNegENNReal (f i) := ENNReal.coe_expNeg_tsum f

@[fun_prop] theorem continuous_expNegENNReal : Continuous expNegENNReal :=
  ENNReal.continuous_coe.comp ENNReal.continuous_expNeg

@[fun_prop] theorem measurable_expNegENNReal : Measurable expNegENNReal :=
  continuous_expNegENNReal.measurable

theorem toReal_expNegENNReal {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (expNegENNReal t).toReal = Real.exp (-t.toReal) := by
  rw [expNegENNReal_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem inv_expNegENNReal {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (expNegENNReal t)⁻¹ = ENNReal.ofReal (Real.exp t.toReal) := by
  rw [expNegENNReal_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]

/-- Exact telescoping identity for `1 - expNegENNReal (a + b)`. -/
theorem one_sub_expNegENNReal_add (a b : ℝ≥0∞) :
    1 - expNegENNReal (a + b) =
      (1 - expNegENNReal a) + expNegENNReal a * (1 - expNegENNReal b) := by
  have ha := ENNReal.expNeg_le_one a; have hb := ENNReal.expNeg_le_one b
  have hab : ENNReal.expNeg a * ENNReal.expNeg b ≤ ENNReal.expNeg a :=
    mul_le_of_le_one_right (bot_le : 0 ≤ ENNReal.expNeg a) hb
  simp only [expNegENNReal_def, ENNReal.expNeg_add]
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_sub,
    ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal <| NNReal.eq <| by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ha, NNReal.coe_sub hb,
      NNReal.coe_sub (hab.trans ha), NNReal.coe_one]; ring

/-- Subadditivity of `t ↦ 1 - expNegENNReal t`. -/
theorem one_sub_expNegENNReal_add_le (a b : ℝ≥0∞) :
    1 - expNegENNReal (a + b) ≤ (1 - expNegENNReal a) + (1 - expNegENNReal b) := by
  rw [one_sub_expNegENNReal_add]; gcongr; exact mul_le_of_le_one_left' (expNegENNReal_le_one a)

theorem one_sub_expNegENNReal_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    1 - expNegENNReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (1 - expNegENNReal (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (one_sub_expNegENNReal_add_le _ _).trans (by gcongr)

/-- Infinite-sum subadditivity of `t ↦ 1 - expNegENNReal t`. -/
theorem one_sub_expNegENNReal_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) :
    1 - expNegENNReal (∑' i, f i) ≤ ∑' i, (1 - expNegENNReal (f i)) :=
  le_of_tendsto
    (((ENNReal.continuous_sub_left (by simp)).comp continuous_expNegENNReal).continuousAt.tendsto
      |>.comp (CompleteLattice.summable.hasSum (f := f)))
    (Filter.Eventually.of_forall fun s ↦
      (one_sub_expNegENNReal_finset_sum_le s f).trans (sum_le_tsum s))

/-- The nonnegative Mayer function `mayerFun φ β x y = 1 - exp(-β φ(x, y))` in `ℝ≥0∞`. -/
def mayerFun {S : Type*} (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x y : S) : ℝ≥0∞ :=
  1 - expNegENNReal ((β : ℝ≥0∞) * φ x y)
section MayerAPI
variable {S : Type*}
theorem mayerFun_def (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x y : S) :
    mayerFun φ β x y = 1 - expNegENNReal ((β : ℝ≥0∞) * φ x y) := (rfl)

@[simp, grind =] theorem mayerFun_zero_beta (φ : S → S → ℝ≥0∞) (x y : S) :
    mayerFun φ 0 x y = 0 := by simp [mayerFun_def]

theorem mayerFun_le_one (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x y : S) : mayerFun φ β x y ≤ 1 :=
  tsub_le_self

theorem mayerFun_ne_top (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x y : S) : mayerFun φ β x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mayerFun_le_one φ β x y)

theorem mayerFun_symm {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ) (β : ℝ≥0) (x y : S) :
    mayerFun φ β x y = mayerFun φ β y x := by simp [mayerFun_def, hφ x y]

theorem mayerFun_of_eq_zero {φ : S → S → ℝ≥0∞} {x y : S} (h : φ x y = 0) (β : ℝ≥0) :
    mayerFun φ β x y = 0 := by simp [mayerFun_def, h]

theorem mayerFun_of_eq_top {φ : S → S → ℝ≥0∞} {β : ℝ≥0} (hβ : β ≠ 0) {x y : S} (h : φ x y = ⊤) :
    mayerFun φ β x y = 1 := by simp [mayerFun_def, h, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ)]

theorem measurable_mayerFun [MeasurableSpace S] {φ : S → S → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (β : ℝ≥0) :
    Measurable (Function.uncurry (mayerFun φ β)) :=
  measurable_const.sub (measurable_expNegENNReal.comp (measurable_const.mul hφ))

theorem toReal_mayerFun {φ : S → S → ℝ≥0∞} {x y : S} (h : φ x y ≠ ⊤) (β : ℝ≥0) :
    (mayerFun φ β x y).toReal = 1 - Real.exp (-((β : ℝ) * (φ x y).toReal)) := by
  rw [mayerFun_def, ENNReal.toReal_sub_of_le (expNegENNReal_le_one _) ENNReal.one_ne_top,
    ENNReal.toReal_one, toReal_expNegENNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top h),
    ENNReal.toReal_mul, ENNReal.coe_toReal]
end MayerAPI
end ExpNegAndMayer

/-! ### Private `tsum`, equivalence, and measurability helpers -/

section ConfigHelpers

private lemma tsum_set_congr {S : Type*} {A B : Set S} (h : A = B) (f : S → ℝ≥0∞) :
    (∑' x : A, f x.val) = ∑' x : B, f x.val := by subst h; rfl

private lemma tsum_distinctTuples_congr {S : Type*} {m : ℕ} {A B : Set S} (h : A = B)
    (f : (Fin m → S) → ℝ≥0∞) :
    (∑' p : distinctTuples m A, f p.val) = ∑' p : distinctTuples m B, f p.val := by subst h; rfl

private lemma tsum_singleton {S : Type*} (y : S) (f : S → ℝ≥0∞) :
    (∑' z : ({y} : Set S), f z.val) = f y :=
  tsum_eq_single ⟨y, mem_singleton y⟩ fun z hz ↦ (hz (Subtype.ext
      (mem_singleton_iff.mp z.property))).elim

private lemma tsum_union_disjoint {S : Type*} {A B : Set S} (hdisj : Disjoint A B)
    (f : S → ℝ≥0∞) : (∑' x : ↑(A ∪ B), f x.val) = (∑' x : A, f x.val) + (∑' x : B, f x.val) := by
  rw [tsum_subtype (A ∪ B) f, tsum_subtype A f, tsum_subtype B f,
    Set.indicator_union_of_disjoint hdisj f, tsum_add]

private lemma inv_two_mul_add_self (a : ℝ≥0∞) : (2 : ℝ≥0∞)⁻¹ * (a + a) = a := by
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma poissonConfigMeasure_congr {S : Type*} [TopologicalSpace S] [Bornology S]
    [MeasurableSpace S] (z : ℝ≥0) {ν₁ ν₂ : Measure S} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h : ν₁ = ν₂) : poissonConfigMeasure z ν₁ = poissonConfigMeasure z ν₂ := by subst h; rfl

private lemma tsum_distinctTuples_two_eq_double {S : Type*} (φ : S → S → ℝ≥0∞) (A : Set S) :
    (∑' p : distinctTuples 2 A, φ (p.val 0) (p.val 1)) =
      ∑' x : A, ∑' y : A, ({q : S × S | q.1 ≠ q.2}).indicator (Function.uncurry φ)
          (x.val, y.val) := by
  let D : Set (A × A) := {r : A × A | r.1.val ≠ r.2.val}
  let e : distinctTuples 2 A ≃ D :=
    { toFun := fun p ↦ let hp := mem_distinctTuples_iff.mp p.property
        ⟨(⟨p.val 0, hp.2 ⟨0, rfl⟩⟩, ⟨p.val 1, hp.2 ⟨1, rfl⟩⟩), fun h ↦ absurd (hp.1 h) (by decide)⟩
      invFun := fun q ↦ ⟨![q.val.1.val, q.val.2.val], mem_distinctTuples_iff.mpr
        ⟨fun i j hij ↦ match i, j with
          | 0, 0 => rfl
          | 0, 1 => absurd hij q.property
          | 1, 0 => absurd hij.symm q.property
          | 1, 1 => rfl,
         by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [q.val.1.property, q.val.2.property]⟩⟩
      left_inv := fun p ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]; change (∑' q : D, φ q.val.1.val q.val.2.val) = _
  rw [tsum_subtype D (fun r : A × A ↦ φ r.1.val r.2.val), tsum_prod']
  exact tsum_congr fun x ↦ tsum_congr fun y ↦ by by_cases hxy : x.val = y.val <;> simp [D, hxy]

private lemma tsum_distinctTuples_two_union_disjoint {S : Type*} (φ : S → S → ℝ≥0∞)
    {A B : Set S} (hdisj : Disjoint A B) :
    (∑' p : distinctTuples 2 (A ∪ B), φ (p.val 0) (p.val 1)) =
      (∑' p : distinctTuples 2 A, φ (p.val 0) (p.val 1)) +
      (∑' p : distinctTuples 2 B, φ (p.val 0) (p.val 1)) +
      ((∑' x : A, ∑' y : B, φ x.val y.val) + (∑' x : B, ∑' y : A, φ x.val y.val)) := by
  let ψ : S × S → ℝ≥0∞ := ({q : S × S | q.1 ≠ q.2}).indicator (Function.uncurry φ)
  rw [tsum_distinctTuples_two_eq_double φ (A ∪ B), tsum_distinctTuples_two_eq_double φ A,
    tsum_distinctTuples_two_eq_double φ B]
  change (∑' x : ↑(A ∪ B), ∑' y : ↑(A ∪ B), ψ (x.val, y.val)) = _
  rw [tsum_union_disjoint hdisj (fun x ↦ ∑' y : ↑(A ∪ B), ψ (x, y.val)),
    show (∑' x : A, ∑' y : ↑(A ∪ B), ψ (x.val, y.val)) =
      (∑' x : A, ∑' y : A, ψ (x.val, y.val)) + ∑' x : A, ∑' y : B, φ x.val y.val by
        rw [← tsum_add]; exact tsum_congr fun x ↦ by
          rw [tsum_union_disjoint hdisj (fun y ↦ ψ (x.val, y))]; congr 1
          exact tsum_congr fun y ↦ indicator_of_mem
            (show x.val ≠ y.val from fun h ↦ hdisj.le_bot ⟨x.property, h ▸ y.property⟩) _,
    show (∑' x : B, ∑' y : ↑(A ∪ B), ψ (x.val, y.val)) =
      (∑' x : B, ∑' y : A, φ x.val y.val) + ∑' x : B, ∑' y : B, ψ (x.val, y.val) by
        rw [← tsum_add]; exact tsum_congr fun x ↦ by
          rw [tsum_union_disjoint hdisj (fun y ↦ ψ (x.val, y))]; congr 1
          exact tsum_congr fun y ↦ indicator_of_mem
            (show x.val ≠ y.val from fun h ↦ hdisj.le_bot ⟨h ▸ y.property, x.property⟩) _]
  ac_rfl

private lemma measurable_tsum_pts_prod_local (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ (k : ℝ); let A : ℕ → Set S := disjointed B
    have heq : (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val)) =
        fun p ↦ ∑' k : ℕ, ∑' y : ↑(p.2.pts ∩ A k), g (p.1, y.val) := funext fun ⟨a, ω⟩ ↦ by
      rw [tsum_subtype ω.pts (fun y ↦ g (a, y))]
      simp_rw [tsum_subtype (ω.pts ∩ A _) (fun y ↦ g (a, y))]; rw [tsum_comm]
      refine tsum_congr fun y ↦ ?_
      have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ A k := mem_iUnion.mp <| by
        rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
      rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem
        (fun (h : y ∈ ω.pts ∩ A n) ↦ (disjoint_disjointed B hn).le_bot ⟨h.2, hyk⟩) _]
      by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]
    rw [heq]; exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma measure_ne_top_of_isBounded {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν] {Λ : Set S} (hΛb : IsBounded Λ) :
    ν Λ ≠ ⊤ := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact ((measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top).ne
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty Λ, measure_empty]; exact ENNReal.zero_ne_top

end ConfigHelpers

/-! ### Interaction energies and Boltzmann weights on `PointConfig S` -/

section EnergiesAndWeights
variable {S : Type*} [Bornology S]

/-- Energy `∑_{y ∈ ω} φ(x, y)` of inserting a particle at `x` into configuration `ω`. -/
def insertionPairEnergy (φ : S → S → ℝ≥0∞) (x : S) (ω : PointConfig S) : ℝ≥0∞ :=
  ∑' y : ω.pts, φ x y.val

/-- Boltzmann factor `exp(-β ∑_{y ∈ ω} φ(x, y))` for inserting a particle at `x` into `ω`. -/
def insertionBoltzmannFactor (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (x : S) (ω : PointConfig S) : ℝ≥0∞ :=
  expNegENNReal ((β : ℝ≥0∞) * insertionPairEnergy φ x ω)

/-- Internal pair energy `(1/2) ∑_{(x, y) ∈ (ω ∩ Λ)^{(2)}_≠} φ(x, y)` inside window `Λ`. -/
def internalPairEnergy (φ : S → S → ℝ≥0∞) (Λ : Set S) (ω : PointConfig S) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∑' p : distinctTuples 2 (ω.pts ∩ Λ), φ (p.val 0) (p.val 1)

/-- Boundary interaction energy `∑_{x ∈ ω ∩ Λ} ∑_{y ∈ γ ∩ Λᶜ} φ(x, y)`. -/
def boundaryPairEnergy (φ : S → S → ℝ≥0∞) (Λ : Set S) (ω γ : PointConfig S) : ℝ≥0∞ :=
  ∑' x : ↑(ω.pts ∩ Λ), ∑' y : ↑(γ.pts ∩ Λᶜ), φ x.val y.val

/-- Total window pair Hamiltonian `H_Λ(ω | γ)` combining internal and boundary energies. -/
def windowPairHamiltonian (φ : S → S → ℝ≥0∞) (Λ : Set S) (ω γ : PointConfig S) : ℝ≥0∞ :=
  internalPairEnergy φ Λ ω + boundaryPairEnergy φ Λ ω γ

/-- Window Boltzmann weight `exp(-β H_Λ(ω | γ))` in `ℝ≥0∞`. -/
def windowBoltzmannWeight (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (Λ : Set S) (ω γ : PointConfig S) :
    ℝ≥0∞ :=
  expNegENNReal ((β : ℝ≥0∞) * windowPairHamiltonian φ Λ ω γ)

@[simp, grind =] theorem insertionPairEnergy_zero_potential (x : S) (ω : PointConfig S) :
    insertionPairEnergy (fun _ _ ↦ 0) x ω = 0 := by simp [insertionPairEnergy]

@[simp, grind =] theorem insertionBoltzmannFactor_zero_potential (β : ℝ≥0) (x : S)
    (ω : PointConfig S) : insertionBoltzmannFactor (fun _ _ ↦ 0) β x ω = 1 := by
  simp [insertionBoltzmannFactor]

@[simp, grind =] theorem internalPairEnergy_zero_potential (Λ : Set S) (ω : PointConfig S) :
    internalPairEnergy (fun _ _ ↦ 0) Λ ω = 0 := by simp [internalPairEnergy]

@[simp, grind =] theorem boundaryPairEnergy_zero_potential (Λ : Set S) (ω γ : PointConfig S) :
    boundaryPairEnergy (fun _ _ ↦ 0) Λ ω γ = 0 := by simp [boundaryPairEnergy]

@[simp, grind =] theorem windowPairHamiltonian_zero_potential (Λ : Set S) (ω γ : PointConfig S) :
    windowPairHamiltonian (fun _ _ ↦ 0) Λ ω γ = 0 := by simp [windowPairHamiltonian]

@[simp, grind =] theorem windowBoltzmannWeight_zero_potential (β : ℝ≥0) (Λ : Set S)
    (ω γ : PointConfig S) : windowBoltzmannWeight (fun _ _ ↦ 0) β Λ ω γ = 1 := by
  simp [windowBoltzmannWeight]

section EnergyAPI
variable (φ : S → S → ℝ≥0∞)

theorem insertionPairEnergy_def (x : S) (ω : PointConfig S) :
    insertionPairEnergy φ x ω = ∑' y : ω.pts, φ x y.val := (rfl)

@[simp, grind =] theorem insertionPairEnergy_empty (x : S) :
    insertionPairEnergy φ x PointConfig.empty = 0 := by simp [insertionPairEnergy_def]

@[simp, grind =] theorem insertionPairEnergy_singleton (x y : S) :
    insertionPairEnergy φ x (PointConfig.singleton y) = φ x y := by
  rw [insertionPairEnergy_def, tsum_set_congr (PointConfig.pts_singleton y) (fun z ↦ φ x z),
    tsum_singleton]

/-- Inserting a fresh point `y ∉ ω.pts` adds `φ x y` to the insertion energy. -/
theorem insertionPairEnergy_insertPt (x : S) {y : S} {ω : PointConfig S} (hy : y ∉ ω.pts) :
    insertionPairEnergy φ x (ω.insertPt y) = φ x y + insertionPairEnergy φ x ω := by
  rw [insertionPairEnergy_def, insertionPairEnergy_def,
    tsum_set_congr (by rw [PointConfig.pts_insertPt, ← singleton_union]) (fun z ↦ φ x z),
    tsum_union_disjoint (disjoint_singleton_left.mpr hy) (fun z ↦ φ x z), tsum_singleton]

/-- Insertion energy is additive over disjoint unions of configurations. -/
theorem insertionPairEnergy_union_disjoint (x : S) {ω₁ ω₂ : PointConfig S}
    (hdisj : Disjoint ω₁.pts ω₂.pts) :
    insertionPairEnergy φ x (ω₁.union ω₂) =
      insertionPairEnergy φ x ω₁ + insertionPairEnergy φ x ω₂ := by
  rw [insertionPairEnergy_def, insertionPairEnergy_def, insertionPairEnergy_def,
    tsum_set_congr (PointConfig.pts_union ω₁ ω₂) (fun z ↦ φ x z), tsum_union_disjoint hdisj]

/-- Insertion energy splits additively across `PointConfig.concat Λ ω γ`. -/
theorem insertionPairEnergy_concat (Λ : Set S) (x : S) (ω γ : PointConfig S) :
    insertionPairEnergy φ x (PointConfig.concat Λ ω γ) =
      insertionPairEnergy φ x (ω.window Λ) + insertionPairEnergy φ x (γ.window Λᶜ) := by
  rw [PointConfig.concat_def]
  exact insertionPairEnergy_union_disjoint φ x (by
    rw [PointConfig.pts_window, PointConfig.pts_window]
    exact disjoint_compl_right.mono inter_subset_right inter_subset_right)

theorem insertionBoltzmannFactor_def (β : ℝ≥0) (x : S) (ω : PointConfig S) :
    insertionBoltzmannFactor φ β x ω = expNegENNReal ((β : ℝ≥0∞) * insertionPairEnergy φ x ω) :=
  (rfl)

@[simp, grind =] theorem insertionBoltzmannFactor_empty (β : ℝ≥0) (x : S) :
    insertionBoltzmannFactor φ β x PointConfig.empty = 1 := by simp [insertionBoltzmannFactor_def]

@[simp, grind =] theorem insertionBoltzmannFactor_zero_beta (x : S) (ω : PointConfig S) :
    insertionBoltzmannFactor φ 0 x ω = 1 := by simp [insertionBoltzmannFactor_def]

theorem insertionBoltzmannFactor_le_one (β : ℝ≥0) (x : S) (ω : PointConfig S) :
    insertionBoltzmannFactor φ β x ω ≤ 1 := expNegENNReal_le_one _

theorem insertionBoltzmannFactor_ne_top (β : ℝ≥0) (x : S) (ω : PointConfig S) :
    insertionBoltzmannFactor φ β x ω ≠ ⊤ := expNegENNReal_ne_top _

theorem insertionBoltzmannFactor_insertPt (β : ℝ≥0) (x : S) {y : S} {ω : PointConfig S}
    (hy : y ∉ ω.pts) :
    insertionBoltzmannFactor φ β x (ω.insertPt y) =
      expNegENNReal ((β : ℝ≥0∞) * φ x y) * insertionBoltzmannFactor φ β x ω := by
  rw [insertionBoltzmannFactor_def, insertionPairEnergy_insertPt φ x hy, mul_add,
    expNegENNReal_add, insertionBoltzmannFactor_def]

theorem insertionBoltzmannFactor_concat (β : ℝ≥0) (Λ : Set S) (x : S) (ω γ : PointConfig S) :
    insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ) =
      insertionBoltzmannFactor φ β x (ω.window Λ) *
        insertionBoltzmannFactor φ β x (γ.window Λᶜ) := by
  rw [insertionBoltzmannFactor_def, insertionPairEnergy_concat, mul_add, expNegENNReal_add,
    insertionBoltzmannFactor_def, insertionBoltzmannFactor_def]

/-- Mayer-function union bound `1 - exp(-β E(x, ω)) ≤ ∑_{y ∈ ω} (1 - exp(-β φ(x, y)))`. -/
theorem one_sub_insertionBoltzmannFactor_le_tsum_mayerFun (β : ℝ≥0) (x : S) (ω : PointConfig S) :
    1 - insertionBoltzmannFactor φ β x ω ≤ ∑' y : ω.pts, mayerFun φ β x y.val := by
  rw [insertionBoltzmannFactor_def, insertionPairEnergy_def, ← ENNReal.tsum_mul_left]
  exact one_sub_expNegENNReal_tsum_le fun y : ω.pts ↦ (β : ℝ≥0∞) * φ x y.val

variable (Λ : Set S)
theorem internalPairEnergy_def (ω : PointConfig S) :
    internalPairEnergy φ Λ ω =
      (2 : ℝ≥0∞)⁻¹ * ∑' p : distinctTuples 2 (ω.pts ∩ Λ), φ (p.val 0) (p.val 1) := (rfl)

@[simp, grind =] theorem internalPairEnergy_empty :
    internalPairEnergy φ Λ PointConfig.empty = 0 := by
  rw [internalPairEnergy_def, PointConfig.pts_empty, empty_inter]
  simp [distinctTuples_succ_empty 1]

@[simp, grind =] theorem internalPairEnergy_singleton (x : S) :
    internalPairEnergy φ Λ (PointConfig.singleton x) = 0 := by
  rw [internalPairEnergy_def, tsum_distinctTuples_two_eq_double,
    tsum_eq_zero_iff.mpr fun a ↦ tsum_eq_zero_iff.mpr fun b ↦ by
      have ha : a.val = x := by simpa [PointConfig.pts_singleton] using a.property.1
      have hb : b.val = x := by simpa [PointConfig.pts_singleton] using b.property.1
      simp [ha, hb], mul_zero]

@[simp, grind =] theorem internalPairEnergy_window (ω : PointConfig S) :
    internalPairEnergy φ Λ (ω.window Λ) = internalPairEnergy φ Λ ω :=
  congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (tsum_distinctTuples_congr
    (by rw [PointConfig.pts_window, inter_assoc, inter_self]) (fun p ↦ φ (p 0) (p 1)))

theorem boundaryPairEnergy_def (ω γ : PointConfig S) :
    boundaryPairEnergy φ Λ ω γ = ∑' x : ↑(ω.pts ∩ Λ), ∑' y : ↑(γ.pts ∩ Λᶜ), φ x.val y.val := (rfl)

@[simp, grind =] theorem boundaryPairEnergy_empty_left (γ : PointConfig S) :
    boundaryPairEnergy φ Λ PointConfig.empty γ = 0 := by simp [boundaryPairEnergy_def]

@[simp, grind =] theorem boundaryPairEnergy_empty_right (ω : PointConfig S) :
    boundaryPairEnergy φ Λ ω PointConfig.empty = 0 := by simp [boundaryPairEnergy_def]

@[simp, grind =] theorem boundaryPairEnergy_window_left (ω γ : PointConfig S) :
    boundaryPairEnergy φ Λ (ω.window Λ) γ = boundaryPairEnergy φ Λ ω γ :=
  tsum_set_congr (by rw [PointConfig.pts_window, inter_assoc, inter_self])
    (fun z ↦ ∑' y : ↑(γ.pts ∩ Λᶜ), φ z y.val)

@[simp, grind =] theorem boundaryPairEnergy_window_compl_right (ω γ : PointConfig S) :
    boundaryPairEnergy φ Λ ω (γ.window Λᶜ) = boundaryPairEnergy φ Λ ω γ :=
  tsum_congr fun x ↦
    tsum_set_congr (by rw [PointConfig.pts_window, inter_assoc, inter_self]) (fun y ↦ φ x.val y)

theorem windowPairHamiltonian_def (ω γ : PointConfig S) :
    windowPairHamiltonian φ Λ ω γ = internalPairEnergy φ Λ ω + boundaryPairEnergy φ Λ ω γ := (rfl)

@[simp, grind =] theorem windowPairHamiltonian_empty_left (γ : PointConfig S) :
    windowPairHamiltonian φ Λ PointConfig.empty γ = 0 := by simp [windowPairHamiltonian_def]

@[simp, grind =] theorem windowPairHamiltonian_window_left (ω γ : PointConfig S) :
    windowPairHamiltonian φ Λ (ω.window Λ) γ = windowPairHamiltonian φ Λ ω γ := by
  simp [windowPairHamiltonian_def]

@[simp, grind =] theorem windowPairHamiltonian_window_compl_right (ω γ : PointConfig S) :
    windowPairHamiltonian φ Λ ω (γ.window Λᶜ) = windowPairHamiltonian φ Λ ω γ := by
  simp [windowPairHamiltonian_def]

@[simp, grind =] theorem windowBoltzmannWeight_zero_beta (ω γ : PointConfig S) :
    windowBoltzmannWeight φ 0 Λ ω γ = 1 := by simp [windowBoltzmannWeight]
end EnergyAPI

section BoltzmannAPI
variable (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (Λ : Set S)
theorem windowBoltzmannWeight_def (ω γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ ω γ =
      expNegENNReal ((β : ℝ≥0∞) * windowPairHamiltonian φ Λ ω γ) := (rfl)

@[simp, grind =] theorem windowBoltzmannWeight_empty_left (γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ PointConfig.empty γ = 1 := by simp [windowBoltzmannWeight_def]

theorem windowBoltzmannWeight_le_one (ω γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ ω γ ≤ 1 := expNegENNReal_le_one _

theorem windowBoltzmannWeight_ne_top (ω γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ ω γ ≠ ⊤ := expNegENNReal_ne_top _

@[simp, grind =] theorem windowBoltzmannWeight_window_left (ω γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ (ω.window Λ) γ = windowBoltzmannWeight φ β Λ ω γ := by
  simp [windowBoltzmannWeight_def]

@[simp, grind =] theorem windowBoltzmannWeight_window_compl_right (ω γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ ω (γ.window Λᶜ) = windowBoltzmannWeight φ β Λ ω γ := by
  simp [windowBoltzmannWeight_def]
end BoltzmannAPI

/-- **Single-point peeling identity for `windowPairHamiltonian`**: for symmetric `φ`, `x ∈ Λ`, and
`x ∉ ω.pts`, inserting `x` adds `insertionPairEnergy φ x (concat Λ ω γ)`. -/
theorem windowPairHamiltonian_insertPt {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    {Λ : Set S} {x : S} (hxΛ : x ∈ Λ) {ω : PointConfig S} (hxω : x ∉ ω.pts)
    (γ : PointConfig S) :
    windowPairHamiltonian φ Λ (ω.insertPt x) γ =
      windowPairHamiltonian φ Λ ω γ + insertionPairEnergy φ x (PointConfig.concat Λ ω γ) := by
  have hdisj : Disjoint ({x} : Set S) (ω.pts ∩ Λ) := disjoint_singleton_left.mpr fun h ↦ hxω h.1
  have hset : (ω.insertPt x).pts ∩ Λ = {x} ∪ (ω.pts ∩ Λ) := by
    ext y; simp only [PointConfig.pts_insertPt, mem_inter_iff, mem_insert_iff, mem_union,
      mem_singleton_iff]; by_cases hy : y = x <;> simp [hy, hxΛ]
  have hint : internalPairEnergy φ Λ (ω.insertPt x) =
      internalPairEnergy φ Λ ω + insertionPairEnergy φ x (ω.window Λ) := by
    rw [internalPairEnergy_def, tsum_distinctTuples_congr hset (fun p ↦ φ (p 0) (p 1)),
      tsum_distinctTuples_two_union_disjoint φ hdisj,
      show (∑' p : distinctTuples 2 ({x} : Set S), φ (p.val 0) (p.val 1)) = 0 by
        rw [tsum_distinctTuples_two_eq_double]
        exact tsum_eq_zero_iff.mpr fun a ↦ tsum_eq_zero_iff.mpr fun b ↦ by
          simp [mem_singleton_iff.mp a.property, mem_singleton_iff.mp b.property],
      zero_add, tsum_singleton x (fun z ↦ ∑' y : ↑(ω.pts ∩ Λ), φ z y.val),
      show (∑' y : ↑(ω.pts ∩ Λ), ∑' a : ({x} : Set S), φ y.val a.val) =
        ∑' y : ↑(ω.pts ∩ Λ), φ x y.val from tsum_congr fun y ↦ by
          rw [tsum_singleton x (fun z ↦ φ y.val z), hφ y.val x],
      mul_add, inv_two_mul_add_self, internalPairEnergy_def, insertionPairEnergy_def,
      tsum_set_congr (PointConfig.pts_window Λ ω) (fun z ↦ φ x z)]
  have hbd : boundaryPairEnergy φ Λ (ω.insertPt x) γ =
      boundaryPairEnergy φ Λ ω γ + insertionPairEnergy φ x (γ.window Λᶜ) := by
    rw [boundaryPairEnergy_def, tsum_set_congr hset (fun z ↦ ∑' y : ↑(γ.pts ∩ Λᶜ), φ z y.val),
      tsum_union_disjoint hdisj (fun z ↦ ∑' y : ↑(γ.pts ∩ Λᶜ), φ z y.val),
      tsum_singleton x (fun z ↦ ∑' y : ↑(γ.pts ∩ Λᶜ), φ z y.val), add_comm, boundaryPairEnergy_def,
      insertionPairEnergy_def, tsum_set_congr (PointConfig.pts_window Λᶜ γ) (fun z ↦ φ x z)]
  rw [windowPairHamiltonian_def, hint, hbd, windowPairHamiltonian_def, insertionPairEnergy_concat]
  ac_rfl

/-- **Single-point peeling identity for `windowBoltzmannWeight`**. -/
theorem windowBoltzmannWeight_insertPt {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (β : ℝ≥0) {Λ : Set S} {x : S} (hxΛ : x ∈ Λ) {ω : PointConfig S} (hxω : x ∉ ω.pts)
    (γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ (ω.insertPt x) γ =
      windowBoltzmannWeight φ β Λ ω γ *
        insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ) := by
  rw [windowBoltzmannWeight_def, windowPairHamiltonian_insertPt hφ hxΛ hxω γ, mul_add,
    expNegENNReal_add, windowBoltzmannWeight_def, insertionBoltzmannFactor_def]

/-- **Nested-window Hamiltonian decomposition**: for symmetric `φ` and `Δ ⊆ Λ`, `H_Λ(ω_Δ η | γ)`
splits as `H_Δ(ω | η_Λ γ) + H_{Λ \ Δ}(η | γ_{Λᶜ})`. -/
theorem windowPairHamiltonian_concat_of_subset {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) {Δ Λ : Set S} (hΔΛ : Δ ⊆ Λ) (ω η γ : PointConfig S) :
    windowPairHamiltonian φ Λ (PointConfig.concat Δ ω η) γ =
      windowPairHamiltonian φ Δ ω (PointConfig.concat Λ η γ) +
        windowPairHamiltonian φ (Λ \ Δ) η (γ.window Λᶜ) := by
  let A : Set S := ω.pts ∩ Δ; let B : Set S := η.pts ∩ (Λ \ Δ); let C : Set S := γ.pts ∩ Λᶜ
  have hAB : Disjoint A B := disjoint_left.mpr fun _ hxA hxB ↦ hxB.2.2 hxA.2
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hxB hxC ↦ hxC.2 hxB.2.1
  have hset_int : (PointConfig.concat Δ ω η).pts ∩ Λ = A ∪ B := by
    ext x; simp only [PointConfig.pts_concat, mem_inter_iff, mem_union, mem_compl_iff,
      Set.mem_sdiff, A, B]; have := @hΔΛ x; tauto
  have hset_ext : (PointConfig.concat Λ η γ).pts ∩ Δᶜ = B ∪ C := by
    ext x; simp only [PointConfig.pts_concat, mem_inter_iff, mem_union, mem_compl_iff,
      Set.mem_sdiff, B, C]; have := @hΔΛ x; tauto
  have hset_γ : (γ.window Λᶜ).pts ∩ (Λ \ Δ)ᶜ = C := by
    ext x; simp only [PointConfig.pts_window, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, C]; tauto
  have hint : internalPairEnergy φ Λ (PointConfig.concat Δ ω η) =
      internalPairEnergy φ Δ ω + internalPairEnergy φ (Λ \ Δ) η +
        ∑' x : A, ∑' y : B, φ x.val y.val := by
    rw [internalPairEnergy_def, tsum_distinctTuples_congr hset_int (fun p ↦ φ (p 0) (p 1)),
      tsum_distinctTuples_two_union_disjoint φ hAB,
      show (∑' x : B, ∑' y : A, φ x.val y.val) = ∑' x : A, ∑' y : B, φ x.val y.val by
        rw [tsum_comm]; exact tsum_congr fun x ↦ tsum_congr fun y ↦ hφ y.val x.val,
      mul_add, mul_add, inv_two_mul_add_self]; rfl
  have hbd_L : boundaryPairEnergy φ Λ (PointConfig.concat Δ ω η) γ =
      (∑' x : A, ∑' y : C, φ x.val y.val) + ∑' x : B, ∑' y : C, φ x.val y.val := by
    rw [boundaryPairEnergy_def, tsum_set_congr hset_int (fun z ↦ ∑' y : C, φ z y.val),
      tsum_union_disjoint hAB (fun z ↦ ∑' y : C, φ z y.val)]
  have hbd_Δ : boundaryPairEnergy φ Δ ω (PointConfig.concat Λ η γ) =
      (∑' x : A, ∑' y : B, φ x.val y.val) + ∑' x : A, ∑' y : C, φ x.val y.val := by
    rw [boundaryPairEnergy_def, ← tsum_add]; exact tsum_congr fun x ↦ by
      rw [tsum_set_congr hset_ext (fun y ↦ φ x.val y), tsum_union_disjoint hBC (fun y ↦ φ x.val y)]
  have hbd_rest : boundaryPairEnergy φ (Λ \ Δ) η (γ.window Λᶜ) =
      ∑' x : B, ∑' y : C, φ x.val y.val :=
          tsum_congr fun x ↦ tsum_set_congr hset_γ (fun y ↦ φ x.val y)
  rw [windowPairHamiltonian_def, windowPairHamiltonian_def, windowPairHamiltonian_def,
    hint, hbd_L, hbd_Δ, hbd_rest]; ac_rfl

/-- **Nested-window Boltzmann weight factorization**. -/
theorem windowBoltzmannWeight_concat_of_subset {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) {Δ Λ : Set S} (hΔΛ : Δ ⊆ Λ) (β : ℝ≥0)
    (ω η γ : PointConfig S) :
    windowBoltzmannWeight φ β Λ (PointConfig.concat Δ ω η) γ =
      windowBoltzmannWeight φ β Δ ω (PointConfig.concat Λ η γ) *
        windowBoltzmannWeight φ β (Λ \ Δ) η (γ.window Λᶜ) := by
  rw [windowBoltzmannWeight_def, windowPairHamiltonian_concat_of_subset hφ hΔΛ ω η γ,
    mul_add, expNegENNReal_add, windowBoltzmannWeight_def, windowBoltzmannWeight_def]

end EnergiesAndWeights

/-! ### Joint measurability of energies and Boltzmann weights -/

section EnergyMeasurability
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma measurable_double_tsum_window {ψ : S × S → ℝ≥0∞} (hψ : Measurable ψ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun p : PointConfig S × PointConfig S ↦
      ∑' x : ↑(p.1.pts ∩ A), ∑' y : ↑(p.2.pts ∩ B), ψ (x.val, y.val) := by
  have houter := measurable_tsum_pts_prod_local (PointConfig S)
    ((measurable_tsum_pts_prod_local S hψ).comp measurable_swap)
  have heq : (fun p : PointConfig S × PointConfig S ↦
      ∑' x : ↑(p.1.pts ∩ A), ∑' y : ↑(p.2.pts ∩ B), ψ (x.val, y.val)) =
      fun p ↦ ∑' x : (p.1.window A).pts, ∑' y : (p.2.window B).pts, ψ (x.val, y.val) :=
    funext fun ⟨ω, γ⟩ ↦ by
      calc (∑' x : ↑(ω.pts ∩ A), ∑' y : ↑(γ.pts ∩ B), ψ (x.val, y.val))
          = ∑' x : ↑(ω.pts ∩ A), ∑' y : (γ.window B).pts, ψ (x.val, y.val) :=
            tsum_congr fun x ↦ tsum_set_congr (PointConfig.pts_window B γ).symm (fun y ↦ ψ
                (x.val, y))
        _ = ∑' x : (ω.window A).pts, ∑' y : (γ.window B).pts, ψ (x.val, y.val) :=
            tsum_set_congr (PointConfig.pts_window A ω).symm
              (fun x ↦ ∑' y : (γ.window B).pts, ψ (x, y.val))
  rw [heq]; exact houter.comp (((measurable_window_of_measurableSet hB).comp measurable_snd).prodMk
    ((measurable_window_of_measurableSet hA).comp measurable_fst))

section MeasOfPhi
variable {φ : S → S → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ))
include hφ
/-- Joint measurability of `insertionPairEnergy φ` on `S × PointConfig S`. -/
theorem measurable_insertionPairEnergy :
    Measurable fun p : S × PointConfig S ↦ insertionPairEnergy φ p.1 p.2 :=
  measurable_tsum_pts_prod_local S hφ

/-- Joint measurability of `insertionBoltzmannFactor φ β` on `S × PointConfig S`. -/
theorem measurable_insertionBoltzmannFactor (β : ℝ≥0) :
    Measurable fun p : S × PointConfig S ↦ insertionBoltzmannFactor φ β p.1 p.2 :=
  measurable_expNegENNReal.comp (measurable_const.mul (measurable_insertionPairEnergy hφ))

/-- Joint measurability of `boundaryPairEnergy φ Λ` on `PointConfig S × PointConfig S`. -/
theorem measurable_boundaryPairEnergy {Λ : Set S} (hΛ : MeasurableSet Λ) :
    Measurable fun p : PointConfig S × PointConfig S ↦ boundaryPairEnergy φ Λ p.1 p.2 :=
  measurable_double_tsum_window hφ hΛ hΛ.compl

section ProperEnergyMeas
variable [ProperSpace S]
/-- Measurability of `internalPairEnergy φ Λ` on `PointConfig S` for measurable `Λ`. -/
theorem measurable_internalPairEnergy {Λ : Set S} (hΛ : MeasurableSet Λ) :
    Measurable fun ω : PointConfig S ↦ internalPairEnergy φ Λ ω := by
  let ψ : S × S → ℝ≥0∞ := ({q : S × S | q.1 ≠ q.2}).indicator (Function.uncurry φ)
  have hψ : Measurable ψ := hφ.indicator (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have heq : (fun ω : PointConfig S ↦ internalPairEnergy φ Λ ω) = fun ω ↦ (2 : ℝ≥0∞)⁻¹ *
      ∑' x : ↑(ω.pts ∩ Λ), ∑' y : ↑(ω.pts ∩ Λ), ψ (x.val, y.val) := funext fun ω ↦ by
    rw [internalPairEnergy_def, tsum_distinctTuples_two_eq_double φ (ω.pts ∩ Λ)]
  rw [heq]; exact measurable_const.mul
    ((measurable_double_tsum_window hψ hΛ hΛ).comp (measurable_id.prodMk measurable_id))

/-- Joint measurability of `windowPairHamiltonian φ Λ` on `PointConfig S × PointConfig S`. -/
theorem measurable_windowPairHamiltonian {Λ : Set S} (hΛ : MeasurableSet Λ) :
    Measurable fun p : PointConfig S × PointConfig S ↦ windowPairHamiltonian φ Λ p.1 p.2 :=
  ((measurable_internalPairEnergy hφ hΛ).comp measurable_fst).add
    (measurable_boundaryPairEnergy hφ hΛ)

/-- Joint measurability of `windowBoltzmannWeight φ β Λ` on `PointConfig S × PointConfig S`. -/
theorem measurable_windowBoltzmannWeight (β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ) :
    Measurable fun p : PointConfig S × PointConfig S ↦ windowBoltzmannWeight φ β Λ p.1 p.2 :=
  measurable_expNegENNReal.comp (measurable_const.mul (measurable_windowPairHamiltonian hφ hΛ))
end ProperEnergyMeas
end MeasOfPhi
end EnergyMeasurability

/-! ### Partition function, Gibbs specification kernel, and DLR consistency -/

section PartitionAndSpecification

section SpecDefs
variable {S : Type*} [TopologicalSpace S] [Bornology S] [MeasurableSpace S]
variable (ν : Measure S) [SigmaFinite ν] (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (Λ : Set S)
/-- Finite-volume partition function `Z_Λ(γ) = ∫⁻ ω, exp(-β H_Λ(ω | γ)) dπ^z_{ν,Λ}` in `ℝ≥0∞`. -/
def windowPartitionFun (γ : PointConfig S) : ℝ≥0∞ :=
  ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ ∂windowPoissonConfigMeasure z ν Λ

/-- Real-valued finite-volume partition function `(windowPartitionFun ν φ z β Λ γ).toReal`. -/
def windowPartitionFunReal (γ : PointConfig S) : ℝ := (windowPartitionFun ν φ z β Λ γ).toReal

/-- Finite-volume Gibbs specification kernel `γ_Λ(· | γ)` with respect to
`windowPoissonConfigMeasure z ν Λ`. -/
def gibbsSpecMeasure (γ : PointConfig S) : Measure (PointConfig S) :=
  (windowPoissonConfigMeasure z ν Λ).withDensity
    fun ω ↦ (windowPartitionFun ν φ z β Λ γ)⁻¹ * windowBoltzmannWeight φ β Λ ω γ

variable (γ : PointConfig S)
theorem windowPartitionFun_def : windowPartitionFun ν φ z β Λ γ =
    ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ ∂windowPoissonConfigMeasure z ν Λ := (rfl)

theorem windowPartitionFunReal_def :
    windowPartitionFunReal ν φ z β Λ γ = (windowPartitionFun ν φ z β Λ γ).toReal := (rfl)

@[simp, grind =] theorem windowPartitionFun_window_compl :
    windowPartitionFun ν φ z β Λ (γ.window Λᶜ) = windowPartitionFun ν φ z β Λ γ := by
  simp [windowPartitionFun_def]

theorem windowPartitionFunReal_nonneg : 0 ≤ windowPartitionFunReal ν φ z β Λ γ :=
  ENNReal.toReal_nonneg

theorem gibbsSpecMeasure_def : gibbsSpecMeasure ν φ z β Λ γ =
    (windowPoissonConfigMeasure z ν Λ).withDensity
      fun ω ↦ (windowPartitionFun ν φ z β Λ γ)⁻¹ * windowBoltzmannWeight φ β Λ ω γ := (rfl)

@[simp, grind =] theorem gibbsSpecMeasure_window_compl :
    gibbsSpecMeasure ν φ z β Λ (γ.window Λᶜ) = gibbsSpecMeasure ν φ z β Λ γ := by
  simp [gibbsSpecMeasure_def]
end SpecDefs

private lemma concat_concat_of_subset {S : Type*} [Bornology S] {Δ Λ : Set S} (hΔΛ : Δ ⊆ Λ)
    (ω η γ : PointConfig S) :
    PointConfig.concat Δ ω (PointConfig.concat Λ η γ) =
      PointConfig.concat Λ (PointConfig.concat Δ ω η) γ := by
  ext x; simp only [PointConfig.pts_concat, mem_union, mem_inter_iff, mem_compl_iff]
  have := @hΔΛ x; tauto

private lemma window_compl_concat_concat {S : Type*} [Bornology S] {Δ Λ : Set S}
    (ω η γ : PointConfig S) :
    (PointConfig.concat Λ (PointConfig.concat Δ ω η) γ).window Δᶜ =
      (PointConfig.concat Λ η γ).window Δᶜ := by
  ext x; simp only [PointConfig.pts_window, PointConfig.pts_concat, mem_inter_iff, mem_union,
    mem_compl_iff]; tauto

section ProperSpaceSpec
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

section SigmaFiniteSpec
variable (ν : Measure S) [SigmaFinite ν]

@[simp, grind =] theorem windowPartitionFun_zero_beta (φ : S → S → ℝ≥0∞) (z : ℝ≥0) (Λ : Set S)
    (γ : PointConfig S) : windowPartitionFun ν φ z 0 Λ γ = 1 := by simp [windowPartitionFun_def]

@[simp, grind =] theorem windowPartitionFun_zero_potential (z β : ℝ≥0) (Λ : Set S)
    (γ : PointConfig S) : windowPartitionFun ν (fun _ _ ↦ 0) z β Λ γ = 1 := by
  simp [windowPartitionFun_def]

@[simp, grind =] theorem gibbsSpecMeasure_zero_beta (φ : S → S → ℝ≥0∞) (z : ℝ≥0) (Λ : Set S)
    (γ : PointConfig S) : gibbsSpecMeasure ν φ z 0 Λ γ = windowPoissonConfigMeasure z ν Λ := by
  simp [gibbsSpecMeasure_def]

@[simp, grind =] theorem gibbsSpecMeasure_zero_potential (z β : ℝ≥0) (Λ : Set S)
    (γ : PointConfig S) :
    gibbsSpecMeasure ν (fun _ _ ↦ 0) z β Λ γ = windowPoissonConfigMeasure z ν Λ := by
  simp [gibbsSpecMeasure_def]

section UpperBounds
variable (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (Λ : Set S) (γ : PointConfig S)
theorem windowPartitionFun_le_one : windowPartitionFun ν φ z β Λ γ ≤ 1 :=
  (lintegral_mono fun ω ↦ windowBoltzmannWeight_le_one φ β Λ ω γ).trans_eq (by simp)

theorem windowPartitionFun_ne_top : windowPartitionFun ν φ z β Λ γ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (windowPartitionFun_le_one ν φ z β Λ γ)

theorem windowPartitionFunReal_le_one : windowPartitionFunReal ν φ z β Λ γ ≤ 1 := by
  simpa [windowPartitionFunReal_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (windowPartitionFun_le_one ν φ z β Λ γ)
end UpperBounds

section MeasSpec
variable {φ : S → S → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ)) (z β : ℝ≥0) {Λ : Set S}
  (hΛ : MeasurableSet Λ)
include hφ hΛ
/-- Measurability of `γ ↦ windowPartitionFun ν φ z β Λ γ` for measurable `φ` and `Λ`. -/
theorem measurable_windowPartitionFun :
    Measurable fun γ : PointConfig S ↦ windowPartitionFun ν φ z β Λ γ :=
  (measurable_windowBoltzmannWeight hφ β hΛ).lintegral_prod_left'

theorem measurable_windowPartitionFunReal :
    Measurable fun γ : PointConfig S ↦ windowPartitionFunReal ν φ z β Λ γ :=
  (measurable_windowPartitionFun ν hφ z β hΛ).ennreal_toReal

/-- Lebesgue integration against `gibbsSpecMeasure ν φ z β Λ γ`. -/
theorem lintegral_gibbsSpecMeasure (γ : PointConfig S) {f : PointConfig S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂gibbsSpecMeasure ν φ z β Λ γ = (windowPartitionFun ν φ z β Λ γ)⁻¹ *
      ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ * f ω ∂windowPoissonConfigMeasure z ν Λ := by
  have hw : Measurable fun ω ↦ windowBoltzmannWeight φ β Λ ω γ :=
    (measurable_windowBoltzmannWeight hφ β hΛ).of_uncurry_right
  have hd : Measurable fun ω ↦
      (windowPartitionFun ν φ z β Λ γ)⁻¹ * windowBoltzmannWeight φ β Λ ω γ :=
    measurable_const.mul hw
  rw [gibbsSpecMeasure_def, lintegral_withDensity_eq_lintegral_mul
    (windowPoissonConfigMeasure z ν Λ) hd hf]
  simp_rw [Pi.mul_apply]
  rw [lintegral_congr fun ω ↦ mul_assoc (windowPartitionFun ν φ z β Λ γ)⁻¹ _ (f ω)]
  exact lintegral_const_mul _ (hw.mul hf)

/-- Measurability of `γ ↦ ∫⁻ ω, f (ω, γ) ∂gibbsSpecMeasure ν φ z β Λ γ`. -/
theorem measurable_lintegral_gibbsSpecMeasure {f : PointConfig S × PointConfig S → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun γ : PointConfig S ↦ ∫⁻ ω, f (ω, γ) ∂gibbsSpecMeasure ν φ z β Λ γ := by
  have heq : (fun γ : PointConfig S ↦ ∫⁻ ω, f (ω, γ) ∂gibbsSpecMeasure ν φ z β Λ γ) =
      fun γ ↦ (windowPartitionFun ν φ z β Λ γ)⁻¹ *
        ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ * f (ω, γ) ∂windowPoissonConfigMeasure z ν Λ :=
    funext fun γ ↦ lintegral_gibbsSpecMeasure ν hφ z β hΛ γ
      (hf.comp (measurable_id.prodMk (measurable_const (a := γ))))
  rw [heq]; exact (measurable_windowPartitionFun ν hφ z β hΛ).inv.mul
    ((measurable_windowBoltzmannWeight hφ β hΛ).mul hf).lintegral_prod_left'
end MeasSpec
end SigmaFiniteSpec

section AtomlessSpec
variable (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]

section LowerBounds
variable (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ)
include hΛ
/-- Lower bound `exp(-z ν(Λ)) ≤ windowPartitionFun ν φ z β Λ γ` from the void configuration. -/
theorem expNegENNReal_le_windowPartitionFun (γ : PointConfig S) :
    expNegENNReal ((z : ℝ≥0∞) * ν Λ) ≤ windowPartitionFun ν φ z β Λ γ := by
  calc expNegENNReal ((z : ℝ≥0∞) * ν Λ)
      = windowPoissonConfigMeasure z ν Λ {PointConfig.empty} :=
        (windowPoissonConfigMeasure_singleton_empty z ν hΛ).symm
    _ = ∫⁻ _ in {PointConfig.empty}, (1 : ℝ≥0∞) ∂windowPoissonConfigMeasure z ν Λ := by simp
    _ = ∫⁻ ω in {PointConfig.empty}, windowBoltzmannWeight φ β Λ ω γ
          ∂windowPoissonConfigMeasure z ν Λ :=
        setLIntegral_congr_fun (measurableSet_singleton _) fun ω hω ↦ by
          rw [mem_singleton_iff.mp hω, windowBoltzmannWeight_empty_left]
    _ ≤ windowPartitionFun ν φ z β Λ γ := setLIntegral_le_lintegral _ _

/-- Strict positivity of `windowPartitionFun` on measurable windows with `ν Λ ≠ ⊤`. -/
theorem windowPartitionFun_pos (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    0 < windowPartitionFun ν φ z β Λ γ :=
  lt_of_lt_of_le (expNegENNReal_pos_iff.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top hνΛ))
    (expNegENNReal_le_windowPartitionFun ν φ z β hΛ γ)

theorem windowPartitionFun_ne_zero (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    windowPartitionFun ν φ z β Λ γ ≠ 0 := (windowPartitionFun_pos ν φ z β hΛ hνΛ γ).ne'

theorem windowPartitionFunReal_pos (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    0 < windowPartitionFunReal ν φ z β Λ γ :=
  ENNReal.toReal_pos (windowPartitionFun_ne_zero ν φ z β hΛ hνΛ γ)
    (windowPartitionFun_ne_top ν φ z β Λ γ)

/-- Lower bound `exp(-z ν(Λ)) ≤ gibbsSpecMeasure ν φ z β Λ γ {empty}` on the void atom. -/
theorem gibbsSpecMeasure_singleton_empty (γ : PointConfig S) :
    expNegENNReal ((z : ℝ≥0∞) * ν Λ) ≤ gibbsSpecMeasure ν φ z β Λ γ {PointConfig.empty} := by
  have h1 : (1 : ℝ≥0∞) ≤ (windowPartitionFun ν φ z β Λ γ)⁻¹ :=
    inv_one (G := ℝ≥0∞) ▸ ENNReal.inv_le_inv.mpr (windowPartitionFun_le_one ν φ z β Λ γ)
  rw [gibbsSpecMeasure_def, withDensity_apply _ (measurableSet_singleton _),
    setLIntegral_congr_fun (measurableSet_singleton _)
      (g := fun _ ↦ (windowPartitionFun ν φ z β Λ γ)⁻¹) fun ω hω ↦ by
      rw [mem_singleton_iff.mp hω, windowBoltzmannWeight_empty_left, mul_one],
    setLIntegral_const, windowPoissonConfigMeasure_singleton_empty z ν hΛ]
  exact (one_mul _).symm.trans_le (by rw [expNegENNReal_def]; gcongr)

/-- Domination of `gibbsSpecMeasure` by
`(expNegENNReal (z * ν Λ))⁻¹ • windowPoissonConfigMeasure`. -/
theorem gibbsSpecMeasure_le_inv_expNeg_smul_windowPoisson (γ : PointConfig S) :
    gibbsSpecMeasure ν φ z β Λ γ ≤
      (expNegENNReal ((z : ℝ≥0∞) * ν Λ))⁻¹ • windowPoissonConfigMeasure z ν Λ := by
  rw [gibbsSpecMeasure_def, ← withDensity_const]
  exact withDensity_mono <| Filter.Eventually.of_forall fun ω ↦
    (mul_le_mul' (ENNReal.inv_le_inv.mpr (expNegENNReal_le_windowPartitionFun ν φ z β hΛ γ))
      (windowBoltzmannWeight_le_one φ β Λ ω γ)).trans_eq (mul_one _)

/-- Exponential domination `gibbsSpecMeasure ≤ exp(z · ν(Λ)) • windowPoissonConfigMeasure` when
`ν Λ ≠ ⊤`. -/
theorem gibbsSpecMeasure_le_exp_mul_windowPoisson (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    gibbsSpecMeasure ν φ z β Λ γ ≤
      ENNReal.ofReal (Real.exp ((z : ℝ) * (ν Λ).toReal)) • windowPoissonConfigMeasure z ν Λ := by
  have hinv := inv_expNegENNReal (t := (z : ℝ≥0∞) * ν Λ) (ENNReal.mul_ne_top ENNReal.coe_ne_top hνΛ)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hinv
  rw [← hinv]; exact gibbsSpecMeasure_le_inv_expNeg_smul_windowPoisson ν φ z β hΛ γ
end LowerBounds

/-- On measurable windows with `ν Λ ≠ ⊤` and measurable `φ`, `gibbsSpecMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_gibbsSpecMeasure {φ : S → S → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ)
    (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) : IsProbabilityMeasure (gibbsSpecMeasure ν φ z β Λ γ) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_gibbsSpecMeasure ν hφ z β hΛ γ (f := fun _ ↦ 1) measurable_const]
  simp_rw [mul_one]
  exact ENNReal.inv_mul_cancel (windowPartitionFun_ne_zero ν φ z β hΛ hνΛ γ)
    (windowPartitionFun_ne_top ν φ z β Λ γ)

private lemma lintegral_windowPoissonConfigMeasure_eq_concat_of_subset (z : ℝ≥0) {Δ Λ : Set S}
    (hΔ : MeasurableSet Δ) (hΛ : MeasurableSet Λ) (hΔΛ : Δ ⊆ Λ) {g : PointConfig S → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ η, g η ∂windowPoissonConfigMeasure z ν Λ =
      ∫⁻ η, ∫⁻ ω, g (PointConfig.concat Δ ω η)
        ∂windowPoissonConfigMeasure z ν Δ ∂windowPoissonConfigMeasure z ν Λ := by
  have : NullSingletonClass (ν.restrict Λ) := ⟨fun x ↦
    le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩
  have hsub : windowPoissonConfigMeasure z (ν.restrict Λ) Δ = windowPoissonConfigMeasure z ν Δ := by
    rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z (ν.restrict Λ) hΔ,
      windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hΔ]
    exact poissonConfigMeasure_congr z (by rw [Measure.restrict_restrict hΔ, inter_eq_left.mpr hΔΛ])
  rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hΛ,
    lintegral_poissonConfigMeasure_eq_concat z (ν.restrict Λ) hΔ hg, hsub]

/-- **DLR specification consistency** (`γ_Λ γ_Δ = γ_Λ` for `Δ ⊆ Λ`): for symmetric measurable `φ`,
nested measurable windows `Δ ⊆ Λ` with `ν Λ ≠ ⊤`, and measurable `f : PointConfig S → ℝ≥0∞`. -/
theorem lintegral_gibbsSpecMeasure_consistency {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    {Δ Λ : Set S} (hΔ : MeasurableSet Δ) (hΛ : MeasurableSet Λ) (hΔΛ : Δ ⊆ Λ) (hνΛ : ν Λ ≠ ⊤)
    (γ : PointConfig S) {f : PointConfig S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ η, (∫⁻ ω, f (PointConfig.concat Δ ω (PointConfig.concat Λ η γ))
        ∂gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ η γ))
        ∂gibbsSpecMeasure ν φ z β Λ γ =
      ∫⁻ η, f (PointConfig.concat Λ η γ) ∂gibbsSpecMeasure ν φ z β Λ γ := by
  have hνΔ : ν Δ ≠ ⊤ := ne_top_of_le_ne_top hνΛ (measure_mono hΔΛ)
  let π_Λ := windowPoissonConfigMeasure z ν Λ; let π_Δ := windowPoissonConfigMeasure z ν Δ
  let w_Λ : PointConfig S → ℝ≥0∞ := fun η ↦ windowBoltzmannWeight φ β Λ η γ
  let F : PointConfig S → ℝ≥0∞ := fun η ↦
    ∫⁻ ω, f (PointConfig.concat Δ ω (PointConfig.concat Λ η γ))
      ∂gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ η γ)
  have hconcat_η : Measurable fun η : PointConfig S ↦ PointConfig.concat Λ η γ :=
    (measurable_concat_of_measurableSet hΛ).of_uncurry_right
  have hfc : Measurable fun η ↦ f (PointConfig.concat Λ η γ) := hf.comp hconcat_η
  have hF_meas : Measurable F := (measurable_lintegral_gibbsSpecMeasure ν hφ_meas z β hΔ
    (hf.comp (measurable_concat_of_measurableSet hΔ))).comp hconcat_η
  have hwΛ_meas : Measurable w_Λ := (measurable_windowBoltzmannWeight hφ_meas β hΛ).of_uncurry_right
  have hF_inv (ω' η : PointConfig S) : F (PointConfig.concat Δ ω' η) = F η := by
    have hwc := window_compl_concat_concat (Δ := Δ) (Λ := Λ) ω' η γ
    dsimp only [F]
    rw [show gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ (PointConfig.concat Δ ω' η) γ) =
      gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ η γ) by
        rw [← gibbsSpecMeasure_window_compl, hwc, gibbsSpecMeasure_window_compl]]
    refine lintegral_congr fun ω ↦ congrArg f ?_
    rw [← PointConfig.concat_window_compl_right Δ ω, hwc, PointConfig.concat_window_compl_right]
  rw [lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ γ hF_meas,
    lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ γ hfc]; congr 1
  change ∫⁻ η, w_Λ η * F η ∂π_Λ = ∫⁻ η, w_Λ η * f (PointConfig.concat Λ η γ) ∂π_Λ
  rw [lintegral_windowPoissonConfigMeasure_eq_concat_of_subset ν z hΔ hΛ hΔΛ
      (show Measurable fun η ↦ w_Λ η * F η from hwΛ_meas.mul hF_meas),
    lintegral_windowPoissonConfigMeasure_eq_concat_of_subset ν z hΔ hΛ hΔΛ
      (show Measurable fun η ↦ w_Λ η * f (PointConfig.concat Λ η γ) from hwΛ_meas.mul hfc)]
  refine lintegral_congr fun η ↦ ?_
  let ξ := PointConfig.concat Λ η γ; let Z := windowPartitionFun ν φ z β Δ ξ
  let c := windowBoltzmannWeight φ β (Λ \ Δ) η (γ.window Λᶜ)
  let w : PointConfig S → ℝ≥0∞ := fun ω ↦ windowBoltzmannWeight φ β Δ ω ξ
  have hw_m : Measurable w := (measurable_windowBoltzmannWeight hφ_meas β hΔ).of_uncurry_right
  have hf_m : Measurable fun ω ↦ f (PointConfig.concat Δ ω ξ) :=
    hf.comp (measurable_concat_of_measurableSet hΔ).of_uncurry_right
  have hcancel : Z⁻¹ * Z = 1 := ENNReal.inv_mul_cancel
    (windowPartitionFun_ne_zero ν φ z β hΔ hνΔ ξ) (windowPartitionFun_ne_top ν φ z β Δ ξ)
  have hfac (ω) : w_Λ (PointConfig.concat Δ ω η) = w ω * c :=
    windowBoltzmannWeight_concat_of_subset hφ hΔΛ β ω η γ
  calc ∫⁻ ω, w_Λ (PointConfig.concat Δ ω η) * F (PointConfig.concat Δ ω η) ∂π_Δ
      = ∫⁻ ω, (c * F η) * w ω ∂π_Δ := lintegral_congr fun ω ↦ by rw [hfac ω, hF_inv ω η]; ring
    _ = (c * F η) * Z := lintegral_const_mul (c * F η) hw_m
    _ = c * ∫⁻ ω, w ω * f (PointConfig.concat Δ ω ξ) ∂π_Δ := by
          rw [show F η = Z⁻¹ * ∫⁻ ω, w ω * f (PointConfig.concat Δ ω ξ) ∂π_Δ from
            lintegral_gibbsSpecMeasure ν hφ_meas z β hΔ ξ hf_m]
          trans c * ((Z⁻¹ * Z) * ∫⁻ ω, w ω * f (PointConfig.concat Δ ω ξ) ∂π_Δ)
          · ring
          · rw [hcancel, one_mul]
    _ = ∫⁻ ω, c * (w ω * f (PointConfig.concat Δ ω ξ)) ∂π_Δ :=
          (lintegral_const_mul c (hw_m.mul hf_m)).symm
    _ = ∫⁻ ω, w_Λ (PointConfig.concat Δ ω η) *
          f (PointConfig.concat Λ (PointConfig.concat Δ ω η) γ) ∂π_Δ :=
          lintegral_congr fun ω ↦ by rw [hfac ω, ← concat_concat_of_subset hΔΛ ω η γ]; ring
end AtomlessSpec
end ProperSpaceSpec
end PartitionAndSpecification

/-! ### Continuum DLR Gibbs measures and Bochner equivalence -/

section DLRGibbsMeasures

section DLRDefs
variable {S : Type*} [TopologicalSpace S] [Bornology S] [MeasurableSpace S]

/-- A probability measure `P` on `PointConfig S` is a continuum Gibbs (DLR) measure for intensity
`ν`, pair potential `φ`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0` if it satisfies the
DLR equilibrium equation on every bounded measurable window `Λ`. -/
def IsContinuumGibbsMeasure (ν : Measure S) [SigmaFinite ν] (φ : S → S → ℝ≥0∞) (z β : ℝ≥0)
    (P : Measure (PointConfig S)) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ ⦃Λ : Set S⦄, IsBounded Λ → MeasurableSet Λ →
      ∀ ⦃f : PointConfig S → ℝ≥0∞⦄, Measurable f →
        ∫⁻ ω, f ω ∂P =
          ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P

section DLRAPI
variable {ν : Measure S} [SigmaFinite ν] {φ : S → S → ℝ≥0∞} {z β : ℝ≥0}
  {P : Measure (PointConfig S)}
@[grind =] theorem isContinuumGibbsMeasure_iff : IsContinuumGibbsMeasure ν φ z β P ↔
    IsProbabilityMeasure P ∧ ∀ ⦃Λ : Set S⦄, IsBounded Λ → MeasurableSet Λ →
      ∀ ⦃f : PointConfig S → ℝ≥0∞⦄, Measurable f → ∫⁻ ω, f ω ∂P =
        ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P := Iff.rfl

theorem IsContinuumGibbsMeasure.isProbabilityMeasure (hP : IsContinuumGibbsMeasure ν φ z β P) :
    IsProbabilityMeasure P := hP.1

theorem IsContinuumGibbsMeasure.lintegral_eq (hP : IsContinuumGibbsMeasure ν φ z β P)
    {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) {f : PointConfig S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f ω ∂P =
      ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P :=
  hP.2 hΛb hΛm hf
end DLRAPI

private lemma integral_spec_eq_toReal_lintegral {ν : Measure S} [SigmaFinite ν] {φ : S → S → ℝ≥0∞}
    {z β : ℝ≥0} {Λ : Set S} (hΛm : MeasurableSet Λ) {g : PointConfig S → ℝ} (hg : Measurable g)
    (hg0 : ∀ ω, 0 ≤ g ω) (γ : PointConfig S) :
    ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ =
      (∫⁻ ω, ENNReal.ofReal (g (PointConfig.concat Λ ω γ))
        ∂gibbsSpecMeasure ν φ z β Λ γ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hg0 _)
    (hg.comp (measurable_concat_of_measurableSet hΛm).of_uncurry_right).aestronglyMeasurable
end DLRDefs

section ProperSpaceDLR
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- At inverse temperature `β = 0`, `poissonConfigMeasure z ν` is a continuum Gibbs measure. -/
theorem isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_beta (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (φ : S → S → ℝ≥0∞) (z : ℝ≥0) :
    IsContinuumGibbsMeasure ν φ z 0 (poissonConfigMeasure z ν) :=
  ⟨inferInstance, fun _ _ hΛm _ hf ↦ by
    simp_rw [gibbsSpecMeasure_zero_beta]; exact lintegral_poissonConfigMeasure_eq_concat z ν hΛm hf⟩

/-- For the zero pair potential, `poissonConfigMeasure z ν` is a continuum Gibbs measure. -/
theorem isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_potential (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (z β : ℝ≥0) :
    IsContinuumGibbsMeasure ν (fun _ _ ↦ 0) z β (poissonConfigMeasure z ν) :=
  ⟨inferInstance, fun _ _ hΛm _ hf ↦ by
    simp_rw [gibbsSpecMeasure_zero_potential]
    exact lintegral_poissonConfigMeasure_eq_concat z ν hΛm hf⟩

section DLRBochnerHelpers
variable (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
  {φ : S → S → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
  {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
include hφ hΛb hΛm

private lemma lintegral_spec_ofReal_le {g : PointConfig S → ℝ} {C : ℝ} (hgC : ∀ ω, g ω ≤ C)
    (γ : PointConfig S) :
    ∫⁻ ω, ENNReal.ofReal (g (PointConfig.concat Λ ω γ)) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      ENNReal.ofReal C := by
  have : IsProbabilityMeasure (gibbsSpecMeasure ν φ z β Λ γ) :=
    isProbabilityMeasure_gibbsSpecMeasure ν hφ z β hΛm (measure_ne_top_of_isBounded hΛb) γ
  exact (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hgC _)).trans_eq (by simp)

private lemma integral_spec_dlr_eq_toReal {P : Measure (PointConfig S)} {g : PointConfig S → ℝ}
    (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) {C : ℝ} (hgC : ∀ ω, g ω ≤ C) :
    ∫ γ, ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P =
      (∫⁻ γ, ∫⁻ ω, ENNReal.ofReal (g (PointConfig.concat Λ ω γ))
        ∂gibbsSpecMeasure ν φ z β Λ γ ∂P).toReal := by
  have hm : Measurable fun γ ↦ ∫⁻ ω, ENNReal.ofReal (g (PointConfig.concat Λ ω γ))
      ∂gibbsSpecMeasure ν φ z β Λ γ := measurable_lintegral_gibbsSpecMeasure ν hφ z β hΛm
    (hg.ennreal_ofReal.comp (measurable_concat_of_measurableSet hΛm))
  simp_rw [integral_spec_eq_toReal_lintegral hΛm hg hg0]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
    ENNReal.toReal_nonneg) hm.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun γ ↦ ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_spec_ofReal_le ν hφ z β hΛb hΛm hgC γ))

private lemma bochner_dlr_of_lintegral_dlr {P : Measure (PointConfig S)} [IsProbabilityMeasure P]
    (hDLR : ∀ ⦃f : PointConfig S → ℝ≥0∞⦄, Measurable f →
      ∫⁻ ω, f ω ∂P = ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P)
    {f : PointConfig S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω ∂P =
      ∫ γ, ∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC PointConfig.empty)
  let g : PointConfig S → ℝ := fun ω ↦ f ω + C
  have hg_m : Measurable g := hf.add measurable_const
  have hg0 (ω) : 0 ≤ g ω := by linarith [(abs_le.mp (hC ω)).1]
  have hgC (ω) : g ω ≤ 2 * C := by linarith [(abs_le.mp (hC ω)).2]
  have hg_dlr : ∫ ω, g ω ∂P =
      ∫ γ, ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
        hg_m.aestronglyMeasurable,
      integral_spec_dlr_eq_toReal ν hφ z β hΛb hΛm hg_m hg0 hgC, hDLR hg_m.ennreal_ofReal]
  have hlhs : ∫ ω, g ω ∂P = (∫ ω, f ω ∂P) + C := by
    have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
    change ∫ ω, (f ω + C) ∂P = _; rw [integral_add hi (integrable_const C), integral_const]; simp
  have hpt (γ) : ∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ =
      (∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ) - C := by
    have : IsProbabilityMeasure (gibbsSpecMeasure ν φ z β Λ γ) :=
      isProbabilityMeasure_gibbsSpecMeasure ν hφ z β hΛm (measure_ne_top_of_isBounded hΛb) γ
    have hi : Integrable (fun ω ↦ f (PointConfig.concat Λ ω γ)) (gibbsSpecMeasure ν φ z β Λ γ) :=
      Integrable.of_bound (hf.comp
        (measurable_concat_of_measurableSet hΛm).of_uncurry_right).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hC _)
    have : ∫ ω, (f (PointConfig.concat Λ ω γ) + C) ∂gibbsSpecMeasure ν φ z β Λ γ =
        (∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ) + C := by
      rw [integral_add hi (integrable_const C), integral_const]; simp
    dsimp only [g]; linarith
  have hm_g : Measurable fun γ ↦
      ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ := by
    simp_rw [integral_spec_eq_toReal_lintegral hΛm hg_m hg0]
    exact (measurable_lintegral_gibbsSpecMeasure ν hφ z β hΛm
      (hg_m.ennreal_ofReal.comp (measurable_concat_of_measurableSet hΛm))).ennreal_toReal
  have hint_g : Integrable (fun γ ↦
      ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ) P :=
    Integrable.of_bound hm_g.aestronglyMeasurable (2 * C) (Filter.Eventually.of_forall fun γ ↦ by
      rw [integral_spec_eq_toReal_lintegral hΛm hg_m hg0 γ, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      simpa [ENNReal.toReal_ofReal hC0] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_spec_ofReal_le ν hφ z β hΛb hΛm hgC γ))
  have hrhs : ∫ γ, ∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P =
      (∫ γ, ∫ ω, g (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P) - C := by
    simp_rw [hpt]; rw [integral_sub hint_g (integrable_const C), integral_const]; simp
  linarith

private lemma lintegral_dlr_of_bochner_dlr {P : Measure (PointConfig S)} [IsProbabilityMeasure P]
    (hBoch : ∀ ⦃f : PointConfig S → ℝ⦄, Measurable f → (∃ C : ℝ, ∀ ω, |f ω| ≤ C) →
      ∫ ω, f ω ∂P = ∫ γ, ∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P)
    {f : PointConfig S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂P =
      ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P := by
  let fn : ℕ → PointConfig S → ℝ≥0∞ := fun n ω ↦ min (f ω) (n : ℝ≥0∞)
  have hfn_m (n) : Measurable (fn n) := hf.min measurable_const
  have hfn_mono : Monotone fn := fun _ _ hmn ω ↦ min_le_min_left (f ω) (Nat.cast_le.mpr hmn)
  have hsup (ω) : ⨆ n : ℕ, fn n ω = f ω := by
    change ⨆ n : ℕ, f ω ⊓ (n : ℝ≥0∞) = f ω
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have houter_m (n) : Measurable fun γ ↦
      ∫⁻ ω, fn n (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ :=
    measurable_lintegral_gibbsSpecMeasure ν hφ z β hΛm
      ((hfn_m n).comp (measurable_concat_of_measurableSet hΛm))
  have hstep (n) : ∫⁻ ω, fn n ω ∂P =
      ∫⁻ γ, ∫⁻ ω, fn n (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P := by
    let gn : PointConfig S → ℝ := fun ω ↦ (fn n ω).toReal
    have hgn_m : Measurable gn := (hfn_m n).ennreal_toReal
    have hgn_le (ω) : gn ω ≤ (n : ℝ) := by
      simpa [gn] using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (f ω) n)
    have hofR (ω) : ENNReal.ofReal (fn n ω).toReal = fn n ω :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
    have hEq := hBoch hgn_m ⟨(n : ℝ), fun ω ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hgn_le ω⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_nonneg) hgn_m.aestronglyMeasurable,
      integral_spec_dlr_eq_toReal ν hφ z β hΛb hΛm hgn_m (fun _ ↦ ENNReal.toReal_nonneg) hgn_le]
      at hEq
    simp_rw [gn, hofR] at hEq
    have hinner_le (γ) :
        ∫⁻ ω, fn n (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ≤ (n : ℝ≥0∞) := by
      simpa [gn, hofR, ENNReal.ofReal_natCast] using
        lintegral_spec_ofReal_le ν hφ z β hΛb hΛm hgn_le γ
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n)
        ((lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (by simp)))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n)
        ((lintegral_mono hinner_le).trans_eq (by simp)))).mp hEq
  calc ∫⁻ ω, f ω ∂P
      = ⨆ n : ℕ, ∫⁻ ω, fn n ω ∂P := by
        rw [← lintegral_iSup hfn_m hfn_mono]; exact lintegral_congr fun ω ↦ (hsup ω).symm
    _ = ∫⁻ γ, (⨆ n : ℕ, ∫⁻ ω, fn n (PointConfig.concat Λ ω γ)
          ∂gibbsSpecMeasure ν φ z β Λ γ) ∂P := by
        rw [iSup_congr hstep, lintegral_iSup houter_m
          (fun _ _ hmn _ ↦ lintegral_mono fun _ ↦ hfn_mono hmn _)]
    _ = ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P :=
        lintegral_congr fun γ ↦ by
          have hm (n) : Measurable fun ω ↦ fn n (PointConfig.concat Λ ω γ) :=
            (hfn_m n).comp (measurable_concat_of_measurableSet hΛm).of_uncurry_right
          rw [← lintegral_iSup hm (fun _ _ hmn _ ↦ hfn_mono hmn _)]
          exact lintegral_congr fun _ ↦ hsup _
end DLRBochnerHelpers

/-- **Bochner bounded-measurable characterization of `IsContinuumGibbsMeasure`**: on a proper
metric Borel space with locally finite atomless `ν` and jointly measurable `φ`, `P` satisfies the
extended-nonnegative DLR equation iff it is a probability measure satisfying the Bochner DLR
equation for all bounded measurable real-valued test functions. -/
theorem isContinuumGibbsMeasure_iff_integral {ν : Measure S} [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {φ : S → S → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ))
    {z β : ℝ≥0} {P : Measure (PointConfig S)} :
    IsContinuumGibbsMeasure ν φ z β P ↔
      IsProbabilityMeasure P ∧
        ∀ ⦃Λ : Set S⦄, IsBounded Λ → MeasurableSet Λ →
          ∀ ⦃f : PointConfig S → ℝ⦄, Measurable f → (∃ C : ℝ, ∀ ω, |f ω| ≤ C) →
            ∫ ω, f ω ∂P =
              ∫ γ, ∫ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ ∂P :=
  ⟨fun ⟨hP, hDLR⟩ ↦ ⟨hP, fun _ hΛb hΛm _ hf ⟨_, hC⟩ ↦
      bochner_dlr_of_lintegral_dlr ν hφ z β hΛb hΛm (fun _ hg ↦ hDLR hΛb hΛm hg) hf hC⟩,
   fun ⟨hP, hBoch⟩ ↦ ⟨hP, fun _ hΛb hΛm _ hf ↦
      lintegral_dlr_of_bochner_dlr ν hφ z β hΛb hΛm (fun _ hg hb ↦ hBoch hΛb hΛm hg hb) hf⟩⟩

end ProperSpaceDLR
end DLRGibbsMeasures

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` -/

section Witnesses
/-- Positive witness for `IsSymmetricPairPotential` on `[Nontrivial ℝ]`. -/
theorem exists_isSymmetricPairPotential :
    ∃ (S : Type) (_ : Nontrivial S) (φ : S → S → ℝ≥0∞),
      (∃ x y, φ x y ≠ 0) ∧ IsSymmetricPairPotential φ :=
  ⟨ℝ, inferInstance, fun x y ↦ ENNReal.ofReal (dist x y),
    ⟨0, 1, by simp⟩, fun x y ↦ by dsimp only; rw [dist_comm]⟩

/-- Negative witness for `IsSymmetricPairPotential` on `[Nontrivial ℝ]`. -/
theorem exists_not_isSymmetricPairPotential :
    ∃ (S : Type) (_ : Nontrivial S) (φ : S → S → ℝ≥0∞), ¬ IsSymmetricPairPotential φ := by
  classical
  refine ⟨ℝ, inferInstance, fun x y ↦ if x = 0 ∧ y = 1 then 1 else 0, fun h ↦ ?_⟩
  have h01 := h 0 1; simp at h01

/-- Positive witness for `IsFiniteRangePotential` on `[Nontrivial ℝ]`. -/
theorem exists_isFiniteRangePotential :
    ∃ (S : Type) (_ : Nontrivial S) (_ : PseudoMetricSpace S) (φ : S → S → ℝ≥0∞) (r : ℝ),
      0 < r ∧ (∃ x y, φ x y ≠ 0) ∧ IsFiniteRangePotential φ r := by
  classical
  exact ⟨ℝ, inferInstance, inferInstance, fun x y ↦ if dist x y ≤ 1 then 1 else 0, 1,
    zero_lt_one, ⟨0, 0, by simp⟩, fun x y hxy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hxy.not_ge⟩

/-- Negative witness for `IsFiniteRangePotential` on `[Nontrivial ℝ]`. -/
theorem exists_not_isFiniteRangePotential :
    ∃ (S : Type) (_ : Nontrivial S) (_ : PseudoMetricSpace S) (φ : S → S → ℝ≥0∞) (r : ℝ),
      0 < r ∧ ¬ IsFiniteRangePotential φ r :=
  ⟨ℝ, inferInstance, inferInstance, fun _ _ ↦ 1, 1, zero_lt_one,
    fun h ↦ one_ne_zero (h 0 2 (by simp [Real.dist_eq]))⟩

/-- Positive witness for `IsContinuumGibbsMeasure` on `ℝ` (`volume`, `z = 1`, `β = 1`, `φ = 0`). -/
theorem exists_isContinuumGibbsMeasure :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (ν : Measure S)
      (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν)
      (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)),
      z ≠ 0 ∧ β ≠ 0 ∧ IsContinuumGibbsMeasure ν φ z β P :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    volume, inferInstance, inferInstance, fun _ _ ↦ 0, 1, 1,
    poissonConfigMeasure 1 (volume : Measure ℝ), one_ne_zero, one_ne_zero,
    isContinuumGibbsMeasure_poissonConfigMeasure_of_zero_potential volume 1 1⟩

/-- Negative witness for `IsContinuumGibbsMeasure` on `ℝ` (`volume`, `z = 1`, `β = 1`, `φ = 0`):
`Measure.dirac PointConfig.empty` fails the DLR equation on `Icc 0 1`. -/
theorem exists_not_isContinuumGibbsMeasure :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (ν : Measure S)
      (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν)
      (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)),
      IsProbabilityMeasure P ∧ z ≠ 0 ∧ ¬ IsContinuumGibbsMeasure ν φ z β P := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    volume, inferInstance, inferInstance, fun _ _ ↦ 0, 1, 1,
    Measure.dirac PointConfig.empty, inferInstance, one_ne_zero, fun h ↦ ?_⟩
  let Λ : Set ℝ := Icc 0 1
  let f : PointConfig ℝ → ℝ≥0∞ := ({PointConfig.empty} : Set (PointConfig ℝ)).indicator 1
  have hf : Measurable f := measurable_one.indicator (measurableSet_singleton PointConfig.empty)
  have hdlr := h.lintegral_eq (Metric.isBounded_Icc 0 1) measurableSet_Icc hf
  simp_rw [gibbsSpecMeasure_zero_potential] at hdlr
  have hm_out : Measurable fun γ : PointConfig ℝ ↦
      ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂windowPoissonConfigMeasure 1 (volume : Measure ℝ) Λ :=
    (hf.comp (measurable_concat_of_measurableSet measurableSet_Icc)).lintegral_prod_left'
  rw [lintegral_dirac' PointConfig.empty hf, lintegral_dirac' PointConfig.empty hm_out] at hdlr
  have hset : (fun ω : PointConfig ℝ ↦ f (PointConfig.concat Λ ω PointConfig.empty)) =
      {ω : PointConfig ℝ | ω.window Λ = PointConfig.empty}.indicator 1 := by
    ext ω; dsimp only [f]
    rw [show PointConfig.concat Λ ω PointConfig.empty = ω.window Λ by ext x; simp]
    by_cases hω : ω.window Λ = PointConfig.empty <;> simp [hω]
  have hw := measurable_window_of_measurableSet (S := ℝ) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [show f PointConfig.empty = 1 by simp [f], hset,
    lintegral_indicator_one (measurableSet_eq_fun hw measurable_const),
    windowPoissonConfigMeasure_of_measurableSet 1 volume measurableSet_Icc,
    Measure.map_apply hw (measurableSet_eq_fun hw measurable_const),
    show PointConfig.window Λ ⁻¹' {ω : PointConfig ℝ | ω.window Λ = PointConfig.empty} =
      {ω : PointConfig ℝ | ω.pts ∩ Λ = ∅} by ext ω; simp [PointConfig.ext_iff],
    poissonConfigMeasure_inter_eq_empty 1 volume measurableSet_Icc] at hdlr
  exact (show (ENNReal.expNeg ((1 : ℝ≥0∞) * volume Λ) : ℝ≥0∞) < 1 by
    simpa [Λ] using ENNReal.expNeg_lt_one (x := (1 : ℝ≥0∞)) one_ne_zero).ne' hdlr
end Witnesses

end ProbabilityTheory
