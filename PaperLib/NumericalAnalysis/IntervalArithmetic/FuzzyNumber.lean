module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Fuzzy Numbers, Horizontal Membership Functions, and the Granular Metric

Canonical representation of fuzzy numbers `NumericalAnalysis.FuzzyNumber` via `α`-level cut
endpoint functions `(lower, upper) : ℝ → ℝ` (clamped outside `[0, 1]`), horizontal membership
functions (HMFs), finite summation, the granular metric `grDist`, the granular partial order,
and strict positivity, proved under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.FuzzyNumber`, `NumericalAnalysis.FuzzyNumber.ext_Icc`,
  `NumericalAnalysis.FuzzyNumber.levelSet`, `NumericalAnalysis.FuzzyNumber.mem_levelSet_iff`,
  `NumericalAnalysis.FuzzyNumber.ofReal`, `NumericalAnalysis.FuzzyNumber.triangular`.
- `NumericalAnalysis.FuzzyNumber.lower_sum`, `NumericalAnalysis.FuzzyNumber.upper_sum`,
  `NumericalAnalysis.FuzzyNumber.hmf`, `NumericalAnalysis.FuzzyNumber.hmf_sum`,
  `NumericalAnalysis.FuzzyNumber.sInf_hmf_eq_lower`,
  `NumericalAnalysis.FuzzyNumber.sSup_hmf_eq_upper`, `NumericalAnalysis.FuzzyNumber.ext_hmf`,
  `NumericalAnalysis.FuzzyNumber.not_exists_fuzzyNumber_hmf_sq`.
- `NumericalAnalysis.FuzzyNumber.grDist`, `NumericalAnalysis.FuzzyNumber.grDist_eq_sSup_max`,
  `NumericalAnalysis.FuzzyNumber.instMetricSpace`, `NumericalAnalysis.FuzzyNumber.grDist_ofReal`,
  `NumericalAnalysis.FuzzyNumber.grDist_add_add_left`,
  `NumericalAnalysis.FuzzyNumber.grDist_smul_of_nonneg`,
  `NumericalAnalysis.FuzzyNumber.decoupledRDM_self_pos`.
- `NumericalAnalysis.FuzzyNumber.le_iff_hmf`, `NumericalAnalysis.FuzzyNumber.le_iff_lower_upper`,
  `NumericalAnalysis.FuzzyNumber.lt_iff_hmf`, `NumericalAnalysis.FuzzyNumber.IsPositive`,
  `NumericalAnalysis.FuzzyNumber.IsPositive.hmf_pos`,
  `NumericalAnalysis.FuzzyNumber.isPositive_ofReal_iff`,
  `NumericalAnalysis.FuzzyNumber.isPositive_triangular_iff`.

## References

* Abha Tripathi, S. P. Tiwari, J. Kavikumar, *Granular F-transform and its application*,
  arXiv:2211.09700 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

noncomputable section

private lemma clamp_mem_Icc (α : ℝ) : max 0 (min α 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right α 1)⟩

private lemma clamp_eq_self {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : max 0 (min α 1) = α := by
  rw [min_eq_left hα.2, max_eq_right hα.1]

private lemma continuous_clamp : Continuous (fun α : ℝ ↦ max 0 (min α 1)) :=
  continuous_const.max (continuous_id.min continuous_const)

/-! ### Fuzzy numbers via alpha-level cuts -/

/-- A fuzzy number represented by its `α`-level cut endpoint functions `(lower, upper)` on
`[0, 1]`, clamped to `[0, 1]` outside the unit interval. -/
@[ext]
structure FuzzyNumber where
  /-- Lower `α`-level endpoint function. -/
  lower : ℝ → ℝ
  /-- Upper `α`-level endpoint function. -/
  upper : ℝ → ℝ
  /-- Monotonicity of `lower` on `[0, 1]`. -/
  lower_mono : MonotoneOn lower (Set.Icc 0 1)
  /-- Antitonicity of `upper` on `[0, 1]`. -/
  upper_anti : AntitoneOn upper (Set.Icc 0 1)
  /-- Endpoint ordering `lower α ≤ upper α` on `[0, 1]`. -/
  lower_le_upper : ∀ α ∈ Set.Icc (0 : ℝ) 1, lower α ≤ upper α
  /-- Left-continuity of `lower` on `(0, 1]`. -/
  lower_leftCont : ∀ α ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt lower (Set.Iic α) α
  /-- Left-continuity of `upper` on `(0, 1]`. -/
  upper_leftCont : ∀ α ∈ Set.Ioc (0 : ℝ) 1, ContinuousWithinAt upper (Set.Iic α) α
  /-- Right-continuity of `lower` at `0`. -/
  lower_rightCont_zero : ContinuousWithinAt lower (Set.Ici 0) 0
  /-- Right-continuity of `upper` at `0`. -/
  upper_rightCont_zero : ContinuousWithinAt upper (Set.Ici 0) 0
  /-- Clamping invariance of `lower` outside `[0, 1]`. -/
  lower_clamp : ∀ α : ℝ, lower α = lower (max 0 (min α 1))
  /-- Clamping invariance of `upper` outside `[0, 1]`. -/
  upper_clamp : ∀ α : ℝ, upper α = upper (max 0 (min α 1))

namespace FuzzyNumber

/-- Two fuzzy numbers are equal iff their endpoint functions agree on `[0, 1]`. -/
theorem ext_Icc {a b : FuzzyNumber}
    (hlo : ∀ α ∈ Set.Icc (0 : ℝ) 1, a.lower α = b.lower α)
    (hhi : ∀ α ∈ Set.Icc (0 : ℝ) 1, a.upper α = b.upper α) : a = b := by
  ext α
  · rw [a.lower_clamp α, b.lower_clamp α]; exact hlo _ (clamp_mem_Icc α)
  · rw [a.upper_clamp α, b.upper_clamp α]; exact hhi _ (clamp_mem_Icc α)

private lemma abs_le_support_of_mem {a : FuzzyNumber} {x : ℝ}
    (hx : x ∈ Set.Icc (a.lower 0) (a.upper 0)) : |x| ≤ |a.lower 0| + |a.upper 0| := by
  rw [abs_le]
  constructor <;> linarith [neg_le_abs (a.lower 0), le_abs_self (a.upper 0),
    abs_nonneg (a.lower 0), abs_nonneg (a.upper 0), hx.1, hx.2]

private lemma endpoint_mem_Icc_support (a : FuzzyNumber) (α : ℝ) :
    a.lower α ∈ Set.Icc (a.lower 0) (a.upper 0) ∧
      a.upper α ∈ Set.Icc (a.lower 0) (a.upper 0) := by
  rw [a.lower_clamp α, a.upper_clamp α]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc := clamp_mem_Icc α
  exact ⟨⟨a.lower_mono h0 hc (le_max_left 0 _),
      le_trans (a.lower_le_upper _ hc) (a.upper_anti h0 hc (le_max_left 0 _))⟩,
    ⟨le_trans (a.lower_mono h0 hc (le_max_left 0 _)) (a.lower_le_upper _ hc),
      a.upper_anti h0 hc (le_max_left 0 _)⟩⟩

/-- Uniform bound on `|a.lower α|` in terms of the `0`-cut endpoints. -/
theorem abs_lower_le (a : FuzzyNumber) (α : ℝ) : |a.lower α| ≤ |a.lower 0| + |a.upper 0| :=
  abs_le_support_of_mem (a.endpoint_mem_Icc_support α).1

/-- Uniform bound on `|a.upper α|` in terms of the `0`-cut endpoints. -/
theorem abs_upper_le (a : FuzzyNumber) (α : ℝ) : |a.upper α| ≤ |a.lower 0| + |a.upper 0| :=
  abs_le_support_of_mem (a.endpoint_mem_Icc_support α).2

/-- The `α`-level cut `[a.lower (max 0 (min α 1)), a.upper (max 0 (min α 1))]` as a
`RealInterval`. -/
def levelSet (a : FuzzyNumber) (α : ℝ) : RealInterval :=
  ⟨a.lower (max 0 (min α 1)), a.upper (max 0 (min α 1)), a.lower_le_upper _ (clamp_mem_Icc α)⟩

@[simp] lemma levelSet_lo (a : FuzzyNumber) (α : ℝ) :
    (a.levelSet α).lo = a.lower (max 0 (min α 1)) := by rfl

@[simp] lemma levelSet_hi (a : FuzzyNumber) (α : ℝ) :
    (a.levelSet α).hi = a.upper (max 0 (min α 1)) := by rfl

/-- Membership in `a.levelSet α` characterized via clamped endpoints. -/
theorem mem_levelSet_iff (a : FuzzyNumber) (α x : ℝ) :
    (a.levelSet α).mem x ↔
      a.lower (max 0 (min α 1)) ≤ x ∧ x ≤ a.upper (max 0 (min α 1)) := by
  rw [RealInterval.mem_def, levelSet_lo, levelSet_hi]

/-- Membership in `a.levelSet α` for `α ∈ [0, 1]`. -/
theorem mem_levelSet_iff_of_mem_Icc {a : FuzzyNumber} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (a.levelSet α).mem x ↔ a.lower α ≤ x ∧ x ≤ a.upper α := by
  rw [mem_levelSet_iff, clamp_eq_self hα]

/-! ### Crisp embedding, algebraic operations, and triangular fuzzy numbers -/

/-- Canonical embedding of a real number `x ∈ ℝ` as a crisp fuzzy number `[x, x]`. -/
def ofReal (x : ℝ) : FuzzyNumber where
  lower := fun _ ↦ x
  upper := fun _ ↦ x
  lower_mono := fun _ _ _ _ _ ↦ le_rfl
  upper_anti := fun _ _ _ _ _ ↦ le_rfl
  lower_le_upper := fun _ _ ↦ le_rfl
  lower_leftCont := fun _ _ ↦ continuousWithinAt_const
  upper_leftCont := fun _ _ ↦ continuousWithinAt_const
  lower_rightCont_zero := continuousWithinAt_const
  upper_rightCont_zero := continuousWithinAt_const
  lower_clamp := fun _ ↦ rfl
  upper_clamp := fun _ ↦ rfl

@[simp] lemma ofReal_lower (x α : ℝ) : (ofReal x).lower α = x := by rfl

@[simp] lemma ofReal_upper (x α : ℝ) : (ofReal x).upper α = x := by rfl

/-- Injectivity of the crisp real embedding `ofReal`. -/
theorem ofReal_injective : Function.Injective ofReal :=
  fun _ _ h ↦ by simpa using congrArg (fun a ↦ a.lower 0) h

@[simp] theorem ofReal_inj {x y : ℝ} : ofReal x = ofReal y ↔ x = y := ofReal_injective.eq_iff

/-- Crisp zero fuzzy number `[0, 0]`. -/
instance : Zero FuzzyNumber := ⟨ofReal 0⟩

/-- Definitional characterization of `(0 : FuzzyNumber)`. -/
theorem zero_def : (0 : FuzzyNumber) = ofReal 0 := by rfl

@[simp] lemma zero_lower (α : ℝ) : (0 : FuzzyNumber).lower α = 0 := by rfl

@[simp] lemma zero_upper (α : ℝ) : (0 : FuzzyNumber).upper α = 0 := by rfl

/-- Crisp unit fuzzy number `[1, 1]`. -/
instance : One FuzzyNumber := ⟨ofReal 1⟩

/-- Definitional characterization of `(1 : FuzzyNumber)`. -/
theorem one_def : (1 : FuzzyNumber) = ofReal 1 := by rfl

@[simp] lemma one_lower (α : ℝ) : (1 : FuzzyNumber).lower α = 1 := by rfl

@[simp] lemma one_upper (α : ℝ) : (1 : FuzzyNumber).upper α = 1 := by rfl

@[simp] lemma ofReal_zero : ofReal 0 = 0 := by rfl

@[simp] lemma ofReal_one : ofReal 1 = 1 := by rfl

/-- Default inhabitant `(0 : FuzzyNumber)`. -/
instance : Inhabited FuzzyNumber := ⟨0⟩

/-- Nontriviality of `FuzzyNumber` witnessed by `0 ≠ 1`. -/
instance : Nontrivial FuzzyNumber :=
  ⟨⟨0, 1, fun h ↦ by have h0 := congrArg (fun a ↦ a.lower 0) h; simp at h0⟩⟩

/-- Levelwise Minkowski addition of fuzzy numbers. -/
instance : Add FuzzyNumber where
  add a b :=
    { lower := fun α ↦ a.lower α + b.lower α
      upper := fun α ↦ a.upper α + b.upper α
      lower_mono := a.lower_mono.add b.lower_mono
      upper_anti := a.upper_anti.add b.upper_anti
      lower_le_upper := fun α hα ↦ add_le_add (a.lower_le_upper α hα) (b.lower_le_upper α hα)
      lower_leftCont := fun α hα ↦ (a.lower_leftCont α hα).add (b.lower_leftCont α hα)
      upper_leftCont := fun α hα ↦ (a.upper_leftCont α hα).add (b.upper_leftCont α hα)
      lower_rightCont_zero := a.lower_rightCont_zero.add b.lower_rightCont_zero
      upper_rightCont_zero := a.upper_rightCont_zero.add b.upper_rightCont_zero
      lower_clamp := fun α ↦ by rw [a.lower_clamp α, b.lower_clamp α]
      upper_clamp := fun α ↦ by rw [a.upper_clamp α, b.upper_clamp α] }

@[simp] lemma add_lower (a b : FuzzyNumber) (α : ℝ) : (a + b).lower α = a.lower α + b.lower α :=
  by rfl

@[simp] lemma add_upper (a b : FuzzyNumber) (α : ℝ) : (a + b).upper α = a.upper α + b.upper α :=
  by rfl

/-- Commutative additive monoid structure on `FuzzyNumber`. -/
instance : AddCommMonoid FuzzyNumber where
  add_assoc a b c := by ext α <;> simp [add_assoc]
  zero_add a := by ext α <;> simp
  add_zero a := by ext α <;> simp
  add_comm a b := by ext α <;> simp [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl

/-- Crisp embedding preserves addition. -/
theorem ofReal_add (x y : ℝ) : ofReal (x + y) = ofReal x + ofReal y := by ext α <;> simp

/-- Lower endpoint of a finite sum of fuzzy numbers. -/
@[simp] theorem lower_sum {ι : Type*} (s : Finset ι) (f : ι → FuzzyNumber) (α : ℝ) :
    (∑ i ∈ s, f i).lower α = ∑ i ∈ s, (f i).lower α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Upper endpoint of a finite sum of fuzzy numbers. -/
@[simp] theorem upper_sum {ι : Type*} (s : Finset ι) (f : ι → FuzzyNumber) (α : ℝ) :
    (∑ i ∈ s, f i).upper α = ∑ i ∈ s, (f i).upper α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Real scalar multiplication on `FuzzyNumber`: `[c * lower, c * upper]` for `0 ≤ c` and
`[c * upper, c * lower]` for `c < 0`. -/
instance : SMul ℝ FuzzyNumber where
  smul c a :=
    if hc : 0 ≤ c then
      { lower := fun α ↦ c * a.lower α
        upper := fun α ↦ c * a.upper α
        lower_mono := fun _ hα _ hβ hαβ ↦ mul_le_mul_of_nonneg_left (a.lower_mono hα hβ hαβ) hc
        upper_anti := fun _ hα _ hβ hαβ ↦ mul_le_mul_of_nonneg_left (a.upper_anti hα hβ hαβ) hc
        lower_le_upper := fun α hα ↦ mul_le_mul_of_nonneg_left (a.lower_le_upper α hα) hc
        lower_leftCont := fun α hα ↦ continuousWithinAt_const.mul (a.lower_leftCont α hα)
        upper_leftCont := fun α hα ↦ continuousWithinAt_const.mul (a.upper_leftCont α hα)
        lower_rightCont_zero := continuousWithinAt_const.mul a.lower_rightCont_zero
        upper_rightCont_zero := continuousWithinAt_const.mul a.upper_rightCont_zero
        lower_clamp := fun α ↦ by rw [a.lower_clamp α]
        upper_clamp := fun α ↦ by rw [a.upper_clamp α] }
    else
      have hc' : c ≤ 0 := le_of_not_ge hc
      { lower := fun α ↦ c * a.upper α
        upper := fun α ↦ c * a.lower α
        lower_mono := fun _ hα _ hβ hαβ ↦ mul_le_mul_of_nonpos_left (a.upper_anti hα hβ hαβ) hc'
        upper_anti := fun _ hα _ hβ hαβ ↦ mul_le_mul_of_nonpos_left (a.lower_mono hα hβ hαβ) hc'
        lower_le_upper := fun α hα ↦ mul_le_mul_of_nonpos_left (a.lower_le_upper α hα) hc'
        lower_leftCont := fun α hα ↦ continuousWithinAt_const.mul (a.upper_leftCont α hα)
        upper_leftCont := fun α hα ↦ continuousWithinAt_const.mul (a.lower_leftCont α hα)
        lower_rightCont_zero := continuousWithinAt_const.mul a.upper_rightCont_zero
        upper_rightCont_zero := continuousWithinAt_const.mul a.lower_rightCont_zero
        lower_clamp := fun α ↦ by rw [a.upper_clamp α]
        upper_clamp := fun α ↦ by rw [a.lower_clamp α] }

@[simp] theorem smul_lower_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : FuzzyNumber) (α : ℝ) :
    (c • a).lower α = c * a.lower α := by
  change (@dite FuzzyNumber (0 ≤ c) _ _ _).lower α = _; split_ifs; rfl

@[simp] theorem smul_upper_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : FuzzyNumber) (α : ℝ) :
    (c • a).upper α = c * a.upper α := by
  change (@dite FuzzyNumber (0 ≤ c) _ _ _).upper α = _; split_ifs; rfl

/-- Lower endpoint of `c • a` when `c ≤ 0`. -/
theorem smul_lower_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : FuzzyNumber) (α : ℝ) :
    (c • a).lower α = c * a.upper α := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · simp
  · change (@dite FuzzyNumber (0 ≤ c) _ _ _).lower α = _
    split_ifs with h
    · exact absurd h (not_le.mpr hlt)
    · rfl

/-- Upper endpoint of `c • a` when `c ≤ 0`. -/
theorem smul_upper_of_nonpos {c : ℝ} (hc : c ≤ 0) (a : FuzzyNumber) (α : ℝ) :
    (c • a).upper α = c * a.lower α := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · simp
  · change (@dite FuzzyNumber (0 ≤ c) _ _ _).upper α = _
    split_ifs with h
    · exact absurd h (not_le.mpr hlt)
    · rfl

@[simp] theorem smul_lower_of_neg {c : ℝ} (hc : c < 0) (a : FuzzyNumber) (α : ℝ) :
    (c • a).lower α = c * a.upper α := smul_lower_of_nonpos hc.le a α

@[simp] theorem smul_upper_of_neg {c : ℝ} (hc : c < 0) (a : FuzzyNumber) (α : ℝ) :
    (c • a).upper α = c * a.lower α := smul_upper_of_nonpos hc.le a α

@[simp] theorem zero_smul_fuzzy (a : FuzzyNumber) : (0 : ℝ) • a = 0 := by ext α <;> simp

/-- Multiplicative action of `ℝ` on `FuzzyNumber`. -/
instance : MulAction ℝ FuzzyNumber where
  one_smul a := by ext α <;> simp
  mul_smul c d a := by
    ext α <;> rcases le_total 0 c with hc | hc <;> rcases le_total 0 d with hd | hd
    · rw [smul_lower_of_nonneg (mul_nonneg hc hd), smul_lower_of_nonneg hc,
        smul_lower_of_nonneg hd, mul_assoc]
    · rw [smul_lower_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hd), smul_lower_of_nonneg hc,
        smul_lower_of_nonpos hd, mul_assoc]
    · rw [smul_lower_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc hd), smul_lower_of_nonpos hc,
        smul_upper_of_nonneg hd, mul_assoc]
    · rw [smul_lower_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hc hd), smul_lower_of_nonpos hc,
        smul_upper_of_nonpos hd, mul_assoc]
    · rw [smul_upper_of_nonneg (mul_nonneg hc hd), smul_upper_of_nonneg hc,
        smul_upper_of_nonneg hd, mul_assoc]
    · rw [smul_upper_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hd), smul_upper_of_nonneg hc,
        smul_upper_of_nonpos hd, mul_assoc]
    · rw [smul_upper_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc hd), smul_upper_of_nonpos hc,
        smul_lower_of_nonneg hd, mul_assoc]
    · rw [smul_upper_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hc hd), smul_upper_of_nonpos hc,
        smul_lower_of_nonpos hd, mul_assoc]

/-- Crisp embedding commutes with real scalar multiplication. -/
theorem smul_ofReal (c x : ℝ) : c • ofReal x = ofReal (c * x) := by
  ext α <;> rcases le_total 0 c with hc | hc <;>
    simp [smul_lower_of_nonneg, smul_upper_of_nonneg, smul_lower_of_nonpos,
      smul_upper_of_nonpos, hc]

/-- Nonnegative real scalar multiplication on `FuzzyNumber`. -/
instance : SMul NNReal FuzzyNumber where smul c a := (c : ℝ) • a

/-- Definitional characterization of `NNReal` scalar multiplication on `FuzzyNumber`. -/
theorem nnreal_smul_def (c : NNReal) (a : FuzzyNumber) : c • a = (c : ℝ) • a := by rfl

@[simp] lemma nnreal_smul_lower (c : NNReal) (a : FuzzyNumber) (α : ℝ) :
    (c • a).lower α = c * a.lower α := smul_lower_of_nonneg c.coe_nonneg a α

@[simp] lemma nnreal_smul_upper (c : NNReal) (a : FuzzyNumber) (α : ℝ) :
    (c • a).upper α = c * a.upper α := smul_upper_of_nonneg c.coe_nonneg a α

/-- Multiplicative action of `NNReal` on `FuzzyNumber`. -/
instance : MulAction NNReal FuzzyNumber where
  one_smul a := by rw [nnreal_smul_def, NNReal.coe_one, one_smul]
  mul_smul c d a := by simp only [nnreal_smul_def, mul_smul]

/-- Triangular fuzzy number `(l, m, r)` for `l ≤ m ≤ r`, with `α`-level cut
`[l + (m - l) * α, r - (r - m) * α]` for `α ∈ [0, 1]`. -/
def triangular (l m r : ℝ) (hlm : l ≤ m) (hmr : m ≤ r) : FuzzyNumber where
  lower := fun α ↦ l + (m - l) * max 0 (min α 1)
  upper := fun α ↦ r - (r - m) * max 0 (min α 1)
  lower_mono := fun α hα β hβ hab ↦ by
    dsimp only; rw [clamp_eq_self hα, clamp_eq_self hβ]; nlinarith
  upper_anti := fun α hα β hβ hab ↦ by
    dsimp only; rw [clamp_eq_self hα, clamp_eq_self hβ]; nlinarith
  lower_le_upper := fun α hα ↦ by rw [clamp_eq_self hα]; nlinarith [hα.1, hα.2]
  lower_leftCont := fun _ _ ↦
    (continuous_const.add (continuous_const.mul continuous_clamp)).continuousWithinAt
  upper_leftCont := fun _ _ ↦
    (continuous_const.sub (continuous_const.mul continuous_clamp)).continuousWithinAt
  lower_rightCont_zero :=
    (continuous_const.add (continuous_const.mul continuous_clamp)).continuousWithinAt
  upper_rightCont_zero :=
    (continuous_const.sub (continuous_const.mul continuous_clamp)).continuousWithinAt
  lower_clamp := fun α ↦ by rw [clamp_eq_self (clamp_mem_Icc α)]
  upper_clamp := fun α ↦ by rw [clamp_eq_self (clamp_mem_Icc α)]

@[simp] theorem triangular_lower_of_mem_Icc {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangular l m r hlm hmr).lower α = l + (m - l) * α := by
  change l + (m - l) * max 0 (min α 1) = _; rw [clamp_eq_self hα]

@[simp] theorem triangular_upper_of_mem_Icc {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangular l m r hlm hmr).upper α = r - (r - m) * α := by
  change r - (r - m) * max 0 (min α 1) = _; rw [clamp_eq_self hα]

/-! ### Horizontal membership functions (HMFs) -/

/-- Horizontal membership function `a.hmf α μ = a.lower α + (a.upper α - a.lower α) * μ`. -/
def hmf (a : FuzzyNumber) (α μ : ℝ) : ℝ := a.lower α + (a.upper α - a.lower α) * μ

/-- Definitional formula for `a.hmf α μ`. -/
theorem hmf_def (a : FuzzyNumber) (α μ : ℝ) :
    a.hmf α μ = a.lower α + (a.upper α - a.lower α) * μ := by rfl

@[simp] lemma hmf_zero_right (a : FuzzyNumber) (α : ℝ) : a.hmf α 0 = a.lower α := by
  simp [hmf_def]

@[simp] lemma hmf_one_right (a : FuzzyNumber) (α : ℝ) : a.hmf α 1 = a.upper α := by
  simp [hmf_def]

/-- Clamping invariance of `a.hmf` in the membership-level parameter `α`. -/
lemma hmf_clamp_left (a : FuzzyNumber) (α μ : ℝ) :
    a.hmf (max 0 (min α 1)) μ = a.hmf α μ := by
  rw [hmf_def, hmf_def, ← a.lower_clamp α, ← a.upper_clamp α]

@[simp, grind =] theorem hmf_ofReal (x α μ : ℝ) : (ofReal x).hmf α μ = x := by simp [hmf_def]

@[simp, grind =] theorem hmf_zero (α μ : ℝ) : (0 : FuzzyNumber).hmf α μ = 0 := by simp [hmf_def]

@[simp, grind =] theorem hmf_one (α μ : ℝ) : (1 : FuzzyNumber).hmf α μ = 1 := by simp [hmf_def]

@[simp, grind =] theorem hmf_add (a b : FuzzyNumber) (α μ : ℝ) :
    (a + b).hmf α μ = a.hmf α μ + b.hmf α μ := by simp only [hmf_def, add_lower, add_upper]; ring

@[simp, grind =] theorem hmf_sum {ι : Type*} (s : Finset ι) (f : ι → FuzzyNumber) (α μ : ℝ) :
    (∑ i ∈ s, f i).hmf α μ = ∑ i ∈ s, (f i).hmf α μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =] theorem hmf_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : FuzzyNumber) (α μ : ℝ) :
    (c • a).hmf α μ = c * a.hmf α μ := by
  simp only [hmf_def, smul_lower_of_nonneg hc, smul_upper_of_nonneg hc]; ring

@[simp, grind =] theorem hmf_smul_of_neg {c : ℝ} (hc : c < 0) (a : FuzzyNumber) (α μ : ℝ) :
    (c • a).hmf α μ = c * a.hmf α (1 - μ) := by
  simp only [hmf_def, smul_lower_of_neg hc, smul_upper_of_neg hc]; ring

@[simp, grind =] theorem hmf_nnreal_smul (c : NNReal) (a : FuzzyNumber) (α μ : ℝ) :
    (c • a).hmf α μ = c * a.hmf α μ := hmf_smul_of_nonneg c.coe_nonneg a α μ

/-- HMF of a triangular fuzzy number `triangular l m r` on `[0, 1]`. -/
theorem hmf_triangular_of_mem_Icc {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (triangular l m r hlm hmr).hmf α μ = l + (m - l) * α + (r - l) * (1 - α) * μ := by
  rw [hmf_def, triangular_lower_of_mem_Icc hlm hmr hα, triangular_upper_of_mem_Icc hlm hmr hα]
  ring

/-- For `(α, μ) ∈ [0, 1]²`, `a.hmf α μ` belongs to `[a.lower α, a.upper α]`. -/
theorem hmf_mem_Icc (a : FuzzyNumber) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    a.hmf α μ ∈ Set.Icc (a.lower α) (a.upper α) := by
  have hle : a.lower α ≤ a.upper α := a.lower_le_upper α hα
  rw [Set.mem_Icc, hmf_def]; constructor <;> nlinarith [hμ.1, hμ.2]

/-- Monotonicity of level cuts implies `a.hmf β μ ∈ [a.lower α, a.upper α]` for `α ≤ β ≤ 1`. -/
theorem hmf_mem_Icc_of_le (a : FuzzyNumber) {α β μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hαβ : α ≤ β) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    a.hmf β μ ∈ Set.Icc (a.lower α) (a.upper α) :=
  ⟨le_trans (a.lower_mono hα hβ hαβ) (a.hmf_mem_Icc hβ hμ).1,
    le_trans (a.hmf_mem_Icc hβ hμ).2 (a.upper_anti hα hβ hαβ)⟩

/-- Uniform bound on `|a.hmf α μ|` for `μ ∈ [0, 1]`. -/
theorem abs_hmf_le (a : FuzzyNumber) (α : ℝ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    |a.hmf α μ| ≤ |a.lower 0| + |a.upper 0| := by
  rw [← a.hmf_clamp_left α μ]
  exact abs_le_support_of_mem
    (a.hmf_mem_Icc_of_le ⟨le_rfl, zero_le_one⟩ (clamp_mem_Icc α) (le_max_left 0 _) hμ)

/-- Exact lower level-cut inversion from the HMF over `[α, 1] × [0, 1]`. -/
theorem sInf_hmf_eq_lower (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sInf ((fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)) = a.lower α := by
  set S : Set ℝ := (fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)
  have hmem : a.lower α ∈ S :=
    ⟨(α, 0), ⟨⟨le_rfl, hα.2⟩, ⟨le_rfl, zero_le_one⟩⟩, a.hmf_zero_right α⟩
  have hlb : ∀ y ∈ S, a.lower α ≤ y := by
    rintro y ⟨⟨β, μ⟩, ⟨hβ, hμ⟩, rfl⟩
    exact (a.hmf_mem_Icc_of_le hα ⟨le_trans hα.1 hβ.1, hβ.2⟩ hβ.1 hμ).1
  exact le_antisymm (csInf_le ⟨a.lower α, hlb⟩ hmem) (le_csInf ⟨a.lower α, hmem⟩ hlb)

/-- Exact upper level-cut inversion from the HMF over `[α, 1] × [0, 1]`. -/
theorem sSup_hmf_eq_upper (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)) = a.upper α := by
  set S : Set ℝ := (fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)
  have hmem : a.upper α ∈ S :=
    ⟨(α, 1), ⟨⟨le_rfl, hα.2⟩, ⟨zero_le_one, le_rfl⟩⟩, a.hmf_one_right α⟩
  have hub : ∀ y ∈ S, y ≤ a.upper α := by
    rintro y ⟨⟨β, μ⟩, ⟨hβ, hμ⟩, rfl⟩
    exact (a.hmf_mem_Icc_of_le hα ⟨le_trans hα.1 hβ.1, hβ.2⟩ hβ.1 hμ).2
  exact le_antisymm (csSup_le ⟨a.upper α, hmem⟩ hub) (le_csSup ⟨a.upper α, hub⟩ hmem)

/-- HMF extensionality: two fuzzy numbers agree iff their HMFs agree on `[0, 1]²`. -/
theorem ext_hmf {a b : FuzzyNumber}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ = b.hmf α μ) : a = b := by
  refine ext_Icc (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [← a.hmf_zero_right α, ← b.hmf_zero_right α]; exact h α hα 0 ⟨le_rfl, zero_le_one⟩
  · rw [← a.hmf_one_right α, ← b.hmf_one_right α]; exact h α hα 1 ⟨zero_le_one, le_rfl⟩

/-- Equivalence characterization of HMF extensionality. -/
theorem ext_hmf_iff (a b : FuzzyNumber) :
    a = b ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ = b.hmf α μ :=
  ⟨fun h ↦ by subst h; intro α _ μ _; rfl, ext_hmf⟩

/-- Non-closure of `FuzzyNumber` under pointwise HMF squaring: for `a = (0, 1, 2)`,
`(a.hmf 0 μ)^2 = 4 * μ^2` is nonlinear in `μ` and cannot match any `m : FuzzyNumber`. -/
theorem not_exists_fuzzyNumber_hmf_sq :
    ¬ ∃ m : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      m.hmf α μ = ((triangular 0 1 2 zero_le_one one_le_two).hmf α μ) ^ 2 := by
  rintro ⟨m, hm⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm0 := hm 0 h0 0 h0
  have hm1 := hm 0 h0 1 ⟨zero_le_one, le_rfl⟩
  have hmhalf := hm 0 h0 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmf_triangular_of_mem_Icc zero_le_one one_le_two h0] at hm0 hm1 hmhalf
  rw [hmf_zero_right] at hm0; rw [hmf_one_right] at hm1
  rw [hmf_def, hm0, hm1] at hmhalf; norm_num at hmhalf

/-! ### Granular metric and MetricSpace structure -/

/-- Granular metric `grDist a b = sup_{(α, μ) ∈ [0, 1]²} |a.hmf α μ - b.hmf α μ|`. -/
def grDist (a b : FuzzyNumber) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |a.hmf p.1 p.2 - b.hmf p.1 p.2|) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Definitional characterization of `grDist`. -/
theorem grDist_def (a b : FuzzyNumber) :
    a.grDist b = sSup ((fun p : ℝ × ℝ ↦ |a.hmf p.1 p.2 - b.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by rfl

private lemma grDist_image_bddAbove (a b : FuzzyNumber) :
    BddAbove ((fun p : ℝ × ℝ ↦ |a.hmf p.1 p.2 - b.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  refine ⟨(|a.lower 0| + |a.upper 0|) + (|b.lower 0| + |b.upper 0|), ?_⟩
  rintro y ⟨⟨α, μ⟩, ⟨_, hμ⟩, rfl⟩
  exact le_trans (abs_sub _ _) (add_le_add (a.abs_hmf_le α hμ) (b.abs_hmf_le α hμ))

/-- Pointwise HMF difference on `[0, 1]²` is bounded by `a.grDist b`. -/
theorem abs_hmf_sub_le_grDist (a b : FuzzyNumber) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    |a.hmf α μ - b.hmf α μ| ≤ a.grDist b :=
  le_csSup (grDist_image_bddAbove a b) ⟨(α, μ), ⟨hα, hμ⟩, rfl⟩

/-- Lower endpoint difference on `[0, 1]` is bounded by `a.grDist b`. -/
theorem abs_lower_sub_le_grDist (a b : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |a.lower α - b.lower α| ≤ a.grDist b := by
  simpa using a.abs_hmf_sub_le_grDist b hα ⟨le_rfl, zero_le_one⟩

/-- Upper endpoint difference on `[0, 1]` is bounded by `a.grDist b`. -/
theorem abs_upper_sub_le_grDist (a b : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |a.upper α - b.upper α| ≤ a.grDist b := by
  simpa using a.abs_hmf_sub_le_grDist b hα ⟨zero_le_one, le_rfl⟩

/-- Upper bound criterion for `a.grDist b` via uniform bounds on `[0, 1]²`. -/
theorem grDist_le_of_forall_hmf {a b : FuzzyNumber} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, |a.hmf α μ - b.hmf α μ| ≤ r) :
    a.grDist b ≤ r := by
  refine Real.sSup_le ?_ hr
  rintro y ⟨⟨α, μ⟩, ⟨hα, hμ⟩, rfl⟩; exact h α hα μ hμ

/-- Nonnegativity of `grDist`. -/
theorem grDist_nonneg (a b : FuzzyNumber) : 0 ≤ a.grDist b :=
  Real.sSup_nonneg <| by rintro y ⟨p, _, rfl⟩; exact abs_nonneg _

/-- Endpoint supremum formula for `grDist`:
`grDist a b = sup_{α ∈ [0, 1]} max |a.lower α - b.lower α| |a.upper α - b.upper α|`. -/
theorem grDist_eq_sSup_max (a b : FuzzyNumber) :
    a.grDist b =
      sSup ((fun α : ℝ ↦ max |a.lower α - b.lower α| |a.upper α - b.upper α|) ''
        Set.Icc (0 : ℝ) 1) := by
  set S : Set ℝ :=
    (fun α : ℝ ↦ max |a.lower α - b.lower α| |a.upper α - b.upper α|) '' Set.Icc (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(|a.lower 0| + |a.upper 0|) + (|b.lower 0| + |b.upper 0|), ?_⟩
    rintro y ⟨α, _, rfl⟩
    exact max_le (le_trans (abs_sub _ _) (add_le_add (a.abs_lower_le α) (b.abs_lower_le α)))
      (le_trans (abs_sub _ _) (add_le_add (a.abs_upper_le α) (b.abs_upper_le α)))
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · refine grDist_le_of_forall_hmf (Real.sSup_nonneg ?_) ?_
    · rintro y ⟨α, _, rfl⟩; exact le_trans (abs_nonneg _) (le_max_left _ _)
    · intro α hα μ hμ
      set M : ℝ := max |a.lower α - b.lower α| |a.upper α - b.upper α|
      have hid : a.hmf α μ - b.hmf α μ =
          (1 - μ) * (a.lower α - b.lower α) + μ * (a.upper α - b.upper α) := by
        simp only [hmf_def]; ring
      have h1 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
      calc |a.hmf α μ - b.hmf α μ|
          = |(1 - μ) * (a.lower α - b.lower α) + μ * (a.upper α - b.upper α)| := by rw [hid]
        _ ≤ |(1 - μ) * (a.lower α - b.lower α)| + |μ * (a.upper α - b.upper α)| :=
            abs_add_le _ _
        _ = (1 - μ) * |a.lower α - b.lower α| + μ * |a.upper α - b.upper α| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hμ.1]
        _ ≤ (1 - μ) * M + μ * M := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hμ.1)
        _ = M := by ring
        _ ≤ sSup S := le_csSup hS_bdd ⟨α, hα, rfl⟩
  · rintro y ⟨α, hα, rfl⟩
    exact max_le (a.abs_lower_sub_le_grDist b hα) (a.abs_upper_sub_le_grDist b hα)

@[simp] theorem grDist_self (a : FuzzyNumber) : a.grDist a = 0 :=
  le_antisymm (grDist_le_of_forall_hmf le_rfl (fun α _ μ _ ↦ by simp)) (grDist_nonneg a a)

/-- Symmetry of `grDist`. -/
theorem grDist_comm (a b : FuzzyNumber) : a.grDist b = b.grDist a := by
  simp only [grDist_def, abs_sub_comm]

/-- Triangle inequality for `grDist`. -/
theorem grDist_triangle (a b c : FuzzyNumber) : a.grDist c ≤ a.grDist b + b.grDist c := by
  refine grDist_le_of_forall_hmf (add_nonneg (grDist_nonneg a b) (grDist_nonneg b c)) ?_
  intro α hα μ hμ
  exact le_trans (abs_sub_le (a.hmf α μ) (b.hmf α μ) (c.hmf α μ))
    (add_le_add (a.abs_hmf_sub_le_grDist b hα hμ) (b.abs_hmf_sub_le_grDist c hα hμ))

/-- Definiteness of `grDist`. -/
theorem eq_of_grDist_eq_zero {a b : FuzzyNumber} (h : a.grDist b = 0) : a = b := by
  refine ext_hmf (fun α hα μ hμ ↦ ?_)
  have hle := a.abs_hmf_sub_le_grDist b hα hμ; rw [h] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Metric space structure on `FuzzyNumber` induced by `grDist`. -/
instance instMetricSpace : MetricSpace FuzzyNumber where
  dist := grDist
  dist_self := grDist_self
  dist_comm := grDist_comm
  dist_triangle := grDist_triangle
  eq_of_dist_eq_zero := eq_of_grDist_eq_zero

/-- Definitional equality between `dist` and `grDist` on `FuzzyNumber`. -/
theorem dist_eq_grDist (a b : FuzzyNumber) : dist a b = a.grDist b := by rfl

@[simp, grind =] theorem grDist_ofReal (x y : ℝ) : (ofReal x).grDist (ofReal y) = |x - y| := by
  refine le_antisymm (grDist_le_of_forall_hmf (abs_nonneg _) (fun α _ μ _ ↦ by simp)) ?_
  simpa using (ofReal x).abs_hmf_sub_le_grDist (ofReal y)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩

/-- Translation invariance of `grDist` under left addition. -/
theorem grDist_add_add_left (a b c : FuzzyNumber) : (c + a).grDist (c + b) = a.grDist b := by
  simp only [grDist_def, hmf_add, add_sub_add_left_eq_sub]

/-- Translation invariance of `grDist` under right addition. -/
theorem grDist_add_add_right (a b c : FuzzyNumber) : (a + c).grDist (b + c) = a.grDist b := by
  simp only [grDist_def, hmf_add, add_sub_add_right_eq_sub]

/-- Positive homogeneity of `grDist` under nonnegative real scaling. -/
theorem grDist_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : FuzzyNumber) :
    (c • a).grDist (c • b) = c * a.grDist b := by
  refine le_antisymm ?_ ?_
  · refine grDist_le_of_forall_hmf (mul_nonneg hc (grDist_nonneg a b)) ?_
    intro α hα μ hμ
    rw [hmf_smul_of_nonneg hc, hmf_smul_of_nonneg hc, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (a.abs_hmf_sub_le_grDist b hα hμ) hc
  · rcases eq_or_lt_of_le hc with hzero | hpos
    · subst hzero; simp [grDist_def]
    · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hpos), inv_mul_cancel_left₀ hpos.ne']
      refine grDist_le_of_forall_hmf (mul_nonneg (inv_nonneg.mpr hc) (grDist_nonneg _ _)) ?_
      intro α hα μ hμ
      have h := (c • a).abs_hmf_sub_le_grDist (c • b) hα hμ
      rw [hmf_smul_of_nonneg hc, hmf_smul_of_nonneg hc, ← mul_sub, abs_mul,
        abs_of_nonneg hc, mul_comm] at h
      rw [mul_comm]; exact (le_mul_inv_iff₀ hpos).mpr h

/-- Decoupled-RDM non-reflexivity witness: decoupling `(μ₁, μ₂) ∈ [0, 1]²` gives supremum
`2 > 0` for `a = triangular 0 1 2` against itself. -/
theorem decoupledRDM_self_pos :
    sSup ((fun p : ℝ × ℝ ↦
      |(triangular 0 1 2 zero_le_one one_le_two).hmf 0 p.1 -
        (triangular 0 1 2 zero_le_one one_le_two).hmf 0 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 2 := by
  set a := triangular 0 1 2 zero_le_one one_le_two
  set S : Set ℝ :=
    (fun p : ℝ × ℝ ↦ |a.hmf 0 p.1 - a.hmf 0 p.2|) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : (2 : ℝ) ∈ S := by
    refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, h0⟩, ?_⟩
    dsimp only [a]
    rw [hmf_triangular_of_mem_Icc zero_le_one one_le_two h0,
      hmf_triangular_of_mem_Icc zero_le_one one_le_two h0]; norm_num
  have hub : ∀ y ∈ S, y ≤ 2 := by
    rintro y ⟨⟨μ₁, μ₂⟩, ⟨hμ₁, hμ₂⟩, rfl⟩
    dsimp only [a]
    rw [hmf_triangular_of_mem_Icc zero_le_one one_le_two h0,
      hmf_triangular_of_mem_Icc zero_le_one one_le_two h0, abs_le]
    constructor <;> nlinarith [hμ₁.1, hμ₁.2, hμ₂.1, hμ₂.2]
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hub) (le_csSup ⟨2, hub⟩ hmem)

/-! ### Granular partial order and strict positivity -/

/-- Granular partial order on `FuzzyNumber` via pointwise HMF inequality on `[0, 1]²`. -/
instance : LE FuzzyNumber where
  le a b := ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ ≤ b.hmf α μ

/-- HMF characterization of the granular partial order `a ≤ b`. -/
theorem le_iff_hmf {a b : FuzzyNumber} :
    a ≤ b ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ ≤ b.hmf α μ := by rfl

/-- Partial order structure on `FuzzyNumber` induced by pointwise HMF comparison on `[0, 1]²`. -/
instance : PartialOrder FuzzyNumber where
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ hab hbc α hα μ hμ := le_trans (hab α hα μ hμ) (hbc α hα μ hμ)
  le_antisymm _ _ hab hba :=
    ext_hmf (fun α hα μ hμ ↦ le_antisymm (hab α hα μ hμ) (hba α hα μ hμ))

/-- Levelwise endpoint characterization of `a ≤ b` on `[0, 1]`. -/
theorem le_iff_lower_upper {a b : FuzzyNumber} :
    a ≤ b ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, a.lower α ≤ b.lower α ∧ a.upper α ≤ b.upper α := by
  refine ⟨fun h α hα ↦ ⟨?_, ?_⟩, fun h α hα μ hμ ↦ ?_⟩
  · simpa using h α hα 0 ⟨le_rfl, zero_le_one⟩
  · simpa using h α hα 1 ⟨zero_le_one, le_rfl⟩
  · obtain ⟨hlo, hhi⟩ := h α hα
    have h1 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
    calc a.hmf α μ = (1 - μ) * a.lower α + μ * a.upper α := by simp only [hmf_def]; ring
      _ ≤ (1 - μ) * b.lower α + μ * b.upper α :=
          add_le_add (mul_le_mul_of_nonneg_left hlo h1) (mul_le_mul_of_nonneg_left hhi hμ.1)
      _ = b.hmf α μ := by simp only [hmf_def]; ring

@[simp] theorem ofReal_le_ofReal_iff {x y : ℝ} : ofReal x ≤ ofReal y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa using h 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩,
    fun h _ _ _ _ ↦ by simpa using h⟩

/-- HMF characterization of strict granular inequality `a < b`. -/
theorem lt_iff_hmf {a b : FuzzyNumber} :
    a < b ↔
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ ≤ b.hmf α μ) ∧
        ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1, a.hmf α μ < b.hmf α μ := by
  rw [lt_iff_le_not_ge, le_iff_hmf, le_iff_hmf]
  refine and_congr_right (fun _ ↦ ?_)
  push Not; rfl

@[simp] theorem ofReal_lt_ofReal_iff {x y : ℝ} : ofReal x < ofReal y ↔ x < y := by
  simp only [lt_iff_le_not_ge, ofReal_le_ofReal_iff]

/-- Strict positivity of a fuzzy number (`0 < a.lower 0`). -/
def IsPositive (a : FuzzyNumber) : Prop := 0 < a.lower 0

@[simp] theorem isPositive_iff (a : FuzzyNumber) : a.IsPositive ↔ 0 < a.lower 0 := by rfl

/-- Every lower endpoint of a strictly positive fuzzy number is strictly positive. -/
theorem IsPositive.lower_pos {a : FuzzyNumber} (ha : a.IsPositive) (α : ℝ) : 0 < a.lower α :=
  lt_of_lt_of_le ha (a.endpoint_mem_Icc_support α).1.1

/-- Every upper endpoint of a strictly positive fuzzy number is strictly positive. -/
theorem IsPositive.upper_pos {a : FuzzyNumber} (ha : a.IsPositive) (α : ℝ) : 0 < a.upper α :=
  lt_of_lt_of_le ha (a.endpoint_mem_Icc_support α).2.1

/-- The HMF of a strictly positive fuzzy number is strictly positive for all `μ ∈ [0, 1]`. -/
theorem IsPositive.hmf_pos {a : FuzzyNumber} (ha : a.IsPositive) (α : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) : 0 < a.hmf α μ := by
  rw [← a.hmf_clamp_left α μ]
  exact lt_of_lt_of_le ha
    (a.hmf_mem_Icc_of_le ⟨le_rfl, zero_le_one⟩ (clamp_mem_Icc α) (le_max_left 0 _) hμ).1

/-- Crisp real number `ofReal x` is strictly positive iff `0 < x`. -/
theorem isPositive_ofReal_iff {x : ℝ} : (ofReal x).IsPositive ↔ 0 < x := by
  simp

/-- Triangular fuzzy number `triangular l m r` is strictly positive iff `0 < l`. -/
theorem isPositive_triangular_iff {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) :
    (triangular l m r hlm hmr).IsPositive ↔ 0 < l := by
  rw [isPositive_iff, triangular_lower_of_mem_Icc hlm hmr ⟨le_rfl, zero_le_one⟩]; simp

end FuzzyNumber

end

end NumericalAnalysis
