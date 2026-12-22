module

public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Carriers and Uniform Toppling Rules on Finite Integer Intervals

Foundational carriers, stability predicates, and uniform toppling laws for one-dimensional
stochastic sandpiles on finite integer intervals `[[a, b]] = {a, a + 1, ..., b}`.

## Main declarations

* `ProbabilityTheory.UniformSandpile.IntervalSite`, `ProbabilityTheory.UniformSandpile.Config`,
  `ProbabilityTheory.UniformSandpile.Odom`: finite integer interval `[[a, b]]`, integer sandpile
  configurations `η : [[a, b]] → ℤ`, and odometer functions `u : [[a, b]] → ℕ`.
* `ProbabilityTheory.UniformSandpile.leftSite`, `ProbabilityTheory.UniformSandpile.rightSite`,
  `ProbabilityTheory.UniformSandpile.shiftSite`: interval endpoints and order-preserving
  translation equivalence between `[[1, b - a + 1]]` and `[[a, b]]`.
* `ProbabilityTheory.UniformSandpile.fullConfig`, `ProbabilityTheory.UniformSandpile.deltaConfig`,
  `ProbabilityTheory.UniformSandpile.IsUnstableAt`, `ProbabilityTheory.UniformSandpile.IsStable`,
  `ProbabilityTheory.UniformSandpile.unstableSites`: full configuration `𝟙_{[[a, b]]}`, Dirac delta
  configurations `δ_i`, and stability predicates (`η v ≥ 2` unstable).
* `ProbabilityTheory.UniformSandpile.TopplingDir`,
  `ProbabilityTheory.UniformSandpile.TopplingDir.deltaL`,
  `ProbabilityTheory.UniformSandpile.TopplingDir.deltaR`,
  `ProbabilityTheory.UniformSandpile.TopplingDir.vec`,
  `ProbabilityTheory.UniformSandpile.topplingDirPMF`,
  `ProbabilityTheory.UniformSandpile.topplingDirMeasure`,
  `ProbabilityTheory.UniformSandpile.uniformTopplingLaw`: uniform toppling directions (left, right,
  both, each with probability `1 / 3`), boundary exit indicators `Δ_L`, `Δ_R`, configuration
  increment vectors, and the induced toppling law `L_v`.

## References

* David Beck-Tiefenbach, Robin Kaiser, *Stochastic Sandpiles with Uniform Toppling Rule on the
  Line*, arXiv:2603.16304 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace ProbabilityTheory.UniformSandpile

/-! ### 1. Finite Integer Intervals, Configurations, and Odometers -/

section IntervalAndConfig

/-- The finite integer interval `[[a, b]] = {a, a + 1, ..., b}`. -/
abbrev IntervalSite (a b : ℤ) : Type := ↥(Finset.Icc a b)

/-- A sandpile configuration `η : [[a, b]] → ℤ` assigning an integer particle count to each
site. -/
abbrev Config (a b : ℤ) : Type := IntervalSite a b → ℤ

/-- An odometer function `u : [[a, b]] → ℕ` counting topplings at each site. -/
abbrev Odom (a b : ℤ) : Type := IntervalSite a b → ℕ

/-- The left endpoint `a` as an element of `IntervalSite a b` when `a ≤ b`. -/
@[expose] def leftSite {a b : ℤ} (hab : a ≤ b) : IntervalSite a b :=
  ⟨a, Finset.left_mem_Icc.mpr hab⟩

/-- The right endpoint `b` as an element of `IntervalSite a b` when `a ≤ b`. -/
@[expose] def rightSite {a b : ℤ} (hab : a ≤ b) : IntervalSite a b :=
  ⟨b, Finset.right_mem_Icc.mpr hab⟩

@[simp] theorem leftSite_val {a b : ℤ} (hab : a ≤ b) : (leftSite hab).val = a := rfl

@[simp] theorem rightSite_val {a b : ℤ} (hab : a ≤ b) : (rightSite hab).val = b := rfl

/-- When `a ≤ b`, `IntervalSite a b` is nonempty. -/
theorem nonempty_intervalSite {a b : ℤ} (hab : a ≤ b) : Nonempty (IntervalSite a b) :=
  ⟨leftSite hab⟩

/-- The cardinality of `IntervalSite a b` as an integer is `b - a + 1` when `a ≤ b`. -/
theorem card_intervalSite_int {a b : ℤ} (hab : a ≤ b) :
    (Fintype.card (IntervalSite a b) : ℤ) = b - a + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- The cardinality of `IntervalSite a b` is strictly positive when `a ≤ b`. -/
theorem card_intervalSite_pos {a b : ℤ} (hab : a ≤ b) :
    0 < Fintype.card (IntervalSite a b) := by
  have h := card_intervalSite_int hab
  omega

/-- Order-preserving translation equivalence between `[[1, b - a + 1]]` and `[[a, b]]`. -/
@[expose] def shiftSite (a b : ℤ) : IntervalSite 1 (b - a + 1) ≃ IntervalSite a b where
  toFun k := ⟨a + k.val - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp k.property; omega,
    by have := Finset.mem_Icc.mp k.property; omega⟩⟩
  invFun v := ⟨v.val - a + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp v.property; omega,
    by have := Finset.mem_Icc.mp v.property; omega⟩⟩
  left_inv k := by ext; dsimp; omega
  right_inv v := by ext; dsimp; omega

@[simp] theorem shiftSite_apply_val (a b : ℤ) (k : IntervalSite 1 (b - a + 1)) :
    (shiftSite a b k).val = a + k.val - 1 := rfl

@[simp] theorem shiftSite_symm_apply_val (a b : ℤ) (v : IntervalSite a b) :
    ((shiftSite a b).symm v).val = v.val - a + 1 := rfl

/-- The full configuration `𝟙_{[[a, b]]}` with `1` particle at every vertex of `[[a, b]]`. -/
@[expose] def fullConfig (a b : ℤ) : Config a b := fun _ ↦ 1

theorem fullConfig_def (a b : ℤ) : fullConfig a b = fun _ ↦ 1 := rfl

@[simp, grind =] theorem fullConfig_apply (a b : ℤ) (v : IntervalSite a b) :
    fullConfig a b v = 1 := rfl

/-- The Dirac delta configuration `δ_i` on `[[a, b]]` for `i : ℤ` (zero when `i ∉ [[a, b]]`). -/
@[expose] def deltaConfig (a b : ℤ) (i : ℤ) : Config a b := fun j ↦ if j.val = i then 1 else 0

theorem deltaConfig_def (a b : ℤ) (i : ℤ) :
    deltaConfig a b i = fun j ↦ if j.val = i then 1 else 0 := rfl

@[simp, grind =] theorem deltaConfig_apply (a b : ℤ) (i : ℤ) (j : IntervalSite a b) :
    deltaConfig a b i j = if j.val = i then 1 else 0 := rfl

/-- When `i ∉ [[a, b]]`, `δ_i` is identically zero on `[[a, b]]`. -/
theorem deltaConfig_eq_zero_of_notMem {a b i : ℤ} (hi : i ∉ Finset.Icc a b) :
    deltaConfig a b i = 0 := by
  funext j
  simp only [deltaConfig_apply, Pi.zero_apply, ite_eq_right_iff]
  intro hji
  exact absurd (hji ▸ j.property) hi

/-- Translation of `deltaConfig` along `shiftSite`. -/
theorem deltaConfig_comp_shiftSite (a b : ℤ) (i : ℤ) (k : IntervalSite 1 (b - a + 1)) :
    deltaConfig a b i (shiftSite a b k) = deltaConfig 1 (b - a + 1) (i - a + 1) k := by
  simp only [deltaConfig_apply, shiftSite_apply_val]
  congr 1
  ext
  omega

/-- A sandpile configuration `η` is unstable at `v` when `η v ≥ 2`. -/
@[expose] def IsUnstableAt {a b : ℤ} (η : Config a b) (v : IntervalSite a b) : Prop := 2 ≤ η v

theorem isUnstableAt_def {a b : ℤ} (η : Config a b) (v : IntervalSite a b) :
    IsUnstableAt η v ↔ 2 ≤ η v := Iff.rfl

instance instDecidablePredIsUnstableAt {a b : ℤ} (η : Config a b) :
    DecidablePred (IsUnstableAt η) :=
  fun v ↦ inferInstanceAs (Decidable (2 ≤ η v))

/-- A sandpile configuration `η` is stable when `η v ≤ 1` at every vertex `v`. -/
@[expose] def IsStable {a b : ℤ} (η : Config a b) : Prop := ∀ v, η v ≤ 1

theorem isStable_def {a b : ℤ} (η : Config a b) : IsStable η ↔ ∀ v, η v ≤ 1 := Iff.rfl

instance instDecidablePredIsStable {a b : ℤ} : DecidablePred (@IsStable a b) :=
  fun η ↦ inferInstanceAs (Decidable (∀ v, η v ≤ 1))

/-- The finite set of unstable vertices of `η`. -/
def unstableSites {a b : ℤ} (η : Config a b) : Finset (IntervalSite a b) :=
  Finset.univ.filter (fun v ↦ 2 ≤ η v)

@[simp] theorem mem_unstableSites_iff {a b : ℤ} {η : Config a b} {v : IntervalSite a b} :
    v ∈ unstableSites η ↔ 2 ≤ η v := by
  simp [unstableSites]

theorem isStable_iff_unstableSites_eq_empty {a b : ℤ} (η : Config a b) :
    IsStable η ↔ unstableSites η = ∅ := by
  simp only [IsStable, unstableSites, Finset.filter_eq_empty_iff, Finset.mem_univ, not_le]
  exact ⟨fun h x _ ↦ by have := h x; omega, fun h v ↦ by have := @h v trivial; omega⟩

theorem not_isStable_iff_unstableSites_nonempty {a b : ℤ} (η : Config a b) :
    ¬ IsStable η ↔ (unstableSites η).Nonempty := by
  rw [isStable_iff_unstableSites_eq_empty, ← ne_eq, Finset.ne_empty_iff_nonempty]

/-- `fullConfig a b` is stable. -/
theorem isStable_fullConfig (a b : ℤ) : IsStable (fullConfig a b) := fun _ ↦ le_rfl

/-- `fullConfig a b - deltaConfig a b j` is stable for every `j`. -/
theorem isStable_fullConfig_sub_deltaConfig (a b j : ℤ) :
    IsStable (fullConfig a b - deltaConfig a b j) := by
  intro v
  simp only [Pi.sub_apply, fullConfig_apply, deltaConfig_apply]
  split_ifs <;> omega

end IntervalAndConfig

/-! ### 2. Uniform Toppling Outcomes and Law `L_v` -/

section UniformToppling

/-- The three elementary outcomes of a uniform toppling at a vertex on the integer line:
send one particle left (`left`), one particle right (`right`), or one particle each way
(`both`). -/
inductive TopplingDir where
  | left
  | right
  | both
  deriving DecidableEq, Repr

namespace TopplingDir

/-- Bijection between `TopplingDir` and `Fin 3`. -/
@[expose] def toFin : TopplingDir → Fin 3
  | .left => 0
  | .right => 1
  | .both => 2

/-- Inverse map from `Fin 3` to `TopplingDir`. -/
@[expose] def ofFin : Fin 3 → TopplingDir
  | ⟨0, _⟩ => .left
  | ⟨1, _⟩ => .right
  | ⟨2, _⟩ => .both

theorem left_inv_ofFin : Function.LeftInverse ofFin toFin
  | .left | .right | .both => rfl

theorem right_inv_ofFin : Function.RightInverse ofFin toFin
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-- Equivalence `TopplingDir ≃ Fin 3`. -/
@[expose] def equivFin : TopplingDir ≃ Fin 3 where
  toFun := toFin
  invFun := ofFin
  left_inv := left_inv_ofFin
  right_inv := right_inv_ofFin

instance instFintype : Fintype TopplingDir := Fintype.ofEquiv (Fin 3) equivFin.symm

@[simp] theorem card_topplingDir : Fintype.card TopplingDir = 3 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

instance instMeasurableSpace : MeasurableSpace TopplingDir := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace TopplingDir := ⟨fun _ ↦ trivial⟩

/-- Leftward emission indicator `Δ_L ∈ {0, 1}`: `1` iff a particle is sent to `v - 1`. -/
@[expose] def deltaL : TopplingDir → ℕ
  | .left => 1
  | .right => 0
  | .both => 1

/-- Rightward emission indicator `Δ_R ∈ {0, 1}`: `1` iff a particle is sent to `v + 1`. -/
@[expose] def deltaR : TopplingDir → ℕ
  | .left => 0
  | .right => 1
  | .both => 1

@[simp] theorem deltaL_left : deltaL .left = 1 := rfl

@[simp] theorem deltaL_right : deltaL .right = 0 := rfl

@[simp] theorem deltaL_both : deltaL .both = 1 := rfl

@[simp] theorem deltaR_left : deltaR .left = 0 := rfl

@[simp] theorem deltaR_right : deltaR .right = 1 := rfl

@[simp] theorem deltaR_both : deltaR .both = 1 := rfl

theorem deltaL_le_one (d : TopplingDir) : deltaL d ≤ 1 := by cases d <;> decide

theorem deltaR_le_one (d : TopplingDir) : deltaR d ≤ 1 := by cases d <;> decide

/-- The configuration increment vector in `ℤ^{[[a, b]]}` produced by toppling `v` in direction
`d`: `δ_{v-1} - δ_v`, `δ_{v+1} - δ_v`, or `δ_{v+1} + δ_{v-1} - 2δ_v`. -/
@[expose] def vec (a b : ℤ) (v : IntervalSite a b) : TopplingDir → Config a b
  | .left => deltaConfig a b (v.val - 1) - deltaConfig a b v.val
  | .right => deltaConfig a b (v.val + 1) - deltaConfig a b v.val
  | .both => deltaConfig a b (v.val + 1) + deltaConfig a b (v.val - 1) - 2 • deltaConfig a b v.val

@[simp] theorem vec_left (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .left = deltaConfig a b (v.val - 1) - deltaConfig a b v.val := rfl

@[simp] theorem vec_right (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .right = deltaConfig a b (v.val + 1) - deltaConfig a b v.val := rfl

@[simp] theorem vec_both (a b : ℤ) (v : IntervalSite a b) :
    vec a b v .both =
      deltaConfig a b (v.val + 1) + deltaConfig a b (v.val - 1) - 2 • deltaConfig a b v.val := rfl

/-- Off-diagonal entries of `d.vec a b v` are nonnegative. -/
theorem vec_nonneg_of_ne {a b : ℤ} {v w : IntervalSite a b} (hvw : w ≠ v) (d : TopplingDir) :
    0 ≤ d.vec a b v w := by
  have hne : w.val ≠ v.val := fun h ↦ hvw (Subtype.ext h)
  cases d <;> simp only [vec_left, vec_right, vec_both, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, deltaConfig_apply, hne, ↓reduceIte, nsmul_zero, sub_zero] <;>
    split_ifs <;> omega

/-- Diagonal entry of `d.vec a b v` is at least `-2`. -/
theorem neg_two_le_vec_self {a b : ℤ} (v : IntervalSite a b) (d : TopplingDir) :
    -2 ≤ d.vec a b v v := by
  cases d <;> simp only [vec_left, vec_right, vec_both, Pi.sub_apply, Pi.add_apply,
    two_nsmul, deltaConfig_apply, ↓reduceIte] <;>
    split_ifs <;> omega

/-- Diagonal entry of `d.vec a b v` is at most `-1`. -/
theorem vec_self_le_neg_one {a b : ℤ} (v : IntervalSite a b) (d : TopplingDir) :
    d.vec a b v v ≤ -1 := by
  cases d <;> simp only [vec_left, vec_right, vec_both, Pi.sub_apply, Pi.add_apply,
    two_nsmul, deltaConfig_apply, ↓reduceIte] <;>
    split_ifs <;> omega

/-- Sum of `deltaConfig a b i` over `IntervalSite a b` is `1` if `i ∈ Icc a b` and `0`
otherwise. -/
theorem sum_deltaConfig (a b i : ℤ) :
    ∑ w : IntervalSite a b, deltaConfig a b i w = if i ∈ Finset.Icc a b then 1 else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro w _ hw
      have hne : w.val ≠ i := fun h ↦ hw (Subtype.ext h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [deltaConfig_eq_zero_of_notMem hi]
    simp

/-- Global particle-mass balance of a single toppling at `v`: mass is conserved in the interior
and decreases by `Δ_L` at `a` and `Δ_R` at `b`. -/
theorem sum_vec {a b : ℤ} (v : IntervalSite a b) (d : TopplingDir) :
    ∑ w : IntervalSite a b, d.vec a b v w =
      -(if v.val = a then (d.deltaL : ℤ) else 0) - (if v.val = b then (d.deltaR : ℤ) else 0) := by
  have hv := Finset.mem_Icc.mp v.property
  have hsub_mem : v.val - 1 ∈ Finset.Icc a b ↔ v.val ≠ a := by
    simp only [Finset.mem_Icc]; omega
  have hadd_mem : v.val + 1 ∈ Finset.Icc a b ↔ v.val ≠ b := by
    simp only [Finset.mem_Icc]; omega
  cases d <;> simp only [vec_left, vec_right, vec_both, deltaL_left, deltaL_right, deltaL_both,
    deltaR_left, deltaR_right, deltaR_both, Pi.sub_apply, Pi.add_apply, two_nsmul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_deltaConfig, v.property, ↓reduceIte, hsub_mem, hadd_mem] <;>
    split_ifs <;> omega

/-- When `a < b`, the three toppling vectors at `v` are pairwise distinct. -/
theorem vec_injective_of_lt {a b : ℤ} (hab : a < b) (v : IntervalSite a b) :
    Function.Injective (fun d : TopplingDir ↦ d.vec a b v) := by
  have hv := Finset.mem_Icc.mp v.property
  intro d₁ d₂ h
  have hself : d₁.vec a b v v = d₂.vec a b v v := congrFun h v
  by_cases hva : v.val = a
  · have hright_mem : a + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hright : d₁.vec a b v ⟨a + 1, hright_mem⟩ = d₂.vec a b v ⟨a + 1, hright_mem⟩ :=
      congrFun h _
    cases d₁ <;> cases d₂ <;> simp [hva] at hself hright ⊢ <;> omega
  · have hleft_mem : v.val - 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hleft : d₁.vec a b v ⟨v.val - 1, hleft_mem⟩ = d₂.vec a b v ⟨v.val - 1, hleft_mem⟩ :=
      congrFun h _
    cases d₁ <;> cases d₂ <;> simp at hself hleft ⊢ <;> omega

/-- Translation equivariance of `TopplingDir.vec` along `shiftSite`. -/
theorem vec_comp_shiftSite (a b : ℤ) (k w : IntervalSite 1 (b - a + 1)) (d : TopplingDir) :
    d.vec a b (shiftSite a b k) (shiftSite a b w) = d.vec 1 (b - a + 1) k w := by
  cases d <;>
    simp only [vec_left, vec_right, vec_both, Pi.sub_apply, Pi.add_apply, two_nsmul,
      deltaConfig_apply, shiftSite_apply_val] <;>
    split_ifs <;> omega

end TopplingDir

/-- The uniform PMF on `TopplingDir` assigning `1 / 3` to each of `left`, `right`, `both`. -/
noncomputable def topplingDirPMF : PMF TopplingDir :=
  PMF.ofFintype (fun _ ↦ (1 / 3 : ℝ≥0∞)) (by
    rw [Finset.sum_const, Finset.card_univ, TopplingDir.card_topplingDir, nsmul_eq_mul]
    simpa using ENNReal.mul_inv_cancel (a := 3) (by norm_num) (by norm_num))

@[simp] theorem topplingDirPMF_apply (d : TopplingDir) :
    topplingDirPMF d = 1 / 3 := by
  simp [topplingDirPMF]

/-- The uniform probability measure on `TopplingDir`. -/
noncomputable def topplingDirMeasure : Measure TopplingDir :=
  topplingDirPMF.toMeasure

theorem topplingDirMeasure_def : topplingDirMeasure = topplingDirPMF.toMeasure := by rfl

instance instIsProbabilityMeasureTopplingDirMeasure :
    IsProbabilityMeasure topplingDirMeasure :=
  PMF.toMeasure.isProbabilityMeasure topplingDirPMF

@[simp] theorem topplingDirMeasure_singleton (d : TopplingDir) :
    topplingDirMeasure {d} = 1 / 3 := by
  rw [topplingDirMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d),
    topplingDirPMF_apply]

theorem topplingDirMeasure_real_singleton (d : TopplingDir) :
    topplingDirMeasure.real {d} = 1 / 3 := by
  simp [Measure.real, topplingDirMeasure_singleton]

/-- The uniform toppling distribution `L_v` on `ℤ^{[[a, b]]}` at vertex `v`. -/
noncomputable def uniformTopplingLaw (a b : ℤ) (v : IntervalSite a b) : Measure (Config a b) :=
  topplingDirMeasure.map (fun d ↦ d.vec a b v)

theorem uniformTopplingLaw_def (a b : ℤ) (v : IntervalSite a b) :
    uniformTopplingLaw a b v = topplingDirMeasure.map (fun d ↦ d.vec a b v) := by rfl

instance instIsProbabilityMeasureUniformTopplingLaw (a b : ℤ) (v : IntervalSite a b) :
    IsProbabilityMeasure (uniformTopplingLaw a b v) :=
  ⟨by rw [uniformTopplingLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Explicit decomposition of `uniformTopplingLaw a b v` as the `(1/3, 1/3, 1/3)` mixture of
`δ_{v-1} - δ_v`, `δ_{v+1} - δ_v`, and `δ_{v+1} + δ_{v-1} - 2δ_v`. -/
theorem uniformTopplingLaw_eq_average (a b : ℤ) (v : IntervalSite a b) :
    uniformTopplingLaw a b v =
      (1 / 3 : ℝ≥0∞) • Measure.dirac (deltaConfig a b (v.val - 1) - deltaConfig a b v.val) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (deltaConfig a b (v.val + 1) - deltaConfig a b v.val) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac
        (deltaConfig a b (v.val + 1) +
          deltaConfig a b (v.val - 1) - 2 • deltaConfig a b v.val) := by
  ext s hs
  rw [uniformTopplingLaw, Measure.map_apply (measurable_of_countable _) hs]
  have hpre : (fun d : TopplingDir ↦ d.vec a b v) ⁻¹' s =
      ({.left} ∩ (fun d ↦ d.vec a b v) ⁻¹' s) ∪
      ({.right} ∩ (fun d ↦ d.vec a b v) ⁻¹' s) ∪
      ({.both} ∩ (fun d ↦ d.vec a b v) ⁻¹' s) := by
    ext d; cases d <;> simp
  rw [hpre, measure_union, measure_union]
  · have hsingle (d : TopplingDir) :
        topplingDirMeasure ({d} ∩ (fun d' ↦ d'.vec a b v) ⁻¹' s) =
          (1 / 3 : ℝ≥0∞) * Measure.dirac (d.vec a b v) s := by
      by_cases hd : d.vec a b v ∈ s
      · have heq : ({d} ∩ (fun d' ↦ d'.vec a b v) ⁻¹' s) = {d} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hd⟩⟩
        rw [heq, topplingDirMeasure_singleton, Measure.dirac_apply' _ hs, Set.indicator_of_mem hd,
          Pi.one_apply, mul_one]
      · have heq : ({d} ∩ (fun d' ↦ d'.vec a b v) ⁻¹' s) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl; exact hd
        rw [heq, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hd, mul_zero]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hsingle, TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both]
  · exact Disjoint.mono_left Set.inter_subset_left
      (Disjoint.mono_right Set.inter_subset_left (by simp))
  · exact (measurableSet_singleton _).inter ((measurable_of_countable _) hs)
  · refine Disjoint.union_left ?_ ?_
    · exact Disjoint.mono_left Set.inter_subset_left
        (Disjoint.mono_right Set.inter_subset_left (by simp))
    · exact Disjoint.mono_left Set.inter_subset_left
        (Disjoint.mono_right Set.inter_subset_left (by simp))
  · exact (measurableSet_singleton _).inter ((measurable_of_countable _) hs)

end UniformToppling

end ProbabilityTheory.UniformSandpile
