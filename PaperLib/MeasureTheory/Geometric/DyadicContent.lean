module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Dyadic Net Content on the Euclidean Unit Cube

This module develops half-open dyadic subcubes of `[0, 1)^n` in `EuclideanSpace ℝ (Fin n)`, their
nesting dichotomy, the `α`-dimensional dyadic net content `MeasureTheory.dyadicUnitContent`, its
comparison with `α`-dimensional Hausdorff measure `μH[α]`, and its continuity along increasing
sequences of subsets (Davies 1952 / Howroyd 1995 / Mattila, Chapter 8).

## Main declarations

- `MeasureTheory.UnitDyadicCube`: dyadic subcubes of `[0, 1)^n` indexed by generation `level : ℕ`
  and coordinate tuple `coord : Fin n → Fin (2 ^ level)`.
- `MeasureTheory.halfOpenUnitCube`, `MeasureTheory.UnitDyadicCube.toSet`,
  `MeasureTheory.UnitDyadicCube.weight`, `MeasureTheory.UnitDyadicCube.root`,
  `MeasureTheory.UnitDyadicCube.ancestor`, `MeasureTheory.UnitDyadicCube.ofPoint`: basic dyadic
  cube sets, weights `(2^{-level})^α`, ancestors, and nesting dichotomy
  (`MeasureTheory.UnitDyadicCube.dichotomy`).
- `MeasureTheory.dyadicUnitContent`: `α`-dimensional dyadic net content on `[0, 1)^n`, together
  with monotonicity, upper bound `≤ 1`, positivity from `0 < μH[α] A`
  (`MeasureTheory.dyadicUnitContent_pos_of_hausdorffMeasure_pos`), and continuity along monotone
  unions (`MeasureTheory.dyadicUnitContent_iUnion_of_monotone`).
- `MeasureTheory.dyadicUnitContent_halfOpenUnitCube_one_pos`,
  `MeasureTheory.dyadicUnitContent_singleton_zero_one`: positive and negative witnesses in
  dimension `1`.

## References

* Utsav Dewan, *Transference principles for divergence sets of dispersive equations and their
  applications*, arXiv:2610.20480 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-- A dyadic subcube of `[0, 1)^n` at generation `level : ℕ` with integer coordinates
`coord : Fin n → Fin (2 ^ level)`. -/
structure UnitDyadicCube (n : ℕ) where
  /-- Dyadic generation `k` corresponding to side length `2^{-k}`. -/
  level : ℕ
  /-- Coordinate index tuple in `{0, …, 2^level - 1}^n`. -/
  coord : Fin n → Fin (2 ^ level)
  deriving DecidableEq

/-- Extensionality for `MeasureTheory.UnitDyadicCube` by level and natural coordinates. -/
lemma UnitDyadicCube.ext_level_coord {n : ℕ} {Q R : UnitDyadicCube n}
    (hl : Q.level = R.level) (hc : ∀ i, (Q.coord i : ℕ) = (R.coord i : ℕ)) : Q = R := by
  cases Q with
  | mk l₁ c₁ =>
    cases R with
    | mk l₂ c₂ =>
      dsimp at hl hc
      subst hl
      congr
      funext i
      exact Fin.ext (hc i)

/-- The collection of all dyadic subcubes of `[0, 1)^n` is countable. -/
instance instCountableUnitDyadicCube (n : ℕ) : Countable (UnitDyadicCube n) := by
  let f : UnitDyadicCube n → Σ k : ℕ, Fin n → Fin (2 ^ k) := fun Q ↦ ⟨Q.level, Q.coord⟩
  have hf : Function.Injective f := by
    rintro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ h
    injection h with hl hc
    subst hl
    simp only [heq_eq_eq] at hc
    subst hc
    rfl
  exact Function.Injective.countable hf

/-- The half-open unit cube `[0, 1)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def halfOpenUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Ico (0 : ℝ) 1}

/-- Definitional unfolding of `MeasureTheory.halfOpenUnitCube`. -/
lemma halfOpenUnitCube_def (n : ℕ) :
    halfOpenUnitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Ico (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `MeasureTheory.halfOpenUnitCube`. -/
@[simp, grind =]
lemma mem_halfOpenUnitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfOpenUnitCube n ↔ ∀ i : Fin n, x i ∈ Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- The half-open unit cube `[0, 1)^n` is Borel measurable. -/
lemma measurableSet_halfOpenUnitCube (n : ℕ) : MeasurableSet (halfOpenUnitCube n) := by
  have heq : halfOpenUnitCube n =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

/-- The half-open dyadic cube set `∏ i, [c_i 2^{-k}, (c_i + 1) 2^{-k})` in
`EuclideanSpace ℝ (Fin n)`. -/
def UnitDyadicCube.toSet {n : ℕ} (Q : UnitDyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n,
    (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) ≤ x i ∧
      x i < ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))}

/-- Definitional unfolding of `MeasureTheory.UnitDyadicCube.toSet`. -/
lemma UnitDyadicCube.toSet_def {n : ℕ} (Q : UnitDyadicCube n) :
    Q.toSet = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n,
      (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) ≤ x i ∧
        x i < ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))} :=
  rfl

/-- The `α`-dimensional dyadic weight `(2^{-level})^α` in `ℝ≥0∞`. -/
noncomputable def UnitDyadicCube.weight {n : ℕ} (α : ℝ) (Q : UnitDyadicCube n) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2 : ℝ) ^ (-(Q.level : ℤ)))) ^ α

/-- Definitional unfolding of `MeasureTheory.UnitDyadicCube.weight`. -/
lemma UnitDyadicCube.weight_def {n : ℕ} (α : ℝ) (Q : UnitDyadicCube n) :
    Q.weight α = (ENNReal.ofReal ((2 : ℝ) ^ (-(Q.level : ℤ)))) ^ α :=
  rfl

/-- Two dyadic cubes of the same level have the same weight. -/
lemma UnitDyadicCube.weight_eq_of_level_eq {n : ℕ} (α : ℝ) {Q R : UnitDyadicCube n}
    (h : Q.level = R.level) : Q.weight α = R.weight α := by
  simp [UnitDyadicCube.weight, h]

/-- Every dyadic cube weight is strictly positive. -/
lemma UnitDyadicCube.weight_pos {n : ℕ} (α : ℝ) (Q : UnitDyadicCube n) :
    0 < Q.weight α :=
  ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top

/-- For `0 ≤ α`, every dyadic cube weight is finite. -/
lemma UnitDyadicCube.weight_ne_top {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (Q : UnitDyadicCube n) :
    Q.weight α ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top

/-- A level-`0` dyadic cube has weight `1`. -/
lemma UnitDyadicCube.weight_eq_one_of_level_zero {n : ℕ} (α : ℝ) {Q : UnitDyadicCube n}
    (h0 : Q.level = 0) : Q.weight α = 1 := by
  simp [UnitDyadicCube.weight, h0]

/-- Every dyadic subcube lies inside `[0, 1)^n`. -/
lemma UnitDyadicCube.toSet_subset_halfOpenUnitCube {n : ℕ} (Q : UnitDyadicCube n) :
    Q.toSet ⊆ halfOpenUnitCube n := by
  intro x hx i
  have hQ := hx i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) h2pos.le) hQ.1, ?_⟩
  have hlt : ((Q.coord i : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ Q.level := by exact_mod_cast (Q.coord i).isLt
  calc x i < ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) := hQ.2
    _ ≤ (2 : ℝ) ^ Q.level * (2 : ℝ) ^ (-(Q.level : ℤ)) :=
        mul_le_mul_of_nonneg_right hlt h2pos.le
    _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]

/-- Every dyadic cube set is Borel measurable. -/
lemma UnitDyadicCube.measurableSet_toSet {n : ℕ} (Q : UnitDyadicCube n) :
    MeasurableSet Q.toSet := by
  have heq : Q.toSet =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Ico ((Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)))
            (((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))) := by
    ext x; simp [UnitDyadicCube.toSet, Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

/-- Every dyadic cube set is nonempty. -/
lemma UnitDyadicCube.toSet_nonempty {n : ℕ} (Q : UnitDyadicCube n) : Q.toSet.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))), fun i ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  simp only [le_refl, true_and]
  exact mul_lt_mul_of_pos_right (by linarith) h2pos

/-- The unique root cube `[0, 1)^n` at level `0`. -/
def UnitDyadicCube.root (n : ℕ) : UnitDyadicCube n where
  level := 0
  coord _ := ⟨0, by simp⟩

/-- The set of the root cube is `[0, 1)^n`. -/
@[simp]
lemma UnitDyadicCube.toSet_root (n : ℕ) : (UnitDyadicCube.root n).toSet = halfOpenUnitCube n := by
  ext x
  simp [UnitDyadicCube.toSet, UnitDyadicCube.root, halfOpenUnitCube, Ico]

/-- The unique level-`k` dyadic cube containing a point `x ∈ [0, 1)^n`. -/
noncomputable def UnitDyadicCube.ofPoint {n : ℕ} (k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfOpenUnitCube n) : UnitDyadicCube n where
  level := k
  coord i :=
    ⟨Nat.floor (x i * (2 : ℝ) ^ k), by
      have h0 : 0 ≤ x i := (hx i).1
      have h1 : x i < 1 := (hx i).2
      have hmul : x i * (2 : ℝ) ^ k < (2 : ℝ) ^ k := by
        simpa using mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      exact (Nat.floor_lt (mul_nonneg h0 (by positivity))).mpr (by exact_mod_cast hmul)⟩

/-- Any point `x ∈ [0, 1)^n` lies in `UnitDyadicCube.ofPoint k hx`. -/
lemma UnitDyadicCube.mem_ofPoint {n : ℕ} (k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfOpenUnitCube n) : x ∈ (UnitDyadicCube.ofPoint k hx).toSet := by
  intro i
  have h0 : 0 ≤ x i := (hx i).1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2inv : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [UnitDyadicCube.ofPoint, h2inv]
  dsimp only
  have hfl1 : (Nat.floor (x i * (2 : ℝ) ^ k) : ℝ) ≤ x i * (2 : ℝ) ^ k :=
    Nat.floor_le (mul_nonneg h0 h2pos.le)
  have hfl2 : x i * (2 : ℝ) ^ k < (Nat.floor (x i * (2 : ℝ) ^ k) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  exact ⟨(mul_inv_le_iff₀ h2pos).mpr hfl1, (lt_mul_inv_iff₀ h2pos).mpr hfl2⟩

/-- The unique ancestor of a dyadic cube `Q` at level `j ≤ Q.level`. -/
def UnitDyadicCube.ancestor {n : ℕ} (Q : UnitDyadicCube n) (j : ℕ) (hj : j ≤ Q.level) :
    UnitDyadicCube n where
  level := j
  coord i :=
    ⟨(Q.coord i : ℕ) / 2 ^ (Q.level - j), by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hlt := (Q.coord i).isLt
      rwa [← pow_add, Nat.add_sub_of_le hj]⟩

/-- The ancestor of a dyadic cube at its own level is itself. -/
@[simp]
lemma UnitDyadicCube.ancestor_self {n : ℕ} (Q : UnitDyadicCube n) :
    Q.ancestor Q.level le_rfl = Q := by
  refine UnitDyadicCube.ext_level_coord rfl fun i ↦ ?_
  simp [UnitDyadicCube.ancestor]

/-- Every dyadic cube is contained in its ancestor at any coarser level `j ≤ Q.level`. -/
lemma UnitDyadicCube.toSet_subset_ancestor {n : ℕ} (Q : UnitDyadicCube n) {j : ℕ}
    (hj : j ≤ Q.level) : Q.toSet ⊆ (Q.ancestor j hj).toSet := by
  intro x hx i
  have hQi := hx i
  set d := Q.level - j
  have hpow : (2 : ℝ) ^ (-(Q.level : ℤ)) * (2 : ℝ) ^ d = (2 : ℝ) ^ (-(j : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  have h2Q : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  have hdiv1R : (((Q.coord i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ (Q.coord i : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (Q.coord i : ℕ) (2 ^ d)
  have hdiv2 : (Q.coord i : ℕ) + 1 ≤ ((Q.coord i : ℕ) / 2 ^ d + 1) * 2 ^ d := by
    have hlt := Nat.lt_mul_div_succ (Q.coord i : ℕ) (by positivity : 0 < 2 ^ d)
    rw [mul_comm] at hlt
    exact Nat.succ_le_of_lt hlt
  have hdiv2R : ((Q.coord i : ℕ) + 1 : ℝ) ≤
      ((((Q.coord i : ℕ) / 2 ^ d : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast hdiv2
  simp only [UnitDyadicCube.ancestor]
  constructor
  · calc (((Q.coord i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℤ))
        = ((((Q.coord i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(Q.level : ℤ)) := by
            rw [← hpow]; ring
      _ ≤ (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) :=
          mul_le_mul_of_nonneg_right hdiv1R h2Q.le
      _ ≤ x i := hQi.1
  · calc x i < ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) := hQi.2
      _ ≤ ((((Q.coord i : ℕ) / 2 ^ d : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d *
            (2 : ℝ) ^ (-(Q.level : ℤ)) :=
          mul_le_mul_of_nonneg_right hdiv2R h2Q.le
      _ = (((Q.coord i : ℕ) / 2 ^ d : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
          push_cast; rw [← hpow]; ring

/-- Two dyadic cubes of the same level with nonempty intersection are equal. -/
lemma UnitDyadicCube.eq_of_level_eq_of_inter_nonempty {n : ℕ} {Q R : UnitDyadicCube n}
    (hl : Q.level = R.level) (hne : (Q.toSet ∩ R.toSet).Nonempty) : Q = R := by
  obtain ⟨x, hxQ, hxR⟩ := hne
  refine UnitDyadicCube.ext_level_coord hl fun i ↦ ?_
  have hQ := hxQ i
  have hR := hxR i
  have hpow : (2 : ℝ) ^ (-(R.level : ℤ)) = (2 : ℝ) ^ (-(Q.level : ℤ)) := by rw [hl]
  rw [hpow] at hR
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  have h1N : (Q.coord i : ℕ) < (R.coord i : ℕ) + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (hQ.1.trans_lt hR.2) h2pos.le
  have h2N : (R.coord i : ℕ) < (Q.coord i : ℕ) + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right (hR.1.trans_lt hQ.2) h2pos.le
  omega

/-- Dyadic nesting dichotomy: any two dyadic cubes are either disjoint or nested. -/
theorem UnitDyadicCube.dichotomy {n : ℕ} (Q R : UnitDyadicCube n) :
    Disjoint Q.toSet R.toSet ∨ Q.toSet ⊆ R.toSet ∨ R.toSet ⊆ Q.toSet := by
  by_cases hne : (Q.toSet ∩ R.toSet).Nonempty
  · rcases le_total Q.level R.level with hle | hle
    · right; right
      have hsub := R.toSet_subset_ancestor hle
      obtain ⟨x, hxQ, hxR⟩ := hne
      have heq : Q = R.ancestor Q.level hle :=
        UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl ⟨x, hxQ, hsub hxR⟩
      rw [heq]
      exact hsub
    · right; left
      have hsub := Q.toSet_subset_ancestor hle
      obtain ⟨x, hxQ, hxR⟩ := hne
      have heq : R = Q.ancestor R.level hle :=
        UnitDyadicCube.eq_of_level_eq_of_inter_nonempty rfl ⟨x, hxR, hsub hxQ⟩
      rw [heq]
      exact hsub
  · left
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- In positive dimension `n > 0`, inclusion `Q.toSet ⊆ R.toSet` forces `R.level ≤ Q.level`. -/
lemma UnitDyadicCube.level_le_of_toSet_subset {n : ℕ} (hn : 0 < n) {Q R : UnitDyadicCube n}
    (hsub : Q.toSet ⊆ R.toSet) : R.level ≤ Q.level := by
  by_contra hlt
  push Not at hlt
  let i0 : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ((Q.coord i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(Q.level : ℤ)))
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)))
  have h2Q : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  have hxQ : x ∈ Q.toSet := fun i ↦ by
    change (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) ≤
        ((Q.coord i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(Q.level : ℤ)) ∧
      ((Q.coord i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(Q.level : ℤ)) <
        ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))
    exact ⟨by nlinarith, by nlinarith⟩
  have hyQ : y ∈ Q.toSet := fun i ↦ by
    change (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) ≤
        (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) ∧
      (Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) <
        ((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))
    exact ⟨le_rfl, by nlinarith⟩
  have hdiff : x i0 - y i0 < (2 : ℝ) ^ (-(R.level : ℤ)) := by
    have hx := (hsub hxQ i0).2
    have hy := (hsub hyQ i0).1
    linarith
  have hdiff_eq : x i0 - y i0 = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) := by
    simp only [x, y]; ring
  have h2le : (2 : ℝ) ^ (-(R.level : ℤ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)) := by
    have hpow : (2 : ℝ) ^ (-(R.level : ℤ)) ≤ (2 : ℝ) ^ (-(Q.level : ℤ) - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num), zpow_one] at hpow
    linarith
  linarith

/-- The extended Euclidean diameter of a level-`k` dyadic cube is at most `√n * 2^{-k}`. -/
lemma UnitDyadicCube.ediam_toSet_le {n : ℕ} (Q : UnitDyadicCube n) :
    Metric.ediam Q.toSet ≤ ENNReal.ofReal (Real.sqrt n * (2 : ℝ) ^ (-(Q.level : ℤ))) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(Q.level : ℤ)) := by positivity
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) * ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ 2 := by
    calc ∑ i : Fin n, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin n, ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          have hxi := hx i
          have hyi := hy i
          have habs : |x i - y i| ≤ (2 : ℝ) ^ (-(Q.level : ℤ)) := by
            rw [abs_le]; constructor <;> linarith
          exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
      _ = (n : ℝ) * ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * (2 : ℝ) ^ (-(Q.level : ℤ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq h2pos.le]

/-- Every dyadic cube family `𝒰` in positive dimension `n > 0` admits a pairwise-disjoint
subfamily `ℳ ⊆ 𝒰` of inclusion-maximal cubes covering the same union with no greater weight, such
that every `R ∈ 𝒰` is contained in some `M ∈ ℳ` and no `R ∈ 𝒰` strictly contains any `M ∈ ℳ`. -/
theorem UnitDyadicCube.exists_pairwiseDisjoint_subcover {n : ℕ} (hn : 0 < n) (α : ℝ)
    (𝒰 : Set (UnitDyadicCube n)) :
    ∃ ℳ : Set (UnitDyadicCube n),
      ℳ ⊆ 𝒰 ∧
      (⋃ Q ∈ 𝒰, Q.toSet) ⊆ (⋃ Q ∈ ℳ, Q.toSet) ∧
      ℳ.Pairwise (fun Q R ↦ Disjoint Q.toSet R.toSet) ∧
      (∀ M ∈ ℳ, ∀ R ∈ 𝒰, M.toSet ⊆ R.toSet → R = M) ∧
      (∑' Q : ℳ, Q.val.weight α) ≤ ∑' Q : 𝒰, Q.val.weight α := by
  classical
  let ℳ : Set (UnitDyadicCube n) :=
    {Q ∈ 𝒰 | ∀ R ∈ 𝒰, Q.toSet ⊆ R.toSet → R = Q}
  refine ⟨ℳ, fun _ h ↦ h.1, ?_, ?_, fun _ hM ↦ hM.2, ?_⟩
  · intro x hx
    obtain ⟨Q₀, hQ₀, hxQ₀⟩ := mem_iUnion₂.mp hx
    let S : Set ℕ := {k : ℕ | ∃ R ∈ 𝒰, R.level = k ∧ Q₀.toSet ⊆ R.toSet}
    have hS : S.Nonempty := ⟨Q₀.level, Q₀, hQ₀, rfl, Subset.rfl⟩
    obtain ⟨M, hM𝒰, hMl, hQ₀M⟩ := Nat.find_spec hS
    have hM_max : M ∈ ℳ := by
      refine ⟨hM𝒰, fun R hR hMR ↦ ?_⟩
      have hRl_le : R.level ≤ M.level := UnitDyadicCube.level_le_of_toSet_subset hn hMR
      have hM_le_R : M.level ≤ R.level := by
        rw [hMl]
        exact Nat.find_min' hS ⟨R, hR, rfl, hQ₀M.trans hMR⟩
      exact UnitDyadicCube.eq_of_level_eq_of_inter_nonempty (le_antisymm hRl_le hM_le_R) <| by
        obtain ⟨y, hyM⟩ := M.toSet_nonempty
        exact ⟨y, hMR hyM, hyM⟩
    exact mem_iUnion₂.mpr ⟨M, hM_max, hQ₀M hxQ₀⟩
  · intro Q hQ R hR hQR
    rcases UnitDyadicCube.dichotomy Q R with hdisj | hsub | hsub
    · exact hdisj
    · exact absurd (hQ.2 R hR.1 hsub).symm hQR
    · exact absurd (hR.2 Q hQ.1 hsub) hQR
  · let ι : ℳ → 𝒰 := fun Q ↦ ⟨Q.val, Q.property.1⟩
    have hι : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val (p := (· ∈ 𝒰))) h)
    exact tsum_comp_le_tsum_of_injective hι (fun Q : 𝒰 ↦ Q.val.weight α)

/-- The `α`-dimensional dyadic net content of a subset `A ⊆ EuclideanSpace ℝ (Fin n)` inside
`[0, 1)^n`, defined as the infimum of `∑' Q ∈ 𝒰, (2^{-Q.level})^α` over covers `𝒰` by dyadic
subcubes of `[0, 1)^n`. -/
noncomputable def dyadicUnitContent (n : ℕ) (α : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (𝒰 : Set (UnitDyadicCube n)) (_ : A ⊆ ⋃ Q ∈ 𝒰, Q.toSet), ∑' Q : 𝒰, Q.val.weight α

/-- Definitional unfolding of `MeasureTheory.dyadicUnitContent`. -/
lemma dyadicUnitContent_def (n : ℕ) (α : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    dyadicUnitContent n α A =
      ⨅ (𝒰 : Set (UnitDyadicCube n)) (_ : A ⊆ ⋃ Q ∈ 𝒰, Q.toSet), ∑' Q : 𝒰, Q.val.weight α :=
  rfl

/-- `MeasureTheory.dyadicUnitContent` is monotone in the set. -/
theorem dyadicUnitContent_mono {n : ℕ} {α : ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) : dyadicUnitContent n α A ≤ dyadicUnitContent n α B :=
  le_iInf₂ fun 𝒰 h𝒰 ↦ iInf₂_le 𝒰 (hAB.trans h𝒰)

/-- The empty set has zero dyadic net content. -/
@[simp]
theorem dyadicUnitContent_empty (n : ℕ) (α : ℝ) : dyadicUnitContent n α ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  have hcov : (∅ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ Q ∈ (∅ : Set (UnitDyadicCube n)), Q.toSet := empty_subset _
  refine (iInf₂_le (∅ : Set (UnitDyadicCube n)) hcov).trans ?_
  simp

/-- Every subset of `[0, 1)^n` has dyadic net content at most `1`. -/
theorem dyadicUnitContent_le_one {n : ℕ} (α : ℝ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ halfOpenUnitCube n) : dyadicUnitContent n α A ≤ 1 := by
  have hcov : A ⊆ ⋃ Q ∈ ({UnitDyadicCube.root n} : Set (UnitDyadicCube n)), Q.toSet := by
    simpa using hA
  refine (iInf₂_le ({UnitDyadicCube.root n} : Set (UnitDyadicCube n)) hcov).trans ?_
  have hsum : ∑' Q : ({UnitDyadicCube.root n} : Set (UnitDyadicCube n)), Q.val.weight α =
      (UnitDyadicCube.root n).weight α := by
    rw [tsum_fintype]; simp
  rw [hsum, UnitDyadicCube.weight_eq_one_of_level_zero α rfl]

/-- In positive dimension `n > 0` with `0 ≤ α`, vanishing dyadic net content implies vanishing
`α`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_eq_zero_of_dyadicUnitContent_eq_zero {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 ≤ α) {A : Set (EuclideanSpace ℝ (Fin n))} (h0 : dyadicUnitContent n α A = 0) :
    μH[α] A = 0 := by
  classical
  by_cases hα0 : α = 0
  · subst hα0
    by_contra hne
    have hAne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with rfl | hne'
      · exact (hne (by simp)).elim
      · exact hne'
    have h1 : (1 : ℝ≥0∞) ≤ dyadicUnitContent n 0 A := by
      refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
      obtain ⟨x, hxA⟩ := hAne
      obtain ⟨Q, hQ, _⟩ := mem_iUnion₂.mp (h𝒰 hxA)
      calc (1 : ℝ≥0∞) = Q.weight 0 := by simp [UnitDyadicCube.weight]
        _ ≤ ∑' R : 𝒰, R.val.weight 0 := le_tsum (fun R : 𝒰 ↦ R.val.weight 0) ⟨Q, hQ⟩
    rw [h0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ?_
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_ne_top : ENNReal.ofReal (Real.sqrt n) ^ α ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hδ1_pos : (0 : ℝ≥0∞) < (r / ENNReal.ofReal (Real.sqrt n)) ^ α := by
    by_cases hr_top : r = ⊤
    · rw [hr_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.top_rpow_of_pos hα_pos]
      exact ENNReal.zero_lt_top
    · refine ENNReal.rpow_pos ?_
        (ENNReal.div_ne_top hr_top (ENNReal.ofReal_pos.mpr hsqrt_pos).ne')
      exact ENNReal.div_pos hr.ne' ENNReal.ofReal_ne_top
  have hδ2_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt n) ^ α) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hsqrt_ne_top
  have hlt : dyadicUnitContent n α A <
      min ((r / ENNReal.ofReal (Real.sqrt n)) ^ α)
          ((ε : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt n) ^ α)) := by
    rw [h0]; exact lt_min hδ1_pos hδ2_pos
  rw [dyadicUnitContent, iInf_lt_iff] at hlt
  obtain ⟨𝒰, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨h𝒰cov, h𝒰sum⟩ := hlt
  have h𝒰sum1 : ∑' Q : 𝒰, Q.val.weight α < (r / ENNReal.ofReal (Real.sqrt n)) ^ α :=
    lt_of_lt_of_le h𝒰sum (min_le_left _ _)
  have h𝒰sum2 : ∑' Q : 𝒰, Q.val.weight α < (ε : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt n) ^ α) :=
    lt_of_lt_of_le h𝒰sum (min_le_right _ _)
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat 𝒰
  let t' : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    if h : ∃ Q : 𝒰, emb Q = k then (Classical.choose h).val.toSet else ∅
  have ht'_cov : A ⊆ ⋃ k : ℕ, t' k := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (h𝒰cov hx)
    refine mem_iUnion.mpr ⟨emb ⟨Q, hQ⟩, ?_⟩
    have hex : ∃ R : 𝒰, emb R = emb ⟨Q, hQ⟩ := ⟨⟨Q, hQ⟩, rfl⟩
    simp only [t', dite_eq_left hex]
    have heq : Classical.choose hex = ⟨Q, hQ⟩ := hemb (Classical.choose_spec hex)
    rw [heq]
    exact hxQ
  have hdiam_Q : ∀ Q : 𝒰, Metric.ediam Q.val.toSet ≤ r := by
    intro Q
    have hw_lt : Q.val.weight α < (r / ENNReal.ofReal (Real.sqrt n)) ^ α :=
      lt_of_le_of_lt (le_tsum (fun R : 𝒰 ↦ R.val.weight α) Q) h𝒰sum1
    have hside_le : ENNReal.ofReal ((2 : ℝ) ^ (-(Q.val.level : ℤ))) ≤
        r / ENNReal.ofReal (Real.sqrt n) := by
      by_contra hgt
      push Not at hgt
      exact hw_lt.not_ge (ENNReal.rpow_le_rpow hgt.le hα)
    calc Metric.ediam Q.val.toSet
        ≤ ENNReal.ofReal (Real.sqrt n * (2 : ℝ) ^ (-(Q.val.level : ℤ))) := Q.val.ediam_toSet_le
      _ = ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal ((2 : ℝ) ^ (-(Q.val.level : ℤ))) :=
          ENNReal.ofReal_mul hsqrt_pos.le
      _ ≤ ENNReal.ofReal (Real.sqrt n) * (r / ENNReal.ofReal (Real.sqrt n)) :=
          mul_le_mul_right hside_le _
      _ = r := ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hsqrt_pos).ne' ENNReal.ofReal_ne_top
  have ht'_diam : ∀ k : ℕ, Metric.ediam (t' k) ≤ r := by
    intro k
    dsimp only [t']
    split_ifs with h
    · exact hdiam_Q (Classical.choose h)
    · simp
  refine iInf₂_le_of_le t' ht'_cov (iInf_le_of_le ht'_diam ?_)
  let g : ℕ → ℝ≥0∞ := fun k ↦
    if h : ∃ Q : 𝒰, emb Q = k then
      ENNReal.ofReal (Real.sqrt n) ^ α * (Classical.choose h).val.weight α
    else 0
  have hterm : ∀ k : ℕ, (⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ α) ≤ g k := by
    intro k
    dsimp only [t', g]
    split_ifs with h
    · refine iSup_le fun _ ↦ ?_
      calc Metric.ediam (Classical.choose h).val.toSet ^ α
          ≤ ENNReal.ofReal (Real.sqrt n * (2 : ℝ) ^ (-((Classical.choose h).val.level : ℤ))) ^ α :=
            ENNReal.rpow_le_rpow (Classical.choose h).val.ediam_toSet_le hα
        _ = (ENNReal.ofReal (Real.sqrt n) *
              ENNReal.ofReal ((2 : ℝ) ^ (-((Classical.choose h).val.level : ℤ)))) ^ α := by
            rw [ENNReal.ofReal_mul hsqrt_pos.le]
        _ = ENNReal.ofReal (Real.sqrt n) ^ α * (Classical.choose h).val.weight α :=
            ENNReal.mul_rpow_of_nonneg _ _ hα
    · simp
  have htsum_eq : ∑' k : ℕ, g k =
      ∑' Q : 𝒰, ENNReal.ofReal (Real.sqrt n) ^ α * Q.val.weight α := by
    have hsupp : Function.support g ⊆ range emb := by
      intro k hk
      rw [Function.mem_support] at hk
      by_contra hnot
      exact hk (by dsimp only [g]; exact dite_eq_right (fun h ↦ hnot h))
    rw [← Function.Injective.tsum_eq hemb hsupp]
    refine tsum_congr fun Q ↦ ?_
    have hex : ∃ R : 𝒰, emb R = emb Q := ⟨Q, rfl⟩
    have heq : Classical.choose hex = Q := hemb (Classical.choose_spec hex)
    dsimp only [g]
    rw [dite_eq_left hex, heq]
  calc ∑' k : ℕ, ⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ α
      ≤ ∑' k : ℕ, g k := tsum_le_tsum hterm
    _ = ∑' Q : 𝒰, ENNReal.ofReal (Real.sqrt n) ^ α * Q.val.weight α := htsum_eq
    _ = ENNReal.ofReal (Real.sqrt n) ^ α * ∑' Q : 𝒰, Q.val.weight α := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.sqrt n) ^ α * ((ε : ℝ≥0∞) / ENNReal.ofReal (Real.sqrt n) ^ α) :=
        mul_le_mul_right h𝒰sum2.le _
    _ = (ε : ℝ≥0∞) :=
        ENNReal.mul_div_cancel (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hsqrt_pos)
          ENNReal.ofReal_ne_top).ne' hsqrt_ne_top

/-- In positive dimension `n > 0` with `0 ≤ α`, positive `α`-dimensional Hausdorff measure implies
positive dyadic net content. -/
theorem dyadicUnitContent_pos_of_hausdorffMeasure_pos {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 0 ≤ α) {A : Set (EuclideanSpace ℝ (Fin n))} (hH : 0 < μH[α] A) :
    0 < dyadicUnitContent n α A := by
  by_contra h0
  push Not at h0
  exact hH.ne' (hausdorffMeasure_eq_zero_of_dyadicUnitContent_eq_zero hn hα (le_bot_iff.mp h0))

private lemma tsum_finset_sum_ennreal {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    ∑' i : ι, ∑ k ∈ s, f k i = ∑ k ∈ s, ∑' i : ι, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-- **Increasing-sets continuity of dyadic net content** (Davies–Howroyd):
for any monotone sequence `A : ℕ → Set (EuclideanSpace ℝ (Fin n))` of subsets of
`[0, 1)^n` (`n > 0`),
`dyadicUnitContent n α (⋃ k, A k) = ⨆ k, dyadicUnitContent n α (A k)`. -/
theorem dyadicUnitContent_iUnion_of_monotone {n : ℕ} (hn : 0 < n) {α : ℝ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hmono : Monotone A)
    (hsub : ∀ k, A k ⊆ halfOpenUnitCube n) :
    dyadicUnitContent n α (⋃ k, A k) = ⨆ k, dyadicUnitContent n α (A k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ dyadicUnitContent_mono (subset_iUnion A k))
  set L : ℝ≥0∞ := ⨆ k, dyadicUnitContent n α (A k)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpick : ∀ k : ℕ, ∃ 𝒰 : Set (UnitDyadicCube n),
      A k ⊆ ⋃ Q ∈ 𝒰, Q.toSet ∧
      𝒰.Pairwise (fun Q R ↦ Disjoint Q.toSet R.toSet) ∧
      (∑' Q : 𝒰, Q.val.weight α) ≤
        dyadicUnitContent n α (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
    intro k
    have hη_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hlt : dyadicUnitContent n α (A k) <
        dyadicUnitContent n α (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
      ENNReal.lt_add_right
        ((dyadicUnitContent_le_one α (hsub k)).trans_lt ENNReal.one_lt_top).ne hη_pos.ne'
    rw [dyadicUnitContent, iInf_lt_iff] at hlt
    obtain ⟨𝒰₀, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hcov₀, hsum₀⟩ := hlt
    obtain ⟨ℳ₀, _, hℳcov, hℳdisj, _, hℳle⟩ :=
      UnitDyadicCube.exists_pairwiseDisjoint_subcover hn α 𝒰₀
    exact ⟨ℳ₀, hcov₀.trans hℳcov, hℳdisj, hℳle.trans hsum₀.le⟩
  choose 𝒰 h𝒰cov h𝒰disj h𝒰sum using hpick
  obtain ⟨ℳ, hℳsub, hℳcov, hℳdisj, hℳmax, _⟩ :=
    UnitDyadicCube.exists_pairwiseDisjoint_subcover hn α (⋃ k, 𝒰 k)
  have hcov_all : (⋃ k, A k) ⊆ ⋃ Q ∈ ℳ, Q.toSet := by
    refine (iUnion_subset fun k ↦ (h𝒰cov k).trans ?_).trans hℳcov
    exact biUnion_subset_biUnion_left (subset_iUnion 𝒰 k)
  refine (iInf₂_le ℳ hcov_all).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hQ_ex : ∀ Q : ℳ, ∃ k : ℕ, Q.val ∈ 𝒰 k := fun Q ↦ mem_iUnion.mp (hℳsub Q.property)
  let idx : ℳ → ℕ := fun Q ↦ Nat.find (hQ_ex Q)
  have hidx_mem : ∀ Q : ℳ, Q.val ∈ 𝒰 (idx Q) := fun Q ↦ Nat.find_spec (hQ_ex Q)
  let N : ℕ := F.sup idx
  have hidx_le : ∀ Q ∈ F, idx Q ≤ N := fun Q hQ ↦ Finset.le_sup hQ
  let Fk : ℕ → Finset ℳ := fun k ↦ F.filter fun Q ↦ idx Q = k
  have hF_part : ∑ Q ∈ F, Q.val.weight α =
      ∑ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, Q.val.weight α := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range (N + 1))
      (fun Q hQ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le Q hQ)))]
  have hR_sub_Q : ∀ (Q : ℳ) (R : UnitDyadicCube n), R ∈ 𝒰 N →
      (R.toSet ∩ Q.val.toSet).Nonempty → R.toSet ⊆ Q.val.toSet := by
    intro Q R hRN hne
    rcases UnitDyadicCube.dichotomy R Q.val with hdisj | hRQ | hQR
    · exact ((Set.disjoint_iff_inter_eq_empty.mp hdisj ▸ hne).elim fun _ h ↦ h).elim
    · exact hRQ
    · have hEq : R = Q.val := hℳmax Q.val Q.property R (mem_iUnion.mpr ⟨N, hRN⟩) hQR
      rw [hEq]
  let subN : ℳ → Set (UnitDyadicCube n) := fun Q ↦ {R ∈ 𝒰 N | R.toSet ⊆ Q.val.toSet}
  have hFk_bound : ∀ k ∈ Finset.range (N + 1),
      ∑ Q ∈ Fk k, Q.val.weight α ≤
        (∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let Fk_set : Set (UnitDyadicCube n) := Subtype.val '' (Fk k : Set ℳ)
    let keep : Set (UnitDyadicCube n) := 𝒰 k \ Fk_set
    let repl : Set (UnitDyadicCube n) := ⋃ Q ∈ Fk k, subN Q
    have hFk_sub_Uk : Fk_set ⊆ 𝒰 k := by
      rintro _ ⟨Q, hQ, rfl⟩
      have hidx_eq : idx Q = k := (Finset.mem_filter.mp hQ).2
      simpa [hidx_eq] using hidx_mem Q
    have hcov_k : A k ⊆ ⋃ R ∈ (keep ∪ repl), R.toSet := by
      intro x hxAk
      obtain ⟨Q₀, hQ₀k, hxQ₀⟩ := mem_iUnion₂.mp (h𝒰cov k hxAk)
      by_cases hQ₀F : Q₀ ∈ Fk_set
      · obtain ⟨Q, hQFk, rfl⟩ := hQ₀F
        obtain ⟨R, hRN, hxR⟩ := mem_iUnion₂.mp (h𝒰cov N (hmono hkN hxAk))
        have hRQ : R.toSet ⊆ Q.val.toSet := hR_sub_Q Q R hRN ⟨x, hxR, hxQ₀⟩
        exact mem_iUnion₂.mpr ⟨R, Or.inr (mem_iUnion₂.mpr ⟨Q, hQFk, hRN, hRQ⟩), hxR⟩
      · exact mem_iUnion₂.mpr ⟨Q₀, Or.inl ⟨hQ₀k, hQ₀F⟩, hxQ₀⟩
    have hcontent_le : dyadicUnitContent n α (A k) ≤
        ∑' R : (keep ∪ repl : Set (UnitDyadicCube n)), R.val.weight α :=
      iInf₂_le (keep ∪ repl) hcov_k
    have hrepl_le : (∑' R : repl, R.val.weight α) ≤ ∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α := by
      have h1 : ∑' R : repl, R.val.weight α =
          ∑' R : UnitDyadicCube n, if R ∈ repl then R.weight α else 0 := by
        rw [tsum_subtype (s := repl) (f := fun R ↦ R.weight α)]
        refine tsum_congr fun R ↦ by by_cases h : R ∈ repl <;> simp [h]
      have h2 : ∀ Q : ℳ, ∑' R : subN Q, R.val.weight α =
          ∑' R : UnitDyadicCube n, if R ∈ subN Q then R.weight α else 0 := fun Q ↦ by
        rw [tsum_subtype (s := subN Q) (f := fun R ↦ R.weight α)]
        refine tsum_congr fun R ↦ by by_cases h : R ∈ subN Q <;> simp [h]
      simp_rw [h1, h2]
      rw [← tsum_finset_sum_ennreal]
      refine tsum_le_tsum fun R ↦ ?_
      by_cases hR : R ∈ repl
      · simp only [hR, ↓reduceIte]
        obtain ⟨Q, hQFk, hRQ⟩ := mem_iUnion₂.mp hR
        calc R.weight α = (if R ∈ subN Q then R.weight α else 0) := by simp [hRQ]
          _ ≤ ∑ Q' ∈ Fk k, if R ∈ subN Q' then R.weight α else 0 :=
              Finset.single_le_sum (f := fun Q' ↦ if R ∈ subN Q' then R.weight α else 0)
                (fun _ _ ↦ zero_le) hQFk
      · simp [hR]
    have hunion_le : (∑' R : (keep ∪ repl : Set (UnitDyadicCube n)), R.val.weight α) ≤
        (∑' R : keep, R.val.weight α) + ∑' R : repl, R.val.weight α := by
      have h1 : ∀ S : Set (UnitDyadicCube n),
          ∑' R : S, R.val.weight α = ∑' R : UnitDyadicCube n, if R ∈ S then R.weight α else 0 :=
        fun S ↦ by
          rw [tsum_subtype (s := S) (f := fun R ↦ R.weight α)]
          refine tsum_congr fun R ↦ by by_cases h : R ∈ S <;> simp [h]
      rw [h1, h1, h1, ← tsum_add]
      refine tsum_le_tsum fun R ↦ ?_
      by_cases h1 : R ∈ keep <;> by_cases h2 : R ∈ repl <;> simp [h1, h2]
    have hsplit_Uk : (∑' R : 𝒰 k, R.val.weight α) =
        (∑ Q ∈ Fk k, Q.val.weight α) + ∑' R : keep, R.val.weight α := by
      have h1 : ∑' R : 𝒰 k, R.val.weight α =
          ∑' R : UnitDyadicCube n, if R ∈ 𝒰 k then R.weight α else 0 := by
        rw [tsum_subtype (s := 𝒰 k) (f := fun R ↦ R.weight α)]
        refine tsum_congr fun R ↦ by by_cases h : R ∈ 𝒰 k <;> simp [h]
      have h2 : ∑' R : keep, R.val.weight α =
          ∑' R : UnitDyadicCube n, if R ∈ keep then R.weight α else 0 := by
        rw [tsum_subtype (s := keep) (f := fun R ↦ R.weight α)]
        refine tsum_congr fun R ↦ by by_cases h : R ∈ keep <;> simp [h]
      have h3 : ∑ Q ∈ Fk k, Q.val.weight α =
          ∑' R : UnitDyadicCube n, if R ∈ Fk_set then R.weight α else 0 := by
        have hfin_eq : ∑ Q ∈ Fk k, Q.val.weight α =
            ∑ R ∈ (Fk k).image Subtype.val, R.weight α :=
          (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
        have htsum_fin : ∑' R : UnitDyadicCube n, (if R ∈ Fk_set then R.weight α else 0) =
            ∑ R ∈ (Fk k).image Subtype.val, if R ∈ Fk_set then R.weight α else 0 := by
          refine tsum_eq_sum fun R hR ↦ ?_
          have hR' : R ∉ Fk_set := by simpa [Fk_set] using hR
          simp [hR']
        rw [hfin_eq, htsum_fin]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hR' : R ∈ Fk_set := by simpa [Fk_set] using hR
        simp [hR']
      rw [h1, h2, h3, ← tsum_add]
      refine tsum_congr fun R ↦ ?_
      by_cases hR : R ∈ Fk_set
      · simp [hFk_sub_Uk hR, keep, hR]
      · by_cases hRU : R ∈ 𝒰 k <;> simp [keep, hR, hRU]
    have hkeep_fin : ∑' R : keep, R.val.weight α ≠ ⊤ := by
      have hle : ∑' R : keep, R.val.weight α ≤ ∑' R : 𝒰 k, R.val.weight α := by
        rw [hsplit_Uk]; exact le_add_self
      have hUk_fin : ∑' R : 𝒰 k, R.val.weight α < ⊤ :=
        (h𝒰sum k).trans_lt (ENNReal.add_lt_top.mpr
          ⟨(dyadicUnitContent_le_one α (hsub k)).trans_lt ENNReal.one_lt_top,
            ENNReal.mul_lt_top ENNReal.coe_lt_top
              (ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr two_ne_zero).lt_top)⟩)
      exact (hle.trans_lt hUk_fin).ne
    have hcomb : (∑ Q ∈ Fk k, Q.val.weight α) + ∑' R : keep, R.val.weight α ≤
        ((∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) +
          ∑' R : keep, R.val.weight α := by
      calc (∑ Q ∈ Fk k, Q.val.weight α) + ∑' R : keep, R.val.weight α
          = ∑' R : 𝒰 k, R.val.weight α := hsplit_Uk.symm
        _ ≤ dyadicUnitContent n α (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := h𝒰sum k
        _ ≤ ((∑' R : keep, R.val.weight α) + ∑' R : repl, R.val.weight α) +
              (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
            add_le_add_left (hcontent_le.trans hunion_le) _
        _ ≤ ((∑' R : keep, R.val.weight α) + ∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α) +
              (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
            add_le_add_left (add_le_add_right hrepl_le _) _
        _ = ((∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α) +
              (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) + ∑' R : keep, R.val.weight α := by
            ac_rfl
    exact (ENNReal.add_le_add_iff_right hkeep_fin).mp hcomb
  have hsubN_disj : ∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ → Disjoint (subN Q₁) (subN Q₂) := by
    intro Q₁ _ Q₂ _ hne
    rw [Set.disjoint_left]
    intro R hR₁ hR₂
    have hdisj : Disjoint Q₁.val.toSet Q₂.val.toSet :=
      hℳdisj Q₁.property Q₂.property (fun h ↦ hne (Subtype.ext h))
    obtain ⟨x, hxR⟩ := R.toSet_nonempty
    exact Set.disjoint_left.mp hdisj (hR₁.2 hxR) (hR₂.2 hxR)
  have hsubN_sum : ∑ Q ∈ F, ∑' R : subN Q, R.val.weight α ≤ ∑' R : 𝒰 N, R.val.weight α := by
    have h1 : ∀ Q : ℳ, ∑' R : subN Q, R.val.weight α =
        ∑' R : UnitDyadicCube n, if R ∈ subN Q then R.weight α else 0 := fun Q ↦ by
      rw [tsum_subtype (s := subN Q) (f := fun R ↦ R.weight α)]
      refine tsum_congr fun R ↦ by by_cases h : R ∈ subN Q <;> simp [h]
    have h2 : ∑' R : 𝒰 N, R.val.weight α =
        ∑' R : UnitDyadicCube n, if R ∈ 𝒰 N then R.weight α else 0 := by
      rw [tsum_subtype (s := 𝒰 N) (f := fun R ↦ R.weight α)]
      refine tsum_congr fun R ↦ by by_cases h : R ∈ 𝒰 N <;> simp [h]
    simp_rw [h1, h2]
    rw [← tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun R ↦ ?_
    by_cases hex : ∃ Q ∈ F, R ∈ subN Q
    · obtain ⟨Q₀, hQ₀F, hRQ₀⟩ := hex
      have huniq : ∀ Q ∈ F, Q ≠ Q₀ → R ∉ subN Q := fun Q hQF hne hRQ ↦
        Set.disjoint_left.mp (hsubN_disj Q hQF Q₀ hQ₀F hne) hRQ hRQ₀
      have hsum_eq : (∑ Q ∈ F, if R ∈ subN Q then R.weight α else 0) = R.weight α := by
        rw [Finset.sum_eq_single Q₀]
        · simp [hRQ₀]
        · intro Q hQF hne; simp [huniq Q hQF hne]
        · intro hnot; exact (hnot hQ₀F).elim
      rw [hsum_eq]
      simp [hRQ₀.1]
    · push Not at hex
      have hsum0 : (∑ Q ∈ F, if R ∈ subN Q then R.weight α else 0) = 0 :=
        Finset.sum_eq_zero fun Q hQF ↦ by simp [hex Q hQF]
      rw [hsum0]
      exact zero_le
  have hgeom : ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
      (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2) ≤ (ε : ℝ≥0∞) := by
    have hpow : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ 1 := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        exact ENNReal.inv_le_one.mpr (by norm_num)
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hhalf : ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) =
            ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
        rwa [hhalf]
    have hsum_le : ∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
        ((2 : ℝ≥0∞)⁻¹) ^ (N + 2) ≤ 1 := hpow (N + 1)
    calc ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
          (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)
        = (ε : ℝ≥0∞) * (∑ k ∈ Finset.range (N + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
            ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) := by
          rw [← Finset.mul_sum, ← mul_add]
      _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul_right hsum_le _
      _ = (ε : ℝ≥0∞) := mul_one _
  have hpart_subN : ∑ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α =
      ∑ Q ∈ F, ∑' R : subN Q, R.val.weight α :=
    Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range (N + 1))
      (fun Q hQ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le Q hQ)))
      (fun Q ↦ ∑' R : subN Q, R.val.weight α)
  calc ∑ Q ∈ F, Q.val.weight α
      = ∑ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, Q.val.weight α := hF_part
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ((∑ Q ∈ Fk k, ∑' R : subN Q, R.val.weight α) +
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) := Finset.sum_le_sum hFk_bound
    _ = (∑ Q ∈ F, ∑' R : subN Q, R.val.weight α) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
        rw [Finset.sum_add_distrib, hpart_subN]
    _ ≤ (∑' R : 𝒰 N, R.val.weight α) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
        add_le_add_left hsubN_sum _
    _ ≤ (dyadicUnitContent n α (A N) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
        add_le_add_left (h𝒰sum N) _
    _ = dyadicUnitContent n α (A N) +
          (∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) := by ac_rfl
    _ ≤ L + (ε : ℝ≥0∞) := add_le_add (le_iSup (fun k ↦ dyadicUnitContent n α (A k)) N) hgeom

/-- Finite subadditivity of dyadic net content. -/
lemma dyadicUnitContent_union_le {n : ℕ} {α : ℝ}
    (A B : Set (EuclideanSpace ℝ (Fin n))) :
    dyadicUnitContent n α (A ∪ B) ≤ dyadicUnitContent n α A + dyadicUnitContent n α B := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hAtop : dyadicUnitContent n α A = ⊤
  · rw [hAtop, top_add, top_add]; exact le_top
  by_cases hBtop : dyadicUnitContent n α B = ⊤
  · rw [hBtop, add_top, top_add]; exact le_top
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have hltA : dyadicUnitContent n α A < dyadicUnitContent n α A + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hAtop hε2.ne'
  have hltB : dyadicUnitContent n α B < dyadicUnitContent n α B + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hBtop hε2.ne'
  rw [dyadicUnitContent_def, iInf_lt_iff] at hltA hltB
  obtain ⟨𝒰A, hltA⟩ := hltA; rw [iInf_lt_iff] at hltA; obtain ⟨hcovA, hsumA⟩ := hltA
  obtain ⟨𝒰B, hltB⟩ := hltB; rw [iInf_lt_iff] at hltB; obtain ⟨hcovB, hsumB⟩ := hltB
  have hcovAB : A ∪ B ⊆ ⋃ Q ∈ (𝒰A ∪ 𝒰B), Q.toSet := by
    rintro y (hyA | hyB)
    · obtain ⟨Q, hQ, hyQ⟩ := mem_iUnion₂.mp (hcovA hyA)
      exact mem_iUnion₂.mpr ⟨Q, Or.inl hQ, hyQ⟩
    · obtain ⟨Q, hQ, hyQ⟩ := mem_iUnion₂.mp (hcovB hyB)
      exact mem_iUnion₂.mpr ⟨Q, Or.inr hQ, hyQ⟩
  refine (iInf₂_le (𝒰A ∪ 𝒰B) hcovAB).trans ?_
  have htsum_u : ∑' Q : (𝒰A ∪ 𝒰B : Set (UnitDyadicCube n)), Q.val.weight α ≤
      (∑' Q : 𝒰A, Q.val.weight α) + ∑' Q : 𝒰B, Q.val.weight α := by
    have h1 : ∀ S : Set (UnitDyadicCube n),
        ∑' R : S, R.val.weight α = ∑' R : UnitDyadicCube n, if R ∈ S then R.weight α else 0 :=
      fun S ↦ by
        rw [tsum_subtype (s := S) (f := fun R ↦ R.weight α)]
        refine tsum_congr fun R ↦ by by_cases h : R ∈ S <;> simp [h]
    rw [h1, h1, h1, ← tsum_add]
    refine tsum_le_tsum fun R ↦ ?_
    by_cases hA : R ∈ 𝒰A <;> by_cases hB : R ∈ 𝒰B
    · simp only [mem_union, hA, hB, or_self, ↓reduceIte]; exact le_self_add
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  calc ∑' Q : (𝒰A ∪ 𝒰B : Set (UnitDyadicCube n)), Q.val.weight α
      ≤ (∑' Q : 𝒰A, Q.val.weight α) + ∑' Q : 𝒰B, Q.val.weight α := htsum_u
    _ ≤ (dyadicUnitContent n α A + (ε : ℝ≥0∞) / 2) +
          (dyadicUnitContent n α B + (ε : ℝ≥0∞) / 2) := add_le_add hsumA.le hsumB.le
    _ = dyadicUnitContent n α A + dyadicUnitContent n α B +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
    _ = dyadicUnitContent n α A + dyadicUnitContent n α B + (ε : ℝ≥0∞) := by
        rw [ENNReal.add_halves]

/-- Any open ball of radius `r < 2 * 2^{-k}` meets at most `5^n` level-`k` dyadic cubes in
`[0, 1)^n`. -/
lemma UnitDyadicCube.card_level_inter_ball_le {n k : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r < 2 * (2 : ℝ) ^ (-(k : ℤ)))
    [DecidablePred fun c : Fin n → Fin (2 ^ k) ↦
      (Metric.ball x r ∩ (UnitDyadicCube.mk k c).toSet).Nonempty] :
    (Finset.univ.filter fun c : Fin n → Fin (2 ^ k) ↦
      (Metric.ball x r ∩ (UnitDyadicCube.mk k c).toSet).Nonempty).card ≤ 5 ^ n := by
  set ℱ : Finset (Fin n → Fin (2 ^ k)) :=
    Finset.univ.filter fun c ↦ (Metric.ball x r ∩ (UnitDyadicCube.mk k c).toSet).Nonempty
  let step : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hstep_pos : 0 < step := by positivity
  let low : Fin n → ℤ := fun i ↦ ⌊(x i - r) / step⌋
  have hcoord : ∀ c ∈ ℱ, ∀ i : Fin n, low i ≤ (c i : ℤ) ∧ (c i : ℤ) < low i + 5 := by
    intro c hc i
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨y, hyB, hyc⟩ := hc
    have hdist : |y i - x i| < r := by
      have h1 : |y i - x i| ≤ dist y x := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
      exact h1.trans_lt (Metric.mem_ball.mp hyB)
    have hy_lo : x i - r < y i := by linarith [(abs_lt.mp hdist).1]
    have hy_hi : y i < x i + r := by linarith [(abs_lt.mp hdist).2]
    have h1 : (x i - r) / step < ((c i : ℕ) + 1 : ℝ) :=
      (div_lt_iff₀ hstep_pos).mpr (hy_lo.trans (hyc i).2)
    have h2 : (c i : ℝ) < (x i + r) / step :=
      (lt_div_iff₀ hstep_pos).mpr ((hyc i).1.trans_lt hy_hi)
    have hfl1 : (low i : ℝ) ≤ (x i - r) / step := Int.floor_le _
    have hfl2 : (x i - r) / step < (low i : ℝ) + 1 := Int.lt_floor_add_one _
    have h2r_div : 2 * r / step < 4 := (div_lt_iff₀ hstep_pos).mpr (by linarith)
    have hlow_lt : (low i : ℤ) < (c i : ℤ) + 1 := by
      have : ((low i : ℤ) : ℝ) < (((c i : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; exact hfl1.trans_lt h1
      exact_mod_cast this
    have hhi_lt : (c i : ℤ) < low i + 5 := by
      have hsplit : (x i + r) / step = (x i - r) / step + 2 * r / step := by ring
      have : ((c i : ℤ) : ℝ) < ((low i + 5 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨by omega, hhi_lt⟩
  let φ : ℱ → (Fin n → Fin 5) := fun c i ↦
    ⟨((c.val i : ℤ) - low i).toNat, by have h := hcoord c.val c.property i; omega⟩
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hEq
    refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
    have hi := congrArg (fun f : Fin n → Fin 5 ↦ (f i : ℕ)) hEq
    dsimp only [φ] at hi
    have h1 := hcoord c₁.val c₁.property i
    have h2 := hcoord c₂.val c₂.property i
    omega
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective φ hφ_inj

/-- Upper bound on the dyadic net content of an open ball intersected with `[0, 1)^n`. -/
lemma dyadicUnitContent_inter_ball_le {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    dyadicUnitContent n α (halfOpenUnitCube n ∩ Metric.ball x r) ≤
      (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α := by
  by_cases hr1 : 1 ≤ r
  · calc dyadicUnitContent n α (halfOpenUnitCube n ∩ Metric.ball x r)
        ≤ dyadicUnitContent n α (halfOpenUnitCube n) := dyadicUnitContent_mono inter_subset_left
      _ ≤ 1 := dyadicUnitContent_le_one α Subset.rfl
      _ = 1 * (1 : ℝ≥0∞) ^ α := by simp
      _ ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α :=
          mul_le_mul' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 5))
            (ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal hr1) hα)
  push Not at hr1
  classical
  have hS : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ r := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      have hinv : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k := by
        ext k; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hinv]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (hpow.eventually (ge_mem_nhds hr)).exists
  let k := Nat.find hS
  have hk_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ r := Nat.find_spec hS
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk0'] at hk_le; norm_num at hk_le; linarith
  have hr_lt : r < 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    have hlt := Nat.find_min hS (Nat.sub_lt hk_pos zero_lt_one)
    push Not at hlt
    have heq : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      have : (-((k - 1 : ℕ) : ℤ)) = -(k : ℤ) + 1 := by omega
      rw [this, zpow_add₀ (by norm_num), zpow_one, mul_comm]
    linarith
  let ℱ : Finset (Fin n → Fin (2 ^ k)) :=
    Finset.univ.filter fun c ↦ (Metric.ball x r ∩ (UnitDyadicCube.mk k c).toSet).Nonempty
  let 𝒰 : Set (UnitDyadicCube n) := (UnitDyadicCube.mk k) '' (ℱ : Set (Fin n → Fin (2 ^ k)))
  have hcov : halfOpenUnitCube n ∩ Metric.ball x r ⊆ ⋃ Q ∈ 𝒰, Q.toSet := by
    intro y ⟨hyU, hyB⟩
    let c : Fin n → Fin (2 ^ k) := (UnitDyadicCube.ofPoint k hyU).coord
    have hyc : y ∈ (UnitDyadicCube.mk k c).toSet := UnitDyadicCube.mem_ofPoint k hyU
    refine mem_iUnion₂.mpr ⟨UnitDyadicCube.mk k c, mem_image_of_mem _ ?_, hyc⟩
    simp only [ℱ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, hyB, hyc⟩
  have hcard : ℱ.card ≤ 5 ^ n := UnitDyadicCube.card_level_inter_ball_le x hr_lt
  refine (iInf₂_le 𝒰 hcov).trans ?_
  have h𝒰fin : 𝒰 = (ℱ.image (UnitDyadicCube.mk k) : Set (UnitDyadicCube n)) := by
    ext Q; simp [𝒰]
  have hsum_sort : (∑ Q : (ℱ.image (UnitDyadicCube.mk k) : Set (UnitDyadicCube n)),
    Q.val.weight α) =
      ∑ Q ∈ ℱ.image (UnitDyadicCube.mk k), Q.weight α :=
    Finset.sum_coe_sort (ℱ.image (UnitDyadicCube.mk k)) (fun Q ↦ Q.weight α)
  rw [h𝒰fin, tsum_fintype, hsum_sort]
  calc ∑ Q ∈ ℱ.image (UnitDyadicCube.mk k), Q.weight α
      ≤ ∑ _Q ∈ ℱ.image (UnitDyadicCube.mk k), ENNReal.ofReal r ^ α := by
        refine Finset.sum_le_sum fun Q hQ ↦ ?_
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk_le) hα
    _ = ((ℱ.image (UnitDyadicCube.mk k)).card : ℝ≥0∞) * ENNReal.ofReal r ^ α := by simp
    _ ≤ (ℱ.card : ℝ≥0∞) * ENNReal.ofReal r ^ α :=
        mul_le_mul_left (by exact_mod_cast Finset.card_image_le) _
    _ ≤ (5 : ℝ≥0∞) ^ n * ENNReal.ofReal r ^ α := mul_le_mul_left (by exact_mod_cast hcard) _

/-- Positive witness in dimension `1`: the half-open unit interval `[0, 1)` in
`EuclideanSpace ℝ (Fin 1)` has strictly positive `1`-dimensional dyadic net content. -/
theorem dyadicUnitContent_halfOpenUnitCube_one_pos :
    0 < dyadicUnitContent 1 1 (halfOpenUnitCube 1) := by
  refine dyadicUnitContent_pos_of_hausdorffMeasure_pos zero_lt_one zero_le_one ?_
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [EuclideanSpace.dist_eq]
    simp [f, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have himg : f '' Ico (0 : ℝ) 1 = halfOpenUnitCube 1 := by
    ext x
    simp only [mem_image, mem_Ico, mem_halfOpenUnitCube_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      exact ht
    · intro hx
      refine ⟨x 0, hx 0, ?_⟩
      ext i
      rw [Fin.eq_zero i]
  rw [← himg, hf_iso.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Ico]
  simp

/-- Negative witness in dimension `1`: the singleton `{0}` in `EuclideanSpace ℝ (Fin 1)` has zero
`1`-dimensional dyadic net content. -/
theorem dyadicUnitContent_singleton_zero_one :
    dyadicUnitContent 1 1 ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
  let Q : UnitDyadicCube 1 := ⟨k, fun _ ↦ ⟨0, by positivity⟩⟩
  have hcov : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) ⊆ ⋃ R ∈ ({Q} : Set _), R.toSet := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    refine mem_iUnion₂.mpr ⟨Q, mem_singleton Q, fun i ↦ ?_⟩
    simp only [Q, PiLp.zero_apply, Nat.cast_zero, zero_mul, le_refl, zero_add, one_mul, true_and]
    positivity
  refine (iInf₂_le ({Q} : Set (UnitDyadicCube 1)) hcov).trans ?_
  have hsum : ∑' R : ({Q} : Set (UnitDyadicCube 1)), R.val.weight 1 = Q.weight 1 := by
    rw [tsum_fintype]; simp
  rw [hsum]
  have hw : Q.weight 1 = ((2 : ℝ≥0∞)⁻¹) ^ k := by
    simp only [UnitDyadicCube.weight, Q, ENNReal.rpow_one, zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    exact ENNReal.inv_pow
  rw [hw]
  exact hk.le

end MeasureTheory
