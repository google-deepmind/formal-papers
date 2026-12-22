module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separable Unimodal and Strictly Convex Integer Proximity

Integer-proximity and min-norm rounding results over finite index sets: $L^q$ ($q \ge 1$) and
$L^\infty$ simplex rounding (`Optimization.simplexRound_isMinOn_lq`,
`Optimization.simplexRound_isMinOn_linf`), separable unimodal and strictly convex proximity
(`Optimization.not_exists_opposite_overshoot`,
`Optimization.not_exists_opposite_overshoot_strictConvex`), $|\iota| - 1$ bounds, floor/ceiling
rounding at $|\iota| = 2$, and `Fin 3`/`Fin 2` witnesses (`Optimization.cubicQuarticCounterObj`,
`Optimization.unimodalFin2WitnessObj`).

## References

* Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin Huang, *Multi-Cell Mobile Edge Computing: Joint
  Service Migration and Resource Allocation*, arXiv:2102.03036 (2021) (source licensed under CC
  BY 4.0).
-/

public section
open Filter Set
namespace Optimization

private def pairUpd {ι α : Type*} [DecidableEq ι] (i j : ι) (a b : α) (y : ι → α)
    (k : ι) : α := if k = i then a else if k = j then b else y k

private lemma sum_pairUpd {ι α β : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup β]
    {i j : ι} (hij : i ≠ j) (g : ι → α → β) (y : ι → α) (a b : α) :
    ∑ k : ι, g k (pairUpd i j a b y k) =
      (g i a - g i (y i)) + (g j b - g j (y j)) + ∑ k : ι, g k (y k) := by
  refine eq_add_of_sub_eq ?_; rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _
    (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,
    Finset.mem_univ j⟩), Finset.sum_eq_zero fun k hk ↦ by simp [pairUpd, (Finset.mem_erase.mp
      (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1], add_zero]
  simp [pairUpd, hij.symm, sub_eq_add_neg, add_assoc, add_left_comm]

private lemma sum_pairUpd_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup α]
    {i j : ι} (hij : i ≠ j) {y : ι → α} {a b : α} (hab : a + b = y i + y j) :
    ∑ k : ι, pairUpd i j a b y k = ∑ k : ι, y k := by
  rw [sum_pairUpd hij (fun _ v ↦ v) y a b, sub_add_sub_comm, hab, sub_self, zero_add]

private lemma eq_floor_or_ceil {m : ℤ} {x : ℝ} (h : |(m : ℝ) - x| < 1) : m = ⌊x⌋ ∨ m = ⌈x⌉ := by
  rw [abs_lt] at h; exact (le_total (m : ℝ) x).imp (fun hle ↦ (Int.floor_eq_iff.mpr
    ⟨hle, by linarith⟩).symm) fun hge ↦ (Int.ceil_eq_iff.mpr ⟨by linarith, hge⟩).symm

private lemma conv_slope_le {S : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ S g) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hx : x₁ < x₂) (hy : y₁ < y₂)
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) : slope g x₁ x₂ ≤ slope g y₁ y₂ := by
  refine ((eq_or_lt_of_le h2).elim (· ▸ le_rfl) fun h ↦ hg.slope_mono hx₁ ⟨hx₂, hx.ne'⟩
    ⟨hy₂, (hx.trans h).ne'⟩ h.le).trans ((eq_or_lt_of_le h1).elim (· ▸ le_rfl) fun h ↦ ?_)
  rw [slope_comm g x₁ y₂, slope_comm g y₁ y₂]
  exact hg.slope_mono hy₂ ⟨hx₁, (hx.trans_le h2).ne⟩ ⟨hy₁, hy.ne⟩ h.le

private lemma conc_slope_le {S : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hx : x₁ < x₂) (hy : y₁ < y₂)
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) : slope g y₁ y₂ ≤ slope g x₁ x₂ := by
  have hm := conv_slope_le hg.neg hx₁ hx₂ hy₁ hy₂ hx hy h1 h2
  have hneg (a b : ℝ) : slope (-g) a b = -slope g a b := by simp [slope_def_field]; ring
  rwa [hneg, hneg, neg_le_neg_iff] at hm

section SimplexRounding
variable {ι : Type*}
/-- Feasible integer box-simplex `{y : ι → ℤ | (∀ i, 0 ≤ y i ∧ y i ≤ M i) ∧ ∑ i, y i = K}`. -/
def simplexIntegerSet [Fintype ι] (M : ι → ℕ) (K : ℕ) : Set (ι → ℤ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ (M i : ℤ)) ∧ ∑ i : ι, y i = (K : ℤ)}

theorem simplexIntegerSet_def [Fintype ι] (M : ι → ℕ) (K : ℕ) : simplexIntegerSet M K =
    {y | (∀ i, 0 ≤ y i ∧ y i ≤ (M i : ℤ)) ∧ ∑ i : ι, y i = (K : ℤ)} := by rfl

@[simp, grind =] theorem mem_simplexIntegerSet_iff [Fintype ι] {M : ι → ℕ} {K : ℕ} {y : ι → ℤ} :
    y ∈ simplexIntegerSet M K ↔ (∀ i, 0 ≤ y i ∧ y i ≤ (M i : ℤ)) ∧ ∑ i : ι, y i = K := by rfl

/-- The integer rounding deficit `K - ∑ i, ⌊y' i⌋` of `y' : ι → ℝ` against budget `K : ℕ`. -/
noncomputable def roundingDeficit [Fintype ι] (K : ℕ) (y' : ι → ℝ) : ℤ := (K : ℤ) - ∑ i, ⌊y' i⌋

theorem roundingDeficit_def [Fintype ι] (K : ℕ) (y' : ι → ℝ) :
    roundingDeficit K y' = (K : ℤ) - ∑ i : ι, ⌊y' i⌋ := by rfl

/-- Predicate asserting `S` has size `s` and fractional parts at least those outside `S`. -/
def IsTopFractionalSubset (y' : ι → ℝ) (s : ℕ) (S : Finset ι) : Prop :=
  S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S, y' j - (⌊y' j⌋ : ℝ) ≤ y' i - (⌊y' i⌋ : ℝ)

theorem isTopFractionalSubset_def (y' : ι → ℝ) (s : ℕ) (S : Finset ι) : IsTopFractionalSubset
    y' s S = (S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S, y' j - (⌊y' j⌋ : ℝ) ≤ y' i - (⌊y' i⌋ : ℝ)) := by rfl

@[simp, grind =] theorem isTopFractionalSubset_iff {y' : ι → ℝ} {s : ℕ} {S : Finset ι} :
    IsTopFractionalSubset y' s S ↔
      S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S, y' j - (⌊y' j⌋ : ℝ) ≤ y' i - (⌊y' i⌋ : ℝ) := by rfl

/-- Rounding of `y' : ι → ℝ` taking `⌈y' i⌉` on `i ∈ S` and `⌊y' i⌋` on `i ∉ S`. -/
noncomputable def simplexRound [DecidableEq ι] (y' : ι → ℝ) (S : Finset ι) (i : ι) : ℤ :=
  if i ∈ S then ⌈y' i⌉ else ⌊y' i⌋

theorem simplexRound_def [DecidableEq ι] (y' : ι → ℝ) (S : Finset ι) :
    simplexRound y' S = fun i ↦ if i ∈ S then ⌈y' i⌉ else ⌊y' i⌋ := by rfl

@[simp, grind =] theorem simplexRound_apply [DecidableEq ι] (y' : ι → ℝ) (S : Finset ι) (i : ι) :
    simplexRound y' S i = if i ∈ S then ⌈y' i⌉ else ⌊y' i⌋ := by rfl

/-- Existence of a top-`s` fractional-part subset for any `s ≤ Fintype.card ι`. -/
theorem exists_isTopFractionalSubset [Fintype ι] (y' : ι → ℝ) {s : ℕ}
    (hs : s ≤ Fintype.card ι) : ∃ S : Finset ι, IsTopFractionalSubset y' s S := by
  classical
  induction s with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S, hSc, hSt⟩ := ih (Nat.le_of_succ_le hs)
    have hne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
      have := Finset.card_le_card h; rw [Finset.card_univ, hSc] at this; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun i ↦ y' i - ⌊y' i⌋) hne
    refine ⟨insert m S, isTopFractionalSubset_iff.mpr ⟨by rw [Finset.card_insert_of_notMem
      (Finset.mem_sdiff.mp hm).2, hSc], fun i hi j hj ↦ ?_⟩⟩
    rw [Finset.mem_insert] at hi hj; push Not at hj; exact hi.elim
      (fun h ↦ h ▸ hmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj.2⟩))
      (fun h ↦ hSt i h j hj.2)

/-- Nonnegativity of `Optimization.roundingDeficit` when `∑ i, y' i = K`. -/
theorem roundingDeficit_nonneg [Fintype ι] {K : ℕ} {y' : ι → ℝ}
    (hysum : ∑ i : ι, y' i = (K : ℝ)) : 0 ≤ roundingDeficit K y' := by
  rw [roundingDeficit_def, sub_nonneg]; exact Int.cast_le (R := ℝ).mp (by
    simpa [← hysum] using Finset.sum_le_sum fun i _ ↦ Int.floor_le (y' i))

/-- Upper bound `(roundingDeficit K y').toNat ≤ Fintype.card ι` when `∑ i, y' i = K`. -/
theorem roundingDeficit_le_card [Fintype ι] {K : ℕ} {y' : ι → ℝ}
    (hysum : ∑ i : ι, y' i = (K : ℝ)) : (roundingDeficit K y').toNat ≤ Fintype.card ι := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (by linarith [Int.lt_floor_add_one (y' i)] : y' i - (⌊y' i⌋ : ℝ) ≤ 1)
  simp only [Finset.sum_sub_distrib, hysum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h1
  refine Int.toNat_le.mpr (Int.cast_le (R := ℝ).mp ?_)
  rw [roundingDeficit_def]; push_cast; linarith

private lemma ceil_eq_floor_add_one {x : ℝ} (hx : 0 < x - (⌊x⌋ : ℝ)) : ⌈x⌉ = ⌊x⌋ + 1 :=
  le_antisymm (Int.ceil_le_floor_add_one x) (by have := Int.lt_ceil.mpr (sub_pos.mp hx); omega)

private lemma abs_floor_sub_eq {x : ℝ} : |(⌊x⌋ : ℝ) - x| = x - (⌊x⌋ : ℝ) := by
  rw [abs_of_nonpos (by linarith [Int.floor_le x])]; ring

private lemma abs_ceil_sub_eq {x : ℝ} (hx : 0 < x - (⌊x⌋ : ℝ)) :
    |(⌈x⌉ : ℝ) - x| = 1 - (x - (⌊x⌋ : ℝ)) := by rw [ceil_eq_floor_add_one hx,
  abs_of_nonneg (by push_cast; linarith [Int.lt_floor_add_one x])]; push_cast; ring

private lemma pos_fract_on_top [Fintype ι] {K : ℕ} {y' : ι → ℝ} {S : Finset ι}
    (hysum : ∑ i : ι, y' i = (K : ℝ)) (hS : IsTopFractionalSubset y'
      (roundingDeficit K y').toNat S) : ∀ i ∈ S, 0 < y' i - (⌊y' i⌋ : ℝ) := by
  intro i hi; by_contra hle
  have hi0 : y' i - ⌊y' i⌋ = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr (Int.floor_le _))
  have hsub := Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ le_antisymm
    (((isTopFractionalSubset_iff.mp hS).2 i hi j hj).trans_eq hi0) (sub_nonneg.mpr
      (Int.floor_le _))
  have hlt := Finset.sum_lt_sum (s := S) (fun k _ ↦ (by linarith [Int.lt_floor_add_one (y' k)] :
    y' k - ⌊y' k⌋ ≤ (1 : ℝ))) ⟨i, hi, by linarith⟩
  have hc := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (roundingDeficit_nonneg hysum))
  rw [← (isTopFractionalSubset_iff.mp hS).1, roundingDeficit_def] at hc
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hsub, Finset.sum_sub_distrib,
    hysum] at hlt; push_cast at hc; linarith

/-- Summing `Optimization.simplexRound y' S` over `ι` equals `K` when `∑ i, y' i = K`. -/
theorem sum_simplexRound_eq [Fintype ι] [DecidableEq ι] {K : ℕ} {y' : ι → ℝ} {S : Finset ι}
    (hysum : ∑ i : ι, y' i = (K : ℝ))
    (hS : IsTopFractionalSubset y' (roundingDeficit K y').toNat S) :
    ∑ i : ι, simplexRound y' S i = (K : ℤ) := by
  have hterm (i) : simplexRound y' S i = ⌊y' i⌋ + if i ∈ S then (1 : ℤ) else 0 := by
    rw [simplexRound_apply]; split_ifs with hi
    exacts [ceil_eq_floor_add_one (pos_fract_on_top hysum hS i hi), (add_zero _).symm]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, (isTopFractionalSubset_iff.mp hS).1,
    Int.toNat_of_nonneg (roundingDeficit_nonneg hysum), roundingDeficit_def]; ring

/-- Feasibility of `Optimization.simplexRound y' S` in `Optimization.simplexIntegerSet M K`. -/
theorem simplexRound_mem_simplexIntegerSet [Fintype ι] [DecidableEq ι] {M : ι → ℕ} {K : ℕ}
    {y' : ι → ℝ} {S : Finset ι} (hy'box : ∀ i, 0 ≤ y' i ∧ y' i ≤ (M i : ℝ))
    (hysum : ∑ i : ι, y' i = (K : ℝ))
    (hS : IsTopFractionalSubset y' (roundingDeficit K y').toNat S) :
    simplexRound y' S ∈ simplexIntegerSet M K := by
  refine mem_simplexIntegerSet_iff.mpr ⟨fun i ↦ ?_, sum_simplexRound_eq hysum hS⟩
  have h0 : (0 : ℤ) ≤ ⌊y' i⌋ := Int.floor_nonneg.mpr (hy'box i).1
  have hM : ⌈y' i⌉ ≤ (M i : ℤ) := Int.ceil_le.mpr (by exact_mod_cast (hy'box i).2)
  rw [simplexRound_apply]; split_ifs
  exacts [⟨h0.trans (Int.floor_le_ceil _), hM⟩, ⟨h0, (Int.floor_le_ceil _).trans hM⟩]

/-- Coordinatewise upper bound `simplexRound y' S i ≤ K` when `0 ≤ y' i` and `∑ i, y' i ≤ K`. -/
theorem simplexRound_le_K [Fintype ι] [DecidableEq ι] {K : ℕ} {y' : ι → ℝ} (S : Finset ι)
    (hy'0 : ∀ i, 0 ≤ y' i) (hysum : ∑ i : ι, y' i ≤ (K : ℝ)) (i : ι) :
    simplexRound y' S i ≤ (K : ℤ) := by
  have hceil : ⌈y' i⌉ ≤ (K : ℤ) := Int.ceil_le.mpr
    (by exact_mod_cast (Finset.single_le_sum (fun j _ ↦ hy'0 j) (Finset.mem_univ i)).trans hysum)
  rw [simplexRound_apply]; split_ifs; exacts [hceil, (Int.floor_le_ceil _).trans hceil]

private lemma rpow_add_nat_sub_ge {a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) (m : ℕ) :
    (m : ℝ) ≤ (a + (m : ℝ)) ^ q - a ^ q := by
  have hm : (m : ℝ) ≤ (m : ℝ) ^ q := by
    rcases eq_or_ne m 0 with rfl | hm0; · simp [Real.zero_rpow (by linarith : q ≠ 0)]
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hm0) hq
  linarith [Real.add_rpow_le_rpow_add ha (Nat.cast_nonneg m) hq]

private lemma int_abs_sub_rpow_ge {x q : ℝ} (hq : 1 ≤ q) (y : ℤ) :
    ((y : ℝ) ≤ ⌊x⌋ ∧ (x - (⌊x⌋ : ℝ)) ^ q + ((⌊x⌋ : ℝ) - y) ≤ |(y : ℝ) - x| ^ q) ∨
    ((⌊x⌋ : ℝ) + 1 ≤ y ∧
      (1 - (x - (⌊x⌋ : ℝ))) ^ q + ((y : ℝ) - (⌊x⌋ + 1)) ≤ |(y : ℝ) - x| ^ q) := by
  rcases le_or_gt y ⌊x⌋ with hle | hgt
  · let m := (⌊x⌋ - y).toNat
    have hym : (y : ℝ) = (⌊x⌋ : ℝ) - m := by exact_mod_cast (by omega : y = ⌊x⌋ - (m : ℤ))
    have hya : |(y : ℝ) - x| = (x - (⌊x⌋ : ℝ)) + m := by rw [hym, abs_of_nonpos (by
      linarith [Int.floor_le x, Nat.cast_nonneg (α := ℝ) m])]; ring
    have := rpow_add_nat_sub_ge (sub_nonneg.mpr (Int.floor_le x)) hq m
    exact Or.inl ⟨by exact_mod_cast hle, by rw [hya, hym]; linarith⟩
  let m := (y - (⌊x⌋ + 1)).toNat
  have hym : (y : ℝ) = (⌊x⌋ : ℝ) + 1 + m := by exact_mod_cast (by omega : y = ⌊x⌋ + 1 + m)
  have hya : |(y : ℝ) - x| = 1 - (x - ⌊x⌋) + m := by rw [hym, abs_of_nonneg (by
    linarith [Int.lt_floor_add_one x, Nat.cast_nonneg (α := ℝ) m])]; ring
  have := rpow_add_nat_sub_ge (by linarith [Int.lt_floor_add_one x] : 0 ≤ 1 - (x - ⌊x⌋)) hq m
  exact Or.inr ⟨by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ y), by rw [hya, hym]; linarith⟩

/-- **Min-norm $L^q$ ($q \ge 1$) optimality over all budget-feasible integer vectors**. -/
theorem simplexRound_isMinOn_lq_of_sum_eq [Fintype ι] [DecidableEq ι] {K : ℕ} {y' : ι → ℝ}
    {S : Finset ι} (hysum : ∑ i : ι, y' i = (K : ℝ))
    (hS : IsTopFractionalSubset y' (roundingDeficit K y').toNat S)
    {q : ℝ} (hq : 1 ≤ q) {y : ι → ℤ} (hy_sum : ∑ i : ι, y i = (K : ℤ)) :
    ∑ i : ι, |(simplexRound y' S i : ℝ) - y' i| ^ q ≤ ∑ i : ι, |(y i : ℝ) - y' i| ^ q := by
  have hpos_S := pos_fract_on_top hysum hS; let f : ι → ℝ := fun i ↦ y' i - ⌊y' i⌋
  let t₀ : ℝ := if hne : S.Nonempty then S.inf' hne f else 1
  have ht₀ : 0 ≤ t₀ ∧ t₀ ≤ 1 ∧ (∀ i ∈ S, t₀ ≤ f i) ∧ (∀ j ∉ S, f j ≤ t₀) := by
    dsimp only [t₀]; split_ifs with hne
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne f
      exact ⟨hi₀ ▸ sub_nonneg.mpr (Int.floor_le _),
        by rw [hi₀]; dsimp only [f]; linarith [Int.lt_floor_add_one (y' i₀)],
        fun i hi ↦ Finset.inf'_le f hi, fun j hj ↦ (Finset.le_inf'_iff hne f).mpr
          fun i hi ↦ (isTopFractionalSubset_iff.mp hS).2 i hi j hj⟩
    exact ⟨zero_le_one, le_rfl, fun i hi ↦ absurd ⟨i, hi⟩ hne,
      fun j _ ↦ by dsimp only [f]; linarith [Int.lt_floor_add_one (y' j)]⟩
  let lam : ℝ := (1 - t₀) ^ q - t₀ ^ q; have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hlam : -1 ≤ lam ∧ lam ≤ 1 := by
    have := Real.rpow_nonneg (sub_nonneg.mpr ht₀.2.1) q; have := Real.rpow_nonneg ht₀.1 q
    have := Real.rpow_le_one (sub_nonneg.mpr ht₀.2.1) (by linarith [ht₀.1]) hq0
    have := Real.rpow_le_one ht₀.1 ht₀.2.1 hq0; constructor <;> linarith
  have hpt (i : ι) : lam * ((y i : ℝ) - (simplexRound y' S i : ℝ)) ≤
      |(y i : ℝ) - y' i| ^ q - |(simplexRound y' S i : ℝ) - y' i| ^ q := by
    have hfi0 : 0 ≤ f i := sub_nonneg.mpr (Int.floor_le _)
    have hfi1 : 0 ≤ 1 - f i := by dsimp only [f]; linarith [Int.lt_floor_add_one (y' i)]
    by_cases hiS : i ∈ S
    · have := sub_le_sub (Real.rpow_le_rpow hfi1 (sub_le_sub_left (ht₀.2.2.1 i hiS) 1) hq0)
        (Real.rpow_le_rpow ht₀.1 (ht₀.2.2.1 i hiS) hq0)
      simp only [simplexRound_apply, hiS, ↓reduceIte]
      rw [abs_ceil_sub_eq (hpos_S i hiS), ceil_eq_floor_add_one (hpos_S i hiS)]; push_cast
      dsimp only [f, lam] at *
      rcases int_abs_sub_rpow_ge hq (y i) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
    · have := sub_le_sub (Real.rpow_le_rpow (sub_nonneg.mpr ht₀.2.1)
        (sub_le_sub_left (ht₀.2.2.2 i hiS) 1) hq0) (Real.rpow_le_rpow hfi0 (ht₀.2.2.2 i hiS) hq0)
      simp only [simplexRound_apply, hiS, ↓reduceIte, abs_floor_sub_eq]
      dsimp only [f, lam] at *
      rcases int_abs_sub_rpow_ge hq (y i) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Int.cast_sum,
    ← Int.cast_sum, hy_sum, sum_simplexRound_eq hysum hS, sub_self, mul_zero] at hsum; linarith

/-- **Min-norm $L^q$ ($q \ge 1$) optimality of simplex rounding on `simplexIntegerSet M K`**. -/
theorem simplexRound_isMinOn_lq [Fintype ι] [DecidableEq ι] (M : ι → ℕ) (K : ℕ) (y' : ι → ℝ)
    (S : Finset ι) (hysum : ∑ i : ι, y' i = (K : ℝ))
    (hS : IsTopFractionalSubset y' (roundingDeficit K y').toNat S) :
    ∀ q : ℝ, 1 ≤ q → ∀ y ∈ simplexIntegerSet M K,
      ∑ i : ι, |(simplexRound y' S i : ℝ) - y' i| ^ q ≤ ∑ i : ι, |(y i : ℝ) - y' i| ^ q :=
  fun _ hq _ hy ↦
    simplexRound_isMinOn_lq_of_sum_eq hysum hS hq (mem_simplexIntegerSet_iff.mp hy).2

/-- **Min-norm $L^\infty$ optimality of simplex rounding** on `simplexIntegerSet M K`. -/
theorem simplexRound_isMinOn_linf [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ι → ℕ) (K : ℕ)
    (y' : ι → ℝ) (S : Finset ι) (hysum : ∑ i : ι, y' i = (K : ℝ))
    (hS : IsTopFractionalSubset y' (roundingDeficit K y').toNat S) :
    ∀ y ∈ simplexIntegerSet M K,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(simplexRound y' S i : ℝ) - y' i|) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(y i : ℝ) - y' i|) := by
  intro y hy; have hy_sum := (mem_simplexIntegerSet_iff.mp hy).2
  have hpos_S := pos_fract_on_top hysum hS; have hS_top := (isTopFractionalSubset_iff.mp hS).2
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |(simplexRound y' S i : ℝ) - y' i|)
  by_contra hlt; push Not at hlt
  have hstrict (i) : |(y i : ℝ) - y' i| < |(simplexRound y' S i₀ : ℝ) - y' i₀| :=
    (Finset.le_sup' (fun m ↦ |(y m : ℝ) - y' m|) (Finset.mem_univ i)).trans_lt (hi₀_max ▸ hlt)
  have hlt_one : |(simplexRound y' S i₀ : ℝ) - y' i₀| < 1 := by
    rw [simplexRound_apply]; split_ifs with hi₀ <;> [linarith [abs_ceil_sub_eq (hpos_S i₀ hi₀),
      hpos_S i₀ hi₀]; linarith [abs_floor_sub_eq (x := y' i₀), Int.lt_floor_add_one (y' i₀)]]
  have hy_box (i) := eq_floor_or_ceil ((hstrict i).trans hlt_one)
  have hround_sum := sum_simplexRound_eq hysum hS; by_cases hi₀S : i₀ ∈ S
  · have hle (i) : y i ≤ simplexRound y' S i := by
      rw [simplexRound_apply]; split_ifs with hiS
      · exact (hy_box i).elim (fun h ↦ h.symm ▸ Int.floor_le_ceil _) (·.le)
      refine (hy_box i).elim (·.le) fun hcl ↦ hcl ▸ Int.ceil_le.mpr (sub_nonpos.mp (not_lt.mp
        fun hfr ↦ ?_))
      have h := hstrict i; simp only [hcl, abs_ceil_sub_eq hfr, simplexRound_apply, hi₀S,
        ↓reduceIte, abs_ceil_sub_eq (hpos_S i₀ hi₀S)] at h; linarith [hS_top i₀ hi₀S i hiS]
    have := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀,
      lt_of_le_of_ne (hle i₀) fun h ↦ by have := hstrict i₀; simp [h] at this⟩; omega
  have hge (i) : simplexRound y' S i ≤ y i := by
    rw [simplexRound_apply]; split_ifs with hiS
    · refine (hy_box i).elim (fun hfl ↦ ?_) (· ▸ le_rfl)
      have := hstrict i; simp only [hfl, abs_floor_sub_eq, simplexRound_apply, hi₀S,
        ↓reduceIte] at this; linarith [hS_top i hiS i₀ hi₀S]
    exact (hy_box i).elim (· ▸ le_rfl) (· ▸ Int.floor_le_ceil _)
  have := Finset.sum_lt_sum (fun i _ ↦ hge i) ⟨i₀, Finset.mem_univ i₀,
    lt_of_le_of_ne (hge i₀) fun h ↦ by have := hstrict i₀; simp [← h] at this⟩; omega
end SimplexRounding

private lemma one_sided_of_no_opp {ι : Type*} {a b : ι → ℝ}
    (h : ¬ ∃ i j : ι, a i ≤ b i - 1 ∧ b j + 1 ≤ a j) :
    (∀ i, a i < b i + 1) ∨ (∀ i, b i - 1 < a i) := by
  by_contra hnot; push Not at hnot; obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := hnot; exact h ⟨i, j, hi, hj⟩

private lemma prox_of_no_opp {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hsum : ∑ i : ι, a i = ∑ i : ι, b i) (h : ¬ ∃ i j : ι, a i ≤ b i - 1 ∧ b j + 1 ≤ a j)
    (hcard : 2 ≤ Fintype.card ι) (i : ι) : |a i - b i| < (Fintype.card ι : ℝ) - 1 := by
  classical
  have hd : a i - b i + ∑ k ∈ Finset.univ.erase i, (a k - b k) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ a k - b k) (Finset.mem_univ i),
      Finset.sum_sub_distrib, hsum, sub_self]
  have hce : (Finset.univ.erase i : Finset ι).card = Fintype.card ι - 1 := by simp
  have her : (Finset.univ.erase i : Finset ι).Nonempty := by rw [← Finset.card_pos, hce]; omega
  have hcr : ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hce, Nat.cast_sub (by omega), Nat.cast_one]
  have hcardR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  rw [abs_lt]; rcases one_sided_of_no_opp h with hup | hdn
  · have hlt := (Finset.sum_lt_sum (fun k _ ↦ by linarith [hup k] : ∀ k ∈ Finset.univ.erase i,
      a k - b k ≤ 1) (let ⟨k₀, hk₀⟩ := her; ⟨k₀, hk₀, by linarith [hup k₀]⟩)).trans_eq hcr
    exact ⟨by linarith, by linarith [hup i]⟩
  have hgt := Finset.sum_lt_sum (fun k _ ↦ by linarith [hdn k] : ∀ k ∈ Finset.univ.erase i,
    (-1 : ℝ) ≤ a k - b k) (let ⟨k₀, hk₀⟩ := her; ⟨k₀, hk₀, by linarith [hdn k₀]⟩)
  rw [Finset.sum_neg_distrib, hcr] at hgt; exact ⟨by linarith [hdn i], by linarith⟩

section UnimodalProximity
variable {ι : Type*}
/-- Continuous box-simplex `{y : ι → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ J i) ∧ ∑ i, y i = b}`. -/
def continuousBoxSimplex [Fintype ι] (J : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ J i) ∧ ∑ i : ι, y i = b}

theorem continuousBoxSimplex_def [Fintype ι] (J : ι → ℝ) (b : ℝ) :
    continuousBoxSimplex J b = {y | (∀ i, 0 ≤ y i ∧ y i ≤ J i) ∧ ∑ i : ι, y i = b} := by rfl

@[simp, grind =] theorem mem_continuousBoxSimplex_iff [Fintype ι] {J : ι → ℝ} {b : ℝ}
    {y : ι → ℝ} :
    y ∈ continuousBoxSimplex J b ↔ (∀ i, 0 ≤ y i ∧ y i ≤ J i) ∧ ∑ i : ι, y i = b := by rfl

/-- Nonemptiness of `Optimization.continuousBoxSimplex J b` when `0 ≤ J i` and `0 ≤ b ≤ ∑ J`. -/
theorem nonempty_continuousBoxSimplex [Fintype ι] {J : ι → ℝ} {b : ℝ} (hJ0 : ∀ i, 0 ≤ J i)
    (hb0 : 0 ≤ b) (hbJ : b ≤ ∑ i : ι, J i) : (continuousBoxSimplex J b).Nonempty := by
  by_cases hsum0 : ∑ i : ι, J i = 0
  · exact ⟨0, mem_continuousBoxSimplex_iff.mpr
      ⟨fun i ↦ ⟨le_rfl, hJ0 i⟩, by simp [le_antisymm (hbJ.trans_eq hsum0) hb0]⟩⟩
  have hpos : 0 < ∑ i : ι, J i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hJ0 i) (Ne.symm hsum0)
  exact ⟨fun i ↦ (b / ∑ k : ι, J k) * J i, mem_continuousBoxSimplex_iff.mpr ⟨fun i ↦
    ⟨mul_nonneg (div_nonneg hb0 hpos.le) (hJ0 i), mul_le_of_le_one_left (hJ0 i)
      ((div_le_one hpos).mpr hbJ)⟩, by rw [← Finset.mul_sum]; field_simp [hpos.ne']⟩⟩

private lemma deriv_nonneg_on_max {b M : ℝ} {g dg : ℝ → ℝ} (hb0 : 0 < b) (hbM : b ≤ M)
    (hconc : StrictConcaveOn ℝ (Icc 0 b) g) (hmax : IsMaxOn g (Icc 0 b) b)
    (hderiv : ∀ u ∈ Icc 0 M, HasDerivWithinAt g (dg u) (Icc 0 M) u)
    {u : ℝ} (hu : u ∈ Icc 0 b) : 0 ≤ dg u := by
  have hsub : Icc 0 b ⊆ Icc 0 M := Icc_subset_Icc_right hbM
  rcases eq_or_lt_of_le hu.2 with rfl | hub
  · refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (((hderiv u ⟨hb0.le, hbM⟩).mono (Ico_subset_Icc_self.trans hsub)).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsLT hb0))) ?_
    filter_upwards [Ioo_mem_nhdsLT hb0] with v hv; rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hv.1.le, hv.2.le⟩)) (sub_nonpos.mpr hv.2.le)
  have hsl := hconc.concaveOn.slope_le_of_hasDerivWithinAt hu ⟨hb0.le, le_rfl⟩ hub
    ((hderiv u (hsub hu)).mono hsub)
  rw [slope_def_field] at hsl
  exact (div_nonneg (sub_nonneg.mpr (hmax hu)) (sub_nonneg.mpr hub.le)).trans hsl

private lemma conc_step_gt_deriv {b : ℝ} {g dg : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Icc 0 b) g)
    (hd : ∀ u ∈ Icc 0 b, HasDerivWithinAt g (dg u) (Icc 0 b) u) {u w : ℝ} (hu0 : 0 ≤ u)
    (huw : u + 1 ≤ w) (hwb : w ≤ b) : dg w < g (u + 1) - g u := by
  have hu : u ∈ Icc 0 b := ⟨hu0, by linarith⟩; have hw : w ∈ Icc 0 b := ⟨by linarith, hwb⟩
  have hu1 : u + 1 ∈ Icc 0 b := ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le huw with rfl | hlt
  · simpa [slope_def_field] using
      hconc.lt_slope_of_hasDerivWithinAt hu hu1 (lt_add_one u) (hd _ hw)
  have hsl := hconc.lt_slope_of_hasDerivWithinAt hu1 hw hlt (hd w hw)
  have hm := conc_slope_le hconc.concaveOn hu hu1 hu1 hw (by linarith) hlt (by linarith) hlt.le
  simp only [slope_def_field, add_sub_cancel_left, div_one] at hsl hm; linarith

private lemma conc_deriv_gt_step {b : ℝ} {g dg : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Icc 0 b) g)
    (hd : ∀ u ∈ Icc 0 b, HasDerivWithinAt g (dg u) (Icc 0 b) u) {w v : ℝ} (hw0 : 0 ≤ w)
    (hwv : w ≤ v - 1) (hvb : v ≤ b) : g v - g (v - 1) < dg w := by
  have hw : w ∈ Icc 0 b := ⟨hw0, by linarith⟩; have hv : v ∈ Icc 0 b := ⟨by linarith, hvb⟩
  have hv1 : v - 1 ∈ Icc 0 b := ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hwv with hwveq | hlt
  · simpa [slope_def_field] using
      hconc.slope_lt_of_hasDerivWithinAt hv1 hv (by linarith) (hwveq ▸ hd w hw)
  have hsl := hconc.slope_lt_of_hasDerivWithinAt hw hv1 hlt (hd w hw)
  have hm := conc_slope_le hconc.concaveOn hw hv1 hv1 hv hlt (by linarith) hlt.le (by linarith)
  simp only [slope_def_field, sub_sub_cancel, div_one] at hsl hm; linarith

private lemma kkt_marginal_le [Fintype ι] {M : ι → ℕ} {J : ι → ℝ} {R dR : ι → ℝ → ℝ} {K : ℕ}
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ (M i : ℝ))
    (hR_deriv : ∀ i, ∀ u ∈ Icc 0 (M i : ℝ), HasDerivWithinAt (R i) (dR i u) (Icc 0 (M i : ℝ)) u)
    {y' : ι → ℝ} (hy'mem : y' ∈ continuousBoxSimplex J (K : ℝ))
    (hy'max : IsMaxOn (fun y ↦ ∑ k : ι, R k (y k)) (continuousBoxSimplex J (K : ℝ)) y')
    {i j : ι} (hij : i ≠ j) (hi_pos : 0 < y' i) (hj_lt : y' j < J j) :
    dR j (y' j) ≤ dR i (y' i) := by
  classical
  let δ : ℝ := min (y' i) (J j - y' j); have hδ : 0 < δ := lt_min hi_pos (sub_pos.mpr hj_lt)
  have hmi : δ ≤ y' i := min_le_left _ _; have hmj : δ ≤ J j - y' j := min_le_right _ _
  rcases mem_continuousBoxSimplex_iff.mp hy'mem with ⟨hy'_box, hy'_sum⟩
  have hle_diff : ∀ t ∈ Ico 0 δ, R j (y' j + t) + R i (y' i - t) ≤ R j (y' j) + R i (y' i) := by
    intro t ht; let yt := pairUpd i j (y' i - t) (y' j + t) y'
    have hyt : yt ∈ continuousBoxSimplex J (K : ℝ) := mem_continuousBoxSimplex_iff.mpr ⟨fun k ↦ by
      dsimp [yt, pairUpd]; split_ifs with hki hkj
      · subst hki; exact ⟨by linarith [ht.2, hmi], by linarith [ht.1, (hy'_box k).2]⟩
      · subst hkj; exact ⟨by linarith [ht.1, (hy'_box k).1], by linarith [ht.2, hmj]⟩
      · exact hy'_box k, (sum_pairUpd_eq hij (by ring)).trans hy'_sum⟩
    have hmax := hy'max hyt; dsimp [yt] at hmax
    have := sum_pairUpd hij R y' (y' i - t) (y' j + t); linarith
  have hd_j := (by simpa using hR_deriv j (y' j) ⟨(hy'_box j).1, (hy'_box j).2.trans (hJ j).2⟩ :
    HasDerivWithinAt (R j) (dR j (y' j)) (Icc 0 (M j : ℝ)) (y' j + 0)).comp 0
    (by simpa using (hasDerivWithinAt_const 0 (Ico 0 δ) (y' j)).fun_add (hasDerivWithinAt_id 0 _))
    fun t ht ↦ ⟨by linarith [ht.1, (hy'_box j).1], by linarith [ht.2, hmj, (hJ j).2]⟩
  have hd_i := (by simpa using hR_deriv i (y' i) ⟨(hy'_box i).1, (hy'_box i).2.trans (hJ i).2⟩ :
    HasDerivWithinAt (R i) (dR i (y' i)) (Icc 0 (M i : ℝ)) (y' i - 0)).comp 0
    (by simpa using (hasDerivWithinAt_const 0 (Ico 0 δ) (y' i)).fun_sub (hasDerivWithinAt_id 0 _))
    fun t ht ↦ ⟨by linarith [ht.2, hmi], by linarith [ht.1, (hy'_box i).2, (hJ i).2]⟩
  suffices h : dR j (y' j) * 1 + dR i (y' i) * (-1) ≤ 0 by linarith
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    ((hd_j.fun_add hd_i).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hδ))) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by
    simpa using sub_nonpos.mpr (hle_diff t ⟨ht.1.le, ht.2⟩)) (sub_nonneg.mpr ht.1.le)
section UnimodalTheorems
variable [Fintype ι] {M : ι → ℕ} {J : ι → ℝ} {R dR : ι → ℝ → ℝ} {K : ℕ}
  (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ (M i : ℝ))
  (hR_deriv : ∀ i, ∀ u ∈ Icc 0 (M i : ℝ), HasDerivWithinAt (R i) (dR i u) (Icc 0 (M i : ℝ)) u)
  (hR_conc : ∀ i, StrictConcaveOn ℝ (Icc 0 (J i)) (R i))
  (hR_max : ∀ i, IsMaxOn (R i) (Icc 0 (J i)) (J i))
  (hR_anti : ∀ i, StrictAntiOn (R i) (Icc (J i) (M i : ℝ)))
  {y' : ι → ℝ} (hy'mem : y' ∈ continuousBoxSimplex J (K : ℝ))
  (hy'max : IsMaxOn (fun y ↦ ∑ i : ι, R i (y i)) (continuousBoxSimplex J (K : ℝ)) y')
  {yStar : ι → ℤ} (hyStar_mem : yStar ∈ simplexIntegerSet M K)
  (hyStar_max : IsMaxOn (fun y : ι → ℤ ↦ ∑ i : ι, R i (y i : ℝ)) (simplexIntegerSet M K) yStar)
include hJ hR_deriv hR_conc hR_max hR_anti hy'mem hy'max hyStar_mem hyStar_max

/-- **No opposite overshoots for separable unimodal maximization**. -/
theorem not_exists_opposite_overshoot :
    ¬ ∃ i j : ι, (yStar i : ℝ) ≤ y' i - 1 ∧ y' j + 1 ≤ (yStar j : ℝ) := by
  classical
  rintro ⟨i, j, hi, hj⟩; have hij : i ≠ j := fun h ↦ by subst h; linarith
  have hy'_box := (mem_continuousBoxSimplex_iff.mp hy'mem).1
  rcases mem_simplexIntegerSet_iff.mp hyStar_mem with ⟨hyS_box, hyS_sum⟩
  have hySi0 : (0 : ℝ) ≤ yStar i := by exact_mod_cast (hyS_box i).1
  have hi_pos : 0 < y' i := by linarith
  let zStar := pairUpd i j (yStar i + 1) (yStar j - 1) yStar
  have hzStar_mem : zStar ∈ simplexIntegerSet M K := mem_simplexIntegerSet_iff.mpr ⟨fun k ↦ by
    dsimp [zStar, pairUpd]; split_ifs with hki hkj
    · subst hki; exact ⟨by have := (hyS_box k).1; omega, by exact_mod_cast (by
        push_cast; linarith [(hy'_box k).2, (hJ k).2] : ((yStar k + 1 : ℤ) : ℝ) ≤ (M k : ℝ))⟩
    · subst hkj; have := (hyS_box k).2; exact ⟨Int.sub_nonneg.mpr (by exact_mod_cast (by
        linarith [(hy'_box k).1] : (1 : ℝ) ≤ yStar k)), by omega⟩
    · exact hyS_box k, (sum_pairUpd_eq hij (by ring)).trans hyS_sum⟩
  have hmax := hyStar_max hzStar_mem; dsimp [zStar] at hmax
  have hup := sum_pairUpd hij (fun k (v : ℤ) ↦ R k (v : ℝ)) yStar (yStar i + 1) (yStar j - 1)
  push_cast at hup
  let hderiv_sub k u (hu : u ∈ Icc 0 (J k)) : HasDerivWithinAt (R k) (dR k u) (Icc 0 (J k)) u :=
    (hR_deriv k u ⟨hu.1, hu.2.trans (hJ k).2⟩).mono (Icc_subset_Icc_right (hJ k).2)
  have hleft_gt := conc_step_gt_deriv (hR_conc i) (hderiv_sub i)
    (u := (yStar i : ℝ)) hySi0 (by linarith) (hy'_box i).2
  have hright_lt : R j (yStar j : ℝ) - R j ((yStar j : ℝ) - 1) < dR i (y' i) := by
    by_cases hJ_case : (yStar j : ℝ) ≤ J j
    · exact (conc_deriv_gt_step (hR_conc j) (hderiv_sub j) (hy'_box j).1 (by linarith)
        hJ_case).trans_le (kkt_marginal_le hJ hR_deriv hy'mem hy'max hij hi_pos (by linarith))
    push Not at hJ_case; have hySj_M : (yStar j : ℝ) ≤ M j := by exact_mod_cast (hyS_box j).2
    by_cases hJ_lo : J j ≤ (yStar j : ℝ) - 1
    · have := hR_anti j ⟨hJ_lo, by linarith⟩ ⟨hJ_case.le, hySj_M⟩ (by linarith)
      have := deriv_nonneg_on_max (hi_pos.trans_le (hy'_box i).2) (hJ i).2 (hR_conc i) (hR_max i)
        (hR_deriv i) (hy'_box i); linarith
    push Not at hJ_lo; have hj_lt : y' j < J j := by linarith
    have := kkt_marginal_le hJ hR_deriv hy'mem hy'max hij hi_pos hj_lt
    have := hR_anti j ⟨le_rfl, (hJ j).2⟩ ⟨hJ_case.le, hySj_M⟩ hJ_case
    have := deriv_nonneg_on_max ((hy'_box j).1.trans_lt hj_lt) (hJ j).2 (hR_conc j) (hR_max j)
      (hR_deriv j) (hy'_box j)
    have hslope_lt := (conc_slope_le (hR_conc j).concaveOn (hy'_box j) ⟨(hJ j).1, le_rfl⟩
      ⟨by linarith [(hy'_box j).1], hJ_lo.le⟩ ⟨(hJ j).1, le_rfl⟩ hj_lt hJ_lo (by linarith)
      le_rfl).trans_lt ((hR_conc j).slope_lt_of_hasDerivWithinAt (hy'_box j) ⟨(hJ j).1, le_rfl⟩
      hj_lt (hderiv_sub j (y' j) (hy'_box j)))
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hJ_lo)] at hslope_lt; nlinarith
  linarith

/-- **One-sided rounding bound for separable unimodal optimization**. -/
theorem one_sided_rounding_bound :
    (∀ i, (yStar i : ℝ) < y' i + 1) ∨ (∀ i, y' i - 1 < (yStar i : ℝ)) :=
  one_sided_of_no_opp (not_exists_opposite_overshoot hJ hR_deriv hR_conc hR_max hR_anti hy'mem
    hy'max hyStar_mem hyStar_max)

/-- **Sharp `|ι| - 1` proximity bound for separable unimodal optimization**. -/
theorem proximity_bound_of_two_le_card (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    |(yStar i : ℝ) - y' i| < (Fintype.card ι : ℝ) - 1 :=
  prox_of_no_opp (by rw [← Int.cast_sum, (mem_simplexIntegerSet_iff.mp hyStar_mem).2,
    (mem_continuousBoxSimplex_iff.mp hy'mem).2]; simp) (not_exists_opposite_overshoot hJ
    hR_deriv hR_conc hR_max hR_anti hy'mem hy'max hyStar_mem hyStar_max) hcard i

/-- **Exact floor-or-ceiling theorem for two-coordinate unimodal optimization**. -/
theorem exact_floor_ceil_of_card_eq_two (hcard : Fintype.card ι = 2) (i : ι) :
    yStar i = ⌊y' i⌋ ∨ yStar i = ⌈y' i⌉ := by
  have hprox := proximity_bound_of_two_le_card hJ hR_deriv hR_conc hR_max hR_anti hy'mem hy'max
    hyStar_mem hyStar_max (by omega) i
  rw [hcard] at hprox; norm_num at hprox; exact eq_floor_or_ceil hprox
end UnimodalTheorems
end UnimodalProximity

section StrictConvexDualProximity
variable {ι : Type*}
/-- Continuous nonnegative simplex `{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = b}`. -/
def nonnegSimplex [Fintype ι] (b : ℝ) : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = b}

theorem nonnegSimplex_def [Fintype ι] (b : ℝ) :
    nonnegSimplex b = {x | (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = b} := by rfl

@[simp, grind =] theorem mem_nonnegSimplex_iff [Fintype ι] {b : ℝ} {x : ι → ℝ} :
    x ∈ nonnegSimplex b ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i = b := by rfl

/-- Integer nonnegative simplex `{m : ι → ℤ | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = K}`. -/
def nonnegIntegerSimplex [Fintype ι] (K : ℕ) : Set (ι → ℤ) :=
  {m | (∀ i, 0 ≤ m i) ∧ ∑ i : ι, m i = (K : ℤ)}

theorem nonnegIntegerSimplex_def [Fintype ι] (K : ℕ) :
    nonnegIntegerSimplex K = {m | (∀ i, 0 ≤ m i) ∧ ∑ i : ι, m i = (K : ℤ)} := by rfl

@[simp, grind =] theorem mem_nonnegIntegerSimplex_iff [Fintype ι] {K : ℕ} {m : ι → ℤ} :
    m ∈ nonnegIntegerSimplex K ↔ (∀ i, 0 ≤ m i) ∧ ∑ i : ι, m i = (K : ℤ) := by rfl

private lemma conv_mid_lt {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) (u : ℝ) :
    g (u + 1 / 2) < (1 / 2 : ℝ) * g u + (1 / 2 : ℝ) * g (u + 1) := by
  have hs := hg.2 (mem_univ u) (mem_univ (u + 1)) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (u + 1) = u + 1 / 2 by simp [smul_eq_mul]; ring] at hs
  simpa [smul_eq_mul] using hs

private lemma conv_step_lt {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) {u w : ℝ}
    (huw : u + 1 ≤ w) : g (u + 1) - g u < 2 * (g w - g (w - 1 / 2)) := by
  have hmid := conv_mid_lt hg (w - 1)
  rw [show w - 1 + 1 / 2 = w - 1 / 2 by ring, sub_add_cancel] at hmid
  have hm := conv_slope_le hg.convexOn (mem_univ u) (mem_univ (u + 1)) (mem_univ (w - 1))
    (mem_univ w) (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [slope_def_field, add_sub_cancel_left, sub_sub_cancel, div_one] at hm; linarith

private lemma conv_half_lt {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) {w v : ℝ}
    (hwv : w ≤ v - 1) : 2 * (g (w + 1 / 2) - g w) < g v - g (v - 1) := by
  have hmid := conv_mid_lt hg w
  have hm := conv_slope_le hg.convexOn (mem_univ w) (mem_univ (w + 1)) (mem_univ (v - 1))
    (mem_univ v) (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [slope_def_field, add_sub_cancel_left, sub_sub_cancel, div_one] at hm; linarith
section StrictConvexTheorems
variable [Fintype ι] {f : ι → ℝ → ℝ} {K : ℕ} (hf : ∀ i, StrictConvexOn ℝ univ (f i))
  {x' : ι → ℝ} (hx'mem : x' ∈ nonnegSimplex (K : ℝ))
  (hx'min : IsMinOn (fun x ↦ ∑ i : ι, f i (x i)) (nonnegSimplex (K : ℝ)) x')
  {mStar : ι → ℤ} (hmStar_mem : mStar ∈ nonnegIntegerSimplex K)
  (hmStar_min : IsMinOn (fun m : ι → ℤ ↦ ∑ i : ι, f i (m i : ℝ)) (nonnegIntegerSimplex K) mStar)
include hf hx'mem hx'min hmStar_mem hmStar_min

/-- **No opposite overshoots for separable strictly convex minimization**. -/
theorem not_exists_opposite_overshoot_strictConvex :
    ¬ ∃ i j : ι, (mStar i : ℝ) ≤ x' i - 1 ∧ x' j + 1 ≤ (mStar j : ℝ) := by
  classical
  rintro ⟨i, j, hi, hj⟩; have hij : i ≠ j := fun h ↦ by subst h; linarith
  rcases mem_nonnegSimplex_iff.mp hx'mem with ⟨hx'0, hx'sum⟩
  rcases mem_nonnegIntegerSimplex_iff.mp hmStar_mem with ⟨hmS0, hmSsum⟩
  let x1 := pairUpd i j (x' i - 1 / 2) (x' j + 1 / 2) x'
  let m1 := pairUpd i j (mStar i + 1) (mStar j - 1) mStar
  have hx₁ : x1 ∈ nonnegSimplex (K : ℝ) := mem_nonnegSimplex_iff.mpr ⟨fun k ↦ by
    dsimp [x1, pairUpd]; split_ifs with hki hkj
    · subst hki; have : (0 : ℝ) ≤ mStar k := Int.cast_nonneg (hmS0 k); linarith
    · subst hkj; linarith [hx'0 k]
    · exact hx'0 k, (sum_pairUpd_eq hij (by ring)).trans hx'sum⟩
  have hm₁ : m1 ∈ nonnegIntegerSimplex K := mem_nonnegIntegerSimplex_iff.mpr ⟨fun k ↦ by
    dsimp [m1, pairUpd]; split_ifs with hki hkj
    · subst hki; have := hmS0 k; omega
    · subst hkj; suffices 1 ≤ mStar k by omega
      exact_mod_cast (by linarith [hx'0 k] : (1 : ℝ) ≤ mStar k)
    · exact hmS0 k, (sum_pairUpd_eq hij (by ring)).trans hmSsum⟩
  have hxmin := hx'min hx₁; have hmmin := hmStar_min hm₁; dsimp [x1, m1] at hxmin hmmin
  have := sum_pairUpd hij f x' (x' i - 1 / 2) (x' j + 1 / 2)
  have hm_up := sum_pairUpd hij (fun k (v : ℤ) ↦ f k (v : ℝ)) mStar (mStar i + 1) (mStar j - 1)
  push_cast at hm_up
  linarith [conv_step_lt (hf i) (by linarith : (mStar i : ℝ) + 1 ≤ x' i),
    conv_half_lt (hf j) (by linarith : x' j ≤ (mStar j : ℝ) - 1)]

/-- **One-sided rounding bound for separable strictly convex minimization**. -/
theorem one_sided_rounding_bound_strictConvex :
    (∀ i, (mStar i : ℝ) < x' i + 1) ∨ (∀ i, x' i - 1 < (mStar i : ℝ)) :=
  one_sided_of_no_opp (not_exists_opposite_overshoot_strictConvex hf hx'mem hx'min hmStar_mem
    hmStar_min)

/-- **Sharp `|ι| - 1` proximity bound for separable strictly convex minimization**. -/
theorem proximity_bound_strictConvex_of_two_le_card (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    |(mStar i : ℝ) - x' i| < (Fintype.card ι : ℝ) - 1 :=
  prox_of_no_opp (by rw [← Int.cast_sum, (mem_nonnegIntegerSimplex_iff.mp hmStar_mem).2,
    (mem_nonnegSimplex_iff.mp hx'mem).2]; simp) (not_exists_opposite_overshoot_strictConvex
    hf hx'mem hx'min hmStar_mem hmStar_min) hcard i

/-- **Exact floor-or-ceiling theorem for two-coordinate strictly convex minimization**. -/
theorem exact_floor_ceil_strictConvex_of_card_eq_two (hcard : Fintype.card ι = 2) (i : ι) :
    mStar i = ⌊x' i⌋ ∨ mStar i = ⌈x' i⌉ := by
  have hprox := proximity_bound_strictConvex_of_two_le_card hf hx'mem hx'min hmStar_mem hmStar_min
    (by omega) i
  rw [hcard] at hprox; norm_num at hprox; exact eq_floor_or_ceil hprox
end StrictConvexTheorems
end StrictConvexDualProximity

/-- Degree-4 strictly convex cost family on `Fin 3` witnessing floor/ceil failure at `|ι| = 3`. -/
noncomputable def cubicQuarticCounterObj (i : Fin 3) (x : ℝ) : ℝ :=
  if i = 0 then (x - 11 / 10) ^ 2
  else 100 * ((3 / 2 - x) ^ 4 + (46296 / 10000 : ℝ) * x) + x ^ 2 / 10

theorem cubicQuarticCounterObj_def (i : Fin 3) : cubicQuarticCounterObj i = fun x ↦
    if i = 0 then (x - 11 / 10) ^ 2
    else 100 * ((3 / 2 - x) ^ 4 + (46296 / 10000 : ℝ) * x) + x ^ 2 / 10 := by rfl

@[simp, grind =] theorem cubicQuarticCounterObj_apply (i : Fin 3) (x : ℝ) :
    cubicQuarticCounterObj i x = if i = 0 then (x - 11 / 10) ^ 2
      else 100 * ((3 / 2 - x) ^ 4 + (46296 / 10000 : ℝ) * x) + x ^ 2 / 10 := by rfl

/-- Continuous minimizer `![11 / 10, 9 / 20, 9 / 20]` on `Optimization.nonnegSimplex 2`. -/
noncomputable def cubicQuarticCounterCont : Fin 3 → ℝ := ![11 / 10, 9 / 20, 9 / 20]

theorem cubicQuarticCounterCont_def :
    cubicQuarticCounterCont = ![11 / 10, 9 / 20, 9 / 20] := by rfl

/-- Integer minimizer `![0, 1, 1]` on `Optimization.nonnegIntegerSimplex 2`. -/
def cubicQuarticCounterInt : Fin 3 → ℤ := ![0, 1, 1]

theorem cubicQuarticCounterInt_def : cubicQuarticCounterInt = ![0, 1, 1] := by rfl

private lemma hasDerivAt_quadShift (c a u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (x - a) ^ 2) (2 * c * (u - a)) u := by
  refine (((hasDerivAt_pow 2 (u - a)).comp u ((hasDerivAt_id u).sub_const a)).const_mul
    c).congr_deriv ?_; ring

private lemma hasDerivAt_cubicQuartic12 {i : Fin 3} (hi : i ≠ 0) (u : ℝ) :
    HasDerivAt (cubicQuarticCounterObj i)
      (100 * (-4 * (3 / 2 - u) ^ 3 + (46296 / 10000 : ℝ)) + u / 5) u := by
  rw [show cubicQuarticCounterObj i = fun x : ℝ ↦
      100 * ((3 / 2 - x) ^ 4 + (46296 / 10000 : ℝ) * x) + x ^ 2 / 10 by ext; simp [hi]]
  have h1 := (hasDerivAt_pow 4 (3 / 2 - u)).comp u
    (by simpa using (hasDerivAt_const u (3 / 2 : ℝ)).fun_sub (hasDerivAt_id u))
  refine (((h1.fun_add (by simpa using (hasDerivAt_id u).const_mul (46296 / 10000 : ℝ))).const_mul
    100).fun_add (by simpa using (hasDerivAt_pow 2 u).div_const (10 : ℝ))).congr_deriv ?_; ring

private lemma strictConvexOn_cubicQuartic12 {i : Fin 3} (hi : i ≠ 0) :
    StrictConvexOn ℝ univ (cubicQuarticCounterObj i) := by
  have hder := hasDerivAt_cubicQuartic12 hi
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u ↦
    (hder u).continuousAt) fun u v huv ↦ by
      rw [(hder u).deriv, (hder v).deriv]
      linarith [(Odd.strictMono_pow (by decide : Odd 3)) (by linarith : u - 3 / 2 < v - 3 / 2),
        show -4 * (3 / 2 - u) ^ 3 = 4 * (u - 3 / 2) ^ 3 by ring,
        show -4 * (3 / 2 - v) ^ 3 = 4 * (v - 3 / 2) ^ 3 by ring]

/-- Every coordinate objective `cubicQuarticCounterObj i` is strictly convex on `ℝ`. -/
theorem strictConvexOn_cubicQuarticCounterObj (i : Fin 3) :
    StrictConvexOn ℝ univ (cubicQuarticCounterObj i) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show cubicQuarticCounterObj 0 = fun x : ℝ ↦ 1 * (x - 11 / 10) ^ 2 by ext; simp]
    have hd := hasDerivAt_quadShift 1 (11 / 10)
    exact StrictMono.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u ↦
      (hd u).continuousAt) fun u v huv ↦ by rw [(hd u).deriv, (hd v).deriv]; linarith
  exacts [strictConvexOn_cubicQuartic12 (by decide), strictConvexOn_cubicQuartic12 (by decide)]

private lemma strictMin_of_deriv_zero {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) {x₀ : ℝ}
    (hder : HasDerivAt g 0 x₀) {y : ℝ} (hy : y ≠ x₀) : g x₀ < g y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have h := hg.slope_lt_of_hasDerivAt (mem_univ y) (mem_univ x₀) hlt hder
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at h; linarith
  have h := hg.lt_slope_of_hasDerivAt (mem_univ x₀) (mem_univ y) hgt hder
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at h; linarith

/-- `Optimization.cubicQuarticCounterCont` is the unique global minimizer on `nonnegSimplex 2`. -/
theorem isMinOn_cubicQuarticCounterCont :
    cubicQuarticCounterCont ∈ nonnegSimplex (2 : ℝ) ∧
      IsMinOn (fun x : Fin 3 → ℝ ↦ ∑ i, cubicQuarticCounterObj i (x i))
        (nonnegSimplex (2 : ℝ)) cubicQuarticCounterCont ∧
      ∀ y ∈ nonnegSimplex (2 : ℝ), IsMinOn (fun x : Fin 3 → ℝ ↦
        ∑ i, cubicQuarticCounterObj i (x i)) (nonnegSimplex (2 : ℝ)) y →
        y = cubicQuarticCounterCont := by
  have hmem : cubicQuarticCounterCont ∈ nonnegSimplex (2 : ℝ) := mem_nonnegSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [cubicQuarticCounterCont_def],
     by simp [Fin.sum_univ_three, cubicQuarticCounterCont_def]; norm_num⟩
  have hpt (i : Fin 3) {u : ℝ} (hu : u ≠ cubicQuarticCounterCont i) :
      cubicQuarticCounterObj i (cubicQuarticCounterCont i) < cubicQuarticCounterObj i u := by
    refine strictMin_of_deriv_zero (strictConvexOn_cubicQuarticCounterObj i) ?_ hu
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show cubicQuarticCounterObj 0 = fun x : ℝ ↦ 1 * (x - 11 / 10) ^ 2 by ext; simp]
      exact (hasDerivAt_quadShift 1 (11 / 10) _).congr_deriv
        (by simp [cubicQuarticCounterCont_def])
    all_goals refine (hasDerivAt_cubicQuartic12 (by decide) _).congr_deriv ?_
    all_goals simp [cubicQuarticCounterCont_def]; norm_num
  have hle (y : Fin 3 → ℝ) (i : Fin 3) := (eq_or_ne (y i) (cubicQuarticCounterCont i)).elim
    (fun h ↦ h ▸ le_rfl) fun h ↦ (hpt i h).le
  refine ⟨hmem, fun y _ ↦ Finset.sum_le_sum fun i _ ↦ hle y i,
    fun y _ hymin ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne; have hymin' := hymin hmem
  rw [Set.mem_ofPred_eq] at hymin'
  linarith [Finset.sum_lt_sum (fun i _ ↦ hle y i) ⟨i₀, Finset.mem_univ i₀, hpt i₀ hi₀⟩]

/-- `Optimization.cubicQuarticCounterInt` is the unique global integer minimizer on
`nonnegIntegerSimplex 2`. -/
theorem isMinOn_cubicQuarticCounterInt :
    cubicQuarticCounterInt ∈ nonnegIntegerSimplex 2 ∧
      IsMinOn (fun m : Fin 3 → ℤ ↦ ∑ i, cubicQuarticCounterObj i (m i : ℝ))
        (nonnegIntegerSimplex 2) cubicQuarticCounterInt ∧
      ∀ m ∈ nonnegIntegerSimplex 2, IsMinOn (fun m : Fin 3 → ℤ ↦
        ∑ i, cubicQuarticCounterObj i (m i : ℝ)) (nonnegIntegerSimplex 2) m →
        m = cubicQuarticCounterInt := by
  have hmem : cubicQuarticCounterInt ∈ nonnegIntegerSimplex 2 :=
    mem_nonnegIntegerSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hstrict : ∀ m ∈ nonnegIntegerSimplex 2, m ≠ cubicQuarticCounterInt →
      ∑ i, cubicQuarticCounterObj i (cubicQuarticCounterInt i : ℝ) <
        ∑ i, cubicQuarticCounterObj i (m i : ℝ) := by
    intro m hm hne; rcases mem_nonnegIntegerSimplex_iff.mp hm with ⟨hm0, hmsum⟩
    simp only [Fin.sum_univ_three] at hmsum; have := hm0 0; have := hm0 1; have := hm0 2
    rcases (by omega : m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1 ∨ m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0 ∨
        m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1 ∨ m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0 ∨
        m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0 ∨ m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact absurd (by ext i; fin_cases i <;> simp [cubicQuarticCounterInt_def, h0, h1, h2]) hne
    all_goals norm_num [Fin.sum_univ_three, cubicQuarticCounterObj_apply,
      cubicQuarticCounterInt_def, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hmem, fun m hm ↦ (eq_or_ne m _).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict m hm h).le,
    fun m hm hmmin ↦ by_contra fun hne ↦ ?_⟩
  have hmmin' := hmmin hmem; rw [Set.mem_ofPred_eq] at hmmin'; linarith [hstrict m hm hne]

/-- `cubicQuarticCounterInt 0 = 0` differs from `⌊cubicQuarticCounterCont 0⌋ = 1` and
`⌈cubicQuarticCounterCont 0⌉ = 2`. -/
theorem cubicQuarticCounterInt_ne_floor_ceil :
    cubicQuarticCounterInt 0 ≠ ⌊cubicQuarticCounterCont 0⌋ ∧
      cubicQuarticCounterInt 0 ≠ ⌈cubicQuarticCounterCont 0⌉ := by
  have h1 : ⌊cubicQuarticCounterCont 0⌋ = 1 :=
    Int.floor_eq_iff.mpr (by simp [cubicQuarticCounterCont_def]; constructor <;> norm_num)
  have h2 : ⌈cubicQuarticCounterCont 0⌉ = 2 :=
    Int.ceil_eq_iff.mpr (by simp [cubicQuarticCounterCont_def]; constructor <;> norm_num)
  rw [h1, h2]; simp [cubicQuarticCounterInt_def]

/-- Non-degenerate unimodal quadratic family on `Fin 2` witnessing joint satisfiability. -/
noncomputable def unimodalFin2WitnessObj (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then -2 * (x - 2) ^ 2 else -(x - 3) ^ 2

theorem unimodalFin2WitnessObj_def (i : Fin 2) : unimodalFin2WitnessObj i =
    fun x ↦ if i = 0 then -2 * (x - 2) ^ 2 else -(x - 3) ^ 2 := by rfl

@[simp, grind =] theorem unimodalFin2WitnessObj_apply (i : Fin 2) (x : ℝ) :
    unimodalFin2WitnessObj i x = if i = 0 then -2 * (x - 2) ^ 2 else -(x - 3) ^ 2 := by rfl

private lemma strictConcaveOn_negQuad {s : Set ℝ} (hs : Convex ℝ s) {c d : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ s (fun x : ℝ ↦ -c * (x - d) ^ 2) :=
  ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ by
    have hb1 : b = 1 - a := by linarith
    subst hb1
    have := mul_pos (mul_pos (mul_pos ha hb) hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have : a * (-c * (x - d) ^ 2) + (1 - a) * (-c * (y - d) ^ 2) - (-c * (a * x +
      (1 - a) * y - d) ^ 2) = -(a * (1 - a) * c * (x - y) ^ 2) := by ring
    simp only [smul_eq_mul]; linarith⟩

/-- Joint non-vacuity witness on `Fin 2` (`M = ![4, 4]`, `J = ![2, 3]`, `K = 3`,
`y' = ![4 / 3, 5 / 3]`, `y* = ![1, 2]`) for `Optimization.not_exists_opposite_overshoot`. -/
theorem unimodalFin2Witness_valid : let M : Fin 2 → ℕ := ![4, 4]; let J : Fin 2 → ℝ := ![2, 3]
    let dR : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then -4 * (x - 2) else -2 * (x - 3)
    let y' : Fin 2 → ℝ := ![4 / 3, 5 / 3]; let yStar : Fin 2 → ℤ := ![1, 2]
    (∀ i, 0 ≤ J i ∧ J i ≤ (M i : ℝ)) ∧ (∀ i, ∀ u ∈ Icc 0 (M i : ℝ),
      HasDerivWithinAt (unimodalFin2WitnessObj i) (dR i u) (Icc 0 (M i : ℝ)) u) ∧
    (∀ i, StrictConcaveOn ℝ (Icc 0 (J i)) (unimodalFin2WitnessObj i)) ∧
    (∀ i, IsMaxOn (unimodalFin2WitnessObj i) (Icc 0 (J i)) (J i)) ∧
    (∀ i, StrictAntiOn (unimodalFin2WitnessObj i) (Icc (J i) (M i : ℝ))) ∧
    y' ∈ continuousBoxSimplex J (3 : ℝ) ∧ IsMaxOn (fun y ↦ ∑ i : Fin 2,
      unimodalFin2WitnessObj i (y i)) (continuousBoxSimplex J (3 : ℝ)) y' ∧
    yStar ∈ simplexIntegerSet M 3 ∧ IsMaxOn (fun y : Fin 2 → ℤ ↦ ∑ i : Fin 2,
      unimodalFin2WitnessObj i (y i : ℝ)) (simplexIntegerSet M 3) yStar := by
  intro M J dR y' yStar
  have hf0 : unimodalFin2WitnessObj 0 = fun x : ℝ ↦ -2 * (x - 2) ^ 2 := by ext; simp
  have hf1 : unimodalFin2WitnessObj 1 = fun x : ℝ ↦ -1 * (x - 3) ^ 2 := by ext; simp
  have hi2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [J, M], fun i u _ ↦ ?_, fun i ↦ ?_, fun i x _ ↦ ?_,
    fun i x hx y hy hxy ↦ ?_, mem_continuousBoxSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;>
      norm_num [y', J], by simp [Fin.sum_univ_two, y']; norm_num⟩, ?_,
    mem_simplexIntegerSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [yStar, M], by decide⟩, ?_⟩
  · rcases hi2 i with rfl | rfl <;> dsimp [dR] <;> [rw [hf0]; rw [hf1]] <;>
      [simpa using ((hasDerivAt_quadShift (-2) 2 u).congr_deriv (by ring)).hasDerivWithinAt;
        simpa using ((hasDerivAt_quadShift (-1) 3 u).congr_deriv (by ring)).hasDerivWithinAt]
  · rcases hi2 i with rfl | rfl <;> [rw [hf0]; rw [hf1]] <;>
      exact strictConcaveOn_negQuad (convex_Icc _ _) (by norm_num)
  · rcases hi2 i with rfl | rfl <;> dsimp [J] <;> [rw [hf0]; rw [hf1]] <;>
      [nlinarith [sq_nonneg (x - 2)]; nlinarith [sq_nonneg (x - 3)]]
  · rcases hi2 i with rfl | rfl <;> have := hx.1 <;> dsimp [J] at this <;>
      [rw [hf0]; rw [hf1]] <;> nlinarith
  · intro y hy; rw [Set.mem_ofPred_eq]; have hsum := (mem_continuousBoxSimplex_iff.mp hy).2
    simp only [Fin.sum_univ_two, unimodalFin2WitnessObj_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, y', Matrix.cons_val_zero, Matrix.cons_val_one] at *
    nlinarith [sq_nonneg (y 0 - 4 / 3)]
  · intro y hy; rw [Set.mem_ofPred_eq]; rcases mem_simplexIntegerSet_iff.mp hy with ⟨hyb, hys⟩
    rw [Fin.sum_univ_two] at hys; have := (hyb 0).1; have := (hyb 1).1
    rcases (by omega : y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 ∨ y 0 = 3) with h0 | h0 | h0 | h0 <;>
      simp [Fin.sum_univ_two, yStar, h0, show y 1 = 3 - y 0 by omega] <;> norm_num
end Optimization
