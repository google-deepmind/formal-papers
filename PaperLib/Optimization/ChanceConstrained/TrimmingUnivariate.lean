module

public import PaperLib.Optimization.ChanceConstrained.TrimmingAmbiguity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Continuous LP Reduction for Univariate Piecewise-Linear Sums over Trimmings Sets

Reusable univariate piecewise-linear convexity and continuous linear-programming strong duality for
expected sums of maxima of affine functions over trimmings-based 1-Wasserstein ambiguity sets in
`ChanceConstrained`:

1. **Univariate piecewise-linear sums**: `ChanceConstrained.sumMaxAffine`, continuity
   `ChanceConstrained.continuous_sumMaxAffine`, and global convexity
   `ChanceConstrained.convexOn_sumMaxAffine`.
2. **Continuous dual LP and exact strong duality**:
   `ChanceConstrained.IsTrimmingsUnivariateDualFeasible` and
   `ChanceConstrained.trimmingsUnivariateDualObj`, together with simultaneous primal/dual
   attainment
   (`ChanceConstrained.exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual`) and
   sup-inf identity (`ChanceConstrained.sSup_integral_sumMaxAffine_eq_sInf_univariateDual`) over
   `{zStar} × Set.Icc l u`.

## Main declarations

- `ChanceConstrained.sumMaxAffine`, `ChanceConstrained.sumMaxAffine_def`,
  `ChanceConstrained.continuous_sumMaxAffine`, `ChanceConstrained.convexOn_sumMaxAffine`.
- `ChanceConstrained.IsTrimmingsUnivariateDualFeasible`,
  `ChanceConstrained.isTrimmingsUnivariateDualFeasible_def`,
  `ChanceConstrained.isTrimmingsUnivariateDualFeasible_iff`,
  `ChanceConstrained.trimmingsUnivariateDualObj`,
  `ChanceConstrained.trimmingsUnivariateDualObj_def`,
  `ChanceConstrained.exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual`,
  `ChanceConstrained.sSup_integral_sumMaxAffine_eq_sInf_univariateDual`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

/-! ### Private distance and measure helpers -/

private abbrev AggPt (Z : Type*) := WithLp 1 (Z × ℝ)

private lemma prod_dist_eq_add_L1 {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 1 (α × β)) : dist x y = dist x.fst y.fst + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

private lemma abs_clamp_sub_le {l u ω y : ℝ} (hl : l ≤ u) (hy : y ∈ Set.Icc l u) :
    |max l (min ω u) - ω| ≤ |y - ω| := by
  rw [abs_le]; rcases lt_or_ge ω l with h1 | h1
  · rw [max_eq_left ((min_le_left _ _).trans h1.le), abs_of_nonneg (by linarith [hy.1])]
    exact ⟨by linarith [hy.1], by linarith [hy.1]⟩
  · rcases lt_or_ge u ω with h2 | h2
    · rw [min_eq_right h2.le, max_eq_right hl, abs_of_nonpos (by linarith [hy.2])]
      exact ⟨by linarith [hy.2], by linarith [hy.2]⟩
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma integrable_of_continuous_compact_supp {Ξ : Type*} [TopologicalSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {K : Set Ξ} (hK : IsCompact K)
    {Q : Measure Ξ} [IsFiniteMeasure Q] (hQK : Q Kᶜ = 0) {g : Ξ → ℝ} (hg : Continuous g) :
    Integrable g Q := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [Measure.measure_univ_eq_zero.mp (by simpa using hQK)]
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.measurable.aestronglyMeasurable C
      (by filter_upwards [mem_ae_iff.mpr hQK] with y hy; exact hC y hy)

/-! ### 1. Univariate piecewise-linear sums and continuous LP reduction -/

/-- Sum over `j : J` of pointwise maxima of affine functions `m j s * Ω + n j s` for `s : Fin (S
j)`, contributing `0` whenever `S j = 0`. -/
def sumMaxAffine {J : Type*} [Fintype J] (S : J → ℕ) (m n : ∀ j, Fin (S j) → ℝ) (Ω : ℝ) : ℝ :=
  ∑ j : J, if h : 0 < S j then
    have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
    Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0

/-- Definitional unfolding of `ChanceConstrained.sumMaxAffine`. -/
theorem sumMaxAffine_def {J : Type*} [Fintype J] (S : J → ℕ) (m n : ∀ j, Fin (S j) → ℝ) (Ω : ℝ) :
    sumMaxAffine S m n Ω = ∑ j : J, if h : 0 < S j then
      have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0 := rfl

/-- `ChanceConstrained.sumMaxAffine S m n` is continuous on `ℝ`. -/
theorem continuous_sumMaxAffine {J : Type*} [Fintype J] (S : J → ℕ)
    (m n : ∀ j, Fin (S j) → ℝ) : Continuous (sumMaxAffine S m n) := by
  rw [show sumMaxAffine S m n = _ from funext (sumMaxAffine_def S m n)]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_; by_cases h : 0 < S j
  · have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
    rw [show (fun Ω : ℝ ↦ if h' : 0 < S j then
        have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h'
        Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0) = fun Ω ↦
        Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) from
      funext fun _ ↦ by simp [h]]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun s _ ↦
      (continuous_const.mul continuous_id).add continuous_const
  · rw [show (fun Ω : ℝ ↦ if h' : 0 < S j then
        have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h'
        Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0) =
        fun _ ↦ 0 from funext fun _ ↦ by simp [h]]; exact continuous_const

private lemma convexOn_finset_sup'_univ {α : Type*} (t : Finset α) (ht : t.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ i ∈ t, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ t.sup' ht (fun i ↦ f i x)) := by classical
  induction t using Finset.induction_on with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · exact ((hf a (Finset.mem_insert_self a s)).sup (ih hs fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
        change max (f a x) (s.sup' hs fun i ↦ f i x) = (insert a s).sup' ht fun i ↦ f i x
        rw [Finset.sup'_insert hs]

/-- `ChanceConstrained.sumMaxAffine S m n` is convex on `Set.univ`. -/
theorem convexOn_sumMaxAffine {J : Type*} [Fintype J] (S : J → ℕ)
    (m n : ∀ j, Fin (S j) → ℝ) : ConvexOn ℝ Set.univ (sumMaxAffine S m n) := by
  have hterm : ∀ j : J, ConvexOn ℝ Set.univ (fun Ω : ℝ ↦ if h : 0 < S j then
      have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0) := fun j ↦ by
    by_cases h : 0 < S j
    · have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
      exact (convexOn_finset_sup'_univ Finset.univ Finset.univ_nonempty
        (fun s Ω ↦ m j s * Ω + n j s) fun s _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
          simp only [smul_eq_mul]
          have h1 : m j s * (a * x + b * y) + (a + b) * n j s =
              a * (m j s * x + n j s) + b * (m j s * y + n j s) := by ring
          rw [hab, one_mul] at h1; exact h1.le⟩).congr fun Ω _ ↦ by simp [h]
    · exact (convexOn_const (0 : ℝ) convex_univ).congr fun Ω _ ↦ by simp [h]
  have hsum : ∀ F : Finset J, ConvexOn ℝ Set.univ (fun Ω : ℝ ↦ ∑ j ∈ F, if h : 0 < S j then
      have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp h
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) else 0) := fun F ↦ by
    classical
    induction F using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert j F hj ih => simp_rw [Finset.sum_insert hj]; exact (hterm j).add ih
  exact (hsum Finset.univ).congr fun Ω _ ↦ (sumMaxAffine_def S m n Ω).symm

private lemma sumMaxAffine_eq_of_pos {J : Type*} [Fintype J] {S : J → ℕ} (hS : ∀ j, 0 < S j)
    (m n : ∀ j, Fin (S j) → ℝ) (Ω : ℝ) : sumMaxAffine S m n Ω = ∑ j : J,
      have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp (hS j)
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * Ω + n j s) := by
  rw [sumMaxAffine_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hS j]

private lemma sumMaxAffine_le_sum {J : Type*} [Fintype J] {S : J → ℕ} (hS : ∀ j, 0 < S j)
    {m n : ∀ j, Fin (S j) → ℝ} {Ω : ℝ} {t : J → ℝ} (ht : ∀ j s, m j s * Ω + n j s ≤ t j) :
    sumMaxAffine S m n Ω ≤ ∑ j, t j := by
  rw [sumMaxAffine_eq_of_pos hS]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have : Nonempty (Fin (S j)) := Fin.pos_iff_nonempty.mp (hS j)
  exact Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ht j s

/-- Feasibility predicate for the continuous dual linear program of univariate piecewise-linear
sums over `ChanceConstrained.trimmingsWassersteinBall`. -/
def IsTrimmingsUnivariateDualFeasible {Z J : Type*} [Dist Z] [Fintype J] {N : ℕ}
    (zStar : Z) (l u : ℝ) (ξ : Fin N → WithLp 1 (Z × ℝ)) (S : J → ℕ) (m n : ∀ j, Fin (S j) → ℝ)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → J → ℝ) : Prop :=
  0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * dist zStar (ξ i).fst) ∧
    (∀ i, (ξ i).snd < l → (∑ j, tLo i j) - lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) -
      lam * (u - (ξ i).snd) ≤ t i) ∧ (∀ i, u < (ξ i).snd → (∑ j, tLo i j) +
      lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) + lam * (u - (ξ i).snd) ≤ t i) ∧
    (∀ i, l ≤ (ξ i).snd → (ξ i).snd ≤ u → (∑ j, tHi i j) - lam * (u - (ξ i).snd) ≤ t i ∧
      (∑ j, tLo i j) + lam * (l - (ξ i).snd) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
    (∀ i j s, m j s * l + n j s ≤ tLo i j) ∧ (∀ i j s, m j s * u + n j s ≤ tHi i j) ∧
    (∀ i j s, m j s * (ξ i).snd + n j s ≤ tHat i j)

/-- Definitional unfolding of `ChanceConstrained.IsTrimmingsUnivariateDualFeasible`. -/
theorem isTrimmingsUnivariateDualFeasible_def {Z J : Type*} [Dist Z] [Fintype J] {N : ℕ}
    (zStar : Z) (l u : ℝ) (ξ : Fin N → WithLp 1 (Z × ℝ)) (S : J → ℕ) (m n : ∀ j, Fin (S j) → ℝ)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → J → ℝ) :
    IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat =
      (0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * dist zStar (ξ i).fst) ∧
        (∀ i, (ξ i).snd < l → (∑ j, tLo i j) - lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) -
          lam * (u - (ξ i).snd) ≤ t i) ∧ (∀ i, u < (ξ i).snd → (∑ j, tLo i j) +
          lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) + lam * (u - (ξ i).snd) ≤ t i) ∧
        (∀ i, l ≤ (ξ i).snd → (ξ i).snd ≤ u → (∑ j, tHi i j) - lam * (u - (ξ i).snd) ≤ t i ∧
          (∑ j, tLo i j) + lam * (l - (ξ i).snd) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
        (∀ i j s, m j s * l + n j s ≤ tLo i j) ∧ (∀ i j s, m j s * u + n j s ≤ tHi i j) ∧
        (∀ i j s, m j s * (ξ i).snd + n j s ≤ tHat i j)) := rfl

/-- Characterization of `ChanceConstrained.IsTrimmingsUnivariateDualFeasible`. -/
@[simp, grind =]
theorem isTrimmingsUnivariateDualFeasible_iff {Z J : Type*} [Dist Z] [Fintype J] {N : ℕ}
    {zStar : Z} {l u : ℝ} {ξ : Fin N → WithLp 1 (Z × ℝ)} {S : J → ℕ} {m n : ∀ j, Fin (S j) → ℝ}
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → J → ℝ} :
    IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat ↔
      0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * dist zStar (ξ i).fst) ∧
        (∀ i, (ξ i).snd < l → (∑ j, tLo i j) - lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) -
          lam * (u - (ξ i).snd) ≤ t i) ∧ (∀ i, u < (ξ i).snd → (∑ j, tLo i j) +
          lam * (l - (ξ i).snd) ≤ t i ∧ (∑ j, tHi i j) + lam * (u - (ξ i).snd) ≤ t i) ∧
        (∀ i, l ≤ (ξ i).snd → (ξ i).snd ≤ u → (∑ j, tHi i j) - lam * (u - (ξ i).snd) ≤ t i ∧
          (∑ j, tLo i j) + lam * (l - (ξ i).snd) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
        (∀ i j s, m j s * l + n j s ≤ tLo i j) ∧ (∀ i j s, m j s * u + n j s ≤ tHi i j) ∧
        (∀ i j s, m j s * (ξ i).snd + n j s ≤ tHat i j) := Iff.rfl

/-- Objective value of the continuous dual linear program for univariate piecewise-linear sums. -/
noncomputable def trimmingsUnivariateDualObj (N : ℕ) (α ρ lam θ : ℝ) (muBar : Fin N → ℝ) : ℝ :=
  lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, muBar i

/-- Definitional unfolding of `ChanceConstrained.trimmingsUnivariateDualObj`. -/
theorem trimmingsUnivariateDualObj_def (N : ℕ) (α ρ lam θ : ℝ) (muBar : Fin N → ℝ) :
    trimmingsUnivariateDualObj N α ρ lam θ muBar =
      lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, muBar i := rfl

private lemma convex_sub_affine_le_of_endpoints {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (d : ℝ → ℝ) {a b x lam T : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hda : f a - lam * d a ≤ T) (hdb : f b - lam * d b ≤ T)
    (haff : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → d (s * a + t * b) = s * d a + t * d b) :
    f x - lam * d x ≤ T := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa [le_antisymm hx.2 hx.1] using hda
  · have hden : 0 < b - a := sub_pos.mpr hlt
    let s := (b - x) / (b - a); let r := (x - a) / (b - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) hden.le
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx.1) hden.le
    have hsr : s + r = 1 := by dsimp [s, r]; field_simp [hden.ne']; ring
    have hcomb : s * a + r * b = x := by dsimp [s, r]; field_simp [hden.ne']; ring
    have hf_le : f x ≤ s * f a + r * f b := by
      simpa [smul_eq_mul, hcomb] using hf.2 (Set.mem_univ a) (Set.mem_univ b) hs0 hr0 hsr
    have hd_eq : d x = s * d a + r * d b := hcomb ▸ haff s r hs0 hr0 hsr
    calc _ ≤ s * (f a - lam * d a) + r * (f b - lam * d b) := by rw [hd_eq]; linarith
      _ ≤ s * T + r * T := add_le_add (mul_le_mul_of_nonneg_left hda hs0)
          (mul_le_mul_of_nonneg_left hdb hr0)
      _ = T := by rw [← add_mul, hsr, one_mul]

private lemma pointwise_dual_bound_of_mem_Icc {Z J : Type*} [PseudoMetricSpace Z] [Fintype J]
    {N : ℕ} {zStar : Z} {l u : ℝ} (hl : l ≤ u) {ξ : Fin N → AggPt Z}
    {S : J → ℕ} (hS : ∀ j, 0 < S j) {m n : ∀ j, Fin (S j) → ℝ}
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → J → ℝ}
    (hdual : IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat)
    (i : Fin N) {y : AggPt Z} (hy : y.fst = zStar ∧ y.snd ∈ Set.Icc l u) :
    sumMaxAffine S m n y.snd ≤ muBar i + θ + lam * dist y (ξ i) := by
  obtain ⟨_, _, hti, hlt, hgt, hmid, htLo, htHi, htHat⟩ := hdual
  have hfl := sumMaxAffine_le_sum hS (htLo i); have hfu := sumMaxAffine_le_sum hS (htHi i)
  have hfhat := sumMaxAffine_le_sum hS (htHat i); have hconv := convexOn_sumMaxAffine S m n
  have haffP : ∀ a b s r : ℝ, 0 ≤ s → 0 ≤ r → s + r = 1 → s * a + r * b - (ξ i).snd =
      s * (a - (ξ i).snd) + r * (b - (ξ i).snd) := fun a b s r _ _ hsr ↦ by
    rw [show s * a + r * b - (ξ i).snd = s * a + r * b - (s + r) * (ξ i).snd by rw [hsr, one_mul]]
    ring
  have haffN : ∀ a b s r : ℝ, 0 ≤ s → 0 ≤ r → s + r = 1 → (ξ i).snd - (s * a + r * b) =
      s * ((ξ i).snd - a) + r * ((ξ i).snd - b) := fun a b s r _ _ hsr ↦ by
    rw [show (ξ i).snd - (s * a + r * b) = (s + r) * (ξ i).snd - (s * a + r * b) by
      rw [hsr, one_mul]]; ring
  have hΩ : sumMaxAffine S m n y.snd - lam * |y.snd - (ξ i).snd| ≤ t i := by
    rcases lt_or_ge (ξ i).snd l with h1 | h1
    · have h1' := hlt i h1; rw [abs_of_pos (sub_pos.mpr (h1.trans_le hy.2.1))]
      exact convex_sub_affine_le_of_endpoints hconv (fun z ↦ z - (ξ i).snd) hl hy.2
        (by linarith [h1'.1]) (by linarith [h1'.2]) (haffP l u)
    · rcases lt_or_ge u (ξ i).snd with h2 | h2
      · have h2' := hgt i h2; rw [abs_of_neg (sub_neg.mpr (hy.2.2.trans_lt h2)), neg_sub]
        exact convex_sub_affine_le_of_endpoints hconv (fun z ↦ (ξ i).snd - z) hl hy.2
          (by linarith [h2'.1]) (by linarith [h2'.2]) (haffN l u)
      · have hmid' := hmid i h1 h2; rcases le_total y.snd (ξ i).snd with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact convex_sub_affine_le_of_endpoints hconv (fun z ↦ (ξ i).snd - z) h1 ⟨hy.2.1, hle⟩
            (by linarith [hmid'.2.1]) (by linarith [hmid'.2.2]) (haffN l (ξ i).snd)
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          exact convex_sub_affine_le_of_endpoints hconv (fun z ↦ z - (ξ i).snd) h2 ⟨hge, hy.2.2⟩
            (by linarith [hmid'.2.2]) (by linarith [hmid'.1]) (haffP (ξ i).snd u)
  rw [prod_dist_eq_add_L1, hy.1, Real.dist_eq]; linarith [hti i]

private lemma isCompact_aggSupport {Z : Type*} [TopologicalSpace Z] (zStar : Z) (l u : ℝ) :
    IsCompact {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} := by
  rw [show {y : AggPt Z | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} =
      WithLp.toLp 1 '' ({zStar} ×ˢ Set.Icc l u) from by
    ext y; simp only [mem_ofPred_eq, mem_image, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(zStar, y.snd), ⟨rfl, h2⟩, by cases y; cases h1; rfl⟩,
      fun ⟨⟨z, w⟩, ⟨hz, hw⟩, hy⟩ ↦ by subst hy; exact ⟨hz, hw⟩⟩]
  exact (isCompact_singleton.prod isCompact_Icc).image (WithLp.prod_continuous_toLp 1 Z ℝ)

private lemma trimmingsUnivariate_weak_duality {Z J : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] [Fintype J] {N : ℕ}
    {zStar : Z} {l u α ρ : ℝ} (hl : l ≤ u) (hρ : 0 ≤ ρ)
    {ξ : Fin N → AggPt Z} {S : J → ℕ} (hS : ∀ j, 0 < S j)
    {m n : ∀ j, Fin (S j) → ℝ} {Q : Measure (AggPt Z)}
    (hQ : Q ∈ trimmingsWassersteinBall α {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ξ ρ)
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → J → ℝ}
    (hdual : IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat) :
    ∫ y, sumMaxAffine S m n y.snd ∂Q ≤ trimmingsUnivariateDualObj N α ρ lam θ muBar := by
  obtain ⟨_, _, hQS, B, ⟨b, hb, rfl⟩, hW⟩ := hQ
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hb.domain_pos_le.1
  have hK_S := isCompact_aggSupport zStar l u
  let φ : AggPt Z → ℝ := fun x ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ muBar i + θ + lam * dist x (ξ i))
  have hφ_cont : Continuous φ := Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))
  have hφ_intQ := integrable_of_continuous_compact_supp hK_S hQS hφ_cont
  have hf_le_φ : ∫ y, sumMaxAffine S m n y.snd ∂Q ≤ ∫ y, φ y ∂Q := integral_mono_ae
    (integrable_of_continuous_compact_supp hK_S hQS
      ((continuous_sumMaxAffine S m n).comp (WithLp.continuous_snd 1 Z ℝ))) hφ_intQ
    (by
      filter_upwards [mem_ae_iff.mpr hQS] with y hy
      exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
        pointwise_dual_bound_of_mem_Icc hl hS hdual i hy)
  have hφ_lip : ∀ x y : AggPt Z, φ x - φ y ≤ lam * dist x y := fun x y ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin N ↦ muBar i + θ + lam * dist y (ξ i))
    nlinarith [hdual.1, hi, Finset.inf'_le (fun j : Fin N ↦ muBar j + θ + lam * dist x (ξ j))
      (Finset.mem_univ i), dist_triangle x y (ξ i)]
  have hW_diff : ∫ y, φ y ∂Q - ∫ x, φ x ∂finiteProbMeasure ξ b ≤ lam * ρ := by
    rcases eq_or_lt_of_le hdual.1 with hlam0 | hlam_pos
    · let x₀ : AggPt Z := WithLp.toLp 1 (zStar, l)
      have hφeq : φ = fun _ ↦ φ x₀ := funext fun x ↦ le_antisymm
        (by simpa [← hlam0] using hφ_lip x x₀) (by simpa [← hlam0] using hφ_lip x₀ x)
      have := isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec
      rw [hφeq, integral_const, integral_const]; simp [← hlam0]
    · have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
      have hlip : LipschitzWith 1 (fun x : AggPt Z ↦ lam⁻¹ * φ x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]; constructor
          · rw [← mul_sub]; exact (mul_le_mul_of_nonneg_left (hφ_lip x y) hinv.le).trans_eq
              (by field_simp)
          · rw [← mul_sub, dist_comm x y]; exact (mul_le_mul_of_nonneg_left (hφ_lip y x)
              hinv.le).trans_eq (by field_simp)
      have hKR := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hlip (hφ_intQ.const_mul lam⁻¹) ((integrable_finiteProbMeasure ξ b φ).const_mul lam⁻¹)
      have hWQ : TauCeti.wassersteinEDist 1 Q (finiteProbMeasure ξ b) ≤ ENNReal.ofReal ρ := by
        rwa [TauCeti.wassersteinEDist_comm measurable_edist]
      simp only [integral_const_mul, ← mul_sub] at hKR
      have hreal := (ENNReal.ofReal_le_ofReal_iff hρ).mp (hKR.trans hWQ)
      calc _ = lam * (lam⁻¹ * (∫ y, φ y ∂Q - ∫ x, φ x ∂finiteProbMeasure ξ b)) := by field_simp
        _ ≤ lam * ρ := mul_le_mul_of_nonneg_left hreal hlam_pos.le
  have hB_int : ∫ x, φ x ∂finiteProbMeasure ξ b ≤ θ + ((N : ℝ) * α)⁻¹ * ∑ i, muBar i := by
    rw [integral_finiteProbMeasure ξ hb.nonneg φ]
    have hpt : ∀ i : Fin N, b i * φ (ξ i) ≤ b i * θ + ((N : ℝ) * α)⁻¹ * muBar i := fun i ↦ by
      have hφi : φ (ξ i) ≤ muBar i + θ := (Finset.inf'_le (fun j : Fin N ↦
        muBar j + θ + lam * dist (ξ i) (ξ j)) (Finset.mem_univ i)).trans_eq (by simp)
      linarith [mul_le_mul_of_nonneg_left hφi (hb.nonneg i),
        mul_le_mul_of_nonneg_right (hb.le_bound i) (hdual.2.1 i)]
    calc _ = ∑ i : Fin N, b i * φ (ξ i) := by simp [smul_eq_mul]
      _ ≤ ∑ i : Fin N, (b i * θ + ((N : ℝ) * α)⁻¹ * muBar i) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = θ + ((N : ℝ) * α)⁻¹ * ∑ i : Fin N, muBar i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hb.sum_eq_one, one_mul]
  rw [trimmingsUnivariateDualObj_def]; linarith

/-- **Simultaneous attainment and strong LP duality for univariate piecewise-linear sums**: over a
second-countable Borel metric space `Z`, for `0 < N`, `0 < α ≤ 1`, `l ≤ u`, `∀ j, 0 < S j`, and
`minTransportBudget α ξ S_agg ≤ ρ`, there exist an optimal distribution `Q* ∈
trimmingsWassersteinBall α S_agg ξ ρ` attaining the supremal expected value and a continuous dual
LP solution attaining the infimal dual objective, with equal objective values. -/
theorem exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual
    {Z J : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype J] {N : ℕ} (hN : 0 < N) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (zStar : Z) {l u : ℝ} (hl : l ≤ u) (ξ : Fin N → WithLp 1 (Z × ℝ))
    {S : J → ℕ} (hS : ∀ j, 0 < S j) (m n : ∀ j, Fin (S j) → ℝ)
    (hρ : minTransportBudget α ξ {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ≤ ρ) :
    ∃ (QStar : Measure (WithLp 1 (Z × ℝ))) (lam θ : ℝ) (muBar t : Fin N → ℝ)
      (tLo tHi tHat : Fin N → J → ℝ),
      QStar ∈ trimmingsWassersteinBall α {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ξ ρ ∧
      IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat ∧
      IsGreatest ((fun Q ↦ ∫ y, sumMaxAffine S m n y.snd ∂Q) ''
        trimmingsWassersteinBall α {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ξ ρ)
        (∫ y, sumMaxAffine S m n y.snd ∂QStar) ∧
      IsLeast {val : ℝ | ∃ (lam' θ' : ℝ) (muBar' t' : Fin N → ℝ) (tLo' tHi' tHat' : Fin N → J → ℝ),
        IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam' θ' muBar' t' tLo' tHi' tHat' ∧
        val = trimmingsUnivariateDualObj N α ρ lam' θ' muBar'}
        (trimmingsUnivariateDualObj N α ρ lam θ muBar) ∧
      ∫ y, sumMaxAffine S m n y.snd ∂QStar = trimmingsUnivariateDualObj N α ρ lam θ muBar := by
  classical
  let S_agg : Set (AggPt Z) := {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u}
  have hρ0 : 0 ≤ ρ := (minTransportBudget_nonneg α ξ S_agg).trans hρ
  have hSne : S_agg.Nonempty := ⟨WithLp.toLp 1 (zStar, l), rfl, le_rfl, hl⟩
  have hS_closed : IsClosed S_agg := (isClosed_singleton.preimage
    (WithLp.continuous_fst 1 Z ℝ)).inter (isClosed_Icc.preimage (WithLp.continuous_snd 1 Z ℝ))
  let colSample : Fin N ⊕ Fin N ⊕ {i : Fin N // l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u} → Fin N :=
    fun c ↦ match c with | .inl i => i | .inr (.inl i) => i | .inr (.inr i) => i.val
  let colPoint : Fin N ⊕ Fin N ⊕ {i : Fin N // l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u} → ℝ :=
    fun c ↦ match c with | .inl _ => l | .inr (.inl _) => u | .inr (.inr i) => (ξ i.val).snd
  have hcol_mem : ∀ c, colPoint c ∈ Set.Icc l u := fun c ↦ match c with
    | .inl _ => ⟨le_rfl, hl⟩ | .inr (.inl _) => ⟨hl, le_rfl⟩ | .inr (.inr i) => i.property
  let A : Matrix (Fin N ⊕ Fin N ⊕ {i : Fin N // l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u})
      (Unit ⊕ Unit ⊕ Unit ⊕ Fin N) ℝ := Matrix.of fun c v ↦ match v with
    | .inl () => dist zStar (ξ (colSample c)).fst + |colPoint c - (ξ (colSample c)).snd|
    | .inr (.inl ()) => 1 | .inr (.inr (.inl ())) => -1
    | .inr (.inr (.inr i)) => if colSample c = i then 1 else 0
  let bLP := fun c ↦ sumMaxAffine S m n (colPoint c)
  let cLP : Unit ⊕ Unit ⊕ Unit ⊕ Fin N → ℝ := fun v ↦ match v with
    | .inl () => ρ | .inr (.inl ()) => 1 | .inr (.inr (.inl ())) => -1
    | .inr (.inr (.inr _)) => ((N : ℝ) * α)⁻¹
  have hAx : ∀ x c, (A *ᵥ x) c = x (.inl ()) * (dist zStar (ξ (colSample c)).fst +
      |colPoint c - (ξ (colSample c)).snd|) + (x (.inr (.inl ())) - x (.inr (.inr (.inl ())))) +
      x (.inr (.inr (.inr (colSample c)))) := fun x c ↦ by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  have hAT0 : ∀ p, (Aᵀ *ᵥ p) (.inl ()) = ∑ c, p c * (dist zStar (ξ (colSample c)).fst +
      |colPoint c - (ξ (colSample c)).snd|) := fun _ ↦ by
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  have hAT1 : ∀ p, (Aᵀ *ᵥ p) (.inr (.inl ())) = ∑ c, p c := fun _ ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hAT2 : ∀ p, (Aᵀ *ᵥ p) (.inr (.inr (.inl ()))) = -∑ c, p c := fun _ ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hAT3 : ∀ p i, (Aᵀ *ᵥ p) (.inr (.inr (.inr i))) = ∑ c, if colSample c = i then p c else 0 :=
    fun _ _ ↦ by simp [A, Matrix.mulVec, dotProduct]
  have hc_dot : ∀ x, cLP ⬝ᵥ x = trimmingsUnivariateDualObj N α ρ (x (.inl ()))
      (x (.inr (.inl ())) - x (.inr (.inr (.inl ())))) (fun i ↦ x (.inr (.inr (.inr i)))) :=
    fun x ↦ by simp only [cLP, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      trimmingsUnivariateDualObj_def, one_mul, neg_mul, ← Finset.mul_sum]; ring
  have hP_feas : ∃ x, LinearProgramming.IsIneqPrimalFeasible A bLP x := by
    let M : ℝ := Finset.univ.sup' ⟨.inl ⟨0, hN⟩, Finset.mem_univ _⟩ bLP
    refine ⟨fun v ↦ match v with
      | .inl () => 0 | .inr (.inl ()) => max M 0
      | .inr (.inr (.inl ())) => max (-M) 0 | .inr (.inr (.inr _)) => 0,
      fun c ↦ ?_, fun v ↦ by rcases v with _ | _ | _ | i <;> simp⟩
    rw [hAx]; have hsub : max M 0 - max (-M) 0 = M := by rcases le_total M 0 with h | h <;> simp [h]
    simpa [hsub] using Finset.le_sup' bLP (Finset.mem_univ c)
  have hD_feas : ∃ p, LinearProgramming.IsIneqDualFeasible A cLP p := by
    let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S_agg
    let σ : Equiv.Perm (Fin N) := Tuple.sort d
    let w : Fin N → ℝ := fun i ↦ minTransportWeights N α (σ.symm i)
    have hw_orig := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
    have hw : IsEmpiricalTrimmingWeights α w := ⟨fun i ↦ ⟨hw_orig.nonneg _, hw_orig.le_bound _⟩,
      (Equiv.sum_comp σ.symm (minTransportWeights N α)).trans hw_orig.sum_eq_one⟩
    have hbudget : ∑ i : Fin N, w i * d i = minTransportBudget α ξ S_agg := by
      rw [minTransportBudget_eq_formula hN hα0 hα1 ξ hSne hS_closed.measurableSet,
        minTransportBudgetFormula_def]
      exact (Equiv.sum_comp σ fun i ↦ w i * d i).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by simp [w, d, σ])
    let clamp : ℝ → ℝ := fun ω ↦ max l (min ω u)
    have hd_ge : ∀ i : Fin N, dist zStar (ξ i).fst + |clamp (ξ i).snd - (ξ i).snd| ≤ d i :=
      fun i ↦ (Metric.le_infDist hSne).mpr fun y hy ↦ by
        rw [prod_dist_eq_add_L1, hy.1, dist_comm zStar (ξ i).fst, Real.dist_eq,
          abs_sub_comm (ξ i).snd y.snd]; exact add_le_add le_rfl (abs_clamp_sub_le hl hy.2)
    let p₀ : Fin N ⊕ Fin N ⊕ {i : Fin N // l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u} → ℝ := fun c ↦
      match c with
      | .inl i => if (ξ i).snd < l then w i else 0
      | .inr (.inl i) => if u < (ξ i).snd then w i else 0 | .inr (.inr i) => w i.val
    have hp₀_nonneg : ∀ c, 0 ≤ p₀ c := by rintro (i | i | i) <;> dsimp [p₀] <;>
      first | (split_ifs <;> [exact hw.nonneg i; exact le_rfl]) | exact hw.nonneg i.val
    have hp₀_fiber : ∀ i : Fin N, (∑ c, if colSample c = i then p₀ c else 0) = w i := fun i ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [colSample, p₀]
      have hsub : (∑ x : {k : Fin N // l ≤ (ξ k).snd ∧ (ξ k).snd ≤ u},
          if x.val = i then w x.val else 0) = if l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u then w i else 0 := by
        by_cases h : l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u
        · simp only [h]; rw [Finset.sum_eq_single ⟨i, h⟩]
          · simp
          · intro x _ hx; split_ifs with h' <;> [exact absurd (Subtype.ext h') hx; rfl]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with h' <;> [exact absurd (h' ▸ x.property) h; rfl]
      rw [hsub]; rcases lt_or_ge (ξ i).snd l with h1 | h1
      · simp [h1, show ¬ u < (ξ i).snd by linarith,
          show ¬ (l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u) from fun hc ↦ (not_le_of_gt h1) hc.1]
      · rcases lt_or_ge u (ξ i).snd with h2 | h2
        · simp [not_lt_of_ge h1, h2,
            show ¬ (l ≤ (ξ i).snd ∧ (ξ i).snd ≤ u) from fun hc ↦ (not_le_of_gt h2) hc.2]
        · simp [not_lt_of_ge h1, not_lt_of_ge h2, h1, h2]
    have hp₀_sum : ∑ c, p₀ c = 1 := by
      rw [show (∑ c, p₀ c) = ∑ i : Fin N, ∑ c, if colSample c = i then p₀ c else 0 from by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ by simp]
      simp_rw [hp₀_fiber]; exact hw.sum_eq_one
    have hp₀_cost : ∑ c, p₀ c *
        (dist zStar (ξ (colSample c)).fst + |colPoint c - (ξ (colSample c)).snd|) ≤ ρ := by
      simp_rw [show ∀ c, p₀ c * (dist zStar (ξ (colSample c)).fst + |colPoint c -
          (ξ (colSample c)).snd|) = p₀ c * (dist zStar (ξ (colSample c)).fst +
          |clamp (ξ (colSample c)).snd - (ξ (colSample c)).snd|) from by
        rintro (i | i | i) <;> dsimp [p₀, colSample, colPoint, clamp]
        · split_ifs with h1 <;> [rw [min_eq_left (h1.le.trans hl), max_eq_left h1.le]; simp]
        · split_ifs with h2 <;> [rw [min_eq_right h2.le, max_eq_right hl]; simp]
        · rw [min_eq_left i.property.2, max_eq_right i.property.1]]
      rw [show (∑ c, p₀ c * (dist zStar (ξ (colSample c)).fst +
            |clamp (ξ (colSample c)).snd - (ξ (colSample c)).snd|)) =
          ∑ i : Fin N, w i * (dist zStar (ξ i).fst + |clamp (ξ i).snd - (ξ i).snd|) from by
        calc _ = ∑ c, ∑ i : Fin N, if colSample c = i then p₀ c * (dist zStar (ξ i).fst +
                |clamp (ξ i).snd - (ξ i).snd|) else 0 := Finset.sum_congr rfl fun c _ ↦ by simp
          _ = ∑ i : Fin N, (∑ c, if colSample c = i then p₀ c else 0) * (dist zStar (ξ i).fst +
                |clamp (ξ i).snd - (ξ i).snd|) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
          _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [hp₀_fiber i]]
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd_ge i)
        (hw.nonneg i)).trans (hbudget.symm ▸ hρ)
    refine ⟨p₀, fun v ↦ ?_, hp₀_nonneg⟩
    rcases v with _ | _ | _ | i <;> [rw [hAT0]; rw [hAT1]; rw [hAT2]; rw [hAT3, hp₀_fiber]]
    · exact hp₀_cost
    · exact hp₀_sum.le
    · exact neg_le_neg hp₀_sum.ge
    · exact hw.le_bound i
  obtain ⟨xStar, pStar, hxStar, hpStar, hEq_LP⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  let lamStar := xStar (.inl ())
  let θStar := xStar (.inr (.inl ())) - xStar (.inr (.inr (.inl ())))
  let muBarStar := fun i ↦ xStar (.inr (.inr (.inr i)))
  let tStar := fun i ↦ muBarStar i + θStar + lamStar * dist zStar (ξ i).fst
  have hneS : ∀ j, Nonempty (Fin (S j)) := fun j ↦ Fin.pos_iff_nonempty.mp (hS j)
  let supPt : ℝ → Fin N → J → ℝ := fun x _ j ↦
    have := hneS j; Finset.univ.sup' Finset.univ_nonempty (fun s ↦ m j s * x + n j s)
  let tLoStar := supPt l; let tHiStar := supPt u
  let tHatStar : Fin N → J → ℝ := fun i j ↦ supPt (ξ i).snd i j
  have hrow : ∀ c, sumMaxAffine S m n (colPoint c) ≤
      tStar (colSample c) + lamStar * |colPoint c - (ξ (colSample c)).snd| := fun c ↦ by
    have hle := hxStar.isIneqPrimalFeasible.le_mulVec c; rw [hAx] at hle
    dsimp only [tStar, lamStar, θStar, muBarStar, bLP] at hle ⊢; linarith
  have hdualStar : IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n
      lamStar θStar muBarStar tStar tLoStar tHiStar tHatStar := by
    refine ⟨hxStar.isIneqPrimalFeasible.nonneg (.inl ()),
      fun i ↦ hxStar.isIneqPrimalFeasible.nonneg (.inr (.inr (.inr i))), fun _ ↦ le_rfl, ?_, ?_, ?_,
      fun _ j s ↦ ?_, fun _ j s ↦ ?_, fun i j s ↦ ?_⟩
    · intro i hi; have h1 := hrow (.inl i); have h2 := hrow (.inr (.inl i))
      dsimp only [colSample, colPoint] at h1 h2; rw [abs_of_pos (sub_pos.mpr hi)] at h1
      rw [abs_of_pos (sub_pos.mpr (hi.trans_le hl))] at h2
      rw [← sumMaxAffine_eq_of_pos hS m n l, ← sumMaxAffine_eq_of_pos hS m n u]
      exact ⟨by linarith, by linarith⟩
    · intro i hi; have h1 := hrow (.inl i); have h2 := hrow (.inr (.inl i))
      dsimp only [colSample, colPoint] at h1 h2
      rw [abs_of_neg (sub_neg.mpr (hl.trans_lt hi))] at h1; rw [abs_of_neg (sub_neg.mpr hi)] at h2
      rw [← sumMaxAffine_eq_of_pos hS m n l, ← sumMaxAffine_eq_of_pos hS m n u]
      exact ⟨by linarith, by linarith⟩
    · intro i hli hui; have h1 := hrow (.inl i); have h2 := hrow (.inr (.inl i))
      have h3 := hrow (.inr (.inr ⟨i, hli, hui⟩)); dsimp only [colSample, colPoint] at h1 h2 h3
      rw [abs_of_nonpos (sub_nonpos.mpr hli)] at h1; rw [abs_of_nonneg (sub_nonneg.mpr hui)] at h2
      rw [sub_self, abs_zero, mul_zero, add_zero] at h3; rw [← sumMaxAffine_eq_of_pos hS m n u,
        ← sumMaxAffine_eq_of_pos hS m n l, ← sumMaxAffine_eq_of_pos hS m n (ξ i).snd]
      exact ⟨by linarith, by linarith, h3⟩
    · have := hneS j; exact Finset.le_sup' (fun s' ↦ m j s' * l + n j s') (Finset.mem_univ s)
    · have := hneS j; exact Finset.le_sup' (fun s' ↦ m j s' * u + n j s') (Finset.mem_univ s)
    · have := hneS j
      exact Finset.le_sup' (fun s' ↦ m j s' * (ξ i).snd + n j s') (Finset.mem_univ s)
  let bStar : Fin N → ℝ := fun i ↦ ∑ c, if colSample c = i then pStar c else 0
  have hp_nonneg : ∀ c, 0 ≤ pStar c := hpStar.isIneqDualFeasible.nonneg
  have hp_sum : ∑ c, pStar c = 1 := by
    have hle := hpStar.isIneqDualFeasible.le (.inr (.inl ()))
    have hge := hpStar.isIneqDualFeasible.le (.inr (.inr (.inl ())))
    rw [hAT1] at hle; rw [hAT2] at hge; linarith [show cLP (.inr (.inl ())) = 1 from rfl,
      show cLP (.inr (.inr (.inl ()))) = -1 from rfl]
  have hbStar : IsEmpiricalTrimmingWeights α bStar := by
    refine ⟨fun i ↦ ⟨Finset.sum_nonneg fun c _ ↦ by split_ifs <;> [exact hp_nonneg c; exact le_rfl],
      by have hle := hpStar.isIneqDualFeasible.le (.inr (.inr (.inr i))); rwa [hAT3] at hle⟩, ?_⟩
    calc _ = ∑ c, ∑ i : Fin N, if colSample c = i then pStar c else 0 := Finset.sum_comm
      _ = ∑ c, pStar c := Finset.sum_congr rfl fun c _ ↦ by simp
      _ = 1 := hp_sum
  let QStar := finiteProbMeasure (fun c ↦ WithLp.toLp 1 (zStar, colPoint c)) pStar
  have hQStar_prob := isProbabilityMeasure_finiteProbMeasure
    (fun c ↦ WithLp.toLp 1 (zStar, colPoint c)) ⟨hp_nonneg, hp_sum⟩
  have hQStar_supp : QStar S_aggᶜ = 0 := by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [Set.indicator_of_notMem,
      show WithLp.toLp 1 (zStar, colPoint c) ∈ S_agg from ⟨rfl, hcol_mem c⟩]
  let πStar := finiteProbMeasure
    (fun c ↦ (ξ (colSample c), WithLp.toLp 1 (zStar, colPoint c))) pStar
  have hπStar_coup : TauCeti.IsCoupling πStar (finiteProbMeasure ξ bStar) QStar := by
    refine ⟨Measure.ext fun s hs ↦ ?_,
      by rw [Measure.snd, map_finiteProbMeasure _ _ measurable_snd]; rfl⟩
    rw [Measure.fst, map_finiteProbMeasure _ _ measurable_fst, finiteProbMeasure_apply _ _ hs,
      finiteProbMeasure_apply _ _ hs]
    calc _ = ∑ c, ∑ i : Fin N, if colSample c = i then ENNReal.ofReal (pStar c) *
            s.indicator 1 (ξ i) else 0 := Finset.sum_congr rfl fun c _ ↦ by simp
      _ = ∑ i : Fin N, (∑ c, if colSample c = i then ENNReal.ofReal (pStar c) else 0) *
            s.indicator 1 (ξ i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
          have hite : ∀ c, (if colSample c = i then ENNReal.ofReal (pStar c) else 0) =
              ENNReal.ofReal (if colSample c = i then pStar c else 0) :=
            fun c ↦ by split_ifs <;> simp
          simp_rw [hite]; rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by
            split_ifs <;> [exact hp_nonneg c; exact le_rfl]]
  have hQStar_W : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ bStar) QStar ≤
      ENNReal.ofReal ρ := by
    refine (TauCeti.wassersteinEDist_le hπStar_coup 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      lintegral_finiteProbMeasure]
    dsimp only
    have hcost := hpStar.isIneqDualFeasible.le (.inl ()); rw [hAT0] at hcost
    rw [show ∑ c, ENNReal.ofReal (pStar c) * ‖edist (ξ (colSample c))
          (WithLp.toLp 1 (zStar, colPoint c))‖ₑ = ENNReal.ofReal (∑ c, pStar c *
          (dist zStar (ξ (colSample c)).fst + |colPoint c - (ξ (colSample c)).snd|)) from by
      simp_rw [eNorm_eq_self]
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦
        mul_nonneg (hp_nonneg c) (add_nonneg dist_nonneg (abs_nonneg _))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [edist_dist, prod_dist_eq_add_L1]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq]
      rw [dist_comm _ zStar, abs_sub_comm, ← ENNReal.ofReal_mul (hp_nonneg c)]]
    exact ENNReal.ofReal_le_ofReal hcost
  have hQStar_mem : QStar ∈ trimmingsWassersteinBall α S_agg ξ ρ :=
    ⟨hρ0, hQStar_prob, hQStar_supp, finiteProbMeasure ξ bStar, ⟨bStar, hbStar, rfl⟩, hQStar_W⟩
  have hQStar_int : ∫ y, sumMaxAffine S m n y.snd ∂QStar =
      trimmingsUnivariateDualObj N α ρ lamStar θStar muBarStar := by
    rw [integral_finiteProbMeasure _ hp_nonneg, show ∑ c, pStar c • sumMaxAffine S m n
      (WithLp.toLp 1 (zStar, colPoint c)).snd = bLP ⬝ᵥ pStar from by
      simp only [smul_eq_mul, WithLp.toLp_snd, dotProduct, bLP, mul_comm], ← hEq_LP, hc_dot]
  refine ⟨QStar, lamStar, θStar, muBarStar, tStar, tLoStar, tHiStar, tHatStar, hQStar_mem,
    hdualStar, ⟨⟨QStar, hQStar_mem, rfl⟩, fun _ ⟨Q, hQ, hval⟩ ↦ hval ▸ hQStar_int ▸
      trimmingsUnivariate_weak_duality hl hρ0 hS hQ hdualStar⟩,
    ⟨⟨lamStar, θStar, muBarStar, tStar, tLoStar, tHiStar, tHatStar, hdualStar, rfl⟩,
      fun _ ⟨_, _, _, _, _, _, _, hdual', hval⟩ ↦ hval ▸ hQStar_int ▸
        trimmingsUnivariate_weak_duality hl hρ0 hS hQStar_mem hdual'⟩, hQStar_int⟩

/-- **Exact continuous LP reduction for univariate piecewise-linear sums**: under the hypotheses
of `ChanceConstrained.exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual`, the
supremum of expected values of `ChanceConstrained.sumMaxAffine S m n` over
`ChanceConstrained.trimmingsWassersteinBall` equals the infimum of the continuous dual LP
objective. -/
theorem sSup_integral_sumMaxAffine_eq_sInf_univariateDual
    {Z J : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Fintype J] {N : ℕ} (hN : 0 < N) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (zStar : Z) {l u : ℝ} (hl : l ≤ u) (ξ : Fin N → WithLp 1 (Z × ℝ))
    {S : J → ℕ} (hS : ∀ j, 0 < S j) (m n : ∀ j, Fin (S j) → ℝ)
    (hρ : minTransportBudget α ξ {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ≤ ρ) :
    sSup ((fun Q ↦ ∫ y, sumMaxAffine S m n y.snd ∂Q) ''
      trimmingsWassersteinBall α {y | y.fst = zStar ∧ y.snd ∈ Set.Icc l u} ξ ρ) =
    sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → J → ℝ),
      IsTrimmingsUnivariateDualFeasible zStar l u ξ S m n lam θ muBar t tLo tHi tHat ∧
      val = trimmingsUnivariateDualObj N α ρ lam θ muBar} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMax, hMin, hEq⟩ :=
    exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual
      hN hα0 hα1 zStar hl ξ hS m n hρ
  rw [hMax.csSup_eq, hMin.csInf_eq, hEq]

end ChanceConstrained
