module

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Mathlib.Data.ENat.Lattice

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Jarn\'ik-Type Hausdorff Dimension Bounds for $\theta$-Expansions

This module establishes Jarn\'ik-type lower and upper Hausdorff dimension bounds for sets of real
numbers in $[0, \theta]$ whose $\theta$-expansion partial quotients are bounded between $m$ and
$M$ (where $\theta \in (0, 1)$ satisfies $\theta^2 = 1 / m$ and $M > 2m + 1$), and deduces that
the set of irrational numbers in $[0, \theta]$ with bounded $\theta$-digits has Hausdorff dimension
$1$.

## Main declarations

* `ThetaExpansion.unrestrictedBoundedDigitsSet`, `ThetaExpansion.boundedDigitsSet`,
  `ThetaExpansion.allBoundedDigitsSet`: sets of numbers in $[0, \theta]$ with digits bounded in
  $[m, M]$ (with and without irrationality) and irrational numbers in $[0, \theta]$ with bounded
  digits, together with `_def` and `@[simp]` membership lemmas.
* `ThetaExpansion.boundedDigitsSet_subset_unrestricted`,
  `ThetaExpansion.boundedDigitsSet_subset_all`, `ThetaExpansion.allBoundedDigitsSet_eq_iUnion`,
  `ThetaExpansion.dimH_boundedDigitsSet_eq_unrestricted`: set inclusions, countable union
  decomposition, and Hausdorff dimension invariance under removing $\mathbb{Q}$.
* `ThetaExpansion.le_dimH_boundedDigitsSet`, `ThetaExpansion.dimH_boundedDigitsSet_le`,
  `ThetaExpansion.dimH_allBoundedDigitsSet_eq_one`: Jarn\'ik-type lower and upper Hausdorff
  dimension bounds for bounded-digit sets and full Hausdorff dimension $1$ for the union over all
  upper digit bounds $M$.

## References

* Andreas Rusu, Gabriela Ileana Sebe, *Hausdorff Dimension of Growth Rate Level Sets in
  $θ$-expansions*, arXiv:2604.00587 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ThetaExpansion

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

section BoundedDigitSets

/-- Set of real numbers in `[0, θ]` whose $\theta$-expansion digits at all indices `n ≥ 1` lie in
`[m, M]`. -/
def unrestrictedBoundedDigitsSet (θ : ℝ) (m M : ℕ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ | ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞)}

/-- Definitional unfolding of `ThetaExpansion.unrestrictedBoundedDigitsSet`. -/
theorem unrestrictedBoundedDigitsSet_def (θ : ℝ) (m M : ℕ) :
    unrestrictedBoundedDigitsSet θ m M =
      {x ∈ Set.Icc 0 θ | ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞)} := rfl

/-- Membership characterization for `ThetaExpansion.unrestrictedBoundedDigitsSet`. -/
@[simp] theorem mem_unrestrictedBoundedDigitsSet_iff {θ : ℝ} {m M : ℕ} {x : ℝ} :
    x ∈ unrestrictedBoundedDigitsSet θ m M ↔
      0 ≤ x ∧ x ≤ θ ∧ ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞) := by
  rw [unrestrictedBoundedDigitsSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- Set of irrational real numbers in `[0, θ]` whose $\theta$-expansion digits at all indices
`n ≥ 1` lie in `[m, M]`. -/
def boundedDigitsSet (θ : ℝ) (m M : ℕ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ |
    Irrational x ∧ ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞)}

/-- Definitional unfolding of `ThetaExpansion.boundedDigitsSet`. -/
theorem boundedDigitsSet_def (θ : ℝ) (m M : ℕ) :
    boundedDigitsSet θ m M =
      {x ∈ Set.Icc 0 θ |
        Irrational x ∧ ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞)} := rfl

/-- Membership characterization for `ThetaExpansion.boundedDigitsSet`. -/
@[simp] theorem mem_boundedDigitsSet_iff {θ : ℝ} {m M : ℕ} {x : ℝ} :
    x ∈ boundedDigitsSet θ m M ↔
      0 ≤ x ∧ x ≤ θ ∧ Irrational x ∧
        ∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n ∧ digit θ x n ≤ (M : ℕ∞) := by
  rw [boundedDigitsSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- Set of irrational real numbers in `[0, θ]` whose $\theta$-expansion digits at all indices
`n ≥ 1` are at least `m` and uniformly bounded above. -/
def allBoundedDigitsSet (θ : ℝ) (m : ℕ) : Set ℝ :=
  {x ∈ Set.Icc 0 θ |
    Irrational x ∧ (∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n) ∧
      (⨆ n : ℕ, digit θ x (n + 1)) < ⊤}

/-- Definitional unfolding of `ThetaExpansion.allBoundedDigitsSet`. -/
theorem allBoundedDigitsSet_def (θ : ℝ) (m : ℕ) :
    allBoundedDigitsSet θ m =
      {x ∈ Set.Icc 0 θ |
        Irrational x ∧ (∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n) ∧
          (⨆ n : ℕ, digit θ x (n + 1)) < ⊤} := rfl

/-- Membership characterization for `ThetaExpansion.allBoundedDigitsSet`. -/
@[simp] theorem mem_allBoundedDigitsSet_iff {θ : ℝ} {m : ℕ} {x : ℝ} :
    x ∈ allBoundedDigitsSet θ m ↔
      0 ≤ x ∧ x ≤ θ ∧ Irrational x ∧ (∀ n : ℕ, 1 ≤ n → (m : ℕ∞) ≤ digit θ x n) ∧
        (⨆ n : ℕ, digit θ x (n + 1)) < ⊤ := by
  rw [allBoundedDigitsSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- Every element of `boundedDigitsSet θ m M` belongs to `unrestrictedBoundedDigitsSet θ m M`. -/
theorem boundedDigitsSet_subset_unrestricted (θ : ℝ) (m M : ℕ) :
    boundedDigitsSet θ m M ⊆ unrestrictedBoundedDigitsSet θ m M := by
  intro x hx
  rw [mem_boundedDigitsSet_iff] at hx
  rw [mem_unrestrictedBoundedDigitsSet_iff]
  exact ⟨hx.1, hx.2.1, hx.2.2.2⟩

/-- Every element of `boundedDigitsSet θ m M` belongs to `allBoundedDigitsSet θ m`. -/
theorem boundedDigitsSet_subset_all (θ : ℝ) (m M : ℕ) :
    boundedDigitsSet θ m M ⊆ allBoundedDigitsSet θ m := by
  intro x hx
  rw [mem_boundedDigitsSet_iff] at hx
  rw [mem_allBoundedDigitsSet_iff]
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun n hn ↦ (hx.2.2.2 n hn).1, ?_⟩
  have hle : (⨆ n : ℕ, digit θ x (n + 1)) ≤ (M : ℕ∞) :=
    iSup_le fun n ↦ (hx.2.2.2 (n + 1) (Nat.succ_pos n)).2
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top M)

/-- The set `allBoundedDigitsSet θ m` is the countable union over `M : ℕ` of
`boundedDigitsSet θ m M`. -/
theorem allBoundedDigitsSet_eq_iUnion (θ : ℝ) (m : ℕ) :
    allBoundedDigitsSet θ m = ⋃ M : ℕ, boundedDigitsSet θ m M := by
  refine le_antisymm ?_ (Set.iUnion_subset fun M ↦ boundedDigitsSet_subset_all θ m M)
  intro x hx
  rw [mem_allBoundedDigitsSet_iff] at hx
  obtain ⟨M, (hM : (M : ℕ∞) = ⨆ n, digit θ x (n + 1))⟩ :=
    WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hx.2.2.2.2)
  refine Set.mem_iUnion.mpr ⟨M, ?_⟩
  rw [mem_boundedDigitsSet_iff]
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun n hn ↦ ⟨hx.2.2.2.1 n hn, ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact (le_iSup (fun j : ℕ ↦ digit θ x (j + 1)) k).trans_eq hM.symm

/-- Removing rational numbers does not change the Hausdorff dimension of
`unrestrictedBoundedDigitsSet θ m M`. -/
theorem dimH_boundedDigitsSet_eq_unrestricted (θ : ℝ) (m M : ℕ) :
    dimH (boundedDigitsSet θ m M) = dimH (unrestrictedBoundedDigitsSet θ m M) := by
  refine le_antisymm (dimH_mono (boundedDigitsSet_subset_unrestricted θ m M)) ?_
  have hsub : unrestrictedBoundedDigitsSet θ m M ⊆
      boundedDigitsSet θ m M ∪ Set.range ((↑) : ℚ → ℝ) := by
    intro x hx
    by_cases hirr : Irrational x
    · left
      rw [mem_unrestrictedBoundedDigitsSet_iff] at hx
      rw [mem_boundedDigitsSet_iff]
      exact ⟨hx.1, hx.2.1, hirr, hx.2.2⟩
    · right
      rw [Irrational, not_not] at hirr
      exact hirr
  have hq : dimH (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range ((↑) : ℚ → ℝ)).dimH_zero
  calc
    dimH (unrestrictedBoundedDigitsSet θ m M)
      ≤ dimH (boundedDigitsSet θ m M ∪ Set.range ((↑) : ℚ → ℝ)) := dimH_mono hsub
    _ = max (dimH (boundedDigitsSet θ m M)) (dimH (Set.range ((↑) : ℚ → ℝ))) :=
        dimH_union _ _
    _ = dimH (boundedDigitsSet θ m M) := by simp [hq]

end BoundedDigitSets

section CylinderLengthEstimates

private noncomputable def cylLen (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n))

private lemma cylLen_def (θ : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    cylLen θ a n = θ / (convDen θ a n * (convDen θ a n + θ * convDenPrev θ a n)) := rfl

private lemma cylLen_zero (θ : ℝ) (a : ℕ → ℕ) : cylLen θ a 0 = θ := by simp [cylLen_def]

private lemma cylLen_congr {θ : ℝ} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) : cylLen θ a n = cylLen θ b n := by
  simp only [cylLen_def, convDen_congr θ h, convDenPrev_congr θ h]

private lemma cylLen_pos {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) : 0 < cylLen θ a n := by
  have hq : 0 < convDen θ a n := convDen_pos hθ0 ha
  have hqp : 0 ≤ convDenPrev θ a n := convDenPrev_nonneg hθ0 ha
  rw [cylLen_def]
  positivity

private lemma cylLen_eq_diam {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    cylLen θ a n = Metric.diam (cylinder θ n a) :=
  (diam_cylinder hθ0 hm0 hθm hn ha).symm

private lemma cylLen_eq_ediam {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → m ≤ a i) :
    ENNReal.ofReal (cylLen θ a n) = Metric.ediam (cylinder θ n a) :=
  (ediam_cylinder hθ0 hm0 hθm hn ha).symm

private lemma cylLen_le_mul_inv_pow {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n + 1 → m ≤ a i) :
    cylLen θ a (n + 1) ≤ θ * ((m : ℝ) + 1)⁻¹ ^ n := by
  have hdiam : cylLen θ a (n + 1) ≤ θ / convDen θ a (n + 1) ^ 2 := by
    rw [cylLen_eq_diam hθ0 hm0 hθm (Nat.succ_pos n) ha]
    exact (cylinder_diam_bounds hθ0 hm0 hθm (Nat.succ_pos n) ha).2
  have hexp : ((m : ℝ) + 1) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2) ≤ convDen θ a (n + 1) :=
    exponential_growth hθ0 hm0 hθm (Nat.succ_pos n) ha
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow_eq : (((m : ℝ) + 1) ^ ((((n + 1 : ℕ) : ℝ) - 1) / 2)) ^ 2 = ((m : ℝ) + 1) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le, ← Real.rpow_natCast _ n]
    congr 1
    push_cast
    ring
  have hsq_le : ((m : ℝ) + 1) ^ n ≤ convDen θ a (n + 1) ^ 2 :=
    hpow_eq ▸ pow_le_pow_left₀ (by positivity) hexp 2
  rw [inv_pow, ← div_eq_mul_inv]
  exact hdiam.trans (div_le_div_of_nonneg_left hθ0.le (by positivity) hsq_le)

private lemma cylLen_one_ge {θ : ℝ} (hθ0 : 0 < θ) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} (ha1_low : m ≤ a 1) (ha1_high : a 1 ≤ M) :
    (m : ℝ) * θ / ((M : ℝ) * ((M : ℝ) + 1)) ≤ cylLen θ a 1 := by
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by
    rw [hθm, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm0.ne')]
  have ha1_pos : (0 : ℝ) < (a 1 : ℝ) := Nat.cast_pos.mpr (hm0.trans_le ha1_low)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (hm0.trans_le (ha1_low.trans ha1_high))
  have haM : (a 1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr ha1_high
  rw [cylLen_def, convDen_one, convDenPrev_succ, convDen_zero, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),
    show (a 1 : ℝ) * θ * ((a 1 : ℝ) * θ + θ) = (a 1 : ℝ) * ((a 1 : ℝ) + 1) * θ ^ 2 by ring,
    show (m : ℝ) * θ * ((a 1 : ℝ) * ((a 1 : ℝ) + 1) * θ ^ 2) =
      ((m : ℝ) * θ ^ 2) * (θ * ((a 1 : ℝ) * ((a 1 : ℝ) + 1))) by ring, hm_sq, one_mul]
  have hprod : (a 1 : ℝ) * ((a 1 : ℝ) + 1) ≤ (M : ℝ) * ((M : ℝ) + 1) := by gcongr
  nlinarith [hθ0.le]

private lemma cylLen_update_eq (θ : ℝ) (a : ℕ → ℕ) (k d : ℕ) (hQ : convDen θ a k ≠ 0) :
    let Q := convDen θ a k
    let r := convDenPrev θ a k / Q
    cylLen θ a k = θ / (Q ^ 2 * (1 + θ * r)) ∧
      cylLen θ (Function.update a (k + 1) d) (k + 1) =
        θ / (Q ^ 2 * (((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ))) := by
  intro Q r
  have hrQ : convDenPrev θ a k = r * Q := (div_mul_cancel₀ _ hQ).symm
  have hcongr : ∀ i, 1 ≤ i → i ≤ k → Function.update a (k + 1) d i = a i :=
    fun i _ hik ↦ Function.update_of_ne (by omega) d a
  refine ⟨?_, ?_⟩
  · rw [cylLen_def]
    change θ / (Q * (Q + θ * convDenPrev θ a k)) = θ / (Q ^ 2 * (1 + θ * r))
    rw [hrQ]; ring
  · rw [cylLen_def, convDen_succ, convDenPrev_succ, convDen_congr θ hcongr,
      convDenPrev_congr θ hcongr, Function.update_self]
    change θ / (((d : ℝ) * θ * Q + convDenPrev θ a k) *
      ((d : ℝ) * θ * Q + convDenPrev θ a k + θ * Q)) = _
    rw [hrQ]; ring

private lemma ratio_mem_Icc {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) :
    0 ≤ convDenPrev θ a k / convDen θ a k ∧ convDenPrev θ a k / convDen θ a k ≤ θ := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  have hQ : 0 < convDen θ a k := convDen_pos hθ0 ha1
  have hQp : 0 ≤ convDenPrev θ a k := convDenPrev_nonneg hθ0 ha1
  refine ⟨div_nonneg hQp hQ.le, (div_le_iff₀ hQ).mpr ?_⟩
  linarith [convDenPrev_le_mul_convDen hθ0 hm0 hθm ha]

private lemma div_cylLen_aux (θ Q r : ℝ) (d : ℕ) (hθ : θ ≠ 0) (hQ : Q ≠ 0)
    (h1 : 1 + θ * r ≠ 0) (_h2 : (d : ℝ) * θ + r ≠ 0) (_h3 : (d : ℝ) * θ + r + θ ≠ 0) :
    (θ / (Q ^ 2 * (1 + θ * r))) /
      (θ / (Q ^ 2 * (((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ)))) =
      ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) / (1 + θ * r) := by
  field_simp

private lemma cylLen_div_update {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {k d : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i) (hd : 1 ≤ d) :
    let r := convDenPrev θ a k / convDen θ a k
    cylLen θ a k / cylLen θ (Function.update a (k + 1) d) (k + 1) =
      ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) / (1 + θ * r) := by
  intro r
  have hQ : 0 < convDen θ a k := convDen_pos hθ0 ha
  have hr0 : 0 ≤ r := div_nonneg (convDenPrev_nonneg hθ0 ha) hQ.le
  obtain ⟨hLk, hLk1⟩ := cylLen_update_eq θ a k d hQ.ne'
  rw [hLk, hLk1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact div_cylLen_aux θ (convDen θ a k) r d hθ0.ne' hQ.ne'
    (by positivity) (by positivity) (by positivity)

private lemma le_cylLen_div_update {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {k d : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) (hd : m ≤ d) :
    (m : ℝ) + 1 ≤ cylLen θ a k / cylLen θ (Function.update a (k + 1) d) (k + 1) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  obtain ⟨hr0, _⟩ := ratio_mem_Icc hθ0 hm0 hθm ha
  set r := convDenPrev θ a k / convDen θ a k
  rw [cylLen_div_update hθ0 ha1 (hm0.trans_le hd), le_div_iff₀ (by positivity)]
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by
    rw [hθm, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm0.ne')]
  have hmd : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hprod : ((m : ℝ) * θ + r) * ((m : ℝ) * θ + r + θ) ≤
      ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) :=
    mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hid : ((m : ℝ) + 1) * (1 + θ * r) ≤ ((m : ℝ) * θ + r) * ((m : ℝ) * θ + r + θ) := by
    have hpoly : ((m : ℝ) * θ + r) * ((m : ℝ) * θ + r + θ) =
        (m : ℝ) * ((m : ℝ) * θ ^ 2) + ((m : ℝ) * θ ^ 2) +
          2 * (m : ℝ) * θ * r + r ^ 2 + θ * r := by ring
    rw [hpoly, hm_sq]
    nlinarith [sq_nonneg r, mul_nonneg (mul_nonneg hm_pos.le hθ0.le) hr0]
  exact hid.trans hprod

private lemma cylLen_div_update_le {θ : ℝ} (hθ0 : 0 < θ) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hM2 : 2 ≤ M) {a : ℕ → ℕ} {k d : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    cylLen θ a k / cylLen θ (Function.update a (k + 1) d) (k + 1) ≤
      2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) := by
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  obtain ⟨hr0, hrθ⟩ := ratio_mem_Icc hθ0 hm0 hθm ha
  set r := convDenPrev θ a k / convDen θ a k
  rw [cylLen_div_update hθ0 ha1 hd1]
  have hdiv_le : ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) / (1 + θ * r) ≤
      ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) :=
    div_le_self (by positivity) (by linarith [mul_nonneg hθ0.le hr0])
  have hd_cast : (d : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hdM
  have hprod : ((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ) ≤
      (((M : ℝ) + 1) * θ) * (((M : ℝ) + 2) * θ) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have hsq : (((M : ℝ) + 1) * θ) * (((M : ℝ) + 2) * θ) =
      ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) := by
    rw [show (((M : ℝ) + 1) * θ) * (((M : ℝ) + 2) * θ) =
        ((M : ℝ) + 1) * ((M : ℝ) + 2) * θ ^ 2 by ring, hθm]
    ring
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hM_num : ((M : ℝ) + 1) * ((M : ℝ) + 2) ≤ 2 * (M : ℝ) * ((M : ℝ) + 1) := by nlinarith
  exact hdiv_le.trans (hprod.trans (hsq ▸ div_le_div_of_nonneg_right hM_num hm_pos.le))

private lemma cylLen_update_partial_fraction (θ Q r : ℝ) (d : ℕ)
    (h1 : (d : ℝ) * θ + r ≠ 0) (h2 : ((d + 1 : ℕ) : ℝ) * θ + r ≠ 0) :
    θ / (Q ^ 2 * (((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ))) =
      (1 / Q ^ 2) * (1 / ((d : ℝ) * θ + r) - 1 / (((d + 1 : ℕ) : ℝ) * θ + r)) := by
  have hsub : 1 / ((d : ℝ) * θ + r) - 1 / (((d + 1 : ℕ) : ℝ) * θ + r) =
      θ / (((d : ℝ) * θ + r) * ((d : ℝ) * θ + r + θ)) := by
    rw [div_sub_div _ _ h1 h2]
    congr 1 <;> · push_cast; ring
  rw [hsub, div_mul_div_comm, one_mul]

private lemma sub_rho_eq (θ r : ℝ) (hθ0 : 0 < θ) (hr0 : 0 ≤ r)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    (1 / ((m : ℝ) * θ + r) - 1 / (((M + 1 : ℕ) : ℝ) * θ + r)) / (θ / (1 + θ * r)) =
      1 - (1 + θ * r) / (((M : ℝ) + 1) * θ ^ 2 + θ * r) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_pos.ne']
  have h1 : 0 < (m : ℝ) * θ + r := by positivity
  have h2 : 0 < ((M + 1 : ℕ) : ℝ) * θ + r := by positivity
  have h3 : 0 < 1 + θ * r := by positivity
  have h4 : 0 < ((M : ℝ) + 1) * θ ^ 2 + θ * r := by positivity
  have hθ_ne : θ ≠ 0 := hθ0.ne'
  push_cast
  field_simp
  calc
    (θ * ((M : ℝ) + 1) + r - ((m : ℝ) * θ + r)) * (1 + θ * r)
      = ((M : ℝ) * θ + θ - (m : ℝ) * θ) * ((m : ℝ) * θ ^ 2 + θ * r) := by rw [hm_sq]; ring
    _ = ((m : ℝ) * θ + r) * (θ * (θ * ((M : ℝ) + 1) + r) - ((m : ℝ) * θ ^ 2 + θ * r)) := by ring
    _ = ((m : ℝ) * θ + r) * (θ * (θ * ((M : ℝ) + 1) + r) - (1 + θ * r)) := by rw [hm_sq]

private lemma sum_cylLen_update {θ : ℝ} (hθ0 : 0 < θ) (m M : ℕ) (hm0 : 0 < m) (hmM : m ≤ M)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) :
    let r := convDenPrev θ a k / convDen θ a k
    let ρ := (1 + θ * r) / (((M : ℝ) + 1) * θ ^ 2 + θ * r)
    ((m : ℝ) / ((M : ℝ) + 2) ≤ ρ ∧ ρ ≤ ((m : ℝ) + 1) / ((M : ℝ) + 1)) ∧
      ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) =
        (1 - ρ) * cylLen θ a k := by
  intro r ρ
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  have hQ : 0 < convDen θ a k := convDen_pos hθ0 ha1
  obtain ⟨hr0, hrθ⟩ := ratio_mem_Icc hθ0 hm0 hθm ha
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_pos.ne']
  refine ⟨?_, ?_⟩
  · set t : ℝ := (m : ℝ) * θ * r
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      calc
        t = (m : ℝ) * θ * r := rfl
        _ ≤ (m : ℝ) * θ * θ := by gcongr
        _ = (m : ℝ) * θ ^ 2 := by ring
        _ = 1 := hm_sq
    have hρ_eq : ρ = ((m : ℝ) + t) / ((M : ℝ) + 1 + t) := by
      dsimp only [ρ, t]
      rw [div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero]
      have hdiff : (1 + θ * r) * ((M : ℝ) + 1 + (m : ℝ) * θ * r) -
          ((m : ℝ) + (m : ℝ) * θ * r) * (((M : ℝ) + 1) * θ ^ 2 + θ * r) =
          ((M : ℝ) + 1) * (1 + θ * r) * (1 - (m : ℝ) * θ ^ 2) := by ring
      rw [hdiff, hm_sq]
      ring
    rw [hρ_eq]
    exact ⟨div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith),
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)⟩
  · have hterm : ∀ d ∈ Finset.Icc m M,
        cylLen θ (Function.update a (k + 1) d) (k + 1) =
          (1 / convDen θ a k ^ 2) *
            (1 / ((d : ℝ) * θ + r) - 1 / (((d + 1 : ℕ) : ℝ) * θ + r)) := by
      intro d hd
      have hdm : m ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hm0.trans_le hdm)
      rw [(cylLen_update_eq θ a k d hQ.ne').2]
      exact cylLen_update_partial_fraction θ (convDen θ a k) r d
        (by positivity) (by positivity)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one]
    have htele : (∑ i ∈ Finset.range (M + 1 - m),
        (1 / (((m + i : ℕ) : ℝ) * θ + r) - 1 / (((m + i + 1 : ℕ) : ℝ) * θ + r))) =
        1 / ((m : ℝ) * θ + r) - 1 / (((M + 1 : ℕ) : ℝ) * θ + r) := by
      have h := Finset.sum_range_sub'
        (fun i : ℕ ↦ 1 / (((m + i : ℕ) : ℝ) * θ + r)) (M + 1 - m)
      have hm_add : m + (M + 1 - m) = M + 1 := by omega
      simpa only [add_zero, hm_add, Nat.add_assoc] using h
    rw [htele, (cylLen_update_eq θ a k 0 hQ.ne').1]
    have hLk_pos : 0 < θ / (convDen θ a k ^ 2 * (1 + θ * r)) := by positivity
    rw [← div_eq_iff hLk_pos.ne']
    have hdiv_simpl :
        (1 / convDen θ a k ^ 2) * (1 / ((m : ℝ) * θ + r) - 1 / (((M + 1 : ℕ) : ℝ) * θ + r)) /
          (θ / (convDen θ a k ^ 2 * (1 + θ * r))) =
        (1 / ((m : ℝ) * θ + r) - 1 / (((M + 1 : ℕ) : ℝ) * θ + r)) / (θ / (1 + θ * r)) := by
      have hQ_ne : convDen θ a k ≠ 0 := hQ.ne'
      field_simp
    rw [hdiv_simpl]
    exact sub_rho_eq θ r hθ0 hr0 hm0 hθm

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hinv_le : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have hsq_exp : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
  have hsq_le : Real.exp (-u) ^ 2 ≤ ((1 + u)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos (-u)).le hinv_le 2
  have hpoly : ((1 + u)⁻¹) ^ 2 ≤ 1 - u := by
    rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
    have hdiff : (1 - u) * (1 + u) ^ 2 - 1 = u * (1 / 4 + (1 / 2 - u) + (1 / 4 - u ^ 2)) := by
      ring
    have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hnonneg : 0 ≤ u * (1 / 4 + (1 / 2 - u) + (1 / 4 - u ^ 2)) := by positivity
    linarith
  exact hsq_exp ▸ hsq_le.trans hpoly

private lemma rpow_mul_rpow_one_sub {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ δ * y ^ (1 - δ) = (x / y) ^ δ * y := by
  rw [Real.div_rpow hx.le hy.le]
  have hsplit : y ^ δ * y ^ (1 - δ) = y := by
    rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
  have hne : y ^ δ ≠ 0 := (Real.rpow_pos_of_pos hy δ).ne'
  calc
    x ^ δ * y ^ (1 - δ)
      = (x ^ δ / y ^ δ) * (y ^ δ * y ^ (1 - δ)) := by field_simp
    _ = (x ^ δ / y ^ δ) * y := by rw [hsplit]

private lemma cylLen_pos_update {θ : ℝ} (hθ0 : 0 < θ) {a : ℕ → ℕ} {k d : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i) (hd : 1 ≤ d) :
    0 < cylLen θ (Function.update a (k + 1) d) (k + 1) := by
  refine cylLen_pos hθ0 fun i hi1 hik ↦ ?_
  rcases eq_or_ne i (k + 1) with rfl | hne
  · simpa using hd
  · rw [Function.update_of_ne hne]
    exact ha i hi1 (by omega)

private lemma le_sum_cylLen_update_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M)
    {a : ℕ → ℕ} {k : ℕ} (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) :
    let δ := 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))
    let s := 1 - δ
    (0 < s ∧ s < 1) ∧
      cylLen θ a k ^ s ≤
        ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ^ s := by
  set δ := 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))
  set s := 1 - δ
  have hm2 : 2 ≤ m := two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have hlog_gt : 1 < Real.log ((m : ℝ) + 1) :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_three_gt_d9)
      (Real.log_le_log (by norm_num) hm3)
  have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := lt_trans zero_lt_one hlog_gt
  have hmM_cast : 2 * ((m : ℝ) + 1) < (M : ℝ) + 1 := by
    exact_mod_cast (by omega : 2 * (m + 1) < M + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  have hLk_pos : 0 < cylLen θ a k := cylLen_pos hθ0 ha1
  have hterm : ∀ d ∈ Finset.Icc m M,
      ((m : ℝ) + 1) ^ δ * cylLen θ (Function.update a (k + 1) d) (k + 1) ≤
        cylLen θ a k ^ δ * cylLen θ (Function.update a (k + 1) d) (k + 1) ^ s := by
    intro d hd
    have hdm : m ≤ d := (Finset.mem_Icc.mp hd).1
    have hLd_pos := cylLen_pos_update hθ0 ha1 (Nat.succ_le_of_lt (hm0.trans_le hdm))
    rw [rpow_mul_rpow_one_sub hLk_pos hLd_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (le_cylLen_div_update hθ0 hm0 hθm ha hdm) hδ_pos.le)
      hLd_pos.le
  have hsum_ineq :
      ((m : ℝ) + 1) ^ δ * ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ≤
        cylLen θ a k ^ δ *
          ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ^ s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  obtain ⟨⟨_, hρ_le⟩, hsum_eq⟩ := sum_cylLen_update hθ0 m M hm0 (by omega) hθm ha
  set r := convDenPrev θ a k / convDen θ a k
  set ρ := (1 + θ * r) / (((M : ℝ) + 1) * θ ^ 2 + θ * r)
  set u : ℝ := ((m : ℝ) + 1) / ((M : ℝ) + 1)
  have hu1 : u ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hexp_bound : 1 ≤ ((m : ℝ) + 1) ^ δ * (1 - ρ) := by
    have hm1_rpow : ((m : ℝ) + 1) ^ δ = Real.exp (2 * u) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1; simp only [δ, u]; field_simp
    have h1ρ : Real.exp (-2 * u) ≤ 1 - ρ :=
      (exp_neg_two_mul_le_one_sub (by positivity) hu1).trans (by linarith)
    calc
      (1 : ℝ) = Real.exp (2 * u + (-2 * u)) := by simp
      _ = Real.exp (2 * u) * Real.exp (-2 * u) := Real.exp_add _ _
      _ ≤ ((m : ℝ) + 1) ^ δ * (1 - ρ) :=
          hm1_rpow.symm ▸ mul_le_mul_of_nonneg_left h1ρ (Real.exp_pos (2 * u)).le
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hLk_pos δ)
  rw [← Real.rpow_add hLk_pos, show δ + s = 1 by ring, Real.rpow_one]
  refine le_trans ?_ hsum_ineq
  rw [hsum_eq, ← mul_assoc]
  simpa using mul_le_mul_of_nonneg_right hexp_bound hLk_pos.le

private lemma sum_cylLen_update_rpow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M)
    {a : ℕ → ℕ} {k : ℕ} (ha : ∀ i, 1 ≤ i → i ≤ k → m ≤ a i) :
    let K := 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)
    let η := (m : ℝ) / (((M : ℝ) + 2) * Real.log K)
    let t := 1 - η
    (0 < t ∧ t < 1) ∧
      ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ^ t ≤
        cylLen θ a k ^ t := by
  set K := 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)
  set η := (m : ℝ) / (((M : ℝ) + 2) * Real.log K)
  set t := 1 - η
  have hm2 : 2 ≤ m := two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hM2 : 2 ≤ M := by omega
  have hmM_le : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
  have hM_ge : (6 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega : 6 ≤ M)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hK_ge : (3 : ℝ) ≤ K := (le_div_iff₀ hm_pos).mpr (by nlinarith)
  have hlog_gt : 1 < Real.log K :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_three_gt_d9)
      (Real.log_le_log (by norm_num) hK_ge)
  have hlog_pos : 0 < Real.log K := lt_trans zero_lt_one hlog_gt
  have hm_lt_M2 : (m : ℝ) < (M : ℝ) + 2 := by linarith
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have ha1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a i := fun i hi1 hik ↦ hm0.trans_le (ha i hi1 hik)
  have hLk_pos : 0 < cylLen θ a k := cylLen_pos hθ0 ha1
  have hterm : ∀ d ∈ Finset.Icc m M,
      cylLen θ a k ^ η * cylLen θ (Function.update a (k + 1) d) (k + 1) ^ t ≤
        K ^ η * cylLen θ (Function.update a (k + 1) d) (k + 1) := by
    intro d hd
    have hdm : m ≤ d := (Finset.mem_Icc.mp hd).1
    have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
    have hLd_pos := cylLen_pos_update hθ0 ha1 (Nat.succ_le_of_lt (hm0.trans_le hdm))
    have hratio : cylLen θ a k / cylLen θ (Function.update a (k + 1) d) (k + 1) ≤ K :=
      cylLen_div_update_le hθ0 hm0 hθm hM2 ha (hm0.trans_le hdm) hdM
    rw [rpow_mul_rpow_one_sub hLk_pos hLd_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hratio hη_pos.le) hLd_pos.le
  have hsum_ineq :
      cylLen θ a k ^ η * ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ^ t ≤
        K ^ η * ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  obtain ⟨⟨hρ_ge, _⟩, hsum_eq⟩ := sum_cylLen_update hθ0 m M hm0 (by omega) hθm ha
  set r := convDenPrev θ a k / convDen θ a k
  set ρ := (1 + θ * r) / (((M : ℝ) + 1) * θ ^ 2 + θ * r)
  set v : ℝ := (m : ℝ) / ((M : ℝ) + 2)
  have hexp_bound : K ^ η * (1 - ρ) ≤ 1 := by
    have hK_rpow : K ^ η = Real.exp v := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1; simp only [η, v]; field_simp
    have h1ρ : 1 - ρ ≤ Real.exp (-v) :=
      (show 1 - ρ ≤ 1 - v by linarith).trans (by linarith [Real.add_one_le_exp (-v)])
    calc
      K ^ η * (1 - ρ) = Real.exp v * (1 - ρ) := by rw [hK_rpow]
      _ ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1ρ (Real.exp_pos v).le
      _ = Real.exp (v + (-v)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hchain :
      cylLen θ a k ^ η *
          ∑ d ∈ Finset.Icc m M, cylLen θ (Function.update a (k + 1) d) (k + 1) ^ t ≤
        cylLen θ a k ^ η * cylLen θ a k ^ t := by
    rw [← Real.rpow_add hLk_pos, show η + t = 1 by ring, Real.rpow_one]
    refine hsum_ineq.trans ?_
    rw [hsum_eq, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hexp_bound hLk_pos.le
  exact le_of_mul_le_mul_left hchain (Real.rpow_pos_of_pos hLk_pos η)

end CylinderLengthEstimates

section UpperBound

private def finOneEquiv (α : Type*) : α ≃ (Fin 1 → α) where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i; rfl

private def finSuccEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  left_inv p := Prod.ext (funext fun i ↦ by simp) (by simp)
  right_inv f := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

private def seqOfFin (m : ℕ) {N k : ℕ} (w : Fin k → Fin N) : ℕ → ℕ :=
  fun i ↦ if h : 1 ≤ i ∧ i ≤ k then m + (w ⟨i - 1, by omega⟩).val else m

private lemma seqOfFin_ge (m : ℕ) {N k : ℕ} (w : Fin k → Fin N) (i : ℕ) :
    m ≤ seqOfFin m w i := by simp only [seqOfFin]; split_ifs <;> omega

private lemma seqOfFin_one_congr (m : ℕ) {N : ℕ} (y : Fin N) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ 1) :
    seqOfFin m (fun _ : Fin 1 ↦ y) i = Function.update (fun _ ↦ m) 1 (m + y.val) i := by
  have hi_eq : i = 1 := by omega
  subst hi_eq
  simp [seqOfFin]

private lemma seqOfFin_snoc_congr (m : ℕ) {N k : ℕ} (w : Fin k → Fin N) (y : Fin N)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    seqOfFin m (Fin.snoc w y) i = Function.update (seqOfFin m w) (k + 1) (m + y.val) i := by
  rcases eq_or_ne i (k + 1) with rfl | hne
  · rw [seqOfFin, dite_eq_left ⟨Nat.succ_pos k, le_rfl⟩, Function.update_self]
    have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
    rw [hlast, Fin.snoc_last]
  · have hik' : i ≤ k := by omega
    simp only [seqOfFin, hi1, hik, and_self, ↓reduceDIte, Function.update_of_ne hne, hik']
    have hcast : (⟨i - 1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i - 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hcast, Fin.snoc_castSucc]

private lemma sum_fin_eq_Icc (m M : ℕ) (hmM : m ≤ M) (g : ℕ → ℝ) :
    (∑ y : Fin (M - m + 1), g (m + y.val)) = ∑ d ∈ Finset.Icc m M, g d := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g (m + i)) (M - m + 1),
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one]
  have hsub : M + 1 - m = M - m + 1 := by omega
  rw [hsub]

private lemma sum_cylLen_seqOfFin_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    let K := 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)
    let t := 1 - (m : ℝ) / (((M : ℝ) + 2) * Real.log K)
    ∀ n : ℕ,
      (∑ w : Fin (n + 1) → Fin (M - m + 1), cylLen θ (seqOfFin m w) (n + 1) ^ t) ≤ θ ^ t := by
  intro K t n
  induction n with
  | zero =>
    have hstep := (sum_cylLen_update_rpow_le hθ0 hθ1 hm0 hθm hmM
      (a := fun _ ↦ m) (k := 0) (fun _ _ _ ↦ le_rfl)).2
    rw [cylLen_zero] at hstep
    refine le_trans ?_ hstep
    rw [← sum_fin_eq_Icc m M (by omega)]
    rw [← Fintype.sum_equiv (finOneEquiv (Fin (M - m + 1)))
      (fun y ↦ cylLen θ (seqOfFin m (fun _ : Fin 1 ↦ y)) 1 ^ t)
      (fun w ↦ cylLen θ (seqOfFin m w) 1 ^ t) (fun _ ↦ rfl)]
    exact le_of_eq (Finset.sum_congr rfl fun y _ ↦
      congrArg (· ^ t) (cylLen_congr (seqOfFin_one_congr m y)))
  | succ k ih =>
    refine le_trans ?_ ih
    rw [← Fintype.sum_equiv (finSuccEquiv (Fin (M - m + 1)) (k + 1))
      (fun p ↦ cylLen θ (seqOfFin m (Fin.snoc p.1 p.2)) (k + 2) ^ t)
      (fun w ↦ cylLen θ (seqOfFin m w) (k + 2) ^ t) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hstep := (sum_cylLen_update_rpow_le hθ0 hθ1 hm0 hθm hmM
      (a := seqOfFin m w) (k := k + 1) (fun i _ _ ↦ seqOfFin_ge m w i)).2
    refine le_trans ?_ hstep
    rw [← sum_fin_eq_Icc m M (by omega)]
    exact le_of_eq (Finset.sum_congr rfl fun y _ ↦
      congrArg (· ^ t) (cylLen_congr (seqOfFin_snoc_congr m w y)))

/-- Jarn\'ik-type Hausdorff dimension upper bound for `boundedDigitsSet θ m M`:
$\dim_{\mathrm{H}}(X_M) \le 1 - \frac{m}{(M + 2)\log(2M(M + 1)/m)}$. -/
theorem dimH_boundedDigitsSet_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    dimH (boundedDigitsSet θ m M) ≤
      ENNReal.ofReal
        (1 - (m : ℝ) / (((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)))) := by
  set K := 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)
  set t := 1 - (m : ℝ) / (((M : ℝ) + 2) * Real.log K)
  have ht0 : 0 ≤ t := (sum_cylLen_update_rpow_le hθ0 hθ1 hm0 hθm hmM
    (a := fun _ ↦ m) (k := 0) (fun _ _ _ ↦ le_rfl)).1.1.le
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (θ * ((m : ℝ) + 1)⁻¹ ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
      linarith
    have h0 : Tendsto (fun n : ℕ ↦ θ * ((m : ℝ) + 1)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hm1)).const_mul θ
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  let T : ∀ n : ℕ, (Fin (n + 1) → Fin (M - m + 1)) → Set ℝ :=
    fun n w ↦ cylinder θ (n + 1) (seqOfFin m w)
  have ht : ∀ n w, Metric.ediam (T n w) ≤ r n := by
    intro n w
    dsimp only [T]
    rw [← cylLen_eq_ediam hθ0 hm0 hθm (Nat.succ_pos n) (fun i _ _ ↦ seqOfFin_ge m w i)]
    exact ENNReal.ofReal_le_ofReal
      (cylLen_le_mul_inv_pow hθ0 hm0 hθm (fun i _ _ ↦ seqOfFin_ge m w i))
  have hcov : ∀ n : ℕ, boundedDigitsSet θ m M ⊆ ⋃ w, T n w := by
    intro n x hx
    rw [mem_boundedDigitsSet_iff] at hx
    have hfin : ∀ i : ℕ, 1 ≤ i → digit θ x i = (natDigit θ x i : ℕ∞) ∧
        m ≤ natDigit θ x i ∧ natDigit θ x i ≤ M := by
      intro i hi1
      obtain ⟨hlow, hhigh⟩ := hx.2.2.2 i hi1
      obtain ⟨d, (hd : (d : ℕ∞) = digit θ x i)⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top M) hhigh)
      have hnat : natDigit θ x i = d := by rw [natDigit_def, ← hd]; rfl
      rw [← hd, Nat.cast_le] at hlow hhigh
      rw [hnat, hd]
      exact ⟨rfl, hlow, hhigh⟩
    let w : Fin (n + 1) → Fin (M - m + 1) :=
      fun i ↦ ⟨natDigit θ x (i.val + 1) - m, by
        have := (hfin (i.val + 1) (Nat.succ_pos i.val)).2.2
        omega⟩
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    dsimp only [T]
    rw [mem_cylinder_iff]
    refine ⟨hx.1, hx.2.1, hx.2.2.1, fun i hi1 hin ↦ ?_⟩
    have hseq_eq : seqOfFin m w i = natDigit θ x i := by
      simp only [seqOfFin, hi1, hin, and_self, ↓reduceDIte, w]
      have hidx : i - 1 + 1 = i := by omega
      have hge := (hfin i hi1).2.1
      rw [hidx]
      omega
    rw [hseq_eq]
    exact (hfin i hi1).1
  have hsum : ∀ n : ℕ, (∑' w, Metric.ediam (T n w) ^ t) ≤ ENNReal.ofReal (θ ^ t) := by
    intro n
    rw [tsum_fintype]
    have hterm : ∀ w : Fin (n + 1) → Fin (M - m + 1),
        Metric.ediam (T n w) ^ t = ENNReal.ofReal (cylLen θ (seqOfFin m w) (n + 1) ^ t) := by
      intro w
      have hpos : 0 < cylLen θ (seqOfFin m w) (n + 1) :=
        cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfFin_ge m w i))
      dsimp only [T]
      rw [← cylLen_eq_ediam hθ0 hm0 hθm (Nat.succ_pos n) (fun i _ _ ↦ seqOfFin_ge m w i),
        ENNReal.ofReal_rpow_of_nonneg hpos.le ht0]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ Real.rpow_nonneg
        (cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfFin_ge m w i))).le t)]
    exact ENNReal.ofReal_le_ofReal (sum_cylLen_seqOfFin_le hθ0 hθ1 hm0 hθm hmM n)
  exact Dynamics.dimH_le_of_forall_ediam_le_tsum ht0 hr T ENNReal.ofReal_ne_top ht hcov hsum

/-- Jarn\'ik-type Hausdorff dimension upper bound for `unrestrictedBoundedDigitsSet θ m M`. -/
theorem dimH_unrestrictedBoundedDigitsSet_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    dimH (unrestrictedBoundedDigitsSet θ m M) ≤
      ENNReal.ofReal
        (1 - (m : ℝ) / (((M : ℝ) + 2) * Real.log (2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ)))) := by
  rw [← dimH_boundedDigitsSet_eq_unrestricted]
  exact dimH_boundedDigitsSet_le hθ0 hθ1 hm0 hθm hmM

end UpperBound

section LowerBound

private def digitOf (m : ℕ) {N : ℕ} (y : Fin N) : ℕ := m + y.val

private def seqOfInf (m : ℕ) {N : ℕ} (w : ℕ → Fin N) : ℕ → ℕ :=
  fun i ↦ if i = 0 then m else digitOf m (w (i - 1))

private lemma seqOfInf_ge (m : ℕ) {N : ℕ} (w : ℕ → Fin N) (i : ℕ) :
    m ≤ seqOfInf m w i := by simp only [seqOfInf, digitOf]; split_ifs <;> omega

private lemma seqOfInf_le (m M : ℕ) (hmM : m ≤ M) (w : ℕ → Fin (M - m + 1)) (i : ℕ) :
    seqOfInf m w i ≤ M := by
  simp only [seqOfInf, digitOf]
  split_ifs with h
  · exact hmM
  · have hy := (w (i - 1)).isLt
    omega

private def prefixSeq (m n : ℕ) {N : ℕ} (x : Π _ : Finset.Iic n, Fin N) : ℕ → ℕ :=
  fun i ↦ if h : 1 ≤ i ∧ i ≤ n + 1 then digitOf m (x ⟨i - 1, Finset.mem_Iic.2 (by omega)⟩) else m

private lemma prefixSeq_ge (m n : ℕ) {N : ℕ} (x : Π _ : Finset.Iic n, Fin N) (i : ℕ) :
    m ≤ prefixSeq m n x i := by simp only [prefixSeq, digitOf]; split_ifs <;> omega

private lemma prefixSeq_congr_frestrictLe (m n : ℕ) {N : ℕ} (w : ℕ → Fin N)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) :
    prefixSeq m n (Preorder.frestrictLe n w) i = seqOfInf m w i := by
  have hi0 : i ≠ 0 := by omega
  simp only [prefixSeq, hi1, hin, and_self, ↓reduceDIte, Preorder.frestrictLe_apply,
    seqOfInf, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]

private lemma prefixSeq_update_congr (m n : ℕ) {N : ℕ} (w : ℕ → Fin N)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 2) :
    Function.update (prefixSeq m n (Preorder.frestrictLe n w)) (n + 2)
      (digitOf m (w (n + 1))) i = seqOfInf m w i := by
  rcases eq_or_ne i (n + 2) with rfl | hne
  · simp [seqOfInf]
  · rw [Function.update_of_ne hne]
    exact prefixSeq_congr_frestrictLe m n w i hi1 (by omega)

private noncomputable def normalizedPMF {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ y, 0 < w y) : PMF α :=
  let W : ℝ := ∑ y, w y
  have hW : 0 < W := Finset.sum_pos (fun y _ ↦ hw y) Finset.univ_nonempty
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (w y / W)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (hw y).le hW.le),
      ← Finset.sum_div, div_self hW.ne', ENNReal.ofReal_one])

private noncomputable def initPMF (θ : ℝ) (hθ0 : 0 < θ) (m M : ℕ) (hm0 : 0 < m)
    (s : ℝ) : PMF (Fin (M - m + 1)) :=
  normalizedPMF (fun y ↦ cylLen θ (fun _ ↦ digitOf m y) 1 ^ s)
    fun y ↦ Real.rpow_pos_of_pos
      (cylLen_pos hθ0 (fun _ _ _ ↦ Nat.le_add_right m y.val |>.trans' hm0)) s

private noncomputable def stepKernel (θ : ℝ) (hθ0 : 0 < θ) (m M : ℕ) (hm0 : 0 < m)
    (s : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (Π _ : Finset.Iic n, Fin (M - m + 1)) (Fin (M - m + 1)) where
  toFun x :=
    (normalizedPMF
      (fun y ↦ cylLen θ (Function.update (prefixSeq m n x) (n + 2) (digitOf m y)) (n + 2) ^ s)
      fun y ↦ by
        refine Real.rpow_pos_of_pos (cylLen_pos hθ0 fun i _ _ ↦ ?_) s
        rcases eq_or_ne i (n + 2) with rfl | hne
        · simp only [Function.update_self, digitOf]
          omega
        · rw [Function.update_of_ne hne]
          exact hm0.trans_le (prefixSeq_ge m n x i)).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S _ T _ ↦ ?_
    have hsing : ∀ u : (Π _ : Finset.Iic n, Fin (M - m + 1)),
        MeasurableSet ({u} : Set (Π _ : Finset.Iic n, Fin (M - m + 1))) := fun u ↦ by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun i ↦ MeasurableSet.singleton (u i)
    rw [← Set.biUnion_of_singleton (_ ⁻¹' T)]
    exact MeasurableSet.biUnion (Set.toFinite _).countable fun u _ ↦ hsing u

private instance instIsMarkovKernelStepKernel (θ : ℝ) (hθ0 : 0 < θ) (m M : ℕ) (hm0 : 0 < m)
    (s : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (stepKernel θ hθ0 m M hm0 s n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private def symCyl {N : ℕ} (n : ℕ) (w : ℕ → Fin N) : Set (ℕ → Fin N) :=
  {x | ∀ i ≤ n, x i = w i}

private lemma symCyl_eq_preimage_frestrictLe {N : ℕ} (n : ℕ) (w : ℕ → Fin N) :
    symCyl n w =
      (Preorder.frestrictLe n) ⁻¹'
        ({Preorder.frestrictLe n w} : Set (Π _ : Finset.Iic n, Fin N)) := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  simp [symCyl]

private lemma symCyl_succ {N : ℕ} (n : ℕ) (w : ℕ → Fin N) :
    symCyl (n + 1) w =
      (fun x : ℕ → Fin N ↦ (Preorder.frestrictLe n x, x (n + 1))) ⁻¹'
        (({Preorder.frestrictLe n w} : Set (Π _ : Finset.Iic n, Fin N)) ×ˢ {w (n + 1)}) := by
  ext x
  simp only [symCyl, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
    funext_iff, Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩,
    fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_or_eq_of_le hi).elim (fun hlt ↦ h1 i (Nat.lt_succ_iff.mp hlt))
      (fun heq ↦ heq ▸ h2)⟩

private lemma isOpen_symCyl {N : ℕ} (n : ℕ) (w : ℕ → Fin N) : IsOpen (symCyl n w) := by
  have heq : symCyl n w =
      Set.pi (Finset.Iic n : Set ℕ) (fun i ↦ ({w i} : Set (Fin N))) := by
    ext x
    simp [symCyl]
  rw [heq]
  exact isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _

private lemma trajMeasure_symCyl_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    let s := 1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))
    let μ₀ : Measure (Fin (M - m + 1)) := (initPMF θ hθ0 m M hm0 s).toMeasure
    let κ := stepKernel θ hθ0 m M hm0 s
    let ν := ProbabilityTheory.Kernel.trajMeasure μ₀ κ
    ∀ (n : ℕ) (w : ℕ → Fin (M - m + 1)),
      ν (symCyl n w) ≤ ENNReal.ofReal (θ ^ (-s) * cylLen θ (seqOfInf m w) (n + 1) ^ s) := by
  intro s μ₀ κ ν n
  induction n with
  | zero =>
    intro w
    have hmap0 : ν.map (Preorder.frestrictLe 0) =
        μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin (M - m + 1))).symm := by
      dsimp only [ν]
      rw [ProbabilityTheory.Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        ProbabilityTheory.Kernel.traj_map_frestrictLe,
        ProbabilityTheory.Kernel.partialTraj_self,
        show (⇑(ProbabilityTheory.Kernel.id :
          ProbabilityTheory.Kernel (Π _ : Finset.Iic 0, Fin (M - m + 1)) _)) =
          Measure.dirac from funext ProbabilityTheory.Kernel.id_apply,
        Measure.bind_dirac]
    have hmeas_symCyl0 : ν (symCyl 0 w) = μ₀ {w 0} := by
      rw [symCyl_eq_preimage_frestrictLe 0,
        ← Measure.map_apply (Preorder.measurable_frestrictLe 0) (MeasurableSet.singleton _),
        hmap0,
        Measure.map_apply (MeasurableEquiv.piUnique
          (fun _ : Finset.Iic 0 ↦ Fin (M - m + 1))).symm.measurable (MeasurableSet.singleton _)]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, MeasurableEquiv.symm_apply_eq]
      rfl
    rw [hmeas_symCyl0]
    simp only [μ₀, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      initPMF, normalizedPMF, PMF.ofFintype_apply]
    set weight : Fin (M - m + 1) → ℝ := fun y ↦ cylLen θ (fun _ ↦ digitOf m y) 1 ^ s
    set totalW : ℝ := ∑ y : Fin (M - m + 1), weight y
    have hW_ge : θ ^ s ≤ totalW := by
      have hstep := (le_sum_cylLen_update_rpow hθ0 hθ1 hm0 hθm hmM
        (a := fun _ ↦ m) (k := 0) (fun _ _ _ ↦ le_rfl)).2
      rw [cylLen_zero] at hstep
      refine hstep.trans_eq ?_
      rw [← sum_fin_eq_Icc m M (by omega)]
      refine Finset.sum_congr rfl fun y _ ↦ congrArg (· ^ s) (cylLen_congr fun i _ hi ↦ ?_)
      have hi_eq : i = 1 := by omega
      subst hi_eq
      simp [digitOf]
    have hθs_pos : 0 < θ ^ s := Real.rpow_pos_of_pos hθ0 s
    have hlen_eq : cylLen θ (seqOfInf m w) 1 = cylLen θ (fun _ ↦ digitOf m (w 0)) 1 := by
      simp only [cylLen_def, convDen_one, convDenPrev_succ, convDen_zero, seqOfInf]
      rfl
    rw [hlen_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw_nn : 0 ≤ weight (w 0) :=
      Real.rpow_nonneg (cylLen_pos hθ0 (fun _ _ _ ↦ Nat.le_add_right m _ |>.trans' hm0)).le s
    calc
      weight (w 0) / totalW ≤ weight (w 0) / θ ^ s :=
        div_le_div_of_nonneg_left hw_nn hθs_pos hW_ge
      _ = θ ^ (-s) * weight (w 0) := by rw [Real.rpow_neg hθ0.le, div_eq_mul_inv, mul_comm]
  | succ k ih =>
    intro w
    have hprod : ν (symCyl (k + 1) w) =
        ν (symCyl k w) * κ k (Preorder.frestrictLe k w) {w (k + 1)} := by
      rw [symCyl_succ,
        ← Measure.map_apply (by fun_prop)
          ((MeasurableSet.singleton _).prod (MeasurableSet.singleton _)),
        ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        Measure.map_apply (Preorder.measurable_frestrictLe k) (MeasurableSet.singleton _),
        ← symCyl_eq_preimage_frestrictLe, smul_eq_mul]
    rw [hprod]
    dsimp only [κ, stepKernel]
    rw [ProbabilityTheory.Kernel.coe_mk,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), normalizedPMF,
      PMF.ofFintype_apply]
    set a := prefixSeq m k (Preorder.frestrictLe k w)
    set weight : Fin (M - m + 1) → ℝ :=
      fun y ↦ cylLen θ (Function.update a (k + 2) (digitOf m y)) (k + 2) ^ s
    set totalW : ℝ := ∑ y : Fin (M - m + 1), weight y
    have hW_ge : cylLen θ a (k + 1) ^ s ≤ totalW := by
      have hstep := (le_sum_cylLen_update_rpow hθ0 hθ1 hm0 hθm hmM
        (a := a) (k := k + 1) (fun i _ _ ↦ prefixSeq_ge m k _ i)).2
      refine hstep.trans_eq ?_
      rw [← sum_fin_eq_Icc m M (by omega)]
      rfl
    have hLk1_pos : 0 < cylLen θ (seqOfInf m w) (k + 1) :=
      cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfInf_ge m w i))
    have ha_congr : cylLen θ a (k + 1) = cylLen θ (seqOfInf m w) (k + 1) :=
      cylLen_congr (prefixSeq_congr_frestrictLe m k w)
    have ha_upd_congr :
        cylLen θ (Function.update a (k + 2) (digitOf m (w (k + 1)))) (k + 2) =
          cylLen θ (seqOfInf m w) (k + 2) :=
      cylLen_congr (prefixSeq_update_congr m k w)
    have hLk1s_pos : 0 < cylLen θ (seqOfInf m w) (k + 1) ^ s := Real.rpow_pos_of_pos hLk1_pos s
    have hW_ge' : cylLen θ (seqOfInf m w) (k + 1) ^ s ≤ totalW := by rwa [← ha_congr]
    have hw_eq : weight (w (k + 1)) = cylLen θ (seqOfInf m w) (k + 2) ^ s := by
      simp only [weight, ha_upd_congr]
    have hdiv_le : weight (w (k + 1)) / totalW ≤
        cylLen θ (seqOfInf m w) (k + 2) ^ s / cylLen θ (seqOfInf m w) (k + 1) ^ s := by
      rw [hw_eq]
      exact div_le_div_of_nonneg_left
        (Real.rpow_nonneg (cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfInf_ge m w i))).le s)
        hLk1s_pos hW_ge'
    have hθs_nn : 0 ≤ θ ^ (-s) := (Real.rpow_pos_of_pos hθ0 (-s)).le
    have hmul_le :
        ν (symCyl k w) * ENNReal.ofReal (weight (w (k + 1)) / totalW) ≤
          ENNReal.ofReal (θ ^ (-s) * cylLen θ (seqOfInf m w) (k + 1) ^ s) *
            ENNReal.ofReal
              (cylLen θ (seqOfInf m w) (k + 2) ^ s / cylLen θ (seqOfInf m w) (k + 1) ^ s) :=
      mul_le_mul' (ih w) (ENNReal.ofReal_le_ofReal hdiv_le)
    refine hmul_le.trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hθs_nn hLk1s_pos.le)]
    congr 1
    have hne : cylLen θ (seqOfInf m w) (k + 1) ^ s ≠ 0 := hLk1s_pos.ne'
    field_simp

private lemma exists_cylLen_le {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ i → m ≤ w i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, cylLen θ w (n + 1) ≤ δ := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    linarith
  have htend : Tendsto (fun n : ℕ ↦ θ * ((m : ℝ) + 1)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hm1)).const_mul θ
  obtain ⟨n, hn⟩ := (htend.eventually (ge_mem_nhds hδ)).exists
  exact ⟨n, (cylLen_le_mul_inv_pow hθ0 hm0 hθm (fun i hi1 _ ↦ hw i hi1)).trans hn⟩

private noncomputable def stopIdx {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (w : ℕ → Fin N) : ℕ :=
  Nat.find (exists_cylLen_le hθ0 hm0 hθm (seqOfInf m w) (fun i _ ↦ seqOfInf_ge m w i) hδ)

private lemma stopIdx_pos {θ : ℝ} (hθ0 : 0 < θ) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < (m : ℝ) * θ / ((M : ℝ) * ((M : ℝ) + 1)))
    (w : ℕ → Fin (M - m + 1)) :
    1 ≤ stopIdx hθ0 hm0 hθm hδ w := by
  by_contra h0
  have hzero : stopIdx hθ0 hm0 hθm hδ w = 0 := by omega
  have hspec := Nat.find_spec
    (exists_cylLen_le hθ0 hm0 hθm (seqOfInf m w) (fun i _ ↦ seqOfInf_ge m w i) hδ)
  change cylLen θ (seqOfInf m w) (stopIdx hθ0 hm0 hθm hδ w + 1) ≤ δ at hspec
  rw [hzero, zero_add] at hspec
  have hge := cylLen_one_ge hθ0 hm0 hθm (seqOfInf_ge m w 1) (seqOfInf_le m M (by omega) w 1)
  linarith

private lemma cylLen_stopIdx_add_one_le {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (w : ℕ → Fin N) :
    cylLen θ (seqOfInf m w) (stopIdx hθ0 hm0 hθm hδ w + 1) ≤ δ :=
  Nat.find_spec (exists_cylLen_le hθ0 hm0 hθm (seqOfInf m w) (fun i _ ↦ seqOfInf_ge m w i) hδ)

private lemma lt_cylLen_stopIdx {θ : ℝ} (hθ0 : 0 < θ) {m M : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < (m : ℝ) * θ / ((M : ℝ) * ((M : ℝ) + 1)))
    (w : ℕ → Fin (M - m + 1)) :
    δ < cylLen θ (seqOfInf m w) (stopIdx hθ0 hm0 hθm hδ w) := by
  have hpos := stopIdx_pos hθ0 hm0 hθm hmM hδ hδ_lt w
  have hmin := Nat.find_min
    (exists_cylLen_le hθ0 hm0 hθm (seqOfInf m w) (fun i _ ↦ seqOfInf_ge m w i) hδ)
    (Nat.sub_lt hpos zero_lt_one)
  have hsub : stopIdx hθ0 hm0 hθm hδ w - 1 + 1 = stopIdx hθ0 hm0 hθm hδ w :=
    Nat.sub_add_cancel hpos
  change ¬ cylLen θ (seqOfInf m w) (stopIdx hθ0 hm0 hθm hδ w - 1 + 1) ≤ δ at hmin
  rw [hsub] at hmin
  exact lt_of_not_ge hmin

private lemma symCyl_stopIdx_congr {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {w w' : ℕ → Fin N} (hw' : w' ∈ symCyl (stopIdx hθ0 hm0 hθm hδ w) w) :
    symCyl (stopIdx hθ0 hm0 hθm hδ w') w' = symCyl (stopIdx hθ0 hm0 hθm hδ w) w := by
  set k := stopIdx hθ0 hm0 hθm hδ w
  have hcongr : ∀ j ≤ k + 1, cylLen θ (seqOfInf m w') j = cylLen θ (seqOfInf m w) j := by
    intro j hj
    refine cylLen_congr fun i hi1 hij ↦ ?_
    have hi0 : i ≠ 0 := by omega
    simp only [seqOfInf, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), hw' (i - 1) (by omega)]
  have hk_eq : stopIdx hθ0 hm0 hθm hδ w' = k := by
    refine (Nat.find_eq_iff _).mpr ⟨?_, fun j hj ↦ ?_⟩
    · rw [hcongr (k + 1) le_rfl]
      exact cylLen_stopIdx_add_one_le hθ0 hm0 hθm hδ w
    · rw [hcongr (j + 1) (by omega)]
      exact Nat.find_min
        (exists_cylLen_le hθ0 hm0 hθm (seqOfInf m w) (fun i _ ↦ seqOfInf_ge m w i) hδ) hj
  rw [hk_eq]
  ext x
  simp only [symCyl, Set.mem_ofPred_eq]
  exact ⟨fun hx i hi ↦ (hx i hi).trans (hw' i hi),
    fun hx i hi ↦ (hx i hi).trans (hw' i hi).symm⟩

private lemma sSup_sub_sInf_le_diam {S : Set ℝ} (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    sSup S - sInf S ≤ Metric.diam S := by
  have h1 : ∀ y ∈ S, sSup S - Metric.diam S ≤ y := by
    intro y hy
    rw [sub_le_iff_le_add]
    refine csSup_le hne fun x hx ↦ ?_
    have hdist : x - y ≤ Metric.diam S :=
      (le_abs_self (x - y)).trans (Real.dist_eq x y ▸ Metric.dist_le_diam_of_mem hbdd hx hy)
    linarith
  linarith [le_csInf hne h1]

private lemma measure_closure_le_of_pos_diam {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M)
    {U : Set ℝ} (hU_ne_top : Metric.ediam U ≠ ⊤)
    (hdiam_pos : 0 < Metric.diam U)
    (hdiam_le : Metric.diam U ≤ θ / ((M : ℝ) * ((M : ℝ) + 1))) :
    let s := 1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))
    let μ₀ : Measure (Fin (M - m + 1)) := (initPMF θ hθ0 m M hm0 s).toMeasure
    let κ := stepKernel θ hθ0 m M hm0 s
    let ν := ProbabilityTheory.Kernel.trajMeasure μ₀ κ
    let f : (ℕ → Fin (M - m + 1)) → ℝ := fun w ↦ evalSeq θ (seqOfInf m w)
    Continuous f →
      ν (f ⁻¹' closure U) ≤
        ((6 * (M + 1) ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (θ ^ (-s)) * Metric.ediam U ^ s) := by
  intro s μ₀ κ ν f hf_cont
  have hs_pos : 0 < s := (le_sum_cylLen_update_rpow hθ0 hθ1 hm0 hθm hmM
    (a := fun _ ↦ m) (k := 0) (fun _ _ _ ↦ le_rfl)).1.1
  have hm2 : 2 ≤ m := two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hM2 : 2 ≤ M := by omega
  have hθs_pos : 0 < θ ^ (-s) := Real.rpow_pos_of_pos hθ0 (-s)
  rcases Set.eq_empty_or_nonempty (f ⁻¹' closure U) with hempty | ⟨w₀, hw₀⟩
  · rw [hempty, measure_empty]
    exact bot_le
  set δ_U : ℝ := Metric.diam U
  have hδ_lt : δ_U < (m : ℝ) * θ / ((M : ℝ) * ((M : ℝ) + 1)) := by
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr hm2
    have hnum : 1 * θ < (m : ℝ) * θ := mul_lt_mul_of_pos_right hm_gt1 hθ0
    rw [one_mul] at hnum
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (hm0.trans (by omega))
    exact hdiam_le.trans_lt (div_lt_div_of_pos_right hnum (by positivity))
  have hcomp_K : IsCompact (f ⁻¹' closure U) := (isClosed_closure.preimage hf_cont).isCompact
  have hcov_K : (f ⁻¹' closure U) ⊆
      ⋃ w : f ⁻¹' closure U, symCyl (stopIdx hθ0 hm0 hθm hdiam_pos w.val) w.val :=
    fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, fun _ _ ↦ rfl⟩
  obtain ⟨t, ht_cov⟩ := hcomp_K.elim_finite_subcover
    (fun w : f ⁻¹' closure U ↦ symCyl (stopIdx hθ0 hm0 hθm hdiam_pos w.val) w.val)
    (fun w ↦ isOpen_symCyl _ _) hcov_K
  let S : Finset (Set (ℕ → Fin (M - m + 1))) :=
    t.image (fun w : f ⁻¹' closure U ↦ symCyl (stopIdx hθ0 hm0 hθm hdiam_pos w.val) w.val)
  have hS_cov : (f ⁻¹' closure U) ⊆ ⋃ C ∈ S, C := by
    intro w hw
    obtain ⟨w', hw't, hww'⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
    exact Set.mem_iUnion₂.mpr
      ⟨symCyl (stopIdx hθ0 hm0 hθm hdiam_pos w'.val) w'.val,
        Finset.mem_image_of_mem _ hw't, hww'⟩
  have hS_rep : ∀ C ∈ S, ∃ w ∈ f ⁻¹' closure U,
      C = symCyl (stopIdx hθ0 hm0 hθm hdiam_pos w) w := by
    intro C hC
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨w.val, w.property, rfl⟩
  choose rep hrep_mem hrep_eq using hS_rep
  let kOf : ∀ C ∈ S, ℕ := fun C hC ↦ stopIdx hθ0 hm0 hθm hdiam_pos (rep C hC) + 1
  let endA : ∀ C ∈ S, ℝ := fun C hC ↦
    min (mobiusEval θ (seqOfInf m (rep C hC)) (kOf C hC) 0)
      (mobiusEval θ (seqOfInf m (rep C hC)) (kOf C hC) θ)
  let endB : ∀ C ∈ S, ℝ := fun C hC ↦
    max (mobiusEval θ (seqOfInf m (rep C hC)) (kOf C hC) 0)
      (mobiusEval θ (seqOfInf m (rep C hC)) (kOf C hC) θ)
  let cylIoo : Set (ℕ → Fin (M - m + 1)) → Set ℝ :=
    fun C ↦ if hC : C ∈ S then Set.Ioo (endA C hC) (endB C hC) else ∅
  have hdisj : Set.PairwiseDisjoint (S : Set (Set (ℕ → Fin (M - m + 1)))) cylIoo := by
    intro C₁ hC₁ C₂ hC₂ hne
    have hC₁' : C₁ ∈ S := hC₁
    have hC₂' : C₂ ∈ S := hC₂
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    dsimp only [cylIoo] at hx₁ hx₂
    rw [dite_eq_left hC₁'] at hx₁
    rw [dite_eq_left hC₂'] at hx₂
    have hfull₁ := (mem_fullCylinder_iff.mp (Ioo_subset_fullCylinder hθ0 hm0 hθm (Nat.succ_pos _)
      (fun i _ _ ↦ seqOfInf_ge m (rep C₁ hC₁') i) hx₁)).2.2
    have hfull₂ := (mem_fullCylinder_iff.mp (Ioo_subset_fullCylinder hθ0 hm0 hθm (Nat.succ_pos _)
      (fun i _ _ ↦ seqOfInf_ge m (rep C₂ hC₂') i) hx₂)).2.2
    have hmem_of_le : ∀ A (hA : A ∈ S) B (hB : B ∈ S),
        (∀ i, 1 ≤ i → i ≤ stopIdx hθ0 hm0 hθm hdiam_pos (rep A hA) + 1 →
          digit θ x i = (seqOfInf m (rep A hA) i : ℕ∞)) →
        (∀ i, 1 ≤ i → i ≤ stopIdx hθ0 hm0 hθm hdiam_pos (rep B hB) + 1 →
          digit θ x i = (seqOfInf m (rep B hB) i : ℕ∞)) →
        stopIdx hθ0 hm0 hθm hdiam_pos (rep A hA) ≤
          stopIdx hθ0 hm0 hθm hdiam_pos (rep B hB) →
        A = B := by
      intro A hA B hB hfA hfB hle
      have hmem : rep B hB ∈ symCyl (stopIdx hθ0 hm0 hθm hdiam_pos (rep A hA)) (rep A hA) := by
        intro i hi
        have hdA := hfA (i + 1) (Nat.succ_pos i) (Nat.add_le_add_right hi 1)
        have hdB := hfB (i + 1) (Nat.succ_pos i) (Nat.add_le_add_right (hi.trans hle) 1)
        have hcast : ((digitOf m (rep A hA i) : ℕ) : ℕ∞) =
            ((digitOf m (rep B hB i) : ℕ) : ℕ∞) := by
          simpa [seqOfInf] using hdA.symm.trans hdB
        exact (Fin.ext (Nat.add_left_cancel (Nat.cast_injective hcast))).symm
      rw [hrep_eq A hA, hrep_eq B hB]
      exact (symCyl_stopIdx_congr hθ0 hm0 hθm hdiam_pos hmem).symm
    rcases le_total (stopIdx hθ0 hm0 hθm hdiam_pos (rep C₁ hC₁'))
        (stopIdx hθ0 hm0 hθm hdiam_pos (rep C₂ hC₂')) with hle | hle
    · exact hne (hmem_of_le C₁ hC₁' C₂ hC₂' hfull₁ hfull₂ hle)
    · exact hne (hmem_of_le C₂ hC₂' C₁ hC₁' hfull₂ hfull₁ hle).symm
  have hcl_ne : (closure U).Nonempty := ⟨f w₀, hw₀⟩
  have hcl_bdd : Bornology.IsBounded (closure U) :=
    Metric.isBounded_iff_ediam_ne_top.mpr (Metric.ediam_closure U ▸ hU_ne_top)
  set a_U : ℝ := sInf (closure U)
  set b_U : ℝ := sSup (closure U)
  have hba_le : b_U - a_U ≤ δ_U := by
    have h := sSup_sub_sInf_le_diam hcl_ne hcl_bdd
    rwa [Metric.diam_closure] at h
  have hlen_sub : ∀ C (hC : C ∈ S),
      endB C hC - endA C hC = cylLen θ (seqOfInf m (rep C hC)) (kOf C hC) := by
    intro C hC
    rw [cylLen_eq_diam hθ0 hm0 hθm (Nat.succ_pos _)
      (fun i _ _ ↦ seqOfInf_ge m (rep C hC) i),
      ← Metric.diam_closure,
      closure_cylinder_eq_Icc hθ0 hm0 hθm (Nat.succ_pos _)
        (fun i _ _ ↦ seqOfInf_ge m (rep C hC) i)]
    exact (Real.diam_Icc min_le_max).symm
  have hsub_box : ∀ C (hC : C ∈ S), cylIoo C ⊆ Set.Icc (a_U - δ_U) (b_U + δ_U) := by
    intro C hC z hz
    dsimp only [cylIoo] at hz
    rw [dite_eq_left hC] at hz
    have hfw_icc := fullCylinder_subset_Icc hθ0 hm0 hθm (kOf C hC)
      (fun i _ _ ↦ seqOfInf_ge m (rep C hC) i)
      (evalSeq_mem_fullCylinder hθ0 hm0 hθm (fun i _ ↦ seqOfInf_ge m (rep C hC) i) (kOf C hC))
    have ha_le : a_U ≤ f (rep C hC) := csInf_le hcl_bdd.bddBelow (hrep_mem C hC)
    have hb_ge : f (rep C hC) ≤ b_U := le_csSup hcl_bdd.bddAbove (hrep_mem C hC)
    have hlen_le : endB C hC - endA C hC ≤ δ_U := by
      rw [hlen_sub C hC]
      exact cylLen_stopIdx_add_one_le hθ0 hm0 hθm hdiam_pos (rep C hC)
    exact ⟨by linarith [hfw_icc.2, hz.1], by linarith [hfw_icc.1, hz.2]⟩
  have hvol_low : ∀ C (hC : C ∈ S),
      ENNReal.ofReal (δ_U / (2 * ((M : ℝ) + 1) ^ 2)) ≤ volume (cylIoo C) := by
    intro C hC
    dsimp only [cylIoo]
    rw [dite_eq_left hC, Real.volume_Ioo, hlen_sub C hC]
    refine ENNReal.ofReal_le_ofReal ?_
    set w := rep C hC
    set k := stopIdx hθ0 hm0 hθm hdiam_pos w
    have hδ_lt_k : δ_U < cylLen θ (seqOfInf m w) k :=
      lt_cylLen_stopIdx hθ0 hm0 hθm hmM hdiam_pos hδ_lt w
    have hupd : Function.update (seqOfInf m w) (k + 1) (digitOf m (w k)) = seqOfInf m w := by
      ext i
      rcases eq_or_ne i (k + 1) with rfl | hne
      · simp [seqOfInf]
      · rw [Function.update_of_ne hne]
    have hratio := cylLen_div_update_le hθ0 hm0 hθm hM2 (a := seqOfInf m w) (k := k)
      (d := digitOf m (w k)) (fun i _ _ ↦ seqOfInf_ge m w i)
      (Nat.succ_le_of_lt (hm0.trans_le (by simp [digitOf])))
      (by simpa [seqOfInf] using seqOfInf_le m M (by omega) w (k + 1))
    rw [hupd] at hratio
    have hLk1_pos : 0 < cylLen θ (seqOfInf m w) (k + 1) :=
      cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfInf_ge m w i))
    have hK_le : 2 * (M : ℝ) * ((M : ℝ) + 1) / (m : ℝ) ≤ 2 * ((M : ℝ) + 1) ^ 2 := by
      have hdiv1 := div_le_div_of_nonneg_left
        (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) * ((M : ℝ) + 1)) zero_lt_one
        ((Nat.one_le_cast (α := ℝ)).mpr hm0)
      rw [div_one] at hdiv1
      exact hdiv1.trans (by nlinarith)
    have hdiv_le : cylLen θ (seqOfInf m w) k ≤
        2 * ((M : ℝ) + 1) ^ 2 * cylLen θ (seqOfInf m w) (k + 1) := by
      rw [← div_le_iff₀ hLk1_pos]
      exact hratio.trans hK_le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcard_le : (S.card : ℝ) ≤ 6 * ((M : ℝ) + 1) ^ 2 := by
    have hvol_sum :
        ∑ C ∈ S, ENNReal.ofReal (δ_U / (2 * ((M : ℝ) + 1) ^ 2)) ≤
          volume (Set.Icc (a_U - δ_U) (b_U + δ_U)) := by
      calc
        ∑ C ∈ S, ENNReal.ofReal (δ_U / (2 * ((M : ℝ) + 1) ^ 2))
          ≤ ∑ C ∈ S, volume (cylIoo C) := Finset.sum_le_sum fun C hC ↦ hvol_low C hC
        _ = volume (⋃ C ∈ S, cylIoo C) :=
            (measure_biUnion_finset hdisj (fun C hC ↦ by
              dsimp only [cylIoo]; rw [dite_eq_left hC]; exact measurableSet_Ioo)).symm
        _ ≤ volume (Set.Icc (a_U - δ_U) (b_U + δ_U)) := measure_mono (Set.iUnion₂_subset hsub_box)
    rw [Real.volume_Icc, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_sum
    have hrhs_nn : 0 ≤ (b_U + δ_U) - (a_U - δ_U) := by
      linarith [(csInf_le hcl_bdd.bddBelow hcl_ne.some_mem).trans
        (le_csSup hcl_bdd.bddAbove hcl_ne.some_mem)]
    have hmul_le : ((S.card : ℝ) * δ_U) / (2 * ((M : ℝ) + 1) ^ 2) ≤ 3 * δ_U := by
      have h1 : (S.card : ℝ) * (δ_U / (2 * ((M : ℝ) + 1) ^ 2)) ≤ (b_U + δ_U) - (a_U - δ_U) :=
        (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hvol_sum
      have h2 : (b_U + δ_U) - (a_U - δ_U) ≤ 3 * δ_U := by linarith
      have h3 := h1.trans h2
      rwa [mul_div_assoc'] at h3
    rw [div_le_iff₀ (by positivity)] at hmul_le
    exact le_of_mul_le_mul_right (by linarith) hdiam_pos
  calc
    ν (f ⁻¹' closure U) ≤ ν (⋃ C ∈ S, C) := measure_mono hS_cov
    _ ≤ ∑ C ∈ S, ν C := measure_biUnion_finset_le S id
    _ ≤ ∑ C ∈ S, (ENNReal.ofReal (θ ^ (-s)) * Metric.ediam U ^ s) := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        rw [hrep_eq C hC]
        refine (trajMeasure_symCyl_le hθ0 hθ1 hm0 hθm hmM
          (stopIdx hθ0 hm0 hθm hdiam_pos (rep C hC)) (rep C hC)).trans ?_
        have hlen_nn : 0 ≤ cylLen θ (seqOfInf m (rep C hC))
            (stopIdx hθ0 hm0 hθm hdiam_pos (rep C hC) + 1) :=
          (cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfInf_ge m (rep C hC) i))).le
        have hrpow := Real.rpow_le_rpow hlen_nn
          (cylLen_stopIdx_add_one_le hθ0 hm0 hθm hdiam_pos (rep C hC)) hs_pos.le
        rw [ENNReal.ofReal_mul hθs_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have h2 : ENNReal.ofReal (δ_U ^ s) = Metric.ediam U ^ s := by
          change ENNReal.ofReal ((Metric.ediam U).toReal ^ s) = Metric.ediam U ^ s
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs_pos.le,
            ENNReal.ofReal_toReal hU_ne_top]
        exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq h2
    _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal (θ ^ (-s)) * Metric.ediam U ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((6 * (M + 1) ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (θ ^ (-s)) * Metric.ediam U ^ s) := by
        gcongr; exact_mod_cast hcard_le

/-- Jarn\'ik-type Hausdorff dimension lower bound for `unrestrictedBoundedDigitsSet θ m M`:
$1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)} \le \dim_{\mathrm{H}}(\widetilde{X}_M)$. -/
theorem le_dimH_unrestrictedBoundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    ENNReal.ofReal
        (1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))) ≤
      dimH (unrestrictedBoundedDigitsSet θ m M) := by
  classical
  set s := 1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))
  have hs_pos : 0 < s := (le_sum_cylLen_update_rpow hθ0 hθ1 hm0 hθm hmM
    (a := fun _ ↦ m) (k := 0) (fun _ _ _ ↦ le_rfl)).1.1
  let μ₀ : Measure (Fin (M - m + 1)) := (initPMF θ hθ0 m M hm0 s).toMeasure
  let κ := stepKernel θ hθ0 m M hm0 s
  let ν : Measure (ℕ → Fin (M - m + 1)) := ProbabilityTheory.Kernel.trajMeasure μ₀ κ
  let f : (ℕ → Fin (M - m + 1)) → ℝ := fun w ↦ evalSeq θ (seqOfInf m w)
  have hf_cont : Continuous f := by
    let phi : Fin (M - m + 1) → {d : ℕ // m ≤ d ∧ d ≤ M} :=
      fun y ↦ ⟨digitOf m y, Nat.le_add_right m _,
        Nat.add_le_of_le_sub' (by omega) (Nat.le_pred_of_lt y.isLt)⟩
    have hcomp : f =
        (fun u : ℕ → {d : ℕ // m ≤ d ∧ d ≤ M} ↦
          evalSeq θ (fun n ↦ if n = 0 then m else (u (n - 1)).val)) ∘
          (fun w n ↦ phi (w n)) := by
      ext w
      refine evalSeq_congr fun n hn ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      simp [phi, seqOfInf]
    rw [hcomp]
    exact (continuous_evalSeq_subtype hθ0 hm0 hθm M).comp
      (continuous_pi fun n ↦ (continuous_of_discreteTopology (f := phi)).comp (continuous_apply n))
  have hf_range : Set.range f ⊆ unrestrictedBoundedDigitsSet θ m M := by
    rintro _ ⟨w, rfl⟩
    rw [mem_unrestrictedBoundedDigitsSet_iff]
    have hioo := evalSeq_mem_Ioo hθ0 hm0 hθm (fun i _ ↦ seqOfInf_ge m w i)
    refine ⟨hioo.1.le, hioo.2.le, fun n hn ↦ ?_⟩
    rw [digit_evalSeq hθ0 hm0 hθm (fun i _ ↦ seqOfInf_ge m w i) hn, Nat.cast_le, Nat.cast_le]
    exact ⟨seqOfInf_ge m w n, seqOfInf_le m M (by omega) w n⟩
  let μ : Measure ℝ := ν.map f
  have hμ_supp : μ (unrestrictedBoundedDigitsSet θ m M) ≠ 0 := by
    have hcomp_range : IsCompact (Set.range f) := Set.image_univ ▸ isCompact_univ.image hf_cont
    have hμ_range : μ (Set.range f) = 1 := by
      rw [Measure.map_apply hf_cont.measurable hcomp_range.isClosed.measurableSet,
        Set.preimage_range, measure_univ]
    exact (lt_of_lt_of_le zero_lt_one (hμ_range ▸ measure_mono hf_range)).ne'
  set ε₀ : ℝ := θ / ((M : ℝ) * ((M : ℝ) + 1))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (hm0.trans (by omega))
  have hε₀_pos : 0 < ε₀ := by positivity
  set C_real : ℝ := 6 * ((M : ℝ) + 1) ^ 2 * θ ^ (-s)
  have hθs_pos : 0 < θ ^ (-s) := Real.rpow_pos_of_pos hθ0 (-s)
  have hC_pos : 0 < C_real := by positivity
  let C : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  have hC_ne : C ≠ 0 := NNReal.coe_ne_zero.mp hC_pos.ne'
  refine Dynamics.le_dimH_of_forall_ediam_le hs_pos.le μ hμ_supp
    hC_ne (ENNReal.ofReal_pos.mpr hε₀_pos) fun U hU ↦ ?_
  have hU_ne_top : Metric.ediam U ≠ ⊤ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
  have hμ_le_cl : μ U ≤ ν (f ⁻¹' closure U) :=
    (measure_mono subset_closure).trans_eq
      (Measure.map_apply hf_cont.measurable isClosed_closure.measurableSet)
  have hdiam_le : Metric.diam U ≤ ε₀ := ENNReal.toReal_le_of_le_ofReal hε₀_pos.le hU
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := U)) with hdiam0 | hdiam_pos
  · rcases Set.eq_empty_or_nonempty (f ⁻¹' closure U) with hempty | ⟨w₀, hw₀⟩
    · rw [hempty, measure_empty] at hμ_le_cl
      exact hμ_le_cl.trans bot_le
    have hediam0 : Metric.ediam (closure U) = 0 := by
      rw [Metric.ediam_closure, ← ENNReal.ofReal_toReal hU_ne_top]
      simp [Metric.diam] at hdiam0
      simp [hdiam0]
    have hsub_cyl : ∀ n : ℕ, f ⁻¹' closure U ⊆ symCyl n w₀ := by
      intro n w hw i hi
      have hfw : f w = f w₀ := edist_le_zero.mp (hediam0 ▸ Metric.edist_le_ediam_of_mem hw hw₀)
      have h1 : natDigit θ (f w) (i + 1) = digitOf m (w i) :=
        natDigit_evalSeq hθ0 hm0 hθm (fun j _ ↦ seqOfInf_ge m w j) (Nat.succ_pos i)
      have h2 : natDigit θ (f w₀) (i + 1) = digitOf m (w₀ i) :=
        natDigit_evalSeq hθ0 hm0 hθm (fun j _ ↦ seqOfInf_ge m w₀ j) (Nat.succ_pos i)
      rw [hfw] at h1
      exact Fin.ext (Nat.add_left_cancel (h1.symm.trans h2))
    have hle_seq : ∀ n : ℕ,
        ν (f ⁻¹' closure U) ≤ ENNReal.ofReal (θ ^ (-s) * (θ * ((m : ℝ) + 1)⁻¹ ^ n) ^ s) := by
      intro n
      refine ((measure_mono (hsub_cyl n)).trans
        (trajMeasure_symCyl_le hθ0 hθ1 hm0 hθm hmM n w₀)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hlen_pos : 0 < cylLen θ (seqOfInf m w₀) (n + 1) :=
        cylLen_pos hθ0 (fun i _ _ ↦ hm0.trans_le (seqOfInf_ge m w₀ i))
      have hlen_le := cylLen_le_mul_inv_pow hθ0 hm0 hθm (n := n) (fun i _ _ ↦ seqOfInf_ge m w₀ i)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlen_pos.le hlen_le hs_pos.le) hθs_pos.le
    have htend : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (θ ^ (-s) * (θ * ((m : ℝ) + 1)⁻¹ ^ n) ^ s)) atTop (𝓝 0) := by
      have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
        have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
        linarith
      have hpow_tend : Tendsto (fun n : ℕ ↦ (((m : ℝ) + 1)⁻¹ ^ s) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hm1) hs_pos)
      have heq : ∀ n : ℕ, θ ^ (-s) * (θ * ((m : ℝ) + 1)⁻¹ ^ n) ^ s =
          (θ ^ (-s) * θ ^ s) * (((m : ℝ) + 1)⁻¹ ^ s) ^ n := by
        intro n
        rw [Real.mul_rpow hθ0.le (by positivity), ← Real.rpow_natCast (((m : ℝ) + 1)⁻¹) n,
          ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) s,
          Real.rpow_mul (by positivity), Real.rpow_natCast]
        ring
      have h0 : Tendsto (fun n : ℕ ↦ (θ ^ (-s) * θ ^ s) * (((m : ℝ) + 1)⁻¹ ^ s) ^ n)
          atTop (𝓝 0) := by simpa only [mul_zero] using hpow_tend.const_mul (θ ^ (-s) * θ ^ s)
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (h0.congr fun n ↦ (heq n).symm)
      rwa [ENNReal.ofReal_zero] at hcomp
    exact (hμ_le_cl.trans (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_seq)).trans bot_le
  · have hcl_le := measure_closure_le_of_pos_diam hθ0 hθ1 hm0 hθm hmM hU_ne_top hdiam_pos
      hdiam_le hf_cont
    have hC_eq :
        ((6 * (M + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (θ ^ (-s)) = (C : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      exact ENNReal.ofReal_eq_coe_nnreal hC_pos.le
    refine hμ_le_cl.trans (hcl_le.trans_eq ?_)
    rw [← mul_assoc, hC_eq]

/-- Jarn\'ik-type Hausdorff dimension lower bound for `boundedDigitsSet θ m M`:
$1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)} \le \dim_{\mathrm{H}}(X_M)$. -/
theorem le_dimH_boundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hmM : 2 * m + 1 < M) :
    ENNReal.ofReal
        (1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))) ≤
      dimH (boundedDigitsSet θ m M) := by
  rw [dimH_boundedDigitsSet_eq_unrestricted]
  exact le_dimH_unrestrictedBoundedDigitsSet hθ0 hθ1 hm0 hθm hmM

end LowerBound

section AllBoundedDigits

private lemma le_of_forall_ofReal_lt_one_le {d : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal r ≤ d) : 1 ≤ d := by
  by_contra! hd
  obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  have hq_lt : (q : ℝ) < 1 := by exact_mod_cast hq2
  set r : ℝ := max (q : ℝ) (1 / 2)
  have hqr : (q : ℝ≥0∞) ≤ ENNReal.ofReal r :=
    ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact not_lt_of_ge (hqr.trans (h r (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (max_lt hq_lt (by norm_num)))) hq1

/-- The set `allBoundedDigitsSet θ m` of irrational numbers in `[0, θ]` with bounded
$\theta$-digits has Hausdorff dimension `1`. -/
theorem dimH_allBoundedDigitsSet_eq_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    dimH (allBoundedDigitsSet θ m) = 1 := by
  refine le_antisymm (Dynamics.dimH_le_one _) (le_of_forall_ofReal_lt_one_le fun r _ hr1 ↦ ?_)
  have hm2 : 2 ≤ m := two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  have hlog_gt : 1 < Real.log ((m : ℝ) + 1) :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_three_gt_d9)
      (Real.log_le_log (by norm_num) hm3)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((m : ℝ) + 1) / (1 - r))
  set M : ℕ := max K (2 * m + 2)
  have hmM : 2 * m + 1 < M := by omega
  have hKM : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hdiv1 : 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) < 1 - r :=
    (div_lt_comm₀ (sub_pos.mpr hr1) (by positivity)).mp (by linarith)
  have hdiv2 : 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1)) ≤
      2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hlog_gt.le)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    ((le_dimH_boundedDigitsSet hθ0 hθ1 hm0 hθm hmM).trans
      (dimH_mono (boundedDigitsSet_subset_all θ m M)))

end AllBoundedDigits

end ThetaExpansion

end
