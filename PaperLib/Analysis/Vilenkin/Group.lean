module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.MeasureTheory.Group.Integral

/-!
# Vilenkin Groups, Haar Product Measure, Cylinders, and Generalized Radix Systems

This module develops the foundational structure of Vilenkin groups $G_m = \prod_{k = 0}^\infty
\mathbb{Z}/m_k\mathbb{Z}$ for a sequence of bases $m : \mathbb{N} \to \mathbb{N}$ satisfying
$m_k \ge 2$, together with generalized radix representations, normalized Haar product measures,
clopen cylinder neighborhoods, Vilenkin intervals, and finite-coordinate integration formulas.

## Main declarations

- `Vilenkin.radix`, `Vilenkin.digit`, `Vilenkin.IsBounded`: generalized radix sequence
  $M_0 = 1$, $M_{k + 1} = m_k M_k$, base-$m$ digits $n_k = \lfloor n / M_k \rfloor \bmod m_k$,
  and boundedness of the defining sequence $m$.
- `Vilenkin.Group`: the compact abelian topological group $\prod_{k = 0}^\infty
  \mathbb{Z}/m_k\mathbb{Z}$.
- `Vilenkin.haarMeasure`, `Vilenkin.isProbabilityMeasure_haarMeasure`,
  `Vilenkin.isAddLeftInvariant_haarMeasure`, `Vilenkin.isNegInvariant_haarMeasure`,
  `Vilenkin.isOpenPosMeasure_haarMeasure`, `Vilenkin.isAddHaarMeasure_haarMeasure`: the normalized
  Haar product probability measure on `Vilenkin.Group m` and its translation-invariance integration
  lemmas `Vilenkin.integral_add_left_eq_self`, `Vilenkin.integral_sub_left_eq_self`, and
  `Vilenkin.integral_neg_eq_self`.
- `Vilenkin.cylinder`, `Vilenkin.zeroCylinder`, `Vilenkin.basisElem`, `Vilenkin.interval`: clopen
  cylinder neighborhoods $I_n(x)$ of Haar measure $M_n^{-1}$, zero-centered cylinders $I_n$,
  coordinate basis elements $e_n$, and Vilenkin intervals $I_n(x, U)$.
- `Vilenkin.integrable_of_dependsOn_range`, `Vilenkin.integral_of_dependsOn_range`,
  `Vilenkin.integral_eq_sum_succ_of_dependsOn_range`,
  `Vilenkin.setIntegral_cylinder_of_dependsOn_range`,
  `Vilenkin.setIntegral_zeroCylinder_of_dependsOn_range`: integrability and finite-sum integration
  identities for functions depending on finitely many coordinates.
- `Vilenkin.radix_const_two`, `Vilenkin.isBounded_const_two`: specialization to the Walsh--Paley
  sequence $m \equiv 2$.

## References

* G. Tutberidze, *A note on the strong convergence of partial sums with respect to Vilenkin
  system*, arXiv:1802.00341 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Vilenkin

/-! ### Section 1: Generalized radix system -/

/-- The generalized radix sequence `M_0 = 1`, `M_{k + 1} = m k * M_k`. -/
def radix (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m k * radix m k

/-- Base case `radix m 0 = 1`. -/
@[simp, grind =]
theorem radix_zero (m : ℕ → ℕ) : radix m 0 = 1 := rfl

/-- Recursive step `radix m (k + 1) = m k * radix m k`. -/
@[simp, grind =]
theorem radix_succ (m : ℕ → ℕ) (k : ℕ) : radix m (k + 1) = m k * radix m k := rfl

/-- Every generalized radix value is positive when all bases are positive. -/
theorem radix_pos {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (k : ℕ) : 0 < radix m k := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.mul_pos (hm k) ih

/-- Every generalized radix value is nonzero when all bases are positive. -/
theorem radix_ne_zero {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (k : ℕ) : radix m k ≠ 0 :=
  (radix_pos hm k).ne'

/-- When `2 ≤ m k` for all `k`, the generalized radix sequence is strictly increasing. -/
theorem radix_strictMono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) : StrictMono (radix m) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk : 0 < radix m k := radix_pos (fun j ↦ lt_of_lt_of_le (by omega) (hm j)) k
  calc
    radix m k = 1 * radix m k := (one_mul _).symm
    _ < 2 * radix m k := by nlinarith
    _ ≤ m k * radix m k := Nat.mul_le_mul_right _ (hm k)
    _ = radix m (k + 1) := rfl

/-- Lower bound `2 ^ k ≤ radix m k` whenever `2 ≤ m k` for all `k`. -/
theorem two_pow_le_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 2 ^ k ≤ radix m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ m k * radix m k := Nat.mul_le_mul (hm k) ih
      _ = radix m (k + 1) := rfl

/-- Divisibility `radix m i ∣ radix m j` whenever `i ≤ j`. -/
theorem radix_dvd_of_le (m : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : radix m i ∣ radix m j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [radix_succ]
    exact dvd_mul_of_dvd_right ih _

/-- Monotonicity `radix m i ≤ radix m j` for `i ≤ j` when all bases are positive. -/
theorem radix_le_radix {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) {i j : ℕ} (hij : i ≤ j) :
    radix m i ≤ radix m j :=
  Nat.le_of_dvd (radix_pos hm j) (radix_dvd_of_le m hij)

/-- The `k`-th generalized radix digit `(n / radix m k) % m k` of `n : ℕ`. -/
def digit (m : ℕ → ℕ) (n k : ℕ) : ℕ :=
  (n / radix m k) % m k

/-- Unfolding lemma for `Vilenkin.digit`. -/
theorem digit_def (m : ℕ → ℕ) (n k : ℕ) : digit m n k = (n / radix m k) % m k := rfl

/-- Every generalized radix digit of `0` is `0`. -/
@[simp, grind =]
theorem digit_zero (m : ℕ → ℕ) (k : ℕ) : digit m 0 k = 0 := by
  simp [digit_def]

/-- Every generalized radix digit at coordinate `k` lies strictly below `m k` when `0 < m k`. -/
theorem digit_lt {m : ℕ → ℕ} {k : ℕ} (hk : 0 < m k) (n : ℕ) : digit m n k < m k :=
  Nat.mod_lt _ hk

/-- Digits vanish at scales `radix m k` strictly exceeding `n`. -/
theorem digit_eq_zero_of_lt {m : ℕ → ℕ} {n k : ℕ} (h : n < radix m k) : digit m n k = 0 := by
  rw [digit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- Exact radix digit splitting at `n + s * radix m k` for `n < radix m k` and `s < m k`. -/
theorem digit_add_mul_radix {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k : ℕ}
    (hn : n < radix m k) (hs : s < m k) (j : ℕ) :
    digit m (n + s * radix m k) j =
      if j < k then digit m n j else if j = k then s else 0 := by
  split_ifs with hjk hjk_eq
  · have hdvd : radix m (j + 1) ∣ radix m k := radix_dvd_of_le m hjk
    obtain ⟨t, ht⟩ := hdvd
    have hmul : s * radix m k = (s * t * m j) * radix m j := by
      rw [ht, radix_succ]
      ring
    rw [digit_def, hmul, Nat.add_mul_div_right _ _ (radix_pos hm j), Nat.add_mul_mod_self_right]
    rfl
  · subst hjk_eq
    rw [digit_def, Nat.add_mul_div_right _ _ (radix_pos hm j), Nat.div_eq_of_lt hn, zero_add,
      Nat.mod_eq_of_lt hs]
  · have hkj : k + 1 ≤ j := by omega
    have hlt : n + s * radix m k < radix m j := by
      calc
        n + s * radix m k < radix m k + s * radix m k := by omega
        _ = (s + 1) * radix m k := by ring
        _ ≤ m k * radix m k := Nat.mul_le_mul_right _ hs
        _ = radix m (k + 1) := rfl
        _ ≤ radix m j := radix_le_radix hm hkj
    exact digit_eq_zero_of_lt hlt

/-- Lower-coordinate invariance of `digit` for `j < k` under adding `s * radix m k`. -/
theorem digit_add_mul_radix_of_lt {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k j : ℕ}
    (hn : n < radix m k) (hs : s < m k) (hjk : j < k) :
    digit m (n + s * radix m k) j = digit m n j := by
  rw [digit_add_mul_radix hm hn hs j, ite_eq_left hjk]

/-- Value of the `k`-th digit of `n + s * radix m k` for `n < radix m k` and `s < m k`. -/
theorem digit_add_mul_radix_self {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k : ℕ}
    (hn : n < radix m k) (hs : s < m k) :
    digit m (n + s * radix m k) k = s := by
  rw [digit_add_mul_radix hm hn hs k, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- Vanishing of higher digits `k < j` of `n + s * radix m k` for `n < radix m k` and `s < m k`. -/
theorem digit_add_mul_radix_of_gt {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {n s k j : ℕ}
    (hn : n < radix m k) (hs : s < m k) (hkj : k < j) :
    digit m (n + s * radix m k) j = 0 := by
  rw [digit_add_mul_radix hm hn hs j, ite_eq_right (Nat.not_lt.2 hkj.le), ite_eq_right hkj.ne']

/-- Generalized radix digits of a single term `s * radix m k` for `s < m k`. -/
theorem digit_mul_radix {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {s k : ℕ} (hs : s < m k) (j : ℕ) :
    digit m (s * radix m k) j = if j = k then s else 0 := by
  have h := digit_add_mul_radix hm (radix_pos hm k) hs j
  rw [zero_add, digit_zero] at h
  rw [h]
  split_ifs with h₁ h₂
  · exact absurd h₂ h₁.ne
  · rfl
  · rfl
  · rfl

/-- Value of the `k`-th digit of `s * radix m k` for `s < m k`. -/
theorem digit_mul_radix_self {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {s k : ℕ} (hs : s < m k) :
    digit m (s * radix m k) k = s := by
  rw [digit_mul_radix hm hs k, ite_eq_left rfl]

/-- Off-diagonal digits of `s * radix m k` vanish for `s < m k`. -/
theorem digit_mul_radix_of_ne {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {s k j : ℕ} (hs : s < m k)
    (hjk : j ≠ k) : digit m (s * radix m k) j = 0 := by
  rw [digit_mul_radix hm hs j, ite_eq_right hjk]

/-- Finite generalized radix expansion `∑ k < N, digit m n k * radix m k = n` for
`n < radix m N`. -/
theorem sum_digit_mul_radix_eq {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) :
    ∀ {n N : ℕ}, n < radix m N → ∑ k ∈ Finset.range N, digit m n k * radix m k = n
  | n, 0, hn => by
    rw [radix_zero] at hn
    obtain rfl : n = 0 := by omega
    simp
  | n, N + 1, hn => by
    rw [radix_succ] at hn
    have hpos : 0 < radix m N := radix_pos hm N
    set q := n / radix m N
    set r := n % radix m N
    have hq : q < m N := (Nat.div_lt_iff_lt_mul hpos).2 hn
    have hr : r < radix m N := Nat.mod_lt n hpos
    have hnr : r + q * radix m N = n := by
      dsimp only [q, r]
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod n (radix m N)
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ k ∈ Finset.range N, digit m n k * radix m k =
          ∑ k ∈ Finset.range N, digit m r k * radix m k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← hnr, digit_add_mul_radix_of_lt hm hr hq (Finset.mem_range.1 hk)]
    have htop : digit m n N = q := by
      rw [← hnr, digit_add_mul_radix_self hm hr hq]
    rw [hsum, sum_digit_mul_radix_eq hm hr, htop, hnr]

/-- Uniqueness of generalized radix expansions when `2 ≤ m k` for all `k`. -/
theorem eq_of_forall_digit_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n₁ n₂ : ℕ}
    (h : ∀ k, digit m n₁ k = digit m n₂ k) : n₁ = n₂ := by
  set N := max n₁ n₂ + 1
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hpow₁ : n₁ < 2 ^ N :=
    lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hpow₂ : n₂ < 2 ^ N :=
    lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hn₁ : n₁ < radix m N := lt_of_lt_of_le hpow₁ (two_pow_le_radix hm N)
  have hn₂ : n₂ < radix m N := lt_of_lt_of_le hpow₂ (two_pow_le_radix hm N)
  calc
    n₁ = ∑ k ∈ Finset.range N, digit m n₁ k * radix m k := (sum_digit_mul_radix_eq hmpos hn₁).symm
    _ = ∑ k ∈ Finset.range N, digit m n₂ k * radix m k := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [h k]
    _ = n₂ := sum_digit_mul_radix_eq hmpos hn₂

/-- Boundedness of the defining sequence `m : ℕ → ℕ` (the bounded Vilenkin group regime). -/
def IsBounded (m : ℕ → ℕ) : Prop :=
  BddAbove (Set.range m)

/-- Definitional characterization of `Vilenkin.IsBounded`. -/
theorem isBounded_def (m : ℕ → ℕ) : IsBounded m ↔ BddAbove (Set.range m) :=
  Iff.rfl

/-- Explicit upper-bound characterization of `Vilenkin.IsBounded`. -/
theorem isBounded_iff (m : ℕ → ℕ) : IsBounded m ↔ ∃ B, ∀ k, m k ≤ B := by
  rw [isBounded_def, bddAbove_def]
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun k ↦ hB (m k) ⟨k, rfl⟩⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro y ⟨k, rfl⟩
    exact hB k

/-- Every constant sequence `k ↦ b` is bounded. -/
theorem isBounded_const (b : ℕ) : IsBounded (fun _ ↦ b) :=
  (isBounded_iff _).2 ⟨b, fun _ ↦ le_rfl⟩

/-- Concrete Walsh--Paley radix formula `radix (fun _ ↦ 2) k = 2 ^ k`. -/
@[simp, grind =]
theorem radix_const_two (k : ℕ) : radix (fun _ ↦ 2) k = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ']

/-- Concrete Walsh--Paley boundedness witness for `m = fun _ ↦ 2`. -/
theorem isBounded_const_two : IsBounded (fun _ ↦ 2) :=
  isBounded_const 2

/-! ### Section 2: Vilenkin group and Haar product measure -/

/-- The Vilenkin group `G_m = ∏_{k = 0}^∞ ℤ / m_k ℤ` associated with `m : ℕ → ℕ`. -/
abbrev Group (m : ℕ → ℕ) : Type :=
  ∀ k : ℕ, ZMod (m k)

/-- The normalized Haar product probability measure on the Vilenkin group `Vilenkin.Group m`. -/
noncomputable def haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) : Measure (Group m) :=
  Measure.infinitePi fun k ↦
    let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
    Measure.uniformOfFinset (Finset.univ : Finset (ZMod (m k)))

private lemma uniformOfFinset_zmod_eq (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
     Measure.uniformOfFinset (Finset.univ : Finset (ZMod (m k)))) =
      ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  refine Measure.ext_iff_singleton.2 fun a ↦ ?_
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), smul_apply, smul_eq_mul,
    Measure.count_singleton a, mul_one, Finset.card_univ, ZMod.card]

/-- Definitional formula for `Vilenkin.haarMeasure` as the infinite product of uniform counting
measures `(m k : ℝ≥0∞)⁻¹ • Measure.count` on `ZMod (m k)`. -/
theorem haarMeasure_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    haarMeasure m hm =
      Measure.infinitePi fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
  congrArg Measure.infinitePi (funext fun k ↦ uniformOfFinset_zmod_eq m hm k)

private lemma isProbabilityMeasure_coord (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
  let _ : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card, ZMod.card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne (m k))) (ENNReal.natCast_ne_top _)

private lemma coord_singleton (m : ℕ → ℕ) (k : ℕ) (a : ZMod (m k)) :
    ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) {a} = (m k : ℝ≥0∞)⁻¹ := by
  rw [smul_apply, smul_eq_mul, Measure.count_singleton a, mul_one]

/-- `Vilenkin.haarMeasure m hm` is a probability measure on `Vilenkin.Group m`. -/
instance isProbabilityMeasure_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    IsProbabilityMeasure (haarMeasure m hm) := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  rw [haarMeasure_def]
  infer_instance

/-- `Vilenkin.haarMeasure m hm` is invariant under left addition on `Vilenkin.Group m`. -/
instance isAddLeftInvariant_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Measure.IsAddLeftInvariant (haarMeasure m hm) := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  refine ⟨fun g ↦ ?_⟩
  rw [haarMeasure_def]
  refine Measure.eq_infinitePi
    (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_const_add g) (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (g + ·) ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ (g k + ·) ⁻¹' t k := by
    ext x
    simp
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ (ht k hk).preimage (measurable_const_add (g k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_preimage_add]

/-- `Vilenkin.haarMeasure m hm` is invariant under negation on `Vilenkin.Group m`. -/
instance isNegInvariant_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (haarMeasure m hm).IsNegInvariant := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  refine ⟨?_⟩
  rw [Measure.neg_def, haarMeasure_def]
  refine Measure.eq_infinitePi
    (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_neg (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : Neg.neg ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ Neg.neg ⁻¹' t k := by
    ext x
    simp
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ (ht k hk).preimage measurable_neg]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact Measure.measure_preimage_neg _ (t k)

/-- Left translation invariance of the Bochner integral against `Vilenkin.haarMeasure m hm`. -/
theorem integral_add_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : Group m → E) (g : Group m) :
    ∫ x, f (g + x) ∂haarMeasure m hm = ∫ x, f x ∂haarMeasure m hm :=
  MeasureTheory.integral_add_left_eq_self f g

/-- Left subtraction invariance of the Bochner integral against `Vilenkin.haarMeasure m hm`. -/
theorem integral_sub_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : Group m → E) (g : Group m) :
    ∫ x, f (g - x) ∂haarMeasure m hm = ∫ x, f x ∂haarMeasure m hm :=
  MeasureTheory.integral_sub_left_eq_self f (haarMeasure m hm) g

/-- Negation invariance of the Bochner integral against `Vilenkin.haarMeasure m hm`. -/
theorem integral_neg_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : Group m → E) :
    ∫ x, f (-x) ∂haarMeasure m hm = ∫ x, f x ∂haarMeasure m hm :=
  MeasureTheory.integral_neg_eq_self f (haarMeasure m hm)

/-! ### Section 3: Cylinders, basis elements, intervals, and finite-coordinate integration -/

/-- The `n`-th cylinder neighborhood `I_n(x) = {y ∈ G_m : ∀ k < n, y k = x k}` around `x`. -/
def cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : Set (Group m) :=
  {y | ∀ k < n, y k = x k}

/-- Definitional unfolding of `Vilenkin.cylinder`. -/
theorem cylinder_def (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    cylinder m n x = {y | ∀ k < n, y k = x k} := rfl

/-- Membership characterization for `Vilenkin.cylinder`. -/
@[simp, grind =]
theorem mem_cylinder_iff {m : ℕ → ℕ} {n : ℕ} {x y : Group m} :
    y ∈ cylinder m n x ↔ ∀ k < n, y k = x k :=
  Iff.rfl

/-- Every point lies in its own cylinder `cylinder m n x`. -/
theorem mem_cylinder_self (m : ℕ → ℕ) (n : ℕ) (x : Group m) : x ∈ cylinder m n x :=
  fun _ _ ↦ rfl

/-- The `0`-th cylinder is the whole group `G_m`. -/
@[simp]
theorem cylinder_zero (m : ℕ → ℕ) (x : Group m) : cylinder m 0 x = Set.univ := by
  ext y
  simp

/-- Inductive step decomposing `cylinder m (n + 1) x` as `cylinder m n x ∩ {y | y n = x n}`. -/
theorem cylinder_succ (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    cylinder m (n + 1) x = cylinder m n x ∩ {y | y n = x n} := by
  ext y
  simp only [mem_cylinder_iff, mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h₁, h₂⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact h₁ k hk'
    · exact h₂

/-- Cylinders shrink monotonically as the index increases:
`i ≤ j → cylinder m j x ⊆ cylinder m i x`. -/
theorem cylinder_anti {m : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (x : Group m) :
    cylinder m j x ⊆ cylinder m i x :=
  fun _ hy k hk ↦ hy k (lt_of_lt_of_le hk hij)

private lemma cylinder_eq_pi (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    cylinder m n x =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi fun k ↦ ({x k} : Set (ZMod (m k))) := by
  ext y
  simp

/-- Every cylinder `cylinder m n x` is measurable in `Vilenkin.Group m`. -/
@[measurability]
theorem measurableSet_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    MeasurableSet (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦ measurableSet_singleton (x k)

/-- Every cylinder `cylinder m n x` is open in `Vilenkin.Group m`. -/
theorem isOpen_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : IsOpen (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact isOpen_set_pi (Finset.finite_toSet _) fun k _ ↦ isOpen_discrete {x k}

/-- Every cylinder `cylinder m n x` is closed in `Vilenkin.Group m`. -/
theorem isClosed_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : IsClosed (cylinder m n x) := by
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun k _ ↦ isClosed_discrete {x k}

/-- Every cylinder `cylinder m n x` is clopen in `Vilenkin.Group m`. -/
theorem isClopen_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) : IsClopen (cylinder m n x) :=
  ⟨isClosed_cylinder m n x, isOpen_cylinder m n x⟩

/-- Two cylinders of the same level `n` are either equal or disjoint. -/
theorem cylinder_eq_cylinder_or_disjoint (m : ℕ → ℕ) (n : ℕ) (x y : Group m) :
    cylinder m n x = cylinder m n y ∨ Disjoint (cylinder m n x) (cylinder m n y) := by
  by_cases h : ∀ k < n, x k = y k
  · left
    ext z
    simp only [mem_cylinder_iff]
    exact ⟨fun hz k hk ↦ (hz k hk).trans (h k hk), fun hz k hk ↦ (hz k hk).trans (h k hk).symm⟩
  · right
    push Not at h
    obtain ⟨k, hk, hne⟩ := h
    exact Set.disjoint_left.2 fun z hzx hzy ↦ hne ((hzx k hk).symm.trans (hzy k hk))

/-- Any two cylinders in `Vilenkin.Group m` are either nested or disjoint. -/
theorem cylinder_subset_or_disjoint (m : ℕ → ℕ) {n₁ n₂ : ℕ} (x y : Group m) :
    cylinder m n₁ x ⊆ cylinder m n₂ y ∨ cylinder m n₂ y ⊆ cylinder m n₁ x ∨
      Disjoint (cylinder m n₁ x) (cylinder m n₂ y) := by
  rcases le_total n₁ n₂ with hle | hle
  · by_cases h : ∀ k < n₁, x k = y k
    · right; left
      intro z hz k hk
      exact (hz k (lt_of_lt_of_le hk hle)).trans (h k hk).symm
    · right; right
      push Not at h
      obtain ⟨k, hk, hne⟩ := h
      exact Set.disjoint_left.2 fun z hzx hzy ↦
        hne ((hzx k hk).symm.trans (hzy k (lt_of_lt_of_le hk hle)))
  · by_cases h : ∀ k < n₂, x k = y k
    · left
      intro z hz k hk
      exact (hz k (lt_of_lt_of_le hk hle)).trans (h k hk)
    · right; right
      push Not at h
      obtain ⟨k, hk, hne⟩ := h
      exact Set.disjoint_left.2 fun z hzx hzy ↦
        hne ((hzx k (lt_of_lt_of_le hk hle)).symm.trans (hzy k hk))

private lemma prod_range_inv_radix (m : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range n, (m k : ℝ≥0∞)⁻¹ = (radix m n : ℝ≥0∞)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, radix_succ, Nat.cast_mul, mul_comm, ENNReal.mul_inv]
    · right; exact ENNReal.natCast_ne_top _
    · left; exact ENNReal.natCast_ne_top _

/-- Every cylinder of level `n` has Haar measure `(radix m n : ℝ≥0∞)⁻¹`. -/
theorem haarMeasure_cylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    haarMeasure m hm (cylinder m n x) = (radix m n : ℝ≥0∞)⁻¹ := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  rw [haarMeasure_def, cylinder_eq_pi,
    Measure.infinitePi_pi _ fun k _ ↦ measurableSet_singleton (x k)]
  simp_rw [coord_singleton]
  exact prod_range_inv_radix m n

/-- Real-valued Haar measure of a cylinder of level `n` is `(radix m n : ℝ)⁻¹`. -/
theorem haarMeasure_real_cylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    (haarMeasure m hm).real (cylinder m n x) = (radix m n : ℝ)⁻¹ := by
  rw [measureReal_def, haarMeasure_cylinder hm n x, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `Vilenkin.haarMeasure m hm` gives positive measure to every nonempty open set. -/
instance isOpenPosMeasure_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Measure.IsOpenPosMeasure (haarMeasure m hm) := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, u, hsu, hsub⟩ := (isOpen_pi_iff.1 hU) x hx
  set N := s.sup id + 1
  have hcyl : cylinder m N x ⊆ U := by
    refine Subset.trans (fun y hy ↦ ?_) hsub
    intro k hk
    have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    rw [mem_cylinder_iff.1 hy k hkN]
    exact (hsu k hk).2
  have hpos : 0 < haarMeasure m hm (cylinder m N x) := by
    rw [haarMeasure_cylinder hm N x]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hcyl))

/-- `Vilenkin.haarMeasure m hm` is an additive Haar measure on `Vilenkin.Group m`. -/
instance isAddHaarMeasure_haarMeasure (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Measure.IsAddHaarMeasure (haarMeasure m hm) where

/-- The `n`-th zero-centered cylinder neighborhood `I_n = I_n(0) = {y ∈ G_m : ∀ k < n, y k = 0}`. -/
def zeroCylinder (m : ℕ → ℕ) (n : ℕ) : Set (Group m) :=
  cylinder m n 0

/-- Definitional unfolding of `Vilenkin.zeroCylinder`. -/
theorem zeroCylinder_def (m : ℕ → ℕ) (n : ℕ) : zeroCylinder m n = cylinder m n 0 := rfl

/-- Membership characterization for `Vilenkin.zeroCylinder`. -/
@[simp, grind =]
theorem mem_zeroCylinder_iff {m : ℕ → ℕ} {n : ℕ} {y : Group m} :
    y ∈ zeroCylinder m n ↔ ∀ k < n, y k = 0 := by
  simp [zeroCylinder_def]

/-- Characterization of cylinder membership via group subtraction and `zeroCylinder`. -/
theorem mem_cylinder_iff_sub_mem_zeroCylinder {m : ℕ → ℕ} {n : ℕ} {x y : Group m} :
    y ∈ cylinder m n x ↔ y - x ∈ zeroCylinder m n := by
  simp [sub_eq_zero]

/-- The `0`-th zero-centered cylinder is `Set.univ`. -/
@[simp]
theorem zeroCylinder_zero (m : ℕ → ℕ) : zeroCylinder m 0 = Set.univ := by
  rw [zeroCylinder_def, cylinder_zero]

/-- Inductive step for `zeroCylinder`. -/
theorem zeroCylinder_succ (m : ℕ → ℕ) (n : ℕ) :
    zeroCylinder m (n + 1) = zeroCylinder m n ∩ {y | y n = 0} := by
  rw [zeroCylinder_def, cylinder_succ]
  rfl

/-- Zero-centered cylinders shrink monotonically as `n` increases. -/
theorem zeroCylinder_anti {m : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) :
    zeroCylinder m j ⊆ zeroCylinder m i :=
  cylinder_anti hij 0

/-- `zeroCylinder m n` is closed under addition. -/
theorem add_mem_zeroCylinder {m : ℕ → ℕ} {n : ℕ} {x y : Group m}
    (hx : x ∈ zeroCylinder m n) (hy : y ∈ zeroCylinder m n) : x + y ∈ zeroCylinder m n :=
  mem_zeroCylinder_iff.2 fun k hk ↦ by
    simp [mem_zeroCylinder_iff.1 hx k hk, mem_zeroCylinder_iff.1 hy k hk]

/-- `zeroCylinder m n` is closed under negation. -/
theorem neg_mem_zeroCylinder {m : ℕ → ℕ} {n : ℕ} {x : Group m}
    (hx : x ∈ zeroCylinder m n) : -x ∈ zeroCylinder m n :=
  mem_zeroCylinder_iff.2 fun k hk ↦ by simp [mem_zeroCylinder_iff.1 hx k hk]

/-- Every zero-centered cylinder `zeroCylinder m n` is measurable. -/
@[measurability]
theorem measurableSet_zeroCylinder (m : ℕ → ℕ) (n : ℕ) : MeasurableSet (zeroCylinder m n) :=
  measurableSet_cylinder m n 0

/-- Every zero-centered cylinder `zeroCylinder m n` is open. -/
theorem isOpen_zeroCylinder (m : ℕ → ℕ) (n : ℕ) : IsOpen (zeroCylinder m n) :=
  isOpen_cylinder m n 0

/-- Every zero-centered cylinder `zeroCylinder m n` is closed. -/
theorem isClosed_zeroCylinder (m : ℕ → ℕ) (n : ℕ) : IsClosed (zeroCylinder m n) :=
  isClosed_cylinder m n 0

/-- Haar measure of `zeroCylinder m n` is `(radix m n : ℝ≥0∞)⁻¹`. -/
theorem haarMeasure_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    haarMeasure m hm (zeroCylinder m n) = (radix m n : ℝ≥0∞)⁻¹ :=
  haarMeasure_cylinder hm n 0

/-- Real-valued Haar measure of `zeroCylinder m n` is `(radix m n : ℝ)⁻¹`. -/
theorem haarMeasure_real_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    (haarMeasure m hm).real (zeroCylinder m n) = (radix m n : ℝ)⁻¹ :=
  haarMeasure_real_cylinder hm n 0

/-- The `n`-th coordinate basis element `e_n = (1_{k = n})_{k ∈ ℕ} ∈ G_m`. -/
def basisElem (m : ℕ → ℕ) (n : ℕ) : Group m :=
  fun k ↦ if k = n then 1 else 0

/-- Definitional unfolding of `Vilenkin.basisElem`. -/
theorem basisElem_def (m : ℕ → ℕ) (n : ℕ) :
    basisElem m n = fun k ↦ if k = n then 1 else 0 := rfl

/-- Evaluation of `basisElem m n` at coordinate `n`. -/
@[simp]
theorem basisElem_apply_self (m : ℕ → ℕ) (n : ℕ) : basisElem m n n = 1 := by
  simp [basisElem_def]

/-- Off-diagonal evaluation of `basisElem m n` at `k ≠ n`. -/
theorem basisElem_apply_of_ne (m : ℕ → ℕ) {n k : ℕ} (h : k ≠ n) : basisElem m n k = 0 := by
  simp [basisElem_def, h]

/-- `basisElem m n` belongs to `zeroCylinder m k` whenever `k ≤ n`. -/
theorem basisElem_mem_zeroCylinder_of_le (m : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    basisElem m n ∈ zeroCylinder m k :=
  mem_zeroCylinder_iff.2 fun _ hj ↦ basisElem_apply_of_ne m (lt_of_lt_of_le hj hkn).ne

/-- Vilenkin interval `I_n(x, U) = {y ∈ G_m : (∀ k < n, y k = x k) ∧ (y n).val ∈ U}`. -/
def interval (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) : Set (Group m) :=
  {y | (∀ k < n, y k = x k) ∧ (y n).val ∈ U}

/-- Definitional unfolding of `Vilenkin.interval`. -/
theorem interval_def (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    interval m n x U = {y | (∀ k < n, y k = x k) ∧ (y n).val ∈ U} := rfl

/-- Membership characterization for `Vilenkin.interval`. -/
@[simp, grind =]
theorem mem_interval_iff {m : ℕ → ℕ} {n : ℕ} {x y : Group m} {U : Finset ℕ} :
    y ∈ interval m n x U ↔ (∀ k < n, y k = x k) ∧ (y n).val ∈ U :=
  Iff.rfl

/-- Every Vilenkin interval `interval m n x U` is contained in the parent cylinder
`cylinder m n x`. -/
theorem interval_subset_cylinder (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    interval m n x U ⊆ cylinder m n x :=
  fun _ hy ↦ hy.1

private lemma interval_eq_pi (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    interval m n x U =
      ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).pi
        fun k ↦ if k < n then ({x k} : Set (ZMod (m k))) else {z : ZMod (m k) | z.val ∈ U} := by
  ext y
  simp only [mem_interval_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨h₁, h₂⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkn | rfl
    · simp [hkn, h₁ k hkn]
    · simp [h₂]
  · intro h
    refine ⟨fun k hkn ↦ ?_, ?_⟩
    · have hk := h k (Nat.lt_succ_of_lt hkn)
      simpa [hkn] using hk
    · have hk := h n (Nat.lt_succ_self n)
      simpa using hk

/-- Every Vilenkin interval `interval m n x U` is measurable. -/
@[measurability]
theorem measurableSet_interval (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    MeasurableSet (interval m n x U) := by
  rw [interval_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ .of_discrete

/-- Every Vilenkin interval `interval m n x U` is open. -/
theorem isOpen_interval (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    IsOpen (interval m n x U) := by
  rw [interval_eq_pi]
  exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _

/-- Every Vilenkin interval `interval m n x U` is closed. -/
theorem isClosed_interval (m : ℕ → ℕ) (n : ℕ) (x : Group m) (U : Finset ℕ) :
    IsClosed (interval m n x U) := by
  rw [interval_eq_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_discrete _

/-- Haar measure of a Vilenkin interval `interval m n x U` when `U ⊆ {0, ..., m n - 1}`. -/
theorem haarMeasure_interval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m)
    {U : Finset ℕ} (hU : ∀ u ∈ U, u < m n) :
    haarMeasure m hm (interval m n x U) = (U.card : ℝ≥0∞) / (radix m (n + 1) : ℝ≥0∞) := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  let _ : NeZero (m n) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm n))⟩
  rw [haarMeasure_def, interval_eq_pi, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete,
    Finset.prod_range_succ]
  have hpref :
      (∏ k ∈ Finset.range n,
        ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))
          (if k < n then ({x k} : Set (ZMod (m k))) else {z : ZMod (m k) | z.val ∈ U})) =
        (radix m n : ℝ≥0∞)⁻¹ := by
    have heq :
        (∏ k ∈ Finset.range n,
          ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))
            (if k < n then ({x k} : Set (ZMod (m k))) else {z : ZMod (m k) | z.val ∈ U})) =
          ∏ k ∈ Finset.range n, (m k : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Finset.mem_range.1 hk), coord_singleton]
    rw [heq, prod_range_inv_radix]
  have hlast :
      ((m n : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m n)))
        (if n < n then ({x n} : Set (ZMod (m n))) else {z : ZMod (m n) | z.val ∈ U}) =
          (m n : ℝ≥0∞)⁻¹ * (U.card : ℝ≥0∞) := by
    rw [ite_eq_right (lt_irrefl n), smul_apply, smul_eq_mul]
    congr 1
    let S : Finset (ZMod (m n)) := U.image (fun u : ℕ ↦ (u : ZMod (m n)))
    have hS_coe : (S : Set (ZMod (m n))) = {z : ZMod (m n) | z.val ∈ U} := by
      ext z
      simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rwa [ZMod.val_natCast_of_lt (hU u hu)]
      · intro hz
        exact ⟨z.val, hz, ZMod.natCast_zmod_val z⟩
    have hS_card : S.card = U.card := by
      refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ h_eq ↦ ?_
      have hval := congrArg ZMod.val h_eq
      rwa [ZMod.val_natCast_of_lt (hU u₁ hu₁), ZMod.val_natCast_of_lt (hU u₂ hu₂)] at hval
    rw [← hS_coe, Measure.count_apply_finset, hS_card]
  rw [hpref, hlast]
  have hdiv :
      (radix m n : ℝ≥0∞)⁻¹ * ((m n : ℝ≥0∞)⁻¹ * (U.card : ℝ≥0∞)) =
        (U.card : ℝ≥0∞) * ((m n : ℝ≥0∞) * (radix m n : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  rw [hdiv, radix_succ, Nat.cast_mul, div_eq_mul_inv]

/-- Real-valued Haar measure of a Vilenkin interval `interval m n x U` when
`U ⊆ {0, ..., m n - 1}`. -/
theorem haarMeasure_real_interval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m)
    {U : Finset ℕ} (hU : ∀ u ∈ U, u < m n) :
    (haarMeasure m hm).real (interval m n x U) = (U.card : ℝ) / (radix m (n + 1) : ℝ) := by
  rw [measureReal_def, haarMeasure_interval hm n x hU, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma prod_univ_coord_singleton (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (N : ℕ)
    (y : ∀ k : Finset.range N, ZMod (m k)) :
    Measure.pi
        (fun k : Finset.range N ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) {y} =
      (radix m N : ℝ≥0∞)⁻¹ := by
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  have hpi :
      Measure.pi
          (fun k : Finset.range N ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) {y} =
        ∏ k : Finset.range N,
          ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) {y k} := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [hpi]
  simp_rw [coord_singleton]
  have hprod :
      (∏ k : Finset.range N, (m k : ℝ≥0∞)⁻¹) = ∏ k ∈ Finset.range N, (m k : ℝ≥0∞)⁻¹ :=
    Finset.prod_coe_sort (Finset.range N) (fun k ↦ (m k : ℝ≥0∞)⁻¹)
  rw [hprod, prod_range_inv_radix]

/-- Any map depending only on coordinates `k < N` is `haarMeasure m hm`-integrable. -/
theorem integrable_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ} {f : Group m → E}
    (hf : DependsOn f (Finset.range N)) :
    Integrable f (haarMeasure m hm) := by
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  let s := Finset.range N
  let g : (∀ k : s, ZMod (m k)) → E := fun y ↦ f (Function.updateFinset 0 s y)
  have hfg : f = g ∘ s.restrict := by
    ext x
    exact hf fun k hk ↦ by
      have hks : k ∈ s := Finset.mem_coe.1 hk
      simp [Function.updateFinset, hks]
  have hg_sm : StronglyMeasurable g := StronglyMeasurable.of_discrete
  have hf_sm : StronglyMeasurable f := by
    rw [hfg]
    exact hg_sm.comp_measurable (Finset.measurable_restrict s)
  refine Integrable.of_bound hf_sm.aestronglyMeasurable (∑ y : ∀ k : s, ZMod (m k), ‖g y‖) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [hfg, Function.comp_apply]
  exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (g y)) (Finset.mem_univ (s.restrict x))

/-- Finite-coordinate integration formula on `Vilenkin.Group m`: integrating a function depending
only on `k < N` into a Banach space reduces to the normalized average over
`∏ k < N, ZMod (m k)`. -/
theorem integral_of_dependsOn_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ} {f : Group m → E}
    (hf : DependsOn f (Finset.range N)) :
    ∫ x, f x ∂haarMeasure m hm =
      (let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
       (radix m N : ℝ)⁻¹ •
         ∑ y : ∀ k : Finset.range N, ZMod (m k),
           f (Function.updateFinset 0 (Finset.range N) y)) := by
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
  let _ : ∀ k, IsProbabilityMeasure ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) :=
    isProbabilityMeasure_coord m hm
  let s := Finset.range N
  let g : (∀ k : s, ZMod (m k)) → E := fun y ↦ f (Function.updateFinset 0 s y)
  have hfg : ∀ x, g (s.restrict x) = f x := fun x ↦ by
    refine (hf fun k hk ↦ ?_).symm
    have hks : k ∈ s := Finset.mem_coe.1 hk
    simp [Function.updateFinset, hks]
  have hg_sm : StronglyMeasurable g := StronglyMeasurable.of_discrete
  have hint_pi :
      Integrable g
        (Measure.pi fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) :=
    Integrable.of_finite
  rw [← integral_congr_ae (ae_of_all _ hfg), haarMeasure_def,
    integral_restrict_infinitePi
      (fun k ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))))
      hg_sm.aestronglyMeasurable]
  have huniv :
      (Set.univ : Set (∀ k : s, ZMod (m k))) =
        ⋃ y ∈ (Finset.univ : Finset (∀ k : s, ZMod (m k))), ({y} : Set _) := by
    ext z; simp
  have hsum :
      ∫ y, g y ∂Measure.pi
          (fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k)))) =
        ∑ y : ∀ k : s, ZMod (m k),
          (Measure.pi
            (fun k : s ↦ ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))))).real {y} •
            g y := by
    rw [← setIntegral_univ, huniv,
      integral_biUnion_finset Finset.univ (fun y _ ↦ measurableSet_singleton y)
        (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h) (fun y _ ↦ hint_pi.integrableOn)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact integral_singleton' hg_sm y
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [measureReal_def, prod_univ_coord_singleton m hm N y, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma sum_range_zmod {E : Type*} [AddCommMonoid E] (n : ℕ) [NeZero n]
    (g : ZMod n → E) :
    ∑ a ∈ Finset.range n, g (a : ZMod n) = ∑ a : ZMod n, g a := by
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ h_eq
    have hval := congrArg ZMod.val h_eq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 ha₂)] at hval
  · intro b _
    exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩

/-- One-step coordinate integration formula: if `f` depends only on `k < N + 1` into a real
normed space `E`, integrating over `Vilenkin.Group m` averages the `N`-th coordinate over
`Finset.range (m N)`. -/
theorem integral_eq_sum_succ_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ}
    {f : Group m → E} (hf : DependsOn f (Finset.range (N + 1))) :
    ∫ x, f x ∂haarMeasure m hm =
      (m N : ℝ)⁻¹ • ∑ a ∈ Finset.range (m N),
        ∫ x, f (Function.update x N (a : ZMod (m N))) ∂haarMeasure m hm := by
  by_cases hE : CompleteSpace E
  · let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm k))⟩
    have hf_upd : ∀ a : ZMod (m N),
        DependsOn (fun x : Group m ↦ f (Function.update x N a)) (Finset.range N) := by
      intro a
      have heq : ((Finset.range (N + 1)).erase N : Set ℕ) = (Finset.range N : Set ℕ) := by
        ext k
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
        omega
      simpa [heq] using hf.update N a
    rw [integral_of_dependsOn_range hm hf]
    dsimp only
    have hinner :
        (∑ a ∈ Finset.range (m N),
          ∫ x, f (Function.update x N (a : ZMod (m N))) ∂haarMeasure m hm) =
          ∑ a ∈ Finset.range (m N), (radix m N : ℝ)⁻¹ •
            ∑ z : ∀ k : Finset.range N, ZMod (m k),
              f (Function.update
                (Function.updateFinset 0 (Finset.range N) z) N (a : ZMod (m N))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact integral_of_dependsOn_range hm (hf_upd (a : ZMod (m N)))
    rw [hinner, ← Finset.smul_sum, smul_smul, sum_range_zmod (m N)
      fun a ↦ ∑ z : ∀ k : Finset.range N, ZMod (m k),
        f (Function.update (Function.updateFinset 0 (Finset.range N) z) N a)]
    rw [← Fintype.sum_prod_type']
    let e : (ZMod (m N) × (∀ k : Finset.range N, ZMod (m k))) ≃
        (∀ k : Finset.range (N + 1), ZMod (m k)) :=
      { toFun := fun p k ↦
          if hk : k.val < N then p.2 ⟨k.val, Finset.mem_range.2 hk⟩
          else cast (congrArg (fun t ↦ ZMod (m t))
            (show N = k.val by have := Finset.mem_range.1 k.property; omega)) p.1
        invFun := fun y ↦
          (y ⟨N, Finset.mem_range.2 (Nat.lt_succ_self N)⟩,
            fun k ↦ y ⟨k.val, Finset.mem_range.2 (lt_trans (Finset.mem_range.1 k.property)
              (Nat.lt_succ_self N))⟩)
        left_inv := by
          rintro ⟨a, z⟩
          ext
          · simp
          · rename_i k
            simp [Finset.mem_range.1 k.property]
        right_inv := fun y ↦ by
          ext k
          by_cases hk : k.val < N
          · simp [hk]
          · have hkN : k.val = N := by have := Finset.mem_range.1 k.property; omega
            simp only [hk, ↓reduceDIte]
            cases k with
            | mk kv hkv =>
              dsimp only at hkN
              subst hkN
              rfl }
    have hsum_eq :
        (∑ p : ZMod (m N) × (∀ k : Finset.range N, ZMod (m k)),
          f (Function.update (Function.updateFinset 0 (Finset.range N) p.2) N p.1)) =
          ∑ y : ∀ k : Finset.range (N + 1), ZMod (m k),
            f (Function.updateFinset 0 (Finset.range (N + 1)) y) := by
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      congr 1
      ext k
      by_cases hkn : k < N
      · have hk_ne : k ≠ N := hkn.ne
        simp [Function.update_of_ne hk_ne, Function.updateFinset, hkn, e,
          Nat.lt_succ_of_lt hkn]
      · by_cases hkN : k = N
        · subst hkN
          simp [Function.update_self, Function.updateFinset, e]
        · have hkn1 : ¬ k < N + 1 := by omega
          simp [Function.update_of_ne hkN, Function.updateFinset, hkn, hkn1]
    rw [hsum_eq, radix_succ, Nat.cast_mul, mul_inv]
  · simp [integral_of_not_completeSpace hE]

/-- One-step coordinate integration formula over `ZMod (m N)`: if `f` depends only on `k < N + 1`
into a real normed space `E`, integrating over `Vilenkin.Group m` averages the `N`-th coordinate
over `ZMod (m N)`. -/
theorem integral_eq_sum_zmod_succ_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ} {f : Group m → E}
    (hf : DependsOn f (Finset.range (N + 1))) :
    ∫ x, f x ∂haarMeasure m hm =
      (let _ : NeZero (m N) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm N))⟩
       (m N : ℝ)⁻¹ • ∑ a : ZMod (m N),
         ∫ x, f (Function.update x N a) ∂haarMeasure m hm) := by
  let _ : NeZero (m N) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hm N))⟩
  rw [integral_eq_sum_succ_of_dependsOn_range hm hf]
  congr 1
  exact sum_range_zmod (m N) fun a ↦ ∫ x, f (Function.update x N a) ∂haarMeasure m hm

/-- Integral over any cylinder `cylinder m N z` for a function depending only on `k < N + 1`. -/
theorem setIntegral_cylinder_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ}
    {f : Group m → E} (z : Group m) (hf : DependsOn f (Finset.range (N + 1))) :
    ∫ x in cylinder m N z, f x ∂haarMeasure m hm =
      (radix m (N + 1) : ℝ)⁻¹ •
        ∑ a ∈ Finset.range (m N), f (Function.update z N (a : ZMod (m N))) := by
  have hind_dep : DependsOn ((cylinder m N z).indicator f) (Finset.range (N + 1)) := by
    intro x y hxy
    have hmem : x ∈ cylinder m N z ↔ y ∈ cylinder m N z := by
      simp only [mem_cylinder_iff]
      constructor <;> intro hx k hk
      · rw [← hxy k (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_lt hk)))]
        exact hx k hk
      · rw [hxy k (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_lt hk)))]
        exact hx k hk
    by_cases hx : x ∈ cylinder m N z
    · have hy : y ∈ cylinder m N z := hmem.1 hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      exact hf hxy
    · have hy : y ∉ cylinder m N z := mt hmem.2 hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  rw [← integral_indicator (measurableSet_cylinder m N z),
    integral_eq_sum_succ_of_dependsOn_range hm hind_dep]
  have hterm :
      (∑ a ∈ Finset.range (m N),
        ∫ x, (cylinder m N z).indicator f (Function.update x N (a : ZMod (m N)))
          ∂haarMeasure m hm) =
        ∑ a ∈ Finset.range (m N),
          (radix m N : ℝ)⁻¹ • f (Function.update z N (a : ZMod (m N))) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpt :
        (fun x : Group m ↦
          (cylinder m N z).indicator f (Function.update x N (a : ZMod (m N)))) =
          (cylinder m N z).indicator (fun _ ↦ f (Function.update z N (a : ZMod (m N)))) := by
      ext x
      have hmem : Function.update x N (a : ZMod (m N)) ∈ cylinder m N z ↔ x ∈ cylinder m N z := by
        simp only [mem_cylinder_iff]
        refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
        · simpa [Function.update_of_ne hk.ne] using h k hk
        · simpa [Function.update_of_ne hk.ne] using h k hk
      by_cases hx : x ∈ cylinder m N z
      · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
        refine hf fun k hk ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 (Finset.mem_coe.1 hk)) with
          hkn | rfl
        · rw [Function.update_of_ne hkn.ne, Function.update_of_ne hkn.ne]
          exact mem_cylinder_iff.1 hx k hkn
        · rw [Function.update_self, Function.update_self]
      · rw [Set.indicator_of_notMem (mt hmem.1 hx), Set.indicator_of_notMem hx]
    rw [hpt, integral_indicator_const _ (measurableSet_cylinder m N z), haarMeasure_real_cylinder]
  rw [hterm, ← Finset.smul_sum, smul_smul, radix_succ, Nat.cast_mul, mul_inv]

/-- Integral over `zeroCylinder m N` for a function depending only on `k < N + 1`. -/
theorem setIntegral_zeroCylinder_of_dependsOn_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N : ℕ}
    {f : Group m → E} (hf : DependsOn f (Finset.range (N + 1))) :
    ∫ x in zeroCylinder m N, f x ∂haarMeasure m hm =
      (radix m (N + 1) : ℝ)⁻¹ •
        ∑ a ∈ Finset.range (m N), f (fun k ↦ if k = N then (a : ZMod (m k)) else 0) := by
  rw [zeroCylinder_def, setIntegral_cylinder_of_dependsOn_range hm 0 hf]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext k
  by_cases hk : k = N
  · subst hk
    simp [Function.update_self]
  · simp [hk]

end Vilenkin
