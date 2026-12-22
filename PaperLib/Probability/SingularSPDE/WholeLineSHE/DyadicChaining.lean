module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Two-Dimensional Dyadic Chaining Continuity and $L^{2m}$-Supremum Theorem

standard Lean axioms 2D Kolmogorov–Chentsov dyadic chaining theorem on $[0, 1]^2$, producing a
measurable
continuous modification together with an explicit universal $L^{2m}$-supremum moment bound.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 5. 2D Dyadic Chaining Theorem on $[0, 1]^2$ -/

section DyadicChaining2D

/-- Level-$n$ dyadic coordinate $k / 2^n \in [0, 1]$ for $k \le 2^n$. -/
private noncomputable def unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) : Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

private lemma coe_unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := rfl

private lemma div_two_pow_le {N d i : ℕ} (hi : i ≤ 2 ^ (N + d)) : i / 2 ^ d ≤ 2 ^ N :=
  Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_add]; exact hi)

/-- Countable dense dyadic grid in $[0, 1]^2$. -/
private def unitSquareDyadic : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
  {p | ∃ (n i j : ℕ) (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n),
    p = (unitDyadic n i hi, unitDyadic n j hj)}

private lemma dense_unitSquareDyadic : Dense unitSquareDyadic := by
  rw [Metric.dense_iff]
  intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have h2n_gt : 2 / r < (2 : ℝ) ^ n := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    linarith
  have hstep : 1 / (2 : ℝ) ^ n < r / 2 := by
    have hlt : 2 < (2 : ℝ) ^ n * r := (div_lt_iff₀ hr).mp h2n_gt
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  let i : ℕ := min (Nat.floor (x * (2 : ℝ) ^ n)) (2 ^ n)
  let j : ℕ := min (Nat.floor (y * (2 : ℝ) ^ n)) (2 ^ n)
  have hi : i ≤ 2 ^ n := min_le_right _ _
  have hj : j ≤ 2 ^ n := min_le_right _ _
  have hxi : |(i : ℝ) / (2 : ℝ) ^ n - x| < r := by
    have hfl : Nat.floor (x * (2 : ℝ) ^ n) ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast mul_le_of_le_one_left (by positivity) hx.2)
    have hi_eq : i = Nat.floor (x * (2 : ℝ) ^ n) := min_eq_left hfl
    rw [hi_eq]
    have h1 := Nat.floor_le (mul_nonneg hx.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
    have h2 := Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_lt]; constructor
    · have hgt : -(1 / (2 : ℝ) ^ n) <
          ((Nat.floor (x * (2 : ℝ) ^ n) : ℝ) - x * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hpos
      have heq : (Nat.floor (x * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n - x =
          ((Nat.floor (x * (2 : ℝ) ^ n) : ℝ) - x * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        field_simp [hpos.ne']
      rw [heq]; linarith
    · have hle0 : (Nat.floor (x * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ x :=
        (div_le_iff₀ hpos).mpr h1
      linarith
  have hyj : |(j : ℝ) / (2 : ℝ) ^ n - y| < r := by
    have hfl : Nat.floor (y * (2 : ℝ) ^ n) ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast mul_le_of_le_one_left (by positivity) hy.2)
    have hj_eq : j = Nat.floor (y * (2 : ℝ) ^ n) := min_eq_left hfl
    rw [hj_eq]
    have h1 := Nat.floor_le (mul_nonneg hy.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
    have h2 := Nat.lt_floor_add_one (y * (2 : ℝ) ^ n)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_lt]; constructor
    · have hgt : -(1 / (2 : ℝ) ^ n) <
          ((Nat.floor (y * (2 : ℝ) ^ n) : ℝ) - y * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hpos
      have heq : (Nat.floor (y * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n - y =
          ((Nat.floor (y * (2 : ℝ) ^ n) : ℝ) - y * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        field_simp [hpos.ne']
      rw [heq]; linarith
    · have hle0 : (Nat.floor (y * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ y :=
        (div_le_iff₀ hpos).mpr h1
      linarith
  refine ⟨(unitDyadic n i hi, unitDyadic n j hj), ⟨?_, n, i, j, hi, hj, rfl⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq, coe_unitDyadic] using hxi,
    by simpa [Subtype.dist_eq, Real.dist_eq, coe_unitDyadic] using hyj⟩

/-- Deterministic level-$n$ maximum adjacent dyadic increment on $[0, 1]^2$. -/
private noncomputable def dyadicEdgeMax (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) : ℝ :=
  max
    ((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun p ↦
      |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
        f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|)
    ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup' Finset.univ_nonempty fun p ↦
      |f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val + 1) p.2.isLt) -
        f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le)|)

private lemma dyadicEdgeMax_nonneg (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    0 ≤ dyadicEdgeMax f n := by
  refine le_trans ?_ (le_max_left _ _)
  exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
    |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
      f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos n⟩, ⟨0, Nat.succ_pos _⟩)))

private lemma abs_sub_le_dyadicEdgeMax_horiz (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i₁ i₂ j : ℕ} (hi₁ : i₁ ≤ 2 ^ n) (hi₂ : i₂ ≤ 2 ^ n) (hj : j ≤ 2 ^ n)
    (hadj : i₁ + 1 = i₂ ∨ i₂ + 1 = i₁) :
    |f (unitDyadic n i₁ hi₁, unitDyadic n j hj) - f (unitDyadic n i₂ hi₂, unitDyadic n j hj)| ≤
      dyadicEdgeMax f n := by
  rcases hadj with rfl | rfl
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_sup' (f := fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
      |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
        f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|)
      (Finset.mem_univ (⟨i₁, hi₂⟩, ⟨j, Nat.lt_succ_of_le hj⟩))
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_sup' (f := fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
      |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
        f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|)
      (Finset.mem_univ (⟨i₂, hi₁⟩, ⟨j, Nat.lt_succ_of_le hj⟩))

private lemma abs_sub_le_dyadicEdgeMax_vert (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i j₁ j₂ : ℕ} (hi : i ≤ 2 ^ n) (hj₁ : j₁ ≤ 2 ^ n) (hj₂ : j₂ ≤ 2 ^ n)
    (hadj : j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) :
    |f (unitDyadic n i hi, unitDyadic n j₁ hj₁) - f (unitDyadic n i hi, unitDyadic n j₂ hj₂)| ≤
      dyadicEdgeMax f n := by
  rcases hadj with rfl | rfl
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (f := fun p : Fin (2 ^ n + 1) × Fin (2 ^ n) ↦
      |f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val + 1) p.2.isLt) -
        f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le)|)
      (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j₁, hj₂⟩))
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (f := fun p : Fin (2 ^ n + 1) × Fin (2 ^ n) ↦
      |f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val + 1) p.2.isLt) -
        f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le)|)
      (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j₂, hj₁⟩))

private lemma abs_sub_le_two_mul_dyadicEdgeMax (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (n : ℕ) {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ ≤ 2 ^ n) (hi₂ : i₂ ≤ 2 ^ n)
    (hj₁ : j₁ ≤ 2 ^ n) (hj₂ : j₂ ≤ 2 ^ n)
    (hi : i₁ = i₂ ∨ i₁ + 1 = i₂ ∨ i₂ + 1 = i₁) (hj : j₁ = j₂ ∨ j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) :
    |f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂)| ≤ 2 * dyadicEdgeMax f n := by
  have h1 : |f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁)| ≤ dyadicEdgeMax f n := by
    rcases hi with rfl | hadj
    · simp [dyadicEdgeMax_nonneg]
    · exact abs_sub_le_dyadicEdgeMax_horiz f n hi₁ hi₂ hj₁ hadj
  have h2 : |f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁) -
      f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂)| ≤ dyadicEdgeMax f n := by
    rcases hj with rfl | hadj
    · simp [dyadicEdgeMax_nonneg]
    · exact abs_sub_le_dyadicEdgeMax_vert f n hi₂ hj₁ hj₂ hadj
  linarith [abs_sub_le (f (unitDyadic n i₁ hi₁, unitDyadic n j₁ hj₁))
    (f (unitDyadic n i₂ hi₂, unitDyadic n j₁ hj₁))
    (f (unitDyadic n i₂ hi₂, unitDyadic n j₂ hj₂))]

private lemma unitDyadic_double (n k : ℕ) (hk : k ≤ 2 ^ n) :
    unitDyadic (n + 1) (2 * k) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk) =
      unitDyadic n k hk := by
  ext; simp only [coe_unitDyadic, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

/-- Deterministic dyadic chaining from any level-$K$ point down to level $N \le K$. -/
private lemma dyadic_chain_down (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (N d : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ (N + d)) (hj : j ≤ 2 ^ (N + d)) :
    |f (unitDyadic (N + d) i hi, unitDyadic (N + d) j hj) -
      f (unitDyadic N (i / 2 ^ d) (div_two_pow_le hi),
        unitDyadic N (j / 2 ^ d) (div_two_pow_le hj))| ≤
      2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    have hi_half : i / 2 ≤ 2 ^ (N + d) :=
      Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_succ]; exact hi)
    have hj_half : j / 2 ≤ 2 ^ (N + d) :=
      Nat.div_le_of_le_mul (by rw [mul_comm, ← pow_succ]; exact hj)
    have hstep : |f (unitDyadic (N + (d + 1)) i hi, unitDyadic (N + (d + 1)) j hj) -
        f (unitDyadic (N + d) (i / 2) hi_half, unitDyadic (N + d) (j / 2) hj_half)| ≤
        2 * dyadicEdgeMax f (N + d + 1) := by
      have heq1 : unitDyadic (N + d) (i / 2) hi_half =
          unitDyadic (N + d + 1) (2 * (i / 2))
            (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hi_half) :=
        (unitDyadic_double (N + d) (i / 2) hi_half).symm
      have heq2 : unitDyadic (N + d) (j / 2) hj_half =
          unitDyadic (N + d + 1) (2 * (j / 2))
            (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hj_half) :=
        (unitDyadic_double (N + d) (j / 2) hj_half).symm
      rw [heq1, heq2]
      refine abs_sub_le_two_mul_dyadicEdgeMax f (N + d + 1) hi _ hj _ ?_ ?_
      · have hmod := Nat.div_add_mod i 2
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
      · have hmod := Nat.div_add_mod j 2
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
    have hih := ih hi_half hj_half
    have hdiv_i : (i / 2) / 2 ^ d = i / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hdiv_j : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have hsum : ∑ k ∈ Finset.Ioc N (N + (d + 1)), dyadicEdgeMax f k =
        (∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k) + dyadicEdgeMax f (N + d + 1) := by
      rw [show N + (d + 1) = (N + d) + 1 by ring,
        Finset.sum_Ioc_succ_top (Nat.le_add_right N d)]
    have hpt_eq :
        (unitDyadic N ((i / 2) / 2 ^ d) (div_two_pow_le hi_half),
          unitDyadic N ((j / 2) / 2 ^ d) (div_two_pow_le hj_half)) =
        (unitDyadic N (i / 2 ^ (d + 1)) (div_two_pow_le hi),
          unitDyadic N (j / 2 ^ (d + 1)) (div_two_pow_le hj)) := by
      ext <;> simp only [coe_unitDyadic, hdiv_i, hdiv_j]
    rw [hpt_eq] at hih
    rw [hsum]
    linarith [abs_sub_le (f (unitDyadic (N + (d + 1)) i hi, unitDyadic (N + (d + 1)) j hj))
      (f (unitDyadic (N + d) (i / 2) hi_half, unitDyadic (N + d) (j / 2) hj_half))
      (f (unitDyadic N (i / 2 ^ (d + 1)) (div_two_pow_le hi),
        unitDyadic N (j / 2 ^ (d + 1)) (div_two_pow_le hj)))]

/-- Deterministic chaining bound between any two dyadic points within $l^\infty$-distance
$2^{-N}$: $|f(p) - f(q)| \le 4 \sum_{k \ge N} M_k$. -/
private lemma dyadic_chain_close (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hsum : Summable (dyadicEdgeMax f)) (N : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : p ∈ unitSquareDyadic) (hq : q ∈ unitSquareDyadic)
    (hdist1 : |p.1.val - q.1.val| < 1 / (2 : ℝ) ^ N) (hdist2 : |p.2.val -
      q.2.val| < 1 / (2 : ℝ) ^ N) :
    |f p - f q| ≤ 4 * ∑' k : ℕ, dyadicEdgeMax f (N + k) := by
  rcases hp with ⟨n₁, i₁, j₁, hi₁, hj₁, rfl⟩
  rcases hq with ⟨n₂, i₂, j₂, hi₂, hj₂, rfl⟩
  let K : ℕ := max N (max n₁ n₂)
  have hK_N : N ≤ K := le_max_left _ _
  have hK_1 : n₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_2 : n₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let d : ℕ := K - N
  have hK_eq : K = N + d := (Nat.add_sub_of_le hK_N).symm
  -- Lift both points to level K
  have lift : ∀ {n k : ℕ} (hk : k ≤ 2 ^ n) (hnK : n ≤ K),
      k * 2 ^ (K - n) ≤ 2 ^ K ∧
        unitDyadic K (k * 2 ^ (K - n))
          (by calc k * 2 ^ (K - n) ≤ 2 ^ n * 2 ^ (K - n) := Nat.mul_le_mul_right _ hk
                _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hnK]) = unitDyadic n k hk := by
    intro n k hk hnK
    refine ⟨by calc k * 2 ^ (K - n) ≤ 2 ^ n * 2 ^ (K - n) := Nat.mul_le_mul_right _ hk
              _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hnK], ?_⟩
    ext; simp only [coe_unitDyadic, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ n * (2 : ℝ) ^ (K - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnK]
    rw [hpow]; field_simp
  let I₁ := i₁ * 2 ^ (K - n₁); let J₁ := j₁ * 2 ^ (K - n₁)
  let I₂ := i₂ * 2 ^ (K - n₂); let J₂ := j₂ * 2 ^ (K - n₂)
  have hI₁ : I₁ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hi₁ hK_1).1
  have hJ₁ : J₁ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hj₁ hK_1).1
  have hI₂ : I₂ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hi₂ hK_2).1
  have hJ₂ : J₂ ≤ 2 ^ (N + d) := hK_eq ▸ (lift hj₂ hK_2).1
  have hp_eq : (unitDyadic n₁ i₁ hi₁, unitDyadic n₁ j₁ hj₁) =
      (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁) := by
    ext <;> simp only [← (lift hi₁ hK_1).2, ← (lift hj₁ hK_1).2, coe_unitDyadic, I₁, J₁, hK_eq]
  have hq_eq : (unitDyadic n₂ i₂ hi₂, unitDyadic n₂ j₂ hj₂) =
      (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂) := by
    ext <;> simp only [← (lift hi₂ hK_2).2, ← (lift hj₂ hK_2).2, coe_unitDyadic, I₂, J₂, hK_eq]
  -- Rounded level-N indices differ by at most 1
  have hclose_div : ∀ {a b : ℕ} (hab : |(a : ℝ) / (2 : ℝ) ^ (N + d) - (b : ℝ) / (2 : ℝ) ^ (N + d)| <
      1 / (2 : ℝ) ^ N), a / 2 ^ d = b / 2 ^ d ∨ a / 2 ^ d + 1 = b / 2 ^ d ∨
        b / 2 ^ d + 1 = a / 2 ^ d := by
    intro a b hab
    have hmul : |((a : ℝ) - (b : ℝ))| < (2 : ℝ) ^ d := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + d) := by positivity
      rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hab
      rw [pow_add] at hab
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      have heq : 1 / (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (2 : ℝ) ^ d) = (2 : ℝ) ^ d := by field_simp [hne]
      rwa [heq] at hab
    have hlt_nat : a < b + 2 ^ d ∧ b < a + 2 ^ d := by
      rw [abs_lt] at hmul
      constructor
      · exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + (2 : ℝ) ^ d)
      · exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + (2 : ℝ) ^ d)
    have h1 : a / 2 ^ d ≤ b / 2 ^ d + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ d) hlt_nat.1.le
      rwa [Nat.add_div_right b (Nat.two_pow_pos d)] at this
    have h2 : b / 2 ^ d ≤ a / 2 ^ d + 1 := by
      have := Nat.div_le_div_right (c := 2 ^ d) hlt_nat.2.le
      rwa [Nat.add_div_right a (Nat.two_pow_pos d)] at this
    omega
  rw [hp_eq, hq_eq] at hdist1 hdist2 ⊢
  have hI_adj := hclose_div (by simpa only [coe_unitDyadic] using hdist1)
  have hJ_adj := hclose_div (by simpa only [coe_unitDyadic] using hdist2)
  have hc1 := dyadic_chain_down f N d hI₁ hJ₁
  have hc2 := dyadic_chain_down f N d hI₂ hJ₂
  have hcN := abs_sub_le_two_mul_dyadicEdgeMax f N
    (div_two_pow_le hI₁) (div_two_pow_le hI₂)
    (div_two_pow_le hJ₁) (div_two_pow_le hJ₂)
    hI_adj hJ_adj
  have htail : dyadicEdgeMax f N + 2 * ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k ≤
      2 * ∑' k : ℕ, dyadicEdgeMax f (N + k) := by
    have hshift : Summable (fun k : ℕ ↦ dyadicEdgeMax f (N + k)) :=
      hsum.comp_injective (add_right_injective N)
    have hsum_eq : dyadicEdgeMax f N + ∑ k ∈ Finset.Ioc N (N + d), dyadicEdgeMax f k =
        ∑ k ∈ Finset.range (d + 1), dyadicEdgeMax f (N + k) := by
      rw [Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - N - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨N + j + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ioc] at hk; congr 1; omega
    have hle_tsum := hshift.sum_le_tsum (Finset.range (d + 1))
      (fun k _ ↦ dyadicEdgeMax_nonneg f (N + k))
    have hM_nn : 0 ≤ dyadicEdgeMax f N := dyadicEdgeMax_nonneg f N
    linarith
  have htri : |f (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁) -
      f (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂)| ≤
      |f (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁) -
        f (unitDyadic N (I₁ / 2 ^ d) (div_two_pow_le hI₁),
          unitDyadic N (J₁ / 2 ^ d) (div_two_pow_le hJ₁))| +
      |f (unitDyadic N (I₁ / 2 ^ d) (div_two_pow_le hI₁),
          unitDyadic N (J₁ / 2 ^ d) (div_two_pow_le hJ₁)) -
        f (unitDyadic N (I₂ / 2 ^ d) (div_two_pow_le hI₂),
          unitDyadic N (J₂ / 2 ^ d) (div_two_pow_le hJ₂))| +
      |f (unitDyadic N (I₂ / 2 ^ d) (div_two_pow_le hI₂),
          unitDyadic N (J₂ / 2 ^ d) (div_two_pow_le hJ₂)) -
        f (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂)| := by
    linarith [abs_sub_le (f (unitDyadic (N + d) I₁ hI₁, unitDyadic (N + d) J₁ hJ₁))
      (f (unitDyadic N (I₁ / 2 ^ d) (div_two_pow_le hI₁),
        unitDyadic N (J₁ / 2 ^ d) (div_two_pow_le hJ₁)))
      (f (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂)),
      abs_sub_le (f (unitDyadic N (I₁ / 2 ^ d) (div_two_pow_le hI₁),
        unitDyadic N (J₁ / 2 ^ d) (div_two_pow_le hJ₁)))
      (f (unitDyadic N (I₂ / 2 ^ d) (div_two_pow_le hI₂),
        unitDyadic N (J₂ / 2 ^ d) (div_two_pow_le hJ₂)))
      (f (unitDyadic (N + d) I₂ hI₂, unitDyadic (N + d) J₂ hJ₂))]
  rw [abs_sub_comm (f (unitDyadic N (I₂ / 2 ^ d) _, unitDyadic N (J₂ / 2 ^ d) _))] at htri
  linarith

/-- Deterministic global oscillation bound on `unitSquareDyadic` from level 0. -/
private lemma dyadic_chain_from_zero (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hsum : Summable (dyadicEdgeMax f))
    {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : p ∈ unitSquareDyadic) :
    |f p - f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)| ≤
      2 * ∑' k : ℕ, dyadicEdgeMax f k := by
  rcases hp with ⟨n, i, j, hi, hj, rfl⟩
  have hi' : i ≤ 2 ^ (0 + n) := by simpa using hi
  have hj' : j ≤ 2 ^ (0 + n) := by simpa using hj
  have hc := dyadic_chain_down f 0 n hi' hj'
  have h0_eq : (unitDyadic 0 0 (Nat.zero_le _), unitDyadic 0 0 (Nat.zero_le _)) =
      (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩) := by
    ext <;> simp [coe_unitDyadic]
  have hi0 : i / 2 ^ n = 0 ∨ i / 2 ^ n = 1 := by
    have h : i / 2 ^ n ≤ 1 := by simpa using div_two_pow_le hi'
    rcases Nat.eq_zero_or_pos (i / 2 ^ n) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm h hpos)
  have hj0 : j / 2 ^ n = 0 ∨ j / 2 ^ n = 1 := by
    have h : j / 2 ^ n ≤ 1 := by simpa using div_two_pow_le hj'
    rcases Nat.eq_zero_or_pos (j / 2 ^ n) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (le_antisymm h hpos)
  have hc0 := abs_sub_le_two_mul_dyadicEdgeMax f 0
    (div_two_pow_le hi') (Nat.zero_le _)
    (div_two_pow_le hj') (Nat.zero_le _)
    (by rcases hi0 with h | h <;> simp [h]) (by rcases hj0 with h | h <;> simp [h])
  have hsum_le : dyadicEdgeMax f 0 + ∑ k ∈ Finset.Ioc 0 n, dyadicEdgeMax f k ≤
      ∑' k : ℕ, dyadicEdgeMax f k := by
    have heq : dyadicEdgeMax f 0 + ∑ k ∈ Finset.Ioc 0 n, dyadicEdgeMax f k =
        ∑ k ∈ Finset.range (n + 1), dyadicEdgeMax f k := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨Nat.succ_pos j, hj⟩, Nat.add_sub_cancel j 1⟩
      · intro k hk; rw [Finset.mem_Ioc] at hk; congr 1; omega
    rw [heq]; exact hsum.sum_le_tsum (Finset.range (n + 1)) (fun k _ ↦ dyadicEdgeMax_nonneg f k)
  rw [h0_eq] at hc0
  have hpt : (unitDyadic (0 + n) i hi', unitDyadic (0 + n) j hj') =
      (unitDyadic n i hi, unitDyadic n j hj) := by
    ext <;> simp [coe_unitDyadic]
  rw [hpt, zero_add] at hc
  linarith [abs_sub_le (f (unitDyadic n i hi, unitDyadic n j hj))
    (f (unitDyadic 0 (i / 2 ^ n) (div_two_pow_le hi'),
      unitDyadic 0 (j / 2 ^ n) (div_two_pow_le hj')))
    (f (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩))]

/-- Variant of `exists_continuous_modification_unitSquare` also returning `Integrable` for the
$2m$-th power of the uniform oscillation norm, enabling direct Markov estimates. -/
theorem exists_continuous_modification_unitSquare_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    {X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p))
    (hX_lp : ∀ p, MemLp (X p) (2 * m : ℕ) μ)
    (hX_inc : ∀ p₁ p₂, ∫ om, (X p₁ om - X p₂ om) ^ (2 * m) ∂μ ≤
      A * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ q) :
    ∃ Y : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ),
      Measurable Y ∧
      (∀ p, (fun om ↦ Y om p) =ᵐ[μ] X p) ∧
      Integrable (fun om ↦ ‖Y om - ContinuousMap.const _ (Y om (⟨0, le_rfl, zero_le_one⟩,
          ⟨0, le_rfl, zero_le_one⟩))‖ ^ (2 * m)) μ ∧
      ∫ om, ‖Y om - ContinuousMap.const _ (Y om (⟨0, le_rfl, zero_le_one⟩,
          ⟨0, le_rfl, zero_le_one⟩))‖ ^ (2 * m) ∂μ ≤
        (2 * (4 : ℝ) ^ (1 / (2 * m : ℝ)) / (1 - (2 : ℝ) ^ (-((q - 2) / (2 * m : ℝ))))) ^ (2 * m) *
          A := by
  classical
  let p_nat : ℕ := 2 * m
  have hp_pos : (0 : ℝ) < (p_nat : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p_nat : ℝ≥0∞) := by
    have : 1 ≤ p_nat := by omega
    exact_mod_cast this
  have hp_ne_top : (p_nat : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p_nat
  have hp_ne_zero : (p_nat : ℝ≥0∞) ≠ 0 := by
    have : p_nat ≠ 0 := by omega
    exact_mod_cast this
  have h2m_even : Even p_nat := ⟨m, by omega⟩
  have hX_lp' : ∀ p, MemLp (X p) p_nat μ := hX_lp
  -- Define level-n max increment random variable M n om
  let M : ℕ → Ω → ℝ := fun n om ↦ dyadicEdgeMax (fun p ↦ X p om) n
  have hM_nn : ∀ n om, 0 ≤ M n om := fun n om ↦ dyadicEdgeMax_nonneg (fun p ↦ X p om) n
  have hM_meas : ∀ n, Measurable (M n) := fun n ↦ by
    refine Measurable.max ?_ ?_
    · have heq : (fun om ↦ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup'
          Finset.univ_nonempty fun p ↦
            |X (unitDyadic n (p.1.val + 1) p.1.isLt,
              unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
              X (unitDyadic n p.1.val p.1.isLt.le,
                unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om|) =
          (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup' Finset.univ_nonempty
            fun p om ↦ |X (unitDyadic n (p.1.val + 1) p.1.isLt,
              unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
              X (unitDyadic n p.1.val p.1.isLt.le,
                unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om| := by
        ext om; rw [Finset.sup'_apply]
      rw [heq]
      exact Finset.measurable_sup' _ fun p _ ↦ continuous_abs.measurable.comp
        ((hX_meas _).sub (hX_meas _))
    · have heq : (fun om ↦ (Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup'
          Finset.univ_nonempty fun p ↦
            |X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
              unitDyadic n (p.2.val + 1) p.2.isLt) om -
              X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
                unitDyadic n p.2.val p.2.isLt.le) om|) =
          (Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup' Finset.univ_nonempty
            fun p om ↦ |X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
              unitDyadic n (p.2.val + 1) p.2.isLt) om -
              X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
                unitDyadic n p.2.val p.2.isLt.le) om| := by
        ext om; rw [Finset.sup'_apply]
      rw [heq]
      exact Finset.measurable_sup' _ fun p _ ↦ continuous_abs.measurable.comp
        ((hX_meas _).sub (hX_meas _))
  -- Pointwise bound: (M n om)^(2m) ≤ sum of all edges^(2m)
  have hM_pow_le : ∀ n om, M n om ^ p_nat ≤
      (∑ p : Fin (2 ^ n) × Fin (2 ^ n + 1),
        (X (unitDyadic n (p.1.val + 1) p.1.isLt,
          unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
          X (unitDyadic n p.1.val p.1.isLt.le,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om) ^ p_nat) +
      (∑ p : Fin (2 ^ n + 1) × Fin (2 ^ n),
        (X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
          unitDyadic n (p.2.val + 1) p.2.isLt) om -
          X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n p.2.val p.2.isLt.le) om) ^ p_nat) := by
    intro n om
    have hsup_le : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℝ), (∀ i, 0 ≤ g i) →
        (Finset.univ.sup' Finset.univ_nonempty g) ^ p_nat ≤ ∑ i : ι, g i ^ p_nat := fun g hg ↦ by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
      rw [hi₀]
      exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hg i) p_nat) (Finset.mem_univ i₀)
    have h1 := hsup_le (fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
      |X (unitDyadic n (p.1.val +
        1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
        X (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om|)
      (fun _ ↦ abs_nonneg _)
    have h2 := hsup_le (fun p : Fin (2 ^ n + 1) × Fin (2 ^ n) ↦
      |X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val +
        1) p.2.isLt) om -
        X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le) om|)
      (fun _ ↦ abs_nonneg _)
    simp_rw [h2m_even.pow_abs] at h1 h2
    dsimp only [M, dyadicEdgeMax]
    rcases le_total
      ((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun p ↦
        |X (unitDyadic n (p.1.val +
          1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
          X (unitDyadic n p.1.val p.1.isLt.le,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om|)
      ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).sup' Finset.univ_nonempty fun p ↦
        |X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val +
          1) p.2.isLt) om -
          X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n p.2.val p.2.isLt.le) om|) with hle | hle
    · rw [max_eq_right hle]
      have hnn1 : 0 ≤ ∑ p : Fin (2 ^ n) × Fin (2 ^ n + 1),
          (X (unitDyadic n (p.1.val + 1) p.1.isLt,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
            X (unitDyadic n p.1.val p.1.isLt.le,
              unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om) ^ p_nat :=
        Finset.sum_nonneg fun _ _ ↦ h2m_even.pow_nonneg _
      linarith
    · rw [max_eq_left hle]
      have hnn2 : 0 ≤ ∑ p : Fin (2 ^ n + 1) × Fin (2 ^ n),
          (X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n (p.2.val + 1) p.2.isLt) om -
            X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
              unitDyadic n p.2.val p.2.isLt.le) om) ^ p_nat :=
        Finset.sum_nonneg fun _ _ ↦ h2m_even.pow_nonneg _
      linarith
  -- Integrability and moment bound for (M n)^(2m)
  have hM_lp : ∀ n, MemLp (M n) (p_nat : ℝ≥0∞) μ := fun n ↦ by
    have hsum_int : Integrable (fun om ↦
        (∑ p : Fin (2 ^ n) × Fin (2 ^ n + 1),
          (X (unitDyadic n (p.1.val + 1) p.1.isLt,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
            X (unitDyadic n p.1.val p.1.isLt.le,
              unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om) ^ p_nat) +
        (∑ p : Fin (2 ^ n + 1) × Fin (2 ^ n),
          (X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n (p.2.val + 1) p.2.isLt) om -
            X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
              unitDyadic n p.2.val p.2.isLt.le) om) ^ p_nat))
        μ := by
      refine (integrable_finsetSum _ fun p _ ↦ ?_).add (integrable_finsetSum _ fun p _ ↦ ?_)
      · exact ((hX_lp' _).sub (hX_lp' _)).integrable_norm_pow (by omega) |>.congr
          (.of_forall fun om ↦ by
            dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, h2m_even.pow_abs])
      · exact ((hX_lp' _).sub (hX_lp' _)).integrable_norm_pow (by omega) |>.congr
          (.of_forall fun om ↦ by
            dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, h2m_even.pow_abs])
    have hint_Mpow : Integrable (fun om ↦ ‖M n om‖ ^ p_nat) μ :=
      hsum_int.mono' ((hM_meas n).norm.pow_const p_nat).aestronglyMeasurable
        (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
            abs_of_nonneg (hM_nn n om)]
          exact hM_pow_le n om)
    rw [memLp_iff_eLpNorm_of_ne_zero hp_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top (hM_meas n).aestronglyMeasurable,
      ENNReal.toReal_natCast]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hl : ∫⁻ om, ‖M n om‖ₑ ^ (p_nat : ℝ) ∂μ = ENNReal.ofReal (∫ om, ‖M n om‖ ^ p_nat ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Mpow
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun om ↦ ?_
      rw [Real.eNorm_eq_ofReal (hM_nn n om), Real.norm_of_nonneg (hM_nn n om),
        ENNReal.ofReal_rpow_of_nonneg (hM_nn n om) hp_pos.le, Real.rpow_natCast]
    rw [hl]; exact ENNReal.ofReal_ne_top
  -- Explicit moment bound: E[M_n^(2m)] ≤ 4 * A * 2^(-(q-2) * n)
  have hM_mom : ∀ n, ∫ om, M n om ^ p_nat ∂μ ≤ 4 * A * ((2 : ℝ) ^ (-(q - 2))) ^ n := fun n ↦ by
    have hi1 : ∀ p : Fin (2 ^ n) × Fin (2 ^ n + 1), Integrable (fun om ↦
        (X (unitDyadic n (p.1.val +
          1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
          X (unitDyadic n p.1.val p.1.isLt.le,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om) ^ p_nat)
        μ := fun p ↦ ((hX_lp' _).sub (hX_lp' _)).integrable_norm_pow (by omega) |>.congr
      (.of_forall fun om ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, h2m_even.pow_abs])
    have hi2 : ∀ p : Fin (2 ^ n + 1) × Fin (2 ^ n), Integrable (fun om ↦
        (X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val +
          1) p.2.isLt) om -
          X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n p.2.val p.2.isLt.le) om) ^ p_nat)
        μ := fun p ↦ ((hX_lp' _).sub (hX_lp' _)).integrable_norm_pow (by omega) |>.congr
      (.of_forall fun om ↦ by dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, h2m_even.pow_abs])
    have hint_Mpow : Integrable (fun om ↦ M n om ^ p_nat) μ :=
      (hM_lp n).integrable_norm_pow (by omega) |>.congr
        (.of_forall fun om ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (hM_nn n om)])
    have hle := integral_mono hint_Mpow
      ((integrable_finsetSum _ fun p _ ↦ hi1 p).add (integrable_finsetSum _ fun p _ ↦ hi2 p))
      (hM_pow_le n)
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (integrable_finsetSum _ fun p _ ↦ hi1 p)
      (integrable_finsetSum _ fun p _ ↦ hi2 p),
      integral_finsetSum _ fun p _ ↦ hi1 p, integral_finsetSum _ fun p _ ↦ hi2 p] at hle
    have hstep1 : ∀ p : Fin (2 ^ n) × Fin (2 ^ n + 1),
        ∫ om, (X (unitDyadic n (p.1.val + 1) p.1.isLt,
          unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om -
          X (unitDyadic n p.1.val p.1.isLt.le,
            unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) om) ^ p_nat ∂μ ≤
        A * ((2 : ℝ) ^ n)⁻¹ ^ q := fun p ↦ by
      refine (hX_inc _ _).trans_eq ?_
      congr 1; simp only [coe_unitDyadic, sub_self, abs_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [add_div, add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n),
        one_div]
    have hstep2 : ∀ p : Fin (2 ^ n + 1) × Fin (2 ^ n),
        ∫ om, (X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
          unitDyadic n (p.2.val + 1) p.2.isLt) om -
          X (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt),
            unitDyadic n p.2.val p.2.isLt.le) om) ^ p_nat ∂μ ≤
        A * ((2 : ℝ) ^ n)⁻¹ ^ q := fun p ↦ by
      refine (hX_inc _ _).trans_eq ?_
      congr 1; simp only [coe_unitDyadic, sub_self, abs_zero, zero_add, Nat.cast_add, Nat.cast_one]
      rw [add_div, add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n),
        one_div]
    have hcard : ((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).card : ℝ) +
        ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).card : ℝ) ≤ 4 * (4 : ℝ) ^ n := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      nlinarith
    have hpow_eq : (4 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ ^ q = ((2 : ℝ) ^ (-(q - 2))) ^ n := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 2))) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc ∫ om, M n om ^ p_nat ∂μ
        ≤ (∑ _ : Fin (2 ^ n) × Fin (2 ^ n + 1), A * ((2 : ℝ) ^ n)⁻¹ ^ q) +
            (∑ _ : Fin (2 ^ n + 1) × Fin (2 ^ n), A * ((2 : ℝ) ^ n)⁻¹ ^ q) :=
          hle.trans (add_le_add (Finset.sum_le_sum fun p _ ↦ hstep1 p)
            (Finset.sum_le_sum fun p _ ↦ hstep2 p))
      _ = (((Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n + 1))).card : ℝ) +
            ((Finset.univ : Finset (Fin (2 ^ n + 1) × Fin (2 ^ n))).card : ℝ)) *
            (A * ((2 : ℝ) ^ n)⁻¹ ^ q) := by simp [add_mul]
      _ ≤ (4 * (4 : ℝ) ^ n) * (A * ((2 : ℝ) ^ n)⁻¹ ^ q) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * A * ((4 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ ^ q) := by ring
      _ = 4 * A * ((2 : ℝ) ^ (-(q - 2))) ^ n := by rw [hpow_eq]
  -- Convert moment bound to eLpNorm bound and apply Minkowski triangle inequality on partial sums
  let r : ℝ := (2 : ℝ) ^ (-((q - 2) / (p_nat : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
      have : 0 < (q - 2) / (p_nat : ℝ) := div_pos (sub_pos.mpr hq) hp_pos
      linarith)
  have hM_eLp : ∀ n, eLpNorm (M n) (p_nat : ℝ≥0∞) μ ≤
      ENNReal.ofReal ((4 * A) ^ (1 / (p_nat : ℝ)) * r ^ n) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (hM_meas n).aestronglyMeasurable,
      ENNReal.toReal_natCast]
    have hl : ∫⁻ om, ‖M n om‖ₑ ^ (p_nat : ℝ) ∂μ = ENNReal.ofReal (∫ om, M n om ^ p_nat ∂μ) := by
      have hint_Mpow : Integrable (fun om ↦ M n om ^ p_nat) μ :=
        (hM_lp n).integrable_norm_pow (by omega) |>.congr
          (.of_forall fun om ↦ by simp [Real.norm_eq_abs, abs_of_nonneg (hM_nn n om)])
      rw [ofReal_integral_eq_lintegral_ofReal hint_Mpow
        (.of_forall fun om ↦ pow_nonneg (hM_nn n om) _)]
      refine lintegral_congr fun om ↦ ?_
      rw [Real.eNorm_eq_ofReal (hM_nn n om), ENNReal.ofReal_rpow_of_nonneg (hM_nn n om) hp_pos.le,
        Real.rpow_natCast]
    rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun om ↦ pow_nonneg (hM_nn n om) _)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ om, M n om ^ p_nat ∂μ) ^ (1 / (p_nat : ℝ))
        ≤ (4 * A * ((2 : ℝ) ^ (-(q - 2))) ^ n) ^ (1 / (p_nat : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg fun om ↦ pow_nonneg (hM_nn n om) _)
            (hM_mom n) (by positivity)
      _ = (4 * A) ^ (1 / (p_nat : ℝ)) * (((2 : ℝ) ^ (-(q - 2))) ^ n) ^ (1 / (p_nat : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (4 * A) ^ (1 / (p_nat : ℝ)) * r ^ n := by
          congr 1; dsimp only [r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(q - 2))) n,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-((q - 2) / (p_nat : ℝ)))) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
  -- Partial sums S_K = ∑_{n < K} M_n and total sum S_enn = ∑' n, ofReal (M n)
  let S_part : ℕ → Ω → ℝ := fun K om ↦ ∑ n ∈ Finset.range K, M n om
  have hS_part_eLp : ∀ K, eLpNorm (S_part K) (p_nat : ℝ≥0∞) μ ≤
      ENNReal.ofReal ((4 * A) ^ (1 / (p_nat : ℝ)) / (1 - r)) := fun K ↦ by
    have htri : eLpNorm (S_part K) (p_nat : ℝ≥0∞) μ ≤
        ∑ n ∈ Finset.range K, eLpNorm (M n) (p_nat : ℝ≥0∞) μ := by
      have heq : S_part K = ∑ n ∈ Finset.range K, M n := by ext om; simp [S_part]
      rw [heq]
      exact eLpNorm_sum_le hp_ge1
    refine htri.trans ((Finset.sum_le_sum fun n _ ↦ hM_eLp n).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ n ∈ Finset.range K, r ^ n ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne]
      have hneg : 0 < 1 - r := sub_pos.mpr hr_lt1
      have : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [this, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (by linarith [pow_nonneg hr_pos.le K])
    calc (4 * A) ^ (1 / (p_nat : ℝ)) * ∑ n ∈ Finset.range K, r ^ n
        ≤ (4 * A) ^ (1 / (p_nat : ℝ)) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (4 * A) ^ (1 / (p_nat : ℝ)) / (1 - r) := (div_eq_mul_inv _ _).symm
  -- Monotone convergence gives finite L^(2m) bound for S(om) = ∑' n, M n om
  let S_enn : Ω → ℝ≥0∞ := fun om ↦ ∑' n : ℕ, ENNReal.ofReal (M n om)
  have hS_enn_meas : Measurable S_enn :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (hM_meas n)
  let B_const : ℝ := (4 * A) ^ (1 / (p_nat : ℝ)) / (1 - r)
  have hB_nn : 0 ≤ B_const :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (sub_pos.mpr hr_lt1).le
  have hS_enn_int : ∫⁻ om, S_enn om ^ (p_nat : ℝ) ∂μ ≤ ENNReal.ofReal (B_const ^ p_nat) := by
    have hsup : ∀ om, S_enn om ^ (p_nat : ℝ) =
        ⨆ K : ℕ, ENNReal.ofReal (S_part K om ^ p_nat) := fun om ↦ by
      have h1 : S_enn om = ⨆ K : ℕ, ENNReal.ofReal (S_part K om) := by
        dsimp only [S_enn, S_part]
        rw [ENNReal.tsum_eq_iSup_nat]
        congr 1 with K
        rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hM_nn n om)]
      rw [h1, ENNReal.iSup_rpow_of_pos hp_pos (fun K ↦ ENNReal.ofReal (S_part K om))]
      congr 1 with K
      dsimp only [S_part]
      rw [ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun n _ ↦ hM_nn n om) hp_pos.le, Real.rpow_natCast]
    simp_rw [hsup]
    have hS_part_meas : ∀ K, Measurable (fun om ↦ ENNReal.ofReal (S_part K om ^ p_nat)) :=
      fun K ↦ ENNReal.measurable_ofReal.comp
        ((Finset.measurable_sum _ fun n _ ↦ hM_meas n).pow_const _)
    rw [lintegral_iSup hS_part_meas
      (fun i j hij om ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (Finset.sum_nonneg fun n _ ↦ hM_nn n om)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun n _ _ ↦ hM_nn n om)
        p_nat))]
    refine iSup_le fun K ↦ ?_
    have hK := ENNReal.rpow_le_rpow (hS_part_eLp K) hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (Finset.measurable_sum _ fun n _ ↦ hM_meas n).aestronglyMeasurable,
      ENNReal.toReal_natCast,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hK
    change _ ≤ ENNReal.ofReal B_const ^ (p_nat : ℝ) at hK
    rw [ENNReal.ofReal_rpow_of_nonneg hB_nn hp_pos.le, Real.rpow_natCast] at hK
    refine (lintegral_congr fun om ↦ ?_).trans_le hK
    dsimp only [S_part]
    rw [Real.eNorm_eq_ofReal (Finset.sum_nonneg fun n _ ↦ hM_nn n om),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun n _ ↦ hM_nn n om) hp_pos.le,
      Real.rpow_natCast]
  -- Full-measure good event G = {om | S_enn om ≠ ⊤}
  let G : Set Ω := {om | S_enn om < ⊤}
  have hG_meas : MeasurableSet G := measurableSet_lt hS_enn_meas measurable_const
  have hG_ae : ∀ᵐ om ∂μ, om ∈ G := by
    have hlt_top : ∀ᵐ om ∂μ, S_enn om ^ (p_nat : ℝ) < ⊤ :=
      ae_lt_top (hS_enn_meas.pow_const _) (hS_enn_int.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hlt_top] with om hom
    change S_enn om < ⊤
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hom
    exact lt_irrefl ⊤ hom
  -- For om ∈ G, M · om is summable, hence X · om is uniformly continuous on unitSquareDyadic
  have hsummable_G : ∀ om ∈ G, Summable (fun n ↦ M n om) := fun om hom ↦ by
    have htsum_ne : ∑' n, ENNReal.ofReal (M n om) ≠ ⊤ := hom.ne
    exact ENNReal.summable_toReal htsum_ne |>.congr fun n ↦
      ENNReal.toReal_ofReal (hM_nn n om)
  have huc_G : ∀ om ∈ G, UniformContinuousOn (fun p ↦ X p om) unitSquareDyadic := fun om hom ↦ by
    have hsum := hsummable_G om hom
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ ↦ 4 * ∑' k : ℕ, M (N + k) om) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, M (N + k) om) atTop (𝓝 0) := by
        have hsub := hsum.hasSum.tendsto_sum_nat
        have hdiff : Tendsto (fun N : ℕ ↦ (∑' n, M n om) - ∑ n ∈ Finset.range N, M n om)
            atTop (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n, M n om)).sub hsub
        refine hdiff.congr fun N ↦ ?_
        rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
        exact tsum_congr fun k ↦ by rw [add_comm]
      simpa only [mul_zero] using h0.const_mul 4
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail ε hε)
    have htail_lt : 4 * ∑' k : ℕ, M (N + k) om < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num)
        (tsum_nonneg fun k ↦ hM_nn (N + k) om))] at h
      exact h
    refine ⟨1 / (2 : ℝ) ^ N, by positivity, fun p hp q hq hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have h1 : |p.1.val - q.1.val| < 1 / (2 : ℝ) ^ N := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist.1
    have h2 : |p.2.val - q.2.val| < 1 / (2 : ℝ) ^ N := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist.2
    rw [Real.dist_eq]
    exact (dyadic_chain_close (fun r ↦ X r om) hsum N hp hq h1 h2).trans_lt htail_lt
  -- Construct continuous extension Y om ∈ C([0, 1]^2, ℝ)
  let Yfun : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ := fun om ↦
    if om ∈ G then dense_unitSquareDyadic.extend (fun d : unitSquareDyadic ↦ X d.val om) else 0
  have hY_cont : ∀ om, Continuous (Yfun om) := fun om ↦ by
    dsimp only [Yfun]; split_ifs with hom
    · have huc : UniformContinuous (fun d : unitSquareDyadic ↦ X d.val om) :=
        uniformContinuousOn_iff_restrict.mp (huc_G om hom)
      exact (dense_unitSquareDyadic.uniformContinuous_extend huc).continuous
    · exact continuous_const
  let Y : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) := fun om ↦ ⟨Yfun om, hY_cont om⟩
  have hY_dyadic : ∀ om ∈ G, ∀ d : unitSquareDyadic, Y om d.val = X d.val om := fun om hom d ↦ by
    change Yfun om d.val = X d.val om
    dsimp only [Yfun]; simp only [hom, ↓reduceIte]
    have huc : UniformContinuous (fun q : unitSquareDyadic ↦ X q.val om) :=
      uniformContinuousOn_iff_restrict.mp (huc_G om hom)
    exact dense_unitSquareDyadic.extend_of_ind huc d
  -- Measurability of Y: for each p, pick a dyadic sequence d_k → p
  have hY_meas : Measurable Y := by
    rw [ContinuousMap.measurable_iff_eval]
    intro p
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (dense_unitSquareDyadic p)
    have hlim : ∀ om, Tendsto (fun k ↦ G.indicator (X (seq k)) om) atTop (𝓝 (Y om p)) := fun om ↦ by
      by_cases hom : om ∈ G
      · have hcongr : (fun k ↦ G.indicator (X (seq k)) om) = fun k ↦ Y om (seq k) :=
          funext fun k ↦ by rw [indicator_of_mem hom, hY_dyadic om hom ⟨seq k, hseq_mem k⟩]
        rw [hcongr]
        exact (Y om).continuous.continuousAt.tendsto.comp hseq_lim
      · have hcongr : (fun k ↦ G.indicator (X (seq k)) om) = fun _ ↦ (0 : ℝ) :=
          funext fun k ↦ indicator_of_notMem hom _
        have hY0 : Y om p = 0 := by change Yfun om p = 0; simp [Yfun, hom]
        rw [hcongr, hY0]; exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable
      (fun k ↦ (hX_meas (seq k)).indicator hG_meas) (tendsto_pi_nhds.mpr hlim)
  -- Modification property: Y om p =ᵐ X p for every p
  have hY_mod : ∀ p, (fun om ↦ Y om p) =ᵐ[μ] X p := fun p ↦ by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (dense_unitSquareDyadic p)
    have hL2 : Tendsto (fun k ↦ ∫ om, (X (seq k) om - X p om) ^ p_nat ∂μ) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ integral_nonneg fun om ↦ h2m_even.pow_nonneg _)
        (fun k ↦ hX_inc (seq k) p) ?_
      have hd0 : Tendsto (fun k ↦ |((seq k).1 : ℝ) - p.1.val| + |((seq k).2 : ℝ) - p.2.val|)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ((seq k).1 : ℝ)) atTop (𝓝 (p.1 : ℝ)) :=
          (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp hseq_lim
        have h2 : Tendsto (fun k ↦ ((seq k).2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) :=
          (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp hseq_lim
        simpa using (continuous_abs.continuousAt.tendsto.comp
            (h1.sub (tendsto_const_nhds (x := (p.1 : ℝ))))).add
          (continuous_abs.continuousAt.tendsto.comp
            (h2.sub (tendsto_const_nhds (x := (p.2 : ℝ)))))
      have hrp : Tendsto (fun x : ℝ ↦ A * x ^ q) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : q ≠ 0)] using
          (tendsto_const_nhds (x := A)).mul
            ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousAt (x := 0)).tendsto
      exact hrp.comp hd0
    -- By Fatou on (Y p - X p)^(2m) = lim_k (X(seq k) - X p)^(2m) a.e.
    have hfatou : ∫⁻ om, ENNReal.ofReal ((Y om p - X p om) ^ p_nat) ∂μ ≤ 0 := by
      have hae_lim : ∀ᵐ om ∂μ, Tendsto (fun k ↦ ENNReal.ofReal ((X (seq k) om - X p om) ^ p_nat))
          atTop (𝓝 (ENNReal.ofReal ((Y om p - X p om) ^ p_nat))) := by
        filter_upwards [hG_ae] with om hom
        have hcongr : ∀ k, X (seq k) om = Y om (seq k) :=
          fun k ↦ (hY_dyadic om hom ⟨seq k, hseq_mem k⟩).symm
        simp_rw [hcongr]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((((Y om).continuous.continuousAt.tendsto.comp hseq_lim).sub
            (tendsto_const_nhds (x := X p om))).pow p_nat)
      have hliminf : (fun om ↦ ENNReal.ofReal ((Y om p - X p om) ^ p_nat)) =ᵐ[μ]
          fun om ↦ liminf (fun k ↦ ENNReal.ofReal ((X (seq k) om - X p om) ^ p_nat)) atTop :=
        hae_lim.mono fun om hom ↦ hom.liminf_eq.symm
      rw [lintegral_congr_ae hliminf]
      refine (lintegral_liminf_le (f := fun k om ↦ ENNReal.ofReal ((X (seq k) om - X p om) ^ p_nat))
        fun k ↦ ENNReal.measurable_ofReal.comp
          (((hX_meas (seq k)).sub (hX_meas p)).pow_const p_nat)).trans ?_
      have heq_int : ∀ k, ∫⁻ om, ENNReal.ofReal ((X (seq k) om - X p om) ^ p_nat) ∂μ =
          ENNReal.ofReal (∫ om, (X (seq k) om - X p om) ^ p_nat ∂μ) := fun k ↦ by
        have hint : Integrable (fun om ↦ (X (seq k) om - X p om) ^ p_nat) μ :=
          ((hX_lp' (seq k)).sub (hX_lp' p)).integrable_norm_pow (by omega) |>.congr
            (.of_forall fun om ↦ by
              dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, h2m_even.pow_abs])
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun om ↦ h2m_even.pow_nonneg _)).symm
      rw [show (fun k ↦ ∫⁻ om, ENNReal.ofReal ((X (seq k) om - X p om) ^ p_nat) ∂μ) =
          fun k ↦ ENNReal.ofReal (∫ om, (X (seq k) om - X p om) ^ p_nat ∂μ) from funext heq_int]
      have h0 : Tendsto (fun k ↦ ENNReal.ofReal (∫ om, (X (seq k) om - X p om) ^ p_nat ∂μ))
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL2
      exact h0.liminf_eq.le
    have hzero := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      ((((continuous_eval_const p).measurable.comp hY_meas).sub (hX_meas p)).pow_const p_nat))).mp
      (le_antisymm hfatou bot_le)
    filter_upwards [hzero] with om hom
    have hpow0 : (Y om p - X p om) ^ p_nat = 0 := by
      have := ENNReal.ofReal_eq_zero.mp hom
      exact le_antisymm this (h2m_even.pow_nonneg _)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  -- Supremum L^(2m) moment bound
  let p0 : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
  have hsup_le : ∀ om, ‖Y om - ContinuousMap.const _ (Y om p0)‖ ≤ 2 * (S_enn om).toReal :=
      fun om ↦ by
    by_cases hom : om ∈ G
    · rw [ContinuousMap.norm_le _ (mul_nonneg two_pos.le ENNReal.toReal_nonneg)]
      intro p
      have h0_dyad : p0 ∈ unitSquareDyadic :=
        ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, by ext <;> simp [p0, coe_unitDyadic]⟩
      have hS_eq : (S_enn om).toReal = ∑' k : ℕ, M k om := by
        dsimp only [S_enn]
        rw [ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.ofReal_ne_top)]
        exact tsum_congr fun k ↦ ENNReal.toReal_ofReal (hM_nn k om)
      have hcl : IsClosed {q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 |
          |Y om q - Y om p0| ≤ 2 * (S_enn om).toReal} :=
        isClosed_le (continuous_abs.comp ((Y om).continuous.sub continuous_const)) continuous_const
      have hmem : p ∈ closure unitSquareDyadic := by rw [dense_unitSquareDyadic.closure_eq]; trivial
      have hle := hcl.closure_subset_iff.mpr (fun q hq ↦ by
        change |Y om q - Y om p0| ≤ 2 * (S_enn om).toReal
        rw [hY_dyadic om hom ⟨q, hq⟩, hY_dyadic om hom ⟨p0, h0_dyad⟩, hS_eq]
        exact dyadic_chain_from_zero (fun r ↦ X r om) (hsummable_G om hom) hq) hmem
      simpa [Real.norm_eq_abs] using hle
    · have hY0 : Y om = 0 := by ext p; change Yfun om p = 0; simp [Yfun, hom]
      rw [hY0]; simp [ENNReal.toReal_nonneg]
  have hsup_bound :
      Integrable (fun om ↦ ‖Y om - ContinuousMap.const _ (Y om p0)‖ ^ p_nat) μ ∧
      ∫ om, ‖Y om - ContinuousMap.const _ (Y om p0)‖ ^ p_nat ∂μ ≤
        (2 * (4 : ℝ) ^ (1 / (p_nat : ℝ)) / (1 - r)) ^ p_nat * A := by
    let N : Ω → ℝ := fun om ↦ ‖Y om - ContinuousMap.const _ (Y om p0)‖
    have hN_meas : Measurable N := by
      have hsub : Measurable (fun om ↦ Y om - ContinuousMap.const _ (Y om p0)) :=
        hY_meas.sub ((ContinuousMap.continuous_const'.measurable).comp
          ((continuous_eval_const p0).measurable.comp hY_meas))
      exact continuous_norm.measurable.comp hsub
    have hlint : ∫⁻ om, ENNReal.ofReal (N om ^ p_nat) ∂μ ≤
        ENNReal.ofReal ((2 * B_const) ^ p_nat) := by
      have hpw : ∀ᵐ om ∂μ, ENNReal.ofReal (N om ^ p_nat) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p_nat) * S_enn om ^ (p_nat : ℝ) := by
        filter_upwards [hG_ae] with om hom
        have hle := pow_le_pow_left₀ (norm_nonneg _) (hsup_le om) p_nat
        rw [mul_pow] at hle
        refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast (S_enn om).toReal p_nat,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
          ENNReal.ofReal_toReal hom.ne]
      calc ∫⁻ om, ENNReal.ofReal (N om ^ p_nat) ∂μ
          ≤ ∫⁻ om, ENNReal.ofReal ((2 : ℝ) ^ p_nat) * S_enn om ^ (p_nat : ℝ) ∂μ :=
            lintegral_mono_ae hpw
        _ = ENNReal.ofReal ((2 : ℝ) ^ p_nat) * ∫⁻ om, S_enn om ^ (p_nat : ℝ) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p_nat) * ENNReal.ofReal (B_const ^ p_nat) := by
            gcongr
        _ = ENNReal.ofReal ((2 * B_const) ^ p_nat) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
    have hint_N : Integrable (fun om ↦ N om ^ p_nat) μ :=
      ⟨(hN_meas.pow_const p_nat).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun om ↦ pow_nonneg (norm_nonneg _) _)]
        exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint_N, ?_⟩
    have hfinal : ∫ om, N om ^ p_nat ∂μ ≤ (2 * B_const) ^ p_nat := by
      rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg two_pos.le hB_nn) _),
        ofReal_integral_eq_lintegral_ofReal hint_N
          (.of_forall fun om ↦ pow_nonneg (norm_nonneg _) _)]
      exact hlint
    refine hfinal.trans_eq ?_
    dsimp only [B_const]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hA,
      show 2 * ((4 : ℝ) ^ (1 / (p_nat : ℝ)) * A ^ (1 / (p_nat : ℝ)) / (1 - r)) =
        (2 * (4 : ℝ) ^ (1 / (p_nat : ℝ)) / (1 - r)) * A ^ (1 / (p_nat : ℝ)) by ring,
      mul_pow, ← Real.rpow_natCast (A ^ (1 / (p_nat : ℝ))) p_nat,
      ← Real.rpow_mul hA, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hcast : (p_nat : ℝ) = (2 * m : ℝ) := by simp [p_nat]
  refine ⟨Y, hY_meas, hY_mod, hsup_bound.1, ?_⟩
  simpa only [p_nat, p0, r, hcast] using hsup_bound.2

/-- **2D Dyadic Chaining Theorem on $[0, 1]^2$**: given a measurable real process $X$ on
$[0, 1]^2$ satisfying $\mathbb{E}[|X(p) - X(q)|^{2m}] \le A (|p_1 - q_1| + |p_2 - q_2|)^q$ with
$m \ge 1$ and $q > 2$, there exists a universal constant $C_{m, q} > 0$ (independent of
$(\Omega, \mu, X, A)$) and a measurable continuous modification
$Y : \Omega \to C([0, 1]^2, \mathbb{R})$ such that:
1. $Y(\cdot)(p) =^{\mathrm{a.e.}} X(p)$ for every $p \in [0, 1]^2$, and
2. $\mathbb{E}[\|Y - Y(0, 0)\|_\infty^{2m}] \le C_{m, q} A$. -/
theorem exists_continuous_modification_unitSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    {X : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p))
    (hX_lp : ∀ p, MemLp (X p) (2 * m : ℕ) μ)
    (hX_inc : ∀ p₁ p₂, ∫ om, (X p₁ om - X p₂ om) ^ (2 * m) ∂μ ≤
      A * (|p₁.1.val - p₂.1.val| + |p₁.2.val - p₂.2.val|) ^ q) :
    ∃ Y : Ω → C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ),
      Measurable Y ∧
      (∀ p, (fun om ↦ Y om p) =ᵐ[μ] X p) ∧
      ∫ om, ‖Y om - ContinuousMap.const _ (Y om (⟨0, le_rfl, zero_le_one⟩,
          ⟨0, le_rfl, zero_le_one⟩))‖ ^ (2 * m) ∂μ ≤
        (2 * (4 : ℝ) ^ (1 / (2 * m : ℝ)) / (1 - (2 : ℝ) ^ (-((q - 2) / (2 * m : ℝ))))) ^ (2 * m) *
          A := by
  obtain ⟨Y, hYm, hYmod, _, hbd⟩ :=
    exists_continuous_modification_unitSquare_integrable hm hq hA hX_meas hX_lp hX_inc
  exact ⟨Y, hYm, hYmod, hbd⟩

end DyadicChaining2D

end ProbabilityTheory
