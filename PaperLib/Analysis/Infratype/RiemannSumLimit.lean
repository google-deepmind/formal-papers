module

public import PaperLib.Analysis.Infratype.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Data.Finset.Sort

/-!
# Sharp Kadets–Shevchenko Selection and Riemann Sum Limit Sets

This module establishes the sharp Kadets--Shevchenko convex-hull selection inequality in real
seminormed spaces of nontrivial Pisier infratype, defines tagged partitions and sequential Riemann
sum limit sets on `[0, 1]`, and provides refinement and finite-set partition constructors.

1. **Sharp Kadets--Shevchenko selection (`PaperLib.RiemannSum.exists_mem_sum_sub_le_sharp`)**:
   given bounded subsets `A i` of a real seminormed space of Pisier infratype `p > 1` with
   constant `C` and points `b i ∈ convexHull ℝ (A i)`, there exist representatives `a i ∈ A i` with
   `‖∑ i, (a i - b i)‖ ≤ (C / (2 ^ (1 - 1 / p) - 1)) * (∑ i, Metric.diam (A i) ^ p) ^ (1 / p)`.
2. **Tagged partitions and Riemann sum limit sets (`PaperLib.RiemannSum.TaggedPartition`,
   `PaperLib.RiemannSum.TaggedPartition.mesh`, `PaperLib.RiemannSum.eval`,
   `PaperLib.RiemannSum.limitSet`)**: tagged partitions of `[0, 1]`, Riemann sums, closure and
   norm bounds on `limitSet f`.
3. **Finite-set partition constructor and partition refinement
   (`PaperLib.RiemannSum.TaggedPartition.ofFinset`,
   `PaperLib.RiemannSum.TaggedPartition.subBlock`)**: constructing a tagged partition from an
   arbitrary finite set containing `0` and `1` and decomposing sums over common refinements.

## Main declarations

- `PaperLib.RiemannSum.exists_mem_sum_sub_le_sharp`.
- `PaperLib.RiemannSum.TaggedPartition`, `PaperLib.RiemannSum.TaggedPartition.mesh`,
  `PaperLib.RiemannSum.TaggedPartition.mesh_pos`, `PaperLib.RiemannSum.eval`,
  `PaperLib.RiemannSum.limitSet`, `PaperLib.RiemannSum.isClosed_limitSet`,
  `PaperLib.RiemannSum.norm_le_of_mem_limitSet`.
- `PaperLib.RiemannSum.TaggedPartition.ofFinset`, `PaperLib.RiemannSum.TaggedPartition.subBlock`,
  `PaperLib.RiemannSum.TaggedPartition.sum_subBlock_eq`,
  `PaperLib.RiemannSum.TaggedPartition.sum_subBlock_length`,
  `PaperLib.RiemannSum.TaggedPartition.mesh_le_of_sub`.

## References

* Denys Slobodianiuk, *The set of limits of Riemann integral sums of a multifunction and Banach
  space geometry*, arXiv:2308.03178 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace PaperLib.RiemannSum

open PaperLib Infratype

/-! ### Sharp Kadets--Shevchenko selection -/

section SharpSelection

private lemma exists_fin_convex_combination {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {b : E} (hb : b ∈ convexHull ℝ s) :
    ∃ (m : ℕ) (_ : 0 < m) (w : Fin m → ℝ) (x : Fin m → E),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, x j ∈ s) ∧ ∑ j, w j • x j = b := by
  obtain ⟨ι, hι, w₀, x₀, hw₀, hw₁, hx₀, hbx⟩ :=
    (mem_convexHull_iff_exists_fintype (R := ℝ)).1 hb
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hzero : (∑ j : ι, w₀ j) = 0 := by simp
    linarith
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, Fintype.card_pos, fun j ↦ w₀ (e.symm j), fun j ↦ x₀ (e.symm j),
    fun j ↦ hw₀ (e.symm j), ?_, fun j ↦ hx₀ (e.symm j), ?_⟩
  · rw [e.symm.sum_comp w₀, hw₁]
  · rw [e.symm.sum_comp (fun i ↦ w₀ i • x₀ i), hbx]

private def dyadicAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (m : ℕ)
    (u : Fin (2 ^ m) → E) : E :=
  ((2 : ℝ) ^ m)⁻¹ • ∑ r, u r

private lemma dyadicAvg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : Fin (2 ^ 0) → E) :
    dyadicAvg 0 u = u 0 := by
  simp [dyadicAvg]

private def pairEquiv (m : ℕ) : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring : 2 ^ m * 2 = 2 ^ (m + 1))).toEquiv

private lemma dyadic_halving_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p C : ℝ} (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (F : Fin n → Set E) (d : Fin n → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hF_diam : ∀ i, ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ d i)
    (m : ℕ) (u : Fin n → Fin (2 ^ (m + 1)) → E) (hu : ∀ i r, u i r ∈ F i) :
    ∃ v : Fin n → Fin (2 ^ m) → E, (∀ i s, v i s ∈ F i) ∧
      ‖∑ i : Fin n, (dyadicAvg m (v i) - dyadicAvg (m + 1) (u i))‖ ≤
        (C / 2) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  set c : ℝ := ((2 : ℝ) ^ (m + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  let e := pairEquiv m
  let z : Fin n × Fin (2 ^ m) → E :=
    fun q ↦ c • (u q.1 (e (q.2, 0)) - u q.1 (e (q.2, 1)))
  have hz_norm (q : Fin n × Fin (2 ^ m)) : ‖z q‖ ≤ c * d q.1 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact mul_le_mul_of_nonneg_left
      (hF_diam q.1 _ (hu q.1 _) _ (hu q.1 _)) hc_pos.le
  obtain ⟨α, hα⟩ := h.exists_units_norm_sum_le hp₀ z
  let v : Fin n → Fin (2 ^ m) → E :=
    fun i s ↦ if α (i, s) = 1 then u i (e (s, 0)) else u i (e (s, 1))
  refine ⟨v, fun i s ↦ ?_, ?_⟩
  · dsimp [v]; split_ifs <;> exact hu i _
  · have hc_two : ((2 : ℝ) ^ m)⁻¹ = c + c := by
      dsimp [c]; rw [pow_succ]; ring
    have hterm (i : Fin n) (s : Fin (2 ^ m)) :
        ((2 : ℝ) ^ m)⁻¹ • v i s - c • (u i (e (s, 0)) + u i (e (s, 1))) =
          α (i, s) • z (i, s) := by
      simp only [v, z, hc_two]
      rcases Int.units_eq_one_or (α (i, s)) with hs | hs
      · rw [hs, ite_eq_left rfl, one_smul, add_smul, smul_add, smul_sub]; abel
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        have hneg : (-1 : ℤˣ) • (c • (u i (e (s, 0)) - u i (e (s, 1)))) =
            -(c • (u i (e (s, 0)) - u i (e (s, 1)))) := by simp
        rw [hs, ite_eq_right hne, hneg, add_smul, smul_add, smul_sub]; abel
    have hdiff_eq : ∑ i : Fin n, (dyadicAvg m (v i) - dyadicAvg (m + 1) (u i)) =
        ∑ q : Fin n × Fin (2 ^ m), α q • z q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_sum : dyadicAvg m (v i) = ∑ s : Fin (2 ^ m), ((2 : ℝ) ^ m)⁻¹ • v i s := by
        rw [dyadicAvg, Finset.smul_sum]
      have hu_sum : dyadicAvg (m + 1) (u i) =
          ∑ s : Fin (2 ^ m), c • (u i (e (s, 0)) + u i (e (s, 1))) := by
        rw [dyadicAvg, ← e.sum_comp, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Finset.smul_sum, c]
      rw [hv_sum, hu_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hterm i s
    have hsum_z : (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p) ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
      have hsum_d_nn : 0 ≤ ∑ i : Fin n, d i ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd_nn i) _
      have hle : ∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p ≤
          ((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p := by
        calc ∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p
            ≤ ∑ q : Fin n × Fin (2 ^ m), (c * d q.1) ^ p :=
              Finset.sum_le_sum fun q _ ↦
                Real.rpow_le_rpow (norm_nonneg _) (hz_norm q) hp₀.le
          _ = ((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p := by
              rw [Fintype.sum_prod_type]
              simp_rw [Real.mul_rpow hc_pos.le (hd_nn _), Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
                ← Finset.mul_sum]
      have hfactor : ((2 : ℝ) ^ m * c ^ p) ^ (1 / p) =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m := by
        have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
        rw [Real.mul_rpow h2m_nn (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
          mul_one_div_cancel hp₀.ne', Real.rpow_one]
        have hc_split : c = (1 / 2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          dsimp [c]; rw [pow_succ]; ring
        rw [hc_split]
        have hpow : ((2 : ℝ) ^ m) ^ (1 / p) * ((2 : ℝ) ^ m)⁻¹ =
            ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - 1 / p))) m, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        linarith [hpow]
      calc (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p)
          ≤ (((2 : ℝ) ^ m * c ^ p) * ∑ i : Fin n, d i ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hle (one_div_nonneg.2 hp₀.le)
        _ = ((2 : ℝ) ^ m * c ^ p) ^ (1 / p) * (∑ i : Fin n, d i ^ p) ^ (1 / p) :=
            Real.mul_rpow (by positivity) hsum_d_nn
        _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
            rw [hfactor]
    rw [hdiff_eq]
    calc ‖∑ q : Fin n × Fin (2 ^ m), α q • z q‖
        ≤ C * (∑ q : Fin n × Fin (2 ^ m), ‖z q‖ ^ p) ^ (1 / p) := hα
      _ ≤ C * (((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m) *
            (∑ i : Fin n, d i ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hsum_z h.pos.le
      _ = (C / 2) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ m * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by ring

private lemma exists_mem_norm_sum_sub_dyadicAvg_le_sharp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p C : ℝ} (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (F : Fin n → Set E) (d : Fin n → ℝ) (hd_nn : ∀ i, 0 ≤ d i)
    (hF_diam : ∀ i, ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ d i)
    (M : ℕ) (u : Fin n → Fin (2 ^ M) → E) (hu : ∀ i r, u i r ∈ F i) :
    ∃ a : Fin n → E, (∀ i, a i ∈ F i) ∧
      ‖∑ i : Fin n, (a i - dyadicAvg M (u i))‖ ≤
        (C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * (∑ i : Fin n, d i ^ p) ^ (1 / p) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 - 1 / p))
  set D : ℝ := (∑ i : Fin n, d i ^ p) ^ (1 / p)
  have hD_nn : 0 ≤ D :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd_nn i) _) _
  have htelescope : ∀ (k : ℕ) (uk : Fin n → Fin (2 ^ k) → E), (∀ i r, uk i r ∈ F i) →
      ∃ a : Fin n → E, (∀ i, a i ∈ F i) ∧
        ‖∑ i : Fin n, (a i - dyadicAvg k (uk i))‖ ≤
          (C / 2) * (∑ m ∈ Finset.range k, q ^ m) * D := by
    intro k
    induction k with
    | zero =>
      intro uk huk
      refine ⟨fun i ↦ uk i 0, fun i ↦ huk i 0, ?_⟩
      simp [dyadicAvg_zero]
    | succ k ih =>
      intro uk huk
      obtain ⟨v, hv_mem, hv_bound⟩ := dyadic_halving_step hp h F d hd_nn hF_diam k uk huk
      obtain ⟨a, ha_mem, ha_bound⟩ := ih v hv_mem
      refine ⟨a, ha_mem, ?_⟩
      have hsplit : ∑ i : Fin n, (a i - dyadicAvg (k + 1) (uk i)) =
          (∑ i : Fin n, (a i - dyadicAvg k (v i))) +
            ∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (sub_add_sub_cancel _ _ _).symm
      rw [hsplit, Finset.sum_range_succ]
      calc ‖(∑ i : Fin n, (a i - dyadicAvg k (v i))) +
              ∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i))‖
          ≤ ‖∑ i : Fin n, (a i - dyadicAvg k (v i))‖ +
              ‖∑ i : Fin n, (dyadicAvg k (v i) - dyadicAvg (k + 1) (uk i))‖ := norm_add_le _ _
        _ ≤ (C / 2) * (∑ m ∈ Finset.range k, q ^ m) * D + (C / 2) * q ^ k * D :=
            add_le_add ha_bound hv_bound
        _ = (C / 2) * ((∑ m ∈ Finset.range k, q ^ m) + q ^ k) * D := by ring
  obtain ⟨a, ha_mem, ha_bound⟩ := htelescope M u hu
  refine ⟨a, ha_mem, ha_bound.trans ?_⟩
  set s : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hs_gt_one : 1 < s :=
    Real.one_lt_rpow one_lt_two (sub_pos.2 ((div_lt_one hp₀).2 hp))
  have hs_le_two : s ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [one_div_nonneg.2 hp₀.le])).trans_eq
      (Real.rpow_one 2)
  have hsq : s * q = 1 := by
    dsimp [s, q]
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt_one : q < 1 := by
    nlinarith
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ 1 / (1 - q) := by
    have hmul : (1 - q) * ∑ m ∈ Finset.range M, q ^ m ≤ 1 := by
      have hid : (1 - q) * ∑ m ∈ Finset.range M, q ^ m = 1 - q ^ M := by
        simpa [mul_comm] using geom_sum_mul_neg q M
      linarith [pow_nonneg hq_nn M]
    exact (le_div_iff₀' (sub_pos.2 hq_lt_one)).2 hmul
  have hconst : (C / 2) * (1 / (1 - q)) ≤ C / (s - 1) := by
    have h1mq_pos : 0 < 1 - q := sub_pos.2 hq_lt_one
    have hs1_pos : 0 < s - 1 := sub_pos.2 hs_gt_one
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hs1_pos]
    have hs_eq : s - 1 = s * (1 - q) := by nlinarith [hsq]
    rw [hs_eq]
    calc C * (s * (1 - q))
        ≤ C * (2 * (1 - q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le_two h1mq_pos.le) h.pos.le
      _ = C * (2 * (1 - q)) := rfl
  calc (C / 2) * (∑ m ∈ Finset.range M, q ^ m) * D
      ≤ (C / 2) * (1 / (1 - q)) * D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom (by linarith [h.pos])) hD_nn
    _ ≤ (C / (s - 1)) * D := mul_le_mul_of_nonneg_right hconst hD_nn

private lemma exists_dyadic_convex_approx {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (x : Fin m → E) (M : ℕ) :
    ∃ u : Fin (2 ^ M) → E, (∀ r, u r ∈ Set.range x) ∧
      ‖dyadicAvg M u - ∑ j, w j • x j‖ ≤
        ((m : ℝ) * ∑ j, ‖x j‖) * ((2 : ℝ) ^ M)⁻¹ := by
  classical
  let j₀ : Fin m := ⟨0, hm⟩
  let k : Fin m → ℕ := fun j ↦ ⌊(2 : ℝ) ^ M * w j⌋₊
  have hk_le (j : Fin m) : (k j : ℝ) ≤ (2 : ℝ) ^ M * w j :=
    Nat.floor_le (mul_nonneg (by positivity) (hw₀ j))
  have hk_gt (j : Fin m) : (2 : ℝ) ^ M * w j - (k j : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ M * w j)]
  set K : ℕ := ∑ j, k j
  have hK_le : K ≤ 2 ^ M := by
    rw [← Nat.cast_le (α := ℝ)]
    calc (K : ℝ) = ∑ j, (k j : ℝ) := by simp [K]
      _ ≤ ∑ j, (2 : ℝ) ^ M * w j := Finset.sum_le_sum fun j _ ↦ hk_le j
      _ = (2 : ℝ) ^ M * ∑ j, w j := (Finset.mul_sum _ _ _).symm
      _ = ((2 ^ M : ℕ) : ℝ) := by simp [hw₁]
  let c : Fin m → ℕ := fun j ↦ if j = j₀ then k j + (2 ^ M - K) else k j
  have hc_sum : ∑ j, c j = 2 ^ M := by
    have hc_add (j : Fin m) : c j = k j + (if j = j₀ then 2 ^ M - K else 0) := by
      dsimp [c]; split_ifs <;> omega
    calc ∑ j, c j
        = ∑ j, (k j + (if j = j₀ then 2 ^ M - K else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hc_add j
      _ = K + (2 ^ M - K) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr (fun h ↦ by simp at h)]
      _ = 2 ^ M := Nat.add_sub_of_le hK_le
  have hc_err (j : Fin m) : |(c j : ℝ) - (2 : ℝ) ^ M * w j| ≤ (m : ℝ) := by
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    by_cases hj : j = j₀
    · subst hj
      simp only [c, ite_true, Nat.cast_add, Nat.cast_sub hK_le, Nat.cast_pow, Nat.cast_ofNat]
      let δ : Fin m → ℝ := fun l ↦ (2 : ℝ) ^ M * w l - (k l : ℝ)
      have hδ_nn (l : Fin m) : 0 ≤ δ l := sub_nonneg.2 (hk_le l)
      have hδ_sum : ∑ l, δ l = (2 : ℝ) ^ M - (K : ℝ) := by
        simp [δ, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁, K]
      have hval : (k j₀ : ℝ) + ((2 : ℝ) ^ M - (K : ℝ)) - (2 : ℝ) ^ M * w j₀ =
          (∑ l, δ l) - δ j₀ := by rw [hδ_sum]; dsimp [δ]; ring
      have hlow : 0 ≤ (∑ l, δ l) - δ j₀ :=
        sub_nonneg.2 (Finset.single_le_sum (fun l _ ↦ hδ_nn l) (Finset.mem_univ j₀))
      have hup : (∑ l, δ l) - δ j₀ ≤ (m : ℝ) := by
        have hsum_le : ∑ l, δ l ≤ (m : ℝ) := by
          calc ∑ l : Fin m, δ l
              ≤ ∑ _l : Fin m, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ hk_gt l
            _ = (m : ℝ) := by simp
        linarith [hδ_nn j₀]
      rwa [hval, abs_of_nonneg hlow]
    · simp only [c, ite_eq_right hj]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hk_le j))]
      exact (hk_gt j).trans hm_one
  have hcard : Fintype.card (Σ j : Fin m, Fin (c j)) = 2 ^ M := by
    simp [Fintype.card_sigma, hc_sum]
  let e : (Σ j : Fin m, Fin (c j)) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq hcard
  let u : Fin (2 ^ M) → E := fun r ↦ x (e.symm r).1
  refine ⟨u, fun r ↦ ⟨(e.symm r).1, rfl⟩, ?_⟩
  have hu_sum : ∑ r : Fin (2 ^ M), u r = ∑ j : Fin m, c j • x j := by
    rw [← e.sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u]
  have havg_eq : dyadicAvg M u - ∑ j, w j • x j =
      ∑ j, (((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j) := by
    rw [dyadicAvg, hu_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ (c j) (x j), smul_smul, mul_comm, sub_smul]
  rw [havg_eq]
  calc ‖∑ j, (((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j)‖
      ≤ ∑ j, ‖((c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j) • x j‖ := norm_sum_le _ _
    _ = ∑ j, |(c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j| * ‖x j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, ((m : ℝ) * ((2 : ℝ) ^ M)⁻¹) * ‖x j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hinv_pos : 0 < ((2 : ℝ) ^ M)⁻¹ := by positivity
        have hid : (c j : ℝ) * ((2 : ℝ) ^ M)⁻¹ - w j =
            ((c j : ℝ) - (2 : ℝ) ^ M * w j) * ((2 : ℝ) ^ M)⁻¹ := by field_simp
        rw [hid, abs_mul, abs_of_pos hinv_pos]
        exact mul_le_mul_of_nonneg_right (hc_err j) hinv_pos.le
    _ = ((m : ℝ) * ∑ j, ‖x j‖) * ((2 : ℝ) ^ M)⁻¹ := by rw [← Finset.mul_sum]; ring

private lemma exists_gt_of_infinite_nat_set {s : Set ℕ} [Infinite s] (N : ℕ) :
    ∃ k ∈ s, N < k := by
  by_contra hle
  push Not at hle
  let f : s → Fin (N + 1) := fun x ↦ ⟨x.val, Nat.lt_succ_of_le (hle x.val x.property)⟩
  have hf : Function.Injective f := fun _ _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)
  exact not_injective_infinite_finite f hf

/-- **Sharp Kadets--Shevchenko convex-hull selection theorem.** If `E` is a real seminormed space
satisfying `PaperLib.Infratype.HasInfratypeWith E p C` with `1 < p`, `A : Fin n → Set E` is a finite
family of bounded subsets, and `b i ∈ convexHull ℝ (A i)` for every `i`, then there exist points
`a i ∈ A i` such that
`‖∑ i, (a i - b i)‖ ≤ (C / (2 ^ (1 - 1 / p) - 1)) * (∑ i, Metric.diam (A i) ^ p) ^ (1 / p)`. -/
theorem exists_mem_sum_sub_le_sharp
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 1 < p) (h : HasInfratypeWith E p C) {n : ℕ}
    (A : Fin n → Set E) (hA : ∀ i, Bornology.IsBounded (A i))
    (b : Fin n → E) (hb : ∀ i, b i ∈ convexHull ℝ (A i)) :
    ∃ a : Fin n → E, (∀ i, a i ∈ A i) ∧
      ‖∑ i : Fin n, (a i - b i)‖ ≤
        (C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) *
          (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, Finset.sum_empty,
      Real.zero_rpow (one_div_ne_zero hp₀.ne'), mul_zero]
  · have hconv := fun i ↦ exists_fin_convex_combination (hb i)
    choose m hm w x hw₀ hw₁ hx hbx using hconv
    set R : ℝ :=
      (C / ((2 : ℝ) ^ (1 - 1 / p) - 1)) * (∑ i : Fin n, Metric.diam (A i) ^ p) ^ (1 / p)
    let F : Fin n → Set E := fun i ↦ Set.range (x i)
    have hF_diam (i : Fin n) : ∀ y₁ ∈ F i, ∀ y₂ ∈ F i, ‖y₁ - y₂‖ ≤ Metric.diam (A i) := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (hA i) (hx i j₁) (hx i j₂)
    set S_tot : ℝ := ∑ i : Fin n, (m i : ℝ) * ∑ j : Fin (m i), ‖x i j‖
    have happrox (η : ℝ) (hη : 0 < η) :
        ∃ idx : ∀ i : Fin n, Fin (m i),
          ‖∑ i : Fin n, (x i (idx i) - b i)‖ ≤ R + η := by
      obtain ⟨M, hM⟩ := exists_nat_gt (S_tot / η)
      have hM_pow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have hS_lt : S_tot * ((2 : ℝ) ^ M)⁻¹ ≤ η := by
        have hlt : S_tot / η < (2 : ℝ) ^ M := hM.trans hM_pow
        have hmul : S_tot < (2 : ℝ) ^ M * η := (div_lt_iff₀ hη).1 hlt
        have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
        calc S_tot * ((2 : ℝ) ^ M)⁻¹
            ≤ ((2 : ℝ) ^ M * η) * ((2 : ℝ) ^ M)⁻¹ :=
              mul_le_mul_of_nonneg_right hmul.le hinv_pos.le
          _ = η := by field_simp
      have hdyad := fun i ↦ exists_dyadic_convex_approx (hm i) (hw₀ i) (hw₁ i) (x i) M
      choose u hu_mem hu_err using hdyad
      obtain ⟨a₀, ha₀_mem, ha₀_bound⟩ := exists_mem_norm_sum_sub_dyadicAvg_le_sharp hp h F
        (fun i ↦ Metric.diam (A i)) (fun _ ↦ Metric.diam_nonneg) hF_diam M u hu_mem
      choose idx hidx using ha₀_mem
      refine ⟨idx, ?_⟩
      have hsplit : ∑ i : Fin n, (x i (idx i) - b i) =
          (∑ i : Fin n, (a₀ i - dyadicAvg M (u i))) +
            ∑ i : Fin n, (dyadicAvg M (u i) - b i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hidx i, sub_add_sub_cancel]
      have herr_sum : ‖∑ i : Fin n, (dyadicAvg M (u i) - b i)‖ ≤ η := by
        calc ‖∑ i : Fin n, (dyadicAvg M (u i) - b i)‖
            ≤ ∑ i : Fin n, ‖dyadicAvg M (u i) - b i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, ((m i : ℝ) * ∑ j : Fin (m i), ‖x i j‖) * ((2 : ℝ) ^ M)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ by simpa [hbx i] using hu_err i
          _ = S_tot * ((2 : ℝ) ^ M)⁻¹ := (Finset.sum_mul _ _ _).symm
          _ ≤ η := hS_lt
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add ha₀_bound herr_sum)
    have hseq (k : ℕ) : ∃ idx : ∀ i : Fin n, Fin (m i),
        ‖∑ i : Fin n, (x i (idx i) - b i)‖ ≤ R + 1 / ((k : ℝ) + 1) :=
      happrox (1 / ((k : ℝ) + 1)) (by positivity)
    choose sel hsel using hseq
    obtain ⟨idx_star, hinf⟩ := Finite.exists_infinite_fiber sel
    refine ⟨fun i ↦ x i (idx_star i), fun i ↦ hx i (idx_star i), ?_⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨k, hk_mem, hk_gt⟩ := @exists_gt_of_infinite_nat_set (sel ⁻¹' {idx_star}) hinf N
    have hsel_k : sel k = idx_star := by simpa using hk_mem
    have hN_lt : 1 / δ < (k : ℝ) + 1 := by
      have hk_real : (N : ℝ) < (k : ℝ) := Nat.cast_lt.2 hk_gt
      linarith
    have hinv_lt : 1 / ((k : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity)).2 (by nlinarith [(div_lt_iff₀ hδ).1 hN_lt])
    have hk_bound := hsel k
    rw [hsel_k] at hk_bound
    linarith

end SharpSelection

/-! ### Tagged partitions and Riemann sum limit sets -/

section TaggedPartitionAndLimitSet

/-- A tagged partition of the unit interval `[0, 1]`, consisting of `size ≥ 1` subintervals with
strictly increasing endpoints `0 = pts 0 < ... < pts size = 1` and sample tags
`tag i ∈ [pts i, pts (i + 1)]`. -/
structure TaggedPartition where
  /-- Number of subintervals in the partition. -/
  size : ℕ
  /-- The partition has at least one subinterval. -/
  size_pos : 0 < size
  /-- Strictly increasing endpoints from `0` to `1`. -/
  pts : Fin (size + 1) → ℝ
  /-- Left endpoint equals `0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint equals `1`. -/
  pts_last : pts (Fin.last size) = 1
  /-- Endpoints are strictly increasing. -/
  strictMono : StrictMono pts
  /-- Sample point inside each subinterval. -/
  tag : Fin size → ℝ
  /-- Each sample point lies in its closed subinterval. -/
  tag_mem : ∀ i : Fin size, tag i ∈ Set.Icc (pts i.castSucc) (pts i.succ)

namespace TaggedPartition

/-- Each subinterval of a tagged partition has strictly positive length. -/
theorem sub_pos (P : TaggedPartition) (i : Fin P.size) :
    0 < P.pts i.succ - P.pts i.castSucc :=
  sub_pos_of_lt (P.strictMono (Fin.castSucc_lt_succ (i := i)))

/-- Every endpoint of a tagged partition lies in `[0, 1]`. -/
theorem pts_mem_Icc (P : TaggedPartition) (j : Fin (P.size + 1)) :
    P.pts j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.pts_zero ▸ P.strictMono.monotone (Fin.zero_le j),
   P.pts_last ▸ P.strictMono.monotone (Fin.le_last j)⟩

/-- Every tag of a tagged partition lies in `[0, 1]`. -/
theorem tag_mem_Icc (P : TaggedPartition) (i : Fin P.size) :
    P.tag i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(P.pts_mem_Icc i.castSucc).1.trans (P.tag_mem i).1,
   (P.tag_mem i).2.trans (P.pts_mem_Icc i.succ).2⟩

private lemma fin_sum_univ_sub :
    ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_univ_sub (fun i : Fin (n + 1) ↦ g i.castSucc)
    change (∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc)) +
      (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) = g (Fin.last (n + 1)) - g 0
    have hsucc : ∀ i : Fin n, g i.succ.castSucc = g i.castSucc.succ := fun _ ↦ rfl
    simp_rw [hsucc] at ih ⊢
    rw [ih, Fin.castSucc_zero]
    ring

/-- The subinterval lengths of a tagged partition sum to `1`. -/
theorem sum_sub_eq_one (P : TaggedPartition) :
    ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) = 1 := by
  rw [fin_sum_univ_sub P.pts, P.pts_last, P.pts_zero, sub_zero]

/-- The mesh (maximum subinterval length) of a tagged partition `P` of `[0, 1]`. -/
def mesh (P : TaggedPartition) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.size_pos⟩, Finset.mem_univ _⟩
    (fun i : Fin P.size ↦ P.pts i.succ - P.pts i.castSucc)

/-- Definitional expansion of `PaperLib.RiemannSum.TaggedPartition.mesh`. -/
theorem mesh_def (P : TaggedPartition) :
    P.mesh = Finset.univ.sup' ⟨⟨0, P.size_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin P.size ↦ P.pts i.succ - P.pts i.castSucc) := by
  rw [mesh]

/-- Every subinterval length is bounded above by the mesh. -/
theorem sub_le_mesh (P : TaggedPartition) (i : Fin P.size) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh :=
  Finset.le_sup' (fun j : Fin P.size ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i)

/-- The mesh of every tagged partition of `[0, 1]` is strictly positive. -/
theorem mesh_pos (P : TaggedPartition) : 0 < P.mesh :=
  (P.sub_pos ⟨0, P.size_pos⟩).trans_le (P.sub_le_mesh ⟨0, P.size_pos⟩)

/-- Upper bound characterization for `TaggedPartition.mesh`. -/
theorem mesh_lt_iff {P : TaggedPartition} {r : ℝ} :
    P.mesh < r ↔ ∀ i : Fin P.size, P.pts i.succ - P.pts i.castSucc < r := by
  refine ⟨fun h i ↦ (P.sub_le_mesh i).trans_lt h, fun h ↦ ?_⟩
  rw [mesh_def]
  exact (Finset.sup'_lt_iff ⟨⟨0, P.size_pos⟩, Finset.mem_univ _⟩).2 fun i _ ↦ h i

end TaggedPartition

/-- The Riemann integral sum of `f : ℝ → E` over a tagged partition `P` of `[0, 1]`. -/
def eval {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℝ → E) (P : TaggedPartition) : E :=
  ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • f (P.tag i)

/-- Definitional expansion of `PaperLib.RiemannSum.eval`. -/
theorem eval_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℝ → E) (P : TaggedPartition) :
    eval f P = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • f (P.tag i) := by
  rw [eval]

/-- Uniform norm bound on Riemann sums of a function bounded by `M` on `[0, 1]`. -/
theorem norm_eval_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) (P : TaggedPartition) :
    ‖eval f P‖ ≤ M := by
  rw [eval_def]
  calc ‖∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • f (P.tag i)‖
      ≤ ∑ i : Fin P.size, ‖(P.pts i.succ - P.pts i.castSucc) • f (P.tag i)‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * ‖f (P.tag i)‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (P.sub_pos i).le]
    _ ≤ ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hM (P.tag i) (P.tag_mem_Icc i)) (P.sub_pos i).le
    _ = (∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc)) * M :=
        (Finset.sum_mul _ _ _).symm
    _ = M := by rw [P.sum_sub_eq_one, one_mul]

/-- The set `I(f)` of all sequential limits of Riemann sums of `f : ℝ → E` along tagged
partitions of `[0, 1]` whose mesh tends to `0`. -/
def limitSet {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (f : ℝ → E) : Set E :=
  {x : E | ∃ P : ℕ → TaggedPartition,
    Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ eval f (P k)) atTop (𝓝 x)}

/-- Definitional expansion of `PaperLib.RiemannSum.limitSet`. -/
theorem limitSet_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (f : ℝ → E) :
    limitSet f = {x : E | ∃ P : ℕ → TaggedPartition,
      Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eval f (P k)) atTop (𝓝 x)} := by
  rw [limitSet]

/-- Membership characterization for `PaperLib.RiemannSum.limitSet`. -/
@[grind =]
theorem mem_limitSet_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {f : ℝ → E} {x : E} :
    x ∈ limitSet f ↔ ∃ P : ℕ → TaggedPartition,
      Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eval f (P k)) atTop (𝓝 x) :=
  Iff.rfl

/-- Epsilon-partition characterization of `PaperLib.RiemannSum.limitSet` in a real
seminormed space. -/
theorem mem_limitSet_iff_forall_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : E} :
    x ∈ limitSet f ↔ ∀ ε > 0, ∃ P : TaggedPartition, P.mesh < ε ∧ ‖eval f P - x‖ < ε := by
  constructor
  · rintro ⟨P, hmesh, heval⟩ ε hε
    have h₁ : ∀ᶠ k in atTop, (P k).mesh < ε :=
      (Metric.tendsto_nhds.1 hmesh ε hε).mono fun k hk ↦ by
        simpa [Real.dist_eq, abs_of_pos (P k).mesh_pos] using hk
    have h₂ : ∀ᶠ k in atTop, ‖eval f (P k) - x‖ < ε :=
      (Metric.tendsto_nhds.1 heval ε hε).mono fun k hk ↦ by
        simpa [dist_eq_norm] using hk
    obtain ⟨k, hk₁, hk₂⟩ := (h₁.and h₂).exists
    exact ⟨P k, hk₁, hk₂⟩
  · intro h
    have hseq : ∀ k : ℕ, ∃ P : TaggedPartition,
        P.mesh < 1 / ((k : ℝ) + 1) ∧ ‖eval f P - x‖ < 1 / ((k : ℝ) + 1) :=
      fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
    choose P hP_mesh hP_eval using hseq
    refine ⟨P, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      rw [Real.dist_eq, sub_zero, abs_of_pos (P k).mesh_pos]
      exact (hP_mesh k).trans (hdiv.trans_lt hN)
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      rw [dist_eq_norm]
      exact (hP_eval k).trans (hdiv.trans_lt hN)

/-- The Riemann sum limit set `limitSet f` is closed in `E`. -/
theorem isClosed_limitSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : IsClosed (limitSet f) := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ mem_limitSet_iff_forall_pos.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hx (ε / 2) hε2).exists
  obtain ⟨P, hP_mesh, hP_eval⟩ := mem_limitSet_iff_forall_pos.1 (hu k) (ε / 2) hε2
  refine ⟨P, hP_mesh.trans (half_lt_self hε), ?_⟩
  rw [dist_eq_norm] at hk
  calc ‖eval f P - x‖
      = ‖(eval f P - u k) + (u k - x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖eval f P - u k‖ + ‖u k - x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hP_eval hk
    _ = ε := add_halves ε

/-- If `‖f t‖ ≤ M` for all `t ∈ [0, 1]`, then every limit of Riemann sums satisfies `‖x‖ ≤ M`. -/
theorem norm_le_of_mem_limitSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M)
    {x : E} (hx : x ∈ limitSet f) : ‖x‖ ≤ M := by
  obtain ⟨P, -, heval⟩ := mem_limitSet_iff.1 hx
  exact le_of_tendsto (heval.norm) (Filter.Eventually.of_forall fun k ↦ norm_eval_le hM (P k))

end TaggedPartitionAndLimitSet

/-! ### Finite-set partition constructor and partition refinement -/

section PartitionRefinement

namespace TaggedPartition

private lemma finset_card_ge_two {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) :
    2 ≤ S.card := by
  have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair : ({(0 : ℝ), 1} : Finset ℝ).card = 2 :=
    Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)
  exact hpair ▸ Finset.card_le_card hsub

/-- Construct a `TaggedPartition` of `[0, 1]` whose partition points are precisely the elements of
a finite set `S ⊆ [0, 1]` containing `0` and `1`, with subinterval tags given by `tagFun a b`. -/
def ofFinset (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b) :
    TaggedPartition := by
  have h2 : 2 ≤ S.card := finset_card_ge_two h0 h1
  have hn_pos : 0 < S.card - 1 := by omega
  have hcard : S.card = (S.card - 1) + 1 := by omega
  let pts := S.orderEmbOfFin hcard
  refine
    { size := S.card - 1
      size_pos := hn_pos
      pts := pts
      pts_zero := ?_
      pts_last := ?_
      strictMono := pts.strictMono
      tag := fun i ↦ tagFun (pts i.castSucc) (pts i.succ)
      tag_mem := fun i ↦
        htag _ _ (pts.strictMono (Fin.castSucc_lt_succ (i := i))) }
  · change (S.orderEmbOfFin hcard) ⟨0, Nat.succ_pos _⟩ = 0
    rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
    exact (Finset.min'_eq_iff S ⟨0, h0⟩ 0).2 ⟨h0, fun s hs ↦ (hIcc s hs).1⟩
  · have hlast : Fin.last (S.card - 1) =
        ⟨(S.card - 1) + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ := by
      ext; simp
    rw [hlast]
    change (S.orderEmbOfFin hcard)
      ⟨(S.card - 1) + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ = 1
    rw [Finset.orderEmbOfFin_last hcard (Nat.succ_pos _)]
    exact (Finset.max'_eq_iff S ⟨1, h1⟩ 1).2 ⟨h1, fun s hs ↦ (hIcc s hs).2⟩

/-- Evaluation of the tag on subinterval `i` of `TaggedPartition.ofFinset`. -/
@[simp, grind =]
theorem tag_ofFinset (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b)
    (i : Fin (ofFinset S h0 h1 hIcc tagFun htag).size) :
    (ofFinset S h0 h1 hIcc tagFun htag).tag i =
      tagFun ((ofFinset S h0 h1 hIcc tagFun htag).pts i.castSucc)
        ((ofFinset S h0 h1 hIcc tagFun htag).pts i.succ) := by
  dsimp [ofFinset]

/-- Every endpoint of `TaggedPartition.ofFinset S ...` belongs to `S`. -/
theorem pts_ofFinset_mem (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b)
    (j : Fin ((ofFinset S h0 h1 hIcc tagFun htag).size + 1)) :
    (ofFinset S h0 h1 hIcc tagFun htag).pts j ∈ S := by
  dsimp [ofFinset]
  exact Finset.orderEmbOfFin_mem S _ j

/-- Every element of `S` occurs as an endpoint of `TaggedPartition.ofFinset S ...`. -/
theorem exists_pts_ofFinset_eq (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b)
    {s : ℝ} (hs : s ∈ S) :
    ∃ j : Fin ((ofFinset S h0 h1 hIcc tagFun htag).size + 1),
      (ofFinset S h0 h1 hIcc tagFun htag).pts j = s := by
  have h2 : 2 ≤ S.card := finset_card_ge_two h0 h1
  dsimp [ofFinset]
  have hmem : s ∈ Set.range (S.orderEmbOfFin (by omega : S.card = (S.card - 1) + 1)) := by
    rw [Finset.range_orderEmbOfFin]
    exact hs
  exact hmem

/-- No element of `S` lies in the open interior of any subinterval of
`TaggedPartition.ofFinset S ...`. -/
theorem not_mem_Ioo_pts_ofFinset (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b)
    (i : Fin (ofFinset S h0 h1 hIcc tagFun htag).size) {s : ℝ} (hs : s ∈ S) :
    s ∉ Set.Ioo ((ofFinset S h0 h1 hIcc tagFun htag).pts i.castSucc)
      ((ofFinset S h0 h1 hIcc tagFun htag).pts i.succ) := by
  let P := ofFinset S h0 h1 hIcc tagFun htag
  obtain ⟨j, hj⟩ := exists_pts_ofFinset_eq S h0 h1 hIcc tagFun htag hs
  rintro ⟨hlo, hhi⟩
  change P.pts i.castSucc < s at hlo
  change s < P.pts i.succ at hhi
  rw [← hj] at hlo hhi
  have h1' : i.castSucc < j := P.strictMono.lt_iff_lt.1 hlo
  have h2' : j < i.succ := P.strictMono.lt_iff_lt.1 hhi
  change i.val < j.val at h1'
  change j.val < i.val + 1 at h2'
  omega

/-- If `a < b` belong to `S` and no element of `S` lies in `Set.Ioo a b`, then `[a, b]` is a
subinterval of `TaggedPartition.ofFinset S ...`. -/
theorem exists_of_no_Ioo_ofFinset (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hIcc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1)
    (tagFun : ℝ → ℝ → ℝ) (htag : ∀ a b, a < b → tagFun a b ∈ Set.Icc a b)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hno : ∀ s ∈ S, s ∉ Set.Ioo a b) :
    ∃ r : Fin (ofFinset S h0 h1 hIcc tagFun htag).size,
      (ofFinset S h0 h1 hIcc tagFun htag).pts r.castSucc = a ∧
      (ofFinset S h0 h1 hIcc tagFun htag).pts r.succ = b := by
  let P := ofFinset S h0 h1 hIcc tagFun htag
  obtain ⟨k₀, hk₀⟩ := exists_pts_ofFinset_eq S h0 h1 hIcc tagFun htag ha
  obtain ⟨k₁, hk₁⟩ := exists_pts_ofFinset_eq S h0 h1 hIcc tagFun htag hb
  have hk_lt : k₀ < k₁ := P.strictMono.lt_iff_lt.1 (hk₀.symm ▸ hk₁.symm ▸ hab)
  have hk₀_lt_size : k₀.val < P.size := by
    have hk₁_lt : k₁.val < P.size + 1 := k₁.isLt
    change k₀.val < k₁.val at hk_lt
    omega
  have hk_eq : k₁.val = k₀.val + 1 := by
    by_contra hne
    have hgap : k₀.val + 1 < k₁.val := by change k₀.val < k₁.val at hk_lt; omega
    let k' : Fin (P.size + 1) := ⟨k₀.val + 1, by omega⟩
    have h1' : k₀ < k' := by change k₀.val < k₀.val + 1; omega
    have h2' : k' < k₁ := by change k₀.val + 1 < k₁.val; exact hgap
    refine hno (P.pts k') (pts_ofFinset_mem S h0 h1 hIcc tagFun htag k') ⟨?_, ?_⟩
    · rw [← hk₀]; exact P.strictMono h1'
    · rw [← hk₁]; exact P.strictMono h2'
  let r : Fin P.size := ⟨k₀.val, hk₀_lt_size⟩
  refine ⟨r, ?_, ?_⟩
  · have hcast : r.castSucc = k₀ := Fin.ext rfl
    rw [hcast, hk₀]
  · have hsucc : r.succ = k₁ := Fin.ext hk_eq.symm
    rw [hsucc, hk₁]

/-- The finset of subinterval indices of `P` contained in the `j`-th subinterval
`[Q.pts j.castSucc, Q.pts j.succ]` of `Q`. -/
def subBlock (P Q : TaggedPartition) (j : Fin Q.size) : Finset (Fin P.size) := by
  classical
  exact Finset.univ.filter fun i : Fin P.size ↦
    Q.pts j.castSucc ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ Q.pts j.succ

/-- Membership characterization for `TaggedPartition.subBlock`. -/
@[simp, grind =]
theorem mem_subBlock_iff (P Q : TaggedPartition) {j : Fin Q.size} {i : Fin P.size} :
    i ∈ P.subBlock Q j ↔ Q.pts j.castSucc ≤ P.pts i.castSucc ∧ P.pts i.succ ≤ Q.pts j.succ := by
  classical
  simp [subBlock]

/-- Subblocks corresponding to distinct subintervals of `Q` are disjoint. -/
theorem subBlock_pairwiseDisjoint (P Q : TaggedPartition)
    {j₁ j₂ : Fin Q.size} (hne : j₁ ≠ j₂) :
    Disjoint (P.subBlock Q j₁) (P.subBlock Q j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_subBlock_iff] at hi₁ hi₂
  have hP := P.strictMono i.castSucc_lt_succ
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : Q.pts j₁.succ ≤ Q.pts j₂.castSucc :=
      Q.strictMono.monotone (by change j₁.val + 1 ≤ j₂.val; exact hlt)
    linarith [hi₁.2, hi₂.1]
  · have hle : Q.pts j₂.succ ≤ Q.pts j₁.castSucc :=
      Q.strictMono.monotone (by change j₂.val + 1 ≤ j₁.val; exact hlt)
    linarith [hi₂.2, hi₁.1]

private def subIdx (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (j : Fin (Q.size + 1)) : Fin (P.size + 1) :=
  Classical.choose (hPQ j)

private lemma pts_subIdx (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (j : Fin (Q.size + 1)) :
    P.pts (subIdx P Q hPQ j) = Q.pts j :=
  Classical.choose_spec (hPQ j)

private lemma subIdx_strictMono (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j) :
    StrictMono (subIdx P Q hPQ) := by
  intro j₁ j₂ hj
  rw [← P.strictMono.lt_iff_lt, pts_subIdx, pts_subIdx]
  exact Q.strictMono hj

private lemma subIdx_zero (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j) :
    subIdx P Q hPQ 0 = 0 :=
  P.strictMono.injective (by rw [pts_subIdx, Q.pts_zero, P.pts_zero])

private lemma subIdx_last (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j) :
    subIdx P Q hPQ (Fin.last Q.size) = Fin.last P.size :=
  P.strictMono.injective (by rw [pts_subIdx, Q.pts_last, P.pts_last])

private lemma subBlock_eq_filter_subIdx (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (j : Fin Q.size) :
    P.subBlock Q j = Finset.univ.filter fun i : Fin P.size ↦
      (subIdx P Q hPQ j.castSucc).val ≤ i.val ∧ i.val < (subIdx P Q hPQ j.succ).val := by
  ext i
  rw [mem_subBlock_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    ← pts_subIdx P Q hPQ j.castSucc, ← pts_subIdx P Q hPQ j.succ,
    P.strictMono.le_iff_le, P.strictMono.le_iff_le]
  rfl

/-- If every endpoint of `Q` is an endpoint of `P`, then the subblocks cover all subinterval
indices of `P`. -/
theorem biUnion_subBlock (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j) :
    Finset.univ.biUnion (P.subBlock Q) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  let m : Finset (Fin (Q.size + 1)) :=
    Finset.univ.filter fun k ↦ (subIdx P Q hPQ k).val ≤ i.val
  have hm0 : (0 : Fin (Q.size + 1)) ∈ m := by
    simp only [m, Finset.mem_filter, Finset.mem_univ, true_and, subIdx_zero]
    exact Nat.zero_le _
  let k₀ := m.max' ⟨0, hm0⟩
  have hk₀_mem : k₀ ∈ m := Finset.max'_mem m ⟨0, hm0⟩
  have hk₀_le : (subIdx P Q hPQ k₀).val ≤ i.val := (Finset.mem_filter.1 hk₀_mem).2
  have hk₀_lt : k₀.val < Q.size := by
    by_contra hge
    have hk₀_isLt : k₀.val < Q.size + 1 := k₀.isLt
    have hlast : k₀ = Fin.last Q.size := by ext; simp [Fin.val_last]; omega
    rw [hlast, subIdx_last, Fin.val_last] at hk₀_le
    have : i.val < P.size := i.isLt
    omega
  let j : Fin Q.size := ⟨k₀.val, hk₀_lt⟩
  have hj_eq : j.castSucc = k₀ := by ext; rfl
  refine ⟨j, ?_⟩
  rw [subBlock_eq_filter_subIdx P Q hPQ, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    hj_eq]
  refine ⟨hk₀_le, ?_⟩
  by_contra hnot
  push Not at hnot
  have hj_mem : j.succ ∈ m := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
  have hj_le : j.succ ≤ k₀ := Finset.le_max' m j.succ hj_mem
  change k₀.val + 1 ≤ k₀.val at hj_le
  omega

/-- Decompose a sum over `Fin P.size` into subblock sums over a coarser partition `Q`. -/
theorem sum_subBlock_eq {M : Type*} [AddCommMonoid M] (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (g : Fin P.size → M) :
    ∑ i : Fin P.size, g i = ∑ j : Fin Q.size, ∑ i ∈ P.subBlock Q j, g i := by
  have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin Q.size)))
    (t := P.subBlock Q) (f := g)
    fun j₁ _ j₂ _ hne ↦ P.subBlock_pairwiseDisjoint Q hne
  rw [biUnion_subBlock P Q hPQ] at h
  exact h

private lemma sum_filter_pts_sub_eq (P : TaggedPartition) :
    ∀ (b : ℕ) (hb : b ≤ P.size) (a : ℕ) (hab : a ≤ b),
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.size ↦ a ≤ i.val ∧ i.val < b),
          (P.pts i.succ - P.pts i.castSucc) =
        P.pts ⟨b, Nat.lt_succ_of_le hb⟩ - P.pts ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩
  | 0, hb, a, hab => by
    have ha : a = 0 := by omega
    subst ha
    have hemp : Finset.univ.filter (fun i : Fin P.size ↦ 0 ≤ i.val ∧ i.val < 0) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | b + 1, hb, a, hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun i : Fin P.size ↦ (b + 1) ≤ i.val ∧
        i.val < b + 1) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_lt]; omega
      rw [hemp, Finset.sum_empty, sub_self]
    · have hab' : a ≤ b := Nat.lt_succ_iff.1 hlt
      have hb' : b ≤ P.size := Nat.le_of_lt hb
      let ib : Fin P.size := ⟨b, hb⟩
      have hset : Finset.univ.filter (fun i : Fin P.size ↦ a ≤ i.val ∧ i.val < b + 1) =
          insert ib (Finset.univ.filter (fun i : Fin P.size ↦ a ≤ i.val ∧ i.val < b)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ib]
        omega
      have hnot : ib ∉ Finset.univ.filter (fun i : Fin P.size ↦ a ≤ i.val ∧ i.val < b) := by
        simp [ib]
      rw [hset, Finset.sum_insert hnot, sum_filter_pts_sub_eq P b hb' a hab']
      have hcast : ib.castSucc = ⟨b, Nat.lt_succ_of_le hb'⟩ := rfl
      have hsucc : ib.succ = ⟨b + 1, Nat.lt_succ_of_le hb⟩ := rfl
      rw [hcast, hsucc]
      ring

/-- The subinterval lengths in `P.subBlock Q j` sum to the length of the `j`-th subinterval of
`Q`. -/
theorem sum_subBlock_length (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (j : Fin Q.size) :
    ∑ i ∈ P.subBlock Q j, (P.pts i.succ - P.pts i.castSucc) =
      Q.pts j.succ - Q.pts j.castSucc := by
  have ha_le_b : (subIdx P Q hPQ j.castSucc).val ≤ (subIdx P Q hPQ j.succ).val :=
    (subIdx_strictMono P Q hPQ j.castSucc_lt_succ).le
  have hb_le : (subIdx P Q hPQ j.succ).val ≤ P.size :=
    Nat.lt_succ_iff.1 (subIdx P Q hPQ j.succ).isLt
  rw [subBlock_eq_filter_subIdx P Q hPQ, sum_filter_pts_sub_eq P _ hb_le _ ha_le_b]
  have heq₁ : (⟨(subIdx P Q hPQ j.succ).val, Nat.lt_succ_of_le hb_le⟩ : Fin (P.size + 1)) =
      subIdx P Q hPQ j.succ := by ext; rfl
  have heq₀ : (⟨(subIdx P Q hPQ j.castSucc).val,
      Nat.lt_succ_of_le (ha_le_b.trans hb_le)⟩ : Fin (P.size + 1)) =
      subIdx P Q hPQ j.castSucc := by ext; rfl
  rw [heq₁, heq₀, pts_subIdx, pts_subIdx]

/-- Every refinement `P` of `Q` satisfies `P.mesh ≤ Q.mesh`. -/
theorem mesh_le_of_sub (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j) :
    P.mesh ≤ Q.mesh := by
  rw [TaggedPartition.mesh_def]
  refine (Finset.sup'_le_iff ⟨⟨0, P.size_pos⟩, Finset.mem_univ _⟩ _).2 fun i _ ↦ ?_
  have himem : i ∈ Finset.univ.biUnion (P.subBlock Q) := by
    rw [biUnion_subBlock P Q hPQ]; exact Finset.mem_univ i
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 himem
  obtain ⟨hlo, hhi⟩ := (mem_subBlock_iff P Q).1 hj
  exact (sub_le_sub hhi hlo).trans (Q.sub_le_mesh j)

/-- If no endpoint of `P` lies inside `Set.Ioo (Q.pts j.castSucc) (Q.pts j.succ)`, then
`P.subBlock Q j` is a singleton matching the endpoints of `Q`'s `j`-th subinterval. -/
theorem subBlock_eq_singleton_of_not_split (P Q : TaggedPartition)
    (hPQ : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j)
    (j : Fin Q.size)
    (hno : ∀ k : Fin (P.size + 1), P.pts k ∉ Set.Ioo (Q.pts j.castSucc) (Q.pts j.succ)) :
    ∃ r : Fin P.size, P.subBlock Q j = {r} ∧
      P.pts r.castSucc = Q.pts j.castSucc ∧ P.pts r.succ = Q.pts j.succ := by
  let a := (subIdx P Q hPQ j.castSucc).val
  let b := (subIdx P Q hPQ j.succ).val
  have hab : a < b := subIdx_strictMono P Q hPQ j.castSucc_lt_succ
  have hb_eq : b = a + 1 := by
    by_contra hne
    have hlt : a + 1 < b := by omega
    let k : Fin (P.size + 1) := ⟨a + 1, by omega⟩
    have h1 : subIdx P Q hPQ j.castSucc < k := by
      change a < a + 1; omega
    have h2 : k < subIdx P Q hPQ j.succ := by
      change a + 1 < b; omega
    refine hno k ⟨?_, ?_⟩
    · rw [← pts_subIdx P Q hPQ j.castSucc]; exact P.strictMono h1
    · rw [← pts_subIdx P Q hPQ j.succ]; exact P.strictMono h2
  let r : Fin P.size := ⟨a, by omega⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · ext i
    rw [subBlock_eq_filter_subIdx P Q hPQ, Finset.mem_filter, Finset.mem_singleton,
      and_iff_right (Finset.mem_univ _), Fin.ext_iff]
    change a ≤ i.val ∧ i.val < b ↔ i.val = a
    omega
  · rw [← pts_subIdx P Q hPQ j.castSucc]
    exact congrArg P.pts (Fin.ext rfl)
  · rw [← pts_subIdx P Q hPQ j.succ]
    exact congrArg P.pts (Fin.ext hb_eq.symm)

end TaggedPartition

end PartitionRefinement

end PaperLib.RiemannSum

end
