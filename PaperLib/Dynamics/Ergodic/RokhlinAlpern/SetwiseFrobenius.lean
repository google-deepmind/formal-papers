module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Setwise-Coprime Frobenius Representations and Finite General Alpern Multitowers

This module establishes the finite combinatorial and Kakutani-skyscraper machinery for partitioning
an aperiodic finite measure-preserving system into finitely many towers of arbitrary setwise-coprime
heights `h i ≥ 1` (`i ∈ s`, `s.gcd h = 1`) with arbitrary prescribed positive measure shares:

1. **Setwise-coprime Frobenius coin theorem**
   (`Dynamics.exists_sum_mul_eq_of_finset_gcd_eq_one`,
   `Dynamics.exists_finset_range_gcd_eq_one_iff`):
   if a finite family `{h i}_{i ∈ s}` of positive integers has `s.gcd h = 1`, then every
   sufficiently large natural number is a nonnegative integer linear combination
   `∑ i ∈ s, c i * h i`.
2. **Simplex convex-hull lemma** (`Dynamics.mem_convexHull_of_sum_eq_of_offDiag_le`):
   if columns `{v i}_{i : ι}` in `ι → ℝ` have equal coordinate sums `∑ j, v i j = ∑ j, p j` and
   satisfy `v i j ≤ p j` for all `i ≠ j`, then `p` lies in the convex hull of `{v i}_{i : ι}`.
3. **General finite word tilings** (`Dynamics.IsFinsetWordTiling`,
   `Dynamics.exists_convex_comb_finsetWordTiling`):
   every sufficiently long interval `{0, ..., l - 1}` admits a convex combination of tilings by
   sub-intervals of lengths `{h i}_{i ∈ s}` matching prescribed target proportions `b i > 0`.
4. **Finite general Alpern multitower theorem**
   (`MeasureTheory.exists_finset_alpern_tower_of_kakutani`,
   `MeasureTheory.exists_finset_alpern_tower`):
   realizes the convex combination of finite word tilings on an exhaustive Kakutani skyscraper over
   an atomless countably separated finite measure space, producing strictly disjoint towers of
   heights `h i` with exact measures `ENNReal.ofReal (b i) * ν univ`.

## Main declarations

- `Dynamics.exists_finset_range_gcd_eq_one_iff`, `Dynamics.exists_sum_mul_eq_of_finset_gcd_eq_one`:
  setwise coprimality equivalence and Frobenius representation for arbitrary finite coprime sets.
- `Dynamics.mem_convexHull_of_sum_eq_of_offDiag_le`: Hahn–Banach simplex convex-hull theorem for
  zero-sum off-diagonal-dominated columns.
- `Dynamics.IsFinsetWordTiling`, `Dynamics.exists_isFinsetWordTiling_of_counts`,
  `Dynamics.exists_convex_comb_finsetWordTiling`: finite-alphabet interval tilings and convex
  combinations realizing arbitrary positive measure profiles.
- `MeasureTheory.exists_finset_alpern_tower_of_kakutani`,
  `MeasureTheory.exists_finset_alpern_tower`:
  finite general Alpern multitower theorem on finite atomless countably separated spaces.

## References

* Valery V. Ryzhikov, *Slow convergences of ergodic averages*, arXiv:2211.06599 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal

namespace Dynamics

open Finset

/-! ### 1. Setwise-Coprime Frobenius Coin Representation -/

/-- A sequence `h : ℕ → ℕ` of positive integers is setwise coprime (`∀ d, (∀ j, d ∣ h j) → d = 1`)
if and only if some finite prefix `Finset.range K` has `gcd = 1`. -/
theorem exists_finset_range_gcd_eq_one_iff {h : ℕ → ℕ} (hh : ∀ j, 1 ≤ h j) :
    (∀ d : ℕ, (∀ j, d ∣ h j) → d = 1) ↔ ∃ K : ℕ, (Finset.range K).gcd h = 1 := by
  refine ⟨fun hcop ↦ ?_, fun ⟨K, hK⟩ d hd ↦ Nat.dvd_one.mp (hK ▸ Finset.dvd_gcd fun j _ ↦ hd j)⟩
  let g : ℕ → ℕ := fun k ↦ (Finset.range (k + 1)).gcd h
  have hg_pos : ∀ k, 0 < g k := fun k ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have hmem := Finset.gcd_eq_zero_iff.mp h0 0 (Finset.mem_range.mpr (Nat.succ_pos k))
    have hh0 := hh 0
    omega
  have hg_dvd : ∀ k, g (k + 1) ∣ g k := fun k ↦ by
    dsimp only [g]
    rw [Finset.range_add_one, Finset.gcd_insert]
    exact Nat.gcd_dvd_right _ _
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun k ↦ Nat.le_of_dvd (hg_pos k) (hg_dvd k)
  have hex : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → g k = g K := by
    by_contra hnot
    push Not at hnot
    have hstrict : ∀ k, g (Classical.choose (hnot k)) < g k := fun k ↦
      lt_of_le_of_ne (hg_anti (Classical.choose_spec (hnot k)).1)
        (Classical.choose_spec (hnot k)).2
    let idx : ℕ → ℕ := Nat.rec 0 (fun _ n ↦ Classical.choose (hnot n))
    have hdec : ∀ m, g (idx (m + 1)) < g (idx m) := fun m ↦ hstrict (idx m)
    have hle : ∀ m, g (idx m) + m ≤ g 0 := fun m ↦ by
      induction m with
      | zero => simp [idx]
      | succ m ih => have := hdec m; omega
    have := hle (g 0 + 1)
    omega
  obtain ⟨K, hK⟩ := hex
  refine ⟨K + 1, hcop (g K) fun j ↦ ?_⟩
  rcases le_or_gt K j with hKj | hjK
  · rw [← hK j hKj]
    exact Finset.gcd_dvd (Finset.mem_range.mpr (Nat.lt_succ_self j))
  · exact Finset.gcd_dvd (Finset.mem_range.mpr (lt_trans hjK (Nat.lt_succ_self K)))

/-- **Setwise-coprime Frobenius coin theorem**: if `s : Finset ι` and `h : ι → ℕ` satisfy
`∀ i ∈ s, 1 ≤ h i` and `s.gcd h = 1`, then there is a threshold `G : ℕ` such that every `n ≥ G`
is a nonnegative integer linear combination `∑ i ∈ s, c i * h i`. -/
theorem exists_sum_mul_eq_of_finset_gcd_eq_one {ι : Type*}
    (s : Finset ι) (h : ι → ℕ) (hh : ∀ i ∈ s, 1 ≤ h i) (hgcd : s.gcd h = 1) :
    ∃ G : ℕ, ∀ n : ℕ, G ≤ n → ∃ c : ι → ℕ, ∑ i ∈ s, c i * h i = n := by
  classical
  induction s using Finset.induction generalizing h with
  | empty =>
    simp only [Finset.gcd_empty, zero_ne_one] at hgcd
  | @insert a t hat ih =>
    have ha_pos : 1 ≤ h a := hh a (Finset.mem_insert_self a t)
    have ht_pos : ∀ i ∈ t, 1 ≤ h i := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    by_cases ht_empty : t = ∅
    · subst ht_empty
      simp only [Finset.gcd_insert, Finset.gcd_empty, gcd_zero_right] at hgcd
      rw [normalize_eq] at hgcd
      exact ⟨0, fun n _ ↦ ⟨fun i ↦ if i = a then n else 0, by simp [hgcd]⟩⟩
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp ht_empty
      set d : ℕ := t.gcd h
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
        have hmem := Finset.gcd_eq_zero_iff.mp h0 i₀ hi₀
        have hi0 := ht_pos i₀ hi₀
        omega
      let h' : ι → ℕ := fun i ↦ h i / d
      have hd_dvd : ∀ i ∈ t, d ∣ h i := fun i hi ↦ Finset.gcd_dvd hi
      have hh'_pos : ∀ i ∈ t, 1 ≤ h' i := fun i hi ↦
        Nat.div_pos (Nat.le_of_dvd (ht_pos i hi) (hd_dvd i hi)) hd_pos
      have hgcd' : t.gcd h' = 1 :=
        Finset.gcd_div_eq_one hi₀ (by have := ht_pos i₀ hi₀; omega)
      obtain ⟨G₁, hG₁⟩ := ih h' hh'_pos hgcd'
      have had_gcd : Nat.gcd (h a) d = 1 := by
        rw [Finset.gcd_insert] at hgcd
        exact hgcd
      refine ⟨(h a - 1) * (d - 1) + G₁ * d, fun n hn ↦ ?_⟩
      have hgcd_dvd : Nat.gcd (h a) d ∣ n - G₁ * d := by
        rw [had_gcd]
        exact one_dvd _
      have hsub : (h a).pred * d.pred ≤ n - G₁ * d := by
        rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]
        omega
      obtain ⟨u, v, huv⟩ :=
        Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le (h a) d (n - G₁ * d) hgcd_dvd hsub
      let r : ℕ := u % d
      let q : ℕ := u / d
      have hu_eq : u = q * d + r := (Nat.div_add_mod' u d).symm
      have hG1le : G₁ * d ≤ n := by
        have h0 := Nat.zero_le ((h a - 1) * (d - 1))
        omega
      have hn_eq : n = r * h a + (G₁ + v + q * h a) * d := by
        calc
          n = G₁ * d + (n - G₁ * d) := (Nat.add_sub_cancel' hG1le).symm
          _ = G₁ * d + ((q * d + r) * h a + v * d) := by rw [← huv, hu_eq]
          _ = r * h a + (G₁ + v + q * h a) * d := by ring
      obtain ⟨c', hc'⟩ := hG₁ (G₁ + v + q * h a) (by omega)
      refine ⟨fun i ↦ if i = a then r else c' i, ?_⟩
      rw [Finset.sum_insert hat]
      simp only [↓reduceIte]
      have htsum : ∑ i ∈ t, (if i = a then r else c' i) * h i =
          (∑ i ∈ t, c' i * h' i) * d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun hia ↦ hat (hia ▸ hi)
        simp only [hne, ↓reduceIte, h']
        rw [mul_assoc, Nat.div_mul_cancel (hd_dvd i hi)]
      rw [htsum, hc', ← hn_eq]

/-- Positive witness for `exists_sum_mul_eq_of_finset_gcd_eq_one`: `{2, 3}` has `gcd = 1`. -/
theorem exists_sum_mul_eq_two_three :
    ∃ G : ℕ, ∀ n : ℕ, G ≤ n → ∃ c : Fin 2 → ℕ, c 0 * 2 + c 1 * 3 = n := by
  let h : Fin 2 → ℕ := ![2, 3]
  have hgcd : (Finset.univ : Finset (Fin 2)).gcd h = 1 := by decide
  obtain ⟨G, hG⟩ := exists_sum_mul_eq_of_finset_gcd_eq_one Finset.univ h
    (fun i _ ↦ by fin_cases i <;> decide) hgcd
  exact ⟨G, fun n hn ↦ (hG n hn).imp fun c hc ↦ by simpa [Fin.sum_univ_two, h] using hc⟩

/-- Negative witness for `exists_sum_mul_eq_of_finset_gcd_eq_one`: `{2, 4}` has `gcd = 2 ≠ 1` and
never represents odd numbers. -/
theorem not_exists_sum_mul_eq_two_four :
    ¬ ∃ G : ℕ, ∀ n : ℕ, G ≤ n → ∃ c : Fin 2 → ℕ, c 0 * 2 + c 1 * 4 = n := by
  rintro ⟨G, hG⟩
  obtain ⟨c, hc⟩ := hG (2 * G + 1) (by omega)
  omega

/-! ### 2. Simplex Convex-Hull Lemma for Zero-Sum Off-Diagonal-Dominated Columns -/

/-- **Simplex convex-hull lemma**: if columns `{v i}_{i : ι}` in `ι → ℝ` (`[Fintype ι]`,
`[Nonempty ι]`) satisfy `∑ j, v i j = ∑ j, p j` for all `i` and `v i j ≤ p j` for all `i ≠ j`,
then `p` is a convex combination of `{v i}_{i : ι}`. -/
theorem mem_convexHull_of_sum_eq_of_offDiag_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {v : ι → (ι → ℝ)} {p : ι → ℝ}
    (hsum : ∀ i, ∑ j, v i j = ∑ j, p j) (hoff : ∀ i j, i ≠ j → v i j ≤ p j) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ j, ∑ i, w i * v i j = p j := by
  classical
  let S : Set (ι → ℝ) := (Finset.univ.image v : Finset (ι → ℝ))
  have hp_mem : p ∈ convexHull ℝ S := by
    by_contra hp_not
    have hS_fin : S.Finite := Finset.finite_toSet _
    obtain ⟨f, c, hp_lt, hS_gt⟩ :
        ∃ (f : StrongDual ℝ (ι → ℝ)) (u : ℝ), f p < u ∧ ∀ b ∈ convexHull ℝ S, u < f b :=
      geometric_hahn_banach_point_closed
        (convex_convexHull ℝ S) (hS_fin.isClosed_convexHull (𝕜 := ℝ)) hp_not
    let e : ι → (ι → ℝ) := fun j ↦ Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)
    let coeff : ι → ℝ := fun j ↦ f (e j)
    have hf_eval : ∀ x : ι → ℝ, f x = ∑ j, coeff j * x j := fun x ↦ by
      have hx : x = ∑ j : ι, x j • e j := by
        ext k
        simp [e, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ coeff Finset.univ_nonempty
    let g : ι → ℝ := fun j ↦ coeff j - coeff i₀
    have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ sub_nonneg.mpr (hi₀_min j (Finset.mem_univ j))
    have hg_i₀ : g i₀ = 0 := sub_self (coeff i₀)
    have hlt_g : ∑ j, g j * p j < ∑ j, g j * v i₀ j := by
      have hvi₀_gt : c < f (v i₀) :=
        hS_gt (v i₀) (subset_convexHull ℝ S (Finset.mem_coe.mpr (Finset.mem_image_of_mem v
          (Finset.mem_univ i₀))))
      have hfp_lt : f p < f (v i₀) := lt_trans hp_lt hvi₀_gt
      rw [hf_eval p, hf_eval (v i₀)] at hfp_lt
      have h1 : ∑ j, g j * p j = (∑ j, coeff j * p j) - coeff i₀ * ∑ j, p j := by
        simp_rw [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ∑ j, g j * v i₀ j = (∑ j, coeff j * v i₀ j) - coeff i₀ * ∑ j, v i₀ j := by
        simp_rw [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h2, hsum i₀]
      linarith
    have hle_g : ∑ j, g j * v i₀ j ≤ ∑ j, g j * p j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i₀
      · subst hji
        simp [hg_i₀]
      · exact mul_le_mul_of_nonneg_left (hoff i₀ j (Ne.symm hji)) (hg_nonneg j)
    exact lt_irrefl _ (lt_of_lt_of_le hlt_g hle_g)
  rw [Finset.mem_convexHull] at hp_mem
  obtain ⟨w', hw'_nonneg, hw'_sum, hw'_comb⟩ := hp_mem
  let w : ι → ℝ := fun i ↦ ∑ x ∈ Finset.univ.image v, if v i = x then
    w' x / ((Finset.univ.filter fun i' ↦ v i' = x).card : ℝ) else 0
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun x hx ↦ by
    split_ifs
    · exact div_nonneg (hw'_nonneg x hx) (Nat.cast_nonneg _)
    · exact le_rfl
  have hcollapse : ∀ (F : ι → ℝ),
      ∑ i, w i * F i = ∑ x ∈ Finset.univ.image v, w' x *
        ((∑ i ∈ Finset.univ.filter fun i' ↦ v i' = x, F i) /
          ((Finset.univ.filter fun i' ↦ v i' = x).card : ℝ)) := fun F ↦ by
    calc
      ∑ i, w i * F i
          = ∑ i, ∑ x ∈ Finset.univ.image v,
              (if v i = x then w' x / ((Finset.univ.filter fun i' ↦ v i' = x).card : ℝ) * F i
                else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ x ∈ Finset.univ.image v, ∑ i,
              (if v i = x then w' x / ((Finset.univ.filter fun i' ↦ v i' = x).card : ℝ) * F i
                else 0) := Finset.sum_comm
      _ = ∑ x ∈ Finset.univ.image v, w' x *
              ((∑ i ∈ Finset.univ.filter fun i' ↦ v i' = x, F i) /
                ((Finset.univ.filter fun i' ↦ v i' = x).card : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            ring
  have hw_sum : ∑ i, w i = 1 := by
    have h1 := hcollapse (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [h1, ← hw'_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hpos : (0 : ℝ) < ((Finset.univ.filter fun i' ↦ v i' = v i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
    rw [div_self hpos.ne', mul_one]
  refine ⟨w, hw_nonneg, hw_sum, fun j ↦ ?_⟩
  have hj_comb : ∑ x ∈ Finset.univ.image v, w' x * x j = p j := by
    simpa [Finset.centerMass, hw'_sum, smul_eq_mul] using congrFun hw'_comb j
  rw [hcollapse (fun i ↦ v i j), ← hj_comb]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun i' ↦ v i' = v i₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩)
  have hcon : ∑ i ∈ Finset.univ.filter (fun i' ↦ v i' = v i₀), v i j =
      ((Finset.univ.filter fun i' ↦ v i' = v i₀).card : ℝ) * v i₀ j := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]]
    simp [nsmul_eq_mul]
  rw [hcon, mul_div_cancel_left₀ _ hpos.ne']

/-! ### 3. General Finite Word Tilings -/

section FinsetWordTiling

variable {ι : Type*}

/-- A tiling of `{0, ..., l - 1}` by pairwise disjoint starting index sets `J i : Finset ℕ`
(`i ∈ s`) with tile lengths `h i`, empty outside `s`. -/
def IsFinsetWordTiling (s : Finset ι) (h : ι → ℕ) (l : ℕ) (J : ι → Finset ℕ) : Prop :=
  (∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → Disjoint (J i₁) (J i₂)) ∧
  (∀ i, i ∉ s → J i = ∅) ∧
  (∀ i ∈ s, ∀ j ∈ J i, j + h i ≤ l) ∧
  (∀ k < l, ∃! p : Σ _ : ι, ℕ, p.1 ∈ s ∧ p.2 ∈ J p.1 ∧ p.2 ≤ k ∧ k < p.2 + h p.1)

lemma isFinsetWordTiling_def (s : Finset ι) (h : ι → ℕ) (l : ℕ) (J : ι → Finset ℕ) :
    IsFinsetWordTiling s h l J ↔
      (∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → Disjoint (J i₁) (J i₂)) ∧
      (∀ i, i ∉ s → J i = ∅) ∧
      (∀ i ∈ s, ∀ j ∈ J i, j + h i ≤ l) ∧
      (∀ k < l, ∃! p : Σ _ : ι, ℕ, p.1 ∈ s ∧ p.2 ∈ J p.1 ∧ p.2 ≤ k ∧ k < p.2 + h p.1) :=
  Iff.rfl

@[simp, grind =] lemma isFinsetWordTiling_iff (s : Finset ι) (h : ι → ℕ) (l : ℕ)
    (J : ι → Finset ℕ) :
    IsFinsetWordTiling s h l J ↔
      (∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → Disjoint (J i₁) (J i₂)) ∧
      (∀ i, i ∉ s → J i = ∅) ∧
      (∀ i ∈ s, ∀ j ∈ J i, j + h i ≤ l) ∧
      (∀ k < l, ∃! p : Σ _ : ι, ℕ, p.1 ∈ s ∧ p.2 ∈ J p.1 ∧ p.2 ≤ k ∧ k < p.2 + h p.1) :=
  Iff.rfl

lemma isFinsetWordTiling_zero (s : Finset ι) (h : ι → ℕ) :
    IsFinsetWordTiling s h 0 (fun _ ↦ ∅) := by
  simp [IsFinsetWordTiling]

lemma isFinsetWordTiling_single [DecidableEq ι] {s : Finset ι} {h : ι → ℕ} {i₀ : ι}
    (hi₀ : i₀ ∈ s) :
    IsFinsetWordTiling s h (h i₀) (fun i ↦ if i = i₀ then {0} else ∅) := by
  refine ⟨fun i₁ _ i₂ _ hne ↦ ?_, fun i hi ↦ ?_, fun i _ j hj ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀ <;> simp_all
  · have hne : i ≠ i₀ := fun hEq ↦ hi (hEq ▸ hi₀)
    simp [hne]
  · dsimp only at hj
    split_ifs at hj with hEq
    · obtain rfl := Finset.mem_singleton.mp hj; subst hEq; simp
    · exact (Finset.notMem_empty j hj).elim
  · refine ⟨⟨i₀, 0⟩, ⟨hi₀, by simp, Nat.zero_le k, by simpa using hk⟩, ?_⟩
    rintro ⟨i, j⟩ ⟨_, hj, hle, _⟩
    dsimp only at hj
    split_ifs at hj with hEq
    · subst hEq; obtain rfl := Finset.mem_singleton.mp hj; rfl
    · exact (Finset.notMem_empty j hj).elim

/-- Concatenation of two `IsFinsetWordTiling` tilings on `[0, m)` and `[0, l - m)`. -/
theorem isFinsetWordTiling_concat {s : Finset ι} {h : ι → ℕ} (hh : ∀ i ∈ s, 1 ≤ h i)
    {m l : ℕ} (hml : m ≤ l) {J₁ J₂ : ι → Finset ℕ}
    (h₁ : IsFinsetWordTiling s h m J₁) (h₂ : IsFinsetWordTiling s h (l - m) J₂) :
    IsFinsetWordTiling s h l (fun i ↦ J₁ i ∪ (J₂ i).image (· + m)) := by
  refine ⟨fun i₁ hi₁ i₂ hi₂ hne ↦ ?_, fun i hi ↦ ?_, fun i hi j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨h₁.1 i₁ hi₁ i₂ hi₂ hne, Finset.disjoint_right.mpr fun x hx hx₁ ↦ ?_⟩,
      ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩⟩
    · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hx
      have := h₁.2.2.1 i₁ hi₁ (j₂ + m) hx₁
      have := hh i₁ hi₁
      omega
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      have := h₁.2.2.1 i₂ hi₂ (j₁ + m) hx₂
      have := hh i₂ hi₂
      omega
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, hj₂, hEq⟩ := Finset.mem_image.mp hx₂
      have hj12 : j₁ = j₂ := by omega
      exact Finset.disjoint_left.mp (h₂.1 i₁ hi₁ i₂ hi₂ hne) hj₁ (hj12 ▸ hj₂)
  · simp [h₁.2.1 i hi, h₂.2.1 i hi]
  · rcases Finset.mem_union.mp hj with hj | hj
    · exact (h₁.2.2.1 i hi j hj).trans hml
    · obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hj
      have := h₂.2.2.1 i hi j₂ hj₂
      omega
  · by_cases hkm : k < m
    · obtain ⟨⟨i, j⟩, ⟨hi, hj, hle, hlt⟩, huniq⟩ := h₁.2.2.2 k hkm
      dsimp only at hi hj hle hlt
      refine ⟨⟨i, j⟩, ⟨hi, Finset.mem_union_left _ hj, hle, hlt⟩, ?_⟩
      rintro ⟨i', j'⟩ ⟨hi', hj', hle', hlt'⟩
      dsimp only at hi' hj' hle' hlt'
      rcases Finset.mem_union.mp hj' with hj'₁ | hj'₂
      · exact huniq ⟨i', j'⟩ ⟨hi', hj'₁, hle', hlt'⟩
      · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hj'₂
        omega
    · obtain ⟨⟨i, j₂⟩, ⟨hi, hj₂, hle, hlt⟩, huniq⟩ := h₂.2.2.2 (k - m) (by omega)
      dsimp only at hi hj₂ hle hlt
      refine ⟨⟨i, j₂ + m⟩,
        ⟨hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj₂),
          by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      rintro ⟨i', j'⟩ ⟨hi', hj', hle', hlt'⟩
      dsimp only at hi' hj' hle' hlt'
      rcases Finset.mem_union.mp hj' with hj'₁ | hj'₂
      · have := h₁.2.2.1 i' hi' j' hj'₁
        omega
      · obtain ⟨j₂', hj₂', rfl⟩ := Finset.mem_image.mp hj'₂
        have hEq := huniq ⟨i', j₂'⟩ (by dsimp only; exact ⟨hi', hj₂', by omega, by omega⟩)
        cases hEq
        rfl

private lemma exists_isFinsetWordTiling_single_mul (s : Finset ι) (h : ι → ℕ)
    (hh : ∀ i ∈ s, 1 ≤ h i) {i₀ : ι} (hi₀ : i₀ ∈ s) (m : ℕ) :
    ∃ J : ι → Finset ℕ,
      IsFinsetWordTiling s h (m * h i₀) J ∧ (J i₀).card = m ∧ ∀ i ≠ i₀, J i = ∅ := by
  classical
  induction m with
  | zero => exact ⟨fun _ ↦ ∅, by simp, by simp, fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨J, hJt, hJc, hJe⟩ := ih
    let S₁ : ι → Finset ℕ := fun i ↦ if i = i₀ then {0} else ∅
    have hcat := isFinsetWordTiling_concat hh (Nat.le_add_right (h i₀) (m * h i₀))
      (isFinsetWordTiling_single hi₀)
      (by simpa [Nat.succ_mul, add_comm, Nat.add_sub_cancel] using hJt)
    refine ⟨fun i ↦ S₁ i ∪ (J i).image (· + h i₀), ?_, ?_, fun i hne ↦ ?_⟩
    · convert hcat using 2; ring
    · simp only [S₁, ↓reduceIte]
      rw [Finset.card_union_of_disjoint, Finset.card_singleton,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hJc, add_comm]
      rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp hmem
      have := hh i₀ hi₀
      omega
    · simp [S₁, hne, hJe i hne]

/-- Realizes any count vector `c : ι → ℕ` on `s` (`∀ i ∈ s, 1 ≤ h i`) as an
`IsFinsetWordTiling` of `[0, ∑ i ∈ s, c i * h i)` with `(J i).card = c i` for all `i ∈ s`. -/
theorem exists_isFinsetWordTiling_of_counts (s : Finset ι) (h : ι → ℕ)
    (hh : ∀ i ∈ s, 1 ≤ h i) (c : ι → ℕ) :
    ∃ J : ι → Finset ℕ, IsFinsetWordTiling s h (∑ i ∈ s, c i * h i) J ∧
      ∀ i ∈ s, (J i).card = c i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ ↦ ∅, by simp, fun _ hi ↦ by simp at hi⟩
  | @insert a t hat ih =>
    have hh_t : ∀ i ∈ t, 1 ≤ h i := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    obtain ⟨J₁, hJ₁t, hJ₁a, hJ₁e⟩ :=
      exists_isFinsetWordTiling_single_mul (insert a t) h hh (Finset.mem_insert_self a t) (c a)
    obtain ⟨J₂, hJ₂t, hJ₂c⟩ := ih hh_t
    have hJ₁t' : IsFinsetWordTiling (insert a t) h (c a * h a) J₁ := hJ₁t
    have hJ₂t' : IsFinsetWordTiling (insert a t) h (∑ i ∈ t, c i * h i) J₂ := by
      refine ⟨fun i₁ hi₁ i₂ hi₂ hne ↦ ?_, fun i hi ↦ hJ₂t.2.1 i fun hmem ↦ hi
          (Finset.mem_insert_of_mem hmem), fun i hi j hj ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi₁ with rfl | hi₁ <;>
          rcases Finset.mem_insert.mp hi₂ with rfl | hi₂
        · exact (hne rfl).elim
        · simp [hJ₂t.2.1 i₁ hat]
        · simp [hJ₂t.2.1 i₂ hat]
        · exact hJ₂t.1 i₁ hi₁ i₂ hi₂ hne
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [hJ₂t.2.1 i hat] at hj
        · exact hJ₂t.2.2.1 i hi j hj
      · obtain ⟨⟨i, j⟩, ⟨hi, hj, hle, hlt⟩, huniq⟩ := hJ₂t.2.2.2 k hk
        refine ⟨⟨i, j⟩, ⟨Finset.mem_insert_of_mem hi, hj, hle, hlt⟩,
          fun ⟨i', j'⟩ ⟨hi', hj', h'⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hi' with rfl | hi'
        · simp [hJ₂t.2.1 i' hat] at hj'
        · exact huniq ⟨i', j'⟩ ⟨hi', hj', h'⟩
    have hsum_eq : ∑ i ∈ insert a t, c i * h i = c a * h a + ∑ i ∈ t, c i * h i :=
      Finset.sum_insert hat
    have hcat := isFinsetWordTiling_concat hh (Nat.le_add_right (c a * h a) (∑ i ∈ t, c i * h i))
      hJ₁t' (by simpa only [Nat.add_sub_cancel_left] using hJ₂t')
    refine ⟨_, by rw [hsum_eq]; exact hcat, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [hJ₂t.2.1 i hat, hJ₁a]
    · have hne : i ≠ a := fun hEq ↦ hat (hEq ▸ hi)
      rw [hJ₁e i hne, Finset.empty_union,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hJ₂c i hi]

/-- **Uniform-threshold convex combination of finite word tilings**: for any nonempty
`s : Finset ι`, `h : ι → ℕ` with `∀ i ∈ s, 1 ≤ h i` and `s.gcd h = 1`, and uniform lower bound
there exists `M : ℕ` (`1 ≤ M`) depending only on `s`, `h`, and `bmin` such that every `l ≥ M`
and every target weight family `b : ι → ℝ` with `∀ i ∈ s, bmin ≤ b i` and `∑ i ∈ s, b i = 1`
admits a convex combination of `IsFinsetWordTiling s h l` tilings realizing expected tile
coverages `(l : ℝ) * b i`. -/
theorem exists_convex_comb_finsetWordTiling_of_lowerBound (s : Finset ι) (hs : s.Nonempty)
    (h : ι → ℕ) (hh : ∀ i ∈ s, 1 ≤ h i) (hgcd : s.gcd h = 1)
    {bmin : ℝ} (hbmin_pos : 0 < bmin) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ l : ℕ, M ≤ l →
      ∀ b : ι → ℝ, (∀ i ∈ s, bmin ≤ b i) → (∑ i ∈ s, b i = 1) →
        ∃ (R : ℕ) (wt : Fin R → ℝ) (J : Fin R → ι → Finset ℕ),
          (∀ r, 0 ≤ wt r) ∧ (∑ r, wt r = 1) ∧
          (∀ r, IsFinsetWordTiling s h l (J r)) ∧
          (∀ i ∈ s, ∑ r, wt r * (((J r i).card * h i : ℕ) : ℝ) = (l : ℝ) * b i) := by
  classical
  obtain ⟨G, hG⟩ := exists_sum_mul_eq_of_finset_gcd_eq_one s h hh hgcd
  let Hmax : ℕ := s.sup h
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((G + Hmax : ℕ) : ℝ) / bmin)
  refine ⟨max M₀ 1, le_max_right M₀ 1, fun l hl b hbmin_le hb_sum ↦ ?_⟩
  have hb_pos : ∀ i ∈ s, 0 < b i := fun i hi ↦ lt_of_lt_of_le hbmin_pos (hbmin_le i hi)
  have hl_pos : 1 ≤ l := le_trans (le_max_right M₀ 1) hl
  have hl_G : ∀ i ∈ s, ((G + Hmax : ℕ) : ℝ) ≤ (l : ℝ) * b i := fun i hi ↦ by
    have h1 : ((G + Hmax : ℕ) : ℝ) / bmin < (l : ℝ) :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_trans (le_max_left M₀ 1) hl))
    have h2 : ((G + Hmax : ℕ) : ℝ) < (l : ℝ) * bmin := (div_lt_iff₀ hbmin_pos).mp h1
    exact le_trans h2.le (mul_le_mul_of_nonneg_left (hbmin_le i hi) (Nat.cast_nonneg l))
  have hcol : ∀ i₀ ∈ s, ∃ J₀ : ι → Finset ℕ,
      IsFinsetWordTiling s h l J₀ ∧
      (∀ j ∈ s, j ≠ i₀ → (((J₀ j).card * h j : ℕ) : ℝ) ≤ (l : ℝ) * b j) := by
    intro i₀ hi₀
    let c₀ : ι → ℕ := fun j ↦
      if j = i₀ then 0 else Nat.floor (((l : ℝ) * b j - ((G + Hmax : ℕ) : ℝ)) / (h j : ℝ))
    have hc₀_le : ∀ j ∈ s, j ≠ i₀ →
        ((c₀ j * h j : ℕ) : ℝ) ≤ (l : ℝ) * b j - ((G + Hmax : ℕ) : ℝ) :=
      fun j hj hne ↦ by
        have hj_pos : (0 : ℝ) < (h j : ℝ) := Nat.cast_pos.mpr (hh j hj)
        have hnonneg : 0 ≤ ((l : ℝ) * b j - ((G + Hmax : ℕ) : ℝ)) / (h j : ℝ) :=
          div_nonneg (sub_nonneg.mpr (hl_G j hj)) hj_pos.le
        simp only [c₀, hne, ↓reduceIte, Nat.cast_mul]
        have hfl :
            (Nat.floor (((l : ℝ) * b j - ((G + Hmax : ℕ) : ℝ)) / (h j : ℝ)) : ℝ) * (h j : ℝ) ≤
              ((l : ℝ) * b j - ((G + Hmax : ℕ) : ℝ)) / (h j : ℝ) * (h j : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) hj_pos.le
        rwa [div_mul_cancel₀ _ hj_pos.ne'] at hfl
    have hsum_le : ∑ j ∈ s.erase i₀, c₀ j * h j ≤ l := by
      have hreal : ((∑ j ∈ s.erase i₀, c₀ j * h j : ℕ) : ℝ) ≤ (l : ℝ) := by
        rw [Nat.cast_sum]
        calc
          ∑ j ∈ s.erase i₀, ((c₀ j * h j : ℕ) : ℝ)
              ≤ ∑ j ∈ s.erase i₀, (l : ℝ) * b j := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
                exact (hc₀_le j hj' hne).trans (sub_le_self _ (Nat.cast_nonneg _))
          _ ≤ ∑ j ∈ s, (l : ℝ) * b j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ s)
                  fun j hj _ ↦ mul_nonneg (Nat.cast_nonneg l) (hb_pos j hj).le
          _ = (l : ℝ) := by rw [← Finset.mul_sum, hb_sum, mul_one]
      exact Nat.cast_le.mp hreal
    set rem : ℕ := l - ∑ j ∈ s.erase i₀, c₀ j * h j
    have hrem_ge : G ≤ rem := by
      have hi₀_G : ((G + Hmax : ℕ) : ℝ) ≤ (l : ℝ) * b i₀ := hl_G i₀ hi₀
      have hsub_ge : ∑ j ∈ s.erase i₀, ((l : ℝ) * b j - ((c₀ j * h j : ℕ) : ℝ)) ≥ 0 :=
        Finset.sum_nonneg fun j hj ↦ by
          obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
          linarith [hc₀_le j hj' hne]
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum] at hsub_ge
      have hsplit : ∑ j ∈ s, (l : ℝ) * b j =
          (l : ℝ) * b i₀ + ∑ j ∈ s.erase i₀, (l : ℝ) * b j :=
        (Finset.add_sum_erase s (fun j ↦ (l : ℝ) * b j) hi₀).symm
      have hl_eq : (l : ℝ) = (l : ℝ) * b i₀ + ∑ j ∈ s.erase i₀, (l : ℝ) * b j := by
        rw [← hsplit, ← Finset.mul_sum, hb_sum, mul_one]
      have hrem_add : rem + ∑ j ∈ s.erase i₀, c₀ j * h j = l := Nat.sub_add_cancel hsum_le
      have hrem_real : (rem : ℝ) + ((∑ j ∈ s.erase i₀, c₀ j * h j : ℕ) : ℝ) = (l : ℝ) := by
        exact_mod_cast hrem_add
      have hreal : (G : ℝ) ≤ (rem : ℝ) := by
        have hG_le : (G : ℝ) ≤ ((G + Hmax : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right G Hmax
        linarith
      exact Nat.cast_le.mp hreal
    let q : ℕ := (rem - G) / h i₀
    let rem' : ℕ := (rem - G) % h i₀
    have hi₀_pos : 0 < h i₀ := hh i₀ hi₀
    have hrem'_lt : rem' < h i₀ := Nat.mod_lt (rem - G) hi₀_pos
    have hrem'_le : rem' ≤ Hmax := le_trans hrem'_lt.le (Finset.le_sup hi₀)
    obtain ⟨r, hr⟩ := hG (G + rem') (Nat.le_add_right G rem')
    have hr_bound : ∀ j ∈ s, r j * h j ≤ G + Hmax := fun j hj ↦ by
      have hle : r j * h j ≤ ∑ k ∈ s, r k * h k :=
        Finset.single_le_sum (f := fun k ↦ r k * h k) (fun _ _ ↦ Nat.zero_le _) hj
      rw [hr] at hle
      omega
    let c : ι → ℕ := fun j ↦ if j = i₀ then q + r i₀ else c₀ j + r j
    have hsum_c : ∑ j ∈ s, c j * h j = l := by
      have hs_eq : ∑ j ∈ s, c j * h j =
          c i₀ * h i₀ + ∑ j ∈ s.erase i₀, c j * h j :=
        (Finset.add_sum_erase s (fun j ↦ c j * h j) hi₀).symm
      have herase_eq : ∑ j ∈ s.erase i₀, c j * h j =
          (∑ j ∈ s.erase i₀, c₀ j * h j) + (∑ j ∈ s.erase i₀, r j * h j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp only [c, hne, ↓reduceIte, add_mul]
      have hr_split : ∑ j ∈ s, r j * h j = r i₀ * h i₀ + ∑ j ∈ s.erase i₀, r j * h j :=
        (Finset.add_sum_erase s (fun j ↦ r j * h j) hi₀).symm
      have hdiv_mod : q * h i₀ + rem' = rem - G := by
        simpa [q, rem', mul_comm] using Nat.div_add_mod (rem - G) (h i₀)
      rw [hs_eq, herase_eq]
      simp only [c, ↓reduceIte, add_mul]
      omega
    obtain ⟨J₀, hJ₀t, hJ₀c⟩ := exists_isFinsetWordTiling_of_counts s h hh c
    refine ⟨J₀, hsum_c ▸ hJ₀t, fun j hj hne ↦ ?_⟩
    rw [hJ₀c j hj]
    simp only [c, hne, ↓reduceIte, add_mul, Nat.cast_add]
    have h1 := hc₀_le j hj hne
    have h2 : ((r j * h j : ℕ) : ℝ) ≤ ((G + Hmax : ℕ) : ℝ) := Nat.cast_le.mpr (hr_bound j hj)
    linarith
  choose J₀ hJ₀t hJ₀le using hcol
  let ιs := {i : ι // i ∈ s}
  let _ : Nonempty ιs := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let v : ιs → (ιs → ℝ) := fun i₀ j ↦ (((J₀ i₀.val i₀.property j.val).card * h j.val : ℕ) : ℝ)
  let p : ιs → ℝ := fun j ↦ (l : ℝ) * b j.val
  have hsum_v : ∀ i₀ : ιs, ∑ j : ιs, v i₀ j = ∑ j : ιs, p j := fun i₀ ↦ by
    have hsum_s : ∀ F : ι → ℝ, (∑ j : ιs, F j.val) = ∑ j ∈ s, F j := fun F ↦
      Finset.sum_coe_sort s F
    have hp_eq : ∑ j : ιs, p j = (l : ℝ) := by
      rw [hsum_s (fun j ↦ (l : ℝ) * b j), ← Finset.mul_sum, hb_sum, mul_one]
    have hv_eq : ∑ j : ιs, v i₀ j = (l : ℝ) := by
      rw [hsum_s (fun j ↦ (((J₀ i₀.val i₀.property j).card * h j : ℕ) : ℝ))]
      have ht := hJ₀t i₀.val i₀.property
      have hcard_sum : ∑ j ∈ s, (J₀ i₀.val i₀.property j).card * h j = l := by
        have hbiU : (s.biUnion fun j ↦ (J₀ i₀.val i₀.property j).biUnion fun a ↦ Finset.Ico a
            (a + h j)) =
            Finset.range l := by
          ext k
          simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range]
          refine ⟨fun ⟨j, hj, a, ha, _, hlt⟩ ↦ lt_of_lt_of_le hlt (ht.2.2.1 j hj a ha), fun hk ↦ ?_⟩
          obtain ⟨⟨j, a⟩, ⟨hj, ha, hle, hlt⟩, _⟩ := ht.2.2.2 k hk
          exact ⟨j, hj, a, ha, hle, hlt⟩
        have hdisj_outer : (s : Set ι).PairwiseDisjoint
            (fun j ↦ (J₀ i₀.val i₀.property j).biUnion fun a ↦ Finset.Ico a (a + h j)) := by
          intro j₁ hj₁ j₂ hj₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_biUnion_left]
          intro a₁ ha₁
          rw [Finset.disjoint_biUnion_right]
          intro a₂ ha₂
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          rw [Finset.mem_Ico] at hk₁ hk₂
          obtain ⟨_, _, huniq⟩ := ht.2.2.2 k (lt_of_lt_of_le hk₁.2 (ht.2.2.1 j₁ hj₁ a₁ ha₁))
          have hEq := (huniq ⟨j₁, a₁⟩ ⟨hj₁, ha₁, hk₁⟩).trans
            (huniq ⟨j₂, a₂⟩ ⟨hj₂, ha₂, hk₂⟩).symm
          exact hne (congrArg Sigma.fst hEq)
        have hcard_each : ∀ j ∈ s,
            ((J₀ i₀.val i₀.property j).biUnion fun a ↦ Finset.Ico a (a + h j)).card =
              (J₀ i₀.val i₀.property j).card * h j := fun j hj ↦ by
          rw [Finset.card_biUnion]
          · simp [Nat.card_Ico]
          · intro a₁ ha₁ a₂ ha₂ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            rw [Finset.mem_Ico] at hk₁ hk₂
            obtain ⟨_, _, huniq⟩ := ht.2.2.2 k (lt_of_lt_of_le hk₁.2 (ht.2.2.1 j hj a₁ ha₁))
            have hEq := (huniq ⟨j, a₁⟩ ⟨hj, ha₁, hk₁⟩).trans
              (huniq ⟨j, a₂⟩ ⟨hj, ha₂, hk₂⟩).symm
            exact hne (by simpa using congrArg Sigma.snd hEq)
        calc
          ∑ j ∈ s, (J₀ i₀.val i₀.property j).card * h j
              = ∑ j ∈ s, ((J₀ i₀.val i₀.property j).biUnion fun a ↦ Finset.Ico a (a + h j)).card :=
                  Finset.sum_congr rfl fun j hj ↦ (hcard_each j hj).symm
          _ = (s.biUnion fun j ↦ (J₀ i₀.val i₀.property j).biUnion fun a ↦ Finset.Ico a (a +
              h j)).card :=
                (Finset.card_biUnion hdisj_outer).symm
          _ = (Finset.range l).card := by rw [hbiU]
          _ = l := Finset.card_range l
      exact_mod_cast hcard_sum
    exact hv_eq.trans hp_eq.symm
  have hoff_v : ∀ i₀ j : ιs, i₀ ≠ j → v i₀ j ≤ p j := fun i₀ j hne ↦
    hJ₀le i₀.val i₀.property j.val j.property fun hEq ↦ hne (Subtype.ext hEq.symm)
  obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := mem_convexHull_of_sum_eq_of_offDiag_le hsum_v hoff_v
  let e : Fin (Fintype.card ιs) ≃ ιs := (Fintype.equivFin ιs).symm
  refine ⟨Fintype.card ιs, fun r ↦ w (e r), fun r ↦ J₀ (e r).val (e r).property,
    fun r ↦ hw_nonneg (e r), by simpa [e.sum_comp] using hw_sum,
    fun r ↦ hJ₀t (e r).val (e r).property, fun j hj ↦ ?_⟩
  rw [Equiv.sum_comp e (fun i₀ : ιs ↦ w i₀ * (((J₀ i₀.val i₀.property j).card * h j : ℕ) : ℝ))]
  exact hw_comb ⟨j, hj⟩

/-- **Convex combination of finite word tilings realizing prescribed positive proportions**:
for any nonempty `s : Finset ι`, `h : ι → ℕ` with `∀ i ∈ s, 1 ≤ h i` and `s.gcd h = 1`, and
`b : ι → ℝ` with `∀ i ∈ s, 0 < b i` and `∑ i ∈ s, b i = 1`, there exists `M : ℕ` (`1 ≤ M`) such
that every `l ≥ M` admits a convex combination of `IsFinsetWordTiling s h l` tilings whose expected
coverage of tile type `i ∈ s` equals `(l : ℝ) * b i`. -/
theorem exists_convex_comb_finsetWordTiling (s : Finset ι) (hs : s.Nonempty)
    (h : ι → ℕ) (hh : ∀ i ∈ s, 1 ≤ h i) (hgcd : s.gcd h = 1)
    (b : ι → ℝ) (hb_pos : ∀ i ∈ s, 0 < b i) (hb_sum : ∑ i ∈ s, b i = 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ l : ℕ, M ≤ l →
      ∃ (R : ℕ) (wt : Fin R → ℝ) (J : Fin R → ι → Finset ℕ),
        (∀ r, 0 ≤ wt r) ∧ (∑ r, wt r = 1) ∧
        (∀ r, IsFinsetWordTiling s h l (J r)) ∧
        (∀ i ∈ s, ∑ r, wt r * (((J r i).card * h i : ℕ) : ℝ) = (l : ℝ) * b i) := by
  obtain ⟨i₀, hi₀, himin⟩ := Finset.exists_min_image s b hs
  obtain ⟨M, hM, htil⟩ := exists_convex_comb_finsetWordTiling_of_lowerBound s hs h hh hgcd
    (hb_pos i₀ hi₀)
  exact ⟨M, hM, fun l hl ↦ htil l hl b himin hb_sum⟩

end FinsetWordTiling

end Dynamics

/-! ### 4. Finite General Alpern Multitower Realization on Kakutani Skyscraper -/

namespace MeasureTheory

section FiniteGeneralAlpern

private lemma measurableEmbedding_iterate {Y : Type*} [MeasurableSpace Y] {f : Y → Y}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableEquiv_iterate_symm_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T : Y → Y)^[n] ((T.symm : Y → Y)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm y), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T.symm : Y → Y)^[n] ((T : Y → Y)^[n] y) = y :=
  measurableEquiv_iterate_symm_apply T.symm n y

private lemma measurableEquiv_iterate_image_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (B : Set Y) :
    (T : Y → Y)^[n] '' B = (T.symm : Y → Y)^[n] ⁻¹' B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(T.symm : Y → Y)^[n] y, hy, measurableEquiv_iterate_symm_apply T n y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hz

private lemma measurableSet_image_iterate {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (n : ℕ)
    {B : Set Y} (hB : MeasurableSet B) : MeasurableSet ((T : Y → Y)^[n] '' B) :=
  (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB

private lemma measurePreserving_image_iterate {Y : Type*} [MeasurableSpace Y] {T : Y ≃ᵐ Y}
    {ν : Measure Y} (hT : MeasurePreserving T ν ν) {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    ν ((T : Y → Y)^[n] '' B) = ν B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

/-- **Finite general Alpern multitower realization over an exhaustive Kakutani skyscraper**:
given a finite atomless measure space `(Y, ν)`, `T : Y ≃ᵐ Y` preserving `ν`, a nonempty finite set
`s : Finset ι` of tower heights `h : ι → ℕ` (`∀ i ∈ s, 1 ≤ h i`) and positive shares `b : ι → ℝ`
(`∑ i ∈ s, b i = 1`) with tiling threshold `M : ℕ`, any exhaustive set `S` with
`M ≤ firstReturnTime T S y` on `S` yields measurable bases `B : ι → Set Y` (empty outside `s`) whose
tower levels `{T^[k] '' B i | i ∈ s, k < h i}` are **strictly pairwise disjoint**, cover `Y`
mod `ν`, and satisfy `(h i : ℝ≥0∞) * ν (B i) = ENNReal.ofReal (b i) * ν univ`. -/
theorem exists_finset_alpern_tower_of_kakutani {Y ι : Type*} [MeasurableSpace Y]
    {T : Y ≃ᵐ Y} {ν : Measure Y} [IsFiniteMeasure ν] [IsAtomless ν]
    (hT : MeasurePreserving T ν ν) (s : Finset ι) (h : ι → ℕ)
    (hh : ∀ i ∈ s, 1 ≤ h i) (b : ι → ℝ) (hb_pos : ∀ i ∈ s, 0 < b i)
    (hb_sum : ∑ i ∈ s, b i = 1) (M : ℕ)
    (htil : ∀ l : ℕ, M ≤ l → ∃ (R : ℕ) (wt : Fin R → ℝ) (J : Fin R → ι → Finset ℕ),
      (∀ r, 0 ≤ wt r) ∧ (∑ r, wt r = 1) ∧
      (∀ r, Dynamics.IsFinsetWordTiling s h l (J r)) ∧
      (∀ i ∈ s, ∑ r, wt r * (((J r i).card * h i : ℕ) : ℝ) = (l : ℝ) * b i))
    {S : Set Y} (hS : IsExhaustiveSet T ν S)
    (hS_ret : ∀ y ∈ S, (M : ℕ∞) ≤ firstReturnTime T S y) :
    ∃ B : ι → Set Y,
      (∀ i, MeasurableSet (B i)) ∧
      (∀ _i ∉ s, B _i = ∅) ∧
      (∀ i₁ ∈ s, ∀ i₂ ∈ s, ∀ k₁ < h i₁, ∀ k₂ < h i₂,
        (i₁ ≠ i₂ ∨ k₁ ≠ k₂) →
        Disjoint ((T : Y → Y)^[k₁] '' B i₁) ((T : Y → Y)^[k₂] '' B i₂)) ∧
      ν (Set.univ \ ⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) = 0 ∧
      (∀ i ∈ s, (h i : ℝ≥0∞) * ν (B i) = ENNReal.ofReal (b i) * ν Set.univ) := by
  classical
  have hslice_ge : ∀ l : ℕ, (returnTimeSlice T S l).Nonempty → M ≤ l := fun l ⟨y, hy⟩ ↦ by
    have h1 : (M : ℕ∞) ≤ firstReturnTime T S y := hS_ret y hy.1
    rw [hy.2] at h1
    exact Nat.cast_le.mp h1
  let U := {l : ℕ // (returnTimeSlice T S l).Nonempty}
  have hsplit : ∀ u : U,
      ∃ (R : ℕ) (wt : Fin R → ℝ) (J : Fin R → ι → Finset ℕ) (A : Fin R → Set Y),
        (∀ r, 0 ≤ wt r) ∧ (∑ r, wt r = 1) ∧
        (∀ r, Dynamics.IsFinsetWordTiling s h u.val (J r)) ∧
        (∀ i ∈ s, ∑ r, wt r * (((J r i).card * h i : ℕ) : ℝ) = (u.val : ℝ) * b i) ∧
        (∀ r, MeasurableSet (A r)) ∧ Pairwise (Disjoint on A) ∧
        (⋃ r, A r) = returnTimeSlice T S u.val ∧
        ∀ r, ν (A r) = ENNReal.ofReal (wt r) * ν (returnTimeSlice T S u.val) := fun u ↦ by
    obtain ⟨R, wt, J, hwt, hsum, hJt, hbal⟩ := htil u.val (hslice_ge u.val u.property)
    have hR_ne : (Finset.univ : Finset (Fin R)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hsum
    have hsum_t : ∑ r ∈ (Finset.univ : Finset (Fin R)),
        ENNReal.ofReal (wt r) * ν (returnTimeSlice T S u.val) = ν (returnTimeSlice T S u.val) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hwt r,
        hsum, ENNReal.ofReal_one, one_mul]
    obtain ⟨A, hAm, hAdisj, hAunion, hAmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
        (measurableSet_returnTimeSlice T.measurable hS.1 u.val) (measure_lt_top ν _) hR_ne hsum_t
    refine ⟨R, wt, J, A, hwt, hsum, hJt, hbal,
      fun r ↦ hAm r (Finset.mem_univ r),
      fun r₁ r₂ hne ↦ hAdisj (Finset.mem_univ r₁) (Finset.mem_univ r₂) hne,
      by simpa using hAunion, fun r ↦ hAmeas r (Finset.mem_univ r)⟩
  choose R wt J A hwt _ hJt hbal hAm hAdisj hAunion hAmeas using hsplit
  have hA_sub : ∀ u r, A u r ⊆ returnTimeSlice T S u.val := fun u r ↦ by
    rw [← hAunion u]; exact subset_iUnion (A u) r
  have hcell_disj : ∀ {u₁ u₂ : U} {r₁ : Fin (R u₁)} {r₂ : Fin (R u₂)} {j₁ j₂ : ℕ},
      j₁ < u₁.val → j₂ < u₂.val → (u₁ ≠ u₂ ∨ j₁ ≠ j₂ ∨ (∃ h : u₁ = u₂, h ▸ r₁ ≠ r₂)) →
      Disjoint ((T : Y → Y)^[j₁] '' A u₁ r₁) ((T : Y → Y)^[j₂] '' A u₂ r₂) := by
    intro u₁ u₂ r₁ r₂ j₁ j₂ hj₁ hj₂ hne
    rcases hne with hu | hj | ⟨rfl, hr⟩
    · have hp_ne : (⟨u₁.val, ⟨j₁, hj₁⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₂.val, ⟨j₂, hj₂⟩⟩ := fun hEq ↦
        hu (Subtype.ext (congrArg Sigma.fst hEq))
      exact (pairwise_disjoint_kakutaniTower T.injective S hp_ne).mono
        (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₂ r₂))
    · have hp_ne : (⟨u₁.val, ⟨j₁, hj₁⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₂.val, ⟨j₂, hj₂⟩⟩ :=
        fun hEq ↦ hj <| by
        have hval := congrArg (fun p : Σ l : ℕ, Fin l ↦ p.2.val) hEq
        simpa using hval
      exact (pairwise_disjoint_kakutaniTower T.injective S hp_ne).mono
        (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₂ r₂))
    · by_cases hjeq : j₁ = j₂
      · subst hjeq
        exact Set.disjoint_image_of_injective (T.injective.iterate j₁) (hAdisj u₁ hr)
      · have hp_ne :
            (⟨u₁.val, ⟨j₁, hj₁⟩⟩ : Σ l : ℕ, Fin l) ≠ ⟨u₁.val, ⟨j₂, hj₂⟩⟩ := fun hEq ↦ hjeq <| by
          have hval := congrArg (fun p : Σ l : ℕ, Fin l ↦ p.2.val) hEq
          simpa using hval
        exact (pairwise_disjoint_kakutaniTower T.injective S hp_ne).mono
          (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₁ r₂))
  let B : ι → Set Y := fun i ↦
    ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ J u r i, (T : Y → Y)^[j] '' A u r
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun r ↦
      Finset.measurableSet_biUnion (J u r i) fun j _ ↦ measurableSet_image_iterate T j (hAm u r)
  have hB_empty : ∀ i ∉ s, B i = ∅ := fun i hi ↦ by
    simp [B, (hJt _ _).2.1 i hi]
  have himg_B : ∀ i k, (T : Y → Y)^[k] '' B i =
      ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ J u r i, (T : Y → Y)^[j + k] '' A u r := fun i k ↦ by
    simp only [B, Set.image_iUnion, ← Set.image_comp, ← Function.iterate_add, add_comm k]
  have hB_disj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, ∀ k₁ < h i₁, ∀ k₂ < h i₂,
      (i₁ ≠ i₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : Y → Y)^[k₁] '' B i₁) ((T : Y → Y)^[k₂] '' B i₂) := by
    intro i₁ hi₁ i₂ hi₂ k₁ hk₁ k₂ hk₂ hne
    rw [himg_B i₁ k₁, himg_B i₂ k₂]
    refine Set.disjoint_iUnion_left.mpr fun u₁ ↦ Set.disjoint_iUnion_left.mpr fun r₁ ↦
      Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦
      Set.disjoint_iUnion_right.mpr fun u₂ ↦ Set.disjoint_iUnion_right.mpr fun r₂ ↦
      Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦ ?_
    have hj₁_lt : j₁ + k₁ < u₁.val := lt_of_lt_of_le (Nat.add_lt_add_left hk₁ j₁)
      ((hJt u₁ r₁).2.2.1 i₁ hi₁ j₁ hj₁)
    have hj₂_lt : j₂ + k₂ < u₂.val := lt_of_lt_of_le (Nat.add_lt_add_left hk₂ j₂)
      ((hJt u₂ r₂).2.2.1 i₂ hi₂ j₂ hj₂)
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hr : r₁ = r₂
      · subst hr
        by_cases hjk : j₁ + k₁ = j₂ + k₂
        · exfalso
          obtain ⟨_, _, huniq⟩ := (hJt u₁ r₁).2.2.2 (j₁ + k₁) hj₁_lt
          have hEq := (huniq ⟨i₁, j₁⟩ ⟨hi₁, hj₁, Nat.le_add_right j₁ k₁,
            Nat.add_lt_add_left hk₁ j₁⟩).trans
            (huniq ⟨i₂, j₂⟩ ⟨hi₂, hj₂, hjk ▸ Nat.le_add_right j₂ k₂,
              hjk ▸ Nat.add_lt_add_left hk₂ j₂⟩).symm
          cases hEq
          rcases hne with hne | hne
          · exact hne rfl
          · omega
        · exact hcell_disj hj₁_lt hj₂_lt (Or.inr (Or.inl hjk))
      · exact hcell_disj hj₁_lt hj₂_lt (Or.inr (Or.inr ⟨rfl, hr⟩))
    · exact hcell_disj hj₁_lt hj₂_lt (Or.inl hu)
  have hB_cov : ν (Set.univ \ ⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) = 0 := by
    refine measure_mono_null ?_ (hT.measure_compl_iUnion_kakutaniTower_eq_zero hS)
    rintro y ⟨_, hy⟩
    refine ⟨trivial, fun hK ↦ hy ?_⟩
    rcases mem_iUnion.mp hK with ⟨⟨l, ⟨mval, hm_lt⟩⟩, x, hxS, rfl⟩
    let u : U := ⟨l, ⟨x, hxS⟩⟩
    have hxA : x ∈ ⋃ r : Fin (R u), A u r := (hAunion u).symm ▸ hxS
    rcases mem_iUnion.mp hxA with ⟨r, hxr⟩
    obtain ⟨⟨i, j⟩, ⟨hi, hj, hle, hlt⟩, _⟩ := (hJt u r).2.2.2 mval hm_lt
    dsimp only at hi hj hle hlt
    have hmj_lt : mval - j < h i := by omega
    have hmj_eq : j + (mval - j) = mval := by omega
    refine mem_iUnion₂.mpr ⟨i, hi, mem_iUnion₂.mpr ⟨mval - j, Finset.mem_range.mpr hmj_lt, ?_⟩⟩
    rw [himg_B i (mval - j)]
    refine mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨j, hj, ?_⟩⟩⟩
    exact ⟨x, hxr, by rw [hmj_eq]⟩
  let Tsum : ℝ≥0∞ := ∑' u : U, (u.val : ℝ≥0∞) * ν (returnTimeSlice T S u.val)
  have hB_tsum : ∀ i ∈ s, (h i : ℝ≥0∞) * ν (B i) = ENNReal.ofReal (b i) * Tsum := by
    intro i hi
    have hi_pos : 0 < h i := hh i hi
    have hdisj_u : Pairwise (Disjoint on fun u : U ↦
        ⋃ r : Fin (R u), ⋃ j ∈ J u r i, (T : Y → Y)^[j] '' A u r) := fun u₁ u₂ hu ↦
      Set.disjoint_iUnion_left.mpr fun r₁ ↦ Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦
        Set.disjoint_iUnion_right.mpr fun r₂ ↦ Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦
          hcell_disj
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u₁ r₁).2.2.1 i hi j₁ hj₁))
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u₂ r₂).2.2.1 i hi j₂ hj₂))
            (Or.inl hu)
    have hm_u : ∀ u : U, MeasurableSet
        (⋃ r : Fin (R u), ⋃ j ∈ J u r i, (T : Y → Y)^[j] '' A u r) := fun u ↦
      MeasurableSet.iUnion fun r ↦ Finset.measurableSet_biUnion (J u r i) fun j _ ↦
        measurableSet_image_iterate T j (hAm u r)
    have hνB : ν (B i) = ∑' u : U, ∑ r : Fin (R u), ((J u r i).card : ℝ≥0∞) * ν (A u r) := by
      rw [measure_iUnion hdisj_u hm_u]
      refine tsum_congr fun u ↦ ?_
      have hdisj_r : Pairwise (Disjoint on fun r : Fin (R u) ↦
          ⋃ j ∈ J u r i, (T : Y → Y)^[j] '' A u r) := fun r₁ r₂ hr ↦
        Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦ Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦
          hcell_disj
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u r₁).2.2.1 i hi j₁ hj₁))
            (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u r₂).2.2.1 i hi j₂ hj₂))
            (Or.inr (Or.inr ⟨rfl, hr⟩))
      have hm_r : ∀ r : Fin (R u), MeasurableSet (⋃ j ∈ J u r i, (T : Y → Y)^[j] '' A u r) :=
        fun r ↦ Finset.measurableSet_biUnion (J u r i) fun j _ ↦
          measurableSet_image_iterate T j (hAm u r)
      rw [measure_iUnion hdisj_r hm_r, tsum_fintype]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [measure_biUnion_finset
        (fun j₁ hj₁ j₂ hj₂ hne ↦ hcell_disj
          (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u r).2.2.1 i hi j₁ hj₁))
          (lt_of_lt_of_le (Nat.lt_add_of_pos_right hi_pos) ((hJt u r).2.2.1 i hi j₂ hj₂))
          (Or.inr (Or.inl hne)))
        (fun j _ ↦ measurableSet_image_iterate T j (hAm u r))]
      simp [measurePreserving_image_iterate hT (hAm u r)]
    rw [hνB, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    have hinner : (h i : ℝ≥0∞) * ∑ r : Fin (R u), ((J u r i).card : ℝ≥0∞) * ν (A u r) =
        ENNReal.ofReal (∑ r : Fin (R u), wt u r * (((J u r i).card * h i : ℕ) : ℝ)) *
          ν (returnTimeSlice T S u.val) := by
      have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin (R u))),
          0 ≤ wt u r * (((J u r i).card * h i : ℕ) : ℝ) :=
        fun r _ ↦ mul_nonneg (hwt u r) (Nat.cast_nonneg _)
      rw [ENNReal.ofReal_sum_of_nonneg hterm_nn, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hAmeas u r, ENNReal.ofReal_mul (hwt u r), ENNReal.ofReal_natCast, Nat.cast_mul]
      ring
    rw [hinner, hbal u i hi, ENNReal.ofReal_mul (Nat.cast_nonneg u.val), ENNReal.ofReal_natCast]
    ring
  have hTsum_eq : Tsum = ν Set.univ := by
    have hU_meas : MeasurableSet (⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) :=
      Finset.measurableSet_biUnion s fun i _ ↦
        Finset.measurableSet_biUnion (Finset.range (h i)) fun k _ ↦
          measurableSet_image_iterate T k (hBm i)
    have huniv_eq : ν Set.univ =
        ν (⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) := by
      have hsp := measure_sdiff (subset_univ _) hU_meas.nullMeasurableSet (measure_ne_top ν _)
      rw [hB_cov] at hsp
      exact le_antisymm (tsub_eq_zero_iff_le.mp hsp.symm) (measure_mono (subset_univ _))
    have hbiu_eq : ν (⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) =
        ∑ i ∈ s, (h i : ℝ≥0∞) * ν (B i) := by
      rw [measure_biUnion_finset
        (fun i₁ hi₁ i₂ hi₂ hne ↦ Set.disjoint_iUnion₂_left.mpr fun k₁ hk₁ ↦
          Set.disjoint_iUnion₂_right.mpr fun k₂ hk₂ ↦
          hB_disj i₁ hi₁ i₂ hi₂ k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂)
            (Or.inl hne))
        (fun i _ ↦ Finset.measurableSet_biUnion (Finset.range (h i)) fun k _ ↦
          measurableSet_image_iterate T k (hBm i))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [measure_biUnion_finset
        (fun k₁ hk₁ k₂ hk₂ hne ↦
          hB_disj i hi i hi k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) (Or.inr hne))
        (fun k _ ↦ measurableSet_image_iterate T k (hBm i))]
      simp [measurePreserving_image_iterate hT (hBm i)]
    calc
      Tsum = 1 * Tsum := (one_mul Tsum).symm
      _ = ENNReal.ofReal (∑ i ∈ s, b i) * Tsum := by rw [hb_sum, ENNReal.ofReal_one]
      _ = (∑ i ∈ s, ENNReal.ofReal (b i)) * Tsum := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ (hb_pos i hi).le]
      _ = ∑ i ∈ s, ENNReal.ofReal (b i) * Tsum := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, (h i : ℝ≥0∞) * ν (B i) := Finset.sum_congr rfl fun i hi ↦ (hB_tsum i hi).symm
      _ = ν Set.univ := (huniv_eq.trans hbiu_eq).symm
  exact ⟨B, hBm, hB_empty, hB_disj, hB_cov, fun i hi ↦ (hB_tsum i hi).trans (hTsum_eq ▸ rfl)⟩

/-- **Finite general Alpern multitower theorem**: on a countably separated finite atomless measure
space `(Y, ν)` with aperiodic measure-preserving `T : Y ≃ᵐ Y`, any nonempty `s : Finset ι`
of positive tower heights `h : ι → ℕ` (`s.gcd h = 1`) and positive measure shares `b : ι → ℝ`
(`∑ i ∈ s, b i = 1`) admits measurable bases `B : ι → Set Y` whose tower levels
`{T^[k] '' B i | i ∈ s, k < h i}` are strictly pairwise disjoint, cover `Y` mod `ν`, and satisfy
`(h i : ℝ≥0∞) * ν (B i) = ENNReal.ofReal (b i) * ν Set.univ`. -/
theorem exists_finset_alpern_tower {Y ι : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y]
    {T : Y ≃ᵐ Y} {ν : Measure Y} [IsFiniteMeasure ν]
    (hT : MeasurePreserving T ν ν) [IsAperiodic T ν]
    (s : Finset ι) (hs : s.Nonempty) (h : ι → ℕ) (hh : ∀ i ∈ s, 1 ≤ h i) (hgcd : s.gcd h = 1)
    (b : ι → ℝ) (hb_pos : ∀ i ∈ s, 0 < b i) (hb_sum : ∑ i ∈ s, b i = 1) :
    ∃ B : ι → Set Y,
      (∀ i, MeasurableSet (B i)) ∧
      (∀ _i ∉ s, B _i = ∅) ∧
      (∀ i₁ ∈ s, ∀ i₂ ∈ s, ∀ k₁ < h i₁, ∀ k₂ < h i₂,
        (i₁ ≠ i₂ ∨ k₁ ≠ k₂) →
        Disjoint ((T : Y → Y)^[k₁] '' B i₁) ((T : Y → Y)^[k₂] '' B i₂)) ∧
      ν (Set.univ \ ⋃ i ∈ s, ⋃ k ∈ Finset.range (h i), (T : Y → Y)^[k] '' B i) = 0 ∧
      (∀ i ∈ s, (h i : ℝ≥0∞) * ν (B i) = ENNReal.ofReal (b i) * ν Set.univ) := by
  have : IsAtomless ν := IsAperiodic.isAtomless hT
  obtain ⟨M, _, htil⟩ :=
    Dynamics.exists_convex_comb_finsetWordTiling s hs h hh hgcd b hb_pos hb_sum
  obtain ⟨S, hS_exh, hS_ret⟩ := hT.exists_isExhaustiveSet_le_firstReturnTime M
  exact exists_finset_alpern_tower_of_kakutani hT s h hh b hb_pos hb_sum M htil hS_exh hS_ret

end FiniteGeneralAlpern

end MeasureTheory
