module

public import PaperLib.Statistics.Resampling.MovingBlockBootstrap

import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite-Sample Rademacher Symmetrization and Monotone Dyadic Chaining

This module proves finite-sample Rademacher moment bounds, a universal monotone dyadic chaining
maximal inequality, Giné–Zinn symmetrization for i.i.d. uniform draws on `Fin p → Fin N` and
`ProbabilityTheory.MBBDraw`, and $p$-independent $L^2$ and $L^1$ uniform cell-supremum bounds for
monotone empirical block-count processes on intervals $[a, b) \subseteq [-\infty, \infty]$.

All universal constants are explicit and completely independent of the block count $p$, the sample
length $n$, the block length $l$, and the number of jump points in the cell.

## Main declarations

- `ProbabilityTheory.sum_rademacher_sq`, `ProbabilityTheory.sum_rademacher_pow_four_le`:
  exact second-moment identity and Khintchine fourth-moment bound for Rademacher linear forms on
  `Fin p → Bool`.
- `ProbabilityTheory.avg_rademacher_sup_monotone_sq_le`,
  `ProbabilityTheory.avg_rademacher_sup_monotone_le`:
  dimension-free $L^2$ and $L^1$ Rademacher maximal inequalities for finite monotone vector
  families, with explicit universal constants `305` and `18` (`Real.sqrt 305 < 18`).
- `ProbabilityTheory.sum_centered_sup_monotone_sq_le`:
  Giné–Zinn symmetrization and monotone chaining $L^2$ bound for centered i.i.d. uniform sums over
  `Fin p → Fin N`, with constant `1220` (`= 4 * 305`).
- `ProbabilityTheory.integral_mbbUnifProb_finset_sup_monotone_sq_le`,
  `ProbabilityTheory.integral_mbbUnifProb_finset_sup_monotone_le`:
  $p$-independent $L^2$ and $L^1$ bounds for `Finset`-suprema of centered monotone processes under
  `ProbabilityTheory.mbbUnifProb`.
- `ProbabilityTheory.integral_mbbUnifProb_sup_monotone_cell_sq_le`,
  `ProbabilityTheory.integral_mbbUnifProb_sup_monotone_cell_le`:
  $p$-independent $L^2$ and $L^1$ bounds for the `sSup` over all $x \in [a, b)$ of centered
  monotone processes taking finitely many values on $[a, b)$ under `ProbabilityTheory.mbbUnifProb`,
  with explicit universal constants `1220` and `35` (`Real.sqrt 1220 < 35`).
- `ProbabilityTheory.integral_mbbUnifProb_sSup_indicator_cell_sq_le`,
  `ProbabilityTheory.integral_mbbUnifProb_sSup_indicator_cell_le`:
  specialization to moving-block-bootstrap cell indicator counts
  $f_i(x) = \sum_{s < l} \mathbf{1}_{\{a < Y(i + s) \le x\}}$ on $[a, b)$, with $L^2$ and $L^1$
  uniform cell-supremum bounds controlled by the block cell-total counts.
- `ProbabilityTheory.rademacher_moments_two_witness`,
  `ProbabilityTheory.avg_rademacher_sup_monotone_pos_witness`:
  nontrivial positive witnesses for $p = 2$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Rademacher 2nd and 4th Moment Bounds -/

section RademacherMoments

private lemma card_fin_bool (p : ℕ) : (Fintype.card (Fin p → Bool) : ℝ) = (2 : ℝ) ^ p := by simp

private lemma sum_fin_succ_bool (p : ℕ) (f : (Fin (p + 1) → Bool) → ℝ) :
    ∑ ε : Fin (p + 1) → Bool, f ε = ∑ ε : Fin p → Bool,
      (f (Fin.cons (α := fun _ ↦ Bool) true ε) + f (Fin.cons (α := fun _ ↦ Bool) false ε)) := by
  have heq : ∑ ε : Fin (p + 1) → Bool, f ε =
      ∑ q : Bool × (Fin p → Bool), f (Fin.cons (α := fun _ ↦ Bool) q.1 q.2) := by
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) ↦ Bool)).sum_comp]; rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ε _ ↦ Fintype.sum_bool _

/-- Exact second-moment identity for Rademacher linear forms on `Fin p → Bool`:
$\sum_{\varepsilon \in \{\pm 1\}^p} (\sum_{r} \varepsilon_r a_r)^2 = 2^p \sum_r a_r^2$. -/
theorem sum_rademacher_sq (p : ℕ) (a : Fin p → ℝ) :
    ∑ ε : Fin p → Bool, (∑ r : Fin p, if ε r then a r else -a r) ^ 2 =
      (2 : ℝ) ^ p * ∑ r : Fin p, (a r) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_fin_succ_bool]
    have hpair : ∀ ε : Fin p → Bool,
        (∑ r : Fin (p + 1), if Fin.cons (α := fun _ ↦ Bool) true ε r then a r else -a r) ^ 2 +
        (∑ r : Fin (p + 1), if Fin.cons (α := fun _ ↦ Bool) false ε r then a r else -a r) ^ 2 =
        2 * (a 0) ^ 2 + 2 * (∑ i : Fin p, if ε i then a i.succ else -a i.succ) ^ 2 := fun ε ↦ by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hpair]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fin_bool p,
      ← Finset.mul_sum, ih (fun i ↦ a i.succ), Fin.sum_univ_succ, pow_succ' (2 : ℝ) p]
    ring

/-- Khintchine fourth-moment inequality for Rademacher linear forms on `Fin p → Bool`:
$\sum_{\varepsilon \in \{\pm 1\}^p} (\sum_r \varepsilon_r a_r)^4
\le 3 \cdot 2^p (\sum_r a_r^2)^2$. -/
theorem sum_rademacher_pow_four_le (p : ℕ) (a : Fin p → ℝ) :
    ∑ ε : Fin p → Bool, (∑ r : Fin p, if ε r then a r else -a r) ^ 4 ≤
      3 * (2 : ℝ) ^ p * (∑ r : Fin p, (a r) ^ 2) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_fin_succ_bool]
    have hpair : ∀ ε : Fin p → Bool,
        (∑ r : Fin (p + 1), if Fin.cons (α := fun _ ↦ Bool) true ε r then a r else -a r) ^ 4 +
        (∑ r : Fin (p + 1), if Fin.cons (α := fun _ ↦ Bool) false ε r then a r else -a r) ^ 4 =
        (2 * (a 0) ^ 4 +
          12 * (a 0) ^ 2 * (∑ i : Fin p, if ε i then a i.succ else -a i.succ) ^ 2) +
          2 * (∑ i : Fin p, if ε i then a i.succ else -a i.succ) ^ 4 := fun ε ↦ by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hpair]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_fin_bool p, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_rademacher_sq p (fun i ↦ a i.succ)]
    have h2 : 2 * ∑ x : Fin p → Bool, (∑ i : Fin p, if x i then a i.succ else -a i.succ) ^ 4 ≤
        2 * (3 * (2 : ℝ) ^ p * (∑ r : Fin p, (a r.succ) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (ih (fun i ↦ a i.succ)) zero_le_two
    rw [Fin.sum_univ_succ, pow_succ' (2 : ℝ) p]
    have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
    nlinarith [sq_nonneg ((a 0) ^ 2)]

end RademacherMoments

/-! ### 2. Piecewise-Linear Curve Parameterization and Dyadic Chaining -/

section MonotoneChainingInternals

private lemma fin_sum_sub_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ s : Fin n, (g s.succ - g s.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => rw [show Fin.last 0 = (0 : Fin 1) from rfl, sub_self]; exact Fintype.sum_empty _
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin k, (g i.castSucc.succ - g i.castSucc.castSucc)) =
        ∑ i : Fin k, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [h1, ih (fun i ↦ g i.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma fin_sum_Ico_sub_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    ∑ s : Fin n, (if s.val < k.val then g s.succ - g s.castSucc else 0) = g k - g 0 := by
  induction n with
  | zero => fin_cases k; simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hk : k = Fin.last (q + 1)
    · subst hk
      have h1 : (∑ x : Fin q, if x.castSucc.val < (Fin.last (q + 1)).val then
          g x.castSucc.succ - g x.castSucc.castSucc else 0) =
          ∑ x : Fin q, (g x.succ.castSucc - g x.castSucc.castSucc) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_last]; omega), Fin.castSucc_succ]
      rw [h1, fin_sum_sub_telescope (fun i : Fin (q + 1) ↦ g i.castSucc),
        ite_eq_left (by simp), Fin.castSucc_zero, Fin.succ_last]
      ring
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have h1 : (∑ x : Fin q, if x.castSucc.val < k'.castSucc.val then
          g x.castSucc.succ - g x.castSucc.castSucc else 0) =
          ∑ x : Fin q, (if x.val < k'.val then g x.succ.castSucc - g x.castSucc.castSucc else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [Fin.val_castSucc, Fin.castSucc_succ]
      rw [h1, ih (fun i : Fin (q + 1) ↦ g i.castSucc) k',
        ite_eq_right (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
        Fin.castSucc_zero, add_zero]

private noncomputable def monoPiecewiseCurve {m p : ℕ}
    (v : Fin (m + 2) → Fin p → ℝ) (t : Fin (m + 2) → ℝ) (u : ℝ) (r : Fin p) : ℝ :=
  if u ≤ 0 then 0
  else ∑ s : Fin (m + 1), if t s.succ ≤ t s.castSucc then 0 else
    (min (max u (t s.castSucc)) (t s.succ) - t s.castSucc) /
      (t s.succ - t s.castSucc) * (v s.succ r - v s.castSucc r)

private lemma monoPiecewiseCurve_of_nonneg {m p : ℕ}
    {v : Fin (m + 2) → Fin p → ℝ} {t : Fin (m + 2) → ℝ}
    (ht_mono : Monotone t) (ht0 : t 0 = 0) {u : ℝ} (hu : 0 ≤ u) (r : Fin p) :
    monoPiecewiseCurve v t u r = ∑ s : Fin (m + 1), if t s.succ ≤ t s.castSucc then 0 else
      (min (max u (t s.castSucc)) (t s.succ) - t s.castSucc) /
        (t s.succ - t s.castSucc) * (v s.succ r - v s.castSucc r) := by
  unfold monoPiecewiseCurve
  split_ifs with hle
  · obtain rfl : u = 0 := le_antisymm hle hu
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hts
    · rfl
    · rw [max_eq_right (ht0 ▸ ht_mono (Fin.zero_le _)), min_eq_left (not_le.mp hts).le,
        sub_self, zero_div, zero_mul]
  · rfl

private lemma monoPiecewiseCurve_sub_nonneg {m p : ℕ}
    {v : Fin (m + 2) → Fin p → ℝ} {t : Fin (m + 2) → ℝ}
    (hv_mono : ∀ s : Fin (m + 1), ∀ r : Fin p, v s.castSucc r ≤ v s.succ r)
    (ht_mono : Monotone t) (ht0 : t 0 = 0)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (r : Fin p) :
    0 ≤ monoPiecewiseCurve v t u₂ r - monoPiecewiseCurve v t u₁ r := by
  rw [monoPiecewiseCurve_of_nonneg ht_mono ht0 (hu₁.trans hu) r,
    monoPiecewiseCurve_of_nonneg ht_mono ht0 hu₁ r, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs with hts
  · simp
  · have hpos : 0 < t s.succ - t s.castSucc := sub_pos.mpr (not_le.mp hts)
    have hmin_le := min_le_min_right (t s.succ) (max_le_max_right (t s.castSucc) hu)
    rw [← sub_mul, ← sub_div]
    exact mul_nonneg (div_nonneg (by linarith) hpos.le) (sub_nonneg.mpr (hv_mono s r))

private lemma monoPiecewiseCurve_apply_node {m p : ℕ}
    {v : Fin (m + 2) → Fin p → ℝ} {t : Fin (m + 2) → ℝ}
    (hv0 : ∀ r : Fin p, v 0 r = 0) (ht_mono : Monotone t) (ht0 : t 0 = 0)
    (ht_eq : ∀ s : Fin (m + 1), t s.succ ≤ t s.castSucc →
      ∀ r : Fin p, v s.succ r = v s.castSucc r)
    (k : Fin (m + 2)) (r : Fin p) :
    monoPiecewiseCurve v t (t k) r = v k r := by
  rw [monoPiecewiseCurve_of_nonneg ht_mono ht0 (ht0 ▸ ht_mono (Fin.zero_le k)) r]
  have hterm : ∀ s : Fin (m + 1), (if t s.succ ≤ t s.castSucc then 0 else
      (min (max (t k) (t s.castSucc)) (t s.succ) - t s.castSucc) /
        (t s.succ - t s.castSucc) * (v s.succ r - v s.castSucc r)) =
      if s.val < k.val then v s.succ r - v s.castSucc r else 0 := fun s ↦ by
    have hts_le : t s.castSucc ≤ t s.succ := ht_mono (Fin.castSucc_le_succ s)
    by_cases hlt : s.val < k.val
    · have htk_ge : t s.succ ≤ t k := ht_mono hlt
      split_ifs with hts
      · rw [ht_eq s hts r, sub_self]
      · rw [max_eq_left (hts_le.trans htk_ge), min_eq_right htk_ge,
          div_self (sub_pos.mpr (not_le.mp hts)).ne', one_mul]
    · have htk_le : t k ≤ t s.castSucc := ht_mono (Nat.le_of_not_lt hlt)
      split_ifs with hts
      · rfl
      · rw [max_eq_right htk_le, min_eq_left hts_le, sub_self, zero_div, zero_mul]
  simp_rw [hterm]
  rw [fin_sum_Ico_sub_telescope (fun j ↦ v j r) k, hv0 r, sub_zero]

private lemma monoPiecewiseCurve_sub_le {m p : ℕ}
    {v : Fin (m + 2) → Fin p → ℝ} {t : Fin (m + 2) → ℝ}
    (hv0 : ∀ r : Fin p, v 0 r = 0)
    (hv_mono : ∀ s : Fin (m + 1), ∀ r : Fin p, v s.castSucc r ≤ v s.succ r)
    (ht_mono : Monotone t) (ht0 : t 0 = 0)
    (ht_eq : ∀ s : Fin (m + 1), t s.succ ≤ t s.castSucc →
      ∀ r : Fin p, v s.succ r = v s.castSucc r)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (r : Fin p) :
    monoPiecewiseCurve v t u₂ r - monoPiecewiseCurve v t u₁ r ≤ v (Fin.last (m + 1)) r := by
  have h1 : 0 ≤ monoPiecewiseCurve v t u₁ r := by
    have := monoPiecewiseCurve_sub_nonneg hv_mono ht_mono ht0 le_rfl hu₁ r
    simpa [monoPiecewiseCurve] using this
  have h2 : monoPiecewiseCurve v t u₂ r ≤ monoPiecewiseCurve v t (t (Fin.last (m + 1))) r := by
    rw [monoPiecewiseCurve_of_nonneg ht_mono ht0 (hu₁.trans hu) r,
      monoPiecewiseCurve_of_nonneg ht_mono ht0 (ht0 ▸ ht_mono (Fin.zero_le _)) r]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with hts
    · exact le_rfl
    · have hpos : 0 < t s.succ - t s.castSucc := sub_pos.mpr (not_le.mp hts)
      have hlast_ge : t s.succ ≤ t (Fin.last (m + 1)) := ht_mono (Fin.le_last _)
      rw [max_eq_left ((ht_mono (Fin.castSucc_le_succ s)).trans hlast_ge), min_eq_right hlast_ge]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub_right (min_le_right _ _) _) hpos.le)
        (sub_nonneg.mpr (hv_mono s r))
  rw [monoPiecewiseCurve_apply_node hv0 ht_mono ht0 ht_eq (Fin.last (m + 1)) r] at h2
  linarith

private lemma monoPiecewiseCurve_weighted_increment {m p : ℕ}
    {v : Fin (m + 2) → Fin p → ℝ} {w : Fin p → ℝ}
    (ht_mono : Monotone fun j : Fin (m + 2) ↦ ∑ r : Fin p, v j r * w r)
    (ht0 : ∑ r : Fin p, v 0 r * w r = 0)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ ∑ r : Fin p, v (Fin.last (m + 1)) r * w r) :
    ∑ r : Fin p,
        (monoPiecewiseCurve v (fun j ↦ ∑ r' : Fin p, v j r' * w r') u₂ r -
          monoPiecewiseCurve v (fun j ↦ ∑ r' : Fin p, v j r' * w r') u₁ r) * w r =
      u₂ - u₁ := by
  set t : Fin (m + 2) → ℝ := fun j ↦ ∑ r : Fin p, v j r * w r
  have ht0' : t 0 = 0 := ht0
  have hval : ∀ u : ℝ, 0 ≤ u → u ≤ t (Fin.last (m + 1)) →
      ∑ r : Fin p, monoPiecewiseCurve v t u r * w r = u := fun u hu0 hu_top ↦ by
    simp_rw [monoPiecewiseCurve_of_nonneg ht_mono ht0 hu0, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ s : Fin (m + 1), ∑ x : Fin p,
          (if t s.succ ≤ t s.castSucc then 0 else
            (min (max u (t s.castSucc)) (t s.succ) - t s.castSucc) /
              (t s.succ - t s.castSucc) * (v s.succ x - v s.castSucc x)) * w x =
        min u (t s.succ) - min u (t s.castSucc) := fun s ↦ by
      have hts_le : t s.castSucc ≤ t s.succ := ht_mono (Fin.castSucc_le_succ s)
      split_ifs with hts
      · simp [le_antisymm hts hts_le]
      · have hpos : t s.succ - t s.castSucc ≠ 0 := (sub_pos.mpr (not_le.mp hts)).ne'
        set c := (min (max u (t s.castSucc)) (t s.succ) - t s.castSucc) / (t s.succ - t s.castSucc)
        have hsum_x : ∑ x : Fin p, c * (v s.succ x - v s.castSucc x) * w x =
            c * (t s.succ - t s.castSucc) := by
          simp_rw [show ∀ x : Fin p, c * (v s.succ x - v s.castSucc x) * w x =
            c * (v s.succ x * w x - v s.castSucc x * w x) from fun _ ↦ by ring,
            ← Finset.mul_sum, Finset.sum_sub_distrib]
          rfl
        rw [hsum_x, div_mul_cancel₀ _ hpos]
        rcases le_total u (t s.castSucc) with hle | hge
        · rw [max_eq_right hle, min_eq_left hts_le, min_eq_left (hle.trans hts_le),
            min_eq_left hle, sub_self, sub_self]
        · rw [max_eq_left hge, min_eq_right hge]
    simp_rw [hstep]
    rw [fin_sum_sub_telescope (fun j ↦ min u (t j)), min_eq_left hu_top, ht0',
      min_eq_right hu0, sub_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hval u₂ (hu₁.trans hu) hu₂, hval u₁ hu₁ (hu.trans hu₂)]

private lemma monoPiecewiseCurve_continuous (m p : ℕ)
    (v : Fin (m + 2) → Fin p → ℝ) (t : Fin (m + 2) → ℝ)
    (ht_mono : Monotone t) (ht0 : t 0 = 0) (r : Fin p) :
    ContinuousOn (fun u ↦ monoPiecewiseCurve v t u r) (Set.Ici 0) := by
  refine ContinuousOn.congr ?_ (fun u (hu : 0 ≤ u) ↦ monoPiecewiseCurve_of_nonneg ht_mono ht0 hu r)
  refine continuousOn_finsetSum Finset.univ fun s _ ↦ ?_
  by_cases hts : t s.succ ≤ t s.castSucc
  · simp only [hts, ↓reduceIte]; exact continuousOn_const
  · simp only [hts, ↓reduceIte]
    exact (((((continuous_id.max continuous_const).min continuous_const).sub
      continuous_const).div_const _).mul continuous_const).continuousOn

private noncomputable def dyadicIdx (k : ℕ) (M u : ℝ) : ℕ :=
  min (2 ^ k - 1) (Nat.floor ((2 : ℝ) ^ k * u / M))

private lemma dyadicIdx_lt_two_pow (k : ℕ) (M u : ℝ) : dyadicIdx k M u < 2 ^ k := by
  have := Nat.two_pow_pos k
  exact (min_le_left _ _).trans_lt (by omega)

private lemma dyadicIdx_eq_floor_of_lt {M : ℝ} (hM : 0 < M) (k : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu_lt : u < M) :
    dyadicIdx k M u = Nat.floor ((2 : ℝ) ^ k * u / M) := by
  have ha_lt : (2 : ℝ) ^ k * u / M < ((2 ^ k : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hM, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left hu_lt (by positivity)
  rw [dyadicIdx]
  exact min_eq_right (Nat.le_sub_one_of_lt ((Nat.floor_lt (by positivity)).mpr ha_lt))

private lemma dyadicIdx_self {M : ℝ} (hM : 0 < M) (k : ℕ) :
    dyadicIdx k M M = 2 ^ k - 1 := by
  rw [dyadicIdx, mul_div_cancel_right₀ _ hM.ne',
    show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by simp, Nat.floor_natCast]
  exact min_eq_left (Nat.sub_le _ _)

private lemma dyadicIdx_succ_eq_or {M : ℝ} (hM : 0 < M) (k : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    dyadicIdx (k + 1) M u = 2 * dyadicIdx k M u ∨
      dyadicIdx (k + 1) M u = 2 * dyadicIdx k M u + 1 := by
  rcases lt_or_eq_of_le huM with hu_lt | rfl
  · rw [dyadicIdx_eq_floor_of_lt hM k hu0 hu_lt, dyadicIdx_eq_floor_of_lt hM (k + 1) hu0 hu_lt]
    set a := (2 : ℝ) ^ k * u / M
    have ha_nn : 0 ≤ a := by positivity
    rw [show (2 : ℝ) ^ (k + 1) * u / M = 2 * a by dsimp only [a]; rw [pow_succ']; ring]
    have hfl_lo : 2 * Nat.floor a ≤ Nat.floor (2 * a) := Nat.le_floor <| by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith [Nat.floor_le ha_nn]
    have hfl_hi : Nat.floor (2 * a) < 2 * Nat.floor a + 2 :=
      (Nat.floor_lt (by positivity)).mpr <| by push_cast; linarith [Nat.lt_floor_add_one a]
    omega
  · rw [dyadicIdx_self hM k, dyadicIdx_self hM (k + 1), pow_succ']
    right; have := Nat.two_pow_pos k; omega

private lemma dyadic_grid_dist_le {M : ℝ} (hM : 0 < M) (k : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    |u - (dyadicIdx k M u : ℝ) * M / (2 : ℝ) ^ k| ≤ M / (2 : ℝ) ^ k := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases lt_or_eq_of_le huM with hu_lt | rfl
  · rw [dyadicIdx_eq_floor_of_lt hM k hu0 hu_lt]
    set a := (2 : ℝ) ^ k * u / M
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ a)) hM.le
    have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one a).le hM.le
    dsimp only [a] at h1 h2
    rw [div_mul_cancel₀ _ hM.ne'] at h1 h2
    have hlo : (Nat.floor a : ℝ) * M / (2 : ℝ) ^ k ≤ u :=
      (div_le_iff₀ h2k_pos).mpr (by linarith)
    have hhi : u ≤ (Nat.floor a : ℝ) * M / (2 : ℝ) ^ k + M / (2 : ℝ) ^ k := by
      rw [← add_div, le_div_iff₀ h2k_pos]; linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [dyadicIdx_self hM k, Nat.cast_sub (Nat.two_pow_pos k), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, show u - ((2 : ℝ) ^ k - 1) * u / (2 : ℝ) ^ k = u / (2 : ℝ) ^ k by
        field_simp [h2k_pos.ne']; ring, abs_of_pos (div_pos hM h2k_pos)]

private lemma geom_two_inv_eighth_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ k ≤ 13 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr8 : r ^ 8 = (1 / 2 : ℝ) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hr_le : r ≤ 12 / 13 := by
    by_contra hgt
    have hpow8 : (12 / 13 : ℝ) ^ 8 < r ^ 8 :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) (by norm_num) (by norm_num)
    rw [hr8] at hpow8; norm_num at hpow8
  have hgeom : (1 - r) * ∑ k ∈ Finset.range K, r ^ k = 1 - r ^ K := by linarith [geom_sum_mul r K]
  have h1 : (1 / 13 : ℝ) * ∑ k ∈ Finset.range K, r ^ k ≤ 1 := calc
    (1 / 13 : ℝ) * ∑ k ∈ Finset.range K, r ^ k
      ≤ (1 - r) * ∑ k ∈ Finset.range K, r ^ k := mul_le_mul_of_nonneg_right (by linarith)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _)
    _ = 1 - r ^ K := hgeom
    _ ≤ 1 := by linarith [pow_nonneg hr_pos.le K]
  linarith

private lemma avg_sq_le_of_fintype {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  rw [mul_pow]
  calc (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i : ι, f i) ^ 2
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((∑ i : ι, (f i) ^ 2) * (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by field_simp [hcard_pos.ne']

private noncomputable def rademacherRawCurve {p : ℕ} (V : ℝ → Fin p → ℝ)
    (ε : Fin p → Bool) (u : ℝ) : ℝ :=
  ∑ r : Fin p, if ε r then V u r else -V u r

private noncomputable def rademacherDyadicStepMax {p : ℕ} (V : ℝ → Fin p → ℝ) (M : ℝ)
    (k : ℕ) (ε : Fin p → Bool) : ℝ :=
  Real.sqrt (Real.sqrt (∑ i ∈ Finset.range (2 ^ (k + 1)),
    (rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
      rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4))

private lemma abs_rademacherRawCurve_dyadic_step_le {p : ℕ} (V : ℝ → Fin p → ℝ)
    {M : ℝ} (hM_pos : 0 < M) (k : ℕ) (ε : Fin p → Bool) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    |rademacherRawCurve V ε ((dyadicIdx (k + 1) M u : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
      rademacherRawCurve V ε ((dyadicIdx k M u : ℝ) * M / (2 : ℝ) ^ k)| ≤
      rademacherDyadicStepMax V M k ε := by
  rcases dyadicIdx_succ_eq_or hM_pos k hu0 huM with heven | hodd
  · rw [show ((dyadicIdx (k + 1) M u : ℝ) * M / (2 : ℝ) ^ (k + 1)) =
        ((dyadicIdx k M u : ℝ) * M / (2 : ℝ) ^ k) by
      rw [heven, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
      field_simp [(show (2 : ℝ) ^ k ≠ 0 by positivity)], sub_self, abs_zero]
    exact Real.sqrt_nonneg _
  · set i := 2 * dyadicIdx k M u
    have hi_mem : i ∈ Finset.range (2 ^ (k + 1)) := by
      have := dyadicIdx_lt_two_pow k M u; rw [Finset.mem_range, pow_succ']; omega
    rw [hodd, show ((dyadicIdx k M u : ℝ) * M / (2 : ℝ) ^ k) = ((i : ℝ) * M / (2 : ℝ) ^ (k + 1)) by
      dsimp only [i]; rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']
      field_simp [(show (2 : ℝ) ^ k ≠ 0 by positivity)]]
    set d := rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
      rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))
    have hd4 : d ^ 4 ≤ ∑ r ∈ Finset.range (2 ^ (k + 1)),
        (rademacherRawCurve V ε (((r + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
          rademacherRawCurve V ε ((r : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4 :=
      Finset.single_le_sum
        (f := fun r ↦ (rademacherRawCurve V ε (((r + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
          rademacherRawCurve V ε ((r : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4)
        (fun _ _ ↦ by positivity) hi_mem
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.sqrt_sq (sq_nonneg d)]
    exact Real.sqrt_le_sqrt (by simpa [(show (d ^ 2) ^ 2 = d ^ 4 by ring)] using hd4)

private lemma sum_rademacherDyadicStepMax_sq_le {p : ℕ} {M : ℝ} (hM_pos : 0 < M)
    (V : ℝ → Fin p → ℝ)
    (hV_inc : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ M →
      ∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2 ≤ u₂ - u₁)
    (k : ℕ) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, (rademacherDyadicStepMax V M k ε) ^ 2 ≤
      (9 / 5) * M * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
  have hZ_fourth : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ M →
      ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
        (rademacherRawCurve V ε u₂ - rademacherRawCurve V ε u₁) ^ 4 ≤
        3 * (u₂ - u₁) ^ 2 := fun {u₁ u₂} hu₁ hu hu₂ ↦ by
    have hZ_sub : ∀ ε, rademacherRawCurve V ε u₂ - rademacherRawCurve V ε u₁ =
        ∑ r : Fin p, (if ε r then V u₂ r - V u₁ r else -(V u₂ r - V u₁ r)) := fun ε ↦ by
      dsimp only [rademacherRawCurve]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    simp_rw [hZ_sub]
    calc ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
            (∑ r : Fin p, if ε r then V u₂ r - V u₁ r else -(V u₂ r - V u₁ r)) ^ 4
        ≤ ((2 : ℝ) ^ p)⁻¹ * (3 * (2 : ℝ) ^ p * (∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_rademacher_pow_four_le p (fun r ↦ V u₂ r - V u₁ r))
            (by positivity)
      _ = 3 * (∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2) ^ 2 := by
          field_simp [(show (2 : ℝ) ^ p ≠ 0 by positivity)]
      _ ≤ 3 * (u₂ - u₁) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hV_inc hu₁ hu hu₂) 2)
            (by norm_num)
  have hpow4_eq : ∀ ε, (rademacherDyadicStepMax V M k ε) ^ 4 = ∑ i ∈ Finset.range (2 ^ (k + 1)),
        (rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
          rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4 := fun ε ↦ by
    dsimp only [rademacherDyadicStepMax]
    have hnn : 0 ≤ ∑ i ∈ Finset.range (2 ^ (k + 1)),
        (rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
          rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun _ ↦ by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
  have hE4 : ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, (rademacherDyadicStepMax V M k ε) ^ 4 ≤
      ((9 / 5) * M * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) ^ 2 := by
    simp_rw [hpow4_eq]; rw [Finset.sum_comm, Finset.mul_sum]
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hterm : ∀ i ∈ Finset.range (2 ^ (k + 1)), ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
          (rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
            rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4 ≤
        3 * (M / (2 : ℝ) ^ (k + 1)) ^ 2 := fun i hi ↦ by
      have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      refine (hZ_fourth (by positivity)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hM_pos.le) h2k1_pos.le)
        ((div_le_iff₀ h2k1_pos).mpr
          ((mul_le_mul_of_nonneg_right hi1 hM_pos.le).trans_eq (mul_comm _ _)))).trans_eq ?_
      rw [show ((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1) - (i : ℝ) * M / (2 : ℝ) ^ (k + 1) =
        M / (2 : ℝ) ^ (k + 1) by push_cast; field_simp [h2k1_pos.ne']; ring]
    have h2pow_le : ((2 : ℝ) ^ (-1 : ℝ)) ^ k ≤ (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) k,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    calc ∑ i ∈ Finset.range (2 ^ (k + 1)), ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
            (rademacherRawCurve V ε (((i + 1 : ℕ) : ℝ) * M / (2 : ℝ) ^ (k + 1)) -
              rademacherRawCurve V ε ((i : ℝ) * M / (2 : ℝ) ^ (k + 1))) ^ 4
        ≤ ∑ _i ∈ Finset.range (2 ^ (k + 1)), 3 * (M / (2 : ℝ) ^ (k + 1)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (3 / 2) * M ^ 2 * ((2 : ℝ) ^ (-1 : ℝ)) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.rpow_neg_one, inv_pow, pow_succ' (2 : ℝ) k]
          field_simp [(show (2 : ℝ) ^ k ≠ 0 by positivity)]
      _ ≤ (9 / 5) ^ 2 * M ^ 2 * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg M))
            h2pow_le (by positivity) (by positivity)
      _ = ((9 / 5) * M * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) ^ 2 := by ring
  have hsq_le := avg_sq_le_of_fintype (fun ε : Fin p → Bool ↦ (rademacherDyadicStepMax V M k ε) ^ 2)
  rw [card_fin_bool p] at hsq_le
  simp only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] at hsq_le
  have h1 := Real.sqrt_le_sqrt (hsq_le.trans hE4)
  rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    Real.sqrt_sq (by positivity)] at h1

private lemma sum_range_rademacherDyadicStepMax_sq_le {p : ℕ} {M : ℝ} (hM_pos : 0 < M)
    (V : ℝ → Fin p → ℝ)
    (hV_inc : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ M →
      ∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2 ≤ u₂ - u₁)
    (K : ℕ) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
      (∑ k ∈ Finset.range K, rademacherDyadicStepMax V M k ε) ^ 2 ≤ 305 * M := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_sq : ∀ k : ℕ, q ^ k * q ^ k = ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := fun k ↦ by
    dsimp only [q]; rw [← mul_pow, ← Real.rpow_add two_pos]; norm_num
  have hpwise_cs : ∀ ε : Fin p → Bool,
      (∑ k ∈ Finset.range K, rademacherDyadicStepMax V M k ε) ^ 2 ≤
        (∑ k ∈ Finset.range K, q ^ k) *
          ∑ k ∈ Finset.range K, (q ^ k)⁻¹ * (rademacherDyadicStepMax V M k ε) ^ 2 := fun ε ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k ↦ Real.sqrt (q ^ k))
      (fun k ↦ (Real.sqrt (q ^ k))⁻¹ * rademacherDyadicStepMax V M k ε)
    have h2 : ∑ k ∈ Finset.range K,
        Real.sqrt (q ^ k) * ((Real.sqrt (q ^ k))⁻¹ * rademacherDyadicStepMax V M k ε) =
        ∑ k ∈ Finset.range K, rademacherDyadicStepMax V M k ε :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos hq_pos k)).ne', one_mul]
    rw [h2] at h1
    refine h1.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hq_pos.le k)
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, inv_pow, Real.sq_sqrt (pow_nonneg hq_pos.le k)]
  have hgeom13 : ∑ k ∈ Finset.range K, q ^ k ≤ 13 := geom_two_inv_eighth_sum_le K
  calc ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
          (∑ k ∈ Finset.range K, rademacherDyadicStepMax V M k ε) ^ 2
      ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, ((∑ k ∈ Finset.range K, q ^ k) *
            ∑ k ∈ Finset.range K, (q ^ k)⁻¹ * (rademacherDyadicStepMax V M k ε) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hpwise_cs ε) (by positivity)
    _ = (∑ k ∈ Finset.range K, q ^ k) * ∑ k ∈ Finset.range K, (q ^ k)⁻¹ *
            (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, (rademacherDyadicStepMax V M k ε) ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ p)⁻¹, mul_assoc]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ 13 * ∑ k ∈ Finset.range K, (q ^ k)⁻¹ * ((9 / 5) * M * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) :=
        mul_le_mul hgeom13
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (sum_rademacherDyadicStepMax_sq_le hM_pos V hV_inc k) (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
          (by norm_num)
    _ = 13 * ((9 / 5) * M * ∑ k ∈ Finset.range K, q ^ k) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← hq_sq k]; field_simp [(pow_pos hq_pos k).ne']
    _ ≤ 13 * ((9 / 5) * M * 13) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeom13 (by positivity)) (by norm_num)
    _ ≤ 305 * M := by linarith

private lemma sum_rademacher_sup_curve_sq_le {p m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (V : ℝ → Fin p → ℝ)
    (hV0 : ∀ r : Fin p, V 0 r = 0)
    (hV_cont : ∀ r : Fin p, ContinuousOn (fun u ↦ V u r) (Set.Ici 0))
    (hV_inc : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ M →
      ∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2 ≤ u₂ - u₁)
    (t_eval : Fin (m + 1) → ℝ)
    (ht_bounds : ∀ j : Fin (m + 1), 0 ≤ t_eval j ∧ t_eval j ≤ M) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun j : Fin (m + 1) ↦ (rademacherRawCurve V ε (t_eval j)) ^ 2) ≤
      305 * M := by
  have hZ0 : ∀ ε, rademacherRawCurve V ε 0 = 0 := fun ε ↦ by simp [rademacherRawCurve, hV0]
  have hZ_cont : ∀ ε, ContinuousOn (rademacherRawCurve V ε) (Set.Ici 0) := fun ε ↦
    continuousOn_finsetSum Finset.univ fun r _ ↦ by
      by_cases hε : ε r
      · simp only [hε, ↓reduceIte]; exact hV_cont r
      · simp only [hε]; exact (hV_cont r).neg
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hzero : ∀ (ε : Fin p → Bool) (j : Fin (m + 1)),
        (rademacherRawCurve V ε (t_eval j)) ^ 2 ≤ 0 := fun ε j ↦ by
      rw [le_antisymm (ht_bounds j).2 (ht_bounds j).1, hZ0 ε, sq, mul_zero]
    calc _ ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ _ε : Fin p → Bool, (0 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ε _ ↦ (Finset.sup'_le_iff _ _).mpr fun j _ ↦ hzero ε j)
            (by positivity)
      _ = 305 * 0 := by simp
  · let gridSeq : Fin (m + 1) → ℕ → ℝ := fun j K ↦
      (dyadicIdx K M (t_eval j) : ℝ) * M / (2 : ℝ) ^ K
    have hZ_grid_tend : ∀ (ε : Fin p → Bool) (j : Fin (m + 1)),
        Tendsto (fun K : ℕ ↦ (rademacherRawCurve V ε (gridSeq j K)) ^ 2) atTop
          (𝓝 ((rademacherRawCurve V ε (t_eval j)) ^ 2)) := fun ε j ↦ by
      have hgrid : Tendsto (gridSeq j) atTop (𝓝 (t_eval j)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun K ↦ ?_)
          ((tendsto_const_nhds (x := M)).div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
        rw [Real.dist_eq, abs_sub_comm]
        exact dyadic_grid_dist_le hM_pos K (ht_bounds j).1 (ht_bounds j).2
      have hwithin : Tendsto (gridSeq j) atTop (𝓝[Set.Ici 0] (t_eval j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hgrid, Eventually.of_forall fun K ↦ by
          rw [Set.mem_Ici]; dsimp only [gridSeq]; positivity⟩
      exact (((hZ_cont ε).continuousWithinAt (ht_bounds j).1).tendsto.comp hwithin).pow 2
    have hsup_tend : ∀ (ε : Fin p → Bool) (S : Finset (Fin (m + 1))) (hS : S.Nonempty),
        Tendsto (fun K : ℕ ↦ S.sup' hS (fun j ↦ (rademacherRawCurve V ε (gridSeq j K)) ^ 2)) atTop
          (𝓝 (S.sup' hS (fun j ↦ (rademacherRawCurve V ε (t_eval j)) ^ 2))) := fun ε S ↦ by
      induction S using Finset.induction with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | insert a S _ ih =>
        intro _
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · exact hZ_grid_tend ε a
        · simp_rw [Finset.sup'_insert hSne]; exact (hZ_grid_tend ε a).max (ih hSne)
    have htotal_tend := tendsto_const_nhds (x := ((2 : ℝ) ^ p)⁻¹) |>.mul
      (tendsto_finsetSum Finset.univ fun ε _ ↦ hsup_tend ε Finset.univ Finset.univ_nonempty)
    refine le_of_tendsto htotal_tend (Eventually.of_forall fun K ↦ ?_)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)).trans
      (sum_range_rademacherDyadicStepMax_sq_le hM_pos V hV_inc K)
    refine (Finset.sup'_le_iff _ _).mpr fun j _ ↦ ?_
    have htele : rademacherRawCurve V ε (gridSeq j K) = ∑ k ∈ Finset.range K,
          (rademacherRawCurve V ε (gridSeq j (k + 1)) - rademacherRawCurve V ε (gridSeq j k)) := by
      rw [Finset.sum_range_sub (fun k ↦ rademacherRawCurve V ε (gridSeq j k)) K]
      simp [gridSeq, dyadicIdx, hZ0 ε]
    have habs : |rademacherRawCurve V ε (gridSeq j K)| ≤
        ∑ k ∈ Finset.range K, rademacherDyadicStepMax V M k ε := by
      rw [htele]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
        abs_rademacherRawCurve_dyadic_step_le V hM_pos k ε (ht_bounds j).1 (ht_bounds j).2)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private def monoExtendVec {m p : ℕ} (v : Fin (m + 1) → Fin p → ℝ) (w : Fin p → ℝ)
    (j : Fin (m + 2)) (r : Fin p) : ℝ :=
  if hj : j.val ≤ m then v ⟨j.val, Nat.lt_succ_of_le hj⟩ r else w r

private lemma sum_rademacher_monotone_vectors_sq_le {m p : ℕ}
    (v : Fin (m + 1) → Fin p → ℝ) (w : Fin p → ℝ)
    (hv0 : ∀ r : Fin p, v 0 r = 0)
    (hv_mono : ∀ s : Fin m, ∀ r : Fin p, v s.castSucc r ≤ v s.succ r)
    (hvw : ∀ r : Fin p, v (Fin.last m) r ≤ w r) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦ (∑ r : Fin p, if ε r then v s r else -v s r) ^ 2) ≤
      305 * ∑ r : Fin p, (w r) ^ 2 := by
  have hv_ext_cast : ∀ (s : Fin (m + 1)) (r : Fin p), monoExtendVec v w s.castSucc r = v s r :=
    fun s r ↦ by
      dsimp only [monoExtendVec]
      rw [dite_eq_left (show s.castSucc.val ≤ m from Nat.le_of_lt_succ s.isLt)]
      rfl
  have hv_ext0 : ∀ r : Fin p, monoExtendVec v w 0 r = 0 := fun r ↦ by
    rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, hv_ext_cast, hv0 r]
  have hv_ext_last : ∀ r : Fin p, monoExtendVec v w (Fin.last (m + 1)) r = w r := fun r ↦ by
    dsimp only [monoExtendVec]
    rw [dite_eq_right (by simp)]
  have hv_ext_mono : ∀ s : Fin (m + 1), ∀ r : Fin p,
      monoExtendVec v w s.castSucc r ≤ monoExtendVec v w s.succ r := fun s r ↦ by
    rw [hv_ext_cast]
    by_cases hs : s = Fin.last m
    · subst hs; rw [Fin.succ_last, hv_ext_last]; exact hvw r
    · obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr hs
      rw [← Fin.castSucc_succ, hv_ext_cast]; exact hv_mono s' r
  have hw_nn : ∀ r : Fin p, 0 ≤ w r := fun r ↦ by
    have hmon : Monotone (fun j : Fin (m + 1) ↦ v j r) :=
      Fin.monotone_iff_le_succ.mpr fun s ↦ hv_mono s r
    linarith [hv0 r, hmon (Fin.zero_le (Fin.last m)), hvw r]
  let t : Fin (m + 2) → ℝ := fun j ↦ ∑ r : Fin p, monoExtendVec v w j r * w r
  have ht0 : t 0 = 0 := by simp [t, hv_ext0]
  have ht_mono : Monotone t := Fin.monotone_iff_le_succ.mpr fun s ↦
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hv_ext_mono s r) (hw_nn r)
  have ht_eq : ∀ s : Fin (m + 1), t s.succ ≤ t s.castSucc →
      ∀ r : Fin p, monoExtendVec v w s.succ r = monoExtendVec v w s.castSucc r := fun s hts r ↦ by
    have hdiff_le : ∑ r' : Fin p,
        (monoExtendVec v w s.succ r' - monoExtendVec v w s.castSucc r') * w r' ≤ 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; dsimp only [t] at hts; linarith
    have hterm_nn : ∀ r' : Fin p,
        0 ≤ (monoExtendVec v w s.succ r' - monoExtendVec v w s.castSucc r') * w r' :=
      fun r' ↦ mul_nonneg (sub_nonneg.mpr (hv_ext_mono s r')) (hw_nn r')
    have hr0 : (monoExtendVec v w s.succ r - monoExtendVec v w s.castSucc r) * w r = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun r' _ ↦ hterm_nn r') (Finset.mem_univ r)).trans hdiff_le)
        (hterm_nn r)
    rcases mul_eq_zero.mp hr0 with hsub0 | hwr0
    · linarith
    · have hmon_r : Monotone (fun j : Fin (m + 2) ↦ monoExtendVec v w j r) :=
        Fin.monotone_iff_le_succ.mpr fun q ↦ hv_ext_mono q r
      have h0_le := (hv_ext0 r).symm.trans_le (hmon_r (Fin.zero_le s.castSucc))
      have hle_last := (hmon_r (Fin.le_last s.succ)).trans_eq (hv_ext_last r)
      linarith [hv_ext_mono s r]
  set M : ℝ := ∑ r : Fin p, (w r) ^ 2
  have ht_last : t (Fin.last (m + 1)) = M :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hv_ext_last r, sq]
  let V : ℝ → Fin p → ℝ := monoPiecewiseCurve (monoExtendVec v w) t
  have hV_inc : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ M →
      ∑ r : Fin p, (V u₂ r - V u₁ r) ^ 2 ≤ u₂ - u₁ := fun {u₁ u₂} hu₁ hu hu₂ ↦ by
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
      (monoPiecewiseCurve_weighted_increment (v := monoExtendVec v w) (w := w) ht_mono ht0 hu₁ hu
        (hu₂.trans_eq ht_last.symm))
    have hnn := monoPiecewiseCurve_sub_nonneg hv_ext_mono ht_mono ht0 hu₁ hu r
    have hle := monoPiecewiseCurve_sub_le hv_ext0 hv_ext_mono ht_mono ht0 ht_eq hu₁ hu r
    rw [hv_ext_last r] at hle
    dsimp only [V]; rw [sq]; exact mul_le_mul_of_nonneg_left hle hnn
  let t_eval : Fin (m + 1) → ℝ := fun s ↦ t s.castSucc
  have ht_bounds : ∀ s : Fin (m + 1), 0 ≤ t_eval s ∧ t_eval s ≤ M := fun s ↦
    ⟨ht0 ▸ ht_mono (Fin.zero_le _), (ht_mono (Fin.le_last _)).trans_eq ht_last⟩
  refine le_trans ?_ (sum_rademacher_sup_curve_sq_le (M := M)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) V
    (fun _ ↦ by simp [V, monoPiecewiseCurve])
    (monoPiecewiseCurve_continuous m p _ _ ht_mono ht0) hV_inc t_eval ht_bounds)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
  refine (Finset.sup'_le_iff _ _).mpr fun s _ ↦ ?_
  have heq_s : ∀ r : Fin p, v s r = V (t_eval s) r := fun r ↦ (hv_ext_cast s r).symm.trans
    (monoPiecewiseCurve_apply_node hv_ext0 ht_mono ht0 ht_eq s.castSucc r).symm
  rw [show (∑ r : Fin p, if ε r then v s r else -v s r) ^ 2 =
      (rademacherRawCurve V ε (t_eval s)) ^ 2 by
    dsimp only [rademacherRawCurve]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [heq_s r]]
  exact Finset.le_sup' (fun j : Fin (m + 1) ↦ (rademacherRawCurve V ε (t_eval j)) ^ 2)
    (Finset.mem_univ s)

end MonotoneChainingInternals

/-! ### 3. Public Rademacher Maximal Inequalities for Monotone Vector Families -/

section RademacherMonotoneMaximal

/-- $L^2$ Rademacher maximal inequality for a finite monotone family of real vectors
$v : \mathrm{Fin}\,(m + 2) \to \mathrm{Fin}\,p \to \mathbb{R}$ starting at $0$, with explicit
universal constant $305$ independent of $m$ and $p$. -/
theorem avg_rademacher_sup_monotone_sq_le {m p : ℕ}
    (v : Fin (m + 2) → Fin p → ℝ)
    (hv0 : ∀ r : Fin p, v 0 r = 0)
    (hv_mono : ∀ s : Fin (m + 1), ∀ r : Fin p, v s.castSucc r ≤ v s.succ r) :
    (2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool,
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
          |∑ r : Fin p, if ε r then v k r else -v k r|) ^ 2 ≤
      305 * ∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2 := by
  rw [zpow_neg, zpow_natCast]
  have hsup_sq : ∀ ε : Fin p → Bool,
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        |∑ r : Fin p, if ε r then v k r else -v k r|) ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        (∑ r : Fin p, if ε r then v k r else -v k r) ^ 2 := fun ε ↦ by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin (m + 2) ↦ |∑ r : Fin p, if ε r then v k r else -v k r|)
    rw [hk₀, sq_abs]
    exact Finset.le_sup' (fun k : Fin (m + 2) ↦ (∑ r : Fin p, if ε r then v k r else -v k r) ^ 2)
      (Finset.mem_univ k₀)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hsup_sq ε) (by positivity)).trans
    (sum_rademacher_monotone_vectors_sq_le v (fun r ↦ v (Fin.last (m + 1)) r) hv0 hv_mono
      (fun _ ↦ le_rfl))

/-- $L^1$ Rademacher maximal inequality for a finite monotone family of real vectors
$v : \mathrm{Fin}\,(m + 2) \to \mathrm{Fin}\,p \to \mathbb{R}$ starting at $0$, with explicit
universal constant $18$ ($\sqrt{305} < 18$) independent of $m$ and $p$. -/
theorem avg_rademacher_sup_monotone_le {m p : ℕ}
    (v : Fin (m + 2) → Fin p → ℝ)
    (hv0 : ∀ r : Fin p, v 0 r = 0)
    (hv_mono : ∀ s : Fin (m + 1), ∀ r : Fin p, v s.castSucc r ≤ v s.succ r) :
    (2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool,
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
          |∑ r : Fin p, if ε r then v k r else -v k r|) ≤
      18 * Real.sqrt (∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2) := by
  let S : (Fin p → Bool) → ℝ := fun ε ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
      |∑ r : Fin p, if ε r then v k r else -v k r|
  have hS_nn : ∀ ε, 0 ≤ S ε := fun ε ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin (m + 2) ↦
      |∑ r : Fin p, if ε r then v k r else -v k r|) (Finset.mem_univ 0))
  have hcs : ((2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool, S ε) ^ 2 ≤
      (2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool, (S ε) ^ 2 := by
    have h1 := avg_sq_le_of_fintype S
    rw [card_fin_bool p] at h1
    simpa only [zpow_neg, zpow_natCast] using h1
  have hsum_nn : 0 ≤ ∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ((2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool, S ε) ^ 2 ≤
      (18 * Real.sqrt (∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2)) ^ 2 := by
    calc ((2 : ℝ) ^ (-(p : ℤ)) * ∑ ε : Fin p → Bool, S ε) ^ 2
        ≤ 305 * ∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2 :=
          hcs.trans (avg_rademacher_sup_monotone_sq_le v hv0 hv_mono)
      _ ≤ 18 ^ 2 * ∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) hsum_nn
      _ = (18 * Real.sqrt (∑ r : Fin p, (v (Fin.last (m + 1)) r) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsum_nn]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ ↦ hS_nn ε)),
    Real.sqrt_sq (by positivity)] at hsqrt

end RademacherMonotoneMaximal

/-! ### 4. Symmetrization and $p$-Independent MBB Uniform Cell-Supremum Bounds -/

section MonotoneSymmetrization

private lemma avg_pi_eval_eq {N p : ℕ} (hN : 1 ≤ N) (r : Fin p) (f : Fin N → ℝ) :
    ((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, f (b r) = (N : ℝ)⁻¹ * ∑ u : Fin N, f u := by
  have : NeZero N := ⟨(Nat.pos_of_ne_zero (by omega)).ne'⟩
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin N))) r
  have hpi : (Measure.pi fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin N))) =
      uniformOn (Set.univ : Set (Fin p → Fin N)) := by rw [← uniformOn_pi]; simp
  have hint1 : ∫ b : Fin p → Fin N, f (b r) ∂(uniformOn (Set.univ : Set (Fin p → Fin N))) =
      ((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, f (b r) := by
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, uniformOn_univ, Finset.mul_sum]
  have hint2 : ∫ u : Fin N, f u ∂(uniformOn (Set.univ : Set (Fin N))) =
      (N : ℝ)⁻¹ * ∑ u : Fin N, f u := by
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, uniformOn_univ, Finset.mul_sum]
  have heq : ∫ b : Fin p → Fin N, f (b r) ∂(uniformOn (Set.univ : Set (Fin p → Fin N))) =
      ∫ u : Fin N, f u ∂(uniformOn (Set.univ : Set (Fin N))) := by
    rw [← hpi, ← integral_map (measurable_pi_apply r).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hmp.map_eq]
  linarith

private def pairSwap {N p : ℕ} (ε : Fin p → Bool)
    (q : (Fin p → Fin N) × (Fin p → Fin N)) : (Fin p → Fin N) × (Fin p → Fin N) :=
  (fun r ↦ if ε r then q.1 r else q.2 r, fun r ↦ if ε r then q.2 r else q.1 r)

private lemma pairSwap_involutive {N p : ℕ} (ε : Fin p → Bool) :
    Function.Involutive (pairSwap (N := N) ε) := fun ⟨_, _⟩ ↦ by
  ext r <;> dsimp only [pairSwap] <;> cases ε r <;> rfl

private lemma sum_pair_diff_sup_le_rademacher {N m p : ℕ} (hN : 1 ≤ N)
    (g : Fin (m + 1) → Fin N → ℝ) :
    ((N : ℝ) ^ p)⁻¹ * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, ∑ b' : Fin p → Fin N,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦
            ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r))) ^ 2)) ≤
    4 * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
              ∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2))) := by
  have hNp_pos : (0 : ℝ) < (N : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr hN) p
  have hcard_b : (Fintype.card (Fin p → Fin N) : ℝ) = (N : ℝ) ^ p := by simp
  let diffSup : ((Fin p → Fin N) × (Fin p → Fin N)) → ℝ := fun q ↦
    Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
      (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (q.1 r) - g s (q.2 r))) ^ 2)
  let radSup : (Fin p → Bool) → (Fin p → Fin N) → ℝ := fun ε b ↦
    Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
      (fun s : Fin (m + 1) ↦
        ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2)
  have hswap_eq : ∀ ε : Fin p → Bool, ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup q =
        ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup (pairSwap ε q) := fun ε ↦
    ((pairSwap_involutive (N := N) ε).bijective.sum_comp diffSup).symm
  have hswap_le : ∀ (ε : Fin p → Bool) (q : (Fin p → Fin N) × (Fin p → Fin N)),
      diffSup (pairSwap ε q) ≤ 2 * radSup ε q.1 + 2 * radSup ε q.2 := fun ε q ↦ by
    refine (Finset.sup'_le_iff _ _).mpr fun s _ ↦ ?_
    have hterm_r : ∀ r : Fin p, g s ((pairSwap ε q).1 r) - g s ((pairSwap ε q).2 r) =
          (if ε r then g s (q.1 r) else -g s (q.1 r)) -
            (if ε r then g s (q.2 r) else -g s (q.2 r)) := fun r ↦ by
      dsimp only [pairSwap]; cases ε r <;> simp [sub_eq_add_neg, add_comm]
    simp_rw [hterm_r, Finset.sum_sub_distrib, mul_sub]
    set A1 := (Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, if ε r then g s (q.1 r) else -g s (q.1 r)
    set A2 := (Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, if ε r then g s (q.2 r) else -g s (q.2 r)
    have hle1 : A1 ^ 2 ≤ radSup ε q.1 := Finset.le_sup' (f := fun j : Fin (m + 1) ↦
      ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, if ε r then g j (q.1 r) else -g j (q.1 r)) ^ 2)
      (Finset.mem_univ s)
    have hle2 : A2 ^ 2 ≤ radSup ε q.2 := Finset.le_sup' (f := fun j : Fin (m + 1) ↦
      ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, if ε r then g j (q.2 r) else -g j (q.2 r)) ^ 2)
      (Finset.mem_univ s)
    nlinarith [sq_nonneg (A1 + A2)]
  have havg_ε : ∑ b : Fin p → Fin N, ∑ b' : Fin p → Fin N, diffSup (b, b') =
      ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
        ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup (pairSwap ε q) := by
    rw [← Fintype.sum_prod_type diffSup]
    simp_rw [← hswap_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fin_bool p,
      inv_mul_cancel_left₀ (by positivity)]
  rw [havg_ε]
  have hsum_q_bound : ∀ ε : Fin p → Bool,
      ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup (pairSwap ε q) ≤
        4 * (N : ℝ) ^ p * ∑ b : Fin p → Fin N, radSup ε b := fun ε ↦ calc
    ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup (pairSwap ε q)
      ≤ ∑ q : (Fin p → Fin N) × (Fin p → Fin N), (2 * radSup ε q.1 + 2 * radSup ε q.2) :=
        Finset.sum_le_sum fun q _ ↦ hswap_le ε q
    _ = (∑ b : Fin p → Fin N, ∑ _b' : Fin p → Fin N, 2 * radSup ε b) +
          (∑ _b : Fin p → Fin N, ∑ b' : Fin p → Fin N, 2 * radSup ε b') := by
        rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib]
    _ = 4 * (N : ℝ) ^ p * ∑ b : Fin p → Fin N, radSup ε b := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_b, ← Finset.mul_sum]
        ring
  calc ((N : ℝ) ^ p)⁻¹ * (((N : ℝ) ^ p)⁻¹ * (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
          ∑ q : (Fin p → Fin N) × (Fin p → Fin N), diffSup (pairSwap ε q)))
      ≤ ((N : ℝ) ^ p)⁻¹ * (((N : ℝ) ^ p)⁻¹ * (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
            (4 * (N : ℝ) ^ p * ∑ b : Fin p → Fin N, radSup ε b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ε _ ↦ hsum_q_bound ε) (by positivity)) (by positivity))
          (by positivity)
    _ = 4 * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N,
          (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, radSup ε b)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        field_simp [hNp_pos.ne', (show (2 : ℝ) ^ p ≠ 0 by positivity)]

/-- Giné–Zinn symmetrization plus monotone dyadic chaining $L^2$ maximal inequality for i.i.d.
uniform draws on `Fin p → Fin N`: for any monotone family `g : Fin (m + 1) → Fin N → ℝ` with
`g 0 u = 0` and `g (Fin.last m) u ≤ M u`, the uniform $L^2$ expectation of the supremum of
$p^{-1/2} \sum_{r < p} (g_s(b_r) - \bar g_s)$ is bounded by `1220` times the mean square of `M`,
completely independent of $p$, $N$, and $m$. -/
theorem sum_centered_sup_monotone_sq_le {N m p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (g : Fin (m + 1) → Fin N → ℝ) (M : Fin N → ℝ)
    (hg0 : ∀ u : Fin N, g 0 u = 0)
    (hg_mono : ∀ s : Fin m, ∀ u : Fin N, g s.castSucc u ≤ g s.succ u)
    (hgM : ∀ u : Fin N, g (Fin.last m) u ≤ M u) :
    ((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
              ∑ r : Fin p, (g s (b r) - (N : ℝ)⁻¹ * ∑ u : Fin N, g s u)) ^ 2) ≤
      1220 * ((N : ℝ)⁻¹ * ∑ u : Fin N, (M u) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hNp_pos : (0 : ℝ) < (N : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr hN) p
  have : Nonempty (Fin p → Fin N) := ⟨fun _ ↦ ⟨0, hN⟩⟩
  have hcard_b : (Fintype.card (Fin p → Fin N) : ℝ) = (N : ℝ) ^ p := by simp
  have hjensen_b : ∀ b : Fin p → Fin N,
      Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
        (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
            ∑ r : Fin p, (g s (b r) - (N : ℝ)⁻¹ * ∑ u : Fin N, g s u)) ^ 2) ≤
      ((N : ℝ) ^ p)⁻¹ * ∑ b' : Fin p → Fin N,
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦
            ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r))) ^ 2) := fun b ↦ by
    refine (Finset.sup'_le_iff _ _).mpr fun s _ ↦ ?_
    have hrewrite : (Real.sqrt (p : ℝ))⁻¹ *
        ∑ r : Fin p, (g s (b r) - (N : ℝ)⁻¹ * ∑ u : Fin N, g s u) =
        ((N : ℝ) ^ p)⁻¹ * ∑ b' : Fin p → Fin N,
          ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r))) := by
      have h1 : ∀ r : Fin p, g s (b r) - (N : ℝ)⁻¹ * ∑ u : Fin N, g s u =
            ((N : ℝ) ^ p)⁻¹ * ∑ b' : Fin p → Fin N, (g s (b r) - g s (b' r)) := fun r ↦ by
        rw [← avg_pi_eval_eq hN r (g s), Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard_b, mul_sub,
          ← mul_assoc ((N : ℝ) ^ p)⁻¹, inv_mul_cancel₀ hNp_pos.ne', one_mul]
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum,
        ← mul_assoc, mul_comm (Real.sqrt (p : ℝ))⁻¹, mul_assoc]
    rw [hrewrite]
    have hsq_avg := avg_sq_le_of_fintype
      (fun b' : Fin p → Fin N ↦ (Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r)))
    rw [hcard_b] at hsq_avg
    exact hsq_avg.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b' _ ↦ Finset.le_sup'
      (fun j : Fin (m + 1) ↦
        ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g j (b r) - g j (b' r))) ^ 2)
      (Finset.mem_univ s)) (by positivity))
  let radSup : (Fin p → Bool) → (Fin p → Fin N) → ℝ := fun ε b ↦
    Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
      (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
          ∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2)
  have hb_bound : ∀ b : Fin p → Fin N, ((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, radSup ε b ≤
        305 * ((p : ℝ)⁻¹ * ∑ r : Fin p, (M (b r)) ^ 2) := fun b ↦ by
    have hscale : ∀ ε : Fin p → Bool, radSup ε b = (p : ℝ)⁻¹ *
        Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
          (fun s : Fin (m + 1) ↦ (∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2) := by
      intro ε
      dsimp only [radSup]
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt hp_pos.le]
      exact le_antisymm
        ((Finset.sup'_le_iff _ _).mpr fun s hs ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup'
            (f := fun s : Fin (m + 1) ↦ (∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2)
            hs) (by positivity))
        (by
          obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun s : Fin (m + 1) ↦ (∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2)
          rw [hmax]
          exact Finset.le_sup' (f := fun s : Fin (m + 1) ↦
            (p : ℝ)⁻¹ * (∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2) hs₀)
    simp_rw [hscale]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ p)⁻¹, mul_assoc]
    have hraw := sum_rademacher_monotone_vectors_sq_le (fun s r ↦ g s (b r)) (fun r ↦ M (b r))
      (fun r ↦ hg0 (b r)) (fun s r ↦ hg_mono s (b r)) (fun r ↦ hgM (b r))
    calc (p : ℝ)⁻¹ * (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool,
            Finset.sup' Finset.univ Finset.univ_nonempty
              (fun s : Fin (m + 1) ↦ (∑ r : Fin p, if ε r then g s (b r) else -g s (b r)) ^ 2))
        ≤ (p : ℝ)⁻¹ * (305 * ∑ r : Fin p, (M (b r)) ^ 2) :=
          mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = 305 * ((p : ℝ)⁻¹ * ∑ r : Fin p, (M (b r)) ^ 2) := by ring
  calc ((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N,
          Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
            (fun s : Fin (m + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
                ∑ r : Fin p, (g s (b r) - (N : ℝ)⁻¹ * ∑ u : Fin N, g s u)) ^ 2)
      ≤ ((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, (((N : ℝ) ^ p)⁻¹ * ∑ b' : Fin p → Fin N,
            Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
              (fun s : Fin (m + 1) ↦
                ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r))) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hjensen_b b) (by positivity)
    _ = ((N : ℝ) ^ p)⁻¹ * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, ∑ b' : Fin p → Fin N,
            Finset.sup' (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
              (fun s : Fin (m + 1) ↦
                ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p, (g s (b r) - g s (b' r))) ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N,
          (((2 : ℝ) ^ p)⁻¹ * ∑ ε : Fin p → Bool, radSup ε b)) :=
        sum_pair_diff_sup_le_rademacher hN g
    _ ≤ 4 * (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N,
          (305 * ((p : ℝ)⁻¹ * ∑ r : Fin p, (M (b r)) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hb_bound b) (by positivity))
          (by norm_num)
    _ = 1220 * ((p : ℝ)⁻¹ * ∑ r : Fin p,
          (((N : ℝ) ^ p)⁻¹ * ∑ b : Fin p → Fin N, (M (b r)) ^ 2)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
    _ = 1220 * ((N : ℝ)⁻¹ * ∑ u : Fin N, (M u) ^ 2) := by
        simp_rw [avg_pi_eval_eq hN _ (fun u ↦ (M u) ^ 2)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hp_pos.ne']

private lemma integral_mbbUnifProb_le_sqrt_sq_mul {n l p : ℕ} {h : MBBDraw n l p → ℝ} {v : ℝ}
    (hh_nn : ∀ b, 0 ≤ h b) (hv : 0 ≤ v)
    (hl2 : ∫ b, (h b) ^ 2 ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤ 1220 * v) :
    ∫ b, h b ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤ 35 * Real.sqrt v := by
  have hl1 : ∫ b, h b ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      Real.sqrt (∫ b, (h b) ^ 2 ∂(mbbUnifProb n l p : Measure (MBBDraw n l p))) := by
    rw [integral_mbbUnifProb, integral_mbbUnifProb]
    have hcs := avg_sq_le_of_fintype h
    rw [show (Fintype.card (MBBDraw n l p) : ℝ) = ((n - l + 1 : ℕ) : ℝ) ^ p by simp] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hh_nn b))] at hsqrt
  calc ∫ b, h b ∂(mbbUnifProb n l p : Measure (MBBDraw n l p))
      ≤ Real.sqrt (1220 * v) := hl1.trans (Real.sqrt_le_sqrt hl2)
    _ ≤ Real.sqrt (35 ^ 2 * v) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num) hv)
    _ = 35 * Real.sqrt v := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- $p$-independent $L^2$ bound for the `Finset`-supremum of a centered monotone empirical process
under `ProbabilityTheory.mbbUnifProb`. -/
theorem integral_mbbUnifProb_finset_sup_monotone_sq_le {n l p : ℕ} (hp : 1 ≤ p)
    (f : Fin (n - l + 1) → EReal → ℝ) (M : Fin (n - l + 1) → ℝ)
    (a b : EReal)
    (hfa : ∀ i : Fin (n - l + 1), f i a = 0)
    (hf_mono : ∀ i : Fin (n - l + 1), Monotone (f i))
    (hfM : ∀ i : Fin (n - l + 1), ∀ x < b, f i x ≤ M i)
    (S : Finset EReal) (hS_ne : S.Nonempty) (hS_sub : ∀ x ∈ S, a ≤ x ∧ x < b) :
    ∫ b_draw, (S.sup' hS_ne fun x ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x)|) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      1220 * (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), (M i) ^ 2) := by
  classical
  set T : Finset EReal := insert a S
  have hm_eq : T.card = (T.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (Finset.insert_nonempty a S))).symm
  let e : Fin ((T.card - 1) + 1) ≃o T := T.orderIsoOfFin hm_eq
  let xSeq : Fin ((T.card - 1) + 1) → EReal := fun s ↦ (e s).val
  have hxSeq_a : xSeq 0 = a := by
    have ha_mem : a ∈ T := Finset.mem_insert_self a S
    have hle1 : a ≤ xSeq 0 := by
      rcases Finset.mem_insert.mp (e 0).property with hEq | hMem
      · exact hEq.ge
      · exact (hS_sub _ hMem).1
    have hle2 : xSeq 0 ≤ a := by
      have h1 : e 0 ≤ ⟨a, ha_mem⟩ := by
        simpa [e.symm_apply_apply] using e.monotone (Fin.zero_le (e.symm ⟨a, ha_mem⟩))
      exact h1
    exact le_antisymm hle2 hle1
  have hxSeq_lt : ∀ s : Fin ((T.card - 1) + 1), xSeq s < b := fun s ↦ by
    rcases Finset.mem_insert.mp (e s).property with hEq | hMem
    · obtain ⟨y, hy⟩ := hS_ne
      exact hEq.trans_lt ((hS_sub y hy).1.trans_lt (hS_sub y hy).2)
    · exact (hS_sub (xSeq s) hMem).2
  let g : Fin ((T.card - 1) + 1) → Fin (n - l + 1) → ℝ := fun s i ↦ f i (xSeq s)
  rw [integral_mbbUnifProb]
  have hpt : ∀ b_draw : MBBDraw n l p,
      (S.sup' hS_ne fun x ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x)|) ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty fun s : Fin ((T.card - 1) + 1) ↦
        ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (g s (b_draw r) - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), g s i)) ^ 2 := by
    intro b_draw
    obtain ⟨x₀, hx₀S, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun x ↦
      |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x)|)
    set s₀ := e.symm ⟨x₀, Finset.mem_insert_of_mem hx₀S⟩
    have hs₀_eq : xSeq s₀ = x₀ := by change (e (e.symm ⟨x₀, _⟩)).val = x₀; simp
    rw [hx₀_eq, sq_abs, show ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x₀ - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x₀)) ^ 2 =
      ((Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (g s₀ (b_draw r) - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), g s₀ i)) ^ 2 by
      simp only [g, hs₀_eq]]
    exact Finset.le_sup' (f := fun s : Fin ((T.card - 1) + 1) ↦ ((Real.sqrt (p : ℝ))⁻¹ *
      ∑ r : Fin p, (g s (b_draw r) - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), g s i)) ^ 2)
      (Finset.mem_univ s₀)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b_draw _ ↦ hpt b_draw)
    (by positivity)).trans (sum_centered_sup_monotone_sq_le (Nat.succ_pos (n - l)) hp g M
      (fun i ↦ by simp [g, hxSeq_a, hfa i])
      (fun s i ↦ hf_mono i (e.monotone (Fin.castSucc_le_succ s)))
      (fun i ↦ hfM i _ (hxSeq_lt _)))

/-- $p$-independent $L^1$ bound for the `Finset`-supremum of a centered monotone empirical process
under `ProbabilityTheory.mbbUnifProb`, with explicit universal constant `35`
($\sqrt{1220} < 35$). -/
theorem integral_mbbUnifProb_finset_sup_monotone_le {n l p : ℕ} (hp : 1 ≤ p)
    (f : Fin (n - l + 1) → EReal → ℝ) (M : Fin (n - l + 1) → ℝ)
    (a b : EReal)
    (hfa : ∀ i : Fin (n - l + 1), f i a = 0)
    (hf_mono : ∀ i : Fin (n - l + 1), Monotone (f i))
    (hfM : ∀ i : Fin (n - l + 1), ∀ x < b, f i x ≤ M i)
    (S : Finset EReal) (hS_ne : S.Nonempty) (hS_sub : ∀ x ∈ S, a ≤ x ∧ x < b) :
    ∫ b_draw, (S.sup' hS_ne fun x ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x)|)
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      35 * Real.sqrt (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), (M i) ^ 2) :=
  integral_mbbUnifProb_le_sqrt_sq_mul
    (fun b_draw ↦ by
      obtain ⟨x₀, hx₀⟩ := hS_ne
      exact (abs_nonneg _).trans (Finset.le_sup' (f := fun x ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x)|) hx₀))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (integral_mbbUnifProb_finset_sup_monotone_sq_le hp f M a b hfa hf_mono hfM S hS_ne hS_sub)

/-- $p$-independent $L^2$ bound for the `sSup` over all $x \in [a, b)$ of a centered monotone
process taking finitely many values on $[a, b)$ under `ProbabilityTheory.mbbUnifProb`. -/
theorem integral_mbbUnifProb_sup_monotone_cell_sq_le {n l p : ℕ} (hp : 1 ≤ p)
    (f : Fin (n - l + 1) → EReal → ℝ) (M : Fin (n - l + 1) → ℝ)
    {a b : EReal} (hab : a < b)
    (hfa : ∀ i : Fin (n - l + 1), f i a = 0)
    (hf_mono : ∀ i : Fin (n - l + 1), Monotone (f i))
    (hfM : ∀ i : Fin (n - l + 1), ∀ x < b, f i x ≤ M i)
    (hfin : (Set.range fun x : Set.Ico a b ↦ fun i : Fin (n - l + 1) ↦ f i x.val).Finite) :
    ∫ b_draw, (sSup (Set.range fun x : Set.Ico a b ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x.val -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)|)) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      1220 * (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), (M i) ^ 2) := by
  classical
  let V : Finset (Fin (n - l + 1) → ℝ) := hfin.toFinset
  choose rep hrep using fun v (hv : v ∈ V) ↦ hfin.mem_toFinset.mp hv
  let S : Finset EReal := V.attach.image (fun v ↦ (rep v.val v.property).val)
  have hS_ne : S.Nonempty := by
    have hv0 : (fun i : Fin (n - l + 1) ↦ f i a) ∈ V :=
      hfin.mem_toFinset.mpr ⟨⟨a, le_rfl, hab⟩, rfl⟩
    exact ⟨(rep _ hv0).val, Finset.mem_image.mpr ⟨⟨_, hv0⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hS_sub : ∀ x ∈ S, a ≤ x ∧ x < b := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨⟨v, hv⟩, _, rfl⟩; exact (rep v hv).property
  have hpt_x : ∀ (b_draw : MBBDraw n l p) (x : Set.Ico a b),
      |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x.val - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)| ≤
      S.sup' hS_ne fun z ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) z - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i z)| := by
    intro b_draw x
    have hv : (fun i : Fin (n - l + 1) ↦ f i x.val) ∈ V := hfin.mem_toFinset.mpr ⟨x, rfl⟩
    set y : EReal := (rep _ hv).val
    have hfeq : ∀ i : Fin (n - l + 1), f i y = f i x.val := fun i ↦ congr_fun (hrep _ hv) i
    have hval :
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x.val - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)| =
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) y - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i y)| := by
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hfeq (b_draw r)]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ (hfeq i).symm
    have hyS : y ∈ S := Finset.mem_image.mpr ⟨⟨_, hv⟩, Finset.mem_attach _ _, rfl⟩
    rw [hval]
    exact Finset.le_sup' (f := fun z ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
      (f (b_draw r) z - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i z)|) hyS
  have hpt : ∀ b_draw : MBBDraw n l p,
      sSup (Set.range fun x : Set.Ico a b ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x.val - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)|) ≤
      S.sup' hS_ne fun z ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) z - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i z)| := fun b_draw ↦
    csSup_le ⟨_, ⟨⟨a, le_rfl, hab⟩, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hpt_x b_draw x)
  have hsSup_nn : ∀ b_draw : MBBDraw n l p,
      0 ≤ sSup (Set.range fun x : Set.Ico a b ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
        (f (b_draw r) x.val - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)|) :=
    fun b_draw ↦ (abs_nonneg _).trans
      (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hpt_x b_draw x⟩ ⟨⟨a, le_rfl, hab⟩, rfl⟩)
  refine (integral_mono Integrable.of_finite Integrable.of_finite fun b_draw ↦
    pow_le_pow_left₀ (hsSup_nn b_draw) (hpt b_draw) 2).trans ?_
  exact integral_mbbUnifProb_finset_sup_monotone_sq_le hp f M a b hfa hf_mono hfM S hS_ne hS_sub

/-- $p$-independent $L^1$ bound for the `sSup` over all $x \in [a, b)$ of a centered monotone
process taking finitely many values on $[a, b)$ under `ProbabilityTheory.mbbUnifProb`, with
explicit universal constant `35` ($\sqrt{1220} < 35$). -/
theorem integral_mbbUnifProb_sup_monotone_cell_le {n l p : ℕ} (hp : 1 ≤ p)
    (f : Fin (n - l + 1) → EReal → ℝ) (M : Fin (n - l + 1) → ℝ)
    {a b : EReal} (hab : a < b)
    (hfa : ∀ i : Fin (n - l + 1), f i a = 0)
    (hf_mono : ∀ i : Fin (n - l + 1), Monotone (f i))
    (hfM : ∀ i : Fin (n - l + 1), ∀ x < b, f i x ≤ M i)
    (hfin : (Set.range fun x : Set.Ico a b ↦ fun i : Fin (n - l + 1) ↦ f i x.val).Finite) :
    ∫ b_draw, (sSup (Set.range fun x : Set.Ico a b ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x.val -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)|))
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      35 * Real.sqrt (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), (M i) ^ 2) :=
  integral_mbbUnifProb_le_sqrt_sq_mul
    (fun b_draw ↦ by
      have hbdd : BddAbove (Set.range fun x : Set.Ico a b ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          (f (b_draw r) x.val - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), f i x.val)|) :=
        ((hfin.image fun v : Fin (n - l + 1) → ℝ ↦ |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
            (v (b_draw r) - ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), v i)|).subset
          (by rintro _ ⟨x, rfl⟩; exact ⟨fun i ↦ f i x.val, ⟨x, rfl⟩, rfl⟩)).bddAbove
      exact (abs_nonneg _).trans (le_csSup hbdd ⟨⟨a, le_rfl, hab⟩, rfl⟩))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (integral_mbbUnifProb_sup_monotone_cell_sq_le hp f M hab hfa hf_mono hfM hfin)

private noncomputable def mbbCellCount (Y : ℕ → ℝ) (n l : ℕ) (a : EReal)
    (i : Fin (n - l + 1)) (x : EReal) : ℝ :=
  ∑ s ∈ Finset.range l,
    if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) ≤ x then (1 : ℝ) else 0

private noncomputable def mbbCellTotal (Y : ℕ → ℝ) (n l : ℕ) (a b : EReal)
    (i : Fin (n - l + 1)) : ℝ :=
  ∑ s ∈ Finset.range l,
    if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) < b then (1 : ℝ) else 0

private lemma mbbCellCount_hypotheses (Y : ℕ → ℝ) (n l : ℕ) (a b : EReal) :
    (∀ i, mbbCellCount Y n l a i a = 0) ∧
    (∀ i, Monotone (mbbCellCount Y n l a i)) ∧
    (∀ i, ∀ x < b, mbbCellCount Y n l a i x ≤ mbbCellTotal Y n l a b i) ∧
    (Set.range fun x : Set.Ico a b ↦
      fun i : Fin (n - l + 1) ↦ mbbCellCount Y n l a i x.val).Finite := by
  classical
  refine ⟨fun i ↦ Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ (h1.trans_le h2).false,
    fun i _ _ hx ↦ Finset.sum_le_sum fun s _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.trans hx⟩ h2
      · exact zero_le_one
      · exact le_rfl,
    fun i _ hx ↦ Finset.sum_le_sum fun s _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.trans_lt hx⟩ h2
      · exact zero_le_one
      · exact le_rfl, ?_⟩
  let K : ℕ := n - l + 1 + l
  let Ψ : Finset (Fin K) → Fin (n - l + 1) → ℝ := fun A i ↦
    ∑ s ∈ Finset.range l,
      if h : i.val + s < K then (if ⟨i.val + s, h⟩ ∈ A then (1 : ℝ) else 0) else 0
  refine (Set.finite_univ.image Ψ).subset ?_
  rintro _ ⟨x, rfl⟩
  let A : Finset (Fin K) :=
    Finset.univ.filter fun j : Fin K ↦ a < (Y j.val : EReal) ∧ (Y j.val : EReal) ≤ x.val
  refine ⟨A, Set.mem_univ A, funext fun i ↦ Finset.sum_congr rfl fun s hs ↦ ?_⟩
  have hlt : i.val + s < K := by have := i.isLt; have := Finset.mem_range.mp hs; omega
  simp [A, hlt]

/-- $p$-independent $L^2$ uniform cell-supremum bound for moving-block-bootstrap indicator counts
$f_i(x) = \sum_{s < l} \mathbf{1}_{\{a < Y(i + s) \le x\}}$ on $[a, b)$, controlled by the
mean-square block cell-total counts $\sum_{s < l} \mathbf{1}_{\{a < Y(i + s) < b\}}$. -/
theorem integral_mbbUnifProb_sSup_indicator_cell_sq_le {n l p : ℕ} (hp : 1 ≤ p)
    (Y : ℕ → ℝ) {a b : EReal} (hab : a < b) :
    ∫ b_draw, (sSup (Set.range fun x : Set.Ico a b ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          ((∑ s ∈ Finset.range l,
              if a < (Y ((b_draw r).val + s) : EReal) ∧ (Y ((b_draw r).val + s) : EReal) ≤ x.val
              then (1 : ℝ) else 0) -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), ∑ s ∈ Finset.range l,
              if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) ≤ x.val
              then (1 : ℝ) else 0)|)) ^ 2
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      1220 * (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1),
        (∑ s ∈ Finset.range l,
          if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) < b
          then (1 : ℝ) else 0) ^ 2) := by
  obtain ⟨hfa, hf_mono, hfM, hfin⟩ := mbbCellCount_hypotheses Y n l a b
  exact integral_mbbUnifProb_sup_monotone_cell_sq_le hp
    (mbbCellCount Y n l a) (mbbCellTotal Y n l a b) hab hfa hf_mono hfM hfin

/-- $p$-independent $L^1$ uniform cell-supremum bound for moving-block-bootstrap indicator counts
$f_i(x) = \sum_{s < l} \mathbf{1}_{\{a < Y(i + s) \le x\}}$ on $[a, b)$, with explicit universal
constant `35` ($\sqrt{1220} < 35$). -/
theorem integral_mbbUnifProb_sSup_indicator_cell_le {n l p : ℕ} (hp : 1 ≤ p)
    (Y : ℕ → ℝ) {a b : EReal} (hab : a < b) :
    ∫ b_draw, (sSup (Set.range fun x : Set.Ico a b ↦
        |(Real.sqrt (p : ℝ))⁻¹ * ∑ r : Fin p,
          ((∑ s ∈ Finset.range l,
              if a < (Y ((b_draw r).val + s) : EReal) ∧ (Y ((b_draw r).val + s) : EReal) ≤ x.val
              then (1 : ℝ) else 0) -
            ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1), ∑ s ∈ Finset.range l,
              if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) ≤ x.val
              then (1 : ℝ) else 0)|))
        ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) ≤
      35 * Real.sqrt (((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - l + 1),
        (∑ s ∈ Finset.range l,
          if a < (Y (i.val + s) : EReal) ∧ (Y (i.val + s) : EReal) < b
          then (1 : ℝ) else 0) ^ 2) := by
  obtain ⟨hfa, hf_mono, hfM, hfin⟩ := mbbCellCount_hypotheses Y n l a b
  exact integral_mbbUnifProb_sup_monotone_cell_le hp
    (mbbCellCount Y n l a) (mbbCellTotal Y n l a b) hab hfa hf_mono hfM hfin

end MonotoneSymmetrization

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Concrete nontrivial witness at $p = 2$ verifying the exact Rademacher second-moment identity
and fourth-moment bound for $a = (1, 2)$. -/
theorem rademacher_moments_two_witness :
    let a : Fin 2 → ℝ := ![1, 2]
    (∑ ε : Fin 2 → Bool, (∑ r : Fin 2, if ε r then a r else -a r) ^ 2 = 20) ∧
    (∑ ε : Fin 2 → Bool, (∑ r : Fin 2, if ε r then a r else -a r) ^ 4 = 164) ∧
    (164 : ℝ) ≤ 3 * (2 : ℝ) ^ 2 * (∑ r : Fin 2, (a r) ^ 2) ^ 2 := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_rademacher_sq]; simp [a, Fin.sum_univ_two]; norm_num
  · rw [sum_fin_succ_bool, sum_fin_succ_bool]; simp [a, Fin.sum_univ_two]; norm_num
  · simp [a, Fin.sum_univ_two]; norm_num

/-- Concrete nontrivial positive witness for `avg_rademacher_sup_monotone_le` at $m = 0$, $p = 2$:
the nonzero monotone family $v_0 = (0, 0)$, $v_1 = (1, 2)$ has strictly positive Rademacher
supremum average and satisfies the universal bound with $18 \sqrt{5}$. -/
theorem avg_rademacher_sup_monotone_pos_witness :
    ∃ v : Fin 2 → Fin 2 → ℝ,
      (∀ r : Fin 2, v 0 r = 0) ∧
      (∀ s : Fin 1, ∀ r : Fin 2, v s.castSucc r ≤ v s.succ r) ∧
      0 < (2 : ℝ) ^ (-(2 : ℤ)) * ∑ ε : Fin 2 → Bool,
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦
          |∑ r : Fin 2, if ε r then v k r else -v k r|) ∧
      (2 : ℝ) ^ (-(2 : ℤ)) * ∑ ε : Fin 2 → Bool,
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦
          |∑ r : Fin 2, if ε r then v k r else -v k r|) ≤
        18 * Real.sqrt (∑ r : Fin 2, (v (Fin.last 1) r) ^ 2) := by
  let v : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else ![1, 2]
  have hv0 : ∀ r : Fin 2, v 0 r = 0 := fun _ ↦ by simp [v]
  have hv_mono : ∀ s : Fin 1, ∀ r : Fin 2, v s.castSucc r ≤ v s.succ r := fun s r ↦ by
    fin_cases s; fin_cases r <;> simp [v]
  refine ⟨v, hv0, hv_mono, ?_, avg_rademacher_sup_monotone_le v hv0 hv_mono⟩
  have hpos_term :
      0 < Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
        |∑ r : Fin 2, if (fun _ : Fin 2 ↦ true) r then v k r else -v k r|) := by
    have hmem := Finset.le_sup' (f := fun k : Fin 2 ↦
      |∑ r : Fin 2, if (fun _ : Fin 2 ↦ true) r then v k r else -v k r|)
      (Finset.mem_univ (1 : Fin 2))
    have hval : |∑ r : Fin 2, if (fun _ : Fin 2 ↦ true) r then v 1 r else -v 1 r| = 3 := by
      simp only [↓reduceIte, Fin.sum_univ_two, v, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    linarith
  have hsingle := Finset.single_le_sum
    (f := fun ε : Fin 2 → Bool ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
      |∑ r : Fin 2, if ε r then v k r else -v k r|))
    (fun ε _ ↦ (abs_nonneg _).trans
      (Finset.le_sup' (fun k : Fin 2 ↦ |∑ r : Fin 2, if ε r then v k r else -v k r|)
        (Finset.mem_univ 0)))
    (Finset.mem_univ (fun _ : Fin 2 ↦ true))
  exact mul_pos (by positivity) (lt_of_lt_of_le hpos_term hsingle)

end Witnesses

end ProbabilityTheory
