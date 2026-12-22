module

public import PaperLib.Probability.RoughPath.TwoDimVariation
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Two-Dimensional Variation of Covariance Kernels with Nonpositive Disjoint Increments

This module establishes a general deterministic criterion for finite two-dimensional
$1 / (2H)$-variation (`RoughPath.HasFiniteTwoDimPVar`) and a quantitative linear-in-length bound
with universal constant $6$ (`RoughPath.twoDimPVar_rpow_le_of_nonpos_disjoint`) for covariance
kernels $R : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ in the rough Hurst regime
$H \in (0, 1 / 2]$ whose rectangular increments are nonpositive on disjoint intervals and bounded
by $C_0 \min(\Delta u, \Delta v)^{2H}$ on arbitrary rectangles. Specializing to stationary-increment
variance representations via concavity of $x \mapsto x^{2H}$ on $[0, \infty)$ yields finite
two-dimensional $1 / (2H)$-variation and the uniform bound
$V_{1/(2H)}(\mathrm{fbmCov}\ H; [s, t]^2)^{1/(2H)} \le 6 (t - s)$ for the fractional Brownian
covariance kernel, complemented by the exact Brownian sharpness evaluation
$V_1(\mathrm{fbmCov}\ (1/2); [s, t]^2) = t - s$ under standard Lean axioms.

## Main declarations

* `RoughPath.hasFiniteTwoDimPVar_of_nonpos_disjoint`,
  `RoughPath.twoDimPVar_rpow_le_of_nonpos_disjoint`: general $2\mathrm{D}$ $1 / (2H)$-variation
  finiteness and quantitative $6 C_0^{1/(2H)} (t - s)$ bound for kernels with nonpositive disjoint
  rectangular increments ($0 < H \le 1 / 2$).
* `RoughPath.abs_rectIncrement_half_sub_le`,
  `RoughPath.rectIncrement_half_sub_nonpos_of_concaveOn`: rectangular Hölder bound and disjoint
  nonpositivity for covariance kernels of the form
  $R(x, y) = \frac{1}{2}(v(x) + v(y) - g(|x - y|))$ with concave variogram $g$.
* `RoughPath.hasFiniteTwoDimPVar_fbmCov`, `RoughPath.twoDimPVar_fbmCov_rpow_le`: finite
  $2\mathrm{D}$ $1 / (2H)$-variation and uniform constant-$6$ bound for
  `ProbabilityTheory.fbmCov H` on $[s, t]^2$ ($0 < H \le 1 / 2$, $0 \le s \le t$).
* `RoughPath.rectIncrement_min_nonneg`, `RoughPath.twoDimPVar_min`,
  `RoughPath.rectIncrement_fbmCov_half_eq_zero_of_disjoint`, `RoughPath.twoDimPVar_fbmCov_half`,
  `RoughPath.twoDimPVar_fbmCov_half_zero`: exact Brownian ($H = 1 / 2$) sharpness benchmarks
  establishing $V_1(\mathrm{fbmCov}\ (1/2); [s, t]^2) = t - s$ and $V_1(\mathrm{fbmCov}\ (1/2);
  [0, T]^2) = T$.

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped NNReal

namespace RoughPath

/-! ### General 2D $1 / (2H)$-variation criterion for nonpositive disjoint increments -/

section NonposDisjointTwoDimPVar

private lemma sum_rpow_le_rpow_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} {ρ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hρ : 1 ≤ ρ) :
    (∑ i ∈ s, f i ^ ρ) ≤ (∑ i ∈ s, f i) ^ ρ := by
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow (by linarith : ρ ≠ 0)]
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hstep := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hconv : f a ^ ρ + (∑ i ∈ t, f i) ^ ρ ≤ (f a + ∑ i ∈ t, f i) ^ ρ := by
      have hnn := NNReal.add_rpow_le_rpow_add (Real.toNNReal (f a))
        (Real.toNNReal (∑ i ∈ t, f i)) hρ
      have hcast : ((Real.toNNReal (f a) : ℝ) ^ ρ + (Real.toNNReal (∑ i ∈ t, f i) : ℝ) ^ ρ) ≤
          ((Real.toNNReal (f a) : ℝ) + (Real.toNNReal (∑ i ∈ t, f i) : ℝ)) ^ ρ := by
        exact_mod_cast hnn
      rwa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ ht] at hcast
    exact (add_le_add_right hstep _).trans hconv

private lemma filter_downward_eq_range {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ ⦃j j' : ℕ⦄, j < n → j' ≤ j → P j → P j') :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  set J := (Finset.range n).filter P
  refine (Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by simp)).symm
  have hj_lt : j < J.card := Finset.mem_range.mp hj
  by_contra hjJ
  have hsub : J ⊆ Finset.range j := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxr, hPx⟩
    refine Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hjJ ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hge.trans_lt (Finset.mem_range.mp hxr)),
      hdown (Finset.mem_range.mp hxr) hge hPx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

private lemma card_overlapping_short_le_two {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Iic n))
    (a b : ℝ) :
    ((Finset.range n).filter
        fun j ↦ a < v (j + 1) ∧ v j < b ∧ b - a ≤ v (j + 1) - v j).card ≤ 2 := by
  set J := (Finset.range n).filter fun j ↦ a < v (j + 1) ∧ v j < b ∧ b - a ≤ v (j + 1) - v j
  by_contra hgt
  have h1_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let j₁ := J.min' h1_ne
  have hj₁_mem : j₁ ∈ J := Finset.min'_mem J h1_ne
  let J₁ := J.erase j₁
  have h2_ne : J₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₁_mem]; omega)
  let j₂ := J₁.min' h2_ne
  have hj₂_mem₁ : j₂ ∈ J₁ := Finset.min'_mem J₁ h2_ne
  have hj₂_mem : j₂ ∈ J := Finset.mem_of_mem_erase hj₂_mem₁
  let J₂ := J₁.erase j₂
  have h3_ne : J₂.Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hj₂_mem₁, Finset.card_erase_of_mem hj₁_mem]; omega)
  let j₃ := J₂.min' h3_ne
  have hj₃_mem₂ : j₃ ∈ J₂ := Finset.min'_mem J₂ h3_ne
  have hj₃_mem₁ : j₃ ∈ J₁ := Finset.mem_of_mem_erase hj₃_mem₂
  have hj₃_mem : j₃ ∈ J := Finset.mem_of_mem_erase hj₃_mem₁
  have hj₁₂ : j₁ < j₂ := lt_of_le_of_ne (Finset.min'_le J j₂ hj₂_mem)
    (Finset.ne_of_mem_erase hj₂_mem₁).symm
  have hj₂₃ : j₂ < j₃ := lt_of_le_of_ne (Finset.min'_le J₁ j₃ hj₃_mem₁)
    (Finset.ne_of_mem_erase hj₃_mem₂).symm
  rcases Finset.mem_filter.mp hj₁_mem with ⟨_, ha_lt, _, _⟩
  rcases Finset.mem_filter.mp hj₂_mem with ⟨_, _, _, hlen⟩
  rcases Finset.mem_filter.mp hj₃_mem with ⟨hj₃r, _, hlt_b, _⟩
  have hn₃ : j₃ < n := Finset.mem_range.mp hj₃r
  have hv₁₂ : v (j₁ + 1) ≤ v j₂ := hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
  have hv₂₃ : v (j₂ + 1) ≤ v j₃ := hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
  linarith

private lemma sum_left_disjoint_le {R : ℝ × ℝ → ℝ} {H s t C₀ : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    (hdisj : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ → (u₂ ≤ v₁ ∨ v₂ ≤ u₁) →
      rectIncrement R (u₁, u₂) (v₁, v₂) ≤ 0)
    (hinc : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C₀ * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {m n : ℕ} {u v : ℕ → ℝ} (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc s t) :
    (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ (1 / (2 * H))) ≤
      C₀ ^ (1 / (2 * H)) * (t - s) := by
  classical
  set ρ : ℝ := 1 / (2 * H)
  have hρ1 : 1 ≤ ρ := (one_le_div (by positivity)).mpr (by linarith)
  have hrow : ∀ i ∈ Finset.range m,
      (∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i),
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤
        C₀ ^ ρ * (u (i + 1) - u i) := fun i hi ↦ by
    have hi' : i < m := Finset.mem_range.mp hi
    have hui_le : u i ≤ u (i + 1) := hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
    set J := (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i)
    have hJ_eq : J = Finset.range J.card := filter_downward_eq_range fun j j' hj hj' hP ↦
      (hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)).trans hP
    have hk_le : J.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    rcases Nat.eq_zero_or_pos J.card with hk0 | _
    · rw [hJ_eq, hk0, Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (Real.rpow_nonneg hC₀ ρ) (sub_nonneg.mpr hui_le)
    · have hnonpos : ∀ j ∈ Finset.range J.card,
          rectIncrement R (u i, u (i + 1)) (v j, v (j + 1)) ≤ 0 := fun j hj ↦ by
        have hjJ : j ∈ J := hJ_eq ▸ hj
        have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_of_mem_filter j hjJ)
        exact hdisj (u i) (hus i hi'.le) (u (i + 1)) (hus (i + 1) hi') hui_le
          (v j) (hvs j hj_lt.le) (v (j + 1)) (hvs (j + 1) hj_lt)
          (hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega))
          (Or.inr (Finset.mem_filter.mp hjJ).2)
      have habs_eq : ∀ j ∈ Finset.range J.card,
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| =
            -rectIncrement R (u i, u (i + 1)) (v j, v (j + 1)) :=
        fun j hj ↦ abs_of_nonpos (hnonpos j hj)
      have htel : ∑ j ∈ Finset.range J.card, (-rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))) =
          |rectIncrement R (u i, u (i + 1)) (v 0, v J.card)| := by
        have hsum_neg : ∑ j ∈ Finset.range J.card,
            (-rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))) =
            -rectIncrement R (u i, u (i + 1)) (v 0, v J.card) := by
          rw [Finset.sum_neg_distrib, sum_rectIncrement_right]
        have hsum_nonneg : 0 ≤ -rectIncrement R (u i, u (i + 1)) (v 0, v J.card) := by
          rw [← hsum_neg]; exact Finset.sum_nonneg fun j hj ↦ neg_nonneg.mpr (hnonpos j hj)
        exact hsum_neg.trans (abs_of_nonpos (by linarith)).symm
      have hv0k : v 0 ≤ v J.card :=
        hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
      have hbd := hinc (u i) (hus i hi'.le) (u (i + 1)) (hus (i + 1) hi') hui_le
        (v 0) (hvs 0 (Nat.zero_le n)) (v J.card) (hvs J.card hk_le) hv0k
      have hmin0 : 0 ≤ min (u (i + 1) - u i) (v J.card - v 0) :=
        le_min (sub_nonneg.mpr hui_le) (sub_nonneg.mpr hv0k)
      rw [hJ_eq]
      calc ∑ j ∈ Finset.range J.card, |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ
          = ∑ j ∈ Finset.range J.card, (-rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))) ^ ρ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [habs_eq j hj]
        _ ≤ (∑ j ∈ Finset.range J.card,
              (-rectIncrement R (u i, u (i + 1)) (v j, v (j + 1)))) ^ ρ :=
            sum_rpow_le_rpow_sum_of_nonneg _ (fun j hj ↦ neg_nonneg.mpr (hnonpos j hj)) hρ1
        _ = |rectIncrement R (u i, u (i + 1)) (v 0, v J.card)| ^ ρ := by rw [htel]
        _ ≤ (C₀ * min (u (i + 1) - u i) (v J.card - v 0) ^ (2 * H)) ^ ρ :=
            Real.rpow_le_rpow (abs_nonneg _) hbd (by linarith)
        _ = C₀ ^ ρ * min (u (i + 1) - u i) (v J.card - v 0) := by
            rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hmin0 _), ← Real.rpow_mul hmin0,
              mul_one_div_cancel (by positivity : 2 * H ≠ 0), Real.rpow_one]
        _ ≤ C₀ ^ ρ * (u (i + 1) - u i) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hC₀ ρ)
  calc _ ≤ ∑ i ∈ Finset.range m, C₀ ^ ρ * (u (i + 1) - u i) := Finset.sum_le_sum hrow
    _ ≤ C₀ ^ ρ * (t - s) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        rcases Nat.eq_zero_or_pos m with rfl | _
        · simp only [sub_self, mul_zero]
          have h0 := hus 0 le_rfl
          exact mul_nonneg (Real.rpow_nonneg hC₀ ρ) (sub_nonneg.mpr (h0.1.trans h0.2))
        · exact mul_le_mul_of_nonneg_left
            (sub_le_sub (hus m le_rfl).2 (hus 0 (Nat.zero_le m)).1) (Real.rpow_nonneg hC₀ ρ)

private lemma sum_overlapping_short_le {R : ℝ × ℝ → ℝ} {H s t C₀ : ℝ}
    (hH0 : 0 < H) (hC₀ : 0 ≤ C₀)
    (hinc : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C₀ * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {m n : ℕ} {u v : ℕ → ℝ} (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc s t) :
    (∑ i ∈ Finset.range m,
      ∑ j ∈ (Finset.range n).filter
          (fun j ↦ u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ (1 / (2 * H))) ≤
      2 * C₀ ^ (1 / (2 * H)) * (t - s) := by
  classical
  set ρ : ℝ := 1 / (2 * H)
  have hρ0 : 0 ≤ ρ := by positivity
  have hrow : ∀ i ∈ Finset.range m,
      (∑ j ∈ (Finset.range n).filter
          (fun j ↦ u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤
      2 * C₀ ^ ρ * (u (i + 1) - u i) := fun i hi ↦ by
    have hi' : i < m := Finset.mem_range.mp hi
    have hui_le : u i ≤ u (i + 1) := hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
    set J := (Finset.range n).filter
      (fun j ↦ u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j)
    have hcard : (J.card : ℝ) ≤ 2 := by
      exact_mod_cast card_overlapping_short_le_two hv (u i) (u (i + 1))
    have hcell : ∀ j ∈ J,
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ ≤ C₀ ^ ρ * (u (i + 1) - u i) :=
      fun j hj ↦ by
        have hj' : j < n := Finset.mem_range.mp (Finset.mem_of_mem_filter j hj)
        have hvj_le : v j ≤ v (j + 1) :=
          hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
        have hbd := hinc (u i) (hus i hi'.le) (u (i + 1)) (hus (i + 1) hi') hui_le
          (v j) (hvs j hj'.le) (v (j + 1)) (hvs (j + 1) hj') hvj_le
        have hmin0 : 0 ≤ min (u (i + 1) - u i) (v (j + 1) - v j) :=
          le_min (sub_nonneg.mpr hui_le) (sub_nonneg.mpr hvj_le)
        calc |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ
            ≤ (C₀ * min (u (i + 1) - u i) (v (j + 1) - v j) ^ (2 * H)) ^ ρ :=
              Real.rpow_le_rpow (abs_nonneg _) hbd hρ0
          _ = C₀ ^ ρ * min (u (i + 1) - u i) (v (j + 1) - v j) := by
              rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hmin0 _), ← Real.rpow_mul hmin0,
                mul_one_div_cancel (by positivity : 2 * H ≠ 0), Real.rpow_one]
          _ ≤ C₀ ^ ρ * (u (i + 1) - u i) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hC₀ ρ)
    calc ∑ j ∈ J, |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ
        ≤ ∑ _j ∈ J, C₀ ^ ρ * (u (i + 1) - u i) := Finset.sum_le_sum hcell
      _ = (J.card : ℝ) * (C₀ ^ ρ * (u (i + 1) - u i)) := by simp [Finset.sum_const]
      _ ≤ 2 * (C₀ ^ ρ * (u (i + 1) - u i)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.rpow_nonneg hC₀ ρ)
            (sub_nonneg.mpr hui_le))
      _ = 2 * C₀ ^ ρ * (u (i + 1) - u i) := by ring
  calc _ ≤ ∑ i ∈ Finset.range m, 2 * C₀ ^ ρ * (u (i + 1) - u i) := Finset.sum_le_sum hrow
    _ ≤ 2 * C₀ ^ ρ * (t - s) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        rcases Nat.eq_zero_or_pos m with rfl | _
        · simp only [sub_self, mul_zero]
          have h0 := hus 0 le_rfl
          exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hC₀ ρ))
            (sub_nonneg.mpr (h0.1.trans h0.2))
        · exact mul_le_mul_of_nonneg_left
            (sub_le_sub (hus m le_rfl).2 (hus 0 (Nat.zero_le m)).1)
            (mul_nonneg zero_le_two (Real.rpow_nonneg hC₀ ρ))

private lemma grid_sum_rpow_le_six_of_nonpos_disjoint {R : ℝ × ℝ → ℝ} {H s t C₀ : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    (hdisj : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ → (u₂ ≤ v₁ ∨ v₂ ≤ u₁) →
      rectIncrement R (u₁, u₂) (v₁, v₂) ≤ 0)
    (hinc : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C₀ * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {m n : ℕ} {u v : ℕ → ℝ} (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t)
    (hv : MonotoneOn v (Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc s t) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ (1 / (2 * H))) ≤
      6 * C₀ ^ (1 / (2 * H)) * (t - s) := by
  classical
  set ρ : ℝ := 1 / (2 * H)
  let Rswap : ℝ × ℝ → ℝ := fun xy ↦ R (xy.2, xy.1)
  have hdisj_swap : ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ → (v₂ ≤ u₁ ∨ u₂ ≤ v₁) →
      rectIncrement Rswap (v₁, v₂) (u₁, u₂) ≤ 0 :=
    fun v₁ hv1 v₂ hv2 hv' u₁ hu1 u₂ hu2 hu' h ↦ by
      rw [rectIncrement_swap]; exact hdisj u₁ hu1 u₂ hu2 hu' v₁ hv1 v₂ hv2 hv' h.symm
  have hinc_swap : ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      |rectIncrement Rswap (v₁, v₂) (u₁, u₂)| ≤ C₀ * min (v₂ - v₁) (u₂ - u₁) ^ (2 * H) :=
    fun v₁ hv1 v₂ hv2 hv' u₁ hu1 u₂ hu2 hu' ↦ by
      rw [rectIncrement_swap, min_comm]; exact hinc u₁ hu1 u₂ hu2 hu' v₁ hv1 v₂ hv2 hv'
  have h1 := sum_left_disjoint_le hH0 hH1 hC₀ hdisj hinc hu hus hv hvs
  have h2 := sum_left_disjoint_le hH0 hH1 hC₀ hdisj_swap hinc_swap hv hvs hu hus
  have h3 := sum_overlapping_short_le hH0 hC₀ hinc hu hus hv hvs
  have h4 := sum_overlapping_short_le hH0 hC₀ hinc_swap hv hvs hu hus
  have h2s : (∑ j ∈ Finset.range n, ∑ i ∈ (Finset.range m).filter (fun i ↦ u (i + 1) ≤ v j),
      |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤ C₀ ^ ρ * (t - s) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_) h2
    rw [rectIncrement_swap]
  have h4s : (∑ j ∈ Finset.range n,
      ∑ i ∈ (Finset.range m).filter
          (fun i ↦ v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤ 2 * C₀ ^ ρ * (t - s) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_) h4
    rw [rectIncrement_swap]
  have h2' : (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) ≤ v j),
      |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤ C₀ ^ ρ * (t - s) := by
    calc _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
            if u (i + 1) ≤ v j then |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ
            else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ j ∈ Finset.range n, ∑ i ∈ (Finset.range m).filter (fun i ↦ u (i + 1) ≤ v j),
            |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ C₀ ^ ρ * (t - s) := h2s
  have h4' : (∑ i ∈ Finset.range m,
      ∑ j ∈ (Finset.range n).filter
          (fun j ↦ v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) ≤ 2 * C₀ ^ ρ * (t - s) := by
    calc _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
            if v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i then
              |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ j ∈ Finset.range n,
            ∑ i ∈ (Finset.range m).filter
                (fun i ↦ v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i),
              |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ 2 * C₀ ^ ρ * (t - s) := h4s
  have hcover : ∀ i ∈ Finset.range m,
      (∑ j ∈ Finset.range n, ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ ρ) ≤
        (∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i),
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) ≤ v j),
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
        (∑ j ∈ (Finset.range n).filter
            (fun j ↦ u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
        (∑ j ∈ (Finset.range n).filter
            (fun j ↦ v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i),
          |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) := fun i _ ↦ by
    simp_rw [Real.norm_eq_abs, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a := |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ
    have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) ρ
    have hite : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then a else 0) := fun P _ ↦ by
      by_cases hP : P <;> simp [hP, ha]
    by_cases hc1 : v (j + 1) ≤ u i
    · have h1le : a ≤ if v (j + 1) ≤ u i then a else 0 := by simp [hc1]
      linarith [hite (u (i + 1) ≤ v j),
        hite (u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
        hite (v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i)]
    · by_cases hc2 : u (i + 1) ≤ v j
      · have h2le : a ≤ if u (i + 1) ≤ v j then a else 0 := by simp [hc2]
        linarith [hite (v (j + 1) ≤ u i),
          hite (u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
          hite (v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i)]
      · push Not at hc1 hc2
        rcases le_total (u (i + 1) - u i) (v (j + 1) - v j) with hle | hge
        · have hc3 : u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j :=
            ⟨hc1, hc2, hle⟩
          have h3le : a ≤ if u i < v (j + 1) ∧ v j < u (i + 1) ∧
              u (i + 1) - u i ≤ v (j + 1) - v j then a else 0 := by simp [hc3]
          linarith [hite (v (j + 1) ≤ u i), hite (u (i + 1) ≤ v j),
            hite (v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i)]
        · have hc4 : v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i :=
            ⟨hc2, hc1, hge⟩
          have h4le : a ≤ if v j < u (i + 1) ∧ u i < v (j + 1) ∧
              v (j + 1) - v j ≤ u (i + 1) - u i then a else 0 := by simp [hc4]
          linarith [hite (v (j + 1) ≤ u i), hite (u (i + 1) ≤ v j),
            hite (u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j)]
  have hsum_cover : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ ρ) ≤
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) ≤ v j),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
          (fun j ↦ u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
          (fun j ↦ v j < u (i + 1) ∧ u i < v (j + 1) ∧ v (j + 1) - v j ≤ u (i + 1) - u i),
        |rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))| ^ ρ) := by
    refine (Finset.sum_le_sum hcover).trans_eq ?_
    simp only [Finset.sum_add_distrib]
  linarith

/-- **General 2D $1 / (2H)$-variation criterion for nonpositively correlated disjoint increments**:
if $H \in (0, 1 / 2]$, $C_0 \ge 0$, $R$ has nonpositive rectangular increments on disjoint
subintervals of $[s, t]$, and $|R\binom{u_1, u_2}{v_1, v_2}| \le C_0 \min(u_2 - u_1,
v_2 - v_1)^{2H}$ on $[s, t]$, then $R$ has finite 2D $1 / (2H)$-variation on $[s, t]^2$. -/
theorem hasFiniteTwoDimPVar_of_nonpos_disjoint {R : ℝ × ℝ → ℝ} {H s t C₀ : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    (hdisj : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ → (u₂ ≤ v₁ ∨ v₂ ≤ u₁) →
      rectIncrement R (u₁, u₂) (v₁, v₂) ≤ 0)
    (hinc : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C₀ * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H)) :
    HasFiniteTwoDimPVar (1 / (2 * H)) R s t s t :=
  hasFiniteTwoDimPVar_of_sum_norm_rpow_le (by positivity) fun _ _ _ _ hu hus hv hvs ↦
    grid_sum_rpow_le_six_of_nonpos_disjoint hH0 hH1 hC₀ hdisj hinc hu hus hv hvs

/-- **Quantitative 2D $1 / (2H)$-variation bound for nonpositively correlated disjoint increments**:
if $H \in (0, 1 / 2]$, $s \le t$, $C_0 \ge 0$, and $R$ satisfies the disjoint nonpositivity and
rectangular $2H$-Hölder conditions on $[s, t]$, then
$V_{1/(2H)}(R; [s, t]^2)^{1/(2H)} \le 6 C_0^{1/(2H)} (t - s)$. -/
theorem twoDimPVar_rpow_le_of_nonpos_disjoint {R : ℝ × ℝ → ℝ} {H s t C₀ : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) (hst : s ≤ t) (hC₀ : 0 ≤ C₀)
    (hdisj : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ → (u₂ ≤ v₁ ∨ v₂ ≤ u₁) →
      rectIncrement R (u₁, u₂) (v₁, v₂) ≤ 0)
    (hinc : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ →
      |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C₀ * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H)) :
    twoDimPVar (1 / (2 * H)) R s t s t ^ (1 / (2 * H)) ≤ 6 * C₀ ^ (1 / (2 * H)) * (t - s) := by
  set ρ : ℝ := 1 / (2 * H)
  have hρ0 : 0 < ρ := by positivity
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  set B : ℝ := (6 * C₀ ^ ρ * (t - s)) ^ (1 / ρ)
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hBp : B ^ ρ = 6 * C₀ ^ ρ * (t - s) := by
    dsimp only [B]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hρ0.ne', Real.rpow_one]
  have hle : twoDimPVar ρ R s t s t ≤ B :=
    twoDimPVar_le_of_sum_norm_rpow_le hρ0 hB0 fun _ _ _ _ hu hus hv hvs ↦
      hBp ▸ grid_sum_rpow_le_six_of_nonpos_disjoint hH0 hH1 hC₀ hdisj hinc hu hus hv hvs
  exact (Real.rpow_le_rpow (twoDimPVar_nonneg ρ R s t s t) hle hρ0.le).trans_eq hBp

/-! ### Concave variogram specialization and fractional Brownian covariance -/

/-- Increment-variance rectangular bound: if $R(x, y) = \frac{1}{2}(v(x) + v(y) - g(|x - y|))$ and
$|g(a) - g(b)| \le C_g |a - b|^{2H}$ on $[0, \infty)$ ($0 < H$, $0 \le C_g$), then
$|R\binom{u_1, u_2}{v_1, v_2}| \le C_g \min(u_2 - u_1, v_2 - v_1)^{2H}$ for $u_1 \le u_2,
v_1 \le v_2$. -/
theorem abs_rectIncrement_half_sub_le {v g : ℝ → ℝ} {H C_g : ℝ} (hH0 : 0 < H) (hCg : 0 ≤ C_g)
    (hg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → |g a - g b| ≤ C_g * |a - b| ^ (2 * H))
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    |rectIncrement (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * (v xy.1 + v xy.2 - g |xy.1 - xy.2|))
        (u₁, u₂) (v₁, v₂)| ≤
      C_g * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) := by
  let R : ℝ × ℝ → ℝ := fun xy ↦ (1 / 2 : ℝ) * (v xy.1 + v xy.2 - g |xy.1 - xy.2|)
  have hv_bd : |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C_g * (v₂ - v₁) ^ (2 * H) := by
    have hrew : rectIncrement R (u₁, u₂) (v₁, v₂) =
        (1 / 2 : ℝ) * ((g |u₂ - v₁| - g |u₂ - v₂|) - (g |u₁ - v₁| - g |u₁ - v₂|)) := by
      simp only [rectIncrement_apply, R]; ring
    have hd1 : |(|u₂ - v₁| - |u₂ - v₂|)| ≤ v₂ - v₁ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (u₂ - v₁) - (u₂ - v₂) = v₂ - v₁ by ring, abs_of_nonneg (sub_nonneg.mpr hv)])
    have hd2 : |(|u₁ - v₁| - |u₁ - v₂|)| ≤ v₂ - v₁ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (u₁ - v₁) - (u₁ - v₂) = v₂ - v₁ by ring, abs_of_nonneg (sub_nonneg.mpr hv)])
    have hg1 := (hg (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd1 (by positivity)) hCg)
    have hg2 := (hg (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd2 (by positivity)) hCg)
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_sub (g |u₂ - v₁| - g |u₂ - v₂|) (g |u₁ - v₁| - g |u₁ - v₂|)]
  have hu_bd : |rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C_g * (u₂ - u₁) ^ (2 * H) := by
    have hrew : rectIncrement R (u₁, u₂) (v₁, v₂) =
        (1 / 2 : ℝ) * ((g |u₂ - v₁| - g |u₁ - v₁|) - (g |u₂ - v₂| - g |u₁ - v₂|)) := by
      simp only [rectIncrement_apply, R]; ring
    have hd1 : |(|u₂ - v₁| - |u₁ - v₁|)| ≤ u₂ - u₁ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (u₂ - v₁) - (u₁ - v₁) = u₂ - u₁ by ring, abs_of_nonneg (sub_nonneg.mpr hu)])
    have hd2 : |(|u₂ - v₂| - |u₁ - v₂|)| ≤ u₂ - u₁ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (u₂ - v₂) - (u₁ - v₂) = u₂ - u₁ by ring, abs_of_nonneg (sub_nonneg.mpr hu)])
    have hg1 := (hg (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd1 (by positivity)) hCg)
    have hg2 := (hg (abs_nonneg _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd2 (by positivity)) hCg)
    rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_sub (g |u₂ - v₁| - g |u₁ - v₁|) (g |u₂ - v₂| - g |u₁ - v₂|)]
  rcases min_choice (u₂ - u₁) (v₂ - v₁) with hmin | hmin <;> rw [hmin]
  · exact hu_bd
  · exact hv_bd

private lemma concaveOn_add_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) {a c Δ : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hΔ : 0 ≤ Δ) :
    g a + g (c + Δ) ≤ g (a + Δ) + g c := by
  set L : ℝ := c - a + Δ
  have hL : 0 ≤ L := by dsimp [L]; linarith
  rcases hL.eq_or_lt with hL0 | hL_pos
  · have hac_eq : c = a := by dsimp [L] at hL0; linarith
    have hΔ0 : Δ = 0 := by dsimp [L] at hL0; linarith
    rw [hac_eq, hΔ0, add_zero]
  · set θ : ℝ := Δ / L
    have hθ0 : 0 ≤ θ := div_nonneg hΔ hL_pos.le
    have h1θ0 : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one hL_pos]; dsimp [L]; linarith
    have hcΔ : c + Δ ∈ Ici 0 := mem_Ici.mpr (by linarith)
    have h1 := hg.2 (mem_Ici.mpr ha) hcΔ h1θ0 hθ0 (by ring)
    have h2 := hg.2 (mem_Ici.mpr ha) hcΔ hθ0 h1θ0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hp1 : (1 - θ) * a + θ * (c + Δ) = a + Δ := by
      dsimp only [θ]; field_simp; dsimp only [L]; ring
    have hp2 : θ * a + (1 - θ) * (c + Δ) = c := by
      dsimp only [θ]; field_simp; dsimp only [L]; ring
    rw [hp1] at h1; rw [hp2] at h2; linarith

/-- Disjoint nonpositivity for kernels $R(x, y) = \frac{1}{2}(v(x) + v(y) - g(|x - y|))$ when $g$
is concave on $[0, \infty)$. -/
theorem rectIncrement_half_sub_nonpos_of_concaveOn {v g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g)
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hdisj : u₂ ≤ v₁ ∨ v₂ ≤ u₁) :
    rectIncrement (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * (v xy.1 + v xy.2 - g |xy.1 - xy.2|))
      (u₁, u₂) (v₁, v₂) ≤ 0 := by
  let R : ℝ × ℝ → ℝ := fun xy ↦ (1 / 2 : ℝ) * (v xy.1 + v xy.2 - g |xy.1 - xy.2|)
  have hord : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → b₁ ≤ b₂ → a₂ ≤ b₁ →
      rectIncrement R (a₁, a₂) (b₁, b₂) ≤ 0 := fun {a₁ a₂ b₁ b₂} ha _ hab ↦ by
    have hrew : rectIncrement R (a₁, a₂) (b₁, b₂) =
        (1 / 2 : ℝ) * (g (b₁ - a₂) + g ((b₂ - a₂) + (a₂ - a₁)) -
          (g ((b₁ - a₂) + (a₂ - a₁)) + g (b₂ - a₂))) := by
      rw [rectIncrement_apply]; dsimp only [R]
      rw [abs_sub_comm a₂ b₂, abs_of_nonneg (by linarith : 0 ≤ b₂ - a₂),
        abs_sub_comm a₁ b₂, abs_of_nonneg (by linarith : 0 ≤ b₂ - a₁),
        abs_sub_comm a₂ b₁, abs_of_nonneg (by linarith : 0 ≤ b₁ - a₂),
        abs_sub_comm a₁ b₁, abs_of_nonneg (by linarith : 0 ≤ b₁ - a₁)]
      rw [show (b₂ - a₂) + (a₂ - a₁) = b₂ - a₁ by ring,
        show (b₁ - a₂) + (a₂ - a₁) = b₁ - a₁ by ring]
      ring
    have hmaj := concaveOn_add_le hg (sub_nonneg.mpr hab)
      (by linarith : b₁ - a₂ ≤ b₂ - a₂) (sub_nonneg.mpr ha)
    rw [hrew]; linarith
  rcases hdisj with huv | hvu
  · exact hord hu hv huv
  · rw [rectIncrement_symm (fun x y ↦ by dsimp [R]; rw [abs_sub_comm]; ring)]
    exact hord hv hu hvu

private lemma abs_rpow_sub_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ α) := Real.concaveOn_rpow hα0.le hα1
  have hsub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ^ α - x ^ α ≤ (y - x) ^ α :=
    fun {x y} hx hxy ↦ by
      have hm := concaveOn_add_le hconc le_rfl hx (sub_nonneg.mpr hxy)
      rw [Real.zero_rpow hα0.ne', zero_add, zero_add, show x + (y - x) = y by ring] at hm
      linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (a ^ α) (b ^ α),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hα0.le)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hsub ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hα0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hsub hb hba

/-- **Finite 2D $1 / (2H)$-variation of the fractional Brownian covariance kernel** `fbmCov H` on
$[s, t]^2$ for $H \in (0, 1 / 2]$ and $0 \le s$. -/
theorem hasFiniteTwoDimPVar_fbmCov {H s t : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) (hs : 0 ≤ s) :
    HasFiniteTwoDimPVar (1 / (2 * H))
      (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal) s t s t := by
  let Rf : ℝ × ℝ → ℝ := fun uv ↦
    (1 / 2 : ℝ) * (|uv.1| ^ (2 * H) + |uv.2| ^ (2 * H) - |uv.1 - uv.2| ^ (2 * H))
  have heq_on : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      fbmCov H u.toNNReal v.toNNReal = Rf (u, v) := fun u hu v hv ↦ by
    have hu0 : 0 ≤ u := hs.trans hu.1
    have hv0 : 0 ≤ v := hs.trans hv.1
    rw [fbmCov_apply, Real.coe_toNNReal u hu0, Real.coe_toNNReal v hv0]
    dsimp only [Rf]
    rw [abs_of_nonneg hu0, abs_of_nonneg hv0, abs_sub_comm]
  have hrect_eq : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t,
      rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
        (u₁, u₂) (v₁, v₂) = rectIncrement Rf (u₁, u₂) (v₁, v₂) :=
    fun u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2 ↦ by
      simp only [rectIncrement_apply, heq_on u₂ hu2 v₂ hv2, heq_on u₁ hu1 v₂ hv2,
        heq_on u₂ hu2 v₁ hv1, heq_on u₁ hu1 v₁ hv1]
  have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ (2 * H)) :=
    Real.concaveOn_rpow (by positivity) (by linarith)
  refine hasFiniteTwoDimPVar_of_nonpos_disjoint hH0 hH1 zero_le_one
    (fun u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv hd ↦ ?_)
    (fun u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv ↦ ?_)
  · rw [hrect_eq u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2]
    exact rectIncrement_half_sub_nonpos_of_concaveOn
      (v := fun x : ℝ ↦ |x| ^ (2 * H)) (g := fun x : ℝ ↦ x ^ (2 * H)) hconc hu hv hd
  · rw [hrect_eq u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2]
    exact abs_rectIncrement_half_sub_le
      (v := fun x : ℝ ↦ |x| ^ (2 * H)) (g := fun x : ℝ ↦ x ^ (2 * H)) hH0 zero_le_one
      (fun a b ha hb ↦ by
        rw [one_mul]; exact abs_rpow_sub_rpow_le (by positivity) (by linarith) ha hb)
      hu hv

/-- **Uniform constant-$6$ 2D $1 / (2H)$-variation bound for `fbmCov H`** on $[s, t]^2$
($H \in (0, 1 / 2]$, $0 \le s \le t$):
$V_{1/(2H)}(\mathrm{fbmCov}\ H; [s, t]^2)^{1/(2H)} \le 6 (t - s)$. -/
theorem twoDimPVar_fbmCov_rpow_le {H s t : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    twoDimPVar (1 / (2 * H))
      (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal) s t s t ^ (1 / (2 * H)) ≤
      6 * (t - s) := by
  let Rf : ℝ × ℝ → ℝ := fun uv ↦
    (1 / 2 : ℝ) * (|uv.1| ^ (2 * H) + |uv.2| ^ (2 * H) - |uv.1 - uv.2| ^ (2 * H))
  have heq_on : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      fbmCov H u.toNNReal v.toNNReal = Rf (u, v) := fun u hu v hv ↦ by
    have hu0 : 0 ≤ u := hs.trans hu.1
    have hv0 : 0 ≤ v := hs.trans hv.1
    rw [fbmCov_apply, Real.coe_toNNReal u hu0, Real.coe_toNNReal v hv0]
    dsimp only [Rf]
    rw [abs_of_nonneg hu0, abs_of_nonneg hv0, abs_sub_comm]
  have hrect_eq : ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t,
      rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
        (u₁, u₂) (v₁, v₂) = rectIncrement Rf (u₁, u₂) (v₁, v₂) :=
    fun u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2 ↦ by
      simp only [rectIncrement_apply, heq_on u₂ hu2 v₂ hv2, heq_on u₁ hu1 v₂ hv2,
        heq_on u₂ hu2 v₁ hv1, heq_on u₁ hu1 v₁ hv1]
  have hconc : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ (2 * H)) :=
    Real.concaveOn_rpow (by positivity) (by linarith)
  have hbd := twoDimPVar_rpow_le_of_nonpos_disjoint hH0 hH1 hst zero_le_one
    (R := fun uv : ℝ × ℝ ↦ fbmCov H uv.1.toNNReal uv.2.toNNReal)
    (fun u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv hd ↦ by
      rw [hrect_eq u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2]
      exact rectIncrement_half_sub_nonpos_of_concaveOn
        (v := fun x : ℝ ↦ |x| ^ (2 * H)) (g := fun x : ℝ ↦ x ^ (2 * H)) hconc hu hv hd)
    (fun u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv ↦ by
      rw [hrect_eq u₁ hu1 u₂ hu2 v₁ hv1 v₂ hv2]
      exact abs_rectIncrement_half_sub_le
        (v := fun x : ℝ ↦ |x| ^ (2 * H)) (g := fun x : ℝ ↦ x ^ (2 * H)) hH0 zero_le_one
        (fun a b ha hb ↦ by
          rw [one_mul]; exact abs_rpow_sub_rpow_le (by positivity) (by linarith) ha hb) hu hv)
  simpa only [Real.one_rpow, mul_one] using hbd

/-! ### Brownian ($H = 1 / 2$) sharpness benchmarks -/

/-- Rectangular increments of the minimum kernel $(x, y) \mapsto \min(x, y)$ are nonnegative on
all ordered rectangles $[u_1, u_2] \times [v_1, v_2]$ ($u_1 \le u_2$, $v_1 \le v_2$). -/
theorem rectIncrement_min_nonneg {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ rectIncrement (fun xy : ℝ × ℝ ↦ min xy.1 xy.2) (u₁, u₂) (v₁, v₂) := by
  rw [rectIncrement_apply]
  rcases le_total u₂ v₂ with h1 | h1 <;>
    rcases le_total u₁ v₂ with h2 | h2 <;>
    rcases le_total u₂ v₁ with h3 | h3 <;>
    rcases le_total u₁ v₁ with h4 | h4 <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    linarith

/-- Exact two-dimensional $1$-variation of the minimum kernel $(x, y) \mapsto \min(x, y)$ on
$[s, t]^2$ ($s \le t$): $V_1(\min; [s, t]^2) = t - s$. -/
theorem twoDimPVar_min {s t : ℝ} (hst : s ≤ t) :
    twoDimPVar 1 (fun xy : ℝ × ℝ ↦ min xy.1 xy.2) s t s t = t - s := by
  let R : ℝ × ℝ → ℝ := fun xy ↦ min xy.1 xy.2
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hgrid : ∀ (m n : ℕ) (u v : ℕ → ℝ), MonotoneOn u (Iic m) → (∀ i ≤ m, u i ∈ Icc s t) →
      MonotoneOn v (Iic n) → (∀ j ≤ n, v j ∈ Icc s t) →
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ (1 : ℝ) ≤ (t - s) ^ (1 : ℝ) :=
    fun m n u v hu hus hv hvs ↦ by
      rw [Real.rpow_one]
      have hterm : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
          ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ (1 : ℝ) =
            rectIncrement R (u i, u (i + 1)) (v j, v (j + 1)) := fun i hi j hj ↦ by
        have hi' : i < m := Finset.mem_range.mp hi
        have hj' : j < n := Finset.mem_range.mp hj
        have hui : u i ≤ u (i + 1) :=
          hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
        have hvj : v j ≤ v (j + 1) :=
          hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
        rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (rectIncrement_min_nonneg hui hvj)]
      have hsum : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          ‖rectIncrement R (u i, u (i + 1)) (v j, v (j + 1))‖ ^ (1 : ℝ)) =
          rectIncrement R (u 0, u m) (v 0, v n) := by
        refine (Finset.sum_congr rfl fun i hi ↦
          Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj).trans ?_
        exact sum_rectIncrement_grid R m n u v
      rw [hsum, rectIncrement_apply]
      dsimp only [R]
      have hu0 : s ≤ u 0 := (hus 0 (Nat.zero_le m)).1
      have hum : u m ≤ t := (hus m le_rfl).2
      have hv0 : s ≤ v 0 := (hvs 0 (Nat.zero_le n)).1
      have hvn : v n ≤ t := (hvs n le_rfl).2
      have hu0m : u 0 ≤ u m := hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]) (Nat.zero_le m)
      have hv0n : v 0 ≤ v n := hv (by rw [mem_Iic]; omega) (by rw [mem_Iic]) (Nat.zero_le n)
      rcases le_total (u m) (v n) with h1 | h1 <;>
        rcases le_total (u 0) (v n) with h2 | h2 <;>
        rcases le_total (u m) (v 0) with h3 | h3 <;>
        rcases le_total (u 0) (v 0) with h4 | h4 <;>
        simp only [min_eq_left, min_eq_right, *] <;>
        linarith
  have hfin : HasFiniteTwoDimPVar 1 R s t s t :=
    hasFiniteTwoDimPVar_of_sum_norm_rpow_le zero_lt_one hgrid
  refine le_antisymm (twoDimPVar_le_of_sum_norm_rpow_le zero_lt_one hts hgrid) ?_
  have hlow := norm_rectIncrement_le_twoDimPVar zero_lt_one hfin
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have hdiag : ‖rectIncrement R (s, t) (s, t)‖ = t - s := by
    rw [rectIncrement_apply]
    dsimp only [R]
    rw [min_self, min_self, min_eq_left hst, min_eq_right hst, Real.norm_eq_abs,
      show t - s - s + s = t - s by ring, abs_of_nonneg hts]
  rwa [hdiag] at hlow

/-- At the Brownian Hurst exponent $H = 1 / 2$, disjoint rectangular increments of `fbmCov (1 / 2)`
vanish identically on $[0, \infty)^2$. -/
theorem rectIncrement_fbmCov_half_eq_zero_of_disjoint {u₁ u₂ v₁ v₂ : ℝ}
    (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv0 : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hdisj : u₂ ≤ v₁ ∨ v₂ ≤ u₁) :
    rectIncrement (fun uv : ℝ × ℝ ↦ fbmCov (1 / 2) uv.1.toNNReal uv.2.toNNReal)
      (u₁, u₂) (v₁, v₂) = 0 := by
  have hu2 : 0 ≤ u₂ := hu0.trans hu
  have hv2 : 0 ≤ v₂ := hv0.trans hv
  rw [rectIncrement_apply, fbmCov_half, fbmCov_half, fbmCov_half, fbmCov_half,
    Real.coe_toNNReal u₁ hu0, Real.coe_toNNReal u₂ hu2,
    Real.coe_toNNReal v₁ hv0, Real.coe_toNNReal v₂ hv2]
  rcases hdisj with huv | hvu
  · rw [min_eq_left (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]
    ring

/-- **Exact Brownian 2D $1$-variation sharpness**: for $0 \le s \le t$,
$V_1(\mathrm{fbmCov}\ (1 / 2); [s, t]^2) = t - s$, demonstrating that the linear scaling $t - s$ in
`RoughPath.twoDimPVar_fbmCov_rpow_le` at $H = 1 / 2$ ($1 / (2H) = 1$) is sharp. -/
theorem twoDimPVar_fbmCov_half {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    twoDimPVar 1 (fun uv : ℝ × ℝ ↦ fbmCov (1 / 2) uv.1.toNNReal uv.2.toNNReal) s t s t =
      t - s := by
  let R : ℝ × ℝ → ℝ := fun uv ↦ fbmCov (1 / 2) uv.1.toNNReal uv.2.toNNReal
  let Rmin : ℝ × ℝ → ℝ := fun xy ↦ min xy.1 xy.2
  have heq : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, R (u, v) = Rmin (u, v) := fun u hu v hv ↦ by
    dsimp only [R, Rmin]
    rw [fbmCov_half, Real.coe_toNNReal u (hs.trans hu.1), Real.coe_toNNReal v (hs.trans hv.1)]
  have hEP : twoDimEPVar 1 R s t s t = twoDimEPVar 1 Rmin s t s t := by
    refine le_antisymm (twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦ ?_)
      (twoDimEPVar_le_iff.mpr fun m n u v hu hus hv hvs ↦ ?_)
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
        (sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
      have hi' : i < m := Finset.mem_range.mp hi
      have hj' : j < n := Finset.mem_range.mp hj
      simp only [rectIncrement_apply, heq _ (hus _ hi') _ (hvs _ hj'),
        heq _ (hus _ hi'.le) _ (hvs _ hj'), heq _ (hus _ hi') _ (hvs _ hj'.le),
        heq _ (hus _ hi'.le) _ (hvs _ hj'.le)]
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
        (sum_enorm_rectIncrement_rpow_le_twoDimEPVar hu hus hv hvs)
      have hi' : i < m := Finset.mem_range.mp hi
      have hj' : j < n := Finset.mem_range.mp hj
      simp only [rectIncrement_apply, heq _ (hus _ hi') _ (hvs _ hj'),
        heq _ (hus _ hi'.le) _ (hvs _ hj'), heq _ (hus _ hi') _ (hvs _ hj'.le),
        heq _ (hus _ hi'.le) _ (hvs _ hj'.le)]
  rw [twoDimPVar_def, hEP, ← twoDimPVar_def, twoDimPVar_min hst]

/-- **Exact Brownian 2D $1$-variation on $[0, T]^2$**: for $0 \le T$,
$V_1(\mathrm{fbmCov}\ (1 / 2); [0, T]^2) = T$. -/
theorem twoDimPVar_fbmCov_half_zero {T : ℝ} (hT : 0 ≤ T) :
    twoDimPVar 1 (fun uv : ℝ × ℝ ↦ fbmCov (1 / 2) uv.1.toNNReal uv.2.toNNReal) 0 T 0 T = T := by
  simpa only [sub_zero] using twoDimPVar_fbmCov_half le_rfl hT

end NonposDisjointTwoDimPVar

end RoughPath
