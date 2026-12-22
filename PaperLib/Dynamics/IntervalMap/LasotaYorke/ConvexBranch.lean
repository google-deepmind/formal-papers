module

public import PaperLib.Dynamics.IntervalMap.GeneratingPartition
public import PaperLib.Dynamics.IntervalMap.LasotaYorke.LowerBound

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Piecewise Convex Expanding Interval Maps: Inverse Branches and Perron–Frobenius Operator

This module develops the branch calculus, concave inverse-branch weights, change-of-variables
formula, and Perron–Frobenius operator for piecewise convex expanding interval maps on `[0, 1)` in
the sense of Lasota and Yorke (1982, Theorem 4):

1. **Piecewise convex expanding maps (`Dynamics.IsLasotaYorkeMap`)**: partition properties,
   automatic lower bound `2 ≤ K`, expansion inequality `d_k * (y - x) ≤ T y - T x`, strict
   monotonicity, branch continuity, and Borel measurability of `restrictIcoMap T`.
2. **Concave inverse branches and right-derivative weights (`Dynamics.lyBranchTop`,
   `Dynamics.lyBranchInv`, `Dynamics.lyBranchWeight`)**: bijectivity onto `[0, b_k)`, concavity,
   `d_k⁻¹`-Lipschitz continuity, antitone positive right-derivative weight `w_k`, the concavity
   contraction estimate `t * w_k t ≤ ψ_k t - a_k`, and exact branch change of variables.
3. **Perron–Frobenius operator (`Dynamics.lyPerronFrobeniusOp`, `Dynamics.lyPerronFrobeniusIco`)**:
   Markov operator structure on `volume.restrict (Set.Ico 0 1)` and `restrictIcoMeasure volume`,
   Perron–Frobenius duality, preservation of nonnegative antitone densities, and the Lasota–Yorke
   origin bound for antitone densities.

## Main declarations

* `Dynamics.IsLasotaYorkeMap`, `Dynamics.isLasotaYorkeMap_def`, `Dynamics.isLasotaYorkeMap_iff`,
  `Dynamics.IsLasotaYorkeMap.two_le_K`, `Dynamics.IsLasotaYorkeMap.a_one_mem_Ioo`,
  `Dynamics.IsLasotaYorkeMap.hasDerivWithinAt_left`,
  `Dynamics.IsLasotaYorkeMap.derivWithin_mul_sub_le`,
  `Dynamics.IsLasotaYorkeMap.strictMonoOn_branch`, `Dynamics.IsLasotaYorkeMap.continuousOn_branch`,
  `Dynamics.IsLasotaYorkeMap.measurable_restrictIcoMap`.
* `Dynamics.lyBranchTop`, `Dynamics.lyBranchInv`, `Dynamics.lyBranchWeight`,
  `Dynamics.IsLasotaYorkeMap.image_branch_eq_Ico`, `Dynamics.IsLasotaYorkeMap.bijOn_lyBranchInv`,
  `Dynamics.IsLasotaYorkeMap.concaveOn_lyBranchInv`,
  `Dynamics.IsLasotaYorkeMap.lipschitzOnWith_lyBranchInv`,
  `Dynamics.IsLasotaYorkeMap.hasDerivWithinAt_lyBranchInv`,
  `Dynamics.IsLasotaYorkeMap.antitoneOn_lyBranchWeight`,
  `Dynamics.IsLasotaYorkeMap.mul_lyBranchWeight_le`,
  `Dynamics.IsLasotaYorkeMap.setIntegral_lyBranchInv_mul_lyBranchWeight`.
* `Dynamics.lyPerronFrobeniusOp`, `Dynamics.lyPerronFrobeniusIco`,
  `Dynamics.IsLasotaYorkeMap.setIntegral_lyPerronFrobeniusOp`,
  `Dynamics.IsLasotaYorkeMap.isMarkovOp_lyPerronFrobeniusOp`,
  `Dynamics.IsLasotaYorkeMap.antitoneOn_lyPerronFrobeniusOp`,
  `Dynamics.IsLasotaYorkeMap.lyPerronFrobeniusOp_zero_le_of_antitone`,
  `Dynamics.IsLasotaYorkeMap.isMarkovOp_lyPerronFrobeniusIco`,
  `Dynamics.IsLasotaYorkeMap.setIntegral_lyPerronFrobeniusIco`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Piecewise convex expanding interval maps -/

section Definition

/-- A real map `T : ℝ → ℝ` is a **Lasota–Yorke piecewise convex expanding map** with respect to the
strictly increasing partition `0 = a 0 < a 1 < ... < a K = 1` (`0 < K`) if `T` maps `[0, 1)` into
`[0, 1)`, is convex on each branch `[a_k, a_{k+1})`, satisfies `T (a_k) = 0`, has strictly positive
right derivative `derivWithin T [a_k, a_{k+1}) (a_k) > 0` on every branch, and is strictly expanding
at the origin (`1 < derivWithin T [a_0, a_1) (a_0)`). -/
def IsLasotaYorkeMap (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) : Prop :=
  0 < K ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
    Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) ∧
    (∀ k : Fin K, ConvexOn ℝ (Set.Ico (a k.castSucc) (a k.succ)) T) ∧
    (∀ k : Fin K, T (a k.castSucc) = 0) ∧
    (∀ k : Fin K, 0 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc)) ∧
    (∀ k : Fin K, k.val = 0 →
      1 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc))

/-- Definitional equality unfolding `Dynamics.IsLasotaYorkeMap`. -/
lemma isLasotaYorkeMap_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) :
    IsLasotaYorkeMap T a =
      (0 < K ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
        Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) ∧
        (∀ k : Fin K, ConvexOn ℝ (Set.Ico (a k.castSucc) (a k.succ)) T) ∧
        (∀ k : Fin K, T (a k.castSucc) = 0) ∧
        (∀ k : Fin K, 0 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc)) ∧
        (∀ k : Fin K, k.val = 0 →
          1 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc))) := rfl

/-- Logical characterization of `Dynamics.IsLasotaYorkeMap`. -/
@[simp, grind =]
lemma isLasotaYorkeMap_iff {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ} :
    IsLasotaYorkeMap T a ↔
      0 < K ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
        Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) ∧
        (∀ k : Fin K, ConvexOn ℝ (Set.Ico (a k.castSucc) (a k.succ)) T) ∧
        (∀ k : Fin K, T (a k.castSucc) = 0) ∧
        (∀ k : Fin K, 0 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc)) ∧
        (∀ k : Fin K, k.val = 0 →
          1 < derivWithin T (Set.Ico (a k.castSucc) (a k.succ)) (a k.castSucc)) := Iff.rfl

end Definition

namespace IsLasotaYorkeMap

variable {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ}

lemma K_pos (h : IsLasotaYorkeMap T a) : 0 < K := h.1

lemma a_zero (h : IsLasotaYorkeMap T a) : a 0 = 0 := h.2.1

lemma a_last (h : IsLasotaYorkeMap T a) : a (Fin.last K) = 1 := h.2.2.1

lemma strictMono_a (h : IsLasotaYorkeMap T a) : StrictMono a := h.2.2.2.1

lemma mapsTo (h : IsLasotaYorkeMap T a) : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) := h.2.2.2.2.1

lemma convexOn (h : IsLasotaYorkeMap T a) (k : Fin K) :
    ConvexOn ℝ (Ico (a k.castSucc) (a k.succ)) T := h.2.2.2.2.2.1 k

lemma apply_left (h : IsLasotaYorkeMap T a) (k : Fin K) : T (a k.castSucc) = 0 :=
  h.2.2.2.2.2.2.1 k

lemma derivWithin_pos (h : IsLasotaYorkeMap T a) (k : Fin K) :
    0 < derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) :=
  h.2.2.2.2.2.2.2.1 k

lemma derivWithin_zero_gt_one (h : IsLasotaYorkeMap T a) {k : Fin K} (hk : k.val = 0) :
    1 < derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) :=
  h.2.2.2.2.2.2.2.2 k hk

lemma a_lt_succ (h : IsLasotaYorkeMap T a) (k : Fin K) : a k.castSucc < a k.succ :=
  h.strictMono_a (Fin.castSucc_lt_succ (i := k))

lemma a_mem_Icc (h : IsLasotaYorkeMap T a) (i : Fin (K + 1)) : a i ∈ Icc (0 : ℝ) 1 :=
  ⟨h.a_zero ▸ h.strictMono_a.monotone (Fin.zero_le i),
    h.a_last ▸ h.strictMono_a.monotone (Fin.le_last i)⟩

lemma branch_subset_Ico (h : IsLasotaYorkeMap T a) (k : Fin K) :
    Ico (a k.castSucc) (a k.succ) ⊆ Ico (0 : ℝ) 1 :=
  Ico_subset_Ico (h.a_mem_Icc k.castSucc).1 (h.a_mem_Icc k.succ).2

lemma pairwise_disjoint_branch (h : IsLasotaYorkeMap T a) :
    Pairwise (Function.onFun Disjoint fun k : Fin K ↦ Ico (a k.castSucc) (a k.succ)) := by
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · refine disjoint_left.mpr fun x hj hk ↦ ?_
    have hle : a j.succ ≤ a k.castSucc :=
      h.strictMono_a.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
    linarith [hj.2, hk.1]
  · refine disjoint_left.mpr fun x hj hk ↦ ?_
    have hle : a k.succ ≤ a j.castSucc :=
      h.strictMono_a.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
    linarith [hk.2, hj.1]

/-- The branch intervals `[a_k, a_{k+1})` cover `[0, 1)`. -/
lemma iUnion_branch_eq_Ico (h : IsLasotaYorkeMap T a) :
    (⋃ k : Fin K, Ico (a k.castSucc) (a k.succ)) = Ico (0 : ℝ) 1 := by
  classical
  refine (iUnion_subset h.branch_subset_Ico).antisymm fun x hx ↦ ?_
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ a i ≤ x
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.a_zero.symm ▸ hx.1⟩⟩
  let i₀ : Fin (K + 1) := S.max' hS
  have hi₀_le : a i₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hi₀_lt : i₀.val < K := by
    by_contra hge
    have heq : i₀ = Fin.last K := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [heq, h.a_last] at hi₀_le
    exact not_lt_of_ge hi₀_le hx.2
  let k : Fin K := ⟨i₀.val, hi₀_lt⟩
  have hk_cast : k.castSucc = i₀ := Fin.ext rfl
  refine mem_iUnion.mpr ⟨k, hk_cast.symm ▸ hi₀_le, ?_⟩
  by_contra hge; push Not at hge
  have hle_max : k.succ ≤ i₀ :=
    Finset.le_max' S k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  have hval : k.succ.val ≤ i₀.val := hle_max
  simp only [Fin.val_succ, k] at hval; omega

/-- Because `derivWithin T [a_k, a_{k+1}) (a_k) > 0`, `T` is right-differentiable at `a_k` with that
derivative. -/
lemma hasDerivWithinAt_left (h : IsLasotaYorkeMap T a) (k : Fin K) :
    HasDerivWithinAt T (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))
      (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) := by
  have hdiff : DifferentiableWithinAt ℝ T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) := by
    by_contra hnd
    exact (h.derivWithin_pos k).ne' (derivWithin_zero_of_not_differentiableWithinAt hnd)
  exact hdiff.hasDerivWithinAt

/-- Convexity and positivity of the left-endpoint right derivative yield the uniform lower slope
bound `d_k * (y - x) ≤ T y - T x` for all `x ≤ y` in `[a_k, a_{k+1})`. -/
theorem derivWithin_mul_sub_le (h : IsLasotaYorkeMap T a) (k : Fin K) {x y : ℝ}
    (hx : x ∈ Ico (a k.castSucc) (a k.succ)) (hy : y ∈ Ico (a k.castSucc) (a k.succ))
    (hxy : x ≤ y) :
    derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) * (y - x) ≤ T y - T x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hleft_mem : a k.castSucc ∈ Ico (a k.castSucc) (a k.succ) :=
    left_mem_Ico.mpr (h.a_lt_succ k)
  have hslope :
      derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) ≤ slope T x y := by
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · rw [← hax]
      exact (h.convexOn k).le_slope_of_hasDerivWithinAt hleft_mem hy (hax.symm ▸ hlt)
        (h.hasDerivWithinAt_left k)
    · have h1 := (h.convexOn k).le_slope_of_hasDerivWithinAt hleft_mem hx hax
        (h.hasDerivWithinAt_left k)
      have h2 : slope T (a k.castSucc) x ≤ slope T x y := by
        rw [slope_comm T (a k.castSucc) x, slope_def_field, slope_def_field]
        exact (h.convexOn k).secant_mono hx hleft_mem hy hax.ne hlt.ne' (hax.trans hlt).le
      exact h1.trans h2
  rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hslope

/-- Every Lasota–Yorke piecewise convex expanding map has at least two partition intervals
(`2 ≤ K`). -/
theorem two_le_K (h : IsLasotaYorkeMap T a) : 2 ≤ K := by
  by_contra hlt
  have hK1 : K = 1 := by have := h.K_pos; omega
  let k0 : Fin K := ⟨0, h.K_pos⟩
  let d : ℝ := derivWithin T (Ico (a k0.castSucc) (a k0.succ)) (a k0.castSucc)
  have hd : 1 < d := h.derivWithin_zero_gt_one rfl
  have ha0 : a k0.castSucc = 0 := h.a_zero
  have ha1 : a k0.succ = 1 := by
    have : k0.succ = Fin.last K := Fin.ext (by simp [k0, hK1])
    rw [this, h.a_last]
  let x : ℝ := (1 + d⁻¹) / 2
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hd_inv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hx_mem : x ∈ Ico (a k0.castSucc) (a k0.succ) := by
    rw [ha0, ha1]; exact ⟨by dsimp [x]; positivity, by dsimp [x]; linarith⟩
  have hbound : d * (x - a k0.castSucc) ≤ T x - T (a k0.castSucc) :=
    h.derivWithin_mul_sub_le k0 (left_mem_Ico.mpr (h.a_lt_succ k0)) hx_mem hx_mem.1
  rw [h.apply_left k0, ha0, sub_zero, sub_zero] at hbound
  have hdx : 1 < d * x := by
    dsimp [x]; have hmul : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'; nlinarith
  have hTx : T x < 1 := (h.mapsTo (h.branch_subset_Ico k0 hx_mem)).2
  linarith

/-- The first interior breakpoint `a 1` lies strictly inside `(0, 1)`. -/
lemma a_one_mem_Ioo (h : IsLasotaYorkeMap T a) :
    a ⟨1, Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2) h.two_le_K)⟩ ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← h.a_zero]; exact h.strictMono_a (Fin.mk_lt_mk.mpr zero_lt_one)
  · rw [← h.a_last]
    exact h.strictMono_a (Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (by omega) h.two_le_K))

/-- `T` is strictly increasing on each branch interval `[a_k, a_{k+1})`. -/
lemma strictMonoOn_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    StrictMonoOn T (Ico (a k.castSucc) (a k.succ)) := fun x hx y hy hxy ↦ by
  have hpos := mul_pos (h.derivWithin_pos k) (sub_pos.mpr hxy)
  linarith [h.derivWithin_mul_sub_le k hx hy hxy.le]

/-- `T` is continuous on each branch interval `[a_k, a_{k+1})`. -/
lemma continuousOn_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    ContinuousOn T (Ico (a k.castSucc) (a k.succ)) :=
  (h.convexOn k).continuousOn_Ico
    ((h.hasDerivWithinAt_left k).continuousWithinAt.mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE (h.a_lt_succ k)))

private lemma measurable_indicator_of_monotoneOn {f : ℝ → ℝ} {u v c d : ℝ} (huv : u < v)
    (hmono : MonotoneOn f (Ico u v)) (hlo : ∀ x ∈ Ico u v, c ≤ f x)
    (hhi : ∀ x ∈ Ico u v, f x ≤ d) :
    Measurable ((Ico u v).indicator f) := by
  let g : ℝ → ℝ := fun x ↦ if x < u then c else if x < v then f x else d
  have hg_mono : Monotone g := fun x y hxy ↦ by
    dsimp only [g]
    by_cases hxu : x < u <;> by_cases hyu : y < u
    · simp [hxu, hyu]
    · by_cases hyv : y < v
      · simp [hxu, hyu, hyv, hlo y ⟨not_lt.mp hyu, hyv⟩]
      · simp [hxu, hyu, hyv, (hlo u (left_mem_Ico.mpr huv)).trans (hhi u (left_mem_Ico.mpr huv))]
    · exfalso; linarith
    · by_cases hxv : x < v <;> by_cases hyv : y < v
      · simp [hxu, hyu, hxv, hyv, hmono ⟨not_lt.mp hxu, hxv⟩ ⟨not_lt.mp hyu, hyv⟩ hxy]
      · simp [hxu, hyu, hxv, hyv, hhi x ⟨not_lt.mp hxu, hxv⟩]
      · exfalso; linarith
      · simp [hxu, hyu, hxv, hyv]
  have heq : (Ico u v).indicator f = (Ico u v).indicator g := by
    ext x; by_cases hx : x ∈ Ico u v
    · simp only [indicator_of_mem hx, g, not_lt.mpr hx.1, hx.2, ↓reduceIte]
    · simp only [indicator_of_notMem hx]
  rw [heq]; exact hg_mono.measurable.indicator measurableSet_Ico

lemma measurable_indicator_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    Measurable ((Ico (a k.castSucc) (a k.succ)).indicator T) :=
  measurable_indicator_of_monotoneOn (h.a_lt_succ k) (h.strictMonoOn_branch k).monotoneOn
    (fun _ hx ↦ (h.mapsTo (h.branch_subset_Ico k hx)).1)
    (fun _ hx ↦ (h.mapsTo (h.branch_subset_Ico k hx)).2.le)

/-- The half-open interval restriction `restrictIcoMap T` of a Lasota–Yorke map is Borel
measurable. -/
theorem measurable_restrictIcoMap (h : IsLasotaYorkeMap T a) :
    Measurable (restrictIcoMap T) := by
  refine measurable_restrictIcoMap_of_indicator ?_
  have heq : (Ico (0 : ℝ) 1).indicator T =
      fun x ↦ ∑ k : Fin K, (Ico (a k.castSucc) (a k.succ)).indicator T x := by
    ext x; by_cases hx : x ∈ Ico (0 : ℝ) 1
    · rw [← h.iUnion_branch_eq_Ico] at hx; obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx
      rw [indicator_of_mem (h.branch_subset_Ico k₀ hk₀),
        Finset.sum_eq_single k₀ (fun k _ hk ↦ indicator_of_notMem
          (disjoint_left.mp (h.pairwise_disjoint_branch hk.symm) hk₀) T)
          (fun hnot ↦ (hnot (Finset.mem_univ k₀)).elim), indicator_of_mem hk₀]
    · rw [indicator_of_notMem hx, Finset.sum_eq_zero fun k _ ↦
        indicator_of_notMem (fun hk ↦ hx (h.branch_subset_Ico k hk)) T]
  rw [heq]; exact Finset.measurable_sum Finset.univ fun k _ ↦ h.measurable_indicator_branch k

end IsLasotaYorkeMap

/-! ### 2. Concave inverse branches, weights, and change of variables -/

section BranchInv

/-- Upper endpoint `b_k = sup T([a_k, a_{k+1}))` of the `k`-th branch image. -/
noncomputable def lyBranchTop (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K) : ℝ :=
  sSup (T '' Set.Ico (a k.castSucc) (a k.succ))

lemma lyBranchTop_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K) :
    lyBranchTop T a k = sSup (T '' Set.Ico (a k.castSucc) (a k.succ)) := rfl

/-- The `k`-th inverse branch `ψ_k : ℝ → ℝ` on `[0, b_k) → [a_k, a_{k+1})`. -/
noncomputable def lyBranchInv (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K) : ℝ → ℝ :=
  Function.invFunOn T (Set.Ico (a k.castSucc) (a k.succ))

lemma lyBranchInv_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K) :
    lyBranchInv T a k = Function.invFunOn T (Set.Ico (a k.castSucc) (a k.succ)) := rfl

/-- Right-derivative Perron–Frobenius branch weight `w_k(t) = (ψ_k)'_+(t)`. -/
noncomputable def lyBranchWeight (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K)
    (t : ℝ) : ℝ :=
  derivWithin (lyBranchInv T a k) (Set.Ioi t) t

lemma lyBranchWeight_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (k : Fin K) (t : ℝ) :
    lyBranchWeight T a k t = derivWithin (lyBranchInv T a k) (Set.Ioi t) t := rfl

end BranchInv

namespace IsLasotaYorkeMap

variable {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ}

private lemma bddAbove_image_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    BddAbove (T '' Ico (a k.castSucc) (a k.succ)) :=
  ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (h.mapsTo (h.branch_subset_Ico k hx)).2.le⟩

private lemma nonempty_image_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    (T '' Ico (a k.castSucc) (a k.succ)).Nonempty :=
  ⟨T (a k.castSucc), a k.castSucc, left_mem_Ico.mpr (h.a_lt_succ k), rfl⟩

lemma lyBranchTop_pos (h : IsLasotaYorkeMap T a) (k : Fin K) : 0 < lyBranchTop T a k := by
  let m : ℝ := (a k.castSucc + a k.succ) / 2
  have hm : m ∈ Ico (a k.castSucc) (a k.succ) :=
    ⟨by dsimp [m]; linarith [h.a_lt_succ k], by dsimp [m]; linarith [h.a_lt_succ k]⟩
  have hTm : 0 < T m := h.apply_left k ▸ h.strictMonoOn_branch k
    (left_mem_Ico.mpr (h.a_lt_succ k)) hm (by dsimp [m]; linarith [h.a_lt_succ k])
  exact hTm.trans_le (le_csSup (h.bddAbove_image_branch k) ⟨m, hm, rfl⟩)

lemma lyBranchTop_le_one (h : IsLasotaYorkeMap T a) (k : Fin K) : lyBranchTop T a k ≤ 1 :=
  csSup_le (h.nonempty_image_branch k) fun _ ⟨_, hx, hy⟩ ↦
    hy ▸ (h.mapsTo (h.branch_subset_Ico k hx)).2.le

/-- The image of the `k`-th branch `[a_k, a_{k+1})` under `T` is `[0, b_k)`. -/
theorem image_branch_eq_Ico (h : IsLasotaYorkeMap T a) (k : Fin K) :
    T '' Ico (a k.castSucc) (a k.succ) = Ico (0 : ℝ) (lyBranchTop T a k) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(h.mapsTo (h.branch_subset_Ico k hx)).1, ?_⟩
    let y : ℝ := (x + a k.succ) / 2
    have hy : y ∈ Ico (a k.castSucc) (a k.succ) :=
      ⟨by dsimp [y]; linarith [hx.1, hx.2], by dsimp [y]; linarith [hx.2]⟩
    exact (h.strictMonoOn_branch k hx hy (by dsimp [y]; linarith [hx.2])).trans_le
      (le_csSup (h.bddAbove_image_branch k) ⟨y, hy, rfl⟩)
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · exact ⟨a k.castSucc, left_mem_Ico.mpr (h.a_lt_succ k), h.apply_left k⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := exists_lt_of_lt_csSup (h.nonempty_image_branch k) ht.2
      have hsub : Icc (a k.castSucc) y ⊆ Ico (a k.castSucc) (a k.succ) :=
        fun z hz ↦ ⟨hz.1, hz.2.trans_lt hy.2⟩
      obtain ⟨x, hx, hTx⟩ := intermediate_value_Icc hy.1 ((h.continuousOn_branch k).mono hsub)
        ⟨h.apply_left k ▸ ht.1, hty.le⟩
      exact ⟨x, hsub hx, hTx⟩

lemma bijOn_branch (h : IsLasotaYorkeMap T a) (k : Fin K) :
    BijOn T (Ico (a k.castSucc) (a k.succ)) (Ico (0 : ℝ) (lyBranchTop T a k)) :=
  ⟨fun _ hx ↦ h.image_branch_eq_Ico k ▸ mem_image_of_mem T hx,
    (h.strictMonoOn_branch k).injOn, fun _ ht ↦ h.image_branch_eq_Ico k ▸ ht⟩

lemma bijOn_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    BijOn (lyBranchInv T a k) (Ico (0 : ℝ) (lyBranchTop T a k))
      (Ico (a k.castSucc) (a k.succ)) :=
  (h.bijOn_branch k).invOn_invFunOn.symm.bijOn
    (fun _ ht ↦ Function.invFunOn_mem ((h.bijOn_branch k).surjOn ht)) (h.bijOn_branch k).mapsTo

lemma lyBranchInv_mem_branch (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) :
    lyBranchInv T a k t ∈ Ico (a k.castSucc) (a k.succ) :=
  (h.bijOn_lyBranchInv k).mapsTo ht

lemma lyBranchInv_mem_Ico (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) :
    lyBranchInv T a k t ∈ Ico (0 : ℝ) 1 :=
  h.branch_subset_Ico k (h.lyBranchInv_mem_branch k ht)

lemma apply_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) : T (lyBranchInv T a k t) = t :=
  (h.bijOn_branch k).invOn_invFunOn.2 ht

lemma lyBranchInv_apply (h : IsLasotaYorkeMap T a) (k : Fin K) {x : ℝ}
    (hx : x ∈ Ico (a k.castSucc) (a k.succ)) : lyBranchInv T a k (T x) = x :=
  (h.bijOn_branch k).invOn_invFunOn.1 hx

lemma lyBranchInv_zero (h : IsLasotaYorkeMap T a) (k : Fin K) :
    lyBranchInv T a k 0 = a k.castSucc := by
  rw [← h.apply_left k, h.lyBranchInv_apply k (left_mem_Ico.mpr (h.a_lt_succ k))]

lemma strictMonoOn_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    StrictMonoOn (lyBranchInv T a k) (Ico (0 : ℝ) (lyBranchTop T a k)) := by
  intro t₁ ht₁ t₂ ht₂ hlt; by_contra hge; push Not at hge
  have := (h.strictMonoOn_branch k).monotoneOn (h.lyBranchInv_mem_branch k ht₂)
    (h.lyBranchInv_mem_branch k ht₁) hge
  rw [h.apply_lyBranchInv k ht₁, h.apply_lyBranchInv k ht₂] at this; linarith

lemma lyBranchInv_mem_Ioo (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (lyBranchTop T a k)) :
    lyBranchInv T a k t ∈ Ioo (a k.castSucc) (a k.succ) :=
  ⟨h.lyBranchInv_zero k ▸ h.strictMonoOn_lyBranchInv k
      (left_mem_Ico.mpr (h.lyBranchTop_pos k)) ⟨ht.1.le, ht.2⟩ ht.1,
    (h.lyBranchInv_mem_branch k ⟨ht.1.le, ht.2⟩).2⟩

/-- Each inverse branch `ψ_k` is `d_k⁻¹`-Lipschitz on `[0, b_k)`. -/
theorem lipschitzOnWith_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    LipschitzOnWith ⟨(derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹,
        inv_nonneg.mpr (h.derivWithin_pos k).le⟩
      (lyBranchInv T a k) (Ico (0 : ℝ) (lyBranchTop T a k)) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have hd := h.derivWithin_pos k
  suffices hle : ∀ u ∈ Ico (0 : ℝ) (lyBranchTop T a k), ∀ v ∈ Ico (0 : ℝ) (lyBranchTop T a k),
      u ≤ v → lyBranchInv T a k v - lyBranchInv T a k u ≤
        (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ * (v - u) by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm t₁,
        abs_of_nonneg (sub_nonneg.mpr ((h.strictMonoOn_lyBranchInv k).monotoneOn ht₁ ht₂ h12)),
        abs_of_nonneg (sub_nonneg.mpr h12)]; exact hle t₁ ht₁ t₂ ht₂ h12
    · rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr ((h.strictMonoOn_lyBranchInv k).monotoneOn ht₂ ht₁ h21)),
        abs_of_nonneg (sub_nonneg.mpr h21)]; exact hle t₂ ht₂ t₁ ht₁ h21
  intro u hu v hv huv
  have hbound := h.derivWithin_mul_sub_le k (h.lyBranchInv_mem_branch k hu)
    (h.lyBranchInv_mem_branch k hv) ((h.strictMonoOn_lyBranchInv k).monotoneOn hu hv huv)
  rw [h.apply_lyBranchInv k hu, h.apply_lyBranchInv k hv] at hbound
  calc lyBranchInv T a k v - lyBranchInv T a k u
      = (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ *
          (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) *
            (lyBranchInv T a k v - lyBranchInv T a k u)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    _ ≤ (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ * (v - u) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hd.le)

lemma continuousOn_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    ContinuousOn (lyBranchInv T a k) (Ico (0 : ℝ) (lyBranchTop T a k)) :=
  (h.lipschitzOnWith_lyBranchInv k).continuousOn

/-- Each inverse branch `ψ_k` is concave on `[0, b_k)`. -/
theorem concaveOn_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    ConcaveOn ℝ (Ico (0 : ℝ) (lyBranchTop T a k)) (lyBranchInv T a k) := by
  refine ⟨convex_Ico 0 (lyBranchTop T a k), fun t₁ ht₁ t₂ ht₂ p q hp hq hpq ↦ ?_⟩
  have hcomb_t := (convex_Ico 0 (lyBranchTop T a k)) ht₁ ht₂ hp hq hpq
  have hcomb_y := (convex_Ico (a k.castSucc) (a k.succ))
    (h.lyBranchInv_mem_branch k ht₁) (h.lyBranchInv_mem_branch k ht₂) hp hq hpq
  have hTle : T (p • lyBranchInv T a k t₁ + q • lyBranchInv T a k t₂) ≤
      T (lyBranchInv T a k (p • t₁ + q • t₂)) :=
    ((h.convexOn k).2 (h.lyBranchInv_mem_branch k ht₁) (h.lyBranchInv_mem_branch k ht₂)
      hp hq hpq).trans_eq (by
        rw [h.apply_lyBranchInv k ht₁, h.apply_lyBranchInv k ht₂, h.apply_lyBranchInv k hcomb_t])
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hTle
    (h.strictMonoOn_branch k (h.lyBranchInv_mem_branch k hcomb_t) hcomb_y hgt)

private lemma hasDerivWithinAt_lyBranchInv_zero (h : IsLasotaYorkeMap T a) (k : Fin K) :
    HasDerivWithinAt (lyBranchInv T a k)
      (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ (Ioi 0) 0 := by
  have hT_Ioi : HasDerivWithinAt T
      (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))
      (Ioi (a k.castSucc)) (a k.castSucc) :=
    (h.hasDerivWithinAt_left k).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT (h.a_lt_succ k))
  have hT_slope : Tendsto (fun y ↦ (T y - 0) / (y - a k.castSucc)) (𝓝[>] (a k.castSucc))
      (𝓝 (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))) :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hT_Ioi).congr fun y ↦ by
      rw [slope_def_field, h.apply_left k]
  have hψ_tendsto : Tendsto (lyBranchInv T a k) (𝓝[>] 0) (𝓝[>] (a k.castSucc)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (h.continuousOn_lyBranchInv k 0 (left_mem_Ico.mpr (h.lyBranchTop_pos k))).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ Ioo_subset_Ico_self ht)
      rw [h.lyBranchInv_zero k] at hc
      exact hc.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT (h.lyBranchTop_pos k)))
    · filter_upwards [Ioo_mem_nhdsGT (h.lyBranchTop_pos k)] with t ht
      exact (h.lyBranchInv_mem_Ioo k ht).1
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine ((hT_slope.comp hψ_tendsto).inv₀ (h.derivWithin_pos k).ne').congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (h.lyBranchTop_pos k)] with t ht
  simp only [Function.comp_apply, slope_def_field, h.lyBranchInv_zero k,
    h.apply_lyBranchInv k ⟨ht.1.le, ht.2⟩, sub_zero, inv_div]

/-- At `0`, the branch weight equals the reciprocal of the left-endpoint right derivative of `T`. -/
lemma lyBranchWeight_zero (h : IsLasotaYorkeMap T a) (k : Fin K) :
    lyBranchWeight T a k 0 =
      (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ :=
  (h.hasDerivWithinAt_lyBranchInv_zero k).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- At every `t ∈ [0, b_k)`, `ψ_k` is right-differentiable with derivative
`lyBranchWeight T a k t`. -/
theorem hasDerivWithinAt_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) :
    HasDerivWithinAt (lyBranchInv T a k) (lyBranchWeight T a k t) (Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [h.lyBranchWeight_zero k]; exact h.hasDerivWithinAt_lyBranchInv_zero k
  · have hmem : t ∈ interior (Ico (0 : ℝ) (lyBranchTop T a k)) := by
      rw [interior_Ico]; exact ⟨ht_pos, ht.2⟩
    have hneg := (h.concaveOn_lyBranchInv k).neg.hasDerivWithinAt_rightDeriv_of_mem_interior hmem
    have hpos : HasDerivWithinAt (lyBranchInv T a k)
        (-derivWithin (-lyBranchInv T a k) (Ioi t) t) (Ioi t) t := by
      simpa only [neg_neg] using hneg.neg
    have hEq : lyBranchWeight T a k t = -derivWithin (-lyBranchInv T a k) (Ioi t) t :=
      hpos.derivWithin (uniqueDiffWithinAt_Ioi t)
    rwa [hEq]

/-- The branch weight is uniformly bounded above by `d_k⁻¹` on `[0, b_k)`. -/
lemma lyBranchWeight_le (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) :
    lyBranchWeight T a k t ≤
      (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    ((h.hasDerivWithinAt_lyBranchInv k ht).Ioi_of_Ici)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hs.1)]
  have hlip := (h.lipschitzOnWith_lyBranchInv k).dist_le_mul s ⟨ht.1.trans hs.1.le, hs.2⟩ t ht
  rwa [Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr ((h.strictMonoOn_lyBranchInv k).monotoneOn ht
      ⟨ht.1.trans hs.1.le, hs.2⟩ hs.1.le)),
    abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hlip

/-- The branch weight `lyBranchWeight T a k` is antitone on `[0, b_k)`. -/
theorem antitoneOn_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K) :
    AntitoneOn (lyBranchWeight T a k) (Ico (0 : ℝ) (lyBranchTop T a k)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · rw [h.lyBranchWeight_zero k]; exact h.lyBranchWeight_le k ht₂
  · have hm₁ : t₁ ∈ interior (Ico (0 : ℝ) (lyBranchTop T a k)) := by
      rw [interior_Ico]; exact ⟨ht₁_pos, ht₁.2⟩
    have hm₂ : t₂ ∈ interior (Ico (0 : ℝ) (lyBranchTop T a k)) := by
      rw [interior_Ico]; exact ⟨ht₁_pos.trans_le hle, ht₂.2⟩
    have hmono := (h.concaveOn_lyBranchInv k).neg.monotoneOn_rightDeriv hm₁ hm₂ hle
    dsimp only at hmono
    have hneg_eq : ∀ u ∈ Ico (0 : ℝ) (lyBranchTop T a k),
        derivWithin (-lyBranchInv T a k) (Ioi u) u = -lyBranchWeight T a k u := fun u hu ↦
      ((h.hasDerivWithinAt_lyBranchInv k hu).Ioi_of_Ici.neg).derivWithin (uniqueDiffWithinAt_Ioi u)
    rw [hneg_eq t₁ ht₁, hneg_eq t₂ ht₂] at hmono; linarith

/-- The branch weight `lyBranchWeight T a k` is strictly positive on `[0, b_k)`. -/
lemma lyBranchWeight_pos (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) : 0 < lyBranchWeight T a k t := by
  let u : ℝ := (t + lyBranchTop T a k) / 2
  have htu : t < u := by dsimp [u]; linarith [ht.2]
  have hu : u ∈ Ico (0 : ℝ) (lyBranchTop T a k) :=
    ⟨ht.1.trans htu.le, by dsimp [u]; linarith [ht.2]⟩
  have hslope_pos : 0 < slope (lyBranchInv T a k) t u := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (h.strictMonoOn_lyBranchInv k ht hu htu)) (sub_pos.mpr htu)
  exact hslope_pos.trans_le ((h.concaveOn_lyBranchInv k).slope_le_of_hasDerivWithinAt_Ioi ht hu htu
    ((h.hasDerivWithinAt_lyBranchInv k ht).Ioi_of_Ici))

/-- **Concavity contraction inequality**: for every `t ∈ [0, b_k)`,
`t * lyBranchWeight T a k t ≤ lyBranchInv T a k t - a k.castSucc`. -/
theorem mul_lyBranchWeight_le (h : IsLasotaYorkeMap T a) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k)) :
    t * lyBranchWeight T a k t ≤ lyBranchInv T a k t - a k.castSucc := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [zero_mul, h.lyBranchInv_zero k, sub_self]
  · have hmem : t ∈ interior (Ico (0 : ℝ) (lyBranchTop T a k)) := by
      rw [interior_Ico]; exact ⟨ht_pos, ht.2⟩
    have hcvx := (h.concaveOn_lyBranchInv k).neg
    have h12 : slope (-lyBranchInv T a k) 0 t ≤ derivWithin (-lyBranchInv T a k) (Ioi t) t :=
      (hcvx.slope_le_of_hasDerivWithinAt_Iio (left_mem_Ico.mpr (h.lyBranchTop_pos k)) ht ht_pos
        (hcvx.hasDerivWithinAt_leftDeriv_of_mem_interior hmem)).trans
        (hcvx.leftDeriv_le_rightDeriv_of_mem_interior hmem)
    have hneg_eq : derivWithin (fun i ↦ -lyBranchInv T a k i) (Ioi t) t = -lyBranchWeight T a k t :=
      ((h.hasDerivWithinAt_lyBranchInv k ht).Ioi_of_Ici.neg).derivWithin (uniqueDiffWithinAt_Ioi t)
    have hle : lyBranchWeight T a k t ≤ slope (lyBranchInv T a k) 0 t := by
      rw [Pi.neg_def, slope_neg, hneg_eq] at h12; linarith
    rwa [slope_def_field, h.lyBranchInv_zero k, sub_zero, le_div_iff₀ ht_pos, mul_comm] at hle

/-- Fundamental theorem of calculus for the inverse branch `ψ_k` and its right derivative `w_k`. -/
lemma intervalIntegral_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < lyBranchTop T a k) :
    ∫ t in u..v, lyBranchWeight T a k t = lyBranchInv T a k v - lyBranchInv T a k u := by
  have hsub : Icc u v ⊆ Ico (0 : ℝ) (lyBranchTop T a k) :=
    fun t ht ↦ ⟨hu.trans ht.1, ht.2.trans_lt hv⟩
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv
    ((h.continuousOn_lyBranchInv k).mono hsub)
    (fun t ht ↦ ((h.hasDerivWithinAt_lyBranchInv k (hsub (Ioo_subset_Icc_self ht))).Ioi_of_Ici))
    (((h.antitoneOn_lyBranchWeight k).mono (by rwa [uIcc_of_le huv])).intervalIntegrable)

private lemma measurable_indicator_lyBranchInv (h : IsLasotaYorkeMap T a) (k : Fin K) :
    Measurable ((Ico (0 : ℝ) (lyBranchTop T a k)).indicator (lyBranchInv T a k)) :=
  measurable_indicator_of_monotoneOn (h.lyBranchTop_pos k)
    (h.strictMonoOn_lyBranchInv k).monotoneOn
    (fun _ ht ↦ (h.lyBranchInv_mem_branch k ht).1) (fun _ ht ↦ (h.lyBranchInv_mem_branch k ht).2.le)

private lemma measurable_indicator_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K) :
    Measurable ((Ico (0 : ℝ) (lyBranchTop T a k)).indicator (lyBranchWeight T a k)) := by
  have hneg := measurable_indicator_of_monotoneOn (h.lyBranchTop_pos k)
    (h.antitoneOn_lyBranchWeight k).neg
    (fun _ ht ↦ neg_le_neg (h.lyBranchWeight_le k ht))
    (fun _ ht ↦ neg_nonpos.mpr (h.lyBranchWeight_pos k ht).le)
  have heq : (Ico (0 : ℝ) (lyBranchTop T a k)).indicator (lyBranchWeight T a k) =
      fun t ↦ -(Ico (0 : ℝ) (lyBranchTop T a k)).indicator (fun s ↦ -lyBranchWeight T a k s) t := by
    ext t; by_cases ht : t ∈ Ico (0 : ℝ) (lyBranchTop T a k) <;> simp [ht]
  rw [heq]; exact hneg.neg

private lemma map_withDensity_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K) :
    Measure.map ((Ico (0 : ℝ) (lyBranchTop T a k)).indicator (lyBranchInv T a k))
      ((volume.restrict (Ico (0 : ℝ) (lyBranchTop T a k))).withDensity
        fun t ↦ ENNReal.ofReal
          ((Ico (0 : ℝ) (lyBranchTop T a k)).indicator (lyBranchWeight T a k) t)) =
      volume.restrict (Ico (a k.castSucc) (a k.succ)) := by
  let b := lyBranchTop T a k
  let ψ := (Ico (0 : ℝ) b).indicator (lyBranchInv T a k)
  let w := (Ico (0 : ℝ) b).indicator (lyBranchWeight T a k)
  let μk := (volume.restrict (Ico (0 : ℝ) b)).withDensity fun t ↦ ENNReal.ofReal (w t)
  have hψ_meas : Measurable ψ := h.measurable_indicator_lyBranchInv k
  have hμk_Ico_lt : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v < b →
      μk (Ico u v) = ENNReal.ofReal (lyBranchInv T a k v - lyBranchInv T a k u) := by
    intro u v hu huv hv
    have hsub : Ico u v ⊆ Ico (0 : ℝ) b := fun t ht ↦ ⟨hu.trans ht.1, ht.2.trans hv⟩
    have hsub_uIcc : uIcc u v ⊆ Ico (0 : ℝ) b := by
      rw [uIcc_of_le huv]; exact fun t ht ↦ ⟨hu.trans ht.1, ht.2.trans_lt hv⟩
    have hint_w : IntegrableOn w (Ico u v) volume := by
      have hint0 :=
        (((h.antitoneOn_lyBranchWeight k).mono hsub_uIcc).intervalIntegrable (μ := volume)).1
      rw [IntegrableOn, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hint0
      exact hint0.congr (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦
        (indicator_of_mem (hsub ht) _).symm)
    rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal hint_w
        (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ Ico (0 : ℝ) b
          · simp [w, ht, (h.lyBranchWeight_pos k ht).le]
          · simp [w, ht])]
    have hint_eq : ∫ t in Ico u v, w t = ∫ t in u..v, lyBranchWeight T a k t := by
      rw [intervalIntegral.integral_of_le huv, ← integral_Ico_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ indicator_of_mem (hsub ht) _
    rw [hint_eq, h.intervalIntegral_lyBranchWeight k hu huv hv]
  have hμk_Ico_top : ∀ u : ℝ, 0 ≤ u → u < b →
      μk (Ico u b) = ENNReal.ofReal (a k.succ - lyBranchInv T a k u) := by
    intro u hu hub
    let y : ℕ → ℝ := fun n ↦ a k.succ - (a k.succ - lyBranchInv T a k u) / ((n : ℝ) + 2)
    have hyu : lyBranchInv T a k u < a k.succ := (h.lyBranchInv_mem_branch k ⟨hu, hub⟩).2
    have hy_gt : ∀ n, lyBranchInv T a k u < y n := fun n ↦ by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv := div_lt_self (sub_pos.mpr hyu) h2; dsimp [y]; linarith
    have hy_mem : ∀ n, y n ∈ Ico (a k.castSucc) (a k.succ) := fun n ↦
      ⟨(h.lyBranchInv_mem_branch k ⟨hu, hub⟩).1.trans (hy_gt n).le, by
        dsimp [y]; linarith [div_pos (sub_pos.mpr hyu) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
    have hy_mono : Monotone y := fun m n hmn ↦ by
      dsimp [y]
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      linarith [div_le_div_of_nonneg_left (sub_pos.mpr hyu).le (by positivity) hle]
    have hTy_lt : ∀ n, T (y n) < b := fun n ↦ ((h.bijOn_branch k).mapsTo (hy_mem n)).2
    have hTy_ge : ∀ n, u ≤ T (y n) := fun n ↦ by
      rw [← h.apply_lyBranchInv k ⟨hu, hub⟩]
      exact (h.strictMonoOn_branch k (h.lyBranchInv_mem_branch k ⟨hu, hub⟩) (hy_mem n) (hy_gt n)).le
    have hy_lim : Tendsto y atTop (𝓝 (a k.succ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (a k.succ - lyBranchInv T a k u) / ((n : ℝ) + 2))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hUnion : (⋃ n : ℕ, Ico u (T (y n))) = Ico u b := by
      refine Subset.antisymm (iUnion_subset fun n ↦ Ico_subset_Ico_right (hTy_lt n).le) ?_
      intro t ht
      have hψt_lt : lyBranchInv T a k t < a k.succ :=
        (h.lyBranchInv_mem_branch k ⟨hu.trans ht.1, ht.2⟩).2
      obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp hy_lim).1 _ hψt_lt)
      refine mem_iUnion.mpr ⟨n, ht.1, ?_⟩
      rw [← h.apply_lyBranchInv k ⟨hu.trans ht.1, ht.2⟩]
      exact h.strictMonoOn_branch k (h.lyBranchInv_mem_branch k ⟨hu.trans ht.1, ht.2⟩)
        (hy_mem n) (hn n le_rfl)
    have htend : Tendsto (fun n : ℕ ↦ μk (Ico u (T (y n)))) atTop (𝓝 (μk (Ico u b))) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Ico_subset_Ico_right
        ((h.strictMonoOn_branch k).monotoneOn (hy_mem m) (hy_mem n) (hy_mono hmn))
    have hval : (fun n : ℕ ↦ μk (Ico u (T (y n)))) =
        fun n ↦ ENNReal.ofReal (y n - lyBranchInv T a k u) := by
      ext n
      rw [hμk_Ico_lt u (T (y n)) hu (hTy_ge n) (hTy_lt n), h.lyBranchInv_apply k (hy_mem n)]
    exact tendsto_nhds_unique (htend.congr fun n ↦ congrFun hval n)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hy_lim.sub tendsto_const_nhds))
  have hμk_univ : μk univ = ENNReal.ofReal (a k.succ - a k.castSucc) := by
    have huniv : μk univ = μk (Ico 0 b) := by
      rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ico,
        Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ico, inter_self]
    rw [huniv, hμk_Ico_top 0 le_rfl (h.lyBranchTop_pos k), h.lyBranchInv_zero k]
  have : IsFiniteMeasure μk := ⟨by rw [hμk_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (Measure.map ψ μk) := Measure.isFiniteMeasure_map μk ψ
  have : IsFiniteMeasure (volume.restrict (Ico (a k.castSucc) (a k.succ))) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Ico_finite _ _ ?_ fun x y _ ↦ ?_
  · rw [Measure.map_apply hψ_meas MeasurableSet.univ, preimage_univ, hμk_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  rw [Measure.map_apply hψ_meas measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ico, Real.volume_Ico]
  let x' := max x (a k.castSucc); let y' := min y (a k.succ)
  have hpre : ψ ⁻¹' Ico x y ∩ Ico 0 b = (Ico (0 : ℝ) b ∩ lyBranchInv T a k ⁻¹' Ico x' y') := by
    ext t; by_cases ht : t ∈ Ico (0 : ℝ) b
    · simp only [mem_inter_iff, mem_preimage, ψ, indicator_of_mem ht, mem_Ico, x', y',
        max_le_iff, lt_min_iff]
      have hm := h.lyBranchInv_mem_branch k ht
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, ⟨h1, hm.1⟩, h2, hm.2⟩,
        fun ⟨h3, ⟨h1, _⟩, h2, _⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    · simp [ht]
  have hmeas_eq : μk (ψ ⁻¹' Ico x y) = μk (Ico (0 : ℝ) b ∩ lyBranchInv T a k ⁻¹' Ico x' y') := by
    rw [← hpre, withDensity_apply _ (measurableSet_Ico.preimage hψ_meas),
      withDensity_apply _ ((measurableSet_Ico.preimage hψ_meas).inter measurableSet_Ico),
      Measure.restrict_restrict (measurableSet_Ico.preimage hψ_meas),
      Measure.restrict_restrict ((measurableSet_Ico.preimage hψ_meas).inter measurableSet_Ico),
      inter_assoc, inter_self]
  rw [hmeas_eq]
  rcases le_or_gt y' x' with hyx | hxy'
  · rw [Ico_eq_empty_of_le hyx, preimage_empty, inter_empty, measure_empty,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hyx)]
  · have hx'_mem : x' ∈ Ico (a k.castSucc) (a k.succ) :=
      ⟨le_max_right _ _, hxy'.trans_le (min_le_right _ _)⟩
    have hTx'_mem : T x' ∈ Ico (0 : ℝ) b := (h.bijOn_branch k).mapsTo hx'_mem
    rcases lt_or_eq_of_le (min_le_right y (a k.succ)) with hy'_lt | hy'_eq
    · have hy'_mem : y' ∈ Ico (a k.castSucc) (a k.succ) :=
        ⟨(le_max_right _ _).trans hxy'.le, hy'_lt⟩
      have hTy'_mem : T y' ∈ Ico (0 : ℝ) b := (h.bijOn_branch k).mapsTo hy'_mem
      have hset : Ico (0 : ℝ) b ∩ lyBranchInv T a k ⁻¹' Ico x' y' = Ico (T x') (T y') := by
        ext t; refine ⟨fun ⟨ht, hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ht ↦ ?_⟩
        · rw [← h.apply_lyBranchInv k ht]
          exact (h.strictMonoOn_branch k).monotoneOn hx'_mem (h.lyBranchInv_mem_branch k ht) hlo
        · rw [← h.apply_lyBranchInv k ht]
          exact h.strictMonoOn_branch k (h.lyBranchInv_mem_branch k ht) hy'_mem hhi
        · have ht_mem : t ∈ Ico (0 : ℝ) b := ⟨hTx'_mem.1.trans ht.1, ht.2.trans hTy'_mem.2⟩
          refine ⟨ht_mem, ?_, ?_⟩
          · rw [← h.lyBranchInv_apply k hx'_mem]
            exact (h.strictMonoOn_lyBranchInv k).monotoneOn hTx'_mem ht_mem ht.1
          · rw [← h.lyBranchInv_apply k hy'_mem]
            exact h.strictMonoOn_lyBranchInv k ht_mem hTy'_mem ht.2
      rw [hset, hμk_Ico_lt (T x') (T y') hTx'_mem.1
        ((h.strictMonoOn_branch k).monotoneOn hx'_mem hy'_mem hxy'.le) hTy'_mem.2,
        h.lyBranchInv_apply k hx'_mem, h.lyBranchInv_apply k hy'_mem]
    · have hset : Ico (0 : ℝ) b ∩ lyBranchInv T a k ⁻¹' Ico x' y' = Ico (T x') b := by
        ext t; refine ⟨fun ⟨ht, hlo, _⟩ ↦ ⟨?_, ht.2⟩, fun ht ↦ ?_⟩
        · rw [← h.apply_lyBranchInv k ht]
          exact (h.strictMonoOn_branch k).monotoneOn hx'_mem (h.lyBranchInv_mem_branch k ht) hlo
        · have ht_mem : t ∈ Ico (0 : ℝ) b := ⟨hTx'_mem.1.trans ht.1, ht.2⟩
          refine ⟨ht_mem, ?_, ?_⟩
          · rw [← h.lyBranchInv_apply k hx'_mem]
            exact (h.strictMonoOn_lyBranchInv k).monotoneOn hTx'_mem ht_mem ht.1
          · change lyBranchInv T a k t < min y (a k.succ)
            rw [hy'_eq]; exact (h.lyBranchInv_mem_branch k ht_mem).2
      rw [hset, hμk_Ico_top (T x') hTx'_mem.1 hTx'_mem.2, h.lyBranchInv_apply k hx'_mem, hy'_eq]

/-- Integrability transfer along the `k`-th inverse branch. -/
lemma integrableOn_lyBranchInv_mul_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) :
    IntegrableOn (fun t ↦ f (lyBranchInv T a k t) * lyBranchWeight T a k t)
      (Ico (0 : ℝ) (lyBranchTop T a k)) volume := by
  let b := lyBranchTop T a k
  let ψ := (Ico (0 : ℝ) b).indicator (lyBranchInv T a k)
  let w := (Ico (0 : ℝ) b).indicator (lyBranchWeight T a k)
  let μk := (volume.restrict (Ico (0 : ℝ) b)).withDensity fun t ↦ ENNReal.ofReal (w t)
  have hf_k : Integrable f (Measure.map ψ μk) := by
    rw [h.map_withDensity_lyBranchWeight k]; exact hf.mono_set (h.branch_subset_Ico k)
  have hcomp : Integrable (f ∘ ψ) μk :=
    (integrable_map_measure hf_k.aestronglyMeasurable
      (h.measurable_indicator_lyBranchInv k).aemeasurable).mp hf_k
  have hw_meas : Measurable (fun t ↦ ENNReal.ofReal (w t)) :=
    ENNReal.measurable_ofReal.comp (h.measurable_indicator_lyBranchWeight k)
  have hsmul := (integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hcomp
  refine hsmul.congr (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ ?_)
  simp only [Function.comp_apply, smul_eq_mul, w, ψ, indicator_of_mem ht,
    ENNReal.toReal_ofReal (h.lyBranchWeight_pos k ht).le, mul_comm]

/-- **Change-of-variables formula on a single branch**: for `f` integrable on `[0, 1)` and
measurable `B`, `∫ t in B ∩ [0, b_k), f (ψ_k t) * w_k t = ∫ y in (T ⁻¹' B) ∩ [a_k, a_{k+1}), f y`.
-/
theorem setIntegral_lyBranchInv_mul_lyBranchWeight (h : IsLasotaYorkeMap T a) (k : Fin K)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ t in B ∩ Ico (0 : ℝ) (lyBranchTop T a k),
        f (lyBranchInv T a k t) * lyBranchWeight T a k t =
      ∫ y in (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ), f y := by
  let b := lyBranchTop T a k
  let ψ := (Ico (0 : ℝ) b).indicator (lyBranchInv T a k)
  let w := (Ico (0 : ℝ) b).indicator (lyBranchWeight T a k)
  let μk := (volume.restrict (Ico (0 : ℝ) b)).withDensity fun t ↦ ENNReal.ofReal (w t)
  have hTB_meas : MeasurableSet ((T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ)) := by
    have heq : (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) =
        ((Ico (a k.castSucc) (a k.succ)).indicator T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) := by
      ext y; by_cases hy : y ∈ Ico (a k.castSucc) (a k.succ) <;> simp [hy]
    rw [heq]; exact (hB.preimage (h.measurable_indicator_branch k)).inter measurableSet_Ico
  let g : ℝ → ℝ := ((T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ)).indicator f
  have hg_int : Integrable g (Measure.map ψ μk) := by
    rw [h.map_withDensity_lyBranchWeight k]
    exact (hf.mono_set (h.branch_subset_Ico k)).indicator hTB_meas
  have hRHS : ∫ y in (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ), f y =
      ∫ t in Ico (0 : ℝ) b, (ENNReal.ofReal (w t)).toReal • g (ψ t) := by
    have h1 : ∫ y in (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ), f y =
        ∫ y, g y ∂(Measure.map ψ μk) := by
      rw [h.map_withDensity_lyBranchWeight k, integral_indicator hTB_meas,
        Measure.restrict_restrict hTB_meas, inter_eq_left.mpr inter_subset_right]
    have h2 : ∫ y, g y ∂(Measure.map ψ μk) = ∫ t, g (ψ t) ∂μk :=
      integral_map (h.measurable_indicator_lyBranchInv k).aemeasurable hg_int.aestronglyMeasurable
    have hw_meas : Measurable (fun t ↦ ENNReal.ofReal (w t)) :=
      ENNReal.measurable_ofReal.comp (h.measurable_indicator_lyBranchWeight k)
    exact h1.trans (h2.trans (integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _))
  have hLHS : ∫ t in B ∩ Ico (0 : ℝ) b, f (lyBranchInv T a k t) * lyBranchWeight T a k t =
      ∫ t in Ico (0 : ℝ) b,
        B.indicator (fun s ↦ f (lyBranchInv T a k s) * lyBranchWeight T a k s) t := by
    rw [← Measure.restrict_restrict hB, integral_indicator hB]
  rw [hRHS, hLHS]
  refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
  simp only [w, ψ, indicator_of_mem ht, smul_eq_mul,
    ENNReal.toReal_ofReal (h.lyBranchWeight_pos k ht).le, g]
  by_cases htB : t ∈ B
  · have hmem : lyBranchInv T a k t ∈ (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) :=
      ⟨by simpa [mem_preimage, h.apply_lyBranchInv k ht] using htB, h.lyBranchInv_mem_branch k ht⟩
    rw [indicator_of_mem htB, indicator_of_mem hmem, mul_comm]
  · have hnot : lyBranchInv T a k t ∉ (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) :=
      fun hm ↦ htB (by simpa [mem_preimage, h.apply_lyBranchInv k ht] using hm.1)
    rw [indicator_of_notMem htB, indicator_of_notMem hnot, mul_zero]

end IsLasotaYorkeMap

/-! ### 3. Perron–Frobenius operator -/

section PerronFrobeniusOp

/-- The Perron–Frobenius operator associated with a piecewise convex expanding map `(T, a)`:
`(P f)(x) = ∑ k : Fin K, 1_{[0, b_k)}(x) * f(ψ_k(x)) * w_k(x)`. -/
noncomputable def lyPerronFrobeniusOp (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin K, (Set.Ico (0 : ℝ) (lyBranchTop T a k)).indicator
    (fun t ↦ f (lyBranchInv T a k t) * lyBranchWeight T a k t) x

lemma lyPerronFrobeniusOp_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) :
    lyPerronFrobeniusOp T a = fun f x ↦
      ∑ k : Fin K, (Set.Ico (0 : ℝ) (lyBranchTop T a k)).indicator
        (fun t ↦ f (lyBranchInv T a k t) * lyBranchWeight T a k t) x := rfl

@[simp, grind =]
lemma lyPerronFrobeniusOp_apply (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    lyPerronFrobeniusOp T a f x =
      ∑ k : Fin K, (Set.Ico (0 : ℝ) (lyBranchTop T a k)).indicator
        (fun t ↦ f (lyBranchInv T a k t) * lyBranchWeight T a k t) x := rfl

lemma lyPerronFrobeniusOp_add (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (f g : ℝ → ℝ) (x : ℝ) :
    lyPerronFrobeniusOp T a (f + g) x =
      lyPerronFrobeniusOp T a f x + lyPerronFrobeniusOp T a g x := by
  simp only [lyPerronFrobeniusOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hx : x ∈ Ico (0 : ℝ) (lyBranchTop T a k) <;> simp [hx, add_mul]

lemma lyPerronFrobeniusOp_smul (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lyPerronFrobeniusOp T a (c • f) x = c * lyPerronFrobeniusOp T a f x := by
  simp only [lyPerronFrobeniusOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hx : x ∈ Ico (0 : ℝ) (lyBranchTop T a k) <;> simp [hx, mul_assoc]

/-- Subtype wrapper of `lyPerronFrobeniusOp` acting on real functions on `Set.Ico (0 : ℝ) 1`. -/
noncomputable def lyPerronFrobeniusIco (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : Set.Ico (0 : ℝ) 1) : ℝ :=
  lyPerronFrobeniusOp T a (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0) x.val

lemma lyPerronFrobeniusIco_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) :
    lyPerronFrobeniusIco T a = fun f x ↦
      lyPerronFrobeniusOp T a (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0) x.val :=
  rfl

@[simp, grind =]
lemma lyPerronFrobeniusIco_apply (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ)
    (f : Set.Ico (0 : ℝ) 1 → ℝ) (x : Set.Ico (0 : ℝ) 1) :
    lyPerronFrobeniusIco T a f x =
      lyPerronFrobeniusOp T a (fun y ↦ if hy : y ∈ Set.Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0) x.val :=
  rfl

end PerronFrobeniusOp

namespace IsLasotaYorkeMap

variable {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ}

lemma lyPerronFrobeniusOp_congr_Ico (h : IsLasotaYorkeMap T a) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Ico (0 : ℝ) 1, f y = g y) (x : ℝ) :
    lyPerronFrobeniusOp T a f x = lyPerronFrobeniusOp T a g x := by
  simp only [lyPerronFrobeniusOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hx : x ∈ Ico (0 : ℝ) (lyBranchTop T a k)
  · simp only [indicator_of_mem hx, hfg _ (h.lyBranchInv_mem_Ico k hx)]
  · simp [hx]

lemma lyPerronFrobeniusOp_nonneg (h : IsLasotaYorkeMap T a) {f : ℝ → ℝ}
    (hf : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ f y) (x : ℝ) :
    0 ≤ lyPerronFrobeniusOp T a f x := by
  simp only [lyPerronFrobeniusOp_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hx : x ∈ Ico (0 : ℝ) (lyBranchTop T a k)
  · simp only [indicator_of_mem hx]
    exact mul_nonneg (hf _ (h.lyBranchInv_mem_Ico k hx)) (h.lyBranchWeight_pos k hx).le
  · simp [hx]

lemma lyPerronFrobeniusOp_zero (h : IsLasotaYorkeMap T a) (f : ℝ → ℝ) :
    lyPerronFrobeniusOp T a f 0 =
      ∑ k : Fin K, f (a k.castSucc) *
        (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ := by
  simp only [lyPerronFrobeniusOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [indicator_of_mem (left_mem_Ico.mpr (h.lyBranchTop_pos k)),
    h.lyBranchInv_zero k, h.lyBranchWeight_zero k]

lemma integrableOn_lyPerronFrobeniusOp (h : IsLasotaYorkeMap T a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) :
    IntegrableOn (lyPerronFrobeniusOp T a f) (Ico (0 : ℝ) 1) volume := by
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  exact ((h.integrableOn_lyBranchInv_mul_lyBranchWeight k hf).integrable_indicator
    measurableSet_Ico).integrableOn

/-- **Perron–Frobenius duality on `[0, 1)`**: for any `f` integrable on `[0, 1)` and measurable
`B ⊆ ℝ`, `∫ x in B ∩ [0, 1), P f x = ∫ y in (T ⁻¹' B) ∩ [0, 1), f y`. -/
theorem setIntegral_lyPerronFrobeniusOp (h : IsLasotaYorkeMap T a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ x in B ∩ Ico (0 : ℝ) 1, lyPerronFrobeniusOp T a f x =
      ∫ y in (T ⁻¹' B) ∩ Ico (0 : ℝ) 1, f y := by
  have hterm_int : ∀ k : Fin K, IntegrableOn
      ((Ico (0 : ℝ) (lyBranchTop T a k)).indicator
        (fun t ↦ f (lyBranchInv T a k t) * lyBranchWeight T a k t))
      (B ∩ Ico (0 : ℝ) 1) volume := fun k ↦
    ((h.integrableOn_lyBranchInv_mul_lyBranchWeight k hf).integrable_indicator
      measurableSet_Ico).integrableOn
  have hLHS : ∫ x in B ∩ Ico (0 : ℝ) 1, lyPerronFrobeniusOp T a f x =
      ∑ k : Fin K, ∫ y in (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ), f y := by
    simp only [lyPerronFrobeniusOp_apply]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ico,
      show B ∩ Ico (0 : ℝ) 1 ∩ Ico 0 (lyBranchTop T a k) = B ∩ Ico 0 (lyBranchTop T a k) by
        rw [inter_assoc, inter_eq_right.mpr (Ico_subset_Ico_right (h.lyBranchTop_le_one k))]]
    exact h.setIntegral_lyBranchInv_mul_lyBranchWeight k hf hB
  rw [hLHS, ← h.iUnion_branch_eq_Ico, inter_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin K ↦
      (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ)) := fun i j hij ↦
    (h.pairwise_disjoint_branch hij).mono inter_subset_right inter_subset_right
  have hmeas : ∀ k : Fin K, MeasurableSet ((T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ)) := fun k ↦ by
    have heq : (T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) =
        ((Ico (a k.castSucc) (a k.succ)).indicator T ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) := by
      ext y; by_cases hy : y ∈ Ico (a k.castSucc) (a k.succ) <;> simp [hy]
    rw [heq]; exact (hB.preimage (h.measurable_indicator_branch k)).inter measurableSet_Ico
  rw [integral_iUnion_fintype hmeas hdisj
    (fun k ↦ hf.mono_set (inter_subset_right.trans (h.branch_subset_Ico k)))]

/-- `lyPerronFrobeniusOp T a` is an $L^1$ Markov operator with respect to
`volume.restrict (Set.Ico (0 : ℝ) 1)`. -/
theorem isMarkovOp_lyPerronFrobeniusOp (h : IsLasotaYorkeMap T a) :
    IsMarkovOp (volume.restrict (Ico (0 : ℝ) 1)) (lyPerronFrobeniusOp T a) := by
  refine ⟨fun f hf ↦ h.integrableOn_lyPerronFrobeniusOp hf,
    fun f g _ _ ↦ Eventually.of_forall fun x ↦ lyPerronFrobeniusOp_add T a f g x,
    fun c f _ ↦ Eventually.of_forall fun x ↦ lyPerronFrobeniusOp_smul T a c f x, ?_, ?_⟩
  · intro f hf hnn
    exact ae_nonneg_of_forall_setIntegral_nonneg (h.integrableOn_lyPerronFrobeniusOp hf)
      fun B hB _ ↦ by
        rw [Measure.restrict_restrict hB, h.setIntegral_lyPerronFrobeniusOp hf hB]
        exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn)
  · intro f hf
    simpa only [univ_inter, preimage_univ] using
      h.setIntegral_lyPerronFrobeniusOp hf MeasurableSet.univ

/-- `lyPerronFrobeniusOp T a` preserves nonnegative antitone functions on `[0, 1)`. -/
theorem antitoneOn_lyPerronFrobeniusOp (h : IsLasotaYorkeMap T a) {f : ℝ → ℝ}
    (hf_nn : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ f y) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) :
    AntitoneOn (lyPerronFrobeniusOp T a f) (Ico (0 : ℝ) 1) := by
  intro x₁ hx₁ x₂ hx₂ hle
  simp only [lyPerronFrobeniusOp_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hx₂b : x₂ ∈ Ico (0 : ℝ) (lyBranchTop T a k)
  · have hx₁b : x₁ ∈ Ico (0 : ℝ) (lyBranchTop T a k) := ⟨hx₁.1, hle.trans_lt hx₂b.2⟩
    rw [indicator_of_mem hx₁b, indicator_of_mem hx₂b]
    exact mul_le_mul
      (hf_anti (h.lyBranchInv_mem_Ico k hx₁b) (h.lyBranchInv_mem_Ico k hx₂b)
        ((h.strictMonoOn_lyBranchInv k).monotoneOn hx₁b hx₂b hle))
      (h.antitoneOn_lyBranchWeight k hx₁b hx₂b hle)
      (h.lyBranchWeight_pos k hx₂b).le (hf_nn _ (h.lyBranchInv_mem_Ico k hx₁b))
  · rw [indicator_of_notMem hx₂b]
    by_cases hx₁b : x₁ ∈ Ico (0 : ℝ) (lyBranchTop T a k)
    · rw [indicator_of_mem hx₁b]
      exact mul_nonneg (hf_nn _ (h.lyBranchInv_mem_Ico k hx₁b)) (h.lyBranchWeight_pos k hx₁b).le
    · rw [indicator_of_notMem hx₁b]

/-- **Lasota–Yorke origin bound for antitone densities**: for any nonnegative antitone `f` on
`[0, 1)` with `∫ x in Ico 0 1, f x = 1`,
`(P f) 0 ≤ d₀⁻¹ * f 0 + a₁⁻¹ * ∑ k ≠ 0, d_k⁻¹`. -/
theorem lyPerronFrobeniusOp_zero_le_of_antitone (h : IsLasotaYorkeMap T a) {f : ℝ → ℝ}
    (hf_nn : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ f y) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume) (hf_one : ∫ x in Ico (0 : ℝ) 1, f x = 1) :
    let k0 : Fin K := ⟨0, h.K_pos⟩
    let a1 : ℝ := a ⟨1, Nat.lt_succ_of_le (le_trans (by decide : 1 ≤ 2) h.two_le_K)⟩
    lyPerronFrobeniusOp T a f 0 ≤
      (derivWithin T (Ico (a k0.castSucc) (a k0.succ)) (a k0.castSucc))⁻¹ * f 0 +
        a1⁻¹ * ∑ k ∈ Finset.univ.erase k0,
          (derivWithin T (Ico (a k.castSucc) (a k.succ)) (a k.castSucc))⁻¹ := by
  intro k0 a1
  have ha1_pos : 0 < a1 := h.a_one_mem_Ioo.1
  have ha1_lt : a1 < 1 := h.a_one_mem_Ioo.2
  rw [h.lyPerronFrobeniusOp_zero f, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    show a k0.castSucc = 0 from h.a_zero, mul_comm (f 0)]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    (Finset.mem_erase.mp hk).1 (Fin.ext h0)
  have ha1_le : a1 ≤ a k.castSucc :=
    h.strictMono_a.monotone (Fin.le_iff_val_le_val.mpr hk_pos)
  have hak_mem : a k.castSucc ∈ Ico (0 : ℝ) 1 :=
    ⟨ha1_pos.le.trans ha1_le, (h.a_lt_succ k).trans_le (h.a_mem_Icc k.succ).2⟩
  have hfak_le : f (a k.castSucc) ≤ a1⁻¹ := by
    have hsub : Ico (0 : ℝ) a1 ⊆ Ico 0 1 := Ico_subset_Ico_right ha1_lt.le
    have hconst : a1 * f (a k.castSucc) = ∫ _ in Ico (0 : ℝ) a1, f (a k.castSucc) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal ha1_pos.le]
    have hle1 : ∫ _ in Ico (0 : ℝ) a1, f (a k.castSucc) ≤ ∫ x in Ico (0 : ℝ) a1, f x :=
      setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        (hf_int.mono_set hsub) measurableSet_Ico fun x hx ↦
          hf_anti (hsub hx) hak_mem (hx.2.le.trans ha1_le)
    have hle2 : ∫ x in Ico (0 : ℝ) a1, f x ≤ ∫ x in Ico (0 : ℝ) 1, f x :=
      setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ico hf_nn)
        (Eventually.of_forall hsub)
    have hmul : a1 * f (a k.castSucc) ≤ 1 := by linarith
    calc f (a k.castSucc) = a1⁻¹ * (a1 * f (a k.castSucc)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha1_pos.ne', one_mul]
      _ ≤ a1⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha1_pos.le)
      _ = a1⁻¹ := mul_one _
  exact mul_le_mul_of_nonneg_right hfak_le (inv_nonneg.mpr (h.derivWithin_pos k).le)

/-- Iterates of `lyPerronFrobeniusIco` agree pointwise with iterates of `lyPerronFrobeniusOp`
applied to the zero extension outside `[0, 1)`. -/
lemma iterate_lyPerronFrobeniusIco_apply (h : IsLasotaYorkeMap T a) (n : ℕ)
    (f : Ico (0 : ℝ) 1 → ℝ) (x : Ico (0 : ℝ) 1) :
    ((lyPerronFrobeniusIco T a)^[n] f) x =
      ((lyPerronFrobeniusOp T a)^[n] (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0))
        x.val := by
  induction n generalizing x with
  | zero => simp only [Function.iterate_zero, id_eq, dite_eq_left x.property]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lyPerronFrobeniusIco_apply]
    refine h.lyPerronFrobeniusOp_congr_Ico (fun y hy ↦ ?_) x.val
    rw [dite_eq_left hy, ih ⟨y, hy⟩]

private lemma liftIcoMeasure_restrictIcoMeasure_volume :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      volume.restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA,
    restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]

/-- **Perron–Frobenius duality on `Set.Ico (0 : ℝ) 1`**: for any `f` integrable with respect to
`restrictIcoMeasure volume` and measurable `B : Set (Set.Ico (0 : ℝ) 1)`,
`∫ x in B, lyPerronFrobeniusIco T a f x = ∫ x in (restrictIcoMap T) ⁻¹' B, f x`. -/
theorem setIntegral_lyPerronFrobeniusIco (h : IsLasotaYorkeMap T a)
    {f : Ico (0 : ℝ) 1 → ℝ} (hf : Integrable f (restrictIcoMeasure (volume : Measure ℝ)))
    {B : Set (Ico (0 : ℝ) 1)} (hB : MeasurableSet B) :
    ∫ x in B, lyPerronFrobeniusIco T a f x ∂(restrictIcoMeasure volume) =
      ∫ x in (restrictIcoMap T) ⁻¹' B, f x ∂(restrictIcoMeasure volume) := by
  let emb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  let extF : ℝ → ℝ := fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0
  have hf_ext : IntegrableOn extF (Ico (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def,
      emb.integrable_map_iff]
    exact hf.congr (Eventually.of_forall fun x ↦ by simp only [Function.comp_apply, extF,
      dite_eq_left x.property])
  have hB_img : MeasurableSet (Subtype.val '' B) := emb.measurableSet_image.mpr hB
  have hLHS : ∫ x in B, lyPerronFrobeniusIco T a f x ∂(restrictIcoMeasure volume) =
      ∫ y in (Subtype.val '' B) ∩ Ico (0 : ℝ) 1, lyPerronFrobeniusOp T a extF y := by
    rw [← Measure.restrict_restrict hB_img, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, emb.setIntegral_map, Set.preimage_image_eq _ Subtype.val_injective]
    exact setIntegral_congr_fun hB fun _ _ ↦ rfl
  have hpre_img : (T ⁻¹' (Subtype.val '' B)) ∩ Ico (0 : ℝ) 1 =
      Subtype.val '' ((restrictIcoMap T) ⁻¹' B) := by
    ext y; refine ⟨fun ⟨hTy, hy⟩ ↦ ?_, ?_⟩
    · rcases hTy with ⟨z, hzB, hzval⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have hEq : restrictIcoMap T ⟨y, hy⟩ = z :=
        Subtype.ext ((coe_restrictIcoMap_of_mapsTo h.mapsTo ⟨y, hy⟩).trans hzval.symm)
      simpa only [mem_preimage, hEq] using hzB
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨restrictIcoMap T x, hx, coe_restrictIcoMap_of_mapsTo h.mapsTo x⟩, x.property⟩
  have hpre_meas : MeasurableSet (Subtype.val '' ((restrictIcoMap T) ⁻¹' B)) :=
    emb.measurableSet_image.mpr (hB.preimage h.measurable_restrictIcoMap)
  have hRHS : ∫ x in (restrictIcoMap T) ⁻¹' B, f x ∂(restrictIcoMeasure volume) =
      ∫ y in (T ⁻¹' (Subtype.val '' B)) ∩ Ico (0 : ℝ) 1, extF y := by
    rw [hpre_img, show Subtype.val '' ((restrictIcoMap T) ⁻¹' B) =
        (Subtype.val '' ((restrictIcoMap T) ⁻¹' B)) ∩ Ico (0 : ℝ) 1 from
      (inter_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property)).symm,
      ← Measure.restrict_restrict hpre_meas, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, emb.setIntegral_map, Set.preimage_image_eq _ Subtype.val_injective]
    exact setIntegral_congr_fun (hB.preimage h.measurable_restrictIcoMap) fun x _ ↦ by
      simp only [extF, dite_eq_left x.property]
  rw [hLHS, hRHS]; exact h.setIntegral_lyPerronFrobeniusOp hf_ext hB_img

/-- `lyPerronFrobeniusIco T a` is an $L^1$ Markov operator with respect to
`restrictIcoMeasure volume`. -/
theorem isMarkovOp_lyPerronFrobeniusIco (h : IsLasotaYorkeMap T a) :
    IsMarkovOp (restrictIcoMeasure (volume : Measure ℝ)) (lyPerronFrobeniusIco T a) := by
  let emb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  let extF : (Ico (0 : ℝ) 1 → ℝ) → (ℝ → ℝ) :=
    fun f y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ else 0
  have hP := h.isMarkovOp_lyPerronFrobeniusOp
  have hint_iff : ∀ f : Ico (0 : ℝ) 1 → ℝ,
      Integrable f (restrictIcoMeasure volume) ↔
        Integrable (extF f) (volume.restrict (Ico (0 : ℝ) 1)) := fun f ↦ by
    rw [← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def, emb.integrable_map_iff]
    exact integrable_congr (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, extF, dite_eq_left x.property])
  have hint_P : ∀ f : Ico (0 : ℝ) 1 → ℝ, Integrable f (restrictIcoMeasure volume) →
      Integrable (lyPerronFrobeniusIco T a f) (restrictIcoMeasure volume) := fun f hf ↦ by
    rw [hint_iff]
    exact (hP.integrable ((hint_iff f).mp hf)).congr
      (ae_restrict_of_forall_mem measurableSet_Ico fun y hy ↦ by
        simp only [extF, dite_eq_left hy, lyPerronFrobeniusIco_apply])
  refine ⟨hint_P, ?_, ?_, ?_, ?_⟩
  · intro f g _ _
    refine Eventually.of_forall fun x ↦ ?_
    have hsum : extF (f + g) = extF f + extF g := by
      ext y; by_cases hy : y ∈ Ico (0 : ℝ) 1
      · simp only [extF, dite_eq_left hy, Pi.add_apply]
      · simp only [extF, dite_eq_right hy, Pi.add_apply, add_zero]
    change lyPerronFrobeniusOp T a (extF (f + g)) x.val =
      lyPerronFrobeniusOp T a (extF f) x.val + lyPerronFrobeniusOp T a (extF g) x.val
    rw [hsum, lyPerronFrobeniusOp_add]
  · intro c f _
    refine Eventually.of_forall fun x ↦ ?_
    have hsm : extF (c • f) = c • extF f := by
      ext y; by_cases hy : y ∈ Ico (0 : ℝ) 1
      · simp only [extF, dite_eq_left hy, Pi.smul_apply, smul_eq_mul]
      · simp only [extF, dite_eq_right hy, Pi.smul_apply, smul_eq_mul, mul_zero]
    change lyPerronFrobeniusOp T a (extF (c • f)) x.val = c * lyPerronFrobeniusOp T a (extF f) x.val
    rw [hsm, lyPerronFrobeniusOp_smul]
  · intro f hf hnn
    exact ae_nonneg_of_forall_setIntegral_nonneg (hint_P f hf) fun B hB _ ↦ by
      rw [h.setIntegral_lyPerronFrobeniusIco hf hB]
      exact integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  · intro f hf
    simpa only [setIntegral_univ, preimage_univ] using
      h.setIntegral_lyPerronFrobeniusIco hf MeasurableSet.univ

end IsLasotaYorkeMap

end Dynamics
