/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization

/-!
# Strict Convex Majorization, Equality Characterization, and Strict `ℓ^p` Monotonicity

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.decSort`,
`TauCeti.WeaklySubmajorizedBy`, `TauCeti.MajorizedBy`, `TauCeti.IsAntitoneRobinHoodStep`,
`TauCeti.exists_antitone_robinHood_chain_of_majorizedBy`,
`TauCeti.WeaklySubmajorizedBy.exists_le_majorizedBy`, `TauCeti.MajorizedBy.mem_of_convex`,
`TauCeti.MajorizedBy.sum_comp_le_of_convexOn`), this module establishes the strict form of
Karamata's inequality for both majorization (`≺`) and weak submajorization (`≺_w`), together with
its equality characterization and specialization to `ℓ^p` norms for `1 < p`:

1. **Strict Karamata inequality for majorization (`MajorizedBy`)**: along any nontrivial
   antitone-preserving Robin Hood step `u → v` (`u ≠ v`), strictly convex coordinate sums strictly
   decrease; chaining along `TauCeti.exists_antitone_robinHood_chain_of_majorizedBy` yields strict
   inequality whenever `decSort x ≠ decSort y` and characterizes equality by
   `decSort x = decSort y`, permutation equivalence, or equality on antitone tuples (with concave
   duals via `-f`).
2. **Strict Karamata inequality for weak submajorization (`WeaklySubmajorizedBy`)**: combining the
   weak-to-strong bridge `TauCeti.WeaklySubmajorizedBy.exists_le_majorizedBy` with strict convexity
   and strict monotonicity on a convex interval `I` characterizes `∑ i, f (y i) = ∑ i, f (x i)` by
   `decSort y = decSort x` (and `x = y` on antitone tuples).
3. **Strict `ℓ^p` monotonicity (`1 < p`)**: specializing to `t ↦ t ^ p` on `[0, ∞)` gives
   sum-of-`p`-th-power and `PiLp` norm inequalities and equality characterizations for nonnegative
   tuples with `y ≺_w x`.
4. **Non-vacuity and sharpness witnesses**: concrete `ℓ^{3/2}` strict inequality on
   `![2, 1, 1] ≺_w ![4, 0, 0]`, equality at `p = 1` for `![1, 1] ≺ ![0, 2]`, and sum reversal for
   `t ↦ t ^ 2` on `![-2, -2] ≺_w ![1, 1]` when `StrictMonoOn` is omitted.

## Main declarations

* `TauCeti.IsAntitoneRobinHoodStep.sum_comp_le_of_convexOn`,
  `TauCeti.IsAntitoneRobinHoodStep.sum_comp_lt_of_strictConvexOn`
* `TauCeti.MajorizedBy.sum_comp_lt_of_strictConvexOn`,
  `TauCeti.MajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn`,
  `TauCeti.MajorizedBy.sum_comp_eq_iff_exists_perm_of_strictConvexOn`,
  `TauCeti.MajorizedBy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn`,
  `TauCeti.MajorizedBy.sum_comp_lt_of_antitone_strictConvexOn`,
  `TauCeti.MajorizedBy.sum_comp_gt_of_strictConcaveOn`,
  `TauCeti.MajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn`
* `TauCeti.WeaklySubmajorizedBy.sum_comp_le_of_strictConvexOn_strictMonoOn`,
  `TauCeti.WeaklySubmajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn`,
  `TauCeti.WeaklySubmajorizedBy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn`,
  `TauCeti.WeaklySubmajorizedBy.sum_comp_lt_of_antitone_strictConvexOn`
* `TauCeti.WeaklySubmajorizedBy.sum_rpow_le`,
  `TauCeti.WeaklySubmajorizedBy.sum_rpow_eq_iff_decSort_eq`,
  `TauCeti.WeaklySubmajorizedBy.sum_rpow_eq_iff_eq_of_antitone`,
  `TauCeti.WeaklySubmajorizedBy.sum_rpow_lt_of_antitone`,
  `TauCeti.WeaklySubmajorizedBy.piLp_norm_le`,
  `TauCeti.WeaklySubmajorizedBy.piLp_norm_eq_iff_decSort_eq`,
  `TauCeti.WeaklySubmajorizedBy.piLp_norm_eq_iff_eq_of_antitone`,
  `TauCeti.WeaklySubmajorizedBy.piLp_norm_lt_of_antitone`
* `TauCeti.exists_strict_piLp_norm_lt_three_halves`,
  `TauCeti.exists_piLp_norm_eq_ne_one`,
  `TauCeti.exists_weaklySubmajorizedBy_sq_strict_reversal`

## References

* Hitesh Kumar, Shivaramakrishna Pragada, *Bollob\'as-Nikiforov Conjecture for graphs with not
  so many triangles*, arXiv:2407.19341 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Strict Karamata inequality for majorization -/

section StrictMajorization

variable {n : ℕ}

private lemma robinHood_zero (u : Fin n → ℝ) (i j : Fin n) : robinHood u i j 0 = u := by
  rcases eq_or_ne i j with rfl | hij
  · exact robinHood_self u i 0
  · ext k
    by_cases hki : k = i
    · subst hki; simp [robinHood_apply_left u hij]
    · by_cases hkj : k = j
      · subst hkj; simp [robinHood_apply_right u hij]
      · simp [robinHood_apply_of_ne u hki hkj]

private lemma sum_comp_decSort (f : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ i, f (decSort x i) = ∑ i, f (x i) := by
  have h : (fun i ↦ f (decSort x i)) = (f ∘ x) ∘ Tuple.sortDesc x := by
    ext i; rw [Function.comp_apply, Function.comp_apply, decSort_eq_comp_sortDesc]; rfl
  rw [h]
  exact Equiv.sum_comp (Tuple.sortDesc x) (f ∘ x)

private lemma exists_ne_step_of_ne_endpoints {α : Type*} {m : ℕ} {u : Fin (m + 1) → α}
    (hne : u 0 ≠ u (Fin.last m)) :
    ∃ k : Fin m, u k.castSucc ≠ u k.succ := by
  by_contra h_all
  push Not at h_all
  have heq : ∀ j : ℕ, (hj : j ≤ m) → u ⟨j, Nat.lt_succ_of_le hj⟩ = u 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep : u (Fin.castSucc ⟨j, hj⟩) = u (Fin.succ ⟨j, hj⟩) := h_all ⟨j, hj⟩
      exact hstep.symm.trans (ih (Nat.le_of_succ_le hj))
  exact hne (heq m le_rfl).symm

private lemma fin_chain_lt {m : ℕ} {g : Fin (m + 1) → ℝ}
    (hle : ∀ k : Fin m, g k.succ ≤ g k.castSucc)
    (hlt : ∃ k : Fin m, g k.succ < g k.castSucc) :
    g (Fin.last m) < g 0 := by
  obtain ⟨k₀, hk₀⟩ := hlt
  have hle_prefix : ∀ j : ℕ, (hj : j ≤ m) → g ⟨j, Nat.lt_succ_of_le hj⟩ ≤ g 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      calc g ⟨j + 1, Nat.lt_succ_of_le hj⟩
          = g (Fin.succ ⟨j, hj⟩) := rfl
        _ ≤ g (Fin.castSucc ⟨j, hj⟩) := hle ⟨j, hj⟩
        _ = g ⟨j, Nat.lt_succ_of_le hj_le⟩ := rfl
        _ ≤ g 0 := ih hj_le
  have hlt_prefix : ∀ j : ℕ, (hj : j ≤ m) → k₀.val < j → g ⟨j, Nat.lt_succ_of_le hj⟩ < g 0 := by
    intro j
    induction j with
    | zero => intro _ h0; omega
    | succ j ih =>
      intro hj hkj
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hkj) with hEq | hLt
      · have hk_eq : (⟨j, hj⟩ : Fin m) = k₀ := Fin.ext hEq.symm
        calc g ⟨j + 1, Nat.lt_succ_of_le hj⟩
            = g (Fin.succ ⟨j, hj⟩) := rfl
          _ < g (Fin.castSucc ⟨j, hj⟩) := hk_eq ▸ hk₀
          _ = g ⟨j, Nat.lt_succ_of_le hj_le⟩ := rfl
          _ ≤ g 0 := hle_prefix j hj_le
      · calc g ⟨j + 1, Nat.lt_succ_of_le hj⟩
            = g (Fin.succ ⟨j, hj⟩) := rfl
          _ ≤ g (Fin.castSucc ⟨j, hj⟩) := hle ⟨j, hj⟩
          _ = g ⟨j, Nat.lt_succ_of_le hj_le⟩ := rfl
          _ < g 0 := ih hj_le hLt
  exact hlt_prefix m le_rfl k₀.isLt

/-- Along any antitone-preserving Robin Hood step `u → v`, convex coordinate sums do not
increase: `∑ r, f (v r) ≤ ∑ r, f (u r)`. -/
theorem IsAntitoneRobinHoodStep.sum_comp_le_of_convexOn {u v : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (h : IsAntitoneRobinHoodStep u v) (hf : ConvexOn ℝ I f) (hu : ∀ r, u r ∈ I) :
    ∑ r, f (v r) ≤ ∑ r, f (u r) :=
  h.majorizedBy.sum_comp_le_of_convexOn hf hu

/-- Along any nontrivial antitone-preserving Robin Hood step `u → v` (`u ≠ v`), strictly convex
coordinate sums strictly decrease: `∑ r, f (v r) < ∑ r, f (u r)`. -/
theorem IsAntitoneRobinHoodStep.sum_comp_lt_of_strictConvexOn {u v : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (h : IsAntitoneRobinHoodStep u v) (hne : u ≠ v) (hf : StrictConvexOn ℝ I f)
    (hu : ∀ r, u r ∈ I) :
    ∑ r, f (v r) < ∑ r, f (u r) := by
  rcases isAntitoneRobinHoodStep_iff.mp h with ⟨_, hv, i, j, δ, hij, hδ, _, rfl⟩
  have hij_ne : i ≠ j := hij.ne
  have hδ_ne : δ ≠ 0 := by
    rintro rfl
    exact hne (robinHood_zero u i j).symm
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ hδ_ne.symm
  have hv_le : robinHood u i j δ j ≤ robinHood u i j δ i := hv hij.le
  rw [robinHood_apply_left u hij_ne, robinHood_apply_right u hij_ne] at hv_le
  have h2δ : 2 * δ ≤ u i - u j := by linarith
  have hdiff_pos : 0 < u i - u j := by linarith
  have hδ_lt : δ < u i - u j := by linarith
  have hu_ne : u i ≠ u j := sub_ne_zero.mp hdiff_pos.ne'
  set θ : ℝ := δ / (u i - u j)
  have hθ_pos : 0 < θ := div_pos hδ_pos hdiff_pos
  have hθ_lt : θ < 1 := (div_lt_one hdiff_pos).mpr hδ_lt
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hsum1 : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
  have hsum2 : θ + (1 - θ) = 1 := add_sub_cancel θ 1
  have hvi_eq : robinHood u i j δ i = (1 - θ) • u i + θ • u j := by
    rw [robinHood_apply_left u hij_ne, smul_eq_mul, smul_eq_mul]
    have hne0 : u i - u j ≠ 0 := hdiff_pos.ne'
    simp only [θ]
    field_simp
    ring
  have hvj_eq : robinHood u i j δ j = θ • u i + (1 - θ) • u j := by
    rw [robinHood_apply_right u hij_ne, smul_eq_mul, smul_eq_mul]
    have hne0 : u i - u j ≠ 0 := hdiff_pos.ne'
    simp only [θ]
    field_simp
    ring
  have hfi : f (robinHood u i j δ i) < (1 - θ) * f (u i) + θ * f (u j) := by
    rw [hvi_eq]
    simpa only [smul_eq_mul] using hf.2 (hu i) (hu j) hu_ne h1θ_pos hθ_pos hsum1
  have hfj : f (robinHood u i j δ j) < θ * f (u i) + (1 - θ) * f (u j) := by
    rw [hvj_eq]
    simpa only [smul_eq_mul] using hf.2 (hu i) (hu j) hu_ne hθ_pos h1θ_pos hsum2
  have hpair : f (robinHood u i j δ i) + f (robinHood u i j δ j) < f (u i) + f (u j) := by
    linarith
  have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij_ne.symm, mem_univ j⟩
  have hsum_v : ∑ r, f (robinHood u i j δ r) =
      f (robinHood u i j δ i) + f (robinHood u i j δ j) +
        ∑ r ∈ (univ.erase i).erase j, f (robinHood u i j δ r) := by
    rw [← add_sum_erase univ (fun r ↦ f (robinHood u i j δ r)) (mem_univ i),
      ← add_sum_erase (univ.erase i) (fun r ↦ f (robinHood u i j δ r)) hj_mem]
    ring
  have hsum_u : ∑ r, f (u r) =
      f (u i) + f (u j) + ∑ r ∈ (univ.erase i).erase j, f (u r) := by
    rw [← add_sum_erase univ (fun r ↦ f (u r)) (mem_univ i),
      ← add_sum_erase (univ.erase i) (fun r ↦ f (u r)) hj_mem]
    ring
  have hrest : ∑ r ∈ (univ.erase i).erase j, f (robinHood u i j δ r) =
      ∑ r ∈ (univ.erase i).erase j, f (u r) := by
    refine sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (mem_erase.mp hr).1
    have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
    rw [robinHood_apply_of_ne u hri hrj]
  linarith

/-- **Strict Karamata inequality for majorization:** if `x ≺ y`, `f` is strictly convex on a
convex set `I` containing all coordinates of `y`, and `decSort x ≠ decSort y` (equivalently `x` is
not a permutation of `y`), then `∑ i, f (x i) < ∑ i, f (y i)`. -/
theorem MajorizedBy.sum_comp_lt_of_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : MajorizedBy x y) (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I)
    (hne : decSort x ≠ decSort y) :
    ∑ i, f (x i) < ∑ i, f (y i) := by
  have hy_dec : ∀ i, decSort y i ∈ I := fun i ↦ by
    rw [decSort_eq_comp_sortDesc]; exact hy _
  have hxy_dec : MajorizedBy (decSort x) (decSort y) := by
    rw [decSort_eq_comp_sortDesc, decSort_eq_comp_sortDesc]
    exact (hxy.comp_perm_left _).comp_perm_right _
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    exists_antitone_robinHood_chain_of_majorizedBy
      (decSort_antitone x) (decSort_antitone y) hxy_dec
  have hu_mem_nat : ∀ j : ℕ, (hj : j ≤ m) → ∀ i, u ⟨j, Nat.lt_succ_of_le hj⟩ i ∈ I := by
    intro j
    induction j with
    | zero => intro _; simpa [hu0] using hy_dec
    | succ j ih =>
      intro hj
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      exact (hustep ⟨j, hj⟩).majorizedBy.mem_of_convex hf.1 (ih hj_le)
  have hu_mem : ∀ k : Fin (m + 1), ∀ i, u k i ∈ I := fun k ↦
    hu_mem_nat k.val (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨k₀, hk₀⟩ :=
    exists_ne_step_of_ne_endpoints (u := u) (by rw [hu0, hulast]; exact hne.symm)
  have hchain : (fun k ↦ ∑ i, f (u k i)) (Fin.last m) < (fun k ↦ ∑ i, f (u k i)) 0 :=
    fin_chain_lt (g := fun k ↦ ∑ i, f (u k i))
      (fun k ↦ (hustep k).sum_comp_le_of_convexOn hf.convexOn (hu_mem k.castSucc))
      ⟨k₀, (hustep k₀).sum_comp_lt_of_strictConvexOn hk₀ hf (hu_mem k₀.castSucc)⟩
  dsimp only at hchain
  rw [hu0, hulast, sum_comp_decSort, sum_comp_decSort] at hchain
  exact hchain

/-- **Equality characterization in Karamata's inequality for strictly convex functions:**
if `x ≺ y` and `f` is strictly convex on a convex set `I` containing all coordinates of `y`,
then `∑ i, f (x i) = ∑ i, f (y i)` iff `decSort x = decSort y`. -/
theorem MajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ decSort x = decSort y := by
  refine ⟨fun heq ↦ ?_, fun hdec ↦ ?_⟩
  · by_contra hne
    exact (hxy.sum_comp_lt_of_strictConvexOn hf hy hne).ne heq
  · rw [← sum_comp_decSort f x, ← sum_comp_decSort f y, hdec]

/-- **Permutation-orbit equality characterization in Karamata's inequality for strictly convex
functions:** if `x ≺ y` and `f` is strictly convex on a convex set `I` containing all coordinates
of `y`, then `∑ i, f (x i) = ∑ i, f (y i)` iff `x = y ∘ σ` for some permutation `σ`. -/
theorem MajorizedBy.sum_comp_eq_iff_exists_perm_of_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  (hxy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hy).trans decSort_eq_iff_exists_perm

/-- **Antitone equality characterization in Karamata's inequality for strictly convex functions:**
if `x ≺ y` with `x` and `y` both antitone and `f` strictly convex on a convex set `I` containing
all coordinates of `y`, then `∑ i, f (x i) = ∑ i, f (y i)` iff `x = y`. -/
theorem MajorizedBy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hx : Antitone x) (hy_anti : Antitone y)
    (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ x = y := by
  simpa [decSort_eq_self_of_antitone hx, decSort_eq_self_of_antitone hy_anti] using
    hxy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hy

/-- **Antitone strict Karamata inequality:** if `x ≺ y` with `x` and `y` both antitone, `x ≠ y`,
and `f` is strictly convex on a convex set `I` containing all coordinates of `y`, then
`∑ i, f (x i) < ∑ i, f (y i)`. -/
theorem MajorizedBy.sum_comp_lt_of_antitone_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hx : Antitone x) (hy_anti : Antitone y)
    (hf : StrictConvexOn ℝ I f) (hy : ∀ i, y i ∈ I) (hne : x ≠ y) :
    ∑ i, f (x i) < ∑ i, f (y i) :=
  hxy.sum_comp_lt_of_strictConvexOn hf hy <| by
    rwa [decSort_eq_self_of_antitone hx, decSort_eq_self_of_antitone hy_anti]

/-- **Strict Karamata inequality for strictly concave functions:** if `x ≺ y`, `f` is strictly
concave on a convex set `I` containing all coordinates of `y`, and `decSort x ≠ decSort y`, then
`∑ i, f (y i) < ∑ i, f (x i)`. -/
theorem MajorizedBy.sum_comp_gt_of_strictConcaveOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : MajorizedBy x y) (hf : StrictConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I)
    (hne : decSort x ≠ decSort y) :
    ∑ i, f (y i) < ∑ i, f (x i) := by
  have hneg := hxy.sum_comp_lt_of_strictConvexOn hf.neg hy hne
  simp only [Pi.neg_apply, sum_neg_distrib, neg_lt_neg_iff] at hneg
  exact hneg

/-- **Equality characterization in Karamata's inequality for strictly concave functions:**
if `x ≺ y` and `f` is strictly concave on a convex set `I` containing all coordinates of `y`,
then `∑ i, f (x i) = ∑ i, f (y i)` iff `decSort x = decSort y`. -/
theorem MajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : MajorizedBy x y) (hf : StrictConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ decSort x = decSort y := by
  have hneg := hxy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf.neg hy
  simpa [Pi.neg_apply, sum_neg_distrib, neg_inj] using hneg

end StrictMajorization

/-! ### 2. Strict Karamata inequality for weak submajorization -/

section WeakSubmajorization

variable {n : ℕ}

/-- **Monotone convex inequality for weak submajorization:** if `y ≺_w x` and `f` is strictly
convex and strictly increasing on a convex set `I` containing all coordinates of `y` and `x`, then
`∑ i, f (y i) ≤ ∑ i, f (x i)`. -/
theorem WeaklySubmajorizedBy.sum_comp_le_of_strictConvexOn_strictMonoOn {y x : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hyx : WeaklySubmajorizedBy y x) (hf : StrictConvexOn ℝ I f)
    (hf_mono : StrictMonoOn f I) (hy : ∀ i, y i ∈ I) (hx : ∀ i, x i ∈ I) :
    ∑ i, f (y i) ≤ ∑ i, f (x i) :=
  (hyx.comp_convexOn_mono hf.convexOn hf_mono.monotoneOn hy hx).sum_le

/-- **Strict Karamata equality characterization for weak submajorization:** if `y ≺_w x` and `f`
is strictly convex and strictly increasing on a convex set `I` containing all coordinates of `y`
and `x`, then `∑ i, f (y i) = ∑ i, f (x i)` iff `decSort y = decSort x`. -/
theorem WeaklySubmajorizedBy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn {y x : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hyx : WeaklySubmajorizedBy y x) (hf : StrictConvexOn ℝ I f)
    (hf_mono : StrictMonoOn f I) (hy : ∀ i, y i ∈ I) (hx : ∀ i, x i ∈ I) :
    ∑ i, f (y i) = ∑ i, f (x i) ↔ decSort y = decSort x := by
  refine ⟨fun heq ↦ ?_, fun hdec ↦ ?_⟩
  · obtain ⟨u, hyu, hux⟩ := hyx.exists_le_majorizedBy
    have hu : ∀ i, u i ∈ I := hux.mem_of_convex hf.1 hx
    have hsum_ux : ∑ i, f (u i) ≤ ∑ i, f (x i) :=
      hux.sum_comp_le_of_convexOn hf.convexOn hx
    have hy_eq_u : y = u := by
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hlt : y i < u i := lt_of_le_of_ne (hyu i) hi
      have hstrict : ∑ j, f (y j) < ∑ j, f (u j) :=
        sum_lt_sum (fun j _ ↦ hf_mono.monotoneOn (hy j) (hu j) (hyu j))
          ⟨i, mem_univ i, hf_mono (hy i) (hu i) hlt⟩
      linarith
    subst hy_eq_u
    exact (hux.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hx).mp heq
  · rw [← sum_comp_decSort f y, ← sum_comp_decSort f x, hdec]

/-- **Antitone equality characterization for weak submajorization:** if `y ≺_w x` with `y` and `x`
both antitone and `f` strictly convex and strictly increasing on a convex set `I` containing all
coordinates of `y` and `x`, then `∑ i, f (y i) = ∑ i, f (x i)` iff `x = y`. -/
theorem WeaklySubmajorizedBy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn {y x : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hyx : WeaklySubmajorizedBy y x) (hf : StrictConvexOn ℝ I f)
    (hf_mono : StrictMonoOn f I) (hy : ∀ i, y i ∈ I) (hx : ∀ i, x i ∈ I)
    (hy_anti : Antitone y) (hx_anti : Antitone x) :
    ∑ i, f (y i) = ∑ i, f (x i) ↔ x = y := by
  simpa [decSort_eq_self_of_antitone hy_anti, decSort_eq_self_of_antitone hx_anti, eq_comm] using
    hyx.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hf_mono hy hx

/-- **Strict Karamata inequality for antitone weak submajorization:** if `y ≺_w x` with `y` and
`x` both antitone, `x ≠ y`, and `f` strictly convex and strictly increasing on a convex set `I`
containing all coordinates of `y` and `x`, then `∑ i, f (y i) < ∑ i, f (x i)`. -/
theorem WeaklySubmajorizedBy.sum_comp_lt_of_antitone_strictConvexOn {y x : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hyx : WeaklySubmajorizedBy y x) (hf : StrictConvexOn ℝ I f)
    (hf_mono : StrictMonoOn f I) (hy : ∀ i, y i ∈ I) (hx : ∀ i, x i ∈ I)
    (hy_anti : Antitone y) (hx_anti : Antitone x) (hne : x ≠ y) :
    ∑ i, f (y i) < ∑ i, f (x i) :=
  lt_of_le_of_ne (hyx.sum_comp_le_of_strictConvexOn_strictMonoOn hf hf_mono hy hx)
    (fun heq ↦ hne <|
      (hyx.sum_comp_eq_iff_eq_of_antitone_strictConvexOn hf hf_mono hy hx hy_anti hx_anti).mp heq)

end WeakSubmajorization

/-! ### 3. Strict `ℓ^p` monotonicity (`1 < p`) -/

section LpMonotonicity

variable {n : ℕ}

private lemma piLp_norm_ofReal_eq_rpow_sum {y : Fin n → ℝ} {p : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    ‖WithLp.toLp (ENNReal.ofReal p) y‖ = (∑ i, y i ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos' : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp
  rw [PiLp.norm_eq_sum hp_pos', hp_toReal]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_of_nonneg (hy i)]

/-- **Monotonicity of `p`-th power sums under weak submajorization:** for `1 < p` and
nonnegative tuples `y ≺_w x`, `∑ i, y i ^ p ≤ ∑ i, x i ^ p`. -/
theorem WeaklySubmajorizedBy.sum_rpow_le {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ∑ i, y i ^ p ≤ ∑ i, x i ^ p :=
  hyx.sum_comp_le_of_strictConvexOn_strictMonoOn (strictConvexOn_rpow hp)
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans hp)) hy hx

/-- **Equality characterization for `p`-th power sums under weak submajorization:** for `1 < p`
and nonnegative tuples `y ≺_w x`, `∑ i, y i ^ p = ∑ i, x i ^ p` iff `decSort y = decSort x`. -/
theorem WeaklySubmajorizedBy.sum_rpow_eq_iff_decSort_eq {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ∑ i, y i ^ p = ∑ i, x i ^ p ↔ decSort y = decSort x :=
  hyx.sum_comp_eq_iff_decSort_eq_of_strictConvexOn (strictConvexOn_rpow hp)
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans hp)) hy hx

/-- **Antitone equality characterization for `p`-th power sums under weak submajorization:** for
`1 < p` and antitone nonnegative tuples `y ≺_w x`, `∑ i, y i ^ p = ∑ i, x i ^ p` iff `x = y`. -/
theorem WeaklySubmajorizedBy.sum_rpow_eq_iff_eq_of_antitone {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hy_anti : Antitone y) (hx_anti : Antitone x) :
    ∑ i, y i ^ p = ∑ i, x i ^ p ↔ x = y :=
  hyx.sum_comp_eq_iff_eq_of_antitone_strictConvexOn (strictConvexOn_rpow hp)
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans hp)) hy hx hy_anti hx_anti

/-- **Strict monotonicity of `p`-th power sums under antitone weak submajorization:** for `1 < p`
and distinct antitone nonnegative tuples `y ≺_w x`, `∑ i, y i ^ p < ∑ i, x i ^ p`. -/
theorem WeaklySubmajorizedBy.sum_rpow_lt_of_antitone {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hy_anti : Antitone y) (hx_anti : Antitone x) (hne : x ≠ y) :
    ∑ i, y i ^ p < ∑ i, x i ^ p :=
  hyx.sum_comp_lt_of_antitone_strictConvexOn (strictConvexOn_rpow hp)
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (zero_lt_one.trans hp)) hy hx hy_anti hx_anti hne

/-- **Monotonicity of `PiLp` norms under weak submajorization:** for `1 < p` and nonnegative
tuples `y ≺_w x`, `‖WithLp.toLp (ENNReal.ofReal p) y‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p) x‖`. -/
theorem WeaklySubmajorizedBy.piLp_norm_le {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ‖WithLp.toLp (ENNReal.ofReal p) y‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [piLp_norm_ofReal_eq_rpow_sum hp_pos hy, piLp_norm_ofReal_eq_rpow_sum hp_pos hx]
  exact Real.rpow_le_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) p)
    (hyx.sum_rpow_le hp hy hx) (one_div_nonneg.mpr hp_pos.le)

/-- **Equality characterization for `PiLp` norms under weak submajorization:** for `1 < p` and
nonnegative tuples `y ≺_w x`,
`‖WithLp.toLp (ENNReal.ofReal p) y‖ = ‖WithLp.toLp (ENNReal.ofReal p) x‖` iff
`decSort y = decSort x`. -/
theorem WeaklySubmajorizedBy.piLp_norm_eq_iff_decSort_eq {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ‖WithLp.toLp (ENNReal.ofReal p) y‖ = ‖WithLp.toLp (ENNReal.ofReal p) x‖ ↔
      decSort y = decSort x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [piLp_norm_ofReal_eq_rpow_sum hp_pos hy, piLp_norm_ofReal_eq_rpow_sum hp_pos hx,
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos (one_div_pos.mpr hp_pos)).injOn.eq_iff
      (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) p)
      (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) p)]
  exact hyx.sum_rpow_eq_iff_decSort_eq hp hy hx

/-- **Antitone equality characterization for `PiLp` norms under weak submajorization:** for
`1 < p` and antitone nonnegative tuples `y ≺_w x`,
`‖WithLp.toLp (ENNReal.ofReal p) y‖ = ‖WithLp.toLp (ENNReal.ofReal p) x‖` iff `x = y`. -/
theorem WeaklySubmajorizedBy.piLp_norm_eq_iff_eq_of_antitone {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hy_anti : Antitone y) (hx_anti : Antitone x) :
    ‖WithLp.toLp (ENNReal.ofReal p) y‖ = ‖WithLp.toLp (ENNReal.ofReal p) x‖ ↔ x = y := by
  simpa [decSort_eq_self_of_antitone hy_anti, decSort_eq_self_of_antitone hx_anti, eq_comm] using
    hyx.piLp_norm_eq_iff_decSort_eq hp hy hx

/-- **Strict monotonicity of `PiLp` norms under antitone weak submajorization:** for `1 < p` and
distinct antitone nonnegative tuples `y ≺_w x`,
`‖WithLp.toLp (ENNReal.ofReal p) y‖ < ‖WithLp.toLp (ENNReal.ofReal p) x‖`. -/
theorem WeaklySubmajorizedBy.piLp_norm_lt_of_antitone {y x : Fin n → ℝ} {p : ℝ}
    (hyx : WeaklySubmajorizedBy y x) (hp : 1 < p) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hy_anti : Antitone y) (hx_anti : Antitone x) (hne : x ≠ y) :
    ‖WithLp.toLp (ENNReal.ofReal p) y‖ < ‖WithLp.toLp (ENNReal.ofReal p) x‖ :=
  lt_of_le_of_ne (hyx.piLp_norm_le hp hy hx)
    (fun heq ↦ hne <| (hyx.piLp_norm_eq_iff_eq_of_antitone hp hy hx hy_anti hx_anti).mp heq)

end LpMonotonicity

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

/-- Positive strict `ℓ^{3/2}` inequality on `![2, 1, 1] ≺_w ![4, 0, 0]`. -/
theorem exists_strict_piLp_norm_lt_three_halves :
    WeaklySubmajorizedBy (![2, 1, 1] : Fin 3 → ℝ) ![4, 0, 0] ∧
      ‖WithLp.toLp (ENNReal.ofReal (3 / 2)) (![2, 1, 1] : Fin 3 → ℝ)‖ <
        ‖WithLp.toLp (ENNReal.ofReal (3 / 2)) (![4, 0, 0] : Fin 3 → ℝ)‖ := by
  set y : Fin 3 → ℝ := ![2, 1, 1]
  set x : Fin 3 → ℝ := ![4, 0, 0]
  have hy_anti : Antitone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]
  have hx_anti : Antitone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hyx : WeaklySubmajorizedBy y x := by
    rw [weaklySubmajorizedBy_iff, decSort_eq_self_of_antitone hy_anti,
      decSort_eq_self_of_antitone hx_anti]
    rintro (_ | _ | _ | k)
    · simp
    · simp [prefixSum_succ, y, x]; norm_num
    · simp [prefixSum_succ, y, x]; norm_num
    · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega),
        Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [y, x]
  refine ⟨hyx, hyx.piLp_norm_lt_of_antitone (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [y]) (fun i ↦ by fin_cases i <;> norm_num [x])
    hy_anti hx_anti (fun h ↦ by have h0 := congr_fun h 0; norm_num [x, y] at h0)⟩

/-- Sharpness of `1 < p`: at `p = 1`, `![1, 1] ≺ ![0, 2]` gives equal `ℓ¹` norms despite
`![1, 1] ≠ ![0, 2]` and `decSort ![1, 1] ≠ decSort ![0, 2]`. -/
theorem exists_piLp_norm_eq_ne_one :
    MajorizedBy (![1, 1] : Fin 2 → ℝ) ![0, 2] ∧
      WeaklySubmajorizedBy (![1, 1] : Fin 2 → ℝ) ![0, 2] ∧
      decSort (![1, 1] : Fin 2 → ℝ) ≠ decSort ![0, 2] ∧
      (![1, 1] : Fin 2 → ℝ) ≠ ![0, 2] ∧
      ‖WithLp.toLp 1 (![1, 1] : Fin 2 → ℝ)‖ = ‖WithLp.toLp 1 (![0, 2] : Fin 2 → ℝ)‖ := by
  refine ⟨by rw [majorizedBy_fin2_iff]; norm_num,
    by rw [weaklySubmajorizedBy_fin2_iff]; norm_num, ?_, ?_, ?_⟩
  · rw [decSort_fin2, decSort_fin2]
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp [Fin.sum_univ_two]
    norm_num

/-- Sharpness of `StrictMonoOn`: `t ↦ t ^ 2` is strictly convex on `ℝ` but not monotone on
`ℝ`, and `![-2, -2] ≺_w ![1, 1]` reverses the sum inequality (`∑ i, (-2) ^ 2 > ∑ i, 1 ^ 2`). -/
theorem exists_weaklySubmajorizedBy_sq_strict_reversal :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ t ^ 2) Set.univ ∧
      WeaklySubmajorizedBy (![-2, -2] : Fin 2 → ℝ) ![1, 1] ∧
      ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ^ 2 < ∑ i : Fin 2, (![-2, -2] : Fin 2 → ℝ) i ^ 2 := by
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, ?_,
    by rw [weaklySubmajorizedBy_fin2_iff]; norm_num, ?_⟩
  · have hdiff : (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    simp only [smul_eq_mul]
    linarith
  · intro hmono
    have hle := hmono (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
    norm_num at hle
  · simp [Fin.sum_univ_two]
    norm_num

end Witnesses

end TauCeti
