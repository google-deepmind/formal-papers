/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt

/-!
# Ky Fan's Minimax Theorem for Concave-Like and Convex-Like Kernels

Ky Fan's minimax theorem (K. Fan, *Minimax theorems*, Proc. Natl. Acad. Sci. USA 39(1):42--47,
1953) for real-valued kernels $f : X \times Y \to \mathbb{R}$ on an arbitrary (untopologized,
not necessarily convex) nonempty set $X$ and a nonempty compact topological space $Y$.

Unlike Sion's minimax theorem, which requires topological vector space structures and convexity
of both domains, Ky Fan's theorem imposes no linear or topological structure on $X$ and no linear
structure on $Y$, replacing concavity/convexity by the purely algebraic concave-like and
convex-like conditions. The proof proceeds via finite open subcovers on compact $Y$, Hahn--Banach
separation in $\mathbb{R}^n$, and finite convex combinations under the concave-like hypothesis.
All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.IsConcaveLikeOn`, `Optimization.isConcaveLikeOn_def`,
  `Optimization.isConcaveLikeOn_iff`, `Optimization.IsConcaveLikeOn.of_concaveOn`,
  `Optimization.IsConcaveLikeOn.exists_finset_sum_le`,
  `Optimization.isConcaveLikeOn_iff_forall_finset_sum_le`: concave-like kernels on $X \times Y$,
  specialization from `ConcaveOn`, and equivalence with finite convex-combination domination.
* `Optimization.IsConvexLikeOn`, `Optimization.isConvexLikeOn_def`,
  `Optimization.isConvexLikeOn_iff`, `Optimization.isConvexLikeOn_iff_isConcaveLikeOn_neg_flip`,
  `Optimization.IsConvexLikeOn.of_convexOn`, `Optimization.IsConvexLikeOn.exists_le_finset_sum`,
  `Optimization.isConvexLikeOn_iff_forall_le_finset_sum`: convex-like kernels on $X \times Y$,
  duality with `IsConcaveLikeOn`, specialization from `ConvexOn`, and equivalence with finite
  convex-combination lower domination.
* `Optimization.fan_minimax_exists_gt`, `Optimization.fan_minimax_forall_exists_lt_iff`: Ky Fan's
  strict threshold theorem and strict quantifier-swap equivalence on compact $Y$.
* `Optimization.fan_minimax_sSup_sInf_eq`, `Optimization.fan_minimax_iSup_iInf_eq`,
  `Optimization.fan_minimax_iInf_iSup_eq`, `Optimization.fan_minimax_exists_min`,
  `Optimization.fan_minimax_exists_max_iInf`, `Optimization.fan_minimax`,
  `Optimization.fan_minimax_gameTheory`, `Optimization.fan_minimax_duality_gap_zero`: real-valued
  minimax equalities (in `sSup`/`sInf` and indexed `iSup`/`iInf` forms), outer-extremum attainment
  on compact $Y$, `GameTheory` bridge, and zero-duality-gap saddle-point characterization.
* `Optimization.matchingPennies_not_isConvexLikeOn_and_gap`: sharpness counterexample via
  Matching Pennies.

## References

* K. Fan, *Minimax theorems*, Proceedings of the National Academy of Sciences of the United States
  of America **39** (1953), 42–47, doi:10.1073/pnas.39.1.42.
* M. Sion, *On general minimax theorems*, Pacific Journal of Mathematics **8** (1958), 171–176,
  doi:10.2140/pjm.1958.8.171.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, North-Holland, Amsterdam,
  1976, doi:10.1016/c2009-0-19672-1.
* Paria Rashidinejad, Yuandong Tian, *Sail into the Headwind: Alignment via Robust Rewards and
  Dynamic Labels against Reward Hacking*, arXiv:2412.09544 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Topology

namespace Optimization

/-! ### Concave-like and convex-like kernels -/

section ConcaveConvexLike

/-- A kernel $f : \alpha \to \beta \to \mathbb{R}$ is **concave-like** on $X \times Y$ if for
every $x_1, x_2 \in X$ and every $t \in [0, 1]$ there exists $x_3 \in X$ such that
$t f(x_1, y) + (1 - t) f(x_2, y) \le f(x_3, y)$ uniformly for all $y \in Y$. -/
@[expose]
def IsConcaveLikeOn {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ x₃ ∈ X, ∀ y ∈ Y, t * f x₁ y + (1 - t) * f x₂ y ≤ f x₃ y

/-- Definitional equality for `IsConcaveLikeOn`. -/
theorem isConcaveLikeOn_def {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) :
    IsConcaveLikeOn X Y f =
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ x₃ ∈ X, ∀ y ∈ Y, t * f x₁ y + (1 - t) * f x₂ y ≤ f x₃ y) :=
  rfl

/-- Logical characterization of `IsConcaveLikeOn`. -/
@[grind =]
theorem isConcaveLikeOn_iff {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} :
    IsConcaveLikeOn X Y f ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ x₃ ∈ X, ∀ y ∈ Y, t * f x₁ y + (1 - t) * f x₂ y ≤ f x₃ y :=
  Iff.rfl

/-- A kernel $f : \alpha \to \beta \to \mathbb{R}$ is **convex-like** on $X \times Y$ if for
every $y_1, y_2 \in Y$ and every $t \in [0, 1]$ there exists $y_3 \in Y$ such that
$f(x, y_3) \le t f(x, y_1) + (1 - t) f(x, y_2)$ uniformly for all $x \in X$. -/
@[expose]
def IsConvexLikeOn {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) : Prop :=
  ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ y₃ ∈ Y, ∀ x ∈ X, f x y₃ ≤ t * f x y₁ + (1 - t) * f x y₂

/-- Definitional equality for `IsConvexLikeOn`. -/
theorem isConvexLikeOn_def {α β : Type*} (X : Set α) (Y : Set β) (f : α → β → ℝ) :
    IsConvexLikeOn X Y f =
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ y₃ ∈ Y, ∀ x ∈ X, f x y₃ ≤ t * f x y₁ + (1 - t) * f x y₂) :=
  rfl

/-- Logical characterization of `IsConvexLikeOn`. -/
@[grind =]
theorem isConvexLikeOn_iff {α β : Type*} {X : Set α} {Y : Set β} {f : α → β → ℝ} :
    IsConvexLikeOn X Y f ↔
      ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ y₃ ∈ Y, ∀ x ∈ X, f x y₃ ≤ t * f x y₁ + (1 - t) * f x y₂ :=
  Iff.rfl

/-- Duality between convex-like and concave-like kernels via negation and argument swap. -/
theorem isConvexLikeOn_iff_isConcaveLikeOn_neg_flip {α β : Type*}
    {X : Set α} {Y : Set β} {f : α → β → ℝ} :
    IsConvexLikeOn X Y f ↔ IsConcaveLikeOn Y X (fun y x ↦ -f x y) := by
  constructor
  · intro hf y₁ hy₁ y₂ hy₂ t ht
    obtain ⟨y₃, hy₃, hle⟩ := hf y₁ hy₁ y₂ hy₂ t ht
    refine ⟨y₃, hy₃, fun x hx ↦ ?_⟩
    linarith [hle x hx]
  · intro hf y₁ hy₁ y₂ hy₂ t ht
    obtain ⟨y₃, hy₃, hge⟩ := hf y₁ hy₁ y₂ hy₂ t ht
    refine ⟨y₃, hy₃, fun x hx ↦ ?_⟩
    linarith [hge x hx]

/-- Every family of concave functions on a convex set $X$ is concave-like on $X \times Y$. -/
theorem IsConcaveLikeOn.of_concaveOn {α β : Type*} [AddCommMonoid α] [SMul ℝ α]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hf : ∀ y ∈ Y, ConcaveOn ℝ X (fun x ↦ f x y)) :
    IsConcaveLikeOn X Y f := by
  intro x₁ hx₁ x₂ hx₂ t ht
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨x₁, hx₁, fun _ hy ↦ False.elim hy⟩
  · have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : t + (1 - t) = 1 := add_sub_cancel t 1
    refine ⟨t • x₁ + (1 - t) • x₂, (hf y₀ hy₀).1 hx₁ hx₂ ht0 ht1 hsum, fun y hy ↦ ?_⟩
    simpa [smul_eq_mul] using (hf y hy).2 hx₁ hx₂ ht0 ht1 hsum

/-- Every family of convex functions on a convex set $Y$ is convex-like on $X \times Y$. -/
theorem IsConvexLikeOn.of_convexOn {α β : Type*} [AddCommMonoid β] [SMul ℝ β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hf : ∀ x ∈ X, ConvexOn ℝ Y (fun y ↦ f x y)) :
    IsConvexLikeOn X Y f := by
  intro y₁ hy₁ y₂ hy₂ t ht
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨y₁, hy₁, fun _ hx ↦ False.elim hx⟩
  · have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : t + (1 - t) = 1 := add_sub_cancel t 1
    refine ⟨t • y₁ + (1 - t) • y₂, (hf x₀ hx₀).1 hy₁ hy₂ ht0 ht1 hsum, fun x hx ↦ ?_⟩
    simpa [smul_eq_mul] using (hf x hx).2 hy₁ hy₂ ht0 ht1 hsum

/-- **Finite convex combination domination (concave-like)**: if $f$ is concave-like on
$X \times Y$, then every finite convex combination of slices $f(x_i, \cdot)$ ($x_i \in X$) is
dominated uniformly on $Y$ by a single slice $f(x_0, \cdot)$ with $x_0 \in X$. -/
theorem IsConcaveLikeOn.exists_finset_sum_le {α β ι : Type*}
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hf : IsConcaveLikeOn X Y f) {s : Finset ι} {x : ι → α} {w : ι → ℝ}
    (hx : ∀ i ∈ s, x i ∈ X) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ∃ x₀ ∈ X, ∀ y ∈ Y, ∑ i ∈ s, w i * f (x i) y ≤ f x₀ y := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hsum
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat] at hsum
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
    have hwt : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hsum_t_nonneg : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg hwt
    have hwa_le : w a ≤ 1 := by linarith
    rcases eq_or_lt_of_le hwa_le with hwa1 | hwa_lt
    · have hsum_t_zero : ∑ i ∈ t, w i = 0 := by linarith
      have hwt_zero : ∀ i ∈ t, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hwt).mp hsum_t_zero
      refine ⟨x a, hx a (Finset.mem_insert_self a t), fun y _ ↦ ?_⟩
      rw [Finset.sum_insert hat, hwa1, one_mul]
      have hrest : ∑ i ∈ t, w i * f (x i) y = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hwt_zero i hi, zero_mul]
      linarith
    · have hpos : 0 < 1 - w a := sub_pos.mpr hwa_lt
      have hsum_t_eq : ∑ i ∈ t, w i = 1 - w a := by linarith
      let w' : ι → ℝ := fun i ↦ w i / (1 - w a)
      have hw' : ∀ i ∈ t, 0 ≤ w' i := fun i hi ↦ div_nonneg (hwt i hi) hpos.le
      have hsum' : ∑ i ∈ t, w' i = 1 := by
        simp_rw [w', div_eq_mul_inv, ← Finset.sum_mul, hsum_t_eq, mul_inv_cancel₀ hpos.ne']
      obtain ⟨x₁, hx₁, hx₁_ge⟩ := ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)) hw' hsum'
      obtain ⟨x₀, hx₀, hx₀_ge⟩ :=
        hf (x a) (hx a (Finset.mem_insert_self a t)) x₁ hx₁ (w a) ⟨hwa, hwa_le⟩
      refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
      rw [Finset.sum_insert hat]
      have hscaled : ∑ i ∈ t, w i * f (x i) y ≤ (1 - w a) * f x₁ y := by
        have hmul := mul_le_mul_of_nonneg_left (hx₁_ge y hy) hpos.le
        rw [Finset.mul_sum] at hmul
        refine (le_of_eq ?_).trans hmul
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [w']
        field_simp [hpos.ne']
      linarith [hx₀_ge y hy]

/-- **Finite convex combination lower domination (convex-like)**: if $f$ is convex-like on
$X \times Y$, then every finite convex combination of slices $f(\cdot, y_i)$ ($y_i \in Y$)
dominates a single slice $f(\cdot, y_0)$ ($y_0 \in Y$) uniformly on $X$. -/
theorem IsConvexLikeOn.exists_le_finset_sum {α β ι : Type*}
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hf : IsConvexLikeOn X Y f) {s : Finset ι} {y : ι → β} {w : ι → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Y) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ∃ y₀ ∈ Y, ∀ x ∈ X, f x y₀ ≤ ∑ i ∈ s, w i * f x (y i) := by
  have hconc := isConvexLikeOn_iff_isConcaveLikeOn_neg_flip.mp hf
  obtain ⟨y₀, hy₀, hy₀_ge⟩ := hconc.exists_finset_sum_le hy hw hsum
  refine ⟨y₀, hy₀, fun x hx ↦ ?_⟩
  have h := hy₀_ge x hx
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- Equivalence between pairwise `IsConcaveLikeOn` and finite convex-combination domination over
nonempty finite subsets of $X$. -/
theorem isConcaveLikeOn_iff_forall_finset_sum_le {α β : Type*}
    {X : Set α} {Y : Set β} {f : α → β → ℝ} :
    IsConcaveLikeOn X Y f ↔
      ∀ (s : Finset α), s.Nonempty → (s : Set α) ⊆ X →
        ∀ w : α → ℝ, (∀ x ∈ s, 0 ≤ w x) → ∑ x ∈ s, w x = 1 →
          ∃ x₀ ∈ X, ∀ y ∈ Y, ∑ x ∈ s, w x * f x y ≤ f x₀ y := by
  classical
  constructor
  · intro hf s _ hsX w hw hsum
    exact hf.exists_finset_sum_le (fun x hx ↦ hsX hx) hw hsum
  · intro hfin x₁ hx₁ x₂ hx₂ t ht
    by_cases h12 : x₁ = x₂
    · subst h12
      exact ⟨x₁, hx₁, fun y _ ↦ by linarith⟩
    · let s : Finset α := {x₁, x₂}
      have hsne : s.Nonempty := ⟨x₁, Finset.mem_insert_self x₁ {x₂}⟩
      have hsX : (s : Set α) ⊆ X := by
        intro x hx
        simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      let w : α → ℝ := fun x ↦ if x = x₁ then t else 1 - t
      have hw : ∀ x ∈ s, 0 ≤ w x := fun x _ ↦ by
        simp only [w]
        split_ifs
        · exact ht.1
        · linarith [ht.2]
      have hsum : ∑ x ∈ s, w x = 1 := by
        simp [s, w, Finset.sum_pair h12, Ne.symm h12]
      obtain ⟨x₀, hx₀, hle⟩ := hfin s hsne hsX w hw hsum
      refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
      simpa [s, w, Finset.sum_pair h12, Ne.symm h12] using hle y hy

/-- Equivalence between pairwise `IsConvexLikeOn` and finite convex-combination lower domination
over nonempty finite subsets of $Y$. -/
theorem isConvexLikeOn_iff_forall_le_finset_sum {α β : Type*}
    {X : Set α} {Y : Set β} {f : α → β → ℝ} :
    IsConvexLikeOn X Y f ↔
      ∀ (s : Finset β), s.Nonempty → (s : Set β) ⊆ Y →
        ∀ w : β → ℝ, (∀ y ∈ s, 0 ≤ w y) → ∑ y ∈ s, w y = 1 →
          ∃ y₀ ∈ Y, ∀ x ∈ X, f x y₀ ≤ ∑ y ∈ s, w y * f x y := by
  rw [isConvexLikeOn_iff_isConcaveLikeOn_neg_flip, isConcaveLikeOn_iff_forall_finset_sum_le]
  constructor
  · intro h s hsne hsY w hw hsum
    obtain ⟨y₀, hy₀, hle⟩ := h s hsne hsY w hw hsum
    refine ⟨y₀, hy₀, fun x hx ↦ ?_⟩
    have h' := hle x hx
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h'
    exact h'
  · intro h s hsne hsY w hw hsum
    obtain ⟨y₀, hy₀, hle⟩ := h s hsne hsY w hw hsum
    refine ⟨y₀, hy₀, fun x hx ↦ ?_⟩
    have h' := hle x hx
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact h'

end ConcaveConvexLike

/-! ### Ky Fan's strict threshold theorem -/

section FanStrictThreshold

private lemma lowerSemicontinuousOn_finset_sup' {β ι : Type*} [TopologicalSpace β]
    {Y : Set β} {s : Finset ι} (hs : s.Nonempty) {F : ι → β → ℝ}
    (hF : ∀ i ∈ s, LowerSemicontinuousOn (F i) Y) :
    LowerSemicontinuousOn (fun y ↦ s.sup' hs (fun i ↦ F i y)) Y := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hF a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hEq : (fun y ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ F i y)) =
        fun y ↦ F a y ⊔ t.sup' ht (fun i ↦ F i y) := by
      ext y
      exact Finset.sup'_cons ht (fun i ↦ F i y)
    rw [hEq]
    exact (hF a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

private lemma pi_eq_sum_smul_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- **Ky Fan's strict threshold theorem**: let $X$ be a nonempty set, $Y$ a compact topological
space, and $f : \alpha \to \beta \to \mathbb{R}$ a kernel that is lower semicontinuous on $Y$ for
each $x \in X$, concave-like on $X \times Y$, and convex-like on $X \times Y$. If for every
$y \in Y$ there exists $x \in X$ with $c < f(x, y)$, then there exists a uniform $x_0 \in X$ such
that $c < f(x_0, y)$ for all $y \in Y$. -/
theorem fan_minimax_exists_gt {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY_comp : IsCompact Y)
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f)
    {c : ℝ} (hc : ∀ y ∈ Y, ∃ x ∈ X, c < f x y) :
    ∃ x₀ ∈ X, ∀ y ∈ Y, c < f x₀ y := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨x₀, hx₀, fun _ hy ↦ False.elim hy⟩
  -- Step 1: Extract a finite cover of compact `Y` by strict superlevel sets `{y | c < f x y}`.
  let U : X → Set β := fun x ↦
    ⋃ (V : Set β) (_ : IsOpen V) (_ : V ∩ Y ⊆ {y | c < f x.val y}), V
  have hU_open : ∀ x : X, IsOpen (U x) := fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun hV ↦ isOpen_iUnion fun _ ↦ hV
  have hU_sub : ∀ (x : X) (y : β), y ∈ U x → y ∈ Y → c < f x.val y := by
    intro x y hyU hyY
    simp only [U, Set.mem_iUnion] at hyU
    obtain ⟨V, _, hVY, hyV⟩ := hyU
    exact hVY ⟨hyV, hyY⟩
  have hcov : Y ⊆ ⋃ x : X, U x := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hc y hy
    obtain ⟨V, hV_open, hyV, hVY⟩ := mem_nhdsWithin.mp (hlsc x hx y hy c hxy)
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    simp only [U, Set.mem_iUnion]
    exact ⟨V, hV_open, hVY, hyV⟩
  obtain ⟨t, ht_cov⟩ := hY_comp.elim_finite_subcover U hU_open hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY
    have hy₀_mem := ht_cov hy₀
    simp only [Set.mem_iUnion] at hy₀_mem
    obtain ⟨x, hx, _⟩ := hy₀_mem
    exact ⟨x, hx⟩
  -- Re-index the finite cover by `Fin n` with `n = t.card > 0`.
  let n : ℕ := t.card
  have hn_pos : 0 < n := Finset.Nonempty.card_pos ht_ne
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let e : t ≃ Fin n := t.equivFin
  let x : Fin n → α := fun i ↦ (e.symm i).val.val
  have hx_mem : ∀ i : Fin n, x i ∈ X := fun i ↦ (e.symm i).val.property
  have hfin_cov : ∀ y ∈ Y, ∃ i : Fin n, c < f (x i) y := by
    intro y hy
    have hy_mem := ht_cov hy
    simp only [Set.mem_iUnion] at hy_mem
    obtain ⟨z, hz, hyU⟩ := hy_mem
    refine ⟨e ⟨z, hz⟩, ?_⟩
    have hval : x (e ⟨z, hz⟩) = z.val := by simp [x]
    rw [hval]
    exact hU_sub z y hyU hy
  -- Step 2: Uniform positive margin `ε > 0` via l.s.c. finite supremum on compact `Y`.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let g : β → ℝ := fun y ↦ Finset.univ.sup' huniv_ne (fun i : Fin n ↦ f (x i) y)
  have hg_lsc : LowerSemicontinuousOn g Y :=
    lowerSemicontinuousOn_finset_sup' huniv_ne fun i _ ↦ hlsc (x i) (hx_mem i)
  obtain ⟨y_min, hy_min, hmin⟩ := hg_lsc.exists_isMinOn hY hY_comp
  have hg_min_gt : c < g y_min := by
    obtain ⟨i₀, hi₀⟩ := hfin_cov y_min hy_min
    exact hi₀.trans_le (Finset.le_sup' (fun i : Fin n ↦ f (x i) y_min) (Finset.mem_univ i₀))
  let ε : ℝ := g y_min - c
  have hε_pos : 0 < ε := sub_pos.mpr hg_min_gt
  have hmargin : ∀ y ∈ Y, ∃ i : Fin n, ε ≤ f (x i) y - c := by
    intro y hy
    obtain ⟨i, _, hi_eq⟩ :=
      Finset.exists_mem_eq_sup' huniv_ne (fun i : Fin n ↦ f (x i) y)
    refine ⟨i, ?_⟩
    have hle : g y_min ≤ g y := hmin hy
    dsimp only [g, ε] at hle ⊢
    linarith
  -- Step 3: Convex epigraph-like set `S ⊆ (Fin n → ℝ)` separated from `0`.
  let S : Set (Fin n → ℝ) := {v | ∃ y ∈ Y, ∀ i : Fin n, f (x i) y - c ≤ v i}
  obtain ⟨y₀, hy₀⟩ := hY
  have hv₀_mem : (fun i : Fin n ↦ f (x i) y₀ - c) ∈ S := ⟨y₀, hy₀, fun _ ↦ le_rfl⟩
  have hS_conv : Convex ℝ S := by
    rintro v₁ ⟨y₁, hy₁, hv₁⟩ v₂ ⟨y₂, hy₂, hv₂⟩ a b ha hb hab
    have ha_le : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    obtain ⟨y₃, hy₃, hy₃_le⟩ := hconv y₁ hy₁ y₂ hy₂ a ⟨ha, ha_le⟩
    refine ⟨y₃, hy₃, fun i ↦ ?_⟩
    have h1 := hy₃_le (x i) (hx_mem i)
    have h2 := mul_le_mul_of_nonneg_left (hv₁ i) ha
    have h3 := mul_le_mul_of_nonneg_left (hv₂ i) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hb_eq] at h3 ⊢
    linarith
  have h0_not_mem : (0 : Fin n → ℝ) ∉ closure S := by
    intro h0
    obtain ⟨v, hvS, hv_dist⟩ := Metric.mem_closure_iff.mp h0 ε hε_pos
    obtain ⟨y, hyY, hvy⟩ := hvS
    obtain ⟨i, hi⟩ := hmargin y hyY
    have hvi : ε ≤ v i := hi.trans (hvy i)
    have hnorm : v i ≤ ‖v‖ :=
      (le_abs_self (v i)).trans ((Real.norm_eq_abs (v i)).symm.le.trans (norm_le_pi_norm v i))
    rw [dist_zero_left] at hv_dist
    linarith
  -- Step 4: Hahn--Banach separation of `0` from `closure S`.
  obtain ⟨L, u, hL0, hLS⟩ :=
    geometric_hahn_banach_point_closed hS_conv.closure isClosed_closure h0_not_mem
  have hu_pos : 0 < u := by simpa using hL0
  -- Step 5: Extract coordinate weights `w i = L (Pi.single i 1)` and prove `0 ≤ w i`.
  let w : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ v : Fin n → ℝ, L v = ∑ i : Fin n, w i * v i := by
    intro v
    conv_lhs => rw [pi_eq_sum_smul_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_nonneg : ∀ i : Fin n, 0 ≤ w i := by
    intro i
    by_contra hneg
    push Not at hneg
    let v₀ : Fin n → ℝ := fun j ↦ f (x j) y₀ - c
    have hneg_pos : 0 < -w i := neg_pos.mpr hneg
    let t : ℝ := (|L v₀ - u| + 1) / (-w i)
    have ht_nonneg : 0 ≤ t := by positivity
    have hvt_mem : v₀ + t • Pi.single i (1 : ℝ) ∈ S := by
      refine ⟨y₀, hy₀, fun j ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, v₀]
      split_ifs
      · linarith
      · simp
    have hgt : u < L (v₀ + t • Pi.single i (1 : ℝ)) := hLS _ (subset_closure hvt_mem)
    rw [map_add, map_smul, smul_eq_mul] at hgt
    have htw : t * w i = -(|L v₀ - u| + 1) := by
      dsimp only [t]
      have hne : -w i ≠ 0 := hneg_pos.ne'
      calc (|L v₀ - u| + 1) / (-w i) * w i
          = -((|L v₀ - u| + 1) / (-w i) * (-w i)) := by ring
        _ = -(|L v₀ - u| + 1) := by rw [div_mul_cancel₀ _ hne]
    have habs : L v₀ - u ≤ |L v₀ - u| := le_abs_self _
    dsimp only [w] at htw
    linarith
  -- Step 6: Normalize weights `a i = w i / ∑ j, w j`.
  let W : ℝ := ∑ i : Fin n, w i
  have hW_pos : 0 < W := by
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
    rcases eq_or_lt_of_le hW_nonneg with hW_zero | hW_lt
    · exfalso
      have hw_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw_nonneg i).mp hW_zero.symm
      have hv₀_gt : u < L (fun i ↦ f (x i) y₀ - c) := hLS _ (subset_closure hv₀_mem)
      rw [hL_eq] at hv₀_gt
      have hsum_zero : ∑ i : Fin n, w i * (f (x i) y₀ - c) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul]
      linarith
    · exact hW_lt
  let a : Fin n → ℝ := fun i ↦ w i / W
  have ha_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a i :=
    fun i _ ↦ div_nonneg (hw_nonneg i) hW_pos.le
  have ha_sum : ∑ i : Fin n, a i = 1 := by
    simp_rw [a, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hW_pos.ne'
  -- Step 7: Strict positivity of the convex combination for every `y ∈ Y`.
  have hcomb_gt : ∀ y ∈ Y, c < ∑ i : Fin n, a i * f (x i) y := by
    intro y hy
    have hvy_mem : (fun i : Fin n ↦ f (x i) y - c) ∈ S := ⟨y, hy, fun _ ↦ le_rfl⟩
    have hL_pos : 0 < L (fun i : Fin n ↦ f (x i) y - c) :=
      hu_pos.trans (hLS _ (subset_closure hvy_mem))
    rw [hL_eq] at hL_pos
    have hdiv_pos : 0 < (∑ i : Fin n, w i * (f (x i) y - c)) / W := div_pos hL_pos hW_pos
    have hrew : (∑ i : Fin n, w i * (f (x i) y - c)) / W =
        (∑ i : Fin n, a i * f (x i) y) - c := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      calc ∑ i : Fin n, w i * (f (x i) y - c) * W⁻¹
          = ∑ i : Fin n, (a i * f (x i) y - a i * c) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [a, div_eq_mul_inv]
            ring
        _ = (∑ i : Fin n, a i * f (x i) y) - (∑ i : Fin n, a i) * c := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ i : Fin n, a i * f (x i) y) - c := by rw [ha_sum, one_mul]
    linarith
  -- Step 8: Apply concave-like finite convex combination domination.
  obtain ⟨x₀, hx₀, hx₀_ge⟩ :=
    hconc.exists_finset_sum_le (fun i _ ↦ hx_mem i) ha_nonneg ha_sum
  exact ⟨x₀, hx₀, fun y hy ↦ (hcomb_gt y hy).trans_le (hx₀_ge y hy)⟩

/-- **Strict threshold quantifier-swap equivalence**: under the hypotheses of
`fan_minimax_exists_gt`, for any real threshold $c$, a pointwise witness $x \in X$ with
$c < f(x, y)$ exists for every $y \in Y$ if and only if a single uniform $x_0 \in X$ satisfies
$c < f(x_0, y)$ for all $y \in Y$. -/
theorem fan_minimax_forall_exists_lt_iff {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY_comp : IsCompact Y)
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f)
    {c : ℝ} :
    (∀ y ∈ Y, ∃ x ∈ X, c < f x y) ↔ (∃ x₀ ∈ X, ∀ y ∈ Y, c < f x₀ y) :=
  ⟨fan_minimax_exists_gt hX hY_comp hlsc hconc hconv,
    fun ⟨x₀, hx₀, h⟩ y hy ↦ ⟨x₀, hx₀, h y hy⟩⟩

end FanStrictThreshold

/-! ### Real-valued Ky Fan minimax equality, attainment, and saddle-point bridge -/

section FanMinimaxEquality

private lemma bddAbove_sInf_image_of_compact {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y) :
    BddAbove ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) := by
  obtain ⟨y₀, hy₀⟩ := hY
  refine ⟨sSup ((fun x ↦ f x y₀) '' X), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le ((hlsc x hx).bddBelow_of_isCompact hY_comp) ⟨y₀, hy₀, rfl⟩).trans
    (le_csSup (hbdd_above y₀ hy₀) ⟨x, hx, rfl⟩)

private lemma bddBelow_sSup_image_of_compact {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y) :
    BddBelow ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) := by
  obtain ⟨x₀, hx₀⟩ := hX
  refine ⟨sInf ((fun y ↦ f x₀ y) '' Y), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le ((hlsc x₀ hx₀).bddBelow_of_isCompact hY_comp) ⟨y, hy, rfl⟩).trans
    (le_csSup (hbdd_above y hy) ⟨x₀, hx₀, rfl⟩)

private lemma lowerSemicontinuousOn_sSup_image {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y) :
    LowerSemicontinuousOn (fun y ↦ sSup ((fun x ↦ f x y) '' X)) Y := by
  intro y hy a ha
  obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup (hX.image _) ha
  filter_upwards [hlsc x hx y hy a hax, self_mem_nhdsWithin] with y' hy' hy'Y
  exact hy'.trans_le (le_csSup (hbdd_above y' hy'Y) ⟨x, hx, rfl⟩)

/-- **Ky Fan's minimax equality**: for a real-valued kernel $f : \alpha \to \beta \to \mathbb{R}$
on a nonempty set $X$ and a nonempty compact topological space $Y$, if each column
$\{f(x, y) : x \in X\}$ ($y \in Y$) is bounded above, each row slice $f(x, \cdot)$ ($x \in X$) is
lower semicontinuous on $Y$, and $f$ is concave-like and convex-like on $X \times Y$, then
$\sup_{x \in X} \inf_{y \in Y} f(x, y) = \inf_{y \in Y} \sup_{x \in X} f(x, y)$. -/
theorem fan_minimax_sSup_sInf_eq {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f) :
    sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) =
      sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) := by
  have houter_above := bddAbove_sInf_image_of_compact hY hY_comp hbdd_above hlsc
  have houter_below := bddBelow_sSup_image_of_compact hX hY_comp hbdd_above hlsc
  refine le_antisymm ?_ ?_
  · refine csSup_le (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf (hY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le ((hlsc x hx).bddBelow_of_isCompact hY_comp) ⟨y, hy, rfl⟩).trans
      (le_csSup (hbdd_above y hy) ⟨x, hx, rfl⟩)
  · by_contra hlt
    push Not at hlt
    set αX := sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X)
    set βY := sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y)
    let c : ℝ := (αX + βY) / 2
    have hαc : αX < c := by dsimp only [c]; linarith
    have hcβ : c < βY := by dsimp only [c]; linarith
    have hc : ∀ y ∈ Y, ∃ x ∈ X, c < f x y := by
      intro y hy
      have hlt_sup : c < sSup ((fun x ↦ f x y) '' X) :=
        hcβ.trans_le (csInf_le houter_below ⟨y, hy, rfl⟩)
      obtain ⟨_, ⟨x, hx, rfl⟩, hcx⟩ := exists_lt_of_lt_csSup (hX.image _) hlt_sup
      exact ⟨x, hx, hcx⟩
    obtain ⟨x₀, hx₀, hx₀_gt⟩ := fan_minimax_exists_gt hX hY_comp hlsc hconc hconv hc
    have hc_le_inf : c ≤ sInf ((fun y ↦ f x₀ y) '' Y) := by
      refine le_csInf (hY.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hx₀_gt y hy).le
    have hinf_le_α : sInf ((fun y ↦ f x₀ y) '' Y) ≤ αX :=
      le_csSup houter_above ⟨x₀, hx₀, rfl⟩
    linarith

/-- **Outer-minimum attainment in Ky Fan's minimax theorem**: under the hypotheses of
`fan_minimax_sSup_sInf_eq`, there exists $y^\star \in Y$ attaining the common minimax value:
$\sup_{x \in X} f(x, y^\star) = \sup_{x \in X} \inf_{y \in Y} f(x, y)$. -/
theorem fan_minimax_exists_min {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f) :
    ∃ yStar ∈ Y,
      sSup ((fun x ↦ f x yStar) '' X) =
        sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) := by
  have hlsc_sup := lowerSemicontinuousOn_sSup_image hX hbdd_above hlsc
  have houter_below := bddBelow_sSup_image_of_compact hX hY_comp hbdd_above hlsc
  obtain ⟨yStar, hyStar, hmin⟩ := hlsc_sup.exists_isMinOn hY hY_comp
  refine ⟨yStar, hyStar, ?_⟩
  rw [fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv]
  refine le_antisymm ?_ (csInf_le houter_below ⟨yStar, hyStar, rfl⟩)
  refine le_csInf (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

/-- **Ky Fan's minimax theorem (equality and outer-minimum attainment)**: combines
`fan_minimax_exists_min` and `fan_minimax_sSup_sInf_eq` into a single statement on a nonempty set
$X$ and a nonempty compact topological space $Y$. -/
theorem fan_minimax {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f) :
    ∃ yStar ∈ Y,
      sSup ((fun x ↦ f x yStar) '' X) =
        sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) ∧
        sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) =
          sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) := by
  obtain ⟨yStar, hyStar, hval⟩ :=
    fan_minimax_exists_min hX hY hY_comp hbdd_above hlsc hconc hconv
  exact ⟨yStar, hyStar, hval, fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv⟩

/-- **Zero-sum game bridge for Ky Fan's minimax theorem**: expresses `fan_minimax_sSup_sInf_eq` in
terms of `GameTheory.maximinValue` and `GameTheory.minimaxValue` for the transposed payoff
`Function.swap f` on $Y \times X$. -/
theorem fan_minimax_gameTheory {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f) :
    GameTheory.maximinValue Y X (Function.swap f) =
      GameTheory.minimaxValue Y X (Function.swap f) := by
  rw [GameTheory.maximinValue_def, GameTheory.minimaxValue_def]
  exact fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv

/-- **Zero duality gap and saddle-point characterization**: under the hypotheses of Ky Fan's
minimax theorem, any maximizer $\hat{x} \in X$ of $x \mapsto \inf_{y \in Y} f(x, y)$ and any
minimizer $\hat{y} \in Y$ of $y \mapsto \sup_{x \in X} f(x, y)$ form a saddle point of
`Function.swap f` on $Y \times X$, with
$f(\hat{x}, \hat{y}) = \sup_{x \in X} f(x, \hat{y}) = \inf_{y \in Y} f(\hat{x}, y)$. -/
theorem fan_minimax_duality_gap_zero {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f)
    {xHat : α} {yHat : β} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hmax : IsMaxOn (fun x ↦ sInf ((fun y ↦ f x y) '' Y)) X xHat)
    (hmin : IsMinOn (fun y ↦ sSup ((fun x ↦ f x y) '' X)) Y yHat) :
    IsSaddlePointOn Y X (Function.swap f) yHat xHat ∧
      f xHat yHat = sSup ((fun x ↦ f x yHat) '' X) ∧
      f xHat yHat = sInf ((fun y ↦ f xHat y) '' Y) := by
  have hX : X.Nonempty := ⟨xHat, hxHat⟩
  have hY : Y.Nonempty := ⟨yHat, hyHat⟩
  have houter_above := bddAbove_sInf_image_of_compact hY hY_comp hbdd_above hlsc
  have houter_below := bddBelow_sSup_image_of_compact hX hY_comp hbdd_above hlsc
  have hsup_eq :
      sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) =
        sInf ((fun y ↦ f xHat y) '' Y) := by
    refine le_antisymm ?_ (le_csSup houter_above ⟨xHat, hxHat, rfl⟩)
    refine csSup_le (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx
  have hinf_eq :
      sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) =
        sSup ((fun x ↦ f x yHat) '' X) := by
    refine le_antisymm (csInf_le houter_below ⟨yHat, hyHat, rfl⟩) ?_
    refine le_csInf (hY.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  have hgap : sInf ((fun y ↦ f xHat y) '' Y) = sSup ((fun x ↦ f x yHat) '' X) := by
    rw [← hsup_eq, ← hinf_eq]
    exact fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv
  have hsaddle : IsSaddlePointOn Y X (Function.swap f) yHat xHat := by
    intro y hy x hx
    dsimp only [Function.swap]
    have hlow : BddBelow ((fun y' ↦ f xHat y') '' Y) :=
      (hlsc xHat hxHat).bddBelow_of_isCompact hY_comp
    exact (le_csSup (hbdd_above yHat hyHat) ⟨x, hx, rfl⟩).trans
      (hgap.symm.le.trans (csInf_le hlow ⟨y, hy, rfl⟩))
  have hle_sup : f xHat yHat ≤ sSup ((fun x ↦ f x yHat) '' X) :=
    le_csSup (hbdd_above yHat hyHat) ⟨xHat, hxHat, rfl⟩
  have hinf_le : sInf ((fun y ↦ f xHat y) '' Y) ≤ f xHat yHat :=
    csInf_le ((hlsc xHat hxHat).bddBelow_of_isCompact hY_comp) ⟨yHat, hyHat, rfl⟩
  exact ⟨hsaddle, le_antisymm hle_sup (hgap.symm.le.trans hinf_le),
    le_antisymm (hle_sup.trans hgap.symm.le) hinf_le⟩

open scoped Pointwise in
private lemma iSup_neg_eq_neg_iInf {ι : Type*} (g : ι → ℝ) :
    (⨆ i : ι, -g i) = -⨅ i : ι, g i := by
  have hrange : Set.range (fun i : ι ↦ -g i) = -(Set.range g) := by
    ext r
    simp [Set.mem_neg, neg_eq_iff_eq_neg]
  simpa only [iSup, iInf, hrange] using Real.sSup_neg (Set.range g)

open scoped Pointwise in
private lemma iInf_neg_eq_neg_iSup {ι : Type*} (g : ι → ℝ) :
    (⨅ i : ι, -g i) = -⨆ i : ι, g i := by
  have hrange : Set.range (fun i : ι ↦ -g i) = -(Set.range g) := by
    ext r
    simp [Set.mem_neg, neg_eq_iff_eq_neg]
  simpa only [iSup, iInf, hrange] using Real.sInf_neg (Set.range g)

/-- **Ky Fan's minimax equality (indexed `iSup`/`iInf` form)**: equivalent subtype-indexed form
of `fan_minimax_sSup_sInf_eq`, stating
$\sup_{x \in X} \inf_{y \in Y} f(x, y) = \inf_{y \in Y} \sup_{x \in X} f(x, y)$. -/
theorem fan_minimax_iSup_iInf_eq {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X))
    (hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y)
    (hconc : IsConcaveLikeOn X Y f) (hconv : IsConvexLikeOn X Y f) :
    (⨆ x : X, ⨅ y : Y, f x.val y.val) = ⨅ y : Y, ⨆ x : X, f x.val y.val := by
  have h := fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv
  simpa only [Set.image_eq_range, iSup, iInf] using h

/-- **Ky Fan's minimax equality (dual indexed `iInf`/`iSup` form)**: for a real-valued kernel
$f : \alpha \to \beta \to \mathbb{R}$ on a nonempty set $X$ and a nonempty compact topological
space $Y$ such that each column $\{f(x, y) : x \in X\}$ ($y \in Y$) is bounded below, each row
slice $f(x, \cdot)$ ($x \in X$) is upper semicontinuous on $Y$, and $-f$ is concave-like and
convex-like on $X \times Y$, we have
$\inf_{x \in X} \sup_{y \in Y} f(x, y) = \sup_{y \in Y} \inf_{x \in X} f(x, y)$. -/
theorem fan_minimax_iInf_iSup_eq {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y)
    (hconv : IsConcaveLikeOn X Y (fun x y ↦ -f x y))
    (hconc : IsConvexLikeOn X Y (fun x y ↦ -f x y)) :
    (⨅ x : X, ⨆ y : Y, f x.val y.val) = ⨆ y : Y, ⨅ x : X, f x.val y.val := by
  have hbdd_neg : ∀ y ∈ Y, BddAbove ((fun x ↦ -f x y) '' X) := by
    intro y hy
    obtain ⟨m, hm⟩ := hbdd_below y hy
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hm ⟨x, hx, rfl⟩)
  have h := fan_minimax_iSup_iInf_eq hX hY hY_comp hbdd_neg (fun x hx ↦ (husc x hx).neg)
    hconv hconc
  simp only [iInf_neg_eq_neg_iSup, iSup_neg_eq_neg_iInf] at h
  exact neg_inj.mp h

/-- **Outer-maximum attainment of the pointwise infimum**: for a nonempty set $X$ and a nonempty
compact space $Y$, if each column $\{f(x, y) : x \in X\}$ ($y \in Y$) is bounded below and each
row slice $f(x, \cdot)$ ($x \in X$) is upper semicontinuous on $Y$, then
$y \mapsto \inf_{x \in X} f(x, y)$ attains its maximum on $Y$. -/
theorem fan_minimax_exists_max_iInf {α β : Type*} [TopologicalSpace β]
    {X : Set α} {Y : Set β} {f : α → β → ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y) :
    ∃ yStar ∈ Y, IsMaxOn (fun y ↦ ⨅ x : X, f x.val y) Y yStar := by
  have hbdd_neg : ∀ y ∈ Y, BddAbove ((fun x ↦ -f x y) '' X) := by
    intro y hy
    obtain ⟨m, hm⟩ := hbdd_below y hy
    refine ⟨-m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hm ⟨x, hx, rfl⟩)
  have hlsc_neg :
      LowerSemicontinuousOn (fun y ↦ sSup ((fun x ↦ -f x y) '' X)) Y :=
    lowerSemicontinuousOn_sSup_image hX hbdd_neg fun x hx ↦ (husc x hx).neg
  obtain ⟨yStar, hyStar, hmin⟩ := hlsc_neg.exists_isMinOn hY hY_comp
  refine ⟨yStar, hyStar, fun y hy ↦ ?_⟩
  have hle : sSup ((fun x ↦ -f x yStar) '' X) ≤ sSup ((fun x ↦ -f x y) '' X) := hmin hy
  rw [Set.image_eq_range, Set.image_eq_range] at hle
  change (⨆ x : X, -f x.val yStar) ≤ ⨆ x : X, -f x.val y at hle
  rw [iSup_neg_eq_neg_iInf, iSup_neg_eq_neg_iInf, neg_le_neg_iff] at hle
  exact hle

end FanMinimaxEquality

/-! ### Non-vacuity witnesses and sharpness counterexamples -/

section Witnesses

/-- **Nontrivial quadratic interior-saddle witness**: on $X = Y = [0, 1]$, the non-separable
quadratic kernel $f(x, y) = (y - \tfrac{1}{2})^2 - (x - \tfrac{1}{2})^2 +
(x - \tfrac{1}{2})(y - \tfrac{1}{2}) + 1$ satisfies every hypothesis of Ky Fan's minimax theorem,
has common minimax value $1$ (strictly nonzero), and attains an interior saddle point at
$(\tfrac{1}{2}, \tfrac{1}{2})$. -/
private theorem exists_fan_minimax_nontrivial_witness :
    let X : Set ℝ := Set.Icc 0 1
    let Y : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ → ℝ := fun x y ↦
      (y - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2 + (x - 1 / 2) * (y - 1 / 2) + 1
    X.Nonempty ∧ Y.Nonempty ∧ IsCompact Y ∧
      (∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X)) ∧
      (∀ x ∈ X, LowerSemicontinuousOn (f x) Y) ∧
      IsConcaveLikeOn X Y f ∧ IsConvexLikeOn X Y f ∧
      sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) = 1 ∧
      sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) = 1 ∧
      IsSaddlePointOn Y X (Function.swap f) (1 / 2) (1 / 2) := by
  intro X Y f
  have hX : X.Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hY : Y.Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hY_comp : IsCompact Y := isCompact_Icc
  have hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X) := by
    intro y hy
    refine ⟨(y - 1 / 2) ^ 2 + 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [f]
    have hx_b : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy_b : |y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprod : (x - 1 / 2) * (y - 1 / 2) ≤ 1 := by
      nlinarith [abs_le.mp hx_b, abs_le.mp hy_b]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y := by
    intro x _
    have hcont : Continuous (f x) := by
      dsimp only [f]
      fun_prop
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hconc : IsConcaveLikeOn X Y f := by
    refine IsConcaveLikeOn.of_concaveOn fun y _ ↦ ⟨convex_Icc 0 1, ?_⟩
    intro x₁ _ x₂ _ a b ha hb hab
    simp only [smul_eq_mul, f]
    have hdiff :
        ((y - 1 / 2) ^ 2 - (a * x₁ + b * x₂ - 1 / 2) ^ 2 +
            (a * x₁ + b * x₂ - 1 / 2) * (y - 1 / 2) + 1) -
          (a * ((y - 1 / 2) ^ 2 - (x₁ - 1 / 2) ^ 2 + (x₁ - 1 / 2) * (y - 1 / 2) + 1) +
            b * ((y - 1 / 2) ^ 2 - (x₂ - 1 / 2) ^ 2 + (x₂ - 1 / 2) * (y - 1 / 2) + 1)) =
          a * b * (x₁ - x₂) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hnonneg : 0 ≤ a * b * (x₁ - x₂) ^ 2 := by positivity
    linarith
  have hconv : IsConvexLikeOn X Y f := by
    refine IsConvexLikeOn.of_convexOn fun x _ ↦ ⟨convex_Icc 0 1, ?_⟩
    intro y₁ _ y₂ _ a b ha hb hab
    simp only [smul_eq_mul, f]
    have hdiff :
        (a * ((y₁ - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2 + (x - 1 / 2) * (y₁ - 1 / 2) + 1) +
            b * ((y₂ - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2 + (x - 1 / 2) * (y₂ - 1 / 2) + 1)) -
          ((a * y₁ + b * y₂ - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2 +
            (x - 1 / 2) * (a * y₁ + b * y₂ - 1 / 2) + 1) =
          a * b * (y₁ - y₂) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hnonneg : 0 ≤ a * b * (y₁ - y₂) ^ 2 := by positivity
    linarith
  have hhalfX : (1 / 2 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have hhalfY : (1 / 2 : ℝ) ∈ Y := ⟨by norm_num, by norm_num⟩
  have hinf_half : sInf ((fun y ↦ f (1 / 2) y) '' Y) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ((hlsc (1 / 2) hhalfX).bddBelow_of_isCompact hY_comp)
        ⟨1 / 2, hhalfY, by norm_num [f]⟩
    · refine le_csInf (hY.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      dsimp only [f]
      nlinarith [sq_nonneg (y - 1 / 2)]
  have hmax_half : IsMaxOn (fun x ↦ sInf ((fun y ↦ f x y) '' Y)) X (1 / 2) := by
    intro x hx
    change sInf ((fun y ↦ f x y) '' Y) ≤ sInf ((fun y ↦ f (1 / 2) y) '' Y)
    rw [hinf_half]
    refine (csInf_le ((hlsc x hx).bddBelow_of_isCompact hY_comp) ⟨1 / 2, hhalfY, rfl⟩).trans ?_
    dsimp only [f]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hsup_half : sSup ((fun x ↦ f x (1 / 2)) '' X) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hX.image _) ?_
      rintro _ ⟨x, _, rfl⟩
      dsimp only [f]
      nlinarith [sq_nonneg (x - 1 / 2)]
    · refine le_csSup (hbdd_above (1 / 2) hhalfY) ⟨1 / 2, hhalfX, by norm_num [f]⟩
  have hmin_half : IsMinOn (fun y ↦ sSup ((fun x ↦ f x y) '' X)) Y (1 / 2) := by
    intro y hy
    change sSup ((fun x ↦ f x (1 / 2)) '' X) ≤ sSup ((fun x ↦ f x y) '' X)
    rw [hsup_half]
    refine (?_ : 1 ≤ f (1 / 2) y).trans (le_csSup (hbdd_above y hy) ⟨1 / 2, hhalfX, rfl⟩)
    dsimp only [f]
    nlinarith [sq_nonneg (y - 1 / 2)]
  have houter_above := bddAbove_sInf_image_of_compact hY hY_comp hbdd_above hlsc
  have hsup_inf : sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) = 1 := by
    rw [← hinf_half]
    refine le_antisymm ?_ (le_csSup houter_above ⟨1 / 2, hhalfX, rfl⟩)
    refine csSup_le (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax_half hx
  have hinf_sup : sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) = 1 := by
    rw [← fan_minimax_sSup_sInf_eq hX hY hY_comp hbdd_above hlsc hconc hconv, hsup_inf]
  have hsaddle : IsSaddlePointOn Y X (Function.swap f) (1 / 2) (1 / 2) :=
    (fan_minimax_duality_gap_zero hY_comp hbdd_above hlsc hconc hconv
      hhalfX hhalfY hmax_half hmin_half).1
  exact ⟨hX, hY, hY_comp, hbdd_above, hlsc, hconc, hconv, hsup_inf, hinf_sup, hsaddle⟩

/-- **Non-convex domain witness for Ky Fan's minimax theorem**: on the non-convex quarter unit
circle $X = \{(u, v) \in \mathbb{R}^2 : u^2 + v^2 = 1,\, u \ge 0,\, v \ge 0\}$ and compact
interval $Y = [0, 1]$, the kernel $f((u, v), y) = u y + v (1 - y)$ is concave-like and convex-like
despite $X$ failing to be convex, with common minimax value $1 / \sqrt{2}$. -/
private theorem fan_minimax_nonconvex_domain_witness :
    let X : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}
    let Y : Set ℝ := Set.Icc 0 1
    let f : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦ p.1 * y + p.2 * (1 - y)
    ¬ Convex ℝ X ∧
      IsConcaveLikeOn X Y f ∧ IsConvexLikeOn X Y f ∧
      sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) = 1 / Real.sqrt 2 ∧
      sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) = 1 / Real.sqrt 2 := by
  intro X Y f
  have hnot_conv : ¬ Convex ℝ X := by
    intro hconvX
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ X := by simp [X]
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ X := by simp [X]
    have hmid := hconvX h10 h01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [X, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
    norm_num at hmid
  have hconc : IsConcaveLikeOn X Y f := by
    rintro ⟨u₁, v₁⟩ ⟨h1, hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨h2, hu₂, hv₂⟩ t ⟨ht0, ht1⟩
    let a : ℝ := t * u₁ + (1 - t) * u₂
    let b : ℝ := t * v₁ + (1 - t) * v₂
    have ha : 0 ≤ a := by dsimp only [a]; nlinarith
    have hb : 0 ≤ b := by dsimp only [b]; nlinarith
    have hsum1 : 1 ≤ u₁ + v₁ := by nlinarith [mul_nonneg hu₁ hv₁]
    have hsum2 : 1 ≤ u₂ + v₂ := by nlinarith [mul_nonneg hu₂ hv₂]
    have hab_ge : 1 ≤ a + b := by dsimp only [a, b]; nlinarith
    have hnorm_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hnorm_le : a ^ 2 + b ^ 2 ≤ 1 := by
      have hcs : u₁ * u₂ + v₁ * v₂ ≤ 1 := by
        nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (v₁ - v₂)]
      dsimp only [a, b]
      have hid : (t * u₁ + (1 - t) * u₂) ^ 2 + (t * v₁ + (1 - t) * v₂) ^ 2 =
          t ^ 2 * (u₁ ^ 2 + v₁ ^ 2) + (1 - t) ^ 2 * (u₂ ^ 2 + v₂ ^ 2) +
            2 * t * (1 - t) * (u₁ * u₂ + v₁ * v₂) := by ring
      rw [hid, h1, h2]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hnorm_le
    refine ⟨(a / r, b / r), ?_, fun y hy ↦ ?_⟩
    · refine ⟨?_, div_nonneg ha hr_pos.le, div_nonneg hb hr_pos.le⟩
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hnorm_pos.le
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
    · dsimp only [f]
      have ha_le : a ≤ a / r := le_div_iff₀ hr_pos |>.mpr (by nlinarith)
      have hb_le : b ≤ b / r := le_div_iff₀ hr_pos |>.mpr (by nlinarith)
      have hy0 : 0 ≤ y := hy.1
      have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      dsimp only [a, b] at ha_le hb_le
      nlinarith
  have hconv : IsConvexLikeOn X Y f := by
    refine IsConvexLikeOn.of_convexOn fun p _ ↦ ⟨convex_Icc 0 1, ?_⟩
    intro y₁ _ y₂ _ a b _ _ hab
    simp only [smul_eq_mul, f]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiag : (1 / Real.sqrt 2, 1 / Real.sqrt 2) ∈ X := by
    refine ⟨?_, by positivity, by positivity⟩
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hX : X.Nonempty := ⟨_, hdiag⟩
  have hY : Y.Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbdd_above : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X) := by
    intro y hy
    refine ⟨2, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨huv, hu, hv⟩, rfl⟩
    dsimp only [f]
    have hu1 : u ≤ 1 := by nlinarith
    have hv1 : v ≤ 1 := by nlinarith
    nlinarith [hy.1, hy.2]
  have hlsc : ∀ x ∈ X, LowerSemicontinuousOn (f x) Y := fun x _ ↦
    (by dsimp only [f]; fun_prop : Continuous (f x)).continuousOn.lowerSemicontinuousOn
  have hval_diag : ∀ y : ℝ, f (1 / Real.sqrt 2, 1 / Real.sqrt 2) y = 1 / Real.sqrt 2 := by
    intro y; dsimp only [f]; ring
  have hsup_half : sSup ((fun x ↦ f x (1 / 2)) '' X) = 1 / Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hX.image _) ?_
      rintro _ ⟨⟨u, v⟩, ⟨huv, hu, hv⟩, rfl⟩
      dsimp only [f]
      have huv_le : u + v ≤ Real.sqrt 2 := by
        have hsq : (u + v) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - v)]
        exact Real.le_sqrt_of_sq_le hsq
      have hrew : u * (1 / 2) + v * (1 - 1 / 2) = (u + v) / 2 := by ring
      rw [hrew, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hsqrt2_pos]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · refine le_csSup (hbdd_above (1 / 2) ⟨by norm_num, by norm_num⟩)
        ⟨_, hdiag, hval_diag (1 / 2)⟩
  have houter_above := bddAbove_sInf_image_of_compact hY isCompact_Icc hbdd_above hlsc
  have hsup_inf : sSup ((fun x ↦ sInf ((fun y ↦ f x y) '' Y)) '' X) = 1 / Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hX.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      refine (csInf_le ((hlsc x hx).bddBelow_of_isCompact isCompact_Icc)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).trans ?_
      rw [← hsup_half]
      exact le_csSup (hbdd_above (1 / 2) ⟨by norm_num, by norm_num⟩) ⟨x, hx, rfl⟩
    · refine le_trans ?_ (le_csSup houter_above ⟨_, hdiag, rfl⟩)
      refine le_csInf (hY.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      rw [hval_diag y]
  have hinf_sup : sInf ((fun y ↦ sSup ((fun x ↦ f x y) '' X)) '' Y) = 1 / Real.sqrt 2 := by
    rw [← fan_minimax_sSup_sInf_eq hX hY isCompact_Icc hbdd_above hlsc hconc hconv, hsup_inf]
  exact ⟨hnot_conv, hconc, hconv, hsup_inf, hinf_sup⟩

/-- **Sharpness counterexample via Matching Pennies**: on `Fin 2 × Fin 2` with payoff
`GameTheory.matchingPenniesMatrix`, the quantifier-inverted pointwise inequality holds trivially
(as it does for every kernel), yet both `IsConvexLikeOn` and `IsConcaveLikeOn` fail, the strict
threshold quantifier swap fails at $c = 0$, and a strict minimax duality gap occurs:
$\sup_x \inf_y A(x, y) = -1 < 1 = \inf_y \sup_x A(x, y)$. -/
theorem matchingPennies_not_isConvexLikeOn_and_gap :
    let A := GameTheory.matchingPenniesMatrix
    (∀ y₁ ∈ (Set.univ : Set (Fin 2)), ∀ y₂ ∈ (Set.univ : Set (Fin 2)),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (Set.univ : Set (Fin 2)),
        ∃ y₃ ∈ (Set.univ : Set (Fin 2)),
          A x y₃ ≤ t * A x y₁ + (1 - t) * A x y₂) ∧
    ¬ IsConvexLikeOn Set.univ Set.univ A ∧
    ¬ IsConcaveLikeOn Set.univ Set.univ A ∧
    (∀ y ∈ (Set.univ : Set (Fin 2)), ∃ x ∈ (Set.univ : Set (Fin 2)), (0 : ℝ) < A x y) ∧
    (¬ ∃ x ∈ (Set.univ : Set (Fin 2)), ∀ y ∈ (Set.univ : Set (Fin 2)), (0 : ℝ) < A x y) ∧
    sSup ((fun x ↦ sInf ((fun y ↦ A x y) '' Set.univ)) '' Set.univ) = -1 ∧
    sInf ((fun y ↦ sSup ((fun x ↦ A x y) '' Set.univ)) '' Set.univ) = 1 ∧
    sSup ((fun x ↦ sInf ((fun y ↦ A x y) '' Set.univ)) '' Set.univ) <
      sInf ((fun y ↦ sSup ((fun x ↦ A x y) '' Set.univ)) '' Set.univ) := by
  intro A
  have hpointwise :
      ∀ y₁ ∈ (Set.univ : Set (Fin 2)), ∀ y₂ ∈ (Set.univ : Set (Fin 2)),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (Set.univ : Set (Fin 2)),
          ∃ y₃ ∈ (Set.univ : Set (Fin 2)), A x y₃ ≤ t * A x y₁ + (1 - t) * A x y₂ := by
    intro y₁ _ y₂ _ t ht x _
    rcases le_total (A x y₁) (A x y₂) with hle | hle
    · refine ⟨y₁, Set.mem_univ _, ?_⟩
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      nlinarith
    · refine ⟨y₂, Set.mem_univ _, ?_⟩
      nlinarith [ht.1]
  have hnot_conv : ¬ IsConvexLikeOn Set.univ Set.univ A := by
    intro hconv
    obtain ⟨y₃, _, hy₃⟩ :=
      hconv 0 (Set.mem_univ _) 1 (Set.mem_univ _) (1 / 2) ⟨by norm_num, by norm_num⟩
    fin_cases y₃
    · have h := hy₃ 1 (Set.mem_univ _)
      simp only [A, GameTheory.matchingPenniesMatrix_apply] at h
      norm_num at h
    · have h := hy₃ 0 (Set.mem_univ _)
      simp only [A, GameTheory.matchingPenniesMatrix_apply] at h
      norm_num at h
  have hnot_conc : ¬ IsConcaveLikeOn Set.univ Set.univ A := by
    intro hconc
    obtain ⟨x₃, _, hx₃⟩ :=
      hconc 0 (Set.mem_univ _) 1 (Set.mem_univ _) (1 / 2) ⟨by norm_num, by norm_num⟩
    fin_cases x₃
    · have h := hx₃ 0 (Set.mem_univ _)
      simp only [A, GameTheory.matchingPenniesMatrix_apply] at h
      norm_num at h
    · have h := hx₃ 1 (Set.mem_univ _)
      simp only [A, GameTheory.matchingPenniesMatrix_apply] at h
      norm_num at h
  have hstrict_ex :
      ∀ y ∈ (Set.univ : Set (Fin 2)), ∃ x ∈ (Set.univ : Set (Fin 2)), (0 : ℝ) < A x y := by
    intro y _
    fin_cases y
    · exact ⟨1, Set.mem_univ _, by simp [A, GameTheory.matchingPenniesMatrix_apply]⟩
    · exact ⟨0, Set.mem_univ _, by simp [A, GameTheory.matchingPenniesMatrix_apply]⟩
  have hstrict_not_unif :
      ¬ ∃ x ∈ (Set.univ : Set (Fin 2)), ∀ y ∈ (Set.univ : Set (Fin 2)), (0 : ℝ) < A x y := by
    rintro ⟨x, _, hx⟩
    have h := hx x (Set.mem_univ _)
    simp only [A, GameTheory.matchingPenniesMatrix_apply, ↓reduceIte] at h
    norm_num at h
  have hsymm : ∀ x y : Fin 2, A x y = A y x := fun x y ↦ by
    simp only [A, GameTheory.matchingPenniesMatrix_apply, eq_comm]
  have hsup_inf :
      sSup ((fun x ↦ sInf ((fun y ↦ A x y) '' Set.univ)) '' Set.univ) = -1 := by
    have h := GameTheory.maximinValue_univ_matchingPenniesMatrix
    rw [GameTheory.maximinValue_def] at h
    simpa only [A, hsymm] using h
  have hinf_sup :
      sInf ((fun y ↦ sSup ((fun x ↦ A x y) '' Set.univ)) '' Set.univ) = 1 := by
    have h := GameTheory.minimaxValue_univ_matchingPenniesMatrix
    rw [GameTheory.minimaxValue_def] at h
    simpa only [A, hsymm] using h
  have hgap :
      sSup ((fun x ↦ sInf ((fun y ↦ A x y) '' Set.univ)) '' Set.univ) <
        sInf ((fun y ↦ sSup ((fun x ↦ A x y) '' Set.univ)) '' Set.univ) := by
    rw [hsup_inf, hinf_sup]
    norm_num
  exact ⟨hpointwise, hnot_conv, hnot_conc, hstrict_ex, hstrict_not_unif,
    hsup_inf, hinf_sup, hgap⟩

end Witnesses

end Optimization
