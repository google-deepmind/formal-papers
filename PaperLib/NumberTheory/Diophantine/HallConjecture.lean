/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.BachetCurve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hall's Conjecture and Weak Hall's Conjecture for Bachet–Mordell Curves

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines the
canonical open-conjecture predicate `PaperLib.Int.WeakHallConjecture` for Marshall Hall's
conjecture (1971) in its weak form on the Bachet–Mordell integral point relation
`Int.IsBachetMordellPoint k x y` ($y^2 = x^3 + k$), and establishes its equivalent
multiplicative-constant formulation and boundary behavior.

## Main definitions

* `PaperLib.Int.WeakHallConjecture`: for every $\delta > 0$, there are only finitely many integer
  triples $(x, y, k)$ with $x \ge 1$, $y \ge 1$, $k \ne 0$, $y^2 = x^3 + k$, and
  $|k| < x^{1/2 - \delta}$.

## Main results

* `PaperLib.Int.weakHallConjecture_def`, `PaperLib.Int.weakHallConjecture_iff`: definitional
  unfolding and predicate characterization of `PaperLib.Int.WeakHallConjecture`.
* `PaperLib.Int.WeakHallConjecture.finite`, `PaperLib.Int.WeakHallConjecture.exists_pos_const`:
  direct projections from `PaperLib.Int.WeakHallConjecture` to finiteness of the exception set and
  multiplicative lower bounds $|k| \ge C(\delta) x^{1/2 - \delta}$.
* `PaperLib.Int.finite_bachetMordell_of_half_le`: unconditional boundary case $\delta \ge 1/2$
  (yielding empty solution sets, hence finiteness).
* `PaperLib.Int.weakHallConjecture_iff_Ioo`, `PaperLib.Int.WeakHallConjecture.of_Ioo`: restriction
  to $\delta \in (0, 1/2)$.
* `PaperLib.Int.weakHallConjecture_iff_exists_pos_const`,
  `PaperLib.Int.WeakHallConjecture.of_exists_pos_const`: equivalence with the constant-absorbed
  formulation asking, for every $\delta > 0$, for $C(\delta) > 0$ such that
  $|k| \ge C(\delta)\,x^{1/2 - \delta}$ for all solutions $(x, y, k)$ with $x, y \ge 1$ and
  $k \ne 0$.

## References

* M. Hall Jr., *The Diophantine equation $x^3 - y^2 = k$*, in *Computers in Number Theory*,
  Academic Press, 1971.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics,
  vol. 106, Springer, 2009, DOI `10.1007/978-0-387-09494-6`.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics, vol. 151, Springer, 1994, DOI `10.1007/978-1-4612-0851-8`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  DOI `10.1007/978-0-387-26677-0`.
* N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, Cambridge University Press,
  1998, DOI `10.1017/cbo9781107359994`.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  DOI `10.1017/cbo9780511542879`.
* R. Laniewski, K. Müller, *Weak Hall's conjecture, approximation gains, and continued
  fractions*, arXiv:2609.35252 (2026) (source licensed under CC0 1.0).

## Tags

Hall's conjecture, Bachet–Mordell curve, elliptic curves, Diophantine equations
-/

public section

namespace PaperLib.Int

open _root_.Int (IsBachetMordellPoint isBachetMordellPoint_iff)

/-! ### Weak Hall's conjecture -/

/-- **Weak Hall's conjecture** (Hall, 1971): for every $\delta > 0$, there are only finitely many
integer triples $(x, y, k) \in \mathbb{Z}^3$ with $x \ge 1$, $y \ge 1$, $k \ne 0$,
`Int.IsBachetMordellPoint k x y` ($y^2 = x^3 + k$), and $(|k| : \mathbb{R}) < x^{1/2 - \delta}$.

This open conjecture is recorded strictly as a `Prop` hypothesis following the `RiemannHypothesis`
pattern; it is neither proved nor asserted as an axiom. -/
@[expose] def WeakHallConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
      ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite

/-- Definitional unfolding of `PaperLib.Int.WeakHallConjecture`. -/
theorem weakHallConjecture_def :
    WeakHallConjecture =
      (∀ δ : ℝ, 0 < δ →
        {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
          IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
          ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite) := rfl

/-- Predicate characterization of `PaperLib.Int.WeakHallConjecture`. -/
theorem weakHallConjecture_iff :
    WeakHallConjecture ↔
      ∀ δ : ℝ, 0 < δ →
        {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
          IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
          ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := Iff.rfl

/-- Projection of `PaperLib.Int.WeakHallConjecture` to finiteness of the exception set for any
given $\delta > 0$. -/
theorem WeakHallConjecture.finite (h : WeakHallConjecture) {δ : ℝ} (hδ : 0 < δ) :
    {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
      ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite :=
  h δ hδ

/-- Unconditional boundary case: when $\delta \ge 1/2$, no integer triple $(x, y, k)$ with
$x \ge 1$ and $k \ne 0$ satisfies $|k| < x^{1/2 - \delta}$, because $|k| \ge 1$ while
$x^{1/2 - \delta} \le 1$. -/
theorem finite_bachetMordell_of_half_le {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ) :
    {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
      ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := by
  refine Set.Finite.subset Set.finite_empty ?_
  intro p ⟨hx, _, hk, _, hlt⟩
  have hx1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx
  have hpow : (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hk1 : (1 : ℝ) ≤ ((|p.2.2| : ℤ) : ℝ) := by
    exact_mod_cast _root_.Int.one_le_abs hk
  linarith

/-- Restriction to the open interval $(0, 1/2)$ is equivalent to `PaperLib.Int.WeakHallConjecture`,
since for $\delta \ge 1/2$ the exception set is empty. -/
theorem weakHallConjecture_iff_Ioo :
    WeakHallConjecture ↔
      ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
          IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
          ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := by
  rw [weakHallConjecture_iff]
  refine ⟨fun H δ hδ ↦ H δ hδ.1, fun H δ hδ ↦ ?_⟩
  rcases lt_or_ge δ (1 / 2 : ℝ) with hlt | hge
  · exact H δ ⟨hδ, hlt⟩
  · exact finite_bachetMordell_of_half_le hge

/-- Introduction principle for `PaperLib.Int.WeakHallConjecture` from finiteness on
$\delta \in (0, 1/2)$. -/
theorem WeakHallConjecture.of_Ioo
    (h : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
        IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
        ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite) :
    WeakHallConjecture :=
  weakHallConjecture_iff_Ioo.mpr h

private lemma finite_bachetMordell_bounded_x (B : ℝ) (e : ℝ) :
    {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧ (p.1 : ℝ) ≤ B ∧
      ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ e}.Finite := by
  set Bx : ℤ := ⌈max B 1⌉
  set Bk : ℤ := ⌈(max B 1) ^ e⌉ + 1
  set By : ℤ := ⌈Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ))⌉ + 1
  refine (((Set.finite_Icc (1 : ℤ) Bx).prod
    ((Set.finite_Icc (1 : ℤ) By).prod (Set.finite_Icc (-Bk) Bk)))).subset ?_
  rintro ⟨x, y, k⟩ ⟨hx, hy, hk, heq, hxB, hlt⟩
  dsimp only at hx hy hk heq hxB hlt
  have hx_real_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx_le_max : (x : ℝ) ≤ max B 1 := hxB.trans (le_max_left B 1)
  have hx_le_Bx : x ≤ Bx := by
    exact_mod_cast hx_le_max.trans (_root_.Int.le_ceil _)
  have hk_real_lt : ((|k| : ℤ) : ℝ) < (Bk : ℝ) := by
    rcases le_or_gt 0 e with he0 | he0
    · have hpow : (x : ℝ) ^ e ≤ (max B 1) ^ e :=
        Real.rpow_le_rpow hx_real_pos.le hx_le_max he0
      have hceil : (max B 1) ^ e ≤ ⌈(max B 1) ^ e⌉ := _root_.Int.le_ceil _
      have hBk : ((⌈(max B 1) ^ e⌉ : ℤ) : ℝ) < (Bk : ℝ) := by
        simp only [Bk, _root_.Int.cast_add, _root_.Int.cast_one]
        linarith
      linarith
    · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hpow1 : (x : ℝ) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 he0.le
      have hk1 : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast _root_.Int.one_le_abs hk
      linarith
  have hk_abs_le : |k| ≤ Bk := by
    have : ((|k| : ℤ) : ℝ) < (Bk : ℝ) := hk_real_lt
    exact le_of_lt (by exact_mod_cast this)
  have hk_bounds : -Bk ≤ k ∧ k ≤ Bk := abs_le.1 hk_abs_le
  have hy_sq_le : (y : ℝ) ^ 2 ≤ (Bx : ℝ) ^ 3 + (Bk : ℝ) := by
    have heq' : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + (k : ℝ) := by
      exact_mod_cast isBachetMordellPoint_iff.1 heq
    have hx3 : (x : ℝ) ^ 3 ≤ (Bx : ℝ) ^ 3 := by
      have hxx : (0 : ℝ) ≤ (x : ℝ) := hx_real_pos.le
      have hxBx : (x : ℝ) ≤ (Bx : ℝ) := by exact_mod_cast hx_le_Bx
      exact pow_le_pow_left₀ hxx hxBx 3
    have hk_le : (k : ℝ) ≤ (Bk : ℝ) := by exact_mod_cast hk_bounds.2
    linarith
  have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ)) := by
    exact Real.le_sqrt_of_sq_le hy_sq_le
  have hy_le_By : y ≤ By := by
    have hceil : Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ)) ≤ ⌈Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ))⌉ :=
      _root_.Int.le_ceil _
    have hBy : ((⌈Real.sqrt ((Bx : ℝ) ^ 3 + (Bk : ℝ))⌉ : ℤ) : ℝ) ≤ (By : ℝ) := by
      simp only [By, _root_.Int.cast_add, _root_.Int.cast_one]
      linarith
    exact_mod_cast hy_le_sqrt.trans (hceil.trans hBy)
  exact ⟨⟨hx, hx_le_Bx⟩, ⟨hy, hy_le_By⟩, hk_bounds⟩

/-- **Equivalence with the multiplicative-constant form of weak Hall's conjecture**:
`PaperLib.Int.WeakHallConjecture` holds if and only if for every $\delta > 0$ there exists $C > 0$
such that every triple $(x, y, k)$ with $x, y \ge 1$, $k \ne 0$, and $y^2 = x^3 + k$ satisfies
$|k| \ge C x^{1/2 - \delta}$. -/
theorem weakHallConjecture_iff_exists_pos_const :
    WeakHallConjecture ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ x y k : ℤ, 1 ≤ x → 1 ≤ y → k ≠ 0 → IsBachetMordellPoint k x y →
          C * (x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ ((|k| : ℤ) : ℝ) := by
  rw [weakHallConjecture_iff]
  refine ⟨fun H δ hδ ↦ ?_, fun H δ hδ ↦ ?_⟩
  -- Step 1: Finiteness of the exception set yields a positive constant `C(δ)`.
  · set E := {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
      ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)}
    have hE : E.Finite := H δ hδ
    let f : ℤ × ℤ × ℤ → ℝ := fun p ↦ ((|p.2.2| : ℤ) : ℝ) / (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)
    rcases Set.eq_empty_or_nonempty E with hEmpty | hNe
    · refine ⟨1, zero_lt_one, fun x y k hx hy hk heq ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : (x, y, k) ∈ E := ⟨hx, hy, hk, heq, by simpa only [one_mul] using hlt⟩
      rw [hEmpty] at hmem
      exact hmem
    · obtain ⟨p₀, hp₀E, hp₀Min⟩ := Set.exists_min_image E f hE hNe
      rcases hp₀E with ⟨hp₀x1, _, hp₀k_ne, _, _⟩
      have hc_pos : 0 < min (f p₀) 1 := by
        refine lt_min ?_ zero_lt_one
        have hp₀x : (0 : ℝ) < (p₀.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₀.1)
        have hp₀k : (0 : ℝ) < ((|p₀.2.2| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hp₀k_ne
        exact div_pos hp₀k (Real.rpow_pos_of_pos hp₀x _)
      refine ⟨min (f p₀) 1, hc_pos, fun x y k hx hy hk heq ↦ ?_⟩
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hrp_pos : 0 < (x : ℝ) ^ ((1 / 2 : ℝ) - δ) := Real.rpow_pos_of_pos hx_pos _
      by_cases hmem : (x, y, k) ∈ E
      · have hle : f p₀ ≤ f (x, y, k) := hp₀Min (x, y, k) hmem
        have hmin_le : min (f p₀) 1 ≤ f (x, y, k) := (min_le_left _ _).trans hle
        exact (le_div_iff₀ hrp_pos).1 hmin_le
      · have hge : (x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ ((|k| : ℤ) : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hmem ⟨hx, hy, hk, heq, hlt⟩
        have hmin1 : min (f p₀) 1 ≤ 1 := min_le_right _ _
        calc min (f p₀) 1 * (x : ℝ) ^ ((1 / 2 : ℝ) - δ)
            ≤ 1 * (x : ℝ) ^ ((1 / 2 : ℝ) - δ) :=
              mul_le_mul_of_nonneg_right hmin1 hrp_pos.le
          _ = (x : ℝ) ^ ((1 / 2 : ℝ) - δ) := one_mul _
          _ ≤ ((|k| : ℤ) : ℝ) := hge
  -- Step 2: A positive-constant lower bound at exponent `1/2 - δ/2` bounds `x` in `E_δ`.
  · obtain ⟨C, hCpos, hC⟩ := H (δ / 2) (half_pos hδ)
    let B : ℝ := max 1 ((1 / C) ^ (2 / δ))
    refine (finite_bachetMordell_bounded_x B ((1 / 2 : ℝ) - δ)).subset ?_
    rintro ⟨x, y, k⟩ ⟨hx, hy, hk, heq, hlt⟩
    dsimp only at hx hy hk heq hlt
    refine ⟨hx, hy, hk, heq, ?_, hlt⟩
    by_contra hxB
    push Not at hxB
    have hCbd := hC x y k hx hy hk heq
    have hx_gt : (1 / C) ^ (2 / δ) < (x : ℝ) := (le_max_right 1 _).trans_lt hxB
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hpow_gt : 1 / C ≤ (x : ℝ) ^ (δ / 2) := by
      rcases le_or_gt (1 / C) 0 with hle0 | hgt0
      · exact hle0.trans (Real.rpow_nonneg hx_pos.le _)
      · have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hgt0.le _) hx_gt (half_pos hδ)
        rw [← Real.rpow_mul hgt0.le] at hinv
        have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp
        rw [hmul, Real.rpow_one] at hinv
        exact hinv.le
    have hCmul : 1 ≤ C * (x : ℝ) ^ (δ / 2) := by
      have := mul_le_mul_of_nonneg_left hpow_gt hCpos.le
      rwa [mul_one_div_cancel hCpos.ne'] at this
    have hxp : (x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ C * (x : ℝ) ^ ((1 / 2 : ℝ) - δ / 2) := by
      have hdecomp : (x : ℝ) ^ ((1 / 2 : ℝ) - δ / 2) =
          (x : ℝ) ^ (δ / 2) * (x : ℝ) ^ ((1 / 2 : ℝ) - δ) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        ring
      rw [hdecomp, ← mul_assoc]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) hCmul
    linarith

/-- Projection of `PaperLib.Int.WeakHallConjecture` to its multiplicative-constant lower bound for
any $\delta > 0$. -/
theorem WeakHallConjecture.exists_pos_const (h : WeakHallConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x y k : ℤ, 1 ≤ x → 1 ≤ y → k ≠ 0 → IsBachetMordellPoint k x y →
        C * (x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ ((|k| : ℤ) : ℝ) :=
  weakHallConjecture_iff_exists_pos_const.mp h δ hδ

/-- Introduction principle for `PaperLib.Int.WeakHallConjecture` from multiplicative-constant lower
bounds for all $\delta > 0$. -/
theorem WeakHallConjecture.of_exists_pos_const
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ x y k : ℤ, 1 ≤ x → 1 ≤ y → k ≠ 0 → IsBachetMordellPoint k x y →
        C * (x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ ((|k| : ℤ) : ℝ)) :
    WeakHallConjecture :=
  weakHallConjecture_iff_exists_pos_const.mpr h

/-! ### Private non-vacuity and hypothesis-sharpness checks -/

private theorem bachetMordell_zero_k_infinite_witness :
    {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 = 0 ∧
      IsBachetMordellPoint p.2.2 p.1 p.2.1}.Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦
      (((n + 1 : ℤ) ^ 2), ((n + 1 : ℤ) ^ 3), (0 : ℤ))) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    have hab : (a : ℤ) + 1 = (b : ℤ) + 1 := by
      nlinarith [show (0 : ℤ) ≤ a + 1 by omega, show (0 : ℤ) ≤ b + 1 by omega]
    omega
  refine (Set.infinite_univ.image hinj.injOn).mono ?_
  rintro p ⟨n, -, rfl⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · nlinarith [show (1 : ℤ) ≤ n + 1 by omega]
  · have h1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    exact one_le_pow₀ h1
  · rw [isBachetMordellPoint_iff]
    ring

private theorem bachetMordell_neg_pow_three_add_one_witness (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ (n : ℤ) ∧ 1 ≤ (1 : ℤ) ∧ (1 - (n : ℤ) ^ 3) ≠ 0 ∧
      IsBachetMordellPoint (1 - (n : ℤ) ^ 3) (n : ℤ) 1 := by
  refine ⟨by exact_mod_cast (by omega : 1 ≤ n), le_rfl, ?_, ?_⟩
  · have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hn3 : (8 : ℤ) ≤ (n : ℤ) ^ 3 := by
      have : (2 : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 := pow_le_pow_left₀ (by decide) hn2 3
      linarith
    omega
  · rw [isBachetMordellPoint_iff]
    ring

end PaperLib.Int

end
