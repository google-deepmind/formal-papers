module

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
import Mathlib.Analysis.Matrix.Order

/-!
# Degree-Bounded Half-Line Sums of Squares and Hankel SDPs

This module develops the degree-bounded Lukács weighted sum-of-squares representation on closed
half-lines $[a, \infty) \subset \mathbb{R}$ and its Hankel-trace semidefinite programming (SDP)
characterization:

1. **Degree-bounded half-line SOS cone (`halfLineSOSCone`)**:
   - for $d = 0$, nonnegative constants `IsUniBoundedSOS 0`;
   - for $d \ge 1$, polynomials $s_1 + (X - a) s_2$ with
     `IsUniBoundedSOS (d / 2) s₁` and `IsUniBoundedSOS ((d - 1) / 2) s₂`;
   together with convex cone closure properties, half-line nonnegativity, degree bounds,
   unconditional degree monotonicity, and translation equivalence under $X \mapsto X + a$.
2. **Degree-bounded Lukács theorem on $[a, \infty)$ (`mem_halfLineSOSCone_iff`)**: a polynomial
   $p \in \mathbb{R}[X]$ belongs to `halfLineSOSCone a d` if and only if $\deg p \le d$ and
   $p(z) \ge 0$ for all $z \ge a$, yielding four-squares representations, cone multiplicativity,
   and an unbounded weighted sum-of-squares representation on $[a, \infty)$.
3. **Univariate Hankel selectors and Gram-matrix PSD characterization**: the univariate Gram map
   `uniGramPoly Y`, the Hankel selector matrices `hankelSelector n m`, exact trace duality
   `(uniGramPoly Y).coeff m = (Y * hankelSelector n m).trace`, the SDP equivalence
   `isUniBoundedSOS_iff_exists_posSemidef`, and the Hankel-trace semidefinite program
   `mem_halfLineSOSCone_zero_iff_exists_posSemidef` for `halfLineSOSCone 0 d`.
4. **Nontrivial positive, negative, and sharpness witnesses**: explicit membership and
   non-membership witnesses demonstrating both non-vacuity and sharpness of the half-line domain
   and degree constraints.

## Main declarations

- `Optimization.SumOfSquares.halfLineSOSCone`,
  `Optimization.SumOfSquares.halfLineSOSCone_def`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_zero_iff`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_of_pos`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_succ_iff`,
  `Optimization.SumOfSquares.zero_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.one_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.add_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.smul_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.convex_halfLineSOSCone`,
  `Optimization.SumOfSquares.eval_nonneg_of_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.natDegree_le_of_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.halfLineSOSCone_mono`.
- `Optimization.SumOfSquares.mem_halfLineSOSCone_iff`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_tfae`,
  `Optimization.SumOfSquares.exists_four_sq_halfLine_iff`,
  `Optimization.SumOfSquares.exists_even_four_sq_halfLine_iff`,
  `Optimization.SumOfSquares.exists_odd_four_sq_halfLine_iff`,
  `Optimization.SumOfSquares.mul_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.exists_stieltjes_decomp_Ici_iff`.
- `Optimization.SumOfSquares.uniGramPoly`,
  `Optimization.SumOfSquares.uniGramPoly_def`,
  `Optimization.SumOfSquares.uniGramPoly_zero`,
  `Optimization.SumOfSquares.uniGramPoly_add`,
  `Optimization.SumOfSquares.uniGramPoly_smul`,
  `Optimization.SumOfSquares.uniGramPoly_transpose`,
  `Optimization.SumOfSquares.eval_uniGramPoly`,
  `Optimization.SumOfSquares.uniGramPoly_natDegree_le`,
  `Optimization.SumOfSquares.uniGramPoly_vecMulVec`,
  `Optimization.SumOfSquares.hankelSelector`,
  `Optimization.SumOfSquares.hankelSelector_def`,
  `Optimization.SumOfSquares.hankelSelector_apply`,
  `Optimization.SumOfSquares.hankelSelector_isSymm`,
  `Optimization.SumOfSquares.hankelSelector_eq_zero_of_lt`,
  `Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul`,
  `Optimization.SumOfSquares.isUniBoundedSOS_iff_exists_posSemidef`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_iff_exists_uniGramPoly_posSemidef`,
  `Optimization.SumOfSquares.mem_halfLineSOSCone_zero_iff_exists_posSemidef`.
- `Optimization.SumOfSquares.X_sub_C_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.neg_one_not_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.X_sq_sub_one_not_mem_halfLineSOSCone`,
  `Optimization.SumOfSquares.X_sq_not_mem_halfLineSOSCone_one`.

## Source correspondence

- Classical half-line sum-of-squares and Gram-matrix SDP theory: F. Lukács, *Über die Darstellung
  nicht-negativer Polynome durch Quadrate*, Math. Z. 2 (1918), 295–305; M. Marshall, *Positive
  Polynomials and Sums of Squares*, AMS, 2008.

## References

* Zichang He, Zheng Zhang, *PoBO: A Polynomial Bounding Method for Chance-Constrained
  Yield-Aware Optimization of Photonic ICs*, arXiv:2107.12593 (2021) (source licensed under CC
  BY 4.0).
-/

namespace Optimization.SumOfSquares

@[expose] public section

open Polynomial
open scoped Matrix

section HalfLineSOSCone

/-- The degree-$d$ half-line sum-of-squares cone on $[a, \infty) \subseteq \mathbb{R}$.

- For $d = 0$, it consists of degree-$0$ sums of squares (`IsUniBoundedSOS 0`).
- For $d \ge 1$, it consists of polynomials $s_1 + (X - a) s_2$ with
  `IsUniBoundedSOS (d / 2) s₁` and `IsUniBoundedSOS ((d - 1) / 2) s₂`. -/
def halfLineSOSCone (a : ℝ) (d : ℕ) : Set ℝ[X] :=
  if d = 0 then
    {p : ℝ[X] | IsUniBoundedSOS 0 p}
  else
    {p : ℝ[X] | ∃ s₁ s₂ : ℝ[X],
      IsUniBoundedSOS (d / 2) s₁ ∧ IsUniBoundedSOS ((d - 1) / 2) s₂ ∧
        p = s₁ + (X - C a) * s₂}

/-- Definitional unfolding of `halfLineSOSCone`. -/
lemma halfLineSOSCone_def (a : ℝ) (d : ℕ) : halfLineSOSCone a d =
    if d = 0 then
      {p : ℝ[X] | IsUniBoundedSOS 0 p}
    else
      {p : ℝ[X] | ∃ s₁ s₂ : ℝ[X],
        IsUniBoundedSOS (d / 2) s₁ ∧ IsUniBoundedSOS ((d - 1) / 2) s₂ ∧
          p = s₁ + (X - C a) * s₂} :=
  rfl

/-- Membership in `halfLineSOSCone a 0` is equivalent to `IsUniBoundedSOS 0 p`. -/
@[simp]
theorem mem_halfLineSOSCone_zero_iff (a : ℝ) (p : ℝ[X]) :
    p ∈ halfLineSOSCone a 0 ↔ IsUniBoundedSOS 0 p := by
  simp [halfLineSOSCone_def]

/-- For $d > 0$, membership in `halfLineSOSCone a d` is equivalent to a degree-bounded weighted
sum-of-squares representation $s_1 + (X - a) s_2$. -/
@[simp]
theorem mem_halfLineSOSCone_of_pos (a : ℝ) {d : ℕ} (hd : 0 < d) (p : ℝ[X]) :
    p ∈ halfLineSOSCone a d ↔
      ∃ s₁ s₂ : ℝ[X], IsUniBoundedSOS (d / 2) s₁ ∧ IsUniBoundedSOS ((d - 1) / 2) s₂ ∧
        p = s₁ + (X - C a) * s₂ := by
  simp [halfLineSOSCone_def, hd.ne']

/-- Membership in `halfLineSOSCone a (d + 1)` is equivalent to a degree-bounded weighted
sum-of-squares representation $s_1 + (X - a) s_2$. -/
theorem mem_halfLineSOSCone_succ_iff (a : ℝ) (d : ℕ) (p : ℝ[X]) :
    p ∈ halfLineSOSCone a (d + 1) ↔
      ∃ s₁ s₂ : ℝ[X], IsUniBoundedSOS ((d + 1) / 2) s₁ ∧ IsUniBoundedSOS (d / 2) s₂ ∧
        p = s₁ + (X - C a) * s₂ := by
  simp

/-- The zero polynomial belongs to `halfLineSOSCone a d` for all $a \in \mathbb{R}$ and
$d \in \mathbb{N}$. -/
@[simp]
theorem zero_mem_halfLineSOSCone (a : ℝ) (d : ℕ) : (0 : ℝ[X]) ∈ halfLineSOSCone a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [mem_halfLineSOSCone_of_pos a hd]
    exact ⟨0, 0, .zero _, .zero _, by ring⟩

/-- The constant polynomial $1$ belongs to `halfLineSOSCone a d` for all $a \in \mathbb{R}$ and
$d \in \mathbb{N}$. -/
@[simp]
theorem one_mem_halfLineSOSCone (a : ℝ) (d : ℕ) : (1 : ℝ[X]) ∈ halfLineSOSCone a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [mem_halfLineSOSCone_of_pos a hd]
    exact ⟨1, 0, .one _, .zero _, by ring⟩

/-- Every nonnegative constant polynomial $C(c)$ ($c \ge 0$) belongs to `halfLineSOSCone a d`. -/
theorem const_mem_halfLineSOSCone_of_nonneg (a : ℝ) (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    C c ∈ halfLineSOSCone a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using IsUniBoundedSOS.const_of_nonneg 0 hc
  · rw [mem_halfLineSOSCone_of_pos a hd]
    exact ⟨C c, 0, .const_of_nonneg _ hc, .zero _, by ring⟩

/-- `halfLineSOSCone a d` is closed under polynomial addition. -/
theorem add_mem_halfLineSOSCone {a : ℝ} {d : ℕ} {p q : ℝ[X]}
    (hp : p ∈ halfLineSOSCone a d) (hq : q ∈ halfLineSOSCone a d) :
    p + q ∈ halfLineSOSCone a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (mem_halfLineSOSCone_zero_iff a _).mpr
      (((mem_halfLineSOSCone_zero_iff a p).mp hp).add
        ((mem_halfLineSOSCone_zero_iff a q).mp hq))
  · rcases (mem_halfLineSOSCone_of_pos a hd p).mp hp with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    rcases (mem_halfLineSOSCone_of_pos a hd q).mp hq with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    rw [mem_halfLineSOSCone_of_pos a hd]
    exact ⟨s₁ + t₁, s₂ + t₂, hs₁.add ht₁, hs₂.add ht₂, by ring⟩

/-- `halfLineSOSCone a d` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_halfLineSOSCone {a : ℝ} {d : ℕ} {c : ℝ} {p : ℝ[X]}
    (hc : 0 ≤ c) (hp : p ∈ halfLineSOSCone a d) : c • p ∈ halfLineSOSCone a d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (mem_halfLineSOSCone_zero_iff a _).mpr
      (((mem_halfLineSOSCone_zero_iff a p).mp hp).smul_of_nonneg hc)
  · rcases (mem_halfLineSOSCone_of_pos a hd p).mp hp with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    rw [mem_halfLineSOSCone_of_pos a hd]
    exact ⟨c • s₁, c • s₂, hs₁.smul_of_nonneg hc, hs₂.smul_of_nonneg hc, by
      simp only [smul_eq_C_mul]; ring⟩

/-- `halfLineSOSCone a d` is a convex subset of $\mathbb{R}[X]$. -/
theorem convex_halfLineSOSCone (a : ℝ) (d : ℕ) : Convex ℝ (halfLineSOSCone a d) :=
  fun _ hp _ hq _ _ ha hb _ ↦
    add_mem_halfLineSOSCone (smul_mem_halfLineSOSCone ha hp) (smul_mem_halfLineSOSCone hb hq)

/-- Every polynomial in `halfLineSOSCone a d` is nonnegative on $[a, \infty)$. -/
theorem eval_nonneg_of_mem_halfLineSOSCone {a : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ halfLineSOSCone a d) {z : ℝ} (hz : a ≤ z) : 0 ≤ p.eval z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (mem_halfLineSOSCone_zero_iff a p).mp hp |>.eval_nonneg z
  · rcases (mem_halfLineSOSCone_of_pos a hd p).mp hp with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₁.eval_nonneg z) (mul_nonneg (sub_nonneg.mpr hz) (hs₂.eval_nonneg z))

/-- Every polynomial in `halfLineSOSCone a d` has degree at most $d$. -/
theorem natDegree_le_of_mem_halfLineSOSCone {a : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ halfLineSOSCone a d) : p.natDegree ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using (mem_halfLineSOSCone_zero_iff a p).mp hp |>.natDegree_le
  · rcases (mem_halfLineSOSCone_of_pos a hd p).mp hp with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    refine (natDegree_add_le _ _).trans (max_le (hs₁.natDegree_le.trans (by omega)) ?_)
    have hmul := natDegree_mul_le (p := X - C a) (q := s₂)
    have hlin : (X - C a).natDegree = 1 := natDegree_X_sub_C a
    have hs₂_deg := hs₂.natDegree_le
    omega

/-- The half-line SOS cones are monotonically nested in the degree bound $d$ for every
$a \in \mathbb{R}$: `halfLineSOSCone a d₁ ⊆ halfLineSOSCone a d₂` whenever $d_1 \le d_2$. -/
theorem halfLineSOSCone_mono (a : ℝ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    halfLineSOSCone a d₁ ⊆ halfLineSOSCone a d₂ := by
  intro p hp
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · have hp0 : IsUniBoundedSOS 0 p := (mem_halfLineSOSCone_zero_iff a p).mp hp
    rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
    · exact hp
    · rw [mem_halfLineSOSCone_of_pos a hd₂]
      exact ⟨p, 0, hp0.mono (Nat.zero_le _), .zero _, by ring⟩
  · have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd
    rcases (mem_halfLineSOSCone_of_pos a hd₁ p).mp hp with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    rw [mem_halfLineSOSCone_of_pos a hd₂]
    exact ⟨s₁, s₂, hs₁.mono (Nat.div_le_div_right hd),
      hs₂.mono (Nat.div_le_div_right (Nat.sub_le_sub_right hd 1)), rfl⟩

/-- Degree-bounded univariate sums of squares are invariant under affine translation
$X \mapsto X + C(a)$. -/
theorem isUniBoundedSOS_comp_X_add_C {k : ℕ} {s : ℝ[X]} (a : ℝ) (hs : IsUniBoundedSOS k s) :
    IsUniBoundedSOS k (s.comp (X + C a)) := by
  refine isUniBoundedSOS_iff_eval_nonneg.mpr ⟨?_, fun x ↦ ?_⟩
  · have hdeg := natDegree_comp_le (p := s) (q := X + C a)
    have hlin : (X + C a).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp
    have hsdeg := hs.natDegree_le
    nlinarith
  · rw [eval_comp, eval_add, eval_X, eval_C]
    exact hs.eval_nonneg (x + a)

/-- Translation invariance of `halfLineSOSCone`: $p(X + a) \in \mathrm{halfLineSOSCone}\,0\,d$
if and only if $p \in \mathrm{halfLineSOSCone}\,a\,d$. -/
theorem comp_X_add_C_mem_halfLineSOSCone_zero_iff (a : ℝ) (d : ℕ) (p : ℝ[X]) :
    p.comp (X + C a) ∈ halfLineSOSCone 0 d ↔ p ∈ halfLineSOSCone a d := by
  have hcomp_add : (X - C a).comp (X + C a) = X - C 0 := by
    simp only [sub_comp, X_comp, C_comp, map_zero, sub_zero]
    ring
  have hcomp_sub : (X - C 0 : ℝ[X]).comp (X - C a) = X - C a := by
    simp only [map_zero, sub_zero, X_comp]
  have hcancel_sub : (p.comp (X + C a)).comp (X - C a) = p := by
    rw [comp_assoc, add_comp, X_comp, C_comp]
    simp [sub_add_cancel]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [mem_halfLineSOSCone_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ isUniBoundedSOS_comp_X_add_C a h⟩
    have h0 := isUniBoundedSOS_comp_X_add_C (-a) h
    rwa [map_neg, ← sub_eq_add_neg, hcancel_sub] at h0
  · simp only [mem_halfLineSOSCone_of_pos _ hd]
    constructor
    · rintro ⟨t₁, t₂, ht₁, ht₂, hEq⟩
      refine ⟨t₁.comp (X - C a), t₂.comp (X - C a), ?_, ?_, ?_⟩
      · simpa [sub_eq_add_neg, ← map_neg] using isUniBoundedSOS_comp_X_add_C (-a) ht₁
      · simpa [sub_eq_add_neg, ← map_neg] using isUniBoundedSOS_comp_X_add_C (-a) ht₂
      · have h2 := congrArg (fun r : ℝ[X] ↦ r.comp (X - C a)) hEq
        simpa [hcancel_sub, add_comp, mul_comp, hcomp_sub] using h2
    · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
      exact ⟨s₁.comp (X + C a), s₂.comp (X + C a), isUniBoundedSOS_comp_X_add_C a hs₁,
        isUniBoundedSOS_comp_X_add_C a hs₂, by
          simp only [add_comp, mul_comp, hcomp_add]⟩

end HalfLineSOSCone

section HalfLineLukacs

private lemma natDegree_sq_add_sq_aux (u v : ℝ[X]) :
    (u ^ 2 + v ^ 2).natDegree = 2 * max u.natDegree v.natDegree := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hdu : (u ^ 2).natDegree = 2 * u.natDegree := by simp
  have hdv : (v ^ 2).natDegree = 2 * v.natDegree := by simp
  rcases lt_trichotomy u.natDegree v.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le,
      natDegree_add_eq_right_of_natDegree_lt (by omega : (u ^ 2).natDegree < (v ^ 2).natDegree),
      hdv]
  · rw [heq, max_self]
    have hduv : (u ^ 2).natDegree = (v ^ 2).natDegree := by omega
    refine le_antisymm ((natDegree_add_le _ _).trans (by rw [hdu, hdv, heq]; simp)) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, ← hdv, ← hduv, coeff_natDegree, hduv, coeff_natDegree,
      leadingCoeff_pow, leadingCoeff_pow]
    have hpos : 0 < u.leadingCoeff ^ 2 + v.leadingCoeff ^ 2 :=
      add_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu))
        (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hv))
    exact hpos.ne'
  · rw [max_eq_left hgt.le,
      natDegree_add_eq_left_of_natDegree_lt (by omega : (v ^ 2).natDegree < (u ^ 2).natDegree),
      hdu]

private lemma even_natDegree_of_forall_eval_nonneg {s : ℝ[X]} (hs : ∀ x : ℝ, 0 ≤ s.eval x) :
    Even s.natDegree := by
  have hs_sos : IsUniBoundedSOS s.natDegree s :=
    isUniBoundedSOS_iff_eval_nonneg.mpr ⟨by omega, hs⟩
  obtain ⟨u, v, _, _, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs_sos
  rw [natDegree_sq_add_sq_aux]
  exact ⟨max u.natDegree v.natDegree, by ring⟩

private lemma exists_nonneg_decomp_of_isStieltjesSOS {p : ℝ[X]} (hp : IsStieltjesSOS p) :
    ∃ s₁ s₂ : ℝ[X], (∀ x : ℝ, 0 ≤ s₁.eval x) ∧ (∀ x : ℝ, 0 ≤ s₂.eval x) ∧ p = s₁ + X * s₂ := by
  induction hp with
  | sq A =>
    exact ⟨A ^ 2, 0, fun x ↦ by rw [eval_pow]; exact sq_nonneg _, fun _ ↦ by simp, by ring⟩
  | mul_X_sq B =>
    exact ⟨0, B ^ 2, fun _ ↦ by simp, fun x ↦ by rw [eval_pow]; exact sq_nonneg _, by ring⟩
  | add _ _ ihP ihQ =>
    rcases ihP with ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    rcases ihQ with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    exact ⟨s₁ + t₁, s₂ + t₂, fun x ↦ by rw [eval_add]; exact add_nonneg (hs₁ x) (ht₁ x),
      fun x ↦ by rw [eval_add]; exact add_nonneg (hs₂ x) (ht₂ x), by ring⟩

private lemma mem_halfLineSOSCone_zero_of_eval_nonneg {d : ℕ} {p : ℝ[X]}
    (hd : p.natDegree ≤ d) (hp : ∀ u ≥ (0 : ℝ), 0 ≤ p.eval u) :
    p ∈ halfLineSOSCone 0 d := by
  obtain ⟨s₁, s₂, hs₁, hs₂, rfl⟩ :=
    exists_nonneg_decomp_of_isStieltjesSOS (isStieltjesSOS_of_eval_nonneg_Ici hp)
  have hmax_deg : (s₁ + X * s₂).natDegree = max s₁.natDegree (X * s₂).natDegree := by
    by_cases hs₁0 : s₁ = 0
    · simp [hs₁0]
    by_cases hs₂0 : s₂ = 0
    · simp [hs₂0]
    have hev₁ : Even s₁.natDegree := even_natDegree_of_forall_eval_nonneg hs₁
    have hev₂ : Even s₂.natDegree := even_natDegree_of_forall_eval_nonneg hs₂
    have hmul_deg : (X * s₂).natDegree = 1 + s₂.natDegree := by
      rw [natDegree_mul X_ne_zero hs₂0, natDegree_X]
    have hodd₂ : Odd (X * s₂).natDegree := by
      rw [hmul_deg]
      rcases hev₂ with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hne : s₁.natDegree ≠ (X * s₂).natDegree := fun heq ↦
      (Nat.not_even_iff_odd.mpr hodd₂) (heq ▸ hev₁)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [natDegree_add_eq_right_of_natDegree_lt hlt, max_eq_right hlt.le]
    · rw [natDegree_add_eq_left_of_natDegree_lt hgt, max_eq_left hgt.le]
  have hs₁_deg : s₁.natDegree ≤ (s₁ + X * s₂).natDegree := hmax_deg ▸ le_max_left _ _
  have hXs₂_deg : (X * s₂).natDegree ≤ (s₁ + X * s₂).natDegree := hmax_deg ▸ le_max_right _ _
  have hs₁_sos : IsUniBoundedSOS (d / 2) s₁ := by
    refine isUniBoundedSOS_iff_eval_nonneg.mpr ⟨?_, hs₁⟩
    rcases even_natDegree_of_forall_eval_nonneg hs₁ with ⟨k, hk⟩
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hs₂0 : s₂ = 0 := by
      by_contra hne
      have hmul_deg : (X * s₂).natDegree = 1 + s₂.natDegree := by
        rw [natDegree_mul X_ne_zero hne, natDegree_X]
      omega
    rw [hs₂0, mul_zero, add_zero, mem_halfLineSOSCone_zero_iff]
    simpa using hs₁_sos
  · have hs₂_sos : IsUniBoundedSOS ((d - 1) / 2) s₂ := by
      refine isUniBoundedSOS_iff_eval_nonneg.mpr ⟨?_, hs₂⟩
      by_cases hs₂0 : s₂ = 0
      · simp [hs₂0]
      have hmul_deg : (X * s₂).natDegree = 1 + s₂.natDegree := by
        rw [natDegree_mul X_ne_zero hs₂0, natDegree_X]
      rcases even_natDegree_of_forall_eval_nonneg hs₂ with ⟨k, hk⟩
      omega
    rw [mem_halfLineSOSCone_of_pos 0 hd_pos]
    exact ⟨s₁, s₂, hs₁_sos, hs₂_sos, by simp⟩

/-- **Degree-bounded Lukács theorem on $[a, \infty)$**: for every $a \in \mathbb{R}$,
$d \in \mathbb{N}$, and $p \in \mathbb{R}[X]$, membership $p \in \mathrm{halfLineSOSCone}\,a\,d$
is equivalent to $\deg p \le d$ and $p(z) \ge 0$ for all $z \ge a$. -/
theorem mem_halfLineSOSCone_iff {a : ℝ} {d : ℕ} {p : ℝ[X]} :
    p ∈ halfLineSOSCone a d ↔ p.natDegree ≤ d ∧ ∀ z ≥ a, 0 ≤ p.eval z := by
  refine ⟨fun hp ↦ ⟨natDegree_le_of_mem_halfLineSOSCone hp,
      fun _ hz ↦ eval_nonneg_of_mem_halfLineSOSCone hp hz⟩, fun ⟨hdeg, hp⟩ ↦ ?_⟩
  rw [← comp_X_add_C_mem_halfLineSOSCone_zero_iff]
  refine mem_halfLineSOSCone_zero_of_eval_nonneg ?_ ?_
  · have hc : (p.comp (X + C a)).natDegree ≤ p.natDegree * (X + C a).natDegree :=
      natDegree_comp_le
    have hlin : (X + C a).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    nlinarith
  · intro u hu
    rw [eval_comp, eval_add, eval_X, eval_C]
    exact hp (u + a) (by linarith)

private lemma eval_nonneg_Ici_of_Ioi {p : ℝ[X]} {a : ℝ}
    (hp : ∀ z > a, 0 ≤ p.eval z) : ∀ z ≥ a, 0 ≤ p.eval z := by
  intro z hz
  rcases eq_or_lt_of_le hz with rfl | haz
  · have htend : Filter.Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (a + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at htend
    refine ge_of_tendsto (p.continuous.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n ↦ hp _ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · exact hp z haz

/-- Equivalent characterizations of membership in `halfLineSOSCone a d`: cone membership,
degree-bounded nonnegativity on $[a, \infty)$, degree-bounded nonnegativity on $(a, \infty)$,
and degree-bounded nonnegativity under the shifted parameterization $u \mapsto a + u$ on
$[0, \infty)$. -/
theorem mem_halfLineSOSCone_tfae (a : ℝ) (d : ℕ) (p : ℝ[X]) :
    List.TFAE
      [ p ∈ halfLineSOSCone a d,
        p.natDegree ≤ d ∧ ∀ z ≥ a, 0 ≤ p.eval z,
        p.natDegree ≤ d ∧ ∀ z > a, 0 ≤ p.eval z,
        p.natDegree ≤ d ∧ ∀ u ≥ (0 : ℝ), 0 ≤ p.eval (a + u) ] := by
  tfae_have 1 ↔ 2 := mem_halfLineSOSCone_iff
  tfae_have 2 → 3 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun z hz ↦ hp z hz.le⟩
  tfae_have 3 → 2 := fun ⟨hd, hp⟩ ↦ ⟨hd, eval_nonneg_Ici_of_Ioi hp⟩
  tfae_have 2 → 4 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun u hu ↦ hp (a + u) (by linarith)⟩
  tfae_have 4 → 2 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun z hz ↦ by
    simpa [add_sub_cancel] using hp (z - a) (sub_nonneg.mpr hz)⟩
  tfae_finish

/-- **Four-squares half-line Lukács theorem**: for $a \in \mathbb{R}$ and $d \ge 1$, a polynomial
$p \in \mathbb{R}[X]$ satisfies $\deg p \le d$ and $p(z) \ge 0$ for all $z \ge a$ if and only if
$p = (u_1^2 + v_1^2) + (X - a)(u_2^2 + v_2^2)$ with $\deg u_1, \deg v_1 \le \lfloor d/2 \rfloor$
and $\deg u_2, \deg v_2 \le \lfloor (d - 1)/2 \rfloor$. -/
theorem exists_four_sq_halfLine_iff {a : ℝ} {d : ℕ} (hd : 0 < d) {p : ℝ[X]} :
    (p.natDegree ≤ d ∧ ∀ z ≥ a, 0 ≤ p.eval z) ↔
      ∃ u₁ v₁ u₂ v₂ : ℝ[X],
        u₁.natDegree ≤ d / 2 ∧ v₁.natDegree ≤ d / 2 ∧
        u₂.natDegree ≤ (d - 1) / 2 ∧ v₂.natDegree ≤ (d - 1) / 2 ∧
        p = (u₁ ^ 2 + v₁ ^ 2) + (X - C a) * (u₂ ^ 2 + v₂ ^ 2) := by
  rw [← mem_halfLineSOSCone_iff, mem_halfLineSOSCone_of_pos a hd]
  constructor
  · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₁
    obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₂
    exact ⟨u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, rfl⟩
  · rintro ⟨u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, rfl⟩
    exact ⟨u₁ ^ 2 + v₁ ^ 2, u₂ ^ 2 + v₂ ^ 2,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₁, v₁, hu₁, hv₁, rfl⟩,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₂, v₂, hu₂, hv₂, rfl⟩, rfl⟩

/-- **Even-degree four-squares half-line Lukács theorem**: for $a \in \mathbb{R}$ and
$m \in \mathbb{N}$, a polynomial $p \in \mathbb{R}[X]$ satisfies $\deg p \le 2(m + 1)$ and
$p(z) \ge 0$ for all $z \ge a$ if and only if
$p = (u_1^2 + v_1^2) + (X - a)(u_2^2 + v_2^2)$ with $\deg u_1, \deg v_1 \le m + 1$ and
$\deg u_2, \deg v_2 \le m$. -/
theorem exists_even_four_sq_halfLine_iff {a : ℝ} {m : ℕ} {p : ℝ[X]} :
    (p.natDegree ≤ 2 * (m + 1) ∧ ∀ z ≥ a, 0 ≤ p.eval z) ↔
      ∃ u₁ v₁ u₂ v₂ : ℝ[X],
        u₁.natDegree ≤ m + 1 ∧ v₁.natDegree ≤ m + 1 ∧
        u₂.natDegree ≤ m ∧ v₂.natDegree ≤ m ∧
        p = (u₁ ^ 2 + v₁ ^ 2) + (X - C a) * (u₂ ^ 2 + v₂ ^ 2) := by
  have hd : 0 < 2 * (m + 1) := by omega
  have h1 : 2 * (m + 1) / 2 = m + 1 := by omega
  have h2 : (2 * (m + 1) - 1) / 2 = m := by omega
  simpa only [h1, h2] using exists_four_sq_halfLine_iff (a := a) hd (p := p)

/-- **Odd-degree four-squares half-line Lukács theorem**: for $a \in \mathbb{R}$ and
$k \in \mathbb{N}$, a polynomial $p \in \mathbb{R}[X]$ satisfies $\deg p \le 2k + 1$ and
$p(z) \ge 0$ for all $z \ge a$ if and only if
$p = (u_1^2 + v_1^2) + (X - a)(u_2^2 + v_2^2)$ with $\deg u_1, \deg v_1, \deg u_2, \deg v_2 \le k$.
-/
theorem exists_odd_four_sq_halfLine_iff {a : ℝ} {k : ℕ} {p : ℝ[X]} :
    (p.natDegree ≤ 2 * k + 1 ∧ ∀ z ≥ a, 0 ≤ p.eval z) ↔
      ∃ u₁ v₁ u₂ v₂ : ℝ[X],
        u₁.natDegree ≤ k ∧ v₁.natDegree ≤ k ∧
        u₂.natDegree ≤ k ∧ v₂.natDegree ≤ k ∧
        p = (u₁ ^ 2 + v₁ ^ 2) + (X - C a) * (u₂ ^ 2 + v₂ ^ 2) := by
  have hd : 0 < 2 * k + 1 := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  simpa only [h1, h2] using exists_four_sq_halfLine_iff (a := a) hd (p := p)

/-- Multiplying a polynomial in `halfLineSOSCone a d₁` by a polynomial in `halfLineSOSCone a d₂`
lands in `halfLineSOSCone a (d₁ + d₂)`. -/
theorem mul_mem_halfLineSOSCone {a : ℝ} {d₁ d₂ : ℕ} {p q : ℝ[X]}
    (hp : p ∈ halfLineSOSCone a d₁) (hq : q ∈ halfLineSOSCone a d₂) :
    p * q ∈ halfLineSOSCone a (d₁ + d₂) := by
  rw [mem_halfLineSOSCone_iff] at hp hq ⊢
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun z hz ↦ ?_⟩
  rw [eval_mul]
  exact mul_nonneg (hp.2 z hz) (hq.2 z hz)

/-- **Unbounded Lukács representation on $[a, \infty)$**: a polynomial $p \in \mathbb{R}[X]$ is
nonnegative on $[a, \infty)$ if and only if $p = s_1 + (X - a) s_2$ for globally nonnegative
polynomials $s_1, s_2 \in \mathbb{R}[X]$. -/
theorem exists_stieltjes_decomp_Ici_iff {a : ℝ} {p : ℝ[X]} :
    (∀ z ≥ a, 0 ≤ p.eval z) ↔
      ∃ s₁ s₂ : ℝ[X], (∀ x : ℝ, 0 ≤ s₁.eval x) ∧ (∀ x : ℝ, 0 ≤ s₂.eval x) ∧
        p = s₁ + (X - C a) * s₂ := by
  constructor
  · intro hp
    have hmem : p ∈ halfLineSOSCone a (p.natDegree + 1) :=
      mem_halfLineSOSCone_iff.mpr ⟨by omega, hp⟩
    rcases (mem_halfLineSOSCone_of_pos a (Nat.succ_pos _) p).mp hmem with
      ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    exact ⟨s₁, s₂, hs₁.eval_nonneg, hs₂.eval_nonneg, rfl⟩
  · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩ z hz
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₁ z) (mul_nonneg (sub_nonneg.mpr hz) (hs₂ z))

end HalfLineLukacs

section HankelSDP

/-- The univariate Gram polynomial $\sum_{i, j = 0}^{n - 1} Y_{i, j} X^{i + j}$ associated to an
$n \times n$ real matrix $Y \in \mathbb{R}^{n \times n}$. -/
noncomputable def uniGramPoly {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  ∑ i : Fin n, ∑ j : Fin n, C (Y i j) * X ^ (i.val + j.val)

/-- Definitional formula for `uniGramPoly`. -/
lemma uniGramPoly_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly Y = ∑ i : Fin n, ∑ j : Fin n, C (Y i j) * X ^ (i.val + j.val) :=
  rfl

/-- The univariate Gram polynomial of the zero matrix is $0$. -/
@[simp]
theorem uniGramPoly_zero (n : ℕ) :
    uniGramPoly (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [uniGramPoly_def]

/-- `uniGramPoly` is additive in the Gram matrix. -/
@[simp]
theorem uniGramPoly_add {n : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly (Y₁ + Y₂) = uniGramPoly Y₁ + uniGramPoly Y₂ := by
  simp only [uniGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `uniGramPoly` is homogeneous under real scalar multiplication. -/
@[simp]
theorem uniGramPoly_smul {n : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly (c • Y) = c • uniGramPoly Y := by
  simp only [uniGramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `uniGramPoly` commutes with finite sums of matrices. -/
theorem uniGramPoly_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (Y : ι → Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly (∑ k ∈ s, Y k) = ∑ k ∈ s, uniGramPoly (Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, uniGramPoly_add, ih, Finset.sum_insert ha]

/-- Transposing the matrix leaves `uniGramPoly` unchanged. -/
@[simp]
theorem uniGramPoly_transpose {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly Yᵀ = uniGramPoly Y := by
  simp only [uniGramPoly_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [add_comm j.val i.val]

/-- Pointwise evaluation of `uniGramPoly Y` equals the quadratic form $v(x)^\top Y v(x)$ for
$v(x)_i = x^i$. -/
theorem eval_uniGramPoly {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (uniGramPoly Y).eval x =
      dotProduct (fun i : Fin n ↦ x ^ i.val) (Y *ᵥ fun i : Fin n ↦ x ^ i.val) := by
  change evalRingHom x (∑ i : Fin n, ∑ j : Fin n, C (Y i j) * X ^ (i.val + j.val)) = _
  simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Expanded double-sum formula for `(uniGramPoly Y).eval x`. -/
theorem eval_uniGramPoly_eq_sum {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (uniGramPoly Y).eval x = ∑ i : Fin n, ∑ j : Fin n, Y i j * x ^ (i.val + j.val) := by
  change evalRingHom x (∑ i : Fin n, ∑ j : Fin n, C (Y i j) * X ^ (i.val + j.val)) = _
  simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]

/-- Every univariate Gram polynomial of an $n \times n$ matrix has degree at most $2(n - 1)$. -/
theorem uniGramPoly_natDegree_le {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    (uniGramPoly Y).natDegree ≤ 2 * (n - 1) := by
  rw [uniGramPoly_def]
  refine (natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
  refine (natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

/-- The univariate Gram polynomial of a rank-one outer product $c c^\top$ equals the square of the
polynomial $\sum_{i=0}^{n-1} c_i X^i$. -/
theorem uniGramPoly_vecMulVec {n : ℕ} (c : Fin n → ℝ) :
    uniGramPoly (Matrix.vecMulVec c c) = (∑ i : Fin n, C (c i) * X ^ i.val) ^ 2 := by
  rw [uniGramPoly_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, map_mul, pow_add]
  ring

/-- The $n \times n$ univariate Hankel selector matrix $H_{n, m}$ with $(i, j)$-entry equal to
$1$ if $i + j = m$ and $0$ otherwise. -/
def hankelSelector (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + j.val = m then 1 else 0

/-- Definitional formula for `hankelSelector`. -/
lemma hankelSelector_def (n m : ℕ) :
    hankelSelector n m = Matrix.of fun i j ↦ if i.val + j.val = m then 1 else 0 :=
  rfl

/-- Entry $(i, j)$ of `hankelSelector n m`. -/
@[simp, grind =]
lemma hankelSelector_apply (n m : ℕ) (i j : Fin n) :
    hankelSelector n m i j = if i.val + j.val = m then 1 else 0 :=
  rfl

/-- Every Hankel selector matrix `hankelSelector n m` is symmetric. -/
theorem hankelSelector_isSymm (n m : ℕ) : (hankelSelector n m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hankelSelector_apply, add_comm j.val i.val]

/-- Every Hankel selector matrix `hankelSelector n m` is Hermitian (real symmetric). -/
theorem hankelSelector_isHermitian (n m : ℕ) : (hankelSelector n m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hankelSelector_isSymm n m)

/-- The $0 \times 0$ Hankel selector matrix is zero. -/
@[simp]
theorem hankelSelector_zero (m : ℕ) : hankelSelector 0 m = 0 := by
  ext i j
  exact i.elim0

/-- The Hankel selector matrix `hankelSelector n m` vanishes whenever $2(n - 1) < m$. -/
theorem hankelSelector_eq_zero_of_lt {n m : ℕ} (hm : 2 * (n - 1) < m) :
    hankelSelector n m = 0 := by
  ext i j
  have hij : i.val + j.val ≠ m := by omega
  simp [hij]

/-- **Hankel trace duality**: the $m$-th coefficient of `uniGramPoly Y` equals
$\mathrm{tr}(Y H_{n, m})$. -/
theorem coeff_uniGramPoly_eq_trace_mul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (uniGramPoly Y).coeff m = (Y * hankelSelector n m).trace := by
  rw [uniGramPoly_def, finsetSum_coeff, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finsetSum_coeff, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul_X_pow]
  simp only [hankelSelector_apply, add_comm j.val i.val, mul_ite, mul_one, mul_zero]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma posSemidef_sum_fin {ι n : Type*} {s : Finset ι}
    {A : ι → Matrix n n ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma eq_sum_fin_C_mul_X_pow {k : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ k) :
    f = ∑ i : Fin (k + 1), C (f.coeff i.val) * X ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (f.coeff m) * X ^ m) (k + 1)]
  have hsub : f.natDegree + 1 ≤ k + 1 := Nat.add_le_add_right hf 1
  rw [← Finset.sum_range_add_sum_Ico (fun m ↦ C (f.coeff m) * X ^ m) hsub,
    ← f.as_sum_range_C_mul_X_pow]
  have hzero : ∑ m ∈ Finset.Ico (f.natDegree + 1) (k + 1), C (f.coeff m) * X ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : f.natDegree < m := (Finset.mem_Ico.mp hm).1
    simp [coeff_eq_zero_of_natDegree_lt hlt]
  rw [hzero, add_zero]

private lemma natDegree_sum_fin_C_mul_X_pow_le {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1), C (c i) * X ^ i.val).natDegree ≤ k := by
  refine (natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)

/-- **Univariate Gram-matrix PSD characterization**: for every $k \in \mathbb{N}$ and
$s \in \mathbb{R}[X]$, `IsUniBoundedSOS k s` holds if and only if $s = \mathrm{uniGramPoly}(Y)$ for
some $(k + 1) \times (k + 1)$ real positive semidefinite matrix $Y$. -/
theorem isUniBoundedSOS_iff_exists_posSemidef {k : ℕ} {s : ℝ[X]} :
    IsUniBoundedSOS k s ↔
      ∃ Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, Y.PosSemidef ∧ uniGramPoly Y = s := by
  constructor
  · rintro ⟨m, f, hf, rfl⟩
    let c : Fin m → Fin (k + 1) → ℝ := fun j i ↦ (f j).coeff i.val
    refine ⟨∑ j : Fin m, Matrix.vecMulVec (c j) (c j), posSemidef_sum_fin fun j _ ↦ ?_, ?_⟩
    · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (c j)
    · rw [uniGramPoly_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [uniGramPoly_vecMulVec, ← eq_sum_fin_C_mul_X_pow (hf j)]
  · rintro ⟨Y, hY, rfl⟩
    classical
    open scoped MatrixOrder in
    let R := CFC.sqrt Y
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Y)
    have hR_symm : ∀ a b, R a b = R b a := fun a b ↦ by
      have := congrFun (congrFun hR_psd.isHermitian b) a
      simpa only [Matrix.conjTranspose_apply, star_trivial] using this
    have hRR : R * R = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
    have hY_eq : Y = ∑ γ : Fin (k + 1), Matrix.vecMulVec (fun i ↦ R γ i) (fun i ↦ R γ i) := by
      ext a b
      rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Matrix.vecMulVec_apply, hR_symm a γ]
    refine ⟨k + 1, fun γ ↦ ∑ i : Fin (k + 1), C (R γ i) * X ^ i.val,
      fun γ ↦ natDegree_sum_fin_C_mul_X_pow_le _, ?_⟩
    rw [hY_eq, uniGramPoly_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact uniGramPoly_vecMulVec _

private lemma uniGramPoly_submatrix_finCongr {n m : ℕ} (h : n = m)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    uniGramPoly (Y.submatrix (finCongr h.symm) (finCongr h.symm)) = uniGramPoly Y := by
  subst h
  rfl

/-- **Gram-matrix PSD characterization of `halfLineSOSCone a d`**: for all $a \in \mathbb{R}$,
$d \in \mathbb{N}$, and $p \in \mathbb{R}[X]$, membership $p \in \mathrm{halfLineSOSCone}\,a\,d$
is equivalent to the existence of positive semidefinite matrices
$Y_1 \in \mathbb{R}^{(\lfloor d/2 \rfloor + 1) \times (\lfloor d/2 \rfloor + 1)}$ and
$Y_2 \in \mathbb{R}^{\lfloor (d+1)/2 \rfloor \times \lfloor (d+1)/2 \rfloor}$ such that
$p = \mathrm{uniGramPoly}(Y_1) + (X - a)\,\mathrm{uniGramPoly}(Y_2)$. -/
theorem mem_halfLineSOSCone_iff_exists_uniGramPoly_posSemidef (a : ℝ) (d : ℕ) (p : ℝ[X]) :
    p ∈ halfLineSOSCone a d ↔
      ∃ (Y₁ : Matrix (Fin (d / 2 + 1)) (Fin (d / 2 + 1)) ℝ)
        (Y₂ : Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℝ),
        Y₁.PosSemidef ∧ Y₂.PosSemidef ∧
          p = uniGramPoly Y₁ + (X - C a) * uniGramPoly Y₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [mem_halfLineSOSCone_zero_iff]
    rw [isUniBoundedSOS_iff_exists_posSemidef]
    constructor
    · rintro ⟨Y₁, hY₁, rfl⟩
      refine ⟨Y₁, 0, hY₁, Matrix.PosSemidef.zero, ?_⟩
      simp
    · rintro ⟨Y₁, Y₂, hY₁, _, rfl⟩
      have hY₂_eq : (Y₂ : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by ext i; exact i.elim0
      refine ⟨Y₁, hY₁, ?_⟩
      simp [hY₂_eq]
  · have hdim : (d + 1) / 2 = (d - 1) / 2 + 1 := by omega
    rw [mem_halfLineSOSCone_of_pos a hd]
    constructor
    · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩
      obtain ⟨Y₁, hY₁, rfl⟩ := isUniBoundedSOS_iff_exists_posSemidef.mp hs₁
      obtain ⟨Y₂', hY₂', rfl⟩ := isUniBoundedSOS_iff_exists_posSemidef.mp hs₂
      let Y₂ := Y₂'.submatrix (finCongr hdim) (finCongr hdim)
      refine ⟨Y₁, Y₂, hY₁, hY₂'.submatrix _, ?_⟩
      have heq : uniGramPoly Y₂ = uniGramPoly Y₂' := by
        simpa [Y₂] using uniGramPoly_submatrix_finCongr hdim.symm Y₂'
      rw [heq]
    · rintro ⟨Y₁, Y₂, hY₁, hY₂, rfl⟩
      let Y₂' := Y₂.submatrix (finCongr hdim.symm) (finCongr hdim.symm)
      have heq : uniGramPoly Y₂' = uniGramPoly Y₂ := uniGramPoly_submatrix_finCongr hdim Y₂
      refine ⟨uniGramPoly Y₁, uniGramPoly Y₂,
        isUniBoundedSOS_iff_exists_posSemidef.mpr ⟨Y₁, hY₁, rfl⟩,
        isUniBoundedSOS_iff_exists_posSemidef.mpr ⟨Y₂', hY₂.submatrix _, heq⟩, rfl⟩

/-- **Hankel SDP characterization of `halfLineSOSCone 0 d`**: for all $d \in \mathbb{N}$ and
$p \in \mathbb{R}[X]$, membership $p \in \mathrm{halfLineSOSCone}\,0\,d$ holds if and only if
$\deg p \le d$ and there exist positive semidefinite matrices
$Y_1 \in \mathbb{R}^{(\lfloor d/2 \rfloor + 1) \times (\lfloor d/2 \rfloor + 1)}$ and
$Y_2 \in \mathbb{R}^{\lfloor (d+1)/2 \rfloor \times \lfloor (d+1)/2 \rfloor}$ matching all
coefficients of $p$ of order $m \le d$ via Hankel traces:
$[X^m] p = \mathrm{tr}(Y_1 H_{\lfloor d/2 \rfloor + 1, m}) +
\mathbf{1}_{m \ge 1}\,\mathrm{tr}(Y_2 H_{\lfloor (d+1)/2 \rfloor, m - 1})$. -/
theorem mem_halfLineSOSCone_zero_iff_exists_posSemidef (d : ℕ) (p : ℝ[X]) :
    p ∈ halfLineSOSCone 0 d ↔
      ∃ (Y₁ : Matrix (Fin (d / 2 + 1)) (Fin (d / 2 + 1)) ℝ)
        (Y₂ : Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℝ),
        Y₁.PosSemidef ∧ Y₂.PosSemidef ∧ p.natDegree ≤ d ∧
          ∀ m ≤ d,
            p.coeff m =
              (Y₁ * hankelSelector (d / 2 + 1) m).trace +
                if m = 0 then 0 else (Y₂ * hankelSelector ((d + 1) / 2) (m - 1)).trace := by
  have hcoeff_X_mul : ∀ (s : ℝ[X]) (m : ℕ),
      ((X - C (0 : ℝ)) * s).coeff m = if m = 0 then 0 else s.coeff (m - 1) := by
    intro s m
    rw [map_zero, sub_zero]
    rcases m with _ | k
    · simp
    · simp [coeff_X_mul]
  constructor
  · intro hp
    have hdeg := natDegree_le_of_mem_halfLineSOSCone hp
    obtain ⟨Y₁, Y₂, hY₁, hY₂, hEq⟩ :=
      (mem_halfLineSOSCone_iff_exists_uniGramPoly_posSemidef 0 d p).mp hp
    refine ⟨Y₁, Y₂, hY₁, hY₂, hdeg, fun m _ ↦ ?_⟩
    rw [hEq, coeff_add, coeff_uniGramPoly_eq_trace_mul, hcoeff_X_mul]
    split_ifs with hm
    · rfl
    · rw [coeff_uniGramPoly_eq_trace_mul]
  · rintro ⟨Y₁, Y₂, hY₁, hY₂, hdeg, hcoeff⟩
    rw [mem_halfLineSOSCone_iff_exists_uniGramPoly_posSemidef]
    refine ⟨Y₁, Y₂, hY₁, hY₂, ?_⟩
    ext m
    by_cases hm : m ≤ d
    · rw [hcoeff m hm, coeff_add, coeff_uniGramPoly_eq_trace_mul, hcoeff_X_mul]
      split_ifs with hm0
      · rfl
      · rw [coeff_uniGramPoly_eq_trace_mul]
    · have hlt : d < m := Nat.lt_of_not_le hm
      have hp0 : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt)
      have hdeg₁ : (uniGramPoly Y₁).natDegree ≤ d := by
        refine (uniGramPoly_natDegree_le Y₁).trans ?_
        omega
      have hdeg₂ : ((X - C (0 : ℝ)) * uniGramPoly Y₂).natDegree ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have hY₂_eq : (Y₂ : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by ext i; exact i.elim0
          simp [hY₂_eq]
        · refine natDegree_mul_le.trans ?_
          have hlin : (X - C (0 : ℝ)).natDegree = 1 := natDegree_X_sub_C 0
          have hg₂ := uniGramPoly_natDegree_le Y₂
          omega
      have h10 : (uniGramPoly Y₁).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hdeg₁.trans_lt hlt)
      have h20 : ((X - C (0 : ℝ)) * uniGramPoly Y₂).coeff m = 0 :=
        coeff_eq_zero_of_natDegree_lt (hdeg₂.trans_lt hlt)
      rw [hp0, coeff_add, h10, h20, add_zero]

end HankelSDP

section HalfLineWitnesses

/-- Positive linear witness: $X - a \in \mathrm{halfLineSOSCone}\,a\,1$ for every
$a \in \mathbb{R}$. -/
theorem X_sub_C_mem_halfLineSOSCone (a : ℝ) : X - C a ∈ halfLineSOSCone a 1 := by
  rw [mem_halfLineSOSCone_of_pos a zero_lt_one]
  exact ⟨0, 1, .zero _, .one _, by ring⟩

/-- Negative witness: $-1 \notin \mathrm{halfLineSOSCone}\,a\,d$ for any $a \in \mathbb{R}$ and
$d \in \mathbb{N}$. -/
theorem neg_one_not_mem_halfLineSOSCone (a : ℝ) (d : ℕ) :
    (-1 : ℝ[X]) ∉ halfLineSOSCone a d := fun h ↦ by
  have := eval_nonneg_of_mem_halfLineSOSCone h (z := a) le_rfl
  norm_num at this

/-- Half-line domain witness: $X^2 - 1 \notin \mathrm{halfLineSOSCone}\,0\,2$, since it takes a
negative value at $z = 0$ even though it is nonnegative on $[1, \infty)$. -/
theorem X_sq_sub_one_not_mem_halfLineSOSCone :
    (X ^ 2 - 1 : ℝ[X]) ∉ halfLineSOSCone 0 2 := fun h ↦ by
  have := eval_nonneg_of_mem_halfLineSOSCone h (z := 0) le_rfl
  norm_num at this

/-- Degree-sharpness witness: $X^2 \notin \mathrm{halfLineSOSCone}\,0\,1$, even though
$X^2(z) \ge 0$ for all $z \ge 0$. -/
theorem X_sq_not_mem_halfLineSOSCone_one :
    (X ^ 2 : ℝ[X]) ∉ halfLineSOSCone 0 1 := fun h ↦ by
  have := natDegree_le_of_mem_halfLineSOSCone h
  simp at this

/-- Non-vacuity witness: for all $a \in \mathbb{R}$ and $d \in \mathbb{N}$, `halfLineSOSCone a d`
contains a nonzero polynomial. -/
theorem exists_nontrivial_mem_halfLineSOSCone (a : ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p ∈ halfLineSOSCone a d :=
  ⟨1, one_ne_zero, one_mem_halfLineSOSCone a d⟩

/-- Non-tautology witness: for all $a \in \mathbb{R}$ and $d \in \mathbb{N}$, there exists a
polynomial outside `halfLineSOSCone a d`. -/
theorem exists_not_mem_halfLineSOSCone (a : ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p ∉ halfLineSOSCone a d :=
  ⟨-1, neg_one_not_mem_halfLineSOSCone a d⟩

end HalfLineWitnesses

end

end Optimization.SumOfSquares
