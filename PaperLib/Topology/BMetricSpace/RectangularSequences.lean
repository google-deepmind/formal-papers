module

public import PaperLib.Topology.BMetricSpace.Rectangular

import Mathlib.Tactic

/-!
# Sequential Convergence and Asymptotic Bounds in Rectangular $b$-Metric Spaces

Building on `PaperLib.Topology.BMetricSpace.Rectangular`, this module develops the sequential
limit-uniqueness criteria, asymptotic $\liminf$/$\limsup$ distortion inequalities, and non-Cauchy
subsequence extraction principles for $b$-rectangular metric spaces $(X, d)$ with quadrilateral
constant $s \ge 1$, under standard Lean axioms:

1. **Uniqueness of sequential limits**: although general injective sequences in a $1$-rectangular
   metric space can converge simultaneously to distinct limits
   (`RectangularBMetric.exists_nonunique_limit_isRectangularBMetric`), limits are unique whenever
   the sequence is Cauchy (`IsRectangularBMetric.convergesTo_unique_of_isCauchySeq`) or injective
   and asymptotically regular (`IsRectangularBMetric.convergesTo_unique_of_injective`).
2. **Two-sequence and one-sequence asymptotic distortion bounds**: under endpoint-avoidance
   hypotheses that keep intermediate quadrilateral vertices pairwise distinct, convergent sequences
   satisfy $\limsup_{n \to \infty} d(x_n, y_n) \le s\,d(l_x, l_y)$ unconditionally and
   $\frac{1}{s}\,d(l_x, l_y) \le \liminf_{n \to \infty} d(x_n, y_n)$ when $x_n \ne y_n$ eventually,
   while injective Cauchy convergent sequences satisfy the full two-sided distortion chain against
   any point $y \ne l$.
3. **Asymptotic subsequence extraction for injective non-Cauchy sequences**: any injective
   non-Cauchy sequence satisfying $d(x_n, x_{n+1}) \to 0$ and $d(x_n, x_{n+2}) \to 0$ admits
   positive integer index sequences $k + 1 \le m(k) < n(k)$ and a threshold $\varepsilon > 0$ along
   which the four cross-step distance sequences converge (and hence are bounded with matching
   $\liminf$ and $\limsup$) inside $[\varepsilon, s\varepsilon]$ and
   $[\varepsilon / s, s^2\varepsilon]$.

## Main declarations

- `RectangularBMetric.IsRectangularBMetric.convergesTo_unique_of_isCauchySeq`,
  `RectangularBMetric.IsRectangularBMetric.convergesTo_unique_of_injective`.
- `RectangularBMetric.IsRectangularBMetric.isBoundedUnder_ge_dist`,
  `RectangularBMetric.IsRectangularBMetric.isBoundedUnder_le_dist`,
  `RectangularBMetric.IsRectangularBMetric.limsup_dist_le_mul`,
  `RectangularBMetric.IsRectangularBMetric.dist_div_le_liminf_of_ne`,
  `RectangularBMetric.IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_ne`.
- `RectangularBMetric.IsRectangularBMetric.isBoundedUnder_ge_dist_right`,
  `RectangularBMetric.IsRectangularBMetric.isBoundedUnder_le_dist_right`,
  `RectangularBMetric.IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_cauchySeq`.
- `RectangularBMetric.IsRectangularBMetric.exists_tendsto_nonCauchy_subseq`,
  `RectangularBMetric.IsRectangularBMetric.exists_nonCauchy_subseq`.

## References

* Mohamed Rossafi, Abdelkarim Kari, *New fixed point theorems for $(\phi, F)-$contraction on
  rectangular b-metric spaces*, arXiv:2201.05689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace RectangularBMetric

/-! ### Uniqueness of Sequential Limits -/

section Uniqueness

variable {X : Type*}

private lemma eventually_ne_of_injective {x : ℕ → X} (hinj : Function.Injective x) (a : X) :
    ∀ᶠ n in atTop, x n ≠ a := by
  by_cases h : ∃ k, x k = a
  · rcases h with ⟨k, rfl⟩
    exact eventually_atTop.mpr ⟨k + 1, fun n hn heq ↦ by have := hinj heq; omega⟩
  · push Not at h
    exact Eventually.of_forall h

private lemma tendsto_dist_iff_eps {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {u v : ℕ → X} :
    Tendsto (fun n ↦ d (u n) (v n)) atTop (nhds 0) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) (v n) < ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u n) (v n))] at hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u n) (v n))]
    exact hN n hn

/-- In a $b$-rectangular metric space, any Cauchy sequence converges to at most one limit. -/
theorem IsRectangularBMetric.convergesTo_unique_of_isCauchySeq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} {l₁ l₂ : X}
    (hx : BMetric.IsCauchySeq d x) (hl₁ : BMetric.ConvergesTo d x l₁)
    (hl₂ : BMetric.ConvergesTo d x l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hδ : 0 < d l₁ l₂ := hd.pos_of_ne hne
  rcases (hd.convergesTo_iff_eps.mp hl₁) (d l₁ l₂) hδ with ⟨K₁, hK₁⟩
  rcases (hd.convergesTo_iff_eps.mp hl₂) (d l₁ l₂) hδ with ⟨K₂, hK₂⟩
  let N₀ := max K₁ K₂
  have hne_l₁ : ∀ n ≥ N₀, x n ≠ l₁ := by
    intro n hn heq
    have hlt : d (x n) l₂ < d l₁ l₂ := hK₂ n ((le_max_right _ _).trans hn)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hne_l₂ : ∀ n ≥ N₀, x n ≠ l₂ := by
    intro n hn heq
    have hlt : d (x n) l₁ < d l₁ l₂ := hK₁ n ((le_max_left _ _).trans hn)
    rw [heq, hd.symm l₂ l₁] at hlt
    exact lt_irrefl _ hlt
  by_cases hconst : ∃ N₁ ≥ N₀, ∀ n ≥ N₁, x n = x N₁
  · rcases hconst with ⟨N₁, hN₁, htail⟩
    have hpos : 0 < d (x N₁) l₁ := hd.pos_of_ne (hne_l₁ N₁ hN₁)
    rcases (hd.convergesTo_iff_eps.mp hl₁) (d (x N₁) l₁) hpos with ⟨M, hM⟩
    have hlt : d (x (max N₁ M)) l₁ < d (x N₁) l₁ := hM (max N₁ M) (le_max_right _ _)
    rw [htail (max N₁ M) (le_max_left _ _)] at hlt
    exact lt_irrefl _ hlt
  · push Not at hconst
    have hε : 0 < d l₁ l₂ / (3 * s) := div_pos hδ (mul_pos (by norm_num) hd.pos)
    rcases (hd.convergesTo_iff_eps.mp hl₁) _ hε with ⟨M₁, hM₁⟩
    rcases (hd.convergesTo_iff_eps.mp hl₂) _ hε with ⟨M₂, hM₂⟩
    rcases (BMetric.isCauchySeq_iff.mp hx) _ hε with ⟨M₃, hM₃⟩
    let N₁ := max (max N₀ M₁) (max M₂ M₃)
    have hN₁_N₀ : N₀ ≤ N₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hN₁_M₁ : M₁ ≤ N₁ := (le_max_right _ _).trans (le_max_left _ _)
    have hN₁_M₂ : M₂ ≤ N₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hN₁_M₃ : M₃ ≤ N₁ := (le_max_right _ _).trans (le_max_right _ _)
    rcases hconst N₁ hN₁_N₀ with ⟨n, hn, hxn⟩
    have hquad : d l₁ l₂ ≤ s * (d l₁ (x N₁) + d (x N₁) (x n) + d (x n) l₂) :=
      hd.quadrilateral (hne_l₁ N₁ hN₁_N₀) (hne_l₂ N₁ hN₁_N₀)
        (hne_l₁ n (hN₁_N₀.trans hn)) (hne_l₂ n (hN₁_N₀.trans hn)) hxn.symm
    rw [hd.symm l₁ (x N₁)] at hquad
    have h1 : d (x N₁) l₁ < d l₁ l₂ / (3 * s) := hM₁ N₁ hN₁_M₁
    have h2 : d (x N₁) (x n) < d l₁ l₂ / (3 * s) := hM₃ N₁ hN₁_M₃ n (hN₁_M₃.trans hn)
    have h3 : d (x n) l₂ < d l₁ l₂ / (3 * s) := hM₂ n (hN₁_M₂.trans hn)
    have hmul : s * (d (x N₁) l₁ + d (x N₁) (x n) + d (x n) l₂) <
        s * (3 * (d l₁ l₂ / (3 * s))) :=
      mul_lt_mul_of_pos_left (by linarith) hd.pos
    have hsne : s ≠ 0 := hd.pos.ne'
    have heq : s * (3 * (d l₁ l₂ / (3 * s))) = d l₁ l₂ := by field_simp [hsne]
    linarith

/-- In a $b$-rectangular metric space, any injective sequence satisfying
$\lim_{n \to \infty} d(x_n, x_{n+1}) = 0$ converges to at most one limit. -/
theorem IsRectangularBMetric.convergesTo_unique_of_injective {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} {l₁ l₂ : X}
    (hinj : Function.Injective x)
    (hstep : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    (hl₁ : BMetric.ConvergesTo d x l₁) (hl₂ : BMetric.ConvergesTo d x l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hδ : 0 < d l₁ l₂ := hd.pos_of_ne hne
  have hε : 0 < d l₁ l₂ / (3 * s) := div_pos hδ (mul_pos (by norm_num) hd.pos)
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj l₁) with ⟨K₁, hK₁⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj l₂) with ⟨K₂, hK₂⟩
  rcases (hd.convergesTo_iff_eps.mp hl₁) _ hε with ⟨M₁, hM₁⟩
  rcases (hd.convergesTo_iff_eps.mp (hl₂.shift 1)) _ hε with ⟨M₂, hM₂⟩
  rcases ((tendsto_dist_iff_eps hd).mp hstep) _ hε with ⟨M₃, hM₃⟩
  let n := max (max K₁ K₂) (max M₁ (max M₂ M₃))
  have hn_K₁ : K₁ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_K₂ : K₂ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_M₁ : M₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_M₂ : M₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn_M₃ : M₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hquad : d l₁ l₂ ≤ s * (d l₁ (x n) + d (x n) (x (n + 1)) + d (x (n + 1)) l₂) :=
    hd.quadrilateral (hK₁ n hn_K₁) (hK₂ n hn_K₂)
      (hK₁ (n + 1) (Nat.le_succ_of_le hn_K₁)) (hK₂ (n + 1) (Nat.le_succ_of_le hn_K₂))
      (hinj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)))
  rw [hd.symm l₁ (x n)] at hquad
  have h1 : d (x n) l₁ < d l₁ l₂ / (3 * s) := hM₁ n hn_M₁
  have h2 : d (x n) (x (n + 1)) < d l₁ l₂ / (3 * s) := hM₃ n hn_M₃
  have h3 : d (x (n + 1)) l₂ < d l₁ l₂ / (3 * s) := hM₂ n hn_M₂
  have hmul : s * (d (x n) l₁ + d (x n) (x (n + 1)) + d (x (n + 1)) l₂) <
      s * (3 * (d l₁ l₂ / (3 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) hd.pos
  have hsne : s ≠ 0 := hd.pos.ne'
  have heq : s * (3 * (d l₁ l₂ / (3 * s))) = d l₁ l₂ := by field_simp [hsne]
  linarith

end Uniqueness

/-! ### Two-Sequence Asymptotic Distortion Bounds -/

section TwoSeqDistortion

variable {X : Type*}

private lemma eventually_cross_ne_of_convergesTo {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly) (hxy : lx ≠ ly) :
    ∀ᶠ n in atTop, x n ≠ ly ∧ y n ≠ lx := by
  have hδ : 0 < d lx ly := hd.pos_of_ne hxy
  rcases (hd.convergesTo_iff_eps.mp hx) (d lx ly) hδ with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hy) (d lx ly) hδ with ⟨N₂, hN₂⟩
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hlt : d (x n) lx < d lx ly := hN₁ n ((le_max_left _ _).trans hn)
    rw [heq, hd.symm ly lx] at hlt
    exact lt_irrefl _ hlt
  · intro heq
    have hlt : d (y n) ly < d lx ly := hN₂ n ((le_max_right _ _).trans hn)
    rw [heq] at hlt
    exact lt_irrefl _ hlt

/-- Along any two sequences in a $b$-rectangular metric space, $d(x_n, y_n)$ is bounded below by
$0$. -/
theorem IsRectangularBMetric.isBoundedUnder_ge_dist {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (x y : ℕ → X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) (y n)) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hd.nonneg (x n) (y n)⟩⟩

/-- If $x_n \to l_x$ and $y_n \to l_y$ in a $b$-rectangular metric space with $l_x \ne l_y$,
$x_n \ne l_x$ for all $n$, and $y_n \ne l_y$ for all $n$, then $d(x_n, y_n)$ is eventually bounded
above. -/
theorem IsRectangularBMetric.isBoundedUnder_le_dist {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly)
    (hxy : lx ≠ ly) (hx_ne : ∀ n, x n ≠ lx) (hy_ne : ∀ n, y n ≠ ly) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (y n)) := by
  have hδ : 0 < d lx ly := hd.pos_of_ne hxy
  rcases eventually_atTop.mp (eventually_cross_ne_of_convergesTo hd hx hy hxy) with ⟨N₀, hN₀⟩
  rcases (hd.convergesTo_iff_eps.mp hx) (d lx ly) hδ with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hy) (d lx ly) hδ with ⟨N₂, hN₂⟩
  refine ⟨3 * s * d lx ly, eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hquad : d (x n) (y n) ≤ s * (d (x n) lx + d lx ly + d ly (y n)) :=
    hd.quadrilateral (hx_ne n).symm (hN₀ n hn₀).2.symm (hN₀ n hn₀).1.symm (hy_ne n).symm hxy
  rw [hd.symm ly (y n)] at hquad
  have h1 : d (x n) lx < d lx ly := hN₁ n hn₁
  have h2 : d (y n) ly < d lx ly := hN₂ n hn₂
  have hs : 0 ≤ s := hd.s_nonneg
  change d (x n) (y n) ≤ 3 * s * d lx ly
  nlinarith

/-- Two-sequence upper asymptotic distortion bound: if $x_n \to l_x$ and $y_n \to l_y$ in a
$b$-rectangular metric space with constant $s$, $l_x \ne l_y$, $x_n \ne l_x$ for all $n$, and
$y_n \ne l_y$ for all $n$, then $\limsup_{n \to \infty} d(x_n, y_n) \le s\,d(l_x, l_y)$. -/
theorem IsRectangularBMetric.limsup_dist_le_mul {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly)
    (hxy : lx ≠ ly) (hx_ne : ∀ n, x n ≠ lx) (hy_ne : ∀ n, y n ≠ ly) :
    limsup (fun n ↦ d (x n) (y n)) atTop ≤ s * d lx ly := by
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (y n)) :=
    (hd.isBoundedUnder_ge_dist x y).isCobounded_le
  rcases eventually_atTop.mp (eventually_cross_ne_of_convergesTo hd hx hy hxy) with ⟨N₀, hN₀⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hη : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  rcases (hd.convergesTo_iff_eps.mp hx) _ hη with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hy) _ hη with ⟨N₂, hN₂⟩
  have hev : ∀ᶠ n in atTop, d (x n) (y n) ≤ s * d lx ly + ε := by
    refine eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hquad : d (x n) (y n) ≤ s * (d (x n) lx + d lx ly + d ly (y n)) :=
      hd.quadrilateral (hx_ne n).symm (hN₀ n hn₀).2.symm (hN₀ n hn₀).1.symm (hy_ne n).symm hxy
    rw [hd.symm ly (y n)] at hquad
    have h1 : d (x n) lx < ε / (2 * s) := hN₁ n hn₁
    have h2 : d (y n) ly < ε / (2 * s) := hN₂ n hn₂
    have hmul : s * (d (x n) lx + d (y n) ly) < s * (2 * (ε / (2 * s))) :=
      mul_lt_mul_of_pos_left (by linarith) hd.pos
    have hsne : s ≠ 0 := hd.pos.ne'
    have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
    linarith
  exact limsup_le_of_le hcobdd_le hev

/-- Two-sequence lower asymptotic distortion bound: if $x_n \to l_x$ and $y_n \to l_y$ in a
$b$-rectangular metric space with constant $s$, $l_x \ne l_y$, $x_n \ne l_x$ for all $n$,
$y_n \ne l_y$ for all $n$, and $x_n \ne y_n$ eventually, then
$\frac{1}{s}\,d(l_x, l_y) \le \liminf_{n \to \infty} d(x_n, y_n)$. -/
theorem IsRectangularBMetric.dist_div_le_liminf_of_ne {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly)
    (hxy : lx ≠ ly) (hx_ne : ∀ n, x n ≠ lx) (hy_ne : ∀ n, y n ≠ ly)
    (hne : ∀ᶠ n in atTop, x n ≠ y n) :
    d lx ly / s ≤ liminf (fun n ↦ d (x n) (y n)) atTop := by
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) (y n)) :=
    (hd.isBoundedUnder_le_dist hx hy hxy hx_ne hy_ne).isCobounded_ge
  rcases eventually_atTop.mp (eventually_cross_ne_of_convergesTo hd hx hy hxy) with ⟨N₀, hN₀⟩
  rcases eventually_atTop.mp hne with ⟨N₃, hN₃⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hη : 0 < ε / 2 := half_pos hε
  rcases (hd.convergesTo_iff_eps.mp hx) _ hη with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hy) _ hη with ⟨N₂, hN₂⟩
  have hev : ∀ᶠ n in atTop, d lx ly / s - ε ≤ d (x n) (y n) := by
    refine eventually_atTop.mpr ⟨max (max N₀ N₃) (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hquad : d lx ly ≤ s * (d lx (x n) + d (x n) (y n) + d (y n) ly) :=
      hd.quadrilateral (hx_ne n) (hN₀ n hn₀).1 (hN₀ n hn₀).2 (hy_ne n) (hN₃ n hn₃)
    rw [hd.symm lx (x n)] at hquad
    have hdiv : d lx ly / s ≤ d (x n) lx + d (x n) (y n) + d (y n) ly :=
      (div_le_iff₀ hd.pos).mpr (by linarith)
    have h1 : d (x n) lx < ε / 2 := hN₁ n hn₁
    have h2 : d (y n) ly < ε / 2 := hN₂ n hn₂
    linarith
  have hle := le_liminf_of_le hcobdd_ge hev
  linarith

/-- Two-sequence two-sided asymptotic distortion chain: if $x_n \to l_x$ and $y_n \to l_y$ in a
$b$-rectangular metric space with constant $s$, $l_x \ne l_y$, $x_n \ne l_x$ for all $n$,
$y_n \ne l_y$ for all $n$, and $x_n \ne y_n$ eventually, then
$\frac{1}{s}\,d(l_x, l_y) \le \liminf_{n \to \infty} d(x_n, y_n) \le
\limsup_{n \to \infty} d(x_n, y_n) \le s\,d(l_x, l_y)$. -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_ne {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : BMetric.ConvergesTo d x lx) (hy : BMetric.ConvergesTo d y ly)
    (hxy : lx ≠ ly) (hx_ne : ∀ n, x n ≠ lx) (hy_ne : ∀ n, y n ≠ ly)
    (hne : ∀ᶠ n in atTop, x n ≠ y n) :
    d lx ly / s ≤ liminf (fun n ↦ d (x n) (y n)) atTop ∧
      liminf (fun n ↦ d (x n) (y n)) atTop ≤ limsup (fun n ↦ d (x n) (y n)) atTop ∧
      limsup (fun n ↦ d (x n) (y n)) atTop ≤ s * d lx ly :=
  ⟨hd.dist_div_le_liminf_of_ne hx hy hxy hx_ne hy_ne hne,
    liminf_le_limsup (hd.isBoundedUnder_le_dist hx hy hxy hx_ne hy_ne)
      (hd.isBoundedUnder_ge_dist x y),
    hd.limsup_dist_le_mul hx hy hxy hx_ne hy_ne⟩

end TwoSeqDistortion

/-! ### One-Sequence Cauchy Distortion Bounds -/

section CauchyDistortion

variable {X : Type*}

/-- Along any sequence in a $b$-rectangular metric space, the distances $d(x_n, y)$ to a fixed
point $y$ are bounded below by $0$. -/
theorem IsRectangularBMetric.isBoundedUnder_ge_dist_right {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) (x : ℕ → X) (y : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) y) :=
  hd.isBoundedUnder_ge_dist x (fun _ ↦ y)

/-- If $(x_n)$ is an injective Cauchy sequence in a $b$-rectangular metric space converging to
$l \in X$ and $l \ne y$, then the sequence $d(x_n, y)$ is eventually bounded above. -/
theorem IsRectangularBMetric.isBoundedUnder_le_dist_right {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} {l y : X}
    (hc : BMetric.IsCauchySeq d x) (hinj : Function.Injective x)
    (hl : BMetric.ConvergesTo d x l) (hly : l ≠ y) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) y) := by
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj l) with ⟨K₁, hK₁⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj y) with ⟨K₂, hK₂⟩
  rcases ((tendsto_dist_iff_eps hd).mp (hd.tendsto_succ_of_isCauchySeq hc)) 1 zero_lt_one with
    ⟨M₁, hM₁⟩
  rcases (hd.convergesTo_iff_eps.mp (hl.shift 1)) 1 zero_lt_one with ⟨M₂, hM₂⟩
  refine ⟨s * (2 + d l y), eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₁ M₂), fun n hn ↦ ?_⟩⟩
  have hn_K₁ : K₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_K₂ : K₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_M₁ : M₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_M₂ : M₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hquad : d (x n) y ≤ s * (d (x n) (x (n + 1)) + d (x (n + 1)) l + d l y) :=
    hd.quadrilateral (hinj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)).symm)
      (hK₂ (n + 1) (Nat.le_succ_of_le hn_K₂)) (hK₁ n hn_K₁).symm hly
      (hK₁ (n + 1) (Nat.le_succ_of_le hn_K₁))
  have h1 : d (x n) (x (n + 1)) < 1 := hM₁ n hn_M₁
  have h2 : d (x (n + 1)) l < 1 := hM₂ n hn_M₂
  have hs : 0 ≤ s := hd.s_nonneg
  change d (x n) y ≤ s * (2 + d l y)
  nlinarith

/-- One-sequence Cauchy distortion chain: if $(x_n)$ is an injective Cauchy sequence in a
$b$-rectangular metric space with constant $s$ converging to $l \in X$ and $l \ne y$, then
$\frac{1}{s}\,d(l, y) \le \liminf_{n \to \infty} d(x_n, y) \le
\limsup_{n \to \infty} d(x_n, y) \le s\,d(l, y)$. -/
theorem IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_cauchySeq
    {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d) {x : ℕ → X} {l y : X}
    (hc : BMetric.IsCauchySeq d x) (hinj : Function.Injective x)
    (hl : BMetric.ConvergesTo d x l) (hly : l ≠ y) :
    d l y / s ≤ liminf (fun n ↦ d (x n) y) atTop ∧
      liminf (fun n ↦ d (x n) y) atTop ≤ limsup (fun n ↦ d (x n) y) atTop ∧
      limsup (fun n ↦ d (x n) y) atTop ≤ s * d l y := by
  have hbdd_le := hd.isBoundedUnder_le_dist_right hc hinj hl hly
  have hbdd_ge := hd.isBoundedUnder_ge_dist_right x y
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) y) := hbdd_ge.isCobounded_le
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) y) := hbdd_le.isCobounded_ge
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj l) with ⟨K₁, hK₁⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj y) with ⟨K₂, hK₂⟩
  have hstep := hd.tendsto_succ_of_isCauchySeq hc
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hη : 0 < ε / 2 := half_pos hε
    rcases ((tendsto_dist_iff_eps hd).mp hstep) _ hη with ⟨M₁, hM₁⟩
    rcases (hd.convergesTo_iff_eps.mp (hl.shift 1)) _ hη with ⟨M₂, hM₂⟩
    have hev : ∀ᶠ n in atTop, d l y / s - ε ≤ d (x n) y := by
      refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₁ M₂), fun n hn ↦ ?_⟩
      have hn_K₁ : K₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hn_K₂ : K₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hn_M₁ : M₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hn_M₂ : M₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hquad : d l y ≤ s * (d l (x (n + 1)) + d (x (n + 1)) (x n) + d (x n) y) :=
        hd.quadrilateral (hK₁ (n + 1) (Nat.le_succ_of_le hn_K₁))
          (hK₂ (n + 1) (Nat.le_succ_of_le hn_K₂)) (hK₁ n hn_K₁) (hK₂ n hn_K₂)
          (hinj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)).symm)
      rw [hd.symm l (x (n + 1)), hd.symm (x (n + 1)) (x n)] at hquad
      have hdiv : d l y / s ≤ d (x (n + 1)) l + d (x n) (x (n + 1)) + d (x n) y :=
        (div_le_iff₀ hd.pos).mpr (by linarith)
      have h1 : d (x n) (x (n + 1)) < ε / 2 := hM₁ n hn_M₁
      have h2 : d (x (n + 1)) l < ε / 2 := hM₂ n hn_M₂
      linarith
    have hle := le_liminf_of_le hcobdd_ge hev
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hη : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
    rcases ((tendsto_dist_iff_eps hd).mp hstep) _ hη with ⟨M₁, hM₁⟩
    rcases (hd.convergesTo_iff_eps.mp (hl.shift 1)) _ hη with ⟨M₂, hM₂⟩
    have hev : ∀ᶠ n in atTop, d (x n) y ≤ s * d l y + ε := by
      refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₁ M₂), fun n hn ↦ ?_⟩
      have hn_K₁ : K₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hn_K₂ : K₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hn_M₁ : M₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hn_M₂ : M₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hquad : d (x n) y ≤ s * (d (x n) (x (n + 1)) + d (x (n + 1)) l + d l y) :=
        hd.quadrilateral (hinj.ne (Nat.ne_of_lt (Nat.lt_succ_self n)).symm)
          (hK₂ (n + 1) (Nat.le_succ_of_le hn_K₂)) (hK₁ n hn_K₁).symm hly
          (hK₁ (n + 1) (Nat.le_succ_of_le hn_K₁))
      have h1 : d (x n) (x (n + 1)) < ε / (2 * s) := hM₁ n hn_M₁
      have h2 : d (x (n + 1)) l < ε / (2 * s) := hM₂ n hn_M₂
      have hmul : s * (d (x n) (x (n + 1)) + d (x (n + 1)) l) < s * (2 * (ε / (2 * s))) :=
        mul_lt_mul_of_pos_left (by linarith) hd.pos
      have hsne : s ≠ 0 := hd.pos.ne'
      have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
      linarith
    exact limsup_le_of_le hcobdd_le hev

end CauchyDistortion

/-! ### Asymptotic Subsequence Extraction for Injective Non-Cauchy Sequences -/

section NonCauchySubseq

variable {X : Type*}

private lemma quad_idx {s : ℝ} {d : X → X → ℝ} (hd : IsRectangularBMetric s d)
    {x : ℕ → X} (hinj : Function.Injective x) {i j u v : ℕ}
    (hui : u ≠ i) (huj : u ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) (huv : u ≠ v) :
    d (x i) (x j) ≤ s * (d (x i) (x u) + d (x u) (x v) + d (x v) (x j)) :=
  hd.quadrilateral (hinj.ne hui) (hinj.ne huj) (hinj.ne hvi) (hinj.ne hvj) (hinj.ne huv)

private lemma limit_le_mul_of_quad {s P Q : ℝ} {f g e₁ e₂ : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds P)) (hg : Tendsto g atTop (nhds Q))
    (he₁ : Tendsto e₁ atTop (nhds 0)) (he₂ : Tendsto e₂ atTop (nhds 0))
    (hle : ∀ k, f k ≤ s * (g k + e₁ k + e₂ k)) :
    P ≤ s * Q := by
  have hrhs : Tendsto (fun k ↦ s * (g k + e₁ k + e₂ k)) atTop (nhds (s * Q)) := by
    simpa using ((hg.add he₁).add he₂).const_mul s
  exact le_of_tendsto_of_tendsto hf hrhs (Eventually.of_forall hle)

private lemma exists_raw_nonCauchy_indices {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X} (hinj : Function.Injective x)
    (h1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    (h2 : Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0))
    (hnc : ¬ BMetric.IsCauchySeq d x) :
    ∃ ε₀ > 0, ∃ m₀ n₀ : ℕ → ℕ,
      (∀ k, k + 1 ≤ m₀ k ∧ m₀ k + 3 ≤ n₀ k) ∧
      (∀ k, ε₀ ≤ d (x (m₀ k)) (x (n₀ k))) ∧
      (∀ k, d (x (m₀ k)) (x (n₀ k)) ≤ (2 * s + 3 * s ^ 2) * ε₀) ∧
      (∀ k, d (x (n₀ k)) (x (m₀ k + 1)) ≤ (2 * s + 3 * s ^ 2) * ε₀) ∧
      (∀ k, d (x (m₀ k)) (x (n₀ k + 1)) ≤ (2 * s + 3 * s ^ 2) * ε₀) ∧
      (∀ k, d (x (m₀ k + 1)) (x (n₀ k + 1)) ≤ (2 * s + 3 * s ^ 2) * ε₀) := by
  classical
  rw [BMetric.isCauchySeq_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨ε₀, hε₀, hfar⟩
  have hfar_lt : ∀ N : ℕ, ∃ p ≥ N, ∃ q > p, ε₀ ≤ d (x p) (x q) := by
    intro N
    rcases hfar N with ⟨p, hp, q, hq, hge⟩
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact ⟨p, hp, q, hpq, hge⟩
    · rw [hd.self (x p)] at hge
      linarith
    · rw [hd.symm (x p) (x q)] at hge
      exact ⟨q, hq, p, hqp, hge⟩
  rcases ((tendsto_dist_iff_eps hd).mp h1) ε₀ hε₀ with ⟨K₁, hK₁⟩
  rcases ((tendsto_dist_iff_eps hd).mp h2) ε₀ hε₀ with ⟨K₂, hK₂⟩
  let K₀ := max K₁ K₂
  have hs1 : ∀ i ≥ K₀, d (x i) (x (i + 1)) < ε₀ :=
    fun i hi ↦ hK₁ i ((le_max_left _ _).trans hi)
  have hs2 : ∀ i ≥ K₀, d (x i) (x (i + 2)) < ε₀ :=
    fun i hi ↦ hK₂ i ((le_max_right _ _).trans hi)
  choose m₀ hm₀_ge hex_q using fun k ↦ hfar_lt (max (k + 1) K₀)
  let n₀ : ℕ → ℕ := fun k ↦ Nat.find (hex_q k)
  have hn₀_spec : ∀ k, m₀ k < n₀ k ∧ ε₀ ≤ d (x (m₀ k)) (x (n₀ k)) :=
    fun k ↦ Nat.find_spec (hex_q k)
  have hn₀_min : ∀ k j, m₀ k < j → j < n₀ k → d (x (m₀ k)) (x j) < ε₀ := by
    intro k j hmj hjn
    have hnot := Nat.find_min (hex_q k) hjn
    push Not at hnot
    exact hnot hmj
  have hm₀_K₀ : ∀ k, K₀ ≤ m₀ k := fun k ↦ (le_max_right (k + 1) K₀).trans (hm₀_ge k)
  have hn₀_gap : ∀ k, m₀ k + 3 ≤ n₀ k := by
    intro k
    by_contra hlt
    have hgt : m₀ k < n₀ k := (hn₀_spec k).1
    have hge : ε₀ ≤ d (x (m₀ k)) (x (n₀ k)) := (hn₀_spec k).2
    have hcases : n₀ k = m₀ k + 1 ∨ n₀ k = m₀ k + 2 := by omega
    rcases hcases with heq | heq
    · have := hs1 (m₀ k) (hm₀_K₀ k)
      rw [heq] at hge
      linarith
    · have := hs2 (m₀ k) (hm₀_K₀ k)
      rw [heq] at hge
      linarith
  have hA_3s : ∀ k, d (x (m₀ k)) (x (n₀ k)) ≤ 3 * s * ε₀ := by
    intro k
    have hgap := hn₀_gap k
    have hK := hm₀_K₀ k
    have hquad := quad_idx hd hinj (i := m₀ k) (j := n₀ k) (u := n₀ k - 2) (v := n₀ k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hmin : d (x (m₀ k)) (x (n₀ k - 2)) < ε₀ := hn₀_min k (n₀ k - 2) (by omega) (by omega)
    have hst1 : d (x (n₀ k - 2)) (x (n₀ k - 1)) < ε₀ := by
      have heq : n₀ k - 2 + 1 = n₀ k - 1 := by omega
      rw [← heq]
      exact hs1 (n₀ k - 2) (by omega)
    have hst2 : d (x (n₀ k - 1)) (x (n₀ k)) < ε₀ := by
      have heq : n₀ k - 1 + 1 = n₀ k := by omega
      rw [← heq]
      exact hs1 (n₀ k - 1) (by omega)
    have hs_pos := hd.pos
    nlinarith
  refine ⟨ε₀, hε₀, m₀, n₀,
    fun k ↦ ⟨(le_max_left (k + 1) K₀).trans (hm₀_ge k), hn₀_gap k⟩,
    fun k ↦ (hn₀_spec k).2, ?_, ?_, ?_, ?_⟩
  · intro k
    have hle : 3 * s ≤ 2 * s + 3 * s ^ 2 := by nlinarith [hd.one_le]
    exact (hA_3s k).trans (mul_le_mul_of_nonneg_right hle hε₀.le)
  · intro k
    have hgap := hn₀_gap k
    have hK := hm₀_K₀ k
    have hquad := quad_idx hd hinj (i := n₀ k) (j := m₀ k + 1) (u := m₀ k) (v := m₀ k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n₀ k)) (x (m₀ k)), hd.symm (x (m₀ k + 2)) (x (m₀ k + 1))] at hquad
    have hst2 : d (x (m₀ k)) (x (m₀ k + 2)) < ε₀ := hs2 (m₀ k) hK
    have hst1 : d (x (m₀ k + 1)) (x (m₀ k + 2)) < ε₀ := hs1 (m₀ k + 1) (by omega)
    have hs_nonneg := hd.s_nonneg
    nlinarith [hA_3s k]
  · intro k
    have hgap := hn₀_gap k
    have hK := hm₀_K₀ k
    have hquad := quad_idx hd hinj (i := m₀ k) (j := n₀ k + 1) (u := n₀ k) (v := n₀ k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n₀ k + 2)) (x (n₀ k + 1))] at hquad
    have hst2 : d (x (n₀ k)) (x (n₀ k + 2)) < ε₀ := hs2 (n₀ k) (by omega)
    have hst1 : d (x (n₀ k + 1)) (x (n₀ k + 2)) < ε₀ := hs1 (n₀ k + 1) (by omega)
    have hs_nonneg := hd.s_nonneg
    nlinarith [hA_3s k]
  · intro k
    have hgap := hn₀_gap k
    have hK := hm₀_K₀ k
    have hquad := quad_idx hd hinj (i := m₀ k + 1) (j := n₀ k + 1) (u := m₀ k) (v := n₀ k)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (m₀ k + 1)) (x (m₀ k))] at hquad
    have hst1 : d (x (m₀ k)) (x (m₀ k + 1)) < ε₀ := hs1 (m₀ k) hK
    have hst2 : d (x (n₀ k)) (x (n₀ k + 1)) < ε₀ := hs1 (n₀ k) (by omega)
    have hs_nonneg := hd.s_nonneg
    nlinarith [hA_3s k]

/-- Convergent-subsequence form of the non-Cauchy extraction lemma in a $b$-rectangular metric
space with constant $s \ge 1$: if $(x_n)$ is injective, satisfies $d(x_n, x_{n+1}) \to 0$ and
$d(x_n, x_{n+2}) \to 0$, and is not Cauchy, then there exist $\varepsilon > 0$, limits
$A, B, C, D \in \mathbb{R}$, and positive integer index sequences $m, n : \mathbb{N} \to \mathbb{N}$
with $k + 1 \le m(k)$ and $m(k) + 3 \le n(k)$ along which the four cross-step distances converge to
$A, B, C, D$ inside $[\varepsilon, s\varepsilon]$ and $[\varepsilon / s, s^2\varepsilon]$. -/
theorem IsRectangularBMetric.exists_tendsto_nonCauchy_subseq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X}
    (hinj : Function.Injective x)
    (h1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    (h2 : Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0))
    (hnc : ¬ BMetric.IsCauchySeq d x) :
    ∃ ε > 0, ∃ A B C D : ℝ, ∃ m n : ℕ → ℕ,
      (∀ k, k + 1 ≤ m k ∧ m k + 3 ≤ n k) ∧
      Tendsto (fun k ↦ d (x (m k)) (x (n k))) atTop (nhds A) ∧
      Tendsto (fun k ↦ d (x (n k)) (x (m k + 1))) atTop (nhds B) ∧
      Tendsto (fun k ↦ d (x (m k)) (x (n k + 1))) atTop (nhds C) ∧
      Tendsto (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop (nhds D) ∧
      (ε ≤ A ∧ A ≤ s * ε) ∧
      (ε ≤ B ∧ B ≤ s * ε) ∧
      (ε ≤ C ∧ C ≤ s * ε) ∧
      (ε / s ≤ D ∧ D ≤ s ^ 2 * ε) := by
  rcases exists_raw_nonCauchy_indices hd hinj h1 h2 hnc with
    ⟨ε₀, hε₀, m₀, n₀, hidx, hA_lb, hA_ub, hB_ub, hC_ub, hD_ub⟩
  let M : ℝ := (2 * s + 3 * s ^ 2) * ε₀
  let v : ℕ → Fin 4 → ℝ := fun k i ↦
    match i with
    | 0 => d (x (m₀ k)) (x (n₀ k))
    | 1 => d (x (n₀ k)) (x (m₀ k + 1))
    | 2 => d (x (m₀ k)) (x (n₀ k + 1))
    | 3 => d (x (m₀ k + 1)) (x (n₀ k + 1))
  have hv_mem : ∀ k, v k ∈ Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc 0 M) := by
    intro k i _
    fin_cases i
    · exact ⟨hd.nonneg _ _, hA_ub k⟩
    · exact ⟨hd.nonneg _ _, hB_ub k⟩
    · exact ⟨hd.nonneg _ _, hC_ub k⟩
    · exact ⟨hd.nonneg _ _, hD_ub k⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc 0 M)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rcases hcomp.tendsto_subseq hv_mem with ⟨L, _, φ, hφ_mono, hφ_tend⟩
  let m : ℕ → ℕ := fun k ↦ m₀ (φ k)
  let n : ℕ → ℕ := fun k ↦ n₀ (φ k)
  have hm_ge : ∀ k, k + 1 ≤ m k :=
    fun k ↦ (Nat.succ_le_succ (hφ_mono.id_le k)).trans (hidx (φ k)).1
  have hmn_gap : ∀ k, m k + 3 ≤ n k := fun k ↦ (hidx (φ k)).2
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hm_ge k)) tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ (Nat.le_succ k).trans ((hm_ge k).trans (by have := hmn_gap k; omega)))
      tendsto_id
  have hm_s1 : Tendsto (fun k ↦ d (x (m k)) (x (m k + 1))) atTop (nhds 0) := h1.comp hm_top
  have hm_s1' : Tendsto (fun k ↦ d (x (m k + 1)) (x (m k + 2))) atTop (nhds 0) :=
    (h1.comp (tendsto_add_atTop_nat 1)).comp hm_top
  have hm_s2 : Tendsto (fun k ↦ d (x (m k)) (x (m k + 2))) atTop (nhds 0) := h2.comp hm_top
  have hn_s1 : Tendsto (fun k ↦ d (x (n k)) (x (n k + 1))) atTop (nhds 0) := h1.comp hn_top
  have hn_s1' : Tendsto (fun k ↦ d (x (n k + 1)) (x (n k + 2))) atTop (nhds 0) :=
    (h1.comp (tendsto_add_atTop_nat 1)).comp hn_top
  have hn_s2 : Tendsto (fun k ↦ d (x (n k)) (x (n k + 2))) atTop (nhds 0) := h2.comp hn_top
  have hcoord := tendsto_pi_nhds.mp hφ_tend
  have hA : Tendsto (fun k ↦ d (x (m k)) (x (n k))) atTop (nhds (L 0)) := hcoord 0
  have hB : Tendsto (fun k ↦ d (x (n k)) (x (m k + 1))) atTop (nhds (L 1)) := hcoord 1
  have hC : Tendsto (fun k ↦ d (x (m k)) (x (n k + 1))) atTop (nhds (L 2)) := hcoord 2
  have hD : Tendsto (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop (nhds (L 3)) := hcoord 3
  have hAB : L 0 ≤ s * L 1 := limit_le_mul_of_quad hA hB hm_s2 hm_s1' fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k) (j := n k) (u := m k + 2) (v := m k + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (m k + 2)) (x (m k + 1)), hd.symm (x (m k + 1)) (x (n k))] at hq
    linarith
  have hBA : L 1 ≤ s * L 0 := limit_le_mul_of_quad hB hA hm_s2 hm_s1' fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := n k) (j := m k + 1) (u := m k) (v := m k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n k)) (x (m k)), hd.symm (x (m k + 2)) (x (m k + 1))] at hq
    linarith
  have hAC : L 0 ≤ s * L 2 := limit_le_mul_of_quad hA hC hn_s1' hn_s2 fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k) (j := n k) (u := n k + 1) (v := n k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n k + 2)) (x (n k))] at hq
    linarith
  have hCA : L 2 ≤ s * L 0 := limit_le_mul_of_quad hC hA hn_s2 hn_s1' fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k) (j := n k + 1) (u := n k) (v := n k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n k + 2)) (x (n k + 1))] at hq
    linarith
  have hBC : L 1 ≤ s * L 2 := limit_le_mul_of_quad hB hC hn_s1 hm_s1 fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := n k) (j := m k + 1) (u := n k + 1) (v := m k)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n k + 1)) (x (m k))] at hq
    linarith
  have hCB : L 2 ≤ s * L 1 := limit_le_mul_of_quad hC hB hm_s1 hn_s1 fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k) (j := n k + 1) (u := m k + 1) (v := n k)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (m k + 1)) (x (n k))] at hq
    linarith
  have hAD : L 0 ≤ s * L 3 := limit_le_mul_of_quad hA hD hm_s1 hn_s1 fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k) (j := n k) (u := m k + 1) (v := n k + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (n k + 1)) (x (n k))] at hq
    linarith
  have hDA : L 3 ≤ s * L 0 := limit_le_mul_of_quad hD hA hm_s1 hn_s1 fun k ↦ by
    have := hmn_gap k
    have hq := quad_idx hd hinj (i := m k + 1) (j := n k + 1) (u := m k) (v := n k)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd.symm (x (m k + 1)) (x (m k))] at hq
    linarith
  have hA_ge : ε₀ ≤ L 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hA (Eventually.of_forall fun k ↦ hA_lb (φ k))
  have hA_pos : 0 < L 0 := hε₀.trans_le hA_ge
  have hs_pos : 0 < s := hd.pos
  have hs1 : 1 ≤ s := hd.one_le
  have hB_pos : 0 < L 1 := by
    by_contra! hle
    have : s * L 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle
    linarith
  have hC_pos : 0 < L 2 := by
    by_contra! hle
    have : s * L 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle
    linarith
  let ε : ℝ := min (L 0) (min (L 1) (L 2))
  have hε_pos : 0 < ε := lt_min hA_pos (lt_min hB_pos hC_pos)
  have hε_A : ε ≤ L 0 := min_le_left _ _
  have hε_B : ε ≤ L 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_C : ε ≤ L 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_cases : ε = L 0 ∨ ε = L 1 ∨ ε = L 2 := by
    rcases min_choice (L 0) (min (L 1) (L 2)) with h0 | h12
    · exact Or.inl h0
    · rcases min_choice (L 1) (L 2) with h1' | h2'
      · exact Or.inr (Or.inl (h12.trans h1'))
      · exact Or.inr (Or.inr (h12.trans h2'))
  have hA_le : L 0 ≤ s * ε := by
    rcases hε_cases with h | h | h <;> rw [h] <;> nlinarith
  have hB_le : L 1 ≤ s * ε := by
    rcases hε_cases with h | h | h <;> rw [h] <;> nlinarith
  have hC_le : L 2 ≤ s * ε := by
    rcases hε_cases with h | h | h <;> rw [h] <;> nlinarith
  have hD_ge : ε / s ≤ L 3 := (div_le_iff₀ hs_pos).mpr (by linarith)
  have hD_le : L 3 ≤ s ^ 2 * ε := by nlinarith
  exact ⟨ε, hε_pos, L 0, L 1, L 2, L 3, m, n, fun k ↦ ⟨hm_ge k, hmn_gap k⟩,
    hA, hB, hC, hD, ⟨hε_A, hA_le⟩, ⟨hε_B, hB_le⟩, ⟨hε_C, hC_le⟩, ⟨hD_ge, hD_le⟩⟩

/-- Asymptotic subsequence lemma for injective non-Cauchy sequences in a $b$-rectangular metric
space with constant $s \ge 1$: if $(x_n)$ is injective, satisfies $d(x_n, x_{n+1}) \to 0$ and
$d(x_n, x_{n+2}) \to 0$, and is not Cauchy, then there exist $\varepsilon > 0$ and positive integer
index sequences $m, n : \mathbb{N} \to \mathbb{N}$ with $k + 1 \le m(k) < n(k)$ for all $k$ such
that all four cross-step distance sequences are bounded below and above and satisfy the asymptotic
chains $\varepsilon \le \liminf \le \limsup \le s\varepsilon$ (for $(m_k, n_k)$, $(n_k, m_k + 1)$,
and $(m_k, n_k + 1)$) and $\frac{\varepsilon}{s} \le \liminf \le \limsup \le s^2\varepsilon$ (for
$(m_k + 1, n_k + 1)$). -/
theorem IsRectangularBMetric.exists_nonCauchy_subseq {s : ℝ} {d : X → X → ℝ}
    (hd : IsRectangularBMetric s d) {x : ℕ → X}
    (hinj : Function.Injective x)
    (h1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    (h2 : Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0))
    (hnc : ¬ BMetric.IsCauchySeq d x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k + 1 ≤ m k ∧ m k < n k) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ d (x (m k)) (x (n k))) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ d (x (m k)) (x (n k))) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ d (x (n k)) (x (m k + 1))) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ d (x (n k)) (x (m k + 1))) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ d (x (m k)) (x (n k + 1))) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ d (x (m k)) (x (n k + 1))) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ d (x (m k + 1)) (x (n k + 1))) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ d (x (m k + 1)) (x (n k + 1))) ∧
      (ε ≤ liminf (fun k ↦ d (x (m k)) (x (n k))) atTop ∧
        liminf (fun k ↦ d (x (m k)) (x (n k))) atTop ≤
          limsup (fun k ↦ d (x (m k)) (x (n k))) atTop ∧
        limsup (fun k ↦ d (x (m k)) (x (n k))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ∧
        liminf (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ≤
          limsup (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ∧
        limsup (fun k ↦ d (x (n k)) (x (m k + 1))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x (m k)) (x (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x (m k + 1)) (x (n k + 1))) atTop ≤ s ^ 2 * ε) := by
  rcases hd.exists_tendsto_nonCauchy_subseq hinj h1 h2 hnc with
    ⟨ε, hε, A, B, C, D, m, n, hidx, hA, hB, hC, hD,
      ⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hC1, hC2⟩, ⟨hD1, hD2⟩⟩
  refine ⟨ε, hε, m, n, fun k ↦ ⟨(hidx k).1, by have := (hidx k).2; omega⟩,
    hA.isBoundedUnder_ge, hA.isBoundedUnder_le,
    hB.isBoundedUnder_ge, hB.isBoundedUnder_le,
    hC.isBoundedUnder_ge, hC.isBoundedUnder_le,
    hD.isBoundedUnder_ge, hD.isBoundedUnder_le,
    ?_, ?_, ?_, ?_⟩
  · rw [hA.liminf_eq, hA.limsup_eq]
    exact ⟨hA1, le_rfl, hA2⟩
  · rw [hB.liminf_eq, hB.limsup_eq]
    exact ⟨hB1, le_rfl, hB2⟩
  · rw [hC.liminf_eq, hC.limsup_eq]
    exact ⟨hC1, le_rfl, hC2⟩
  · rw [hD.liminf_eq, hD.limsup_eq]
    exact ⟨hD1, le_rfl, hD2⟩

end NonCauchySubseq

end RectangularBMetric
