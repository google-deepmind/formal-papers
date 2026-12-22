/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents

/-!
# Runge Peak Polynomial Sequences and Planar Compact Exhaustions

This module develops polynomial peak constructions via Runge's polynomial approximation theorem
(`Complex.runge_polynomial_approx`) and planar compact exhaustions with connected complements via
Janiszewski's theorem (`TauCeti.janiszewski`), formalized under standard Lean axioms:

1. **Puncturing open preconnected planar sets**:
   `PaperLib.Complex.isPreconnected_sdiff_singleton_of_isOpen` removes an isolated point from an
   open preconnected subset $\Omega \subseteq \mathbb{C}$ while preserving preconnectedness.
2. **Runge peak polynomials, inductive peak sequences, and filled-hull sharpness**:
   `PaperLib.Complex.exists_polynomial_small_on_compact_large_at_point` produces a polynomial
   arbitrarily small on a compact set $K \subseteq \mathbb{C}$ and arbitrarily large at any point
   outside `TauCeti.filledHull K`; `PaperLib.Complex.exists_polynomial_peak_seq` constructs an
   inductive sequence of peaking polynomials dominating an arbitrary step-bound function of weighted
   prior compact-set suprema; and `PaperLib.Complex.norm_eval_le_of_mem_filledHull` proves by the
   maximum modulus principle that the off-hull hypothesis is sharp.
3. **Planar exhaustions around boundary-connected nowhere-dense sets**:
   `PaperLib.Complex.disjoint_filledHull_closure_of_isConnected_union_sphere` shows that subsets
   of $B(0, 1) \setminus S$ have filled hulls disjoint from $\overline{S}$ whenever
   $S \cup \partial B(0, 1)$ is connected, and
   `PaperLib.Complex.exists_runge_exhaustion_of_isPreconnected_compl_closure` builds compact
   exhaustions `G n` of $B(0, 1)$ together with a sequence `z n ∈ B(0, 1) \ S` accumulating at
   every point of $S$ and satisfying `z n ∉ TauCeti.filledHull (G n)`.

## Main declarations

* `PaperLib.Complex.isPreconnected_sdiff_singleton_of_isOpen`: removing a point from an open
  preconnected planar set leaves it preconnected.
* `PaperLib.Complex.exists_polynomial_small_on_compact_large_at_point`: Runge peak polynomial small
  on a compact set $K \subseteq \mathbb{C}$ and large at a point $a \notin \mathrm{filledHull}(K)$.
* `PaperLib.Complex.exists_polynomial_peak_seq`: inductive sequence of peaking polynomials
  dominating a general step-bound function of weighted prior compact-set bounds.
* `PaperLib.Complex.norm_eval_le_of_mem_filledHull`: maximum modulus bound on
  `TauCeti.filledHull K` for complex polynomials.
* `PaperLib.Complex.disjoint_filledHull_closure_of_isConnected_union_sphere`: filled hulls of
  subsets of $B(0, 1) \setminus S$ remain disjoint from $\overline{S}$ when
  $S \cup \partial B(0, 1)$ is connected.
* `PaperLib.Complex.exists_runge_exhaustion_of_isPreconnected_compl_closure`: compact exhaustion
  and accumulating off-hull sequence for a nonempty nowhere-dense relatively closed subset
  $S \subseteq B(0, 1)$ with $S \cup \partial B(0, 1)$ connected and $(\overline{S})^c$
  preconnected.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics **11**,
  Springer (1978), `doi:10.1007/978-1-4612-6313-5`.
* Dieter Gaier, *Lectures on Complex Approximation*, Birkhäuser, Boston (1987),
  `doi:10.1007/978-1-4612-4814-9`.
* Theodore W. Gamelin, *Complex Analysis*, Undergraduate Texts in Mathematics, Springer (2001),
  `doi:10.1007/978-0-387-21607-2`.
* Angkana Rüland and Mikko Salo, *Quantitative Runge Approximation and Inverse Problems*,
  International Mathematics Research Notices **2019** (2017), no. 20, 6216–6234,
  `doi:10.1093/imrn/rnx301`.
-/

public section

open _root_.Complex Bornology Filter Metric Polynomial Set Topology

namespace PaperLib.Complex

private lemma one_lt_rank_real_complex : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [_root_.Complex.rank_real_complex]
  norm_num

/-! ### Puncturing Open Preconnected Planar Sets -/

section PuncturedOpen

/-- Removing a single point from an open preconnected subset $\Omega \subseteq \mathbb{C}$ leaves
$\Omega \setminus \{a\}$ preconnected. -/
theorem isPreconnected_sdiff_singleton_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {a : ℂ} (ha : a ∈ Ω) :
    IsPreconnected (Ω \ {a}) := by
  classical
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hΩ_conn
  let a' : Ω := ⟨a, ha⟩
  have hcompl_pre : IsPreconnected ({a'}ᶜ : Set Ω) := by
    refine TauCeti.isPreconnected_compl_of_isDiscrete isClosed_singleton
      subsingleton_singleton.isDiscrete fun x hx U hU ↦ ?_
    rw [mem_singleton_iff] at hx
    subst hx
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior U))
    have haW : a ∈ W := by
      have ha_int : a' ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
      rw [← hW_eq] at ha_int
      exact ha_int
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter hW_open) a ⟨ha, haW⟩
    let V : Set Ω := ((↑) : Ω → ℂ) ⁻¹' ball a r
    refine ⟨V, (isOpen_ball.preimage continuous_subtypeVal).mem_nhds (mem_ball_self hr_pos),
      fun y hy ↦ ?_, ?_⟩
    · have hyW : (y : ℂ) ∈ W := (hball hy).2
      have hy_int : y ∈ interior U := by rwa [← hW_eq]
      exact interior_subset hy_int
    · have hconn_ball : IsConnected (ball a r \ {a}) :=
        TauCeti.isConnected_ball_sdiff_singleton one_lt_rank_real_complex a hr_pos
      have hsub_Ω : ball a r \ {a} ⊆ Ω := sdiff_subset.trans (hball.trans inter_subset_left)
      let j : ℂ → Ω := fun z ↦ if hz : z ∈ Ω then ⟨z, hz⟩ else a'
      have hj_cont : ContinuousOn j (ball a r \ {a}) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_induced_rng.mpr ?_
        have hcomp : ((↑) : Ω → ℂ) ∘ (ball a r \ {a}).domRestrict j = Subtype.val := by
          ext ⟨z, hz⟩
          simp [j, Set.domRestrict_apply, hsub_Ω hz]
        rw [hcomp]
        exact continuous_subtypeVal
      have himg : j '' (ball a r \ {a}) = V \ {a'} := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          simp only [j, dite_eq_left, hsub_Ω hz, Set.mem_sdiff, V]
          exact ⟨hz.1, fun h ↦ hz.2 (congrArg Subtype.val h)⟩
        · rintro ⟨hyV, hya⟩
          refine ⟨y.val, ⟨hyV, fun h ↦ hya (Subtype.ext h)⟩, ?_⟩
          simp [j, y.property]
      rw [← himg]
      exact hconn_ball.image j hj_cont
  have himg_compl : ((↑) : Ω → ℂ) '' ({a'}ᶜ : Set Ω) = Ω \ {a} := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hne, rfl⟩
      exact ⟨hw, fun h ↦ hne (Subtype.ext h)⟩
    · rintro ⟨hzΩ, hza⟩
      exact ⟨⟨z, hzΩ⟩, fun h ↦ hza (congrArg Subtype.val h), rfl⟩
  rw [← himg_compl]
  exact hcompl_pre.image _ continuous_subtypeVal.continuousOn

end PuncturedOpen

/-! ### Runge Peak Polynomials, Inductive Peak Sequences, and Filled-Hull Sharpness -/

section PeakPolynomials

/-- **Runge peak polynomial**: for any compact set $K \subseteq \mathbb{C}$, any point
$a \notin \mathrm{filledHull}(K)$, and any $\varepsilon > 0$ and $M \in \mathbb{R}$, there exists
a complex polynomial $P \in \mathbb{C}[X]$ satisfying $\|P(\zeta)\| < \varepsilon$ for all
$\zeta \in K$ and $M < \|P(a)\|$. -/
theorem exists_polynomial_small_on_compact_large_at_point {K : Set ℂ} (hK : IsCompact K)
    {a : ℂ} (ha : a ∉ TauCeti.filledHull K) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ P : ℂ[X], (∀ ζ ∈ K, ‖P.eval ζ‖ < ε) ∧ M < ‖P.eval a‖ := by
  classical
  let H : Set ℂ := TauCeti.filledHull K
  have hH_closed : IsClosed H := hK.isClosed.isClosed_filledHull
  have hH_bdd : IsBounded H := TauCeti.isBounded_filledHull.mpr hK.isBounded
  have hH_comp : IsCompact H := Metric.isCompact_of_isClosed_isBounded hH_closed hH_bdd
  have hH_compl_conn : IsConnected Hᶜ :=
    TauCeti.isConnected_compl_filledHull one_lt_rank_real_complex hK.isBounded
  let L : Set ℂ := H ∪ {a}
  have hL_comp : IsCompact L := hH_comp.union isCompact_singleton
  have hL_compl_eq : Lᶜ = Hᶜ \ {a} := by
    ext z
    simp [L, and_comm]
  have hL_compl_pre : IsPreconnected Lᶜ := by
    rw [hL_compl_eq]
    exact isPreconnected_sdiff_singleton_of_isOpen hH_closed.isOpen_compl
      hH_compl_conn.isPreconnected ha
  have hL_compl_unbdd : ¬ IsBounded Lᶜ := by
    intro hb
    have huni : IsBounded (univ : Set ℂ) := by
      have huniv : (univ : Set ℂ) = L ∪ Lᶜ := (union_compl_self L).symm
      rw [huniv]
      exact hL_comp.isBounded.union hb
    exact NormedSpace.unbounded_univ ℝ ℂ huni
  have hL_fill : TauCeti.filledHull L = L := TauCeti.filledHull_eq_self hL_compl_pre hL_compl_unbdd
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hH_closed.isOpen_compl a ha
  let U₁ : Set ℂ := (closedBall a (r / 2))ᶜ
  let U₂ : Set ℂ := ball a (r / 2)
  have hU₁_open : IsOpen U₁ := isClosed_closedBall.isOpen_compl
  have hU₂_open : IsOpen U₂ := isOpen_ball
  have hU_disj : Disjoint U₁ U₂ :=
    disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₁ (ball_subset_closedBall hz₂)
  have hH_sub_U₁ : H ⊆ U₁ := fun z hzH hzcl ↦ by
    have hz_ball : z ∈ ball a r :=
      closedBall_subset_ball (half_lt_self hr_pos) hzcl
    exact hball_sub hz_ball hzH
  have ha_mem_U₂ : a ∈ U₂ := mem_ball_self (half_pos hr_pos)
  let c : ℂ := ((max M 0 + 1 : ℝ) : ℂ)
  let U : Set ℂ := U₁ ∪ U₂
  let f : ℂ → ℂ := fun z ↦ if z ∈ U₂ then c else 0
  have hU_open : IsOpen U := hU₁_open.union hU₂_open
  have hLU : L ⊆ U := union_subset (hH_sub_U₁.trans subset_union_left)
    (singleton_subset_iff.mpr (Or.inr ha_mem_U₂))
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z hz
    rcases hz with hz₁ | hz₂
    · have hnhds : U₁ ∈ 𝓝 z := hU₁_open.mem_nhds hz₁
      have heq : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := Filter.mem_of_superset hnhds fun w hw ↦ by
        simp [f, disjoint_left.mp hU_disj hw]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq heq |>.differentiableWithinAt
    · have hnhds : U₂ ∈ 𝓝 z := hU₂_open.mem_nhds hz₂
      have heq : f =ᶠ[𝓝 z] fun _ ↦ c := Filter.mem_of_superset hnhds fun w hw ↦ by
        simp [f, hw]
      exact (differentiableAt_const c).congr_of_eventuallyEq heq |>.differentiableWithinAt
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨P, hP⟩ := runge_polynomial_approx hL_comp hL_fill hU_open hLU hf_diff hδ_pos
  refine ⟨P, fun ζ hζ ↦ ?_, ?_⟩
  · have hζH : ζ ∈ H := TauCeti.subset_filledHull hζ
    have hζU₁ : ζ ∈ U₁ := hH_sub_U₁ hζH
    have hfζ : f ζ = 0 := by simp [f, disjoint_left.mp hU_disj hζU₁]
    have hlt := hP ζ (Or.inl hζH)
    rw [hfζ, zero_sub, norm_neg] at hlt
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  · have hfa : f a = c := by simp [f, ha_mem_U₂]
    have hlt := hP a (Or.inr (mem_singleton a))
    rw [hfa] at hlt
    have hc_norm : ‖c‖ = max M 0 + 1 := by
      simp only [c, _root_.Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith [le_max_right M 0])
    have htri : ‖c‖ - ‖P.eval a‖ ≤ ‖c - P.eval a‖ := norm_sub_norm_le c (P.eval a)
    have hlt_half : ‖c - P.eval a‖ < 1 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
    linarith [le_max_left M 0]

/-- **Inductive Runge peak polynomial sequence**: given compact sets
$G_n, K_n \subseteq \mathbb{C}$, points $z_n \notin \mathrm{filledHull}(G_n)$, positive tolerances
$\varepsilon_n > 0$, real weights $w_k \in \mathbb{R}$, and a step-bound function
$M : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$, there exist polynomials $P_n \in \mathbb{C}[X]$ and
compact-set suprema $B_n \ge 0$ such that $\|P_n(\zeta)\| \le B_n$ on $K_n$,
$\|P_n(\zeta)\| < \varepsilon_n$ on $G_n$, and $M(n, \sum_{k < n} B_k w_k) < \|P_n(z_n)\|$. -/
theorem exists_polynomial_peak_seq {G K : ℕ → Set ℂ}
    (hG : ∀ n, IsCompact (G n)) (hK : ∀ n, IsCompact (K n))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∉ TauCeti.filledHull (G n))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (w : ℕ → ℝ) (M : ℕ → ℝ → ℝ) :
    ∃ (P : ℕ → ℂ[X]) (B : ℕ → ℝ),
      (∀ n, 0 ≤ B n) ∧
      (∀ n, ∀ ζ ∈ K n, ‖(P n).eval ζ‖ ≤ B n) ∧
      (∀ n, ∀ ζ ∈ G n, ‖(P n).eval ζ‖ < ε n) ∧
      (∀ n, M n (∑ k ∈ Finset.range n, B k * w k) < ‖(P n).eval (z n)‖) := by
  have hstep : ∀ (n : ℕ) (S : ℝ),
      ∃ (p : ℂ[X]) (b : ℝ), 0 ≤ b ∧
        (∀ ζ ∈ K n, ‖p.eval ζ‖ ≤ b) ∧
        (∀ ζ ∈ G n, ‖p.eval ζ‖ < ε n) ∧
        M n S < ‖p.eval (z n)‖ := by
    intro n S
    obtain ⟨p, hp_small, hp_large⟩ := exists_polynomial_small_on_compact_large_at_point
      (hG n) (hz n) (hε n) (M n S)
    by_cases hne : (K n).Nonempty
    · have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖p.eval ζ‖) (K n) :=
        p.continuous.norm.continuousOn
      obtain ⟨ζ₀, _, hζ₀_max⟩ := (hK n).exists_isMaxOn hne hcont
      exact ⟨p, ‖p.eval ζ₀‖, norm_nonneg _, fun ζ hζ ↦ hζ₀_max hζ, hp_small, hp_large⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨p, 0, le_rfl, fun ζ hζ ↦ ?_, hp_small, hp_large⟩
      rw [hne] at hζ
      exact False.elim hζ
  choose pNext bNext hb_nonneg hb_bound hp_small hp_large using hstep
  let seq : ℕ → ℂ[X] × ℝ × ℝ :=
    Nat.rec
      (let p₀ := pNext 0 0
       let b₀ := bNext 0 0
       (p₀, b₀, b₀ * w 0))
      (fun n prev ↦
       let S := prev.2.2
       let p := pNext (n + 1) S
       let b := bNext (n + 1) S
       (p, b, S + b * w (n + 1)))
  let P : ℕ → ℂ[X] := fun n ↦ (seq n).1
  let B : ℕ → ℝ := fun n ↦ (seq n).2.1
  let Sacc : ℕ → ℝ := fun n ↦ (seq n).2.2
  have hSacc : ∀ n, Sacc n = ∑ k ∈ Finset.range (n + 1), B k * w k := by
    intro n
    induction n with
    | zero =>
      simp [Sacc, B, seq]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  refine ⟨P, B, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hb_nonneg 0 0
    | succ n => exact hb_nonneg (n + 1) (Sacc n)
  · intro n ζ hζ
    cases n with
    | zero => exact hb_bound 0 0 ζ hζ
    | succ n => exact hb_bound (n + 1) (Sacc n) ζ hζ
  · intro n ζ hζ
    cases n with
    | zero => exact hp_small 0 0 ζ hζ
    | succ n => exact hp_small (n + 1) (Sacc n) ζ hζ
  · intro n
    cases n with
    | zero =>
      simpa [P, seq] using hp_large 0 0
    | succ n =>
      rw [← hSacc n]
      exact hp_large (n + 1) (Sacc n)

/-- **Maximum modulus on the filled hull**: if $K \subseteq \mathbb{C}$ is compact,
$a \in \mathrm{filledHull}(K)$, and a polynomial $P \in \mathbb{C}[X]$ satisfies
$\|P(\zeta)\| \le M$ for all $\zeta \in K$, then $\|P(a)\| \le M$. In particular, the off-hull
hypothesis $a \notin \mathrm{filledHull}(K)$ in
`PaperLib.Complex.exists_polynomial_small_on_compact_large_at_point` is sharp. -/
theorem norm_eval_le_of_mem_filledHull {K : Set ℂ} (hK : IsCompact K) {a : ℂ}
    (ha : a ∈ TauCeti.filledHull K) {P : ℂ[X]} {M : ℝ}
    (hP : ∀ ζ ∈ K, ‖P.eval ζ‖ ≤ M) : ‖P.eval a‖ ≤ M := by
  classical
  by_cases haK : a ∈ K
  · exact hP a haK
  · let D : Set ℂ := connectedComponentIn Kᶜ a
    have hD_bdd : IsBounded D := TauCeti.mem_filledHull_iff.mp ha
    have haD : a ∈ D := mem_connectedComponentIn haK
    have hfr_sub : frontier D ⊆ K := by
      simpa only [compl_compl] using
        TauCeti.frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl a
    have hP_diff : Differentiable ℂ (fun z : ℂ ↦ P.eval z) :=
      fun z ↦ (AnalyticOnNhd.eval_polynomial P z trivial).differentiableAt
    exact _root_.Complex.norm_le_of_forall_mem_frontier_norm_le hD_bdd
      hP_diff.differentiableOn.diffContOnCl (fun z hz ↦ hP z (hfr_sub hz))
      (subset_closure haD)

-- Sharpness check on the unit circle: `0 ∈ filledHull (sphere 0 1)` blocks peaking at `0`.
example (M : ℝ) :
    (0 : ℂ) ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) ∧
      ¬ ∃ P : ℂ[X], (∀ ζ ∈ sphere (0 : ℂ) 1, ‖P.eval ζ‖ ≤ M) ∧ M < ‖P.eval 0‖ := by
  have h0 : (0 : ℂ) ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
    rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    exact mem_closedBall_self zero_le_one
  refine ⟨h0, ?_⟩
  rintro ⟨P, hsmall, hlarge⟩
  have hle := norm_eval_le_of_mem_filledHull (isCompact_sphere (0 : ℂ) 1) h0 hsmall
  linarith

end PeakPolynomials

/-! ### Planar Compact Exhaustions with Connected Complements -/

section PlanarExhaustion

/-- If $S \subseteq B(0, 1)$ is relatively closed in $B(0, 1)$ and $S \cup \partial B(0, 1)$ is
connected, then for every subset $L \subseteq B(0, 1) \setminus S$, the filled hull
`TauCeti.filledHull L` is disjoint from $\overline{S}$. -/
theorem disjoint_filledHull_closure_of_isConnected_union_sphere {S L : Set ℂ}
    (hS_sub : S ⊆ ball (0 : ℂ) 1) (hS_rel : closure S ∩ ball (0 : ℂ) 1 = S)
    (hS_conn : IsConnected (S ∪ sphere (0 : ℂ) 1))
    (hL_sub : L ⊆ ball (0 : ℂ) 1 \ S) :
    Disjoint (TauCeti.filledHull L) (closure S) := by
  have hcl_sub : closure S ⊆ S ∪ sphere (0 : ℂ) 1 := by
    intro z hz
    have hz_clball : z ∈ closedBall (0 : ℂ) 1 :=
      closure_minimal (hS_sub.trans ball_subset_closedBall) isClosed_closedBall hz
    rw [mem_closedBall_zero_iff] at hz_clball
    rcases hz_clball.lt_or_eq with hlt | heq
    · have hzS : z ∈ S := by
        rw [← hS_rel]
        exact ⟨hz, mem_ball_zero_iff.mpr hlt⟩
      exact Or.inl hzS
    · exact Or.inr (mem_sphere_zero_iff_norm.mpr heq)
  let K : Set ℂ := S ∪ sphere (0 : ℂ) 1
  let E : Set ℂ := K ∪ (ball (0 : ℂ) 1)ᶜ
  have hK_disj_L : Disjoint K L := by
    refine disjoint_left.mpr fun z hzK hzL ↦ ?_
    have hz_ball : z ∈ ball (0 : ℂ) 1 := (hL_sub hzL).1
    have hz_notS : z ∉ S := (hL_sub hzL).2
    rcases hzK with hzS | hzsph
    · exact hz_notS hzS
    · rw [mem_sphere_zero_iff_norm] at hzsph
      rw [mem_ball_zero_iff] at hz_ball
      linarith
  have hE_sub_Lc : E ⊆ Lᶜ := by
    intro z hzE hzL
    rcases hzE with hzK | hzext
    · exact disjoint_left.mp hK_disj_L hzK hzL
    · exact hzext (hL_sub hzL).1
  have hext_pre : IsPreconnected (ball (0 : ℂ) 1)ᶜ := by
    have hcl_ext : (ball (0 : ℂ) 1)ᶜ = closure (closedBall (0 : ℂ) 1)ᶜ := by
      ext z
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]
      constructor
      · intro hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_cases h0 : z = 0
        · exfalso; rw [h0, norm_zero] at hz; linarith
        · let w : ℂ := ((1 + ε / 2 / ‖z‖ : ℝ) : ℂ) * z
          refine ⟨w, ?_, ?_⟩
          · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
            have hzn : 0 < ‖z‖ := norm_pos_iff.mpr h0
            have hpos : 0 < 1 + ε / 2 / ‖z‖ := by positivity
            rw [norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg hpos.le, add_mul, one_mul,
              div_mul_cancel₀ _ hzn.ne']
            linarith
          · rw [dist_eq_norm]
            have hsub : z - w = -(((ε / 2 / ‖z‖ : ℝ) : ℂ) * z) := by
              dsimp [w]; push_cast; ring
            have hzn : 0 < ‖z‖ := norm_pos_iff.mpr h0
            rw [hsub, norm_neg, norm_mul, _root_.Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
            linarith
      · intro hz
        have hsub : (closedBall (0 : ℂ) 1)ᶜ ⊆ (ball (0 : ℂ) 1)ᶜ :=
          compl_subset_compl.mpr ball_subset_closedBall
        have hz_mem : z ∈ (ball (0 : ℂ) 1)ᶜ :=
          closure_minimal hsub isOpen_ball.isClosed_compl hz
        simpa [mem_ball_zero_iff] using hz_mem
    rw [hcl_ext]
    exact (TauCeti.isPathConnected_compl_closedBall one_lt_rank_real_complex (0 : ℂ)
      1).isConnected.isPreconnected.closure
  have hE_pre : IsPreconnected E := by
    refine hS_conn.isPreconnected.union' ⟨1, ?_, ?_⟩ hext_pre
    · exact Or.inr (by simp)
    · simp
  have hE_unbdd : ¬ IsBounded E := by
    intro hb
    have huni : IsBounded (univ : Set ℂ) := by
      have huniv : (univ : Set ℂ) = ball (0 : ℂ) 1 ∪ (ball (0 : ℂ) 1)ᶜ :=
        (union_compl_self _).symm
      rw [huniv]
      exact isBounded_ball.union (hb.subset subset_union_right)
    exact NormedSpace.unbounded_univ ℝ ℂ huni
  refine disjoint_right.mpr fun x hx_cl hx_fill ↦ ?_
  have hxE : x ∈ E := Or.inl (hcl_sub hx_cl)
  have hE_comp : E ⊆ connectedComponentIn Lᶜ x :=
    hE_pre.subset_connectedComponentIn hxE hE_sub_Lc
  exact hE_unbdd ((TauCeti.mem_filledHull_iff.mp hx_fill).subset hE_comp)

private lemma inv_add_two_lt_of_inv_lt {η : ℝ} {N n : ℕ}
    (hη : 0 < η) (hN : 1 / η < (N : ℝ)) (hn : N ≤ n) :
    1 / ((n : ℝ) + 2) < η := by
  have hlt : 1 / η < (n : ℝ) + 2 :=
    lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  rw [div_lt_iff₀ hη] at hlt
  linarith

private lemma filledHull_union_closure_eq_self {L S : Set ℂ}
    (hL_comp : IsCompact L) (hcl_comp : IsCompact (closure S))
    (hS_compl_pre : IsPreconnected (closure S)ᶜ)
    (hH_disj : Disjoint (TauCeti.filledHull L) (closure S)) :
    TauCeti.filledHull (TauCeti.filledHull L ∪ closure S) =
      TauCeti.filledHull L ∪ closure S := by
  have hH_comp : IsCompact (TauCeti.filledHull L) :=
    Metric.isCompact_of_isClosed_isBounded hL_comp.isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr hL_comp.isBounded)
  have hG_comp : IsCompact (TauCeti.filledHull L ∪ closure S) := hH_comp.union hcl_comp
  have hGc_pre : IsPreconnected (TauCeti.filledHull L ∪ closure S)ᶜ := by
    have hH_conn : IsConnected (TauCeti.filledHull L)ᶜ :=
      TauCeti.isConnected_compl_filledHull one_lt_rank_real_complex hL_comp.isBounded
    intro u v hu hv hcov hne_u hne_v
    obtain ⟨a, haG, hau⟩ := hne_u
    obtain ⟨b, hbG, hbv⟩ := hne_v
    have haH : a ∈ (TauCeti.filledHull L)ᶜ := fun h ↦ haG (Or.inl h)
    have hbH : b ∈ (TauCeti.filledHull L)ᶜ := fun h ↦ hbG (Or.inl h)
    have haS : a ∈ (closure S)ᶜ := fun h ↦ haG (Or.inr h)
    have hbS : b ∈ (closure S)ᶜ := fun h ↦ hbG (Or.inr h)
    have habH : b ∈ connectedComponentIn (TauCeti.filledHull L)ᶜ a :=
      hH_conn.isPreconnected.subset_connectedComponentIn haH subset_rfl hbH
    have habS : b ∈ connectedComponentIn (closure S)ᶜ a :=
      hS_compl_pre.subset_connectedComponentIn haS subset_rfl hbS
    have hinter_pre : IsPreconnected (TauCeti.filledHull L ∩ closure S) := by
      rw [hH_disj.inter_eq]
      exact isPreconnected_empty
    have habG : b ∈ connectedComponentIn (TauCeti.filledHull L ∪ closure S)ᶜ a :=
      TauCeti.janiszewski hH_comp.isClosed isClosed_closure
        hH_comp.isBounded hcl_comp.isBounded hinter_pre habH habS
    have hcomp_inter : (connectedComponentIn (TauCeti.filledHull L ∪ closure S)ᶜ a ∩
        (u ∩ v)).Nonempty :=
      isPreconnected_connectedComponentIn u v hu hv
        ((connectedComponentIn_subset _ _).trans hcov)
        ⟨a, mem_connectedComponentIn haG, hau⟩
        ⟨b, habG, hbv⟩
    obtain ⟨w, hwC, hwu, hwv⟩ := hcomp_inter
    exact ⟨w, connectedComponentIn_subset _ _ hwC, hwu, hwv⟩
  have hGc_unbdd : ¬ IsBounded (TauCeti.filledHull L ∪ closure S)ᶜ := fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ <| by
      rw [show (univ : Set ℂ) = (TauCeti.filledHull L ∪ closure S) ∪
        (TauCeti.filledHull L ∪ closure S)ᶜ from (union_compl_self _).symm]
      exact hG_comp.isBounded.union hb
  exact TauCeti.filledHull_eq_self hGc_pre hGc_unbdd

private lemma exists_off_hull_near_point {S H : Set ℂ} {s : ℂ} {ε : ℝ}
    (hS_sub : S ⊆ ball (0 : ℂ) 1) (hS_nwd : IsNowhereDense S)
    (hH_closed : IsClosed H) (hH_disj : Disjoint H (closure S))
    (hsS : s ∈ S) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ ball (0 : ℂ) 1 \ S ∧ w ∉ H ∪ closure S ∧ dist w s < ε := by
  have hs_ball : s ∈ ball (0 : ℂ) 1 := hS_sub hsS
  have hs_notH : s ∉ H := disjoint_right.mp hH_disj (subset_closure hsS)
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ Hᶜ ∩ ball s ε) :=
    (isOpen_ball.inter hH_closed.isOpen_compl).inter isOpen_ball
  have hs_in : s ∈ ball (0 : ℂ) 1 ∩ Hᶜ ∩ ball s ε :=
    ⟨⟨hs_ball, hs_notH⟩, mem_ball_self hε⟩
  have hnot_sub : ¬ (ball (0 : ℂ) 1 ∩ Hᶜ ∩ ball s ε ⊆ closure S) := by
    intro hsub
    have hs_int : s ∈ interior (closure S) := interior_maximal hsub hopen hs_in
    rw [hS_nwd] at hs_int
    exact hs_int
  obtain ⟨w, hw_in, hw_not_cl⟩ := not_subset.mp hnot_sub
  refine ⟨w, ⟨hw_in.1.1, fun hwS ↦ hw_not_cl (subset_closure hwS)⟩, ?_, mem_ball.mp hw_in.2⟩
  rintro (hwH | hwcl)
  · exact hw_in.1.2 hwH
  · exact hw_not_cl hwcl

/-- **Runge compact exhaustion for a boundary-connected nowhere-dense subset**: let
$S \subseteq B(0, 1)$ be nonempty, nowhere dense, relatively closed in $B(0, 1)$, with
$S \cup \partial B(0, 1)$ connected and $(\overline{S})^c$ preconnected. Then there exist compact
sets $G_n \subseteq \mathbb{C}$ and points $z_n \in B(0, 1) \setminus S$ such that:
1. $z_n \notin \mathrm{filledHull}(G_n)$ for all $n$,
2. every point of $B(0, 1)$ eventually lies in $G_n$,
3. every point of $B(0, 1) \setminus S$ has an open ball eventually contained in $G_n$, and
4. the sequence $(z_n)$ accumulates at every point of $S$. -/
theorem exists_runge_exhaustion_of_isPreconnected_compl_closure {S : Set ℂ}
    (hS_ne : S.Nonempty) (hS_sub : S ⊆ ball (0 : ℂ) 1) (hS_nwd : IsNowhereDense S)
    (hS_rel : closure S ∩ ball (0 : ℂ) 1 = S)
    (hS_conn : IsConnected (S ∪ sphere (0 : ℂ) 1))
    (hS_compl_pre : IsPreconnected (closure S)ᶜ) :
    ∃ (G : ℕ → Set ℂ) (z : ℕ → ℂ),
      (∀ n, IsCompact (G n)) ∧
      (∀ n, z n ∈ ball (0 : ℂ) 1 \ S) ∧
      (∀ n, z n ∉ TauCeti.filledHull (G n)) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ∀ᶠ n in atTop, ζ ∈ G n) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1 \ S, ∃ r > 0, ∀ᶠ n in atTop, ball ζ r ⊆ G n) ∧
      (∀ z₀ ∈ S, ∀ δ > 0, ∀ N : ℕ, ∃ n ≥ N, z n ∈ ball z₀ δ) := by
  let L : ℕ → Set ℂ := fun n ↦
    closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ∩
      {ζ : ℂ | 1 / ((n : ℝ) + 2) ≤ infDist ζ (closure S)}
  let G : ℕ → Set ℂ := fun n ↦ TauCeti.filledHull (L n) ∪ closure S
  have hcl_bdd : IsBounded (closure S) :=
    (isBounded_ball.subset hS_sub).closure
  have hcl_comp : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hcl_bdd
  have hcl_ne : (closure S).Nonempty := hS_ne.closure
  have hL_comp : ∀ n, IsCompact (L n) := fun n ↦ by
    have hclosed : IsClosed {ζ : ℂ | 1 / ((n : ℝ) + 2) ≤ infDist ζ (closure S)} :=
      isClosed_le continuous_const (continuous_infDist_pt (closure S))
    exact (isCompact_closedBall (0 : ℂ) _).inter_right hclosed
  have hL_sub : ∀ n, L n ⊆ ball (0 : ℂ) 1 \ S := fun n ζ hζ ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 : ‖ζ‖ ≤ 1 - 1 / ((n : ℝ) + 2) := mem_closedBall_zero_iff.mp hζ.1
      linarith
    · intro hζS
      have h0 : infDist ζ (closure S) = 0 :=
        (isClosed_closure.mem_iff_infDist_zero hcl_ne).mp (subset_closure hζS)
      have hge : 1 / ((n : ℝ) + 2) ≤ infDist ζ (closure S) := hζ.2
      linarith
  have hH_comp : ∀ n, IsCompact (TauCeti.filledHull (L n)) := fun n ↦
    Metric.isCompact_of_isClosed_isBounded (hL_comp n).isClosed.isClosed_filledHull
      (TauCeti.isBounded_filledHull.mpr (hL_comp n).isBounded)
  have hG_comp : ∀ n, IsCompact (G n) := fun n ↦ (hH_comp n).union hcl_comp
  have hH_disj : ∀ n, Disjoint (TauCeti.filledHull (L n)) (closure S) := fun n ↦
    disjoint_filledHull_closure_of_isConnected_union_sphere hS_sub hS_rel hS_conn (hL_sub n)
  have hG_fill : ∀ n, TauCeti.filledHull (G n) = G n := fun n ↦
    filledHull_union_closure_eq_self (hL_comp n) hcl_comp hS_compl_pre (hH_disj n)
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hD_dense
    obtain ⟨s₀, hs₀⟩ := hS_ne
    exact hD_dense hs₀
  obtain ⟨d, hd_range⟩ := hD_count.exists_eq_range hD_ne
  have hd_mem : ∀ k, d k ∈ S := fun k ↦ hD_sub (hd_range ▸ mem_range_self k)
  have hchoose : ∀ n : ℕ, ∃ w : ℂ, w ∈ ball (0 : ℂ) 1 \ S ∧
      w ∉ G n ∧ dist w (d (Nat.unpair n).1) < 1 / ((n : ℝ) + 1) := fun n ↦
    exists_off_hull_near_point hS_sub hS_nwd (hH_comp n).isClosed (hH_disj n)
      (hd_mem (Nat.unpair n).1) (by positivity)
  choose z hz_mem hz_notG hz_dist using hchoose
  have hball_ev : ∀ ζ ∈ ball (0 : ℂ) 1 \ S, ∃ r > 0, ∀ᶠ n in atTop, ball ζ r ⊆ G n := by
    intro ζ ⟨hζ_ball, hζ_notS⟩
    have hζ_not_cl : ζ ∉ closure S := fun hcl ↦ hζ_notS (by rw [← hS_rel]; exact ⟨hcl, hζ_ball⟩)
    have hdist_pos : 0 < infDist ζ (closure S) :=
      (isClosed_closure.notMem_iff_infDist_pos hcl_ne).mp hζ_not_cl
    have hgap_pos : 0 < 1 - ‖ζ‖ := sub_pos.mpr (mem_ball_zero_iff.mp hζ_ball)
    let r : ℝ := min (1 - ‖ζ‖) (infDist ζ (closure S)) / 2
    have hr_pos : 0 < r := half_pos (lt_min hgap_pos hdist_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨r, hr_pos, Filter.eventually_atTop.mpr ⟨N, fun n hn w hw ↦ ?_⟩⟩
    have hinv : 1 / ((n : ℝ) + 2) < r := inv_add_two_lt_of_inv_lt hr_pos hN hn
    refine Or.inl (TauCeti.subset_filledHull ⟨?_, ?_⟩)
    · have hwn : ‖w‖ < ‖ζ‖ + r := by
        have htri := norm_sub_norm_le w ζ
        have hwζ : ‖w - ζ‖ < r := mem_ball_iff_norm.mp hw
        linarith
      rw [mem_closedBall_zero_iff]
      have hr2 : 2 * r ≤ 1 - ‖ζ‖ := by
        dsimp [r]; linarith [min_le_left (1 - ‖ζ‖) (infDist ζ (closure S))]
      linarith
    · have hinf_tri : infDist ζ (closure S) ≤ infDist w (closure S) + dist ζ w :=
        infDist_le_infDist_add_dist
      have hdist_wz : dist ζ w < r := by
        rw [dist_comm]
        exact mem_ball.mp hw
      have hr2 : 2 * r ≤ infDist ζ (closure S) := by
        dsimp [r]; linarith [min_le_right (1 - ‖ζ‖) (infDist ζ (closure S))]
      change 1 / ((n : ℝ) + 2) ≤ infDist w (closure S)
      linarith
  refine ⟨G, z, hG_comp, hz_mem, fun n ↦ by rw [hG_fill n]; exact hz_notG n, ?_, hball_ev, ?_⟩
  · intro ζ hζ
    by_cases hζS : ζ ∈ S
    · exact Filter.Eventually.of_forall fun n ↦ Or.inr (subset_closure hζS)
    · obtain ⟨r, hr_pos, hball⟩ := hball_ev ζ ⟨hζ, hζS⟩
      exact hball.mono fun n hn ↦ hn (mem_ball_self hr_pos)
  · intro z₀ hz₀ δ hδ N
    have hz₀_cl : z₀ ∈ closure D := hD_dense hz₀
    obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp hz₀_cl (δ / 2) (half_pos hδ)
    rw [hd_range] at hyD
    obtain ⟨k, rfl⟩ := hyD
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    let j : ℕ := max N M
    let n : ℕ := Nat.pair k j
    refine ⟨n, le_trans (le_max_left N M) (Nat.right_le_pair k j), ?_⟩
    rw [mem_ball]
    have hpair1 : (Nat.unpair n).1 = k := by simp [n, Nat.unpair_pair]
    have hzd : dist (z n) (d k) < 1 / ((n : ℝ) + 1) := by
      simpa [hpair1] using hz_dist n
    have hM_le_n : M ≤ n := le_trans (le_max_right N M) (Nat.right_le_pair k j)
    have hinv_lt : 1 / ((n : ℝ) + 1) < δ / 2 := by
      have hlt : 2 / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ n + 1))
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      rw [div_lt_iff₀ hδ] at hlt
      linarith
    calc dist (z n) z₀ ≤ dist (z n) (d k) + dist (d k) z₀ := dist_triangle _ _ _
      _ = dist (z n) (d k) + dist z₀ (d k) := by rw [dist_comm (d k) z₀]
      _ < δ / 2 + δ / 2 := add_lt_add (lt_trans hzd hinv_lt) hy_dist
      _ = δ := add_halves δ

-- Non-vacuity check: the radial slit `[0, 1)` satisfies all exhaustion hypotheses.
example :
    let S : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ z.im = 0}
    S.Nonempty ∧
      S ⊆ ball (0 : ℂ) 1 ∧
      IsNowhereDense S ∧
      closure S ∩ ball (0 : ℂ) 1 = S ∧
      IsConnected (S ∪ sphere (0 : ℂ) 1) ∧
      IsPreconnected (closure S)ᶜ := by
  intro S
  let I : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0}
  have hI_closed : IsClosed I := by
    have h1 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} :=
      isClosed_le continuous_const _root_.Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (1 : ℝ)} :=
      isClosed_le _root_.Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | z.im = (0 : ℝ)} :=
      isClosed_eq _root_.Complex.continuous_im continuous_const
    have hI_eq : I = {z : ℂ | (0 : ℝ) ≤ z.re} ∩
        ({z : ℂ | z.re ≤ (1 : ℝ)} ∩ {z : ℂ | z.im = 0}) := rfl
    rw [hI_eq]
    exact h1.inter (h2.inter h3)
  have hcl_eq : closure S = I := by
    refine Subset.antisymm (closure_minimal (fun z hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2⟩) hI_closed) ?_
    intro z hz
    rcases hz.2.1.lt_or_eq with hlt | heq
    · exact subset_closure ⟨hz.1, hlt, hz.2.2⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max 0 (1 - ε / 2)
      refine ⟨(t : ℂ), ⟨le_max_left _ _, ?_, by simp⟩, ?_⟩
      · simp only [_root_.Complex.ofReal_re]
        exact max_lt zero_lt_one (by linarith)
      · rw [dist_eq_norm]
        have hz_eq : z = (1 : ℂ) :=
          _root_.Complex.ext (by simpa using heq) (by simpa using hz.2.2)
        rw [hz_eq, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
          _root_.Complex.norm_real, Real.norm_eq_abs]
        have ht_le : t ≤ 1 := max_le zero_le_one (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr ht_le)]
        linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [S]⟩
  · intro z hz
    rw [mem_ball_zero_iff, _root_.Complex.norm_eq_sqrt_sq_add_sq, hz.2.2]
    have hsq : z.re ^ 2 + 0 ^ 2 < 1 ^ 2 := by nlinarith [hz.1, hz.2.1]
    calc Real.sqrt (z.re ^ 2 + 0 ^ 2) < Real.sqrt (1 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 1 := by simp
  · rw [IsNowhereDense, hcl_eq, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hmem : z + ((r / 2 : ℝ) : ℂ) * _root_.Complex.I ∈ I :=
      interior_subset (hball (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, _root_.Complex.norm_I, mul_one,
          _root_.Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith))
    have him0 : z.im = 0 := (interior_subset hz).2.2
    have him : (z + ((r / 2 : ℝ) : ℂ) * _root_.Complex.I).im = 0 := hmem.2.2
    simp [him0] at him
    linarith
  · rw [hcl_eq]
    ext z
    constructor
    · rintro ⟨⟨hre0, hre1, him0⟩, hball⟩
      refine ⟨hre0, ?_, him0⟩
      rw [mem_ball_zero_iff, _root_.Complex.norm_eq_sqrt_sq_add_sq, him0] at hball
      by_contra hge
      push Not at hge
      have hre_eq : z.re = 1 := le_antisymm hre1 hge
      rw [hre_eq] at hball
      norm_num at hball
    · intro hz
      refine ⟨⟨hz.1, hz.2.1.le, hz.2.2⟩, ?_⟩
      rw [mem_ball_zero_iff, _root_.Complex.norm_eq_sqrt_sq_add_sq, hz.2.2]
      have hsq : z.re ^ 2 + 0 ^ 2 < 1 ^ 2 := by nlinarith [hz.1, hz.2.1]
      calc Real.sqrt (z.re ^ 2 + 0 ^ 2) < Real.sqrt (1 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = 1 := by simp
  · have hS_union_eq : S ∪ sphere (0 : ℂ) 1 = I ∪ sphere (0 : ℂ) 1 := by
      ext z
      constructor
      · exact fun h ↦ h.imp (fun hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2⟩) id
      · rintro (⟨hre0, hre1, him0⟩ | hsph)
        · rcases hre1.lt_or_eq with hlt | heq
          · exact Or.inl ⟨hre0, hlt, him0⟩
          · refine Or.inr ?_
            have hz_eq : z = (1 : ℂ) :=
              _root_.Complex.ext (by simpa using heq) (by simpa using him0)
            rw [mem_sphere_zero_iff_norm, hz_eq]
            simp
        · exact Or.inr hsph
    rw [hS_union_eq]
    have hI_eq : I = _root_.Complex.ofReal '' Icc (0 : ℝ) 1 := by
      ext z
      constructor
      · intro hz
        exact ⟨z.re, ⟨hz.1, hz.2.1⟩, _root_.Complex.ext rfl hz.2.2.symm⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨ht0, ht1, rfl⟩
    have hI_conn : IsConnected I := by
      rw [hI_eq]
      exact (isConnected_Icc zero_le_one).image _ _root_.Complex.continuous_ofReal.continuousOn
    have hsph_conn : IsConnected (sphere (0 : ℂ) 1) :=
      isConnected_sphere one_lt_rank_real_complex (0 : ℂ) zero_le_one
    refine ⟨⟨1, Or.inr (by simp)⟩, hI_conn.isPreconnected.union' ⟨1, ?_, by simp⟩
      hsph_conn.isPreconnected⟩
    exact ⟨zero_le_one, le_rfl, rfl⟩
  · rw [hcl_eq]
    let H₁ : Set ℂ := {z : ℂ | 0 < z.im}
    let H₂ : Set ℂ := {z : ℂ | z.im < 0}
    let H₃ : Set ℂ := {z : ℂ | z.re < 0}
    let H₄ : Set ℂ := {z : ℂ | 1 < z.re}
    have hIc : Iᶜ = (H₁ ∪ H₃) ∪ (H₂ ∪ H₄) := by
      ext z
      simp only [I, H₁, H₂, H₃, H₄, mem_compl_iff, mem_union, mem_ofPred_eq]
      constructor
      · intro hz
        by_cases him : z.im = 0
        · by_cases hre0 : 0 ≤ z.re
          · by_cases hre1 : z.re ≤ 1
            · exact (hz ⟨hre0, hre1, him⟩).elim
            · exact Or.inr (Or.inr (lt_of_not_ge hre1))
          · exact Or.inl (Or.inr (lt_of_not_ge hre0))
        · rcases lt_or_gt_of_ne him with hlt | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl (Or.inl hgt)
      · rintro ((h | h) | (h | h)) ⟨hre0, hre1, him0⟩ <;> linarith
    have hH₁ : IsPreconnected H₁ :=
      (convex_halfSpace_gt _root_.Complex.imLm.isLinear 0).isPreconnected
    have hH₂ : IsPreconnected H₂ :=
      (convex_halfSpace_lt _root_.Complex.imLm.isLinear 0).isPreconnected
    have hH₃ : IsPreconnected H₃ :=
      (convex_halfSpace_lt _root_.Complex.reLm.isLinear 0).isPreconnected
    have hH₄ : IsPreconnected H₄ :=
      (convex_halfSpace_gt _root_.Complex.reLm.isLinear 1).isPreconnected
    have h13 : IsPreconnected (H₁ ∪ H₃) :=
      hH₁.union' ⟨(-1 : ℂ) + _root_.Complex.I, by simp [H₁], by simp [H₃]⟩ hH₃
    have h24 : IsPreconnected (H₂ ∪ H₄) :=
      hH₂.union' ⟨(2 : ℂ) - _root_.Complex.I, by simp [H₂], by norm_num [H₄]⟩ hH₄
    rw [hIc]
    exact h13.union'
      ⟨(-1 : ℂ) - _root_.Complex.I, Or.inr (by simp [H₃]), Or.inl (by simp [H₂])⟩ h24

end PlanarExhaustion

end PaperLib.Complex
