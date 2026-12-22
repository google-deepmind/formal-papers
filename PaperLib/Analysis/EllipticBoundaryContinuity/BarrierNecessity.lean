/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerRegularity
public import TauCeti.Analysis.PDE.Perron.Barrier

import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.HolderContinuity
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement

/-!
# Barrier Necessity for Wiener's Capacity Criterion

This module proves the necessity half of Wiener's criterion for classical harmonic barriers: if a
boundary point $x_0 \in \partial\Omega$ of a bounded open set $\Omega \subseteq \mathbb{R}^\iota$
($|\iota| \ge 3$) admits a Perron barrier (`TauCeti.IsBarrier`), then $\Omega$ satisfies Wiener's
capacity divergence condition at $x_0$ (`MeasureTheory.HasWienerConditionAt`).

## Proof outline

1. **Dyadic exhaustion with exterior measure density**: for each scale $h_m = 2^{-m}$, let $D_m$
   be the interior of the finite union of closed dyadic cubes of side $h_m$ contained in $\Omega$.
   Then $\overline{D_m} \subseteq \Omega$, every compact subset of $\Omega$ lies in $D_m$ for all
   large $m$, and each $D_m$ satisfies a uniform exterior measure density condition because every
   frontier point lies on an exterior dyadic cube whose open interior is disjoint from $D_m$.
2. **Harmonic approximations via Stampacchia regularity**: for the smooth compactly supported
   datum $g$ from `not_hasWienerConditionAt_exists_irregular_solution` (for the Laplacian $a = 1$),
   solve $-\Delta w_m = \Delta g$ in $W_0^{1,2}(D_m, \mu)$ using
   `exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity` to obtain a function
   $h_m = g + w_{m,c}$ continuous on $\overline{D_m}$, harmonic on $D_m$, and equal to $g$ on
   $\partial D_m$.
3. **Hilbert-space convergence and Perron comparison**: the zero-extensions of $w_m$ are orthogonal
   projections of $u - g \in W_0^{1,2}(\Omega, \mu)$ in the Dirichlet energy inner product, so
   $h_m \to u_h$ pointwise on $\Omega$ by the harmonic mean-value property. Every $s$ in the
   Perron family for $(\Omega, g)$ satisfies $s \le h_m + \varepsilon$ on $\partial D_m$ for large
   $m$, hence $s \le h_m + \varepsilon$ on $D_m$ by `SubharmonicOn.le_of_le_frontier`, yielding
   $\mathrm{perronSolution}\,\Omega\,g \le u_h$ on $\Omega$ and contradicting
   `tendsto_perronSolution_of_isBarrier`.

## Main declarations

* `TauCeti.PDE.exists_isBarrier_imp_hasWienerConditionAt`: existence of a classical harmonic
  barrier at $x_0 \in \partial\Omega$ implies Wiener's capacity divergence condition at $x_0$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace
open scoped Distributions NNReal ENNReal RealInnerProductSpace ContDiff

namespace TauCeti.PDE

/-! ### 1. Dyadic Cube Exhaustion with Exterior Measure Density -/

section DyadicExhaustion

variable {ι : Type*} [Fintype ι]

/-- Closed dyadic cube of side `2⁻¹ ^ m` indexed by `z : ι → ℤ`. -/
private def dyadicCube (m : ℕ) (z : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, (z i : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x i ∧ x i ≤ ((z i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m}

/-- Open dyadic cube of side `2⁻¹ ^ m` indexed by `z : ι → ℤ`. -/
private def dyadicOpenCube (m : ℕ) (z : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, (z i : ℝ) * (2 : ℝ)⁻¹ ^ m < x i ∧ x i < ((z i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m}

/-- Indices of closed dyadic cubes at scale `m` contained in `Omega`. -/
private def dyadicInside (Omega : Set (EuclideanSpace ℝ ι)) (m : ℕ) : Set (ι → ℤ) :=
  {z | dyadicCube m z ⊆ Omega}

/-- Union of all closed dyadic cubes at scale `m` contained in `Omega`. -/
private def dyadicUnion (Omega : Set (EuclideanSpace ℝ ι)) (m : ℕ) :
    Set (EuclideanSpace ℝ ι) :=
  ⋃ z ∈ dyadicInside Omega m, dyadicCube m z

/-- Interior of the dyadic union at scale `m`, forming an open exhaustion of `Omega`. -/
private def dyadicExhaustion (Omega : Opens (EuclideanSpace ℝ ι)) (m : ℕ) :
    Opens (EuclideanSpace ℝ ι) :=
  ⟨interior (dyadicUnion (Omega : Set (EuclideanSpace ℝ ι)) m), isOpen_interior⟩

omit [Fintype ι] in
private lemma isClosed_dyadicCube (m : ℕ) (z : ι → ℤ) :
    IsClosed (dyadicCube m z) := by
  have heq : dyadicCube m z = ⋂ i : ι,
      {x : EuclideanSpace ℝ ι |
        (z i : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x i ∧ x i ≤ ((z i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m} := by
    ext x; simp [dyadicCube]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ x i :=
    (EuclideanSpace.proj i).continuous
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

omit [Fintype ι] in
private lemma finite_dyadicInside [Finite ι] {Omega : Set (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded Omega) (m : ℕ) :
    (dyadicInside Omega m).Finite := by
  cases nonempty_fintype ι
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : EuclideanSpace ℝ ι)
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hh : 0 < h := pow_pos (by norm_num) m
  set M : ℤ := ⌈(|R| + 1) / h⌉ + 1
  have hsub : dyadicInside Omega m ⊆ Set.univ.pi (fun _ : ι ↦ Icc (-M) M) := by
    intro z hz i _
    let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (fun j ↦ (z j : ℝ) * h)
    have hx_cube : x ∈ dyadicCube m z := fun j ↦ by
      change (z j : ℝ) * h ≤ (z j : ℝ) * h ∧ (z j : ℝ) * h ≤ ((z j : ℝ) + 1) * h
      exact ⟨le_rfl, by linarith⟩
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ ι) R := hR (hz hx_cube)
    rw [mem_ball_zero_iff] at hx_ball
    have hcoord : |(z i : ℝ) * h| ≤ ‖x‖ := by
      simpa [x] using PiLp.norm_apply_le x i
    have habs : |(z i : ℝ)| * h < |R| + 1 := by
      calc |(z i : ℝ)| * h = |(z i : ℝ) * h| := by rw [abs_mul, abs_of_pos hh]
        _ ≤ ‖x‖ := hcoord
        _ < R := hx_ball
        _ ≤ |R| + 1 := by linarith [le_abs_self R]
    have hdiv : |(z i : ℝ)| < (|R| + 1) / h := (lt_div_iff₀ hh).mpr habs
    have hleM : |(z i : ℝ)| ≤ (M : ℝ) := by
      have hc : (|R| + 1) / h ≤ (⌈(|R| + 1) / h⌉ : ℝ) := Int.le_ceil _
      dsimp only [M]; push_cast; linarith
    have habs_le := abs_le.mp hleM
    exact ⟨by exact_mod_cast habs_le.1, by exact_mod_cast habs_le.2⟩
  exact (Set.Finite.pi fun _ ↦ finite_Icc (-M) M).subset hsub

omit [Fintype ι] in
private lemma isClosed_dyadicUnion [Finite ι] {Omega : Set (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded Omega) (m : ℕ) :
    IsClosed (dyadicUnion Omega m) := by
  cases nonempty_fintype ι
  exact (finite_dyadicInside hb m).isClosed_biUnion fun z _ ↦ isClosed_dyadicCube m z

omit [Fintype ι] in
private lemma dyadicExhaustion_le (Omega : Opens (EuclideanSpace ℝ ι)) (m : ℕ) :
    dyadicExhaustion Omega m ≤ Omega := by
  intro x hx
  have hx' : x ∈ dyadicUnion (Omega : Set _) m := interior_subset hx
  rcases mem_iUnion₂.mp hx' with ⟨z, hz, hxz⟩
  exact hz hxz

omit [Fintype ι] in
private lemma closure_dyadicExhaustion_subset [Finite ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ) :
    closure (dyadicExhaustion Omega m : Set (EuclideanSpace ℝ ι)) ⊆
      (Omega : Set (EuclideanSpace ℝ ι)) := by
  have h1 : closure (dyadicExhaustion Omega m : Set (EuclideanSpace ℝ ι)) ⊆
      dyadicUnion (Omega : Set (EuclideanSpace ℝ ι)) m :=
    closure_minimal interior_subset (isClosed_dyadicUnion hb m)
  refine h1.trans ?_
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨z, hz, hxz⟩
  exact hz hxz

private lemma norm_sub_le_sqrt_mul_of_mem_dyadicCube {m : ℕ} {z : ι → ℤ}
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ dyadicCube m z) (hy : y ∈ dyadicCube m z) :
    ‖x - y‖ ≤ Real.sqrt (Fintype.card ι) * (2 : ℝ)⁻¹ ^ m := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hh : 0 ≤ h := pow_nonneg (by norm_num) m
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : ι, ‖(x - y) i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * h ^ 2 := by
    calc ∑ i : ι, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : ι, h ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi : (z i : ℝ) * h ≤ x i ∧ x i ≤ ((z i : ℝ) + 1) * h := hx i
          have hyi : (z i : ℝ) * h ≤ y i ∧ y i ≤ ((z i : ℝ) + 1) * h := hy i
          have habs : |x i - y i| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (Fintype.card ι : ℝ) * h ^ 2 := by simp
  calc Real.sqrt (∑ i : ι, ‖(x - y) i‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι) * h := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh]

omit [Fintype ι] in
/-- Every compact subset of `Omega` lies in `dyadicExhaustion Omega m` for all large `m`. -/
private lemma exists_subset_dyadicExhaustion_of_isCompact [Finite ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKO : K ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ M : ℕ, ∀ m ≥ M, K ⊆ (dyadicExhaustion Omega m : Set (EuclideanSpace ℝ ι)) := by
  cases nonempty_fintype ι
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open Omega.isOpen hKO
  set C : ℝ := Real.sqrt (Fintype.card ι) + 1
  have hC : 0 < C := by positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ hC) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨M, fun m hm x hxK ↦ ?_⟩
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hh : 0 < h := pow_pos (by norm_num) m
  have hCh_lt : C * h < δ := by
    have hpow : h ≤ (2 : ℝ)⁻¹ ^ M := pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    calc C * h ≤ C * (2 : ℝ)⁻¹ ^ M := mul_le_mul_of_nonneg_left hpow hC.le
      _ < C * (δ / C) := mul_lt_mul_of_pos_left hM hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  change x ∈ interior (dyadicUnion (Omega : Set (EuclideanSpace ℝ ι)) m)
  rw [mem_interior]
  refine ⟨ball x h, ?_, isOpen_ball, mem_ball_self hh⟩
  intro y hy
  let z : ι → ℤ := fun i ↦ ⌊y i / h⌋
  have hy_cube : y ∈ dyadicCube m z := fun i ↦ by
    have hfl := Int.floor_le (y i / h)
    have hlt := Int.lt_floor_add_one (y i / h)
    exact ⟨(le_div_iff₀ hh).mp hfl, ((div_lt_iff₀ hh).mp hlt).le⟩
  have hz_in : z ∈ dyadicInside (Omega : Set _) m := by
    intro w hw
    have hwy := norm_sub_le_sqrt_mul_of_mem_dyadicCube hw hy_cube
    have hyx : dist y x < h := mem_ball.mp hy
    have hwx : dist w x < δ := by
      calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ = ‖w - y‖ + dist y x := by rw [dist_eq_norm]
        _ < Real.sqrt (Fintype.card ι) * h + h := add_lt_add_of_le_of_lt hwy hyx
        _ = C * h := by dsimp only [C]; ring
        _ < δ := hCh_lt
    exact hthick (mem_thickening_iff.mpr ⟨x, hxK, hwx⟩)
  exact mem_iUnion₂.mpr ⟨z, hz_in, hy_cube⟩

omit [Fintype ι] in
/-- Every frontier point of `dyadicExhaustion Omega m` lies in a closed dyadic cube outside
`dyadicInside Omega m`. -/
private lemma exists_exterior_dyadicCube_of_mem_frontier [Finite ι] [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {m : ℕ} {y : EuclideanSpace ℝ ι}
    (hy : y ∈ frontier (dyadicExhaustion Omega m : Set (EuclideanSpace ℝ ι))) :
    ∃ z : ι → ℤ, y ∈ dyadicCube m z ∧ z ∉ dyadicInside (Omega : Set _) m := by
  cases nonempty_fintype ι
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hh : 0 < h := pow_pos (by norm_num) m
  by_contra hall
  push Not at hall
  let gap : ι → ℝ := fun i ↦
    if y i = (⌊y i / h⌋ : ℝ) * h then h / 2
    else min (y i - (⌊y i / h⌋ : ℝ) * h) (((⌊y i / h⌋ : ℝ) + 1) * h - y i)
  have hgap_pos : ∀ i : ι, 0 < gap i := by
    intro i
    dsimp only [gap]
    split_ifs with heq
    · positivity
    · have hle : (⌊y i / h⌋ : ℝ) * h ≤ y i := (le_div_iff₀ hh).mp (Int.floor_le (y i / h))
      have hlt : y i < ((⌊y i / h⌋ : ℝ) + 1) * h :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y i / h))
      have hgt : (⌊y i / h⌋ : ℝ) * h < y i := lt_of_le_of_ne hle (Ne.symm heq)
      exact lt_min (sub_pos.mpr hgt) (sub_pos.mpr hlt)
  set δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty gap) / 2
  have hδ_pos : 0 < δ := by
    have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty gap :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hgap_pos i
    positivity
  have hball_sub : ball y δ ⊆ dyadicUnion (Omega : Set _) m := by
    intro x hx
    let z : ι → ℤ := fun i ↦ ⌊x i / h⌋
    have hx_cube : x ∈ dyadicCube m z := fun i ↦
      ⟨(le_div_iff₀ hh).mp (Int.floor_le (x i / h)),
        ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i / h))).le⟩
    have hy_cube : y ∈ dyadicCube m z := by
      intro i
      have hdist : |x i - y i| < gap i := by
        have h1 : |x i - y i| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        have h2 : ‖x - y‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hx
        have h3 : δ < gap i := by
          have hinf : Finset.univ.inf' Finset.univ_nonempty gap ≤ gap i :=
            Finset.inf'_le gap (Finset.mem_univ i)
          dsimp only [δ]; linarith [hgap_pos i]
        linarith
      set k : ℤ := ⌊y i / h⌋
      dsimp only [gap] at hdist
      split_ifs at hdist with heq
      · have hlow : ((k - 1 : ℤ) : ℝ) * h < x i := by
          push_cast; linarith [(abs_lt.mp hdist).1]
        have hhi : x i < ((k + 1 : ℤ) : ℝ) * h := by
          push_cast; linarith [(abs_lt.mp hdist).2]
        have hzk1 : k - 1 ≤ z i := Int.le_floor.mpr ((lt_div_iff₀ hh).mpr hlow).le
        have hzk2 : z i < k + 1 := Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr hhi)
        have hcases : z i = k - 1 ∨ z i = k := by omega
        change (z i : ℝ) * h ≤ y i ∧ y i ≤ ((z i : ℝ) + 1) * h
        rcases hcases with hz1 | hz2
        · rw [hz1, heq]; push_cast; exact ⟨by linarith, by linarith⟩
        · rw [hz2, heq]; exact ⟨le_rfl, by linarith⟩
      · have hmin := lt_min_iff.mp hdist
        have hlow : (k : ℝ) * h < x i := by linarith [(abs_lt.mp hmin.1).1]
        have hhi : x i < ((k + 1 : ℤ) : ℝ) * h := by
          push_cast; linarith [(abs_lt.mp hmin.2).2]
        have hzk : z i = k := by
          have h1 : k ≤ z i := Int.le_floor.mpr ((lt_div_iff₀ hh).mpr hlow).le
          have h2 : z i < k + 1 := Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr hhi)
          omega
        rw [hzk]
        exact ⟨(le_div_iff₀ hh).mp (Int.floor_le (y i / h)),
          ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y i / h))).le⟩
    exact mem_iUnion₂.mpr ⟨z, hall z hy_cube, hx_cube⟩
  have hy_mem : y ∈ (dyadicExhaustion Omega m : Set _) :=
    mem_interior.mpr ⟨ball y δ, hball_sub, isOpen_ball, mem_ball_self hδ_pos⟩
  rw [(dyadicExhaustion Omega m).isOpen.frontier_eq] at hy
  exact hy.2 hy_mem

/-- Every `dyadicExhaustion Omega m` satisfies a uniform exterior measure density condition. -/
private lemma hasExteriorMeasureDensity_dyadicExhaustion [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (m : ℕ) :
    HasExteriorMeasureDensity mu (dyadicExhaustion Omega m : Set (EuclideanSpace ℝ ι))
      ((8 * Real.sqrt (Fintype.card ι))⁻¹ ^ Fintype.card ι) ((2 : ℝ)⁻¹ ^ m) := by
  set n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Fintype.card_pos : 0 < n))
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hh : 0 < h := pow_pos (by norm_num) m
  set θ₀ : ℝ := (8 * Real.sqrt n)⁻¹ ^ n
  have hθ₀ : 0 < θ₀ := by positivity
  rw [hasExteriorMeasureDensity_iff]
  refine ⟨hθ₀, hh, fun y hy ↦ ?_⟩
  rw [hasExteriorMeasureDensityAt_iff]
  refine ⟨hθ₀, hh, fun R hR hRh ↦ ?_⟩
  obtain ⟨z, hyz, hz_out⟩ := exists_exterior_dyadicCube_of_mem_frontier hy
  have hdisj : Disjoint (dyadicOpenCube m z) (dyadicExhaustion Omega m : Set _) := by
    rw [Set.disjoint_left]
    intro x hxO hxD
    rcases mem_iUnion₂.mp (interior_subset hxD) with ⟨w, hw, hxw⟩
    have hzw : z = w := by
      funext i
      have h1 := hxO i
      have h2 := hxw i
      have hzw1 : (z i : ℝ) < (w i : ℝ) + 1 := by
        have : (z i : ℝ) * h < ((w i : ℝ) + 1) * h := lt_of_lt_of_le h1.1 h2.2
        exact lt_of_mul_lt_mul_right this hh.le
      have hzw2 : (w i : ℝ) < (z i : ℝ) + 1 := by
        have : (w i : ℝ) * h < ((z i : ℝ) + 1) * h := lt_of_le_of_lt h2.1 h1.2
        exact lt_of_mul_lt_mul_right this hh.le
      have hi1 : z i < w i + 1 := by exact_mod_cast hzw1
      have hi2 : w i < z i + 1 := by exact_mod_cast hzw2
      omega
    exact hz_out (hzw ▸ hw)
  set ρ : ℝ := R / (8 * Real.sqrt n)
  have hρ : 0 < ρ := by positivity
  let c : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun i ↦
    if y i ≤ ((z i : ℝ) + 1 / 2) * h then y i + 2 * ρ else y i - 2 * ρ
  have hball_sub : ball c ρ ⊆ ball y R \ (dyadicExhaustion Omega m : Set _) := by
    intro x hx
    have hx_coord : ∀ i, |x i - c i| < ρ := fun i ↦ by
      have h1 : |x i - c i| ≤ ‖x - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i
      exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using mem_ball.mp hx)
    have hx_y : x ∈ ball y R := by
      rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : ι, ‖(x - y) i‖ ^ 2 < (n : ℝ) * (3 * ρ) ^ 2 := by
        have hlt : ∀ i : ι, ‖(x - y) i‖ ^ 2 < (3 * ρ) ^ 2 := fun i ↦ by
          have hcy : |c i - y i| = 2 * ρ := by
            have hci : c i =
                if y i ≤ ((z i : ℝ) + 1 / 2) * h then y i + 2 * ρ else y i - 2 * ρ := rfl
            rw [hci]
            split_ifs <;> simp [abs_of_pos hρ]
          have hxy : |x i - y i| < 3 * ρ := by
            have := abs_add_le (x i - c i) (c i - y i)
            have h1 := hx_coord i
            have h2 : (x i - c i) + (c i - y i) = x i - y i := by ring
            rw [h2, hcy] at this
            linarith
          have hnn : 0 ≤ |x i - y i| := abs_nonneg _
          simpa [Real.norm_eq_abs] using pow_lt_pow_left₀ hxy hnn two_ne_zero
        calc ∑ i : ι, ‖(x - y) i‖ ^ 2
            < ∑ _i : ι, (3 * ρ) ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                (fun i _ ↦ hlt i)
          _ = (n : ℝ) * (3 * ρ) ^ 2 := by simp [n]
      have hR_eq : Real.sqrt ((n : ℝ) * (3 * ρ) ^ 2) = 3 * R / 8 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        dsimp only [ρ]
        have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hs]
      calc Real.sqrt (∑ i : ι, ‖(x - y) i‖ ^ 2)
          < Real.sqrt ((n : ℝ) * (3 * ρ) ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
        _ = 3 * R / 8 := hR_eq
        _ < R := by linarith
    have hx_open : x ∈ dyadicOpenCube m z := by
      intro i
      have h3ρ : 3 * ρ < h / 2 := by
        have h1 : R / (8 * Real.sqrt n) ≤ h / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have h2 : 3 * (R / (8 * Real.sqrt n)) ≤ 3 * (h / 8) := by linarith
        dsimp only [ρ]
        linarith
      have hyi : (z i : ℝ) * h ≤ y i ∧ y i ≤ ((z i : ℝ) + 1) * h := hyz i
      have hxi := abs_lt.mp (hx_coord i)
      have hci : c i = if y i ≤ ((z i : ℝ) + 1 / 2) * h then y i + 2 * ρ else y i - 2 * ρ := rfl
      rw [hci] at hxi
      change (z i : ℝ) * h < x i ∧ x i < ((z i : ℝ) + 1) * h
      split_ifs at hxi with hmid
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    exact ⟨hx_y, Set.disjoint_left.mp hdisj hx_open⟩
  have hmeas_ball : mu.real (ball c ρ) = θ₀ * mu.real (ball y R) := by
    rw [measureReal_def, measureReal_def,
      Measure.addHaar_ball_of_pos mu c hρ, Measure.addHaar_ball_of_pos mu y hR,
      finrank_euclideanSpace, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    dsimp only [θ₀, ρ, n]
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [← hmeas_ball]
  exact measureReal_mono hball_sub ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne

end DyadicExhaustion

/-! ### 2. Harmonic Approximations on `dyadicExhaustion` and Hilbert Convergence -/

section HarmonicApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private lemma energyFormH1_one_self_le_norm_sq {Omega : Opens (EuclideanSpace ℝ ι)}
    (u : W1p mu Omega 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 u u ≤ ‖u‖ ^ 2 := by
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u) 2

/-- On each exhaustion domain `D_m`, construct a weak `W^{1,2}_0(D_m)` correction `w_m` and
continuous harmonic representative `h_m` agreeing with `g` on `frontier D_m`. -/
private lemma exists_harmonic_approx_on_dyadicExhaustion [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {g : EuclideanSpace ℝ ι → ℝ} {gw : W1p mu Omega 2}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgw_ae : g =ᵐ[mu.restrict Omega] W1p.value gw) (m : ℕ) :
    let D := dyadicExhaustion Omega m
    have hD_le : D ≤ Omega := dyadicExhaustion_le Omega m
    ∃ (w_m : W1p0 mu D 2) (h_m : EuclideanSpace ℝ ι → ℝ),
      HarmonicOnNhd h_m (D : Set (EuclideanSpace ℝ ι)) ∧
      Continuous h_m ∧
      EqOn h_m g (frontier (D : Set (EuclideanSpace ℝ ι))) ∧
      h_m =ᵐ[mu.restrict D]
        W1p.value (W1p.restrictL hD_le gw + (w_m : W1p mu D 2)) ∧
      ∀ v : W1p0 mu D 2,
        energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
          (W1p.restrictL hD_le gw + (w_m : W1p mu D 2)) (v : W1p mu D 2) = 0 := by
  intro D hD_le
  have hDb : Bornology.IsBounded (D : Set _) := hb.subset hD_le
  have hdens := hasExteriorMeasureDensity_dyadicExhaustion mu Omega m
  set r_exp : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  have hr1 : 1 < r_exp := by
    dsimp only [r_exp]; exact_mod_cast (by omega : 1 < Fintype.card ι)
  have hrn : (Fintype.card ι : ℝ) < 2 * (r_exp : ℝ) := by
    dsimp only [r_exp]; push_cast; linarith [show (3 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  obtain ⟨_, _, _, _, _, _, _, hsolve⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity (mu := mu) (Omega := D)
      hDb hdens hr1 hrn one_pos le_rfl
  let f : EuclideanSpace ℝ ι → ℝ := divMatrixGradient (fun _ ↦ (1 : Matrix ι ι ℝ)) g
  have hf_cont : ContinuousOn f (closure (D : Set _)) := by
    have hcont_univ : ContinuousOn f (⊤ : Opens (EuclideanSpace ℝ ι)) :=
      continuousOn_divMatrixGradient (A := 1) ((hg_cd.of_le (by simp)).contDiffOn)
    exact hcont_univ.mono (subset_univ _)
  have hf_memLp : MemLp f r_exp (mu.restrict D) := by
    have _ : IsFiniteMeasure (mu.restrict (D : Set _)) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    obtain ⟨M, hM⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hf_cont
    refine MemLp.of_bound
      ((hf_cont.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet) M ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact hM x (subset_closure hx)
  obtain ⟨_, w_m, w_mc, hw_eq, hw_rep, _, _⟩ :=
    hsolve (uniformlyEllipticOn_const_one_one (n := ι) (D : Set (EuclideanSpace ℝ ι)))
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hf_memLp
  let g_D : W1p mu D 2 := W1p.restrictL hD_le gw
  have hgD_ae : W1p.value g_D =ᵐ[mu.restrict D] g := by
    filter_upwards [W1p.value_restrictL_ae hD_le gw,
      ae_restrict_of_ae_restrict_of_subset hD_le hgw_ae] with x h1 h2
    exact h1.trans h2.symm
  have hcoeff_D := memLp_energyIntegrand_of_elliptic (mu := mu) (B := D)
    (uniformlyEllipticOn_const_one_one (n := ι) (D : Set (EuclideanSpace ℝ ι)))
    aestronglyMeasurable_const
  have hharm_test : ∀ φ : 𝓓(D, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 (g_D + (w_m : W1p mu D 2))
        (W1p.ofTestFunctionₗ mu D 2 φ) = 0 := by
    intro φ
    rw [energyFormH1_add_left hcoeff_D]
    have hg2 : ContDiffOn ℝ 2 g D := (hg_cd.of_le (by simp)).contDiffOn
    have h1 := ContDiffOn.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
      (a := fun _ ↦ (1 : Matrix ι ι ℝ)) (hg2.of_le one_le_two)
      (fun _ ↦ hg2.matrixBilinearForm_gradient _) hgD_ae φ
    have h2 : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 (w_m : W1p mu D 2)
        (W1p.ofTestFunctionₗ mu D 2 φ) =
        ∫ x in D, f x * W1p.value (W1p.ofTestFunctionₗ mu D 2 φ) x ∂mu :=
      hw_eq ⟨W1p.ofTestFunctionₗ mu D 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have h3 : ∫ x in D, f x * W1p.value (W1p.ofTestFunctionₗ mu D 2 φ) x ∂mu =
        ∫ x in D, φ x * f x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := D) (p := 2) φ] with x hx
      rw [hx, mul_comm]
    rw [h1, h2, h3, neg_add_cancel]
  have hharm_all : ∀ v : W1p0 mu D 2,
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 (g_D + (w_m : W1p mu D 2))
        (v : W1p mu D 2) = 0 := by
    intro v
    have hcl : IsClosed {u : W1p mu D 2 |
        energyFormH1L hcoeff_D (g_D + (w_m : W1p mu D 2)) u = 0} :=
      isClosed_eq (energyFormH1L hcoeff_D (g_D + (w_m : W1p mu D 2))).continuous continuous_const
    have hsub := w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ by
      change energyFormH1L hcoeff_D _ _ = 0
      rw [energyFormH1L_apply]
      exact hharm_test φ) v.property
    change energyFormH1L hcoeff_D _ _ = 0 at hsub
    rwa [energyFormH1L_apply] at hsub
  let h_m : EuclideanSpace ℝ ι → ℝ := fun x ↦ g x + w_mc x
  have hhm_cont : Continuous h_m := hg_cd.continuous.add hw_rep.continuous
  have hhm_ae : h_m =ᵐ[mu.restrict D] W1p.value (g_D + (w_m : W1p mu D 2)) := by
    filter_upwards [hgD_ae, (W1p0.isContinuousRepresentative_iff.mp hw_rep).2.2,
      W1p.value_add_ae g_D (w_m : W1p mu D 2)] with x hg1 hw1 hadd
    rw [hadd, Pi.add_apply, hg1, ← hw1]
  have hhm_harm : HarmonicOnNhd h_m (D : Set _) := by
    obtain ⟨h', hh', hae'⟩ :=
      exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero hharm_test
    have heq : EqOn h_m h' (D : Set _) :=
      Measure.eqOn_open_of_ae_eq (hhm_ae.trans hae') D.isOpen
        hhm_cont.continuousOn hh'.contDiffOn.continuousOn
    exact fun x hx ↦ (harmonicAt_congr_nhds
      (eventually_of_mem (D.isOpen.mem_nhds hx) heq)).mpr (hh' x hx)
  refine ⟨w_m, h_m, hhm_harm, hhm_cont, fun x hx ↦ ?_, hhm_ae, hharm_all⟩
  change g x + w_mc x = g x
  rw [hw_rep.eq_zero_on_frontier hx, add_zero]

omit [DecidableEq ι] in
/-- Extending a test function on a sub-open `U ≤ Omega` by zero in `W^{1,2}_0` recovers the same
test function on `Omega`. -/
private lemma extendByZeroL_ofTestFunction_eq
    {U Omega : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega)
    (φ : 𝓓(Omega, ℝ)) (hφ : tsupport φ ⊆ (U : Set (EuclideanSpace ℝ ι))) :
    (W1p0.extendByZeroL hU
      ⟨W1p.ofTestFunctionₗ mu U 2 ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ : W1p mu Omega 2) =
      W1p.ofTestFunctionₗ mu Omega 2 φ := by
  let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  let vU : W1p0 mu U 2 := ⟨W1p.ofTestFunctionₗ mu U 2 φU, W1p.ofTestFunctionₗ_mem_w1p0Submodule φU⟩
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := W1p0.value_extendByZeroL hU vU
  have h2 := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hU
    (W1p.value (W1p.ofTestFunctionₗ mu U 2 φU))
  have hφ_ae := W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := U) (p := 2) φU
  filter_upwards [h1 ▸ h2,
    W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φ,
    ae_restrict_of_ae (s := (Omega : Set (EuclideanSpace ℝ ι)))
      ((ae_restrict_iff' U.isOpen.measurableSet).mp hφ_ae)] with y hy1 hyO hyD
  rw [hy1, hyO]
  by_cases hy : y ∈ (U : Set (EuclideanSpace ℝ ι))
  · rw [indicator_of_mem hy, hyD hy]; rfl
  · rw [indicator_of_notMem hy]
    symm
    exact image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hφ ht)

/-- Pythagorean lower bound for the Dirichlet energy form: if `d ⊥ e`, then
`E(d, d) ≤ E(d + e, d + e)`. -/
private lemma energyFormH1_one_le_of_orth
    {Omega : Opens (EuclideanSpace ℝ ι)} {d e : W1p mu Omega 2}
    (hcoeff : MemLp (fun x : EuclideanSpace ℝ ι ↦
      energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Omega))
    (horth : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 d e = 0) :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 d d ≤
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 (d + e) (d + e) := by
  have hed0 : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 e d = 0 :=
    (energyFormH1_one_zero_zero_comm e d).trans horth
  have he0 : 0 ≤ energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 e e := by
    rw [energyFormH1_one_zero_zero_eq_inner]
    exact real_inner_self_nonneg
  rw [energyFormH1_add_left hcoeff, energyFormH1_add_right hcoeff,
    energyFormH1_add_right hcoeff, horth, hed0, add_zero, zero_add]
  linarith

/-- Energy projection convergence in `W^{1,2}_0(Omega)`: the dyadic Galerkin approximations
converge in `W^{1,2}` norm to the weak solution `u - gw`. -/
private lemma tendsto_harmonic_approx_norm_zero [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {gw u : W1p mu Omega 2}
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 u (v : W1p mu Omega 2) = 0)
    (w_seq : ∀ m, W1p0 mu (dyadicExhaustion Omega m) 2)
    (hw_harm : ∀ m (v : W1p0 mu (dyadicExhaustion Omega m) 2),
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        (W1p.restrictL (dyadicExhaustion_le Omega m) gw +
          (w_seq m : W1p mu (dyadicExhaustion Omega m) 2)) (v : W1p mu _ 2) = 0) :
    Tendsto
      (fun m ↦ ‖((⟨u - gw, hu_trace⟩ -
        W1p0.extendByZeroL (dyadicExhaustion_le Omega m) (w_seq m) :
          W1p0 mu Omega 2) : W1p mu Omega 2)‖)
      atTop (𝓝 0) := by
  let z : W1p0 mu Omega 2 := ⟨u - gw, hu_trace⟩
  let z_seq : ℕ → W1p0 mu Omega 2 :=
    fun m ↦ W1p0.extendByZeroL (dyadicExhaustion_le Omega m) (w_seq m)
  have hcoeff_O := memLp_energyIntegrand_of_elliptic (mu := mu) (B := Omega)
    (uniformlyEllipticOn_const_one_one (n := ι) (Omega : Set (EuclideanSpace ℝ ι)))
    aestronglyMeasurable_const
  obtain ⟨c₀, hc₀, hcoerc⟩ :=
    exists_poincare_coercive_constant (mu := mu) (Omega := Omega) hb.measure_lt_top.ne one_pos
  have hcoerc_1 : ∀ v : W1p0 mu Omega 2,
      c₀ * ‖(v : W1p mu Omega 2)‖ ^ 2 ≤ energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        (v : W1p mu Omega 2) (v : W1p mu Omega 2) := fun v ↦
    hcoerc (gamma := 0)
      (uniformlyEllipticOn_const_one_one (n := ι) (Omega : Set (EuclideanSpace ℝ ι)))
      aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) v
  have horth : ∀ m (v : W1p0 mu (dyadicExhaustion Omega m) 2),
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        ((z - z_seq m : W1p0 mu Omega 2) : W1p mu Omega 2)
        (W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v : W1p mu Omega 2) = 0 := by
    intro m v
    have hsplit : ((z - z_seq m : W1p0 mu Omega 2) : W1p mu Omega 2) =
        u - (gw + (z_seq m : W1p mu Omega 2)) := by
      change (u - gw) - (z_seq m : W1p mu Omega 2) = _
      abel
    rw [hsplit, energyFormH1_sub_left hcoeff_O,
      hu_harm (W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v), zero_sub, neg_eq_zero,
      ← energyFormH1_restrictL _ 0 0 (dyadicExhaustion_le Omega m), map_add,
      W1p0.restrictL_extendByZeroL]
    exact hw_harm m v
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hz_cl : (z : W1p mu Omega 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ mu Omega 2)) := by
    rw [← coe_w1p0Submodule]; exact z.property
  obtain ⟨_, ⟨φ, rfl⟩, hφ_dist⟩ :=
    Metric.mem_closure_iff.mp hz_cl (Real.sqrt c₀ * ε / 2) (by positivity)
  obtain ⟨M_φ, hM_φ⟩ := exists_subset_dyadicExhaustion_of_isCompact
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  refine ⟨M_φ, fun m hm ↦ ?_⟩
  let dm : W1p mu Omega 2 := ((z - z_seq m : W1p0 mu Omega 2) : W1p mu Omega 2)
  change dist ‖dm‖ 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let v_φm : W1p0 mu (dyadicExhaustion Omega m) 2 :=
    ⟨W1p.ofTestFunctionₗ mu (dyadicExhaustion Omega m) 2
        ⟨φ, φ.contDiff, φ.hasCompactSupport, hM_φ m hm⟩,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
  have hext_φ : (W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v_φm : W1p mu Omega 2) =
      W1p.ofTestFunctionₗ mu Omega 2 φ :=
    extendByZeroL_ofTestFunction_eq (dyadicExhaustion_le Omega m) φ (hM_φ m hm)
  let e : W1p mu Omega 2 :=
    (W1p0.extendByZeroL (dyadicExhaustion_le Omega m) (w_seq m - v_φm) : W1p mu Omega 2)
  have hsum_eq : (z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ = dm + e := by
    have hsub : W1p0.extendByZeroL (dyadicExhaustion_le Omega m) (w_seq m - v_φm) =
        z_seq m - W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v_φm :=
      map_sub (W1p0.extendByZeroL (dyadicExhaustion_le Omega m)) (w_seq m) v_φm
    have h1 : e = (z_seq m : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ := by
      calc e = ((z_seq m - W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v_φm :
              W1p0 mu Omega 2) : W1p mu Omega 2) := congrArg Subtype.val hsub
        _ = (z_seq m : W1p mu Omega 2) -
              (W1p0.extendByZeroL (dyadicExhaustion_le Omega m) v_φm : W1p mu Omega 2) := rfl
        _ = (z_seq m : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ := by rw [hext_φ]
    have h2 : dm = (z : W1p mu Omega 2) - (z_seq m : W1p mu Omega 2) := rfl
    rw [h1, h2]
    abel
  have hE_le : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 dm dm ≤
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        ((z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ)
        ((z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ) := by
    rw [hsum_eq]
    exact energyFormH1_one_le_of_orth hcoeff_O (horth m (w_seq m - v_φm))
  have hsq_le : c₀ * ‖dm‖ ^ 2 ≤
      ‖(z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ‖ ^ 2 :=
    (hcoerc_1 (z - z_seq m)).trans (hE_le.trans (energyFormH1_one_self_le_norm_sq _))
  have hdist_lt : ‖(z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ‖ <
      Real.sqrt c₀ * ε / 2 := by
    rwa [dist_eq_norm] at hφ_dist
  have h2 : (Real.sqrt c₀ * ε / 2) ^ 2 = c₀ * ε ^ 2 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hc₀.le]; ring
  have h3 : ‖(z : W1p mu Omega 2) - W1p.ofTestFunctionₗ mu Omega 2 φ‖ ^ 2 <
      c₀ * ε ^ 2 / 4 :=
    h2 ▸ pow_lt_pow_left₀ hdist_lt (norm_nonneg _) two_ne_zero
  have h4 : c₀ * ε ^ 2 / 4 < c₀ * ε ^ 2 := by
    have hpos : 0 < c₀ * ε ^ 2 := mul_pos hc₀ (sq_pos_of_pos hε)
    linarith
  have hlt_norm_sq : ‖dm‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left (hsq_le.trans_lt (h3.trans h4)) hc₀.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_norm_sq

/-- Pointwise convergence `h_m x → u_h x` on `Omega` from Dirichlet energy projection and the
harmonic mean-value property. -/
private lemma tendsto_harmonic_approx_pointwise [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {gw u : W1p mu Omega 2}
    (hu_trace : u - gw ∈ w1p0Submodule mu Omega 2)
    (hu_harm : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 u (v : W1p mu Omega 2) = 0)
    {u_h : EuclideanSpace ℝ ι → ℝ}
    (huh_harm : HarmonicOnNhd u_h (Omega : Set (EuclideanSpace ℝ ι)))
    (huh_ae : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] u_h)
    (w_seq : ∀ m, W1p0 mu (dyadicExhaustion Omega m) 2)
    (h_seq : ℕ → EuclideanSpace ℝ ι → ℝ)
    (hh_harm : ∀ m, HarmonicOnNhd (h_seq m) (dyadicExhaustion Omega m : Set _))
    (hh_ae : ∀ m, h_seq m =ᵐ[mu.restrict (dyadicExhaustion Omega m)]
      W1p.value (W1p.restrictL (dyadicExhaustion_le Omega m) gw +
        (w_seq m : W1p mu (dyadicExhaustion Omega m) 2)))
    (hw_harm : ∀ m (v : W1p0 mu (dyadicExhaustion Omega m) 2),
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
        (W1p.restrictL (dyadicExhaustion_le Omega m) gw +
          (w_seq m : W1p mu (dyadicExhaustion Omega m) 2)) (v : W1p mu _ 2) = 0)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))) :
    Tendsto (fun m ↦ h_seq m x) atTop (𝓝 (u_h x)) := by
  let z : W1p0 mu Omega 2 := ⟨u - gw, hu_trace⟩
  let z_seq : ℕ → W1p0 mu Omega 2 :=
    fun m ↦ W1p0.extendByZeroL (dyadicExhaustion_le Omega m) (w_seq m)
  let d_seq : ℕ → W1p mu Omega 2 :=
    fun m ↦ ((z - z_seq m : W1p0 mu Omega 2) : W1p mu Omega 2)
  have hnorm_tendsto : Tendsto (fun m ↦ ‖d_seq m‖) atTop (𝓝 0) :=
    tendsto_harmonic_approx_norm_zero (mu := mu) hb hu_trace hu_harm w_seq hw_harm
  obtain ⟨ρ, hρ, hcl_sub⟩ := nhds_basis_closedBall.mem_iff.mp (Omega.isOpen.mem_nhds hx)
  obtain ⟨M_B, hM_B⟩ := exists_subset_dyadicExhaustion_of_isCompact
    (isCompact_closedBall x ρ) hcl_sub
  have hB_pos : 0 < mu.real (ball x ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos mu x hρ).ne' measure_ball_lt_top.ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 2 with hη_def
  have hη : 0 < η := by positivity
  have hval_tend : Tendsto (fun m ↦ ‖d_seq m‖ ^ 2) atTop (𝓝 0) := by
    simpa using hnorm_tendsto.pow 2
  obtain ⟨M_n, hM_n⟩ := Metric.tendsto_atTop.mp hval_tend (4 * η ^ 2 * mu.real (ball x ρ))
    (by positivity)
  refine ⟨max M_B M_n, fun m hm ↦ ?_⟩
  let dm : W1p mu Omega 2 := d_seq m
  have hcl_Dm : closedBall x ρ ⊆ (dyadicExhaustion Omega m : Set _) :=
    hM_B m (le_of_max_le_left hm)
  have hB_Dm : ball x ρ ⊆ (dyadicExhaustion Omega m : Set _) :=
    ball_subset_closedBall.trans hcl_Dm
  have hB_Om : ball x ρ ⊆ (Omega : Set _) := ball_subset_closedBall.trans hcl_sub
  have hm_avg : h_seq m x = ⨍ y in ball x ρ, h_seq m y ∂mu :=
    ((hh_harm m).mono hcl_Dm).setAverage_ball_eq hρ |>.symm
  have hu_avg : u_h x = ⨍ y in ball x ρ, u_h y ∂mu :=
    (huh_harm.mono hcl_sub).setAverage_ball_eq hρ |>.symm
  have hdiff_ae : ∀ᵐ y ∂mu.restrict (ball x ρ),
      u_h y - h_seq m y = W1p.value dm y := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hB_Om huh_ae
    have h2 := ae_restrict_of_ae_restrict_of_subset hB_Dm (hh_ae m)
    have h3 := ae_restrict_of_ae_restrict_of_subset hB_Dm
      (W1p.value_add_ae (W1p.restrictL (dyadicExhaustion_le Omega m) gw)
        (w_seq m : W1p mu (dyadicExhaustion Omega m) 2))
    have h4 := ae_restrict_of_ae_restrict_of_subset hB_Dm
      (W1p.value_restrictL_ae (dyadicExhaustion_le Omega m) gw)
    have h5 : W1p.value (z_seq m : W1p mu Omega 2) =ᵐ[mu.restrict (ball x ρ)]
        W1p.value (w_seq m : W1p mu (dyadicExhaustion Omega m) 2) := by
      have hres := W1p.value_restrictL_ae (dyadicExhaustion_le Omega m)
        (z_seq m : W1p mu Omega 2)
      rw [W1p0.restrictL_extendByZeroL] at hres
      exact ae_restrict_of_ae_restrict_of_subset hB_Dm hres.symm
    have h6 := ae_restrict_of_ae_restrict_of_subset hB_Om
      (W1p.value_sub_ae (z : W1p mu Omega 2) (z_seq m : W1p mu Omega 2))
    have h7 := ae_restrict_of_ae_restrict_of_subset hB_Om (W1p.value_sub_ae u gw)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with y hy1 hy2 hy3 hy4 hy5 hy6 hy7
    have hdm_eq : dm = (z : W1p mu Omega 2) - (z_seq m : W1p mu Omega 2) := rfl
    rw [hdm_eq, hy6, Pi.sub_apply, show (z : W1p mu Omega 2) = u - gw from rfl, hy7, Pi.sub_apply,
      ← hy1, hy2, hy3, Pi.add_apply, hy4, hy5]
    ring
  have hval_int : IntegrableOn (fun y ↦ W1p.value dm y) (ball x ρ) mu := by
    have _ : IsFiniteMeasure (mu.restrict (ball x ρ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact ((Lp.memLp (W1p.value dm)).mono_measure
      (Measure.restrict_mono hB_Om le_rfl)).integrable one_le_two
  have hval_sq_int : IntegrableOn (fun y ↦ W1p.value dm y ^ 2) (ball x ρ) mu := by
    rw [IntegrableOn]
    simpa [Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (W1p.value dm)).mono_measure
        (Measure.restrict_mono hB_Om le_rfl)).norm.integrable_sq
  have hsub_eq : u_h x - h_seq m x = ⨍ y in ball x ρ, W1p.value dm y ∂mu := by
    rw [hu_avg, hm_avg, setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_sub, ← integral_sub
        (((huh_harm.mono hcl_sub).contDiffOn.continuousOn.integrableOn_compact
          (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall)
        ((((hh_harm m).mono hcl_Dm).contDiffOn.continuousOn.integrableOn_compact
          (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall),
      integral_congr_ae hdiff_ae]
  have hsq_bound : ∫ y in ball x ρ, W1p.value dm y ^ 2 ∂mu ≤ ‖dm‖ ^ 2 := by
    have hOm_sq : ∫ y in Omega, W1p.value dm y ^ 2 ∂mu = ‖W1p.value dm‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ sq _)
    have hOm_int : IntegrableOn (fun y ↦ W1p.value dm y ^ 2) Omega mu := by
      rw [IntegrableOn]
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (W1p.value dm)).norm.integrable_sq
    calc ∫ y in ball x ρ, W1p.value dm y ^ 2 ∂mu
        ≤ ∫ y in Omega, W1p.value dm y ^ 2 ∂mu :=
          setIntegral_mono_set hOm_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hB_Om)
      _ = ‖W1p.value dm‖ ^ 2 := hOm_sq
      _ ≤ ‖dm‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le dm) 2
  have hpoint : ∀ y, |W1p.value dm y| ≤ η + W1p.value dm y ^ 2 / (4 * η) := by
    intro y
    set t := |W1p.value dm y|
    have hsq : 0 ≤ (2 * η - t) ^ 2 := sq_nonneg _
    have htsq : t ^ 2 = W1p.value dm y ^ 2 := sq_abs _
    rw [← htsq]
    have hmul : 4 * η * t ≤ 4 * η * (η + t ^ 2 / (4 * η)) := by
      have : 4 * η * (η + t ^ 2 / (4 * η)) = 4 * η ^ 2 + t ^ 2 := by field_simp [hη.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hint_abs : ∫ y in ball x ρ, |W1p.value dm y| ∂mu ≤
      η * mu.real (ball x ρ) + ‖dm‖ ^ 2 / (4 * η) := by
    have h1 := integral_mono hval_int.abs
      ((integrableOn_const measure_ball_lt_top.ne).add (hval_sq_int.div_const (4 * η))) hpoint
    dsimp only [Pi.add_apply] at h1
    rw [integral_add (integrableOn_const measure_ball_lt_top.ne) (hval_sq_int.div_const _),
      setIntegral_const, smul_eq_mul, mul_comm, integral_div] at h1
    exact h1.trans (add_le_add_right (div_le_div_of_nonneg_right hsq_bound (by positivity)) _)
  have hdist_le : |h_seq m x - u_h x| ≤
      η + ‖dm‖ ^ 2 / (4 * η * mu.real (ball x ρ)) := by
    rw [abs_sub_comm, hsub_eq, setAverage_eq, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hB_pos)]
    calc (mu.real (ball x ρ))⁻¹ * |∫ y in ball x ρ, W1p.value dm y ∂mu|
        ≤ (mu.real (ball x ρ))⁻¹ * ∫ y in ball x ρ, |W1p.value dm y| ∂mu :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hB_pos.le)
      _ ≤ (mu.real (ball x ρ))⁻¹ * (η * mu.real (ball x ρ) + ‖dm‖ ^ 2 / (4 * η)) :=
          mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hB_pos.le)
      _ = η + ‖dm‖ ^ 2 / (4 * η * mu.real (ball x ρ)) := by
          field_simp [hB_pos.ne', hη.ne']
  have hsmall : ‖dm‖ ^ 2 < 4 * η ^ 2 * mu.real (ball x ρ) := by
    have h0 := hM_n m (le_of_max_le_right hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h0
  have hfrac : ‖dm‖ ^ 2 / (4 * η * mu.real (ball x ρ)) < η := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq]
  linarith [hη_def]

end HarmonicApprox

/-! ### 3. Perron Comparison and Barrier Necessity -/

section BarrierNecessity

/-- **Barrier necessity for Wiener's capacity criterion**: if a boundary point
`x₀ ∈ frontier Omega` of a bounded open set `Omega ⊆ ℝ^ι` (`|ι| ≥ 3`) admits a classical harmonic
barrier (`TauCeti.IsBarrier`), then `Omega` satisfies Wiener's capacity divergence condition at
`x₀`. -/
theorem exists_isBarrier_imp_hasWienerConditionAt
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {x₀ : EuclideanSpace ℝ ι}
    (hbar : ∃ w : EuclideanSpace ℝ ι → ℝ,
      TauCeti.IsBarrier (Omega : Set (EuclideanSpace ℝ ι)) x₀ w) :
    HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀ := by
  classical
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have _ : Nontrivial (EuclideanSpace ℝ ι) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace]; omega)
  have _ : IsFiniteMeasure (mu.restrict (Omega : Set _)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨w_bar, hw_bar⟩ := hbar
  by_contra hnW
  obtain ⟨g, gw, u, hg_cd, _, hg_rng, hgx₀, hgw_ae, hu_trace, hu_harm, hbad⟩ :=
    not_hasWienerConditionAt_exists_irregular_solution mu hcard hb
      (uniformlyEllipticOn_const_one_one (n := ι) (Omega : Set (EuclideanSpace ℝ ι)))
      aestronglyMeasurable_const (fun _ _ ↦ Matrix.isSymm_one) hnW
  obtain ⟨u_h, huh_harm, huh_ae⟩ :=
    exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero (fun φ ↦
      hu_harm ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩)
  have hu_pr_eq : EqOn (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u)) u_h
      (Omega : Set _) :=
    TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Omega.isOpen
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.value u)).integrable one_le_two))
      huh_ae huh_harm.contDiffOn.continuousOn
  have happrox : ∀ m : ℕ, ∃ (w_m : W1p0 mu (dyadicExhaustion Omega m) 2)
      (h_m : EuclideanSpace ℝ ι → ℝ),
      HarmonicOnNhd h_m (dyadicExhaustion Omega m : Set _) ∧
      Continuous h_m ∧
      EqOn h_m g (frontier (dyadicExhaustion Omega m : Set _)) ∧
      h_m =ᵐ[mu.restrict (dyadicExhaustion Omega m)]
        W1p.value (W1p.restrictL (dyadicExhaustion_le Omega m) gw +
          (w_m : W1p mu (dyadicExhaustion Omega m) 2)) ∧
      ∀ v : W1p0 mu (dyadicExhaustion Omega m) 2,
        energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0
          (W1p.restrictL (dyadicExhaustion_le Omega m) gw +
            (w_m : W1p mu (dyadicExhaustion Omega m) 2)) (v : W1p mu _ 2) = 0 :=
    fun m ↦ exists_harmonic_approx_on_dyadicExhaustion hcard hb hg_cd hgw_ae m
  choose w_seq h_seq hh_harm hh_cont hh_fr hh_ae hw_harm using happrox
  have hperron_le : ∀ x ∈ (Omega : Set _),
      perronSolution (Omega : Set _) g x ≤ u_h x := by
    intro x hx
    have hne : (perronFamily (Omega : Set _) g).Nonempty := by
      refine ⟨fun _ ↦ (0 : ℝ), mem_perronFamily.mpr ⟨(harmonicOnNhd_const 0).subharmonicOn,
        continuousOn_const, fun y _ ↦ (hg_rng y).1⟩⟩
    refine perronSolution_le_of_forall_le hne fun s hs ↦ ?_
    obtain ⟨hs_sub, hs_cont, hs_fr⟩ := mem_perronFamily.mp hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set K_ε : Set (EuclideanSpace ℝ ι) := {y ∈ closure (Omega : Set _) | g y + ε ≤ s y}
    have hK_cpt : IsCompact K_ε := by
      have hcl : IsClosed {y ∈ closure (Omega : Set _) | g y + ε ≤ s y} := by
        have hsub_cont : ContinuousOn (fun y ↦ s y - (g y + ε)) (closure (Omega : Set _)) :=
          hs_cont.sub (hg_cd.continuous.continuousOn.add continuousOn_const)
        have hpre := hsub_cont.preimage_isClosed_of_isClosed isClosed_closure
          (isClosed_Ici (a := (0 : ℝ)))
        convert hpre using 1
        ext y
        simp [sub_nonneg]
      exact hb.isCompact_closure.of_isClosed_subset hcl (fun _ h ↦ h.1)
    have hK_sub : K_ε ⊆ (Omega : Set _) := by
      intro y ⟨hyc, hle⟩
      by_contra hyO
      have hyfr : y ∈ frontier (Omega : Set _) := by
        rw [Omega.isOpen.frontier_eq]; exact ⟨hyc, hyO⟩
      linarith [hs_fr y hyfr]
    obtain ⟨M_ε, hM_ε⟩ := exists_subset_dyadicExhaustion_of_isCompact hK_cpt hK_sub
    obtain ⟨M_x, hM_x⟩ := exists_subset_dyadicExhaustion_of_isCompact isCompact_singleton
      (singleton_subset_iff.mpr hx)
    have hle_seq : ∀ m ≥ max M_ε M_x, s x ≤ h_seq m x + ε := by
      intro m hm
      have hDm_le := dyadicExhaustion_le Omega m
      have hcl_Dm := closure_dyadicExhaustion_subset hb m
      have hfr_le : ∀ y ∈ frontier (dyadicExhaustion Omega m : Set _),
          s y ≤ h_seq m y + ε := by
        intro y hy
        rw [hh_fr m hy]
        have hyO : y ∈ (Omega : Set _) := hcl_Dm (frontier_subset_closure hy)
        have hynD : y ∉ (dyadicExhaustion Omega m : Set _) := by
          rw [(dyadicExhaustion Omega m).isOpen.frontier_eq] at hy; exact hy.2
        have hynK : y ∉ K_ε := fun hK ↦ hynD (hM_ε m (le_of_max_le_left hm) hK)
        by_contra hgt
        push Not at hgt
        exact hynK ⟨subset_closure hyO, hgt.le⟩
      have hcomp := hs_sub.mono hDm_le |>.le_of_le_frontier
        (dyadicExhaustion Omega m).isOpen (hb.subset hDm_le)
        (hs_cont.mono (closure_mono hDm_le))
        ((hh_harm m).add (harmonicOnNhd_const ε))
        ((hh_cont m).add continuous_const).continuousOn hfr_le
      exact hcomp x (subset_closure (hM_x m (le_of_max_le_right hm) (mem_singleton x)))
    have htend := (tendsto_harmonic_approx_pointwise hb hu_trace hu_harm huh_harm huh_ae
      w_seq h_seq hh_harm hh_ae hw_harm hx).add_const ε
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨max M_ε M_x, hle_seq⟩)
  have hg_bdd : Bornology.IsBounded (g '' frontier (Omega : Set _)) := by
    refine (isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨y, _, rfl⟩
    exact hg_rng y
  have htend := tendsto_perronSolution_of_isBarrier Omega.isOpen hb hg_bdd hw_bar
    hg_cd.continuous.continuousWithinAt
  rw [hgx₀, Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hclose⟩ := htend (1 / 2) (by norm_num)
  obtain ⟨x, ⟨hxO, hxB⟩, hlt⟩ := hbad δ hδ
  have h1 := hclose (subset_closure hxO) (mem_ball.mp hxB)
  rw [Real.dist_eq] at h1
  have h2 := hperron_le x hxO
  rw [hu_pr_eq hxO] at hlt
  linarith [(abs_lt.mp h1).1]

end BarrierNecessity

end TauCeti.PDE

end
