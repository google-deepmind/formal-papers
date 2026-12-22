module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Disjoint Compact Interpolation and Kolmogorov Contraction Series

This module establishes the metric interpolation and uniform contraction-series machinery used in
proofs of the Kolmogorov–Arnold superposition theorem:

1. Disjoint compact `infDist` interpolation on an arbitrary metric space (`ContinuousMap` version
   bounded uniformly by `B` and matching prescribed values on finitely many pairwise disjoint
   compact sets).
2. One-step uniform norm contraction
   `‖h - kolmogorovSuperposition g φ‖ ≤ (1 - 1 / (2 * (2 * d + 1))) * ‖h‖` from an abstract
   `(d + 1)`-separating cover of the unit cube `Fin d → I`.
3. Uniform geometric residual series convergence yielding an exact continuous Kolmogorov
   superposition `f = kolmogorovSuperposition Φ φ` for every `f : C(Fin d → I, ℝ)`.

## Main declarations

* `ContinuousMap.exists_continuous_abs_le_and_eq_on_disjoint_compact`: continuous real-valued
  function bounded by `B` that equals `v i` on each compact set `K i` in a pairwise disjoint
  finite family.
* `ContinuousMap.exists_kolmogorovSuperposition_norm_sub_le_of_separating_cover`: one-step uniform
  contraction estimate on `C(Fin d → I, ℝ)` from a separating cover hypothesis.
* `ContinuousMap.exists_single_outer_kolmogorovSuperposition_norm_sub_le_of_separating_cover`:
  single-outer-function one-step contraction estimate from a globally separating cover across all
  `(q, i)` channels and tiles.
* `ContinuousMap.exists_kolmogorovSuperposition_of_separating_cover`: exact Kolmogorov
  superposition representation obtained by iterating the uniform contraction as a Weierstrass
  M-test geometric series.
* `ContinuousMap.exists_single_outer_kolmogorovSuperposition_of_separating_cover`: exact
  single-outer-function Kolmogorov superposition representation
  `f = kolmogorovSuperposition (fun _ ↦ Φ) φ` from a globally separating cover.

## References

* Shao-Ting Chiu, Siu Wun Cheung, Ulisses Braga-Neto, Chak Shing Lee, Rui Peng Li,
  *Free-RBF-KAN: Kolmogorov-Arnold Networks with Adaptive Radial Basis Functions for Efficient
  Function Learning*, arXiv:2601.07760 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology unitInterval

namespace ContinuousMap

/-! ### Section 1: Disjoint Compact `infDist` Interpolation -/

private lemma exists_pos_le_infDist_of_isCompact_disjoint {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B)
    (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ d > 0, ∀ y ∈ A, d ≤ Metric.infDist y B := by
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    hA.exists_isMinOn hAne (Metric.continuous_infDist_pt B).continuousOn
  have hy₀_not : y₀ ∉ B := Set.disjoint_left.mp hdisj hy₀_mem
  have hpos : 0 < Metric.infDist y₀ B := by
    refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm ?_)
    exact (hB.isClosed.mem_iff_infDist_zero hBne).not.mp hy₀_not
  exact ⟨Metric.infDist y₀ B, hpos, fun y hy ↦ hy₀_min hy⟩

private lemma infDist_ge_of_infDist_lt_of_sep {X ι : Type*} [MetricSpace X]
    {s : Finset ι} {K : ι → Set X} {δ : ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ K i, 2 * δ ≤ Metric.infDist x (K j))
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hi_ne : (K i).Nonempty)
    {y : X} (hy : Metric.infDist y (K i) < δ) :
    δ ≤ Metric.infDist y (K j) := by
  obtain ⟨x, hxK, hxy⟩ := (Metric.infDist_lt_iff hi_ne).mp hy
  have h2δ : 2 * δ ≤ Metric.infDist x (K j) := hsep i hi j hj hij x hxK
  have htri : Metric.infDist x (K j) ≤ Metric.infDist y (K j) + dist x y :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at htri
  linarith

/-- Given finitely many pairwise disjoint compact sets `K i` in a metric space `X` and target
values `v i` bounded by `|v i| ≤ B` (`0 ≤ B`), there exists a continuous map `g : C(X, ℝ)` such
that `|g y| ≤ B` everywhere on `X` and `g y = v i` for every `i` and `y ∈ K i`. -/
theorem exists_continuous_abs_le_and_eq_on_disjoint_compact {X ι : Type*} [MetricSpace X]
    [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K)) {B : ℝ} (hB : 0 ≤ B) {v : ι → ℝ}
    (hv : ∀ i, |v i| ≤ B) :
    ∃ g : C(X, ℝ), (∀ y : X, |g y| ≤ B) ∧ ∀ (i : ι), ∀ y ∈ K i, g y = v i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.filter fun i ↦ (K i).Nonempty
  have hpair : ∀ p : ι × ι,
      ∃ d > 0, p ∈ s.offDiag → ∀ x ∈ K p.1, d ≤ Metric.infDist x (K p.2) := by
    intro p
    by_cases hp : p ∈ s.offDiag
    · rw [Finset.mem_offDiag] at hp
      have hp1 : (K p.1).Nonempty := (Finset.mem_filter.mp hp.1).2
      have hp2 : (K p.2).Nonempty := (Finset.mem_filter.mp hp.2.1).2
      obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_le_infDist_of_isCompact_disjoint
        (hK p.1) hp1 (hK p.2) hp2 (hdisj hp.2.2)
      exact ⟨d, hd_pos, fun _ ↦ hd_le⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hp⟩
  choose d_pair hd_pos hd_le using hpair
  let Δ : ℝ := if hne : s.offDiag.Nonempty then s.offDiag.inf' hne d_pair else 1
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hd_pos p
    · exact one_pos
  let δ : ℝ := Δ / 2
  have hδ_pos : 0 < δ := half_pos hΔ_pos
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ K i, 2 * δ ≤ Metric.infDist x (K j) := by
    intro i hi j hj hij x hx
    have hp : (i, j) ∈ s.offDiag := Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩
    have hΔ_le : Δ ≤ d_pair (i, j) := by
      dsimp [Δ]; split_ifs with hne
      · exact Finset.inf'_le d_pair hp
      · exact absurd ⟨(i, j), hp⟩ hne
    have h2δ : 2 * δ = Δ := by dsimp [δ]; ring
    rw [h2δ]
    exact hΔ_le.trans (hd_le (i, j) hp x hx)
  let θ : ι → X → ℝ := fun i y ↦ max 0 (1 - Metric.infDist y (K i) / δ)
  have hθ_cont : ∀ i : ι, Continuous (θ i) := fun i ↦ by
    dsimp [θ]
    have hinf : Continuous fun y : X ↦ Metric.infDist y (K i) := Metric.continuous_infDist_pt (K i)
    fun_prop
  have hθ_nonneg : ∀ i y, 0 ≤ θ i y := fun i y ↦ le_max_left 0 _
  have hθ_le_one : ∀ i y, θ i y ≤ 1 := fun i y ↦ by
    dsimp [θ]; refine max_le zero_le_one ?_
    have hdiv_nn : 0 ≤ Metric.infDist y (K i) / δ := div_nonneg Metric.infDist_nonneg hδ_pos.le
    linarith
  have hθ_zero_of_ge : ∀ i y, δ ≤ Metric.infDist y (K i) → θ i y = 0 := fun i y hy ↦ by
    dsimp [θ]; refine max_eq_left ?_
    have h1 : 1 ≤ Metric.infDist y (K i) / δ := (one_le_div hδ_pos).mpr hy
    linarith
  have hθ_other_zero : ∀ {i} (hi : i ∈ s) {j} (hj : j ∈ s), j ≠ i → ∀ y,
      Metric.infDist y (K i) < δ → θ j y = 0 := fun {i} hi {j} hj hji y hy ↦
    hθ_zero_of_ge _ y (infDist_ge_of_infDist_lt_of_sep hsep hi hj hji.symm
      (Finset.mem_filter.mp hi).2 hy)
  let g : C(X, ℝ) := ⟨fun y ↦ ∑ i ∈ s, v i * θ i y, by fun_prop⟩
  refine ⟨g, ?_, ?_⟩
  · intro y
    dsimp [g]
    by_cases hnear : ∃ i ∈ s, Metric.infDist y (K i) < δ
    · obtain ⟨i, hi, hyi⟩ := hnear
      have hsum : ∑ j ∈ s, v j * θ j y = v i * θ i y :=
        Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by
          rw [hθ_other_zero hi hj hji y hyi, mul_zero]
      rw [hsum, abs_mul, abs_of_nonneg (hθ_nonneg i y)]
      calc |v i| * θ i y ≤ B * 1 := mul_le_mul (hv i) (hθ_le_one i y) (hθ_nonneg i y) hB
        _ = B := mul_one B
    · push Not at hnear
      have hsum : ∑ i ∈ s, v i * θ i y = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hθ_zero_of_ge i y (hnear i hi), mul_zero]
      rw [hsum, abs_zero]; exact hB
  · intro i y hy
    have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨y, hy⟩⟩
    have hdist0 : Metric.infDist y (K i) = 0 := Metric.infDist_zero_of_mem hy
    have hθi : θ i y = 1 := by simp [θ, hdist0]
    have hsum : ∑ j ∈ s, v j * θ j y = v i * θ i y :=
      Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by
        rw [hθ_other_zero hi hj hji y (hdist0.symm ▸ hδ_pos), mul_zero]
    change ∑ j ∈ s, v j * θ j y = v i
    rw [hsum, hθi, mul_one]

/-! ### Section 2: One-Step Uniform Contraction from a Separating Cover -/

private lemma kolmogorov_contraction_algebra {Q : ℝ} (hQ : 1 ≤ Q) {a H : ℝ}
    (ha_low : (Q + 1) / 2 ≤ a) (ha_high : a ≤ Q) (hH : 0 ≤ H) :
    (1 - a / Q) * H + (a / Q) * (H / (2 * Q)) + ((Q - a) / Q) * H ≤
      (1 - 1 / (2 * Q)) * H := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hnum1 : 0 ≤ 2 * a - Q - 1 := by linarith
  have hnum2 : 0 ≤ Q - a := sub_nonneg.mpr ha_high
  have hcoeff :
      (1 - a / Q) + (a / Q) * (1 / (2 * Q)) + (Q - a) / Q ≤ 1 - 1 / (2 * Q) := by
    have hdiff :
        (1 - 1 / (2 * Q)) - ((1 - a / Q) + (a / Q) * (1 / (2 * Q)) + (Q - a) / Q) =
          (2 * a - Q - 1) / Q + (Q - a) / (2 * Q ^ 2) := by
      field_simp [hQ_pos.ne']; ring
    have hnn : 0 ≤ (2 * a - Q - 1) / Q + (Q - a) / (2 * Q ^ 2) := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hH
  have hlhs :
      ((1 - a / Q) + (a / Q) * (1 / (2 * Q)) + (Q - a) / Q) * H =
        (1 - a / Q) * H + (a / Q) * (H / (2 * Q)) + ((Q - a) / Q) * H := by ring
  linarith

private lemma kolmogorov_one_step_pointwise_le {d N : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    {B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)}
    {h : C(Fin d → I, ℝ)} {δ η : ℝ}
    (hB_diam : ∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ)
    (hmod : ∀ x y : Fin d → I, dist x y < δ → |h x - h y| ≤ η)
    {g : Fin (2 * d + 1) → C(ℝ, ℝ)}
    (hg_bound : ∀ (q : Fin (2 * d + 1)) (y : ℝ), |g q y| ≤ (1 / (2 * d + 1 : ℝ)) * ‖h‖)
    (hg_eq : ∀ (q : Fin (2 * d + 1)) (i : Fin N), ∀ hne : (B q i).Nonempty,
      ∀ y ∈ (kolmogorovInnerSum φ q) '' B q i, g q y = (1 / (2 * d + 1 : ℝ)) * h hne.some)
    (hη_eq : η = ‖h‖ / (2 * (2 * d + 1 : ℝ)))
    (x : Fin d → I)
    (A : Finset (Fin (2 * d + 1))) (hA_card : d + 1 ≤ A.card)
    (hA_mem : ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i) :
    |h x - kolmogorovSuperposition g φ x| ≤ (1 - 1 / (2 * (2 * d + 1 : ℝ))) * ‖h‖ := by
  let Q : ℝ := (2 * d + 1 : ℝ)
  have hQ_ge_one : 1 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ_ge_one
  have hcard_sum : (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = Q := by
    have hs := Finset.sum_sdiff (Finset.subset_univ A) (f := fun _ : Fin (2 * d + 1) ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hs
    dsimp [Q]; linarith
  have ha_low : (Q + 1) / 2 ≤ (A.card : ℝ) := by
    have hnat : (d : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hA_card
    dsimp [Q]; linarith
  have ha_high : (A.card : ℝ) ≤ Q := by
    linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ \ A).card]
  have hdecomp :
      h x - kolmogorovSuperposition g φ x =
        (1 - (A.card : ℝ) / Q) * h x +
          ∑ q ∈ A, ((1 / Q) * h x - g q (kolmogorovInnerSum φ q x)) -
          ∑ q ∈ Finset.univ \ A, g q (kolmogorovInnerSum φ q x) := by
    rw [kolmogorovSuperposition_apply]; simp only [← kolmogorovInnerSum_apply]
    have hsplit := Finset.sum_sdiff (Finset.subset_univ A)
      (f := fun q : Fin (2 * d + 1) ↦ g q (kolmogorovInnerSum φ q x))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hsplit]; ring
  have h1 : |(1 - (A.card : ℝ) / Q) * h x| ≤ (1 - (A.card : ℝ) / Q) * ‖h‖ := by
    have h1_nn : 0 ≤ 1 - (A.card : ℝ) / Q := by linarith [(div_le_one hQ_pos).mpr ha_high]
    rw [abs_mul, abs_of_nonneg h1_nn]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x) h1_nn
  have h2 :
      |∑ q ∈ A, ((1 / Q) * h x - g q (kolmogorovInnerSum φ q x))| ≤ ((A.card : ℝ) / Q) * η := by
    have hterm : ∀ q ∈ A, |(1 / Q) * h x - g q (kolmogorovInnerSum φ q x)| ≤ (1 / Q) * η := by
      intro q hq; obtain ⟨i, hxi⟩ := hA_mem q hq
      have hne : (B q i).Nonempty := ⟨x, hxi⟩
      have hmod_x := hmod x hne.some (hB_diam q i x hxi hne.some hne.some_mem)
      have hgq := hg_eq q i hne (kolmogorovInnerSum φ q x) (Set.mem_image_of_mem _ hxi)
      change g q (kolmogorovInnerSum φ q x) = (1 / Q) * h hne.some at hgq
      rw [hgq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hmod_x (by positivity)
    calc |∑ q ∈ A, ((1 / Q) * h x - g q (kolmogorovInnerSum φ q x))|
        ≤ ∑ q ∈ A, |(1 / Q) * h x - g q (kolmogorovInnerSum φ q x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ A, ((1 / Q) * η) := Finset.sum_le_sum hterm
      _ = ((A.card : ℝ) / Q) * η := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have h3 :
      |∑ q ∈ Finset.univ \ A, g q (kolmogorovInnerSum φ q x)| ≤
        ((Q - (A.card : ℝ)) / Q) * ‖h‖ := by
    calc |∑ q ∈ Finset.univ \ A, g q (kolmogorovInnerSum φ q x)|
        ≤ ∑ q ∈ Finset.univ \ A, |g q (kolmogorovInnerSum φ q x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Finset.univ \ A, ((1 / Q) * ‖h‖) :=
          Finset.sum_le_sum fun q _ ↦ hg_bound q (kolmogorovInnerSum φ q x)
      _ = ((Q - (A.card : ℝ)) / Q) * ‖h‖ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hsdiff : ((Finset.univ \ A).card : ℝ) = Q - (A.card : ℝ) := by linarith
          rw [hsdiff]; ring
  have halg := kolmogorov_contraction_algebra hQ_ge_one ha_low ha_high (norm_nonneg h)
  calc |h x - kolmogorovSuperposition g φ x|
      ≤ |(1 - (A.card : ℝ) / Q) * h x| +
          |∑ q ∈ A, ((1 / Q) * h x - g q (kolmogorovInnerSum φ q x))| +
          |∑ q ∈ Finset.univ \ A, g q (kolmogorovInnerSum φ q x)| := by
        rw [hdecomp]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 - (A.card : ℝ) / Q) * ‖h‖ + ((A.card : ℝ) / Q) * η +
          ((Q - (A.card : ℝ)) / Q) * ‖h‖ := add_le_add (add_le_add h1 h2) h3
    _ ≤ (1 - 1 / (2 * Q)) * ‖h‖ := by rw [hη_eq]; exact halg

/-- **One-step Kolmogorov uniform contraction**: if `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)`
admits compact covers of arbitrarily small mesh on `Fin d → I` whose images under each inner sum
`kolmogorovInnerSum φ q` are pairwise disjoint and cover every point in at least `d + 1` channels,
then any `h : C(Fin d → I, ℝ)` admits outer functions `g : Fin (2 * d + 1) → C(ℝ, ℝ)` bounded by
`(1 / (2 * d + 1)) * ‖h‖` achieving contraction factor `1 - 1 / (2 * (2 * d + 1))`. -/
theorem exists_kolmogorovSuperposition_norm_sub_le_of_separating_cover {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    (hcover : ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
      (∀ q i, IsCompact (B q i)) ∧
      (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
      (∀ q, Pairwise (Disjoint on fun i : Fin N ↦ (kolmogorovInnerSum φ q) '' B q i)) ∧
      (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
        d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i))
    (h : C(Fin d → I, ℝ)) :
    ∃ g : Fin (2 * d + 1) → C(ℝ, ℝ),
      (∀ (q : Fin (2 * d + 1)) (y : ℝ), |g q y| ≤ (1 / (2 * d + 1 : ℝ)) * ‖h‖) ∧
      ‖h - kolmogorovSuperposition g φ‖ ≤ (1 - 1 / (2 * (2 * d + 1 : ℝ))) * ‖h‖ := by
  classical
  by_cases hzero : ‖h‖ = 0
  · have hh0 : h = 0 := norm_eq_zero.mp hzero
    refine ⟨fun _ ↦ 0, fun q y ↦ by simp [hzero], ?_⟩
    have hks : kolmogorovSuperposition (fun _ : Fin (2 * d + 1) ↦ (0 : C(ℝ, ℝ))) φ = 0 := by
      ext x; simp
    rw [hh0, hks, sub_zero, norm_zero, mul_zero]
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hzero)
    let Q : ℝ := (2 * d + 1 : ℝ)
    have hQ_pos : 0 < Q := by dsimp [Q]; positivity
    let η : ℝ := ‖h‖ / (2 * Q)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
    obtain ⟨N, B, hB_compact, hB_diam, hB_disj, hB_cover⟩ := hcover δ hδ_pos
    let v : Fin (2 * d + 1) → Fin N → ℝ :=
      fun q i ↦ if hne : (B q i).Nonempty then (1 / Q) * h hne.some else 0
    have hv_bound : ∀ q i, |v q i| ≤ (1 / Q) * ‖h‖ := fun q i ↦ by
      dsimp [v]; split_ifs with hne
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm hne.some) (by positivity)
      · rw [abs_zero]; positivity
    have hinterp : ∀ q : Fin (2 * d + 1),
        ∃ gq : C(ℝ, ℝ), (∀ y : ℝ, |gq y| ≤ (1 / Q) * ‖h‖) ∧
          ∀ i : Fin N, ∀ y ∈ (kolmogorovInnerSum φ q) '' B q i, gq y = v q i := fun q ↦
      exists_continuous_abs_le_and_eq_on_disjoint_compact
        (fun i ↦ (hB_compact q i).image (kolmogorovInnerSum φ q).continuous)
        (hB_disj q) (by positivity) (hv_bound q)
    choose g hg_bound hg_eq using hinterp
    have hg_eq' : ∀ (q : Fin (2 * d + 1)) (i : Fin N), ∀ hne : (B q i).Nonempty,
        ∀ y ∈ (kolmogorovInnerSum φ q) '' B q i, g q y = (1 / Q) * h hne.some := by
      intro q i hne y hy
      rw [hg_eq q i y hy]; dsimp [v]; split_ifs; rfl
    have hC_nn : 0 ≤ (1 - 1 / (2 * Q)) * ‖h‖ := by
      have hQ1 : 1 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) d]
      have hfrac : 1 / (2 * Q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact mul_nonneg (by linarith) hpos.le
    refine ⟨g, hg_bound, (ContinuousMap.norm_le _ hC_nn).mpr fun x ↦ ?_⟩
    obtain ⟨A, hA_card, hA_mem⟩ := hB_cover x
    have hmod : ∀ u w : Fin d → I, dist u w < δ → |h u - h w| ≤ η := fun u w huw ↦ by
      simpa [Real.dist_eq] using (hδ huw).le
    simpa [Real.norm_eq_abs, Q] using
      kolmogorov_one_step_pointwise_le hB_diam hmod hg_bound hg_eq' rfl x A hA_card hA_mem

/-- **Single-outer one-step Kolmogorov uniform contraction**: if the compact covers have inner-sum
images `(kolmogorovInnerSum φ q) '' B q i` that are pairwise disjoint across all channel–tile pairs
`(q, i)` simultaneously, then a *single* continuous outer function `g : C(ℝ, ℝ)` bounded by
`(1 / (2 * d + 1)) * ‖h‖` achieves the uniform contraction factor `1 - 1 / (2 * (2 * d + 1))`. -/
theorem exists_single_outer_kolmogorovSuperposition_norm_sub_le_of_separating_cover {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    (hcover : ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
      (∀ q i, IsCompact (B q i)) ∧
      (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
      Pairwise (Disjoint on fun r : Fin (2 * d + 1) × Fin N ↦
        (kolmogorovInnerSum φ r.1) '' B r.1 r.2) ∧
      (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
        d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i))
    (h : C(Fin d → I, ℝ)) :
    ∃ g : C(ℝ, ℝ),
      (∀ y : ℝ, |g y| ≤ (1 / (2 * d + 1 : ℝ)) * ‖h‖) ∧
      ‖h - kolmogorovSuperposition (fun _ ↦ g) φ‖ ≤
        (1 - 1 / (2 * (2 * d + 1 : ℝ))) * ‖h‖ := by
  classical
  by_cases hzero : ‖h‖ = 0
  · have hh0 : h = 0 := norm_eq_zero.mp hzero
    refine ⟨0, fun y ↦ by simp [hzero], ?_⟩
    have hks : kolmogorovSuperposition (fun _ : Fin (2 * d + 1) ↦ (0 : C(ℝ, ℝ))) φ = 0 := by
      ext x; simp
    rw [hh0, hks, sub_zero, norm_zero, mul_zero]
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hzero)
    let Q : ℝ := (2 * d + 1 : ℝ)
    have hQ_pos : 0 < Q := by dsimp [Q]; positivity
    let η : ℝ := ‖h‖ / (2 * Q)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
    obtain ⟨N, B, hB_compact, hB_diam, hB_disj, hB_cover⟩ := hcover δ hδ_pos
    let v : Fin (2 * d + 1) × Fin N → ℝ :=
      fun r ↦ if hne : (B r.1 r.2).Nonempty then (1 / Q) * h hne.some else 0
    have hv_bound : ∀ r, |v r| ≤ (1 / Q) * ‖h‖ := fun r ↦ by
      dsimp [v]; split_ifs with hne
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm hne.some) (by positivity)
      · rw [abs_zero]; positivity
    obtain ⟨g, hg_bound, hg_eq⟩ := exists_continuous_abs_le_and_eq_on_disjoint_compact
      (K := fun r : Fin (2 * d + 1) × Fin N ↦ (kolmogorovInnerSum φ r.1) '' B r.1 r.2)
      (fun r ↦ (hB_compact r.1 r.2).image (kolmogorovInnerSum φ r.1).continuous)
      hB_disj (by positivity) hv_bound
    have hg_eq' : ∀ (q : Fin (2 * d + 1)) (i : Fin N), ∀ hne : (B q i).Nonempty,
        ∀ y ∈ (kolmogorovInnerSum φ q) '' B q i, g y = (1 / Q) * h hne.some := by
      intro q i hne y hy
      rw [hg_eq (q, i) y hy]; dsimp [v]; split_ifs; rfl
    have hC_nn : 0 ≤ (1 - 1 / (2 * Q)) * ‖h‖ := by
      have hQ1 : 1 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) d]
      have hfrac : 1 / (2 * Q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact mul_nonneg (by linarith) hpos.le
    refine ⟨g, hg_bound, (ContinuousMap.norm_le _ hC_nn).mpr fun x ↦ ?_⟩
    obtain ⟨A, hA_card, hA_mem⟩ := hB_cover x
    have hmod : ∀ u w : Fin d → I, dist u w < δ → |h u - h w| ≤ η := fun u w huw ↦ by
      simpa [Real.dist_eq] using (hδ huw).le
    simpa [Real.norm_eq_abs, Q] using
      kolmogorov_one_step_pointwise_le (g := fun _ ↦ g) hB_diam hmod (fun _ ↦ hg_bound)
        hg_eq' rfl x A hA_card hA_mem

/-! ### Section 3: Uniform Geometric Series Iteration -/

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_kolmogorovSuperposition_of_one_step {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    (stepG : C(Fin d → I, ℝ) → Fin (2 * d + 1) → C(ℝ, ℝ))
    (hstep_bound : ∀ (h : C(Fin d → I, ℝ)) (q : Fin (2 * d + 1)) (y : ℝ),
      |stepG h q y| ≤ (1 / (2 * d + 1 : ℝ)) * ‖h‖)
    (hstep_err : ∀ h : C(Fin d → I, ℝ),
      ‖h - kolmogorovSuperposition (stepG h) φ‖ ≤ (1 - 1 / (2 * (2 * d + 1 : ℝ))) * ‖h‖)
    (f : C(Fin d → I, ℝ)) :
    ∃ Φ : Fin (2 * d + 1) → C(ℝ, ℝ),
      f = kolmogorovSuperposition Φ φ ∧
      ∀ q₁ q₂, (∀ h, stepG h q₁ = stepG h q₂) → Φ q₁ = Φ q₂ := by
  let Q : ℝ := (2 * d + 1 : ℝ)
  have hQ_ge_one : 1 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) d]
  let ρ : ℝ := 1 - 1 / (2 * Q)
  have hρ_nn : 0 ≤ ρ := by
    have hfrac : 1 / (2 * Q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by
    have hpos : 0 < 1 / (2 * Q) := by positivity
    dsimp [ρ]; linarith
  let res : ℕ → C(Fin d → I, ℝ) :=
    Nat.rec f fun _ r ↦ r - kolmogorovSuperposition (stepG r) φ
  have hres_norm : ∀ n : ℕ, ‖res n‖ ≤ ρ ^ n * ‖f‖ := by
    intro n; induction n with
    | zero => simp [res]
    | succ n ih =>
        calc ‖res (n + 1)‖
            = ‖res n - kolmogorovSuperposition (stepG (res n)) φ‖ := rfl
          _ ≤ ρ * ‖res n‖ := hstep_err (res n)
          _ ≤ ρ * (ρ ^ n * ‖f‖) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (n + 1) * ‖f‖ := by rw [pow_succ']; ring
  have htele : ∀ N : ℕ,
      f - res N = ∑ n ∈ Finset.range N, kolmogorovSuperposition (stepG (res n)) φ := by
    intro N; induction N with
    | zero => simp [res]
    | succ N ih =>
        rw [Finset.sum_range_succ, ← ih]
        change f - (res N - kolmogorovSuperposition (stepG (res N)) φ) =
          (f - res N) + kolmogorovSuperposition (stepG (res N)) φ
        abel
  let u : ℕ → ℝ := fun n ↦ (1 / Q) * (ρ ^ n * ‖f‖)
  have hu : Summable u :=
    ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_right ‖f‖).mul_left (1 / Q)
  have hterm_bound : ∀ (q : Fin (2 * d + 1)) (n : ℕ) (y : ℝ), ‖stepG (res n) q y‖ ≤ u n := by
    intro q n y; rw [Real.norm_eq_abs]
    calc |stepG (res n) q y|
        ≤ (1 / Q) * ‖res n‖ := hstep_bound (res n) q y
      _ ≤ (1 / Q) * (ρ ^ n * ‖f‖) := mul_le_mul_of_nonneg_left (hres_norm n) (by positivity)
      _ = u n := rfl
  let Φ : Fin (2 * d + 1) → C(ℝ, ℝ) := fun q ↦
    ⟨fun y ↦ ∑' n : ℕ, stepG (res n) q y,
      continuous_tsum (fun n ↦ (stepG (res n) q).continuous) hu (hterm_bound q)⟩
  refine ⟨Φ, ?_, fun q₁ q₂ hq ↦ ?_⟩
  · ext x
    have hlim_rhs :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, kolmogorovSuperposition (stepG (res n)) φ x)
          atTop (𝓝 (kolmogorovSuperposition Φ φ x)) := by
      have hq_lim : ∀ q : Fin (2 * d + 1),
          Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, stepG (res n) q (kolmogorovInnerSum φ q x))
            atTop (𝓝 (Φ q (kolmogorovInnerSum φ q x))) := fun q ↦ by
        have hsumm_norm : Summable fun n : ℕ ↦ ‖stepG (res n) q (kolmogorovInnerSum φ q x)‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun n ↦ hterm_bound q n (kolmogorovInnerSum φ q x)) hu
        have hsumm : Summable fun n : ℕ ↦ stepG (res n) q (kolmogorovInnerSum φ q x) :=
          Summable.of_norm_bounded hu (fun n ↦ hterm_bound q n (kolmogorovInnerSum φ q x))
        exact (hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm).mp hsumm.hasSum
      have hsum_lim := tendsto_finset_sum_atTop Finset.univ _ _ fun q _ ↦ hq_lim q
      have hfun_eq :
          (fun N : ℕ ↦ ∑ q : Fin (2 * d + 1),
            ∑ n ∈ Finset.range N, stepG (res n) q (kolmogorovInnerSum φ q x)) =
            fun N : ℕ ↦ ∑ n ∈ Finset.range N, kolmogorovSuperposition (stepG (res n)) φ x := by
        ext N; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ by
          simp [kolmogorovSuperposition_apply, kolmogorovInnerSum_apply]
      rw [hfun_eq] at hsum_lim
      simpa [kolmogorovSuperposition_apply, kolmogorovInnerSum_apply] using hsum_lim
    have hlim_lhs :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, kolmogorovSuperposition (stepG (res n)) φ x)
          atTop (𝓝 (f x)) := by
      have hpow : Tendsto (fun N : ℕ ↦ ρ ^ N * ‖f‖) atTop (𝓝 (0 * ‖f‖)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const ‖f‖
      rw [zero_mul] at hpow
      have hres_zero : Tendsto (fun N : ℕ ↦ res N x) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ ((res N).norm_coe_le_norm x).trans (hres_norm N)) hpow)
      have hsub : Tendsto (fun N : ℕ ↦ f x - res N x) atTop (𝓝 (f x)) := by
        simpa [sub_zero] using tendsto_const_nhds.sub hres_zero
      have hfun_eq :
          (fun N : ℕ ↦ f x - res N x) =
            fun N : ℕ ↦ ∑ n ∈ Finset.range N, kolmogorovSuperposition (stepG (res n)) φ x := by
        ext N; simpa using congrArg (fun g : C(Fin d → I, ℝ) ↦ g x) (htele N)
      rwa [← hfun_eq]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · ext y
    change (∑' n : ℕ, stepG (res n) q₁ y) = ∑' n : ℕ, stepG (res n) q₂ y
    congr 1; ext n; rw [hq (res n)]

/-- **Kolmogorov uniform geometric series theorem**: under the separating cover hypothesis on
`φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)`, every continuous function `f : C(Fin d → I, ℝ)` admits
continuous outer functions `Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` such that
`f = kolmogorovSuperposition Φ φ`. -/
theorem exists_kolmogorovSuperposition_of_separating_cover {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    (hcover : ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
      (∀ q i, IsCompact (B q i)) ∧
      (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
      (∀ q, Pairwise (Disjoint on fun i : Fin N ↦ (kolmogorovInnerSum φ q) '' B q i)) ∧
      (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
        d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i))
    (f : C(Fin d → I, ℝ)) :
    ∃ Φ : Fin (2 * d + 1) → C(ℝ, ℝ), f = kolmogorovSuperposition Φ φ := by
  choose stepG hstep_bound hstep_err using
    exists_kolmogorovSuperposition_norm_sub_le_of_separating_cover hcover
  obtain ⟨Φ, hΦ, _⟩ := exists_kolmogorovSuperposition_of_one_step stepG hstep_bound hstep_err f
  exact ⟨Φ, hΦ⟩

/-- **Single-outer Kolmogorov uniform geometric series theorem**: under the globally separating
cover hypothesis on `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)`, every continuous function
`f : C(Fin d → I, ℝ)` admits a single continuous outer function `Φ : C(ℝ, ℝ)` such that
`f = kolmogorovSuperposition (fun _ ↦ Φ) φ`. -/
theorem exists_single_outer_kolmogorovSuperposition_of_separating_cover {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)}
    (hcover : ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
      (∀ q i, IsCompact (B q i)) ∧
      (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
      Pairwise (Disjoint on fun r : Fin (2 * d + 1) × Fin N ↦
        (kolmogorovInnerSum φ r.1) '' B r.1 r.2) ∧
      (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
        d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i))
    (f : C(Fin d → I, ℝ)) :
    ∃ Φ : C(ℝ, ℝ), f = kolmogorovSuperposition (fun _ ↦ Φ) φ := by
  choose stepg hstep_bound hstep_err using
    exists_single_outer_kolmogorovSuperposition_norm_sub_le_of_separating_cover hcover
  obtain ⟨Φ, hΦ, hconst⟩ := exists_kolmogorovSuperposition_of_one_step (fun h _ ↦ stepg h)
    (fun h _ y ↦ hstep_bound h y) hstep_err f
  let q₀ : Fin (2 * d + 1) := ⟨0, by omega⟩
  refine ⟨Φ q₀, hΦ.trans ?_⟩
  congr 1; ext q y
  exact congrArg (fun g : C(ℝ, ℝ) ↦ g y) (hconst q q₀ fun _ ↦ rfl)

end ContinuousMap
