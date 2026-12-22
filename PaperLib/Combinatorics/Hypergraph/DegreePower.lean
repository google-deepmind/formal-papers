module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.Blowup
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Degree Powers, Partite Covering Numbers, and `p`-Norm Turán Numbers of Hypergraphs

This module develops real `p`-norm inequalities on finite sums, vertex degree powers (`p`-norms of
degree sequences) of finite `r`-uniform hypergraphs and simple graphs, `r`-partite uniform
hypergraphs, partition and independent covering numbers `τ_part` and `τ_ind` (including equality
for `r = 2` and strict separation on a `12`-vertex `3`-partite `3`-graph), star-like uniform
hypergraphs `S^r(n, t)`, and `p`-norm and semibipartite Turán numbers, all proved under standard
Lean axioms.

## Main declarations

- `Real.half_add_le_rpow_add_rpow`, `Real.rpow_add_rpow_le_self`,
  `Finset.rpow_sum_div_card_le`, `Finset.rpow_sum_abs_add_le`
- `TauCeti.UniformHypergraph.degreePower`, `degreePower_one`,
  `degreePower_le_mul_maxDegree_rpow`, `degreePower_le_mul_card_rpow`, `degreePower_powerMean`
- `SimpleGraph.degreePower`, `SimpleGraph.leftDegreePower`, `SimpleGraph.rightDegreePower`,
  `SimpleGraph.toUniformHypergraph_degreePower_eq`, `SimpleGraph.adjWalkCount_three`,
  `SimpleGraph.degreePower_three_halves_sq_le_mul_adjWalkCount_three`
- `TauCeti.UniformHypergraph.partitionCoverNum`,
  `TauCeti.UniformHypergraph.indepCoverNum`, `TauCeti.UniformHypergraph.familyPartitionCoverNum`,
  `TauCeti.UniformHypergraph.familyIndepCoverNum`,
  `TauCeti.UniformHypergraph.indepCoverNum_le_partitionCoverNum`,
  `TauCeti.UniformHypergraph.indepCoverNum_eq_partitionCoverNum_of_two`,
  `TauCeti.UniformHypergraph.exists_threeGraph_indepCoverNum_lt_partitionCoverNum`
- `TauCeti.UniformHypergraph.starLikeHypergraph`,
  `TauCeti.UniformHypergraph.card_edges_starLikeHypergraph`,
  `TauCeti.UniformHypergraph.degreePower_starLikeHypergraph_ge`,
  `TauCeti.UniformHypergraph.isFree_starLikeHypergraph`,
  `TauCeti.UniformHypergraph.IsSemibipartite`, `TauCeti.UniformHypergraph.pNormTuranNumber`,
  `TauCeti.UniformHypergraph.semibipartiteTuranNumber`,
  `TauCeti.UniformHypergraph.semibipartitePNormTuranNumber`

## References

* Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko, *Phase Transition of Degenerate Turán Problems in
  \({p}\)-Norms*, arXiv:2411.15579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Real `p`-norm inequalities -/

namespace Real

/-- For `0 ≤ x`, `0 ≤ y`, and `0 < p`, the left summand satisfies
`x ≤ (x ^ p + y ^ p) ^ (1 / p)`. -/
theorem le_rpow_add_rpow_left {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    x ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  have hxp : 0 ≤ x ^ p := rpow_nonneg hx p
  have hyp : 0 ≤ y ^ p := rpow_nonneg hy p
  calc x = (x ^ p) ^ (1 / p) := by rw [← rpow_mul hx, mul_one_div_cancel hp.ne', rpow_one]
    _ ≤ (x ^ p + y ^ p) ^ (1 / p) := rpow_le_rpow hxp (le_add_of_nonneg_right hyp) (by positivity)

/-- For `0 ≤ x`, `0 ≤ y`, and `0 < p`, the right summand satisfies
`y ≤ (x ^ p + y ^ p) ^ (1 / p)`. -/
theorem le_rpow_add_rpow_right {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    y ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  rw [add_comm]
  exact le_rpow_add_rpow_left hy hx hp

/-- For `0 ≤ x`, `0 ≤ y`, and `0 < p` (in particular for `1 ≤ p`), the arithmetic mean of `x` and
`y` does not exceed `(x ^ p + y ^ p) ^ (1 / p)`. -/
theorem half_add_le_rpow_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    (x + y) / 2 ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  rcases le_total y x with h | h
  · exact (by linarith : (x + y) / 2 ≤ x).trans (le_rpow_add_rpow_left hx hy hp)
  · exact (by linarith : (x + y) / 2 ≤ y).trans (le_rpow_add_rpow_right hx hy hp)

private lemma rpow_add_rpow_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hsum | hsum
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    simp [zero_rpow hp0.ne']
  · have hsum_p : 0 < (x + y) ^ p := rpow_pos_of_pos hsum p
    have ha : x / (x + y) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hy) hsum.le
    have hb : y / (x + y) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left hx) hsum.le
    have hap : (x / (x + y)) ^ p ≤ x / (x + y) := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [zero_rpow hp0.ne']
      · simpa using rpow_le_rpow_of_exponent_ge (div_pos hx_pos hsum) ha hp
    have hbp : (y / (x + y)) ^ p ≤ y / (x + y) := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [zero_rpow hp0.ne']
      · simpa using rpow_le_rpow_of_exponent_ge (div_pos hy_pos hsum) hb hp
    rw [div_rpow hx hsum.le] at hap
    rw [div_rpow hy hsum.le] at hbp
    have hdiv : (x ^ p + y ^ p) / (x + y) ^ p ≤ 1 := by
      rw [add_div]
      calc x ^ p / (x + y) ^ p + y ^ p / (x + y) ^ p
          ≤ x / (x + y) + y / (x + y) := add_le_add hap hbp
        _ = 1 := by rw [← add_div, div_self hsum.ne']
    exact (div_le_one hsum_p).mp hdiv

/-- **Two-term Minkowski `p`-norm inequality**: for `0 ≤ x`, `0 ≤ y`, and `1 ≤ p`,
`(x ^ p + y ^ p) ^ (1 / p) ≤ x + y`. -/
theorem rpow_add_rpow_le_self {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x ^ p + y ^ p) ^ (1 / p) ≤ x + y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc (x ^ p + y ^ p) ^ (1 / p)
      ≤ ((x + y) ^ p) ^ (1 / p) :=
        rpow_le_rpow (add_nonneg (rpow_nonneg hx p) (rpow_nonneg hy p))
          (rpow_add_rpow_le_add_rpow hx hy hp) (by positivity)
    _ = x + y := by rw [← rpow_mul (add_nonneg hx hy), mul_one_div_cancel hp0.ne', rpow_one]

end Real

namespace Finset

/-- **Power-mean inequality** on a nonempty finite set `s`: for `0 < q ≤ p` and `x : ι → ℝ`
nonnegative on `s`,
`((∑ i ∈ s, x i ^ q) / #s) ^ (1 / q) ≤ ((∑ i ∈ s, x i ^ p) / #s) ^ (1 / p)`. -/
theorem rpow_sum_div_card_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ((∑ i ∈ s, x i ^ q) / (#s : ℝ)) ^ (1 / q) ≤
      ((∑ i ∈ s, x i ^ p) / (#s : ℝ)) ^ (1 / p) := by
  have hp : 0 < p := hq.trans_le hqp
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hr : 1 ≤ p / q := (one_le_div hq).mpr hqp
  let w : ι → ℝ := fun _ ↦ (#s : ℝ)⁻¹
  let z : ι → ℝ := fun i ↦ x i ^ q
  have hw : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw' : ∑ i ∈ s, w i = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hz : ∀ i ∈ s, 0 ≤ z i := fun i hi ↦ Real.rpow_nonneg (hx i hi) q
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw hw' hz hr
  have hLHS : ∑ i ∈ s, w i * z i = (∑ i ∈ s, x i ^ q) / (#s : ℝ) := by
    dsimp only [w, z]
    rw [← mul_sum, div_eq_inv_mul]
  have hRHS : ∑ i ∈ s, w i * z i ^ (p / q) = (∑ i ∈ s, x i ^ p) / (#s : ℝ) := by
    dsimp only [w, z]
    rw [← mul_sum, mul_comm, div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hx i hi), mul_inv_cancel_left₀ hq.ne']
  rw [hLHS, hRHS] at hmean
  have hq_nonneg : 0 ≤ (∑ i ∈ s, x i ^ q) / (#s : ℝ) :=
    div_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) q) hcard_pos.le
  have hexp : (p / q) * (1 / p) = 1 / q := by field_simp [hp.ne', hq.ne']
  calc ((∑ i ∈ s, x i ^ q) / (#s : ℝ)) ^ (1 / q)
      = (((∑ i ∈ s, x i ^ q) / (#s : ℝ)) ^ (p / q)) ^ (1 / p) := by
        rw [← Real.rpow_mul hq_nonneg, hexp]
    _ ≤ ((∑ i ∈ s, x i ^ p) / (#s : ℝ)) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hq_nonneg _) hmean (by positivity)

/-- **Minkowski's inequality** on a `Finset` for `1 ≤ p`:
`(∑ i ∈ s, |x i + y i| ^ p) ^ (1 / p) ≤
  (∑ i ∈ s, |x i| ^ p) ^ (1 / p) + (∑ i ∈ s, |y i| ^ p) ^ (1 / p)`. -/
theorem rpow_sum_abs_add_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, |x i + y i| ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, |x i| ^ p) ^ (1 / p) + (∑ i ∈ s, |y i| ^ p) ^ (1 / p) :=
  Real.Lp_add_le s x y hp

/-- **Minkowski's inequality** on a `Finset` for nonnegative summands and `1 ≤ p`. -/
theorem rpow_sum_add_le_of_nonneg {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) :=
  Real.Lp_add_le_of_nonneg s hp hx hy

end Finset

/-! ### Uniform hypergraph degree powers -/

namespace TauCeti.UniformHypergraph

section DegreePower

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The **degree `p`-power sum** `∑ v : V, (H.degree v : ℝ) ^ p` of an `r`-uniform hypergraph `H`
on a finite vertex type `V`. -/
noncomputable def degreePower (H : UniformHypergraph r V) (p : ℝ) : ℝ :=
  ∑ v : V, (H.degree v : ℝ) ^ p

/-- Definitional unfolding of `H.degreePower p`. -/
lemma degreePower_def (H : UniformHypergraph r V) (p : ℝ) :
    H.degreePower p = ∑ v : V, (H.degree v : ℝ) ^ p := by rfl

/-- The degree `p`-power sum `H.degreePower p` is nonnegative for all `p : ℝ`. -/
theorem degreePower_nonneg (H : UniformHypergraph r V) (p : ℝ) : 0 ≤ H.degreePower p := by
  rw [degreePower_def]
  exact sum_nonneg fun v _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- At `p = 0`, `H.degreePower 0` equals the vertex count `Fintype.card V`. -/
@[simp, grind =] theorem degreePower_zero (H : UniformHypergraph r V) :
    H.degreePower 0 = (Fintype.card V : ℝ) := by
  simp [degreePower_def]

/-- At `p = 1`, `H.degreePower 1` equals `r * #H.edges` by the hypergraph handshaking identity. -/
@[simp, grind =] theorem degreePower_one (H : UniformHypergraph r V) :
    H.degreePower 1 = (r : ℝ) * (#H.edges : ℝ) := by
  rw [degreePower_def]
  simp only [Real.rpow_one]
  exact_mod_cast H.sum_degree_eq_mul_card_edges

/-- For `0 < p`, the empty `r`-uniform hypergraph has `degreePower p = 0`. -/
@[simp] theorem degreePower_empty {p : ℝ} (hp : 0 < p) :
    (empty r V).degreePower p = 0 := by
  simp [degreePower_def, Real.zero_rpow hp.ne']

/-- Bundled hypergraph isomorphisms preserve `degreePower p`. -/
theorem Iso.degreePower_eq {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) (p : ℝ) :
    F.degreePower p = H.degreePower p := by
  rw [degreePower_def, degreePower_def, ← φ.toEquiv.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  change (F.degree u : ℝ) ^ p = (H.degree (φ u) : ℝ) ^ p
  rw [φ.degree_eq u]

/-- Isomorphic uniform hypergraphs have equal `degreePower p`. -/
theorem IsIso.degreePower_eq {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (h : F.IsIso H) (p : ℝ) :
    F.degreePower p = H.degreePower p := by
  rcases isIso_iff.mp h with ⟨φ⟩
  exact φ.degreePower_eq p

/-- For `0 ≤ p`, `degreePower p` is monotone with respect to hyperedge inclusion. -/
theorem degreePower_mono_edges {H₁ H₂ : UniformHypergraph r V} (hsub : H₁.edges ⊆ H₂.edges)
    {p : ℝ} (hp : 0 ≤ p) : H₁.degreePower p ≤ H₂.degreePower p := by
  rw [degreePower_def, degreePower_def]
  refine sum_le_sum fun v _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp
  rw [degree_def, degree_def, incEdges_def, incEdges_def]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))

private lemma rpow_le_rpow_mul_rpow_sub {d M : ℝ} (hd : 0 ≤ d) (hdM : d ≤ M)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    d ^ p ≤ d ^ q * M ^ (p - q) := by
  have hp : 0 < p := hq.trans_le hqp
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  · calc d ^ p = d ^ (q + (p - q)) := by ring_nf
      _ = d ^ q * d ^ (p - q) := Real.rpow_add hd_pos q (p - q)
      _ ≤ d ^ q * M ^ (p - q) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hdM (sub_nonneg.mpr hqp))
          (Real.rpow_nonneg hd q)

/-- **Maximum-degree moment bound**: on a nonempty finite vertex type `V`, for `0 < q ≤ p`,
`H.degreePower p ≤ H.degreePower q * (H.maxDegree : ℝ) ^ (p - q)`. -/
theorem degreePower_le_mul_maxDegree_rpow [Nonempty V] (H : UniformHypergraph r V)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    H.degreePower p ≤ H.degreePower q * (H.maxDegree : ℝ) ^ (p - q) := by
  rw [degreePower_def, degreePower_def, sum_mul]
  refine sum_le_sum fun v _ ↦
    rpow_le_rpow_mul_rpow_sub (Nat.cast_nonneg _) (Nat.cast_le.mpr (H.degree_le_maxDegree v))
      hq hqp

private lemma degree_le_choose_sub_one (H : UniformHypergraph r V) (v : V) :
    H.degree v ≤ (Fintype.card V - 1).choose (r - 1) := by
  rw [degree_def]
  have hbij : #(H.incEdges v) = #((H.incEdges v).image (·.erase v)) := by
    refine (card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_).symm
    rw [← insert_erase (mem_incEdges_iff.mp he₁).2, ← insert_erase (mem_incEdges_iff.mp he₂).2,
      hEq]
  have hsub : (H.incEdges v).image (·.erase v) ⊆ (univ.erase v).powersetCard (r - 1) := by
    intro f hf
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    refine mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ e), ?_⟩
    rw [card_erase_of_mem hve, H.edge_card e heH]
  rw [hbij]
  calc #((H.incEdges v).image (·.erase v))
      ≤ #((univ.erase v).powersetCard (r - 1)) := card_le_card hsub
    _ = (Fintype.card V - 1).choose (r - 1) := by
      rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]

/-- **Vertex-cardinality moment bound**: for `1 ≤ r` and `0 < q ≤ p`,
`H.degreePower p ≤ H.degreePower q * (Fintype.card V : ℝ) ^ ((r - 1) * (p - q))`. -/
theorem degreePower_le_mul_card_rpow (H : UniformHypergraph r V) (hr : 1 ≤ r)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    H.degreePower p ≤
      H.degreePower q * (Fintype.card V : ℝ) ^ (((r : ℝ) - 1) * (p - q)) := by
  rw [degreePower_def, degreePower_def, sum_mul]
  refine sum_le_sum fun v _ ↦ ?_
  have hd_nat : H.degree v ≤ Fintype.card V ^ (r - 1) :=
    (degree_le_choose_sub_one H v).trans
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  have hd_real : (H.degree v : ℝ) ≤ (Fintype.card V : ℝ) ^ ((r : ℝ) - 1) := by
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_one]
    rw [← hsub, Real.rpow_natCast]
    exact_mod_cast hd_nat
  calc (H.degree v : ℝ) ^ p
      ≤ (H.degree v : ℝ) ^ q * ((Fintype.card V : ℝ) ^ ((r : ℝ) - 1)) ^ (p - q) :=
        rpow_le_rpow_mul_rpow_sub (Nat.cast_nonneg _) hd_real hq hqp
    _ = (H.degree v : ℝ) ^ q * (Fintype.card V : ℝ) ^ (((r : ℝ) - 1) * (p - q)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]

/-- **Power-mean inequality for hypergraph degree powers**: when `0 < Fintype.card V` and
`0 < q ≤ p`, `(H.degreePower q / |V|) ^ (1 / q) ≤ (H.degreePower p / |V|) ^ (1 / p)`. -/
theorem degreePower_powerMean (H : UniformHypergraph r V) (hV : 0 < Fintype.card V)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (H.degreePower q / (Fintype.card V : ℝ)) ^ (1 / q) ≤
      (H.degreePower p / (Fintype.card V : ℝ)) ^ (1 / p) := by
  have hne : (univ : Finset V).Nonempty := card_pos.mp (by simpa using hV)
  simpa [degreePower_def] using
    Finset.rpow_sum_div_card_le hne (fun v _ ↦ Nat.cast_nonneg (H.degree v)) hq hqp

end DegreePower

end TauCeti.UniformHypergraph

/-! ### Simple-graph degree powers and the `3`-walk Cauchy–Schwarz inequality -/

namespace SimpleGraph

section GraphDegreePower

variable {V : Type*} [Fintype V]

/-- The **degree `p`-power sum** `∑ v : V, (G.degree v : ℝ) ^ p` of a finite simple graph `G`. -/
noncomputable def degreePower (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : ℝ :=
  ∑ v : V, (G.degree v : ℝ) ^ p

/-- Definitional unfolding of `G.degreePower p`. -/
lemma degreePower_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    G.degreePower p = ∑ v : V, (G.degree v : ℝ) ^ p := by rfl

/-- `G.degreePower p` is nonnegative for all `p : ℝ`. -/
theorem degreePower_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    0 ≤ G.degreePower p :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- At `p = 1`, `G.degreePower 1` equals `2 * #G.edgeFinset` by graph handshaking. -/
@[simp, grind =] theorem degreePower_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreePower 1 = 2 * (#G.edgeFinset : ℝ) := by
  rw [degreePower_def]
  simp only [Real.rpow_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The **left degree `p`-power sum** `∑ v ∈ V₁, (G.degree v : ℝ) ^ p` over a vertex subset
`V₁ : Finset V`. -/
noncomputable def leftDegreePower (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ : Finset V) (p : ℝ) : ℝ :=
  ∑ v ∈ V₁, (G.degree v : ℝ) ^ p

/-- Definitional unfolding of `G.leftDegreePower V₁ p`. -/
lemma leftDegreePower_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ : Finset V) (p : ℝ) :
    G.leftDegreePower V₁ p = ∑ v ∈ V₁, (G.degree v : ℝ) ^ p := by rfl

/-- `G.leftDegreePower V₁ p` is nonnegative for all `p : ℝ`. -/
theorem leftDegreePower_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ : Finset V) (p : ℝ) : 0 ≤ G.leftDegreePower V₁ p :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- The **right degree `p`-power sum** `∑ v ∈ V₂, (G.degree v : ℝ) ^ p` over a vertex subset
`V₂ : Finset V`. -/
noncomputable def rightDegreePower (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₂ : Finset V) (p : ℝ) : ℝ :=
  ∑ v ∈ V₂, (G.degree v : ℝ) ^ p

/-- Definitional unfolding of `G.rightDegreePower V₂ p`. -/
lemma rightDegreePower_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₂ : Finset V) (p : ℝ) :
    G.rightDegreePower V₂ p = ∑ v ∈ V₂, (G.degree v : ℝ) ^ p := by rfl

/-- `G.rightDegreePower V₂ p` is nonnegative for all `p : ℝ`. -/
theorem rightDegreePower_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₂ : Finset V) (p : ℝ) : 0 ≤ G.rightDegreePower V₂ p :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- On a vertex bipartition `V = V₁ ⊔ V₂`, the left and right degree `p`-powers sum to
`G.degreePower p`. -/
theorem leftDegreePower_add_rightDegreePower [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = univ)
    (p : ℝ) : G.leftDegreePower V₁ p + G.rightDegreePower V₂ p = G.degreePower p := by
  rw [leftDegreePower_def, rightDegreePower_def, ← sum_union hdisj, hcov, degreePower_def]

/-- Viewing a finite simple graph `G` as a `2`-uniform hypergraph `G.toUniformHypergraph`
preserves `degreePower p`. -/
@[simp, grind =] theorem toUniformHypergraph_degreePower_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) :
    G.toUniformHypergraph.degreePower p = G.degreePower p := by
  simp [TauCeti.UniformHypergraph.degreePower_def, degreePower_def]

/-- At `p = 2`, `G.degreePower 2` equals the `2`-walk count `(G.adjWalkCount 2 : ℝ)`. -/
@[simp] theorem degreePower_two_eq_adjWalkCount_two [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.degreePower 2 = (G.adjWalkCount 2 : ℝ) := by
  rw [degreePower_def, G.adjWalkCount_two, Nat.cast_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  norm_cast

private lemma sum_adj_ite_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (∑ u : V, if G.Adj v u then 1 else 0) = G.degree v := by
  rw [← sum_filter]
  have hfilt : (univ.filter fun u ↦ G.Adj v u) = G.neighborFinset v := by
    ext u; simp [G.mem_neighborFinset]
  rw [hfilt, sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]

/-- The `3`-walk count `G.adjWalkCount 3` equals `∑ u : V, ∑ v : V, if G.Adj u v then d(u) d(v)
else 0`. -/
theorem adjWalkCount_three [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjWalkCount 3 = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree u * G.degree v else 0 := by
  let a : V → V → ℕ := fun u v ↦ if G.Adj u v then 1 else 0
  have hadj : ∀ u v, G.adjMatrix ℕ u v = a u v := fun u v ↦ by simp [a, adjMatrix_apply]
  have h1 := G.adjWalkCount_cast_eq_dotProduct ℕ 3
  norm_cast at h1
  rw [h1, show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, hadj, Pi.one_apply, mul_one, one_mul,
    sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; intro y; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  conv_lhs => arg 2; intro x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  have hrow : (∑ x : V, a x u) = G.degree u := by
    simpa only [a, adj_comm] using sum_adj_ite_eq_degree G u
  have hcol : (∑ y : V, a v y) = G.degree v := sum_adj_ite_eq_degree G v
  calc ∑ x : V, ∑ y : V, a x u * a u v * a v y
      = a u v * (∑ x : V, a x u) * (∑ y : V, a v y) := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        ring
    _ = if G.Adj v u then G.degree v * G.degree u else 0 := by
        rw [hrow, hcol]; dsimp only [a]; simp only [adj_comm]; split_ifs <;> ring

/-- **Blakley–Roy / Cauchy–Schwarz `3`-walk degree-power inequality**: for every finite simple
graph `G`, `G.degreePower (3 / 2) ^ 2 ≤ |V| * G.adjWalkCount 3`. -/
theorem degreePower_three_halves_sq_le_mul_adjWalkCount_three [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreePower (3 / 2) ^ 2 ≤ (Fintype.card V : ℝ) * (G.adjWalkCount 3 : ℝ) := by
  let S : Finset (V × V) := univ.filter fun p ↦ G.Adj p.1 p.2
  let f : V × V → ℝ := fun p ↦ (Real.sqrt (G.degree p.2 : ℝ))⁻¹
  let g : V × V → ℝ := fun p ↦ Real.sqrt (G.degree p.1 : ℝ) * Real.sqrt (G.degree p.2 : ℝ)
  have hpos_right : ∀ p ∈ S, 0 < (G.degree p.2 : ℝ) := fun p hp ↦ by
    have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
    have hmem : p.1 ∈ G.neighborFinset p.2 := (G.mem_neighborFinset p.2 p.1).mpr hadj.symm
    exact Nat.cast_pos.mpr (G.card_neighborFinset_eq_degree p.2 ▸ card_pos.mpr ⟨p.1, hmem⟩)
  have hfg : ∑ p ∈ S, f p * g p = G.degreePower (3 / 2) := by
    have hterm : ∀ p ∈ S, f p * g p = Real.sqrt (G.degree p.1 : ℝ) := fun p hp ↦ by
      have hsq : Real.sqrt (G.degree p.2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hpos_right p hp)).ne'
      dsimp only [f, g]
      field_simp [hsq]
    rw [sum_congr rfl hterm, degreePower_def]
    simp only [S, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ ↦ ?_
    have hdeg : (∑ v : V, if G.Adj u v then Real.sqrt (G.degree u : ℝ) else 0) =
        (G.degree u : ℝ) * Real.sqrt (G.degree u : ℝ) := by
      have h1 : (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
        exact_mod_cast sum_adj_ite_eq_degree G u
      calc ∑ v : V, (if G.Adj u v then Real.sqrt (G.degree u : ℝ) else 0)
          = (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * Real.sqrt (G.degree u : ℝ) := by
            rw [sum_mul]; refine sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
        _ = (G.degree u : ℝ) * Real.sqrt (G.degree u : ℝ) := by rw [h1]
    rw [hdeg]
    rcases eq_or_lt_of_le (Nat.cast_nonneg (G.degree u) : (0 : ℝ) ≤ G.degree u) with h0 | hpos
    · rw [← h0, Real.sqrt_zero, mul_zero, Real.zero_rpow (by norm_num)]
    · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hpos, Real.rpow_one]
  have hf2 : ∑ p ∈ S, f p ^ 2 ≤ (Fintype.card V : ℝ) := by
    have hterm : ∀ p ∈ S, f p ^ 2 = ((G.degree p.2 : ℝ))⁻¹ := fun p _ ↦ by
      dsimp only [f]
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_congr rfl hterm]
    simp only [S, sum_filter, Fintype.sum_prod_type]
    rw [sum_comm]
    calc ∑ v : V, ∑ u : V, (if G.Adj u v then ((G.degree v : ℝ))⁻¹ else 0)
        ≤ ∑ _v : V, (1 : ℝ) := by
          refine sum_le_sum fun v _ ↦ ?_
          have h1 : (∑ u : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
            have := sum_adj_ite_eq_degree G v
            simpa only [adj_comm] using (by exact_mod_cast this :
              (∑ u : V, if G.Adj v u then (1 : ℝ) else 0) = (G.degree v : ℝ))
          calc ∑ u : V, (if G.Adj u v then ((G.degree v : ℝ))⁻¹ else 0)
              = (∑ u : V, if G.Adj u v then (1 : ℝ) else 0) * ((G.degree v : ℝ))⁻¹ := by
                rw [sum_mul]; refine sum_congr rfl fun u _ ↦ ?_; split_ifs <;> ring
            _ = (G.degree v : ℝ) * ((G.degree v : ℝ))⁻¹ := by rw [h1]
            _ ≤ 1 := by
              by_cases h0 : G.degree v = 0
              · simp [h0]
              · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)]
      _ = (Fintype.card V : ℝ) := by simp
  have hg2 : ∑ p ∈ S, g p ^ 2 = (G.adjWalkCount 3 : ℝ) := by
    have hterm : ∀ p ∈ S, g p ^ 2 = (G.degree p.1 : ℝ) * (G.degree p.2 : ℝ) := fun p _ ↦ by
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_congr rfl hterm, G.adjWalkCount_three]
    simp only [S, sum_filter, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
      CharP.cast_eq_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  rw [hfg, hg2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hf2 (Nat.cast_nonneg _))

end GraphDegreePower

end SimpleGraph

/-! ### `r`-partite uniform hypergraphs and covering numbers `τ_part`, `τ_ind` -/

namespace TauCeti.UniformHypergraph

section PartiteAndCovers

/-- Passing to a subhypergraph preserves `IsPartite`. -/
theorem IsPartite.mono_edges {r : ℕ} {V : Type*} {F₁ F₂ : UniformHypergraph r V}
    (h : F₂.IsPartite) (hsub : F₁.edges ⊆ F₂.edges) : F₁.IsPartite := by
  rcases isPartite_iff.mp h with ⟨c, hc⟩
  exact isPartite_iff.mpr ⟨c, fun e he ↦ hc e (hsub he)⟩

/-- Every complete `r`-partite `r`-uniform hypergraph `completeMultipartite s` is `r`-partite. -/
theorem IsPartite.completeMultipartite {r : ℕ} (s : Fin r → ℕ) :
    (UniformHypergraph.completeMultipartite s).IsPartite := by
  refine isPartite_iff.mpr ⟨Sigma.fst, fun e he _ hu _ hv hEq ↦ ?_⟩
  rcases (mem_completeMultipartite_edges_iff s).mp he with ⟨g, rfl⟩
  rcases mem_image.mp hu with ⟨i, _, rfl⟩
  rcases mem_image.mp hv with ⟨j, _, rfl⟩
  cases hEq
  rfl

private lemma card_filter_color_eq_one {r : ℕ} {V : Type*}
    {F : UniformHypergraph r V} {c : V → Fin r} {e : Finset V} (he : e ∈ F.edges)
    (hc : ∀ u ∈ e, ∀ v ∈ e, c u = c v → u = v) (i : Fin r) :
    #(e.filter fun u ↦ c u = i) = 1 := by
  classical
  have himg : e.image c = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hc, F.edge_card e he, Fintype.card_fin]
  have hmem : i ∈ e.image c := himg ▸ mem_univ i
  rcases mem_image.mp hmem with ⟨u, hue, rfl⟩
  rw [card_eq_one]
  refine ⟨u, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hue, rfl⟩, fun v hv ↦ ?_⟩⟩
  rcases mem_filter.mp hv with ⟨hve, hcv⟩
  exact hc v hve u hue hcv

/-- The **partition covering number** `τ_part(F)` of an `r`-uniform hypergraph `F` on `V`:
if `F` is `r`-partite, the minimum of `#S₁` over all subsets `S₁ : Finset V` and colorings
`c : {v : V // v ∉ S₁} → Fin (r - 1)` such that every hyperedge `e ∈ F.edges` meets `S₁` in `1`
vertex and each color class of `c` in `1` vertex; `0` if `F` is not `r`-partite. -/
noncomputable def partitionCoverNum {r : ℕ} {V : Type*} [DecidableEq V]
    (F : UniformHypergraph r V) : ℕ :=
  sInf ((fun S₁ : Finset V ↦ #S₁) '' {S₁ : Finset V | F.IsPartite ∧
    ∃ c : {v : V // v ∉ S₁} → Fin (r - 1), ∀ e ∈ F.edges, #(e ∩ S₁) = 1 ∧
      ∀ i : Fin (r - 1), #((e.subtype (· ∉ S₁)).filter fun u ↦ c u = i) = 1})

/-- Definitional unfolding of `F.partitionCoverNum`. -/
lemma partitionCoverNum_def {r : ℕ} {V : Type*} [DecidableEq V]
    (F : UniformHypergraph r V) :
    F.partitionCoverNum = sInf ((fun S₁ : Finset V ↦ #S₁) '' {S₁ : Finset V | F.IsPartite ∧
      ∃ c : {v : V // v ∉ S₁} → Fin (r - 1), ∀ e ∈ F.edges, #(e ∩ S₁) = 1 ∧
        ∀ i : Fin (r - 1), #((e.subtype (· ∉ S₁)).filter fun u ↦ c u = i) = 1}) := by rfl

/-- If `F` is not `r`-partite, then `F.partitionCoverNum = 0`. -/
theorem partitionCoverNum_eq_zero_of_not_isPartite {r : ℕ} {V : Type*} [DecidableEq V]
    {F : UniformHypergraph r V} (h : ¬ F.IsPartite) : F.partitionCoverNum = 0 := by
  rw [partitionCoverNum_def]
  have hemp : {S₁ : Finset V | F.IsPartite ∧
      ∃ c : {v : V // v ∉ S₁} → Fin (r - 1), ∀ e ∈ F.edges, #(e ∩ S₁) = 1 ∧
        ∀ i : Fin (r - 1), #((e.subtype (· ∉ S₁)).filter fun u ↦ c u = i) = 1} = ∅ := by
    ext S₁
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hpart ↦ False.elim (h hpart)
  rw [hemp, Set.image_empty, Nat.sInf_empty]

/-- For `1 ≤ r`, `F.partitionCoverNum` equals the minimum size of color class `0` over all rainbow
`r`-colorings `col : V → Fin r` of `F`. -/
theorem partitionCoverNum_eq_sInf_coloring {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r V) (hr : 1 ≤ r) :
    F.partitionCoverNum =
      sInf ((fun col : V → Fin r ↦ #(univ.filter fun v ↦ col v = ⟨0, hr⟩)) ''
        {col : V → Fin r | ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}) := by
  rw [partitionCoverNum_def]
  congr 1
  ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S₁, ⟨_, c, hc⟩, rfl⟩
    let col : V → Fin r := fun v ↦
      if hv : v ∈ S₁ then ⟨0, hr⟩ else ⟨(c ⟨v, hv⟩).val + 1, by have := (c ⟨v, hv⟩).isLt; omega⟩
    refine ⟨col, fun e he u hu v hv hEq ↦ ?_, ?_⟩
    · by_cases huS : u ∈ S₁ <;> by_cases hvS : v ∈ S₁
      · rcases card_eq_one.mp (hc e he).1 with ⟨w, hw⟩
        exact (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hu, huS⟩)).trans
          (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hv, hvS⟩)).symm
      · exfalso
        have hval := congrArg Fin.val hEq
        simp only [col, huS, hvS, ↓reduceDIte] at hval; omega
      · exfalso
        have hval := congrArg Fin.val hEq
        simp only [col, huS, hvS, ↓reduceDIte] at hval; omega
      · have hc_eq : c ⟨u, huS⟩ = c ⟨v, hvS⟩ := by
          ext; have hval := congrArg Fin.val hEq; simp only [col, huS, hvS, ↓reduceDIte] at hval
          omega
        rcases card_eq_one.mp ((hc e he).2 (c ⟨u, huS⟩)) with ⟨w, hw⟩
        have huw : (⟨u, huS⟩ : {x // x ∉ S₁}) = w :=
          mem_singleton.mp (hw ▸ mem_filter.mpr ⟨mem_subtype.mpr hu, rfl⟩)
        have hvw : (⟨v, hvS⟩ : {x // x ∉ S₁}) = w :=
          mem_singleton.mp (hw ▸ mem_filter.mpr ⟨mem_subtype.mpr hv, hc_eq.symm⟩)
        exact congrArg Subtype.val (huw.trans hvw.symm)
    · congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, col]
      split_ifs with hv
      · simp [hv]
      · simp only [hv, iff_false, Fin.ext_iff]; omega
  · rintro ⟨col, hcol, rfl⟩
    let S₁ : Finset V := univ.filter fun v ↦ col v = ⟨0, hr⟩
    have hnot0 : ∀ v : V, v ∉ S₁ → 1 ≤ (col v).val := fun v hv ↦ by
      have hne : col v ≠ ⟨0, hr⟩ := fun h0 ↦ hv (mem_filter.mpr ⟨mem_univ v, h0⟩)
      have hne_val : (col v).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    let c : {v : V // v ∉ S₁} → Fin (r - 1) := fun v ↦
      ⟨(col v.val).val - 1, by have := (col v.val).isLt; have := hnot0 v.val v.property; omega⟩
    refine ⟨S₁, ⟨isPartite_iff.mpr ⟨col, fun e he ⦃u⦄ hu ⦃v⦄ hv ↦ hcol e he u hu v hv⟩, c,
      fun e he ↦ ⟨?_, fun i ↦ ?_⟩⟩, rfl⟩
    · have h1 := card_filter_color_eq_one he (hcol e he) ⟨0, hr⟩
      convert h1 using 2; ext u; simp [S₁]
    · have hi_lt : i.val + 1 < r := by omega
      have h1 := card_filter_color_eq_one he (hcol e he) ⟨i.val + 1, hi_lt⟩
      have hbij : #((e.subtype (· ∉ S₁)).filter fun u ↦ c u = i) =
          #(e.filter fun u ↦ col u = ⟨i.val + 1, hi_lt⟩) := by
        refine card_bij (fun u _ ↦ u.val) ?_ ?_ (fun v hv ↦ ?_)
        · intro u hu
          rcases mem_filter.mp hu with ⟨hue, hcu⟩
          refine mem_filter.mpr ⟨mem_subtype.mp hue, Fin.ext ?_⟩
          have hge := hnot0 u.val u.property
          have hval := congrArg Fin.val hcu
          simp only [c] at hval ⊢
          omega
        · exact fun _ _ _ _ hEq ↦ Subtype.ext hEq
        · rcases mem_filter.mp hv with ⟨hve, hcv⟩
          have hvS : v ∉ S₁ := by
            simp only [S₁, mem_filter, mem_univ, true_and, hcv, Fin.ext_iff]; omega
          refine ⟨⟨v, hvS⟩, mem_filter.mpr ⟨mem_subtype.mpr hve, Fin.ext ?_⟩, rfl⟩
          simp [c, hcv]
      exact hbij.trans h1

/-- The **independent covering number** `τ_ind(F)` of an `r`-uniform hypergraph `F` on `V`:
the minimum of `#S` over all `S : Finset V` meeting every hyperedge `e ∈ F.edges` in `1` vertex,
or `0` if no such `S` exists. -/
noncomputable def indepCoverNum {r : ℕ} {V : Type*} [DecidableEq V]
    (F : UniformHypergraph r V) : ℕ :=
  sInf ((fun S : Finset V ↦ #S) '' {S : Finset V | ∀ e ∈ F.edges, #(e ∩ S) = 1})

/-- Definitional unfolding of `F.indepCoverNum`. -/
lemma indepCoverNum_def {r : ℕ} {V : Type*} [DecidableEq V]
    (F : UniformHypergraph r V) :
    F.indepCoverNum =
      sInf ((fun S : Finset V ↦ #S) '' {S : Finset V | ∀ e ∈ F.edges, #(e ∩ S) = 1}) := by rfl

/-- Any subset `S` meeting every edge of `F` in `1` vertex satisfies `F.indepCoverNum ≤ #S`. -/
theorem indepCoverNum_le_of_forall_card_inter {r : ℕ} {V : Type*} [DecidableEq V]
    {F : UniformHypergraph r V} {S : Finset V} (hS : ∀ e ∈ F.edges, #(e ∩ S) = 1) :
    F.indepCoverNum ≤ #S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- For every `r`-partite `r`-uniform hypergraph `F`, `F.indepCoverNum ≤ F.partitionCoverNum`. -/
theorem indepCoverNum_le_partitionCoverNum {r : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    {F : UniformHypergraph r V} (hF : F.IsPartite) :
    F.indepCoverNum ≤ F.partitionCoverNum := by
  have := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases isPartite_iff.mp hF with ⟨c, _⟩
    have : IsEmpty V := ⟨fun v ↦ Fin.elim0 (c v)⟩
    have h0 : F.indepCoverNum = 0 := by
      rw [indepCoverNum_def]
      rcases ((fun S : Finset V ↦ #S) ''
          {S : Finset V | ∀ e ∈ F.edges, #(e ∩ S) = 1}).eq_empty_or_nonempty
        with hemp | ⟨_, ⟨S, hS, rfl⟩⟩
      · rw [hemp, Nat.sInf_empty]
      · exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨S, hS, by simp [Subsingleton.elim S ∅]⟩)
    rw [h0]; exact Nat.zero_le _
  · rw [F.partitionCoverNum_eq_sInf_coloring hr]
    rcases isPartite_iff.mp hF with ⟨col₀, hcol₀⟩
    have hne : ((fun col : V → Fin r ↦ #(univ.filter fun v ↦ col v = ⟨0, hr⟩)) ''
        {col : V → Fin r | ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty :=
      ⟨_, ⟨col₀, fun e he u hu v hv ↦ hcol₀ e he hu hv, rfl⟩⟩
    rcases Nat.sInf_mem hne with ⟨col, hcol, hEq⟩
    rw [← hEq]
    refine indepCoverNum_le_of_forall_card_inter fun e he ↦ ?_
    have h1 := card_filter_color_eq_one he (hcol e he) ⟨0, hr⟩
    convert h1 using 2; ext u; simp

/-- For every `2`-uniform hypergraph `F`, `F.indepCoverNum = F.partitionCoverNum`. -/
theorem indepCoverNum_eq_partitionCoverNum_of_two {V : Type*} [DecidableEq V]
    (F : UniformHypergraph 2 V) : F.indepCoverNum = F.partitionCoverNum := by
  rw [indepCoverNum_def, partitionCoverNum_def]
  congr 1
  ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hpart : F.IsPartite := by
      refine isPartite_iff.mpr ⟨fun v ↦ if v ∈ S then 0 else 1, fun e he ⦃u⦄ hu ⦃v⦄ hv hEq ↦ ?_⟩
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · rcases card_eq_one.mp (hS e he) with ⟨w, hw⟩
        exact (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hu, huS⟩)).trans
          (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hv, hvS⟩)).symm
      · simp [huS, hvS] at hEq
      · simp [huS, hvS] at hEq
      · have hdiff : #(e \ S) = 1 := by
          have := card_sdiff_add_card_inter e S
          rw [F.edge_card e he, hS e he] at this; omega
        rcases card_eq_one.mp hdiff with ⟨w, hw⟩
        exact (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hu, huS⟩)).trans
          (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hv, hvS⟩)).symm
    refine ⟨S, ⟨hpart, fun _ ↦ 0, fun e he ↦ ⟨hS e he, fun i ↦ ?_⟩⟩, rfl⟩
    fin_cases i
    simp only [Fin.zero_eta, filter_true]
    have hbij : #(e.subtype (· ∉ S)) = #(e \ S) := by
      refine card_bij (fun u _ ↦ u.val) (fun u hu ↦ mem_sdiff.mpr ⟨mem_subtype.mp hu, u.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ?_
      rcases mem_sdiff.mp hv with ⟨hve, hvS⟩
      exact ⟨⟨v, hvS⟩, mem_subtype.mpr hve, rfl⟩
    rw [hbij]
    have := card_sdiff_add_card_inter e S
    rw [F.edge_card e he, hS e he] at this; omega
  · rintro ⟨S, ⟨_, _, hc⟩, rfl⟩
    exact ⟨S, fun e he ↦ (hc e he).1, rfl⟩

/-- The `12`-vertex `3`-partite `3`-uniform hypergraph on `Fin 12` whose parts `{0,1,2,3}`,
`{4,5,6,7}`, `{8,9,10,11}` have apexes `0, 4, 8` and edges meeting each part in `1` vertex and
`{0, 4, 8}` in `1` vertex. -/
private def sepThreeGraphFin12 : UniformHypergraph 3 (Fin 12) where
  edges := (univ.powersetCard 3).filter fun e ↦
    #(e ∩ {0, 1, 2, 3}) = 1 ∧ #(e ∩ {4, 5, 6, 7}) = 1 ∧ #(e ∩ {8, 9, 10, 11}) = 1 ∧
      #(e ∩ {0, 4, 8}) = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma triple_inter_singleton {α : Type*} [DecidableEq α] {x y z : α} {P : Finset α}
    (hx : x ∈ P) (hy : y ∉ P) (hz : z ∉ P) :
    ({x, y, z} : Finset α) ∩ P = {x} := by
  ext w
  simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h3 ↦
    h3.elim (fun hyw ↦ False.elim (hy (hyw ▸ h2))) fun hzw ↦ False.elim (hz (hzw ▸ h2)),
    fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hx⟩⟩

private lemma mem_sepThreeGraphFin12_triple {x y z : Fin 12}
    (hx : x ∈ ({0, 1, 2, 3} : Finset (Fin 12)))
    (hy : y ∈ ({4, 5, 6, 7} : Finset (Fin 12)))
    (hz : z ∈ ({8, 9, 10, 11} : Finset (Fin 12)))
    (hap : #(({x, y, z} : Finset (Fin 12)) ∩ {0, 4, 8}) = 1) :
    ({x, y, z} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa using hx
  have hy' : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by simpa using hy
  have hz' : z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 := by simpa using hz
  have hx4 : x.val < 4 := by rcases hx' with rfl | rfl | rfl | rfl <;> decide
  have hy4 : 4 ≤ y.val ∧ y.val < 8 := by rcases hy' with rfl | rfl | rfl | rfl <;> decide
  have hz8 : 8 ≤ z.val := by rcases hz' with rfl | rfl | rfl | rfl <;> decide
  have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
  have hxz : x ≠ z := fun h ↦ by have := congrArg Fin.val h; omega
  have hyz : y ≠ z := fun h ↦ by have := congrArg Fin.val h; omega
  have hyA : y ∉ ({0, 1, 2, 3} : Finset (Fin 12)) := by
    rcases hy' with rfl | rfl | rfl | rfl <;> decide
  have hzA : z ∉ ({0, 1, 2, 3} : Finset (Fin 12)) := by
    rcases hz' with rfl | rfl | rfl | rfl <;> decide
  have hxB : x ∉ ({4, 5, 6, 7} : Finset (Fin 12)) := by
    rcases hx' with rfl | rfl | rfl | rfl <;> decide
  have hzB : z ∉ ({4, 5, 6, 7} : Finset (Fin 12)) := by
    rcases hz' with rfl | rfl | rfl | rfl <;> decide
  have hxC : x ∉ ({8, 9, 10, 11} : Finset (Fin 12)) := by
    rcases hx' with rfl | rfl | rfl | rfl <;> decide
  have hyC : y ∉ ({8, 9, 10, 11} : Finset (Fin 12)) := by
    rcases hy' with rfl | rfl | rfl | rfl <;> decide
  rw [sepThreeGraphFin12, mem_filter, mem_powersetCard]
  refine ⟨⟨subset_univ _, by simp [hxy, hxz, hyz]⟩, ?_, ?_, ?_, hap⟩
  · rw [triple_inter_singleton hx hyA hzA, card_singleton]
  · have hperm : ({x, y, z} : Finset (Fin 12)) = {y, x, z} := by ext w; simp [or_left_comm]
    rw [hperm, triple_inter_singleton hy hxB hzB, card_singleton]
  · have hperm : ({x, y, z} : Finset (Fin 12)) = {z, x, y} := by
      ext w; simp [or_comm, or_left_comm]
    rw [hperm, triple_inter_singleton hz hxC hyC, card_singleton]

private lemma apex_subset_of_indepCover_sepThreeGraphFin12 {S : Finset (Fin 12)}
    (hS : ∀ e ∈ sepThreeGraphFin12.edges, #(e ∩ S) = 1) (hcard : #S ≤ 3) :
    ({0, 4, 8} : Finset (Fin 12)) ⊆ S := by
  have hnotA : ¬ ({1, 2, 3} : Finset (Fin 12)) ⊆ S := fun hsub ↦ by
    have hEq : S = {1, 2, 3} := (eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    have h1 := hS _ (by decide : ({0, 5, 9} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges)
    rw [hEq] at h1; exact absurd h1 (by decide)
  have hnotB : ¬ ({5, 6, 7} : Finset (Fin 12)) ⊆ S := fun hsub ↦ by
    have hEq : S = {5, 6, 7} := (eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    have h1 := hS _ (by decide : ({1, 4, 9} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges)
    rw [hEq] at h1; exact absurd h1 (by decide)
  have hnotC : ¬ ({9, 10, 11} : Finset (Fin 12)) ⊆ S := fun hsub ↦ by
    have hEq : S = {9, 10, 11} := (eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    have h1 := hS _ (by decide : ({1, 5, 8} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges)
    rw [hEq] at h1; exact absurd h1 (by decide)
  rcases not_subset.mp hnotA with ⟨ai, hai, haiS⟩
  rcases not_subset.mp hnotB with ⟨bj, hbj, hbjS⟩
  rcases not_subset.mp hnotC with ⟨ck, hck, hckS⟩
  have hmem_of_triple : ∀ {p q r : Fin 12},
      ({p, q, r} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges → q ∉ S → r ∉ S → p ∈ S := by
    intro p q r he hqS hrS
    rcases card_eq_one.mp (hS _ he) with ⟨w, hw⟩
    rcases mem_inter.mp (hw ▸ mem_singleton_self w) with ⟨hwpqr, hwS⟩
    simp only [mem_insert, mem_singleton] at hwpqr
    rcases hwpqr with rfl | rfl | rfl
    · exact hwS
    · exact False.elim (hqS hwS)
    · exact False.elim (hrS hwS)
  have hai' : ai = 1 ∨ ai = 2 ∨ ai = 3 := by simpa using hai
  have hbj' : bj = 5 ∨ bj = 6 ∨ bj = 7 := by simpa using hbj
  have hck' : ck = 9 ∨ ck = 10 ∨ ck = 11 := by simpa using hck
  have hai0 : ai ∉ ({0, 4, 8} : Finset (Fin 12)) := by rcases hai' with rfl | rfl | rfl <;> decide
  have hbj0 : bj ∉ ({0, 4, 8} : Finset (Fin 12)) := by rcases hbj' with rfl | rfl | rfl <;> decide
  have hck0 : ck ∉ ({0, 4, 8} : Finset (Fin 12)) := by rcases hck' with rfl | rfl | rfl <;> decide
  have h0S : (0 : Fin 12) ∈ S := by
    refine hmem_of_triple (mem_sepThreeGraphFin12_triple (by decide)
      (mem_insert_of_mem hbj) (mem_insert_of_mem hck) ?_) hbjS hckS
    rw [triple_inter_singleton (by decide) hbj0 hck0, card_singleton]
  have h4S : (4 : Fin 12) ∈ S := by
    have he : ({4, ai, ck} : Finset (Fin 12)) = {ai, 4, ck} := by
      ext v; simp only [mem_insert, mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
          fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
          fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3))⟩
    refine hmem_of_triple (he ▸ mem_sepThreeGraphFin12_triple
      (mem_insert_of_mem hai) (by decide) (mem_insert_of_mem hck) ?_) haiS hckS
    rw [← he, triple_inter_singleton (by decide) hai0 hck0, card_singleton]
  have h8S : (8 : Fin 12) ∈ S := by
    have he : ({8, ai, bj} : Finset (Fin 12)) = {ai, bj, 8} := by
      ext v; simp only [mem_insert, mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr h1))
          fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inl h3)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
          fun h2 ↦ h2.elim (fun h3 ↦ Or.inr (Or.inr h3)) Or.inl⟩
    refine hmem_of_triple (he ▸ mem_sepThreeGraphFin12_triple
      (mem_insert_of_mem hai) (mem_insert_of_mem hbj) (by decide) ?_) haiS hbjS
    rw [← he, triple_inter_singleton (by decide) hai0 hbj0, card_singleton]
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- **Strict separation of `τ_ind` and `τ_part` for `r = 3`**: there exists a `12`-vertex
`3`-partite `3`-uniform hypergraph `F` on `Fin 12` with `F.indepCoverNum = 3` and
`F.partitionCoverNum = 4`. -/
theorem exists_threeGraph_indepCoverNum_lt_partitionCoverNum :
    ∃ F : UniformHypergraph 3 (Fin 12),
      F.IsPartite ∧ F.indepCoverNum = 3 ∧ F.partitionCoverNum = 4 := by
  let col₀ : Fin 12 → Fin 3 := fun v ↦ ⟨v.val / 4, by omega⟩
  have hcol₀ : ∀ e ∈ sepThreeGraphFin12.edges, ∀ u ∈ e, ∀ v ∈ e, col₀ u = col₀ v → u = v := by
    intro e he u hue v hve hEq
    have hf := (mem_filter.mp he).2
    have hsame : ∀ P : Finset (Fin 12), #(e ∩ P) = 1 → u ∈ P → v ∈ P → u = v :=
      fun P hP huP hvP ↦ by
        rcases card_eq_one.mp hP with ⟨w, hw⟩
        exact (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hue, huP⟩)).trans
          (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hve, hvP⟩)).symm
    have hi : ∀ i : Fin 3, col₀ u = i → col₀ v = i → u = v := fun i hui hvi ↦ by
      fin_cases i
      · exact hsame {0, 1, 2, 3} hf.1
          (by fin_cases u <;> simp_all [col₀]) (by fin_cases v <;> simp_all [col₀])
      · exact hsame {4, 5, 6, 7} hf.2.1
          (by fin_cases u <;> simp_all [col₀]) (by fin_cases v <;> simp_all [col₀])
      · exact hsame {8, 9, 10, 11} hf.2.2.1
          (by fin_cases u <;> simp_all [col₀]) (by fin_cases v <;> simp_all [col₀])
    exact hi (col₀ u) rfl hEq.symm
  refine ⟨sepThreeGraphFin12,
    isPartite_iff.mpr ⟨col₀, fun e he u hu v hv ↦ hcol₀ e he u hu v hv⟩, ?_, ?_⟩
  · have hle : sepThreeGraphFin12.indepCoverNum ≤ 3 :=
      (indepCoverNum_le_of_forall_card_inter
        fun e he ↦ (mem_filter.mp he).2.2.2.2).trans (by decide)
    refine le_antisymm hle ?_
    rw [indepCoverNum_def]
    have hne : ((fun S : Finset (Fin 12) ↦ #S) ''
        {S : Finset (Fin 12) | ∀ e ∈ sepThreeGraphFin12.edges, #(e ∩ S) = 1}).Nonempty :=
      ⟨3, ⟨{0, 4, 8}, fun e he ↦ (mem_filter.mp he).2.2.2.2, by decide⟩⟩
    rcases Nat.sInf_mem hne with ⟨S, hS, hEq⟩
    rw [← hEq]
    by_contra! hlt
    have hsub := apex_subset_of_indepCover_sepThreeGraphFin12 hS (by omega)
    have h3 : 3 ≤ #S := (by decide : 3 = #({0, 4, 8} : Finset (Fin 12))) ▸ card_le_card hsub
    omega
  · rw [sepThreeGraphFin12.partitionCoverNum_eq_sInf_coloring (by omega)]
    have hfilt0 : #(univ.filter fun v : Fin 12 ↦ col₀ v = ⟨0, by omega⟩) = 4 := by decide
    have hle : sInf ((fun col : Fin 12 → Fin 3 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
        {col : Fin 12 → Fin 3 | ∀ e ∈ sepThreeGraphFin12.edges,
          ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}) ≤ 4 :=
      hfilt0 ▸ Nat.sInf_le ⟨col₀, hcol₀, rfl⟩
    refine le_antisymm hle ?_
    have hne : ((fun col : Fin 12 → Fin 3 ↦ #(univ.filter fun v ↦ col v = ⟨0, by omega⟩)) ''
        {col : Fin 12 → Fin 3 | ∀ e ∈ sepThreeGraphFin12.edges,
          ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty := ⟨4, ⟨col₀, hcol₀, hfilt0⟩⟩
    rcases Nat.sInf_mem hne with ⟨col, hcol, hEq⟩
    rw [← hEq]
    by_contra! hlt
    let S₁ : Finset (Fin 12) := univ.filter fun v ↦ col v = ⟨0, by omega⟩
    have hS₁_lt : #S₁ < 4 := hlt
    have hS₁_cov : ∀ e ∈ sepThreeGraphFin12.edges, #(e ∩ S₁) = 1 := fun e he ↦ by
      have h1 := card_filter_color_eq_one he (hcol e he) ⟨0, by omega⟩
      have hEq : e ∩ S₁ = e.filter fun u ↦ col u = ⟨0, by omega⟩ := by ext u; simp [S₁]
      rw [hEq]
      exact h1
    have hsub := apex_subset_of_indepCover_sepThreeGraphFin12 hS₁_cov (by omega)
    have hcardS₁ : #S₁ ≤ #({0, 4, 8} : Finset (Fin 12)) := by
      have h3 : #({0, 4, 8} : Finset (Fin 12)) = 3 := by decide
      omega
    have hEqS₁ : S₁ = {0, 4, 8} := (eq_of_subset_of_card_le hsub hcardS₁).symm
    have hne0 : ∀ v : Fin 12, v ∉ ({0, 4, 8} : Finset (Fin 12)) → col v ≠ 0 := fun v hv h0 ↦ by
      have : v ∈ S₁ := mem_filter.mpr ⟨mem_univ v, h0⟩
      rw [hEqS₁] at this
      exact hv this
    have hc10 : col 1 ≠ 0 := hne0 1 (by decide)
    have hc50 : col 5 ≠ 0 := hne0 5 (by decide)
    have hc90 : col 9 ≠ 0 := hne0 9 (by decide)
    have he1 : ({0, 5, 9} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges := by decide
    have he2 : ({1, 4, 9} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges := by decide
    have he3 : ({1, 5, 8} : Finset (Fin 12)) ∈ sepThreeGraphFin12.edges := by decide
    have h59 : col 5 ≠ col 9 :=
      fun h ↦ absurd (hcol _ he1 5 (by decide) 9 (by decide) h) (by decide)
    have h19 : col 1 ≠ col 9 :=
      fun h ↦ absurd (hcol _ he2 1 (by decide) 9 (by decide) h) (by decide)
    have h15 : col 1 ≠ col 5 :=
      fun h ↦ absurd (hcol _ he3 1 (by decide) 5 (by decide) h) (by decide)
    have := (col 1).isLt; have := (col 5).isLt; have := (col 9).isLt
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at hc10 hc50 hc90 h59 h19 h15
    omega

/-- The **family partition covering number** `τ_part(ℱ)` of a family `ℱ` of `r`-uniform
hypergraphs, defined as the infimum of `G.2.partitionCoverNum` over all `r`-partite members
`G ∈ ℱ` (`0` if `ℱ` contains no `r`-partite member). -/
noncomputable def familyPartitionCoverNum (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℕ :=
  sInf ((fun G : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ G.2.partitionCoverNum) ''
    {G ∈ ℱ | G.2.IsPartite})

/-- Definitional unfolding of `familyPartitionCoverNum r ℱ`. -/
lemma familyPartitionCoverNum_def (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    familyPartitionCoverNum r ℱ =
      sInf ((fun G : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ G.2.partitionCoverNum) ''
        {G ∈ ℱ | G.2.IsPartite}) := by rfl

/-- Every `r`-partite member `G ∈ ℱ` satisfies
`familyPartitionCoverNum r ℱ ≤ G.2.partitionCoverNum`. -/
theorem familyPartitionCoverNum_le {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ ℱ) (hpart : G.2.IsPartite) :
    familyPartitionCoverNum r ℱ ≤ G.2.partitionCoverNum :=
  Nat.sInf_le ⟨G, ⟨hG, hpart⟩, rfl⟩

/-- The **family independent covering number** `τ_ind(ℱ)` of a family `ℱ` of `r`-uniform
hypergraphs, defined as the infimum of `G.2.indepCoverNum` over all `r`-partite members `G ∈ ℱ`
(`0` if `ℱ` contains no `r`-partite member). -/
noncomputable def familyIndepCoverNum (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℕ :=
  sInf ((fun G : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ G.2.indepCoverNum) ''
    {G ∈ ℱ | G.2.IsPartite})

/-- Definitional unfolding of `familyIndepCoverNum r ℱ`. -/
lemma familyIndepCoverNum_def (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    familyIndepCoverNum r ℱ =
      sInf ((fun G : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ G.2.indepCoverNum) ''
        {G ∈ ℱ | G.2.IsPartite}) := by rfl

/-- Every `r`-partite member `G ∈ ℱ` satisfies `familyIndepCoverNum r ℱ ≤ G.2.indepCoverNum`. -/
theorem familyIndepCoverNum_le {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ ℱ) (hpart : G.2.IsPartite) :
    familyIndepCoverNum r ℱ ≤ G.2.indepCoverNum :=
  Nat.sInf_le ⟨G, ⟨hG, hpart⟩, rfl⟩

/-- For every family `ℱ` of `r`-uniform hypergraphs, `τ_ind(ℱ) ≤ τ_part(ℱ)`. -/
theorem familyIndepCoverNum_le_familyPartitionCoverNum (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    familyIndepCoverNum r ℱ ≤ familyPartitionCoverNum r ℱ := by
  by_cases hne : {G ∈ ℱ | G.2.IsPartite}.Nonempty
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨G, ⟨hG, hpart⟩, rfl⟩
    exact (familyIndepCoverNum_le hG hpart).trans (indepCoverNum_le_partitionCoverNum hpart)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [familyIndepCoverNum_def, familyPartitionCoverNum_def, hne]
    simp

/-- For `2`-uniform hypergraph families `ℱ`, `τ_ind(ℱ) = τ_part(ℱ)`. -/
theorem familyIndepCoverNum_eq_familyPartitionCoverNum_of_two
    (ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))) :
    familyIndepCoverNum 2 ℱ = familyPartitionCoverNum 2 ℱ := by
  rw [familyIndepCoverNum_def, familyPartitionCoverNum_def]
  congr 1
  ext k
  simp [indepCoverNum_eq_partitionCoverNum_of_two]

end PartiteAndCovers

/-! ### Star-like hypergraphs `S^r(n, t)`, semibipartite hypergraphs, and `p`-norm Turán numbers
-/

section StarLikeAndTuran

/-- The **star-like `r`-uniform hypergraph** `S^r(n, t)` on `Fin n`, whose hyperedges are all
`r`-element subsets `e ⊆ Fin n` meeting the center `{v : Fin n | v.val < t}` in `1` vertex. -/
def starLikeHypergraph (r n t : ℕ) : UniformHypergraph r (Fin n) where
  edges := (univ.powersetCard r).filter fun e ↦ #(e ∩ univ.filter (·.val < t)) = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `starLikeHypergraph r n t`. -/
lemma starLikeHypergraph_def (r n t : ℕ) :
    starLikeHypergraph r n t =
      ⟨(univ.powersetCard r).filter fun e ↦ #(e ∩ univ.filter (·.val < t)) = 1,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- The hyperedge finset of `starLikeHypergraph r n t`. -/
lemma edges_starLikeHypergraph (r n t : ℕ) :
    (starLikeHypergraph r n t).edges =
      (univ.powersetCard r).filter fun e ↦ #(e ∩ univ.filter (·.val < t)) = 1 := by rfl

/-- Membership characterization of `(starLikeHypergraph r n t).edges`. -/
@[simp, grind =] lemma mem_edges_starLikeHypergraph_iff {r n t : ℕ} {e : Finset (Fin n)} :
    e ∈ (starLikeHypergraph r n t).edges ↔
      #e = r ∧ #(e ∩ univ.filter (·.val < t)) = 1 := by
  rw [edges_starLikeHypergraph, mem_filter, mem_powersetCard]
  simp

private lemma card_filter_lt_eq {n t : ℕ} (ht : t ≤ n) :
    #(univ.filter fun v : Fin n ↦ v.val < t) = t := by
  have hbij : #(univ.filter fun v : Fin n ↦ v.val < t) = #(univ : Finset (Fin t)) := by
    refine card_bij (fun v hv ↦ (⟨v.val, (mem_filter.mp hv).2⟩ : Fin t)) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun i _ ↦ ?_
    exact ⟨⟨i.val, i.isLt.trans_le ht⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩
  rw [hbij, card_fin]

private lemma card_filter_ge_eq {n t : ℕ} (ht : t ≤ n) :
    #(univ.filter fun v : Fin n ↦ ¬ v.val < t) = n - t := by
  have hcompl : (univ.filter fun v : Fin n ↦ ¬ v.val < t) =
      univ \ (univ.filter fun v : Fin n ↦ v.val < t) := by
    ext v; simp
  rw [hcompl, card_sdiff_of_subset (subset_univ _), card_fin, card_filter_lt_eq ht]

/-- Every center vertex `v` (`v.val < t`) of `S^r(n, t)` has degree `(n - t).choose (r - 1)` when
`1 ≤ r` and `t ≤ n`. -/
theorem degree_starLikeHypergraph_of_lt {r n t : ℕ} (hr : 1 ≤ r) (ht : t ≤ n)
    {v : Fin n} (hv : v.val < t) :
    (starLikeHypergraph r n t).degree v = (n - t).choose (r - 1) := by
  let A : Finset (Fin n) := univ.filter (·.val < t)
  let B : Finset (Fin n) := univ.filter (¬ ·.val < t)
  have hvA : v ∈ A := mem_filter.mpr ⟨mem_univ v, hv⟩
  rw [degree_def]
  have hbij : #((starLikeHypergraph r n t).incEdges v) = #(B.powersetCard (r - 1)) := by
    refine card_bij' (fun e _ ↦ e.erase v) (fun f _ ↦ insert v f) ?_ ?_
      (fun _ he ↦ insert_erase (mem_incEdges_iff.mp he).2) fun f hf ↦
        erase_insert fun hmem ↦ (mem_filter.mp ((mem_powersetCard.mp hf).1 hmem)).2 hv
    · intro e he
      rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
      rcases mem_edges_starLikeHypergraph_iff.mp heH with ⟨her, heA⟩
      rcases card_eq_one.mp heA with ⟨w, hw⟩
      have hvw : v = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hve, hvA⟩)
      refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, by rw [card_erase_of_mem hve, her]⟩
      rcases mem_erase.mp hu with ⟨huv, hue⟩
      refine mem_filter.mpr ⟨mem_univ u, fun hlt ↦ huv ?_⟩
      exact (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ u, hlt⟩⟩)).trans
        hvw.symm
    · intro f hf
      rcases mem_powersetCard.mp hf with ⟨hfB, hfcard⟩
      have hvf : v ∉ f := fun hmem ↦ (mem_filter.mp (hfB hmem)).2 hv
      have hinter : insert v f ∩ A = {v} := by
        ext u
        simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun huf ↦
          False.elim ((mem_filter.mp (hfB huf)).2 (mem_filter.mp h2).2),
          fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hvA⟩⟩
      exact mem_incEdges_iff.mpr ⟨mem_edges_starLikeHypergraph_iff.mpr
        ⟨by rw [card_insert_of_notMem hvf, hfcard]; omega, by rw [hinter, card_singleton]⟩,
        mem_insert_self v f⟩
  rw [hbij, card_powersetCard, card_filter_ge_eq ht]

/-- For `1 ≤ r` and `t ≤ n`, the edge count of `S^r(n, t)` equals `t * (n - t).choose (r - 1)`. -/
theorem card_edges_starLikeHypergraph {r n t : ℕ} (hr : 1 ≤ r) (ht : t ≤ n) :
    #(starLikeHypergraph r n t).edges = t * (n - t).choose (r - 1) := by
  let A : Finset (Fin n) := univ.filter (·.val < t)
  calc #(starLikeHypergraph r n t).edges
      = ∑ e ∈ (starLikeHypergraph r n t).edges, #(e ∩ A) := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun e he ↦ (mem_edges_starLikeHypergraph_iff.mp he).2.symm
    _ = ∑ e ∈ (starLikeHypergraph r n t).edges, ∑ v ∈ A, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ v ∈ A, (starLikeHypergraph r n t).degree v := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
    _ = t * (n - t).choose (r - 1) := by
        rw [sum_congr rfl fun v hv ↦ degree_starLikeHypergraph_of_lt hr ht (mem_filter.mp hv).2,
          sum_const, card_filter_lt_eq ht, smul_eq_mul]

/-- **Lower bound on the degree `p`-power of `S^r(n, t)`**: for `1 ≤ r`, `t ≤ n`, and all `p : ℝ`,
`t * ((n - t).choose (r - 1) : ℝ) ^ p ≤ (starLikeHypergraph r n t).degreePower p`. -/
theorem degreePower_starLikeHypergraph_ge {r n t : ℕ} (hr : 1 ≤ r) (ht : t ≤ n) (p : ℝ) :
    (t : ℝ) * ((n - t).choose (r - 1) : ℝ) ^ p ≤
      (starLikeHypergraph r n t).degreePower p := by
  let A : Finset (Fin n) := univ.filter (·.val < t)
  rw [degreePower_def]
  calc (t : ℝ) * ((n - t).choose (r - 1) : ℝ) ^ p
      = ∑ v ∈ A, (((starLikeHypergraph r n t).degree v : ℝ) ^ p) := by
        have hcongr : ∀ v ∈ A, ((starLikeHypergraph r n t).degree v : ℝ) ^ p =
            ((n - t).choose (r - 1) : ℝ) ^ p := fun v hv ↦ by
          rw [degree_starLikeHypergraph_of_lt hr ht (mem_filter.mp hv).2]
        rw [sum_congr rfl hcongr, sum_const, card_filter_lt_eq ht, nsmul_eq_mul]
    _ ≤ ∑ v : Fin n, ((starLikeHypergraph r n t).degree v : ℝ) ^ p :=
        sum_le_univ_sum_of_nonneg fun v ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- **`F`-freeness of `S^r(n, t)`**: if `t < F.indepCoverNum`, then `F` does not embed into
`starLikeHypergraph r n t`. -/
theorem isFree_starLikeHypergraph {r n t : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    {F : UniformHypergraph r V} (ht : t < F.indepCoverNum) :
    ¬ F.Embeds (starLikeHypergraph r n t) := by
  have := Fintype.ofFinite V
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  let A : Finset (Fin n) := univ.filter (·.val < t)
  let S : Finset V := univ.filter fun u ↦ (f u).val < t
  have hS_cov : ∀ e ∈ F.edges, #(e ∩ S) = 1 := fun e he ↦ by
    have himg_mem := hf_hom.image_mem he
    have hcard1 := (mem_edges_starLikeHypergraph_iff.mp himg_mem).2
    have hEq : (e ∩ S).image f = e.image f ∩ A := by
      ext y
      simp only [mem_image, mem_inter, S, A, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨u, ⟨hue, hfu⟩, hy⟩ ↦ ⟨⟨u, hue, hy⟩, hy ▸ hfu⟩,
        fun ⟨⟨u, hue, hy⟩, hy_lt⟩ ↦ ⟨u, ⟨hue, hy ▸ hy_lt⟩, hy⟩⟩
    rw [← card_image_of_injective _ hf_inj, hEq]
    exact hcard1
  have hcard_S : #S ≤ t := by
    let g : {u : V // u ∈ S} → Fin t := fun u ↦ ⟨(f u.val).val, (mem_filter.mp u.property).2⟩
    have hg_inj : Function.Injective g := fun u₁ u₂ hEq ↦
      Subtype.ext (hf_inj (Fin.ext (Fin.mk.inj hEq)))
    calc #S = #S.attach := S.card_attach.symm
      _ = #(S.attach.image g) := (card_image_of_injective S.attach hg_inj).symm
      _ ≤ #(univ : Finset (Fin t)) := card_le_univ _
      _ = t := card_fin t
  have := (indepCoverNum_le_of_forall_card_inter hS_cov).trans hcard_S
  omega

/-- **Family `ℱ`-freeness of `S^r(n, t)`**: if every member of `ℱ` is `r`-partite and
`t < familyIndepCoverNum r ℱ`, then `(starLikeHypergraph r n t).IsFree ℱ`. -/
theorem isFree_family_starLikeHypergraph {r n t : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hℱ : ∀ G ∈ ℱ, G.2.IsPartite) (ht : t < familyIndepCoverNum r ℱ) :
    (starLikeHypergraph r n t).IsFree ℱ := by
  rw [isFree_iff]
  intro G hG
  exact isFree_starLikeHypergraph (ht.trans_le (familyIndepCoverNum_le hG (hℱ G hG)))

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is **semibipartite** on `(V₁, V₂)`
if `V₁` and `V₂` form a disjoint partition of `V` and every hyperedge `e ∈ H.edges` meets `V₁` in
`1` vertex. -/
def IsSemibipartite {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (V₁ V₂ : Finset V) : Prop :=
  Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧ ∀ e ∈ H.edges, #(e ∩ V₁) = 1

/-- Definitional unfolding of `H.IsSemibipartite V₁ V₂`. -/
lemma isSemibipartite_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (V₁ V₂ : Finset V) :
    H.IsSemibipartite V₁ V₂ =
      (Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧ ∀ e ∈ H.edges, #(e ∩ V₁) = 1) := by rfl

/-- Characterization of `H.IsSemibipartite V₁ V₂`. -/
@[simp, grind =] lemma isSemibipartite_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {V₁ V₂ : Finset V} :
    H.IsSemibipartite V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧ ∀ e ∈ H.edges, #(e ∩ V₁) = 1 := Iff.rfl

/-- Characterization of semibipartiteness on `Fin m ⊕ Fin n` with respect to `inl` and `inr`. -/
theorem isSemibipartite_inl_inr_iff {r m n : ℕ}
    {H : UniformHypergraph r (Fin m ⊕ Fin n)} :
    H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ↔
      ∀ e ∈ H.edges, #(e ∩ univ.image Sum.inl) = 1 := by
  rw [isSemibipartite_iff]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
  · rw [disjoint_left]
    rintro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨a, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨b, _, hb⟩
    cases hb
  · ext x
    cases x <;> simp

/-- `starLikeHypergraph r n t` is semibipartite on `{v | v.val < t}` and `{v | ¬ v.val < t}`. -/
theorem isSemibipartite_starLikeHypergraph (r n t : ℕ) :
    (starLikeHypergraph r n t).IsSemibipartite
      (univ.filter (·.val < t)) (univ.filter (¬ ·.val < t)) := by
  rw [isSemibipartite_iff]
  refine ⟨disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2 (mem_filter.mp h1).2, ?_,
    fun e he ↦ (mem_edges_starLikeHypergraph_iff.mp he).2⟩
  ext v
  simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact em _

private lemma finite_uniformHypergraph {r : ℕ} {V : Type*} [Finite V] :
    Finite (UniformHypergraph r V) :=
  Finite.of_injective (fun H : UniformHypergraph r V ↦ H.edges) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; cases h; rfl

/-- The **`p`-norm Turán number** `ex_p(n, ℱ)` of a forbidden family `ℱ` of `r`-uniform
hypergraphs on `Fin n`: the supremum of `H.degreePower p` over all `ℱ`-free `r`-uniform
hypergraphs `H` on `Fin n`. -/
noncomputable def pNormTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) (p : ℝ) : ℝ :=
  sSup ((fun H : UniformHypergraph r (Fin n) ↦ H.degreePower p) ''
    {H : UniformHypergraph r (Fin n) | H.IsFree ℱ})

/-- Definitional unfolding of `pNormTuranNumber r ℱ n p`. -/
lemma pNormTuranNumber_def (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) (p : ℝ) :
    pNormTuranNumber r ℱ n p =
      sSup ((fun H : UniformHypergraph r (Fin n) ↦ H.degreePower p) ''
        {H : UniformHypergraph r (Fin n) | H.IsFree ℱ}) := by rfl

/-- `pNormTuranNumber r ℱ n p` is nonnegative for all `r`, `ℱ`, `n`, and `p`. -/
theorem pNormTuranNumber_nonneg (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) (p : ℝ) :
    0 ≤ pNormTuranNumber r ℱ n p := by
  rw [pNormTuranNumber_def]
  exact Real.sSup_nonneg (by rintro _ ⟨H, _, rfl⟩; exact H.degreePower_nonneg p)

/-- Every `ℱ`-free `r`-uniform hypergraph `H` on `Fin n` satisfies
`H.degreePower p ≤ pNormTuranNumber r ℱ n p`. -/
theorem degreePower_le_pNormTuranNumber {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r (Fin n)}
    (hH : H.IsFree ℱ) (p : ℝ) :
    H.degreePower p ≤ pNormTuranNumber r ℱ n p := by
  have : Finite (UniformHypergraph r (Fin n)) := finite_uniformHypergraph
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨H, hH, rfl⟩

/-- At `p = 1`, `pNormTuranNumber r ℱ n 1 = r * turanNumber r ℱ n`. -/
theorem pNormTuranNumber_one (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    pNormTuranNumber r ℱ n 1 = (r : ℝ) * (turanNumber r ℱ n : ℝ) := by
  have : Finite (UniformHypergraph r (Fin n)) := finite_uniformHypergraph
  by_cases hne : {H : UniformHypergraph r (Fin n) | H.IsFree ℱ}.Nonempty
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨H, hH, rfl⟩
      dsimp only
      rw [H.degreePower_one]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
      exact Nat.cast_le.mpr (turanNumber_def r ℱ n ▸
        Finset.le_sup (f := fun G ↦ #G.edges) (mem_freeHypergraphs_iff.mpr hH))
    · have hne_fin : (freeHypergraphs r ℱ n).Nonempty := by
        rcases hne with ⟨H, hH⟩
        exact ⟨H, mem_freeHypergraphs_iff.mpr hH⟩
      rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n) hne_fin (fun G ↦ #G.edges) with
        ⟨H, hHmem, hsup⟩
      rw [turanNumber_def, hsup, ← H.degreePower_one]
      exact degreePower_le_pNormTuranNumber (mem_freeHypergraphs_iff.mp hHmem) 1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hfin_emp : freeHypergraphs r ℱ n = ∅ := by
      ext H; simpa [mem_freeHypergraphs_iff] using Set.ext_iff.mp hne H
    rw [pNormTuranNumber_def, turanNumber_def, hne, hfin_emp]; simp

/-- The **semibipartite Turán number** `ex_sb(m, n, ℱ)` of a forbidden family `ℱ` of `r`-uniform
hypergraphs: the maximum of `#H.edges` over all `ℱ`-free `r`-uniform hypergraphs `H` on
`Fin m ⊕ Fin n` that are semibipartite on `(univ.image Sum.inl, univ.image Sum.inr)`. -/
noncomputable def semibipartiteTuranNumber (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) : ℕ :=
  sSup ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges) ''
    {H : UniformHypergraph r (Fin m ⊕ Fin n) |
      H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ})

/-- Definitional unfolding of `semibipartiteTuranNumber r m n ℱ`. -/
lemma semibipartiteTuranNumber_def (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    semibipartiteTuranNumber r m n ℱ =
      sSup ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges) ''
        {H : UniformHypergraph r (Fin m ⊕ Fin n) |
          H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}) := by rfl

/-- Every `ℱ`-free semibipartite `r`-uniform hypergraph `H` on `Fin m ⊕ Fin n` satisfies
`#H.edges ≤ semibipartiteTuranNumber r m n ℱ`. -/
theorem card_edges_le_semibipartiteTuranNumber {r m n : ℕ}
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    {H : UniformHypergraph r (Fin m ⊕ Fin n)}
    (hsb : H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr)) (hfree : H.IsFree ℱ) :
    #H.edges ≤ semibipartiteTuranNumber r m n ℱ := by
  have : Finite (UniformHypergraph r (Fin m ⊕ Fin n)) := finite_uniformHypergraph
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨H, ⟨hsb, hfree⟩, rfl⟩

private lemma isFree_mapEquiv {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))} {H : UniformHypergraph r U} (φ : U ≃ V)
    (hH : H.IsFree ℱ) : (H.mapEquiv φ).IsFree ℱ := by
  rw [isFree_iff]
  intro F hF hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  have hcomp : F.2.Embeds H := by
    refine embeds_iff.mpr ⟨φ.symm ∘ f,
      isEmbed_iff.mpr ⟨φ.symm.injective.comp hf_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have himg := mem_mapEquiv_edges_iff.mp (hf_hom.image_mem he)
    rw [map_eq_image, Equiv.coe_toEmbedding] at himg
    rwa [← image_image]
  exact (isFree_iff.mp hH) F hF hcomp

/-- `semibipartiteTuranNumber r m n ℱ` never exceeds the ambient Turán number
`turanNumber r ℱ (m + n)`. -/
theorem semibipartiteTuranNumber_le_turanNumber (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    semibipartiteTuranNumber r m n ℱ ≤ turanNumber r ℱ (m + n) := by
  by_cases hne : {H : UniformHypergraph r (Fin m ⊕ Fin n) |
      H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}.Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨H, ⟨_, hfree⟩, rfl⟩
    dsimp only
    let H' := H.mapEquiv finSumFinEquiv
    have hfree' : H'.IsFree ℱ := isFree_mapEquiv finSumFinEquiv hfree
    have hcard : #H.edges = #H'.edges := (isoMapEquiv finSumFinEquiv H).card_edges_eq
    rw [hcard, turanNumber_def]
    exact Finset.le_sup (f := fun G ↦ #G.edges) (mem_freeHypergraphs_iff.mpr hfree')
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [semibipartiteTuranNumber_def, hne]; simp

/-- The **semibipartite `p`-norm Turán number** `ex_{sb, p}(m, n, ℱ)` of a forbidden family `ℱ` of
`r`-uniform hypergraphs: the supremum of `H.degreePower p` over all `ℱ`-free `r`-uniform
hypergraphs `H` on `Fin m ⊕ Fin n` that are semibipartite on
`(univ.image Sum.inl, univ.image Sum.inr)`. -/
noncomputable def semibipartitePNormTuranNumber (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) (p : ℝ) : ℝ :=
  sSup ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ H.degreePower p) ''
    {H : UniformHypergraph r (Fin m ⊕ Fin n) |
      H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ})

/-- Definitional unfolding of `semibipartitePNormTuranNumber r m n ℱ p`. -/
lemma semibipartitePNormTuranNumber_def (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) (p : ℝ) :
    semibipartitePNormTuranNumber r m n ℱ p =
      sSup ((fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ H.degreePower p) ''
        {H : UniformHypergraph r (Fin m ⊕ Fin n) |
          H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}) := by rfl

/-- `semibipartitePNormTuranNumber r m n ℱ p` is nonnegative for all parameters. -/
theorem semibipartitePNormTuranNumber_nonneg (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) (p : ℝ) :
    0 ≤ semibipartitePNormTuranNumber r m n ℱ p := by
  rw [semibipartitePNormTuranNumber_def]
  exact Real.sSup_nonneg (by rintro _ ⟨H, _, rfl⟩; exact H.degreePower_nonneg p)

/-- Every `ℱ`-free semibipartite `r`-uniform hypergraph `H` on `Fin m ⊕ Fin n` satisfies
`H.degreePower p ≤ semibipartitePNormTuranNumber r m n ℱ p`. -/
theorem degreePower_le_semibipartitePNormTuranNumber {r m n : ℕ}
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    {H : UniformHypergraph r (Fin m ⊕ Fin n)}
    (hsb : H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr)) (hfree : H.IsFree ℱ)
    (p : ℝ) : H.degreePower p ≤ semibipartitePNormTuranNumber r m n ℱ p := by
  have : Finite (UniformHypergraph r (Fin m ⊕ Fin n)) := finite_uniformHypergraph
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨H, ⟨hsb, hfree⟩, rfl⟩

/-- At `p = 1`,
`semibipartitePNormTuranNumber r m n ℱ 1 = r * semibipartiteTuranNumber r m n ℱ`. -/
theorem semibipartitePNormTuranNumber_one (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    semibipartitePNormTuranNumber r m n ℱ 1 =
      (r : ℝ) * (semibipartiteTuranNumber r m n ℱ : ℝ) := by
  have : Finite (UniformHypergraph r (Fin m ⊕ Fin n)) := finite_uniformHypergraph
  let S := {H : UniformHypergraph r (Fin m ⊕ Fin n) |
    H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}
  by_cases hne : S.Nonempty
  · let Sfin : Finset (UniformHypergraph r (Fin m ⊕ Fin n)) := (Set.toFinite S).toFinset
    have hSfin_mem : ∀ H, H ∈ Sfin ↔ H ∈ S := fun H ↦ Set.Finite.mem_toFinset _
    have hSfin_ne : Sfin.Nonempty := ⟨hne.choose, (hSfin_mem _).mpr hne.choose_spec⟩
    have hsb_sup :
        semibipartiteTuranNumber r m n ℱ =
          Sfin.sup (fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges) := by
      refine le_antisymm ?_ (Finset.sup_le fun H hH ↦
        card_edges_le_semibipartiteTuranNumber ((hSfin_mem H).mp hH).1 ((hSfin_mem H).mp hH).2)
      rw [semibipartiteTuranNumber_def]
      refine csSup_le (hne.image (fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges)) ?_
      rintro _ ⟨H, hH, rfl⟩
      exact Finset.le_sup (f := fun G : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #G.edges)
        ((hSfin_mem H).mpr hH)
    rw [semibipartitePNormTuranNumber_def]
    refine le_antisymm
      (csSup_le (hne.image (fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ H.degreePower 1)) ?_) ?_
    · rintro _ ⟨H, hH, rfl⟩
      dsimp only; rw [H.degreePower_one]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_edges_le_semibipartiteTuranNumber hH.1 hH.2)) (Nat.cast_nonneg r)
    · rcases Finset.exists_mem_eq_sup Sfin hSfin_ne (fun H ↦ #H.edges) with ⟨H, hHmem, hsup⟩
      have hH := (hSfin_mem H).mp hHmem
      rw [hsb_sup, hsup, ← H.degreePower_one]
      exact degreePower_le_semibipartitePNormTuranNumber hH.1 hH.2 1
  · rw [Set.not_nonempty_iff_eq_empty] at hne; dsimp only [S] at hne
    rw [semibipartitePNormTuranNumber_def, semibipartiteTuranNumber_def, hne]; simp

/-- `semibipartitePNormTuranNumber r m n ℱ p` never exceeds `pNormTuranNumber r ℱ (m + n) p`. -/
theorem semibipartitePNormTuranNumber_le_pNormTuranNumber (r m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) (p : ℝ) :
    semibipartitePNormTuranNumber r m n ℱ p ≤ pNormTuranNumber r ℱ (m + n) p := by
  by_cases hne : {H : UniformHypergraph r (Fin m ⊕ Fin n) |
      H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}.Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨H, ⟨_, hfree⟩, rfl⟩
    dsimp only; rw [(isoMapEquiv finSumFinEquiv H).degreePower_eq p]
    exact degreePower_le_pNormTuranNumber (isFree_mapEquiv finSumFinEquiv hfree) p
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [semibipartitePNormTuranNumber_def, hne]
    simpa using pNormTuranNumber_nonneg r ℱ (m + n) p
end StarLikeAndTuran
end TauCeti.UniformHypergraph
