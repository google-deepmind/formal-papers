/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

/-!
# Collective Uniform Boundedness on Closed Cones and Order-to-Norm Convergence

This module establishes two reusable results connecting order bounds and norm topology in real
ordered Banach spaces and Banach lattices, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Collective uniform boundedness on closed generating Banach cones**
   (`PaperLib.IsNormalCone.exists_opNorm_le_of_bdd_Icc`,
   `PaperLib.IsNormalCone.exists_clm_opNorm_le_of_bdd_Icc`):
   if `X` is a real Banach space with a norm-closed generating positive cone, `Y` is a real
   seminormed (or normed) ordered space with a normal positive cone, and `(T i)_{i : ι}` is a
   family of `ℝ`-linear maps sending every positive order interval `[0, b]` (`b ≥ 0`) into an
   order-bounded subset of `Y`, then `(T i)` is uniformly bounded in operator norm.
2. **Order-to-norm convergence in order-continuous Banach lattices**
   (`PaperLib.OrderedVectorSpace.OrderTendsto.tendsto_of_hasOrderContinuousNorm`): in a real
   Banach lattice with order-continuous norm (`HasOrderContinuousNorm E`), every order-convergent
   net (indexed in any universe) converges in norm.

## Main results

- `PaperLib.IsNormalCone.exists_opNorm_le_of_bdd_Icc`: collective uniform operator-norm bound for
  `ℝ`-linear maps bounded on positive order intervals `[0, b]`.
- `PaperLib.IsNormalCone.exists_clm_opNorm_le_of_bdd_Icc`: operator-norm bound for continuous
  linear maps bounded on positive order intervals `[0, b]`.
- `PaperLib.OrderedVectorSpace.OrderTendsto.tendsto_of_hasOrderContinuousNorm`: norm convergence of
  order-convergent nets in Banach lattices with order-continuous norm.

## References

- H. Amann, *Fixed Point Equations and Nonlinear Eigenvalue Problems in Ordered Banach Spaces*,
  SIAM Review **18** (1976), 620–709, `doi:10.1137/1018114`.
- A. W. Wickstead, *Compact subsets of partially ordered Banach spaces*, Mathematische Annalen
  **216** (1975), 115–121, `doi:10.1007/bf01344465`.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974,
  `doi:10.1007/978-3-642-65970-6`.
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006,
  `doi:10.1007/978-1-4020-5008-4`.
* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Relatively uniformly continuous
  semigroups on ordered vector spaces*, arXiv:2412.21074 (2024) (source licensed under CC BY
  4.0).

## Tags

ordered Banach space, normal cone, generating cone, uniform boundedness, Banach lattice,
order-continuous norm, order convergence
-/

public section

open Filter
open scoped Topology

namespace PaperLib

/-! ### Internal Helpers for Positive-Cone Uniform Boundedness -/

section Helpers

private lemma isNonneg_and_le_tsum_of_isClosed {X : Type*}
    [NormedAddCommGroup X] [Preorder X] [IsOrderedAddMonoid X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {term : ℕ → X}
    (hterm_nonneg : ∀ n : ℕ, 0 ≤ term n) (hsummable : Summable term) :
    0 ≤ ∑' n, term n ∧ ∀ n : ℕ, term n ≤ ∑' k, term k := by
  refine ⟨?_, fun n ↦ ?_⟩
  · exact hclosed.mem_of_tendsto hsummable.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  · have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 ((∑' k, term k) - term n)) :=
      (hsummable.hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
    have hmem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

private lemma exists_bound_nonneg_unitBall_of_bdd_Icc {ι X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hnorm : _root_.IsNormalCone Y)
    (T : ι → X →ₗ[ℝ] Y)
    (hbdd : ∀ b : X, 0 ≤ b →
      BddBelow (⋃ i : ι, (T i) '' Set.Icc 0 b) ∧
        BddAbove (⋃ i : ι, (T i) '' Set.Icc 0 b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ι) (x : X), 0 ≤ x → ‖x‖ ≤ 1 → ‖T i x‖ ≤ K := by
  obtain ⟨M, _, hYnorm⟩ := hnorm.norm_le_of_le_of_le
  by_contra! h_unb
  choose i x hx0 hxnorm hxT using fun n : ℕ ↦
    h_unb (((n : ℝ) + 1) * (2 : ℝ) ^ n) (by positivity)
  let term : ℕ → X := fun n ↦ ((1 / 2 : ℝ) ^ n) • x n
  have hinv_nonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hinv_nonneg n) (hx0 n)
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg n)]
    exact mul_le_of_le_one_right (hinv_nonneg n) (hxnorm n)
  obtain ⟨hs0, hle_s⟩ := isNonneg_and_le_tsum_of_isClosed hclosed hterm_nonneg hsummable
  let s : X := ∑' n, term n
  obtain ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := hbdd s hs0
  obtain ⟨N, hN⟩ := exists_nat_gt (M * (‖l‖ + ‖u‖))
  have hmemN : T (i N) (term N) ∈ ⋃ j : ι, (T j) '' Set.Icc 0 s :=
    Set.mem_iUnion.mpr ⟨i N, ⟨term N, ⟨hterm_nonneg N, hle_s N⟩, rfl⟩⟩
  have hle_norm : ‖T (i N) (term N)‖ ≤ M * (‖l‖ + ‖u‖) :=
    hYnorm l (T (i N) (term N)) u (hl hmemN) (hu hmemN)
  have hgt : (N : ℝ) + 1 < ‖T (i N) (term N)‖ := by
    dsimp only [term]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg N), one_div, inv_pow]
    exact (lt_inv_mul_iff₀' (by positivity)).mpr (hxT N)
  linarith

private lemma norm_apply_le_of_nonneg_unitBall_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →ₗ[ℝ] Y) {K : ℝ} (hK : ∀ x : X, 0 ≤ x → ‖x‖ ≤ 1 → ‖L x‖ ≤ K)
    {u : X} (hu : 0 ≤ u) : ‖L u‖ ≤ K * ‖u‖ := by
  by_cases h0 : ‖u‖ = 0
  · rw [h0, mul_zero, norm_eq_zero.mp h0, map_zero, norm_zero]
  · have hupos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' h0
    have hun1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos), inv_mul_cancel₀ h0]
    have hbound := hK (‖u‖⁻¹ • u) (smul_nonneg (inv_nonneg.mpr hupos.le) hu) hun1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
      inv_mul_le_iff₀ hupos, mul_comm] at hbound
    exact hbound

end Helpers

namespace IsNormalCone

/-- **Collective uniform boundedness on closed generating Banach cones**: if a family of
`ℝ`-linear maps `(T i)_{i : ι}` sends every positive order interval `[0, b]` (`b ≥ 0`) into an
order-bounded subset of an ordered seminormed space `Y` with a normal cone, and `X` is complete with
a closed generating cone, then `(T i)` is uniformly norm-bounded: there exists `C ≥ 0` such that
`‖T i x‖ ≤ C * ‖x‖` for all `i : ι` and `x : X`. -/
theorem exists_opNorm_le_of_bdd_Icc {ι X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : _root_.IsNormalCone Y)
    (T : ι → X →ₗ[ℝ] Y)
    (hbdd : ∀ b : X, 0 ≤ b →
      BddBelow (⋃ i : ι, (T i) '' Set.Icc 0 b) ∧
        BddAbove (⋃ i : ι, (T i) '' Set.Icc 0 b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (x : X), ‖T i x‖ ≤ C * ‖x‖ := by
  -- Step 1: Bound `(T i)` uniformly on the positive unit ball via a geometric-series argument.
  obtain ⟨K, hK0, hK⟩ := exists_bound_nonneg_unitBall_of_bdd_Icc hclosed hnorm T hbdd
  -- Step 2: Obtain the Andô–Krein–Šmulian bounded positive decomposition constant for `X`.
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  -- Step 3: Scale the positive unit-ball bound across `X₊` and extend via `x = y - z`.
  refine ⟨K * c, mul_nonneg hK0 hc.le, fun i x ↦ ?_⟩
  obtain ⟨y, z, hy0, hz0, rfl, hyz⟩ := hdecomp x
  have hy_bound : ‖T i y‖ ≤ K * ‖y‖ := norm_apply_le_of_nonneg_unitBall_bound (T i) (hK i) hy0
  have hz_bound : ‖T i z‖ ≤ K * ‖z‖ := norm_apply_le_of_nonneg_unitBall_bound (T i) (hK i) hz0
  calc ‖T i (y - z)‖ = ‖T i y - T i z‖ := by rw [map_sub]
    _ ≤ ‖T i y‖ + ‖T i z‖ := norm_sub_le _ _
    _ ≤ K * ‖y‖ + K * ‖z‖ := add_le_add hy_bound hz_bound
    _ = K * (‖y‖ + ‖z‖) := (mul_add K ‖y‖ ‖z‖).symm
    _ ≤ K * (c * ‖y - z‖) := mul_le_mul_of_nonneg_left hyz hK0
    _ = (K * c) * ‖y - z‖ := (mul_assoc K c _).symm

/-- Operator-norm formulation of collective uniform boundedness for a family of continuous
linear maps `(T i)_{i : ι}` mapping positive order intervals `[0, b]` (`b ≥ 0`) into
order-bounded sets in a normal cone. -/
theorem exists_clm_opNorm_le_of_bdd_Icc {ι X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : _root_.IsNormalCone Y)
    (T : ι → X →L[ℝ] Y)
    (hbdd : ∀ b : X, 0 ≤ b →
      BddBelow (⋃ i : ι, (T i) '' Set.Icc 0 b) ∧
        BddAbove (⋃ i : ι, (T i) '' Set.Icc 0 b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ‖T i‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_opNorm_le_of_bdd_Icc hclosed hgen hnorm (fun i ↦ (T i).toLinearMap) hbdd
  exact ⟨C, hC0, fun i ↦ ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦ hC i x⟩

end IsNormalCone

namespace OrderedVectorSpace

/-- In a real Banach lattice with order-continuous norm, every order-convergent net (indexed in any
universe) converges in norm. -/
theorem OrderTendsto.tendsto_of_hasOrderContinuousNorm
    {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [CompleteSpace E] [HasOrderContinuousNorm E]
    [Preorder Γ] {x : Γ → E} {a : E} (hx : OrderedVectorSpace.OrderTendsto x a) :
    Tendsto x atTop (𝓝 a) := by
  obtain ⟨S, hSne, hSdir, hSglb, hSbound⟩ := hx
  have hInf : sInf ((fun s : E ↦ ‖s‖) '' S) = 0 :=
    (hasOrderContinuousNorm_iff_forall_isGLB_zero.mp ‹_›) hSne hSdir hSglb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨s, hs, rfl⟩, hsnorm⟩ := exists_lt_of_csInf_lt (hSne.image _) (hInf ▸ hε)
  obtain ⟨α₀, hα₀⟩ := hSbound s hs
  refine Filter.eventually_of_mem (Filter.Ici_mem_atTop α₀) fun α hα ↦ ?_
  obtain ⟨hlo, hhi⟩ := hα₀ α hα
  have habs : |x α - a| ≤ |s| := by
    rw [abs_of_nonneg (hSglb.1 hs)]
    exact sup_le hhi (neg_le.mp hlo)
  rw [dist_eq_norm]
  exact (HasSolidNorm.solid habs).trans_lt hsnorm

end OrderedVectorSpace

end PaperLib
