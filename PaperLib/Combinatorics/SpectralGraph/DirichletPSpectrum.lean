/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian
public import Mathlib.Topology.Order.LeftRight

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Theory of the Combinatorial Dirichlet $p$-Laplacian

This module develops the existence, positivity, variational Euler-Lagrange characterization,
constant-sign and simplicity theory (`p > 1`), and `p → 1^+` Cheeger limit of the first
weighted and unweighted combinatorial Dirichlet $p$-eigenvalue on finite simple graphs with
pendant-vertex boundary `G.dirichletBoundary` and interior `G.dirichletInterior`,
extending `PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian`:

1. **Interior connectivity**: `SimpleGraph.Connected.exists_walk_mem_dirichletInterior` and
   `SimpleGraph.Connected.induce_dirichletInterior` show that every connected finite simple
   graph with nonempty pendant-vertex interior `G.dirichletInterior` has a connected induced
   interior subgraph.
2. **Minimizer existence and positivity**: `SimpleGraph.exists_dirichletRayleigh_minimizer`
   establishes attainment of `G.firstDirichletPEigenvalue μ p` by a nonnegative function in
   `G.dirichletSpace` for `p > 0`, and `SimpleGraph.firstDirichletPEigenvalue_pos` proves
   `0 < G.firstDirichletPEigenvalue μ p` when `G` is connected with nonempty boundary and
   interior.
3. **Euler-Lagrange equation (`p > 1`)**:
   `SimpleGraph.isDirichletPEigenpair_of_pRayleigh_eq_first` shows every minimizer of
   `G.pRayleigh μ p` solves the combinatorial Dirichlet $p$-Laplacian eigenvalue equation, and
   `SimpleGraph.exists_pos_firstDirichletPEigenfunction` yields an eigenfunction strictly
   positive on `G.dirichletInterior`.
4. **Constant sign and simplicity (`p > 1`)**: via the discrete Picone inequality,
   `SimpleGraph.IsDirichletPEigenpair.ne_zero_of_mem_dirichletInterior_of_first`,
   `SimpleGraph.IsDirichletPEigenpair.pos_or_neg_on_dirichletInterior_of_first`,
   `SimpleGraph.IsDirichletPEigenpair.exists_smul_eq_of_pos_of_first`, and
   `SimpleGraph.IsDirichletPEigenpair.eq_smul_of_first` prove that every first Dirichlet
   $p$-eigenfunction has constant strict sign on `G.dirichletInterior` and is unique up to
   nonzero scalar multiplication.
5. **`p = 1` Cheeger identity and right limit `p → 1^+`** (for unit weights `μ = 1`):
   `SimpleGraph.dirichletPEigenvalue_one_eq_dirichletCheeger` proves `λ_{1,1}(G) = h_D(G)` via
   discrete coarea decomposition, and `SimpleGraph.tendsto_dirichletPEigenvalue_one_right`
   proves `λ_{1,p}(G) → h_D(G)` as `p → 1^+`.

## Main declarations

- `SimpleGraph.Connected.exists_walk_mem_dirichletInterior`,
  `SimpleGraph.Connected.induce_dirichletInterior`.
- `SimpleGraph.exists_dirichletRayleigh_minimizer`,
  `SimpleGraph.firstDirichletPEigenvalue_pos`.
- `SimpleGraph.isDirichletPEigenpair_of_pRayleigh_eq_first`,
  `SimpleGraph.exists_pos_firstDirichletPEigenfunction`.
- `SimpleGraph.IsDirichletPEigenpair.ne_zero_of_mem_dirichletInterior_of_first`,
  `SimpleGraph.IsDirichletPEigenpair.pos_or_neg_on_dirichletInterior_of_first`,
  `SimpleGraph.IsDirichletPEigenpair.exists_smul_eq_of_pos_of_first`,
  `SimpleGraph.IsDirichletPEigenpair.eq_smul_of_first`.
- `SimpleGraph.dirichletPEigenvalue_one_eq_dirichletCheeger`,
  `SimpleGraph.tendsto_dirichletPEigenvalue_one_right`.

## References

* Wankai He, Chengjie Yu, *Faber-Krahn inequalities for first Dirichlet eigenvalues of
  combinatorial $p$-Laplacian on graphs with boundary*, arXiv:2603.20814 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Finset
open scoped Topology

namespace SimpleGraph

variable {V : Type*}

private lemma rpow_sub_two_mul_self {x p : ℝ} (hx : 0 < x) :
    x ^ (p - 2) * x = x ^ (p - 1) := by
  conv_lhs => rhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 < x) :
    x ^ (p - 1) * x = x ^ p := by
  conv_lhs => rhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma mem_dirichletInterior_of_notMem_boundary [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V} (hxB : x ∉ G.dirichletBoundary) :
    x ∈ G.dirichletInterior := by
  rw [mem_dirichletInterior_iff]
  rwa [mem_dirichletBoundary_iff] at hxB

/-! ### 1. Interior Connectivity -/

section InteriorConnectivity

variable [Fintype V]

private lemma isPath_mem_dirichletInterior {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ {u v : V} (w : G.Walk u v), w.IsPath →
      u ∈ G.dirichletInterior → v ∈ G.dirichletInterior →
      ∀ z ∈ w.support, z ∈ G.dirichletInterior
  | _, _, .nil, _, hu, _, z, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | _, _, .cons _ .nil, _, hu, hv, z, hz => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  | x, _, .cons (v := a) hadj (.cons (v := b) hadj' w''), hw, hu, hv, z, hz => by
    have hnodup : (x :: a :: w''.support).Nodup := by
      simpa [Walk.support_cons] using hw.support_nodup
    have hne : x ≠ b := by
      intro heq
      have hx_mem : x ∈ a :: w''.support := by
        rw [heq]
        exact List.mem_cons_of_mem a w''.start_mem_support
      exact (List.nodup_cons.mp hnodup).1 hx_mem
    have ha_deg : 2 ≤ G.degree a := by
      classical
      have hsub : ({x, b} : Finset V) ⊆ G.neighborFinset a := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with htx | htb
        · rw [htx]; exact (mem_neighborFinset G a x).mpr hadj.symm
        · rw [htb]; exact (mem_neighborFinset G a b).mpr hadj'
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    have ha_int : a ∈ G.dirichletInterior := by
      rw [mem_dirichletInterior_iff, isPendant_iff]
      omega
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hu
    · exact isPath_mem_dirichletInterior (Walk.cons hadj' w'') hw.of_cons ha_int hv z hz'

/-- Every pair of interior vertices in a connected finite graph is joined by a walk whose
entire support lies in `G.dirichletInterior`. -/
theorem Connected.exists_walk_mem_dirichletInterior {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {x y : V}
    (hx : x ∈ G.dirichletInterior) (hy : y ∈ G.dirichletInterior) :
    ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∈ G.dirichletInterior := by
  classical
  let p := (hConn x y).some.toPath
  exact ⟨p.val, isPath_mem_dirichletInterior p.val p.property hx hy⟩

/-- The induced subgraph of a connected finite graph on its nonempty Dirichlet interior
`G.dirichletInterior` is connected. -/
theorem Connected.induce_dirichletInterior {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hInt : (G.dirichletInterior).Nonempty) :
    (G.induce (G.dirichletInterior : Set V)).Connected := by
  obtain ⟨x₀, hx₀⟩ := hInt
  let : Nonempty (G.dirichletInterior : Set V) := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w, hw⟩ := hConn.exists_walk_mem_dirichletInterior x.property y.property
  exact ⟨w.induce (G.dirichletInterior : Set V) hw⟩

end InteriorConnectivity

/-! ### 2. Minimizer Existence and Positivity of the First Eigenvalue -/

section MinimizerAndPositivity

variable [Fintype V]

private lemma pRayleigh_nonneg_of_mem_dirichletSpace {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x)
    {p : ℝ} (hp : p ≠ 0) {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace) :
    0 ≤ G.pRayleigh μ p f := by
  rw [pRayleigh_def]
  refine div_nonneg (G.pEdgeEnergy_nonneg p f) ?_
  rw [pVertexNormPow_eq_sum_dirichletInterior μ hp hf_mem]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x hx).le (Real.rpow_nonneg (abs_nonneg _) p)

private lemma pRayleigh_abs_le_of_mem_dirichletSpace {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : V → ℝ} {p : ℝ} (hp : 0 ≤ p) (hp_ne : p ≠ 0)
    {f : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x)
    (hf_mem : f ∈ G.dirichletSpace) :
    G.pRayleigh μ p (fun x ↦ |f x|) ≤ G.pRayleigh μ p f := by
  rw [pRayleigh_def, pRayleigh_def, pVertexNormPow_abs]
  refine div_le_div_of_nonneg_right (G.pEdgeEnergy_abs_le hp f) ?_
  rw [pVertexNormPow_eq_sum_dirichletInterior μ hp_ne hf_mem]
  exact Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hμ x hx).le (Real.rpow_nonneg (abs_nonneg _) p)

private lemma firstDirichletPEigenvalue_le_pRayleigh_of_interior {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x)
    {p : ℝ} (hp : p ≠ 0) {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace)
    (hf_ne : f ≠ 0) :
    G.firstDirichletPEigenvalue μ p ≤ G.pRayleigh μ p f := by
  have hInt : (G.dirichletInterior).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf_ne
    ext x
    have hxI : x ∉ G.dirichletInterior := by simp [h]
    rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at hxI
    exact hf_mem x hxI
  rw [firstDirichletPEigenvalue_def, ite_eq_left hInt]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf_mem, hf_ne, rfl⟩
  rintro r ⟨g, hg_mem, _, rfl⟩
  exact pRayleigh_nonneg_of_mem_dirichletSpace hμ hp hg_mem

/-- For `p > 0`, positive interior vertex weights, and nonempty interior, the first
weighted Dirichlet $p$-eigenvalue is attained by a nonnegative nonzero function in
`G.dirichletSpace`. -/
theorem exists_dirichletRayleigh_minimizer {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : 0 < p)
    (hInt : (G.dirichletInterior).Nonempty) :
    ∃ f ∈ G.dirichletSpace, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧
      G.pRayleigh μ p f = G.firstDirichletPEigenvalue μ p := by
  classical
  let S : Set (V → ℝ) :=
    {f : V → ℝ | f ∈ G.dirichletSpace ∧ pVertexNormPow μ p f = 1}
  have ⟨x₀, hx₀⟩ := hInt
  let c₀ : ℝ := (μ x₀)⁻¹ ^ (1 / p)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (inv_pos.mpr (hμ x₀ hx₀)) (1 / p)
  let f₀ : V → ℝ := fun x ↦ if x = x₀ then c₀ else 0
  have hf₀_mem : f₀ ∈ G.dirichletSpace := fun x hx ↦ by
    have hne : x ≠ x₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hx (h ▸ hx₀)
    simp [f₀, hne]
  have hf₀_norm : pVertexNormPow μ p f₀ = 1 := by
    rw [pVertexNormPow_def, Finset.sum_eq_single x₀]
    · simp only [f₀, ↓reduceIte, abs_of_pos hc₀_pos]
      have hpow : c₀ ^ p = (μ x₀)⁻¹ := by
        dsimp only [c₀]
        rw [← Real.rpow_mul (inv_pos.mpr (hμ x₀ hx₀)).le, one_div_mul_cancel hp.ne',
          Real.rpow_one]
      rw [hpow, mul_inv_cancel₀ (hμ x₀ hx₀).ne']
    · intro x _ hne
      simp [f₀, hne, Real.zero_rpow hp.ne']
    · intro h
      exact False.elim (h (Finset.mem_univ x₀))
  have hS_ne : S.Nonempty := ⟨f₀, hf₀_mem, hf₀_norm⟩
  let M : ℝ := 1 + ∑ x ∈ G.dirichletInterior, (μ x)⁻¹ ^ (1 / p)
  have hM_nonneg : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun x hx ↦
    Real.rpow_nonneg (inv_nonneg.mpr (hμ x hx).le) (1 / p))
  have hS_sub : S ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-M) M := by
    intro f hf x _
    rcases hf with ⟨hf_mem, hf_norm⟩
    rw [Set.mem_Icc, ← abs_le]
    by_cases hxB : x ∈ G.dirichletBoundary
    · simp [hf_mem x hxB, hM_nonneg]
    · have hxI := mem_dirichletInterior_of_notMem_boundary hxB
      have hterm : μ x * |f x| ^ p ≤ 1 := by
        rw [← hf_norm, pVertexNormPow_eq_sum_dirichletInterior μ hp.ne' hf_mem]
        exact Finset.single_le_sum (f := fun y ↦ μ y * |f y| ^ p)
          (fun y hy ↦ mul_nonneg (hμ y hy).le (Real.rpow_nonneg (abs_nonneg _) p)) hxI
      have hpow_le : |f x| ^ p ≤ (μ x)⁻¹ := calc
        |f x| ^ p = (μ x)⁻¹ * (μ x * |f x| ^ p) := by field_simp [(hμ x hxI).ne']
        _ ≤ (μ x)⁻¹ * 1 := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr (hμ x hxI).le)
        _ = (μ x)⁻¹ := mul_one _
      have hrpow : (|f x| ^ p) ^ (1 / p) ≤ (μ x)⁻¹ ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hpow_le (by positivity)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
      have hle_sum : (μ x)⁻¹ ^ (1 / p) ≤ ∑ y ∈ G.dirichletInterior, (μ y)⁻¹ ^ (1 / p) :=
        Finset.single_le_sum (f := fun y ↦ (μ y)⁻¹ ^ (1 / p))
          (fun y hy ↦ Real.rpow_nonneg (inv_nonneg.mpr (hμ y hy).le) (1 / p)) hxI
      linarith
  have hdir_closed : IsClosed {f : V → ℝ | f ∈ G.dirichletSpace} := by
    have heq : {f : V → ℝ | f ∈ G.dirichletSpace} =
        ⋂ x ∈ G.dirichletBoundary, (fun f : V → ℝ ↦ f x) ⁻¹' {0} := by
      ext f; simp [mem_dirichletSpace_iff]
    rw [heq]
    refine isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (continuous_apply x)
  have hnorm_cont : Continuous (fun f : V → ℝ ↦ pVertexNormPow μ p f) := by
    simp only [pVertexNormPow_def]
    exact continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul ((continuous_apply x).abs.rpow_const fun _ ↦ Or.inr hp.le)
  have hS_compact : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (hdir_closed.inter (isClosed_singleton.preimage hnorm_cont)) hS_sub
  have hE_cont : Continuous (fun f : V → ℝ ↦ G.pEdgeEnergy p f) := by
    have hfun : (fun f : V → ℝ ↦ G.pEdgeEnergy p f) =
        fun f ↦ (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, |f x - f y| ^ p :=
      funext fun f ↦ G.pEdgeEnergy_eq_half_sum p f
    rw [hfun]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦
      continuous_finsetSum (G.neighborFinset x) fun y _ ↦ ?_)
    exact ((continuous_apply x).sub (continuous_apply y)).abs.rpow_const fun _ ↦ Or.inr hp.le
  obtain ⟨f₁, ⟨hf₁_mem, hf₁_norm⟩, hf₁_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hE_cont.continuousOn
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0
    have : pVertexNormPow μ p f₁ = 0 := by
      simp [h0, pVertexNormPow_def, Real.zero_rpow hp.ne']
    linarith
  have hR₁ : G.pRayleigh μ p f₁ = G.firstDirichletPEigenvalue μ p := by
    refine le_antisymm ?_
      (firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ hp.ne' hf₁_mem hf₁_ne)
    refine G.le_firstDirichletPEigenvalue μ p hInt fun g hg_mem hg_ne ↦ ?_
    have hgn_pos : 0 < pVertexNormPow μ p g :=
      pVertexNormPow_pos_of_mem_dirichletSpace hμ hp.ne' hg_mem hg_ne
    let c : ℝ := (pVertexNormPow μ p g) ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hgn_pos (-(1 / p))
    have hg'_norm : pVertexNormPow μ p (c • g) = 1 := by
      rw [pVertexNormPow_smul, abs_of_pos hc_pos]
      have hcp : c ^ p = (pVertexNormPow μ p g)⁻¹ := by
        dsimp only [c]
        rw [← Real.rpow_mul hgn_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
      rw [hcp, inv_mul_cancel₀ hgn_pos.ne']
    calc G.pRayleigh μ p f₁ = G.pEdgeEnergy p f₁ := by rw [pRayleigh_def, hf₁_norm, div_one]
      _ ≤ G.pEdgeEnergy p (c • g) := hf₁_min ⟨G.dirichletSpace.smul_mem c hg_mem, hg'_norm⟩
      _ = G.pRayleigh μ p (c • g) := by rw [pRayleigh_def, hg'_norm, div_one]
      _ = G.pRayleigh μ p g := G.pRayleigh_smul μ p hc_pos.ne' g
  let f : V → ℝ := fun x ↦ |f₁ x|
  have hf_mem : f ∈ G.dirichletSpace := G.abs_mem_dirichletSpace hf₁_mem
  have hf_ne : f ≠ 0 := fun h0 ↦ hf₁_ne (funext fun x ↦ by simpa [f] using congrFun h0 x)
  have hf_eq : G.pRayleigh μ p f = G.firstDirichletPEigenvalue μ p := le_antisymm
    ((pRayleigh_abs_le_of_mem_dirichletSpace hp.le hp.ne' hμ hf₁_mem).trans_eq hR₁)
    (firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ hp.ne' hf_mem hf_ne)
  exact ⟨f, hf_mem, hf_ne, fun x ↦ abs_nonneg (f₁ x), hf_eq⟩

omit [Fintype V] in
private lemma exists_adj_ne_of_walk_ne {G : SimpleGraph V} {f : V → ℝ}
    {u v : V} (w : G.Walk u v) (hne : f u ≠ f v) :
    ∃ a b : V, G.Adj a b ∧ f a ≠ f b := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | @cons u a v hadj w' ih =>
    by_cases hua : f u = f a
    · exact ih (hua ▸ hne)
    · exact ⟨u, a, hadj, hua⟩

/-- If `G` is finite and connected with nonempty Dirichlet boundary and interior, then
`0 < G.firstDirichletPEigenvalue μ p` for `p > 0` and positive interior weights `μ`. -/
theorem firstDirichletPEigenvalue_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty)
    (hInt : (G.dirichletInterior).Nonempty) {μ : V → ℝ}
    (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : 0 < p) :
    0 < G.firstDirichletPEigenvalue μ p := by
  obtain ⟨f, hf_mem, hf_ne, _, hf_eq⟩ := G.exists_dirichletRayleigh_minimizer hμ hp hInt
  have hx₀ : ∃ x₀ : V, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (funext h)
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨b, hb⟩ := hB
  obtain ⟨w⟩ := hConn x₀ b
  obtain ⟨u, v, hadj, huv⟩ := exists_adj_ne_of_walk_ne w ((hf_mem b hb) ▸ hx₀)
  have hE_pos : 0 < G.pEdgeEnergy p f := by
    rw [pEdgeEnergy_def]
    refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨s(u, v), mem_edgeFinset.mpr hadj, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact Real.rpow_nonneg (abs_nonneg _) p
    · simp only [Sym2.lift_mk]
      exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv)) p
  have hN_pos : 0 < pVertexNormPow μ p f :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ hp.ne' hf_mem hf_ne
  rw [← hf_eq, pRayleigh_def]
  exact div_pos hE_pos hN_pos

end MinimizerAndPositivity

/-! ### 3. Euler-Lagrange Characterization (`p > 1`) -/

section EulerLagrange

variable [Fintype V]

private lemma sum_neighborFinset_sub_mul_combPLaplacian (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) (f g : V → ℝ) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x,
        |f x - f y| ^ (p - 2) * (f x - f y) * (g x - g y) =
      ∑ x : V, g x * G.combPLaplacian p f x := by
  classical
  let a : V → V → ℝ := fun x y ↦ |f x - f y| ^ (p - 2) * (f x - f y)
  have ha_skew : ∀ x y, a y x = -a x y := fun x y ↦ by
    simp only [a, abs_sub_comm (f y) (f x)]; ring
  have hflt : ∀ x : V, G.neighborFinset x = Finset.univ.filter (G.Adj x) := fun x ↦ by
    ext y; simp [mem_neighborFinset]
  have hL : ∑ x : V, g x * G.combPLaplacian p f x =
      ∑ x : V, ∑ y : V, (if G.Adj x y then g x * a x y else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [combPLaplacian_def, Finset.mul_sum, hflt x, Finset.sum_filter]
  have hL_swap : ∑ x : V, g x * G.combPLaplacian p f x =
      -∑ x : V, ∑ y : V, (if G.Adj x y then g y * a x y else 0) := by
    rw [hL, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [G.adj_comm]
    split_ifs
    · rw [ha_skew]; ring
    · ring
  have hnb : ∑ x : V, ∑ y ∈ G.neighborFinset x, a x y * (g x - g y) =
      ∑ x : V, ∑ y : V, (if G.Adj x y then a x y * (g x - g y) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hflt x, Finset.sum_filter]
  have hdiff : ∑ x : V, ∑ y : V, (if G.Adj x y then a x y * (g x - g y) else 0) =
      2 * ∑ x : V, g x * G.combPLaplacian p f x := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then a x y * (g x - g y) else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then g x * a x y else 0) -
          (∑ x : V, ∑ y : V, if G.Adj x y then g y * a x y else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    linarith [hsplit, hL, hL_swap]
  change (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, a x y * (g x - g y) = _
  rw [hnb, hdiff]
  ring

/-- For `p > 1`, every nonzero function `f ∈ G.dirichletSpace` achieving the infimum
`G.firstDirichletPEigenvalue μ p` of the $p$-Rayleigh quotient satisfies the Dirichlet
$p$-Laplacian eigenpair equation
`G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f`. -/
theorem isDirichletPEigenpair_of_pRayleigh_eq_first {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : 1 < p)
    {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace) (hf_ne : f ≠ 0)
    (hf_min : G.pRayleigh μ p f = G.firstDirichletPEigenvalue μ p) :
    G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f := by
  classical
  refine ⟨hf_mem, hf_ne, fun x hx ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let ex : V → ℝ := Pi.single x 1
  have hex_mem : ex ∈ G.dirichletSpace := fun y hy ↦ by
    have hne : y ≠ x := fun h ↦
      Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hy (h ▸ hx)
    simp [ex, hne]
  let E : ℝ → ℝ := fun t ↦ G.pEdgeEnergy p (f + t • ex)
  let N : ℝ → ℝ := fun t ↦ pVertexNormPow μ p (f + t • ex)
  let φ : ℝ → ℝ := fun t ↦ G.pRayleigh μ p (f + t • ex)
  have hN0_pos : 0 < N 0 := by
    simpa [N] using pVertexNormPow_pos_of_mem_dirichletSpace hμ hp_pos.ne' hf_mem hf_ne
  have hN_cont : Continuous N := by
    simp only [N, pVertexNormPow_def]
    exact continuous_finsetSum Finset.univ fun y _ ↦ continuous_const.mul
      (((continuous_const.add (continuous_id.mul continuous_const)).abs).rpow_const
        fun _ ↦ Or.inr hp_pos.le)
  have h_localMin : IsLocalMin φ 0 := by
    filter_upwards [(isOpen_lt continuous_const hN_cont).mem_nhds hN0_pos] with t ht
    have hft_mem : f + t • ex ∈ G.dirichletSpace :=
      G.dirichletSpace.add_mem hf_mem (G.dirichletSpace.smul_mem t hex_mem)
    have hft_ne : f + t • ex ≠ 0 := fun h0 ↦ by
      have hpt : ∀ y, f y + t * ex y = 0 := fun y ↦ by simpa using congrFun h0 y
      have hN0 : N t = 0 := by
        simp [N, pVertexNormPow_def, hpt, Real.zero_rpow hp_pos.ne']
      linarith
    calc φ 0 = G.pRayleigh μ p f := by simp [φ]
      _ = G.firstDirichletPEigenvalue μ p := hf_min
      _ ≤ G.pRayleigh μ p (f + t • ex) :=
        firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ hp_pos.ne' hft_mem hft_ne
  have hN_deriv : HasDerivAt N (p * μ x * (|f x| ^ (p - 2) * f x)) 0 := by
    have hterm : ∀ y : V, HasDerivAt (fun t : ℝ ↦ μ y * |f y + t * ex y| ^ p)
        (μ y * (p * |f y| ^ (p - 2) * f y * ex y)) 0 := fun y ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ f y + t * ex y) (ex y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ex y)).const_add (f y)
      have hpow : HasDerivAt (fun t : ℝ ↦ |f y + t * ex y| ^ p)
          ((p * |f y| ^ (p - 2) * f y) * ex y) 0 :=
        (hasDerivAt_abs_rpow (f y) hp).comp_of_eq (0 : ℝ) hlin (by simp)
      exact hpow.const_mul (μ y)
    have hsum : HasDerivAt N (∑ y : V, μ y * (p * |f y| ^ (p - 2) * f y * ex y)) 0 := by
      simpa [N, pVertexNormPow_def] using HasDerivAt.fun_sum fun y _ ↦ hterm y
    have heval : ∑ y : V, μ y * (p * |f y| ^ (p - 2) * f y * ex y) =
        p * μ x * (|f x| ^ (p - 2) * f x) := by
      rw [Finset.sum_eq_single x]
      · simp [ex]; ring
      · intro y _ hyx; simp [ex, hyx]
      · intro h; exact False.elim (h (Finset.mem_univ x))
    rwa [heval] at hsum
  have hE_deriv : HasDerivAt E (p * G.combPLaplacian p f x) 0 := by
    have hterm : ∀ u v : V, HasDerivAt
        (fun t : ℝ ↦ |(f u + t * ex u) - (f v + t * ex v)| ^ p)
        ((p * |f u - f v| ^ (p - 2) * (f u - f v)) * (ex u - ex v)) 0 := fun u v ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (f u + t * ex u) - (f v + t * ex v))
          (ex u - ex v) 0 := by
        have hu : HasDerivAt (fun t : ℝ ↦ f u + t * ex u) (ex u) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ex u)).const_add (f u)
        have hv : HasDerivAt (fun t : ℝ ↦ f v + t * ex v) (ex v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ex v)).const_add (f v)
        exact hu.sub hv
      exact (hasDerivAt_abs_rpow (f u - f v) hp).comp_of_eq (0 : ℝ) hlin (by simp)
    have hsum : HasDerivAt E
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (p * |f u - f v| ^ (p - 2) * (f u - f v)) * (ex u - ex v)) 0 := by
      have hE_eq : E = fun t : ℝ ↦ (1 / 2 : ℝ) *
          ∑ u : V, ∑ v ∈ G.neighborFinset u, |(f u + t * ex u) - (f v + t * ex v)| ^ p :=
        funext fun t ↦ G.pEdgeEnergy_eq_half_sum p (f + t • ex)
      rw [hE_eq]
      exact HasDerivAt.const_mul (1 / 2 : ℝ)
        (HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ hterm u v)
    have heval : (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (p * |f u - f v| ^ (p - 2) * (f u - f v)) * (ex u - ex v) =
        p * G.combPLaplacian p f x := by
      have h1 : (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
            (p * |f u - f v| ^ (p - 2) * (f u - f v)) * (ex u - ex v) =
          p * ((1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
            |f u - f v| ^ (p - 2) * (f u - f v) * (ex u - ex v)) := by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [h1, sum_neighborFinset_sub_mul_combPLaplacian]
      have h2 : ∑ u : V, ex u * G.combPLaplacian p f u = G.combPLaplacian p f x := by
        rw [Finset.sum_eq_single x]
        · simp [ex]
        · intro y _ hyx; simp [ex, hyx]
        · intro h; exact False.elim (h (Finset.mem_univ x))
      rw [h2]
    rwa [heval] at hsum
  have hφ_deriv : HasDerivAt φ
      ((p * G.combPLaplacian p f x * N 0 -
        E 0 * (p * μ x * (|f x| ^ (p - 2) * f x))) / (N 0) ^ 2) 0 :=
    (show φ = fun t ↦ E t / N t from funext fun t ↦ pRayleigh_def _ _ _ _) ▸
      hE_deriv.div hN_deriv hN0_pos.ne'
  have hzero := h_localMin.hasDerivAt_eq_zero hφ_deriv
  rw [div_eq_zero_iff] at hzero
  rcases hzero with hnum | hden
  · have hE0 : E 0 = G.firstDirichletPEigenvalue μ p * N 0 :=
      (div_eq_iff hN0_pos.ne').mp (by simpa [E, N, pRayleigh_def] using hf_min)
    rw [hE0] at hnum
    have hfac : p * N 0 * (G.combPLaplacian p f x -
        G.firstDirichletPEigenvalue μ p * μ x * (|f x| ^ (p - 2) * f x)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hbad | hsub
    · exact False.elim (mul_ne_zero hp_pos.ne' hN0_pos.ne' hbad)
    · exact sub_eq_zero.mp hsub
  · exact False.elim (pow_ne_zero 2 hN0_pos.ne' hden)

private lemma ne_zero_of_mem_dirichletInterior_of_nonneg {G : SimpleGraph V}
    [DecidableRel G.Adj] {μ : V → ℝ} {p lam : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p lam f) (hConn : G.Connected)
    (hp : 1 < p) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∀ x ∈ G.dirichletInterior, f x ≠ 0 := by
  obtain ⟨hf_mem, hf_ne, hf_eq⟩ := heig
  have hstep : ∀ u ∈ G.dirichletInterior, f u = 0 →
      ∀ v : V, G.Adj u v → f v = 0 := by
    intro u hu hfu v huv
    have hcomb0 : G.combPLaplacian p f u = 0 := by rw [hf_eq u hu, hfu]; simp
    rw [combPLaplacian_def] at hcomb0
    have hterm_eq : ∀ y ∈ G.neighborFinset u,
        |f u - f y| ^ (p - 2) * (f u - f y) = -(f y ^ (p - 1)) := fun y _ ↦ by
      rw [hfu, zero_sub, abs_neg, abs_of_nonneg (hf_nonneg y)]
      by_cases hy0 : f y = 0
      · simp [hy0, Real.zero_rpow (sub_pos.mpr hp).ne']
      · have hy_pos := lt_of_le_of_ne (hf_nonneg y) (Ne.symm hy0)
        calc f y ^ (p - 2) * (-f y) = -(f y ^ (p - 2) * f y) := by ring
          _ = -(f y ^ (p - 1)) := by rw [rpow_sub_two_mul_self hy_pos]
    have hsum0 : ∑ y ∈ G.neighborFinset u, f y ^ (p - 1) = 0 := by
      have hcong : ∑ y ∈ G.neighborFinset u, |f u - f y| ^ (p - 2) * (f u - f y) =
          -∑ y ∈ G.neighborFinset u, f y ^ (p - 1) := by
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib]
      linarith
    have hv0 : f v ^ (p - 1) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Real.rpow_nonneg (hf_nonneg y) (p - 1)).mp hsum0 v ((mem_neighborFinset G u v).mpr huv)
    exact (Real.rpow_eq_zero (hf_nonneg v) (sub_pos.mpr hp).ne').mp hv0
  have hwalk : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∈ G.dirichletInterior) → f a = 0 → f b = 0 := by
    intro a b w hw hfa
    induction w with
    | nil => exact hfa
    | @cons u a v hadj w' ih =>
      exact ih (fun z hz ↦ hw z (by simp [hz])) (hstep u (hw u (by simp)) hfa a hadj)
  intro x₀ hx₀ hx₀_zero
  apply hf_ne
  ext y
  by_cases hyB : y ∈ G.dirichletBoundary
  · exact hf_mem y hyB
  · obtain ⟨w, hw⟩ :=
      hConn.exists_walk_mem_dirichletInterior hx₀ (mem_dirichletInterior_of_notMem_boundary hyB)
    exact hwalk w hw hx₀_zero

/-- For `p > 1`, a connected finite graph with nonempty interior and positive interior
weights admits a first Dirichlet $p$-eigenfunction strictly positive on `G.dirichletInterior`.
-/
theorem exists_pos_firstDirichletPEigenfunction {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hInt : (G.dirichletInterior).Nonempty)
    {μ : V → ℝ} (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) {p : ℝ} (hp : 1 < p) :
    ∃ f : V → ℝ, G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f ∧
      ∀ x ∈ G.dirichletInterior, 0 < f x := by
  obtain ⟨f, hf_mem, hf_ne, hf_nonneg, hf_min⟩ :=
    G.exists_dirichletRayleigh_minimizer hμ (zero_lt_one.trans hp) hInt
  have heig := G.isDirichletPEigenpair_of_pRayleigh_eq_first hμ hp hf_mem hf_ne hf_min
  have hnz := ne_zero_of_mem_dirichletInterior_of_nonneg heig hConn hp hf_nonneg
  exact ⟨f, heig, fun x hx ↦ lt_of_le_of_ne (hf_nonneg x) (Ne.symm (hnz x hx))⟩

end EulerLagrange

/-! ### 4. Constant Sign and Simplicity of the First Eigenvalue (`p > 1`) -/

section ConstantSignAndSimplicity

variable [Fintype V]

private lemma abs_isDirichletPEigenpair_of_first {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} {p : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hp : 1 < p) :
    G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) (fun x ↦ |f x|) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have haf_mem := G.abs_mem_dirichletSpace heig.1
  have haf_ne : (fun x ↦ |f x|) ≠ 0 :=
    fun h0 ↦ heig.2.1 (funext fun x ↦ by simpa using congrFun h0 x)
  have hR_abs : G.pRayleigh μ p (fun x ↦ |f x|) = G.firstDirichletPEigenvalue μ p :=
    le_antisymm
      ((pRayleigh_abs_le_of_mem_dirichletSpace hp_pos.le hp_pos.ne' hμ heig.1).trans_eq
        (heig.pRayleigh_eq hp_pos hμ))
      (firstDirichletPEigenvalue_le_pRayleigh_of_interior hμ hp_pos.ne' haf_mem haf_ne)
  exact G.isDirichletPEigenpair_of_pRayleigh_eq_first hμ hp haf_mem haf_ne hR_abs

/-- Every weighted first Dirichlet $p$-eigenfunction (`p > 1`) on a connected finite graph is
nonzero at every interior vertex. -/
theorem IsDirichletPEigenpair.ne_zero_of_mem_dirichletInterior_of_first
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ} {p : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hConn : G.Connected) (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hp : 1 < p)
    {x : V} (hx : x ∈ G.dirichletInterior) : f x ≠ 0 :=
  abs_ne_zero.mp (ne_zero_of_mem_dirichletInterior_of_nonneg
    (abs_isDirichletPEigenpair_of_first heig hμ hp) hConn hp (fun y ↦ abs_nonneg (f y)) x hx)

/-- Every weighted first Dirichlet $p$-eigenfunction (`p > 1`) on a connected finite graph has
constant strict sign on `G.dirichletInterior`. -/
theorem IsDirichletPEigenpair.pos_or_neg_on_dirichletInterior_of_first
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ} {p : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hConn : G.Connected) (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hp : 1 < p) :
    (∀ x ∈ G.dirichletInterior, 0 < f x) ∨ (∀ x ∈ G.dirichletInterior, f x < 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have heig_abs := abs_isDirichletPEigenpair_of_first heig hμ hp
  have hR_eq : G.pRayleigh μ p (fun x ↦ |f x|) = G.pRayleigh μ p f := by
    rw [heig_abs.pRayleigh_eq hp_pos hμ, heig.pRayleigh_eq hp_pos hμ]
  have hN_pos : 0 < pVertexNormPow μ p f :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ hp_pos.ne' heig.1 heig.2.1
  have hE_eq : G.pEdgeEnergy p (fun x ↦ |f x|) = G.pEdgeEnergy p f := by
    rw [pRayleigh_def, pRayleigh_def, pVertexNormPow_abs] at hR_eq
    exact (div_left_inj₀ hN_pos.ne').mp hR_eq
  have hedge_eq : ∀ u v : V, G.Adj u v → |(|f u| - |f v|)| = |f u - f v| := fun u v huv ↦ by
    have hle : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun a b ↦ |(|f a| - |f b|)| ^ p,
          fun a b ↦ by dsimp only; rw [abs_sub_comm]⟩ e ≤
        Sym2.lift ⟨fun a b ↦ |f a - f b| ^ p,
          fun a b ↦ by dsimp only; rw [abs_sub_comm]⟩ e := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hp_pos.le
    have hsum_eq :
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ |(|f a| - |f b|)| ^ p,
            fun a b ↦ by dsimp only; rw [abs_sub_comm]⟩ e =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b ↦ |f a - f b| ^ p,
            fun a b ↦ by dsimp only; rw [abs_sub_comm]⟩ e := by
      simpa [pEdgeEnergy_def] using hE_eq
    have he_eq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq s(u, v) (mem_edgeFinset.mpr huv)
    simp only [Sym2.lift_mk] at he_eq
    exact (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hp_pos.ne').mp he_eq
  have hadj_sign : ∀ u v : V, G.Adj u v → f u ≠ 0 → f v ≠ 0 → (0 < f u ↔ 0 < f v) := by
    intro u v huv hfu hfv
    have hsq : (|f u| - |f v|) ^ 2 = (f u - f v) ^ 2 := by
      have h1 := congrArg (fun t : ℝ ↦ t ^ 2) (hedge_eq u v huv)
      simpa only [sq_abs] using h1
    have hmul_nonneg : 0 ≤ f u * f v := by
      have : |f u| * |f v| = f u * f v := by nlinarith [sq_abs (f u), sq_abs (f v)]
      exact this ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact ⟨fun hp ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_right hmul_nonneg hp) (Ne.symm hfv),
      fun hp ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_left hmul_nonneg hp) (Ne.symm hfu)⟩
  have hwalk_sign : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∈ G.dirichletInterior) → (0 < f a ↔ 0 < f b) := by
    intro a b w hw
    induction w with
    | nil => rfl
    | @cons u a v hadj w' ih =>
      exact (hadj_sign u a hadj
        (heig.ne_zero_of_mem_dirichletInterior_of_first hConn hμ hp (hw u (by simp)))
        (heig.ne_zero_of_mem_dirichletInterior_of_first hConn hμ hp (hw a (by simp)))).trans
        (ih fun z hz ↦ hw z (by simp [hz]))
  have hx₀ : ∃ x₀ : V, x₀ ∈ G.dirichletInterior := by
    by_contra h; push Not at h
    apply heig.2.1; ext x
    have hxI := h x
    rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at hxI
    exact heig.1 x hxI
  obtain ⟨x₀, hx₀⟩ := hx₀
  by_cases hpos₀ : 0 < f x₀
  · exact Or.inl fun y hy ↦ (hwalk_sign (hConn.exists_walk_mem_dirichletInterior hx₀ hy).choose
      (hConn.exists_walk_mem_dirichletInterior hx₀ hy).choose_spec).mp hpos₀
  · refine Or.inr fun y hy ↦ ?_
    obtain ⟨w, hw⟩ := hConn.exists_walk_mem_dirichletInterior hx₀ hy
    exact lt_of_le_of_ne (not_lt.mp fun hpy ↦ hpos₀ ((hwalk_sign w hw).mpr hpy))
      (heig.ne_zero_of_mem_dirichletInterior_of_first hConn hμ hp hy)

private lemma discrete_picone_edge {p a b t s : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : 0 < s) (hba : b ≤ a) :
    |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) ≤ |t * a - s * b| ^ p ∧
      (|a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) = |t * a - s * b| ^ p →
        t = s) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le hba with rfl | hlt
  · constructor
    · simp [Real.rpow_nonneg (abs_nonneg _) p]
    · intro heq
      simp only [sub_self, mul_zero, zero_mul] at heq
      have h0 : |t * b - s * b| = 0 :=
        (Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp heq.symm
      exact mul_right_cancel₀ hb.ne' (sub_eq_zero.mp (abs_eq_zero.mp h0))
  · have hd : 0 < a - b := sub_pos.mpr hlt
    have hcoef : |a - b| ^ (p - 2) * (a - b) = (a - b) ^ (p - 1) := by
      rw [abs_of_pos hd, rpow_sub_two_mul_self hd]
    have hcoef_pos : 0 < (a - b) ^ (p - 1) := Real.rpow_pos_of_pos hd (p - 1)
    by_cases hts_ord : t * a < s * b
    · have hratio_pos : 0 < b / a := div_pos hb ha
      have hlt_t : t < s * (b / a) := by rwa [mul_div_assoc', lt_div_iff₀ ha]
      have hpow_t : t ^ p < (s * (b / a)) ^ p := Real.rpow_lt_rpow ht.le hlt_t hp_pos
      have hpow_ratio : (b / a) ^ p < b / a := by
        simpa [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_gt hratio_pos ((div_lt_one ha).mpr hlt) hp
      have hnum_neg : t ^ p * a - s ^ p * b < 0 := by
        have h1 : (s * (b / a)) ^ p = s ^ p * (b / a) ^ p := Real.mul_rpow hs.le hratio_pos.le
        have h2 := mul_lt_mul_of_pos_left hpow_ratio (Real.rpow_pos_of_pos hs p)
        have h3 := mul_lt_mul_of_pos_right (hpow_t.trans (h1 ▸ h2)) ha
        have h4 : s ^ p * (b / a) * a = s ^ p * b := by field_simp [ha.ne']
        linarith
      have hstrict : |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) <
          |t * a - s * b| ^ p := by
        rw [hcoef]
        exact (mul_neg_of_pos_of_neg hcoef_pos hnum_neg).trans_le
          (Real.rpow_nonneg (abs_nonneg _) p)
      exact ⟨hstrict.le, fun heq ↦ False.elim (hstrict.ne heq)⟩
    · have hdiff_nonneg : 0 ≤ t * a - s * b := sub_nonneg.mpr (not_lt.mp hts_ord)
      by_cases hts : t = s
      · subst hts
        have heq : |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - t ^ p * b) =
            |t * a - t * b| ^ p := by
          rw [hcoef, abs_of_nonneg hdiff_nonneg,
            show t ^ p * a - t ^ p * b = t ^ p * (a - b) by ring,
            show t * a - t * b = t * (a - b) by ring, Real.mul_rpow ht.le hd.le,
            ← mul_assoc, mul_comm ((a - b) ^ (p - 1)), mul_assoc, rpow_sub_one_mul_self hd]
        exact ⟨heq.le, fun _ ↦ rfl⟩
      · let z : ℝ := (t * a - s * b) / (a - b)
        let w₁ : ℝ := (a - b) / a
        let w₂ : ℝ := b / a
        have hz_nonneg : 0 ≤ z := div_nonneg hdiff_nonneg hd.le
        have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [ha.ne']; ring
        have hcomb : w₁ * z + w₂ * s = t := by
          dsimp only [z, w₁, w₂]; field_simp [ha.ne', hd.ne']; ring
        have hzs : z ≠ s := fun hzeq ↦ hts (by rw [← hcomb, hzeq]; linear_combination s * hw_sum)
        have hsc := (strictConvexOn_rpow hp).2 (Set.mem_Ici.mpr hz_nonneg)
          (Set.mem_Ici.mpr hs.le) hzs (show 0 < w₁ from div_pos hd ha)
          (show 0 < w₂ from div_pos hb ha) hw_sum
        simp only [smul_eq_mul, hcomb] at hsc
        have hmul_a : t ^ p * a < (a - b) * z ^ p + b * s ^ p := by
          have := mul_lt_mul_of_pos_right hsc ha
          have hr : (w₁ * z ^ p + w₂ * s ^ p) * a = (a - b) * z ^ p + b * s ^ p := by
            dsimp only [w₁, w₂]; field_simp [ha.ne']
          rwa [hr] at this
        have hstrict : |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) <
            |t * a - s * b| ^ p := by
          rw [hcoef, abs_of_nonneg hdiff_nonneg]
          have h1 := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr (by linarith : t ^ p * a <
            (a - b) * z ^ p + s ^ p * b)) hcoef_pos
          have h2 : (a - b) ^ (p - 1) * ((a - b) * z ^ p) = (t * a - s * b) ^ p := by
            rw [← mul_assoc, rpow_sub_one_mul_self hd, ← Real.mul_rpow hd.le hz_nonneg,
              show (a - b) * z = t * a - s * b by dsimp only [z]; field_simp [hd.ne']]
          exact h1.trans_eq h2
        exact ⟨hstrict.le, fun heq ↦ False.elim (hstrict.ne heq)⟩

private lemma discrete_picone_symm {p a b t s : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : 0 < s) :
    |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) ≤ |t * a - s * b| ^ p ∧
      (|a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) = |t * a - s * b| ^ p →
        t = s) := by
  rcases le_total b a with hba | hab
  · exact discrete_picone_edge hp ha hb ht hs hba
  · have hswap := discrete_picone_edge hp hb ha hs ht hab
    have hsym1 : |b - a| ^ (p - 2) * (b - a) * (s ^ p * b - t ^ p * a) =
        |a - b| ^ (p - 2) * (a - b) * (t ^ p * a - s ^ p * b) := by
      rw [abs_sub_comm b a]; ring
    rw [hsym1, abs_sub_comm (s * b) (t * a)] at hswap
    exact ⟨hswap.1, fun heq ↦ (hswap.2 heq).symm⟩

private lemma div_rpow_mul_self_eq {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ p * a = b ^ p / a ^ (p - 1) := by
  rw [Real.div_rpow hb.le ha.le, ← rpow_sub_one_mul_self ha]
  field_simp [(Real.rpow_pos_of_pos ha (p - 1)).ne', ha.ne']

/-- Simplicity of the first Dirichlet $p$-eigenvalue (`p > 1`) for positive eigenfunctions via
the discrete Picone inequality: any two first eigenfunctions positive on `G.dirichletInterior`
are positive scalar multiples of each other. -/
theorem IsDirichletPEigenpair.exists_smul_eq_of_pos_of_first
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ} {p : ℝ} {f g : V → ℝ}
    (hf : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hg : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) g)
    (hConn : G.Connected) (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hp : 1 < p)
    (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x)
    (hg_pos : ∀ x ∈ G.dirichletInterior, 0 < g x) :
    ∃ c : ℝ, 0 < c ∧ g = c • f := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let lam := G.firstDirichletPEigenvalue μ p
  let h : V → ℝ := fun v ↦ if v ∈ G.dirichletInterior then g v ^ p / f v ^ (p - 1) else 0
  have hgreen := G.sum_mul_combPLaplacian_eq p f h
  have hLHS : ∑ x : V, h x * G.combPLaplacian p f x = G.pEdgeEnergy p g := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) G.IsPendant
      (fun x ↦ h x * G.combPLaplacian p f x)]
    have hB : ∑ x ∈ Finset.univ.filter G.IsPendant, h x * G.combPLaplacian p f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxI : x ∉ G.dirichletInterior := by
        rw [mem_dirichletInterior_iff, not_not]; exact (Finset.mem_filter.mp hx).2
      dsimp only [h]; rw [ite_eq_right hxI, zero_mul]
    have hI : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬G.IsPendant x),
          h x * G.combPLaplacian p f x = lam * pVertexNormPow μ p g := by
      rw [← dirichletInterior_def, pVertexNormPow_eq_sum_dirichletInterior μ hp_pos.ne' hg.1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfx := hf_pos x hx
      have hgx := hg_pos x hx
      have hpow_f : |f x| ^ (p - 2) * f x = f x ^ (p - 1) := by
        rw [abs_of_pos hfx, rpow_sub_two_mul_self hfx]
      dsimp only [h, lam]
      rw [ite_eq_left hx, hf.2.2 x hx, hpow_f, abs_of_pos hgx]
      field_simp [(Real.rpow_pos_of_pos hfx (p - 1)).ne']
    rw [hB, zero_add, hI]
    dsimp only [lam]
    rw [← hg.pRayleigh_eq hp_pos hμ, pRayleigh_def]
    have hN_pos := pVertexNormPow_pos_of_mem_dirichletSpace hμ hp_pos.ne' hg.1 hg.2.1
    field_simp [hN_pos.ne']
  have hterm_le : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun x y ↦ |f x - f y| ^ (p - 2) * (f x - f y) * (h x - h y),
        fun x y ↦ by dsimp only; rw [abs_sub_comm]; ring⟩ e ≤
      Sym2.lift ⟨fun x y ↦ |g x - g y| ^ p,
        fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk]
      by_cases hx : x ∈ G.dirichletInterior <;> by_cases hy : y ∈ G.dirichletInterior
      · have hfx := hf_pos x hx; have hfy := hf_pos y hy
        have hgx := hg_pos x hx; have hgy := hg_pos y hy
        have htx : (g x / f x) ^ p * f x = h x := by
          dsimp only [h]; rw [ite_eq_left hx, div_rpow_mul_self_eq hfx hgx]
        have hsy : (g y / f y) ^ p * f y = h y := by
          dsimp only [h]; rw [ite_eq_left hy, div_rpow_mul_self_eq hfy hgy]
        simpa [div_mul_cancel₀ (g x) hfx.ne', div_mul_cancel₀ (g y) hfy.ne', htx, hsy] using
          (discrete_picone_symm hp hfx hfy (div_pos hgx hfx) (div_pos hgy hfy)).1
      · have hyB : y ∈ G.dirichletBoundary := by
          rw [mem_dirichletInterior_iff, not_not] at hy; exact mem_dirichletBoundary_iff.mpr hy
        have hfx := hf_pos x hx; have hgx := hg_pos x hx
        have hhy0 : h y = 0 := by dsimp only [h]; rw [ite_eq_right hy]
        simp only [hf.1 y hyB, hg.1 y hyB, hhy0, sub_zero, abs_of_pos hfx, abs_of_pos hgx]
        dsimp only [h]
        rw [ite_eq_left hx, rpow_sub_two_mul_self hfx,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hfx (p - 1)).ne']
      · have hxB : x ∈ G.dirichletBoundary := by
          rw [mem_dirichletInterior_iff, not_not] at hx; exact mem_dirichletBoundary_iff.mpr hx
        have hfy := hf_pos y hy; have hgy := hg_pos y hy
        have hhx0 : h x = 0 := by dsimp only [h]; rw [ite_eq_right hx]
        simp only [hf.1 x hxB, hg.1 x hxB, hhx0, zero_sub, abs_neg, abs_of_pos hfy,
          abs_of_pos hgy, neg_mul, mul_neg, neg_neg]
        dsimp only [h]
        rw [ite_eq_left hy, rpow_sub_two_mul_self hfy,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hfy (p - 1)).ne']
      · have hxB : x ∈ G.dirichletBoundary := by
          rw [mem_dirichletInterior_iff, not_not] at hx; exact mem_dirichletBoundary_iff.mpr hx
        have hyB : y ∈ G.dirichletBoundary := by
          rw [mem_dirichletInterior_iff, not_not] at hy; exact mem_dirichletBoundary_iff.mpr hy
        have hhx0 : h x = 0 := by dsimp only [h]; rw [ite_eq_right hx]
        have hhy0 : h y = 0 := by dsimp only [h]; rw [ite_eq_right hy]
        simp [hf.1 x hxB, hf.1 y hyB, hg.1 x hxB, hg.1 y hyB, hhx0, hhy0,
          Real.rpow_nonneg le_rfl p]
  have hsum_eq :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ |f x - f y| ^ (p - 2) * (f x - f y) * (h x - h y),
        fun x y ↦ by dsimp only; rw [abs_sub_comm]; ring⟩ e =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ |g x - g y| ^ p,
        fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ e := by
    rw [← pEdgeEnergy_def, ← hLHS, hgreen]
  have hadj_ratio : ∀ x y : V, x ∈ G.dirichletInterior → y ∈ G.dirichletInterior →
      G.Adj x y → g x / f x = g y / f y := by
    intro x y hx hy huv
    have he_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
      s(x, y) (mem_edgeFinset.mpr huv)
    simp only [Sym2.lift_mk] at he_eq
    have hfx := hf_pos x hx; have hfy := hf_pos y hy
    have hgx := hg_pos x hx; have hgy := hg_pos y hy
    have htx : (g x / f x) ^ p * f x = h x := by
      dsimp only [h]; rw [ite_eq_left hx, div_rpow_mul_self_eq hfx hgx]
    have hsy : (g y / f y) ^ p * f y = h y := by
      dsimp only [h]; rw [ite_eq_left hy, div_rpow_mul_self_eq hfy hgy]
    rw [← div_mul_cancel₀ (g x) hfx.ne', ← div_mul_cancel₀ (g y) hfy.ne',
      ← htx, ← hsy] at he_eq
    exact (discrete_picone_symm hp hfx hfy (div_pos hgx hfx) (div_pos hgy hfy)).2
      (by simpa [div_mul_cancel₀ (g x) hfx.ne', div_mul_cancel₀ (g y) hfy.ne'] using he_eq)
  have hwalk_ratio : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∈ G.dirichletInterior) → g a / f a = g b / f b := by
    intro a b w hw
    induction w with
    | nil => rfl
    | @cons u a v hadj w' ih =>
      exact (hadj_ratio u a (hw u (by simp)) (hw a (by simp)) hadj).trans
        (ih fun z hz ↦ hw z (by simp [hz]))
  have hx₀ : ∃ x₀ : V, x₀ ∈ G.dirichletInterior := by
    by_contra hnone; push Not at hnone
    apply hf.2.1; ext x
    have hxI := hnone x
    rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at hxI
    exact hf.1 x hxI
  obtain ⟨x₀, hx₀⟩ := hx₀
  refine ⟨g x₀ / f x₀, div_pos (hg_pos x₀ hx₀) (hf_pos x₀ hx₀), ?_⟩
  ext y
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hyB : y ∈ G.dirichletBoundary
  · simp [hf.1 y hyB, hg.1 y hyB]
  · have hyI := mem_dirichletInterior_of_notMem_boundary hyB
    obtain ⟨w, hw⟩ := hConn.exists_walk_mem_dirichletInterior hx₀ hyI
    rw [hwalk_ratio w hw, div_mul_cancel₀ _ (hf_pos y hyI).ne']

private lemma neg_isDirichletPEigenpair {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : V → ℝ} {p lam : ℝ} {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p lam f) :
    G.IsDirichletPEigenpair μ p lam (-f) := by
  refine ⟨G.dirichletSpace.neg_mem heig.1, neg_ne_zero.mpr heig.2.1, fun x hx ↦ ?_⟩
  have hneg : (-f : V → ℝ) = (-1 : ℝ) • f := by ext y; simp
  rw [hneg, combPLaplacian_smul]
  simp only [abs_neg, abs_one, Real.one_rpow, one_mul, Pi.smul_apply, smul_eq_mul, neg_mul]
  rw [heig.2.2 x hx]
  ring

/-- Simplicity of the first Dirichlet $p$-eigenvalue (`p > 1`): any two first Dirichlet
$p$-eigenfunctions on a connected finite graph are nonzero scalar multiples of each other. -/
theorem IsDirichletPEigenpair.eq_smul_of_first
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V → ℝ} {p : ℝ} {f g : V → ℝ}
    (hf : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hg : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) g)
    (hConn : G.Connected) (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x) (hp : 1 < p) :
    ∃ c : ℝ, c ≠ 0 ∧ g = c • f := by
  rcases hf.pos_or_neg_on_dirichletInterior_of_first hConn hμ hp with hf_pos | hf_neg <;>
    rcases hg.pos_or_neg_on_dirichletInterior_of_first hConn hμ hp with hg_pos | hg_neg
  · obtain ⟨c, hc, hsmul⟩ := hf.exists_smul_eq_of_pos_of_first hg hConn hμ hp hf_pos hg_pos
    exact ⟨c, hc.ne', hsmul⟩
  · obtain ⟨c, hc, hsmul⟩ := hf.exists_smul_eq_of_pos_of_first (neg_isDirichletPEigenpair hg)
      hConn hμ hp hf_pos fun x hx ↦ neg_pos.mpr (hg_neg x hx)
    exact ⟨-c, neg_ne_zero.mpr hc.ne', by simpa [neg_smul] using congrArg Neg.neg hsmul⟩
  · obtain ⟨c, hc, hsmul⟩ := (neg_isDirichletPEigenpair hf).exists_smul_eq_of_pos_of_first hg
      hConn hμ hp (fun x hx ↦ neg_pos.mpr (hf_neg x hx)) hg_pos
    exact ⟨-c, neg_ne_zero.mpr hc.ne', by simpa [smul_neg, neg_smul] using hsmul⟩
  · obtain ⟨c, hc, hsmul⟩ := (neg_isDirichletPEigenpair hf).exists_smul_eq_of_pos_of_first
      (neg_isDirichletPEigenpair hg) hConn hμ hp
      (fun x hx ↦ neg_pos.mpr (hf_neg x hx)) (fun x hx ↦ neg_pos.mpr (hg_neg x hx))
    exact ⟨c, hc.ne', by simpa [smul_neg] using congrArg Neg.neg hsmul⟩

end ConstantSignAndSimplicity

/-! ### 5. `p = 1` Cheeger Identity and Right Limit `p → 1^+` -/

section CheegerAndLimit

variable [DecidableEq V] [Fintype V]

private lemma sum_orderEmb_telescope {n : ℕ} (c : Fin (n + 1) ↪o ℝ) (m : Fin (n + 1)) :
    ∑ j : Fin n, (if j.succ ≤ m then c j.succ - c j.castSucc else 0) = c m - c 0 := by
  induction m using Fin.induction with
  | zero => simp [Fin.succ_ne_zero]
  | succ k ih =>
    have hsplit : ∀ j : Fin n,
        (if j.succ ≤ k.succ then c j.succ - c j.castSucc else 0) =
        (if j.succ ≤ k.castSucc then c j.succ - c j.castSucc else 0) +
          (if j = k then c j.succ - c j.castSucc else 0) := fun j ↦ by
      by_cases hj : j = k
      · subst hj
        have hlt : ¬(j.succ ≤ j.castSucc) := by simp [Fin.le_iff_val_le_val]
        simp [hlt]
      · have hiff : j.succ ≤ k.succ ↔ j.succ ≤ k.castSucc := by
          simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          have hne : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
          omega
        simp [hj, hiff]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private lemma coarea_ineq_of_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : V → ℝ} (hg_mem : g ∈ G.dirichletSpace) (hg_nonneg : ∀ x, 0 ≤ g x) :
    G.dirichletCheeger * pVertexNormPow (fun _ ↦ 1) 1 g ≤ G.pEdgeEnergy 1 g := by
  let S : Finset ℝ := insert 0 (Finset.image g Finset.univ)
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0, h0S⟩)
  let c : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hn
  have hS_nonneg : ∀ r ∈ S, 0 ≤ r := fun r hr ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨x, rfl⟩
    · exact le_rfl
    · exact hg_nonneg x
  have hmem_emb : ∀ r ∈ S, ∃ i : Fin (n + 1), c i = r := fun r hr ↦ by
    change r ∈ Set.range c
    rwa [Finset.range_orderEmbOfFin S hn]
  have hc0 : c 0 = 0 := by
    obtain ⟨i₀, hi₀⟩ := hmem_emb 0 h0S
    exact le_antisymm (hi₀ ▸ c.monotone (Fin.zero_le i₀))
      (hS_nonneg (c 0) (Finset.orderEmbOfFin_mem S hn 0))
  let U : Fin n → Finset V := fun j ↦ Finset.univ.filter fun x ↦ c j.succ ≤ g x
  let d : Fin n → ℝ := fun j ↦ c j.succ - c j.castSucc
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦
    sub_pos.mpr (c.strictMono (Fin.castSucc_lt_succ (i := j)))
  have hU_sub : ∀ j : Fin n, U j ⊆ G.dirichletInterior := fun j x hx ↦ by
    have hxg : c j.succ ≤ g x := (Finset.mem_filter.mp hx).2
    have hgx_pos : 0 < g x := (hc0 ▸ c.strictMono (Fin.succ_pos j)).trans_le hxg
    rw [mem_dirichletInterior_iff]
    intro hxB
    have h0 := hg_mem x (mem_dirichletBoundary_iff.mpr hxB)
    linarith
  have hU_ne : ∀ j : Fin n, (U j).Nonempty := fun j ↦ by
    have hc_last_pos : 0 < c (Fin.last n) :=
      (hc0 ▸ c.strictMono (Fin.succ_pos j)).trans_le (c.monotone (Fin.le_last j.succ))
    have hmem := Finset.orderEmbOfFin_mem S hn (Fin.last n)
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with h0 | ⟨x, hx⟩
    · linarith
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx ▸ c.monotone (Fin.le_last j.succ)⟩⟩
  have hsum_level : ∀ x : V,
      ∑ j : Fin n, (if c j.succ ≤ g x then d j else 0) = g x := fun x ↦ by
    obtain ⟨m, hm⟩ := hmem_emb (g x)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ x)))
    have hcong : ∀ j : Fin n,
        (if c j.succ ≤ g x then d j else 0) =
        (if j.succ ≤ m then c j.succ - c j.castSucc else 0) := fun j ↦ by
      simp only [← hm, c.le_iff_le, d]
    rw [Finset.sum_congr rfl fun j _ ↦ hcong j, sum_orderEmb_telescope c m, hm, hc0, sub_zero]
  have hN_eq : ∑ j : Fin n, d j * ((U j).card : ℝ) = pVertexNormPow (fun _ ↦ 1) 1 g := by
    calc ∑ j : Fin n, d j * ((U j).card : ℝ)
        = ∑ j : Fin n, ∑ x : V, (if c j.succ ≤ g x then d j else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑ x : V, ∑ j : Fin n, (if c j.succ ≤ g x then d j else 0) := Finset.sum_comm
      _ = ∑ x : V, g x := Finset.sum_congr rfl fun x _ ↦ hsum_level x
      _ = pVertexNormPow (fun _ ↦ 1) 1 g := by
          rw [pVertexNormPow_def]
          exact Finset.sum_congr rfl fun x _ ↦ by simp [abs_of_nonneg (hg_nonneg x)]
  have hcut_level : ∀ x y : V,
      ∑ j : Fin n, d j * |(if x ∈ U j then (1 : ℝ) else 0) -
        (if y ∈ U j then (1 : ℝ) else 0)| ^ (1 : ℝ) = |g x - g y| ^ (1 : ℝ) := by
    have haux : ∀ a b : V, g b ≤ g a →
        ∑ j : Fin n, d j * |(if a ∈ U j then (1 : ℝ) else 0) -
          (if b ∈ U j then (1 : ℝ) else 0)| ^ (1 : ℝ) = g a - g b := fun a b hba ↦ by
      have hterm : ∀ j : Fin n,
          d j * |(if a ∈ U j then (1 : ℝ) else 0) -
            (if b ∈ U j then (1 : ℝ) else 0)| ^ (1 : ℝ) =
          (if c j.succ ≤ g a then d j else 0) - (if c j.succ ≤ g b then d j else 0) := fun j ↦ by
        simp only [Real.rpow_one, U, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : c j.succ ≤ g a <;> by_cases hb : c j.succ ≤ g b
        · simp [ha, hb]
        · simp [ha, hb]
        · exact False.elim (ha (hb.trans hba))
        · simp [ha, hb]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
        hsum_level a, hsum_level b]
    intro x y
    rcases le_total (g y) (g x) with hyx | hxy
    · rw [haux x y hyx, Real.rpow_one, abs_of_nonneg (sub_nonneg.mpr hyx)]
    · rw [Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm], haux y x hxy, Real.rpow_one,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hE_eq : ∑ j : Fin n, d j * (G.edgeCutCount (U j) : ℝ) = G.pEdgeEnergy 1 g := by
    have hind : ∀ j : Fin n, (G.edgeCutCount (U j) : ℝ) =
        ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun x y ↦ |(if x ∈ U j then (1 : ℝ) else 0) -
              (if y ∈ U j then (1 : ℝ) else 0)| ^ (1 : ℝ),
            fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩ e := fun j ↦ by
      rw [← G.pEdgeEnergy_indicator_eq_edgeCutCount zero_lt_one (U j), pEdgeEnergy_def]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hind j, Finset.mul_sum], Finset.sum_comm,
      pEdgeEnergy_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => simpa [Sym2.lift_mk] using hcut_level x y
  calc G.dirichletCheeger * pVertexNormPow (fun _ ↦ 1) 1 g
      = ∑ j : Fin n, d j * (G.dirichletCheeger * ((U j).card : ℝ)) := by
        rw [← hN_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin n, d j * (G.edgeCutCount (U j) : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (Nat.cast_pos.mpr (hU_ne j).card_pos)).mp
            (G.dirichletCheeger_le (hU_ne j) (hU_sub j))) (hd_pos j).le
    _ = G.pEdgeEnergy 1 g := hE_eq

/-- On any finite simple graph, the first unweighted combinatorial Dirichlet $1$-eigenvalue
equals the Dirichlet Cheeger constant: `G.dirichletPEigenvalue 1 = G.dirichletCheeger`. -/
theorem dirichletPEigenvalue_one_eq_dirichletCheeger {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.dirichletPEigenvalue 1 = G.dirichletCheeger := by
  refine le_antisymm (G.dirichletPEigenvalue_le_dirichletCheeger zero_lt_one) ?_
  by_cases hInt : (G.dirichletInterior).Nonempty
  · rw [dirichletPEigenvalue_def]
    refine G.le_firstDirichletPEigenvalue (fun _ ↦ 1) 1 hInt fun f hf_mem hf_ne ↦ ?_
    let g : V → ℝ := fun x ↦ |f x|
    have hg_ne : g ≠ 0 := fun h0 ↦ hf_ne (funext fun x ↦ by simpa [g] using congrFun h0 x)
    have hN_pos : 0 < pVertexNormPow (fun _ ↦ 1) 1 g :=
      pVertexNormPow_pos_of_mem_dirichletSpace (fun _ _ ↦ zero_lt_one) one_ne_zero
        (G.abs_mem_dirichletSpace hf_mem) hg_ne
    have hle_g : G.dirichletCheeger ≤ G.pRayleigh (fun _ ↦ 1) 1 g := by
      rw [pRayleigh_def]
      exact (le_div_iff₀ hN_pos).mpr
        (coarea_ineq_of_nonneg (G.abs_mem_dirichletSpace hf_mem) fun x ↦ abs_nonneg (f x))
    exact hle_g.trans (G.pRayleigh_abs_le (fun _ ↦ zero_le_one) zero_le_one f)
  · rw [dirichletPEigenvalue_def, firstDirichletPEigenvalue_def, dirichletCheeger_def,
      ite_eq_right hInt, ite_eq_right hInt]

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  by_cases hS : ∑ i ∈ s, a i = 0
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS
    rw [hS, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
    exact le_of_eq (Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow (zero_lt_one.trans_le hp).ne'])
  · have hS_pos : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hS)
    have hsum_div : (∑ i ∈ s, a i ^ p) / (∑ j ∈ s, a j) ^ p ≤ 1 := calc
      (∑ i ∈ s, a i ^ p) / (∑ j ∈ s, a j) ^ p
          = ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ p := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [Real.div_rpow (ha i hi) hS_pos.le]
      _ ≤ ∑ i ∈ s, a i / ∑ j ∈ s, a j := Finset.sum_le_sum fun i hi ↦
          Real.rpow_le_self_of_le_one (div_nonneg (ha i hi) hS_pos.le)
            ((div_le_one hS_pos).mpr (Finset.single_le_sum ha hi)) hp
      _ = 1 := by rw [← Finset.sum_div, div_self hS_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos p)).mp hsum_div

private lemma dirichletCheeger_rpow_div_le_dirichletPEigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hInt : (G.dirichletInterior).Nonempty)
    (hE : 0 < G.edgeFinset.card) {p : ℝ} (hp : 1 < p) :
    G.dirichletCheeger ^ p / (G.edgeFinset.card : ℝ) ^ (p - 1) ≤
      G.dirichletPEigenvalue p := by
  let m : ℝ := (G.edgeFinset.card : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hE
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rw [dirichletPEigenvalue_def]
  refine G.le_firstDirichletPEigenvalue (fun _ ↦ 1) p hInt fun f hf_mem hf_ne ↦ ?_
  have hE1_le_Ep : (G.pEdgeEnergy 1 f) ^ p / m ^ (p - 1) ≤ G.pEdgeEnergy p f := by
    let w : Sym2 V → ℝ :=
      Sym2.lift ⟨fun x y ↦ |f x - f y|, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
    have hj := (convexOn_rpow hp.le).map_sum_le (t := G.edgeFinset) (w := fun _ ↦ (1 / m : ℝ))
      (p := w) (fun _ _ ↦ by positivity) (by simp [m, hm_pos.ne'])
      (fun e _ ↦ Set.mem_Ici.mpr (by
        induction e using Sym2.ind with | _ x y => exact abs_nonneg _))
    simp only [smul_eq_mul] at hj
    have hsum_w1 : ∑ e ∈ G.edgeFinset, w e = G.pEdgeEnergy 1 f := by
      rw [pEdgeEnergy_def]
      exact Finset.sum_congr rfl fun e _ ↦ by
        induction e using Sym2.ind with | _ x y => simp [w, Real.rpow_one]
    have hsum_wp : ∑ e ∈ G.edgeFinset, (w e) ^ p = G.pEdgeEnergy p f := by
      rw [pEdgeEnergy_def]
      exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ x y => simp [w]
    rw [← Finset.mul_sum, hsum_w1, ← Finset.mul_sum, hsum_wp, one_div, inv_mul_eq_div,
      inv_mul_eq_div, Real.div_rpow (G.pEdgeEnergy_nonneg 1 f) hm_pos.le,
      ← rpow_sub_one_mul_self hm_pos, ← div_div] at hj
    exact (div_le_div_iff_of_pos_right hm_pos).mp hj
  have hNp_le_N1 : pVertexNormPow (fun _ ↦ 1) p f ≤ (pVertexNormPow (fun _ ↦ 1) 1 f) ^ p := by
    simpa [pVertexNormPow_def, Real.rpow_one] using
      sum_rpow_le_rpow_sum Finset.univ (a := fun x ↦ |f x|) (fun _ _ ↦ abs_nonneg _) hp.le
  have hN1_pos := pVertexNormPow_pos_of_mem_dirichletSpace
    (fun _ _ ↦ zero_lt_one) one_ne_zero hf_mem hf_ne
  have hNp_pos := pVertexNormPow_pos_of_mem_dirichletSpace
    (fun _ _ ↦ zero_lt_one) hp_pos.ne' hf_mem hf_ne
  have hch_le : G.dirichletCheeger ≤ G.pRayleigh (fun _ ↦ 1) 1 f := by
    rw [← dirichletPEigenvalue_one_eq_dirichletCheeger, dirichletPEigenvalue_def]
    exact G.firstDirichletPEigenvalue_le_pRayleigh (fun _ ↦ zero_le_one) 1 hf_mem hf_ne
  have hch_mul : G.dirichletCheeger * pVertexNormPow (fun _ ↦ 1) 1 f ≤ G.pEdgeEnergy 1 f := by
    rwa [pRayleigh_def, le_div_iff₀ hN1_pos] at hch_le
  have hpow_np : G.dirichletCheeger ^ p * pVertexNormPow (fun _ ↦ 1) p f ≤
      (G.pEdgeEnergy 1 f) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hNp_le_N1 (Real.rpow_nonneg G.dirichletCheeger_nonneg p)
    have h2 : (G.dirichletCheeger * pVertexNormPow (fun _ ↦ 1) 1 f) ^ p ≤
        (G.pEdgeEnergy 1 f) ^ p :=
      Real.rpow_le_rpow (mul_nonneg G.dirichletCheeger_nonneg hN1_pos.le) hch_mul hp_pos.le
    rw [Real.mul_rpow G.dirichletCheeger_nonneg hN1_pos.le] at h2
    exact h1.trans h2
  calc G.dirichletCheeger ^ p / m ^ (p - 1)
      ≤ ((G.pEdgeEnergy 1 f) ^ p / pVertexNormPow (fun _ ↦ 1) p f) / m ^ (p - 1) :=
        div_le_div_of_nonneg_right ((le_div_iff₀ hNp_pos).mpr hpow_np)
          (Real.rpow_pos_of_pos hm_pos (p - 1)).le
    _ = ((G.pEdgeEnergy 1 f) ^ p / m ^ (p - 1)) / pVertexNormPow (fun _ ↦ 1) p f :=
        div_right_comm _ _ _
    _ ≤ G.pEdgeEnergy p f / pVertexNormPow (fun _ ↦ 1) p f :=
        div_le_div_of_nonneg_right hE1_le_Ep hNp_pos.le
    _ = G.pRayleigh (fun _ ↦ 1) p f := (pRayleigh_def G (fun _ ↦ 1) p f).symm

/-- Right-hand limit of the first unweighted combinatorial Dirichlet $p$-eigenvalue at `p = 1`:
`λ_{1,p}(G) → h_D(G)` as `p → 1^+`. -/
theorem tendsto_dirichletPEigenvalue_one_right {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    Filter.Tendsto G.dirichletPEigenvalue (𝓝[>] (1 : ℝ)) (𝓝 G.dirichletCheeger) := by
  by_cases hInt : (G.dirichletInterior).Nonempty
  · by_cases hE0 : G.edgeFinset.card = 0
    · have hcut0 : ∀ U : Finset V, G.edgeCutCount U = 0 := fun U ↦ by
        have he1 : G.pEdgeEnergy 1 (fun x ↦ if x ∈ U then 1 else 0) = 0 := by
          simp [pEdgeEnergy_def, Finset.card_eq_zero.mp hE0]
        exact Nat.cast_eq_zero.mp
          ((G.pEdgeEnergy_indicator_eq_edgeCutCount zero_lt_one U).symm.trans he1)
      have hche0 : G.dirichletCheeger = 0 := by
        obtain ⟨U, _, _, hU⟩ := G.exists_dirichletCheeger_minimizer hInt
        simp [hU, hcut0 U]
      have hconst : ∀ᶠ p : ℝ in 𝓝[>] (1 : ℝ),
          G.dirichletPEigenvalue p = G.dirichletCheeger := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hnonneg : 0 ≤ G.dirichletPEigenvalue p := by
          rw [dirichletPEigenvalue_def]
          exact G.firstDirichletPEigenvalue_nonneg (fun _ ↦ zero_le_one) p
        have hle :=
          (G.dirichletPEigenvalue_le_dirichletCheeger
            ((zero_lt_one : (0 : ℝ) < 1).trans hp)).trans_eq hche0
        linarith [hche0]
      exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
    · have hE_pos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hE0
      let m : ℝ := (G.edgeFinset.card : ℝ)
      let lb : ℝ → ℝ := fun p ↦ G.dirichletCheeger ^ p / m ^ (p - 1)
      have hlb_tendsto : Filter.Tendsto lb (𝓝[>] (1 : ℝ)) (𝓝 G.dirichletCheeger) := by
        have hcont : ContinuousAt lb 1 := ContinuousAt.div
          (continuousAt_const.rpow continuousAt_id (Or.inr zero_lt_one))
          (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
            (Or.inl (Nat.cast_pos.mpr hE_pos).ne'))
          (by simp [Real.rpow_zero])
        exact ((show lb 1 = G.dirichletCheeger by simp [lb]) ▸ hcont.tendsto).mono_left
          nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact dirichletCheeger_rpow_div_le_dirichletPEigenvalue hInt hE_pos hp
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact G.dirichletPEigenvalue_le_dirichletCheeger ((zero_lt_one : (0 : ℝ) < 1).trans hp)
  · have hconst : ∀ᶠ p : ℝ in 𝓝[>] (1 : ℝ), G.dirichletPEigenvalue p = G.dirichletCheeger := by
      filter_upwards with p
      rw [dirichletPEigenvalue_def, firstDirichletPEigenvalue_def, dirichletCheeger_def,
        ite_eq_right hInt, ite_eq_right hInt]
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)

end CheegerAndLimit

end SimpleGraph
