/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic

import Mathlib.Algebra.Order.Star.Real
import PaperLib.Combinatorics.Graph.Bipartite
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The Normalized Signless Laplacian and Bipartite Gauge Symmetry

This module develops Fan Chung's normalized signless Laplacian `SimpleGraph.normSignlessLapMatrix`
(`Q̃(G) = D^{-1/2} Q(G) D^{-1/2}`) with the Moore–Penrose convention at isolated vertices,
congruence factorizations with `SimpleGraph.signlessLapMatrix`, quadratic forms, positive
semidefiniteness, the `[0, 2]` spectral enclosure, the complement identity with `normLapMatrix`
(`ℒ(G)`), nullspace dimension and component counts, bipartite gauge symmetry
(`D_s ℒ(G) D_s = Q̃(G)`), isomorphism invariance, and `[Nontrivial]` and sharpness witnesses.

## Main declarations

- **Matrix, factorizations & quadratic forms**: `normSignlessLapMatrix`,
  `normSignlessLapMatrix_def`, `normSignlessLapMatrix_apply_{self,of_adj,of_ne_not_adj}`,
  `normSignlessLapMatrix_bot`, `normSignlessLapMatrix_nonneg`,
  `is{Symm,Hermitian}_normSignlessLapMatrix`, `trace_normSignlessLapMatrix`, congruence
  factorizations with `signlessLapMatrix ℝ`, `normSignlessLapMatrix_mulVec_sqrtDeg_eq_two_smul`,
  `dotProduct_normSignlessLapMatrix_mulVec_sqrtDeg`,
  `dotProduct_normSignlessLapMatrix_mulVec_eq_{half_sum,sum_edgeFinset,zero_iff}`,
  `posSemidef_normSignlessLapMatrix`, `normSignlessLapMatrix_mulVec_eq_zero_iff`,
  `dotProduct_normSignlessLapMatrix_mulVec_le_two_mul`, `[0, 2]` eigenvalue bounds
  (`eigenvalues₀_*`, `eigenvaluesInc_*`), `normLapMatrix_add_normSignlessLapMatrix`,
  `normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix`,
  `eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev`.
- **Nullspace, connectivity, bipartite gauge & witnesses**:
  `finrank_ker_toLin'_normLapMatrix_eq_card_connectedComponent`,
  `count_zero_eigenvaluesInc_normLapMatrix_eq_{card_connectedComponent,one_iff_connected}`,
  `zero_mem_range_eigenvaluesInc_normLapMatrix`, `eigenvaluesInc_zero_normLapMatrix_eq_zero`,
  `two_mem_range_eigenvaluesInc_normSignlessLapMatrix{_iff_ne_bot,}`,
  `eigenvaluesInc_last_normSignlessLapMatrix_eq_two`, `IsBipartite.*`, `Connected.*`, `Iso.*`,
  and `Fin 1`/`2`/`3` witnesses.

## References

* John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post, *Isospectral graphs via spectral
  bracketing*, arXiv:2207.03924 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix

namespace SimpleGraph

/-! ### 1. Normalized Signless Laplacian Matrix and Entry API -/

section NormSignlessLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The normalized signless Laplacian matrix `Q̃(G)` of a finite simple graph `G` with the
Moore–Penrose convention at isolated vertices: diagonal entry `(u, u)` is `0` if `deg_G(u) = 0`
and `1` otherwise; off-diagonal entry `(u, v)` (`u ≠ v`) is `(√(deg_G(u) · deg_G(v)))⁻¹` if
`G.Adj u v` and `0` otherwise. -/
noncomputable def normSignlessLapMatrix : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then if G.degree u = 0 then 0 else 1
    else if G.Adj u v then (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ else 0

/-- Definitional expansion of `SimpleGraph.normSignlessLapMatrix`. -/
theorem normSignlessLapMatrix_def :
    G.normSignlessLapMatrix = Matrix.of fun u v ↦ if u = v then if G.degree u = 0 then 0 else 1
      else if G.Adj u v then (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ else 0 := rfl

@[simp, grind =]
theorem normSignlessLapMatrix_apply_self (u : V) :
    G.normSignlessLapMatrix u u = if G.degree u = 0 then 0 else 1 := by
  simp [normSignlessLapMatrix_def]

/-- At an isolated vertex (`deg_G(u) = 0`), the diagonal entry of `G.normSignlessLapMatrix` is
`0`. -/
theorem normSignlessLapMatrix_apply_self_of_degree_eq_zero {u : V} (h : G.degree u = 0) :
    G.normSignlessLapMatrix u u = 0 := by simp [h]

/-- At a non-isolated vertex (`0 < deg_G(u)`), the diagonal entry of `G.normSignlessLapMatrix`
is `1`. -/
theorem normSignlessLapMatrix_apply_self_of_degree_pos {u : V} (h : 0 < G.degree u) :
    G.normSignlessLapMatrix u u = 1 := by simp [h.ne']

@[simp, grind =]
theorem normSignlessLapMatrix_apply_of_adj {u v : V} (h : G.Adj u v) :
    G.normSignlessLapMatrix u v = (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
  simp [normSignlessLapMatrix_def, h.ne, h]

/-- Equivalent factored form of an adjacent off-diagonal entry of `G.normSignlessLapMatrix`. -/
theorem normSignlessLapMatrix_apply_of_adj_eq_inv_mul {u v : V} (h : G.Adj u v) :
    G.normSignlessLapMatrix u v = (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by
  rw [normSignlessLapMatrix_apply_of_adj G h, Real.sqrt_mul (Nat.cast_nonneg _)]

@[simp, grind =]
theorem normSignlessLapMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.normSignlessLapMatrix u v = 0 := by simp [normSignlessLapMatrix_def, hne, hnadj]

@[simp]
theorem normSignlessLapMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).normSignlessLapMatrix = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

/-- Every entry of `G.normSignlessLapMatrix` is nonnegative. -/
theorem normSignlessLapMatrix_nonneg (u v : V) : 0 ≤ G.normSignlessLapMatrix u v := by
  by_cases huv : u = v
  · subst huv; simp only [normSignlessLapMatrix_apply_self]; split_ifs <;> norm_num
  · by_cases hadj : G.Adj u v
    · rw [G.normSignlessLapMatrix_apply_of_adj hadj]; positivity
    · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj]

/-- The normalized signless Laplacian matrix `G.normSignlessLapMatrix` is symmetric. -/
theorem isSymm_normSignlessLapMatrix : G.normSignlessLapMatrix.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hadj : G.Adj u v
    · rw [G.normSignlessLapMatrix_apply_of_adj hadj.symm,
        G.normSignlessLapMatrix_apply_of_adj hadj, mul_comm]
    · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj (Ne.symm huv) (fun h ↦ hadj h.symm),
        G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj]

/-- The normalized signless Laplacian matrix `G.normSignlessLapMatrix` is Hermitian. -/
theorem isHermitian_normSignlessLapMatrix : G.normSignlessLapMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    G.isSymm_normSignlessLapMatrix]

/-- The trace of `G.normSignlessLapMatrix` counts the number of non-isolated vertices of `G`. -/
theorem trace_normSignlessLapMatrix :
    G.normSignlessLapMatrix.trace =
      ∑ v : V, if G.degree v = 0 then (0 : ℝ) else 1 := by simp [Matrix.trace]

end NormSignlessLapMatrix

/-! ### 2. Unconditional Congruence Factorizations and Degree-Sqrt Eigenpair -/

section Factorization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma degree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Unconditional congruence factorization `Q̃(G) = D^{-1/2} Q(G) D^{-1/2}`, valid even in the
presence of isolated vertices under the Moore–Penrose convention `0⁻¹ = 0`. -/
theorem normSignlessLapMatrix_eq_invSqrtDegMatrix_mul_signlessLapMatrix_mul :
    G.normSignlessLapMatrix = G.invSqrtDegMatrix * G.signlessLapMatrix ℝ * G.invSqrtDegMatrix := by
  ext u v; rw [invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; simp only [normSignlessLapMatrix_apply_self, signlessLapMatrix_apply_self]
    by_cases hdeg : G.degree u = 0
    · simp [hdeg]
    · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      have hsq : Real.sqrt (G.degree u) * Real.sqrt (G.degree u) = G.degree u :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [hdeg, ↓reduceIte]; field_simp [hne]; linarith
  · by_cases hadj : G.Adj u v
    · rw [G.normSignlessLapMatrix_apply_of_adj_eq_inv_mul hadj,
        G.signlessLapMatrix_apply_of_ne huv, adjMatrix_apply]
      simp only [hadj, ↓reduceIte, mul_one, mul_inv]
    · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj,
        G.signlessLapMatrix_apply_of_ne huv, adjMatrix_apply]
      simp [hadj]

/-- Unconditional inverse congruence factorization `D^{1/2} Q̃(G) D^{1/2} = Q(G)`, valid even when
`G` has isolated vertices. -/
theorem sqrtDegMatrix_mul_normSignlessLapMatrix_mul_sqrtDegMatrix_eq_signlessLapMatrix :
    G.sqrtDegMatrix * G.normSignlessLapMatrix * G.sqrtDegMatrix = G.signlessLapMatrix ℝ := by
  ext u v; rw [sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; simp only [normSignlessLapMatrix_apply_self, signlessLapMatrix_apply_self]
    by_cases hdeg : G.degree u = 0
    · simp [hdeg]
    · simp only [hdeg, ↓reduceIte, mul_one]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  · by_cases hadj : G.Adj u v
    · rw [G.normSignlessLapMatrix_apply_of_adj_eq_inv_mul hadj,
        G.signlessLapMatrix_apply_of_ne huv, adjMatrix_apply]
      simp only [hadj, ↓reduceIte]; field_simp
        [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj))).ne',
         (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne']
    · rw [G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj,
        G.signlessLapMatrix_apply_of_ne huv, adjMatrix_apply]
      simp [hadj]

/-- Unconditionally (even with isolated vertices), the degree square-root vector
`v ↦ √(deg_G(v))` satisfies `G.normSignlessLapMatrix *ᵥ (fun v ↦ √(deg_G(v))) = 2 • ...`. -/
theorem normSignlessLapMatrix_mulVec_sqrtDeg_eq_two_smul :
    G.normSignlessLapMatrix *ᵥ (fun v ↦ Real.sqrt (G.degree v)) =
      (2 : ℝ) • (fun v ↦ Real.sqrt (G.degree v)) := by
  let c : V → ℝ := fun v ↦ if G.degree v = 0 then 0 else 1
  have hinv : G.invSqrtDegMatrix *ᵥ (fun v ↦ Real.sqrt (G.degree v)) = c := by
    ext v; rw [invSqrtDegMatrix_mulVec_apply]; by_cases hv : G.degree v = 0 <;> simp [c, hv]
  have hq : ∀ v : V, (G.signlessLapMatrix ℝ *ᵥ c) v =
      if G.degree v = 0 then 0 else 2 * (G.degree v : ℝ) := by
    intro v; rw [signlessLapMatrix_mulVec_apply]
    by_cases hv : G.degree v = 0
    · simp [hv, Finset.card_eq_zero.mp (by rwa [G.card_neighborFinset_eq_degree])]
    · have hsum : ∑ u ∈ G.neighborFinset v, (c v + c u) = 2 * (G.degree v : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp [c, hv, (G.degree_pos_of_adj ((G.mem_neighborFinset v u).mp hu).symm).ne']
        norm_num
      simp only [hv, ↓reduceIte, hsum]
  rw [G.normSignlessLapMatrix_eq_invSqrtDegMatrix_mul_signlessLapMatrix_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv]
  ext v; rw [invSqrtDegMatrix_mulVec_apply, hq v, Pi.smul_apply, smul_eq_mul]
  by_cases hv : G.degree v = 0
  · simp [hv]
  · have hpos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = G.degree v :=
      Real.mul_self_sqrt hpos.le
    simp only [hv, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith

/-- Change-of-variables identity equating the normalized signless Laplacian quadratic form at
`D^{1/2} x` with the signless Laplacian quadratic form at `x`. -/
theorem dotProduct_normSignlessLapMatrix_mulVec_sqrtDeg (x : V → ℝ) :
    dotProduct (G.sqrtDegMatrix *ᵥ x) (G.normSignlessLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x)) =
      dotProduct x (G.signlessLapMatrix ℝ *ᵥ x) := by
  nth_rw 1 [← Matrix.vecMul_transpose G.sqrtDegMatrix]
  rw [G.isSymm_sqrtDegMatrix.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,
    G.sqrtDegMatrix_mul_normSignlessLapMatrix_mul_sqrtDegMatrix_eq_signlessLapMatrix]

end Factorization

/-! ### 3. Quadratic Forms, Spectral Enclosure `[0, 2]`, and Complement Identity -/

section QuadraticAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma sum_ite_adj_eq_two_nsmul_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (g : Sym2 V → M) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = 2 • ∑ e ∈ G.edgeFinset, g e := by
  classical
  have hpair : ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩) ?_ ?_ (fun _ _ ↦ rfl)
    · intro d₁ _ d₂ _ h; ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  rw [hpair, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge
      = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
        Finset.sum_congr rfl fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2
    _ = 2 • g e := by rw [Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]

/-- Edge-sum quadratic-form identity for `G.normSignlessLapMatrix`. -/
theorem dotProduct_normSignlessLapMatrix_mulVec_eq_sum_edgeFinset (y : V → ℝ) :
    dotProduct y (G.normSignlessLapMatrix *ᵥ y) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2,
          fun u v ↦ by ring⟩ e := by
  have hquad : dotProduct y (G.normSignlessLapMatrix *ᵥ y) =
      dotProduct (G.invSqrtDegMatrix *ᵥ y)
        (G.signlessLapMatrix ℝ *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
    rw [G.normSignlessLapMatrix_eq_invSqrtDegMatrix_mul_signlessLapMatrix_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show y ᵥ* G.invSqrtDegMatrix = G.invSqrtDegMatrix *ᵥ y by
        rw [← Matrix.vecMul_transpose, G.isSymm_invSqrtDegMatrix.eq]]
  rw [hquad, G.dotProduct_mulVec_signlessLapMatrix_self]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, invSqrtDegMatrix_mulVec_apply, div_eq_inv_mul]

/-- Half-sum quadratic-form identity for `G.normSignlessLapMatrix`. -/
theorem dotProduct_normSignlessLapMatrix_mulVec_eq_half_sum (y : V → ℝ) :
    dotProduct y (G.normSignlessLapMatrix *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  let g : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2,
      fun u v ↦ by ring⟩
  have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then
      (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2 else 0) =
      2 • ∑ e ∈ G.edgeFinset, g e := G.sum_ite_adj_eq_two_nsmul_sum_edgeFinset g
  rw [G.dotProduct_normSignlessLapMatrix_mulVec_eq_sum_edgeFinset y, hsum, nsmul_eq_mul,
    Nat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero]

/-- The normalized signless Laplacian matrix `G.normSignlessLapMatrix` is positive semidefinite. -/
theorem posSemidef_normSignlessLapMatrix : G.normSignlessLapMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    G.isHermitian_normSignlessLapMatrix fun y ↦ ?_
  rw [star_trivial, G.dotProduct_normSignlessLapMatrix_mulVec_eq_half_sum]; positivity

/-- The normalized signless Laplacian quadratic form vanishes at `y` if and only if
`y u / √(deg_G(u)) + y v / √(deg_G(v)) = 0` along every edge of `G`. -/
theorem dotProduct_normSignlessLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    dotProduct y (G.normSignlessLapMatrix *ᵥ y) = 0 ↔
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.degree u) = -(y v / Real.sqrt (G.degree v)) := by
  rw [G.dotProduct_normSignlessLapMatrix_mulVec_eq_half_sum]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg, add_eq_zero_iff_eq_neg]

/-- A vector `y` lies in the kernel of `G.normSignlessLapMatrix` if and only if
`y u / √(deg_G(u)) = -(y v / √(deg_G(v)))` along every edge of `G`. -/
theorem normSignlessLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    G.normSignlessLapMatrix *ᵥ y = 0 ↔
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.degree u) = -(y v / Real.sqrt (G.degree v)) := by
  rw [← G.posSemidef_normSignlessLapMatrix.toLinearMap₂'_zero_iff, star_trivial,
    Matrix.toLinearMap₂'_apply', G.dotProduct_normSignlessLapMatrix_mulVec_eq_zero_iff]

/-- Unconditional matrix-sum identity relating the normalized Laplacian and normalized signless
Laplacian: `ℒ(G) + Q̃(G) = diag(v ↦ if deg_G(v) = 0 then 0 else 2)`. -/
theorem normLapMatrix_add_normSignlessLapMatrix :
    G.normLapMatrix + G.normSignlessLapMatrix =
      Matrix.diagonal (fun v ↦ if G.degree v = 0 then (0 : ℝ) else 2) := by
  ext u v; rw [Matrix.add_apply]
  by_cases huv : u = v
  · subst huv
    simp only [normLapMatrix_apply_self, normSignlessLapMatrix_apply_self, Matrix.diagonal_apply_eq]
    by_cases hdeg : G.degree u = 0 <;> simp [hdeg]; norm_num
  · by_cases hadj : G.Adj u v
    · simp [normLapMatrix_apply_of_adj G hadj, normSignlessLapMatrix_apply_of_adj G hadj, huv]
    · simp [normLapMatrix_apply_of_ne_not_adj G huv hadj,
        normSignlessLapMatrix_apply_of_ne_not_adj G huv hadj, huv]

/-- When every vertex of `G` has positive degree, `Q̃(G) = 2 • I - ℒ(G)`. -/
theorem normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normSignlessLapMatrix = (2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix := by
  have hdiag : Matrix.diagonal (fun v : V ↦ if G.degree v = 0 then (0 : ℝ) else 2) =
      (2 : ℝ) • (1 : Matrix V V ℝ) := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [(hdeg u).ne']
    · simp [huv]
  exact eq_sub_of_add_eq' (hdiag ▸ G.normLapMatrix_add_normSignlessLapMatrix)

/-- Universal Rayleigh upper bound `yᵀ Q̃(G) y ≤ 2 yᵀ y` for the normalized signless Laplacian. -/
theorem dotProduct_normSignlessLapMatrix_mulVec_le_two_mul (y : V → ℝ) :
    dotProduct y (G.normSignlessLapMatrix *ᵥ y) ≤ 2 * dotProduct y y := by
  have hsum : dotProduct y (G.normLapMatrix *ᵥ y) + dotProduct y (G.normSignlessLapMatrix *ᵥ y) =
      ∑ v : V, (if G.degree v = 0 then (0 : ℝ) else 2) * (y v * y v) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, G.normLapMatrix_add_normSignlessLapMatrix]
    simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun v _ ↦ ?_; ring
  have hlap_nn : 0 ≤ dotProduct y (G.normLapMatrix *ᵥ y) := by
    simpa only [star_trivial] using G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg y
  have hdiag_le : ∑ v : V, (if G.degree v = 0 then (0 : ℝ) else 2) * (y v * y v) ≤
      2 * dotProduct y y := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg (y v))
    split_ifs <;> norm_num
  linarith

private lemma mem_range_eigenvaluesInc_iff_exists_mulVec {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (μ : ℝ) : μ ∈ Set.range hA.eigenvaluesInc ↔ ∃ y : V → ℝ, y ≠ 0 ∧ A *ᵥ y = μ • y := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⇑(hA.eigenvectorBasis (e i.rev)),
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero (e i.rev)), ?_⟩
    have hmul := hA.mulVec_eigenvectorBasis (e i.rev)
    rwa [hA.eigenvalues_apply_equivOfCardEq, ← Matrix.IsHermitian.eigenvaluesInc_def] at hmul
  · rintro ⟨y, hy0, heig⟩
    have hmem : μ ∈ spectrum ℝ A := by
      rw [← Matrix.spectrum_mulVecLin]
      exact (Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.mulVecLin_apply] using heig), hy0⟩
        ).mem_spectrum
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem; obtain ⟨v, hv⟩ := hmem
    exact ⟨(e.symm v).rev, by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
        ← hA.eigenvalues_apply_equivOfCardEq, e.apply_symm_apply, hv]⟩

/-- Every ascending eigenvalue of `G.normSignlessLapMatrix` is nonnegative. -/
theorem eigenvaluesInc_normSignlessLapMatrix_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.isHermitian_normSignlessLapMatrix.eigenvaluesInc i :=
  G.posSemidef_normSignlessLapMatrix.eigenvaluesInc_nonneg i

/-- Every ascending eigenvalue of `G.normSignlessLapMatrix` is at most `2`. -/
theorem eigenvaluesInc_normSignlessLapMatrix_le_two (i : Fin (Fintype.card V)) :
    G.isHermitian_normSignlessLapMatrix.eigenvaluesInc i ≤ 2 := by
  obtain ⟨y, hy0, heig⟩ :=
    (mem_range_eigenvaluesInc_iff_exists_mulVec G.isHermitian_normSignlessLapMatrix _).mp ⟨i, rfl⟩
  have hle := G.dotProduct_normSignlessLapMatrix_mulVec_le_two_mul y
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  have hy_pos : 0 < dotProduct y y := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy0
  exact le_of_mul_le_mul_right hle hy_pos

/-- Every decreasingly sorted eigenvalue of `G.normSignlessLapMatrix` is nonnegative. -/
theorem eigenvalues₀_normSignlessLapMatrix_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.isHermitian_normSignlessLapMatrix.eigenvalues₀ i :=
  G.posSemidef_normSignlessLapMatrix.eigenvalues₀_nonneg i

/-- Every decreasingly sorted eigenvalue of `G.normSignlessLapMatrix` is at most `2`. -/
theorem eigenvalues₀_normSignlessLapMatrix_le_two (i : Fin (Fintype.card V)) :
    G.isHermitian_normSignlessLapMatrix.eigenvalues₀ i ≤ 2 := by
  rw [← G.isHermitian_normSignlessLapMatrix.eigenvaluesInc_rev_eq_eigenvalues₀ i]
  exact G.eigenvaluesInc_normSignlessLapMatrix_le_two i.rev

/-- Every ascending eigenvalue of `G.normLapMatrix` is nonnegative. -/
theorem eigenvaluesInc_normLapMatrix_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.isHermitian_normLapMatrix.eigenvaluesInc i :=
  G.posSemidef_normLapMatrix.eigenvaluesInc_nonneg i

/-- Every ascending eigenvalue of `G.normLapMatrix` is at most `2`. -/
theorem eigenvaluesInc_normLapMatrix_le_two (i : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvaluesInc i ≤ 2 := by
  rw [Matrix.IsHermitian.eigenvaluesInc_def]; exact G.eigenvalues₀_normLapMatrix_le_two i.rev

private lemma eigenvaluesInc_two_smul_one_sub {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hB : ((2 : ℝ) • (1 : Matrix V V ℝ) - A).IsHermitian) (i : Fin (Fintype.card V)) :
    hB.eigenvaluesInc i = 2 - hA.eigenvaluesInc i.rev := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let μ : Fin (Fintype.card V) → ℝ := fun r ↦ 2 - hA.eigenvalues₀ r.rev
  have hanti : Antitone μ := fun _ _ hrs ↦
    sub_le_sub_left (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs)) 2
  have hw : ∀ r : Fin (Fintype.card V),
      Matrix.toEuclideanLin ((2 : ℝ) • (1 : Matrix V V ℝ) - A) (w r) = μ r • w r := fun r ↦ by
    have hAw : Matrix.toEuclideanLin A (w r) = hA.eigenvalues₀ r.rev • w r := by
      simp [w, Matrix.IsHermitian.eigenvalues₀]
    apply WithLp.ofLp_injective 2
    have hAw' : A *ᵥ (w r).ofLp = hA.eigenvalues₀ r.rev • (w r).ofLp := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hAw
    ext v; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hAw', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, μ]; ring
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace w.toBasis hanti hw
  have hrev := congrFun heq i.rev; change hB.eigenvalues₀ i.rev = μ i.rev at hrev
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, μ, Fin.rev_rev] using hrev

/-- When every vertex of `G` has positive degree, the ascending eigenvalues of
`G.normSignlessLapMatrix` and `G.normLapMatrix` satisfy `λᵢ(Q̃(G)) = 2 - λ_{n-1-i}(ℒ(G))`. -/
theorem eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev (hdeg : ∀ v : V, 0 < G.degree v)
    (i : Fin (Fintype.card V)) :
    G.isHermitian_normSignlessLapMatrix.eigenvaluesInc i =
      2 - G.isHermitian_normLapMatrix.eigenvaluesInc i.rev := by
  have heq := G.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg
  have hB : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix).IsHermitian :=
    heq ▸ G.isHermitian_normSignlessLapMatrix
  rw [Matrix.IsHermitian.eigenvaluesInc_congr heq G.isHermitian_normSignlessLapMatrix hB]
  exact eigenvaluesInc_two_smul_one_sub G.isHermitian_normLapMatrix hB i

end QuadraticAndSpectrum

/-! ### 4. Nullspace Dimension, Connectivity, and Extremal Eigenvalues -/

section NullspaceAndConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma count_zero_eigenvaluesInc_eq_finrank_ker {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Multiset.count 0 (Multiset.ofList (List.ofFn hA.eigenvaluesInc)) =
      Module.finrank ℝ (LinearMap.ker A.toLin') := by
  classical
  have hcount : Multiset.count 0 (Multiset.ofList (List.ofFn hA.eigenvaluesInc)) =
      #{i : Fin (Fintype.card V) | hA.eigenvaluesInc i = 0} := by
    rw [Multiset.coe_count, List.count_ofFn]
  have hnz : #{i : Fin (Fintype.card V) | hA.eigenvaluesInc i ≠ 0} =
      Module.finrank ℝ (LinearMap.range A.toLin') := by
    rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin,
      hA.rank_eq_card_non_zero_eigenvalues₀, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv Fin.revPerm fun i ↦ by
      simp [Matrix.IsHermitian.eigenvaluesInc_def])
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V)))) (fun i ↦ hA.eigenvaluesInc i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit; simp only [← ne_eq] at hsplit
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toLin'; rw [Module.finrank_pi] at hrn; omega

/-- Unconditionally (even when `G` has isolated vertices), the nullspace dimension of
`G.normLapMatrix` equals the number of connected components of `G`. -/
theorem finrank_ker_toLin'_normLapMatrix_eq_card_connectedComponent (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Module.finrank ℝ (LinearMap.ker G.normLapMatrix.toLin') =
      Fintype.card G.ConnectedComponent := by
  let s : V → ℝ := fun v ↦ if G.degree v = 0 then 1 else Real.sqrt (G.degree v)
  let sinv : V → ℝ := fun v ↦ if G.degree v = 0 then 1 else (Real.sqrt (G.degree v))⁻¹
  let S : Matrix V V ℝ := Matrix.diagonal s; let Sinv : Matrix V V ℝ := Matrix.diagonal sinv
  have hS_inv : S * Sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext v
    by_cases hv : G.degree v = 0 <;> simp [s, sinv, hv]
  have hinv_S : Sinv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [mul_comm, ← Matrix.diagonal_mul_diagonal] using hS_inv
  have hconjL : S * G.normLapMatrix * S = G.lapMatrix ℝ := by
    ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases huv : u = v
    · subst huv; simp only [normLapMatrix_apply_self, lapMatrix, Matrix.sub_apply, degMatrix,
        Matrix.diagonal_apply_eq, adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero]
      by_cases hdeg : G.degree u = 0
      · simp [s, hdeg]
      · simp only [s, hdeg, ↓reduceIte, mul_one]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    · by_cases hadj : G.Adj u v
      · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
        simp only [s, (G.degree_pos_of_adj hadj).ne', (G.degree_pos_of_adj hadj.symm).ne',
          ↓reduceIte, lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ huv,
          adjMatrix_apply, hadj, zero_sub]
        field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj))).ne',
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne']
      · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
        simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hadj]
  have hconjN : Sinv * G.lapMatrix ℝ * Sinv = G.normLapMatrix := by
    rw [← hconjL]; simp only [Matrix.mul_assoc]
    rw [hS_inv, Matrix.mul_one, ← Matrix.mul_assoc, hinv_S, Matrix.one_mul]
  let eKer : LinearMap.ker G.normLapMatrix.toLin' ≃ₗ[ℝ] LinearMap.ker (G.lapMatrix ℝ).toLin' :=
    { toFun := fun y ↦ ⟨Sinv *ᵥ y.val, by
        have hy : G.normLapMatrix *ᵥ y.val = 0 := by
          simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
            LinearMap.mem_ker.mp y.property
        rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← hconjL,
          Matrix.mulVec_mulVec, Matrix.mul_assoc (S * G.normLapMatrix) S Sinv, hS_inv,
          Matrix.mul_one, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]⟩
      invFun := fun x ↦ ⟨S *ᵥ x.val, by
        have hx : G.lapMatrix ℝ *ᵥ x.val = 0 := by
          simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
            LinearMap.mem_ker.mp x.property
        rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← hconjN,
          Matrix.mulVec_mulVec, Matrix.mul_assoc (Sinv * G.lapMatrix ℝ) Sinv S, hinv_S,
          Matrix.mul_one, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Matrix.mulVec_add Sinv y₁.val y₂.val)
      map_smul' := fun r y ↦ Subtype.ext (Matrix.mulVec_smul Sinv r y.val)
      left_inv := fun y ↦ Subtype.ext (by dsimp only; rw [Matrix.mulVec_mulVec, hS_inv, one_mulVec])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mulVec_mulVec, hinv_S, one_mulVec]) }
  rw [eKer.finrank_eq, Matrix.toLin'_apply',
    G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix]

/-- The multiplicity of `0` as an eigenvalue of `G.normLapMatrix` equals the number of connected
components of `G`. -/
theorem count_zero_eigenvaluesInc_normLapMatrix_eq_card_connectedComponent (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Multiset.count 0 (Multiset.ofList (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc)) =
      Fintype.card G.ConnectedComponent := by
  rw [count_zero_eigenvaluesInc_eq_finrank_ker,
    G.finrank_ker_toLin'_normLapMatrix_eq_card_connectedComponent]

/-- A finite simple graph `G` is connected if and only if `0` occurs with multiplicity `1` in the
eigenvalues of `G.normLapMatrix`. -/
theorem count_zero_eigenvaluesInc_normLapMatrix_eq_one_iff_connected (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset.count 0 (Multiset.ofList
      (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc)) = 1 ↔ G.Connected := by
  rw [G.count_zero_eigenvaluesInc_normLapMatrix_eq_card_connectedComponent,
    ← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff]

/-- On any nonempty finite vertex type, `0` is an eigenvalue of `G.normLapMatrix`. -/
theorem zero_mem_range_eigenvaluesInc_normLapMatrix [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (0 : ℝ) ∈ Set.range G.isHermitian_normLapMatrix.eigenvaluesInc := by
  have hpos : 0 < Multiset.count 0
      (Multiset.ofList (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc)) := by
    rw [G.count_zero_eigenvaluesInc_normLapMatrix_eq_card_connectedComponent]
    exact Fintype.card_pos
  have hmem := Multiset.count_pos.mp hpos; rwa [Multiset.mem_coe, List.mem_ofFn] at hmem

/-- On any nonempty finite vertex type, the smallest ascending eigenvalue of `G.normLapMatrix`
equals `0`. -/
theorem eigenvaluesInc_zero_normLapMatrix_eq_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.isHermitian_normLapMatrix.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  obtain ⟨i, hi⟩ := G.zero_mem_range_eigenvaluesInc_normLapMatrix
  exact le_antisymm (hi ▸ G.isHermitian_normLapMatrix.eigenvaluesInc_mono (Fin.zero_le i))
    (G.eigenvaluesInc_normLapMatrix_nonneg ⟨0, Fintype.card_pos⟩)

omit [Fintype V] [DecidableEq V] in
private lemma eq_zero_of_zero_eq_two_smul {y : V → ℝ} (heig : (0 : V → ℝ) = (2 : ℝ) • y) :
    y = 0 := by
  funext v; have hv := congrFun heig v
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hv; change y v = 0; linarith

/-- `2` is an eigenvalue of `G.normSignlessLapMatrix` if and only if `G ≠ ⊥`. -/
theorem two_mem_range_eigenvaluesInc_normSignlessLapMatrix_iff_ne_bot (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 : ℝ) ∈ Set.range G.isHermitian_normSignlessLapMatrix.eigenvaluesInc ↔ G ≠ ⊥ := by
  constructor
  · intro hmem hbot; subst hbot
    obtain ⟨y, hy0, heig⟩ := (mem_range_eigenvaluesInc_iff_exists_mulVec
      (⊥ : SimpleGraph V).isHermitian_normSignlessLapMatrix 2).mp hmem
    rw [normSignlessLapMatrix_bot, Matrix.zero_mulVec] at heig
    exact hy0 (eq_zero_of_zero_eq_two_smul heig)
  · intro hne
    have hex : ∃ v : V, 0 < G.degree v := by
      by_contra hnone; push Not at hnone; apply hne; ext u v; simp only [bot_adj, iff_false]
      intro huv; have := G.degree_pos_of_adj huv; have := hnone u; omega
    obtain ⟨v₀, hv₀⟩ := hex
    have hy0 : (fun v : V ↦ Real.sqrt (G.degree v)) ≠ 0 := fun h0 ↦ by
      have hv : Real.sqrt (G.degree v₀) = 0 := congrFun h0 v₀
      linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hv₀)]
    exact (mem_range_eigenvaluesInc_iff_exists_mulVec G.isHermitian_normSignlessLapMatrix 2).mpr
      ⟨_, hy0, G.normSignlessLapMatrix_mulVec_sqrtDeg_eq_two_smul⟩

/-- On a nonempty vertex type where every vertex has positive degree, `2` is an eigenvalue of
`G.normSignlessLapMatrix`. -/
theorem two_mem_range_eigenvaluesInc_normSignlessLapMatrix [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    (2 : ℝ) ∈ Set.range G.isHermitian_normSignlessLapMatrix.eigenvaluesInc := by
  refine G.two_mem_range_eigenvaluesInc_normSignlessLapMatrix_iff_ne_bot.mpr fun hbot ↦ ?_
  subst hbot; obtain ⟨v₀⟩ := ‹Nonempty V›; have hv₀ := hdeg v₀; simp at hv₀

/-- On a nonempty vertex type where every vertex has positive degree, the largest ascending
eigenvalue of `G.normSignlessLapMatrix` equals `2`. -/
theorem eigenvaluesInc_last_normSignlessLapMatrix_eq_two [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.isHermitian_normSignlessLapMatrix.eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 := by
  obtain ⟨i, hi⟩ := G.two_mem_range_eigenvaluesInc_normSignlessLapMatrix hdeg
  exact le_antisymm (G.eigenvaluesInc_normSignlessLapMatrix_le_two _)
    (hi ▸ G.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono (Nat.le_sub_one_of_lt i.isLt))

end NullspaceAndConnectivity

/-! ### 5. Bipartite Gauge Symmetry and Spectral Characterization -/

section BipartiteGauge

variable {V : Type*} [Fintype V] [DecidableEq V]

private def bipSign {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (v : V) : ℝ :=
  if c v = 0 then 1 else -1

omit [Fintype V] [DecidableEq V] in
private lemma bipSign_dichotomy {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (v : V) :
    bipSign c v = 1 ∨ bipSign c v = -1 := by dsimp [bipSign]; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
private lemma bipSign_mul_of_adj {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {u v : V}
    (hadj : G.Adj u v) : bipSign c u * bipSign c v = -1 := by
  have hne : c u ≠ c v := c.valid hadj; dsimp [bipSign]
  rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (by omega : c u = c v) hne

private lemma eigenvaluesInc_eq_of_charpoly_eq {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvaluesInc = hB.eigenvaluesInc := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have heig₀ := List.ofFn_inj.mp hlist
  funext i; simp only [Matrix.IsHermitian.eigenvaluesInc_def, heig₀]

/-- For any finite bipartite simple graph `G`, there exists a `±1` diagonal signature matrix
`Matrix.diagonal s` conjugating `G.normLapMatrix` to `G.normSignlessLapMatrix`. -/
theorem IsBipartite.exists_diagonal_mul_normLapMatrix_mul_eq_normSignlessLapMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ s : V → ℝ, (∀ v : V, s v = 1 ∨ s v = -1) ∧
      Matrix.diagonal s * G.normLapMatrix * Matrix.diagonal s = G.normSignlessLapMatrix := by
  obtain ⟨c⟩ := hG; refine ⟨bipSign c, bipSign_dichotomy c, ?_⟩
  ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv; simp only [normLapMatrix_apply_self, normSignlessLapMatrix_apply_self]
    rcases bipSign_dichotomy c u with h | h <;> by_cases hdeg : G.degree u = 0 <;> simp [h, hdeg]
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj hadj, G.normSignlessLapMatrix_apply_of_adj hadj,
        mul_right_comm, bipSign_mul_of_adj c hadj]; ring
    · simp [G.normLapMatrix_apply_of_ne_not_adj huv hadj,
        G.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj]

/-- For any finite bipartite simple graph `G`, `G.normSignlessLapMatrix` and `G.normLapMatrix`
have the same characteristic polynomial. -/
theorem IsBipartite.charpoly_normSignlessLapMatrix_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    G.normSignlessLapMatrix.charpoly = G.normLapMatrix.charpoly := by
  obtain ⟨s, hs, hconj⟩ := hG.exists_diagonal_mul_normLapMatrix_mul_eq_normSignlessLapMatrix
  let D : Matrix V V ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext v
    rcases hs v with hv | hv <;> simp [hv]
  rw [← hconj]; change (D * G.normLapMatrix * D).charpoly = G.normLapMatrix.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-- For any finite bipartite simple graph `G`, `G.normSignlessLapMatrix` and `G.normLapMatrix`
have identical ascending eigenvalue tuples. -/
theorem IsBipartite.eigenvaluesInc_normSignlessLapMatrix_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.isHermitian_normSignlessLapMatrix.eigenvaluesInc =
      G.isHermitian_normLapMatrix.eigenvaluesInc :=
  eigenvaluesInc_eq_of_charpoly_eq G.isHermitian_normSignlessLapMatrix G.isHermitian_normLapMatrix
    hG.charpoly_normSignlessLapMatrix_eq

/-- For a finite bipartite simple graph `G` with no isolated vertices, the ascending eigenvalues of
`G.normLapMatrix` are symmetric around `1`: `λᵢ(ℒ(G)) = 2 - λ_{n-1-i}(ℒ(G))`. -/
theorem IsBipartite.eigenvaluesInc_normLapMatrix_eq_two_sub_rev {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v)
    (i : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvaluesInc i =
      2 - G.isHermitian_normLapMatrix.eigenvaluesInc i.rev := by
  have h := G.eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev hdeg i
  rwa [hG.eigenvaluesInc_normSignlessLapMatrix_eq] at h

/-- For a finite bipartite simple graph `G` with no isolated vertices, the eigenvalues `2 - μ` and
`μ` occur with equal multiplicity in `G.normLapMatrix`. -/
theorem IsBipartite.count_eigenvaluesInc_normLapMatrix_two_sub {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    Multiset.count (2 - μ)
        (Multiset.ofList (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc)) =
      Multiset.count μ
        (Multiset.ofList (List.ofFn G.isHermitian_normLapMatrix.eigenvaluesInc)) := by
  classical
  rw [Multiset.coe_count, Multiset.coe_count, List.count_ofFn, List.count_ofFn]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hG.eigenvaluesInc_normLapMatrix_eq_two_sub_rev hdeg i] at hi; linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hG.eigenvaluesInc_normLapMatrix_eq_two_sub_rev hdeg j.rev, Fin.rev_rev, hj]

omit [DecidableEq V] in
private lemma Connected.forall_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hne⟩ := exists_ne v; obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩

/-- For a connected finite simple graph `G` on at least `2` vertices, `2` is an eigenvalue of
`G.normLapMatrix` if and only if `G` is bipartite. -/
theorem Connected.two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (2 : ℝ) ∈ Set.range G.isHermitian_normLapMatrix.eigenvaluesInc ↔ G.IsBipartite := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hG.forall_degree_pos hn v
  have : Nonempty V := hG.nonempty
  constructor
  · intro hmem
    obtain ⟨y, hy0, heig⟩ :=
      (mem_range_eigenvaluesInc_iff_exists_mulVec G.isHermitian_normLapMatrix 2).mp hmem
    have hq_mul : G.normSignlessLapMatrix *ᵥ y = 0 := by
      rw [G.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    have hedge := (G.normSignlessLapMatrix_mulVec_eq_zero_iff y).mp hq_mul
    let f : V → ℝ := fun v ↦ y v / Real.sqrt (G.degree v)
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    have hf0 : f u₀ ≠ 0 := div_ne_zero hu₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u₀))).ne'
    have hwalk : ∀ {a b : V} (p : G.Walk a b), f b = f a ∨ f b = -f a := by
      intro a b p; induction p with
      | nil => exact Or.inl rfl
      | @cons a x b hadj _ ih =>
          have hax : f x = -f a := by dsimp [f]; linarith [hedge a x hadj]
          rcases ih with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    have hfnz : ∀ v : V, f v ≠ 0 := fun v ↦ by
      obtain ⟨p⟩ := hG.preconnected u₀ v
      rcases hwalk p with hv | hv <;> [rwa [hv]; exact hv ▸ neg_ne_zero.mpr hf0]
    refine ⟨Coloring.mk (fun v ↦ if 0 < f v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv; have hfv : f u = -f v := hedge u v huv
    rcases lt_or_gt_of_ne (hfnz u) with hu_neg | hu_pos
    · simp [not_lt.mpr hu_neg.le, (by linarith : 0 < f v)]
    · simp [hu_pos, not_lt.mpr (by linarith : f v < 0).le]
  · intro hbip; rw [← hbip.eigenvaluesInc_normSignlessLapMatrix_eq]
    exact G.two_mem_range_eigenvaluesInc_normSignlessLapMatrix hdeg

/-- For a connected finite simple graph `G` on at least `2` vertices, the largest ascending
eigenvalue of `G.normLapMatrix` equals `2` if and only if `G` is bipartite. -/
theorem Connected.eigenvaluesInc_last_normLapMatrix_eq_two_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.isHermitian_normLapMatrix.eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 2 ↔ G.IsBipartite := by
  rw [← hG.two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite hn]
  refine ⟨fun hlast ↦ ⟨_, hlast⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hge : 2 ≤ G.isHermitian_normLapMatrix.eigenvaluesInc
      ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
    hi ▸ G.isHermitian_normLapMatrix.eigenvaluesInc_mono (Nat.le_sub_one_of_lt i.isLt)
  exact le_antisymm (G.eigenvaluesInc_normLapMatrix_le_two _) hge

/-- For any connected finite simple graph `G`, `0` is an eigenvalue of `G.normSignlessLapMatrix`
if and only if `G` is bipartite. -/
theorem Connected.zero_mem_range_eigenvaluesInc_normSignlessLapMatrix_iff_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (0 : ℝ) ∈ Set.range G.isHermitian_normSignlessLapMatrix.eigenvaluesInc ↔ G.IsBipartite := by
  have : Nonempty V := hG.nonempty
  by_cases hcard : Fintype.card V = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have hbot : G = ⊥ := Subsingleton.elim G ⊥; subst hbot
    refine ⟨fun _ ↦ IsBipartite.bot V, fun _ ↦ ⟨⟨0, Fintype.card_pos⟩, ?_⟩⟩
    have heig :=
      ((⊥ : SimpleGraph V).isHermitian_normSignlessLapMatrix.eigenvalues_eq_zero_iff).mpr
        normSignlessLapMatrix_bot
    rw [Matrix.IsHermitian.eigenvaluesInc_def,
      ← (⊥ : SimpleGraph V).isHermitian_normSignlessLapMatrix.eigenvalues_apply_equivOfCardEq]
    exact congrFun heig _
  · have hn : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
    have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hG.forall_degree_pos hn v
    rw [← hG.two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite hn]
    constructor
    · rintro ⟨i, hi⟩; refine ⟨i.rev, ?_⟩
      have heq := G.eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev hdeg i
      rw [hi] at heq; linarith
    · rintro ⟨i, hi⟩; refine ⟨i.rev, ?_⟩
      rw [G.eigenvaluesInc_normSignlessLapMatrix_eq_two_sub_rev hdeg i.rev, Fin.rev_rev, hi]
      norm_num

end BipartiteGauge

/-! ### 6. Graph Isomorphism Invariance -/

section Isomorphism

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_degree_eq (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v :=
  e.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩

/-- A graph isomorphism `e : G ≃g H` conjugates `G.normSignlessLapMatrix` to
`H.normSignlessLapMatrix` via `Matrix.reindex`. -/
theorem Iso.normSignlessLapMatrix_reindex (e : G ≃g H) :
    H.normSignlessLapMatrix = G.normSignlessLapMatrix.reindex e e := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := (e : V ≃ W).symm u; let v' : V := (e : V ≃ W).symm v
  have hu' : e u' = u := (e : V ≃ W).apply_symm_apply u
  have hv' : e v' = v := (e : V ≃ W).apply_symm_apply v
  change H.normSignlessLapMatrix u v = G.normSignlessLapMatrix u' v'
  by_cases huv : u = v
  · subst huv; rw [show u' = v' from rfl, H.normSignlessLapMatrix_apply_self,
      G.normSignlessLapMatrix_apply_self, ← hv', iso_degree_eq]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    by_cases hadj : H.Adj u v
    · have hadj' : G.Adj u' v' := by rwa [← hu', ← hv', e.map_rel_iff] at hadj
      rw [H.normSignlessLapMatrix_apply_of_adj hadj, G.normSignlessLapMatrix_apply_of_adj hadj',
        ← hu', ← hv', iso_degree_eq, iso_degree_eq]
    · have hadj' : ¬ G.Adj u' v' := fun h ↦ hadj (by rw [← hu', ← hv']; exact e.map_rel_iff.mpr h)
      rw [H.normSignlessLapMatrix_apply_of_ne_not_adj huv hadj,
        G.normSignlessLapMatrix_apply_of_ne_not_adj huv' hadj']

/-- Isomorphic finite simple graphs have equal normalized signless Laplacian characteristic
polynomials. -/
theorem Iso.charpoly_normSignlessLapMatrix_eq (e : G ≃g H) :
    G.normSignlessLapMatrix.charpoly = H.normSignlessLapMatrix.charpoly := by
  rw [e.normSignlessLapMatrix_reindex, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have identical decreasingly sorted normalized signless
Laplacian eigenvalues up to `finCongr`. -/
theorem Iso.eigenvalues₀_normSignlessLapMatrix_eq (e : G ≃g H) :
    H.isHermitian_normSignlessLapMatrix.eigenvalues₀ =
      G.isHermitian_normSignlessLapMatrix.eigenvalues₀ ∘
        finCongr (Fintype.card_congr e.toEquiv).symm := by
  have hlist : List.ofFn H.isHermitian_normSignlessLapMatrix.eigenvalues₀ =
      List.ofFn G.isHermitian_normSignlessLapMatrix.eigenvalues₀ := by
    rw [← H.isHermitian_normSignlessLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← G.isHermitian_normSignlessLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_normSignlessLapMatrix_eq]
  funext i; have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiV : i.val < Fintype.card V := (Fintype.card_congr e.toEquiv).symm ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiV, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg G.isHermitian_normSignlessLapMatrix.eigenvalues₀ (Fin.ext rfl))

/-- Isomorphic finite simple graphs have identical ascending normalized signless Laplacian
eigenvalues up to `finCongr`. -/
theorem Iso.eigenvaluesInc_normSignlessLapMatrix_eq (e : G ≃g H) :
    H.isHermitian_normSignlessLapMatrix.eigenvaluesInc =
      G.isHermitian_normSignlessLapMatrix.eigenvaluesInc ∘
        finCongr (Fintype.card_congr e.toEquiv).symm := by
  funext i
  have hrev : (finCongr (Fintype.card_congr e.toEquiv).symm i.rev : Fin (Fintype.card V)) =
      (finCongr (Fintype.card_congr e.toEquiv).symm i).rev := by
    ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_rev, Fintype.card_congr e.toEquiv]
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Function.comp_apply, hrev] using
    congrFun e.eigenvalues₀_normSignlessLapMatrix_eq i.rev

end Isomorphism

/-! ### 7. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- On `Fin 1`, the edgeless graph has zero normalized signless Laplacian under the Moore–Penrose
isolated-vertex convention. -/
theorem normSignlessLapMatrix_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).normSignlessLapMatrix = 0 := normSignlessLapMatrix_bot

/-- Sharpness of `2 ≤ Fintype.card V` in the bipartite spectral characterization: on `Fin 1`, the
edgeless graph is connected and bipartite, yet `2` is not an eigenvalue of `ℒ(K₁)`. -/
theorem not_two_mem_range_eigenvaluesInc_normLapMatrix_bot_fin_one :
    (2 : ℝ) ∉ Set.range (⊥ : SimpleGraph (Fin 1)).isHermitian_normLapMatrix.eigenvaluesInc := by
  intro hmem; obtain ⟨y, hy0, heig⟩ := (mem_range_eigenvaluesInc_iff_exists_mulVec
    (⊥ : SimpleGraph (Fin 1)).isHermitian_normLapMatrix 2).mp hmem
  rw [normLapMatrix_bot, Matrix.zero_mulVec] at heig; exact hy0 (eq_zero_of_zero_eq_two_smul heig)

/-- Sharpness of `G ≠ ⊥` / positive-degree hypotheses for eigenvalue `2`: on `Fin 1`, `2` is not
an eigenvalue of `(⊥ : SimpleGraph (Fin 1)).normSignlessLapMatrix`. -/
theorem not_two_mem_range_eigenvaluesInc_normSignlessLapMatrix_bot_fin_one :
    (2 : ℝ) ∉ Set.range
      (⊥ : SimpleGraph (Fin 1)).isHermitian_normSignlessLapMatrix.eigenvaluesInc := by
  rw [two_mem_range_eigenvaluesInc_normSignlessLapMatrix_iff_ne_bot]; exact not_not.mpr rfl

/-- The normalized signless Laplacian of `K₂ = (⊤ : SimpleGraph (Fin 2))` equals
`![![1, 1], ![1, 1]]`. -/
theorem normSignlessLapMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normSignlessLapMatrix = Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
  have hdeg : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree i = 1 :=
    fun i ↦ IsRegularOfDegree.top.degree_eq i
  ext i j; fin_cases i <;> fin_cases j <;> simp [hdeg]

/-- The degree square-root vector `![1, 1]` is an eigenvector of `Q̃(K₂)` with eigenvalue `2`. -/
theorem normSignlessLapMatrix_top_fin_two_mulVec_one :
    (⊤ : SimpleGraph (Fin 2)).normSignlessLapMatrix *ᵥ ![(1 : ℝ), 1] =
      (2 : ℝ) • ![(1 : ℝ), 1] := by
  rw [normSignlessLapMatrix_top_fin_two]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The alternating vector `![1, -1]` is an eigenvector of `Q̃(K₂)` with eigenvalue `0`. -/
theorem normSignlessLapMatrix_top_fin_two_mulVec_alt :
    (⊤ : SimpleGraph (Fin 2)).normSignlessLapMatrix *ᵥ ![(1 : ℝ), -1] = 0 := by
  rw [normSignlessLapMatrix_top_fin_two]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma isBipartite_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
  ⟨Coloring.mk id fun h ↦ h⟩

/-- The smallest ascending normalized signless Laplacian eigenvalue of `K₂` attains `0`. -/
theorem eigenvaluesInc_normSignlessLapMatrix_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normSignlessLapMatrix.eigenvaluesInc 0 = 0 := by
  rw [isBipartite_top_fin_two.eigenvaluesInc_normSignlessLapMatrix_eq,
    Matrix.IsHermitian.eigenvaluesInc_def]; exact eigenvalues₀_normLapMatrix_top_fin_two_one

/-- The largest ascending normalized signless Laplacian eigenvalue of `K₂` attains `2`. -/
theorem eigenvaluesInc_normSignlessLapMatrix_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normSignlessLapMatrix.eigenvaluesInc 1 = 2 := by
  rw [isBipartite_top_fin_two.eigenvaluesInc_normSignlessLapMatrix_eq,
    Matrix.IsHermitian.eigenvaluesInc_def]; exact eigenvalues₀_normLapMatrix_top_fin_two_zero

/-- Positive `[Nontrivial]` bipartite witness: `K₂ = (⊤ : SimpleGraph (Fin 2))` has `2` in the
spectrum of `ℒ(K₂)`. -/
theorem two_mem_range_eigenvaluesInc_normLapMatrix_top_fin_two :
    (2 : ℝ) ∈ Set.range (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvaluesInc :=
  ((connected_top (V := Fin 2)).two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite
    (by decide)).mpr isBipartite_top_fin_two

/-- On the nontrivial vertex type `Fin 2`, `K₂` has a nonzero normalized signless Laplacian. -/
theorem normSignlessLapMatrix_top_fin_two_ne_zero :
    (⊤ : SimpleGraph (Fin 2)).normSignlessLapMatrix ≠ 0 := by
  intro h; have h00 := congrFun (congrFun h 0) 0; rw [normSignlessLapMatrix_top_fin_two] at h00
  simp at h00

/-- Disconnected `[Nontrivial]` witness: on `Fin 2`, the edgeless graph `⊥` has two connected
components and `0` occurs with multiplicity `2` in `ℒ(⊥)`. -/
theorem count_zero_eigenvaluesInc_normLapMatrix_bot_fin_two :
    Multiset.count 0 (Multiset.ofList
      (List.ofFn (⊥ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvaluesInc)) = 2 := by
  rw [count_zero_eigenvaluesInc_normLapMatrix_eq_card_connectedComponent]
  have hle : Fintype.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≤ 2 := by
    simpa [Fintype.card_fin] using
      Fintype.card_le_of_surjective (⊥ : SimpleGraph (Fin 2)).connectedComponentMk Quot.exists_rep
  have hinj : Function.Injective (⊥ : SimpleGraph (Fin 2)).connectedComponentMk := fun i j h ↦ by
    obtain ⟨w⟩ := ConnectedComponent.exact h
    cases w with | nil => rfl | cons hadj _ => exact False.elim hadj
  have hge : 2 ≤ Fintype.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

/-- `[Nontrivial]` connected non-bipartite witness: `2` is not an eigenvalue of `ℒ(K₃)`. -/
theorem not_two_mem_range_eigenvaluesInc_normLapMatrix_top_fin_three :
    (2 : ℝ) ∉ Set.range (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvaluesInc := by
  rw [(connected_top (V := Fin 3)).two_mem_range_eigenvaluesInc_normLapMatrix_iff_isBipartite
    (by decide)]; exact not_isBipartite_top_fin_three

/-- `[Nontrivial]` connected non-bipartite witness: `0` is not an eigenvalue of `Q̃(K₃)`. -/
theorem not_zero_mem_range_eigenvaluesInc_normSignlessLapMatrix_top_fin_three :
    (0 : ℝ) ∉ Set.range
      (⊤ : SimpleGraph (Fin 3)).isHermitian_normSignlessLapMatrix.eigenvaluesInc := by
  rw [(connected_top
    (V := Fin 3)).zero_mem_range_eigenvaluesInc_normSignlessLapMatrix_iff_isBipartite]
  exact not_isBipartite_top_fin_three

/-- Non-bipartite separation witness for gauge symmetry: `Q̃(K₃)` and `ℒ(K₃)` do not have the
same characteristic polynomial. -/
theorem charpoly_normSignlessLapMatrix_ne_normLapMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).normSignlessLapMatrix.charpoly ≠
      (⊤ : SimpleGraph (Fin 3)).normLapMatrix.charpoly := by
  intro hchar
  have h0_mem : (0 : ℝ) ∈ Set.range
      (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix.eigenvaluesInc :=
    zero_mem_range_eigenvaluesInc_normLapMatrix _
  have heigInc := eigenvaluesInc_eq_of_charpoly_eq
    (⊤ : SimpleGraph (Fin 3)).isHermitian_normSignlessLapMatrix
    (⊤ : SimpleGraph (Fin 3)).isHermitian_normLapMatrix hchar
  rw [← heigInc] at h0_mem
  exact not_zero_mem_range_eigenvaluesInc_normSignlessLapMatrix_top_fin_three h0_mem

end Witnesses

end SimpleGraph
