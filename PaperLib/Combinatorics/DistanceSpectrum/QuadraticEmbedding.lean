/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# QEC Lagrange Multiplier Spectrum, Compressed Distance Operator, and Canonical Benchmarks

Building on `PaperLib.Combinatorics.DistanceSpectrum.EuclideanEmbedding`, this module develops
the Lagrange multiplier stationary equations for `SimpleGraph.qec`, the zero-sum hyperplane
`SimpleGraph.qecZeroSumSubspace`, the zero-sum orthogonal projection `SimpleGraph.qecZeroSumProj`,
and the symmetric compressed distance operator `SimpleGraph.qecCompressedOp` (`P_W D(G)|_W`),
establishing that the Lagrange multiplier spectrum `SimpleGraph.qecLagrangeSpectrum` coincides with
the eigenvalue set of `SimpleGraph.qecCompressedOp` and has greatest element `G.qec` whenever
`Nontrivial V`. We conclude with exact evaluations and QE / non-QE witnesses on complete graphs,
small path graphs (`P₂`, `P₃`, `P₄`), and complete bipartite graphs (`K₂,₂` and `K₂,₃`).

## Main declarations

- **Lagrange stationary triples & multiplier spectrum (`SimpleGraph`)**: `IsQECLagrangeSolution`,
  `isQECLagrangeSolution_def`, `isQECLagrangeSolution_iff`, `isQECLagrangeSolution_iff_mulVec`,
  `qecLagrangeSpectrum`, `qecLagrangeSpectrum_def`, `mem_qecLagrangeSpectrum_iff`,
  `IsQECLagrangeSolution.mem_qecSphere`, `IsQECLagrangeSolution.lam_eq`.
- **Zero-sum hyperplane, projection & compressed distance operator (`SimpleGraph`)**:
  `qecZeroSumSubspace`, `qecZeroSumSubspace_def`, `mem_qecZeroSumSubspace_iff`,
  `finrank_qecZeroSumSubspace`, `qecZeroSumProj`, `qecZeroSumProj_def`,
  `coe_qecZeroSumProj_apply`, `qecZeroSumProj_coe_self`, `qecZeroSumProj_ones`,
  `inner_qecZeroSumProj_left`, `qecCompressedOp`, `qecCompressedOp_def`, `qecCompressedOp_apply`,
  `inner_qecCompressedOp_apply`, `isSymmetric_qecCompressedOp`.
- **Spectral identification & maximum theorems (`SimpleGraph`)**:
  `mem_qecLagrangeSpectrum_iff_exists_unit_eigenvector`,
  `mem_qecLagrangeSpectrum_iff_hasEigenvalue`, `qecLagrangeSpectrum_eq_setOf_hasEigenvalue`,
  `nonempty_qecLagrangeSpectrum`, `finite_qecLagrangeSpectrum`, `isGreatest_qecLagrangeSpectrum`,
  `qec_eq_sSup_qecLagrangeSpectrum`, `isGreatest_qecLagrangeSpectrum_inter_Ici`,
  `qec_eq_sSup_qecLagrangeSpectrum_inter_Ici`.
- **Canonical benchmarks & witnesses (`SimpleGraph`)**: `qec_completeGraph`,
  `isOfQEClass_completeGraph`, `qec_pathGraph_two`, `qec_pathGraph_three`, `qec_pathGraph_four`,
  `qec_completeBipartiteGraph_two_two`, `isOfQEClass_completeBipartiteGraph_two_two`,
  `two_div_five_le_qec_completeBipartiteGraph_two_three`,
  `qec_completeBipartiteGraph_two_three_pos`, `not_isOfQEClass_completeBipartiteGraph_two_three`.

## References

* Ferdi, Edy Tri Baskoro, Nobuaki Obata, Aditya Purwa Santika, *Quadratic Embedding Constants of
  Corona Graphs*, arXiv:2512.17258 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SimpleGraph

/-! ### 1. Lagrange Multiplier Stationary Equations and Compressed Distance Operator -/

section LagrangeSpectrum

/-- A triple `(f, lam, mu)` is a *Lagrange stationary solution* for `G.qec` if
`(G.distanceMatrix ℝ - lam • 1) *ᵥ f = (mu / 2) • 1`, `∑ v, f v = 0`, and `∑ v, f v ^ 2 = 1`. -/
def IsQECLagrangeSolution {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ)
    (lam mu : ℝ) : Prop := by
  classical
  exact (G.distanceMatrix ℝ - lam • 1) *ᵥ f = (mu / 2) • 1 ∧ ∑ v, f v = 0 ∧ ∑ v, f v ^ 2 = 1

theorem isQECLagrangeSolution_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : V → ℝ) (lam mu : ℝ) :
    G.IsQECLagrangeSolution f lam mu =
      ((G.distanceMatrix ℝ - lam • 1) *ᵥ f = (mu / 2) • 1 ∧ ∑ v, f v = 0 ∧ ∑ v, f v ^ 2 = 1) := by
  unfold IsQECLagrangeSolution; convert rfl

@[simp, grind =]
theorem isQECLagrangeSolution_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ} {lam mu : ℝ} :
    G.IsQECLagrangeSolution f lam mu ↔
      (G.distanceMatrix ℝ - lam • 1) *ᵥ f = (mu / 2) • 1 ∧ ∑ v, f v = 0 ∧ ∑ v, f v ^ 2 = 1 := by
  rw [isQECLagrangeSolution_def]

/-- Matrix-free characterization of `SimpleGraph.IsQECLagrangeSolution` without `[DecidableEq V]`.
-/
theorem isQECLagrangeSolution_iff_mulVec {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℝ}
    {lam mu : ℝ} :
    G.IsQECLagrangeSolution f lam mu ↔
      G.distanceMatrix ℝ *ᵥ f - lam • f = (mu / 2) • 1 ∧ ∑ v, f v = 0 ∧ ∑ v, f v ^ 2 = 1 := by
  classical
  rw [isQECLagrangeSolution_iff, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The *Lagrange multiplier spectrum* of `G.qec`, consisting of all `lam : ℝ` that occur in some
Lagrange stationary solution `(f, lam, mu)` of `G`. -/
def qecLagrangeSpectrum {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  {lam : ℝ | ∃ (f : V → ℝ) (mu : ℝ), G.IsQECLagrangeSolution f lam mu}

theorem qecLagrangeSpectrum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.qecLagrangeSpectrum =
      {lam : ℝ | ∃ (f : V → ℝ) (mu : ℝ), G.IsQECLagrangeSolution f lam mu} := rfl

@[simp, grind =]
theorem mem_qecLagrangeSpectrum_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {lam : ℝ} :
    lam ∈ G.qecLagrangeSpectrum ↔ ∃ (f : V → ℝ) (mu : ℝ), G.IsQECLagrangeSolution f lam mu :=
  Iff.rfl

/-- Every QEC Lagrange stationary vector `f` belongs to `qecSphere V`. -/
theorem IsQECLagrangeSolution.mem_qecSphere {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V → ℝ} {lam mu : ℝ} (h : G.IsQECLagrangeSolution f lam mu) : f ∈ qecSphere V := by
  obtain ⟨-, h0, h1⟩ := isQECLagrangeSolution_iff_mulVec.mp h
  exact mem_qecSphere_iff.mpr ⟨h1, h0⟩

/-- In any QEC Lagrange stationary solution `(f, lam, mu)`, the multiplier `lam` equals the
Rayleigh value `dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)`. -/
theorem IsQECLagrangeSolution.lam_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℝ}
    {lam mu : ℝ} (h : G.IsQECLagrangeSolution f lam mu) :
    lam = dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) := by
  obtain ⟨heq, h0, h1⟩ := isQECLagrangeSolution_iff_mulVec.mp h
  have hdot := congrArg (dotProduct f) heq
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hff : dotProduct f f = 1 := by simpa only [dotProduct, sq] using h1
  have hf1 : dotProduct f 1 = 0 := by simpa only [dotProduct, Pi.one_apply, mul_one] using h0
  rw [hff, hf1, mul_one, mul_zero] at hdot; linarith

section ZeroSumSubspace

/-- The zero-sum hyperplane `(ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ` in `EuclideanSpace ℝ V` on a
finite vertex type `V`. -/
noncomputable def qecZeroSumSubspace (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ

theorem qecZeroSumSubspace_def (V : Type*) [Fintype V] :
    qecZeroSumSubspace V = (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ := rfl

@[simp, grind =]
theorem mem_qecZeroSumSubspace_iff {V : Type*} [Fintype V] {x : EuclideanSpace ℝ V} :
    x ∈ qecZeroSumSubspace V ↔ ∑ v : V, x.ofLp v = 0 := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hones : ⟪ones, x⟫ = ∑ v : V, x.ofLp v := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun v _ ↦ by simp [ones]
  rw [qecZeroSumSubspace_def]
  refine ⟨fun hx ↦ hones ▸ hx ones (Submodule.mem_span_singleton_self ones), fun hsum y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [real_inner_smul_left, hones, hsum, mul_zero]

/-- On any nonempty finite vertex type `V`, the zero-sum hyperplane `qecZeroSumSubspace V` has
dimension `Fintype.card V - 1`. -/
@[simp]
theorem finrank_qecZeroSumSubspace {V : Type*} [Fintype V] [Nonempty V] :
    Module.finrank ℝ (qecZeroSumSubspace V) = Fintype.card V - 1 := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp h0) v₀)
  have hadd := (ℝ ∙ ones).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace] at hadd
  change 1 + Module.finrank ℝ (qecZeroSumSubspace V) = Fintype.card V at hadd
  omega

private lemma norm_sq_qecZeroSumSubspace {V : Type*} [Fintype V] (x : qecZeroSumSubspace V) :
    ‖x‖ ^ 2 = ∑ v : V, (x : EuclideanSpace ℝ V).ofLp v ^ 2 := by
  change ‖(x : EuclideanSpace ℝ V)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [sq]

/-- Orthogonal projection from `EuclideanSpace ℝ V` onto the zero-sum hyperplane
`qecZeroSumSubspace V`, sending `z` to
`z - ((∑ v, z.ofLp v) / Fintype.card V) • WithLp.toLp 2 1`. -/
noncomputable def qecZeroSumProj (V : Type*) [Fintype V] :
    EuclideanSpace ℝ V →ₗ[ℝ] qecZeroSumSubspace V where
  toFun z :=
    ⟨z - ((∑ v : V, z.ofLp v) / (Fintype.card V : ℝ)) • WithLp.toLp 2 (1 : V → ℝ), by
      rw [mem_qecZeroSumSubspace_iff]
      rcases isEmpty_or_nonempty V with _ | _
      · simp
      · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hn, sub_self]⟩
  map_add' x y := by
    ext v
    simp only [Submodule.coe_add, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib]; ring
  map_smul' c x := by
    ext v
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.mul_sum]; ring

theorem qecZeroSumProj_def (V : Type*) [Fintype V] (z : EuclideanSpace ℝ V) :
    (qecZeroSumProj V z : EuclideanSpace ℝ V) =
      z - ((∑ v : V, z.ofLp v) / (Fintype.card V : ℝ)) • WithLp.toLp 2 (1 : V → ℝ) := rfl

@[simp, grind =]
theorem coe_qecZeroSumProj_apply {V : Type*} [Fintype V] (z : EuclideanSpace ℝ V) :
    (qecZeroSumProj V z : EuclideanSpace ℝ V) =
      z - ((∑ v : V, z.ofLp v) / (Fintype.card V : ℝ)) • WithLp.toLp 2 (1 : V → ℝ) := rfl

@[simp, grind =]
theorem qecZeroSumProj_coe_self {V : Type*} [Fintype V] (x : qecZeroSumSubspace V) :
    qecZeroSumProj V (x : EuclideanSpace ℝ V) = x := by
  ext v; simp [mem_qecZeroSumSubspace_iff.mp x.property]

@[simp, grind =]
theorem qecZeroSumProj_ones {V : Type*} [Fintype V] :
    qecZeroSumProj V (WithLp.toLp 2 (1 : V → ℝ)) = 0 := by
  rcases isEmpty_or_nonempty V with _ | _
  · ext v; exact isEmptyElim v
  · ext v; simp

/-- For every `z : EuclideanSpace ℝ V` and `y : qecZeroSumSubspace V`, the inner product
`⟪qecZeroSumProj V z, y⟫` in `qecZeroSumSubspace V` equals the ambient inner product
`⟪z, (y : EuclideanSpace ℝ V)⟫`. -/
theorem inner_qecZeroSumProj_left {V : Type*} [Fintype V] (z : EuclideanSpace ℝ V)
    (y : qecZeroSumSubspace V) :
    ⟪qecZeroSumProj V z, y⟫ = ⟪z, (y : EuclideanSpace ℝ V)⟫ := by
  change ⟪(qecZeroSumProj V z : EuclideanSpace ℝ V), (y : EuclideanSpace ℝ V)⟫ = _
  rw [coe_qecZeroSumProj_apply, inner_sub_left, real_inner_smul_left]
  have hy0 : ⟪WithLp.toLp 2 (1 : V → ℝ), (y : EuclideanSpace ℝ V)⟫ = 0 := by
    rw [PiLp.inner_apply]; simpa using mem_qecZeroSumSubspace_iff.mp y.property
  rw [hy0, mul_zero, sub_zero]

/-- The compressed distance operator `P_W ∘ D(G)|_W` on the zero-sum hyperplane
`W = qecZeroSumSubspace V` of a finite simple graph `G`. -/
noncomputable def qecCompressedOp {V : Type*} [Fintype V] (G : SimpleGraph V) :
    qecZeroSumSubspace V →ₗ[ℝ] qecZeroSumSubspace V := by
  classical
  exact (qecZeroSumProj V).comp
    ((Matrix.toEuclideanLin (G.distanceMatrix ℝ)).comp (qecZeroSumSubspace V).subtype)

theorem qecCompressedOp_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.qecCompressedOp =
      (qecZeroSumProj V).comp
        ((Matrix.toEuclideanLin (G.distanceMatrix ℝ)).comp (qecZeroSumSubspace V).subtype) := by
  unfold qecCompressedOp
  ext x v
  simp [Matrix.toLpLin_apply]

theorem qecCompressedOp_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : qecZeroSumSubspace V) :
    G.qecCompressedOp x =
      qecZeroSumProj V
        (WithLp.toLp 2 ((G.distanceMatrix ℝ) *ᵥ (x : EuclideanSpace ℝ V).ofLp)) := by
  classical
  rw [qecCompressedOp_def, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  rfl

/-- On `qecZeroSumSubspace V`, the bilinear form `⟪G.qecCompressedOp x, y⟫` coincides with the
distance quadratic pairing `dotProduct x.1.ofLp ((G.distanceMatrix ℝ) *ᵥ y.1.ofLp)`. -/
theorem inner_qecCompressedOp_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x y : qecZeroSumSubspace V) :
    ⟪G.qecCompressedOp x, y⟫ =
      dotProduct (x : EuclideanSpace ℝ V).ofLp
        ((G.distanceMatrix ℝ) *ᵥ (y : EuclideanSpace ℝ V).ofLp) := by
  classical
  have hA_symm : (Matrix.toEuclideanLin (G.distanceMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  rw [qecCompressedOp_def, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    inner_qecZeroSumProj_left, hA_symm x.val y.val, PiLp.inner_apply, Matrix.toLpLin_apply,
    dotProduct]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- For any finite simple graph `G`, the compressed distance operator `G.qecCompressedOp` is
symmetric on `qecZeroSumSubspace V`. -/
theorem isSymmetric_qecCompressedOp {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.qecCompressedOp.IsSymmetric := by
  classical
  have hA_symm : (Matrix.toEuclideanLin (G.distanceMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  intro x y
  rw [qecCompressedOp_def]
  calc
    ⟪qecZeroSumProj V (Matrix.toEuclideanLin (G.distanceMatrix ℝ) x.val), y⟫ =
        ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) x.val, y.val⟫ := inner_qecZeroSumProj_left _ _
    _ = ⟪x.val, Matrix.toEuclideanLin (G.distanceMatrix ℝ) y.val⟫ := hA_symm x.val y.val
    _ = ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) y.val, x.val⟫ := real_inner_comm _ _
    _ = ⟪qecZeroSumProj V (Matrix.toEuclideanLin (G.distanceMatrix ℝ) y.val), x⟫ :=
        (inner_qecZeroSumProj_left _ _).symm
    _ = ⟪x, qecZeroSumProj V (Matrix.toEuclideanLin (G.distanceMatrix ℝ) y.val)⟫ :=
        real_inner_comm _ _

/-- For any finite simple graph `G`, `lam` belongs to `G.qecLagrangeSpectrum` if and only if
`G.qecCompressedOp` admits a unit eigenvector in `qecZeroSumSubspace V` with eigenvalue `lam`. -/
theorem mem_qecLagrangeSpectrum_iff_exists_unit_eigenvector {V : Type*} [Fintype V]
    {G : SimpleGraph V} {lam : ℝ} :
    lam ∈ G.qecLagrangeSpectrum ↔
      ∃ x : qecZeroSumSubspace V, ‖x‖ = 1 ∧ G.qecCompressedOp x = lam • x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, mu, hsol⟩
    obtain ⟨hmul, h0, h1⟩ := isQECLagrangeSolution_iff_mulVec.mp hsol
    let x : qecZeroSumSubspace V := ⟨WithLp.toLp 2 f, mem_qecZeroSumSubspace_iff.mpr h0⟩
    have hx_norm : ‖x‖ = 1 := by
      have hsq := (norm_sq_qecZeroSumSubspace x).trans h1; nlinarith [norm_nonneg x]
    have hDx : WithLp.toLp 2 ((G.distanceMatrix ℝ) *ᵥ f) - lam • (x : EuclideanSpace ℝ V) =
        (mu / 2) • WithLp.toLp 2 (1 : V → ℝ) := by
      ext v; simpa [x] using congrFun hmul v
    have hp := congrArg (qecZeroSumProj V) hDx
    rw [map_sub, map_smul, map_smul, qecZeroSumProj_coe_self x, qecZeroSumProj_ones, smul_zero,
      sub_eq_zero, ← G.qecCompressedOp_apply x] at hp
    exact ⟨x, hx_norm, hp⟩
  · rintro ⟨x, hx_norm, hTx⟩
    let f : V → ℝ := (x : EuclideanSpace ℝ V).ofLp
    have hf1 : ∑ v : V, f v ^ 2 = 1 := by
      have hsq := norm_sq_qecZeroSumSubspace x; rw [hx_norm, one_pow] at hsq; exact hsq.symm
    let c : ℝ := (∑ v : V, ((G.distanceMatrix ℝ) *ᵥ f) v) / (Fintype.card V : ℝ)
    refine ⟨f, 2 * c, isQECLagrangeSolution_iff_mulVec.mpr
      ⟨?_, mem_qecZeroSumSubspace_iff.mp x.property, hf1⟩⟩
    ext v
    have hcoe := congrArg (fun w : qecZeroSumSubspace V ↦ (w : EuclideanSpace ℝ V).ofLp v) hTx
    rw [qecCompressedOp_apply, coe_qecZeroSumProj_apply] at hcoe
    simp only [Submodule.coe_smul_of_tower, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hcoe
    dsimp only [f, c] at hcoe ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith

/-- For any finite simple graph `G`, `lam` belongs to `G.qecLagrangeSpectrum` if and only if `lam`
is an eigenvalue of the compressed distance operator `G.qecCompressedOp`. -/
theorem mem_qecLagrangeSpectrum_iff_hasEigenvalue {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : ℝ} :
    lam ∈ G.qecLagrangeSpectrum ↔ Module.End.HasEigenvalue G.qecCompressedOp lam := by
  rw [mem_qecLagrangeSpectrum_iff_exists_unit_eigenvector]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx_norm, hTx⟩
    have hx_ne : x ≠ 0 := by rintro rfl; simp at hx_norm
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hTx, hx_ne⟩
  · obtain ⟨y, hy⟩ := h.exists_hasEigenvector
    have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy.2
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ hy_norm]
    · rw [map_smul, hy.apply_eq_smul, smul_comm]

/-- For any finite simple graph `G`, the Lagrange multiplier spectrum `G.qecLagrangeSpectrum`
equals the eigenvalue set `{lam : ℝ | Module.End.HasEigenvalue G.qecCompressedOp lam}` of the
compressed distance operator `G.qecCompressedOp`. -/
theorem qecLagrangeSpectrum_eq_setOf_hasEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.qecLagrangeSpectrum = {lam : ℝ | Module.End.HasEigenvalue G.qecCompressedOp lam} :=
  Set.ext fun _ ↦ G.mem_qecLagrangeSpectrum_iff_hasEigenvalue

section NontrivialLagrange
variable {V : Type*} [Fintype V] [Nontrivial V]

private lemma exists_orthonormal_eigenbasis_qecLagrangeSpectrum (G : SimpleGraph V) :
    ∃ (d : ℕ) (_ : Nonempty (Fin d)) (ev : Fin d → ℝ),
      G.qecLagrangeSpectrum = Set.range ev ∧
        G.qec = Finset.univ.sup' Finset.univ_nonempty ev := by
  let W := qecZeroSumSubspace V
  let d : ℕ := Module.finrank ℝ W
  have hd_pos : 0 < d := by
    dsimp only [d, W]
    rw [finrank_qecZeroSumSubspace]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hFin : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  have hT_symm := G.isSymmetric_qecCompressedOp
  let b : OrthonormalBasis (Fin d) ℝ W := hT_symm.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hT_symm.eigenvalues rfl
  have hrange : G.qecLagrangeSpectrum = Set.range ev := by
    ext lam
    rw [mem_qecLagrangeSpectrum_iff_exists_unit_eigenvector, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨b i, b.orthonormal.1 i, hi ▸ hT_symm.apply_eigenvectorBasis rfl i⟩⟩
    rintro ⟨x, hx_norm, hTx⟩
    have hne : b.repr x ≠ 0 := fun h0 ↦ by
      have hn := b.repr.norm_map x; rw [h0, norm_zero, hx_norm] at hn; exact zero_ne_one hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, b.repr x i ≠ 0 := by by_contra! hall; exact hne (PiLp.ext hall)
    have hrep := hT_symm.eigenvectorBasis_apply_self_apply rfl x i
    rw [hTx, map_smul, PiLp.smul_apply, smul_eq_mul] at hrep
    exact ⟨i, mul_right_cancel₀ hi hrep.symm⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty ev
  have hqec_eq : G.qec = M := by
    refine le_antisymm (qec_le_iff.mpr fun f hf ↦ ?_) ?_
    · obtain ⟨hf1, hf2⟩ := mem_qecSphere_iff.mp hf
      let x : W := ⟨WithLp.toLp 2 f, mem_qecZeroSumSubspace_iff.mpr hf2⟩
      have hx_norm : ‖x‖ ^ 2 = 1 := (norm_sq_qecZeroSumSubspace x).trans hf1
      rw [show dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) = ⟪G.qecCompressedOp x, x⟫ from
          (G.inner_qecCompressedOp_apply x x).symm,
        ← b.repr.inner_map_map (G.qecCompressedOp x) x, PiLp.inner_apply]
      have hsum_eq : ∑ i : Fin d, ⟪(b.repr (G.qecCompressedOp x)).ofLp i, (b.repr x).ofLp i⟫ =
          ∑ i : Fin d, ev i * (b.repr x i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hrep : (b.repr (G.qecCompressedOp x)).ofLp i = ev i * (b.repr x).ofLp i :=
            hT_symm.eigenvectorBasis_apply_self_apply rfl x i
          rw [hrep, RCLike.inner_apply, conj_trivial]; ring
      have hnorm_repr : ∑ i : Fin d, (b.repr x i) ^ 2 = 1 := by
        have h1 : ‖b.repr x‖ ^ 2 = 1 := by rw [b.repr.norm_map, hx_norm]
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1; simpa [sq] using h1
      calc
        ∑ i : Fin d, ⟪(b.repr (G.qecCompressedOp x)).ofLp i, (b.repr x).ofLp i⟫ =
            ∑ i : Fin d, ev i * (b.repr x i) ^ 2 := hsum_eq
        _ ≤ ∑ i : Fin d, M * (b.repr x i) ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' ev (Finset.mem_univ i)) (sq_nonneg _)
        _ = M * ∑ i : Fin d, (b.repr x i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = M := by rw [hnorm_repr, mul_one]
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev
      obtain ⟨f, mu, hsol⟩ := (hrange ▸ ⟨i₀, hi₀.symm⟩ : M ∈ G.qecLagrangeSpectrum)
      exact hsol.lam_eq ▸ G.le_qec_of_mem_qecSphere hsol.mem_qecSphere
  exact ⟨d, hFin, ev, hrange, hqec_eq⟩

/-- On a nontrivial finite vertex type `V`, the Lagrange multiplier spectrum
`G.qecLagrangeSpectrum` is nonempty. -/
theorem nonempty_qecLagrangeSpectrum (G : SimpleGraph V) : G.qecLagrangeSpectrum.Nonempty := by
  obtain ⟨_, _, ev, hrange, -⟩ := exists_orthonormal_eigenbasis_qecLagrangeSpectrum G
  exact hrange ▸ Set.range_nonempty ev

/-- On a nontrivial finite vertex type `V`, the Lagrange multiplier spectrum
`G.qecLagrangeSpectrum` is finite. -/
theorem finite_qecLagrangeSpectrum (G : SimpleGraph V) : G.qecLagrangeSpectrum.Finite := by
  obtain ⟨_, _, ev, hrange, -⟩ := exists_orthonormal_eigenbasis_qecLagrangeSpectrum G
  exact hrange ▸ Set.finite_range ev

/-- **Lagrange multiplier maximum theorem**: on a nontrivial finite vertex type `V`, `G.qec` is the
greatest element of `G.qecLagrangeSpectrum`. -/
theorem isGreatest_qecLagrangeSpectrum (G : SimpleGraph V) :
    IsGreatest G.qecLagrangeSpectrum G.qec := by
  obtain ⟨_, _, ev, hrange, hqec⟩ := exists_orthonormal_eigenbasis_qecLagrangeSpectrum G
  refine ⟨?_, fun lam ⟨f, mu, hsol⟩ ↦ hsol.lam_eq ▸ G.le_qec_of_mem_qecSphere hsol.mem_qecSphere⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev
  rw [hrange, hqec]; exact ⟨i₀, hi₀.symm⟩

/-- On a nontrivial finite vertex type `V`, `G.qec` equals the supremum of
`G.qecLagrangeSpectrum`. -/
theorem qec_eq_sSup_qecLagrangeSpectrum (G : SimpleGraph V) :
    G.qec = sSup G.qecLagrangeSpectrum := G.isGreatest_qecLagrangeSpectrum.csSup_eq.symm

/-- Lower-bounded Lagrange multiplier maximum characterization: if `q₀ ≤ G.qec`, then `G.qec` is
the greatest element of `G.qecLagrangeSpectrum ∩ Set.Ici q₀`. -/
theorem isGreatest_qecLagrangeSpectrum_inter_Ici {G : SimpleGraph V} {q₀ : ℝ} (hq₀ : q₀ ≤ G.qec) :
    IsGreatest (G.qecLagrangeSpectrum ∩ Set.Ici q₀) G.qec :=
  ⟨⟨G.isGreatest_qecLagrangeSpectrum.1, hq₀⟩, fun _ hx ↦ G.isGreatest_qecLagrangeSpectrum.2 hx.1⟩

/-- Lower-bounded Lagrange multiplier supremum formula: if `q₀ ≤ G.qec`, then
`G.qec = sSup (G.qecLagrangeSpectrum ∩ Set.Ici q₀)`. -/
theorem qec_eq_sSup_qecLagrangeSpectrum_inter_Ici {G : SimpleGraph V} {q₀ : ℝ}
    (hq₀ : q₀ ≤ G.qec) : G.qec = sSup (G.qecLagrangeSpectrum ∩ Set.Ici q₀) :=
  (G.isGreatest_qecLagrangeSpectrum_inter_Ici hq₀).csSup_eq.symm

end NontrivialLagrange
end ZeroSumSubspace
end LagrangeSpectrum

/-! ### 2. Canonical Benchmarks and QE / Non-QE Witnesses -/

section Benchmarks

private lemma dotProduct_distanceMatrix_completeGraph_of_sum_eq_zero {V : Type*} [Fintype V]
    {f : V → ℝ} (hf : ∑ v, f v = 0) :
    dotProduct f (((completeGraph V).distanceMatrix ℝ) *ᵥ f) = -∑ v, f v ^ 2 := by
  classical
  have hmul : ∀ u : V, (((completeGraph V).distanceMatrix ℝ) *ᵥ f) u = -f u := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ v : V, (completeGraph V).distanceMatrix ℝ u v * f v =
        f v - if v = u then f v else 0 := fun v ↦ by
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [dist_top_of_ne (Ne.symm hvu), hvu]
    simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u]; simp [hf]
  rw [dotProduct]; simp_rw [hmul, mul_neg, Finset.sum_neg_distrib, sq]

/-- Every finite complete graph `completeGraph V` on at least `2` vertices has quadratic embedding
constant `-1`. -/
theorem qec_completeGraph {V : Type*} [Fintype V] [Nontrivial V] : (completeGraph V).qec = -1 := by
  refine le_antisymm (qec_le_iff.mpr fun f hf ↦ ?_) connected_top.neg_one_le_qec
  obtain ⟨hf1, hf2⟩ := mem_qecSphere_iff.mp hf
  rw [dotProduct_distanceMatrix_completeGraph_of_sum_eq_zero hf2, hf1]

/-- Every finite complete graph `completeGraph V` belongs to the QE class. -/
theorem isOfQEClass_completeGraph {V : Type*} [Finite V] : (completeGraph V).IsOfQEClass := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isOfQEClass_iff_isConditionallyNegDef_distanceMatrix,
    isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum]
  intro f hf; rw [dotProduct_distanceMatrix_completeGraph_of_sum_eq_zero hf]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun v _ ↦ sq_nonneg (f v))

/-- The path graph `pathGraph 2` (`P₂ ≅ K₂`) has quadratic embedding constant `-1`. -/
theorem qec_pathGraph_two : (pathGraph 2).qec = -1 := by
  rw [show pathGraph 2 = completeGraph (Fin 2) by ext u v; fin_cases u <;> fin_cases v <;> decide,
    qec_completeGraph]

/-- The path graph `pathGraph 3` (`P₃`) has quadratic embedding constant `-2 / 3`. -/
theorem qec_pathGraph_three : (pathGraph 3).qec = -2 / 3 := by
  have hquad : ∀ f : Fin 3 → ℝ, ∑ i, f i = 0 →
      (-2 / 3 : ℝ) * ∑ i, f i ^ 2 - dotProduct f (((pathGraph 3).distanceMatrix ℝ) *ᵥ f) =
        (2 / 3 : ℝ) * (f 0 - f 2) ^ 2 := fun f hf ↦ by
    simp only [Fin.sum_univ_three] at hf ⊢
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, distanceMatrix_apply, dist_pathGraph]
    norm_num at hf ⊢; rw [show f 1 = -(f 0 + f 2) by linarith]; ring
  refine le_antisymm (qec_le_iff.mpr fun f hf ↦ ?_) ?_
  · obtain ⟨hf1, hf2⟩ := mem_qecSphere_iff.mp hf
    have hident := hquad f hf2; rw [hf1, mul_one] at hident
    have hnn : 0 ≤ (2 / 3 : ℝ) * (f 0 - f 2) ^ 2 := by positivity
    linarith
  · let r : ℝ := Real.sqrt 6
    have hr2 : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    let f : Fin 3 → ℝ := ![1 / r, -2 / r, 1 / r]
    have hf_sum : ∑ i, f i = 0 := by
      simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hf_sq : ∑ i, f i ^ 2 = 1 := by
      simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hr_ne]; linarith
    have hident := hquad f hf_sum
    rw [hf_sq, show f 0 - f 2 = 0 by simp [f]] at hident
    exact (by linarith : dotProduct f (((pathGraph 3).distanceMatrix ℝ) *ᵥ f) = -2 / 3) ▸
      (pathGraph 3).le_qec_of_mem_qecSphere (mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩)

/-- The path graph `pathGraph 4` (`P₄`) has quadratic embedding constant `-2 + Real.sqrt 2`. -/
theorem qec_pathGraph_four : (pathGraph 4).qec = -2 + Real.sqrt 2 := by
  set r : ℝ := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr_gt1 : 1 < r := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hquad : ∀ f : Fin 4 → ℝ, ∑ i, f i = 0 →
      (-2 + r) * ∑ i, f i ^ 2 - dotProduct f (((pathGraph 4).distanceMatrix ℝ) *ᵥ f) =
        (r - 1) * (f 0 + f 3) ^ 2 +
          ((r + 1) / 2) * ((f 0 - f 3) + (r - 1) * (f 1 - f 2)) ^ 2 := fun f hf ↦ by
    have hsq_r : ((r + 1) / 2) * ((f 0 - f 3) + (r - 1) * (f 1 - f 2)) ^ 2 =
        ((r + 1) / 2) * (f 0 - f 3) ^ 2 + (f 0 - f 3) * (f 1 - f 2) +
          ((r - 1) / 2) * (f 1 - f 2) ^ 2 := by
      linear_combination ((f 0 - f 3) * (f 1 - f 2) + ((r - 1) / 2) * (f 1 - f 2) ^ 2) * hr2
    rw [hsq_r]; simp only [Fin.sum_univ_four] at hf ⊢
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, distanceMatrix_apply, dist_pathGraph]
    norm_num at hf ⊢; rw [show f 3 = -(f 0 + f 1 + f 2) by linarith]; ring
  refine le_antisymm (qec_le_iff.mpr fun f hf ↦ ?_) ?_
  · obtain ⟨hf1, hf2⟩ := mem_qecSphere_iff.mp hf
    have hident := hquad f hf2; rw [hf1, mul_one] at hident
    have hnn : 0 ≤ (r - 1) * (f 0 + f 3) ^ 2 +
        ((r + 1) / 2) * ((f 0 - f 3) + (r - 1) * (f 1 - f 2)) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  · let g : Fin 4 → ℝ := ![1 - r, 1, -1, r - 1]
    let N : ℝ := ∑ i, g i ^ 2
    have hN_pos : 0 < N := lt_of_lt_of_le (by simp [g] : (0 : ℝ) < g 1 ^ 2)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (g i)) (Finset.mem_univ 1))
    let f : Fin 4 → ℝ := (Real.sqrt N)⁻¹ • g
    have hf_sum : ∑ i, f i = 0 := by
      simp only [Fin.sum_univ_four, f, g, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have hf_sq : ∑ i, f i ^ 2 = 1 := by
      have hmul : ∑ i, f i ^ 2 = (Real.sqrt N)⁻¹ ^ 2 * N := by
        dsimp only [f, N]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [hmul, inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
    have hident := hquad f hf_sum
    have hsym : f 0 + f 3 = 0 := by
      simp only [f, g, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val]; ring
    have hanti : (f 0 - f 3) + (r - 1) * (f 1 - f 2) = 0 := by
      simp only [f, g, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    rw [hf_sq, hsym, hanti] at hident
    exact (by linarith : dotProduct f (((pathGraph 4).distanceMatrix ℝ) *ᵥ f) = -2 + r) ▸
      (pathGraph 4).le_qec_of_mem_qecSphere (mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩)

private lemma dist_completeBipartiteGraph_inl_inr {α β : Type*} (a : α) (b : β) :
    (completeBipartiteGraph α β).dist (.inl a) (.inr b) = 1 :=
  dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)

private lemma dist_completeBipartiteGraph_inr_inl {α β : Type*} (b : β) (a : α) :
    (completeBipartiteGraph α β).dist (.inr b) (.inl a) = 1 :=
  dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, rfl⟩)

private lemma dist_completeBipartiteGraph_inl_inl_of_ne {α β : Type*} [Nonempty β] {a₁ a₂ : α}
    (h : a₁ ≠ a₂) : (completeBipartiteGraph α β).dist (.inl a₁) (.inl a₂) = 2 := by
  obtain ⟨b⟩ := ‹Nonempty β›
  rw [dist, edist_eq_two_iff.mpr
    ⟨Sum.inl_injective.ne h, by simp, ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩]; rfl

private lemma dist_completeBipartiteGraph_inr_inr_of_ne {α β : Type*} [Nonempty α] {b₁ b₂ : β}
    (h : b₁ ≠ b₂) : (completeBipartiteGraph α β).dist (.inr b₁) (.inr b₂) = 2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  rw [dist, edist_eq_two_iff.mpr
    ⟨Sum.inr_injective.ne h, by simp, ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩]; rfl

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 2)` (`K₂,₂ ≅ C₄`) has
quadratic embedding constant `0`, providing a sharp boundary QE witness. -/
theorem qec_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).qec = 0 := by
  have hquad : ∀ f : Fin 2 ⊕ Fin 2 → ℝ, ∑ v, f v = 0 →
      dotProduct f (((completeBipartiteGraph (Fin 2) (Fin 2)).distanceMatrix ℝ) *ᵥ f) =
        -((f (.inl 0) - f (.inl 1)) ^ 2 + (f (.inr 0) - f (.inr 1)) ^ 2) := fun f hf ↦ by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hf
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      distanceMatrix_apply, dist_self, dist_completeBipartiteGraph_inl_inr,
      dist_completeBipartiteGraph_inr_inl,
      dist_completeBipartiteGraph_inl_inl_of_ne (by decide : (0 : Fin 2) ≠ 1),
      dist_completeBipartiteGraph_inl_inl_of_ne (by decide : (1 : Fin 2) ≠ 0),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (0 : Fin 2) ≠ 1),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    linear_combination (f (.inl 0) + f (.inl 1) + f (.inr 0) + f (.inr 1)) * hf
  refine le_antisymm (qec_le_iff.mpr fun f hf ↦ ?_) ?_
  · obtain ⟨-, hf2⟩ := mem_qecSphere_iff.mp hf
    rw [hquad f hf2]; exact neg_nonpos.mpr (by positivity)
  · let f : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ -(1 / 2))
    have hf_sum : ∑ v, f v = 0 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, f, Sum.elim_inl, Sum.elim_inr]; norm_num
    have hf_sq : ∑ v, f v ^ 2 = 1 := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, f, Sum.elim_inl, Sum.elim_inr]; norm_num
    have hval := hquad f hf_sum
    simp only [f, Sum.elim_inl, Sum.elim_inr, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, neg_zero] at hval
    exact hval ▸ (completeBipartiteGraph (Fin 2) (Fin 2)).le_qec_of_mem_qecSphere
      (mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩)

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 2)` belongs to the QE class.
-/
theorem isOfQEClass_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsOfQEClass :=
  isOfQEClass_iff_qec_le_zero.mpr qec_completeBipartiteGraph_two_two.le

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` (`K₂,₃`) has quadratic
embedding constant at least `2 / 5`. -/
theorem two_div_five_le_qec_completeBipartiteGraph_two_three :
    (2 / 5 : ℝ) ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).qec := by
  let r : ℝ := Real.sqrt 30
  have hr2 : r ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let f : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 3 / r) (fun _ ↦ -(2 / r))
  have hf_sum : ∑ v, f v = 0 := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, f, Sum.elim_inl,
      Sum.elim_inr]; ring
  have hf_sq : ∑ v, f v ^ 2 = 1 := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, f, Sum.elim_inl,
      Sum.elim_inr]; field_simp [hr_ne]; linarith
  have hquad :
      dotProduct f (((completeBipartiteGraph (Fin 2) (Fin 3)).distanceMatrix ℝ) *ᵥ f) = 2 / 5 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_three, distanceMatrix_apply, dist_self, dist_completeBipartiteGraph_inl_inr,
      dist_completeBipartiteGraph_inr_inl,
      dist_completeBipartiteGraph_inl_inl_of_ne (by decide : (0 : Fin 2) ≠ 1),
      dist_completeBipartiteGraph_inl_inl_of_ne (by decide : (1 : Fin 2) ≠ 0),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (0 : Fin 3) ≠ 1),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (0 : Fin 3) ≠ 2),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (1 : Fin 3) ≠ 0),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (1 : Fin 3) ≠ 2),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (2 : Fin 3) ≠ 0),
      dist_completeBipartiteGraph_inr_inr_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, f, Sum.elim_inl, Sum.elim_inr]
    field_simp [hr_ne]; linarith
  exact hquad ▸ (completeBipartiteGraph (Fin 2) (Fin 3)).le_qec_of_mem_qecSphere
    (mem_qecSphere_iff.mpr ⟨hf_sq, hf_sum⟩)

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` (`K₂,₃`) has strictly
positive quadratic embedding constant. -/
theorem qec_completeBipartiteGraph_two_three_pos :
    0 < (completeBipartiteGraph (Fin 2) (Fin 3)).qec :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 5)
    two_div_five_le_qec_completeBipartiteGraph_two_three

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` (`K₂,₃`) does not belong
to the QE class. -/
theorem not_isOfQEClass_completeBipartiteGraph_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsOfQEClass := by
  rw [isOfQEClass_iff_qec_le_zero]; exact not_le.mpr qec_completeBipartiteGraph_two_three_pos

end Benchmarks
end SimpleGraph
