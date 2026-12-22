/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.Combinatorics.WeightedGraph.MeasureLaplacian
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Finite-Graph Measure-Weighted Dirichlet Principal Eigenpair and Logistic Uniqueness

This module develops the discrete Dirichlet eigenvalue problem for the positive-semidefinite
measure-weighted graph Laplacian `WeightedGraph.measureLaplacian` (defined in
`PaperLib.Combinatorics.WeightedGraph.MeasureLaplacian`) on an interior subset `Ω : Finset V`,
discrete Green's identities on `Ω`, existence and positivity of the principal Dirichlet eigenpair
via Metzler Perron–Frobenius theory (`Matrix.IsMetzler`), maximum-principle bounds and uniqueness
for positive steady states of the Dirichlet logistic equation, and concrete non-vacuity and
sharpness witnesses.

## Main declarations

- **Green's identities and Dirichlet eigenpairs**:
  `WeightedGraph.measureLaplacian_eq_neg_inv_mul_graphLaplacian`,
  `WeightedGraph.sum_mul_measureLaplacian_eq_symm`,
  `WeightedGraph.sum_mul_measureLaplacian_eq`,
  `WeightedGraph.IsDirichletEigenpair`, `WeightedGraph.isDirichletEigenpair_def`,
  `WeightedGraph.isDirichletEigenpair_iff`, `WeightedGraph.dirichletOperatorMatrix`,
  `WeightedGraph.exists_pos_dirichletPrincipalEigenpair`.
- **Dirichlet logistic steady states**: `WeightedGraph.IsDirichletLogisticSol`,
  `WeightedGraph.isDirichletLogisticSol_def`, `WeightedGraph.isDirichletLogisticSol_iff`,
  `WeightedGraph.isDirichletLogisticSol_le_div`, `WeightedGraph.eq_of_isDirichletLogisticSol`.
- **Non-vacuity and sharpness witnesses**:
  `WeightedGraph.exists_dirichletPrincipalEigenpair_path3`,
  `WeightedGraph.exists_disconnected_interior_two_eigenvalues_path3`.

## Formalization notes

None.

## References

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997.
- S. Y. Chung and C. A. Berenstein, *$\omega$-harmonic functions and inverse conductivity
  problems on networks*, SIAM J. Appl. Math. 65 (2005), 1200–1226.
* Yuanyang Hu, Chengxia Lei, *Lotka-Volterra competition models on finite graphs*,
  arXiv:2209.13327 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace WeightedGraph

/-! ### Green's Identities and Dirichlet Eigenpairs -/

section MeasureLaplacian

variable {V : Type*}

/-- Relation between `measureLaplacian` and `graphLaplacian`:
`measureLaplacian ω μ u x = -((μ x)⁻¹ * graphLaplacian ω u x)`. -/
theorem measureLaplacian_eq_neg_inv_mul_graphLaplacian [Fintype V] (ω : V → V → ℝ)
    (μ : V → ℝ) (u : V → ℝ) (x : V) :
    measureLaplacian ω μ u x = -((μ x)⁻¹ * graphLaplacian ω u x) := by
  rw [measureLaplacian_eq_inv_mul_sum, graphLaplacian_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Discrete integration by parts (self-adjointness in $\ell^2_\mu(\Omega)$) for functions
vanishing outside `Ω`. -/
theorem sum_mul_measureLaplacian_eq_symm [Finite V] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ : V → ℝ} (hμ : ∀ x, μ x ≠ 0) (Ω : Finset V) {u v : V → ℝ}
    (hu : ∀ x ∉ Ω, u x = 0) (hv : ∀ x ∉ Ω, v x = 0) :
    ∑ x ∈ Ω, μ x * u x * measureLaplacian ω μ v x =
      ∑ x ∈ Ω, μ x * v x * measureLaplacian ω μ u x := by
  have : Fintype V := Fintype.ofFinite V
  have hterm : ∀ f g : V → ℝ, (∀ x ∉ Ω, f x = 0) →
      ∑ x ∈ Ω, μ x * f x * measureLaplacian ω μ g x =
        -(∑ x : V, f x * graphLaplacian ω g x) := by
    intro f g hf
    rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun x _ hx ↦ by simp [hf x hx]),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureLaplacian_eq_neg_inv_mul_graphLaplacian ω μ g x]
    have hxμ : μ x ≠ 0 := hμ x
    field_simp [hxμ]
  rw [hterm u v hu, hterm v u hv, sum_mul_graphLaplacian_symm hω u v]

/-- Positive-semidefinite Rayleigh identity for `measureLaplacian` on functions vanishing outside
`Ω`. -/
theorem sum_mul_measureLaplacian_eq [Fintype V] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ : V → ℝ} (hμ : ∀ x, μ x ≠ 0) (Ω : Finset V) {u : V → ℝ} (hu : ∀ x ∉ Ω, u x = 0) :
    ∑ x ∈ Ω, μ x * u x * measureLaplacian ω μ u x =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, ω x y * (u x - u y) ^ 2 := by
  have h1 : ∑ x ∈ Ω, μ x * u x * measureLaplacian ω μ u x =
      -(∑ x : V, u x * graphLaplacian ω u x) := by
    rw [← Finset.sum_subset (Finset.subset_univ Ω) (fun x _ hx ↦ by simp [hu x hx]),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureLaplacian_eq_neg_inv_mul_graphLaplacian ω μ u x]
    have hxμ : μ x ≠ 0 := hμ x
    field_simp [hxμ]
  have hswap : ∑ x : V, ∑ y : V, u y * ω x y * (u y - u x) =
      -∑ x : V, ∑ y : V, u x * ω x y * (u y - u x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hω y x]; ring
  have hsum : ∑ x : V, u x * graphLaplacian ω u x =
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, ω x y * (u x - u y) ^ 2 := by
    have hlhs : ∑ x : V, u x * graphLaplacian ω u x =
        ∑ x : V, ∑ y : V, u x * ω x y * (u y - u x) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [graphLaplacian_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ x : V, ∑ y : V, ω x y * (u x - u y) ^ 2 =
        -(∑ x : V, ∑ y : V, u x * ω x y * (u y - u x)) +
          ∑ x : V, ∑ y : V, u y * ω x y * (u y - u x) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hrhs, hswap]; ring
  rw [h1, hsum]; ring

/-- A pair `(lam, φ)` is a **Dirichlet eigenpair** of `measureLaplacian ω μ` on interior set `Ω`
if `φ` is nontrivial, vanishes off `Ω`, and satisfies `measureLaplacian ω μ φ x = lam * φ x` for
all `x ∈ Ω`. -/
def IsDirichletEigenpair (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V) (lam : ℝ)
    (φ : V → ℝ) : Prop :=
  φ ≠ 0 ∧ (∀ x ∉ Ω, φ x = 0) ∧ ∀ x ∈ Ω, measureLaplacian ω μ φ x = lam * φ x

/-- Definitional expansion of `WeightedGraph.IsDirichletEigenpair`. -/
theorem isDirichletEigenpair_def (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V) (lam : ℝ)
    (φ : V → ℝ) :
    IsDirichletEigenpair ω μ Ω lam φ =
      (φ ≠ 0 ∧ (∀ x ∉ Ω, φ x = 0) ∧ ∀ x ∈ Ω, measureLaplacian ω μ φ x = lam * φ x) := (rfl)

/-- Characterization of `WeightedGraph.IsDirichletEigenpair`. -/
@[simp, grind =]
theorem isDirichletEigenpair_iff {ω : V → V → ℝ} {μ : V → ℝ} {Ω : Finset V} {lam : ℝ}
    {φ : V → ℝ} :
    IsDirichletEigenpair ω μ Ω lam φ ↔
      φ ≠ 0 ∧ (∀ x ∉ Ω, φ x = 0) ∧ ∀ x ∈ Ω, measureLaplacian ω μ φ x = lam * φ x := Iff.rfl

end MeasureLaplacian

/-! ### Principal Dirichlet Eigenpair via Metzler Perron–Frobenius -/

section PrincipalEigenpair

variable {V : Type*}

section MatrixDef

variable [Fintype V] [DecidableEq V]

/-- The negative-Laplacian matrix representing `-measureLaplacian ω μ` restricted to functions
supported on `Ω`, whose entries are `ω y x / μ x` off-diagonal and `-∑ z, ω z x / μ x` on the
diagonal. -/
noncomputable def dirichletOperatorMatrix (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V) :
    Matrix Ω Ω ℝ :=
  Matrix.of fun x y : Ω ↦
    if x = y then -(∑ z : V, ω z x.val) / μ x.val else ω y.val x.val / μ x.val

/-- Definitional expansion of `WeightedGraph.dirichletOperatorMatrix`. -/
theorem dirichletOperatorMatrix_def (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V) :
    dirichletOperatorMatrix ω μ Ω =
      Matrix.of fun x y : Ω ↦
        if x = y then -(∑ z : V, ω z x.val) / μ x.val else ω y.val x.val / μ x.val := (rfl)

/-- Entrywise evaluation of `WeightedGraph.dirichletOperatorMatrix`. -/
@[simp, grind =]
theorem dirichletOperatorMatrix_apply (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V) (x y : Ω) :
    dirichletOperatorMatrix ω μ Ω x y =
      if x = y then -(∑ z : V, ω z x.val) / μ x.val else ω y.val x.val / μ x.val := (rfl)

private lemma dirichletOperatorMatrix_mulVec {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (μ : V → ℝ) (Ω : Finset V) {u : V → ℝ} (hu : ∀ x ∉ Ω, u x = 0) (x : Ω) :
    (dirichletOperatorMatrix ω μ Ω *ᵥ (fun y : Ω ↦ u y.val)) x =
      -measureLaplacian ω μ u x.val := by
  have hsum_V : ∑ y : V, u y * (ω y x.val / μ x.val) =
      ∑ y : Ω, u y.val * (ω y.val x.val / μ x.val) := by
    have hsub : ∑ y ∈ Ω, u y * (ω y x.val / μ x.val) = ∑ y : V, u y * (ω y x.val / μ x.val) :=
      Finset.sum_subset (Finset.subset_univ Ω) fun y _ hy ↦ by simp [hu y hy]
    rw [← hsub]
    exact (Finset.sum_coe_sort Ω fun y ↦ u y * (ω y x.val / μ x.val)).symm
  have hmul : (dirichletOperatorMatrix ω μ Ω *ᵥ (fun y : Ω ↦ u y.val)) x =
      ∑ y : Ω, (dirichletOperatorMatrix ω μ Ω x y * u y.val) := rfl
  rw [hmul, measureLaplacian_eq_inv_mul_sum]
  have hsplit : ∑ y : Ω, dirichletOperatorMatrix ω μ Ω x y * u y.val =
      -(∑ z : V, ω z x.val) / μ x.val * u x.val +
        ∑ y ∈ Finset.univ.erase x, ω y.val x.val / μ x.val * u y.val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [dirichletOperatorMatrix_apply, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    simp [hxy]
  have hdiag_term : ∑ y : Ω, ω y.val x.val / μ x.val * u y.val =
      ∑ y ∈ Finset.univ.erase x, ω y.val x.val / μ x.val * u y.val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), hω.diag x.val, zero_div, zero_mul,
      zero_add]
  have hlap : -((μ x.val)⁻¹ * ∑ y : V, ω x.val y * (u x.val - u y)) =
      (∑ y : V, u y * (ω y x.val / μ x.val)) - (∑ z : V, ω z x.val) / μ x.val * u x.val := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hω.symm y x.val]; ring
  rw [hlap, hsum_V, hsplit]
  have hcomm : ∑ y : Ω, u y.val * (ω y.val x.val / μ x.val) =
      ∑ y : Ω, ω y.val x.val / μ x.val * u y.val :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hdiag_term]
  ring

private lemma isMetzler_dirichletOperatorMatrix {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (Ω : Finset V) :
    (dirichletOperatorMatrix ω μ Ω).IsMetzler := by
  intro i j hij
  simp only [dirichletOperatorMatrix_apply, hij, ↓reduceIte]
  exact div_nonneg (hω.nonneg j.val i.val) (hμ i.val).le

private lemma isBlockIrreducible_dirichletOperatorMatrix {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V} (hΩ : Ω.Nonempty)
    (hconn : ((supportGraph ω hω).induce (Ω : Set V)).Connected) :
    (dirichletOperatorMatrix ω μ Ω).IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff]
  obtain ⟨x₀, hx₀⟩ := hΩ
  refine ⟨⟨⟨x₀, hx₀⟩⟩, ?_⟩
  rintro ⟨s, hs, hsne, hzero⟩
  have hex_not : ∃ i : Ω, i ∉ s := by
    by_contra h
    push Not at h
    exact hsne (Finset.eq_univ_of_forall h)
  obtain ⟨i, his⟩ := hex_not
  obtain ⟨j, hj⟩ := hs
  obtain ⟨w⟩ := hconn i j
  have hex : ∃ a : Ω, a ∉ s ∧ ∃ b ∈ s,
      ((supportGraph ω hω).induce (Ω : Set V)).Adj a b := by
    clear hzero hsne hconn x₀ hx₀
    induction w with
    | nil => exact absurd hj his
    | @cons a b c hadj p ih =>
      by_cases hbs : b ∈ s
      · exact ⟨a, his, b, hbs, hadj⟩
      · exact ih hbs hj
  obtain ⟨a, has, b, hbs, hab⟩ := hex
  have hne : a ≠ b := hab.ne
  have hpos : 0 < ω a.val b.val := (supportGraph_adj ω hω a.val b.val).mp hab
  have hpos' : 0 < ω b.val a.val := by rw [hω.symm b.val a.val]; exact hpos
  have hentry : dirichletOperatorMatrix ω μ Ω a b = ω b.val a.val / μ a.val := by
    simp [dirichletOperatorMatrix_apply, hne]
  have hne0 : dirichletOperatorMatrix ω μ Ω a b ≠ 0 := by
    rw [hentry]
    exact (div_pos hpos' (hμ a.val)).ne'
  exact hne0 (hzero a has b hbs)

end MatrixDef

/-- **Dirichlet principal eigenpair theorem on finite weighted graphs**: if `ω` is a graph weight
on finite `V`, `μ` is positive, and `Ω : Finset V` is a nonempty subset whose induced subgraph is
connected and admits at least one edge to `Ωᶜ`, then `measureLaplacian ω μ` with zero Dirichlet
condition on `Ωᶜ` has a smallest eigenvalue `lam₀ > 0` with a strictly positive eigenfunction
`φ > 0` on `Ω`. -/
theorem exists_pos_dirichletPrincipalEigenpair [Finite V] {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V} (hΩ : Ω.Nonempty)
    (hconn : ((supportGraph ω hω).induce (Ω : Set V)).Connected)
    (hbdr : ∃ x ∈ Ω, ∃ z ∉ Ω, 0 < ω x z) :
    ∃ (lam₀ : ℝ) (φ : V → ℝ), 0 < lam₀ ∧ IsDirichletEigenpair ω μ Ω lam₀ φ ∧
      (∀ x ∈ Ω, 0 < φ x) ∧
      ∀ (lam : ℝ) (ψ : V → ℝ), IsDirichletEigenpair ω μ Ω lam ψ → lam₀ ≤ lam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B := dirichletOperatorMatrix ω μ Ω
  have hBmetz : B.IsMetzler := isMetzler_dirichletOperatorMatrix hω hμ Ω
  have hBirr : B.IsBlockIrreducible := isBlockIrreducible_dirichletOperatorMatrix hω hμ hΩ hconn
  obtain ⟨hdom, _, v, hvpos, hBv, _⟩ :=
    hBmetz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hBirr
  let φ : V → ℝ := fun x ↦ if hx : x ∈ Ω then v ⟨x, hx⟩ else 0
  have hφ_out : ∀ x ∉ Ω, φ x = 0 := fun x hx ↦ by simp [φ, hx]
  have hφ_in : ∀ (x : V) (hx : x ∈ Ω), φ x = v ⟨x, hx⟩ := fun x hx ↦ by simp [φ, hx]
  have hφ_pos : ∀ x ∈ Ω, 0 < φ x := fun x hx ↦ by rw [hφ_in x hx]; exact hvpos ⟨x, hx⟩
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hΩ
    intro h
    have := congrFun h x₀
    rw [Pi.zero_apply] at this
    exact (hφ_pos x₀ hx₀).ne' this
  have hφ_lap : ∀ x ∈ Ω, -measureLaplacian ω μ φ x = B.spectralBound * φ x := by
    intro x hx
    have hmul := dirichletOperatorMatrix_mulVec hω μ Ω hφ_out ⟨x, hx⟩
    have hfun : (fun y : Ω ↦ φ y.val) = v := by ext y; exact hφ_in y.val y.property
    rw [hfun] at hmul
    have hrow := congrFun hBv ⟨x, hx⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hmul, hrow, hφ_in x hx]
  let lam₀ : ℝ := -B.spectralBound
  have heig : IsDirichletEigenpair ω μ Ω lam₀ φ := by
    refine ⟨hφ_ne, hφ_out, fun x hx ↦ ?_⟩
    have := hφ_lap x hx
    simp only [lam₀]
    linarith
  have hray : ∑ x ∈ Ω, μ x * φ x * measureLaplacian ω μ φ x =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, ω x y * (φ x - φ y) ^ 2 :=
    sum_mul_measureLaplacian_eq hω.symm (fun x ↦ (hμ x).ne') Ω hφ_out
  have hlhs_eq : ∑ x ∈ Ω, μ x * φ x * measureLaplacian ω μ φ x =
      lam₀ * ∑ x ∈ Ω, μ x * φ x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [heig.2.2 x hx]; ring
  obtain ⟨xb, hxbΩ, zb, hzbΩ, hwb⟩ := hbdr
  have hsum_pos : 0 < ∑ x : V, ∑ y : V, ω x y * (φ x - φ y) ^ 2 := by
    have hnonneg : ∀ x : V, 0 ≤ ∑ y : V, ω x y * (φ x - φ y) ^ 2 := fun x ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hω.nonneg x y) (sq_nonneg _)
    have hterm : 0 < ω xb zb * (φ xb - φ zb) ^ 2 := by
      rw [hφ_out zb hzbΩ, sub_zero]
      exact mul_pos hwb (sq_pos_of_pos (hφ_pos xb hxbΩ))
    have hinner : 0 < ∑ y : V, ω xb y * (φ xb - φ y) ^ 2 :=
      Finset.sum_pos' (fun y _ ↦ mul_nonneg (hω.nonneg xb y) (sq_nonneg _))
        ⟨zb, Finset.mem_univ zb, hterm⟩
    exact Finset.sum_pos' (fun x _ ↦ hnonneg x) ⟨xb, Finset.mem_univ xb, hinner⟩
  have hnorm_pos : 0 < ∑ x ∈ Ω, μ x * φ x ^ 2 :=
    Finset.sum_pos' (fun x hx ↦ mul_nonneg (hμ x).le (sq_nonneg _))
      ⟨xb, hxbΩ, mul_pos (hμ xb) (sq_pos_of_pos (hφ_pos xb hxbΩ))⟩
  have hlam_pos : 0 < lam₀ := by
    have hprod_pos : 0 < lam₀ * ∑ x ∈ Ω, μ x * φ x ^ 2 := by
      rw [← hlhs_eq, hray]
      exact mul_pos (by positivity) hsum_pos
    exact pos_of_mul_pos_left hprod_pos hnorm_pos.le
  refine ⟨lam₀, φ, hlam_pos, heig, hφ_pos, fun lam ψ hψ ↦ ?_⟩
  let w : Ω → ℝ := fun x ↦ ψ x.val
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hψ.1
    ext x
    by_cases hx : x ∈ Ω
    · exact congrFun hw ⟨x, hx⟩
    · exact hψ.2.1 x hx
  have hBw : B *ᵥ w = (-lam) • w := by
    ext x
    change (B *ᵥ (fun y : Ω ↦ ψ y.val)) x = (-lam) * ψ x.val
    rw [dirichletOperatorMatrix_mulVec hω μ Ω hψ.2.1 x]
    have hx := hψ.2.2 x.val x.property
    linarith
  have hspec : ((-lam : ℝ) : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ w, fun h ↦ hw_ne (funext fun x ↦
      Complex.ofReal_injective (congrFun h x)), ?_⟩
    ext x
    have hx := congrFun hBw x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact_mod_cast hx
  have hle := Matrix.re_le_spectralBound hspec
  simp only [Complex.ofReal_re] at hle
  linarith

end PrincipalEigenpair

/-! ### Dirichlet Logistic Steady States -/

section DirichletLogistic

variable {V : Type*}

/-- A function `s : V → ℝ` is a steady-state solution of the single-species Dirichlet logistic
equation `d * measureLaplacian ω μ s = s * (a - b * s)` on `Ω` if `s` vanishes outside `Ω` and
satisfies the equation at every vertex `x ∈ Ω`. -/
def IsDirichletLogisticSol (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V)
    (d a b : ℝ) (s : V → ℝ) : Prop :=
  (∀ x ∉ Ω, s x = 0) ∧ ∀ x ∈ Ω, d * measureLaplacian ω μ s x = s x * (a - b * s x)

/-- Definitional expansion of `WeightedGraph.IsDirichletLogisticSol`. -/
theorem isDirichletLogisticSol_def (ω : V → V → ℝ) (μ : V → ℝ) (Ω : Finset V)
    (d a b : ℝ) (s : V → ℝ) :
    IsDirichletLogisticSol ω μ Ω d a b s =
      ((∀ x ∉ Ω, s x = 0) ∧ ∀ x ∈ Ω, d * measureLaplacian ω μ s x = s x * (a - b * s x)) :=
  (rfl)

/-- Characterization of `WeightedGraph.IsDirichletLogisticSol`. -/
@[simp, grind =]
theorem isDirichletLogisticSol_iff {ω : V → V → ℝ} {μ : V → ℝ} {Ω : Finset V}
    {d a b : ℝ} {s : V → ℝ} :
    IsDirichletLogisticSol ω μ Ω d a b s ↔
      (∀ x ∉ Ω, s x = 0) ∧ ∀ x ∈ Ω, d * measureLaplacian ω μ s x = s x * (a - b * s x) :=
  Iff.rfl

/-- Discrete elliptic maximum-principle upper bound for nonnegative Dirichlet logistic steady
states: `s x ≤ a / b` for all `x : V`. -/
theorem isDirichletLogisticSol_le_div [Finite V] {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V} {d a b : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 < b) {s : V → ℝ} (hs_nn : ∀ x, 0 ≤ s x)
    (hs : IsDirichletLogisticSol ω μ Ω d a b s) (x : V) :
    s x ≤ a / b := by
  have : Fintype V := Fintype.ofFinite V
  by_cases hΩ : Ω.Nonempty
  · obtain ⟨x₀, hx₀Ω, hx₀max⟩ := Ω.exists_max_image s hΩ
    have hle_max : ∀ y : V, s y ≤ s x₀ := fun y ↦ by
      by_cases hy : y ∈ Ω
      · exact hx₀max y hy
      · rw [hs.1 y hy]; exact hs_nn x₀
    by_cases hs0 : s x₀ = 0
    · have hx0 : s x = 0 := le_antisymm ((hle_max x).trans hs0.le) (hs_nn x)
      rw [hx0]
      exact div_nonneg ha hb.le
    · have hs_pos : 0 < s x₀ := lt_of_le_of_ne (hs_nn x₀) (Ne.symm hs0)
      have hlap : 0 ≤ measureLaplacian ω μ s x₀ := by
        rw [measureLaplacian_eq_inv_mul_sum]
        exact mul_nonneg (inv_nonneg.mpr (hμ x₀).le) (Finset.sum_nonneg fun y _ ↦
          mul_nonneg (hω.nonneg x₀ y) (sub_nonneg.mpr (hle_max y)))
      have hprod : 0 ≤ s x₀ * (a - b * s x₀) := by
        rw [← hs.2 x₀ hx₀Ω]
        exact mul_nonneg hd hlap
      have hab_nonneg : 0 ≤ a - b * s x₀ := nonneg_of_mul_nonneg_right hprod hs_pos
      have hx₀_le : s x₀ ≤ a / b := (le_div_iff₀ hb).mpr (by linarith)
      exact (hle_max x).trans hx₀_le
  · have hxe : x ∉ Ω := fun hx ↦ hΩ ⟨x, hx⟩
    rw [hs.1 x hxe]
    exact div_nonneg ha hb.le

private lemma le_of_isDirichletLogisticSol [Finite V] {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V} (hΩ : Ω.Nonempty)
    {d a b : ℝ} (hd : 0 < d) (hb : 0 < b) {s₁ s₂ : V → ℝ}
    (hs₁ : IsDirichletLogisticSol ω μ Ω d a b s₁)
    (hs₂ : IsDirichletLogisticSol ω μ Ω d a b s₂)
    (_hpos₁ : ∀ x ∈ Ω, 0 < s₁ x) (hpos₂ : ∀ x ∈ Ω, 0 < s₂ x) :
    ∀ x : V, s₁ x ≤ s₂ x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cstar : ℝ := Ω.sup' hΩ (fun x ↦ s₁ x / s₂ x)
  have hc_ge : ∀ x ∈ Ω, s₁ x / s₂ x ≤ cstar := fun x hx ↦
    Finset.le_sup' (fun y ↦ s₁ y / s₂ y) hx
  obtain ⟨x₀, hx₀Ω, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hΩ (fun x ↦ s₁ x / s₂ x)
  have hx₀_mul : s₁ x₀ = cstar * s₂ x₀ := by
    change s₁ x₀ = (Ω.sup' hΩ fun x ↦ s₁ x / s₂ x) * s₂ x₀
    rw [hx₀_eq, div_mul_cancel₀ _ (hpos₂ x₀ hx₀Ω).ne']
  have hle_all : ∀ y : V, s₁ y ≤ cstar * s₂ y := fun y ↦ by
    by_cases hy : y ∈ Ω
    · exact (div_le_iff₀ (hpos₂ y hy)).mp (hc_ge y hy)
    · rw [hs₁.1 y hy, hs₂.1 y hy, mul_zero]
  by_contra hnot
  push Not at hnot
  obtain ⟨xw, hxw⟩ := hnot
  have hxwΩ : xw ∈ Ω := by
    by_contra h
    rw [hs₁.1 xw h, hs₂.1 xw h] at hxw
    exact lt_irrefl 0 hxw
  have hc_gt : 1 < cstar := by
    have h1 : 1 < s₁ xw / s₂ xw := (one_lt_div (hpos₂ xw hxwΩ)).mpr hxw
    exact h1.trans_le (hc_ge xw hxwΩ)
  have hlap_ge : 0 ≤ d * (measureLaplacian ω μ s₁ x₀ - cstar * measureLaplacian ω μ s₂ x₀) := by
    have hexp : measureLaplacian ω μ s₁ x₀ - cstar * measureLaplacian ω μ s₂ x₀ =
        (μ x₀)⁻¹ * ∑ y : V, ω x₀ y * (cstar * s₂ y - s₁ y) := by
      simp only [measureLaplacian_eq_inv_mul_sum]
      rw [← mul_assoc, mul_comm cstar (μ x₀)⁻¹, mul_assoc, ← mul_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hx₀_mul]
      ring
    rw [hexp]
    exact mul_nonneg hd.le (mul_nonneg (inv_nonneg.mpr (hμ x₀).le) (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hω.nonneg x₀ y) (sub_nonneg.mpr (hle_all y))))
  have hrhs_lt : d * (measureLaplacian ω μ s₁ x₀ - cstar * measureLaplacian ω μ s₂ x₀) < 0 := by
    have heq : d * (measureLaplacian ω μ s₁ x₀ - cstar * measureLaplacian ω μ s₂ x₀) =
        (d * measureLaplacian ω μ s₁ x₀) - cstar * (d * measureLaplacian ω μ s₂ x₀) := by ring
    rw [heq, hs₁.2 x₀ hx₀Ω, hs₂.2 x₀ hx₀Ω, hx₀_mul]
    have hfact : cstar * s₂ x₀ * (a - b * (cstar * s₂ x₀)) -
        cstar * (s₂ x₀ * (a - b * s₂ x₀)) = -(b * cstar * (cstar - 1) * s₂ x₀ ^ 2) := by ring
    rw [hfact, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos hb (zero_lt_one.trans hc_gt)) (sub_pos.mpr hc_gt))
      (sq_pos_of_pos (hpos₂ x₀ hx₀Ω))
  linarith

/-- **Uniqueness of positive Dirichlet logistic steady states**: any two steady-state solutions
strictly positive on `Ω` coincide everywhere on `V`. -/
theorem eq_of_isDirichletLogisticSol [Finite V] {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {Ω : Finset V} {d a b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {s₁ s₂ : V → ℝ} (hs₁ : IsDirichletLogisticSol ω μ Ω d a b s₁)
    (hs₂ : IsDirichletLogisticSol ω μ Ω d a b s₂)
    (hpos₁ : ∀ x ∈ Ω, 0 < s₁ x) (hpos₂ : ∀ x ∈ Ω, 0 < s₂ x) :
    s₁ = s₂ := by
  by_cases hΩ : Ω.Nonempty
  · ext x
    exact le_antisymm (le_of_isDirichletLogisticSol hω hμ hΩ hd hb hs₁ hs₂ hpos₁ hpos₂ x)
      (le_of_isDirichletLogisticSol hω hμ hΩ hd hb hs₂ hs₁ hpos₂ hpos₁ x)
  · ext x
    have hx : x ∉ Ω := fun h ↦ hΩ ⟨x, h⟩
    rw [hs₁.1 x hx, hs₂.1 x hx]

end DirichletLogistic

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on the 3-vertex path `{0, 1, 2}` with interior `{0, 1}` and boundary
`{2}`: exhibits the principal Dirichlet eigenpair with `0 < lam₀` and `φ > 0` on `{0, 1}`. -/
theorem exists_dirichletPrincipalEigenpair_path3 :
    let ω : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let Ω : Finset (Fin 3) := {0, 1}
    ∃ (lam₀ : ℝ) (φ : Fin 3 → ℝ), 0 < lam₀ ∧
      IsDirichletEigenpair ω (fun _ ↦ 1) Ω lam₀ φ ∧ (∀ x ∈ Ω, 0 < φ x) := by
  intro ω Ω
  have hω : IsGraphWeight ω := by
    rw [isGraphWeight_finite_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [ω]; split_ifs <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [ω]
    · fin_cases i <;> simp [ω]
  have hconn : ((supportGraph ω hω).induce (Ω : Set (Fin 3))).Connected := by
    let v0 : Ω := ⟨0, by decide⟩
    let v1 : Ω := ⟨1, by decide⟩
    have hadj01 : ((supportGraph ω hω).induce (Ω : Set (Fin 3))).Adj v0 v1 := by
      change 0 < ω 0 1; norm_num [ω]
    have hreach0 : ∀ z : Ω, ((supportGraph ω hω).induce (Ω : Set (Fin 3))).Reachable v0 z := by
      intro ⟨z, hz⟩
      have h01 : z = 0 ∨ z = 1 := by
        fin_cases z
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hz (by decide)
      rcases h01 with rfl | rfl
      · exact .refl _
      · exact hadj01.reachable
    exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩
  have hbdr : ∃ x ∈ Ω, ∃ z ∉ Ω, 0 < ω x z :=
    ⟨1, by decide, 2, by decide, by norm_num [ω]⟩
  obtain ⟨lam₀, φ, hlam, heig, hpos, _⟩ :=
    exists_pos_dirichletPrincipalEigenpair hω (fun _ ↦ zero_lt_one) ⟨0, by decide⟩ hconn hbdr
  exact ⟨lam₀, φ, hlam, heig, hpos⟩

/-- Sharpness witness showing that when the interior `Ω = {0, 2}` of the 3-vertex path
`0 - 1 - 2` is disconnected, the smallest eigenvalue does not necessarily admit a strictly
positive eigenfunction on `Ω` if weights on the two components differ. -/
theorem exists_disconnected_interior_two_eigenvalues_path3 :
    let ω : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0
    let Ω : Finset (Fin 3) := {0, 2}
    let φ₁ : Fin 3 → ℝ := ![1, 0, 0]
    let φ₂ : Fin 3 → ℝ := ![0, 0, 1]
    IsDirichletEigenpair ω (fun _ ↦ 1) Ω 1 φ₁ ∧
      IsDirichletEigenpair ω (fun _ ↦ 1) Ω 2 φ₂ ∧ φ₁ 2 = 0 ∧
      ∀ (lam : ℝ) (ψ : Fin 3 → ℝ), IsDirichletEigenpair ω (fun _ ↦ 1) Ω lam ψ →
        1 ≤ lam ∧ (lam = 1 → ψ 2 = 0) := by
  intro ω Ω φ₁ φ₂
  have h1 : IsDirichletEigenpair ω (fun _ ↦ 1) Ω 1 φ₁ := by
    refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · intro h; have := congrFun h 0; simp [φ₁] at this
    · fin_cases x <;> simp_all [Ω, φ₁]
    · fin_cases x <;> simp [Ω] at hx <;>
        simp [measureLaplacian_eq_inv_mul_sum, ω, φ₁]
  have h2 : IsDirichletEigenpair ω (fun _ ↦ 1) Ω 2 φ₂ := by
    refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · intro h; have := congrFun h 2; simp [φ₂] at this
    · fin_cases x <;> simp_all [Ω, φ₂]
    · fin_cases x <;> simp [Ω] at hx <;>
        simp [measureLaplacian_eq_inv_mul_sum, ω, φ₂]
  refine ⟨h1, h2, rfl, fun lam ψ hψ ↦ ?_⟩
  have h0 := hψ.2.2 0 (by decide)
  have h1z : ψ 1 = 0 := hψ.2.1 1 (by decide)
  have h2e := hψ.2.2 2 (by decide)
  simp only [measureLaplacian_eq_inv_mul_sum] at h0 h2e
  rw [Fin.sum_univ_three] at h0 h2e
  norm_num [ω, h1z] at h0 h2e
  by_cases hψ0 : ψ 0 = 0
  · have hψ2 : ψ 2 ≠ 0 := by
      intro hz; apply hψ.1; ext i; fin_cases i <;> assumption
    have hlam : lam = 2 := (h2e.resolve_right hψ2).symm
    exact ⟨by linarith, fun h ↦ absurd (h.symm.trans hlam) (by norm_num)⟩
  · have hlam : lam = 1 := by
      apply mul_right_cancel₀ hψ0
      linarith
    refine ⟨by linarith, fun _ ↦ ?_⟩
    rw [hlam] at h2e
    exact h2e.resolve_left (by norm_num)

end Witnesses

end WeightedGraph
