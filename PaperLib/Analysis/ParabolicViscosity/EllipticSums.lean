/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.JensenLemma
public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Order

/-!
# The Crandall–Ishii Elliptic Theorem on Sums

Pure-proof under standard Lean axioms of the Crandall–Ishii elliptic theorem on sums (maximum
principle for
semicontinuous functions) on `PaperLib.Analysis.ParabolicViscosity.{Semijet,JensenLemma}`:

1. **Product packing (`sigmaPack`, `sigmaUnpack`)**: identifies `∀ i, EuclideanSpace ℝ (α i)`
   with `EuclideanSpace ℝ (Σ i, α i)`, preserving inner products, norms, and `blockDiagonal'`.
2. **Quadratic sup-convolution (`quadSupConv`)**: attainment, domination, `lam⁻¹`-semiconvexity,
   continuity, magic jet transfer (`quadSupConv_jet_transfer`), and the global resolvent bound
   (`sum_quadSupConv_le_crandallIshiiResolvent`).
3. **Jensen–Alexandrov perturbation & Crandall–Ishii theorem**: separable Hessian splitting,
   Loewner compactness, core compact theorem (`crandallIshii_elliptic_of_quad_bound`), full
   locally compact theorem (`crandallIshii_elliptic`), compact/closed/open/`C²` test-function
   corollaries, and a `Fin 2` non-vacuity witness (`crandallIshii_elliptic_witness`).

## Main declarations

* `TauCeti.PDE.sigmaPack`, `TauCeti.PDE.sigmaUnpack`: isometric packing/unpacking of product
  Euclidean spaces.
* `TauCeti.PDE.quadSupConv`, `TauCeti.PDE.quadSupConv_jet_transfer`,
  `TauCeti.PDE.sum_quadSupConv_le_crandallIshiiResolvent`: quadratic sup-convolution, magic jet
  transfer, and global Crandall–Ishii resolvent bound.
* `TauCeti.PDE.crandallIshii_elliptic_of_quad_bound`, `TauCeti.PDE.crandallIshii_elliptic`,
  `TauCeti.PDE.crandallIshii_elliptic_of_isCompact`,
  `TauCeti.PDE.crandallIshii_elliptic_of_isClosed`,
  `TauCeti.PDE.crandallIshii_elliptic_of_isOpen`,
  `TauCeti.PDE.crandallIshii_elliptic_of_isLocalMax_sub`,
  `TauCeti.PDE.crandallIshii_elliptic_witness`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set Asymptotics
open scoped RealInnerProductSpace Topology MatrixOrder Matrix.Norms.L2Operator

/-! ### Part 1: Product Euclidean Packing and Block-Diagonal Compatibility -/

section SigmaPacking

variable {ι : Type*} {α : ι → Type*}

/-- Pack `x : ∀ i, EuclideanSpace ℝ (α i)` into `EuclideanSpace ℝ (Σ i, α i)`. -/
def sigmaPack (x : ∀ i, EuclideanSpace ℝ (α i)) : EuclideanSpace ℝ (Σ i, α i) :=
  WithLp.toLp 2 (fun p ↦ x p.1 p.2)

/-- Definitional unfolding of `TauCeti.PDE.sigmaPack`. -/
theorem sigmaPack_def (x : ∀ i, EuclideanSpace ℝ (α i)) :
    sigmaPack x = WithLp.toLp 2 (fun p ↦ x p.1 p.2) := (rfl)

/-- Unpack `z : EuclideanSpace ℝ (Σ i, α i)` into its `i`-th component. -/
def sigmaUnpack (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι) : EuclideanSpace ℝ (α i) :=
  WithLp.toLp 2 (fun j ↦ z ⟨i, j⟩)

/-- Definitional unfolding of `TauCeti.PDE.sigmaUnpack`. -/
theorem sigmaUnpack_def (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι) :
    sigmaUnpack z i = WithLp.toLp 2 (fun j ↦ z ⟨i, j⟩) := (rfl)

@[simp, grind =] theorem sigmaPack_apply (x : ∀ i, EuclideanSpace ℝ (α i)) (p : Σ i, α i) :
    sigmaPack x p = x p.1 p.2 := (rfl)

@[simp, grind =] theorem sigmaUnpack_apply (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι)
    (j : α i) : sigmaUnpack z i j = z ⟨i, j⟩ := (rfl)

@[simp, grind =] theorem sigmaUnpack_sigmaPack (x : ∀ i, EuclideanSpace ℝ (α i)) :
    sigmaUnpack (sigmaPack x) = x := by ext i j; rfl

@[simp, grind =] theorem sigmaPack_sigmaUnpack (z : EuclideanSpace ℝ (Σ i, α i)) :
    sigmaPack (sigmaUnpack z) = z := by ext ⟨i, j⟩; rfl

@[simp] theorem sigmaPack_zero : sigmaPack (0 : ∀ i, EuclideanSpace ℝ (α i)) = 0 := by
  ext ⟨i, j⟩; rfl

@[simp] theorem sigmaPack_add (x y : ∀ i, EuclideanSpace ℝ (α i)) :
    sigmaPack (x + y) = sigmaPack x + sigmaPack y := by ext ⟨i, j⟩; rfl

@[simp] theorem sigmaPack_sub (x y : ∀ i, EuclideanSpace ℝ (α i)) :
    sigmaPack (x - y) = sigmaPack x - sigmaPack y := by ext ⟨i, j⟩; rfl

@[simp] theorem sigmaPack_smul (c : ℝ) (x : ∀ i, EuclideanSpace ℝ (α i)) :
    sigmaPack (c • x) = c • sigmaPack x := by ext ⟨i, j⟩; rfl

@[simp] theorem sigmaUnpack_zero (i : ι) :
    sigmaUnpack (0 : EuclideanSpace ℝ (Σ i, α i)) i = 0 := by ext j; rfl

@[simp] theorem sigmaUnpack_add (z w : EuclideanSpace ℝ (Σ i, α i)) (i : ι) :
    sigmaUnpack (z + w) i = sigmaUnpack z i + sigmaUnpack w i := by ext j; rfl

@[simp] theorem sigmaUnpack_sub (z w : EuclideanSpace ℝ (Σ i, α i)) (i : ι) :
    sigmaUnpack (z - w) i = sigmaUnpack z i - sigmaUnpack w i := by ext j; rfl

@[simp] theorem sigmaUnpack_smul (c : ℝ) (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι) :
    sigmaUnpack (c • z) i = c • sigmaUnpack z i := by ext j; rfl

/-- Inner product on `EuclideanSpace ℝ (Σ i, α i)` decomposes into component inner products. -/
theorem inner_sigmaPack [Fintype ι] [∀ i, Fintype (α i)]
    (x y : ∀ i, EuclideanSpace ℝ (α i)) :
    ⟪sigmaPack x, sigmaPack y⟫ = ∑ i, ⟪x i, y i⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sigmaPack_apply, Fintype.sum_sigma]

/-- Squared norm on `EuclideanSpace ℝ (Σ i, α i)` decomposes into squared component norms. -/
theorem norm_sq_sigmaPack [Fintype ι] [∀ i, Fintype (α i)]
    (x : ∀ i, EuclideanSpace ℝ (α i)) :
    ‖sigmaPack x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sigmaPack]

/-- Each component norm of `z` is bounded by `‖z‖`. -/
theorem norm_sigmaUnpack_le [Fintype ι] [∀ i, Fintype (α i)]
    (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι) : ‖sigmaUnpack z i‖ ≤ ‖z‖ := by
  have hsq : ‖sigmaUnpack z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    (Finset.single_le_sum (f := fun k ↦ ‖sigmaUnpack z k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq
      (by rw [← norm_sq_sigmaPack, sigmaPack_sigmaUnpack])
  nlinarith [norm_nonneg (sigmaUnpack z i), norm_nonneg z]

private lemma continuous_sigmaUnpack [Finite ι] [∀ i, Finite (α i)] (i : ι) :
    Continuous (fun z : EuclideanSpace ℝ (Σ i, α i) ↦ sigmaUnpack z i) := by
  have := Fintype.ofFinite ι; have := fun k ↦ Fintype.ofFinite (α k)
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sigmaUnpack_sub]
    exact norm_sigmaUnpack_le _ i).continuous

private def sigmaSingle [DecidableEq ι] (i : ι) (v : EuclideanSpace ℝ (α i)) :
    EuclideanSpace ℝ (Σ i, α i) :=
  WithLp.toLp 2 (fun p ↦ if h : p.1 = i then v (h ▸ p.2) else 0)

private lemma sigmaUnpack_sigmaSingle_self [DecidableEq ι] (i : ι)
    (v : EuclideanSpace ℝ (α i)) : sigmaUnpack (sigmaSingle i v) i = v := by
  ext j; simp [sigmaUnpack, sigmaSingle]

private lemma sigmaUnpack_sigmaSingle_ne [DecidableEq ι] {i k : ι} (hik : k ≠ i)
    (v : EuclideanSpace ℝ (α i)) : sigmaUnpack (sigmaSingle i v) k = 0 := by
  ext j; simp [sigmaUnpack, sigmaSingle, hik]

private lemma norm_sigmaSingle [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (i : ι) (v : EuclideanSpace ℝ (α i)) : ‖sigmaSingle i v‖ = ‖v‖ := by
  have hsq : ‖sigmaSingle i v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← sigmaPack_sigmaUnpack (sigmaSingle i v), norm_sq_sigmaPack, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [sigmaUnpack_sigmaSingle_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), sigmaUnpack_sigmaSingle_self]
  nlinarith [norm_nonneg (sigmaSingle i v), norm_nonneg v]

private lemma inner_sigmaSingle_right [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (z : EuclideanSpace ℝ (Σ i, α i)) (i : ι) (v : EuclideanSpace ℝ (α i)) :
    ⟪z, sigmaSingle i v⟫ = ⟪sigmaUnpack z i, v⟫ := by
  conv_lhs => rw [← sigmaPack_sigmaUnpack z, ← sigmaPack_sigmaUnpack (sigmaSingle i v)]
  rw [inner_sigmaPack, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [sigmaUnpack_sigmaSingle_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), sigmaUnpack_sigmaSingle_self]

private lemma quad_sigmaSingle [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (H : Matrix (Σ i, α i) (Σ i, α i) ℝ)
    (i : ι) (v : EuclideanSpace ℝ (α i)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (sigmaSingle i v), sigmaSingle i v⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiag' H i) v, v⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Matrix.blockDiag'_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [sigmaSingle, hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [sigmaSingle, dite_eq_left]; congr 1
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

private lemma inner_toEuclideanCLM_sigmaSingle_single [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (H : Matrix (Σ i, α i) (Σ i, α i) ℝ)
    (i j : ι) (a : α i) (b : α j) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (sigmaSingle i (EuclideanSpace.single a 1)),
      sigmaSingle j (EuclideanSpace.single b 1)⟫ = H ⟨j, b⟩ ⟨i, a⟩ := by
  have hs : ∀ (k : ι) (c : α k),
      sigmaSingle k (EuclideanSpace.single c (1 : ℝ)) = EuclideanSpace.single ⟨k, c⟩ 1 := by
    intro k c; ext ⟨m, d⟩; by_cases hmk : m = k
    · subst hmk; simp [sigmaSingle, EuclideanSpace.single, PiLp.single_apply]
    · simp [sigmaSingle, EuclideanSpace.single, PiLp.single_apply, hmk]
  rw [hs, hs, real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [EuclideanSpace.single, PiLp.single_apply, dotProduct, Matrix.mulVec]

private lemma inner_toEuclideanCLM_symm [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) B y⟫ =
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) B x⟫ := by
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hB.eq, dotProduct_comm]

private lemma matrix_blockDiagonal'_tendsto_of_tendsto [Finite ι] [DecidableEq ι]
    [∀ i, Finite (α i)] {XSeq : ℕ → ∀ i, Matrix (α i) (α i) ℝ}
    {L U : Matrix (Σ i, α i) (Σ i, α i) ℝ}
    (hL : ∀ n, L ≤ Matrix.blockDiagonal' (XSeq n))
    (hU : ∀ n, Matrix.blockDiagonal' (XSeq n) ≤ U) :
    ∃ (φ : ℕ → ℕ) (X : ∀ i, Matrix (α i) (α i) ℝ),
      StrictMono φ ∧ (∀ i, Tendsto (fun n ↦ XSeq (φ n) i) atTop (𝓝 (X i))) ∧
      Tendsto (fun n ↦ Matrix.blockDiagonal' (XSeq (φ n))) atTop
        (𝓝 (Matrix.blockDiagonal' X)) ∧
      L ≤ Matrix.blockDiagonal' X ∧ Matrix.blockDiagonal' X ≤ U := by
  have := Fintype.ofFinite ι; have := fun i ↦ Fintype.ofFinite (α i); classical
  obtain ⟨M, hM_mem, φ, hφ, hM_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ ⟨hL n, hU n⟩
  set X := Matrix.blockDiag' M
  have hX_lim : ∀ i, Tendsto (fun n ↦ XSeq (φ n) i) atTop (𝓝 (X i)) := fun i ↦ by
    have hcont :
        Continuous fun A : Matrix (Σ i, α i) (Σ i, α i) ℝ ↦ Matrix.blockDiag' A i :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply (⟨i, b⟩ : Σ k, α k)).comp
          (continuous_apply (⟨i, a⟩ : Σ k, α k) :
            Continuous fun A : Matrix (Σ i, α i) (Σ i, α i) ℝ ↦ A ⟨i, a⟩)
    simpa only [Function.comp_def, Matrix.blockDiag'_blockDiagonal'] using
      (hcont.tendsto M).comp hM_lim
  have hdiag_lim :=
    (continuous_id.matrix_blockDiagonal'.tendsto X).comp (tendsto_pi_nhds.mpr hX_lim)
  rw [tendsto_nhds_unique hM_lim hdiag_lim] at hM_mem
  exact ⟨φ, X, hφ, hX_lim, hdiag_lim, hM_mem.1, hM_mem.2⟩

end SigmaPacking

/-! ### Part 2: Quadratic Sup-Convolution, Jet Transfer, and Global Bound -/

section QuadSupConv

/-- Quadratic sup-convolution of `u` over `K` with parameter `lam`:
`quadSupConv K u lam x = sup_{y ∈ K} (u y - (2 * lam)⁻¹ * ‖x - y‖²)`. -/
def quadSupConv {E : Type*} [NormedAddCommGroup E] (K : Set E) (u : E → ℝ) (lam : ℝ)
    (x : E) : ℝ := sSup ((fun y ↦ u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2) '' K)

/-- Definitional unfolding of `TauCeti.PDE.quadSupConv`. -/
theorem quadSupConv_def {E : Type*} [NormedAddCommGroup E]
    (K : Set E) (u : E → ℝ) (lam : ℝ) (x : E) :
    quadSupConv K u lam x = sSup ((fun y ↦ u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2) '' K) := (rfl)

/-- Attainment of `quadSupConv` of an upper semicontinuous function on compact nonempty `K`. -/
theorem exists_quadSupConv_eq {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {u : E → ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hu : UpperSemicontinuousOn u K) (lam : ℝ) (x : E) :
    ∃ y ∈ K, quadSupConv K u lam x = u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2 ∧
      ∀ z ∈ K, u z - (2 * lam)⁻¹ * ‖x - z‖ ^ 2 ≤
        u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2 := by
  have hf_usc : UpperSemicontinuousOn (fun y ↦ u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2) K := by
    have hc : Continuous (fun y : E ↦ -((2 * lam)⁻¹ * ‖x - y‖ ^ 2)) := by fun_prop
    simpa only [sub_eq_add_neg] using hu.add (hc.upperSemicontinuous.upperSemicontinuousOn K)
  obtain ⟨y, hyK, hyMax⟩ := hf_usc.exists_isMaxOn hK_ne hK_comp
  exact ⟨y, hyK, csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, y, hyK, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact hyMax hz) (fun w hw ↦ ⟨_, ⟨y, hyK, rfl⟩, hw⟩),
    fun z hz ↦ hyMax hz⟩

/-- Lower bound for `quadSupConv` by any point `y ∈ K`. -/
theorem le_quadSupConv {E : Type*} [NormedAddCommGroup E] {K : Set E} {u : E → ℝ}
    (hK_comp : IsCompact K) (hu : UpperSemicontinuousOn u K) (lam : ℝ) (x : E) {y : E}
    (hy : y ∈ K) : u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2 ≤ quadSupConv K u lam x := by
  obtain ⟨_, _, hy₀_eq, hy₀_max⟩ := exists_quadSupConv_eq ⟨y, hy⟩ hK_comp hu lam x
  exact hy₀_eq ▸ hy₀_max y hy

/-- On `K`, the quadratic sup-convolution dominates `u`. -/
theorem self_le_quadSupConv {E : Type*} [NormedAddCommGroup E] {K : Set E} {u : E → ℝ}
    (hK_comp : IsCompact K) (hu : UpperSemicontinuousOn u K) (lam : ℝ) {x : E} (hx : x ∈ K) :
    u x ≤ quadSupConv K u lam x := by
  simpa only [sub_self, norm_zero, sq, mul_zero, sub_zero] using le_quadSupConv hK_comp hu lam x hx

/-- `lam⁻¹`-semiconvexity of `quadSupConv K u lam` on `Set.univ`. -/
theorem convexOn_quadSupConv_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {u : E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hu : UpperSemicontinuousOn u K)
    {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (fun x ↦ quadSupConv K u lam x + (lam⁻¹ / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y, hyK, hy_eq, _⟩ :=
    exists_quadSupConv_eq hK_ne hK_comp hu lam (a • x₁ + b • x₂)
  have hid : ∀ z : E, u y - (2 * lam)⁻¹ * ‖z - y‖ ^ 2 + (lam⁻¹ / 2) * ‖z‖ ^ 2 =
      u y - (2 * lam)⁻¹ * ‖y‖ ^ 2 + lam⁻¹ * ⟪z, y⟫ := fun z ↦ by
    rw [norm_sub_sq_real, show (2 * lam)⁻¹ = lam⁻¹ / 2 by field_simp]; ring
  have h1 := le_quadSupConv hK_comp hu lam x₁ hyK
  have h2 := le_quadSupConv hK_comp hu lam x₂ hyK
  have hlin : u y - (2 * lam)⁻¹ * ‖y‖ ^ 2 + lam⁻¹ * ⟪a • x₁ + b • x₂, y⟫ =
      a * (u y - (2 * lam)⁻¹ * ‖y‖ ^ 2 + lam⁻¹ * ⟪x₁, y⟫) +
      b * (u y - (2 * lam)⁻¹ * ‖y‖ ^ 2 + lam⁻¹ * ⟪x₂, y⟫) := by
    simp only [inner_add_left, real_inner_smul_left]
    linear_combination -(u y - (2 * lam)⁻¹ * ‖y‖ ^ 2) * hab
  simp only [smul_eq_mul]; rw [hy_eq, hid, hlin, ← hid x₁, ← hid x₂]; nlinarith

/-- In finite dimensions, `quadSupConv K u lam` is continuous everywhere for `lam > 0`. -/
theorem continuous_quadSupConv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {u : E → ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hu : UpperSemicontinuousOn u K) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (quadSupConv K u lam) := by
  have hg : Continuous (fun x ↦ quadSupConv K u lam x + (lam⁻¹ / 2) * ‖x‖ ^ 2) := by
    rw [← continuousOn_univ]; simpa only [interior_univ] using
      (convexOn_quadSupConv_add_norm_sq hK_ne hK_comp hu hlam).continuousOn_interior
  exact (hg.sub (by fun_prop : Continuous fun x : E ↦ (lam⁻¹ / 2) * ‖x‖ ^ 2)).congr
    fun _ ↦ by simp only [Pi.sub_apply]; ring

/-- **Magic Jet-Transfer Lemma**:
if `lam > 0`, `y ∈ K` attains `quadSupConv K u lam x`, and
`(q, Y) ∈ ellipticSuperjet Set.univ (quadSupConv K u lam) x`, then `y = x + lam • q`,
`u y = quadSupConv K u lam x + (lam / 2) * ‖q‖²`, and `(q, Y) ∈ ellipticSuperjet K u y`. -/
theorem quadSupConv_jet_transfer {α : Type*} [Fintype α]
    {K : Set (EuclideanSpace ℝ α)} {u : EuclideanSpace ℝ α → ℝ}
    (hK_comp : IsCompact K) (hu : UpperSemicontinuousOn u K)
    {lam : ℝ} (hlam : 0 < lam) {x y q : EuclideanSpace ℝ α} {Y : Matrix α α ℝ}
    (hyK : y ∈ K) (hy_eq : quadSupConv K u lam x = u y - (2 * lam)⁻¹ * ‖x - y‖ ^ 2)
    (hjet : (q, Y) ∈ ellipticSuperjet Set.univ (quadSupConv K u lam) x) :
    y = x + lam • q ∧ u y = quadSupConv K u lam x + (lam / 2) * ‖q‖ ^ 2 ∧
      (q, Y) ∈ ellipticSuperjet K u y := by
  obtain ⟨hY_symm, hY_est⟩ := mem_ellipticSuperjet_iff.mp hjet
  have hv_zero : q + lam⁻¹ • (x - y) = 0 := by
    set v := q + lam⁻¹ • (x - y); by_contra hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨δ, hδ, hle⟩ := hY_est 1 zero_lt_one
    set qv : ℝ := v.ofLp ⬝ᵥ (Y *ᵥ v.ofLp)
    set M : ℝ := |qv| + ((2 * lam)⁻¹ + 1) * ‖v‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    set t : ℝ := min (δ / (2 * ‖v‖)) (‖v‖ ^ 2 / (2 * M))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have htv_lt : ‖(-t) • v‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le).trans_lt
        (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']; exact half_lt_self hδ)
    have htM : t * M ≤ ‖v‖ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq (by field_simp)
    have h1 := le_quadSupConv hK_comp hu lam (x + (-t) • v) hyK
    have h2 := hle (x + (-t) • v) trivial (by simpa only [add_sub_cancel_left] using htv_lt)
    rw [hy_eq, add_sub_cancel_left,
      show ((-t) • v).ofLp ⬝ᵥ (Y *ᵥ ((-t) • v).ofLp) = t ^ 2 * qv by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, qv]; ring,
      show ‖(-t) • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, mul_pow]] at h2
    have hdiff : (2 * lam)⁻¹ * (‖x + (-t) • v - y‖ ^ 2 - ‖x - y‖ ^ 2) =
        -lam⁻¹ * t * ⟪x - y, v⟫ + (2 * lam)⁻¹ * (t ^ 2 * ‖v‖ ^ 2) := by
      rw [show x + (-t) • v - y = (x - y) - t • v by rw [neg_smul]; abel, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]; field_simp; ring
    have hlin : ⟪q, (-t) • v⟫ - lam⁻¹ * t * ⟪x - y, v⟫ = -t * ‖v‖ ^ 2 := by
      rw [real_inner_smul_right, ← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, real_inner_smul_left]; ring
    have hstep : t * ‖v‖ ^ 2 ≤ t ^ 2 * M :=
      (by linarith : t * ‖v‖ ^ 2 ≤
          t ^ 2 * ((1 / 2 : ℝ) * qv + (2 * lam)⁻¹ * ‖v‖ ^ 2 + ‖v‖ ^ 2)).trans
        (mul_le_mul_of_nonneg_left
          (by dsimp only [M]; linarith [le_abs_self qv, abs_nonneg qv]) (sq_nonneg t))
    nlinarith [sq_pos_of_pos hv_pos]
  have hy_val : y = x + lam • q := eq_add_of_sub_eq' <| by
    rw [← neg_sub, show x - y = lam • (lam⁻¹ • (x - y)) by
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul],
      eq_neg_of_add_eq_zero_right hv_zero, smul_neg, neg_neg]
  refine ⟨hy_val, by rw [hy_eq, hy_val, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hlam.le, mul_pow]; field_simp; ring,
    mem_ellipticSuperjet_iff.mpr ⟨hY_symm, fun ε hε ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hle⟩ := hY_est ε hε; refine ⟨δ, hδ, fun z hzK hzy ↦ ?_⟩
  have h1 := le_quadSupConv hK_comp hu lam (x + (z - y)) hzK
  have h2 := hle (x + (z - y)) trivial (by simpa only [add_sub_cancel_left] using hzy)
  rw [hy_eq, add_sub_cancel_left] at h2; rw [show x + (z - y) - z = x - y by abel] at h1; linarith

/-- **Global Sup-Convolution Bound**: upper bound for the sum of quadratic sup-convolutions by
the Crandall–Ishii resolvent quadratic form. -/
theorem sum_quadSupConv_le_crandallIshiiResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {K : ∀ i, Set (EuclideanSpace ℝ (α i))} {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ}
    {x₀ : ∀ i, EuclideanSpace ℝ (α i)} {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {lam : ℝ}
    (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hu : ∀ i, UpperSemicontinuousOn (u i) (K i))
    (hA : A.IsSymm) (hlam : 0 < lam) (hM : (1 - lam • A).PosDef)
    (hbound : ∀ y : ∀ i, EuclideanSpace ℝ (α i), (∀ i, y i ∈ K i) →
      ∑ i, u i (y i) ≤ (1 / 2) * ⟪sigmaPack y - sigmaPack x₀,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (sigmaPack y - sigmaPack x₀)⟫)
    (x : ∀ i, EuclideanSpace ℝ (α i)) :
    ∑ i, quadSupConv (K i) (u i) lam (x i) ≤ (1 / 2) * ⟪sigmaPack x - sigmaPack x₀,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.crandallIshiiResolvent A lam)
        (sigmaPack x - sigmaPack x₀)⟫ := by
  choose y hyK hy_eq _ using fun i ↦ exists_quadSupConv_eq (hK_ne i) (hK_comp i) (hu i) lam (x i)
  have hsum : ∑ i, quadSupConv (K i) (u i) lam (x i) = (∑ i, u i (y i)) -
      (1 / (2 * lam)) *
        ‖(sigmaPack x - sigmaPack x₀) - (sigmaPack y - sigmaPack x₀)‖ ^ 2 := by
    simp_rw [hy_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, one_div]
    congr 2; rw [sub_sub_sub_cancel_right, ← sigmaPack_sub, norm_sq_sigmaPack]; rfl
  rw [hsum]
  exact (sub_le_sub_right (hbound y hyK) _).trans (Matrix.crandallIshii_quad_le_euclidean hA hlam hM
    (sigmaPack x - sigmaPack x₀) (sigmaPack y - sigmaPack x₀))

end QuadSupConv

/-! ### Part 3: Separable Hessian Splitting and Core Compact Theorem -/

section CoreCrandallIshii

private lemma quad_convex_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (z₀ : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ ι ↦
      -(1 / 2 : ℝ) * ⟪z - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B (z - z₀)⟫ +
        (‖B‖ / 2) * ‖z‖ ^ 2) := by
  set P : Matrix ι ι ℝ := ‖B‖ • 1 - B
  have hP_symm : P.IsSymm := (Matrix.isSymm_one.smul ‖B‖).sub hB
  have hP_app : ∀ z, ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) P z⟫ =
      ‖B‖ * ‖z‖ ^ 2 - ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) B z⟫ := fun z ↦ by
    simp only [P, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hP_nonneg : ∀ z, 0 ≤ ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) P z⟫ := fun z ↦ by
    rw [hP_app]
    have h2 : ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) B z⟫ ≤ ‖B‖ * ‖z‖ ^ 2 :=
      (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
        (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
          (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm z) (norm_nonneg z)).trans_eq (by ring)
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hid : ∀ z,
      -(1 / 2 : ℝ) * ⟪z - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B (z - z₀)⟫ +
        (‖B‖ / 2) * ‖z‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) P z⟫ +
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫ -
        (1 / 2 : ℝ) * ⟪z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫ := fun z ↦ by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanCLM_symm hB z₀ z, hP_app]; ring
  rw [hid (a • x + b • y), hid x, hid y]
  have hdiff : a * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P x⟫ +
      b * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫ -
      ⟪a • x + b • y, Matrix.toEuclideanCLM (𝕜 := ℝ) P (a • x + b • y)⟫ =
      a * b * ⟪x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) P (x - y)⟫ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanCLM_symm hP_symm y x]
    linear_combination -(a * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) P x⟫ +
      b * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) P y⟫) * hab
  have hlin : ⟪a • x + b • y, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫ =
      a * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫ +
      b * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫ := by
    simp only [inner_add_left, real_inner_smul_left]
  have hterm : 0 ≤
      (1 / 2 : ℝ) * (a * b * ⟪x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) P (x - y)⟫) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg ha hb) (hP_nonneg (x - y)))
  have hconst : (a + b - 1) *
      ((1 / 2 : ℝ) * ⟪z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B z₀⟫) = 0 := by
    rw [hab, sub_self, zero_mul]
  linarith

private lemma lower_bound_hessian_of_semiconvex_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : EuclideanSpace ℝ ι → ℝ} {x q : EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ}
    {C : ℝ} (hH : H.IsSymm)
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ w z + (C / 2) * ‖z‖ ^ 2))
    (htaylor : (fun z ↦ w z - w x - ⟪q, z - x⟫ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (z - x), z - x⟫ / 2)
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2) : -(C • (1 : Matrix ι ι ℝ)) ≤ H := by
  rw [Matrix.le_iff, sub_neg_eq_add]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hH.add (Matrix.isSymm_one.smul C))) fun v ↦ ?_
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  rw [show star v ⬝ᵥ (H + C • (1 : Matrix ι ι ℝ)) *ᵥ v =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u, u⟫ + C * ‖u‖ ^ 2 by
    rw [star_trivial, ← Matrix.inner_toEuclideanCLM (H + C • 1) u u, real_inner_comm]
    simp only [map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]]
  by_cases hu : u = 0
  · rw [hu]; simp
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  by_contra hlt; push Not at hlt
  set c : ℝ :=
    -(⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u, u⟫ + C * ‖u‖ ^ 2) / (4 * ‖u‖ ^ 2)
  have hc : 0 < c := div_pos (neg_pos.mpr hlt) (by positivity)
  have hlim : ∀ d : EuclideanSpace ℝ ι,
      Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) :=
    fun d ↦ (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht_pos, hbd_pos, hbd_neg⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
      (Filter.Eventually.and ((hlim u).eventually (htaylor.bound hc))
        ((hlim (-u)).eventually (htaylor.bound hc)))).exists
  have hmid := hconv.2 (mem_univ (x + t • u)) (mem_univ (x + t • (-u)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (x + t • u) + (1 / 2 : ℝ) • (x + t • (-u)) = x by
    rw [smul_add, smul_add, smul_smul, smul_smul]; module] at hmid
  simp only [smul_eq_mul] at hmid
  have hC_mid : (C / 2) *
      ((1 / 2 : ℝ) * ‖x + t • u‖ ^ 2 + (1 / 2 : ℝ) * ‖x + t • (-u)‖ ^ 2 -
        ‖x‖ ^ 2) = (C / 2) * (t ^ 2 * ‖u‖ ^ 2) := by
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, mul_pow]; ring
  simp only [add_sub_cancel_left, map_smul, map_neg, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, inner_neg_right, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ht_pos,
    mul_pow, abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖))] at hbd_pos hbd_neg
  have hp1 := (abs_le.mp hbd_pos).2; have hn1 := (abs_le.mp hbd_neg).2
  have hc_val : c * (t ^ 2 * ‖u‖ ^ 2) =
      -(t ^ 2 * (⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u, u⟫ + C * ‖u‖ ^ 2)) / 4 := by
    simp only [c]; field_simp
  nlinarith [sq_pos_of_pos ht_pos]

private lemma blockDiagonal'_of_separable_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {w : ∀ i, EuclideanSpace ℝ (α i) → ℝ} {z₀ q : EuclideanSpace ℝ (Σ i, α i)}
    {H : Matrix (Σ i, α i) (Σ i, α i) ℝ} (hH : H.IsSymm)
    (htaylor : (fun z ↦ (∑ i, w i (sigmaUnpack z i)) - (∑ i, w i (sigmaUnpack z₀ i)) -
        ⟪q, z - z₀⟫ - ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (z - z₀), z - z₀⟫ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    H = Matrix.blockDiagonal' (Matrix.blockDiag' H) := by
  ext ⟨j, b⟩ ⟨i, a⟩; by_cases hij : j = i
  · subst hij; simp [Matrix.blockDiagonal'_apply, Matrix.blockDiag'_apply]
  · simp only [Matrix.blockDiagonal'_apply, hij, dite_false]
    set u₁ := sigmaSingle i (EuclideanSpace.single a (1 : ℝ))
    set u₂ := sigmaSingle j (EuclideanSpace.single b (1 : ℝ))
    rw [← inner_toEuclideanCLM_sigmaSingle_single H i j a b]
    have hsep : ∀ t : ℝ, (∑ k, w k (sigmaUnpack (z₀ + t • (u₁ + u₂)) k)) -
        (∑ k, w k (sigmaUnpack (z₀ + t • u₁) k)) -
        (∑ k, w k (sigmaUnpack (z₀ + t • u₂) k)) +
        (∑ k, w k (sigmaUnpack z₀ k)) = 0 := fun t ↦ by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [sigmaUnpack_add, sigmaUnpack_smul, u₁, u₂]
      by_cases hki : k = i
      · subst hki; simp [sigmaUnpack_sigmaSingle_ne (fun h ↦ hij h.symm)]
      · simp [sigmaUnpack_sigmaSingle_ne hki]
    have hH_symm_u : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₂, u₁⟫ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₁, u₂⟫ := by
      rw [real_inner_comm u₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) H u₂),
        inner_toEuclideanCLM_symm hH u₁ u₂, real_inner_comm]
    set R : EuclideanSpace ℝ (Σ k, α k) → ℝ := fun z ↦ (∑ k, w k (sigmaUnpack z k)) -
      (∑ k, w k (sigmaUnpack z₀ k)) - ⟪q, z - z₀⟫ -
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (z - z₀), z - z₀⟫ / 2
    have hR_id : ∀ t : ℝ, t ^ 2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₁, u₂⟫ =
        -(R (z₀ + t • (u₁ + u₂)) - R (z₀ + t • u₁) - R (z₀ + t • u₂)) :=
      fun t ↦ by
        have hs := hsep t; simp only [R, add_sub_cancel_left, map_smul, map_add, inner_add_left,
          inner_add_right, real_inner_smul_left, real_inner_smul_right, hH_symm_u]; linarith
    have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, norm_sigmaSingle]
    have hu₂_norm : ‖u₂‖ = 1 := by simp [u₂, norm_sigmaSingle]
    have hu₁₂_sq : ‖u₁ + u₂‖ ^ 2 ≤ 4 := by
      nlinarith [norm_add_le u₁ u₂, norm_nonneg (u₁ + u₂)]
    by_contra hne; set ε : ℝ := |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₁, u₂⟫| / 12
    have hε : 0 < ε := by positivity
    have hlim : ∀ d : EuclideanSpace ℝ (Σ k, α k),
        Tendsto (fun t : ℝ ↦ z₀ + t • d) (𝓝[>] 0) (𝓝 z₀) := fun d ↦
      (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_pos, h1, h2, h3⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
        (Filter.Eventually.and ((hlim (u₁ + u₂)).eventually (htaylor.bound hε))
          (Filter.Eventually.and ((hlim u₁).eventually (htaylor.bound hε))
            ((hlim u₂).eventually (htaylor.bound hε))))).exists
    simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_smul, abs_of_pos ht_pos, mul_pow,
      hu₁_norm, hu₂_norm, mul_one, abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖u₁ + u₂‖))] at h1 h2 h3
    have hbd1 : |R (z₀ + t • (u₁ + u₂))| ≤ 4 * ε * t ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu₁₂_sq (sq_nonneg t)) hε.le).trans_eq (by ring))
    have habs :
        t ^ 2 * |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₁, u₂⟫| ≤ 6 * ε * t ^ 2 := by
      conv_lhs => rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul, hR_id t, abs_neg]
      have htri1 :=
        abs_sub (R (z₀ + t • (u₁ + u₂)) - R (z₀ + t • u₁)) (R (z₀ + t • u₂))
      have htri2 := abs_sub (R (z₀ + t • (u₁ + u₂))) (R (z₀ + t • u₁))
      linarith
    have h6 : 6 * ε = |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u₁, u₂⟫| / 2 := by
      simp only [ε]; ring
    nlinarith [sq_pos_of_pos ht_pos, abs_pos.mpr hne]

private lemma slice_mem_ellipticSuperjet_of_separable_taylor {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {w : ∀ i, EuclideanSpace ℝ (α i) → ℝ} {z₀ q : EuclideanSpace ℝ (Σ i, α i)}
    {H : Matrix (Σ i, α i) (Σ i, α i) ℝ} (hH : H.IsSymm)
    (htaylor : (fun z ↦ (∑ i, w i (sigmaUnpack z i)) - (∑ i, w i (sigmaUnpack z₀ i)) -
        ⟪q, z - z₀⟫ - ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (z - z₀), z - z₀⟫ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) (i : ι) :
    (sigmaUnpack q i, Matrix.blockDiag' H i) ∈
      ellipticSuperjet Set.univ (w i) (sigmaUnpack z₀ i) := by
  refine mem_ellipticSuperjet_iff.mpr
    ⟨by rw [Matrix.IsSymm, ← Matrix.blockDiag'_transpose, hH.eq], fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun y ↦ z₀ + sigmaSingle i (y - sigmaUnpack z₀ i))
      (𝓝 (sigmaUnpack z₀ i)) (𝓝 z₀) := Metric.tendsto_nhds_nhds.mpr fun r hr ↦
    ⟨r, hr, fun y hy ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_sigmaSingle]; rwa [dist_eq_norm] at hy⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (htaylor.bound hε))
  refine ⟨δ, hδ, fun y _ hy ↦ ?_⟩; have hbd := hball (by rwa [dist_eq_norm])
  set v := y - sigmaUnpack z₀ i
  have hsum_diff : (∑ k, w k (sigmaUnpack (z₀ + sigmaSingle i v) k)) -
      (∑ k, w k (sigmaUnpack z₀ k)) = w i y - w i (sigmaUnpack z₀ i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [sigmaUnpack_add, sigmaUnpack_sigmaSingle_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [sigmaUnpack_add, sigmaUnpack_sigmaSingle_self, v]
  rw [hsum_diff, add_sub_cancel_left, inner_sigmaSingle_right, quad_sigmaSingle, norm_sigmaSingle,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖),
    show ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.blockDiag' H i) v, v⟫ =
      v.ofLp ⬝ᵥ (Matrix.blockDiag' H i *ᵥ v.ofLp) by
        rw [real_inner_comm, Matrix.inner_toEuclideanCLM]] at hbd
  linarith [(abs_le.mp hbd).2]

private lemma crandallIshii_step_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {w : ∀ i, EuclideanSpace ℝ (α i) → ℝ} {x₀ : ∀ i, EuclideanSpace ℝ (α i)}
    {A_lam : Matrix (Σ i, α i) (Σ i, α i) ℝ} {lam δ : ℝ}
    (hAlam_symm : A_lam.IsSymm) (hlam : 0 < lam) (hδ : 0 < δ) (hw0 : ∀ i, w i (x₀ i) = 0)
    (hW_bound : ∀ z : EuclideanSpace ℝ (Σ i, α i), (∑ i, w i (sigmaUnpack z i)) ≤
        (1 / 2) *
          ⟪z - sigmaPack x₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - sigmaPack x₀)⟫)
    (hW_conv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Σ i, α i) ↦
      (∑ i, w i (sigmaUnpack z i)) + (lam⁻¹ / 2) * ‖z‖ ^ 2)) :
    ∃ (z q : EuclideanSpace ℝ (Σ i, α i)) (X : ∀ i, Matrix (α i) (α i) ℝ),
      ‖z - sigmaPack x₀‖ < δ ∧
      ‖q‖ ≤ δ + (‖A_lam‖ + δ) * ‖z - sigmaPack x₀‖ ∧
      -(lam⁻¹ • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤ Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A_lam + δ • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) ∧
      ∀ i, (sigmaUnpack q i, X i) ∈ ellipticSuperjet Set.univ (w i) (sigmaUnpack z i) := by
  set z₀ := sigmaPack x₀; set W := fun z ↦ ∑ i, w i (sigmaUnpack z i)
  set φ : EuclideanSpace ℝ (Σ i, α i) → ℝ := fun z ↦
    W z - (1 / 2) * ⟪z - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)⟫ -
      (δ / 2) * ‖z - z₀‖ ^ 2
  set K_n : ℝ := lam⁻¹ + ‖A_lam‖ + δ
  have hφ_conv : ConvexOn ℝ (ball z₀ (2 * δ)) (fun z ↦ φ z + (K_n / 2) * ‖z‖ ^ 2) := by
    have h3 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Σ i, α i) ↦
        -(δ / 2) * ‖z - z₀‖ ^ 2 + (δ / 2) * ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
      exact le_of_eq <| by linear_combination (δ / 2 * ‖z₀‖ ^ 2) * hab
    exact (((hW_conv.add (quad_convex_shift hAlam_symm z₀)).add h3).subset
      (subset_univ _) (convex_ball z₀ (2 * δ))).congr fun _ _ ↦ by
        simp only [Pi.add_apply, φ, K_n]; ring
  have hφ_strict : ∀ z ∈ closedBall z₀ δ, z ≠ z₀ → φ z < φ z₀ := fun z _ hz ↦ by
    have h0 : φ z₀ = 0 := by simp [φ, W, z₀, hw0]
    have hpos : 0 < (δ / 2) * ‖z - z₀‖ ^ 2 :=
      mul_pos (half_pos hδ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
    have hbd := hW_bound z; rw [h0]; dsimp only [φ]; linarith
  obtain ⟨z, hz_ball, p, hp_cb, M, _, _, hM_symm, _, hM_nonpos, hM_taylor⟩ :=
    Viscosity.exists_matrix_hasSecondOrderTaylor_of_semiconvex_strictMax
      hδ (by linarith) (by positivity : 0 ≤ K_n) hδ hφ_conv hφ_strict
  set q := p + Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀) + δ • (z - z₀)
  set H : Matrix (Σ i, α i) (Σ i, α i) ℝ := M + A_lam + δ • 1
  have hH_symm : H.IsSymm := (hM_symm.add hAlam_symm).add (Matrix.isSymm_one.smul δ)
  have hW_taylor : (fun y ↦ W y - W z - ⟪q, y - z⟫ -
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (y - z), y - z⟫ / 2)
      =o[𝓝 z] fun y ↦ ‖y - z‖ ^ 2 := by
    refine hM_taylor.congr_left fun y ↦ ?_
    have hA_exp : ⟪y - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (y - z₀)⟫ -
        ⟪z - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)⟫ =
        2 * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀), y - z⟫ +
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (y - z), y - z⟫ := by
      conv_lhs => rw [show y - z₀ = (y - z) + (z - z₀) by abel]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        inner_toEuclideanCLM_symm hAlam_symm (z - z₀) (y - z),
        real_inner_comm (y - z) (Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)),
        real_inner_comm (y - z) (Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (y - z))]; ring
    have hN_exp :
        ‖y - z₀‖ ^ 2 - ‖z - z₀‖ ^ 2 = 2 * ⟪z - z₀, y - z⟫ + ‖y - z‖ ^ 2 := by
      conv_lhs => rw [show y - z₀ = (y - z) + (z - z₀) by abel]
      rw [norm_add_sq_real, real_inner_comm (y - z) (z - z₀)]; ring
    simp only [φ, q, H, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linear_combination -(1 / 2 : ℝ) * hA_exp - (δ / 2) * hN_exp
  have hH_block := blockDiagonal'_of_separable_taylor hH_symm hW_taylor
  have hH_lower := lower_bound_hessian_of_semiconvex_taylor hH_symm hW_conv hW_taylor
  have hH_upper : H ≤ A_lam + δ • 1 := by
    rw [Matrix.le_iff, show A_lam + δ • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) - H = -M by
      simp only [H]; abel]
    simpa only [Matrix.le_iff, zero_sub] using hM_nonpos
  have hq_norm : ‖q‖ ≤ δ + (‖A_lam‖ + δ) * ‖z - z₀‖ := by
    have hA_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)‖ ≤
        ‖A_lam‖ * ‖z - z₀‖ := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam).le_opNorm (z - z₀)
    have hδ_le : ‖δ • (z - z₀)‖ = δ * ‖z - z₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
    linarith [mem_closedBall_zero_iff.mp hp_cb,
      norm_add_le (p + Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)) (δ • (z - z₀)),
      norm_add_le p (Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀))]
  exact ⟨z, q, Matrix.blockDiag' H, by simpa only [mem_ball, dist_eq_norm] using hz_ball,
    hq_norm, by rwa [← hH_block], by rwa [← hH_block],
    fun i ↦ slice_mem_ellipticSuperjet_of_separable_taylor hH_symm hW_taylor i⟩

/-- **Core Crandall–Ishii Elliptic Theorem on Compact Sets with Exact Quadratic Bound**:
produces symmetric matrices `X i` in the elliptic superjet closures satisfying the two-sided
Loewner matrix bounds from a global quadratic upper bound on compact domains. -/
theorem crandallIshii_elliptic_of_quad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {K : ∀ i, Set (EuclideanSpace ℝ (α i))} {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ}
    {x₀ : ∀ i, EuclideanSpace ℝ (α i)} {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {κ : ℝ}
    (hK_comp : ∀ i, IsCompact (K i)) (hx₀ : ∀ i, x₀ i ∈ K i)
    (hu : ∀ i, UpperSemicontinuousOn (u i) (K i)) (hu0 : ∀ i, u i (x₀ i) = 0)
    (hA : A.IsSymm) (hκ : 0 < κ)
    (hbound : ∀ y : ∀ i, EuclideanSpace ℝ (α i), (∀ i, y i ∈ K i) →
      ∑ i, u i (y i) ≤ (1 / 2) *
        ((sigmaPack y - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (sigmaPack y - sigmaPack x₀).ofLp))) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (0, X i) ∈ ellipticSuperjetClosure (K i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  set lam : ℝ := κ / (1 + κ * ‖A‖); have hlam : 0 < lam := by positivity
  have hM : (1 - lam • A).PosDef := Matrix.posDef_one_sub_crandallIshiiParam hA hκ
  set A_lam := Matrix.crandallIshiiResolvent A lam; set z₀ := sigmaPack x₀
  set w : ∀ i, EuclideanSpace ℝ (α i) → ℝ := fun i ↦ quadSupConv (K i) (u i) lam
  have hW_bound : ∀ z, (∑ i, w i (sigmaUnpack z i)) ≤
      (1 / 2) * ⟪z - z₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A_lam (z - z₀)⟫ := fun z ↦ by
    simpa only [z₀, sigmaPack_sigmaUnpack] using sum_quadSupConv_le_crandallIshiiResolvent
      (fun i ↦ ⟨x₀ i, hx₀ i⟩) hK_comp hu hA hlam hM
      (fun y hy ↦ by simpa only [Matrix.inner_toEuclideanCLM] using hbound y hy) (sigmaUnpack z)
  have hw0 : ∀ i, w i (x₀ i) = 0 := fun i ↦ by
    have hge : ∀ k, 0 ≤ w k (x₀ k) := fun k ↦
      hu0 k ▸ self_le_quadSupConv (hK_comp k) (hu k) lam (hx₀ k)
    have hsum_le : ∑ k, w k (x₀ k) ≤ 0 := by
      simpa only [z₀, sigmaUnpack_sigmaPack, sub_self, map_zero, inner_zero_right, mul_zero] using
        hW_bound z₀
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hge k).mp
      (le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hge k)) i (Finset.mem_univ i)
  have hW_conv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Σ i, α i) ↦
      (∑ i, w i (sigmaUnpack z i)) + (lam⁻¹ / 2) * ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have heq : ∀ z, (∑ i, w i (sigmaUnpack z i)) + (lam⁻¹ / 2) * ‖z‖ ^ 2 =
        ∑ i, (w i (sigmaUnpack z i) + (lam⁻¹ / 2) * ‖sigmaUnpack z i‖ ^ 2) := fun z ↦ by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← norm_sq_sigmaPack, sigmaPack_sigmaUnpack]
    rw [heq (a • x + b • y), heq x, heq y, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [sigmaUnpack_add, sigmaUnpack_smul, smul_eq_mul] using
        (convexOn_quadSupConv_add_norm_sq ⟨x₀ i, hx₀ i⟩ (hK_comp i) (hu i) hlam).2
          (mem_univ _) (mem_univ _) ha hb hab
  choose zSeq qSeq XSeq hz_bd hq_bd hX_low hX_up hX_jet using fun n : ℕ ↦
    crandallIshii_step_matrix (Matrix.isSymm_crandallIshiiResolvent hA hM.isUnit) hlam
      (by positivity : 0 < ((n : ℝ) + 1)⁻¹) hw0 hW_bound hW_conv
  have hX_up1 : ∀ n, Matrix.blockDiagonal' (XSeq n) ≤ A_lam + 1 := fun n ↦
    (hX_up n).trans <| by
      rw [Matrix.le_iff, show A_lam + (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) -
          (A_lam + ((n : ℝ) + 1)⁻¹ • 1) = (1 - ((n : ℝ) + 1)⁻¹) • 1 by
        rw [sub_smul, one_smul]; abel]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  obtain ⟨φ, X, hφ, hX_lim, hdiag_lim, hX_lo_lim, _⟩ :=
    matrix_blockDiagonal'_tendsto_of_tendsto hX_low hX_up1
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hX_hi_lim : Matrix.blockDiagonal' X ≤ A_lam := by
    have h2 : Tendsto (fun n ↦ A_lam + ((φ n : ℝ) + 1)⁻¹ •
        (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) atTop (𝓝 A_lam) := by
      simpa only [Function.comp_def, zero_smul, add_zero] using
        tendsto_const_nhds.add ((hinv.comp hφ.tendsto_atTop).smul
          (tendsto_const_nhds (x := (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ))))
    exact Matrix.le_iff.mpr (isClosed_setOfPred_posSemidef.mem_of_tendsto (h2.sub hdiag_lim)
      (Eventually.of_forall fun n ↦ hX_up (φ n)))
  have hz_tendsto : Tendsto zSeq atTop (𝓝 z₀) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hz_bd n).le) hinv
  have hq_tendsto : Tendsto qSeq atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hq_bd (by
      simpa only [add_zero, mul_zero] using hinv.add ((tendsto_const_nhds.add hinv).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hz_tendsto)))
  refine ⟨X, fun i ↦ ?_, by rwa [← Matrix.inv_crandallIshiiParam A hκ],
    hX_hi_lim.trans (Matrix.crandallIshii_resolvent_le_add_sq hA hκ)⟩
  choose ySeq hyK hy_eq _ using fun n ↦
    exists_quadSupConv_eq ⟨x₀ i, hx₀ i⟩ (hK_comp i) (hu i) lam (sigmaUnpack (zSeq (φ n)) i)
  have htr := fun n ↦
    quadSupConv_jet_transfer (hK_comp i) (hu i) hlam (hyK n) (hy_eq n) (hX_jet (φ n) i)
  have hx_i : Tendsto (fun n ↦ sigmaUnpack (zSeq (φ n)) i) atTop (𝓝 (x₀ i)) := by
    simpa only [Function.comp_def, z₀, sigmaUnpack_sigmaPack] using
      ((continuous_sigmaUnpack i).tendsto z₀).comp (hz_tendsto.comp hφ.tendsto_atTop)
  have hq_i : Tendsto (fun n ↦ sigmaUnpack (qSeq (φ n)) i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sigmaUnpack_zero] using
      ((continuous_sigmaUnpack i).tendsto 0).comp (hq_tendsto.comp hφ.tendsto_atTop)
  have hy_lim : Tendsto ySeq atTop (𝓝 (x₀ i)) := by
    simpa only [smul_zero, add_zero] using
      (hx_i.add (tendsto_const_nhds.smul hq_i)).congr fun n ↦ (htr n).1.symm
  have hu_lim : Tendsto (u i ∘ ySeq) atTop (𝓝 (u i (x₀ i))) := by
    have hw_lim :=
      ((continuous_quadSupConv ⟨x₀ i, hx₀ i⟩ (hK_comp i) (hu i) hlam).tendsto _).comp hx_i
    have hq_sq :
        Tendsto (fun n ↦ (lam / 2) * ‖sigmaUnpack (qSeq (φ n)) i‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, sq, mul_zero] using tendsto_const_nhds.mul ((hq_i.norm).pow 2)
    have hadd := hw_lim.add hq_sq
    rw [add_zero, show quadSupConv (K i) (u i) lam (x₀ i) = u i (x₀ i) from
      (hw0 i).trans (hu0 i).symm] at hadd
    exact hadd.congr fun n ↦ (htr n).2.1.symm
  exact mem_ellipticSuperjetClosure_of_tendsto
    (fun n ↦ mem_ellipticSuperjetClosure_of_mem (hyK n) (htr n).2.2) hy_lim hu_lim hq_i (hX_lim i)

end CoreCrandallIshii

/-! ### Part 4: Full Crandall–Ishii Elliptic Theorem and Specializations -/

section AuxMain

private lemma exists_pos_isCompact_inter_closedBall {E : Type*} [MetricSpace E]
    {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hΩ : LocallyCompactSpace Ω) : ∃ ρ > 0, IsCompact (Ω ∩ closedBall x₀ ρ) := by
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : Ω)
  obtain ⟨U, hU_nhds, hUC⟩ :=
    Filter.mem_comap.mp (nhds_induced Subtype.val ⟨x₀, hx₀⟩ ▸ hC_nhds)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨r / 2, half_pos hr, ?_⟩
  rw [show Ω ∩ closedBall x₀ (r / 2) = (Subtype.val '' C) ∩ closedBall x₀ (r / 2) by
    ext y; constructor
    · rintro ⟨hyΩ, hycb⟩; exact ⟨⟨⟨y, hyΩ⟩, hUC (hball (by
        rw [mem_ball]; exact (mem_closedBall.mp hycb).trans_lt (half_lt_self hr))), rfl⟩, hycb⟩
    · rintro ⟨⟨⟨_, hzΩ⟩, _, rfl⟩, hycb⟩; exact ⟨hzΩ, hycb⟩]
  exact (hC_comp.image continuous_subtypeVal).inter_right isClosed_closedBall

private lemma ellipticSuperjetClosure_unshift_quad {α : Type*} [Fintype α] [DecidableEq α]
    {Ω : Set (EuclideanSpace ℝ α)} {u : EuclideanSpace ℝ α → ℝ}
    {x₀ p : EuclideanSpace ℝ α} {X : Matrix α α ℝ} {ρ η : ℝ} (hρ : 0 < ρ)
    (h : (0, X) ∈ ellipticSuperjetClosure (Ω ∩ closedBall x₀ ρ)
      (fun y ↦ u y - u x₀ - ⟪p, y - x₀⟫ - (η / 2) * ‖y - x₀‖ ^ 2) x₀) :
    (p, X + η • (1 : Matrix α α ℝ)) ∈ ellipticSuperjetClosure Ω u x₀ := by
  set uTilde : EuclideanSpace ℝ α → ℝ :=
    fun y ↦ u y - u x₀ - ⟪p, y - x₀⟫ - (η / 2) * ‖y - x₀‖ ^ 2
  obtain ⟨hX_symm, ySeq, qSeq, YSeq, hyK, hyJet, hy_lim, huTilde_lim, hq_lim, hY_lim⟩ :=
    mem_ellipticSuperjetClosure_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim)
      (ρ / 2) (half_pos hρ)).mono fun n hn ↦ by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hn
  set y' := fun n ↦ ySeq (n + N); set q' := fun n ↦ qSeq (n + N) + (p + η • (y' n - x₀))
  set Y' := fun n ↦ YSeq (n + N) + η • (1 : Matrix α α ℝ)
  have hy'_jet : ∀ n, (q' n, Y' n) ∈ ellipticSuperjet Ω u (y' n) := fun n ↦ by
    have hloc :
        Ω ∩ ball (y' n) (ρ / 2) = (Ω ∩ closedBall x₀ ρ) ∩ ball (y' n) (ρ / 2) := by
      ext z; refine ⟨fun ⟨hzΩ, hzb⟩ ↦ ⟨⟨hzΩ, mem_closedBall.mpr ?_⟩, hzb⟩,
        fun ⟨⟨hz, _⟩, hb⟩ ↦ ⟨hz, hb⟩⟩
      rw [dist_eq_norm]
      have h1 : ‖z - y' n‖ < ρ / 2 := by simpa only [mem_ball, dist_eq_norm] using hzb
      have htri : ‖z - x₀‖ ≤ ‖z - y' n‖ + ‖y' n - x₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - y' n) (y' n - x₀)
      linarith [hN (n + N) (Nat.le_add_left N n)]
    have hjetΩ : (qSeq (n + N), YSeq (n + N)) ∈ ellipticSuperjet Ω uTilde (y' n) := by
      rw [ellipticSuperjet_congr_nhds (half_pos hρ) hloc]; exact hyJet (n + N)
    obtain ⟨hYn_symm, hYn_est⟩ := mem_ellipticSuperjet_iff.mp hjetΩ
    refine mem_ellipticSuperjet_iff.mpr
      ⟨hYn_symm.add (Matrix.isSymm_one.smul η), fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hle⟩ := hYn_est ε hε; refine ⟨δ, hδ, fun z hzΩ hz_dist ↦ ?_⟩
    have hz := hle z hzΩ hz_dist
    have hsq_eta : (η / 2) * (‖z - x₀‖ ^ 2 - ‖y' n - x₀‖ ^ 2) =
        η * ⟪y' n - x₀, z - y' n⟫ + (η / 2) * ‖z - y' n‖ ^ 2 := by
      conv_lhs => rw [show z - x₀ = (z - y' n) + (y' n - x₀) by abel]
      rw [norm_add_sq_real, real_inner_comm (z - y' n) (y' n - x₀)]; ring
    have hquad1 : (z - y' n).ofLp ⬝ᵥ ((Y' n) *ᵥ (z - y' n).ofLp) =
        (z - y' n).ofLp ⬝ᵥ (YSeq (n + N) *ᵥ (z - y' n).ofLp) + η * ‖z - y' n‖ ^ 2 := by
      simp only [Y', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [show (z - y' n).ofLp ⬝ᵥ (z - y' n).ofLp = ‖z - y' n‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
    have hq_exp : ⟪q' n, z - y' n⟫ =
        ⟪qSeq (n + N), z - y' n⟫ + ⟪p, z - y' n⟫ + η * ⟪y' n - x₀, z - y' n⟫ := by
      simp only [q', inner_add_left, real_inner_smul_left]; ring
    have hp_exp : ⟪p, z - x₀⟫ - ⟪p, y' n - x₀⟫ = ⟪p, z - y' n⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    simp only [uTilde] at hz; linarith
  have hy'_lim : Tendsto y' atTop (𝓝 x₀) := hy_lim.comp (tendsto_add_atTop_nat N)
  have hq'_lim : Tendsto q' atTop (𝓝 p) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ α ↦ p + η • (y - x₀)) := by fun_prop
    simpa only [Function.comp_def, sub_self, smul_zero, add_zero, zero_add] using
      (hq_lim.comp (tendsto_add_atTop_nat N)).add ((hc.tendsto x₀).comp hy'_lim)
  have hu'_lim : Tendsto (u ∘ y') atTop (𝓝 (u x₀)) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ α ↦
        u x₀ + ⟪p, y - x₀⟫ + (η / 2) * ‖y - x₀‖ ^ 2) := by fun_prop
    have h1 : Tendsto (fun n ↦ uTilde (y' n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show uTilde x₀ = 0 by simp [uTilde]] using
        huTilde_lim.comp (tendsto_add_atTop_nat N)
    have h2 := (hc.tendsto x₀).comp hy'_lim
    simp only [Function.comp_def, sub_self, inner_zero_right, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h2
    exact (by simpa only [zero_add] using h1.add h2 : Tendsto _ atTop (𝓝 (u x₀))).congr
      fun n ↦ by simp only [uTilde, Function.comp_def]; ring
  exact mem_ellipticSuperjetClosure_iff.mpr
    ⟨hX_symm.add (Matrix.isSymm_one.smul η), y', q', Y', fun n ↦ (hyK (n + N)).1, hy'_jet,
      hy'_lim, hu'_lim, hq'_lim, (hY_lim.comp (tendsto_add_atTop_nat N)).add tendsto_const_nhds⟩

/-- If `φ` is `C²` at `x₀` and `u - φ` attains a local maximum on `Ω` at `x₀`, then
`(gradient φ x₀, H)` belongs to `ellipticSuperjet Ω u x₀`, where `H` is the matrix of
`TauCeti.hessianOperator φ x₀`. -/
theorem mem_ellipticSuperjet_of_isLocalMax_sub {α : Type*} [Fintype α] [DecidableEq α]
    {Ω : Set (EuclideanSpace ℝ α)} {u φ : EuclideanSpace ℝ α → ℝ}
    {x₀ : EuclideanSpace ℝ α} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    (gradient φ x₀,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator φ x₀)) ∈
      ellipticSuperjet Ω u x₀ := by
  set H : Matrix α α ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator φ x₀)
  have hH_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) H = TauCeti.hessianOperator φ x₀ :=
    (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ)).apply_symm_apply _
  have hH_symm : H.IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
    intro v w
    simpa only [← Matrix.toEuclideanCLM_apply, hH_clm, ContinuousLinearMap.coe_coe] using
      hφ.isSelfAdjoint_hessianOperator.isSymmetric v w
  refine mem_ellipticSuperjet_iff.mpr ⟨hH_symm, fun ε hε ↦ ?_⟩
  obtain ⟨r₁, hr₁, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero)
  have hfderiv_diff : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x₀) x₀ :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨r₂, hr₂, hfderiv_bd⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO.mp hfderiv_diff).bound hε)
  obtain ⟨U, hU_open, hx₀U, hU_max⟩ := mem_nhdsWithin.mp hmax
  obtain ⟨r₃, hr₃, hU_ball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀U)
  set δ : ℝ := min r₁ (min r₂ r₃)
  refine ⟨δ, lt_min hr₁ (lt_min hr₂ hr₃), fun x hxΩ hx_dist ↦ ?_⟩
  have hx_max : u x - φ x ≤ u x₀ - φ x₀ := hU_max ⟨hU_ball (by
    rw [mem_ball, dist_eq_norm]
    exact hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))), hxΩ⟩
  set h := x - x₀; set D := fderiv ℝ φ x₀; set D2 := fderiv ℝ (fderiv ℝ φ) x₀
  set g : ℝ → ℝ := fun t ↦ φ (x₀ + t • h) - φ x₀ - t * D h - (t ^ 2 / 2) * D2 h h
  have hth_dist : ∀ t ∈ Icc (0 : ℝ) 1, dist (x₀ + t • h) x₀ < δ := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by rwa [one_mul])
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ φ (x₀ + t • h) - D - D2 (t • h)) h) t := fun t ht ↦ by
    have h1 := (hdiff_ball ((hth_dist t ht).trans_le (min_le_left _ _))).hasFDerivAt
      |>.comp_hasDerivAt t
        (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add x₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * D h) (D h) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (D h)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    exact (((h1.sub_const (φ x₀)).sub h2).sub (hsq.mul_const _)).congr_deriv
      (by simp only [sub_apply, map_smul, smul_apply, smul_eq_mul])
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ φ (x₀ + t • h) - D - D2 (t • h)) h‖ ≤ ε * ‖h‖ ^ 2 :=
    fun t ht ↦ by
      have hfd : ‖fderiv ℝ φ (x₀ + t • h) - D - D2 (t • h)‖ ≤
          ε * ‖t • h‖ := by
        simpa only [add_sub_cancel_left] using
          hfderiv_bd ((hth_dist t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      calc _ ≤ _ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
        _ ≤ (ε * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
        _ = ε * (t * ‖h‖ ^ 2) := by rw [norm_smul, Real.norm_of_nonneg ht.1]; ring
        _ ≤ ε * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ht.2) hε.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = φ x - φ x₀ - ⟪gradient φ x₀, h⟫ -
      (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (H *ᵥ h.ofLp)) := by
    have hgrad : D h = ⟪gradient φ x₀, h⟫ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hhess : D2 h h = h.ofLp ⬝ᵥ (H *ᵥ h.ofLp) := by
      rw [← TauCeti.inner_hessianOperator_left, ← hH_clm, real_inner_comm,
        Matrix.inner_toEuclideanCLM]
    simp only [g, one_smul, add_sub_cancel, one_mul, one_pow, hgrad, hhess, h]
  rw [hg1, show g 0 = 0 by simp [g], sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs,
    abs_of_pos zero_lt_one, mul_one] at hmvt
  linarith [(abs_le.mp hmvt).2]

end AuxMain

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))}
variable {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ} {x₀ p : ∀ i, EuclideanSpace ℝ (α i)}
variable {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {κ : ℝ}

/-- **Crandall–Ishii Elliptic Theorem on Sums**:
given locally compact `Ω i ⊆ EuclideanSpace ℝ (α i)` and upper semicontinuous `u i` on `Ω i`,
if `(sigmaPack p, A)` lies in the elliptic superjet of `z ↦ ∑ i, u i (sigmaUnpack z i)` on
`{z | ∀ i, sigmaUnpack z i ∈ Ω i}` at `sigmaPack x₀`, then for every `κ > 0` there exist
symmetric `X i` with `(p i, X i) ∈ ellipticSuperjetClosure (Ω i) (u i) (x₀ i)` and
`-(κ⁻¹ + ‖A‖) • 1 ≤ blockDiagonal' X ≤ A + κ • A ^ 2`. -/
theorem crandallIshii_elliptic [∀ i, LocallyCompactSpace (Ω i)]
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (hu : ∀ i, UpperSemicontinuousOn (u i) (Ω i))
    (hjet : (sigmaPack p, A) ∈ ellipticSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i}
        (fun z ↦ ∑ i, u i (sigmaUnpack z i)) (sigmaPack x₀)) (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (p i, X i) ∈ ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  obtain ⟨hA, hjet_est⟩ := mem_ellipticSuperjet_iff.mp hjet
  choose ρi hρi_pos hρi_comp using fun i ↦
    exists_pos_isCompact_inter_closedBall (hx₀ i) (inferInstance : LocallyCompactSpace (Ω i))
  have hstep_eta : ∀ m : ℕ, ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (p i, X i + ((m : ℝ) + 1)⁻¹ • 1) ∈
        ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := fun m ↦ by
    set η : ℝ := ((m : ℝ) + 1)⁻¹
    obtain ⟨δ, hδ, hle⟩ := hjet_est (η / 2) (by positivity)
    set ρ₀ : ℝ := δ / (2 * ((Fintype.card ι : ℝ) + 1))
    have hρ₀ : 0 < ρ₀ := by positivity
    obtain ⟨ρ, hρ_pos, hρ_le_ρ₀, hρ_le_i⟩ :
        ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ i, ρ ≤ ρi i := by
      by_cases h : (Finset.univ : Finset ι).Nonempty
      · exact ⟨min ρ₀ (Finset.univ.inf' h ρi),
          lt_min hρ₀ ((Finset.lt_inf'_iff h).mpr fun i _ ↦ hρi_pos i), min_le_left _ _,
          fun i ↦ (min_le_right _ _).trans (Finset.inf'_le ρi (Finset.mem_univ i))⟩
      · exact ⟨ρ₀, hρ₀, le_rfl, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ h⟩
    set K : ∀ i, Set (EuclideanSpace ℝ (α i)) := fun i ↦ Ω i ∩ closedBall (x₀ i) ρ
    have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ by
      rw [show K i = (Ω i ∩ closedBall (x₀ i) (ρi i)) ∩ closedBall (x₀ i) ρ by
        ext y; simp only [K, mem_inter_iff, mem_closedBall]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hρ_le_i i)⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
      exact (hρi_comp i).inter_right isClosed_closedBall
    set uTilde : ∀ i, EuclideanSpace ℝ (α i) → ℝ := fun i y ↦
      u i y - u i (x₀ i) - ⟪p i, y - x₀ i⟫ - (η / 2) * ‖y - x₀ i‖ ^ 2
    have huTilde_usc : ∀ i, UpperSemicontinuousOn (uTilde i) (K i) := fun i ↦ by
      have hc : Continuous (fun y : EuclideanSpace ℝ (α i) ↦
          -(u i (x₀ i) + ⟪p i, y - x₀ i⟫ + (η / 2) * ‖y - x₀ i‖ ^ 2)) := by fun_prop
      rw [show uTilde i = fun y ↦ u i y + -(u i (x₀ i) + ⟪p i, y - x₀ i⟫ +
          (η / 2) * ‖y - x₀ i‖ ^ 2) by ext y; simp only [uTilde]; ring]
      exact ((hu i).mono inter_subset_left).add (hc.upperSemicontinuous.upperSemicontinuousOn _)
    have hbound : ∀ y : ∀ i, EuclideanSpace ℝ (α i), (∀ i, y i ∈ K i) →
        ∑ i, uTilde i (y i) ≤ (1 / 2) * ((sigmaPack y - sigmaPack x₀).ofLp ⬝ᵥ
          (A *ᵥ (sigmaPack y - sigmaPack x₀).ofLp)) := by
      intro y hyK
      have hnorm_lt : ‖sigmaPack y - sigmaPack x₀‖ < δ := by
        have hsq : ‖sigmaPack y - sigmaPack x₀‖ ^ 2 < δ ^ 2 := by
          rw [← sigmaPack_sub, norm_sq_sigmaPack]
          calc ∑ i, ‖(y - x₀) i‖ ^ 2 ≤ ∑ _i : ι, ρ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  have h1 : ‖y i - x₀ i‖ ≤ ρ := by
                    simpa only [mem_closedBall, dist_eq_norm] using (hyK i).2
                  change ‖y i - x₀ i‖ ^ 2 ≤ ρ ^ 2; nlinarith [norm_nonneg (y i - x₀ i)]
            _ = (Fintype.card ι : ℝ) * ρ ^ 2 := by simp
            _ ≤ (Fintype.card ι : ℝ) * ρ₀ ^ 2 :=
                mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
            _ < (2 * ((Fintype.card ι : ℝ) + 1)) ^ 2 * ρ₀ ^ 2 := mul_lt_mul_of_pos_right
                (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
                (sq_pos_of_pos hρ₀)
            _ = δ ^ 2 := by simp only [ρ₀, div_pow]; field_simp
        nlinarith [norm_nonneg (sigmaPack y - sigmaPack x₀)]
      have hmain := hle (sigmaPack y)
        (fun i ↦ by simpa only [sigmaUnpack_sigmaPack] using (hyK i).1) hnorm_lt
      simp only [sigmaUnpack_sigmaPack, show ⟪sigmaPack p, sigmaPack y - sigmaPack x₀⟫ =
          ∑ i, ⟪p i, y i - x₀ i⟫ by rw [← sigmaPack_sub, inner_sigmaPack]; rfl,
        show ‖sigmaPack y - sigmaPack x₀‖ ^ 2 = ∑ i, ‖y i - x₀ i‖ ^ 2 by
          rw [← sigmaPack_sub, norm_sq_sigmaPack]; rfl] at hmain
      simp only [uTilde, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    obtain ⟨X, hX_cl, hX_lo, hX_hi⟩ := crandallIshii_elliptic_of_quad_bound
      hK_comp (fun i ↦ ⟨hx₀ i, mem_closedBall_self hρ_pos.le⟩)
      huTilde_usc (fun i ↦ by simp [uTilde]) hA hκ hbound
    exact ⟨X, fun i ↦ ellipticSuperjetClosure_unshift_quad hρ_pos (hX_cl i), hX_lo, hX_hi⟩
  choose XSeq hX_cl hX_lo hX_hi using hstep_eta
  obtain ⟨φ, X, hφ, hX_lim, _, hX_lo_lim, hX_hi_lim⟩ :=
    matrix_blockDiagonal'_tendsto_of_tendsto hX_lo hX_hi
  refine ⟨X, fun i ↦ ?_, hX_lo_lim, hX_hi_lim⟩
  have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact mem_ellipticSuperjetClosure_of_tendsto (fun m ↦ hX_cl (φ m) i)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds <| by
      simpa only [Function.comp_def, zero_smul, add_zero] using (hX_lim i).add
        ((hinv0.comp hφ.tendsto_atTop).smul (tendsto_const_nhds (x := (1 : Matrix _ _ ℝ))))

/-- Crandall–Ishii elliptic theorem on sums for compact domains `Ω i`. -/
theorem crandallIshii_elliptic_of_isCompact (hΩ : ∀ i, IsCompact (Ω i))
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (hu : ∀ i, UpperSemicontinuousOn (u i) (Ω i))
    (hjet : (sigmaPack p, A) ∈ ellipticSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i}
        (fun z ↦ ∑ i, u i (sigmaUnpack z i)) (sigmaPack x₀)) (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (p i, X i) ∈ ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).isClosed.locallyCompactSpace
  crandallIshii_elliptic hx₀ hu hjet hκ

/-- Crandall–Ishii elliptic theorem on sums for closed domains `Ω i`. -/
theorem crandallIshii_elliptic_of_isClosed (hΩ : ∀ i, IsClosed (Ω i))
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (hu : ∀ i, UpperSemicontinuousOn (u i) (Ω i))
    (hjet : (sigmaPack p, A) ∈ ellipticSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i}
        (fun z ↦ ∑ i, u i (sigmaUnpack z i)) (sigmaPack x₀)) (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (p i, X i) ∈ ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).locallyCompactSpace
  crandallIshii_elliptic hx₀ hu hjet hκ

/-- Crandall–Ishii elliptic theorem on sums for open domains `Ω i`. -/
theorem crandallIshii_elliptic_of_isOpen (hΩ : ∀ i, IsOpen (Ω i))
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (hu : ∀ i, UpperSemicontinuousOn (u i) (Ω i))
    (hjet : (sigmaPack p, A) ∈ ellipticSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i}
        (fun z ↦ ∑ i, u i (sigmaUnpack z i)) (sigmaPack x₀)) (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (p i, X i) ∈ ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).locallyCompactSpace
  crandallIshii_elliptic hx₀ hu hjet hκ

/-- Crandall–Ishii elliptic theorem on sums in smooth `C²` test-function form. -/
theorem crandallIshii_elliptic_of_isLocalMax_sub {φ : EuclideanSpace ℝ (Σ i, α i) → ℝ}
    [∀ i, LocallyCompactSpace (Ω i)]
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (hu : ∀ i, UpperSemicontinuousOn (u i) (Ω i))
    (hφ : ContDiffAt ℝ 2 φ (sigmaPack x₀))
    (hmax : IsLocalMaxOn (fun z ↦ (∑ i, u i (sigmaUnpack z i)) - φ z)
      {z | ∀ i, sigmaUnpack z i ∈ Ω i} (sigmaPack x₀)) (hκ : 0 < κ) :
    let A : Matrix (Σ i, α i) (Σ i, α i) ℝ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator φ (sigmaPack x₀))
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (sigmaUnpack (gradient φ (sigmaPack x₀)) i, X i) ∈
        ellipticSuperjetClosure (Ω i) (u i) (x₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  intro A; have hjet := mem_ellipticSuperjet_of_isLocalMax_sub hφ hmax
  rw [← sigmaPack_sigmaUnpack (gradient φ (sigmaPack x₀))] at hjet
  exact crandallIshii_elliptic hx₀ hu hjet hκ

end MainTheorems

/-! ### Part 5: Nontrivial `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Nontrivial non-vacuity witness for `quadSupConv` and `crandallIshii_elliptic` on
`EuclideanSpace ℝ (Fin 2)` × `EuclideanSpace ℝ (Fin 2)`. -/
theorem crandallIshii_elliptic_witness :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -(‖x‖ ^ 2)
    let A : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := -((2 : ℝ) • 1)
    quadSupConv (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (u 0) 1 0 = 0 ∧
      quadSupConv (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (u 0) 1
        (EuclideanSpace.single 0 2) < 0 ∧
      ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i, (0, X i) ∈ ellipticSuperjetClosure Set.univ (u i) 0) ∧
        -(((1 : ℝ)⁻¹ + ‖A‖) •
            (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)) ≤
          Matrix.blockDiagonal' X ∧
        Matrix.blockDiagonal' X ≤ A + (1 : ℝ) • (A ^ 2) := by
  intro u A; have hu_cont : ∀ i, Continuous (u i) := fun _ ↦ by fun_prop
  have hcb_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_closedBall 0 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 :=
    mem_closedBall_self zero_le_one
  have hu0_usc : UpperSemicontinuousOn (u 0) (closedBall 0 1) :=
    (hu_cont 0).upperSemicontinuous.upperSemicontinuousOn _
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · obtain ⟨y, _, hy_eq, _⟩ := exists_quadSupConv_eq ⟨0, h0_mem⟩ hcb_comp hu0_usc 1 0
    rw [hy_eq]; simp only [u]
    nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖]
  · simpa only [u, norm_zero, sq, mul_zero, neg_zero] using
      self_le_quadSupConv hcb_comp hu0_usc 1 h0_mem
  · obtain ⟨y, hy_mem, hy_eq, _⟩ :=
      exists_quadSupConv_eq ⟨0, h0_mem⟩ hcb_comp hu0_usc 1 (EuclideanSpace.single 0 2)
    rw [hy_eq]; have hy_norm : ‖y‖ ≤ 1 := by simpa [mem_closedBall] using hy_mem
    have he_norm : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hrev : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ ≤
        ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ) - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (EuclideanSpace.single (0 : Fin 2) (2 : ℝ) - y) y
    simp only [u]; nlinarith [sq_nonneg ‖y‖]
  · have hjet : (sigmaPack (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)), A) ∈
        ellipticSuperjet {z | ∀ i : Fin 2, sigmaUnpack z i ∈ (Set.univ : Set _)}
          (fun z ↦ ∑ i : Fin 2, u i (sigmaUnpack z i))
          (sigmaPack (0 : Fin 2 → EuclideanSpace ℝ (Fin 2))) := by
      refine mem_ellipticSuperjet_iff.mpr ⟨(Matrix.isSymm_one.smul (2 : ℝ)).neg,
        fun ε hε ↦ ⟨1, zero_lt_one, fun z _ _ ↦ ?_⟩⟩
      simp only [u, sigmaPack_zero, sub_zero, inner_zero_left, sigmaUnpack_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), neg_zero, Finset.sum_const_zero, zero_add]
      have hquad : z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = -2 * ‖z‖ ^ 2 := by
        simp only [A, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
          dotProduct_smul, smul_eq_mul]
        rw [show z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial]]
        ring
      have hsum_norm : ∑ i : Fin 2, -(‖sigmaUnpack z i‖ ^ 2) = -(‖z‖ ^ 2) := by
        rw [Finset.sum_neg_distrib, ← norm_sq_sigmaPack, sigmaPack_sigmaUnpack]
      rw [hquad, hsum_norm]; nlinarith [sq_nonneg ‖z‖]
    exact crandallIshii_elliptic_of_isOpen (fun _ ↦ isOpen_univ) (fun _ ↦ trivial)
      (fun i ↦ (hu_cont i).upperSemicontinuous.upperSemicontinuousOn _) hjet zero_lt_one

end Witness

end TauCeti.PDE
