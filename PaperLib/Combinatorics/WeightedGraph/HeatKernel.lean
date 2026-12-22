/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Covering
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.RealDeriv

/-!
# Normalized Laplacians, Spectral Transfer, and Heat Kernels on Weighted Graph Coverings

This module develops the $\ell^2(V; \mathbb{C})$ operator theory of normalized Laplacians and heat
kernels on general symmetric locally summable weighted graphs $(V, w)$ (allowing self-loops and
isolated vertices), together with fiber-summation intertwining identities, finite-fiber
eigenfunction pullbacks, continuous functional calculus intertwining, spectral inclusion and
strong-regular spectral equality, and singleton-fiber heat-kernel formulas across Chung–Yau
coverings of weighted graphs, extending Chung–Yau (1999) and Karlsson–Kashaeva (2025).

## Main declarations

- **Basis and matrix coefficients**: `WeightedGraph.deltaLp`, `WeightedGraph.opMatrixCoeff`,
  `WeightedGraph.hasSum_smul_deltaLp`, `WeightedGraph.hasSum_opMatrixCoeff_mul_apply`,
  `WeightedGraph.ext_opMatrixCoeff`, `WeightedGraph.hasSum_opMatrixCoeff_comp`.
- **Normalized adjacency and Laplacian**: `WeightedGraph.weightedDegree_pos_of_weight_ne_zero`,
  `WeightedGraph.normAdjOp`, `WeightedGraph.normLaplacian`, `WeightedGraph.isSelfAdjoint_normAdjOp`,
  `WeightedGraph.isSelfAdjoint_normLaplacian`.
- **Covering intertwining and pullbacks**: `WeightedGraph.IsCoveringWith.hasSum_fiber`,
  `WeightedGraph.hasSum_opMatrixCoeff_normLaplacian_fiber`, `WeightedGraph.coveringPullback`,
  `WeightedGraph.exists_const_coveringPullback`,
  `WeightedGraph.normLaplacian_comp_coveringPullback`,
  `WeightedGraph.normLaplacian_coveringPullback_eq_smul`, `WeightedGraph.coveringPullbackIsometry`,
  `WeightedGraph.hasSum_opMatrixCoeff_normLaplacian_pow_fiber`.
- **Heat operator and heat kernel**: `WeightedGraph.heatOp`, `WeightedGraph.heatKernel`,
  `WeightedGraph.hasDerivAt_heatOp`, `WeightedGraph.hasDerivAt_heatKernel`,
  `WeightedGraph.hasSum_heatKernel_fiber`, `WeightedGraph.heatKernel_eq_of_preimage_singleton`,
  `WeightedGraph.heatKernel_eq_inv_sqrt_card_of_preimage_singleton`.
- **Functional calculus and spectral transfer**:
  `WeightedGraph.cfc_normLaplacian_comp_coveringPullback`,
  `WeightedGraph.spectrum_normLaplacian_subset_of_isCovering`,
  `WeightedGraph.spectrum_normLaplacian_eq_of_coversStronglyRegularlyAt`,
  `WeightedGraph.spectrum_complex_normLaplacian_eq_of_coversStronglyRegularlyAt`.
- **Witnesses**: `WeightedGraph.exists_normLaplacian_ne_zero_fin2`,
  `WeightedGraph.exists_strongCovering_uneven_fibers_heatKernel`,
  `WeightedGraph.exists_spectrum_normLaplacian_ne_fin2`.

## References

- F. Chung and S.-T. Yau, *Coverings, heat kernels and spanning trees*, Electron. J. Combin. 6
  (1999), Research Paper 12.
- A. Karlsson and K. Kashaeva, *On the heat kernel of a Cayley graph of $\mathrm{PSL}_2\mathbb{Z}$*,
  arXiv:2506.02340 (2025).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace WeightedGraph

local notation "ℓ²(" V ")" => lp (fun _ : V ↦ ℂ) 2

/-! ### Standard Basis and Matrix Coefficients on $\ell^2(V; \mathbb{C})$ -/

section MatrixCoeff

variable {V : Type*}

private lemma lp_summable_norm_sq {E : V → Type*} [∀ v, NormedAddCommGroup (E v)] (f : lp E 2) :
    Summable (fun v : V ↦ ‖f v‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)

private lemma lp_norm_sq_eq_tsum {E : V → Type*} [∀ v, NormedAddCommGroup (E v)] (f : lp E 2) :
    ‖f‖ ^ 2 = ∑' v : V, ‖f v‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f

/-- The standard orthonormal basis vector $\delta_u \in \ell^2(V; \mathbb{C})$ supported at $u$. -/
noncomputable def deltaLp (u : V) : ℓ²(V) :=
  have := Classical.decEq V; lp.single 2 u (1 : ℂ)

lemma deltaLp_def [DecidableEq V] (u : V) : deltaLp u = lp.single 2 u (1 : ℂ) := by
  dsimp only [deltaLp]; congr 1; exact Subsingleton.elim _ _

@[simp, grind =] lemma deltaLp_apply [DecidableEq V] (u v : V) :
    deltaLp u v = if v = u then 1 else 0 := by rw [deltaLp_def, lp.single_apply, Pi.single_apply]

@[simp, grind =] lemma deltaLp_apply_self (u : V) : deltaLp u u = 1 := by classical simp

lemma deltaLp_apply_of_ne {u v : V} (h : v ≠ u) : deltaLp u v = 0 := by classical simp [h]

@[simp, grind =] lemma norm_deltaLp (u : V) : ‖deltaLp u‖ = 1 := by
  classical
  rw [deltaLp_def, lp.norm_single (E := fun _ : V ↦ ℂ) (p := 2) (by norm_num) u 1, norm_one]

lemma deltaLp_ne_zero (u : V) : deltaLp u ≠ 0 := fun h ↦ by simpa [h] using norm_deltaLp u

@[simp, grind =] lemma inner_deltaLp_left (u : V) (f : ℓ²(V)) : ⟪deltaLp u, f⟫_ℂ = f u := by
  classical simp [deltaLp_def, lp.inner_single_left]

@[simp, grind =] lemma inner_deltaLp_right (f : ℓ²(V)) (v : V) :
    ⟪f, deltaLp v⟫_ℂ = star (f v) := by classical simp [deltaLp_def, lp.inner_single_right]

/-- Unconditional norm expansion $f = \sum_{v \in V} f(v)\,\delta_v$ in $\ell^2(V; \mathbb{C})$. -/
theorem hasSum_smul_deltaLp (f : ℓ²(V)) : HasSum (fun v : V ↦ f v • deltaLp v) f := by
  classical
  refine (lp.hasSum_single (by simp) f).congr_fun fun v ↦ ?_
  ext w; simp [deltaLp_def, lp.single_apply, Pi.single_apply]

/-- The $(u, v)$ matrix coefficient $A(u, v) := \langle \delta_u, A \delta_v \rangle_{\mathbb{C}}$
of a bounded linear operator $A$ on $\ell^2(V; \mathbb{C})$. -/
noncomputable def opMatrixCoeff (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) : ℂ :=
  ⟪deltaLp u, A (deltaLp v)⟫_ℂ

lemma opMatrixCoeff_def (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff A u v = ⟪deltaLp u, A (deltaLp v)⟫_ℂ := rfl

/-- Pointwise evaluation characterization $A(u, v) = (A \delta_v)(u)$. -/
theorem opMatrixCoeff_eq_apply (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff A u v = A (deltaLp v) u := inner_deltaLp_left u (A (deltaLp v))

@[simp, grind =] lemma opMatrixCoeff_zero (u v : V) :
    opMatrixCoeff (0 : ℓ²(V) →L[ℂ] ℓ²(V)) u v = 0 := by simp [opMatrixCoeff_eq_apply]

@[simp, grind =] lemma opMatrixCoeff_id [DecidableEq V] (u v : V) :
    opMatrixCoeff (ContinuousLinearMap.id ℂ ℓ²(V)) u v = if u = v then 1 else 0 := by
  simp [opMatrixCoeff_eq_apply]

@[simp, grind =] lemma opMatrixCoeff_one [DecidableEq V] (u v : V) :
    opMatrixCoeff (1 : ℓ²(V) →L[ℂ] ℓ²(V)) u v = if u = v then 1 else 0 := opMatrixCoeff_id u v

lemma opMatrixCoeff_one_self (u : V) : opMatrixCoeff (1 : ℓ²(V) →L[ℂ] ℓ²(V)) u u = 1 := by
  classical simp

lemma opMatrixCoeff_one_of_ne {u v : V} (h : u ≠ v) :
    opMatrixCoeff (1 : ℓ²(V) →L[ℂ] ℓ²(V)) u v = 0 := by classical simp [h]

@[simp, grind =] lemma opMatrixCoeff_add (A B : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff (A + B) u v = opMatrixCoeff A u v + opMatrixCoeff B u v := by
  simp [opMatrixCoeff_eq_apply]

@[simp, grind =] lemma opMatrixCoeff_sub (A B : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff (A - B) u v = opMatrixCoeff A u v - opMatrixCoeff B u v := by
  simp [opMatrixCoeff_eq_apply]

@[simp, grind =] lemma opMatrixCoeff_neg (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff (-A) u v = -opMatrixCoeff A u v := by simp [opMatrixCoeff_eq_apply]

@[simp, grind =] lemma opMatrixCoeff_smul (c : ℂ) (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff (c • A) u v = c * opMatrixCoeff A u v := by simp [opMatrixCoeff_eq_apply]

/-- Matrix coefficients of the Hilbert-space adjoint satisfy $A^*(u, v) = \overline{A(v, u)}$. -/
theorem opMatrixCoeff_adjoint (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    opMatrixCoeff (ContinuousLinearMap.adjoint A) u v = star (opMatrixCoeff A v u) := by
  rw [opMatrixCoeff_def, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    opMatrixCoeff_def]; rfl

/-- Every matrix coefficient of $A$ is bounded in norm by $\Vert A \Vert$. -/
theorem norm_opMatrixCoeff_le (A : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) : ‖opMatrixCoeff A u v‖ ≤ ‖A‖ := by
  simpa [opMatrixCoeff_def, norm_deltaLp] using
    (norm_inner_le_norm (𝕜 := ℂ) (deltaLp u) (A (deltaLp v))).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm (deltaLp v)) (norm_nonneg _))

/-- Unconditional matrix-coefficient expansion $(A f)(u) = \sum_{v \in V} A(u, v)\,f(v)$. -/
theorem hasSum_opMatrixCoeff_mul_apply (A : ℓ²(V) →L[ℂ] ℓ²(V)) (f : ℓ²(V)) (u : V) :
    HasSum (fun v : V ↦ opMatrixCoeff A u v * f v) (A f u) := by
  let ev : ℓ²(V) →L[ℂ] ℂ := (innerSL ℂ (deltaLp u)).comp A
  have hmap := (hasSum_smul_deltaLp f).map ev ev.continuous
  rw [show ev f = A f u from inner_deltaLp_left u (A f)] at hmap
  refine hmap.congr_fun fun v ↦ ?_
  change opMatrixCoeff A u v * f v = ⟪deltaLp u, A (f v • deltaLp v)⟫_ℂ
  rw [map_smul, inner_smul_right, opMatrixCoeff_def, mul_comm]

/-- Series-sum form of $(A f)(u) = \sum_{v \in V} A(u, v)\,f(v)$. -/
theorem tsum_opMatrixCoeff_mul_apply (A : ℓ²(V) →L[ℂ] ℓ²(V)) (f : ℓ²(V)) (u : V) :
    (∑' v : V, opMatrixCoeff A u v * f v) = A f u :=
  (hasSum_opMatrixCoeff_mul_apply A f u).tsum_eq

/-- Bounded operators on $\ell^2(V; \mathbb{C})$ with equal matrix coefficients are equal. -/
theorem ext_opMatrixCoeff {A B : ℓ²(V) →L[ℂ] ℓ²(V)}
    (h : ∀ u v, opMatrixCoeff A u v = opMatrixCoeff B u v) : A = B := by
  ext f u; rw [← tsum_opMatrixCoeff_mul_apply A f u, ← tsum_opMatrixCoeff_mul_apply B f u]
  simp_rw [h]

/-- Matrix multiplication law $(A B)(u, v) = \sum_{z \in V} A(u, z)\,B(z, v)$. -/
theorem hasSum_opMatrixCoeff_comp (A B : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    HasSum (fun z : V ↦ opMatrixCoeff A u z * opMatrixCoeff B z v) (opMatrixCoeff (A * B) u v) := by
  simpa [opMatrixCoeff_eq_apply] using hasSum_opMatrixCoeff_mul_apply A (B (deltaLp v)) u

/-- Series-sum form of $(A B)(u, v) = \sum_{z \in V} A(u, z)\,B(z, v)$. -/
theorem tsum_opMatrixCoeff_comp (A B : ℓ²(V) →L[ℂ] ℓ²(V)) (u v : V) :
    (∑' z : V, opMatrixCoeff A u z * opMatrixCoeff B z v) = opMatrixCoeff (A * B) u v :=
  (hasSum_opMatrixCoeff_comp A B u v).tsum_eq

end MatrixCoeff

/-! ### Normalized Adjacency and Normalized Laplacian Operators on $\ell^2(V; \mathbb{C})$ -/

section NormalizedLaplacian

variable {V : Type*}

/-- If $w(u, v) \ne 0$ for a symmetric locally summable weight $w$, then both endpoints $u$ and $v$
have strictly positive weighted degrees. -/
theorem weightedDegree_pos_of_weight_ne_zero {w : V → V → ℝ} (hw : IsSymmWeight w) {u v : V}
    (huv : w u v ≠ 0) : 0 < weightedDegree w u ∧ 0 < weightedDegree w v := by
  have hpos : 0 < w u v := lt_of_le_of_ne (hw.nonneg u v) huv.symm
  exact ⟨hpos.trans_le (hw.le_weightedDegree u v),
    (hw.symm u v ▸ hpos).trans_le (hw.le_weightedDegree v u)⟩

/-- If $u$ has zero weighted degree under $w$, then $w(u, v) = 0$ and $w(v, u) = 0$ for all $v$. -/
theorem weight_eq_zero_of_weightedDegree_eq_zero {w : V → V → ℝ} (hw : IsSymmWeight w) {u : V}
    (hu : weightedDegree w u = 0) (v : V) : w u v = 0 ∧ w v u = 0 := by
  have huv : w u v = 0 := by
    by_contra hne; exact ((weightedDegree_pos_of_weight_ne_zero hw hne).1.ne' hu).elim
  exact ⟨huv, (hw.symm v u).trans huv⟩

private lemma summable_weight_div_deg_mul_norm_sq {w : V → V → ℝ} (hw : IsSymmWeight w)
    (f : ℓ²(V)) (u : V) :
    Summable (fun v : V ↦ (w u v / weightedDegree w v) * ‖f v‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (div_nonneg (hw.nonneg u v) (weightedDegree_nonneg_of_isSymmWeight hw v))
      (sq_nonneg _))
    (fun v ↦ mul_le_of_le_one_left (sq_nonneg _) (by
      by_cases hdv : 0 < weightedDegree w v
      · exact (div_le_one hdv).mpr (hw.symm u v ▸ hw.le_weightedDegree v u)
      · simp [le_antisymm (not_lt.mp hdv) (weightedDegree_nonneg_of_isSymmWeight hw v)]))
    (lp_summable_norm_sq f)

private lemma summable_and_tsum_sq_normAdjTerm {w : V → V → ℝ} (hw : IsSymmWeight w)
    (f : ℓ²(V)) (u : V) :
    Summable (fun v : V ↦ (w u v / Real.sqrt (weightedDegree w u * weightedDegree w v)) * ‖f v‖) ∧
      (∑' v : V, (w u v / Real.sqrt (weightedDegree w u * weightedDegree w v)) * ‖f v‖) ^ 2 ≤
        ∑' v : V, (w u v / weightedDegree w v) * ‖f v‖ ^ 2 := by
  let K : V → ℝ := fun v ↦ w u v / Real.sqrt (weightedDegree w u * weightedDegree w v)
  by_cases hdu : 0 < weightedDegree w u
  · have ha : Summable (fun v : V ↦ ‖Real.sqrt (w u v / weightedDegree w u)‖ ^ 2) :=
      ((hw.summable u).div_const _).congr fun v ↦ by
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hw.nonneg u v) hdu.le)]
    have hb : Summable (fun v : V ↦ ‖Real.sqrt (w u v / weightedDegree w v) * ‖f v‖‖ ^ 2) :=
      (summable_weight_div_deg_mul_norm_sq hw f u).congr fun v ↦ by
        rw [Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (div_nonneg (hw.nonneg u v) (weightedDegree_nonneg_of_isSymmWeight hw v))]
    let a : lp (fun _ : V ↦ ℝ) 2 := ⟨fun v ↦ Real.sqrt (w u v / weightedDegree w u),
      memℓp_gen (by simpa using ha)⟩
    let b : lp (fun _ : V ↦ ℝ) 2 := ⟨fun v ↦ Real.sqrt (w u v / weightedDegree w v) * ‖f v‖,
      memℓp_gen (by simpa using hb)⟩
    have hterm : ∀ v : V, ‖a v‖ * ‖b v‖ = K v * ‖f v‖ := fun v ↦ by
      change ‖Real.sqrt (w u v / weightedDegree w u)‖ *
          ‖Real.sqrt (w u v / weightedDegree w v) * ‖f v‖‖ = _
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        ← mul_assoc, Real.sqrt_div (hw.nonneg u v), Real.sqrt_div (hw.nonneg u v),
        div_mul_div_comm, Real.mul_self_sqrt (hw.nonneg u v), ← Real.sqrt_mul hdu.le]
    have hH := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) a b
    refine ⟨hH.1.congr hterm, ?_⟩
    have ha_sq : ‖a‖ ^ 2 = 1 := by
      rw [lp_norm_sq_eq_tsum a, show (fun v ↦ ‖a v‖ ^ 2) = fun v ↦ w u v / weightedDegree w u from
        funext fun v ↦ (Real.norm_eq_abs (a v) ▸ sq_abs (a v)).trans
          (Real.sq_sqrt (div_nonneg (hw.nonneg u v) hdu.le)),
        tsum_div_const, ← weightedDegree_def, div_self hdu.ne']
    have hb_sq : ‖b‖ ^ 2 = ∑' v : V, (w u v / weightedDegree w v) * ‖f v‖ ^ 2 :=
      (lp_norm_sq_eq_tsum b).trans <| tsum_congr fun v ↦ by
        change ‖Real.sqrt (w u v / weightedDegree w v) * ‖f v‖‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (div_nonneg (hw.nonneg u v) (weightedDegree_nonneg_of_isSymmWeight hw v))]
    have hle : (∑' v : V, K v * ‖f v‖) ≤ ‖a‖ * ‖b‖ :=
      (le_of_eq (tsum_congr fun v ↦ (hterm v).symm)).trans hH.2
    have hnn : 0 ≤ ∑' v : V, K v * ‖f v‖ := tsum_nonneg fun v ↦
      mul_nonneg (div_nonneg (hw.nonneg u v) (Real.sqrt_nonneg _)) (norm_nonneg (f v))
    exact (pow_le_pow_left₀ hnn hle 2).trans_eq (by rw [mul_pow, ha_sq, one_mul, hb_sq])
  · have hu0 := le_antisymm (not_lt.mp hdu) (weightedDegree_nonneg_of_isSymmWeight hw u)
    simp [fun v ↦ (weight_eq_zero_of_weightedDegree_eq_zero hw hu0 v).1]

/-- Absolute summability of $\sum_{v \in V} \frac{w(u, v)}{\sqrt{d_u d_v}} f(v)$ for every
$f \in \ell^2(V; \mathbb{C})$. -/
theorem summable_normAdjTerm {w : V → V → ℝ} (hw : IsSymmWeight w) (f : ℓ²(V)) (u : V) :
    Summable (fun v : V ↦
      ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) * f v) :=
  Summable.of_norm_bounded (summable_and_tsum_sq_normAdjTerm hw f u).1 fun v ↦ by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hw.nonneg u v) (Real.sqrt_nonneg _))]

private lemma sum_norm_normAdjFun_sq_le {w : V → V → ℝ} (hw : IsSymmWeight w) (f : ℓ²(V))
    (s : Finset V) :
    ∑ u ∈ s, ‖∑' v : V, ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) *
      f v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hpt : ∀ u : V,
      ‖∑' v : V, ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) *
        f v‖ ^ 2 ≤ ∑' v : V, (w u v / weightedDegree w v) * ‖f v‖ ^ 2 := fun u ↦ by
    have hnorm := (norm_tsum_le_tsum_norm (summable_normAdjTerm hw f u).norm).trans_eq <|
      tsum_congr fun v ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (hw.nonneg u v) (Real.sqrt_nonneg _))]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (summable_and_tsum_sq_normAdjTerm hw f u).2
  refine (Finset.sum_le_sum fun u _ ↦ hpt u).trans <|
    (Summable.tsum_finsetSum fun u _ ↦ summable_weight_div_deg_mul_norm_sq hw f u).symm.trans_le <|
      (Summable.tsum_le_tsum (fun v ↦ ?_)
        (summable_sum fun u _ ↦ summable_weight_div_deg_mul_norm_sq hw f u)
        (lp_summable_norm_sq f)).trans_eq (lp_norm_sq_eq_tsum f).symm
  rw [← Finset.sum_mul, ← Finset.sum_div]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  by_cases hdv : 0 < weightedDegree w v
  · rw [div_le_one hdv, Finset.sum_congr rfl fun u _ ↦ hw.symm u v, weightedDegree_def]
    exact (hw.summable v).sum_le_tsum s fun u _ ↦ hw.nonneg v u
  · simp [le_antisymm (not_lt.mp hdv) (weightedDegree_nonneg_of_isSymmWeight hw v)]

/-- The bounded normalized adjacency operator $P_w$ on $\ell^2(V; \mathbb{C})$ acting by
$(P_w f)(u) = \sum_{v \in V} \frac{w(u, v)}{\sqrt{d_u d_v}} f(v)$ (vanishing where $d_u = 0$). -/
noncomputable def normAdjOp (w : V → V → ℝ) (hw : IsSymmWeight w) : ℓ²(V) →L[ℂ] ℓ²(V) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun u ↦ ∑' v : V,
          ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) * f v,
          memℓp_gen' (C := ‖f‖ ^ 2) fun s ↦ by simpa using sum_norm_normAdjFun_sq_le hw f s⟩
      map_add' := fun f g ↦ by
        ext u; change (∑' v : V, _ * (f v + g v)) = _; simp_rw [mul_add]
        exact (summable_normAdjTerm hw f u).tsum_add (summable_normAdjTerm hw g u)
      map_smul' := fun c f ↦ by
        ext u; change (∑' v : V, _ * (c * f v)) = c * ∑' v : V, _; simp_rw [mul_left_comm _ c _]
        exact (summable_normAdjTerm hw f u).tsum_const_smul c }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by simp : 0 < (2 : ℝ≥0∞).toReal) (norm_nonneg f) fun s ↦ by
        simpa using sum_norm_normAdjFun_sq_le hw f s

lemma normAdjOp_def (w : V → V → ℝ) (hw : IsSymmWeight w) (f : ℓ²(V)) (u : V) :
    normAdjOp w hw f u =
      ∑' v : V, ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) * f v := rfl

@[simp, grind =] theorem normAdjOp_apply (w : V → V → ℝ) (hw : IsSymmWeight w) (f : ℓ²(V))
    (u : V) : normAdjOp w hw f u =
      ∑' v : V, ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) * f v := rfl

/-- At an isolated vertex with zero weighted degree, `normAdjOp` evaluates to $0$. -/
theorem normAdjOp_apply_eq_zero_of_weightedDegree_eq_zero {w : V → V → ℝ} (hw : IsSymmWeight w)
    {u : V} (hu : weightedDegree w u = 0) (f : ℓ²(V)) : normAdjOp w hw f u = 0 := by
  simp [normAdjOp_apply, fun v ↦ (weight_eq_zero_of_weightedDegree_eq_zero hw hu v).1]

/-- `normAdjOp` is a contraction ($\Vert P_w \Vert \le 1$) on $\ell^2(V; \mathbb{C})$. -/
theorem norm_normAdjOp_le_one (w : V → V → ℝ) (hw : IsSymmWeight w) : ‖normAdjOp w hw‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =] theorem opMatrixCoeff_normAdjOp (w : V → V → ℝ) (hw : IsSymmWeight w)
    (u v : V) : opMatrixCoeff (normAdjOp w hw) u v =
      (w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) := by
  rw [opMatrixCoeff_eq_apply, normAdjOp_apply,
    tsum_eq_single v fun z hzv ↦ by rw [deltaLp_apply_of_ne hzv, mul_zero]]; simp

/-- Symmetry of the matrix coefficients of `normAdjOp`. -/
theorem opMatrixCoeff_normAdjOp_symm (w : V → V → ℝ) (hw : IsSymmWeight w) (u v : V) :
    opMatrixCoeff (normAdjOp w hw) u v = opMatrixCoeff (normAdjOp w hw) v u := by
  rw [opMatrixCoeff_normAdjOp, opMatrixCoeff_normAdjOp, hw.symm u v,
    mul_comm (weightedDegree w u) (weightedDegree w v)]

/-- `normAdjOp` is self-adjoint on $\ell^2(V; \mathbb{C})$. -/
theorem isSelfAdjoint_normAdjOp (w : V → V → ℝ) (hw : IsSymmWeight w) :
    IsSelfAdjoint (normAdjOp w hw) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ext_opMatrixCoeff fun u v ↦ ?_
  rw [opMatrixCoeff_adjoint, opMatrixCoeff_normAdjOp_symm w hw v u, opMatrixCoeff_normAdjOp,
    Complex.star_def, Complex.conj_ofReal]

/-- The bounded normalized Laplacian $\mathcal{L}_w = I - P_w$ on $\ell^2(V; \mathbb{C})$, with
matrix coefficients $\mathcal{L}_w(u, v) = \delta_{u, v} - \frac{w(u, v)}{\sqrt{d_u d_v}}$. -/
noncomputable def normLaplacian (w : V → V → ℝ) (hw : IsSymmWeight w) : ℓ²(V) →L[ℂ] ℓ²(V) :=
  ContinuousLinearMap.id ℂ ℓ²(V) - normAdjOp w hw

lemma normLaplacian_def (w : V → V → ℝ) (hw : IsSymmWeight w) :
    normLaplacian w hw = ContinuousLinearMap.id ℂ ℓ²(V) - normAdjOp w hw := rfl

@[simp, grind =] theorem normLaplacian_apply (w : V → V → ℝ) (hw : IsSymmWeight w) (f : ℓ²(V))
    (u : V) : normLaplacian w hw f u = f u - ∑' v : V,
      ((w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) : ℂ) * f v := rfl

/-- The normalized Laplacian satisfies $\Vert \mathcal{L}_w \Vert \le 2$ on
$\ell^2(V; \mathbb{C})$. -/
theorem norm_normLaplacian_le_two (w : V → V → ℝ) (hw : IsSymmWeight w) :
    ‖normLaplacian w hw‖ ≤ 2 :=
  (norm_sub_le _ _).trans <|
    (add_le_add ContinuousLinearMap.norm_id_le (norm_normAdjOp_le_one w hw)).trans_eq
      one_add_one_eq_two

@[simp, grind =] theorem opMatrixCoeff_normLaplacian [DecidableEq V] (w : V → V → ℝ)
    (hw : IsSymmWeight w) (u v : V) : opMatrixCoeff (normLaplacian w hw) u v =
      (if u = v then 1 else 0) -
        (w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) := by
  rw [normLaplacian_def, opMatrixCoeff_sub, opMatrixCoeff_id, opMatrixCoeff_normAdjOp]

theorem opMatrixCoeff_normLaplacian_self (w : V → V → ℝ) (hw : IsSymmWeight w) (u : V) :
    opMatrixCoeff (normLaplacian w hw) u u = 1 - (w u u / weightedDegree w u : ℝ) := by
  classical
  have hnn := weightedDegree_nonneg_of_isSymmWeight hw u
  simp [opMatrixCoeff_normLaplacian, Real.sqrt_mul_self hnn]

theorem opMatrixCoeff_normLaplacian_of_ne (w : V → V → ℝ) (hw : IsSymmWeight w) {u v : V}
    (h : u ≠ v) : opMatrixCoeff (normLaplacian w hw) u v =
      -(w u v / Real.sqrt (weightedDegree w u * weightedDegree w v) : ℝ) := by
  classical simp [opMatrixCoeff_normLaplacian, h]

/-- Symmetry of the matrix coefficients of `normLaplacian`. -/
theorem opMatrixCoeff_normLaplacian_symm (w : V → V → ℝ) (hw : IsSymmWeight w) (u v : V) :
    opMatrixCoeff (normLaplacian w hw) u v = opMatrixCoeff (normLaplacian w hw) v u := by
  classical
  rw [opMatrixCoeff_normLaplacian, opMatrixCoeff_normLaplacian, eq_comm (a := u) (b := v),
    hw.symm u v, mul_comm (weightedDegree w u) (weightedDegree w v)]

/-- The normalized Laplacian `normLaplacian` is self-adjoint on $\ell^2(V; \mathbb{C})$. -/
theorem isSelfAdjoint_normLaplacian (w : V → V → ℝ) (hw : IsSymmWeight w) :
    IsSelfAdjoint (normLaplacian w hw) :=
  (IsSelfAdjoint.one _).sub (isSelfAdjoint_normAdjOp w hw)

end NormalizedLaplacian

/-! ### Normalized Laplacians and Eigenfunction Pullbacks on Coverings -/

section CoveringLaplacian

private lemma sqrt_lam_div_mul {V : Type*} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v) (a b c : V) :
    Real.sqrt (lam a / lam b) * Real.sqrt (lam c / lam a) = Real.sqrt (lam c / lam b) := by
  rw [Real.sqrt_div (hpos a).le, Real.sqrt_div (hpos c).le, Real.sqrt_div (hpos c).le,
    div_mul_div_cancel₀' (Real.sqrt_ne_zero'.mpr (hpos a))]

private lemma tsum_subtype_eq_sum_toFinset_aux {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) : (∑' x : s, f x) = ∑ x ∈ hs.toFinset, f x :=
  ((Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset.symm).tsum_eq
    (fun x : ↑hs.toFinset ↦ f x)).trans (Finset.tsum_subtype hs.toFinset f)

private def HasFiberSum {V_tilde V : Type*} (π : V_tilde → V) (lam : V → ℝ)
    (A_tilde : ℓ²(V_tilde) →L[ℂ] ℓ²(V_tilde)) (A : ℓ²(V) →L[ℂ] ℓ²(V)) : Prop :=
  ∀ (u : V) (y : V_tilde),
    HasSum (fun x : π ⁻¹' {u} ↦ opMatrixCoeff A_tilde (x : V_tilde) y)
      ((Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff A u (π y))

section InfiniteFiber

variable {V_tilde V : Type*} {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
  {π : V_tilde → V} {lam : V → ℝ}

/-- Unconditional left-fiber `HasSum` form of the Chung–Yau covering identity. -/
theorem IsCoveringWith.hasSum_fiber (hcov : IsCoveringWith w_tilde w π lam)
    (hw_tilde : IsSymmWeight w_tilde) (u : V) (y : V_tilde) :
    HasSum (fun x : π ⁻¹' {u} ↦ w_tilde x y) (lam (π y) * w u (π y)) :=
  hcov.tsum_fiber_eq u y ▸ (hw_tilde.summable_fiber π u y).hasSum

/-- Unconditional right-fiber `HasSum` form of the Chung–Yau covering identity. -/
theorem IsCoveringWith.hasSum_fiber_right (hcov : IsCoveringWith w_tilde w π lam)
    (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w) (x : V_tilde) (v : V) :
    HasSum (fun y : π ⁻¹' {v} ↦ w_tilde x y) (lam (π x) * w (π x) v) :=
  hcov.tsum_fiber_right_eq hw_tilde hw x v ▸ (hw_tilde.summable_fiber_right π x v).hasSum

private lemma hasFiberSum_one (hcov : IsCoveringWith w_tilde w π lam) :
    HasFiberSum π lam 1 1 := fun u y ↦ by
  by_cases hy : u = π y
  · subst hy
    rw [div_self (hcov.lam_pos (π y)).ne', Real.sqrt_one, Complex.ofReal_one, one_mul,
      opMatrixCoeff_one_self, ← opMatrixCoeff_one_self (V := V_tilde) y]
    exact hasSum_single (⟨y, rfl⟩ : π ⁻¹' {π y}) fun z hz ↦
      opMatrixCoeff_one_of_ne fun h ↦ hz (Subtype.ext h)
  · rw [opMatrixCoeff_one_of_ne hy, mul_zero]
    exact hasSum_zero.congr_fun fun x ↦
      opMatrixCoeff_one_of_ne fun hxy ↦ hy (x.property.symm.trans (congrArg π hxy))

private lemma hasFiberSum_normAdjOp (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) :
    HasFiberSum π lam (normAdjOp w_tilde hw_tilde) (normAdjOp w hw) := fun u y ↦ by
  have h1 := (hcov.hasSum_fiber hw_tilde u y).div_const
    (Real.sqrt (lam u * weightedDegree w u * (lam (π y) * weightedDegree w (π y))))
  have hlu := hcov.lam_pos u; have hly := hcov.lam_pos (π y)
  have hrhs : lam (π y) * w u (π y) /
      Real.sqrt (lam u * weightedDegree w u * (lam (π y) * weightedDegree w (π y))) =
      Real.sqrt (lam (π y) / lam u) *
        (w u (π y) / Real.sqrt (weightedDegree w u * weightedDegree w (π y))) := by
    rw [show lam u * weightedDegree w u * (lam (π y) * weightedDegree w (π y)) =
        (lam u * lam (π y)) * (weightedDegree w u * weightedDegree w (π y)) by ring,
      Real.sqrt_mul (mul_pos hlu hly).le, ← div_mul_div_comm]
    congr 1; rw [Real.sqrt_mul hlu.le, Real.sqrt_div hly.le]
    field_simp [Real.sqrt_ne_zero'.mpr hlu, Real.sqrt_ne_zero'.mpr hly]
    exact (Real.sq_sqrt hly.le).symm
  rw [hrhs] at h1
  have hc := (h1.congr_fun fun x : π ⁻¹' {u} ↦
    show w_tilde x y / Real.sqrt (weightedDegree w_tilde x * weightedDegree w_tilde y) = _ by
      rw [weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov x,
        weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov y, x.property]).map
    Complex.ofRealCLM Complex.ofRealCLM.continuous
  have ht : Complex.ofRealCLM (Real.sqrt (lam (π y) / lam u) *
      (w u (π y) / Real.sqrt (weightedDegree w u * weightedDegree w (π y)))) =
      (Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (normAdjOp w hw) u (π y) := by
    simp [opMatrixCoeff_normAdjOp]
  rw [ht] at hc
  exact hc.congr_fun fun x ↦ opMatrixCoeff_normAdjOp w_tilde hw_tilde (x : V_tilde) y

/-- **Covering identity for the normalized Laplacian**: for any covering
$\pi : (\tilde{V}, \tilde{w}) \to (V, w)$ with scaling function $\lambda$ (allowing infinite
fibers), $\sum_{x \in \pi^{-1}(u)} \tilde{\mathcal{L}}(x, y) =
\sqrt{\lambda(\pi(y)) / \lambda(u)}\,\mathcal{L}(u, \pi(y))$. -/
theorem hasSum_opMatrixCoeff_normLaplacian_fiber (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (u : V) (y : V_tilde) :
    HasSum (fun x : π ⁻¹' {u} ↦ opMatrixCoeff (normLaplacian w_tilde hw_tilde) x y)
      ((Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (normLaplacian w hw) u (π y)) := by
  have hsub := (hasFiberSum_one hcov u y).sub (hasFiberSum_normAdjOp hw_tilde hw hcov u y)
  rw [← mul_sub, ← opMatrixCoeff_sub] at hsub
  exact hsub.congr_fun fun x ↦ opMatrixCoeff_sub _ _ (x : V_tilde) y

/-- Series-sum form of `hasSum_opMatrixCoeff_normLaplacian_fiber`. -/
theorem tsum_opMatrixCoeff_normLaplacian_fiber (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (u : V) (y : V_tilde) :
    (∑' x : π ⁻¹' {u}, opMatrixCoeff (normLaplacian w_tilde hw_tilde) x y) =
      (Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (normLaplacian w hw) u (π y) :=
  (hasSum_opMatrixCoeff_normLaplacian_fiber hw_tilde hw hcov u y).tsum_eq

/-- Right-fiber `HasSum` identity for the normalized Laplacian across a covering. -/
theorem hasSum_opMatrixCoeff_normLaplacian_fiber_right (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (x : V_tilde) (v : V) :
    HasSum (fun y : π ⁻¹' {v} ↦ opMatrixCoeff (normLaplacian w_tilde hw_tilde) x y)
      ((Real.sqrt (lam (π x) / lam v) : ℂ) * opMatrixCoeff (normLaplacian w hw) (π x) v) := by
  rw [opMatrixCoeff_normLaplacian_symm w hw (π x) v]
  exact (hasSum_opMatrixCoeff_normLaplacian_fiber hw_tilde hw hcov v x).congr_fun fun y ↦
    opMatrixCoeff_normLaplacian_symm w_tilde hw_tilde x y

end InfiniteFiber

section Pullback

variable {V_tilde V : Type*} {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
  {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
  (hconn : (loopFreeSupportGraph w hw).Connected) (hcov : IsCoveringWith w_tilde w π lam)
  (hfin : ∀ v : V, (π ⁻¹' {v}).Finite)

include hw_tilde hw hconn hcov hfin in
private lemma hasSum_coveringPullback_norm_sq (f : ℓ²(V)) :
    Summable (fun x : V_tilde ↦ ‖(Real.sqrt (lam (π x)) : ℂ) * f (π x)‖ ^ 2) ∧
      ∀ v₀ : V, (∑' x : V_tilde, ‖(Real.sqrt (lam (π x)) : ℂ) * f (π x)‖ ^ 2) =
        ((Nat.card (π ⁻¹' {v₀}) : ℝ) * lam v₀) * ‖f‖ ^ 2 := by
  obtain ⟨v₁⟩ := hconn.nonempty
  let g : V_tilde → ℝ := fun x ↦ ‖(Real.sqrt (lam (π x)) : ℂ) * f (π x)‖ ^ 2
  have hfib_eq : ∀ v : V, (∑' x : π ⁻¹' {v}, g x) =
      ((Nat.card (π ⁻¹' {v₁}) : ℝ) * lam v₁) * ‖f v‖ ^ 2 := fun v ↦ by
    rw [tsum_subtype_eq_sum_toFinset_aux (hfin v) g,
      Finset.sum_congr rfl fun x hx ↦ by
        have hπx : π x = v := by simpa using (hfin v).mem_toFinset.mp hx
        change ‖(Real.sqrt (lam (π x)) : ℂ) * f (π x)‖ ^ 2 = lam v * ‖f v‖ ^ 2
        rw [hπx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (hcov.lam_pos v).le],
      Finset.sum_const, nsmul_eq_mul, ← Nat.card_eq_card_finite_toFinset (hfin v), ← mul_assoc,
      card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hconn hfin v v₁]
  have hg_sum : Summable g := by
    rw [summable_partition (s := fun v : V ↦ π ⁻¹' {v}) (fun _ ↦ sq_nonneg _)
      (fun x ↦ ⟨π x, rfl, fun _ hv ↦ hv.symm⟩)]
    refine ⟨fun v ↦ ?_, ((lp_summable_norm_sq f).mul_left _).congr fun v ↦ (hfib_eq v).symm⟩
    exact ((Equiv.subtypeEquivRight fun _ ↦ (hfin v).mem_toFinset.symm).summable_iff
      (f := fun x : ↑(hfin v).toFinset ↦ g x)).mpr Summable.of_finite
  refine ⟨hg_sum, fun v₀ ↦ ?_⟩
  rw [← (hg_sum.hasSum.tsum_fiberwise π).tsum_eq]
  refine (tsum_congr fun v ↦ (hfib_eq v).trans ?_).trans
    (tsum_mul_left.trans (by rw [lp_norm_sq_eq_tsum f]))
  rw [card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hconn hfin v₁ v₀]

/-- The weighted pullback operator $(J_\pi f)(x) := \sqrt{\lambda(\pi(x))}\,f(\pi(x))$ from
$\ell^2(V; \mathbb{C})$ into $\ell^2(\tilde{V}; \mathbb{C})$ for a finite-fiber covering. -/
noncomputable def coveringPullback : ℓ²(V) →L[ℂ] ℓ²(V_tilde) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ (Real.sqrt (lam (π x)) : ℂ) * f (π x),
          memℓp_gen (by
            simpa using (hasSum_coveringPullback_norm_sq hw_tilde hw hconn hcov hfin f).1)⟩
      map_add' := fun f g ↦ by ext x; exact mul_add _ (f (π x)) (g (π x))
      map_smul' := fun c f ↦ by ext x; exact mul_left_comm _ c (f (π x)) }
    (⨆ v : V, Real.sqrt ((Nat.card (π ⁻¹' {v}) : ℝ) * lam v))
    fun f ↦ by
      have : Nonempty V := hconn.nonempty
      obtain ⟨v₀⟩ := hconn.nonempty
      rw [show (fun v : V ↦ Real.sqrt ((Nat.card (π ⁻¹' {v}) : ℝ) * lam v)) =
          fun _ : V ↦ Real.sqrt ((Nat.card (π ⁻¹' {v₀}) : ℝ) * lam v₀) from funext fun v ↦
        congrArg Real.sqrt (card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hconn hfin v v₀),
        ciSup_const]
      refine lp.norm_le_of_tsum_le (by simp : 0 < (2 : ℝ≥0∞).toReal)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hcov.lam_pos v₀).le)]
      exact le_of_eq ((hasSum_coveringPullback_norm_sq hw_tilde hw hconn hcov hfin f).2 v₀)

lemma coveringPullback_def (f : ℓ²(V)) (x : V_tilde) :
    coveringPullback hw_tilde hw hconn hcov hfin f x = (Real.sqrt (lam (π x)) : ℂ) * f (π x) := rfl

@[simp, grind =] theorem coveringPullback_apply (f : ℓ²(V)) (x : V_tilde) :
    coveringPullback hw_tilde hw hconn hcov hfin f x = (Real.sqrt (lam (π x)) : ℂ) * f (π x) := rfl

/-- Norm-square identity $\Vert J_\pi f \Vert^2 = |\pi^{-1}(v_0)|\,\lambda(v_0)\,\Vert f \Vert^2$.
-/
theorem norm_coveringPullback_sq_eq (v₀ : V) (f : ℓ²(V)) :
    ‖coveringPullback hw_tilde hw hconn hcov hfin f‖ ^ 2 =
      ((Nat.card (π ⁻¹' {v₀}) : ℝ) * lam v₀) * ‖f‖ ^ 2 :=
  (lp_norm_sq_eq_tsum (coveringPullback hw_tilde hw hconn hcov hfin f)).trans
    ((hasSum_coveringPullback_norm_sq hw_tilde hw hconn hcov hfin f).2 v₀)

/-- There exists $c > 0$ such that $\lambda(v) = c / |\pi^{-1}(v)|$ for all $v$ and
$\Vert J_\pi f \Vert^2 = c\,\Vert f \Vert^2$ for all $f \in \ell^2(V; \mathbb{C})$. -/
theorem exists_const_coveringPullback :
    ∃ c > 0, (∀ v : V, lam v = c / (Nat.card (π ⁻¹' {v}) : ℝ)) ∧
      ∀ f : ℓ²(V), ‖coveringPullback hw_tilde hw hconn hcov hfin f‖ ^ 2 = c * ‖f‖ ^ 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨c, hcpos, hlam⟩ := exists_const_lam_eq_div_card_of_connected hw_tilde hw hcov hconn hfin
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨c, hcpos, hlam, fun f ↦ ?_⟩
  rw [norm_coveringPullback_sq_eq hw_tilde hw hconn hcov hfin v₀ f, hlam v₀,
    mul_div_cancel₀ _
      (Nat.cast_pos.mpr (card_fiber_pos_of_surjective hcov.surjective (hfin v₀))).ne']

/-- The finite-fiber pullback operator `coveringPullback` is injective. -/
theorem coveringPullback_injective :
    Function.Injective (coveringPullback hw_tilde hw hconn hcov hfin) := by
  intro f g hfg; ext v; obtain ⟨x, rfl⟩ := hcov.surjective v
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hcov.lam_pos _)))
    (congrArg (fun h : ℓ²(V_tilde) ↦ h x) hfg)

@[simp, grind =] theorem coveringPullback_eq_zero_iff {f : ℓ²(V)} :
    coveringPullback hw_tilde hw hconn hcov hfin f = 0 ↔ f = 0 :=
  ⟨fun h ↦ coveringPullback_injective hw_tilde hw hconn hcov hfin (h.trans (map_zero _).symm),
    fun h ↦ h ▸ map_zero _⟩

/-- **Intertwining of normalized Laplacians under pullback**:
$\tilde{\mathcal{L}} \circ J_\pi = J_\pi \circ \mathcal{L}$. -/
theorem normLaplacian_comp_coveringPullback :
    (normLaplacian w_tilde hw_tilde).comp (coveringPullback hw_tilde hw hconn hcov hfin) =
      (coveringPullback hw_tilde hw hconn hcov hfin).comp (normLaplacian w hw) := by
  ext f x
  let g := coveringPullback hw_tilde hw hconn hcov hfin f
  have h1 := (hasSum_opMatrixCoeff_mul_apply (normLaplacian w_tilde hw_tilde) g x).tsum_fiberwise π
  have h2 := (hasSum_opMatrixCoeff_mul_apply (normLaplacian w hw) f (π x)).mul_left
    (Real.sqrt (lam (π x)) : ℂ)
  refine h1.unique (h2.congr_fun fun v ↦ ?_)
  rw [show (fun y : π ⁻¹' {v} ↦ opMatrixCoeff (normLaplacian w_tilde hw_tilde) x y * g y) =
      fun y : π ⁻¹' {v} ↦ opMatrixCoeff (normLaplacian w_tilde hw_tilde) x y *
        ((Real.sqrt (lam v) : ℂ) * f v) from funext fun y ↦ by
        dsimp only [g]; rw [coveringPullback_apply, y.property],
    tsum_mul_right, (hasSum_opMatrixCoeff_normLaplacian_fiber_right hw_tilde hw hcov x v).tsum_eq]
  have hsqrt : Real.sqrt (lam (π x) / lam v) * Real.sqrt (lam v) = Real.sqrt (lam (π x)) := by
    rw [Real.sqrt_div (hcov.lam_pos (π x)).le,
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hcov.lam_pos v))]
  rw [← hsqrt, Complex.ofReal_mul]; ring

/-- **Eigenfunction lifting across finite-fiber coverings**: if $\mathcal{L} f = \mu f$, then
$\tilde{\mathcal{L}}(J_\pi f) = \mu\,(J_\pi f)$ and $J_\pi f \ne 0 \iff f \ne 0$. -/
theorem normLaplacian_coveringPullback_eq_smul {f : ℓ²(V)} {μ : ℂ}
    (hf : normLaplacian w hw f = μ • f) :
    normLaplacian w_tilde hw_tilde (coveringPullback hw_tilde hw hconn hcov hfin f) =
      μ • coveringPullback hw_tilde hw hconn hcov hfin f ∧
      (coveringPullback hw_tilde hw hconn hcov hfin f ≠ 0 ↔ f ≠ 0) :=
  ⟨by simpa only [ContinuousLinearMap.comp_apply, hf, map_smul] using
      congrArg (fun T : ℓ²(V) →L[ℂ] ℓ²(V_tilde) ↦ T f)
        (normLaplacian_comp_coveringPullback hw_tilde hw hconn hcov hfin),
    not_congr (coveringPullback_eq_zero_iff hw_tilde hw hconn hcov hfin)⟩

section PullbackIsometry

variable {u₀ : V} {x₀ : V_tilde} (hx₀ : π ⁻¹' {u₀} = {x₀})

/-- The normalized linear isometry $W_\pi := \lambda(u_0)^{-1/2} J_\pi$ for a finite-fiber covering
satisfying $\pi^{-1}(\{u_0\}) = \{x_0\}$. -/
noncomputable def coveringPullbackIsometry : ℓ²(V) →ₗᵢ[ℂ] ℓ²(V_tilde) where
  toLinearMap :=
    (((1 / Real.sqrt (lam u₀) : ℝ) : ℂ) • coveringPullback hw_tilde hw hconn hcov hfin).toLinearMap
  norm_map' f := by
    have hlam₀ := hcov.lam_pos u₀
    have hcard := (lam_div_lam_eq_inv_card_of_preimage_singleton hw_tilde hw hcov hconn hfin hx₀).1
    have hsq : ‖((1 / Real.sqrt (lam u₀) : ℝ) : ℂ) •
        coveringPullback hw_tilde hw hconn hcov hfin f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), div_pow, one_pow,
        Real.sq_sqrt hlam₀.le, norm_coveringPullback_sq_eq hw_tilde hw hconn hcov hfin u₀ f,
        ← hcard, ← mul_assoc, one_div_mul_cancel hlam₀.ne', one_mul]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

lemma coveringPullbackIsometry_def (f : ℓ²(V)) (x : V_tilde) :
    coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀ f x =
      ((1 / Real.sqrt (lam u₀) : ℝ) : ℂ) * coveringPullback hw_tilde hw hconn hcov hfin f x := rfl

/-- Coercion of `coveringPullbackIsometry` to a continuous linear map equals
$\lambda(u_0)^{-1/2} J_\pi$. -/
theorem toContinuousLinearMap_coveringPullbackIsometry :
    (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).toContinuousLinearMap =
      ((1 / Real.sqrt (lam u₀) : ℝ) : ℂ) • coveringPullback hw_tilde hw hconn hcov hfin := by
  ext f x; exact coveringPullbackIsometry_def hw_tilde hw hconn hcov hfin hx₀ f x

@[simp, grind =] theorem coveringPullbackIsometry_apply (f : ℓ²(V)) (x : V_tilde) :
    coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀ f x =
      (Real.sqrt (lam (π x) / lam u₀) : ℂ) * f (π x) := by
  rw [coveringPullbackIsometry_def, coveringPullback_apply, ← mul_assoc, ← Complex.ofReal_mul,
    one_div_mul_eq_div, ← Real.sqrt_div (hcov.lam_pos (π x)).le]

/-- `coveringPullbackIsometry` preserves norms: $\Vert W_\pi f \Vert = \Vert f \Vert$. -/
theorem norm_coveringPullbackIsometry (f : ℓ²(V)) :
    ‖coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀ f‖ = ‖f‖ :=
  (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).norm_map f

/-- `coveringPullbackIsometry` maps $\delta_{u_0}$ to $\delta_{x_0}$ when
$\pi^{-1}(\{u_0\}) = \{x_0\}$. -/
@[simp, grind =] theorem coveringPullbackIsometry_deltaLp :
    coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀ (deltaLp u₀) = deltaLp x₀ := by
  classical
  have hπx₀ : π x₀ = u₀ := by simpa using (hx₀ ▸ Set.mem_singleton x₀ : x₀ ∈ π ⁻¹' {u₀})
  ext y; rw [coveringPullbackIsometry_apply, deltaLp_apply, deltaLp_apply]
  by_cases hy : y = x₀
  · subst hy; rw [hπx₀, div_self (hcov.lam_pos u₀).ne', Real.sqrt_one]; simp
  · have hπy : π y ≠ u₀ := fun h ↦ hy (by simpa using (hx₀ ▸ h : y ∈ ({x₀} : Set V_tilde)))
    simp [hy, hπy]

/-- **Intertwining of normalized Laplacians with `coveringPullbackIsometry`**:
$\tilde{\mathcal{L}} \circ W_\pi = W_\pi \circ \mathcal{L}$. -/
theorem normLaplacian_comp_coveringPullbackIsometry :
    (normLaplacian w_tilde hw_tilde).comp
        (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).toContinuousLinearMap =
      (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).toContinuousLinearMap.comp
        (normLaplacian w hw) := by
  rw [toContinuousLinearMap_coveringPullbackIsometry, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, normLaplacian_comp_coveringPullback]

end PullbackIsometry

end Pullback

section MajorantAndPow

variable {V_tilde V : Type*} {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
  {π : V_tilde → V} {lam : V → ℝ}

private lemma hasFiberSum_mul_of_summable (hcov : IsCoveringWith w_tilde w π lam)
    {A_tilde B_tilde : ℓ²(V_tilde) →L[ℂ] ℓ²(V_tilde)} {A B : ℓ²(V) →L[ℂ] ℓ²(V)}
    (hA : HasFiberSum π lam A_tilde A) (hB : HasFiberSum π lam B_tilde B)
    (hsum : ∀ (u : V) (y : V_tilde), Summable (fun p : V_tilde × (π ⁻¹' {u}) ↦
      opMatrixCoeff A_tilde (p.2 : V_tilde) p.1 * opMatrixCoeff B_tilde p.1 y)) :
    HasFiberSum π lam (A_tilde * B_tilde) (A * B) := fun u y ↦ by
  let G : V_tilde × (π ⁻¹' {u}) → ℂ :=
    fun p ↦ opMatrixCoeff A_tilde (p.2 : V_tilde) p.1 * opMatrixCoeff B_tilde p.1 y
  have hfib := (HasSum.prod_fiberwise (hsum u y).hasSum
    fun z ↦ (hA u z).mul_right (opMatrixCoeff B_tilde z y)).tsum_fiberwise π
  have hfib_eq : (fun a : V ↦ ∑' z : π ⁻¹' {a},
      (Real.sqrt (lam (π z) / lam u) : ℂ) * opMatrixCoeff A u (π z) *
        opMatrixCoeff B_tilde (z : V_tilde) y) =
      fun a : V ↦ (Real.sqrt (lam (π y) / lam u) : ℂ) *
        (opMatrixCoeff A u a * opMatrixCoeff B a (π y)) := by
    ext a
    rw [show (fun z : π ⁻¹' {a} ↦ (Real.sqrt (lam (π z) / lam u) : ℂ) * opMatrixCoeff A u (π z) *
        opMatrixCoeff B_tilde (z : V_tilde) y) = fun z : π ⁻¹' {a} ↦
        ((Real.sqrt (lam a / lam u) : ℂ) * opMatrixCoeff A u a) *
          opMatrixCoeff B_tilde (z : V_tilde) y from
      funext fun z ↦ by rw [z.property], tsum_mul_left, (hB a y).tsum_eq,
      ← sqrt_lam_div_mul hcov.lam_pos a u (π y), Complex.ofReal_mul]
    ring
  rw [hfib_eq] at hfib
  have h2 := HasSum.prod_fiberwise
    (((Equiv.prodComm (π ⁻¹' {u}) V_tilde).hasSum_iff (f := G)).mpr (hsum u y).hasSum)
    fun x ↦ hasSum_opMatrixCoeff_comp A_tilde B_tilde (x : V_tilde) y
  exact (hfib.unique ((hasSum_opMatrixCoeff_comp A B u (π y)).mul_left _)) ▸ h2

private noncomputable def normMajOp {U : Type*} (b : U → U → ℝ) (hb : IsSymmWeight b) :
    ℓ²(U) →L[ℂ] ℓ²(U) := ContinuousLinearMap.id ℂ ℓ²(U) + normAdjOp b hb

private noncomputable abbrev majCoeff {U : Type*} (b : U → U → ℝ) (hb : IsSymmWeight b) (k : ℕ)
    (u v : U) : ℝ := (opMatrixCoeff (normMajOp b hb ^ k) u v).re

private noncomputable abbrev maj1 {U : Type*} (b : U → U → ℝ) (hb : IsSymmWeight b) (u v : U) :
    ℝ := (opMatrixCoeff (normMajOp b hb) u v).re

private lemma maj1_spec {U : Type*} (b : U → U → ℝ) (hb : IsSymmWeight b) (u v : U) :
    0 ≤ maj1 b hb u v ∧ opMatrixCoeff (normMajOp b hb) u v = (maj1 b hb u v : ℂ) ∧
      ‖opMatrixCoeff (normLaplacian b hb) u v‖ ≤ maj1 b hb u v := by
  classical
  have hK : 0 ≤ b u v / Real.sqrt (weightedDegree b u * weightedDegree b v) :=
    div_nonneg (hb.nonneg u v) (Real.sqrt_nonneg _)
  have hM : opMatrixCoeff (normMajOp b hb) u v =
      (((if u = v then (1 : ℝ) else 0) +
        b u v / Real.sqrt (weightedDegree b u * weightedDegree b v) : ℝ) : ℂ) := by
    simp only [normMajOp, opMatrixCoeff_add, opMatrixCoeff_id, opMatrixCoeff_normAdjOp]
    split_ifs <;> simp
  have hre : maj1 b hb u v = (if u = v then (1 : ℝ) else 0) +
      b u v / Real.sqrt (weightedDegree b u * weightedDegree b v) := by
    rw [maj1, hM, Complex.ofReal_re]
  refine ⟨hre ▸ add_nonneg (by split_ifs <;> norm_num) hK,
    hM.trans (congrArg Complex.ofReal hre.symm), ?_⟩
  rw [opMatrixCoeff_normLaplacian, hre]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hK]; gcongr; split_ifs <;> simp

private lemma majCoeff_spec {U : Type*} (b : U → U → ℝ) (hb : IsSymmWeight b) (k : ℕ) :
    ∀ u v : U, 0 ≤ majCoeff b hb k u v ∧
      opMatrixCoeff (normMajOp b hb ^ k) u v = (majCoeff b hb k u v : ℂ) ∧
      ‖opMatrixCoeff (normLaplacian b hb ^ k) u v‖ ≤ majCoeff b hb k u v := by
  have h1 := maj1_spec b hb
  induction k with
  | zero =>
    intro u v; classical simp only [majCoeff, pow_zero, opMatrixCoeff_one]; split_ifs <;> simp
  | succ k ih =>
    intro u v; simp only [majCoeff]; rw [pow_succ, pow_succ]
    let M := normMajOp b hb
    have hMc := hasSum_opMatrixCoeff_comp (M ^ k) M u v
    have hre : HasSum (fun z : U ↦ majCoeff b hb k u z * maj1 b hb z v)
        (opMatrixCoeff (M ^ k * M) u v).re :=
      (hMc.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun z ↦ by
        change _ = (opMatrixCoeff (M ^ k) u z * opMatrixCoeff M z v).re
        conv_rhs => rw [(ih u z).2.1, (h1 z v).2.1, ← Complex.ofReal_mul, Complex.ofReal_re]
    have him : (opMatrixCoeff (M ^ k * M) u v).im = 0 :=
      (hasSum_zero.unique <| (hMc.map Complex.imCLM Complex.imCLM.continuous).congr_fun fun z ↦ by
        change 0 = (opMatrixCoeff (M ^ k) u z * opMatrixCoeff M z v).im
        conv_rhs => rw [(ih u z).2.1, (h1 z v).2.1, ← Complex.ofReal_mul, Complex.ofReal_im]).symm
    refine ⟨hre.tsum_eq ▸ tsum_nonneg fun z ↦ mul_nonneg (ih u z).1 (h1 z v).1,
      Complex.ext rfl (him.trans (Complex.ofReal_im _).symm), ?_⟩
    rw [← tsum_opMatrixCoeff_comp (normLaplacian b hb ^ k) (normLaplacian b hb) u v, ← hre.tsum_eq]
    have hbd : ∀ z : U, ‖opMatrixCoeff (normLaplacian b hb ^ k) u z *
        opMatrixCoeff (normLaplacian b hb) z v‖ ≤ majCoeff b hb k u z * maj1 b hb z v := fun z ↦ by
      rw [norm_mul]; exact mul_le_mul (ih u z).2.2 (h1 z v).2.2 (norm_nonneg _) (ih u z).1
    have hLs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hre.summable
    exact (norm_tsum_le_tsum_norm hLs).trans (Summable.tsum_le_tsum hbd hLs hre.summable)

private lemma normMajOp_pow_fiber_and_prod_summable (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (k : ℕ) :
    (∀ (u : V) (y : V_tilde), HasSum (fun x : π ⁻¹' {u} ↦ majCoeff w_tilde hw_tilde k x y)
      (Real.sqrt (lam (π y) / lam u) * majCoeff w hw k u (π y))) ∧
    ∀ (u : V) (y : V_tilde), Summable (fun p : V_tilde × (π ⁻¹' {u}) ↦
      majCoeff w_tilde hw_tilde k p.2 p.1 * maj1 w_tilde hw_tilde p.1 y) := by
  let M_tilde := normMajOp w_tilde hw_tilde; let M := normMajOp w hw
  have hM1 : HasFiberSum π lam M_tilde M := fun u y ↦ by
    have hadd := (hasFiberSum_one hcov u y).add (hasFiberSum_normAdjOp hw_tilde hw hcov u y)
    rw [← mul_add, ← opMatrixCoeff_add] at hadd
    exact hadd.congr_fun fun x ↦ opMatrixCoeff_add _ _ (x : V_tilde) y
  have hre_of : ∀ {m : ℕ}, HasFiberSum π lam (M_tilde ^ m) (M ^ m) → ∀ (u : V) (y : V_tilde),
      HasSum (fun x : π ⁻¹' {u} ↦ majCoeff w_tilde hw_tilde m x y)
        (Real.sqrt (lam (π y) / lam u) * majCoeff w hw m u (π y)) := fun {m} hm u y ↦ by
    have hr := (hm u y).map Complex.reCLM Complex.reCLM.continuous
    have ht : Complex.reCLM ((Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (M ^ m) u (π y)) =
        Real.sqrt (lam (π y) / lam u) * majCoeff w hw m u (π y) := by
      change ((Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (M ^ m) u (π y)).re = _
      conv_lhs => rw [(majCoeff_spec w hw m u (π y)).2.1]
      simp
    rwa [ht] at hr
  have mk_prod : ∀ {m : ℕ}, HasFiberSum π lam (M_tilde ^ m) (M ^ m) → ∀ (u : V) (y : V_tilde),
      Summable (fun p : V_tilde × (π ⁻¹' {u}) ↦
        majCoeff w_tilde hw_tilde m p.2 p.1 * maj1 w_tilde hw_tilde p.1 y) := fun {m} hm u y ↦ by
    have hmx := hre_of hm; have h1x := hre_of (m := 1) (by simpa only [pow_one] using hM1)
    let F : V_tilde × (π ⁻¹' {u}) → ℝ :=
      fun p ↦ majCoeff w_tilde hw_tilde m p.2 p.1 * maj1 w_tilde hw_tilde p.1 y
    have hF_nn : 0 ≤ F := fun p ↦
      mul_nonneg (majCoeff_spec w_tilde hw_tilde m p.2 p.1).1 (maj1_spec w_tilde hw_tilde p.1 y).1
    change Summable F; rw [summable_prod_of_nonneg hF_nn]
    have hF_x : ∀ z : V_tilde, HasSum (fun x : π ⁻¹' {u} ↦ F (z, x))
        (Real.sqrt (lam (π z) / lam u) * majCoeff w hw m u (π z) * maj1 w_tilde hw_tilde z y) :=
      fun z ↦ (hmx u z).mul_right _
    refine ⟨fun z ↦ (hF_x z).summable, ?_⟩
    let Gz : V_tilde → ℝ := fun z ↦
      Real.sqrt (lam (π z) / lam u) * majCoeff w hw m u (π z) * maj1 w_tilde hw_tilde z y
    have hGz_nn : 0 ≤ Gz := fun z ↦ mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (majCoeff_spec w hw m u (π z)).1)
      (maj1_spec w_tilde hw_tilde z y).1
    rw [show (fun z ↦ ∑' x : π ⁻¹' {u}, F (z, x)) = Gz from funext fun z ↦ (hF_x z).tsum_eq,
      summable_partition (s := fun a : V ↦ π ⁻¹' {a}) hGz_nn (fun z ↦ ⟨π z, rfl, fun _ h ↦ h.symm⟩)]
    have hfib_a : ∀ a : V, HasSum (fun z : π ⁻¹' {a} ↦ Gz z)
        (Real.sqrt (lam (π y) / lam u) * (majCoeff w hw m u a * maj1 w hw a (π y))) := fun a ↦ by
      have ha := (by simpa only [majCoeff, pow_one] using h1x a y :
        HasSum (fun z : π ⁻¹' {a} ↦ maj1 w_tilde hw_tilde z y)
          (Real.sqrt (lam (π y) / lam a) * maj1 w hw a (π y))).mul_left
        (Real.sqrt (lam a / lam u) * majCoeff w hw m u a)
      rw [show Real.sqrt (lam a / lam u) * majCoeff w hw m u a *
          (Real.sqrt (lam (π y) / lam a) * maj1 w hw a (π y)) =
          Real.sqrt (lam (π y) / lam u) * (majCoeff w hw m u a * maj1 w hw a (π y)) by
        rw [← sqrt_lam_div_mul hcov.lam_pos a u (π y)]; ring] at ha
      exact ha.congr_fun fun z ↦ by dsimp only [Gz]; rw [z.property]
    refine ⟨fun a ↦ (hfib_a a).summable, ?_⟩
    rw [show (fun a : V ↦ ∑' z : π ⁻¹' {a}, Gz z) = fun a : V ↦
        Real.sqrt (lam (π y) / lam u) * (majCoeff w hw m u a * maj1 w hw a (π y)) from
      funext fun a ↦ (hfib_a a).tsum_eq]
    refine (((hasSum_opMatrixCoeff_comp (M ^ m) M u (π y)).map
      Complex.reCLM Complex.reCLM.continuous).congr_fun fun a ↦ ?_).summable.mul_left _
    change majCoeff w hw m u a * maj1 w hw a (π y) =
      (opMatrixCoeff (M ^ m) u a * opMatrixCoeff M a (π y)).re
    conv_rhs =>
      rw [(majCoeff_spec w hw m u a).2.1, (maj1_spec w hw a (π y)).2.1, ← Complex.ofReal_mul,
        Complex.ofReal_re]
  have hcpx : ∀ m : ℕ, HasFiberSum π lam (M_tilde ^ m) (M ^ m) ∧
      ∀ (u : V) (y : V_tilde), Summable (fun p : V_tilde × (π ⁻¹' {u}) ↦
        majCoeff w_tilde hw_tilde m p.2 p.1 * maj1 w_tilde hw_tilde p.1 y) := by
    intro m; induction m with
    | zero =>
      have h0 : HasFiberSum π lam (M_tilde ^ 0) (M ^ 0) := fun u y ↦ by
        simpa only [pow_zero] using hasFiberSum_one hcov u y
      exact ⟨h0, mk_prod h0⟩
    | succ m ih =>
      have hm1 : HasFiberSum π lam (M_tilde ^ (m + 1)) (M ^ (m + 1)) := by
        rw [pow_succ, pow_succ]
        refine hasFiberSum_mul_of_summable hcov ih.1 hM1 fun u y ↦
          Summable.of_norm_bounded (ih.2 u y) fun p ↦ le_of_eq ?_
        change ‖opMatrixCoeff (M_tilde ^ m) p.2 p.1 * opMatrixCoeff M_tilde p.1 y‖ = _
        conv_lhs =>
          rw [norm_mul, (majCoeff_spec w_tilde hw_tilde m p.2 p.1).2.1,
            (maj1_spec w_tilde hw_tilde p.1 y).2.1, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (majCoeff_spec w_tilde hw_tilde m p.2 p.1).1,
            Real.norm_of_nonneg (maj1_spec w_tilde hw_tilde p.1 y).1]
      exact ⟨hm1, mk_prod hm1⟩
  exact ⟨hre_of (hcpx k).1, (hcpx k).2⟩

/-- **Covering identity for $k$-th powers of the normalized Laplacian**: for every covering
$\pi : (\tilde{V}, \tilde{w}) \to (V, w)$ with scaling function $\lambda$ (allowing infinite
fibers), $\sum_{x \in \pi^{-1}(u)} \tilde{\mathcal{L}}^k(x, y) =
\sqrt{\lambda(\pi(y)) / \lambda(u)}\,\mathcal{L}^k(u, \pi(y))$. -/
theorem hasSum_opMatrixCoeff_normLaplacian_pow_fiber (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (k : ℕ) :
    ∀ (u : V) (y : V_tilde),
      HasSum (fun x : π ⁻¹' {u} ↦ opMatrixCoeff (normLaplacian w_tilde hw_tilde ^ k) x y)
        ((Real.sqrt (lam (π y) / lam u) : ℂ) *
          opMatrixCoeff (normLaplacian w hw ^ k) u (π y)) := by
  change HasFiberSum π lam (normLaplacian w_tilde hw_tilde ^ k) (normLaplacian w hw ^ k)
  induction k with
  | zero => simpa only [pow_zero] using hasFiberSum_one hcov
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine hasFiberSum_mul_of_summable hcov ih
      (hasSum_opMatrixCoeff_normLaplacian_fiber hw_tilde hw hcov) fun u y ↦
      Summable.of_norm_bounded
        ((normMajOp_pow_fiber_and_prod_summable hw_tilde hw hcov k).2 u y) fun p ↦ ?_
    change ‖opMatrixCoeff _ (p.2 : V_tilde) p.1 * opMatrixCoeff _ p.1 y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (majCoeff_spec w_tilde hw_tilde k p.2 p.1).2.2
      (maj1_spec w_tilde hw_tilde p.1 y).2.2 (norm_nonneg _)
      (majCoeff_spec w_tilde hw_tilde k p.2 p.1).1

/-- Series-sum form of `hasSum_opMatrixCoeff_normLaplacian_pow_fiber`. -/
theorem tsum_opMatrixCoeff_normLaplacian_pow_fiber (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (k : ℕ) (u : V) (y : V_tilde) :
    (∑' x : π ⁻¹' {u}, opMatrixCoeff (normLaplacian w_tilde hw_tilde ^ k) x y) =
      (Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (normLaplacian w hw ^ k) u (π y) :=
  (hasSum_opMatrixCoeff_normLaplacian_pow_fiber hw_tilde hw hcov k u y).tsum_eq

end MajorantAndPow

end CoveringLaplacian

/-! ### Heat Operator, Heat Equation, and Heat Kernels on Coverings -/

section HeatKernel

variable {V_tilde V : Type*}

/-- The heat operator $h_t := \exp(-t\,\mathcal{L}_w)$ on $\ell^2(V; \mathbb{C})$. -/
noncomputable def heatOp (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) : ℓ²(V) →L[ℂ] ℓ²(V) :=
  NormedSpace.exp (-(t : ℂ) • normLaplacian w hw)

lemma heatOp_def (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) :
    heatOp w hw t = NormedSpace.exp (-(t : ℂ) • normLaplacian w hw) := rfl

/-- The heat kernel $h_t(x, y) := \langle \delta_x, \exp(-t\,\mathcal{L}_w)\,\delta_y \rangle$ of a
symmetric locally summable weighted graph $(V, w)$. -/
noncomputable def heatKernel (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) (x y : V) : ℂ :=
  opMatrixCoeff (heatOp w hw t) x y

lemma heatKernel_def (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) (x y : V) :
    heatKernel w hw t x y = opMatrixCoeff (heatOp w hw t) x y := rfl

@[simp, grind =] theorem heatOp_zero (w : V → V → ℝ) (hw : IsSymmWeight w) :
    heatOp w hw 0 = 1 := by simp [heatOp_def]

@[simp, grind =] theorem heatKernel_zero [DecidableEq V] (w : V → V → ℝ) (hw : IsSymmWeight w)
    (x y : V) : heatKernel w hw 0 x y = if x = y then 1 else 0 := by
  rw [heatKernel_def, heatOp_zero, opMatrixCoeff_one]

theorem heatKernel_zero_self (w : V → V → ℝ) (hw : IsSymmWeight w) (x : V) :
    heatKernel w hw 0 x x = 1 := by classical simp

/-- Semigroup property $h_{s + t} = h_s h_t$ of the heat operator. -/
theorem heatOp_add (w : V → V → ℝ) (hw : IsSymmWeight w) (s t : ℝ) :
    heatOp w hw (s + t) = heatOp w hw s * heatOp w hw t := by
  let A := ℓ²(V) →L[ℂ] ℓ²(V)
  rw [heatOp_def, heatOp_def, heatOp_def, Complex.ofReal_add, neg_add, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := A)
    (((Commute.refl (normLaplacian w hw)).smul_left (-(s : ℂ))).smul_right (-(t : ℂ)))
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

/-- Chapman–Kolmogorov identity $h_{s + t}(x, y) = \sum_{z \in V} h_s(x, z)\,h_t(z, y)$. -/
theorem hasSum_heatKernel_add (w : V → V → ℝ) (hw : IsSymmWeight w) (s t : ℝ) (x y : V) :
    HasSum (fun z : V ↦ heatKernel w hw s x z * heatKernel w hw t z y)
      (heatKernel w hw (s + t) x y) := by
  rw [heatKernel_def w hw (s + t), heatOp_add]
  exact hasSum_opMatrixCoeff_comp (heatOp w hw s) (heatOp w hw t) x y

/-- The heat operator $h_t$ is self-adjoint on $\ell^2(V; \mathbb{C})$ for all $t \in \mathbb{R}$.
-/
theorem isSelfAdjoint_heatOp (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) :
    IsSelfAdjoint (heatOp w hw t) := by
  rw [heatOp_def]; refine IsSelfAdjoint.exp ?_
  rw [IsSelfAdjoint, star_smul, (isSelfAdjoint_normLaplacian w hw).star_eq, star_neg,
    Complex.star_def, Complex.conj_ofReal]

/-- Operator power-series expansion $h_t = \sum_{k=0}^\infty \frac{(-t)^k}{k!}\,\mathcal{L}_w^k$. -/
theorem hasSum_heatOp_pow (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((-(t : ℂ)) ^ k / (k.factorial : ℂ)) • normLaplacian w hw ^ k)
      (heatOp w hw t) :=
  (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(t : ℂ) • normLaplacian w hw)).congr_fun
    fun k ↦ by rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- Pointwise power-series expansion
$h_t(x, y) = \sum_{k=0}^\infty \frac{(-t)^k}{k!}\,\mathcal{L}_w^k(x, y)$. -/
theorem hasSum_heatKernel_pow (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) (x y : V) :
    HasSum (fun k : ℕ ↦
        ((-(t : ℂ)) ^ k / (k.factorial : ℂ)) * opMatrixCoeff (normLaplacian w hw ^ k) x y)
      (heatKernel w hw t x y) := by
  let ev : (ℓ²(V) →L[ℂ] ℓ²(V)) →L[ℂ] ℂ :=
    (innerSL ℂ (deltaLp x)).comp (ContinuousLinearMap.apply ℂ _ (deltaLp y))
  exact ((hasSum_heatOp_pow w hw t).map ev ev.continuous).congr_fun
    fun k ↦ (opMatrixCoeff_smul _ _ x y).symm

/-- Symmetry of the matrix coefficients of $\mathcal{L}_w^k$. -/
theorem opMatrixCoeff_normLaplacian_pow_symm (w : V → V → ℝ) (hw : IsSymmWeight w) (k : ℕ) :
    ∀ x y : V,
      opMatrixCoeff (normLaplacian w hw ^ k) x y = opMatrixCoeff (normLaplacian w hw ^ k) y x := by
  induction k with
  | zero => intro x y; classical simp [eq_comm]
  | succ k ih =>
    intro x y; nth_rw 1 [pow_succ]; nth_rw 1 [pow_succ']
    rw [← tsum_opMatrixCoeff_comp, ← tsum_opMatrixCoeff_comp]
    exact tsum_congr fun z ↦ by rw [ih x z, opMatrixCoeff_normLaplacian_symm w hw z y, mul_comm]

/-- Symmetry $h_t(x, y) = h_t(y, x)$ of the heat kernel. -/
theorem heatKernel_symm (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) (x y : V) :
    heatKernel w hw t x y = heatKernel w hw t y x :=
  (hasSum_heatKernel_pow w hw t x y).unique <|
    (hasSum_heatKernel_pow w hw t y x).congr_fun fun k ↦
      congrArg _ (opMatrixCoeff_normLaplacian_pow_symm w hw k x y)

/-- Every heat kernel entry $h_t(x, y)$ has zero imaginary part. -/
@[simp, grind =] theorem heatKernel_im (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) (x y : V) :
    (heatKernel w hw t x y).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h : star (opMatrixCoeff (heatOp w hw t) x y) = opMatrixCoeff (heatOp w hw t) y x := by
    rw [← opMatrixCoeff_adjoint,
      (ContinuousLinearMap.isSelfAdjoint_iff').mp (isSelfAdjoint_heatOp w hw t)]
  exact h.trans (heatKernel_symm w hw t y x)

/-- Operator heat equation $\frac{d}{dt} h_t = -\mathcal{L}_w\,h_t$ on $\ell^2(V; \mathbb{C})$. -/
theorem hasDerivAt_heatOp (w : V → V → ℝ) (hw : IsSymmWeight w) (t : ℝ) :
    HasDerivAt (heatOp w hw) (-(normLaplacian w hw * heatOp w hw t)) t := by
  let L := normLaplacian w hw
  have hcomp := (HasFDerivAt.restrictScalars ℝ
    (hasDerivAt_exp_smul_const' (-L) (t : ℂ)).hasFDerivAt).comp_hasDerivAt t
    (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ ((-L) * NormedSpace.exp ((t : ℂ) • (-L)))
      |>.restrictScalars ℝ) (Complex.ofRealCLM 1) = -(L * heatOp w hw t) := by
    simp [L, heatOp_def, neg_mul, smul_neg, neg_smul]
  rw [heq] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    change heatOp w hw s = NormedSpace.exp ((s : ℂ) • (-L))
    rw [heatOp_def, smul_neg, neg_smul])

/-- Pointwise heat equation $\frac{\partial}{\partial t} h_t(x, y) =
-(\mathcal{L}_w\,h_t\delta_y)(x)$. -/
theorem hasDerivAt_heatKernel (w : V → V → ℝ) (hw : IsSymmWeight w) (x y : V) (t : ℝ) :
    HasDerivAt (fun s ↦ heatKernel w hw s x y)
      (-(normLaplacian w hw (heatOp w hw t (deltaLp y)) x)) t := by
  let ev : (ℓ²(V) →L[ℂ] ℓ²(V)) →L[ℝ] ℂ :=
    ((innerSL ℂ (deltaLp x)).comp (ContinuousLinearMap.apply ℂ _ (deltaLp y))).restrictScalars ℝ
  have hmap := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_heatOp w hw t)
  have heq : ev (-(normLaplacian w hw * heatOp w hw t)) =
      -(normLaplacian w hw (heatOp w hw t (deltaLp y)) x) := by
    change opMatrixCoeff (-(normLaplacian w hw * heatOp w hw t)) x y = _
    rw [opMatrixCoeff_neg, opMatrixCoeff_eq_apply]; rfl
  rwa [heq] at hmap

/-- **Heat-kernel covering fiber identity**: for every covering $\pi : (\tilde{V}, \tilde{w}) \to
(V, w)$ with scaling function $\lambda$ (allowing infinite fibers),
$\sum_{x \in \pi^{-1}(u)} \tilde{h}_t(x, y) =
\sqrt{\lambda(\pi(y)) / \lambda(u)}\,h_t(u, \pi(y))$. -/
theorem hasSum_heatKernel_fiber {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) (t : ℝ) (u : V) (y : V_tilde) :
    HasSum (fun x : π ⁻¹' {u} ↦ heatKernel w_tilde hw_tilde t x y)
      ((Real.sqrt (lam (π y) / lam u) : ℂ) * heatKernel w hw t u (π y)) := by
  let L_tilde := normLaplacian w_tilde hw_tilde; let L := normLaplacian w hw
  let M := normMajOp w hw
  let J : ℕ × (π ⁻¹' {u}) → ℝ :=
    fun p ↦ (|t| ^ p.1 / (p.1.factorial : ℝ)) * majCoeff w_tilde hw_tilde p.1 p.2 y
  have hJ_x : ∀ k : ℕ, HasSum (fun x : π ⁻¹' {u} ↦ J (k, x))
      ((|t| ^ k / (k.factorial : ℝ)) *
        (Real.sqrt (lam (π y) / lam u) * majCoeff w hw k u (π y))) := fun k ↦
    ((normMajOp_pow_fiber_and_prod_summable hw_tilde hw hcov k).1 u y).mul_left _
  have hpow_le : ∀ k : ℕ, majCoeff w hw k u (π y) ≤ (‖M‖ + 1) ^ k := fun k ↦ by
    refine (Complex.re_le_norm _).trans ((norm_opMatrixCoeff_le (M ^ k) u (π y)).trans ?_)
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (by linarith) (norm_nonneg _)
        (pow_nonneg (by positivity) k))
  have hJ_nn : 0 ≤ J := fun p ↦
    mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))
      (majCoeff_spec w_tilde hw_tilde p.1 p.2 y).1
  have hJ_sum : Summable J := by
    rw [summable_prod_of_nonneg hJ_nn]
    refine ⟨fun k ↦ (hJ_x k).summable, ?_⟩
    rw [show (fun k : ℕ ↦ ∑' x : π ⁻¹' {u}, J (k, x)) = fun k : ℕ ↦
      Real.sqrt (lam (π y) / lam u) * ((|t| ^ k / (k.factorial : ℝ)) * majCoeff w hw k u (π y))
      from funext fun k ↦ by rw [(hJ_x k).tsum_eq]; ring]
    refine (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))
        (majCoeff_spec w hw k u (π y)).1)
      (fun k ↦ ?_) (Real.summable_pow_div_factorial (|t| * (‖M‖ + 1)))).mul_left _
    rw [mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow_le k) (pow_nonneg (abs_nonneg t) k)) (Nat.cast_nonneg _)
  let H : ℕ × (π ⁻¹' {u}) → ℂ := fun p ↦
    ((-(t : ℂ)) ^ p.1 / (p.1.factorial : ℂ)) * opMatrixCoeff (L_tilde ^ p.1) (p.2 : V_tilde) y
  have hH_sum : Summable H := Summable.of_norm_bounded hJ_sum fun p ↦ by
    change ‖((-(t : ℂ)) ^ p.1 / (p.1.factorial : ℂ)) *
      opMatrixCoeff (L_tilde ^ p.1) (p.2 : V_tilde) y‖ ≤ J p
    rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (majCoeff_spec w_tilde hw_tilde p.1 p.2 y).2.2
      (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))
  have h1 := HasSum.prod_fiberwise hH_sum.hasSum fun k ↦
    (hasSum_opMatrixCoeff_normLaplacian_pow_fiber hw_tilde hw hcov k u y).mul_left
      ((-(t : ℂ)) ^ k / (k.factorial : ℂ))
  have h2 := HasSum.prod_fiberwise
    (((Equiv.prodComm (π ⁻¹' {u}) ℕ).hasSum_iff (f := H)).mpr hH_sum.hasSum)
    fun x ↦ hasSum_heatKernel_pow w_tilde hw_tilde t x y
  have hbase : HasSum (fun k : ℕ ↦ ((-(t : ℂ)) ^ k / (k.factorial : ℂ)) *
        ((Real.sqrt (lam (π y) / lam u) : ℂ) * opMatrixCoeff (L ^ k) u (π y)))
      ((Real.sqrt (lam (π y) / lam u) : ℂ) * heatKernel w hw t u (π y)) :=
    ((hasSum_heatKernel_pow w hw t u (π y)).mul_left _).congr_fun fun _ ↦ by ring
  exact (h1.unique hbase) ▸ h2

/-- Series-sum form of `hasSum_heatKernel_fiber`. -/
theorem tsum_heatKernel_fiber {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) (t : ℝ) (u : V) (y : V_tilde) :
    (∑' x : π ⁻¹' {u}, heatKernel w_tilde hw_tilde t x y) =
      (Real.sqrt (lam (π y) / lam u) : ℂ) * heatKernel w hw t u (π y) :=
  (hasSum_heatKernel_fiber hw_tilde hw hcov t u y).tsum_eq

/-- **Singleton-fiber heat-kernel formula**: if $\pi_x^{-1}(\{u_0\}) = \{x\}$, then
$\tilde{h}_t(x, y) = \sqrt{\lambda(\pi_x(y)) / \lambda(\pi_x(x))}\,h_t(\pi_x(x), \pi_x(y))$. -/
theorem heatKernel_eq_of_preimage_singleton {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π_x : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π_x lam) {u₀ : V} {x : V_tilde} (hx : π_x ⁻¹' {u₀} = {x})
    (t : ℝ) (y : V_tilde) :
    heatKernel w_tilde hw_tilde t x y =
      (Real.sqrt (lam (π_x y) / lam (π_x x)) : ℂ) * heatKernel w hw t (π_x x) (π_x y) := by
  have hπx : π_x x = u₀ := by simpa using (hx ▸ Set.mem_singleton x : x ∈ π_x ⁻¹' {u₀})
  rw [hπx, ← tsum_heatKernel_fiber hw_tilde hw hcov t u₀ y,
    tsum_eq_single (⟨x, hπx⟩ : π_x ⁻¹' {u₀})]
  intro z hz; exfalso; apply hz; ext
  simpa using (hx ▸ z.property : (z : V_tilde) ∈ ({x} : Set V_tilde))

/-- **Finite-fiber singleton-preimage heat-kernel formula**: if $(V, w)$ has connected loop-free
support graph and $\pi_x : (\tilde{V}, \tilde{w}) \to (V, w)$ is a finite-fiber covering with
$\pi_x^{-1}(\{u_0\}) = \{x\}$, then
$\tilde{h}_t(x, y) = |\pi_x^{-1}(\pi_x(y))|^{-1/2}\,h_t(\pi_x(x), \pi_x(y))$. -/
theorem heatKernel_eq_inv_sqrt_card_of_preimage_singleton {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π_x : V_tilde → V} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected) (hcov : IsCovering w_tilde w π_x)
    (hfin : ∀ v : V, (π_x ⁻¹' {v}).Finite) {u₀ : V} {x : V_tilde} (hx : π_x ⁻¹' {u₀} = {x})
    (t : ℝ) (y : V_tilde) :
    heatKernel w_tilde hw_tilde t x y =
      (1 / (Real.sqrt (Nat.card (π_x ⁻¹' {π_x y}) : ℝ) : ℂ)) *
        heatKernel w hw t (π_x x) (π_x y) := by
  obtain ⟨lam, hcov⟩ := (isCovering_iff w_tilde w π_x).mp hcov
  have hπx : π_x x = u₀ := by simpa using (hx ▸ Set.mem_singleton x : x ∈ π_x ⁻¹' {u₀})
  rw [heatKernel_eq_of_preimage_singleton hw_tilde hw hcov hx t y, hπx,
    (lam_div_lam_eq_inv_card_of_preimage_singleton hw_tilde hw hcov hconn hfin hx).2 (π_x y),
    Real.sqrt_div zero_le_one, Real.sqrt_one]; push_cast; rfl

end HeatKernel

/-! ### Continuous Functional Calculus Intertwining and Spectral Equality -/

section SpectralTransfer

variable {V_tilde V : Type*}

private lemma cfc_comp_of_isSelfAdjoint_intertwine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : F →L[ℂ] F} {B : E →L[ℂ] E} {W : E →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hW : A.comp W = W.comp B)
    (φ : ℂ → ℂ) (hφ : Continuous φ) :
    (cfc φ A).comp W = W.comp (cfc φ B) := by
  have hAn := hA.isStarNormal; have hBn := hB.isStarNormal
  let s : Set ℂ := spectrum ℂ A ∪ spectrum ℂ B
  have hs : CompactSpace s := isCompact_iff_compactSpace.mp
    ((ContinuousFunctionalCalculus.isCompact_spectrum A).union
      (ContinuousFunctionalCalculus.isCompact_spectrum B))
  let ΦA : C(s, ℂ) →⋆ₐ[ℂ] (F →L[ℂ] F) := cfcHomSuperset hAn Set.subset_union_left
  let ΦB : C(s, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E) := cfcHomSuperset hBn Set.subset_union_right
  have hclosed : IsClosed {g : C(s, ℂ) | (ΦA g).comp W = W.comp (ΦB g)} :=
    isClosed_eq (((ContinuousLinearMap.compL ℂ E F F).flip W).continuous.comp
      (cfcHomSuperset_continuous hAn Set.subset_union_left))
      ((ContinuousLinearMap.compL ℂ E E F W).continuous.comp
        (cfcHomSuperset_continuous hBn Set.subset_union_right))
  have key : ∀ g : C(s, ℂ), (ΦA g).comp W = W.comp (ΦB g) := fun g ↦ by
    refine g.induction_on_of_compact ?_ ?_ ?_ ?_ ?_ ?_
    · intro r
      have hconst : ∀ (t : Set ℂ) (c : ℂ), ContinuousMap.const t c = algebraMap ℂ C(t, ℂ) c :=
        fun _ _ ↦ rfl
      rw [hconst, AlgHomClass.commutes ΦA r, AlgHomClass.commutes ΦB r,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.one_def, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    · simpa only [ΦA, ΦB, cfcHomSuperset_id] using hW
    · rw [map_star, map_star]
      simpa only [ΦA, ΦB, cfcHomSuperset_id, hA.star_eq, hB.star_eq] using hW
    · intro f₁ f₂ h₁ h₂
      rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h₁, h₂]
    · intro f₁ f₂ h₁ h₂
      rw [map_mul, map_mul]
      change (ΦA f₁).comp ((ΦA f₂).comp W) = (W.comp (ΦB f₁)).comp (ΦB f₂)
      rw [h₂, ← ContinuousLinearMap.comp_assoc, h₁]
    · exact fun f hf ↦ hclosed.mem_of_frequently_of_tendsto hf Filter.tendsto_id
  let g₀ : C(s, ℂ) := ⟨s.domRestrict φ, hφ.continuousOn.domRestrict⟩
  have hA_eq : ΦA g₀ = cfc φ A := by
    rw [cfc_apply φ A hAn hφ.continuousOn]; exact congrArg (cfcHom hAn) (by ext x; rfl)
  have hB_eq : ΦB g₀ = cfc φ B := by
    rw [cfc_apply φ B hBn hφ.continuousOn]; exact congrArg (cfcHom hBn) (by ext x; rfl)
  simpa only [hA_eq, hB_eq] using key g₀

private lemma subset_spectrum_complex_of_cfc_zero_imp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : F →L[ℂ] F} {B : E →L[ℂ] E} (hB : IsSelfAdjoint B)
    (h : ∀ φ : ℂ → ℂ, Continuous φ → cfc φ A = 0 → cfc φ B = 0) :
    spectrum ℂ B ⊆ spectrum ℂ A := by
  intro μ hμ; by_contra hμ_not
  obtain ⟨φ₀, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (ContinuousFunctionalCalculus.isCompact_spectrum A).isClosed isClosed_singleton
    (Set.disjoint_singleton_right.mpr hμ_not)
  let φ : ℂ → ℂ := fun z ↦ (φ₀ z : ℂ)
  have hφ : Continuous φ := Complex.continuous_ofReal.comp φ₀.continuous
  have hB0 : cfc φ B = cfc (0 : ℂ → ℂ) B :=
    (h φ hφ ((cfc_congr fun z hz ↦ by simp [φ, hφ0 hz]).trans (cfc_zero ℂ A))).trans
      (cfc_zero ℂ B).symm
  have h01 := eqOn_of_cfc_eq_cfc hB0 hφ.continuousOn continuousOn_const hB.isStarNormal hμ
  simp [φ, hφ1 (Set.mem_singleton μ)] at h01

private lemma mem_spectrum_real_iff_complex (w : V → V → ℝ) (hw : IsSymmWeight w) (μ : ℝ) :
    μ ∈ spectrum ℝ (normLaplacian w hw) ↔ (μ : ℂ) ∈ spectrum ℂ (normLaplacian w hw) := by
  rw [← (isSelfAdjoint_normLaplacian w hw).spectrumRestricts.algebraMap_image]
  exact ⟨fun h ↦ ⟨μ, h, rfl⟩, fun ⟨ν, hν, h⟩ ↦ Complex.ofReal_injective h ▸ hν⟩

/-- **Continuous functional calculus intertwining under `coveringPullback`**. -/
theorem cfc_normLaplacian_comp_coveringPullback {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected) (hcov : IsCoveringWith w_tilde w π lam)
    (hfin : ∀ v : V, (π ⁻¹' {v}).Finite) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    (cfc φ (normLaplacian w_tilde hw_tilde)).comp
        (coveringPullback hw_tilde hw hconn hcov hfin) =
      (coveringPullback hw_tilde hw hconn hcov hfin).comp (cfc φ (normLaplacian w hw)) :=
  cfc_comp_of_isSelfAdjoint_intertwine (isSelfAdjoint_normLaplacian w_tilde hw_tilde)
    (isSelfAdjoint_normLaplacian w hw)
    (normLaplacian_comp_coveringPullback hw_tilde hw hconn hcov hfin) φ hφ

/-- **Continuous functional calculus intertwining under `coveringPullbackIsometry`**. -/
theorem cfc_normLaplacian_comp_coveringPullbackIsometry {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hconn : (loopFreeSupportGraph w hw).Connected)
    (hcov : IsCoveringWith w_tilde w π lam) (hfin : ∀ v : V, (π ⁻¹' {v}).Finite)
    {u₀ : V} {x₀ : V_tilde} (hx₀ : π ⁻¹' {u₀} = {x₀}) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    (cfc φ (normLaplacian w_tilde hw_tilde)).comp
        (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).toContinuousLinearMap =
      (coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀).toContinuousLinearMap.comp
        (cfc φ (normLaplacian w hw)) :=
  cfc_comp_of_isSelfAdjoint_intertwine (isSelfAdjoint_normLaplacian w_tilde hw_tilde)
    (isSelfAdjoint_normLaplacian w hw)
    (normLaplacian_comp_coveringPullbackIsometry hw_tilde hw hconn hcov hfin hx₀) φ hφ

/-- **Spectral inclusion for finite-fiber coverings (complex spectrum)**:
$\sigma_{\mathbb{C}}(\mathcal{L}_w) \subseteq \sigma_{\mathbb{C}}(\mathcal{L}_{\tilde{w}})$. -/
theorem spectrum_complex_normLaplacian_subset_of_isCovering {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected) (hcov : IsCovering w_tilde w π)
    (hfin : ∀ v : V, (π ⁻¹' {v}).Finite) :
    spectrum ℂ (normLaplacian w hw) ⊆ spectrum ℂ (normLaplacian w_tilde hw_tilde) := by
  obtain ⟨lam, hcov⟩ := (isCovering_iff w_tilde w π).mp hcov
  refine subset_spectrum_complex_of_cfc_zero_imp (isSelfAdjoint_normLaplacian w hw)
    fun φ hφ h_tilde ↦ ?_
  have hinter := cfc_normLaplacian_comp_coveringPullback hw_tilde hw hconn hcov hfin hφ
  rw [h_tilde, ContinuousLinearMap.zero_comp] at hinter
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf := (congrArg (fun T : ℓ²(V) →L[ℂ] ℓ²(V_tilde) ↦ T f) hinter).symm
  exact (coveringPullback_eq_zero_iff hw_tilde hw hconn hcov hfin).mp hf

/-- **Spectral inclusion for finite-fiber coverings (real spectrum)**:
$\sigma_{\mathbb{R}}(\mathcal{L}_w) \subseteq \sigma_{\mathbb{R}}(\mathcal{L}_{\tilde{w}})$. -/
theorem spectrum_normLaplacian_subset_of_isCovering {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected) (hcov : IsCovering w_tilde w π)
    (hfin : ∀ v : V, (π ⁻¹' {v}).Finite) :
    spectrum ℝ (normLaplacian w hw) ⊆ spectrum ℝ (normLaplacian w_tilde hw_tilde) := fun μ hμ ↦
  (mem_spectrum_real_iff_complex w_tilde hw_tilde μ).mpr <|
    spectrum_complex_normLaplacian_subset_of_isCovering hw_tilde hw hconn hcov hfin
      ((mem_spectrum_real_iff_complex w hw μ).mp hμ)

/-- **Strong-regular finite-fiber covering spectral equality (complex spectrum)**: if $\tilde{V}$ is
nonempty, the loop-free support graph of $w$ is connected, and for every $x \in \tilde{V}$ there
exists a finite-fiber covering $\pi_x : \tilde{V} \to V$ with $\pi_x^{-1}(\{u_0\}) = \{x\}$, then
$\sigma_{\mathbb{C}}(\mathcal{L}_{\tilde{w}}) = \sigma_{\mathbb{C}}(\mathcal{L}_w)$. -/
theorem spectrum_complex_normLaplacian_eq_of_coversStronglyRegularlyAt [Nonempty V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ} {u₀ : V}
    (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected)
    (hcov : ∀ x : V_tilde, ∃ π_x : V_tilde → V,
      IsCovering w_tilde w π_x ∧ (∀ v : V, (π_x ⁻¹' {v}).Finite) ∧ π_x ⁻¹' {u₀} = {x}) :
    spectrum ℂ (normLaplacian w_tilde hw_tilde) = spectrum ℂ (normLaplacian w hw) := by
  refine Set.Subset.antisymm
    (subset_spectrum_complex_of_cfc_zero_imp (isSelfAdjoint_normLaplacian w_tilde hw_tilde)
      fun φ hφ hL ↦ ext_opMatrixCoeff fun y x ↦ ?_) ?_
  · obtain ⟨π_x, hcov_x, hfin_x, hx⟩ := hcov x
    obtain ⟨lam_x, hcov_x⟩ := (isCovering_iff w_tilde w π_x).mp hcov_x
    have hinter := cfc_normLaplacian_comp_coveringPullbackIsometry hw_tilde hw hconn hcov_x hfin_x
      hx hφ
    have hdx : cfc φ (normLaplacian w_tilde hw_tilde) (deltaLp x) = 0 := by
      rw [← coveringPullbackIsometry_deltaLp hw_tilde hw hconn hcov_x hfin_x hx]
      simpa [hL] using congrArg (fun T : ℓ²(V) →L[ℂ] ℓ²(V_tilde) ↦ T (deltaLp u₀)) hinter
    rw [opMatrixCoeff_eq_apply, hdx, opMatrixCoeff_zero]; rfl
  · obtain ⟨x₀⟩ := ‹Nonempty V_tilde›; obtain ⟨π₀, hcov₀, hfin₀, -⟩ := hcov x₀
    exact spectrum_complex_normLaplacian_subset_of_isCovering hw_tilde hw hconn hcov₀ hfin₀

/-- **Strong-regular finite-fiber covering spectral equality (real spectrum)**: under the same
hypotheses as `spectrum_complex_normLaplacian_eq_of_coversStronglyRegularlyAt`,
$\sigma_{\mathbb{R}}(\mathcal{L}_{\tilde{w}}) = \sigma_{\mathbb{R}}(\mathcal{L}_w)$. -/
theorem spectrum_normLaplacian_eq_of_coversStronglyRegularlyAt [Nonempty V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ} {u₀ : V}
    (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hconn : (loopFreeSupportGraph w hw).Connected)
    (hcov : ∀ x : V_tilde, ∃ π_x : V_tilde → V,
      IsCovering w_tilde w π_x ∧ (∀ v : V, (π_x ⁻¹' {v}).Finite) ∧ π_x ⁻¹' {u₀} = {x}) :
    spectrum ℝ (normLaplacian w_tilde hw_tilde) = spectrum ℝ (normLaplacian w hw) := by
  ext μ
  rw [mem_spectrum_real_iff_complex, mem_spectrum_real_iff_complex,
    spectrum_complex_normLaplacian_eq_of_coversStronglyRegularlyAt hw_tilde hw hconn hcov]

end SpectralTransfer

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma sum_fin2_real (f : Fin 2 → ℝ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private def k2Weight : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1

private lemma isSymmWeight_k2Weight : IsSymmWeight k2Weight :=
  isSymmWeight_of_finite (fun u v ↦ by dsimp only [k2Weight]; split_ifs <;> norm_num)
    (fun u v ↦ by dsimp only [k2Weight]; simp [eq_comm])

private lemma weightedDegree_k2Weight (u : Fin 2) : weightedDegree k2Weight u = 1 := by
  rw [weightedDegree_def, tsum_fintype, sum_fin2_real]; fin_cases u <;> norm_num [k2Weight]

/-- Nontrivial witness on `Fin 2`: the complete graph $K_2$ has $\mathcal{L}(0, 1) = -1$ and
$h_0(0, 0) = 1$. -/
theorem exists_normLaplacian_ne_zero_fin2 :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (hw : IsSymmWeight w),
      opMatrixCoeff (normLaplacian w hw) 0 1 = -1 ∧ heatKernel w hw 0 0 0 = 1 := by
  refine ⟨k2Weight, isSymmWeight_k2Weight, ?_, heatKernel_zero_self _ _ 0⟩
  rw [opMatrixCoeff_normLaplacian_of_ne _ _ (by decide), weightedDegree_k2Weight 0,
    weightedDegree_k2Weight 1]; norm_num [k2Weight]

/-- Nontrivial uneven-fiber strong-regular covering witness ($K_3$ on `Fin 3` covering a `Fin 2`
base graph with a self-loop): $(\tilde{V}, \tilde{w})$ covers $(V, w)$ strongly and regularly at
$0$, $\pi^{-1}(\{0\}) = \{0\}$, $|\pi^{-1}(\{1\})| = 2$,
$\sigma_{\mathbb{R}}(\tilde{\mathcal{L}}) = \sigma_{\mathbb{R}}(\mathcal{L})$, and
$\tilde{h}_t(0, 1) = \frac{1}{\sqrt{2}}\,h_t(0, 1)$ for all $t \in \mathbb{R}$. -/
theorem exists_strongCovering_uneven_fibers_heatKernel :
    ∃ (w_tilde : Fin 3 → Fin 3 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (π : Fin 3 → Fin 2)
      (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w),
      (loopFreeSupportGraph w hw).Connected ∧ CoversStronglyRegularlyAt w_tilde w 0 ∧
        IsCovering w_tilde w π ∧ π ⁻¹' {0} = {0} ∧ Nat.card (π ⁻¹' {1}) = 2 ∧
        spectrum ℝ (normLaplacian w_tilde hw_tilde) = spectrum ℝ (normLaplacian w hw) ∧
        ∀ t : ℝ, heatKernel w_tilde hw_tilde t 0 1 =
          (1 / (Real.sqrt 2 : ℂ)) * heatKernel w hw t 0 1 := by
  let w_tilde : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = y then 0 else 1
  let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 0 then 0 else 2
  let π : Fin 3 → Fin 2 := fun x ↦ if x = 0 then 0 else 1
  let lam : Fin 2 → ℝ := fun v ↦ if v = 0 then 1 else 1 / 2
  have hw_tilde : IsSymmWeight w_tilde :=
    isSymmWeight_of_finite (fun x y ↦ by dsimp only [w_tilde]; split_ifs <;> norm_num)
      (fun x y ↦ by dsimp only [w_tilde]; simp [eq_comm])
  have hw : IsSymmWeight w :=
    isSymmWeight_of_finite (fun u v ↦ by dsimp only [w]; split_ifs <;> norm_num)
      (fun u v ↦ by dsimp only [w]; simp [and_comm])
  have hconn : (loopFreeSupportGraph w hw).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v; · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, by fin_cases u <;> fin_cases v <;> simp_all [w]⟩⟩
  have hcov : IsCoveringWith w_tilde w π lam := by
    rw [isCoveringWith_iff]
    refine ⟨fun v ↦ by fin_cases v; exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
      fun v ↦ by fin_cases v <;> norm_num [lam], fun u y ↦ ?_⟩
    classical
    let hu : (π ⁻¹' {u}).Finite := Set.toFinite _
    have hs : hu.toFinset = Finset.univ.filter fun z : Fin 3 ↦ π z = u := by ext z; simp
    rw [tsum_subtype_eq_sum_toFinset_aux hu fun z ↦ w_tilde z y, hs]
    fin_cases u <;> fin_cases y <;>
      norm_num [Finset.sum_filter, Fin.sum_univ_three, w_tilde, w, π, lam]
  have hx0 : π ⁻¹' {(0 : Fin 2)} = {0} := by ext x; fin_cases x <;> simp [π]
  have hinv : IsWeightInvariant (Equiv.Perm (Fin 3)) w_tilde := by
    rw [isWeightInvariant_iff]; intro σ a b; change w_tilde (σ a) (σ b) = w_tilde a b
    dsimp only [w_tilde]; simp [σ.injective.eq_iff]
  have hsr : CoversStronglyRegularlyAt w_tilde w 0 :=
    coversStronglyRegularlyAt_of_singleton_of_transitive hcov hinv hx0
      fun x ↦ ⟨Equiv.swap x 0, Equiv.swap_apply_left x 0⟩
  have hcard1 : Nat.card (π ⁻¹' {(1 : Fin 2)}) = 2 := by
    rw [show π ⁻¹' {(1 : Fin 2)} = ({1, 2} : Set (Fin 3)) by ext x; fin_cases x <;> simp [π],
      Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have hspec : spectrum ℝ (normLaplacian w_tilde hw_tilde) = spectrum ℝ (normLaplacian w hw) :=
    spectrum_normLaplacian_eq_of_coversStronglyRegularlyAt hw_tilde hw hconn fun x ↦ by
      obtain ⟨π_x, hcov_x, hx⟩ := (coversStronglyRegularlyAt_iff w_tilde w 0).mp hsr x
      exact ⟨π_x, hcov_x, fun _ ↦ Set.toFinite _, hx⟩
  refine ⟨w_tilde, w, π, hw_tilde, hw, hconn, hsr, hcov.isCovering, hx0, hcard1, hspec, fun t ↦ ?_⟩
  have heq := heatKernel_eq_inv_sqrt_card_of_preimage_singleton hw_tilde hw hconn hcov.isCovering
    (fun _ ↦ Set.toFinite _) hx0 t 1
  change heatKernel w_tilde hw_tilde t 0 1 =
    (1 / (Real.sqrt (Nat.card (π ⁻¹' {(1 : Fin 2)}) : ℝ) : ℂ)) * heatKernel w hw t 0 1 at heq
  rw [hcard1] at heq; simpa using heq

/-- Nontrivial negative witness on `Fin 2` separating normalized Laplacian spectra: loopless $K_2$
has $2 \in \sigma_{\mathbb{R}}(\mathcal{L}_{w_1})$, whereas the all-ones looped weight
$w_2 \equiv 1$ satisfies $\Vert \mathcal{L}_{w_2} \Vert \le 1$ so
$2 \notin \sigma_{\mathbb{R}}(\mathcal{L}_{w_2})$. -/
theorem exists_spectrum_normLaplacian_ne_fin2 :
    ∃ (w₁ w₂ : Fin 2 → Fin 2 → ℝ) (hw₁ : IsSymmWeight w₁) (hw₂ : IsSymmWeight w₂),
      (loopFreeSupportGraph w₁ hw₁).Connected ∧ (loopFreeSupportGraph w₂ hw₂).Connected ∧
        spectrum ℝ (normLaplacian w₁ hw₁) ≠ spectrum ℝ (normLaplacian w₂ hw₂) := by
  let w₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hw₁ := isSymmWeight_k2Weight
  have hw₂ : IsSymmWeight w₂ := isSymmWeight_of_finite (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
  have hc₁ : (loopFreeSupportGraph k2Weight hw₁).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v; · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, by simp [k2Weight, huv]⟩⟩
  have hc₂ : (loopFreeSupportGraph w₂ hw₂).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v; · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, zero_lt_one⟩⟩
  have hdeg₂ : ∀ u : Fin 2, weightedDegree w₂ u = 2 := fun u ↦ by
    rw [weightedDegree_def, tsum_fintype, sum_fin2_real]; norm_num [w₂]
  have hmem₁ : (2 : ℝ) ∈ spectrum ℝ (normLaplacian k2Weight hw₁) := by
    rw [spectrum.mem_iff]; rintro ⟨u_inv, hu_inv⟩
    let f : ℓ²(Fin 2) := deltaLp 0 - deltaLp 1
    have hf_ne : f ≠ 0 := fun hf0 ↦ by
      have h0 : f 0 = 0 := congrArg (fun g : ℓ²(Fin 2) ↦ g 0) hf0; simp [f] at h0
    have hLf : normLaplacian k2Weight hw₁ f = (2 : ℂ) • f := by
      ext u
      rw [normLaplacian_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, tsum_fintype,
        Fin.sum_univ_two, weightedDegree_k2Weight u, weightedDegree_k2Weight 0,
        weightedDegree_k2Weight 1, Real.sqrt_mul_self zero_le_one]
      fin_cases u <;> norm_num [f, k2Weight, FunLike.coe_sub, Pi.sub_apply, deltaLp_apply]
    have hsub :
        (algebraMap ℝ (ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2)) 2 - normLaplacian k2Weight hw₁) f = 0 := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hLf,
        sub_eq_zero]
      ext u; simp [Complex.real_smul]
    refine hf_ne ?_
    calc
      f = ((u_inv⁻¹ * u_inv : (ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2))ˣ) :
            ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2)) f := by simp
      _ = ((u_inv⁻¹ : (ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2))ˣ) : ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2))
            ((u_inv : ℓ²(Fin 2) →L[ℂ] ℓ²(Fin 2)) f) := rfl
      _ = 0 := by rw [hu_inv, hsub, map_zero]
  have hL₂_eq : normLaplacian w₂ hw₂ = ((1 / 2 : ℝ) : ℂ) • normLaplacian k2Weight hw₁ := by
    refine ext_opMatrixCoeff fun u v ↦ ?_
    rw [opMatrixCoeff_smul, opMatrixCoeff_normLaplacian, opMatrixCoeff_normLaplacian,
      weightedDegree_k2Weight u, weightedDegree_k2Weight v, hdeg₂ u, hdeg₂ v,
      Real.sqrt_mul_self zero_le_one, Real.sqrt_mul_self zero_le_two]
    fin_cases u <;> fin_cases v <;> norm_num [k2Weight, w₂]
  have hnot₂ : (2 : ℝ) ∉ spectrum ℝ (normLaplacian w₂ hw₂) := fun h2 ↦ by
    have hnorm₂ : ‖normLaplacian w₂ hw₂‖ ≤ 1 := by
      rw [hL₂_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [norm_normLaplacian_le_two k2Weight hw₁]
    have hbd := (spectrum.norm_le_norm_of_mem h2).trans hnorm₂
    rw [Real.norm_of_nonneg zero_le_two] at hbd; linarith
  exact ⟨k2Weight, w₂, hw₁, hw₂, hc₁, hc₂, fun heq ↦ hnot₂ (heq.symm ▸ hmem₁)⟩

end Witnesses

end WeightedGraph
