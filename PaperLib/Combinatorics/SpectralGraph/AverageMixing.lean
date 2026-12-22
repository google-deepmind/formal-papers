/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Generalized Average Mixing Matrices

This module develops the canonical carriers for instantaneous mixing matrices
`SimpleGraph.mixingMatrix`, standard average mixing matrices `SimpleGraph.stdAvgMixingMatrix`,
generalized average mixing matrices `SimpleGraph.avgMixingMatrix` with respect to Borel measures on
`ℝ`, and uniform average mixing `SimpleGraph.HasUniformAvgMixingWith`, together with basic carrier
API and prior-literature positivity and eigenvalue-multiplicity trace results.

## Main declarations

- **Mixing & average mixing matrices**: `SimpleGraph.mixingMatrix`, `SimpleGraph.mixingMatrix_def`,
  `SimpleGraph.mixingMatrix_apply`, `SimpleGraph.mixingMatrix_isSymm`,
  `SimpleGraph.mixingMatrix_transpose`, `SimpleGraph.mixingMatrix_nonneg`,
  `SimpleGraph.mixingMatrix_apply_le_one`, `SimpleGraph.sum_mixingMatrix_row`,
  `SimpleGraph.sum_mixingMatrix_col`, `SimpleGraph.mixingMatrix_neg`,
  `SimpleGraph.mixingMatrix_zero`, `SimpleGraph.continuous_mixingMatrix_apply`,
  `SimpleGraph.integrable_mixingMatrix_apply`, `SimpleGraph.memLp_two_trace_mixingMatrix`,
  `SimpleGraph.Iso.mixingMatrix_apply`, `SimpleGraph.stdAvgMixingMatrix`,
  `SimpleGraph.stdAvgMixingMatrix_def`, `SimpleGraph.stdAvgMixingMatrix_apply`,
  `SimpleGraph.stdAvgMixingMatrix_isSymm`, `SimpleGraph.stdAvgMixingMatrix_transpose`,
  `SimpleGraph.avgMixingMatrix`, `SimpleGraph.avgMixingMatrix_def`,
  `SimpleGraph.avgMixingMatrix_apply`, `SimpleGraph.HasUniformAvgMixingWith`,
  `SimpleGraph.hasUniformAvgMixingWith_def`, `SimpleGraph.Iso.avgMixingMatrix_apply`,
  `SimpleGraph.Iso.hasUniformAvgMixingWith_iff`, `SimpleGraph.avgMixingMatrix_dirac`,
  `SimpleGraph.avgMixingMatrix_smul_add_dirac`,
  `SimpleGraph.trace_avgMixingMatrix_of_hasUniformAvgMixingWith`.
- **Spectral cosine decomposition & positivity**: `SimpleGraph.mixingMatrix_eq_sum_cos_grid`,
  `SimpleGraph.mixingMatrix_eq_sum_cos`, `SimpleGraph.spectralProj_posSemidef`,
  `SimpleGraph.hadamard_spectralProj_posSemidef`, `SimpleGraph.stdAvgMixingMatrix_posSemidef`,
  `SimpleGraph.trace_stdAvgMixingMatrix`, `SimpleGraph.sum_sq_count_roots_div_card_le_trace_std`.

## References

* Pedro Baptista, Gabriel Coutinho, Vitor Marques, *Unexpected Averages of Mixing Matrices*,
  arXiv:2308.16378 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open MeasureTheory

namespace SimpleGraph

/-! ### 1. Mixing Matrix, Standard Average Mixing Matrix, and General Sampling Measures -/

section MixingDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The instantaneous mixing matrix `M(t) = U(t) ∘ U(t)*` of the continuous-time quantum walk on
a finite simple graph `G` at time `t : ℝ`, with `(u, v)` entry `‖U(t)_{u, v}‖^2`. -/
noncomputable def mixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ Complex.normSq (G.quantumWalk t u v)

/-- Definitional expansion of `SimpleGraph.mixingMatrix`. -/
theorem mixingMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    G.mixingMatrix t = Matrix.of fun u v ↦ Complex.normSq (G.quantumWalk t u v) := rfl

@[simp, grind =]
theorem mixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    G.mixingMatrix t u v = Complex.normSq (G.quantumWalk t u v) := rfl

/-- The instantaneous mixing matrix `G.mixingMatrix t` is symmetric. -/
theorem mixingMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    (G.mixingMatrix t).IsSymm := by
  ext u v
  simp [G.quantumWalk_apply_comm t u v]

@[simp, grind =]
theorem mixingMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    (G.mixingMatrix t)ᵀ = G.mixingMatrix t :=
  G.mixingMatrix_isSymm t

/-- Every entry of `G.mixingMatrix t` is nonnegative. -/
theorem mixingMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    0 ≤ G.mixingMatrix t u v :=
  Complex.normSq_nonneg _

/-- Every entry of `G.mixingMatrix t` is at most `1`. -/
theorem mixingMatrix_apply_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    G.mixingMatrix t u v ≤ 1 := by
  rw [mixingMatrix_apply, Complex.normSq_eq_norm_sq]
  nlinarith [G.norm_quantumWalk_apply_le_one t u v, norm_nonneg (G.quantumWalk t u v)]

/-- Every row of `G.mixingMatrix t` sums to `1`. -/
theorem sum_mixingMatrix_row (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u : V) :
    ∑ v : V, G.mixingMatrix t u v = 1 := by
  simp_rw [mixingMatrix_apply, Complex.normSq_eq_norm_sq]
  exact G.sum_norm_sq_quantumWalk_eq_one t u

/-- Every column of `G.mixingMatrix t` sums to `1`. -/
theorem sum_mixingMatrix_col (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (v : V) :
    ∑ u : V, G.mixingMatrix t u v = 1 := by
  have hsym := congrArg (fun M : Matrix V V ℝ ↦ ∑ u : V, M u v) (G.mixingMatrix_transpose t)
  simp only [Matrix.transpose_apply] at hsym
  rw [← hsym]
  exact G.sum_mixingMatrix_row t v

/-- Time reversal preserves `G.mixingMatrix`: `M(-t) = M(t)`. -/
@[simp, grind =]
theorem mixingMatrix_neg (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    G.mixingMatrix (-t) = G.mixingMatrix t := by
  ext u v
  rw [mixingMatrix_apply, mixingMatrix_apply]
  have hconj := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose t)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, G.quantumWalk_apply_comm t v u] at hconj
  rw [← hconj, Complex.normSq_conj]

/-- At time `t = 0`, `G.mixingMatrix 0 = 1`. -/
@[simp, grind =]
theorem mixingMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mixingMatrix 0 = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- Every entry `t ↦ G.mixingMatrix t u v` is continuous in `t : ℝ`. -/
theorem continuous_mixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Continuous (fun t : ℝ ↦ G.mixingMatrix t u v) := by
  simp_rw [mixingMatrix_apply, Complex.normSq_apply]
  exact ((Complex.continuous_re.comp (G.quantumWalk_continuous u v)).mul
    (Complex.continuous_re.comp (G.quantumWalk_continuous u v))).add
    ((Complex.continuous_im.comp (G.quantumWalk_continuous u v)).mul
    (Complex.continuous_im.comp (G.quantumWalk_continuous u v)))

/-- Every entry `t ↦ G.mixingMatrix t u v` is integrable against any finite measure `μ` on `ℝ`. -/
theorem integrable_mixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    [IsFiniteMeasure μ] (u v : V) :
    Integrable (fun t : ℝ ↦ G.mixingMatrix t u v) μ := by
  refine Integrable.of_bound (G.continuous_mixingMatrix_apply u v).aestronglyMeasurable 1
    (ae_of_all μ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (G.mixingMatrix_nonneg t u v)]
  exact G.mixingMatrix_apply_le_one t u v

private lemma memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ENNReal) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The diagonal trace `t ↦ (G.mixingMatrix t).trace` belongs to `L²(μ)` for any finite
measure `μ` on `ℝ`. -/
theorem memLp_two_trace_mixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    MemLp (fun t : ℝ ↦ (G.mixingMatrix t).trace) 2 μ := by
  refine memLp_finset_sum_real 2 Finset.univ (fun u t ↦ G.mixingMatrix t u u) fun u _ ↦ ?_
  refine MemLp.of_bound (G.continuous_mixingMatrix_apply u u).aestronglyMeasurable 1
    (ae_of_all μ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (G.mixingMatrix_nonneg t u u)]
  exact G.mixingMatrix_apply_le_one t u u

/-- Graph isomorphisms preserve entries of `mixingMatrix`. -/
@[grind =]
theorem Iso.mixingMatrix_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℝ) (u v : V) :
    H.mixingMatrix t (e u) (e v) = G.mixingMatrix t u v := by
  simp [SimpleGraph.mixingMatrix_apply, e.quantumWalk_apply]

/-- The standard average mixing matrix `M̂ = ∑ θ, E_θ ∘ E_θ` of a finite simple graph `G`. -/
noncomputable def stdAvgMixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    ∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ u v * G.spectralProj θ u v

/-- Definitional expansion of `SimpleGraph.stdAvgMixingMatrix`. -/
theorem stdAvgMixingMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.stdAvgMixingMatrix = Matrix.of fun u v ↦
      ∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ u v * G.spectralProj θ u v := rfl

@[simp, grind =]
theorem stdAvgMixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.stdAvgMixingMatrix u v =
      ∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ u v * G.spectralProj θ u v := rfl

/-- The standard average mixing matrix `G.stdAvgMixingMatrix` is symmetric. -/
theorem stdAvgMixingMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.stdAvgMixingMatrix.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, stdAvgMixingMatrix_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have ht := congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.spectralProj_transpose θ)
  simp only [Matrix.transpose_apply] at ht
  rw [← ht]

@[simp, grind =]
theorem stdAvgMixingMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.stdAvgMixingMatrixᵀ = G.stdAvgMixingMatrix :=
  G.stdAvgMixingMatrix_isSymm

/-- The generalized average mixing matrix `M̂_μ = ∫ M(t) ∂μ(t)` of a finite simple graph `G`
under a measure `μ` on `ℝ`. -/
noncomputable def avgMixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∫ t, G.mixingMatrix t u v ∂μ

/-- Definitional expansion of `SimpleGraph.avgMixingMatrix`. -/
theorem avgMixingMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) :
    G.avgMixingMatrix μ = Matrix.of fun u v ↦ ∫ t, G.mixingMatrix t u v ∂μ := rfl

@[simp, grind =]
theorem avgMixingMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ)
    (u v : V) :
    G.avgMixingMatrix μ u v = ∫ t, G.mixingMatrix t u v ∂μ := rfl

/-- `G` admits uniform average mixing with respect to `μ` if `G.avgMixingMatrix μ = |V|⁻¹ • J`. -/
def HasUniformAvgMixingWith (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) : Prop :=
  ∀ u v : V, G.avgMixingMatrix μ u v = (Fintype.card V : ℝ)⁻¹

/-- Definitional expansion of `SimpleGraph.HasUniformAvgMixingWith`. -/
theorem hasUniformAvgMixingWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) :
    G.HasUniformAvgMixingWith μ ↔
      ∀ u v : V, G.avgMixingMatrix μ u v = (Fintype.card V : ℝ)⁻¹ := Iff.rfl

/-- Graph isomorphisms preserve entries of `avgMixingMatrix`. -/
@[grind =]
theorem Iso.avgMixingMatrix_apply {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (μ : Measure ℝ) (u v : V) :
    H.avgMixingMatrix μ (e u) (e v) = G.avgMixingMatrix μ u v := by
  rw [SimpleGraph.avgMixingMatrix_apply, SimpleGraph.avgMixingMatrix_apply]
  congr 1 with t
  exact e.mixingMatrix_apply t u v

/-- Graph isomorphisms preserve and reflect `HasUniformAvgMixingWith`. -/
theorem Iso.hasUniformAvgMixingWith_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (μ : Measure ℝ) :
    H.HasUniformAvgMixingWith μ ↔ G.HasUniformAvgMixingWith μ := by
  rw [hasUniformAvgMixingWith_def, hasUniformAvgMixingWith_def, Fintype.card_congr e.toEquiv]
  refine ⟨fun h u v ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← e.avgMixingMatrix_apply μ u v]; exact h (e u) (e v)
  · have hxy := e.avgMixingMatrix_apply μ (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hxy
    rw [hxy]; exact h (e.symm x) (e.symm y)

/-- Under a Dirac measure `Measure.dirac a`, `G.avgMixingMatrix (Measure.dirac a)` coincides
with the instantaneous mixing matrix `G.mixingMatrix a`. -/
@[simp, grind =]
theorem avgMixingMatrix_dirac (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    G.avgMixingMatrix (Measure.dirac a) = G.mixingMatrix a := by
  ext u v
  rw [avgMixingMatrix_apply]
  exact integral_dirac' _ a (G.continuous_mixingMatrix_apply u v).stronglyMeasurable

/-- For a two-point discrete mixture `p • Measure.dirac a + q • Measure.dirac b` with finite
weights `p, q : ENNReal`, `G.avgMixingMatrix` evaluates as the convex/linear combination of the
instantaneous mixing matrices at `a` and `b`. -/
theorem avgMixingMatrix_smul_add_dirac (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ENNReal} (hp : p ≠ ⊤) (hq : q ≠ ⊤) (a b : ℝ) (u v : V) :
    G.avgMixingMatrix (p • Measure.dirac a + q • Measure.dirac b) u v =
      p.toReal * G.mixingMatrix a u v + q.toReal * G.mixingMatrix b u v := by
  have hpfin : IsFiniteMeasure (p • Measure.dirac a) := ⟨by simp [hp.lt_top]⟩
  have hqfin : IsFiniteMeasure (q • Measure.dirac b) := ⟨by simp [hq.lt_top]⟩
  rw [avgMixingMatrix_apply,
    integral_add_measure (G.integrable_mixingMatrix_apply _ u v)
      (G.integrable_mixingMatrix_apply _ u v),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' _ a (G.continuous_mixingMatrix_apply u v).stronglyMeasurable,
    integral_dirac' _ b (G.continuous_mixingMatrix_apply u v).stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]

/-- The trace of `G.avgMixingMatrix μ` when `G.HasUniformAvgMixingWith μ` on a nonempty
graph is `1`. -/
theorem trace_avgMixingMatrix_of_hasUniformAvgMixingWith (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] {μ : Measure ℝ} (h : G.HasUniformAvgMixingWith μ) :
    (G.avgMixingMatrix μ).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end MixingDefinitions

/-! ### 2. Spectral Cosine Decomposition and Positivity -/

section SpectralDecompAndPositivity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exp_sub_mul_I_eq_cos_add_sin (x y t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) =
      (Real.cos ((x - y) * t) : ℂ) +
        Complex.I * (Real.sin ((x - y) * t) : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have hexp : Complex.I * (t : ℂ) * (x : ℂ) +
      starRingEnd ℂ (Complex.I * (t : ℂ) * (y : ℂ)) =
      (((x - y) * t : ℝ) : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal]
    ring
  rw [hexp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]

/-- Spectral cosine grid decomposition of `G.mixingMatrix t`. -/
theorem mixingMatrix_eq_sum_cos_grid (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    G.mixingMatrix t u v =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        Real.cos ((θ₁ - θ₂) * t) * (G.spectralProj θ₁ u v * G.spectralProj θ₂ u v) := by
  have hprod :
      (G.quantumWalk t u v * starRingEnd ℂ (G.quantumWalk t u v)) =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        ((Real.cos ((θ₁ - θ₂) * t) : ℂ) + Complex.I * (Real.sin ((θ₁ - θ₂) * t) : ℂ)) *
          ((G.spectralProj θ₁ u v * G.spectralProj θ₂ u v : ℝ) : ℂ) := by
    nth_rw 1 [G.quantumWalk_apply_eq_sum_spectralProj t u v]
    nth_rw 1 [G.quantumWalk_apply_eq_sum_spectralProj t u v]
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
    have h1 : (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) * (G.spectralProj θ₁ u v : ℂ)) *
        (starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (θ₂ : ℂ))) *
          (G.spectralProj θ₂ u v : ℂ)) =
        (Complex.exp (Complex.I * (t : ℂ) * (θ₁ : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ) * (θ₂ : ℂ)))) *
          ((G.spectralProj θ₁ u v * G.spectralProj θ₂ u v : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, exp_sub_mul_I_eq_cos_add_sin]
  have hre := congrArg Complex.re hprod
  have hre_left : (G.quantumWalk t u v * starRingEnd ℂ (G.quantumWalk t u v)).re =
      G.mixingMatrix t u v := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, mixingMatrix_apply]
  have hre_term (a b : ℝ) :
      (((Real.cos ((a - b) * t) : ℂ) + Complex.I * (Real.sin ((a - b) * t) : ℂ)) *
        ((G.spectralProj a u v * G.spectralProj b u v : ℝ) : ℂ)).re =
      Real.cos ((a - b) * t) * (G.spectralProj a u v * G.spectralProj b u v) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  rw [hre_left] at hre
  rw [hre]
  simp_rw [Complex.re_sum, hre_term]

private lemma sum_ordered_pairs_eq_grid {S : Finset ℝ} (f : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, f x y = f y x) :
    ∑ x ∈ S, ∑ y ∈ S, f x y =
      (∑ x ∈ S, f x x) +
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
  rw [← Finset.sum_product']
  have hsplit : S ×ˢ S =
      ((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy x y with h | rfl | h <;> tauto
  have hd1 : Disjoint ((S ×ˢ S).filter (fun p ↦ p.1 = p.2))
      ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; linarith
  have hd2 : Disjoint
      (((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪ ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)))
      ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h2.2]
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 = p.2), f p.1 p.2 = ∑ x ∈ S, f x x := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        ext
        · exact h
        · exact (Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
  have hswap : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩, rfl⟩)
      (fun p _ ↦ hsym p.1 p.2)
  conv_lhs => rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, hdiag, hswap]
  ring

/-- Spectral cosine formula for the instantaneous mixing matrix `G.mixingMatrix t`. -/
theorem mixingMatrix_eq_sum_cos (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (u v : V) :
    G.mixingMatrix t u v =
      G.stdAvgMixingMatrix u v +
        2 * ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) * Real.cos ((p.1 - p.2) * t) := by
  rw [G.mixingMatrix_eq_sum_cos_grid t u v,
    sum_ordered_pairs_eq_grid (S := G.spectrumMultiset.toFinset)
      (fun x y ↦ Real.cos ((x - y) * t) * (G.spectralProj x u v * G.spectralProj y u v))
      (fun x y ↦ by
        rw [show x - y = -(y - x) by ring, neg_mul, Real.cos_neg, mul_comm (G.spectralProj x u v)])]
  simp only [sub_self, zero_mul, Real.cos_zero, one_mul, stdAvgMixingMatrix_apply]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

omit [Fintype V] [DecidableEq V] in
private lemma posSemidef_finset_sum {V' ι : Type*} (s : Finset ι)
    (f : ι → Matrix V' V' ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every spectral projection `G.spectralProj θ` is positive semidefinite. -/
theorem spectralProj_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    (G.spectralProj θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.spectralProj_isSymm θ, fun x ↦ ?_⟩
  have hidemp : (G.spectralProj θ)ᵀ * G.spectralProj θ = G.spectralProj θ := by
    rw [G.spectralProj_transpose θ, G.spectralProj_mul_self θ]
  have hquad : star x ⬝ᵥ G.spectralProj θ *ᵥ x =
      star (G.spectralProj θ *ᵥ x) ⬝ᵥ (G.spectralProj θ *ᵥ x) := by
    conv_lhs => rw [← hidemp]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, star_trivial, star_trivial]
  rw [hquad]
  exact dotProduct_self_star_nonneg _

/-- By the Schur product theorem, `G.spectralProj θ₁ ⊙ G.spectralProj θ₂` is positive
semidefinite for all eigenvalues `θ₁, θ₂`. -/
theorem hadamard_spectralProj_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] (θ₁ θ₂ : ℝ) :
    ((G.spectralProj θ₁).hadamard (G.spectralProj θ₂)).PosSemidef :=
  (G.spectralProj_posSemidef θ₁).hadamard (G.spectralProj_posSemidef θ₂)

/-- The standard average mixing matrix `G.stdAvgMixingMatrix` is positive semidefinite. -/
theorem stdAvgMixingMatrix_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.stdAvgMixingMatrix.PosSemidef := by
  have heq : G.stdAvgMixingMatrix =
      ∑ θ ∈ G.spectrumMultiset.toFinset, (G.spectralProj θ).hadamard (G.spectralProj θ) := by
    ext u v
    simp [Matrix.sum_apply, Matrix.hadamard_apply, stdAvgMixingMatrix_apply]
  rw [heq]
  exact posSemidef_finset_sum G.spectrumMultiset.toFinset
    (fun θ ↦ (G.spectralProj θ).hadamard (G.spectralProj θ))
    fun θ _ ↦ G.hadamard_spectralProj_posSemidef θ θ

/-- Explicit formula for `G.stdAvgMixingMatrix.trace` as the sum of squared diagonal entries of
all spectral projections `G.spectralProj θ`. -/
theorem trace_stdAvgMixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.stdAvgMixingMatrix.trace =
      ∑ θ ∈ G.spectrumMultiset.toFinset, ∑ u : V, (G.spectralProj θ u u) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, stdAvgMixingMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun u _ ↦ (sq _).symm

/-- Cauchy–Schwarz lower bound `(∑ θ, m_θ^2) / |V| ≤ tr(M̂)` relating eigenvalue multiplicities
to the trace of the standard average mixing matrix. -/
theorem sum_sq_count_roots_div_card_le_trace_std (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ θ ∈ G.spectrumMultiset.toFinset,
        (((G.adjMatrix ℝ).charpoly.roots.count θ : ℝ) ^ 2)) / (Fintype.card V : ℝ) ≤
      G.stdAvgMixingMatrix.trace := by
  by_cases hV : Fintype.card V = 0
  · simp only [hV, CharP.cast_eq_zero, div_zero, trace_stdAvgMixingMatrix]
    exact Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  rw [trace_stdAvgMixingMatrix, Finset.sum_div]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  rw [← G.trace_spectralProj_eq_count_roots θ, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun _ ↦ (1 : ℝ)) (fun u : V ↦ G.spectralProj θ u u)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  exact (div_le_iff₀' hn_pos).mpr hcs

end SpectralDecompAndPositivity

end SimpleGraph
