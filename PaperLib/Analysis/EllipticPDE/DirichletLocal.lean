module

public import PaperLib.Analysis.EllipticPDE.DirichletFlattening
public import PaperLib.Analysis.EllipticPDE.DirichletResolvent

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-!
# Local `W^{2,p}` Regularity Infrastructure and Interior Bootstrap

This module provides the local building blocks for the Calderón–Zygmund `W^{2,p}` regularity
bootstrap on bounded `C^{1,1}` domains:

* `TauCeti.PDE.DirichletW2p.matrixToCLM` and `traceCLM_matrixToCLM_comp`: exact bridge between
  non-divergence matrix coefficients and operator traces (no symmetry required);
* `wkp2_ae_eq_of_value_ae_eq` and `exists_wkp2_of_le_of_isBounded`: cross-exponent weak-derivative
  agreement and downward `W^{2,p}` inclusion on bounded domains;
* `memLp_value_and_gradient_of_wkp2_top_subcritical`: subcritical `W^{2,p}(E) → W^{1,s}_loc(E)`
  gain for `p ≤ s`, `p⁻¹ - s⁻¹ < (dim E)⁻¹`;
* `tracePerturbL` and `memLp_leibniz_trace_rhs`: bounded trace perturbation operators and shared
  `Lˢ` domination for localized Leibniz right-hand sides;
* `exists_interior_bootstrap_step`: local interior one-step regularity bootstrap around any
  interior point `x₀ ∈ Ω`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Gradient ContDiff

namespace TauCeti.PDE.DirichletW2p

/-! ### Matrix-to-operator bridge and trace identity -/

section MatrixTrace

/-- Continuous linear endomorphism of `ℝⁿ` represented by an `n × n` real matrix `A`. -/
def matrixToCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem matrixToCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixToCLM A v i = ∑ j : Fin n, A i j * v j := by
  simp [matrixToCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

@[simp]
theorem matrixToCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM (A - B) = matrixToCLM A - matrixToCLM B := by
  ext v i
  simp [matrixToCLM_apply, sub_mul, Finset.sum_sub_distrib]

theorem continuous_matrixToCLM {n : ℕ} :
    Continuous (matrixToCLM (n := n)) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := matrixToCLM
      map_add' := fun A B ↦ by
        ext v i
        simp [matrixToCLM_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        ext v i
        simp [matrixToCLM_apply, mul_assoc, Finset.mul_sum] }
  exact L.continuous_of_finiteDimensional

theorem inner_matrixToCLM_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪matrixToCLM A ξ, ξ⟫_ℝ = A.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, matrixToCLM_apply, Matrix.mulVec, dotProduct]

/-- Exact trace pairing between `matrixToCLM A` and any linear endomorphism `H` of `ℝⁿ`, matching
the principal part of `strongNonDivergenceOp` with no symmetry assumption on `A`. -/
theorem traceCLM_matrixToCLM_comp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    traceCLM ℝ (EuclideanSpace ℝ (Fin n)) ((matrixToCLM A).comp H) =
      ∑ i : Fin n, ∑ j : Fin n,
        A i j * ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  rw [TauCeti.traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪EuclideanSpace.basisFun (Fin n) ℝ i,
      ((matrixToCLM A).comp H).toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ =
      matrixToCLM A (H (EuclideanSpace.single i 1)) i := by
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]
    simp [EuclideanSpace.inner_single_right]
  rw [h1, matrixToCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.inner_single_right]

end MatrixTrace

/-! ### Cross-exponent weak derivative compatibility and downward inclusion -/

section CrossExponent

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Cross-exponent agreement of weak gradients and weak Hessians: if `u ∈ W^{2,p}(Ω)` and
`v ∈ W^{2,s}(Ω)` have equal values almost everywhere, then their weak gradients and weak Hessians
also agree almost everywhere. -/
theorem wkp2_ae_eq_of_value_ae_eq {Omega : Opens E} {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {u : Wkp (volume : Measure E) Omega p 2} {v : Wkp (volume : Measure E) Omega s 2}
    (huv : (Wkp.value 2 u : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)] Wkp.value 2 v) :
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E)
        =ᵐ[volume.restrict (Omega : Set E)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) ∧
      (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E)
        =ᵐ[volume.restrict (Omega : Set E)] Wkp.iteratedGradient 1 v := by
  have huv1 : (Wkp.value 1 (Wkp.lowerOrder 1 u) : E → ℝ)
      =ᵐ[volume.restrict (Omega : Set E)] Wkp.value 1 (Wkp.lowerOrder 1 v) := by
    simpa only [Wkp.value_succ] using huv
  have hgrad : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E)
      =ᵐ[volume.restrict (Omega : Set E)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) := by
    have h := (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).ae_eq
      ((Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 v)).congr_ae huv1.symm)
    filter_upwards [h] with x hx
    exact innerSL_inj.1 hx
  have hhess : (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E)
      =ᵐ[volume.restrict (Omega : Set E)] Wkp.iteratedGradient 1 v :=
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).ae_eq
      ((Wkp.hasWeakFDerivOn_iteratedGradient 0 v).congr_ae hgrad.symm)
  exact ⟨hgrad, hhess⟩

private lemma lp_norm_toLp_mono_le {F : Type*} [NormedAddCommGroup F] {Omega : Opens E}
    (hΩb : Bornology.IsBounded (Omega : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqp : q ≤ p) (f : Lp F p (volume.restrict (Omega : Set E))) :
    ∃ g : Lp F q (volume.restrict (Omega : Set E)),
      (g : E → F) =ᵐ[volume.restrict (Omega : Set E)] f ∧
      ‖g‖ ≤ (volume (Omega : Set E)).toReal ^ (1 / q.toReal - 1 / p.toReal) * ‖f‖ := by
  have hfin : volume (Omega : Set E) < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hmem : MemLp (f : E → F) q (volume.restrict (Omega : Set E)) :=
    (Lp.memLp f).mono_exponent hqp
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable f)
  rw [Measure.restrict_apply_univ] at hle
  have hpow_ne : volume (Omega : Set E) ^ (1 / q.toReal - 1 / p.toReal) ≠ ⊤ := by
    have h1q : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hnn : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
      rw [sub_nonneg]
      by_cases hp_top : p = ⊤
      · subst hp_top; simp
      · have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
        have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one h1q).ne' hq_top
        exact one_div_le_one_div_of_le hq0 (ENNReal.toReal_mono hp_top hqp)
    exact ENNReal.rpow_ne_top_of_nonneg hnn hfin.ne
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hpow_ne) hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hto
  linarith

private lemma exists_w1p_down_clm {Omega : Opens E} (hΩb : Bornology.IsBounded (Omega : Set E))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    ∃ T : W1p (volume : Measure E) Omega p →L[ℝ] W1p (volume : Measure E) Omega q,
      ∀ u, (W1p.value (T u) : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)] W1p.value u ∧
        (W1p.gradient (T u) : E → E) =ᵐ[volume.restrict (Omega : Set E)] W1p.gradient u := by
  have hfin : volume (Omega : Set E) < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let C : ℝ := (volume (Omega : Set E)).toReal ^ (1 / q.toReal - 1 / p.toReal)
  have hC : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let toW1p : W1p (volume : Measure E) Omega p → W1p (volume : Measure E) Omega q := fun u ↦
    let hv : MemLp (W1p.value u) q (volume.restrict (Omega : Set E)) :=
      (Lp.memLp _).mono_exponent hqp
    let hg : MemLp (W1p.gradient u) q (volume.restrict (Omega : Set E)) :=
      (Lp.memLp _).mono_exponent hqp
    W1p.mk (hv.toLp _) (hg.toLp _)
      (((W1p.hasWeakFDerivOn u).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
        (hg.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
  have hval : ∀ u, (W1p.value (toW1p u) : E → ℝ)
      =ᵐ[volume.restrict (Omega : Set E)] W1p.value u := fun u ↦ by
    dsimp only [toW1p]
    rw [W1p.value_mk]
    exact MemLp.coeFn_toLp _
  have hgrad : ∀ u, (W1p.gradient (toW1p u) : E → E)
      =ᵐ[volume.restrict (Omega : Set E)] W1p.gradient u := fun u ↦ by
    dsimp only [toW1p]
    rw [W1p.gradient_mk]
    exact MemLp.coeFn_toLp _
  let L : W1p (volume : Measure E) Omega p →ₗ[ℝ] W1p (volume : Measure E) Omega q :=
    { toFun := toW1p
      map_add' := fun u v ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [hval (u + v), W1p.value_add_ae u v,
          W1p.value_add_ae (toW1p u) (toW1p v), hval u, hval v] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5])
      map_smul' := fun r u ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [hval (r • u), W1p.value_smul_ae r u,
          W1p.value_smul_ae r (toW1p u), hval u] with x h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4]) }
  refine ⟨L.mkContinuous (2 * C) fun u ↦ ?_, fun u ↦ ⟨hval u, hgrad u⟩⟩
  obtain ⟨gv, hgv, hgv_n⟩ := lp_norm_toLp_mono_le hΩb hqp (W1p.value u)
  obtain ⟨gg, hgg, hgg_n⟩ := lp_norm_toLp_mono_le hΩb hqp (W1p.gradient u)
  have hvn : ‖W1p.value (toW1p u)‖ ≤ C * ‖u‖ := by
    have heq : W1p.value (toW1p u) = gv := Lp.ext ((hval u).trans hgv.symm)
    rw [heq]
    exact hgv_n.trans (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) hC)
  have hgn : ‖W1p.gradient (toW1p u)‖ ≤ C * ‖u‖ := by
    have heq : W1p.gradient (toW1p u) = gg := Lp.ext ((hgrad u).trans hgg.symm)
    rw [heq]
    exact hgg_n.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) hC)
  have hsum := W1p.norm_le_norm_value_add_norm_gradient (toW1p u)
  change ‖toW1p u‖ ≤ 2 * C * ‖u‖
  linarith

/-- **Downward `W^{2,p}` inclusion on bounded domains.** If `Ω` is bounded and `1 ≤ q ≤ p`, then
every `u ∈ W^{2,p}(Ω)` defines an element `v ∈ W^{2,q}(Ω)` with the same a.e. value, preserving
membership in `W^{1,·}_0(Ω)`. -/
theorem exists_wkp2_of_le_of_isBounded {Omega : Opens E}
    (hΩb : Bornology.IsBounded (Omega : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Wkp (volume : Measure E) Omega p 2) :
    ∃ v : Wkp (volume : Measure E) Omega q 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)] Wkp.value 2 u ∧
      (Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        Wkp.firstOrder 1 v ∈ w1p0Submodule volume Omega q) := by
  have hfin : volume (Omega : Set E) < ⊤ := hΩb.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  obtain ⟨T, hT⟩ := exists_w1p_down_clm (Omega := Omega) hΩb hqp
  let w₁ : Wkp (volume : Measure E) Omega q 1 := T (Wkp.firstOrder 1 u)
  have hDmem : MemLp (Wkp.iteratedGradient 1 u) q (volume.restrict (Omega : Set E)) :=
    (Lp.memLp _).mono_exponent hqp
  have hweak : HasWeakFDerivOn (volume : Measure E) Omega (Wkp.iteratedGradient 0 w₁)
      (hDmem.toLp _) := by
    have hgrad : (Wkp.iteratedGradient 0 w₁ : E → E)
        =ᵐ[volume.restrict (Omega : Set E)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
      rw [Wkp.iteratedGradient_zero]
      exact (hT (Wkp.firstOrder 1 u)).2.trans (by rw [Wkp.gradient_firstOrder_one])
    exact ((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae hgrad.symm).congr_ae_deriv
      hDmem.coeFn_toLp.symm
  let v : Wkp (volume : Measure E) Omega q 2 := Wkp.mk 0 w₁ (hDmem.toLp _) hweak
  have hv_lo : Wkp.firstOrder 1 v = T (Wkp.firstOrder 1 u) := by
    rw [Wkp.firstOrder_one, Wkp.lowerOrder_mk]
  refine ⟨v, ?_, fun hu0 ↦ ?_⟩
  · rw [Wkp.value_succ, Wkp.lowerOrder_mk, Wkp.value_one]
    exact (hT (Wkp.firstOrder 1 u)).1.trans (by rw [Wkp.value_firstOrder])
  · rw [hv_lo]
    refine w1p0Submodule_subset_of_isClosed
      ((w1p0Submodule volume Omega q).isClosed.preimage T.continuous) (fun φ ↦ ?_) hu0
    have hTφ : T (W1p.ofTestFunctionₗ volume Omega p φ) = W1p.ofTestFunctionₗ volume Omega q φ := by
      refine W1p.ext_value (Lp.ext ?_)
      exact (hT _).1.trans ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ).trans
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := q) φ).symm)
    exact Set.mem_preimage.2 (hTφ ▸ W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)

end CrossExponent

/-! ### Whole-space subcritical Sobolev gain for `W^{2,p}(E)` -/

section SubcriticalGain

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Every `u ∈ W^{2,p}(E)` has both `u` and `∇u` in `Lˢ(B)` on any bounded set `B` whenever
`1 ≤ p ≤ s < ∞` and `p⁻¹ - s⁻¹ < (dim E)⁻¹`. -/
theorem memLp_value_and_gradient_of_wkp2_top_subcritical
    {p s : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (Module.finrank ℝ E : ℝ)⁻¹)
    {B : Set E} (hBc : IsCompact (closure B))
    (u : Wkp (volume : Measure E) ⊤ (p : ℝ≥0∞) 2) :
    MemLp (Wkp.value 2 u) (s : ℝ≥0∞) (volume.restrict B) ∧
      MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) (s : ℝ≥0∞) (volume.restrict B) := by
  have hBtop : closure B ⊆ ((⊤ : Opens E) : Set E) := subset_univ _
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume)
    (Ω := (⊤ : Opens E)) hps hgap hBc hBtop
  have hs_pos : (0 : ℝ≥0∞) < s :=
    lt_of_lt_of_le zero_lt_one ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans (ENNReal.coe_le_coe.2 hps))
  have hval : MemLp (Wkp.value 2 u) (s : ℝ≥0∞) (volume.restrict B) := by
    have hle := hC (Wkp.firstOrder 1 u)
    rw [Wkp.value_firstOrder] at hle
    exact (memLp_iff_eLpNorm_of_pos hs_pos).2 (hle.trans_lt (by finiteness))
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i, MemLp (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x, b i⟫_ℝ)
      (s : ℝ≥0∞) (volume.restrict B) := fun i ↦ by
    let T_val : E →L[ℝ] ℝ := innerSL ℝ (b i)
    let T_grad : (E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E (b i)).comp
        (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearMap
    let fLp : Lp ℝ (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens E) : Set E)) :=
      T_val.compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
    let gLp : Lp E (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens E) : Set E)) :=
      T_grad.compLp (Wkp.iteratedGradient 1 u)
    have hweak : HasWeakFDerivOn (volume : Measure E) ⊤ fLp (fun x ↦ innerSL ℝ (gLp x)) := by
      have h1 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp T_val
      refine (h1.congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [T_val.coeFn_compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))] with x hx
        rw [hx]
      · filter_upwards [T_grad.coeFn_compLp (Wkp.iteratedGradient 1 u)] with x hx
        ext v
        rw [ContinuousLinearMap.comp_apply, hx]
        change ⟪b i, Wkp.iteratedGradient 1 u x v⟫_ℝ =
          ⟪(Wkp.iteratedGradient 1 u x).adjoint (b i), v⟫_ℝ
        exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    let gi : W1p (volume : Measure E) ⊤ (p : ℝ≥0∞) := W1p.mk fLp gLp hweak
    have hgi_ae : (W1p.value gi : E → ℝ) =ᵐ[volume.restrict B]
        fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x, b i⟫_ℝ := by
      have htop := T_val.coeFn_compLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ B) htop] with x hx
      rw [W1p.value_mk, hx, innerSL_apply_apply, real_inner_comm]
    have hmem_gi : MemLp (W1p.value gi) (s : ℝ≥0∞) (volume.restrict B) :=
      (memLp_iff_eLpNorm_of_pos hs_pos).2 ((hC gi).trans_lt (by finiteness))
    exact hmem_gi.ae_eq hgi_ae
  have hsum_set : ∀ t : Finset (Fin (Module.finrank ℝ E)),
      MemLp (fun x ↦ ∑ i ∈ t, ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x, b i⟫_ℝ • b i)
        (s : ℝ≥0∞) (volume.restrict B) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      have ha_smul : MemLp (fun x ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x, b a⟫_ℝ • b a)
          (s : ℝ≥0∞) (volume.restrict B) :=
        (ContinuousLinearMap.toSpanSingleton ℝ (b a)).comp_memLp' (hcoord a)
      exact (ha_smul.add ih).ae_eq (Filter.Eventually.of_forall fun x ↦ (Finset.sum_cons ha).symm)
  have hsum := hsum_set Finset.univ
  refine ⟨hval, hsum.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hrepr := b.sum_repr' (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
  simpa only [real_inner_comm (b _)] using hrepr

end SubcriticalGain

/-! ### Bounded trace perturbation operator and shared Leibniz `Lˢ` domination -/

section TracePerturbation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Bounded linear perturbation operator `w ↦ (2π)⁻² tr(B(x) ∘ D²w(x))` on `W^{2,p}(U)` for a
measurable uniformly bounded field `B : E → (E →L[ℝ] E)`. -/
def tracePerturbL (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : E → (E →L[ℝ] E)) (hBm : AEStronglyMeasurable B (volume.restrict (U : Set E)))
    {ε : ℝ} (hε : 0 ≤ ε) (hBε : ∀ x, ‖B x‖ ≤ ε) :
    Wkp (volume : Measure E) U p 2 →L[ℝ] Lp ℝ p (volume.restrict (U : Set E)) :=
  let c : ℝ := ((2 * π) ^ 2)⁻¹
  have hc : 0 ≤ c := by positivity
  have hmem : ∀ w : Wkp (volume : Measure E) U p 2,
      MemLp (fun x ↦ c * traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x)) p
        (volume.restrict (U : Set E)) := fun w ↦ by
    have hcomp_m : AEStronglyMeasurable
        (fun x ↦ B x ∘L Wkp.iteratedGradient 1 w x) (volume.restrict (U : Set E)) :=
      (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E)
        (G := E)).continuous.comp_aestronglyMeasurable
        (hBm.prodMk (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)))
    have htr_m : AEStronglyMeasurable
        (fun x ↦ c * traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x))
        (volume.restrict (U : Set E)) :=
      ((traceCLM ℝ E).continuous.comp_aestronglyMeasurable hcomp_m).const_mul c
    refine MemLp.of_le ((Lp.memLp (Wkp.iteratedGradient 1 w)).norm.const_mul
      (c * ‖traceCLM ℝ E‖ * ε)) htr_m (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    calc c * |traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x)|
        ≤ c * (‖traceCLM ℝ E‖ * ‖B x ∘L Wkp.iteratedGradient 1 w x‖) := by
          gcongr; exact (traceCLM ℝ E).le_opNorm _
      _ ≤ c * (‖traceCLM ℝ E‖ * (‖B x‖ * ‖Wkp.iteratedGradient 1 w x‖)) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ c * (‖traceCLM ℝ E‖ * (ε * ‖Wkp.iteratedGradient 1 w x‖)) := by
          gcongr; exact hBε x
      _ = c * ‖traceCLM ℝ E‖ * ε * ‖Wkp.iteratedGradient 1 w x‖ := by ring
  let L : Wkp (volume : Measure E) U p 2 →ₗ[ℝ] Lp ℝ p (volume.restrict (U : Set E)) :=
    { toFun := fun w ↦ (hmem w).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        have hH : (Wkp.iteratedGradient 1 (u + v) : E → E →L[ℝ] E)
            =ᵐ[volume.restrict (U : Set E)] fun x ↦
              Wkp.iteratedGradient 1 u x + Wkp.iteratedGradient 1 v x := by
          have heq : Wkp.iteratedGradient 1 (u + v) =
              Wkp.iteratedGradient 1 u + Wkp.iteratedGradient 1 v := by
            simp only [← Wkp.iteratedGradientL_apply, map_add]
          rw [heq]
          exact Lp.coeFn_add _ _
        filter_upwards [(hmem (u + v)).coeFn_toLp, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, hH] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, ContinuousLinearMap.comp_add, map_add, mul_add]
      map_smul' := fun r u ↦ Lp.ext <| by
        have hH : (Wkp.iteratedGradient 1 (r • u) : E → E →L[ℝ] E)
            =ᵐ[volume.restrict (U : Set E)] fun x ↦ r • Wkp.iteratedGradient 1 u x := by
          have heq : Wkp.iteratedGradient 1 (r • u) = r • Wkp.iteratedGradient 1 u := by
            simp only [← Wkp.iteratedGradientL_apply, map_smul]
          rw [heq]
          exact Lp.coeFn_smul _ _
        filter_upwards [(hmem (r • u)).coeFn_toLp, Lp.coeFn_smul r ((hmem u).toLp _),
          (hmem u).coeFn_toLp, hH] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4,
          ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul]
        ring }
  L.mkContinuous (c * ‖traceCLM ℝ E‖ * ε) fun w ↦ by
    have hbound : ∀ᵐ x ∂volume.restrict (U : Set E),
        ‖((hmem w).toLp _ : E → ℝ) x‖ ≤
          (c * ‖traceCLM ℝ E‖ * ε) * ‖Wkp.iteratedGradient 1 w x‖ := by
      filter_upwards [(hmem w).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      calc c * |traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x)|
          ≤ c * (‖traceCLM ℝ E‖ * (ε * ‖Wkp.iteratedGradient 1 w x‖)) := by
            gcongr
            exact ((traceCLM ℝ E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right (hBε x) (norm_nonneg _)))
                (norm_nonneg _))
        _ = c * ‖traceCLM ℝ E‖ * ε * ‖Wkp.iteratedGradient 1 w x‖ := by ring
    have hnorm := Lp.norm_le_mul_norm_of_ae_le_mul hbound
    exact hnorm.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 w) (by positivity))

theorem tracePerturbL_apply_ae (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : E → (E →L[ℝ] E)) (hBm : AEStronglyMeasurable B (volume.restrict (U : Set E)))
    {ε : ℝ} (hε : 0 ≤ ε) (hBε : ∀ x, ‖B x‖ ≤ ε)
    (w : Wkp (volume : Measure E) U p 2) :
    (tracePerturbL U p B hBm hε hBε w : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ ((2 * π) ^ 2)⁻¹ * traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x) := by
  dsimp only [tracePerturbL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

theorem opNorm_tracePerturbL_le (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : E → (E →L[ℝ] E)) (hBm : AEStronglyMeasurable B (volume.restrict (U : Set E)))
    {ε : ℝ} (hε : 0 ≤ ε) (hBε : ∀ x, ‖B x‖ ≤ ε) :
    ‖tracePerturbL U p B hBm hε hBε‖ ≤ ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hc : 0 ≤ ((2 * π) ^ 2)⁻¹ := by positivity
  have hbound : ∀ᵐ x ∂volume.restrict (U : Set E),
      ‖(tracePerturbL U p B hBm hε hBε w : E → ℝ) x‖ ≤
        (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε) * ‖Wkp.iteratedGradient 1 w x‖ := by
    filter_upwards [tracePerturbL_apply_ae U p B hBm hε hBε w] with x hx
    rw [hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    calc ((2 * π) ^ 2)⁻¹ * |traceCLM ℝ E (B x ∘L Wkp.iteratedGradient 1 w x)|
        ≤ ((2 * π) ^ 2)⁻¹ * (‖traceCLM ℝ E‖ * (ε * ‖Wkp.iteratedGradient 1 w x‖)) := by
          gcongr
          exact ((traceCLM ℝ E).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (hBε x) (norm_nonneg _)))
              (norm_nonneg _))
      _ = ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε * ‖Wkp.iteratedGradient 1 w x‖ := by ring
  exact (Lp.norm_le_mul_norm_of_ae_le_mul hbound).trans
    (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 w) (by positivity))

/-- Shared `Lˢ` measurability and domination for the localized PDE + Leibniz right-hand side on a
measurable domain `S`. -/
theorem memLp_leibniz_trace_rhs {s : ℝ≥0∞} {S : Set E}
    {A : E → (E →L[ℝ] E)} {B : E → E} {C F U : E → ℝ} {G : E → E} {ζ : E → ℝ}
    {Ma β γ : ℝ} (hMa0 : 0 ≤ Ma) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hAm : AEStronglyMeasurable A (volume.restrict S))
    (hA_le : ∀ᵐ x ∂volume.restrict S, ‖A x‖ ≤ Ma)
    (hBm : AEStronglyMeasurable B (volume.restrict S))
    (hB_le : ∀ᵐ x ∂volume.restrict S, ‖B x‖ ≤ β)
    (hCm : AEStronglyMeasurable C (volume.restrict S))
    (hC_le : ∀ᵐ x ∂volume.restrict S, |C x| ≤ γ)
    (hF : MemLp F s (volume.restrict S))
    (hU : MemLp U s (volume.restrict S))
    (hG : MemLp G s (volume.restrict S))
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ) :
    MemLp (fun x ↦ ζ x * U x - ((2 * π) ^ 2)⁻¹ *
      (ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x) +
        traceCLM ℝ E (A x ∘L
          ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
            (innerSL ℝ (G x)).smulRight (∇ ζ x) +
            U x • fderiv ℝ (∇ ζ) x)))) s (volume.restrict S) := by
  obtain ⟨M₀, hM₀, hζM₀, hgζM₀⟩ :=
    (hζ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hζ_cpt
  have hD2_cont : Continuous (fderiv ℝ (∇ ζ)) :=
    (hζ_cd.gradient_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hD2_cpt : HasCompactSupport (fderiv ℝ (∇ ζ)) :=
    ((hζ_cpt.fderiv ℝ).comp_left (InnerProductSpace.toDual ℝ E).symm.map_zero).fderiv ℝ
  obtain ⟨M₂, hM₂⟩ := hD2_cont.norm.bddAbove_range_of_hasCompactSupport hD2_cpt.norm
  let M₂' : ℝ := max M₂ 0
  have hM₂'0 : 0 ≤ M₂' := le_max_right _ _
  have hD2ζ : ∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂' := fun x ↦ (hM₂ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun x ↦ ζ x * U x - ((2 * π) ^ 2)⁻¹ *
      (ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x) +
        traceCLM ℝ E (A x ∘L
          ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
            (innerSL ℝ (G x)).smulRight (∇ ζ x) +
            U x • fderiv ℝ (∇ ζ) x)))) (volume.restrict S) := by
    have hζm := hζ_cd.continuous.aestronglyMeasurable (μ := volume.restrict S)
    have hgζm := (hζ_cd.gradient_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
      (μ := volume.restrict S)
    have hD2m := hD2_cont.aestronglyMeasurable (μ := volume.restrict S)
    have hsmul_cont := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := E)).continuous
    have hR1 := hsmul_cont.comp_aestronglyMeasurable
      (((innerSL ℝ).continuous.comp_aestronglyMeasurable hgζm).prodMk hG.aestronglyMeasurable)
    have hR2 := hsmul_cont.comp_aestronglyMeasurable
      (((innerSL ℝ).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable).prodMk hgζm)
    have hcomp := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E)
      (G := E)).continuous.comp_aestronglyMeasurable
      (hAm.prodMk ((hR1.add hR2).add (hU.aestronglyMeasurable.smul hD2m)))
    have htr := (traceCLM ℝ E).continuous.comp_aestronglyMeasurable hcomp
    have hmid := (hF.aestronglyMeasurable.sub (hBm.inner hG.aestronglyMeasurable)).sub
      (hCm.mul hU.aestronglyMeasurable)
    exact (hζm.mul hU.aestronglyMeasurable).sub (((hζm.mul hmid).add htr).const_mul _)
  have hDom : MemLp (fun x ↦
      ((2 * π) ^ 2)⁻¹ * M₀ * ‖F x‖ +
      (((2 * π) ^ 2)⁻¹ * M₀ * β +
        ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * Ma * (2 * M₀)) * ‖G x‖ +
      (M₀ + ((2 * π) ^ 2)⁻¹ * M₀ * γ +
        ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * Ma * M₂') * ‖U x‖) s (volume.restrict S) :=
    ((hF.norm.const_mul _).add (hG.norm.const_mul _)).add (hU.norm.const_mul _)
  refine MemLp.of_le hDom hmeas ?_
  filter_upwards [hA_le, hB_le, hC_le] with x hAx hBx hCx
  have hpi : 0 ≤ ((2 * π) ^ 2)⁻¹ := by positivity
  have htr_n : 0 ≤ ‖traceCLM ℝ E‖ := norm_nonneg _
  have hnorm_dom : 0 ≤ ((2 * π) ^ 2)⁻¹ * M₀ * ‖F x‖ +
      (((2 * π) ^ 2)⁻¹ * M₀ * β +
        ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * Ma * (2 * M₀)) * ‖G x‖ +
      (M₀ + ((2 * π) ^ 2)⁻¹ * M₀ * γ +
        ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * Ma * M₂') * ‖U x‖ := by positivity
  rw [Real.norm_of_nonneg hnorm_dom]
  have hleib_n : ‖(innerSL ℝ (∇ ζ x)).smulRight (G x) + (innerSL ℝ (G x)).smulRight (∇ ζ x) +
      U x • fderiv ℝ (∇ ζ) x‖ ≤ 2 * M₀ * ‖G x‖ + M₂' * ‖U x‖ := by
    have h1 : ‖(innerSL ℝ (∇ ζ x)).smulRight (G x)‖ ≤ ‖∇ ζ x‖ * ‖G x‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    have h2 : ‖(innerSL ℝ (G x)).smulRight (∇ ζ x)‖ ≤ ‖G x‖ * ‖∇ ζ x‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    have h3 : ‖U x • fderiv ℝ (∇ ζ) x‖ = ‖U x‖ * ‖fderiv ℝ (∇ ζ) x‖ := norm_smul _ _
    have htri : ‖(innerSL ℝ (∇ ζ x)).smulRight (G x) + (innerSL ℝ (G x)).smulRight (∇ ζ x) +
        U x • fderiv ℝ (∇ ζ) x‖ ≤
        ‖(innerSL ℝ (∇ ζ x)).smulRight (G x)‖ + ‖(innerSL ℝ (G x)).smulRight (∇ ζ x)‖ +
          ‖U x • fderiv ℝ (∇ ζ) x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [hgζM₀ x, hD2ζ x, norm_nonneg (G x), norm_nonneg (U x)]
  have htr_le : ‖traceCLM ℝ E (A x ∘L ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
      (innerSL ℝ (G x)).smulRight (∇ ζ x) + U x • fderiv ℝ (∇ ζ) x))‖ ≤
      ‖traceCLM ℝ E‖ * Ma * (2 * M₀ * ‖G x‖ + M₂' * ‖U x‖) := by
    calc _ ≤ ‖traceCLM ℝ E‖ * (‖A x‖ * _) :=
          ((traceCLM ℝ E).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) htr_n)
      _ ≤ ‖traceCLM ℝ E‖ * (Ma * (2 * M₀ * ‖G x‖ + M₂' * ‖U x‖)) := by gcongr
      _ = _ := by ring
  have hinner_le : ‖⟪B x, G x⟫_ℝ‖ ≤ β * ‖G x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hBx (norm_nonneg _))
  have hc_le : ‖C x * U x‖ ≤ γ * ‖U x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hCx (norm_nonneg _)
  have htri1 : ‖ζ x * U x‖ ≤ M₀ * ‖U x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hζM₀ x) (norm_nonneg _)
  have htri2 : ‖ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x)‖ ≤
      M₀ * (‖F x‖ + β * ‖G x‖ + γ * ‖U x‖) := by
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul (hζM₀ x) ?_ (norm_nonneg _) hM₀
    calc ‖F x - ⟪B x, G x⟫_ℝ - C x * U x‖
        ≤ ‖F x - ⟪B x, G x⟫_ℝ‖ + ‖C x * U x‖ := norm_sub_le _ _
      _ ≤ (‖F x‖ + ‖⟪B x, G x⟫_ℝ‖) + ‖C x * U x‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖F x‖ + β * ‖G x‖ + γ * ‖U x‖ := by linarith
  have hsum_le := norm_add_le (ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x))
    (traceCLM ℝ E (A x ∘L ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
      (innerSL ℝ (G x)).smulRight (∇ ζ x) + U x • fderiv ℝ (∇ ζ) x)))
  have hfull : ‖ζ x * U x - ((2 * π) ^ 2)⁻¹ *
      (ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x) +
        traceCLM ℝ E (A x ∘L ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
          (innerSL ℝ (G x)).smulRight (∇ ζ x) + U x • fderiv ℝ (∇ ζ) x)))‖ ≤
      ‖ζ x * U x‖ + ((2 * π) ^ 2)⁻¹ *
        ‖ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x) +
          traceCLM ℝ E (A x ∘L ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
            (innerSL ℝ (G x)).smulRight (∇ ζ x) + U x • fderiv ℝ (∇ ζ) x))‖ := by
    calc _ ≤ ‖ζ x * U x‖ + ‖((2 * π) ^ 2)⁻¹ *
          (ζ x * (F x - ⟪B x, G x⟫_ℝ - C x * U x) +
            traceCLM ℝ E (A x ∘L ((innerSL ℝ (∇ ζ x)).smulRight (G x) +
              (innerSL ℝ (G x)).smulRight (∇ ζ x) + U x • fderiv ℝ (∇ ζ) x)))‖ := norm_sub_le _ _
      _ = _ := by congr 1; rw [norm_mul, Real.norm_of_nonneg hpi]
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise vanishing of `ζ`, `∇ζ`, and `D²ζ` outside `tsupport ζ`. -/
theorem grad_and_hess_eq_zero_of_notMem_tsupport {ζ : E → ℝ} {x : E} (hx : x ∉ tsupport ζ) :
    ζ x = 0 ∧ ∇ ζ x = 0 ∧ fderiv ℝ (∇ ζ) x = 0 := by
  have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hgζ0 : ∇ ζ x = 0 := by
    have hfd0 : fderiv ℝ ζ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
    simp [_root_.gradient, hfd0]
  have hD2ζ0 : fderiv ℝ (∇ ζ) x = 0 := by
    have hne : x ∉ tsupport (∇ ζ) := fun h ↦ hx <| by
      have : Function.support (∇ ζ) ⊆ Function.support (fderiv ℝ ζ) := fun z hz ↦ by
        intro h0; exact hz (by simp [_root_.gradient, h0])
      exact tsupport_fderiv_subset ℝ (closure_mono this h)
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hne (tsupport_fderiv_subset ℝ h)
  exact ⟨hζ0, hgζ0, hD2ζ0⟩

end TracePerturbation

/-! ### Local interior one-step bootstrap -/

section InteriorBootstrap

private lemma ae_restrict_top_iff {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {P : E → Prop} :
    (∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_restrict_top_iff {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {p : ℝ≥0∞} {f : E → F} :
    MemLp f p (μ.restrict ((⊤ : Opens E) : Set E)) ↔ MemLp f p μ := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_leibniz_rhs_interior {n : ℕ} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))]
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball : closedBall x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ ball x₀ r)
    (w₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (p : ℝ≥0∞) 2)
    (hw₁ : (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator (fun x ↦ ζ x * Wkp.value 2 u x)) :
    MemLp (fun x ↦ Wkp.value 2 w₁ x -
        ((2 * π) ^ 2)⁻¹ * (ball x₀ r).indicator
          (fun z ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (a z) ∘L Wkp.iteratedGradient 1 w₁ z)) x)
      (s : ℝ≥0∞) volume := by
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨η, hη_cd, -, hη_one, hη_cpt, hη_supp⟩ :=
    hζ_cpt.isCompact.exists_contDiff_cutoff isOpen_ball hζ_supp
  obtain ⟨u_η_loc, hu_η_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hη_cd hη_cpt u
  have hη_supp_Ω : tsupport η ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    hη_supp.trans (ball_subset_closedBall.trans hball)
  obtain ⟨u_η, hu_η⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := (⊤ : Opens _))
    (isClosed_tsupport η) (fun x hx ↦ hη_supp_Ω hx.2) 2 u_η_loc (by
      filter_upwards [hu_η_loc] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hu_η_val : (Wkp.value 2 u_η : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (Omega : Set _).indicator (fun x ↦ η x * Wkp.value 2 u x) := by
    filter_upwards [ae_restrict_top_iff.1 hu_η,
      (ae_restrict_iff' Omega.isOpen.measurableSet).1 hu_η_loc] with x h1 h2
    rw [h1]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hxΩ, h2 hxΩ]
    · simp only [indicator_of_notMem hxΩ]
  have hsub_uη := memLp_value_and_gradient_of_wkp2_top_subcritical hps (by rwa [hfinrank])
    ((isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)) u_η
  -- On `Wη := interior (η ⁻¹' {1}) ∩ ball x₀ r`, `u_η` agrees with `u` and `∇u_η` with `∇u`.
  let Wη : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨interior (η ⁻¹' {1}) ∩ ball x₀ r, isOpen_interior.inter isOpen_ball⟩
  have hWη_Ω : Wη ≤ Omega := fun x hx ↦ hball (ball_subset_closedBall hx.2)
  have hu_η_eq_u :
      (Wkp.value 2 (Wkp.restrictL (le_top : Wη ≤ ⊤) 2 u_η) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Wη : Set _)] Wkp.value 2 (Wkp.restrictL hWη_Ω 2 u) := by
    filter_upwards [Wkp.value_restrictL_ae (le_top : Wη ≤ ⊤) 2 u_η,
      Wkp.value_restrictL_ae hWη_Ω 2 u,
      ae_restrict_of_ae hu_η_val, ae_restrict_mem Wη.isOpen.measurableSet] with x h1 h2 h3 hx
    rw [h1, h2, h3, indicator_of_mem (hWη_Ω hx), (interior_subset hx.1 : η x = 1), one_mul]
  have hgrad_η_eq : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Wη : Set _)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    have hres := (wkp2_ae_eq_of_value_ae_eq hu_η_eq_u).1
    filter_upwards [hres, Wkp.iteratedGradient_restrictL_ae (le_top : Wη ≤ ⊤) 0
        (Wkp.lowerOrder 1 u_η),
      Wkp.iteratedGradient_restrictL_ae hWη_Ω 0 (Wkp.lowerOrder 1 u)] with x h1 h2 h3
    rw [← h2, ← h3]
    have hlo1 : Wkp.lowerOrder 1 (Wkp.restrictL (le_top : Wη ≤ ⊤) 2 u_η) =
        Wkp.restrictL (le_top : Wη ≤ ⊤) 1 (Wkp.lowerOrder 1 u_η) :=
      Wkp.lowerOrder_restrictL (le_top : Wη ≤ ⊤) 1 u_η
    have hlo2 : Wkp.lowerOrder 1 (Wkp.restrictL hWη_Ω 2 u) =
        Wkp.restrictL hWη_Ω 1 (Wkp.lowerOrder 1 u) :=
      Wkp.lowerOrder_restrictL hWη_Ω 1 u
    simpa only [hlo1, hlo2] using h1
  obtain ⟨w_loc, hw_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt u
  have hζ_supp_Ω : tsupport ζ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    hζ_supp.trans (ball_subset_closedBall.trans hball)
  have hw₁_ind : (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
        (Omega : Set _).indicator (Wkp.value 2 w_loc) := ae_restrict_top_iff.2 <| by
    filter_upwards [hw₁, (ae_restrict_iff' Omega.isOpen.measurableSet).1 hw_loc] with x h1 h2
    rw [h1]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hxΩ, h2 hxΩ]
    · simp only [indicator_of_notMem hxΩ]
  have hw₁_hess_ind := ae_restrict_top_iff.1
    (Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := (⊤ : Opens _))
      (isClosed_tsupport ζ) (fun x hx ↦ hζ_supp_Ω hx.2) 1 (u := w_loc) (w := w₁)
      (by
        filter_upwards [hw_loc] with x hx hxK
        rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]) hw₁_ind)
  have hleib := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ_cd hw_loc
  have hB_Ω : ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    ball_subset_closedBall.trans hball
  have htarget_ae :
      (fun x ↦ Wkp.value 2 w₁ x -
        ((2 * π) ^ 2)⁻¹ * (ball x₀ r).indicator
          (fun z ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (a z) ∘L Wkp.iteratedGradient 1 w₁ z)) x)
      =ᵐ[volume]
      (ball x₀ r).indicator (fun x ↦
        ζ x * Wkp.value 2 u_η x - ((2 * π) ^ 2)⁻¹ *
          (ζ x * (f x - ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x⟫_ℝ -
              c x * Wkp.value 2 u_η x) +
            traceCLM ℝ (EuclideanSpace ℝ (Fin n))
              (matrixToCLM (a x) ∘L
                ((innerSL ℝ (∇ ζ x)).smulRight (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x) +
                  (innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x)).smulRight (∇ ζ x) +
                  Wkp.value 2 u_η x • fderiv ℝ (∇ ζ) x)))) := by
    have h1 := (ae_restrict_iff' Omega.isOpen.measurableSet).1 hPDE
    have h2 := (ae_restrict_iff' Omega.isOpen.measurableSet).1 hleib
    have h3 := (ae_restrict_iff' Wη.isOpen.measurableSet).1 hgrad_η_eq
    filter_upwards [hw₁, hw₁_hess_ind, hu_η_val, h1, h2, h3] with x hval hhess huη hpde hlb hgn
    by_cases hxB : x ∈ ball x₀ r
    · have hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := hB_Ω hxB
      rw [indicator_of_mem hxB, indicator_of_mem hxB, hval, indicator_of_mem hxΩ,
        hhess, indicator_of_mem hxΩ, hlb hxΩ]
      by_cases hxζ : x ∈ tsupport ζ
      · have hxWη : x ∈ (Wη : Set (EuclideanSpace ℝ (Fin n))) := ⟨hη_one hxζ, hxB⟩
        have huηx : Wkp.value 2 u_η x = Wkp.value 2 u x := by
          rw [huη, indicator_of_mem hxΩ, (interior_subset hxWη.1 : η x = 1), one_mul]
        rw [huηx, hgn hxWη, leibnizRemainder_def]
        congr 1; congr 1
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
          map_add, map_add, map_add, map_smul, smul_eq_mul, traceCLM_matrixToCLM_comp]
        have hprin : ∑ i : Fin n, ∑ j : Fin n, a x i j *
            ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ =
            f x - ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ -
              c x * Wkp.value 2 u x := by
          have hp := hpde hxΩ
          rw [strongNonDivergenceOp_apply] at hp
          linarith
        rw [hprin]
      · obtain ⟨hζ0, hgζ0, hD2ζ0⟩ := grad_and_hess_eq_zero_of_notMem_tsupport hxζ
        simp [hζ0, hgζ0, hD2ζ0, leibnizRemainder_eq_zero_of_notMem_tsupport hxζ]
    · have hxζ : x ∉ tsupport ζ := fun hx ↦ hxB (hζ_supp hx)
      rw [indicator_of_notMem hxB, indicator_of_notMem hxB, hval]
      by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
      · simp [indicator_of_mem hxΩ, image_eq_zero_of_notMem_tsupport hxζ]
      · simp [indicator_of_notMem hxΩ]
  suffices h : MemLp ((ball x₀ r).indicator (fun x ↦
      ζ x * Wkp.value 2 u_η x - ((2 * π) ^ 2)⁻¹ *
        (ζ x * (f x - ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x⟫_ℝ -
            c x * Wkp.value 2 u_η x) +
          traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (a x) ∘L
              ((innerSL ℝ (∇ ζ x)).smulRight (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x) +
                (innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_η) x)).smulRight (∇ ζ x) +
                Wkp.value 2 u_η x • fderiv ℝ (∇ ζ) x))))) (s : ℝ≥0∞) volume from
    h.ae_eq htarget_ae.symm
  rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet]
  have ha_cont_B : ContinuousOn (fun x ↦ matrixToCLM (a x)) (ball x₀ r) :=
    continuous_matrixToCLM.comp_continuousOn (ha_cont.mono (hB_Ω.trans subset_closure))
  obtain ⟨Ma, hMa_raw⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((continuous_matrixToCLM.comp_continuousOn (ha_cont.mono (hball.trans subset_closure))).norm)
  refine memLp_leibniz_trace_rhs (le_max_right Ma 0) (le_max_right β 0) (le_max_right γ 0)
    (ha_cont_B.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    (hb.mono_measure (Measure.restrict_mono hB_Ω le_rfl)) ?_
    (hc.mono_measure (Measure.restrict_mono hB_Ω le_rfl)) ?_
    (hf_s.mono_measure (Measure.restrict_mono hB_Ω le_rfl))
    hsub_uη.1 hsub_uη.2 hζ_cd hζ_cpt
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hxB
    have h1 := hMa_raw x (ball_subset_closedBall hxB)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_Ω hbβ] with x hbx
    exact hbx.trans (le_max_left _ _)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_Ω hcγ] with x hcx
    exact hcx.trans (le_max_left _ _)

/-- Local interior one-step regularity bootstrap around any interior point `x₀ ∈ Ω`. -/
theorem exists_interior_bootstrap_step {n : ℕ} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin n))), x₀ ∈ (W : Set _) ∧ W ≤ Omega ∧
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) W (s : ℝ≥0∞) 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set _)]
          Wkp.value 2 u := by
  let A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := matrixToCLM (a x₀)
  have hA₀ : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ := fun ξ ↦ by
    rw [inner_matrixToCLM_self]
    exact ha_ell.lower_bound hx₀ ξ
  let Rp := (wholeSpaceConstResolvent (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top ha_ell.pos hA₀).symm
  let Rs := (wholeSpaceConstResolvent (p := (s : ℝ≥0∞)) hs ENNReal.coe_ne_top ha_ell.pos hA₀).symm
  let M_R : ℝ := max ‖Rp.toContinuousLinearMap‖ ‖Rs.toContinuousLinearMap‖ + 1
  let C_tr : ℝ := ‖traceCLM ℝ (EuclideanSpace ℝ (Fin n))‖ + 1
  let ε : ℝ := (2 * π) ^ 2 / (2 * M_R * C_tr)
  have hM_R : 0 < M_R := by positivity
  have hC_tr : 0 < C_tr := by positivity
  have hε : 0 < ε := by positivity
  have hcont_at : ContinuousAt (fun x ↦ matrixToCLM (a x)) x₀ :=
    (continuous_matrixToCLM.comp_continuousOn ha_cont).continuousAt
      (Filter.mem_of_superset (Omega.isOpen.mem_nhds hx₀) subset_closure)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont_at ε hε
  let r : ℝ := min (r₁ / 2) r₂
  have hr : 0 < r := lt_min (half_pos hr₁) hr₂
  have hball_cl : closedBall x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    hball₁ <| lt_of_le_of_lt (mem_closedBall.1 hx)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
  have hosc : ∀ x ∈ ball x₀ r, ‖matrixToCLM (a x) - A₀‖ ≤ ε := fun x hx ↦ by
    have hlt := hball₂ (lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _))
    rw [dist_eq_norm] at hlt
    exact hlt.le
  obtain ⟨ζ, hζ_cd, -, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall x₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨w_loc, hw_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt u
  have hζ_supp_Ω : tsupport ζ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    hζ_supp.trans (ball_subset_closedBall.trans hball_cl)
  obtain ⟨w₁, hw₁_ind⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := (⊤ : Opens _))
    (isClosed_tsupport ζ) (fun x hx ↦ hζ_supp_Ω hx.2) 2 w_loc (by
      filter_upwards [hw_loc] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hw₁_val : (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (Omega : Set _).indicator (fun x ↦ ζ x * Wkp.value 2 u x) := by
    filter_upwards [ae_restrict_top_iff.1 hw₁_ind,
      (ae_restrict_iff' Omega.isOpen.measurableSet).1 hw_loc] with x h1 h2
    rw [h1]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hxΩ, h2 hxΩ]
    · simp only [indicator_of_notMem hxΩ]
  let B : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ball x₀ r).indicator (fun x ↦ matrixToCLM (a x) - A₀)
  have hBm : AEStronglyMeasurable B
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hcontB : ContinuousOn (fun x ↦ matrixToCLM (a x) - A₀) (ball x₀ r) :=
      (continuous_matrixToCLM.comp_continuousOn
        (ha_cont.mono ((ball_subset_closedBall.trans hball_cl).trans subset_closure))).sub
        continuousOn_const
    exact (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2
      (hcontB.aestronglyMeasurable isOpen_ball.measurableSet)
  have hBε : ∀ x, ‖B x‖ ≤ ε := fun x ↦ by
    dsimp only [B]
    by_cases hx : x ∈ ball x₀ r
    · rw [indicator_of_mem hx]; exact hosc x hx
    · rw [indicator_of_notMem hx, norm_zero]; exact hε.le
  let Pp := tracePerturbL ⊤ (p : ℝ≥0∞) B hBm hε.le hBε
  let Ps := tracePerturbL ⊤ (s : ℝ≥0∞) B hBm hε.le hBε
  let Kp := Rp.toContinuousLinearMap.comp Pp
  let Ks := Rs.toContinuousLinearMap.comp Ps
  have hKp : ‖Kp‖ < 1 := by
    have h1 := (ContinuousLinearMap.opNorm_comp_le Rp.toContinuousLinearMap Pp).trans
      (mul_le_mul_of_nonneg_left (opNorm_tracePerturbL_le ⊤ (p : ℝ≥0∞) B hBm hε.le hBε)
        (ContinuousLinearMap.opNorm_nonneg Rp.toContinuousLinearMap))
    have h2 : ‖Rp.toContinuousLinearMap‖ < M_R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have h3 : ‖traceCLM ℝ (EuclideanSpace ℝ (Fin n))‖ < C_tr := lt_add_one _
    have h4 : ‖Rp.toContinuousLinearMap‖ *
        (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ (EuclideanSpace ℝ (Fin n))‖ * ε)
        ≤ M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) := by gcongr
    have h5 : M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) = 1 / 2 := by
      dsimp only [ε]; field_simp [hM_R.ne', hC_tr.ne']
    linarith
  have hKs : ‖Ks‖ < 1 := by
    have h1 := (ContinuousLinearMap.opNorm_comp_le Rs.toContinuousLinearMap Ps).trans
      (mul_le_mul_of_nonneg_left (opNorm_tracePerturbL_le ⊤ (s : ℝ≥0∞) B hBm hε.le hBε)
        (ContinuousLinearMap.opNorm_nonneg Rs.toContinuousLinearMap))
    have h2 : ‖Rs.toContinuousLinearMap‖ < M_R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have h3 : ‖traceCLM ℝ (EuclideanSpace ℝ (Fin n))‖ < C_tr := lt_add_one _
    have h4 : ‖Rs.toContinuousLinearMap‖ *
        (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ (EuclideanSpace ℝ (Fin n))‖ * ε)
        ≤ M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) := by gcongr
    have h5 : M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) = 1 / 2 := by
      dsimp only [ε]; field_simp [hM_R.ne', hC_tr.ne']
    linarith
  let h₁ := wholeSpaceConstOp (p := (p : ℝ≥0∞)) A₀ w₁ - Pp w₁
  have hw₁_hess_zero : ∀ᵐ x ∂volume, x ∉ tsupport ζ → Wkp.iteratedGradient 1 w₁ x = 0 := by
    have h1 := ae_restrict_top_iff.1
      (Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := (⊤ : Opens _))
        (isClosed_tsupport ζ) (fun x hx ↦ hζ_supp_Ω hx.2) 1 (u := w_loc) (w := w₁)
        (by
          filter_upwards [hw_loc] with x hx hxK
          rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]) hw₁_ind)
    have h2 := (ae_restrict_iff' Omega.isOpen.measurableSet).1
      (Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ_cd hw_loc)
    filter_upwards [h1, h2] with x h1x h2x hxK
    rw [h1x]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hxΩ, h2x hxΩ]
      obtain ⟨hζ0, -, -⟩ := grad_and_hess_eq_zero_of_notMem_tsupport hxK
      simp [hζ0, leibnizRemainder_eq_zero_of_notMem_tsupport hxK]
    · exact indicator_of_notMem hxΩ _
  have hh₁_ae : (h₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ Wkp.value 2 w₁ x -
        ((2 * π) ^ 2)⁻¹ * (ball x₀ r).indicator
          (fun z ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (a z) ∘L Wkp.iteratedGradient 1 w₁ z)) x := by
    filter_upwards [ae_restrict_top_iff.1 (Lp.coeFn_sub (wholeSpaceConstOp A₀ w₁) (Pp w₁)),
      wholeSpaceConstOp_apply_ae A₀ w₁,
      ae_restrict_top_iff.1 (tracePerturbL_apply_ae ⊤ (p : ℝ≥0∞) B hBm hε.le hBε w₁),
      hw₁_hess_zero] with x hsub hA hP h0
    rw [hsub, Pi.sub_apply, hA, hP]
    by_cases hxB : x ∈ ball x₀ r
    · rw [indicator_of_mem hxB]
      have hBx : B x = matrixToCLM (a x) - A₀ := indicator_of_mem hxB _
      rw [hBx, ContinuousLinearMap.sub_comp, map_sub]
      ring
    · have hxK : x ∉ tsupport ζ := fun hx ↦ hxB (hζ_supp hx)
      have hBx : B x = 0 := indicator_of_notMem hxB _
      rw [indicator_of_notMem hxB, h0 hxK, hBx]
      simp
  let topSet : Set (EuclideanSpace ℝ (Fin n)) := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
  have hh₁_mem_s : MemLp (h₁ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ≥0∞)
      (volume.restrict topSet) := by
    rw [memLp_restrict_top_iff]
    exact (memLp_leibniz_rhs_interior hps hgap ha_cont hb hbβ hc hcγ hf_s u hPDE
      hball_cl hζ_cd hζ_cpt hζ_supp w₁ hw₁_val).ae_eq hh₁_ae.symm
  let h₂ : Lp ℝ (s : ℝ≥0∞) (volume.restrict topSet) := hh₁_mem_s.toLp _
  have hh₁₂ : (h₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] h₂ :=
    Filter.EventuallyEq.symm (ae_restrict_top_iff.1 hh₁_mem_s.coeFn_toLp)
  let Rel : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (p : ℝ≥0∞) 2 →
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (s : ℝ≥0∞) 2 → Prop :=
    fun x₁ x₂ ↦ (Wkp.value 2 x₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] Wkp.value 2 x₂
  have hRel_zero : Rel 0 0 := by
    have h0p : Wkp.value 2 (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (p : ℝ≥0∞) 2) =
        0 := by rw [← Wkp.valueL_apply]; exact map_zero _
    have h0s : Wkp.value 2 (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (s : ℝ≥0∞) 2) =
        0 := by rw [← Wkp.valueL_apply]; exact map_zero _
    dsimp only [Rel]
    rw [h0p, h0s]
    exact Filter.EventuallyEq.trans (ae_restrict_top_iff.1 (Lp.coeFn_zero ℝ (p : ℝ≥0∞) _))
      (Filter.EventuallyEq.symm (ae_restrict_top_iff.1 (Lp.coeFn_zero ℝ (s : ℝ≥0∞) _)))
  have hRel_add : ∀ {x₁ y₁ x₂ y₂}, Rel x₁ x₂ → Rel y₁ y₂ → Rel (x₁ + y₁) (x₂ + y₂) :=
    fun {x₁ y₁ x₂ y₂} hx hy ↦ by
      have hp_add : Wkp.value 2 (x₁ + y₁) = Wkp.value 2 x₁ + Wkp.value 2 y₁ := by
        simp only [← Wkp.valueL_apply, map_add]
      have hs_add : Wkp.value 2 (x₂ + y₂) = Wkp.value 2 x₂ + Wkp.value 2 y₂ := by
        simp only [← Wkp.valueL_apply, map_add]
      dsimp only [Rel]
      rw [hp_add, hs_add]
      filter_upwards [ae_restrict_top_iff.1 (Lp.coeFn_add (Wkp.value 2 x₁) (Wkp.value 2 y₁)),
        ae_restrict_top_iff.1 (Lp.coeFn_add (Wkp.value 2 x₂) (Wkp.value 2 y₂)), hx, hy]
        with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  have hRel_closed : ∀ {u₁ : ℕ → _} {u₂ : ℕ → _} {x₁ x₂},
      Tendsto u₁ atTop (nhds x₁) → Tendsto u₂ atTop (nhds x₂) →
      (∀ k, Rel (u₁ k) (u₂ k)) → Rel x₁ x₂ := fun {u₁ u₂ x₁ x₂} h1 h2 hrel ↦ by
    have h1' : Tendsto (fun k ↦ Wkp.value 2 (u₁ k)) atTop (nhds (Wkp.value 2 x₁)) := by
      simp only [← Wkp.valueL_apply]
      exact ((Wkp.valueL 2).continuous.tendsto x₁).comp h1
    have h2' : Tendsto (fun k ↦ Wkp.value 2 (u₂ k)) atTop (nhds (Wkp.value 2 x₂)) := by
      simp only [← Wkp.valueL_apply]
      exact ((Wkp.valueL 2).continuous.tendsto x₂).comp h2
    exact ae_restrict_top_iff.1
      (ae_eq_of_tendsto_lp h1' h2' fun k ↦ ae_restrict_top_iff.2 (hrel k))
  have hRel_K : ∀ {x₁ x₂}, Rel x₁ x₂ → Rel (Kp x₁) (Ks x₂) := fun {x₁ x₂} hx ↦ by
    have hH := (wkp2_ae_eq_of_value_ae_eq (ae_restrict_top_iff.2 hx)).2
    have hPeq : (Pp x₁ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] Ps x₂ := by
      filter_upwards [ae_restrict_top_iff.1
          (tracePerturbL_apply_ae ⊤ (p : ℝ≥0∞) B hBm hε.le hBε x₁),
        ae_restrict_top_iff.1
          (tracePerturbL_apply_ae ⊤ (s : ℝ≥0∞) B hBm hε.le hBε x₂),
        ae_restrict_top_iff.1 hH] with x h1 h2 h3
      rw [h1, h2, h3]
    exact wholeSpaceConstResolvent_symm_ae_eq hp ENNReal.coe_ne_top hs ENNReal.coe_ne_top
      ha_ell.pos hA₀ hPeq
  have hw₁_eq : w₁ - Kp w₁ = Rp h₁ := by
    change w₁ - Rp (Pp w₁) = Rp (wholeSpaceConstOp A₀ w₁ - Pp w₁)
    rw [map_sub]
    have hleft : Rp (wholeSpaceConstOp A₀ w₁) = w₁ := by
      rw [← wholeSpaceConstResolvent_apply (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top
        ha_ell.pos hA₀ w₁]
      exact (wholeSpaceConstResolvent (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top ha_ell.pos
        hA₀).symm_apply_apply w₁
    rw [hleft]
  have hg_rel : Rel (Rp h₁) (Rs h₂) :=
    wholeSpaceConstResolvent_symm_ae_eq hp ENNReal.coe_ne_top hs ENNReal.coe_ne_top
      ha_ell.pos hA₀ hh₁₂
  obtain ⟨w₂, -, hw₁₂⟩ := neumann_series_transfer Kp Ks hKp hKs Rel hRel_zero hRel_add hRel_closed
    hRel_K hw₁_eq hg_rel
  let W : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hW_Ω : W ≤ Omega := fun x hx ↦
    hball_cl (ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le) hx))
  refine ⟨W, Metric.mem_ball_self (half_pos hr), hW_Ω, Wkp.restrictL le_top 2 w₂, ?_⟩
  filter_upwards [Wkp.value_restrictL_ae (le_top : W ≤ ⊤) 2 w₂,
    ae_restrict_of_ae hw₁₂, ae_restrict_of_ae hw₁_val,
    ae_restrict_mem W.isOpen.measurableSet] with x h1 h2 h3 hxW
  have hζx : ζ x = 1 := interior_subset (hζ_one (ball_subset_closedBall hxW))
  rw [h1, ← h2, h3, indicator_of_mem (hW_Ω hxW), hζx, one_mul]

end InteriorBootstrap

/-! ### Smooth partition of unity on compact sets -/

section PartitionOfUnity

private lemma fin_prod_partition_sum {E : Type*} (m : ℕ) (φ : Fin m → E → ℝ) (x : E) :
    ∑ k : Fin m, (∏ j ∈ Finset.univ.filter (· < k), (1 - φ j x)) * φ k x =
      1 - ∏ k : Fin m, (1 - φ k x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev : ∀ k : Fin m,
        ∏ j ∈ Finset.univ.filter (· < k.castSucc), (1 - φ j x) =
          ∏ j ∈ Finset.univ.filter (· < k), (1 - φ j.castSucc x) := fun k ↦ by
      refine (Finset.prod_nbij (fun j : Fin m ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Fin.castSucc_lt_castSucc_iff.2 hj
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, lt_trans hj k.isLt⟩,
          by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj,
          Fin.ext rfl⟩
      · intro j _; rfl
    have hlast : ∏ j ∈ Finset.univ.filter (· < Fin.last m), (1 - φ j x) =
        ∏ j : Fin m, (1 - φ j.castSucc x) := by
      refine (Finset.prod_nbij (fun j : Fin m ↦ j.castSucc) ?_ ?_ ?_ ?_).symm
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.castSucc_lt_last j
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    simp_rw [hprev, hlast]
    rw [ih (fun j ↦ φ j.castSucc)]
    ring

/-- Division-free finite smooth partition of unity on a compact set `K` subordinate to a finite open
cover `U : Fin m → Opens E`. -/
theorem exists_smooth_partition_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    {K : Set E} (hK : IsCompact K) {U : Fin m → Opens E} (hcov : K ⊆ ⋃ i, (U i : Set E)) :
    ∃ ψ : Fin m → E → ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ (U i : Set E)) ∧
      (∀ x ∈ K, ∑ i, ψ i x = 1) := by
  have hex : ∀ x ∈ K, ∃ i : Fin m, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ (U i : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 (U i).isOpen x hi
    exact ⟨i, r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hbr⟩
  choose idx rad hrad hsub using fun x : K ↦ hex x.val x.property
  have hopen : K ⊆ ⋃ x : K, ball x.val (rad x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (rad x))
    (fun _ ↦ isOpen_ball) hopen
  let L : Fin m → Set E := fun i ↦
    ⋃ x ∈ t.filter (fun y ↦ idx y = i), closedBall x.val (rad x)
  have hLcpt : ∀ i, IsCompact (L i) := fun i ↦
    (t.filter (fun y ↦ idx y = i)).isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _
  have hLsub : ∀ i, L i ⊆ (U i : Set E) := fun i ↦
    iUnion₂_subset fun x hx ↦ by
      have hix := (Finset.mem_filter.1 hx).2
      simpa [hix] using hsub x
  have hK_L : K ⊆ ⋃ i, L i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨idx y, mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩,
      ball_subset_closedBall hxy⟩⟩
  choose φ hφ_cd _ hφ_one hφ_cpt hφ_supp using fun i ↦
    (hLcpt i).exists_contDiff_cutoff (U i).isOpen (hLsub i)
  let ψ : Fin m → E → ℝ := fun k x ↦
    (∏ j ∈ Finset.univ.filter (· < k), (1 - φ j x)) * φ k x
  refine ⟨ψ, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · exact (contDiff_prod fun j _ ↦ contDiff_const.sub (hφ_cd j)).mul (hφ_cd k)
  · exact (hφ_cpt k).mul_left
  · exact tsupport_mul_subset_right.trans (hφ_supp k)
  · rw [fin_prod_partition_sum m φ x]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hK_L hx)
    have hφi : φ i x = 1 := interior_subset (hφ_one i hi)
    have hprod : ∏ k : Fin m, (1 - φ k x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hφi, sub_self])
    rw [hprod, sub_zero]

end PartitionOfUnity

end TauCeti.PDE.DirichletW2p
