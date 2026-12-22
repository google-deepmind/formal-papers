/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.OperatorSobolev
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Euclidean Rellich--Kondrachov, Full-Gradient Korn Base Case, and $\bar{\partial}$ Sharpness

For a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ and $1 \le p \le \infty$, this
module establishes under standard Lean axioms:

1. **Euclidean Rellich--Kondrachov & full-gradient base case**:
   `OperatorBV.isCompactOperator_w1p_valueL_euclid` and
   `OperatorBV.wap_korn_embedding_fullGradSymbol`.
2. **Sharpness counterexamples**:
   `OperatorBV.not_wap_korn_embedding_zero_ball` (zero symbol `0` on `B(0, R) ⊂ ℝ^d`) and
   `OperatorBV.not_wap_korn_embedding_dbarSymbol_unitBall` ($\bar{\partial}$ on
   $B(0, 1) \subset \mathbb{R}^2$).

## Main declarations

* `OperatorBV.isCompactOperator_w1p_valueL_euclid`, `OperatorBV.frobCLMEquiv`,
  `OperatorBV.wap_korn_embedding_fullGradSymbol`, `OperatorBV.not_wap_korn_embedding_zero_ball`,
  `OperatorBV.not_wap_korn_embedding_dbarSymbol_unitBall`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Euclidean Rellich--Kondrachov, Base Cases, and Sharpness Counterexamples -/

section UnconditionalBaseCases

/-- **Euclidean Rellich--Kondrachov compactness on bounded Lipschitz domains** (under standard Lean
axioms): for `1 ≤ p ≤ ∞` and a bounded Lipschitz domain `Ω ⊆ ℝ^d`, the canonical inclusion
`TauCeti.W1p.value : W^{1,p}(Ω) →L[ℝ] L^p(Ω)` is a compact linear operator. -/
theorem isCompactOperator_w1p_valueL_euclid {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)) := by
  classical
  obtain ⟨E, hE⟩ := MeasureTheory.exists_extensionEuclidL (p := p) hΩ
  have hK : IsCompactOperator
      ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))) :=
    TauCeti.W1p.isCompactOperator_value_restrictL
      (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure (subset_univ _)
  have heq : TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p) =
      ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))).comp E := by
    ext1 u; simp [hE u]
  rw [heq]
  exact hK.comp_clm E

/-- The Frobenius equivalence identifying `(E →L[ℝ] V)` with
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ V))`. -/
def frobCLMEquiv (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (E →L[ℝ] V) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ V)) :=
  let bE := stdOrthonormalBasis ℝ E
  let bV := stdOrthonormalBasis ℝ V
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M ↦ WithLp.toLp 2 (fun p ↦ ⟪bV p.2, M (bE p.1)⟫_ℝ)
      map_add' := fun _ _ ↦ by ext p; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext p; simp [real_inner_smul_right]
      invFun := fun v ↦
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ V),
          v (i, j) • ((innerSL ℝ (bE i)).smulRight (bV j))
      left_inv := fun M ↦ by
        ext w
        have hw : w = ∑ i, ⟪bE i, w⟫_ℝ • bE i := (bE.sum_repr' w).symm
        calc (∑ i, ∑ k, ⟪bV k, M (bE i)⟫_ℝ • ((innerSL ℝ (bE i)).smulRight (bV k))) w
            = ∑ i, ∑ k, (⟪bV k, M (bE i)⟫_ℝ * ⟪bE i, w⟫_ℝ) • bV k := by
                simp [sum_apply, smul_smul, mul_comm]
          _ = ∑ i, ⟪bE i, w⟫_ℝ • M (bE i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hMi : M (bE i) = ∑ k, ⟪bV k, M (bE i)⟫_ℝ • bV k := (bV.sum_repr' _).symm
                conv_rhs => rw [hMi, Finset.smul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
          _ = M w := by
                conv_rhs => rw [hw, map_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
      right_inv := fun v ↦ by
        ext ⟨i, j⟩
        have hcol (w : E) :
            (∑ i' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ V),
                v (i', k) • ((innerSL ℝ (bE i')).smulRight (bV k))) w =
              ∑ i' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ V),
                (v (i', k) * ⟪bE i', w⟫_ℝ) • bV k := by
          simp [sum_apply, smul_smul]
        change ⟪bV j, (∑ i' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ V),
            v (i', k) • ((innerSL ℝ (bE i')).smulRight (bV k))) (bE i)⟫_ℝ = v (i, j)
        rw [hcol (bE i)]
        have hi : (∑ i' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ V),
              (v (i', k) * ⟪bE i', bE i⟫_ℝ) • bV k) =
            ∑ k : Fin (Module.finrank ℝ V), v (i, k) • bV k := by
          simp_rw [bE.inner_eq_ite]
          simp [ite_smul]
        rw [hi, inner_sum]
        simp [real_inner_smul_right, bV.inner_eq_ite] }

/-- Characteristic evaluation of `frobCLMEquiv E V`. -/
@[simp] theorem frobCLMEquiv_apply (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (M : E →L[ℝ] V) (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ V)) :
    frobCLMEquiv E V M p =
      ⟪stdOrthonormalBasis ℝ V p.2, M (stdOrthonormalBasis ℝ E p.1)⟫_ℝ := (rfl)

/-- **Unconditional full-gradient Korn embedding** (under standard Lean axioms): for the Frobenius
representation `A := (compL ℝ V _ W (frobCLMEquiv E V)) ∘L fullGradSymbol E V` of the full
gradient on any open set `Ω ⊆ E` and any `1 ≤ p ≤ ∞`, every `u : WAp A volume Ω p` has
orthonormal-basis coordinates in `TauCeti.W1p volume Ω p` controlled linearly by `‖u‖`. -/
theorem wap_korn_embedding_fullGradSymbol (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ V))
    let A : E →L[ℝ] (V →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ V (E →L[ℝ] V) W
        (frobCLMEquiv E V : (E →L[ℝ] V) →L[ℝ] W)).comp (fullGradSymbol E V)
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume Ω p,
      ∃ U : Fin (Module.finrank ℝ V) → TauCeti.W1p volume Ω p,
        (∀ j, (TauCeti.W1p.value (U j) : E → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖U j‖ ≤ C * ‖u‖ := by
  intro W A
  let bE := stdOrthonormalBasis ℝ E
  let bV := stdOrthonormalBasis ℝ V
  refine ⟨1 + (Module.finrank ℝ E : ℝ), by positivity, fun u ↦ ?_⟩
  let g : E → W := u.weakDerivLp
  have hcomp (j : Fin (Module.finrank ℝ V)) :
      ∃ Uj : TauCeti.W1p volume Ω p,
        (TauCeti.W1p.value Uj : E → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ ⟪bV j, u x⟫_ℝ) ∧
        (TauCeti.W1p.gradient Uj : E → E) =ᵐ[volume.restrict Ω]
          (fun x ↦ ∑ i, (g x (i, j)) • bE i) := by
    let uj : E → ℝ := fun x ↦ ⟪bV j, u x⟫_ℝ
    let Tgj : W →L[ℝ] (E →L[ℝ] ℝ) :=
      ∑ i : Fin (Module.finrank ℝ E),
        (EuclideanSpace.proj (i, j) (𝕜 := ℝ) : W →L[ℝ] ℝ).smulRight (innerSL ℝ (bE i))
    let gj : E → E := fun x ↦ ∑ i, (g x (i, j)) • bE i
    have huj_mem : MemLp uj p (volume.restrict Ω) :=
      (innerSL ℝ (bV j)).comp_memLp u.toLp
    have hgj_eq (x : E) : innerSL ℝ (gj x) = Tgj (g x) := by
      ext v
      simp only [gj, Tgj, innerSL_apply_apply, sum_apply,
        FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
        Pi.smul_apply, smul_eq_mul, sum_inner, real_inner_smul_left]
      rfl
    have hgj_mem : MemLp (fun x ↦ innerSL ℝ (gj x)) p (volume.restrict Ω) := by
      rw [show (fun x ↦ innerSL ℝ (gj x)) = fun x ↦ Tgj (g x) from funext hgj_eq]
      exact Tgj.comp_memLp u.weakDerivLp
    have hweak : HasWeakFDerivOn volume Ω uj (fun x ↦ innerSL ℝ (gj x)) := by
      have huj_loc : LocallyIntegrableOn uj Ω volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (huj_mem.locallyIntegrable Fact.out)
      have hgjv_loc (v : E) :
          LocallyIntegrableOn (fun x ↦ innerSL ℝ (gj x) v) Ω volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict <|
          (((ContinuousLinearMap.apply ℝ ℝ v).comp Tgj).comp_memLp
            u.weakDerivLp |>.ae_eq
            (.of_forall fun x ↦ (DFunLike.congr_fun (hgj_eq x) v).symm)).locallyIntegrable
            Fact.out
      refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦
        TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
          ⟨inferInstance, huj_loc, hgjv_loc v, fun φ ↦ ?_⟩
      let w_v : W := WithLp.toLp 2 (fun p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ V) ↦
        if p.2 = j then ⟪bE p.1, v⟫_ℝ else 0)
      let ψ : 𝓓(Ω, W) := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w_v) φ
      have hψ_eval (x : E) : ψ x = φ x • w_v := rfl
      have hadj_ψ (x : E) : firstOrderApply (adjointSymbolCLM A) ψ x =
          lineDeriv ℝ (φ : E → ℝ) x v • bV j := by
        rw [firstOrderApply_eq_sum bE]
        have hfd (i : Fin (Module.finrank ℝ E)) :
            fderiv ℝ (ψ : E → W) x (bE i) = lineDeriv ℝ (φ : E → ℝ) x (bE i) • w_v := by
          have hd := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.smul_const w_v).fderiv
          change fderiv ℝ (fun y ↦ φ y • w_v) x (bE i) = _
          rw [hd]; simp [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
        have hterm (i : Fin (Module.finrank ℝ E)) :
            adjointSymbolCLM A (bE i) (fderiv ℝ (ψ : E → W) x (bE i)) =
              (lineDeriv ℝ (φ : E → ℝ) x (bE i) * ⟪bE i, v⟫_ℝ) • bV j := by
          apply ext_inner_right ℝ; intro y
          rw [adjointSymbolCLM_apply, adjointSymbol_def, ContinuousLinearMap.adjoint_inner_left,
            hfd i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, fullGradSymbol_apply]
          have hinner_w : ⟪lineDeriv ℝ (φ : E → ℝ) x (bE i) • w_v,
              frobCLMEquiv E V ((innerSL ℝ (bE i)).smulRight y)⟫_ℝ =
              lineDeriv ℝ (φ : E → ℝ) x (bE i) * ⟪bE i, v⟫_ℝ * ⟪bV j, y⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, dotProduct]
            rw [Fintype.sum_prod_type]
            have hterm_eq (i' : Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ V)) :
                w_v.ofLp (i', k) *
                    ⟪stdOrthonormalBasis ℝ V k, ⟪bE i, stdOrthonormalBasis ℝ E i'⟫_ℝ • y⟫_ℝ =
                  if i' = i then if k = j then ⟪bE i', v⟫_ℝ * ⟪bV k, y⟫_ℝ else 0 else 0 := by
              change (if k = j then ⟪bE i', v⟫_ℝ else 0) * _ = _
              rw [show stdOrthonormalBasis ℝ E i' = bE i' from rfl,
                show stdOrthonormalBasis ℝ V k = bV k from rfl,
                bE.inner_eq_ite, real_inner_smul_right]
              by_cases hik : i' = i <;> by_cases hkj : k = j <;> simp [hik, hkj, Ne.symm]
            simp only [frobCLMEquiv_apply, ContinuousLinearMap.smulRight_apply,
              innerSL_apply_apply]
            simp_rw [hterm_eq]
            simp; ring
          change ⟪lineDeriv ℝ (φ : E → ℝ) x (bE i) • w_v,
            frobCLMEquiv E V ((innerSL ℝ (bE i)).smulRight y)⟫_ℝ = _
          rw [hinner_w, real_inner_smul_left]
        simp_rw [hterm, ← Finset.sum_smul]
        congr 1
        have hdiff := φ.contDiff.differentiable (by simp) x
        have hv : v = ∑ i, ⟪bE i, v⟫_ℝ • bE i := (bE.sum_repr' v).symm
        rw [hdiff.lineDeriv_eq_fderiv]
        conv_rhs => rw [hv, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, hdiff.lineDeriv_eq_fderiv, mul_comm]
      have htest : ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ =
          -∫ x, ⟪g x, ψ x⟫_ℝ :=
        u.hasWeakFirstOrderDerivOn_weakDerivLp.integral_inner_firstOrderApply_eq_neg
          ⟨ψ, ψ.contDiff.of_le (by simp), ψ.hasCompactSupport, ψ.tsupport_subset⟩
      have h1 (x : E) : ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ =
          lineDeriv ℝ (φ : E → ℝ) x v * uj x := by
        rw [hadj_ψ, real_inner_smul_right, real_inner_comm]
      have h2 (x : E) : ⟪g x, ψ x⟫_ℝ = φ x * innerSL ℝ (gj x) v := by
        rw [hψ_eval, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        rw [Fintype.sum_prod_type]
        have hsum_k :
            (∑ i' : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ V),
                w_v.ofLp (i', k) * (g x).ofLp (i', k)) =
              ∑ i' : Fin (Module.finrank ℝ E), (g x).ofLp (i', j) * ⟪bE i', v⟫_ℝ := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          change (∑ k : Fin (Module.finrank ℝ V),
              (if k = j then ⟪bE i', v⟫_ℝ else 0) * (g x).ofLp (i', k)) = _
          simp [mul_comm]
        rw [hsum_k]
        congr 1
        rw [innerSL_apply_apply, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_comm]
      have hint_a : Integrable (fun x ↦ ⟪u x, firstOrderApply (adjointSymbolCLM A) ψ x⟫_ℝ)
          volume := by
        refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ))
          fun x hx ↦ by
            by_contra hm; apply hx
            have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (φ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hm,
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
            have hψ0 : (ψ : E → W) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [ψ, hy]
            have hax0 : firstOrderApply (adjointSymbolCLM A) ψ x = 0 := by
              rw [firstOrderApply_def]; simp [hψ0.fderiv_eq]
            simp [hax0]).mp ?_
        have hcont : Continuous (fun x ↦ firstOrderApply (adjointSymbolCLM A) ψ x) := by
          simp_rw [hadj_ψ]
          exact (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr
            (fun x ↦ ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm)).smul
            continuous_const
        obtain ⟨M, hM⟩ :=
          φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn hcont.continuousOn
        have hu_int : IntegrableOn (u : E → V) (tsupport (φ : E → ℝ)) volume :=
          u.hasWeakFirstOrderDerivOn_weakDerivLp.locallyIntegrableOn.integrableOn_compact_subset
            φ.tsupport_subset φ.hasCompactSupport.isCompact
        refine (hu_int.norm.const_mul (max M 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable₂
            ((Lp.memLp u.toLp).aestronglyMeasurable.mono_set φ.tsupport_subset)
            hcont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))
      have hint_b : Integrable (fun x ↦ ⟪g x, ψ x⟫_ℝ) volume := by
        refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ))
          fun x hx ↦ by
            by_contra hm; apply hx
            simp [ψ, image_eq_zero_of_notMem_tsupport hm]).mp ?_
        obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        have hg_int : IntegrableOn g (tsupport (φ : E → ℝ)) volume :=
          u.hasWeakFirstOrderDerivOn_weakDerivLp.locallyIntegrableOn_deriv
            |>.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
        exact (hg_int.norm.const_mul (M * ‖w_v‖)).mono'
          (continuous_inner.comp_aestronglyMeasurable₂
            ((Lp.memLp u.weakDerivLp).aestronglyMeasurable.mono_set φ.tsupport_subset)
            ψ.continuous.aestronglyMeasurable)
          (ae_restrict_mem (isClosed_tsupport _).measurableSet |>.mono fun x _ ↦ by
            rw [Real.norm_eq_abs, hψ_eval, mul_comm (M * ‖w_v‖)]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hM x)
                (norm_nonneg _)))
      have hint_eq : ∫ x in Ω, (lineDeriv ℝ (φ : E → ℝ) x v * uj x +
          φ x * innerSL ℝ (gj x) v) = 0 := by
        simp_rw [← h1, ← h2]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hx0 : ψ x = 0 := ψ.zero_on_compl hx
          have h0 : (ψ : E → W) =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport (ψ : E → W))ᶜ,
              (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm ↦ hx (ψ.tsupport_subset hm),
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
          have hax0 : firstOrderApply (adjointSymbolCLM A) ψ x = 0 := by
            rw [firstOrderApply_def]; simp [h0.fderiv_eq]
          simp [hx0, hax0], integral_add hint_a hint_b, htest, neg_add_cancel]
      have hint1 : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • uj x) volume := by
        refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ))
          fun x hx ↦ by
            by_contra hm; apply hx
            have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (φ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hm,
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
            have hld0 : lineDeriv ℝ (φ : E → ℝ) x v = 0 := by
              rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, h0.fderiv_eq,
                fderiv_zero]; simp
            simp [hld0]).mp ?_
        have hcont : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) :=
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr
            fun x ↦ ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
        obtain ⟨M, hM⟩ :=
          φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn hcont.continuousOn
        have huj_int : IntegrableOn uj (tsupport (φ : E → ℝ)) volume :=
          huj_loc.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
        refine (huj_int.norm.const_mul (max M 0)).mono'
          (hcont.aestronglyMeasurable.smul
            (huj_mem.aestronglyMeasurable.mono_set φ.tsupport_subset)) ?_
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)
      have hint2 : Integrable (fun x ↦ (φ : E → ℝ) x • innerSL ℝ (gj x) v) volume := by
        refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : E → ℝ))
          fun x hx ↦ by
            by_contra hm; apply hx
            simp [image_eq_zero_of_notMem_tsupport hm]).mp ?_
        obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        have hgjv : IntegrableOn (fun x ↦ innerSL ℝ (gj x) v) (tsupport (φ : E → ℝ)) volume :=
          (hgjv_loc v).integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact
        exact hgjv.bdd_mul φ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hM)
      rw [eq_neg_iff_add_eq_zero, ← integral_add hint1 hint2,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hx0 : (φ : E → ℝ) x = 0 := φ.zero_on_compl hx
          have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport (φ : E → ℝ))ᶜ,
              (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm ↦ hx (φ.tsupport_subset hm),
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
          have hld0 : lineDeriv ℝ (φ : E → ℝ) x v = 0 := by
            rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, h0.fderiv_eq,
              fderiv_zero]; simp
          simp [hx0, hld0]]
      simpa only [smul_eq_mul] using hint_eq
    obtain ⟨Uj, hUj_val, hUj_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn huj_mem hgj_mem hweak
    refine ⟨Uj, hUj_val, hUj_grad.trans (.of_forall fun x ↦ ?_)⟩
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (gj x)
  choose U hU_val hU_grad using hcomp
  refine ⟨U, hU_val, fun j ↦ ?_⟩
  have hval_norm : ‖TauCeti.W1p.value (U j)‖ ≤ ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae (hU_val j)]
    exact eLpNorm_mono
      ((innerSL ℝ (bV j)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp))
      fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans <| by
          rw [bV.orthonormal.1 j, one_mul]
  have hgrad_norm : ‖TauCeti.W1p.gradient (U j)‖ ≤ (Module.finrank ℝ E : ℝ) * ‖u.weakDerivLp‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      ← ENNReal.toReal_ofReal (Nat.cast_nonneg (Module.finrank ℝ E)), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
    rw [eLpNorm_congr_ae (hU_grad j)]
    let G_j : W →L[ℝ] E :=
      ∑ i : Fin (Module.finrank ℝ E),
        (EuclideanSpace.proj (i, j) (𝕜 := ℝ) : W →L[ℝ] ℝ).smulRight (bE i)
    have hGj_eq (x : E) : ∑ i, (g x (i, j)) • bE i = G_j (u.weakDerivLp x) := by
      simp only [G_j, g, sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    simp_rw [hGj_eq]
    rw [← Real.eNorm_of_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)),
      ← eLpNorm_const_smul (Module.finrank ℝ E : ℝ) (u.weakDerivLp : E → W) p (volume.restrict Ω)]
    exact eLpNorm_mono (G_j.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      fun x ↦ by
        rw [← hGj_eq x]
        have hsum_bd : ‖∑ i : Fin (Module.finrank ℝ E), (g x (i, j)) • bE i‖ ≤
            ∑ _i : Fin (Module.finrank ℝ E), ‖g x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, bE.orthonormal.1 i, mul_one]
          exact PiLp.norm_apply_le (g x) (i, j)
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact hsum_bd.trans_eq (by simp [g])
  calc ‖U j‖
      ≤ ‖TauCeti.W1p.value (U j)‖ + ‖TauCeti.W1p.gradient (U j)‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient (U j)
    _ ≤ ‖u.toLp‖ + (Module.finrank ℝ E : ℝ) * ‖u.weakDerivLp‖ := add_le_add hval_norm hgrad_norm
    _ ≤ (1 + (Module.finrank ℝ E : ℝ)) * (‖u.toLp‖ + ‖u.weakDerivLp‖) := by
        nlinarith [norm_nonneg u.toLp, norm_nonneg u.weakDerivLp]
    _ = (1 + (Module.finrank ℝ E : ℝ)) * ‖u‖ := rfl

/-- **Sharpness counterexample: ellipticity cannot be dropped (`A = 0`)** (under standard Lean
axioms): on any ball `B(0, R) ⊂ ℝ^d` (`d > 0`, `R > 0`, `1 ≤ p < ∞`) with nontrivial target `V`,
the zero symbol `(0 : ℝ^d →L[ℝ] (V →L[ℝ] W))` admits no coordinate lift
`W^{0,p}(B(0, R)) ↪ W^{1,p}`. -/
theorem not_wap_korn_embedding_zero_ball {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : p ≠ (∞ : ℝ≥0∞)) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ u : WAp (0 : E →L[ℝ] (V →L[ℝ] W)) volume Ω p,
      ∃ U : Fin (Module.finrank ℝ V) → TauCeti.W1p volume Ω p,
        (∀ j, (TauCeti.W1p.value (U j) : E → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖U j‖ ≤ C * ‖u‖ := by
  intro E Ω ⟨C, hbd⟩
  have hV_pos : 0 < Module.finrank ℝ V := Module.finrank_pos
  let j₀ : Fin (Module.finrank ℝ V) := ⟨0, hV_pos⟩
  let bV := stdOrthonormalBasis ℝ V
  let v₀ : V := bV j₀
  let B : Set E := Metric.ball 0 (R / 2)
  let f : E → V := B.indicator fun _ ↦ v₀
  have hfm : AEStronglyMeasurable f (volume.restrict (Ω : Set E)) :=
    continuous_const.aestronglyMeasurable.indicator measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf_memLp : MemLp f p (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound hfm 1 (.of_forall fun x ↦ by
      by_cases hx : x ∈ B
      · simp [f, hx, v₀, bV.orthonormal.1 j₀]
      · simp [f, hx])
  have hf_weak : HasWeakFirstOrderDerivOn (0 : E →L[ℝ] (V →L[ℝ] W)) volume Ω f (0 : E → W) := by
    refine hasWeakFirstOrderDerivOn_iff.mpr
      ⟨IntegrableOn.locallyIntegrableOn (hf_memLp.integrable Fact.out),
        locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    have h0 (x : E) : firstOrderApply (0 : E →L[ℝ] (W →L[ℝ] V)) φ x = 0 := by
      rw [firstOrderApply_def]; simp
    simp only [adjointSymbolCLM_zero, h0, inner_zero_right, integral_zero, Pi.zero_apply,
      inner_zero_left, neg_zero]
  have hf_mem : MemWAp (0 : E →L[ℝ] (V →L[ℝ] W)) volume Ω p f :=
    (memWAp_iff _ _ _ _ _).mpr ⟨hf_memLp, 0, hf_weak, MemLp.zero⟩
  let u : WAp (0 : E →L[ℝ] (V →L[ℝ] W)) volume Ω p := WAp.ofFunction f hf_mem
  obtain ⟨U, hU_val, _⟩ := hbd u
  let Ω₀ : Opens E := ⟨B, Metric.isOpen_ball⟩
  have hΩ₀_le : Ω₀ ≤ Ω := Metric.ball_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict (Ω₀ : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hval_Ω₀ : (TauCeti.W1p.value (U j₀) : E → ℝ) =ᵐ[volume.restrict (Ω₀ : Set E)]
      fun _ ↦ (1 : ℝ) := by
    have h1 := ((hU_val j₀).trans ((WAp.coeFn_ofFunction f hf_mem).mono fun x hx ↦
      congrArg (⟪v₀, ·⟫_ℝ) hx)).filter_mono (ae_mono (Measure.restrict_mono hΩ₀_le le_rfl))
    filter_upwards [h1, ae_restrict_mem Ω₀.isOpen.measurableSet] with x hx hxB
    have hxB' : x ∈ B := hxB
    rw [hx]; change ⟪v₀, f x⟫_ℝ = 1
    dsimp only [f]
    rw [Set.indicator_of_mem hxB']
    simp [v₀]
  have hU_eq1 : TauCeti.W1p.restrictL hΩ₀_le (U j₀) = TauCeti.W1p.const 1 := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hvc : (TauCeti.W1p.value (TauCeti.W1p.const (mu := volume) (Omega := Ω₀)
        (p := p) (1 : ℝ)) : E → ℝ) =ᵐ[volume.restrict (Ω₀ : Set E)] fun _ ↦ (1 : ℝ) := by
      rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const p _ (1 : ℝ)
    filter_upwards [TauCeti.W1p.value_restrictL_ae hΩ₀_le (U j₀), hval_Ω₀, hvc]
      with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3.symm)
  have hgrad_Ω₀ : (TauCeti.W1p.gradient (U j₀) : E → E) =ᵐ[volume.restrict (Ω₀ : Set E)] 0 := by
    have hgc : (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hΩ₀_le (U j₀)) : E → E) =ᵐ[
        volume.restrict (Ω₀ : Set E)] 0 := by
      rw [hU_eq1, TauCeti.W1p.gradient_const]; exact Lp.coeFn_zero E p _
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hΩ₀_le (U j₀), hgc] with x hx1 hx2
    exact hx1.symm.trans hx2
  let Ω₁ : Opens E := ⟨Metric.ball 0 R \ Metric.closedBall 0 (R / 2),
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩
  have hΩ₁_le : Ω₁ ≤ Ω := Set.sdiff_subset
  have : IsFiniteMeasure (volume.restrict (Ω₁ : Set E)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hΩ₁_le).trans_lt measure_ball_lt_top).ne
  have hval_Ω₁ : (TauCeti.W1p.value (U j₀) : E → ℝ) =ᵐ[volume.restrict (Ω₁ : Set E)]
      fun _ ↦ (0 : ℝ) := by
    have h1 := ((hU_val j₀).trans ((WAp.coeFn_ofFunction f hf_mem).mono fun x hx ↦
      congrArg (⟪v₀, ·⟫_ℝ) hx)).filter_mono (ae_mono (Measure.restrict_mono hΩ₁_le le_rfl))
    filter_upwards [h1, ae_restrict_mem Ω₁.isOpen.measurableSet] with x hx hx1
    rw [hx]
    have hnot : x ∉ B := fun hm ↦ hx1.2 (Metric.ball_subset_closedBall hm)
    simp [f, hnot]
  have hU_eq0 : TauCeti.W1p.restrictL hΩ₁_le (U j₀) = 0 := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hv0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω₁ p) : E → ℝ) =ᵐ[
        volume.restrict (Ω₁ : Set E)] 0 := by
      rw [map_zero]; exact Lp.coeFn_zero ℝ p _
    filter_upwards [TauCeti.W1p.value_restrictL_ae hΩ₁_le (U j₀), hval_Ω₁, hv0]
      with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3.symm)
  have hgrad_Ω₁ : (TauCeti.W1p.gradient (U j₀) : E → E) =ᵐ[volume.restrict (Ω₁ : Set E)] 0 := by
    have hg0 : (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hΩ₁_le (U j₀)) : E → E) =ᵐ[
        volume.restrict (Ω₁ : Set E)] 0 := by
      rw [hU_eq0, map_zero]; exact Lp.coeFn_zero E p _
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hΩ₁_le (U j₀), hg0] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hsph : volume (Metric.sphere (0 : E) (R / 2)) = 0 :=
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by simpa [E] using hd : 0 < Module.finrank ℝ E)
    Measure.addHaar_sphere volume (0 : E) (R / 2)
  have hsplit : (Ω : Set E) ⊆ (Ω₀ : Set E) ∪ (Ω₁ : Set E) ∪ Metric.sphere (0 : E) (R / 2) := by
    intro x hx
    rcases lt_trichotomy (dist x 0) (R / 2) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hx, by simpa [Metric.mem_closedBall] using h⟩)
  have hgrad_all : (TauCeti.W1p.gradient (U j₀) : E → E) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
    have hu : (TauCeti.W1p.gradient (U j₀) : E → E) =ᵐ[
        volume.restrict ((Ω₀ : Set E) ∪ (Ω₁ : Set E) ∪ Metric.sphere (0 : E) (R / 2))] 0 := by
      rw [EventuallyEq, ae_restrict_union_eq, eventually_sup,
        ae_restrict_union_eq, eventually_sup]
      refine ⟨⟨hgrad_Ω₀, hgrad_Ω₁⟩, ?_⟩
      simp [Measure.restrict_eq_zero.mpr hsph]
    exact hu.filter_mono (ae_mono (Measure.restrict_mono hsplit le_rfl))
  have hU_grad0 : TauCeti.W1p.gradient (U j₀) = 0 :=
    Lp.ext (hgrad_all.trans (Lp.coeFn_zero E p _).symm)
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (convex_ball (0 : E) R).isPreconnected hU_grad0
  have hc1 : c = 1 := by
    have hpt : ∀ᵐ x ∂volume.restrict (Ω₀ : Set E), (1 : ℝ) = c :=
      hval_Ω₀.symm.trans (hc.filter_mono (ae_mono (Measure.restrict_mono hΩ₀_le le_rfl)))
    have hne0 : (volume.restrict (Ω₀ : Set E)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume (0 : E) (by positivity)).ne'
    have : (ae (volume.restrict (Ω₀ : Set E))).NeBot := MeasureTheory.ae_neBot.mpr hne0
    exact (hpt.exists).choose_spec.symm
  have hc0 : c = 0 := by
    have hpt : ∀ᵐ x ∂volume.restrict (Ω₁ : Set E), (0 : ℝ) = c :=
      hval_Ω₁.symm.trans (hc.filter_mono (ae_mono (Measure.restrict_mono hΩ₁_le le_rfl)))
    have hx₁ : (3 * R / 4) • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩ ∈ (Ω₁ : Set E) := by
      have hnorm_e : ‖EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
      change (3 * R / 4) • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩ ∈
        Metric.ball (0 : E) R \ Metric.closedBall 0 (R / 2)
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e, mul_one]
      exact ⟨by linarith, by linarith⟩
    have hpos_diff : 0 < volume (Ω₁ : Set E) := Ω₁.isOpen.measure_pos volume ⟨_, hx₁⟩
    have hne0 : (volume.restrict (Ω₁ : Set E)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]; exact hpos_diff.ne'
    have : (ae (volume.restrict (Ω₁ : Set E))).NeBot := MeasureTheory.ae_neBot.mpr hne0
    exact (hpt.exists).choose_spec.symm
  exact one_ne_zero (hc1.symm.trans hc0)

private lemma tendsto_finset_sum_atTop {ι F : Type*} [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) {f : ι → ℕ → F} {g : ι → F}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def eC2Korn : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' _ _ := rfl
  map_smul' r x := Complex.ext (by simp) (by simp)
  invFun z := !₂[z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2; ring

private lemma eC2Korn_re (x : EuclideanSpace ℝ (Fin 2)) : (eC2Korn x).re = x 0 := rfl

private lemma eC2Korn_im (x : EuclideanSpace ℝ (Fin 2)) : (eC2Korn x).im = x 1 := rfl

private lemma dbarSymbol_eC2Korn (ξ v : EuclideanSpace ℝ (Fin 2)) :
    eC2Korn (dbarSymbol ξ v) = eC2Korn ξ * eC2Korn v := by
  apply Complex.ext
  · simp only [Complex.mul_re, eC2Korn_re, eC2Korn_im, dbarSymbol_apply]; simp
  · simp only [Complex.mul_im, eC2Korn_re, eC2Korn_im, dbarSymbol_apply]; simp

private lemma firstOrderApply_dbar_holo_pow_korn (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    firstOrderApply dbarSymbol (fun y ↦ eC2Korn.symm ((eC2Korn y) ^ n)) x = 0 := by
  let eCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := eC2Korn.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eC2Korn.symm.toLinearIsometry.toContinuousLinearMap
  let Dpow : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * eC2Korn x ^ (n - 1))).restrictScalars ℝ
  have hpow_base : HasFDerivAt (fun z : ℂ ↦ z ^ n) Dpow (eC2Korn x) :=
    (hasDerivAt_pow n (eC2Korn x)).hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (eC2Korn y) ^ n) (Dpow.comp eCLM) x :=
    hpow_base.comp x eCLM.hasFDerivAt
  have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eC2Korn.symm ((eC2Korn y) ^ n))
      (eSymmCLM.comp (Dpow.comp eCLM)) x :=
    eSymmCLM.hasFDerivAt.comp x h1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [firstOrderApply_eq_sum b, Fin.sum_univ_two]
  apply eC2Korn.injective
  rw [eC2Korn.map_add, eC2Korn.map_zero, dbarSymbol_eC2Korn, dbarSymbol_eC2Korn, hderiv.fderiv]
  have hcomp_eval (v : EuclideanSpace ℝ (Fin 2)) :
      eC2Korn ((eSymmCLM.comp (Dpow.comp eCLM)) v) = Dpow (eC2Korn v) :=
    eC2Korn.apply_symm_apply _
  rw [hcomp_eval, hcomp_eval]
  have hb0 : eC2Korn (b 0) = 1 := Complex.ext
    (by change (b 0).ofLp 0 = 1; simp [b]) (by change (b 0).ofLp 1 = 0; simp [b])
  have hb1 : eC2Korn (b 1) = Complex.I := Complex.ext
    (by change (b 1).ofLp 0 = 0; simp [b]) (by change (b 1).ofLp 1 = 1; simp [b])
  have hDpow (z : ℂ) : Dpow z = ((n : ℂ) * eC2Korn x ^ (n - 1)) * z := by simp [Dpow, mul_comm]
  rw [hb0, hb1, hDpow 1, hDpow Complex.I]
  calc 1 * (((n : ℂ) * eC2Korn x ^ (n - 1)) * 1) +
        Complex.I * (((n : ℂ) * eC2Korn x ^ (n - 1)) * Complex.I)
      = (n : ℂ) * eC2Korn x ^ (n - 1) * (1 + Complex.I ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

/-- **Sharpness counterexample: dropping $\mathbb{C}$-ellipticity refutes `W^{A, p} ↪ W^{1, p}`.**
On the unit disk `Ω = ball 0 1 ⊂ ℝ²` for any `1 ≤ p < ∞`, the real-elliptic yet
non-$\mathbb{C}$-elliptic Cauchy--Riemann symbol `dbarSymbol` fails the Korn-type
$W^{\bar{\partial}, p}(\Omega) \hookrightarrow W^{1, p}(\Omega)$ coordinate embedding, witnessed by
the holomorphic monomials $z \mapsto z^n$. -/
theorem not_wap_korn_embedding_dbarSymbol_unitBall {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ u : WAp dbarSymbol volume Ω p,
      ∃ U : Fin (Module.finrank ℝ E) → TauCeti.W1p volume Ω p,
        (∀ j, (TauCeti.W1p.value (U j) : E → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪stdOrthonormalBasis ℝ E j, u x⟫_ℝ) ∧
        ∀ j, ‖U j‖ ≤ C * ‖u‖ := by
  intro E Ω ⟨C, hbd⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let u : ℕ → E → E := fun n x ↦ eC2Korn.symm ((eC2Korn x) ^ n)
  have hu_cd (n : ℕ) : ContDiff ℝ ∞ (u n) := eC2Korn.symm.contDiff.comp (eC2Korn.contDiff.pow n)
  have hu_ap (n : ℕ) (x : E) : firstOrderApply dbarSymbol (u n) x = 0 :=
    firstOrderApply_dbar_holo_pow_korn n x
  have hu_memLp (n : ℕ) : MemLp (u n) p (volume.restrict Ω) :=
    MemLp.of_bound (hu_cd n).continuous.aestronglyMeasurable 1
      (ae_restrict_mem Ω.isOpen.measurableSet |>.mono fun x hx ↦ by
        rw [eC2Korn.symm.norm_map, norm_pow, eC2Korn.norm_map]
        exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le)
  have hu_mem (n : ℕ) : MemWAp dbarSymbol volume Ω p (u n) :=
    MemWAp.of_contDiffOn ((hu_cd n).of_le (by simp)).contDiffOn (hu_memLp n)
      ((MemLp.zero (p := p)).ae_eq (.of_forall fun x ↦ (hu_ap n x).symm))
  let U_n : ℕ → WAp dbarSymbol volume Ω p := fun n ↦ WAp.ofFunction (u n) (hu_mem n)
  have hUn_wd (n : ℕ) : (U_n n).weakDerivLp = 0 := by
    have hw : HasWeakFirstOrderDerivOn dbarSymbol volume Ω (U_n n : E → E) (0 : E → E) :=
      (hasWeakFirstOrderDerivOn_of_contDiffOn
        ((hu_cd n).of_le (by simp)).contDiffOn).congr_ae
        (WAp.coeFn_ofFunction _ _).symm (.of_forall fun x ↦ hu_ap n x)
    exact ((U_n n).weakDerivLp_eq_of_hasWeakFirstOrderDerivOn hw MemLp.zero).trans
      (Lp.ext ((MemLp.zero (α := E) (p := p)).coeFn_toLp.trans (Lp.coeFn_zero E p _).symm))
  have hUn_norm (n : ℕ) : ‖U_n n‖ = ‖(U_n n).toLp‖ := by
    rw [WAp.norm_def, hUn_wd n, norm_zero, add_zero]
  have hUn_tendsto : Tendsto (fun n ↦ ‖U_n n‖) atTop (𝓝 0) := by
    have hlim_zero : Tendsto (fun n ↦ eLpNorm (u n - 0) p (volume.restrict Ω))
        atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
        (.of_forall fun n ↦ (hu_cd n).continuous.aestronglyMeasurable.restrict)
        (memLp_const (1 : ℝ) : MemLp (fun _ : E ↦ (1 : ℝ)) p (volume.restrict Ω)) (C := 1)
        (.of_forall fun n ↦ (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
          simp only [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, eNorm_one]
          rw [← ofReal_norm, eC2Korn.symm.norm_map, norm_pow, eC2Korn.norm_map]
          exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (norm_nonneg _)
            (mem_ball_zero_iff.mp hx).le))
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hpow : Tendsto (fun n : ℕ ↦ ‖x‖ ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp hx)
          simpa only [u, eC2Korn.symm.norm_map, norm_pow, eC2Korn.norm_map] using hpow)
    have htoReal : Tendsto (fun n ↦ (eLpNorm (u n - 0) p (volume.restrict Ω)).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_zero
      rwa [ENNReal.toReal_zero] at h
    refine htoReal.congr fun n ↦ ?_
    rw [sub_zero, hUn_norm n, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (WAp.coeFn_ofFunction (u n) (hu_mem n)).symm)
  let σ : Measure E := (μHE[2 - 1] : Measure E).restrict (Metric.sphere (0 : E) 1)
  have hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E) :=
    isBoundedLipschitzDomain_ball (by norm_num) 0 one_pos
  have hfr_eq : frontier (Ω : Set E) = Metric.sphere (0 : E) 1 := by
    change frontier (Metric.ball (0 : E) 1) = Metric.sphere (0 : E) 1
    exact frontier_ball (0 : E) one_ne_zero
  have hΓ := isLipschitzHypersurface_sphere (by norm_num : 0 < 2) (0 : E) one_pos
  have hΓ_sub : Metric.sphere (0 : E) 1 ⊆ closure (Ω : Set E) :=
    hfr_eq ▸ frontier_subset_closure
  let T_fr := MeasureTheory.hypersurfaceTraceEuclidL hp hΩ_lip hΓ isBounded_sphere
  let bE := stdOrthonormalBasis ℝ E
  choose W_n hWn_val hWn_bd using fun n ↦ hbd (U_n n)
  have hTr_tendsto (j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n ↦ ‖T_fr (W_n n j)‖) atTop (𝓝 0) := by
    have hWn_tendsto : Tendsto (fun n ↦ ‖W_n n j‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ max C 0 * ‖U_n n‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := max C 0)).mul hUn_tendsto
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hWn_bd n j).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
        h0
    have h0 : Tendsto (fun n ↦ W_n n j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hWn_tendsto
    simpa [map_zero] using ((T_fr.continuous.tendsto 0).comp h0).norm
  have hTr_const (n : ℕ) (j : Fin (Module.finrank ℝ E)) :
      (T_fr (W_n n j) : E → ℝ) =ᵐ[σ] fun x ↦ ⟪bE j, u n x⟫_ℝ :=
    MeasureTheory.hypersurfaceTraceEuclidL_ae_eq_of_continuousOn hp hΩ_lip hΓ
      isBounded_sphere hΓ_sub
      ((innerSL ℝ (bE j)).continuous.comp (hu_cd n).continuous).continuousOn
      ((hWn_val n j).trans ((WAp.coeFn_ofFunction (u n) (hu_mem n)).mono fun x hx ↦
        congrArg (⟪bE j, ·⟫_ℝ) hx))
  have : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (hΓ.hausdorffMeasure_lt_top_of_isBounded isBounded_sphere).ne
  have hσ_pos : 0 < (σ Set.univ).toReal := by
    have hlt : σ Set.univ < ⊤ := measure_lt_top σ Set.univ
    have h0 : 0 < σ Set.univ := by
      dsimp only [σ]; rw [Measure.restrict_apply_univ]
      have hb0 : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
      have hne : (Metric.ball (0 : E) 2 ∩ Metric.sphere (0 : E) 1).Nonempty :=
        ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,
          by rw [Metric.mem_ball, dist_eq_norm, sub_zero, hb0]; norm_num,
          by rw [Metric.mem_sphere, dist_eq_norm, sub_zero, hb0]⟩
      exact (hΓ.hausdorffMeasure_inter_open_pos Metric.isOpen_ball hne).trans_le
        (measure_mono inter_subset_right)
    exact ENNReal.toReal_pos h0.ne' hlt.ne
  have hp_pos : (0 : ℝ) < p.toReal := by
    have hp1 : (1 : ℝ) ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr Fact.out
    linarith
  have hsum_norm_ge (n : ℕ) :
      (σ Set.univ).toReal ^ (1 / p.toReal) ≤ ∑ j : Fin (Module.finrank ℝ E), ‖T_fr (W_n n j)‖ := by
    let φ : Fin (Module.finrank ℝ E) → Lp ℝ p σ := fun j ↦ T_fr (W_n n j)
    have hpt : ∀ᵐ x ∂σ, (1 : ℝ) ≤ ∑ j, ‖(φ j : E → ℝ) x‖ := by
      have hae : ∀ᵐ x ∂σ, ∀ j, (φ j : E → ℝ) x = ⟪bE j, u n x⟫_ℝ :=
        ae_all_iff.mpr fun j ↦ hTr_const n j
      filter_upwards [hae, ae_restrict_mem hΓ.measurableSet] with x hx hxs
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hxs
      have h1 : ‖u n x‖ = 1 := by
        change ‖eC2Korn.symm ((eC2Korn x) ^ n)‖ = 1
        rw [eC2Korn.symm.norm_map, norm_pow, eC2Korn.norm_map, hxs, one_pow]
      have hsum_le : ‖u n x‖ ≤ ∑ j, |⟪bE j, u n x⟫_ℝ| := by
        conv_lhs => rw [← bE.sum_repr' (u n x)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, bE.orthonormal.1 j, mul_one, Real.norm_eq_abs]
      refine (le_of_eq h1.symm).trans (hsum_le.trans ?_)
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hx j, Real.norm_eq_abs]
    have hconst_le :
        eLpNorm (fun _ : E ↦ (1 : ℝ)) p σ ≤ ∑ j, eLpNorm (φ j : E → ℝ) p σ := by
      have hmono : eLpNorm (fun _ : E ↦ (1 : ℝ)) p σ ≤
          eLpNorm (fun x ↦ ∑ j, ‖(φ j : E → ℝ) x‖) p σ :=
        eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (hpt.mono fun x hx ↦ by
          rw [Real.eNorm_of_nonneg zero_le_one,
            Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hx)
      have hsum_bd :
          eLpNorm (fun x ↦ ∑ j : Fin (Module.finrank ℝ E), ‖(φ j : E → ℝ) x‖) p σ ≤
            ∑ j : Fin (Module.finrank ℝ E), eLpNorm (fun x ↦ ‖(φ j : E → ℝ) x‖) p σ := by
        have hfn : (fun x ↦ ∑ j : Fin (Module.finrank ℝ E), ‖(φ j : E → ℝ) x‖) =
            ∑ j : Fin (Module.finrank ℝ E), fun x ↦ ‖(φ j : E → ℝ) x‖ := by ext x; simp
        rw [hfn]
        exact eLpNorm_sum_le (s := Finset.univ)
          (f := fun j x ↦ ‖(φ j : E → ℝ) x‖) (p := p) (μ := σ) Fact.out
      refine hmono.trans (hsum_bd.trans_eq ?_)
      refine Finset.sum_congr rfl fun j _ ↦
        eLpNorm_norm (φ j : E → ℝ) (Lp.aestronglyMeasurable (φ j))
    have hconst_val :
        eLpNorm (fun _ : E ↦ (1 : ℝ)) p σ =
          ENNReal.ofReal ((σ Set.univ).toReal ^ (1 / p.toReal)) := by
      rw [eLpNorm_const' (1 : ℝ) (by
        have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        exact (zero_lt_one.trans_le hp1).ne') hp, eNorm_one, one_mul]
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal (measure_ne_top σ Set.univ),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
    have hsum_real :
        (∑ j, eLpNorm (φ j : E → ℝ) p σ).toReal = ∑ j, ‖φ j‖ := by
      rw [ENNReal.toReal_sum (fun j _ ↦ Lp.eLpNorm_ne_top (φ j))]
      refine Finset.sum_congr rfl fun j _ ↦ (Lp.norm_def (φ j)).symm
    have hlt_top : (∑ j, eLpNorm (φ j : E → ℝ) p σ) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun j _ ↦ Lp.eLpNorm_lt_top (φ j)).ne
    have htoReal := ENNReal.toReal_mono hlt_top hconst_le
    rw [hconst_val, ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _), hsum_real]
      at htoReal
    exact htoReal
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ j : Fin (Module.finrank ℝ E), ‖T_fr (W_n n j)‖) atTop (𝓝 0) := by
    have h := tendsto_finset_sum_atTop Finset.univ (g := fun _ ↦ (0 : ℝ))
      fun j _ ↦ hTr_tendsto j
    rwa [Finset.sum_const_zero] at h
  have hpos_pow : (0 : ℝ) < (σ Set.univ).toReal ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos hσ_pos _
  have hle_zero : (σ Set.univ).toReal ^ (1 / p.toReal) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_tendsto hsum_norm_ge
  linarith

end UnconditionalBaseCases

end OperatorBV

end
