/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.OperatorSobolev
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithRepresentation
import PaperLib.Analysis.BoundedVariation.OperatorBV.StarShapedCover
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

/-!
# Korn-Type $W^{\mathbb{A}, p} \hookrightarrow W^{1, p}$ Embedding, Compactness, and Traces

For a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, $1 < p < \infty$, and a
$\mathbb{C}$-elliptic first-order constant-coefficient symbol
$\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$, this module proves the Smith--Gmeineder--Raiță
$L^p$ Korn-type coordinate embedding `OperatorBV.smith_gmeineder_raita_korn_embedding` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and derives:

1. Bounded linear coordinate lift `OperatorBV.w1pCoordToWApCLM` and
   `OperatorBV.wapCoordW1pSingleCLM` (`W^{\mathbb{A}, p}(\Omega) \to_L W^{1, p}(\Omega)`).
2. Compactness of the canonical inclusion `WAp.toLpCLM : WAp A volume Ω p →L[ℝ] Lp V p _`
   (`OperatorBV.wap_isCompactOperator_toLpCLM`).
3. Norm density of smooth test functions $\mathscr{D}(\mathbb{R}^d; V)$ in
   $W^{\mathbb{A}, p}(\Omega)$ (`OperatorBV.wap_dense_testFunction`).
4. Existence and uniqueness of the bounded linear hypersurface trace operator
   `OperatorBV.wapHypersurfaceTraceCLM` on any bounded Lipschitz hypersurface
   $\Gamma \subseteq \overline{\Omega}$ (`OperatorBV.wapHypersurfaceTraceCLM_ae_eq_of_continuousOn`,
   `OperatorBV.eq_wapHypersurfaceTraceCLM`).

Unconditional one-dimensional and full-gradient base cases together with zero-symbol and planar
$\bar{\partial}$ sharpness counterexamples are proved in `PaperLib.Analysis.OperatorBV.KornBase`
and `PaperLib.Analysis.OperatorBV.OperatorSobolev`.

## Main declarations

* `OperatorBV.w1pCoordToWApCLM`, `OperatorBV.coeFn_w1pCoordToWApCLM`,
  `OperatorBV.w1pCoordToWApCLM_zero`
* `OperatorBV.smith_gmeineder_raita_korn_embedding`
* `OperatorBV.wapCoordW1pSingleCLM`, `OperatorBV.value_wapCoordW1pSingleCLM_ae`,
  `OperatorBV.wap_eq_sum_w1pCoordToWApCLM`
* `OperatorBV.wap_isCompactOperator_toLpCLM`
* `OperatorBV.wap_dense_testFunction`
* `OperatorBV.wapHypersurfaceTraceCLM`,
  `OperatorBV.wapHypersurfaceTraceCLM_ae_eq_of_continuousOn`,
  `OperatorBV.eq_wapHypersurfaceTraceCLM`

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Standard-Axioms Coordinate Inclusion `W^{1,p}(Ω) →_L W^{A,p}(Ω)` -/

section W1pToWAp

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem hasWeakFirstOrderDerivOn_w1p_smul
    (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : TauCeti.W1p volume Ω p) (v₀ : V) :
    HasWeakFirstOrderDerivOn A volume Ω
      (fun x ↦ (TauCeti.W1p.value U : E → ℝ) x • v₀)
      (fun x ↦ A ((TauCeti.W1p.gradient U : E → E) x) v₀) := by
  have hwf : HasWeakFDerivOn volume Ω (fun x ↦ (TauCeti.W1p.value U : E → ℝ) x • v₀)
      (fun x ↦ (innerSL ℝ ((TauCeti.W1p.gradient U : E → E) x)).smulRight v₀) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦
      ((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn v).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ v₀)
  refine (OperatorBV.HasWeakFDerivOn.hasWeakFirstOrderDerivOn (A := A) hwf).congr_ae
    EventuallyEq.rfl (.of_forall fun x ↦ ?_)
  let bE := stdOrthonormalBasis ℝ E
  change (∑ i, A (bE i) (⟪(TauCeti.W1p.gradient U : E → E) x, bE i⟫_ℝ • v₀)) =
    A ((TauCeti.W1p.gradient U : E → E) x) v₀
  have hsum : (∑ i, A (bE i) (⟪(TauCeti.W1p.gradient U : E → E) x, bE i⟫_ℝ • v₀)) =
      (A.flip v₀) (∑ i, ⟪bE i, (TauCeti.W1p.gradient U : E → E) x⟫_ℝ • bE i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.flip_apply, real_inner_comm, map_smul, smul_apply]
  rw [hsum, bE.sum_repr', ContinuousLinearMap.flip_apply]

private theorem memWAp_w1p_smul
    (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : TauCeti.W1p volume Ω p) (v₀ : V) :
    MemWAp A volume Ω p (fun x ↦ (TauCeti.W1p.value U : E → ℝ) x • v₀) :=
  (memWAp_iff A volume Ω p _).mpr
    ⟨(ContinuousLinearMap.toSpanSingleton ℝ v₀).comp_memLp (TauCeti.W1p.value U),
      fun x ↦ (A.flip v₀) ((TauCeti.W1p.gradient U : E → E) x),
      hasWeakFirstOrderDerivOn_w1p_smul A Ω U v₀,
      (A.flip v₀).comp_memLp (TauCeti.W1p.gradient U)⟩

private theorem norm_w1p_smul_le
    (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : TauCeti.W1p volume Ω p) (v₀ : V) :
    ‖WAp.ofFunction _ (memWAp_w1p_smul A Ω p U v₀)‖ ≤
      (‖ContinuousLinearMap.toSpanSingleton ℝ v₀‖ + ‖A.flip v₀‖) * ‖U‖ := by
  let spanV : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ v₀
  let gradW : E →L[ℝ] W := A.flip v₀
  let w : WAp A volume Ω p := WAp.ofFunction _ (memWAp_w1p_smul A Ω p U v₀)
  change ‖w‖ ≤ (‖spanV‖ + ‖gradW‖) * ‖U‖
  rw [WAp.norm_def]
  have hval : ‖w.toLp‖ ≤ ‖spanV‖ * ‖U‖ := by
    have heq : w.toLp = spanV.compLpL p (volume.restrict (Ω : Set E)) (TauCeti.W1p.value U) := by
      apply Lp.ext
      exact (WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p U v₀)).trans
        (spanV.coeFn_compLpL (TauCeti.W1p.value U)).symm
    rw [heq]
    calc ‖spanV.compLpL p (volume.restrict (Ω : Set E)) (TauCeti.W1p.value U)‖
        ≤ ‖spanV.compLpL p (volume.restrict (Ω : Set E))‖ * ‖TauCeti.W1p.value U‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖spanV‖ * ‖U‖ := mul_le_mul (spanV.norm_compLpL_le)
          (TauCeti.W1p.norm_value_le U) (norm_nonneg _) (norm_nonneg _)
  have hwd : ‖w.weakDerivLp‖ ≤ ‖gradW‖ * ‖U‖ := by
    have hw := (hasWeakFirstOrderDerivOn_w1p_smul A Ω U v₀).congr_ae
      (WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p U v₀)).symm EventuallyEq.rfl
    have heq : w.weakDerivLp =
        gradW.compLpL p (volume.restrict (Ω : Set E)) (TauCeti.W1p.gradient U) := by
      rw [w.weakDerivLp_eq_of_hasWeakFirstOrderDerivOn hw
        (gradW.comp_memLp (TauCeti.W1p.gradient U))]
      apply Lp.ext
      exact (MemLp.coeFn_toLp _).trans (gradW.coeFn_compLpL (TauCeti.W1p.gradient U)).symm
    rw [heq]
    calc ‖gradW.compLpL p (volume.restrict (Ω : Set E)) (TauCeti.W1p.gradient U)‖
        ≤ ‖gradW.compLpL p (volume.restrict (Ω : Set E))‖ * ‖TauCeti.W1p.gradient U‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖gradW‖ * ‖U‖ := mul_le_mul (gradW.norm_compLpL_le)
          (TauCeti.W1p.norm_gradient_le U) (norm_nonneg _) (norm_nonneg _)
  calc ‖w.toLp‖ + ‖w.weakDerivLp‖
      ≤ ‖spanV‖ * ‖U‖ + ‖gradW‖ * ‖U‖ := add_le_add hval hwd
    _ = (‖spanV‖ + ‖gradW‖) * ‖U‖ := (add_mul _ _ _).symm

/-- Canonical bounded linear embedding `W^{1,p}(Ω) →_L W^{A,p}(Ω)` sending a scalar Sobolev
function `U` to `x ↦ U(x) • v₀` along a fixed target vector `v₀ : V`. -/
def w1pCoordToWApCLM (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v₀ : V) : TauCeti.W1p volume Ω p →L[ℝ] WAp A volume Ω p :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ WAp.ofFunction _ (memWAp_w1p_smul A Ω p U v₀)
      map_add' := fun U₁ U₂ ↦ by
        apply WAp.ext
        filter_upwards [WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p (U₁ + U₂) v₀),
          Lp.coeFn_add (WAp.ofFunction _ (memWAp_w1p_smul A Ω p U₁ v₀)).toLp
            (WAp.ofFunction _ (memWAp_w1p_smul A Ω p U₂ v₀)).toLp,
          WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p U₁ v₀),
          WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p U₂ v₀),
          TauCeti.W1p.value_add_ae U₁ U₂] with x h1 h2 h3 h4 h5
        rw [WAp.toLp_add]
        exact h1.trans ((congrArg (· • v₀) h5).trans
          ((add_smul _ _ v₀).trans ((congrArg₂ (· + ·) h3.symm h4.symm).trans h2.symm)))
      map_smul' := fun c U ↦ by
        apply WAp.ext
        filter_upwards [WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p (c • U) v₀),
          Lp.coeFn_smul c (WAp.ofFunction _ (memWAp_w1p_smul A Ω p U v₀)).toLp,
          WAp.coeFn_ofFunction _ (memWAp_w1p_smul A Ω p U v₀),
          TauCeti.W1p.value_smul_ae c U] with x h1 h2 h3 h4
        rw [RingHom.id_apply, WAp.toLp_smul]
        exact h1.trans ((congrArg (· • v₀) h4).trans
          ((mul_smul c _ v₀).trans ((congrArg (c • ·) h3.symm).trans h2.symm))) }
    (‖ContinuousLinearMap.toSpanSingleton ℝ v₀‖ + ‖A.flip v₀‖)
    (fun U ↦ norm_w1p_smul_le A Ω p U v₀)

/-- Almost-everywhere evaluation of `w1pCoordToWApCLM`. -/
theorem coeFn_w1pCoordToWApCLM (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v₀ : V) (U : TauCeti.W1p volume Ω p) :
    (w1pCoordToWApCLM A Ω p v₀ U : E → V) =ᵐ[volume.restrict Ω]
      fun x ↦ (TauCeti.W1p.value U : E → ℝ) x • v₀ := by
  dsimp only [w1pCoordToWApCLM]
  exact WAp.coeFn_ofFunction _ _

/-- Embedding along the zero target vector produces the zero continuous linear map. -/
@[simp]
theorem w1pCoordToWApCLM_zero (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    w1pCoordToWApCLM A Ω p (0 : V) = 0 := by
  ext1 U
  apply WAp.ext
  filter_upwards [coeFn_w1pCoordToWApCLM A Ω p (0 : V) U,
    Lp.coeFn_zero V p (volume.restrict (Ω : Set E))] with x hx1 hx2
  have h0_eq : ((0 : WAp A volume Ω p) : E → V) x =
      ((0 : Lp V p (volume.restrict (Ω : Set E))) : E → V) x :=
    congrArg (fun g : Lp V p _ ↦ (g : E → V) x) (WAp.toLp_zero (A := A) (μ := volume) (Ω := Ω)
      (p := p))
  rw [zero_apply, h0_eq]
  exact (hx1.trans (smul_zero _)).trans hx2.symm

end W1pToWAp

/-! ### Section 2: Smith--Gmeineder--Raiță Korn Embedding, Compactness, and Traces -/

section KornPillarAndCorollaries

/-- **Smith--Gmeineder--Raiță $L^p$ Korn-type coordinate embedding**
(K. T. Smith, *Formulas to represent functions by their derivatives*, *Math. Ann.* **188** (1970),
53--77, Theorem 4.3 & Section 7; F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly
differentiable functions on domains*, *J. Funct. Anal.* **277** (2019), no. 12, 108278,
Theorem 1.3 & Corollary 3.3):
for $1 < p < \infty$, every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, and every
$\mathbb{C}$-elliptic symbol $\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$, there exists
$C > 0$ such that every $u \in W^{\mathbb{A}, p}(\Omega)$ has orthonormal-basis scalar coordinate
lifts $U_j \in W^{1, p}(\Omega)$ satisfying
$\|U_j\|_{W^{1, p}(\Omega)} \le C \|u\|_{W^{\mathbb{A}, p}(\Omega)}$. -/
theorem smith_gmeineder_raita_korn_embedding {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume Omega p,
      ∃ U : Fin (Module.finrank ℝ V) → TauCeti.W1p volume Omega p,
        (∀ j, (TauCeti.W1p.value (U j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Omega]
          fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ) ∧
        ∀ j, ‖U j‖ ≤ C * ‖u‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    let bV := stdOrthonormalBasis ℝ V
    have hcoord (j : Fin (Module.finrank ℝ V)) :
        ∃ Uj : TauCeti.W1p volume Omega p,
          ((TauCeti.W1p.value Uj : EuclideanSpace ℝ (Fin 0) → ℝ) =ᵐ[volume.restrict Omega]
            fun x ↦ ⟪bV j, u x⟫_ℝ) ∧ ‖Uj‖ ≤ 1 * ‖u‖ := by
      let f : EuclideanSpace ℝ (Fin 0) → ℝ := fun x ↦ ⟪bV j, u x⟫_ℝ
      have hf_eq : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      have hf_cd : ContDiffOn ℝ 1 f (Omega : Set (EuclideanSpace ℝ (Fin 0))) := by
        rw [hf_eq]; exact contDiffOn_const
      have hf_mem : MemLp f p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 0)))) :=
        u.memLp.continuousLinearMap_comp (innerSL ℝ (bV j))
      have hgf_zero : gradient f = 0 := funext fun x ↦ Subsingleton.elim _ _
      have hgf_mem : MemLp (gradient f) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 0)))) := by
        rw [hgf_zero]; exact MemLp.zero
      obtain ⟨Uj, hUj_val, hUj_grad⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cd hf_mem hgf_mem
      refine ⟨Uj, hUj_val, ?_⟩
      have hgrad0 : ‖TauCeti.W1p.gradient Uj‖ = 0 := by
        rw [Lp.norm_def, eLpNorm_congr_ae hUj_grad, hgf_zero, eLpNorm_zero, ENNReal.toReal_zero]
      have hval_le : ‖TauCeti.W1p.value Uj‖ ≤ ‖u.toLp‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hUj_val]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.toLp) ?_
        exact eLpNorm_mono hf_mem.aestronglyMeasurable fun x ↦ by
          simpa [f, bV.orthonormal.1 j] using abs_real_inner_le_norm (bV j) (u x)
      have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient Uj
      have h2 := WAp.norm_toLp_le u
      linarith
    choose U hU_val hU_norm using hcoord
    exact ⟨U, hU_val, hU_norm⟩
  · obtain ⟨m, U, c, r, hU_le, hU_cov, hUb, hUstar⟩ :=
      PaperLib.OperatorBV.exists_finite_starShaped_cover_isBoundedLipschitzDomain hd hOmega
    exact PaperLib.OperatorBV.wap_korn_embedding_of_finite_open_cover U hU_le hU_cov fun ν ↦
      PaperLib.OperatorBV.wap_korn_embedding_starShaped hd hA (hUb ν) (hUstar ν) hp1 hptop

/-- Bounded linear `j`-th coordinate lift `WAp A volume Ω p →L[ℝ] TauCeti.W1p volume Ω p` for
`1 < p < ∞` on a bounded Lipschitz domain `Ω` when `A` is $\mathbb{C}$-elliptic. -/
def wapCoordW1pSingleCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    (j : Fin (Module.finrank ℝ V)) :
    WAp A volume Ω p →L[ℝ] TauCeti.W1p volume Ω p :=
  let hK := smith_gmeineder_raita_korn_embedding (A := A) hA hΩ (p := p) hp1 hptop
  let C : ℝ := hK.choose
  let coord (u : WAp A volume Ω p) : TauCeti.W1p volume Ω p := (hK.choose_spec.2 u).choose j
  let hval (u : WAp A volume Ω p) :
      (TauCeti.W1p.value (coord u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ :=
    (hK.choose_spec.2 u).choose_spec.1 j
  LinearMap.mkContinuous
    { toFun := coord
      map_add' := fun u₁ u₂ ↦ by
        apply TauCeti.W1p.ext_value; apply Lp.ext
        filter_upwards [hval (u₁ + u₂), TauCeti.W1p.value_add_ae (coord u₁) (coord u₂),
          hval u₁, hval u₂, Lp.coeFn_add u₁.toLp u₂.toLp] with x h1 h2 h3 h4 h5
        have h5' : ((u₁ + u₂ : WAp A volume Ω p) : _ → V) x = u₁ x + u₂ x := by
          rw [WAp.toLp_add]; exact h5
        rw [h1, h5', inner_add_right]
        exact (congrArg₂ (· + ·) h3.symm h4.symm).trans h2.symm
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value; apply Lp.ext
        filter_upwards [hval (c • u), TauCeti.W1p.value_smul_ae c (coord u),
          hval u, Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
        rw [RingHom.id_apply]
        have h4' : ((c • u : WAp A volume Ω p) : _ → V) x = c • u x := by
          rw [WAp.toLp_smul]; exact h4
        rw [h1, h4', real_inner_smul_right]
        exact (congrArg (c * ·) h3.symm).trans h2.symm }
    C
    (fun u ↦ (hK.choose_spec.2 u).choose_spec.2 j)

/-- Almost-everywhere characterization of the value of `wapCoordW1pSingleCLM`. -/
theorem value_wapCoordW1pSingleCLM_ae {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    (j : Fin (Module.finrank ℝ V)) (u : WAp A volume Ω p) :
    (TauCeti.W1p.value (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪stdOrthonormalBasis ℝ V j, u x⟫_ℝ :=
  ((smith_gmeineder_raita_korn_embedding (A := A) hA hΩ (p := p) hp1 hptop).choose_spec.2
    u).choose_spec.1 j

private lemma coeFn_finset_sum_lp {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp F p μ) :
    ((∑ j ∈ s, f j : Lp F p μ) : X → F) =ᵐ[μ] fun x ↦ ∑ j ∈ s, (f j : X → F) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero F p μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with x hx1 hx2
    exact hx1.trans (congrArg ((f a : X → F) x + ·) hx2)

/-- Orthonormal-basis reconstruction of `u : WAp A volume Ω p` from its `W^{1,p}` coordinates. -/
theorem wap_eq_sum_w1pCoordToWApCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    (u : WAp A volume Ω p) :
    u = ∑ j : Fin (Module.finrank ℝ V),
      w1pCoordToWApCLM A Ω p (stdOrthonormalBasis ℝ V j)
        (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) := by
  let bV := stdOrthonormalBasis ℝ V
  apply WAp.ext
  have htoLp : ((∑ j, w1pCoordToWApCLM A Ω p (bV j)
      (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) : WAp A volume Ω p).toLp) =
      ∑ j, (w1pCoordToWApCLM A Ω p (bV j)
        (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)).toLp :=
    (WAp.toLpCLM_apply _).symm.trans
      ((map_sum (WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p))
        (fun j ↦ w1pCoordToWApCLM A Ω p (bV j)
          (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)) Finset.univ).trans
        (Finset.sum_congr rfl fun _ _ ↦ WAp.toLpCLM_apply _))
  have hsum_ae := coeFn_finset_sum_lp Finset.univ (fun j ↦
    (w1pCoordToWApCLM A Ω p (bV j) (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)).toLp)
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin (Module.finrank ℝ V),
      (w1pCoordToWApCLM A Ω p (bV j) (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) : _ → V) x =
        ⟪bV j, u x⟫_ℝ • bV j := by
    rw [ae_all_iff]
    intro j
    filter_upwards [coeFn_w1pCoordToWApCLM A Ω p (bV j)
      (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u),
      value_wapCoordW1pSingleCLM_ae hA hΩ hp1 hptop j u] with x hx1 hx2
    exact hx1.trans (congrArg (· • bV j) hx2)
  filter_upwards [hall, hsum_ae] with x hx hsum
  have hcoe : ((∑ j, w1pCoordToWApCLM A Ω p (bV j)
      (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) : WAp A volume Ω p) : _ → V) x =
      ((∑ j, (w1pCoordToWApCLM A Ω p (bV j)
        (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)).toLp : Lp V p _) : _ → V) x :=
    congrArg (fun g : Lp V p _ ↦ (g : _ → V) x) htoLp
  rw [hcoe, hsum]
  exact ((Finset.sum_congr rfl fun j _ ↦ hx j).trans (bV.sum_repr' (u x))).symm

/-- **Compact embedding $W^{\mathbb{A}, p}(\Omega) \hookrightarrow L^p(\Omega)$
($1 < p < \infty$)**:
on a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ with $\mathbb{A}$
$\mathbb{C}$-elliptic, `WAp.toLpCLM` is a compact linear operator. -/
theorem wap_isCompactOperator_toLpCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞)) :
    IsCompactOperator (WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p)) := by
  let bV := stdOrthonormalBasis ℝ V
  let emb (j : Fin (Module.finrank ℝ V)) :
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
        Lp V p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (bV j)).compLpL p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have hdecomp : WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p) =
      ∑ j : Fin (Module.finrank ℝ V),
        (emb j).comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
          (wapCoordW1pSingleCLM hA hΩ hp1 hptop j)) := by
    ext1 u
    conv_lhs => rw [wap_eq_sum_w1pCoordToWApCLM hA hΩ hp1 hptop u]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Lp.ext
    rw [WAp.toLpCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (coeFn_w1pCoordToWApCLM A Ω p (bV j) _).trans
      ((ContinuousLinearMap.toSpanSingleton ℝ (bV j)).coeFn_compLpL (p := p) _).symm
  rw [hdecomp]
  have hvalK : IsCompactOperator (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)) := by
    obtain ⟨E_ext, hE_ext⟩ := MeasureTheory.exists_extensionEuclidL (p := p) hΩ
    have hK : IsCompactOperator
        ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))) :=
      TauCeti.W1p.isCompactOperator_value_restrictL
        (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure (subset_univ _)
    have heq : TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p) =
        ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))).comp E_ext := by
      ext1 u; simp [hE_ext u]
    rw [heq]
    exact hK.comp_clm E_ext
  change (∑ j : Fin (Module.finrank ℝ V),
      (emb j).comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
        (wapCoordW1pSingleCLM hA hΩ hp1 hptop j))) ∈
    compactOperator (RingHom.id ℝ) (WAp A volume Ω p)
      (Lp V p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact (hvalK.comp_clm (wapCoordW1pSingleCLM hA hΩ hp1 hptop j)).clm_comp (emb j)

/-- **Norm density of smooth test functions in $W^{\mathbb{A}, p}(\Omega)$ ($1 < p < \infty$)**:
on a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ with $\mathbb{A}$
$\mathbb{C}$-elliptic, every $u \in W^{\mathbb{A}, p}(\Omega)$ can be approximated arbitrarily
closely in the $W^{\mathbb{A}, p}(\Omega)$ norm by restrictions of smooth compactly supported test
fields $\psi \in \mathscr{D}(\mathbb{R}^d; V)$. -/
theorem wap_dense_testFunction {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    (u : WAp A volume Ω p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V))
      (hψ : MemWAp A volume Ω p (ψ : EuclideanSpace ℝ (Fin d) → V)),
      ‖u - WAp.ofFunction (ψ : EuclideanSpace ℝ (Fin d) → V) hψ‖ < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let bV := stdOrthonormalBasis ℝ V
  let nV := Module.finrank ℝ V
  obtain ⟨E_ext, hE_ext⟩ := MeasureTheory.exists_extensionEuclidL (p := p) hΩ
  let L_j (j : Fin nV) : TauCeti.W1p volume (⊤ : Opens E) p →L[ℝ] WAp A volume Ω p :=
    (w1pCoordToWApCLM A Ω p (bV j)).comp (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))
  let M : ℝ := (∑ j : Fin nV, ‖L_j j‖) + 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have happrox (j : Fin nV) : ∃ χ : 𝓓((⊤ : Opens E), ℝ),
      ‖E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) -
        TauCeti.W1p.ofTestFunctionₗ volume ⊤ p χ‖ < ε / M := by
    have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := E) (mu := volume) (p := p) hptop
    obtain ⟨w, ⟨χ, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
      (hdense (E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u))) (ε / M) (div_pos hε hM_pos)
    rw [dist_eq_norm] at hw
    exact ⟨χ, hw⟩
  choose χ hχ using happrox
  let ψ : 𝓓((⊤ : Opens E), V) :=
    ∑ j : Fin nV, TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (bV j)) (χ j)
  let approxWAp : WAp A volume Ω p :=
    ∑ j : Fin nV, L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))
  have hψ_ae : (approxWAp : E → V) =ᵐ[volume.restrict Ω] (ψ : E → V) := by
    have htoLp : approxWAp.toLp = ∑ j : Fin nV,
        (L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))).toLp := by
      simpa only [WAp.toLpCLM_apply] using map_sum
        (WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p))
        (fun j ↦ L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))) Finset.univ
    have hsum_ae := coeFn_finset_sum_lp Finset.univ
      (fun j ↦ (L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))).toLp)
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin nV,
        (L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j)) : E → V) x =
          (χ j : E → ℝ) x • bV j := by
      rw [ae_all_iff]; intro j
      filter_upwards [coeFn_w1pCoordToWApCLM A Ω p (bV j)
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))),
        TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) (le_top : Ω ≤ ⊤) (χ j)]
        with x hx1 hx2
      exact hx1.trans (congrArg (· • bV j) hx2)
    filter_upwards [hall, hsum_ae] with x hx hsum
    have hcoe : (approxWAp : E → V) x =
        ((∑ j : Fin nV, (L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))).toLp : Lp V p _) :
          E → V) x :=
      congrArg (fun g : Lp V p _ ↦ (g : E → V) x) htoLp
    rw [hcoe, hsum]
    have hψ_eval : (ψ : E → V) x = ∑ j : Fin nV, (χ j : E → ℝ) x • bV j := by
      simp [ψ]
    rw [hψ_eval]
    exact Finset.sum_congr rfl fun j _ ↦ hx j
  have hψ_mem : MemWAp A volume Ω p (ψ : E → V) := approxWAp.memWAp.congr_ae hψ_ae
  have hof_eq : WAp.ofFunction (ψ : E → V) hψ_mem = approxWAp :=
    WAp.ext ((WAp.coeFn_ofFunction (ψ : E → V) hψ_mem).trans hψ_ae.symm)
  refine ⟨ψ, hψ_mem, ?_⟩
  rw [hof_eq]
  have hu_eq : u = ∑ j : Fin nV, L_j j (E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)) := by
    conv_lhs => rw [wap_eq_sum_w1pCoordToWApCLM hA hΩ hp1 hptop u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [L_j, ContinuousLinearMap.comp_apply]
    rw [hE_ext]
  rw [hu_eq, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin nV, (L_j j (E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)) -
          L_j j (TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j)))‖
      ≤ ∑ j : Fin nV, ‖L_j j (E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) -
          TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j))‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦
          congrArg (‖·‖) (map_sub (L_j j) _ _).symm)
    _ ≤ ∑ j : Fin nV, ‖L_j j‖ * ‖E_ext (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) -
          TauCeti.W1p.ofTestFunctionₗ volume ⊤ p (χ j)‖ :=
        Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ _
    _ ≤ ∑ j : Fin nV, ‖L_j j‖ * (ε / M) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hχ j).le (norm_nonneg _)
    _ = (∑ j : Fin nV, ‖L_j j‖) * (ε / M) := (Finset.sum_mul _ _ _).symm
    _ < M * (ε / M) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (div_pos hε hM_pos)
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Bounded linear hypersurface trace on $W^{\mathbb{A}, p}(\Omega)$ ($1 < p < \infty$)**:
for a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, a $\mathbb{C}$-elliptic symbol
$\mathbb{A}$, and any bounded Lipschitz hypersurface $\Gamma \subseteq \mathbb{R}^d$, evaluates the
coordinatewise $W^{1, p}$ hypersurface trace into
$L^p(\Gamma, \mathcal{H}^{d-1} \llcorner \Gamma; V)$. -/
def wapHypersurfaceTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ) :
    WAp A volume Ω p →L[ℝ]
      Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := (μHE[d - 1] : Measure _).restrict Γ
  let bV := stdOrthonormalBasis ℝ V
  ∑ j : Fin (Module.finrank ℝ V),
    ((ContinuousLinearMap.toSpanSingleton ℝ (bV j)).compLpL p σ).comp
      ((hypersurfaceTraceEuclidL hptop hΩ hΓ hΓb).comp
        (wapCoordW1pSingleCLM hA hΩ hp1 hptop j))

/-- On a bounded Lipschitz hypersurface $\Gamma \subseteq \overline{\Omega}$,
`wapHypersurfaceTraceCLM` agrees $\mathcal{H}^{d-1} \llcorner \Gamma$-a.e. with any continuous
representative $f \in C(\overline{\Omega}; V)$ of $u \in W^{\mathbb{A}, p}(\Omega)$. -/
theorem wapHypersurfaceTraceCLM_ae_eq_of_continuousOn {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ)
    (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : WAp A volume Ω p} {f : EuclideanSpace ℝ (Fin d) → V}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Ω] f) :
    (wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  let bV := stdOrthonormalBasis ℝ V
  let term (j : Fin (Module.finrank ℝ V)) : Lp V p σ :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (bV j)).compLpL p σ)
      (hypersurfaceTraceEuclidL hptop hΩ hΓ hΓb (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u))
  have hsum_eq : wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb u = ∑ j, term j := by
    dsimp only [wapHypersurfaceTraceCLM, term, σ, bV]
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [hsum_eq]
  have hall : ∀ᵐ x ∂σ, ∀ j : Fin (Module.finrank ℝ V),
      (term j : E → V) x = ⟪bV j, f x⟫_ℝ • bV j := by
    rw [ae_all_iff]; intro j
    have hfj_cont : ContinuousOn (fun x ↦ ⟪bV j, f x⟫_ℝ) (closure (Ω : Set E)) :=
      (innerSL ℝ (bV j)).continuous.comp_continuousOn hf
    have huj_ae : (TauCeti.W1p.value (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u) : E → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ ⟪bV j, f x⟫_ℝ :=
      (value_wapCoordW1pSingleCLM_ae hA hΩ hp1 hptop j u).trans
        (hu.mono fun x hx ↦ congrArg (⟪bV j, ·⟫_ℝ) hx)
    have htr_j := hypersurfaceTraceEuclidL_ae_eq_of_continuousOn hptop hΩ hΓ hΓb hΓΩ hfj_cont huj_ae
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (bV j)).coeFn_compLpL (p := p)
      (hypersurfaceTraceEuclidL hptop hΩ hΓ hΓb (wapCoordW1pSingleCLM hA hΩ hp1 hptop j u)),
      htr_j] with x hx1 hx2
    exact hx1.trans (congrArg (· • bV j) hx2)
  filter_upwards [coeFn_finset_sum_lp Finset.univ term, hall] with x hsum hx
  rw [hsum]
  exact (Finset.sum_congr rfl fun j _ ↦ hx j).trans (bV.sum_repr' (f x))

/-- **Uniqueness of the $W^{\mathbb{A}, p}$ hypersurface trace ($1 < p < \infty$)**:
for $\Gamma \subseteq \overline{\Omega}$, any continuous linear operator
$T : W^{\mathbb{A}, p}(\Omega) \to_L L^p(\Gamma, \mathcal{H}^{d-1} \llcorner \Gamma; V)$ agreeing
$\mathcal{H}^{d-1} \llcorner \Gamma$-a.e. with continuous functions on $\overline{\Omega}$
coincides with `wapHypersurfaceTraceCLM` (depending only on $\Omega$ and $\Gamma$). -/
theorem eq_wapHypersurfaceTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓb : Bornology.IsBounded Γ)
    (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (T : WAp A volume Ω p →L[ℝ]
      Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ))
    (hT : ∀ (u : WAp A volume Ω p) (f : EuclideanSpace ℝ (Fin d) → V),
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Ω] f →
      (T u : EuclideanSpace ℝ (Fin d) → V)
        =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f) :
    T = wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb := by
  ext1 u
  let S := wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb
  refine norm_sub_eq_zero_iff.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (norm_nonneg _))
  rw [zero_add]
  let K : ℝ := ‖T - S‖ + 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨ψ, hψ, hdist⟩ := wap_dense_testFunction hA hΩ hp1 hptop u (div_pos hε hK)
  let v := WAp.ofFunction (ψ : EuclideanSpace ℝ (Fin d) → V) hψ
  have hTv_eq : T v = S v := by
    apply Lp.ext
    exact (hT v ψ ψ.continuous.continuousOn (WAp.coeFn_ofFunction _ hψ)).trans
      (wapHypersurfaceTraceCLM_ae_eq_of_continuousOn hA hΩ hp1 hptop hΓ hΓb hΓΩ
        ψ.continuous.continuousOn (WAp.coeFn_ofFunction _ hψ)).symm
  have hsub : T u - S u = (T - S) (u - v) := by
    rw [sub_apply, map_sub, map_sub, hTv_eq, sub_sub_sub_cancel_right]
  rw [hsub]
  calc ‖(T - S) (u - v)‖
      ≤ ‖T - S‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * (ε / K) := mul_le_mul (by dsimp [K]; linarith) hdist.le (norm_nonneg _) hK.le
    _ = ε := mul_div_cancel₀ ε hK.ne'

end KornPillarAndCorollaries

end OperatorBV
