module

public import PaperLib.Geometry.GeometricFlowsMinMax.ShiStarIdentities
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Metric-Parameterized Iterated Ricci Tensors and Joint Smoothness

This module defines the intrinsic metric-parameterized iterated Ricci derivatives `∇^m Ric_g` and
their squared norms `|∇^m Ric_g|²_g`, and proves their joint `C^∞` smoothness along smooth
1-parameter families of Riemannian metrics:

1. `metricCovFormDeriv`, `metricIteratedRicci`, `metricIteratedRicciNormSq`, `shiConst`.
2. `covFormInner_eq_sum_gramInv`: Gram-matrix inverse expansion of `covFormInner` in any basis.
3. `IsSmoothCovFormFamilyOn`: smooth tensor-family predicate, closed under `metricCovFormDeriv`,
   and satisfied by `metricIteratedRicci (g ·) m` for every `m : ℕ`.
4. `contMDiffOn_metricIteratedRicciNormSq_family` and `continuousOn_metricIteratedRicciNormSq_Ico`:
   joint `C^∞` smoothness on open time slices and joint continuity on `Ico a c ×ˢ univ`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section MetricIteratedDefs

/-- Intrinsic covariant derivative `∇^g T` of a `(0, p + 1)`-tensor field with respect to `g`. -/
def metricCovFormDeriv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) : CovForm I M (p + 1) x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  covFormDeriv I M p T x

/-- Intrinsic `m`-th iterated covariant derivative `∇^m Ric_g` (`CovForm I M (1 + m)`). -/
def metricIteratedRicci
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (m : ℕ) (x : M) : CovForm I M (1 + m) x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  iteratedRicci I M m x

/-- Intrinsic squared Frobenius norm `|∇^m Ric_g|²_g` at `x : M`. -/
def metricIteratedRicciNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (m : ℕ) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  covFormNormSq I M (1 + m) (iteratedRicci I M m x)

/-- Explicit metric-independent constant in the 3D Hamilton–Shi inequality at order `m`. -/
def shiConst (m : ℕ) : ℝ := 2 * (ricciEvolExpr m).const + 4 * (m + 2 : ℕ)

theorem shiConst_def (m : ℕ) : shiConst m = 2 * (ricciEvolExpr m).const + 4 * (m + 2 : ℕ) := by
  rw [shiConst]

theorem shiConst_pos (m : ℕ) : 0 < shiConst m := by
  have hc := (ricciEvolExpr m).const_nonneg
  rw [shiConst_def]
  positivity

@[simp] theorem metricIteratedRicci_zero
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricIteratedRicci g 0 x = metricRicciCLM g x := by
  dsimp only [metricIteratedRicci]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [iteratedRicci_zero]
  exact (metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x).symm

@[simp] theorem metricIteratedRicci_succ
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : ℕ) (x : M) :
    metricIteratedRicci g (m + 1) x = metricCovFormDeriv g (1 + m) (metricIteratedRicci g m) x := by
  dsimp only [metricIteratedRicci, metricCovFormDeriv]
  rw [iteratedRicci_succ]; rfl

@[simp] theorem metricIteratedRicciNormSq_zero
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricIteratedRicciNormSq g 0 x = metricRicciNormSq g x := by
  dsimp only [metricIteratedRicciNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [iteratedRicci_zero, covFormNormSq_one_eq_bilinTensorNormSq]
  exact (metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) x).symm

theorem metricIteratedRicciNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : ℕ) (x : M) :
    0 ≤ metricIteratedRicciNormSq g m x := by
  dsimp only [metricIteratedRicciNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact covFormNormSq_nonneg I M (1 + m) _

theorem contMDiff_metricIteratedRicci
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (1 + m))) ∞
      (covFormSection I M (1 + m) (metricIteratedRicci g m)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact contMDiff_iteratedRicci I M m

theorem contMDiff_metricIteratedRicciNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ metricIteratedRicciNormSq g m x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact contMDiff_covFormNormSq I M (1 + m) (contMDiff_iteratedRicci I M m)

theorem metricCovFormDeriv_eq_covFormDeriv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    metricCovFormDeriv g p T x = covFormDeriv I M p T x := by
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  rw [evalCov_succ, evalCov_succ]
  have h1 :
      metricCovFormDeriv g p T x (w 0) =
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        covFormConnOfCov I M (leviCivitaConnection I M) p T x (w 0)) := by
    dsimp only [metricCovFormDeriv]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    rw [covFormDeriv_apply, covFormConn_def]
  have h2 : covFormDeriv I M p T x (w 0) =
      covFormConnOfCov I M (leviCivitaConnection I M) p T x (w 0) := by
    rw [covFormDeriv_apply, covFormConn_def]
  rw [h1, h2]
  dsimp only
  congr 1
  refine covFormConnOfCov_eq_of_eq_on_contMDiff I M ?_ p hT x (w 0)
  intro Y hY y u
  have hL1 := g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun z a b ↦ (g.toNondegenerateMetric_apply z a b).trans (hg z a b))
    (hY.mdifferentiableAt (by simp)) u
  have hL2 :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩;
        leviCivitaConnection I M Y y u) =
      g.toNondegenerateMetric.leviCivitaConnection Y y u := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    exact (g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ g.toNondegenerateMetric_apply z a b)
      (hY.mdifferentiableAt (by simp)) u).symm
  exact hL2.trans hL1

theorem metricIteratedRicci_eq_iteratedRicci
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) :
    ∀ (m : ℕ) (x : M), metricIteratedRicci g m x = iteratedRicci I M m x
  | 0, x => by
      rw [metricIteratedRicci_zero, iteratedRicci_zero]
      exact metricRicciCLM_eq_ricciTensorCLM g hg x
  | m + 1, x => by
      rw [metricIteratedRicci_succ, iteratedRicci_succ]
      have hfun : metricIteratedRicci g m = iteratedRicci I M m :=
        funext (metricIteratedRicci_eq_iteratedRicci g hg m)
      rw [hfun]
      exact metricCovFormDeriv_eq_covFormDeriv g hg (1 + m) (contMDiff_iteratedRicci I M m) x

private theorem metricIteratedRicciNormSq_eq_sum_of_orthonormal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (m : ℕ) (x : M) (b : ι → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range b)) :
    metricIteratedRicciNormSq g m x =
      ∑ σ : Fin (1 + m + 1) → ι,
        (evalCov I M (1 + m) (metricIteratedRicci g m x) (b ∘ σ)) ^ 2 := by
  dsimp only [metricIteratedRicciNormSq, metricIteratedRicci]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let bg : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (orthonormal_iff_ite.mpr hb) hspan
  rw [covFormNormSq_def, covFormInner_eq_sum I M (1 + m) bg]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hbg : (bg ∘ σ) = (b ∘ σ) := by ext j; simp [bg, OrthonormalBasis.coe_mk]
  rw [hbg, sq]

theorem metricIteratedRicciNormSq_eq_covFormNormSq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (m : ℕ) (x : M) :
    metricIteratedRicciNormSq g m x =
      covFormNormSq I M (1 + m) (iteratedRicci I M m x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h1 := metricIteratedRicciNormSq_eq_sum_of_orthonormal g m x (fun i ↦ b i)
    (fun i j ↦ (hg x (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j))
    b.toBasis.span_eq.ge
  rw [h1, covFormNormSq_def, covFormInner_eq_sum I M (1 + m) b]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [metricIteratedRicci_eq_iteratedRicci g hg m x, sq]

omit [T2Space M] in
theorem evalCov_metricCovFormDeriv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    {W : Fin (p + 1) → Π y : M, TangentSpace I y} (hW : ∀ i, CMDiff ∞ (T% (W i)))
    (x : M) (u : TangentSpace I x) :
    evalCov I M (p + 1) (metricCovFormDeriv g p T x) (Fin.cons u (fun i ↦ W i x)) =
      mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x u -
        ∑ s : Fin (p + 1),
          evalCov I M p (T x)
            (Function.update (fun i ↦ W i x) s
              (g.toNondegenerateMetric.leviCivitaConnection (W s) x u)) := by
  rw [evalCov_cons]
  dsimp only [metricCovFormDeriv]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [covFormDeriv_apply, covFormConn_def,
    evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
      (hT.mdifferentiableAt (by simp)) (fun i ↦ (hW i).mdifferentiableAt (by simp)) u]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hlc := g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun z a b ↦ g.toNondegenerateMetric_apply z a b)
    ((hW s).mdifferentiableAt (by simp)) u
  rw [← hlc]

end MetricIteratedDefs

section GramAndMultilinear

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem evalCov_comp_sum_smul {ι : Type*} [Fintype ι] :
    ∀ (p : ℕ) {x : M} (T : CovForm I M p x) (c : Fin (p + 1) → ι → ℝ)
      (s : ι → TangentSpace I x),
      evalCov I M p T (fun k ↦ ∑ j : ι, c k j • s j) =
        ∑ τ : Fin (p + 1) → ι, (∏ k : Fin (p + 1), c k (τ k)) *
          evalCov I M p T (fun k ↦ s (τ k))
  | 0, _, T, c, s => by
      rw [evalCov_zero]
      change T (∑ j : ι, c 0 j • s j) = _
      rw [map_sum T (fun j ↦ c 0 j • s j) Finset.univ]
      simp_rw [map_smul, smul_eq_mul]
      exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
        (fun τ : Fin 1 → ι ↦ (∏ k : Fin 1, c k (τ k)) * evalCov I M 0 T (fun k ↦ s (τ k)))
        (fun j : ι ↦ c 0 j * T (s j)) fun τ ↦ by
          rw [Fin.prod_univ_one, evalCov_zero]; rfl).symm
  | p + 1, _, T, c, s => by
      rw [evalCov_succ]
      change evalCov I M p (T (∑ j : ι, c 0 j • s j))
          (fun k : Fin (p + 1) ↦ ∑ i : ι, c k.succ i • s i) = _
      rw [map_sum T (fun j ↦ c 0 j • s j) Finset.univ, evalCov_sum]
      have hterm (j : ι) :
          evalCov I M p (T (c 0 j • s j))
              (fun k : Fin (p + 1) ↦ ∑ i : ι, c k.succ i • s i) =
            ∑ τ : Fin (p + 1) → ι, c 0 j * (∏ k : Fin (p + 1), c k.succ (τ k)) *
              evalCov I M p (T (s j)) (fun k ↦ s (τ k)) := by
        rw [map_smul, evalCov_smul, evalCov_comp_sum_smul p (T (s j)) (fun k ↦ c k.succ) s,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 2) ↦ ι)).symm
        (fun σ : Fin (p + 2) → ι ↦ (∏ k : Fin (p + 2), c k (σ k)) *
          evalCov I M (p + 1) T (fun k ↦ s (σ k)))
        (fun q : ι × (Fin (p + 1) → ι) ↦ c 0 q.1 * (∏ k : Fin (p + 1), c k.succ (q.2 k)) *
          evalCov I M p (T (s q.1)) (fun k ↦ s (q.2 k))) fun σ ↦ by
          simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, evalCov_succ]; rfl).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem gramMatrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x : M} (v : Basis ι ℝ (TangentSpace I x)) :
    (Matrix.of fun i j : ι ↦ g.inner x (v i) (v j)).det ≠ 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  intro hdet
  obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : TangentSpace I x := ∑ j : ι, c j • v j
  have hu_norm : inner ℝ u u = 0 := by
    have hexp : inner ℝ u u = ∑ i : ι, c i * ∑ j : ι, g.inner x (v i) (v j) * c j := by
      simp only [u, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      change c i * (c j * g.inner x (v i) (v j)) = _; ring
    rw [hexp]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ j : ι, g.inner x (v i) (v j) * c j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hGc i
    rw [hi, mul_zero]
  have hu0 : u = 0 := inner_self_eq_zero.mp hu_norm
  have hc0 : c = 0 := by
    ext i
    exact Fintype.linearIndependent_iff.mp v.linearIndependent c hu0 i
  exact hc_ne hc0

omit [T2Space M] in
/-- Gram-matrix inverse expansion of `covFormInner` in an arbitrary basis `v` of `T_x M`. -/
theorem covFormInner_eq_sum_gramInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) {x : M} (v : Basis ι ℝ (TangentSpace I x)) (S T : CovForm I M p x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ g.inner x (v i) (v j)
    covFormInner I M p S T =
      ∑ σ : Fin (p + 1) → ι, ∑ τ : Fin (p + 1) → ι,
        (∏ k : Fin (p + 1), G⁻¹ (σ k) (τ k)) *
          evalCov I M p S (fun k ↦ v (σ k)) * evalCov I M p T (fun k ↦ v (τ k)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ g.inner x (v i) (v j)
  let f : ι → TangentSpace I x := fun i ↦ ∑ j : ι, G⁻¹ i j • v j
  have hG_inv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr
    (gramMatrix_det_ne_zero g v))
  have hf_dual (i k : ι) : inner ℝ (f i) (v k) = if i = k then 1 else 0 := by
    have h1 : inner ℝ (f i) (v k) = ∑ j : ι, G⁻¹ i j * G j k := by
      simp only [f, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    rw [h1]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hG_inv i) k
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hdelta (a c : Fin (finrank ℝ (TangentSpace I x))) :
      ∑ i : ι, inner ℝ (v i) (e a) * inner ℝ (f i) (e c) = if a = c then 1 else 0 := by
    have hfc (i : ι) : inner ℝ (f i) (e c) = v.repr (e c) i := by
      conv_lhs => rw [← v.sum_repr (e c)]
      simp only [inner_sum, real_inner_smul_right, hf_dual, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hfc]
    have hsum : ∑ i : ι, inner ℝ (v i) (e a) * v.repr (e c) i =
        inner ℝ (∑ i : ι, v.repr (e c) i • v i) (e a) := by
      simp only [sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum, v.sum_repr (e c), real_inner_comm]
    exact orthonormal_iff_ite.mp e.orthonormal a c
  have hmain : ∀ (q : ℕ) (A B : CovForm I M q x),
      covFormInner I M q A B =
        ∑ σ : Fin (q + 1) → ι,
          evalCov I M q A (fun k ↦ v (σ k)) * evalCov I M q B (fun k ↦ f (σ k)) := by
    intro q
    induction q with
    | zero =>
        intro A B
        rw [covFormInner_zero_eq_sum I M e]
        have hstep :
            ∑ i : ι, A (v i) * B (f i) =
              ∑ a, ∑ c, A (e a) * B (e c) *
                (∑ i : ι, inner ℝ (v i) (e a) * inner ℝ (f i) (e c)) := by
          have hv (i : ι) : A (v i) = ∑ a, inner ℝ (v i) (e a) * A (e a) := by
            conv_lhs => rw [← e.sum_repr' (v i)]
            simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm]
          have hf' (i : ι) : B (f i) = ∑ c, inner ℝ (f i) (e c) * B (e c) := by
            conv_lhs => rw [← e.sum_repr' (f i)]
            simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm]
          simp_rw [hv, hf']
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum_eq :
            ∑ σ : Fin 1 → ι, evalCov I M 0 A (fun k ↦ v (σ k)) *
                evalCov I M 0 B (fun k ↦ f (σ k)) =
              ∑ i : ι, A (v i) * B (f i) :=
          Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun σ ↦ by
            simp only [evalCov_zero, Equiv.funUnique_apply]; rfl
        rw [hsum_eq, hstep]
        simp only [hdelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    | succ q ih =>
        intro A B
        rw [covFormInner_succ_eq_sum I M q e]
        have hsum_eq :
            ∑ σ : Fin (q + 2) → ι, evalCov I M (q + 1) A (fun k ↦ v (σ k)) *
                evalCov I M (q + 1) B (fun k ↦ f (σ k)) =
              ∑ i : ι, covFormInner I M q (A (v i)) (B (f i)) := by
          have h1 :
              ∑ σ : Fin (q + 2) → ι, evalCov I M (q + 1) A (fun k ↦ v (σ k)) *
                  evalCov I M (q + 1) B (fun k ↦ f (σ k)) =
                ∑ p : ι × (Fin (q + 1) → ι),
                  evalCov I M q (A (v p.1)) (fun k ↦ v (p.2 k)) *
                    evalCov I M q (B (f p.1)) (fun k ↦ f (p.2 k)) :=
            Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (q + 2) ↦ ι)).symm _ _ fun σ ↦ by
              simp only [Fin.consEquiv_symm_apply, evalCov_succ]; rfl
          rw [h1, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ (ih (A (v i)) (B (f i))).symm
        rw [hsum_eq]
        have hstep :
            ∑ i : ι, covFormInner I M q (A (v i)) (B (f i)) =
              ∑ a, ∑ c, covFormInner I M q (A (e a)) (B (e c)) *
                (∑ i : ι, inner ℝ (v i) (e a) * inner ℝ (f i) (e c)) := by
          have hv (i : ι) (B' : CovForm I M q x) :
              covFormInner I M q (A (v i)) B' =
                ∑ a, inner ℝ (v i) (e a) * covFormInner I M q (A (e a)) B' := by
            conv_lhs => rw [← e.sum_repr' (v i)]
            simp only [map_sum, map_smul, covFormInner_sum_left, covFormInner_smul_left,
              real_inner_comm]
          have hf' (i : ι) (A' : CovForm I M q x) :
              covFormInner I M q A' (B (f i)) =
                ∑ c, inner ℝ (f i) (e c) * covFormInner I M q A' (B (e c)) := by
            rw [covFormInner_comm]
            conv_lhs => rw [← e.sum_repr' (f i)]
            simp only [map_sum, map_smul, covFormInner_sum_left, covFormInner_smul_left,
              real_inner_comm]
            refine Finset.sum_congr rfl fun c _ ↦ by rw [covFormInner_comm]
          simp only [hv, hf', Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hstep]
        simp only [hdelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
  dsimp only
  rw [hmain p S T]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hexp :
      evalCov I M p T (fun k ↦ f (σ k)) =
        ∑ τ : Fin (p + 1) → ι, (∏ k : Fin (p + 1), G⁻¹ (σ k) (τ k)) *
          evalCov I M p T (fun k ↦ v (τ k)) :=
    evalCov_comp_sum_smul p T (fun k j ↦ G⁻¹ (σ k) j) v
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ by ring

/-- Gram-matrix inverse expansion of `metricIteratedRicciNormSq g m x` in any basis `v`. -/
theorem metricIteratedRicciNormSq_eq_sum_gramInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (m : ℕ) {x : M} (v : Basis ι ℝ (TangentSpace I x)) :
    let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ g.inner x (v i) (v j)
    metricIteratedRicciNormSq g m x =
      ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
        (∏ k : Fin (1 + m + 1), G⁻¹ (σ k) (τ k)) *
          evalCov I M (1 + m) (metricIteratedRicci g m x) (fun k ↦ v (σ k)) *
          evalCov I M (1 + m) (metricIteratedRicci g m x) (fun k ↦ v (τ k)) := by
  dsimp only [metricIteratedRicciNormSq, metricIteratedRicci]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [covFormNormSq_def]
  exact covFormInner_eq_sum_gramInv g (1 + m) v (iteratedRicci I M m x) (iteratedRicci I M m x)

end GramAndMultilinear

section SmoothFamilies

/-- A time-dependent family `T : ℝ → Π x, CovForm I M p x` is jointly `C^∞` on `U ×ˢ univ` if its
evaluation on every tuple of smooth vector fields is jointly `C^∞` on `U ×ˢ univ`. -/
def IsSmoothCovFormFamilyOn (p : ℕ) (T : ℝ → Π x : M, CovForm I M p x) (U : Set ℝ) : Prop :=
  ∀ (W : Fin (p + 1) → Π y : M, TangentSpace I y),
    (∀ i, CMDiff ∞ (T% (W i))) →
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ evalCov I M p (T q.1 q.2) (fun i ↦ W i q.2)) (U ×ˢ Set.univ)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem IsSmoothCovFormFamilyOn.evalCov_contMDiffOn
    {p : ℕ} {T : ℝ → Π x : M, CovForm I M p x} {U : Set ℝ}
    (hT : IsSmoothCovFormFamilyOn (I := I) (M := M) p T U)
    (W : Fin (p + 1) → Π y : M, TangentSpace I y) (hW : ∀ i, CMDiff ∞ (T% (W i))) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ evalCov I M p (T q.1 q.2) (fun i ↦ W i q.2)) (U ×ˢ Set.univ) :=
  hT W hW

private theorem exists_frame_triv (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    ∃ (V' : Set M) (_ : IsOpen V') (_ : x ∈ V') (_ : V' ⊆ e.baseSet)
      (s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y)
      (_ : ∀ i, CMDiff ∞ (T% (s i))) (_ : IsLocalFrameOn I E ∞ s V'),
      ∀ y ∈ V', ∀ i, s i y = e.localFrame b i y := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨s, hs_smooth, hs_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl
      (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨V, hVs, hV_open, hxV⟩ := eventually_nhds_iff.mp hs_eq
  let V' := V ∩ e.baseSet
  have hframe : IsLocalFrameOn I E ∞ s V' := by
    refine ⟨fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun i ↦ (hs_smooth i).contMDiffOn⟩
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i :=
        funext fun i ↦ (hVs y hy.1 i).trans (e.localFrame_apply_of_mem_baseSet b hy.2)
      rw [heq]; exact (e.basisAt b hy.2).linearIndependent
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i :=
        funext fun i ↦ (hVs y hy.1 i).trans (e.localFrame_apply_of_mem_baseSet b hy.2)
      rw [heq]; exact (e.basisAt b hy.2).span_eq.ge
  exact ⟨V', hV_open.inter e.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt _ _ x⟩,
    inter_subset_right, s, hs_smooth, hframe, fun y hy i ↦ hVs y hy.1 i⟩

omit [T2Space M] in
private theorem basisAt_repr_coord {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (i : Fin (finrank ℝ E)) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    (e.basisAt b hy).repr v i = (b.coord i).toContinuousLinearMap (e ⟨y, v⟩).2 := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  change ((b.map (e.linearEquivAt ℝ y hy).symm).repr v) i = b.repr (e ⟨y, v⟩).2 i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]; rfl

omit [T2Space M] in
private theorem contMDiffAt_frame_coeff_family {t : ℝ} {x : M} {V' : Set M} (hV'_open : IsOpen V')
    (hxV' : x ∈ V') (hsub : V' ⊆ (trivializationAt E (TangentSpace I) x).baseSet)
    {s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y} (hframe : IsLocalFrameOn I E ∞ s V')
    (hVs : ∀ y ∈ V', ∀ i,
      s i y = (trivializationAt E (TangentSpace I) x).localFrame (finBasis ℝ E) i y)
    {W : ℝ → Π y : M, TangentSpace I y}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x)) (i : Fin (finrank ℝ E)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ hframe.coeff i q.2 (W q.1 q.2)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  have hWcoord : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M ↦ (e ⟨q.2, W q.1 q.2⟩).2) (t, x) :=
    ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp hW).2
  refine ((b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hWcoord
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩] with q hq
  have hbasis_eq : hframe.toBasisAt hq.2 = e.basisAt b (hsub hq.2) := by
    ext j; rw [IsLocalFrameOn.toBasisAt_coe, hVs q.2 hq.2 j,
      e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  simp only [IsLocalFrameOn.coeff, hq.2, ↓reduceDIte, hbasis_eq]
  exact basisAt_repr_coord (hsub hq.2) i (W q.1 q.2)

omit [T2Space M] in
private theorem contMDiffAt_leviCivitaConnection_apply_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2 (X q.2))) (t, x) := by
  classical
  let P : TopologicalSpace.Opens ℝ := ⟨U, hU⟩
  let gP : P → ContMDiffNondegenerateMetric (I := I) (M := M) :=
    fun p ↦ (g p.val).toNondegenerateMetric
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : P → ℝ) := contMDiff_subtypeVal
  have hgP : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (∞ + 1)
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (gP q.1 q.2)) (Set.univ ×ˢ Set.univ) := by
    have hcomp := hg.comp ((hval.prodMap contMDiff_id).contMDiffOn (s := Set.univ ×ˢ Set.univ))
      (fun q _ ↦ ⟨q.1.property, mem_univ q.2⟩)
    refine hcomp.congr fun q _ ↦ ?_
    exact congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
      (by ext u v; exact (g q.1.val).toNondegenerateMetric_apply q.2 u v)
  have hcovP := contMDiffOn_covariantDerivative_of_isLeviCivitaConnection
    (g := gP) (cov := fun p ↦ (gP p).leviCivitaConnection)
    (fun p ↦ (gP p).isLeviCivitaConnection_leviCivitaConnection) (n := ∞) le_rfl isOpen_univ
    hgP (by simpa using hY.contMDiffOn)
  have hcovAt : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((gP q.1).leviCivitaConnection Y q.2)) (⟨t, ht⟩, x) :=
    hcovP.contMDiffAt (by simp)
  let ι : ℝ → P := fun r ↦ if hr : r ∈ U then ⟨r, hr⟩ else ⟨t, ht⟩
  have hι : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ι t := by
    rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine contMDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [ι, ht])
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ht)] with r hr
    simp [ι, hr]
  have hcomp := hcovAt.comp_of_eq (hι.prodMap (contMDiffAt_id (x := x))) (by simp [ι, ht])
  have hlc : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2)) (t, x) := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with q hq
    simp [ι, hq.1, gP]
  exact hlc.clm_bundle_apply ((hX x).comp (t, x) contMDiffAt_snd)

theorem isSmoothCovFormFamilyOn_metricRicciCLM
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    IsSmoothCovFormFamilyOn 1 (fun r ↦ metricRicciCLM (g r)) U := by
  intro W hW
  have hRic := contMDiffOn_metricRicciCLM_family hU hg
  have hW0 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W 0 q.2)) (U ×ˢ Set.univ) :=
    ((hW 0).comp contMDiff_snd).contMDiffOn
  have hW1 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W (Fin.succ 0) q.2)) (U ×ˢ Set.univ) :=
    ((hW (Fin.succ 0)).comp contMDiff_snd).contMDiffOn
  have h2 := hRic.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hW0 hW1
  intro q hq
  have hq' := (contMDiffWithinAt_totalSpace_iff.mp (h2 q hq)).2
  refine hq'.congr (fun p _ ↦ ?_) ?_ <;>
    (simp only [Trivial.eq_trivialization, evalCov_succ, evalCov_zero, Fin.tail]; rfl)

theorem isSmoothCovFormFamilyOn_deriv
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {p : ℕ} {T : ℝ → Π x : M, CovForm I M p x}
    (hT_slice : ∀ r, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (T r)))
    (hT : IsSmoothCovFormFamilyOn p T U) :
    IsSmoothCovFormFamilyOn (p + 1) (fun r ↦ metricCovFormDeriv (g r) p (T r)) U := by
  classical
  intro W hW
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let U₀ : Π y : M, TangentSpace I y := W 0
  let V : Fin (p + 1) → Π y : M, TangentSpace I y := fun i ↦ W i.succ
  have hU₀ : CMDiff ∞ (T% U₀) := hW 0
  have hV : ∀ i, CMDiff ∞ (T% (V i)) := fun i ↦ hW i.succ
  have hTV : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ evalCov I M p (T q.1 q.2) (fun i ↦ V i q.2)) (t, x) :=
    (hT V hV).contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hterm1 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦
        mvfderiv I (fun y ↦ evalCov I M p (T q.1 y) (fun i ↦ V i y)) q.2 (U₀ q.2)) (t, x) :=
    contMDiffAt_mvfderiv_family_apply (m := ∞) (n := ∞) (by simp)
      (f := fun r y ↦ evalCov I M p (T r y) (fun i ↦ V i y)) hTV (hU₀ x)
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, hframe, hVs⟩ := exists_frame_triv (I := I) x
  have hterm2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ ∑ l : Fin (p + 1),
        evalCov I M p (T q.1 q.2)
          (Function.update (fun i ↦ V i q.2) l
            ((g q.1).toNondegenerateMetric.leviCivitaConnection (V l) q.2 (U₀ q.2)))) (t, x) := by
    refine contMDiffAt_finsetSum (t := Finset.univ) fun l _ ↦ ?_
    let Wlc : ℝ → Π y : M, TangentSpace I y :=
      fun r y ↦ (g r).toNondegenerateMetric.leviCivitaConnection (V l) y (U₀ y)
    have hlc : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (Wlc q.1 q.2)) (t, x) :=
      contMDiffAt_leviCivitaConnection_apply_family hU hg hU₀ (hV l) ht x
    have hsum_sm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ ∑ k : Fin (finrank ℝ E),
          hframe.coeff k q.2 (Wlc q.1 q.2) *
          evalCov I M p (T q.1 q.2)
            (Function.update (fun i ↦ V i q.2) l (s k q.2))) (t, x) := by
      refine contMDiffAt_finsetSum (t := Finset.univ) fun k _ ↦ ?_
      have hc := contMDiffAt_frame_coeff_family hV'_open hxV' hsub hframe hVs (W := Wlc) hlc k
      have hupd_sm : ∀ i, CMDiff ∞ (T% (Function.update V l (s k) i)) := fun i ↦ by
        by_cases hil : i = l
        · subst hil; simpa using hs_sm k
        · simpa [Function.update_of_ne hil] using hV i
      have hev := (hT (Function.update V l (s k)) hupd_sm).contMDiffAt
        ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      have hev' : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × M ↦ evalCov I M p (T q.1 q.2)
            (Function.update (fun i ↦ V i q.2) l (s k q.2))) (t, x) := by
        refine hev.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
        refine congrArg (evalCov I M p (T q.1 q.2)) (funext fun i ↦ ?_)
        by_cases hil : i = l
        · subst hil; simp
        · simp [Function.update_of_ne hil]
      exact hc.mul hev'
    refine hsum_sm.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩] with q hq
    have hrep : ∑ k : Fin (finrank ℝ E), hframe.coeff k q.2 (Wlc q.1 q.2) • s k q.2 =
        Wlc q.1 q.2 := by
      have h1 : ∑ k : Fin (finrank ℝ E), hframe.coeff k q.2 (Wlc q.1 q.2) • s k q.2 =
          ∑ k : Fin (finrank ℝ E), (hframe.toBasisAt hq.2).repr (Wlc q.1 q.2) k •
            (hframe.toBasisAt hq.2) k :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [IsLocalFrameOn.coeff, hq.2, ↓reduceDIte, IsLocalFrameOn.toBasisAt_coe]
          rfl
      rw [h1, (hframe.toBasisAt hq.2).sum_repr (Wlc q.1 q.2)]
    have hgoal :
        evalCov I M p (T q.1 q.2) (Function.update (fun i ↦ V i q.2) l (Wlc q.1 q.2)) =
          ∑ k : Fin (finrank ℝ E), hframe.coeff k q.2 (Wlc q.1 q.2) *
            evalCov I M p (T q.1 q.2) (Function.update (fun i ↦ V i q.2) l (s k q.2)) := by
      conv_lhs => rw [← hrep]
      rw [evalCov_update_sum]
      exact Finset.sum_congr rfl fun k _ ↦ evalCov_update_smul I M p (T q.1 q.2) l _ _ _
    exact hgoal
  refine (hterm1.sub hterm2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hcons : (fun i : Fin (p + 2) ↦ W i q.2) = Fin.cons (U₀ q.2) (fun i ↦ V i q.2) := by
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcons]
  exact evalCov_metricCovFormDeriv (g q.1) p (hT_slice q.1) hV q.2 (U₀ q.2)

theorem isSmoothCovFormFamilyOn_metricIteratedRicci
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ∀ m : ℕ, IsSmoothCovFormFamilyOn (1 + m) (fun r ↦ metricIteratedRicci (g r) m) U
  | 0 => by
      have h0 := isSmoothCovFormFamilyOn_metricRicciCLM hU hg
      intro W hW
      exact (h0 W hW).congr fun q _ ↦ by
        exact congrArg (fun T ↦ evalCov I M 1 T (fun i ↦ W i q.2))
          (metricIteratedRicci_zero (g q.1) q.2)
  | m + 1 => by
      have hih := isSmoothCovFormFamilyOn_metricIteratedRicci hU hg m
      have hd := isSmoothCovFormFamilyOn_deriv hU hg
        (fun r ↦ contMDiff_metricIteratedRicci (g r) m) hih
      intro W hW
      exact (hd W hW).congr fun q _ ↦
        congrArg (fun T ↦ evalCov I M (1 + m + 1) T (fun i ↦ W i q.2))
          (metricIteratedRicci_succ (g q.1) m q.2)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ × M → Matrix ι ι ℝ} {q₀ : ℝ × M}
    (hA : ∀ i j, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ A q i j) q₀) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (A q).det) q₀ := by
  have hdet : (fun q ↦ (A q).det) =
      fun q ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A q (σ i) i := by
    ext q; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine contMDiffAt_finsetSum (t := Finset.univ) fun σ _ ↦ contMDiffAt_const.mul ?_
  exact contMDiffAt_finsetProd (t := Finset.univ) fun i _ ↦ hA (σ i) i

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffAt_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ × M → Matrix ι ι ℝ} {q₀ : ℝ × M}
    (hA : ∀ i j, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ A q i j) q₀)
    (hdet : (A q₀).det ≠ 0) (i j : ι) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (A q)⁻¹ i j) q₀ := by
  have hadj : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (A q).adjugate i j) q₀ := by
    have hdef : (fun q ↦ (A q).adjugate i j) =
        fun q ↦ (Matrix.updateRow (A q) j (Pi.single i (1 : ℝ))).det := by
      ext q; rw [Matrix.adjugate_apply]
    rw [hdef]
    refine contMDiffAt_matrix_det fun a c ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact contMDiffAt_const
    · simp only [Matrix.updateRow_ne haj]; exact hA a c
  have hinv_eq : (fun q ↦ (A q)⁻¹ i j) = fun q ↦ (A q).det⁻¹ * (A q).adjugate i j := by
    ext q; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((contDiffAt_inv (𝕜 := ℝ) hdet).contMDiffAt.comp q₀ (contMDiffAt_matrix_det hA)).mul hadj

/-- Joint `C^∞` smoothness of `metricIteratedRicciNormSq (g r) m x` on `U ×ˢ univ` (`IsOpen U`). -/
theorem contMDiffOn_metricIteratedRicciNormSq_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) (m : ℕ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricIteratedRicciNormSq (g q.1) m q.2) (U ×ˢ Set.univ) := by
  classical
  have hT := isSmoothCovFormFamilyOn_metricIteratedRicci hU hg m
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨V', hV'_open, hxV', _, s, hs_sm, hframe, _⟩ := exists_frame_triv (I := I) x
  let G : ℝ × M → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun q ↦ Matrix.of fun i j ↦ (g q.1).inner q.2 (s i q.2) (s j q.2)
  have hG_sm (i j : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ G q i j) (t, x) := by
    have hsi : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (s i q.2)) (U ×ˢ Set.univ) :=
      ((hs_sm i).comp contMDiff_snd).contMDiffOn
    have hsj : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (s j q.2)) (U ×ˢ Set.univ) :=
      ((hs_sm j).comp contMDiff_snd).contMDiffOn
    have h2 := (hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hsi hsj).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    exact (contMDiffAt_totalSpace_iff.mp h2).2
  have hG_det : (G (t, x)).det ≠ 0 := by
    have hGeq : G (t, x) = Matrix.of fun i j ↦
        (g t).inner x (hframe.toBasisAt hxV' i) (hframe.toBasisAt hxV' j) := by
      ext i j; simp [G, IsLocalFrameOn.toBasisAt_coe]
    rw [hGeq]; exact gramMatrix_det_ne_zero (g t) (hframe.toBasisAt hxV')
  have hsum_sm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦
        ∑ σ : Fin (1 + m + 1) → Fin (finrank ℝ E),
          ∑ τ : Fin (1 + m + 1) → Fin (finrank ℝ E),
            (∏ k : Fin (1 + m + 1), (G q)⁻¹ (σ k) (τ k)) *
              evalCov I M (1 + m) (metricIteratedRicci (g q.1) m q.2) (fun k ↦ s (σ k) q.2) *
              evalCov I M (1 + m) (metricIteratedRicci (g q.1) m q.2) (fun k ↦ s (τ k) q.2))
      (t, x) := by
    refine contMDiffAt_finsetSum (t := Finset.univ) fun σ _ ↦
      contMDiffAt_finsetSum (t := Finset.univ) fun τ _ ↦ ?_
    have hprod : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q ↦ ∏ k : Fin (1 + m + 1), (G q)⁻¹ (σ k) (τ k)) (t, x) :=
      contMDiffAt_finsetProd (t := Finset.univ) fun k _ ↦
        contMDiffAt_matrix_inv_entry hG_sm hG_det (σ k) (τ k)
    have hTσ := (hT (fun k ↦ s (σ k)) (fun k ↦ hs_sm (σ k))).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    have hTτ := (hT (fun k ↦ s (τ k)) (fun k ↦ hs_sm (τ k))).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    exact (hprod.mul hTσ).mul hTτ
  refine hsum_sm.congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod hV'_open).mem_nhds ⟨ht, hxV'⟩] with q hq
  dsimp only [metricIteratedRicciNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g q.1).toRiemannianMetric⟩
  rw [covFormNormSq_def]
  have hGram := covFormInner_eq_sum_gramInv (g q.1) (1 + m) (hframe.toBasisAt hq.2)
    (iteratedRicci I M m q.2) (iteratedRicci I M m q.2)
  dsimp only at hGram
  rw [hGram]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hGeq : (Matrix.of fun i j ↦ (g q.1).inner q.2 (hframe.toBasisAt hq.2 i)
      (hframe.toBasisAt hq.2 j)) = G q := by
    ext i j; simp [G, IsLocalFrameOn.toBasisAt_coe]
  rw [hGeq]
  simp only [IsLocalFrameOn.toBasisAt_coe, metricIteratedRicci]

/-- Joint continuity of `metricIteratedRicciNormSq (g t) m x` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricIteratedRicciNormSq_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) (m : ℕ) :
    ContinuousOn (fun q : ℝ × M ↦ metricIteratedRicciNormSq (g q.1) m q.2)
      (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg
    (fun g₀ y ↦ metricIteratedRicciNormSq g₀ m y) fun _ {_} hU hg' ↦
    (contMDiffOn_metricIteratedRicciNormSq_family hU hg' m).continuousOn

end SmoothFamilies

end TauCeti.Manifold
