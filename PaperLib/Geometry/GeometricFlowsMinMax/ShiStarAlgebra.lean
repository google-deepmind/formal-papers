module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Iterated Covariant Derivatives and 3D Ricci Star-Algebra

This module develops the foundational spatial Riemannian tensor algebra for Hamilton's and Shi's
higher-order curvature derivative estimates in dimension 3:

1. **Linearity of `covFormDeriv` and `contMDiff_covForm`**:
   `contMDiff_covForm_add`, `contMDiff_covForm_const_smul`, `contMDiff_covForm_sub`,
   `covFormDeriv_add`, `covFormDeriv_const_smul`, `covFormDeriv_sub`, `evalCov_update_sum`.
2. **Iterated covariant derivatives**:
   `iteratedCovDeriv I M p m T : CovForm I M (p + m) x` and `iteratedRicci I M m`.
3. **Exact 3D Kulkarni–Nomizu identity** (`riemannTensorCLM_dim_three`): expresses the `(0, 4)`
   Riemann curvature tensor in terms of `Ric` and `g` on any 3-dimensional Riemannian manifold.
4. **Metric-independent quadratic Ricci star-algebra** `RicciStarExpr p m`: a concrete syntactic
   representation of weight-`m` quadratic tensor contractions built from `(∇^i Ric) ⊗ (∇^j Ric)`
   (`i + j = m`) via `covFormCast`, `permCov`, `metricProdCov`, `traceCov`, `+`, `c • ·`, and `0`.
   - `RicciStarExpr.deriv`: exact syntactic covariant derivative (`∇ (eval e) = eval e.deriv`).
   - `RicciStarExpr.const`: explicit metric-independent constant `C(e) ≥ 0` bounding
     `√(|eval e|²) ≤ C(e) ∑_{i=0}^m |∇^i Ric| · |∇^{m-i} Ric|`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiff_covForm_add (p : ℕ) {S T : Π x : M, CovForm I M p x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ S x + T x)) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have h := ((contMDiff_covForm_iff I M p).1 hS W hW).add ((contMDiff_covForm_iff I M p).1 hT W hW)
  exact h.congr fun y ↦ evalCov_add I M p (S y) (T y) _

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiff_covForm_const_smul (p : ℕ) (c : ℝ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ c • T x)) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have h := (contMDiff_const (c := c)).mul ((contMDiff_covForm_iff I M p).1 hT W hW)
  exact h.congr fun y ↦ evalCov_smul I M p c (T y) _

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiff_covForm_sub (p : ℕ) {S T : Π x : M, CovForm I M p x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ S x - T x)) := by
  have h := contMDiff_covForm_add I M p hS (contMDiff_covForm_const_smul I M p (-1 : ℝ) hT)
  refine h.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  change S x - T x = S x + (-1 : ℝ) • T x
  rw [neg_one_smul, sub_eq_add_neg]

theorem covFormDeriv_add (p : ℕ) {S T : Π x : M, CovForm I M p x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    covFormDeriv I M p (fun y ↦ S y + T y) x = covFormDeriv I M p S x + covFormDeriv I M p T x := by
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  choose W hW hWx using fun k : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w k.succ)
  have hW_eq : (fun k : Fin (p + 1) ↦ W k x) = Fin.tail w := funext hWx
  have hW_md : ∀ k, MDifferentiableAt I I.tangent (T% (W k)) x :=
    fun k ↦ (hW k x).mdifferentiableAt (by simp)
  have hS_md := ((contMDiff_covForm_iff I M p).1 hS W hW x).mdifferentiableAt (by simp)
  have hT_md := ((contMDiff_covForm_iff I M p).1 hT W hW x).mdifferentiableAt (by simp)
  have hadd_sec := contMDiff_covForm_add I M p hS hT
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    (T := fun y ↦ S y + T y) ((hadd_sec x).mdifferentiableAt (by simp)) hW_md (w 0)
  have h2 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    ((hS x).mdifferentiableAt (by simp)) hW_md (w 0)
  have h3 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    ((hT x).mdifferentiableAt (by simp)) hW_md (w 0)
  rw [evalCov_add, evalCov_succ, evalCov_succ, evalCov_succ, covFormDeriv_apply,
    covFormDeriv_apply, covFormDeriv_apply, covFormConn_def, ← hW_eq, h1, h2, h3]
  have hf_eq : (fun y ↦ evalCov I M p (S y + T y) (fun k ↦ W k y)) =
      (fun y ↦ evalCov I M p (S y) (fun k ↦ W k y)) +
        (fun y ↦ evalCov I M p (T y) (fun k ↦ W k y)) :=
    funext fun y ↦ evalCov_add I M p (S y) (T y) _
  rw [hf_eq, mvfderiv_add hS_md hT_md, add_apply]
  simp only [evalCov_add, Finset.sum_add_distrib]
  ring

theorem covFormDeriv_const_smul (p : ℕ) (c : ℝ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    covFormDeriv I M p (fun y ↦ c • T y) x = c • covFormDeriv I M p T x := by
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  choose W hW hWx using fun k : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w k.succ)
  have hW_eq : (fun k : Fin (p + 1) ↦ W k x) = Fin.tail w := funext hWx
  have hW_md : ∀ k, MDifferentiableAt I I.tangent (T% (W k)) x :=
    fun k ↦ (hW k x).mdifferentiableAt (by simp)
  have hsmul_sec := contMDiff_covForm_const_smul I M p c hT
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    (T := fun y ↦ c • T y) ((hsmul_sec x).mdifferentiableAt (by simp)) hW_md (w 0)
  have h2 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    ((hT x).mdifferentiableAt (by simp)) hW_md (w 0)
  rw [evalCov_smul, evalCov_succ, evalCov_succ, covFormDeriv_apply, covFormDeriv_apply,
    covFormConn_def, ← hW_eq, h1, h2]
  have hf_eq : (fun y ↦ evalCov I M p (c • T y) (fun k ↦ W k y)) =
      c • (fun y ↦ evalCov I M p (T y) (fun k ↦ W k y)) :=
    funext fun y ↦ evalCov_smul I M p c (T y) _
  rw [hf_eq, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  simp only [evalCov_smul, ← Finset.mul_sum]
  ring

theorem covFormDeriv_sub (p : ℕ) {S T : Π x : M, CovForm I M p x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    covFormDeriv I M p (fun y ↦ S y - T y) x = covFormDeriv I M p S x - covFormDeriv I M p T x := by
  have heq : (fun y ↦ S y - T y) = fun y ↦ S y + (-1 : ℝ) • T y := by
    funext y; rw [neg_one_smul, sub_eq_add_neg]
  rw [heq, covFormDeriv_add I M p hS (contMDiff_covForm_const_smul I M p (-1 : ℝ) hT) x,
    covFormDeriv_const_smul I M p (-1 : ℝ) hT x, neg_one_smul, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
theorem evalCov_update_sum {ι : Type*} (s : Finset ι) (p : ℕ) {x : M}
    (T : CovForm I M p x) (l : Fin (p + 1)) (v : Fin (p + 1) → TangentSpace I x)
    (u : ι → TangentSpace I x) :
    evalCov I M p T (Function.update v l (∑ j ∈ s, u j)) =
      ∑ j ∈ s, evalCov I M p T (Function.update v l (u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa using evalCov_update_smul I M p T l v (0 : ℝ) (0 : TangentSpace I x)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalCov_update_add, ih]

end Helpers

section IteratedCovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- The `m`-th iterated covariant derivative `∇^m T` of a `(0, p + 1)`-tensor field `T`, taking
values in `CovForm I M (p + m)`. -/
def iteratedCovDeriv (p : ℕ) : (m : ℕ) → (Π x : M, CovForm I M p x) →
    (Π x : M, CovForm I M (p + m) x)
  | 0, T => T
  | m + 1, T => covFormDeriv I M (p + m) (iteratedCovDeriv p m T)

omit [T2Space M] in
@[simp] theorem iteratedCovDeriv_zero (p : ℕ) (T : Π x : M, CovForm I M p x) :
    iteratedCovDeriv I M p 0 T = T := by
  rw [iteratedCovDeriv]

omit [T2Space M] in
@[simp] theorem iteratedCovDeriv_succ (p m : ℕ) (T : Π x : M, CovForm I M p x) :
    iteratedCovDeriv I M p (m + 1) T =
      covFormDeriv I M (p + m) (iteratedCovDeriv I M p m T) := by
  rw [iteratedCovDeriv]

/-- Smoothness of `iteratedCovDeriv I M p m T` for a smooth `(0, p + 1)`-tensor `T`. -/
theorem contMDiff_iteratedCovDeriv (p : ℕ) :
    ∀ (m : ℕ) {T : Π x : M, CovForm I M p x},
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T) →
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + m))) ∞
        (covFormSection I M (p + m) (iteratedCovDeriv I M p m T))
  | 0, _, hT => hT
  | m + 1, _, hT => contMDiff_covFormDeriv I M (p + m) (contMDiff_iteratedCovDeriv p m hT)

/-- Shorthand for the `m`-th iterated covariant derivative `∇^m Ric` (`CovForm I M (1 + m)`). -/
abbrev iteratedRicci (m : ℕ) : Π x : M, CovForm I M (1 + m) x :=
  iteratedCovDeriv I M 1 m (ricciTensorCLM I M)

theorem iteratedRicci_zero : iteratedRicci I M 0 = ricciTensorCLM I M :=
  iteratedCovDeriv_zero I M 1 (ricciTensorCLM I M)

theorem iteratedRicci_succ (m : ℕ) :
    iteratedRicci I M (m + 1) = covFormDeriv I M (1 + m) (iteratedRicci I M m) :=
  iteratedCovDeriv_succ I M 1 m (ricciTensorCLM I M)

/-- Smoothness of `∇^m Ric` on a smooth Riemannian manifold. -/
theorem contMDiff_iteratedRicci (m : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (1 + m))) ∞
      (covFormSection I M (1 + m) (iteratedRicci I M m)) :=
  contMDiff_iteratedCovDeriv I M 1 m (contMDiff_ricciTensorCLM I M)

/-- Algebraic Kulkarni–Nomizu identity in dimension 3:
`Rm(a, c, d, e) = Ric(a, e) ⟪c, d⟫ - Ric(a, d) ⟪c, e⟫ + Ric(c, d) ⟪a, e⟫ - Ric(c, e) ⟪a, d⟫`
`  - (Scal / 2) (⟪a, e⟫ ⟪c, d⟫ - ⟪a, d⟫ ⟪c, e⟫)`. -/
theorem riemannTensorCLM_dim_three (hdim : finrank ℝ E = 3) (x : M)
    (a c d e : TangentSpace I x) :
    riemannTensorCLM I M x a c d e =
      ricciTensorCLM I M x a e * ⟪c, d⟫ - ricciTensorCLM I M x a d * ⟪c, e⟫ +
        ricciTensorCLM I M x c d * ⟪a, e⟫ - ricciTensorCLM I M x c e * ⟪a, d⟫ -
        ((leviCivitaConnection I M).scalarCurvature x / 2) *
          (⟪a, e⟫ * ⟪c, d⟫ - ⟪a, d⟫ * ⟪c, e⟫) := by
  have hdim_tx : finrank ℝ (TangentSpace I x) = 3 := hdim
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim_tx)
  let R (i j k l : Fin 3) : ℝ :=
    ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫
  have hRic_val (i j : Fin 3) :
      (leviCivitaConnection I M).ricciTensor x (b i) (b j) = ∑ k : Fin 3, R k i j k := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b (b i) (b j)]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  have hScal_eq : (leviCivitaConnection I M).scalarCurvature x =
      ∑ i : Fin 3, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b
  have hantisym12 (i j k l : Fin 3) : R i j k l = -R j i k l := by
    change ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫ = _
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (b i) (b j), LinearMap.neg_apply,
      inner_neg_left]
  have hantisym34 (i j k l : Fin 3) : R i j k l = -R i j l k := by
    change ⟪(leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b k), b l⟫ = _
    rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg
      x (b i) (b j) (b k) (b l), real_inner_comm _ (b k)]
  have hpair (i j k l : Fin 3) : R i j k l = R k l i j :=
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I) x (b i) (b j) (b k) (b l)
  have hzero12 (i k l : Fin 3) : R i i k l = 0 := by have := hantisym12 i i k l; linarith
  have hzero34 (i j k : Fin 3) : R i j k k = 0 := by have := hantisym34 i j k k; linarith
  have hbasis (i j k l : Fin 3) :
      R i j k l =
        (leviCivitaConnection I M).ricciTensor x (b i) (b l) * ⟪b j, b k⟫ -
          (leviCivitaConnection I M).ricciTensor x (b i) (b k) * ⟪b j, b l⟫ +
          (leviCivitaConnection I M).ricciTensor x (b j) (b k) * ⟪b i, b l⟫ -
          (leviCivitaConnection I M).ricciTensor x (b j) (b l) * ⟪b i, b k⟫ -
          ((leviCivitaConnection I M).scalarCurvature x / 2) *
            (⟪b i, b l⟫ * ⟪b j, b k⟫ - ⟪b i, b k⟫ * ⟪b j, b l⟫) := by
    rw [hScal_eq]
    simp_rw [hRic_val, orthonormal_iff_ite.mp b.orthonormal]
    simp only [Fin.sum_univ_three, hzero12]
    have h1001 : R 1 0 0 1 = -R 0 1 0 1 := hantisym12 1 0 0 1
    have h0110 : R 0 1 1 0 = -R 0 1 0 1 := hantisym34 0 1 1 0
    have h1010 : R 1 0 1 0 = R 0 1 0 1 := by rw [hantisym12 1 0 1 0, h0110, neg_neg]
    have h2002 : R 2 0 0 2 = -R 0 2 0 2 := hantisym12 2 0 0 2
    have h0220 : R 0 2 2 0 = -R 0 2 0 2 := hantisym34 0 2 2 0
    have h2020 : R 2 0 2 0 = R 0 2 0 2 := by rw [hantisym12 2 0 2 0, h0220, neg_neg]
    have h2112 : R 2 1 1 2 = -R 1 2 1 2 := hantisym12 2 1 1 2
    have h1221 : R 1 2 2 1 = -R 1 2 1 2 := hantisym34 1 2 2 1
    have h2121 : R 2 1 2 1 = R 1 2 1 2 := by rw [hantisym12 2 1 2 1, h1221, neg_neg]
    have h1002 : R 1 0 0 2 = -R 0 1 0 2 := hantisym12 1 0 0 2
    have h0120 : R 0 1 2 0 = -R 0 1 0 2 := hantisym34 0 1 2 0
    have h1020 : R 1 0 2 0 = R 0 1 0 2 := by rw [hantisym12 1 0 2 0, h0120, neg_neg]
    have h0201 : R 0 2 0 1 = R 0 1 0 2 := hpair 0 2 0 1
    have h2001 : R 2 0 0 1 = -R 0 1 0 2 := by rw [hantisym12 2 0 0 1, h0201]
    have h0210 : R 0 2 1 0 = -R 0 1 0 2 := by rw [hantisym34 0 2 1 0, h0201]
    have h2010 : R 2 0 1 0 = R 0 1 0 2 := by rw [hantisym12 2 0 1 0, h0210, neg_neg]
    have h1012 : R 1 0 1 2 = -R 0 1 1 2 := hantisym12 1 0 1 2
    have h0121 : R 0 1 2 1 = -R 0 1 1 2 := hantisym34 0 1 2 1
    have h1021 : R 1 0 2 1 = R 0 1 1 2 := by rw [hantisym12 1 0 2 1, h0121, neg_neg]
    have h1201 : R 1 2 0 1 = R 0 1 1 2 := hpair 1 2 0 1
    have h2101 : R 2 1 0 1 = -R 0 1 1 2 := by rw [hantisym12 2 1 0 1, h1201]
    have h1210 : R 1 2 1 0 = -R 0 1 1 2 := by rw [hantisym34 1 2 1 0, h1201]
    have h2110 : R 2 1 1 0 = R 0 1 1 2 := by rw [hantisym12 2 1 1 0, h1210, neg_neg]
    have h2012 : R 2 0 1 2 = -R 0 2 1 2 := hantisym12 2 0 1 2
    have h0221 : R 0 2 2 1 = -R 0 2 1 2 := hantisym34 0 2 2 1
    have h2021 : R 2 0 2 1 = R 0 2 1 2 := by rw [hantisym12 2 0 2 1, h0221, neg_neg]
    have h1202 : R 1 2 0 2 = R 0 2 1 2 := hpair 1 2 0 2
    have h2102 : R 2 1 0 2 = -R 0 2 1 2 := by rw [hantisym12 2 1 0 2, h1202]
    have h1220 : R 1 2 2 0 = -R 0 2 1 2 := by rw [hantisym34 1 2 2 0, h1202]
    have h2120 : R 2 1 2 0 = R 0 2 1 2 := by rw [hantisym12 2 1 2 0, h1220, neg_neg]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [hzero12, hzero34, h1001, h0110, h1010, h2002, h0220, h2020, h2112, h1221, h2121,
        h1002, h0120, h1020, h0201, h2001, h0210, h2010,
        h1012, h0121, h1021, h1201, h2101, h1210, h2110,
        h2012, h0221, h2021, h1202, h2102, h1220, h2120] <;> ring
  have hexp_rm : riemannTensorCLM I M x a c d e =
      ∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
        ⟪b i, a⟫ * ⟪b j, c⟫ * ⟪b k, d⟫ * ⟪b l, e⟫ * R i j k l := by
    conv_lhs => rw [← b.sum_repr' a, ← b.sum_repr' c, ← b.sum_repr' d, ← b.sum_repr' e]
    rw [riemannTensorCLM_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner,
      real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪b l, e⟫ * (⟪b k, d⟫ * (⟪b j, c⟫ * (⟪b i, a⟫ * R i j k l))) = _
    ring
  have hexp_ric (u v : TangentSpace I x) :
      ricciTensorCLM I M x u v =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ⟪b i, u⟫ * ⟪b j, v⟫ * (leviCivitaConnection I M).ricciTensor x (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
    rw [ricciTensorCLM_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp_inn (u v : TangentSpace I x) :
      ⟪u, v⟫ = ∑ i : Fin 3, ∑ j : Fin 3, ⟪b i, u⟫ * ⟪b j, v⟫ * ⟪b i, b j⟫ := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp_rm]
  simp_rw [hbasis]
  rw [hexp_ric a e, hexp_ric a d, hexp_ric c d, hexp_ric c e,
    hexp_inn c d, hexp_inn c e, hexp_inn a e, hexp_inn a d]
  simp only [Fin.sum_univ_three]
  ring

end IteratedCovDeriv

section RicciStarAlgebra

/-- Concrete syntactic representation of weight-`m` quadratic Ricci star-expressions taking values
in `CovForm I M p`. All constants and derivatives are independent of the manifold and metric. -/
inductive RicciStarExpr : ℕ → ℕ → Type
  | zero (p m : ℕ) : RicciStarExpr p m
  | base (i j : ℕ) : RicciStarExpr ((1 + i) + (1 + j) + 1) (i + j)
  | cast {p q m : ℕ} (h : p = q) (e : RicciStarExpr p m) : RicciStarExpr q m
  | perm {p m : ℕ} (σ : Equiv.Perm (Fin (p + 1))) (e : RicciStarExpr p m) : RicciStarExpr p m
  | metricProd {p m : ℕ} (e : RicciStarExpr p m) : RicciStarExpr (p + 2) m
  | trace {p m : ℕ} (e : RicciStarExpr (p + 2) m) : RicciStarExpr p m
  | add {p m : ℕ} (e₁ e₂ : RicciStarExpr p m) : RicciStarExpr p m
  | smul {p m : ℕ} (c : ℝ) (e : RicciStarExpr p m) : RicciStarExpr p m

/-- Weight cast on `RicciStarExpr`. -/
def RicciStarExpr.castWeight {p m m' : ℕ} (h : m = m') (e : RicciStarExpr p m) :
    RicciStarExpr p m' := h ▸ e

/-- Finite sum of `RicciStarExpr`s indexed by `Fin n`. -/
def RicciStarExpr.sumFin {p m : ℕ} : (n : ℕ) → (Fin n → RicciStarExpr p m) → RicciStarExpr p m
  | 0, _ => .zero p m
  | n + 1, f => .add (f 0) (sumFin n (fun i ↦ f i.succ))

/-- Syntactic covariant derivative `∇ : RicciStarExpr p m → RicciStarExpr (p + 1) (m + 1)`. -/
def RicciStarExpr.deriv : {p m : ℕ} → RicciStarExpr p m → RicciStarExpr (p + 1) (m + 1)
  | p, m, .zero _ _ => .zero (p + 1) (m + 1)
  | _, _, .base i j =>
      .add
        (.cast (by omega) (.castWeight (by omega) (.base (i + 1) j)))
        (.perm (prodDerivRightPerm (1 + i) (1 + j)).symm
          (.cast (by omega) (.castWeight (by omega) (.base i (j + 1)))))
  | _, _, .cast h e => .cast (congrArg (· + 1) h) e.deriv
  | _, _, .perm σ e => .perm (liftPermZero σ) e.deriv
  | _, _, .metricProd (p := p) e => .perm (cycleThreePerm p).symm (.metricProd e.deriv)
  | p, _, .trace e => .trace (.perm (cycleThreePerm p) e.deriv)
  | _, _, .add e₁ e₂ => .add e₁.deriv e₂.deriv
  | _, _, .smul c e => .smul c e.deriv

/-- Metric-independent bound constant `C(e) ≥ 0` on any 3-dimensional Riemannian manifold. -/
def RicciStarExpr.const : {p m : ℕ} → RicciStarExpr p m → ℝ
  | _, _, .zero _ _ => 0
  | _, _, .base _ _ => 1
  | _, _, .cast _ e => e.const
  | _, _, .perm _ e => e.const
  | _, _, .metricProd e => 2 * e.const
  | _, _, .trace e => 2 * e.const
  | _, _, .add e₁ e₂ => e₁.const + e₂.const
  | _, _, .smul c e => |c| * e.const

theorem RicciStarExpr.const_nonneg : ∀ {p m : ℕ} (e : RicciStarExpr p m), 0 ≤ e.const
  | _, _, .zero _ _ => le_rfl
  | _, _, .base _ _ => zero_le_one
  | _, _, .cast _ e => e.const_nonneg
  | _, _, .perm _ e => e.const_nonneg
  | _, _, .metricProd e => by dsimp [const]; linarith [e.const_nonneg]
  | _, _, .trace e => by dsimp [const]; linarith [e.const_nonneg]
  | _, _, .add e₁ e₂ => add_nonneg e₁.const_nonneg e₂.const_nonneg
  | _, _, .smul c e => mul_nonneg (abs_nonneg c) e.const_nonneg

section Eval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- Evaluate a syntactic `RicciStarExpr p m` into a tensor field `Π x : M, CovForm I M p x`. -/
def evalRicciStar : {p m : ℕ} → RicciStarExpr p m → Π x : M, CovForm I M p x
  | _, _, .zero _ _ => fun _ ↦ 0
  | _, _, .base i j => fun x ↦
      prodCov I M (1 + i) (1 + j) (iteratedRicci I M i x) (iteratedRicci I M j x)
  | _, _, .cast h e => fun x ↦ covFormCast I M h (evalRicciStar e x)
  | p, _, .perm σ e => fun x ↦ permCov I M p σ (evalRicciStar e x)
  | _, _, .metricProd (p := p) e => fun x ↦ metricProdCov I M p (evalRicciStar e x)
  | p, _, .trace e => fun x ↦ traceCov I M p (evalRicciStar e x)
  | _, _, .add e₁ e₂ => fun x ↦ evalRicciStar e₁ x + evalRicciStar e₂ x
  | _, _, .smul c e => fun x ↦ c • evalRicciStar e x

@[simp] theorem evalRicciStar_zero (p m : ℕ) (x : M) :
    evalRicciStar I M (.zero p m) x = 0 := by rw [evalRicciStar]

@[simp] theorem evalRicciStar_base (i j : ℕ) (x : M) :
    evalRicciStar I M (.base i j) x =
      prodCov I M (1 + i) (1 + j) (iteratedRicci I M i x) (iteratedRicci I M j x) := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_cast {p q m : ℕ} (h : p = q) (e : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (.cast h e) x = covFormCast I M h (evalRicciStar I M e x) := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_perm {p m : ℕ} (σ : Equiv.Perm (Fin (p + 1)))
    (e : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (.perm σ e) x = permCov I M p σ (evalRicciStar I M e x) := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_metricProd {p m : ℕ} (e : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (.metricProd e) x = metricProdCov I M p (evalRicciStar I M e x) := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_trace {p m : ℕ} (e : RicciStarExpr (p + 2) m) (x : M) :
    evalRicciStar I M (.trace e) x = traceCov I M p (evalRicciStar I M e x) := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_add {p m : ℕ} (e₁ e₂ : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (.add e₁ e₂) x = evalRicciStar I M e₁ x + evalRicciStar I M e₂ x := by
  rw [evalRicciStar]

@[simp] theorem evalRicciStar_smul {p m : ℕ} (c : ℝ) (e : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (.smul c e) x = c • evalRicciStar I M e x := by
  rw [evalRicciStar]

theorem evalRicciStar_castWeight {p m m' : ℕ} (h : m = m') (e : RicciStarExpr p m) (x : M) :
    evalRicciStar I M (e.castWeight h) x = evalRicciStar I M e x := by
  subst h; rfl

theorem evalRicciStar_sumFin {p m : ℕ} :
    ∀ (n : ℕ) (f : Fin n → RicciStarExpr p m) (x : M),
      evalRicciStar I M (RicciStarExpr.sumFin n f) x = ∑ i : Fin n, evalRicciStar I M (f i) x
  | 0, _, _ => by unfold RicciStarExpr.sumFin evalRicciStar; simp
  | n + 1, f, x => by
      rw [Fin.sum_univ_succ, ← evalRicciStar_sumFin n (fun i ↦ f i.succ) x]
      rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem covFormCast_rfl (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormCast I M rfl T = T :=
  covForm_ext I M p fun w ↦ by rw [evalCov_covFormCast]; rfl

/-- Smoothness of `evalRicciStar I M e` for every `e : RicciStarExpr p m`. -/
theorem contMDiff_evalRicciStar :
    ∀ {p m : ℕ} (e : RicciStarExpr p m),
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
        (covFormSection I M p (evalRicciStar I M e))
  | p, _, .zero _ _ => by
      have h0 := contMDiff_covForm_finset_sum I M (∅ : Finset (Fin 0)) p
        (T := fun _ _ ↦ 0) (fun i hi ↦ (Finset.notMem_empty i hi).elim)
      simpa [evalRicciStar] using h0
  | _, _, .base i j => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E _)) ∞ (covFormSection I M _ fun x ↦ _)
      exact contMDiff_prodCov I M (1 + i) (1 + j) (contMDiff_iteratedRicci I M i)
        (contMDiff_iteratedRicci I M j)
  | _, _, .cast h e => by
      subst h
      have he := contMDiff_evalRicciStar e
      refine he.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
      exact covFormCast_rfl I M _ (evalRicciStar I M e x)
  | p, _, .perm σ e => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p fun x ↦ _)
      exact contMDiff_permCov I M p σ (contMDiff_evalRicciStar e)
  | _, _, .metricProd (p := p) e => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞
        (covFormSection I M (p + 2) fun x ↦ _)
      exact contMDiff_metricProdCov I M p (contMDiff_evalRicciStar e)
  | p, _, .trace e => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p fun x ↦ _)
      exact contMDiff_traceCov I M p (contMDiff_evalRicciStar e)
  | p, _, .add e₁ e₂ => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p fun x ↦ _)
      exact contMDiff_covForm_add I M p (contMDiff_evalRicciStar e₁) (contMDiff_evalRicciStar e₂)
  | p, _, .smul c e => by
      change ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p fun x ↦ _)
      exact contMDiff_covForm_const_smul I M p c (contMDiff_evalRicciStar e)

private theorem covFormDeriv_zero (p : ℕ) (x : M) :
    covFormDeriv I M p (fun _ : M ↦ (0 : CovForm I M p _)) x = 0 := by
  have h0 : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun _ : M ↦ (0 : CovForm I M p _))) :=
    contMDiff_evalRicciStar I M (.zero p 0)
  have h := covFormDeriv_const_smul I M p (0 : ℝ) h0 x
  simpa using h

/-- **Exact syntactic covariant derivative**: `∇ (eval e) = eval e.deriv`. -/
theorem covFormDeriv_evalRicciStar :
    ∀ {p m : ℕ} (e : RicciStarExpr p m) (x : M),
      covFormDeriv I M p (evalRicciStar I M e) x = evalRicciStar I M e.deriv x
  | p, _, .zero _ _ => fun x ↦ by
      change covFormDeriv I M p (fun _ : M ↦ (0 : CovForm I M p _)) x = 0
      exact covFormDeriv_zero I M p x
  | _, _, .base i j => fun x ↦ by
      have h := covFormDeriv_prodCov I M (1 + i) (1 + j)
        (contMDiff_iteratedRicci I M i) (contMDiff_iteratedRicci I M j) x
      refine covForm_ext I M _ fun w ↦ ?_
      change evalCov I M _ (covFormDeriv I M _ (fun y ↦ prodCov I M (1 + i) (1 + j)
        (iteratedRicci I M i y) (iteratedRicci I M j y)) x) w = _
      rw [h, evalCov_add, evalCov_covFormCast, evalCov_permCov]
      dsimp only [RicciStarExpr.deriv, evalRicciStar]
      rw [evalCov_add, evalCov_covFormCast, evalCov_permCov, evalCov_covFormCast,
        evalRicciStar_castWeight, evalRicciStar_castWeight]
      dsimp only [evalRicciStar]
      change _ + evalCov I M (1 + i + (1 + j + 1) + 1)
        (prodCov I M (1 + i) (1 + j + 1) (iteratedRicci I M i x)
          (covFormDeriv I M (1 + j) (iteratedRicci I M j) x)) _ = _
      rw [evalCov_prodCov I M (1 + i + 1) (1 + j), evalCov_prodCov I M (1 + i) (1 + j + 1),
        evalCov_prodCov I M (1 + (i + 1)) (1 + j), evalCov_prodCov I M (1 + i) (1 + (j + 1))]
      simp only [iteratedRicci, iteratedCovDeriv_succ]
      rfl
  | _, _, .cast h e => fun x ↦ by
      subst h
      have heq : evalRicciStar I M (.cast rfl e) = evalRicciStar I M e :=
        funext fun y ↦ covFormCast_rfl I M _ (evalRicciStar I M e y)
      rw [heq, covFormDeriv_evalRicciStar e x]
      exact (covFormCast_rfl I M _ (evalRicciStar I M e.deriv x)).symm
  | p, _, .perm σ e => fun x ↦ by
      change covFormDeriv I M p (fun y ↦ permCov I M p σ (evalRicciStar I M e y)) x =
        permCov I M (p + 1) (liftPermZero σ) (evalRicciStar I M e.deriv x)
      rw [covFormDeriv_permCov I M p σ (contMDiff_evalRicciStar I M e) x,
        covFormDeriv_evalRicciStar e x]
  | _, _, .metricProd (p := p) e => fun x ↦ by
      change covFormDeriv I M (p + 2) (fun y ↦ metricProdCov I M p (evalRicciStar I M e y)) x =
        permCov I M (p + 3) (cycleThreePerm p).symm (metricProdCov I M (p + 1)
          (evalRicciStar I M e.deriv x))
      rw [covFormDeriv_metricProdCov I M p (contMDiff_evalRicciStar I M e) x,
        covFormDeriv_evalRicciStar e x]
  | p, _, .trace e => fun x ↦ by
      change covFormDeriv I M p (fun y ↦ traceCov I M p (evalRicciStar I M e y)) x =
        traceCov I M (p + 1) (permCov I M (p + 3) (cycleThreePerm p)
          (evalRicciStar I M e.deriv x))
      rw [covFormDeriv_traceCov I M p (contMDiff_evalRicciStar I M e) x,
        covFormDeriv_evalRicciStar e x]
  | p, _, .add e₁ e₂ => fun x ↦ by
      change covFormDeriv I M p (fun y ↦ evalRicciStar I M e₁ y + evalRicciStar I M e₂ y) x =
        evalRicciStar I M e₁.deriv x + evalRicciStar I M e₂.deriv x
      rw [covFormDeriv_add I M p (contMDiff_evalRicciStar I M e₁)
          (contMDiff_evalRicciStar I M e₂) x,
        covFormDeriv_evalRicciStar e₁ x, covFormDeriv_evalRicciStar e₂ x]
  | p, _, .smul c e => fun x ↦ by
      change covFormDeriv I M p (fun y ↦ c • evalRicciStar I M e y) x =
        c • evalRicciStar I M e.deriv x
      rw [covFormDeriv_const_smul I M p c (contMDiff_evalRicciStar I M e) x,
        covFormDeriv_evalRicciStar e x]

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] in
theorem sqrt_covFormNormSq_add_le (p : ℕ) {x : M} (S T : CovForm I M p x) :
    Real.sqrt (covFormNormSq I M p (S + T)) ≤
      Real.sqrt (covFormNormSq I M p S) + Real.sqrt (covFormNormSq I M p T) := by
  have hS := covFormNormSq_nonneg I M p S
  have hT := covFormNormSq_nonneg I M p T
  have hCS : covFormInner I M p S T ≤
      Real.sqrt (covFormNormSq I M p S) * Real.sqrt (covFormNormSq I M p T) := by
    simpa only [covFormNorm_def] using (le_abs_self _).trans (abs_covFormInner_le I M p S T)
  have hexp : covFormNormSq I M p (S + T) =
      covFormNormSq I M p S + 2 * covFormInner I M p S T + covFormNormSq I M p T := by
    rw [covFormNormSq_def, covFormInner_add_left, covFormInner_add_right, covFormInner_add_right,
      covFormInner_comm I M p T S, ← covFormNormSq_def, ← covFormNormSq_def]
    ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt hS, Real.sq_sqrt hT]; nlinarith

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] in
theorem sqrt_covFormNormSq_smul (p : ℕ) {x : M} (c : ℝ) (T : CovForm I M p x) :
    Real.sqrt (covFormNormSq I M p (c • T)) = |c| * Real.sqrt (covFormNormSq I M p T) := by
  rw [covFormNormSq_def, covFormInner_smul_left, covFormInner_smul_right, ← covFormNormSq_def,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Uniform 3D metric-independent norm bound for `RicciStarExpr`**:
`√(|eval e|²) ≤ e.const * ∑_{i=0}^m √(|∇^i Ric|²) * √(|∇^{m-i} Ric|²)`. -/
theorem sqrt_covFormNormSq_evalRicciStar_le (hdim : finrank ℝ E = 3) :
    ∀ {p m : ℕ} (e : RicciStarExpr p m) (x : M),
      Real.sqrt (covFormNormSq I M p (evalRicciStar I M e x)) ≤
        e.const * ∑ i : Fin (m + 1),
          Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x))
  | p, _, .zero _ _ => fun _ ↦ by
      simp [evalRicciStar, RicciStarExpr.const, covFormNormSq_def]
  | _, _, .base i j => fun x ↦ by
      simp only [evalRicciStar, RicciStarExpr.const, one_mul]
      rw [covFormNormSq_prodCov, Real.sqrt_mul (covFormNormSq_nonneg I M (1 + i) _)]
      let i0 : Fin (i + j + 1) := ⟨i, by omega⟩
      have hterm :
          Real.sqrt (covFormNormSq I M (1 + i) (iteratedRicci I M i x)) *
            Real.sqrt (covFormNormSq I M (1 + j) (iteratedRicci I M j x)) =
          Real.sqrt (covFormNormSq I M (1 + i0.val) (iteratedRicci I M i0.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (i + j - i0.val))
              (iteratedRicci I M (i + j - i0.val) x)) := by
        have hsub : i + j - i0.val = j := Nat.add_sub_cancel_left i j
        have hi0 : i0.val = i := rfl
        generalize i + j - i0.val = j' at hsub ⊢
        subst hsub; rw [hi0]
      rw [hterm]
      exact Finset.single_le_sum (f := fun k : Fin (i + j + 1) ↦
          Real.sqrt (covFormNormSq I M (1 + k.val) (iteratedRicci I M k.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (i + j - k.val))
              (iteratedRicci I M (i + j - k.val) x)))
        (fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i0)
  | _, _, .cast h e => fun x ↦ by
      subst h
      change Real.sqrt (covFormNormSq I M _ (covFormCast I M rfl (evalRicciStar I M e x))) ≤ _
      rw [covFormCast_rfl]
      exact sqrt_covFormNormSq_evalRicciStar_le hdim e x
  | p, _, .perm σ e => fun x ↦ by
      change Real.sqrt (covFormNormSq I M p (permCov I M p σ (evalRicciStar I M e x))) ≤ _
      rw [covFormNormSq_permCov]
      exact sqrt_covFormNormSq_evalRicciStar_le hdim e x
  | _, _, .metricProd (p := p) e => fun x ↦ by
      simp only [evalRicciStar, RicciStarExpr.const]
      rw [covFormNormSq_metricProdCov, hdim, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (3 : ℕ))]
      have hsq3 : Real.sqrt (3 : ℕ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      calc Real.sqrt (3 : ℕ) * Real.sqrt (covFormNormSq I M p (evalRicciStar I M e x))
          ≤ 2 * Real.sqrt (covFormNormSq I M p (evalRicciStar I M e x)) :=
            mul_le_mul_of_nonneg_right hsq3 (Real.sqrt_nonneg _)
        _ ≤ 2 * (e.const * _) :=
            mul_le_mul_of_nonneg_left (sqrt_covFormNormSq_evalRicciStar_le hdim e x) (by norm_num)
        _ = 2 * e.const * _ := (mul_assoc _ _ _).symm
  | p, _, .trace e => fun x ↦ by
      simp only [evalRicciStar, RicciStarExpr.const]
      have htr := covFormNormSq_traceCov_le I M p (evalRicciStar I M e x)
      rw [hdim] at htr
      have hsq : Real.sqrt (covFormNormSq I M p (traceCov I M p (evalRicciStar I M e x))) ≤
          Real.sqrt (3 : ℕ) * Real.sqrt (covFormNormSq I M (p + 2) (evalRicciStar I M e x)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (3 : ℕ))]
        exact Real.sqrt_le_sqrt htr
      have hsq3 : Real.sqrt (3 : ℕ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      calc Real.sqrt (covFormNormSq I M p (traceCov I M p (evalRicciStar I M e x)))
          ≤ Real.sqrt (3 : ℕ) * Real.sqrt (covFormNormSq I M (p + 2) (evalRicciStar I M e x)) := hsq
        _ ≤ 2 * Real.sqrt (covFormNormSq I M (p + 2) (evalRicciStar I M e x)) :=
            mul_le_mul_of_nonneg_right hsq3 (Real.sqrt_nonneg _)
        _ ≤ 2 * (e.const * _) :=
            mul_le_mul_of_nonneg_left (sqrt_covFormNormSq_evalRicciStar_le hdim e x) (by norm_num)
        _ = 2 * e.const * _ := (mul_assoc _ _ _).symm
  | p, _, .add e₁ e₂ => fun x ↦ by
      simp only [evalRicciStar, RicciStarExpr.const]
      calc Real.sqrt (covFormNormSq I M p (evalRicciStar I M e₁ x + evalRicciStar I M e₂ x))
          ≤ Real.sqrt (covFormNormSq I M p (evalRicciStar I M e₁ x)) +
              Real.sqrt (covFormNormSq I M p (evalRicciStar I M e₂ x)) :=
            sqrt_covFormNormSq_add_le I M p _ _
        _ ≤ e₁.const * _ + e₂.const * _ :=
            add_le_add (sqrt_covFormNormSq_evalRicciStar_le hdim e₁ x)
              (sqrt_covFormNormSq_evalRicciStar_le hdim e₂ x)
        _ = (e₁.const + e₂.const) * _ := (add_mul _ _ _).symm
  | p, _, .smul c e => fun x ↦ by
      simp only [evalRicciStar, RicciStarExpr.const]
      rw [sqrt_covFormNormSq_smul]
      calc |c| * Real.sqrt (covFormNormSq I M p (evalRicciStar I M e x))
          ≤ |c| * (e.const * _) :=
            mul_le_mul_of_nonneg_left (sqrt_covFormNormSq_evalRicciStar_le hdim e x) (abs_nonneg c)
        _ = |c| * e.const * _ := (mul_assoc _ _ _).symm

end Eval

end RicciStarAlgebra

end TauCeti.Manifold
