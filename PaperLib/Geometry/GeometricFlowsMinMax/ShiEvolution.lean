module

public import PaperLib.Geometry.GeometricFlowsMinMax.ShiFamilies

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Higher-Derivative Ricci Flow Evolution and Hamilton–Shi Parabolic Inequalities

Building on `ShiFamilies` and `ShiStarIdentities`, this module proves for every `m : ℕ` along any
smooth 3-dimensional Ricci flow `∂_t g = -2 Ric`:

1. `hasDerivAt_metricCovFormDeriv_family`: time-space Schwarz commutation
   `∂_t (∇^{g(r)} T_r) = ∇^{g(t)} (∂_t T) - ∑_l T_t(..., δΓ(u, v_l), ...)`.
2. `IsSmoothRicciFlowOn.hasDerivAt_metricIteratedRicci_dim_three`: exact tensor evolution
   `∂_t (∇^m Ric) = Δ (∇^m Ric) + evalRicciStar (ricciEvolExpr m)`.
3. `IsSmoothRicciFlowOn.hasDerivAt_metricIteratedRicciNormSq_le_dim_three`: Hamilton–Shi
   parabolic differential inequality for `|∇^m Ric|²`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section TimeEvolution

omit [T2Space M] [IsManifold I ∞ M] in
private theorem hasDerivAt_evalCov_update
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : ℕ) {x : M} {T : ℝ → CovForm I M p x} {T' : CovForm I M p x}
    {t : ℝ}
    (hT : ∀ w : Fin (p + 1) → TangentSpace I x,
      HasDerivAt (fun r ↦ evalCov I M p (T r) w) (evalCov I M p T' w) t)
    (v : Fin (p + 1) → TangentSpace I x) (l : Fin (p + 1))
    {W : ℝ → TangentSpace I x} {W' : TangentSpace I x} (hW : HasDerivAt W W' t) :
    HasDerivAt (fun r ↦ evalCov I M p (T r) (Function.update v l (W r)))
      (evalCov I M p T' (Function.update v l (W t)) +
        evalCov I M p (T t) (Function.update v l W')) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hexp (r : ℝ) :
      evalCov I M p (T r) (Function.update v l (W r)) =
        ∑ k, inner ℝ (W r) (b k) * evalCov I M p (T r) (Function.update v l (b k)) := by
    conv_lhs => rw [← b.sum_repr' (W r)]
    rw [evalCov_update_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [evalCov_update_smul, real_inner_comm]
  have hsum :
      HasDerivAt
        (fun r ↦ ∑ k, inner ℝ (W r) (b k) * evalCov I M p (T r) (Function.update v l (b k)))
        (∑ k, (inner ℝ W' (b k) * evalCov I M p (T t) (Function.update v l (b k)) +
          inner ℝ (W t) (b k) * evalCov I M p T' (Function.update v l (b k)))) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hinner : HasDerivAt (fun r ↦ inner ℝ (W r) (b k)) (inner ℝ W' (b k)) t := by
      have hL := (innerSL ℝ (b k)).hasFDerivAt.comp_hasDerivAt t hW
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hL
    exact hinner.mul (hT (Function.update v l (b k)))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall hexp)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k, inner ℝ W' (b k) * evalCov I M p (T t) (Function.update v l (b k)) =
      evalCov I M p (T t) (Function.update v l W') := by
    conv_rhs => rw [← b.sum_repr' W']
    rw [evalCov_update_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [evalCov_update_smul, real_inner_comm]
  have h2 : ∑ k, inner ℝ (W t) (b k) * evalCov I M p T' (Function.update v l (b k)) =
      evalCov I M p T' (Function.update v l (W t)) := by
    conv_rhs => rw [← b.sum_repr' (W t)]
    rw [evalCov_update_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [evalCov_update_smul, real_inner_comm]
  rw [h1, h2, add_comm]

/-- **Time-space Schwarz commutation for covariant derivatives along a varying metric**:
if `∂_t g = h` and `∂_t T = T'` at `t`, then
`∂_t (∇^{g(r)} T_r) = ∇^{g(t)} T' - ∑_l T_t(..., δΓ(u, v_l), ...)`. -/
theorem hasDerivAt_metricCovFormDeriv_family
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {p : ℕ} {T : ℝ → Π y : M, CovForm I M p y}
    (hT_slice : ∀ r, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (T r)))
    (hT_sm : IsSmoothCovFormFamilyOn p T U)
    {T' : Π y : M, CovForm I M p y}
    (hT'_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T'))
    (hT_deriv : ∀ y (w : Fin (p + 1) → TangentSpace I y),
      HasDerivAt (fun r ↦ evalCov I M p (T r y) w) (evalCov I M p (T' y) w) t)
    (x : M) (u : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
    HasDerivAt
      (fun r ↦ evalCov I M (p + 1) (metricCovFormDeriv (g r) p (T r) x) (Fin.cons u v))
      (evalCov I M (p + 1) (covFormDeriv I M p T' x) (Fin.cons u v) -
        ∑ l : Fin (p + 1),
          evalCov I M p (T t x) (Function.update v l (connVariation h x u (v l)))) t := by
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (v i)
  have hWv : (fun i ↦ W i x) = v := funext hWx
  have hform (r : ℝ) :
      evalCov I M (p + 1) (metricCovFormDeriv (g r) p (T r) x) (Fin.cons u v) =
        mvfderiv I (fun y ↦ evalCov I M p (T r y) (fun i ↦ W i y)) x u -
          ∑ l : Fin (p + 1),
            evalCov I M p (T r x)
              (Function.update v l
                ((g r).toNondegenerateMetric.leviCivitaConnection (W l) x u)) := by
    rw [← hWv]
    exact evalCov_metricCovFormDeriv (g r) p (hT_slice r) hW x u
  have hterm1 :
      HasDerivAt (fun r ↦ mvfderiv I (fun y ↦ evalCov I M p (T r y) (fun i ↦ W i y)) x u)
        (mvfderiv I (fun y ↦ evalCov I M p (T' y) (fun i ↦ W i y)) x u) t := by
    have hcm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (minSmoothness ℝ 2)
        (uncurry fun r y ↦ evalCov I M p (T r y) (fun i ↦ W i y)) (t, x) :=
      ((hT_sm.evalCov_contMDiffOn W hW).contMDiffAt
        ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
    have hd := hasDerivAt_mvfderiv_apply hcm u
    have hfun : (fun y ↦ deriv (fun r ↦ evalCov I M p (T r y) (fun i ↦ W i y)) t) =
        fun y ↦ evalCov I M p (T' y) (fun i ↦ W i y) :=
      funext fun y ↦ (hT_deriv y (fun i ↦ W i y)).deriv
    rwa [hfun] at hd
  have hterm2 :
      HasDerivAt
        (fun r ↦ ∑ l : Fin (p + 1),
          evalCov I M p (T r x)
            (Function.update v l ((g r).toNondegenerateMetric.leviCivitaConnection (W l) x u)))
        (∑ l : Fin (p + 1),
          (evalCov I M p (T' x) (Function.update v l (leviCivitaConnection I M (W l) x u)) +
            evalCov I M p (T t x) (Function.update v l (connVariation h x u (v l))))) t := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hlc_deriv :
        HasDerivAt (fun r ↦ (g r).toNondegenerateMetric.leviCivitaConnection (W l) x u)
          (connVariation h x u (v l)) t := by
      rw [← hWx l]
      exact hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh hderiv
        ((hW l).mdifferentiableAt (by simp)) u
    have hupd := hasDerivAt_evalCov_update p (hT_deriv x) v l hlc_deriv
    have hlc_t :
        (g t).toNondegenerateMetric.leviCivitaConnection (W l) x u =
          leviCivitaConnection I M (W l) x u :=
      (g t).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a b ↦ ((g t).toNondegenerateMetric_apply z a b).trans (hgt z a b))
        ((hW l).mdifferentiableAt (by simp)) u
    rwa [hlc_t] at hupd
  refine ((hterm1.sub hterm2).congr_of_eventuallyEq (Eventually.of_forall hform)).congr_deriv ?_
  rw [Finset.sum_add_distrib, evalCov_cons, covFormDeriv_apply, covFormConn_def, ← hWv,
    evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
      (hT'_sm.mdifferentiableAt (by simp)) (fun i ↦ (hW i).mdifferentiableAt (by simp)) u, hWv]
  ring

/-- **Exact 3D Ricci-flow evolution equation for `∇^m Ric`** (`m : ℕ`):
`∂_t (∇^m Ric) = Δ (∇^m Ric) + evalRicciStar (ricciEvolExpr m)`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricIteratedRicci_dim_three
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) :
    ∀ (m : ℕ) (x : M) (w : Fin (1 + m + 1) → TangentSpace I x),
      HasDerivAt (fun r ↦ evalCov I M (1 + m) (metricIteratedRicci (g r) m x) w)
        (evalCov I M (1 + m)
          (covFormLaplacian I M (1 + m) (iteratedRicci I M m) x +
            evalRicciStar I M (ricciEvolExpr m) x) w) t
  | 0, x, w => by
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      have h0 := hg.hasDerivAt_ricciTensor_dim_three hU ht hgt hdim x b (w 0) (w (Fin.succ 0))
      have heq_lhs (r : ℝ) :
          evalCov I M (1 + 0) (metricIteratedRicci (g r) 0 x) w =
            (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r);
              (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x (w 0)
                (w (Fin.succ 0))) := by
        simp only [metricIteratedRicci_zero, evalCov_succ, evalCov_zero, Fin.tail]
        exact metricRicciCLM_eq_toNondegenerateMetric (g r) x (w 0) (w (Fin.succ 0))
      refine (h0.congr_of_eventuallyEq (Eventually.of_forall heq_lhs)).congr_deriv ?_
      rw [evalCov_add, evalCov_succ, evalCov_zero, evalCov_succ, evalCov_zero]
      simp only [Fin.tail, iteratedRicci_zero, ricciEvolExpr_zero,
        covFormLaplacian_one_eq_bilinTensorLaplacian I M (contMDiff_ricciTensorCLM I M) x,
        evalRicciStar_ricciReactionExpr I M x b]
      ring
  | m + 1, x, w => by
      let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
        fun y ↦ (-2 : ℝ) • ricciTensorCLM I M y
      have hh : CMDiff ∞ (bilinTensorSection I M h) :=
        contMDiff_covForm_const_smul I M 1 (-2 : ℝ) (contMDiff_ricciTensorCLM I M)
      have hderiv : ∀ y (v₁ v₂ : TangentSpace I y),
          HasDerivAt (fun r ↦ (g r).inner y v₁ v₂) (h y v₁ v₂) t := fun y v₁ v₂ ↦ by
        simpa only [h, smul_apply, smul_eq_mul, ricciTensorCLM_apply] using
          hg.hasDerivAt_inner ht hgt y v₁ v₂
      let T' : Π y : M, CovForm I M (1 + m) y :=
        fun y ↦ covFormLaplacian I M (1 + m) (iteratedRicci I M m) y +
          evalRicciStar I M (ricciEvolExpr m) y
      have hT'_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (1 + m))) ∞
          (covFormSection I M (1 + m) T') :=
        contMDiff_covForm_add I M (1 + m)
          (contMDiff_covFormLaplacian I M (1 + m) (contMDiff_iteratedRicci I M m))
          (contMDiff_evalRicciStar I M (ricciEvolExpr m))
      have hih := hg.hasDerivAt_metricIteratedRicci_dim_three hU ht hgt hdim m
      let u := w 0
      let v : Fin (1 + m + 1) → TangentSpace I x := Fin.tail w
      have hw : w = Fin.cons u v := (Fin.cons_self_tail w).symm
      have hcomm := hasDerivAt_metricCovFormDeriv_family hU hg.smooth ht hgt hh hderiv
        (fun r ↦ contMDiff_metricIteratedRicci (g r) m)
        (isSmoothCovFormFamilyOn_metricIteratedRicci hU hg.smooth m)
        hT'_sm hih x u v
      have hcongr (r : ℝ) :
          evalCov I M (1 + (m + 1)) (metricIteratedRicci (g r) (m + 1) x) w =
            evalCov I M (1 + m + 1) (metricCovFormDeriv (g r) (1 + m)
              (metricIteratedRicci (g r) m) x) (Fin.cons u v) := by
        rw [hw]
        exact congrArg (fun S ↦ evalCov I M (1 + (m + 1)) S (Fin.cons u v))
          (metricIteratedRicci_succ (g r) m x)
      refine (hcomm.congr_of_eventuallyEq (Eventually.of_forall hcongr)).congr_deriv ?_
      have hTt : metricIteratedRicci (g t) m x = iteratedRicci I M m x :=
        metricIteratedRicci_eq_iteratedRicci (g t) hgt m x
      have hdT' : covFormDeriv I M (1 + m) T' x =
          covFormDeriv I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m)) x +
            evalRicciStar I M (ricciEvolExpr m).deriv x := by
        rw [covFormDeriv_add I M (1 + m)
          (contMDiff_covFormLaplacian I M (1 + m) (contMDiff_iteratedRicci I M m))
          (contMDiff_evalRicciStar I M (ricciEvolExpr m)) x,
          covFormDeriv_evalRicciStar I M (ricciEvolExpr m) x]
      have hlap_comm :
          covFormDeriv I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m)) x =
            covFormLaplacian I M (1 + (m + 1)) (iteratedRicci I M (m + 1)) x +
              evalRicciStar I M (commLapExpr m) x :=
        eq_add_of_sub_eq' (evalRicciStar_commLapExpr I M hdim m x)
      rw [hTt, hdT', hlap_comm, hw, ricciEvolExpr_succ]
      simp only [evalRicciStar_add]
      rw [evalCov_add, evalCov_add, evalCov_add, evalCov_add, evalCov_add,
        evalRicciStar_connActExpr I M m x u v]
      dsimp only [h]
      change evalCov I M (1 + (m + 1)) _ _ + evalCov I M (1 + (m + 1)) _ _ +
        evalCov I M (1 + (m + 1)) _ _ - _ = _
      ring

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun r ↦ ∏ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f i r)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
      have hmul := (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        Finset.prod_insert ha)).congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun e ↦ ha (e ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
        ring

private theorem matrix_inv_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((1 : Matrix ι ι ℝ)⁻¹) = 1 := by
  rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]

private theorem hasDerivAt_gramInv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℝ → Matrix ι ι ℝ} {G' : Matrix ι ι ℝ} {t : ℝ}
    (hGt : G t = 1) (hG : ∀ i j, HasDerivAt (fun r ↦ G r i j) (G' i j) t) (i j : ι) :
    HasDerivAt (fun r ↦ (G r)⁻¹ i j) (-G' i j) t := by
  have hdet_deriv : DifferentiableAt ℝ (fun r ↦ (G r).det) t := by
    have hdet_eq : (fun r ↦ (G r).det) =
        fun r ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ k : ι, G r (σ k) k := by
      ext r; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_const _).mul (differentiableAt_finset_prod Finset.univ fun k _ ↦
        (hG (σ k) k).differentiableAt)
  have hdet_ne : (G t).det ≠ 0 := by rw [hGt, Matrix.det_one]; exact one_ne_zero
  have hinv_diff (a c : ι) : DifferentiableAt ℝ (fun r ↦ (G r)⁻¹ a c) t := by
    have hadj : DifferentiableAt ℝ (fun r ↦ (G r).adjugate a c) t := by
      have hdef : (fun r ↦ (G r).adjugate a c) =
          fun r ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
            ∏ k : ι, (Matrix.updateRow (G r) c (Pi.single a (1 : ℝ))) (σ k) k := by
        ext r; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdef]
      refine DifferentiableAt.fun_sum fun σ _ ↦
        (differentiableAt_const _).mul (differentiableAt_finset_prod Finset.univ fun k _ ↦ ?_)
      by_cases hσ : σ k = c
      · simp only [hσ, Matrix.updateRow_self]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hσ]; exact (hG (σ k) k).differentiableAt
    have hinv_eq : (fun r ↦ (G r)⁻¹ a c) = fun r ↦ (G r).det⁻¹ * (G r).adjugate a c := by
      ext r; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet_deriv.inv hdet_ne).mul hadj
  have hdet_ev : ∀ᶠ r in 𝓝 t, (G r).det ≠ 0 :=
    hdet_deriv.continuousAt.eventually_ne hdet_ne
  have hmul_ev : ∀ᶠ r in 𝓝 t, ∑ k : ι, G r i k * (G r)⁻¹ k j = if i = j then 1 else 0 := by
    filter_upwards [hdet_ev] with r hr
    have h1 := Matrix.mul_nonsing_inv (G r) (isUnit_iff_ne_zero.mpr hr)
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 i) j
  have hsum_d :
      HasDerivAt (fun r ↦ ∑ k : ι, G r i k * (G r)⁻¹ k j)
        (∑ k : ι, (G' i k * (G t)⁻¹ k j + G t i k * deriv (fun r ↦ (G r)⁻¹ k j) t)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hG i k).mul (hinv_diff k j).hasDerivAt
  have h0 : HasDerivAt (fun r ↦ ∑ k : ι, G r i k * (G r)⁻¹ k j) 0 t :=
    (hasDerivAt_const t (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq hmul_ev
  have heq := hsum_d.unique h0
  have hinv_t : (G t)⁻¹ = 1 := by rw [hGt, matrix_inv_one_eq]
  rw [hinv_t, hGt] at heq
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at heq
  have hd_eq : deriv (fun r ↦ (G r)⁻¹ i j) t = -G' i j := by linarith
  rw [← hd_eq]
  exact (hinv_diff i j).hasDerivAt

private theorem ricci_metric_variation_slot_bound
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3) (p : ℕ) {x : M}
    (b : OrthonormalBasis (Fin (finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (T : CovForm I M p x) (l : Fin (p + 1)) :
    ∑ σ : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
      ∑ j : Fin (finrank ℝ (TangentSpace I x)),
        ricciTensorCLM I M x (b (σ l)) (b j) *
          evalCov I M p T (fun k ↦ b (σ k)) *
          evalCov I M p T (fun k ↦ b (Function.update σ l j k)) ≤
      2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) * covFormNormSq I M p T := by
  classical
  let ι := Fin (finrank ℝ (TangentSpace I x))
  let A : (Fin (p + 1) → ι) × ι → ℝ :=
    fun q ↦ ricciTensorCLM I M x (b (q.1 l)) (b q.2) * evalCov I M p T (fun k ↦ b (q.1 k))
  let B : (Fin (p + 1) → ι) × ι → ℝ :=
    fun q ↦ evalCov I M p T (fun k ↦ b (Function.update q.1 l q.2 k))
  have hsum_eq :
      ∑ σ : Fin (p + 1) → ι, ∑ j : ι,
        ricciTensorCLM I M x (b (σ l)) (b j) *
          evalCov I M p T (fun k ↦ b (σ k)) *
          evalCov I M p T (fun k ↦ b (Function.update σ l j k)) =
      ∑ q : (Fin (p + 1) → ι) × ι, A q * B q := by
    rw [Fintype.sum_prod_type]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin (p + 1) → ι) × ι)) A B
  have hA_le : ∑ q : (Fin (p + 1) → ι) × ι, (A q) ^ 2 ≤
      covFormNormSq I M 1 (ricciTensorCLM I M x) * covFormNormSq I M p T := by
    rw [Fintype.sum_prod_type]
    have hRic : covFormNormSq I M 1 (ricciTensorCLM I M x) =
        ∑ a : ι, ∑ j : ι, (ricciTensorCLM I M x (b a) (b j)) ^ 2 := by
      rw [covFormNormSq_one_eq_bilinTensorNormSq, bilinTensorNormSq_def,
        bilinTensorInner_eq_sum I M b]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq]
    have hT : covFormNormSq I M p T =
        ∑ σ : Fin (p + 1) → ι, (evalCov I M p T (fun k ↦ b (σ k))) ^ 2 := by
      rw [covFormNormSq_def, covFormInner_eq_sum I M p b]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hrow : ∑ j : ι, (ricciTensorCLM I M x (b (σ l)) (b j)) ^ 2 ≤
        covFormNormSq I M 1 (ricciTensorCLM I M x) := by
      rw [hRic]
      exact Finset.single_le_sum (f := fun a : ι ↦ ∑ j : ι, (ricciTensorCLM I M x (b a) (b j)) ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (σ l))
    calc ∑ j : ι, (A (σ, j)) ^ 2
        = (∑ j : ι, (ricciTensorCLM I M x (b (σ l)) (b j)) ^ 2) *
            (evalCov I M p T (fun k ↦ b (σ k))) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [A]; ring
      _ ≤ covFormNormSq I M 1 (ricciTensorCLM I M x) *
            (evalCov I M p T (fun k ↦ b (σ k))) ^ 2 :=
          mul_le_mul_of_nonneg_right hrow (sq_nonneg _)
  have hB_eq : ∑ q : (Fin (p + 1) → ι) × ι, (B q) ^ 2 =
      (Fintype.card ι : ℝ) * covFormNormSq I M p T := by
    let sw : (Fin (p + 1) → ι) × ι ≃ (Fin (p + 1) → ι) × ι :=
      { toFun := fun q ↦ (Function.update q.1 l q.2, q.1 l)
        invFun := fun q ↦ (Function.update q.1 l q.2, q.1 l)
        left_inv := fun ⟨σ, j⟩ ↦ Prod.ext (funext fun k ↦ by
          by_cases hkl : k = l
          · subst hkl; simp
          · simp [Function.update_of_ne hkl]) (by simp)
        right_inv := fun ⟨σ, j⟩ ↦ Prod.ext (funext fun k ↦ by
          by_cases hkl : k = l
          · subst hkl; simp
          · simp [Function.update_of_ne hkl]) (by simp) }
    have hsw_eq : ∑ q : (Fin (p + 1) → ι) × ι, (B q) ^ 2 =
        ∑ q : (Fin (p + 1) → ι) × ι, (evalCov I M p T (fun k ↦ b (q.1 k))) ^ 2 :=
      Fintype.sum_equiv sw (fun q ↦ (B q) ^ 2)
        (fun q ↦ (evalCov I M p T (fun k ↦ b (q.1 k))) ^ 2) fun q ↦ by
          dsimp only [B, sw]; rfl
    rw [hsw_eq, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [covFormNormSq_def, covFormInner_eq_sum I M p b]
    exact Finset.sum_congr rfl fun _ _ ↦ sq _
  have hcard : (Fintype.card ι : ℝ) = 3 := by
    have hfr : finrank ℝ (TangentSpace I x) = 3 := hdim
    simp [ι, hfr]
  have hsq : (∑ q : (Fin (p + 1) → ι) × ι, A q * B q) ^ 2 ≤
      (2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) * covFormNormSq I M p T) ^ 2 := by
    have hRnn := covFormNormSq_nonneg I M 1 (ricciTensorCLM I M x)
    have hTnn := covFormNormSq_nonneg I M p T
    have hprod_le :
        (∑ q, (A q) ^ 2) * (∑ q, (B q) ^ 2) ≤
          (covFormNormSq I M 1 (ricciTensorCLM I M x) * covFormNormSq I M p T) *
            (3 * covFormNormSq I M p T) := by
      rw [hB_eq, hcard]
      exact mul_le_mul_of_nonneg_right hA_le (by positivity)
    calc (∑ q, A q * B q) ^ 2
        ≤ (∑ q, (A q) ^ 2) * (∑ q, (B q) ^ 2) := hcs
      _ ≤ (covFormNormSq I M 1 (ricciTensorCLM I M x) * covFormNormSq I M p T) *
            (3 * covFormNormSq I M p T) := hprod_le
      _ ≤ (2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
            covFormNormSq I M p T) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hRnn]
          nlinarith [sq_nonneg (covFormNormSq I M p T)]
  rw [hsum_eq]
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
      covFormNormSq I M p T :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (covFormNormSq_nonneg I M p T)
  nlinarith [sq_nonneg (∑ q : (Fin (p + 1) → ι) × ι, A q * B q -
    2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) * covFormNormSq I M p T)]

/-- **Hamilton–Shi 3D Parabolic Differential Inequality** for every `m : ℕ`:
along any smooth 3D Ricci flow `∂_t g = -2 Ric`, `r ↦ |∇^m Ric_{g(r)}|²_{g(r)}` is differentiable
at `t` with derivative bounded by
`Δ |∇^m Ric|² - 2 |∇^{m+1} Ric|² + shiConst m * (∑_{i=0}^m |∇^i Ric| |∇^{m-i} Ric|) * |∇^m Ric|`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricIteratedRicciNormSq_le_dim_three
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) (m : ℕ) (x : M) :
    ∃ d : ℝ,
      HasDerivAt (fun r ↦ metricIteratedRicciNormSq (g r) m x) d t ∧
      d ≤ laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + m) (iteratedRicci I M m y)) x -
        2 * covFormNormSq I M (1 + (m + 1)) (iteratedRicci I M (m + 1) x) +
        shiConst m *
          (∑ i : Fin (m + 1),
            Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
              Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x))) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
  classical
  let ι := Fin (finrank ℝ (TangentSpace I x))
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let G : ℝ → Matrix ι ι ℝ := fun r ↦ Matrix.of fun i j ↦ (g r).inner x (b i) (b j)
  let G' : Matrix ι ι ℝ := Matrix.of fun i j ↦ -2 * ricciTensorCLM I M x (b i) (b j)
  have hGt : G t = 1 := by
    ext i j; simp only [G, Matrix.of_apply, hgt x, Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hGd (i j : ι) : HasDerivAt (fun r ↦ G r i j) (G' i j) t := by
    simpa only [G, G', Matrix.of_apply, ricciTensorCLM_apply] using
      hg.hasDerivAt_inner ht hgt x (b i) (b j)
  have hGinv_d (i j : ι) :
      HasDerivAt (fun r ↦ (G r)⁻¹ i j) (2 * ricciTensorCLM I M x (b i) (b j)) t := by
    have h0 := hasDerivAt_gramInv_entry hGt hGd i j
    simpa only [G', Matrix.of_apply, neg_mul, neg_neg] using h0
  let T : ℝ → CovForm I M (1 + m) x := fun r ↦ metricIteratedRicci (g r) m x
  let T' : CovForm I M (1 + m) x :=
    covFormLaplacian I M (1 + m) (iteratedRicci I M m) x + evalRicciStar I M (ricciEvolExpr m) x
  have hTt : T t = iteratedRicci I M m x := metricIteratedRicci_eq_iteratedRicci (g t) hgt m x
  have hTd (w : Fin (1 + m + 1) → TangentSpace I x) :
      HasDerivAt (fun r ↦ evalCov I M (1 + m) (T r) w) (evalCov I M (1 + m) T' w) t :=
    hg.hasDerivAt_metricIteratedRicci_dim_three hU ht hgt hdim m x w
  have hnorm_eq (r : ℝ) :
      metricIteratedRicciNormSq (g r) m x =
        ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
          (∏ k : Fin (1 + m + 1), (G r)⁻¹ (σ k) (τ k)) *
            evalCov I M (1 + m) (T r) (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (T r) (fun k ↦ b (τ k)) :=
    metricIteratedRicciNormSq_eq_sum_gramInv (g r) m b.toBasis
  let P (σ τ : Fin (1 + m + 1) → ι) (r : ℝ) : ℝ :=
    ∏ k : Fin (1 + m + 1), (G r)⁻¹ (σ k) (τ k)
  let P' (σ τ : Fin (1 + m + 1) → ι) : ℝ :=
    ∑ l : Fin (1 + m + 1),
      (∏ k ∈ Finset.univ.erase l, (G t)⁻¹ (σ k) (τ k)) *
        (2 * ricciTensorCLM I M x (b (σ l)) (b (τ l)))
  have hPd (σ τ : Fin (1 + m + 1) → ι) : HasDerivAt (P σ τ) (P' σ τ) t :=
    hasDerivAt_finset_prod_real Finset.univ fun k _ ↦ hGinv_d (σ k) (τ k)
  let d : ℝ :=
    ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
      ((P' σ τ * evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) +
        P σ τ t * evalCov I M (1 + m) T' (fun k ↦ b (σ k))) *
        evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)) +
      (P σ τ t * evalCov I M (1 + m) (T t) (fun k ↦ b (σ k))) *
        evalCov I M (1 + m) T' (fun k ↦ b (τ k)))
  have hd : HasDerivAt (fun r ↦ metricIteratedRicciNormSq (g r) m x) d t := by
    refine ((HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.fun_sum fun τ _ ↦
      ((hPd σ τ).mul (hTd (fun k ↦ b (σ k)))).mul (hTd (fun k ↦ b (τ k))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        simpa only [P, Pi.mul_apply] using hnorm_eq r)).congr_deriv rfl
  refine ⟨d, hd, ?_⟩
  have hGinv_t : (G t)⁻¹ = 1 := by rw [hGt, matrix_inv_one_eq]
  have hPt (σ τ : Fin (1 + m + 1) → ι) : P σ τ t = if σ = τ then 1 else 0 := by
    dsimp only [P]; rw [hGinv_t]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp only [hστ, ↓reduceIte]
      have ⟨k, hk⟩ : ∃ k, σ k ≠ τ k := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hP'_eq (σ τ : Fin (1 + m + 1) → ι) :
      P' σ τ = ∑ l : Fin (1 + m + 1),
        (if τ = Function.update σ l (τ l) then 1 else 0) *
          (2 * ricciTensorCLM I M x (b (σ l)) (b (τ l))) := by
    dsimp only [P']; rw [hGinv_t]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
    split_ifs with hupd
    · refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
      have hkeq : σ k = τ k := by
        have := congrFun hupd k; simpa [Function.update_of_ne hkl] using this.symm
      simp [Matrix.one_apply, hkeq]
    · have ⟨k, hk⟩ : ∃ k, τ k ≠ Function.update σ l (τ l) k := Function.ne_iff.mp hupd
      have hkl : k ≠ l := fun e ↦ by subst e; exact hk (by simp)
      have hne : σ k ≠ τ k := fun e ↦ hk (by simp [Function.update_of_ne hkl, e])
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩) (by simp [hne])
  have hd_simp :
      d = 2 * covFormInner I M (1 + m) T' (T t) +
        2 * ∑ l : Fin (1 + m + 1), ∑ σ : Fin (1 + m + 1) → ι, ∑ j : ι,
          ricciTensorCLM I M x (b (σ l)) (b j) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (Function.update σ l j k)) := by
    have hsplit :
        d = (∑ σ, ∑ τ, P' σ τ * evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
              evalCov I M (1 + m) (T t) (fun k ↦ b (τ k))) +
            2 * (∑ σ, ∑ τ, P σ τ t * evalCov I M (1 + m) T' (fun k ↦ b (σ k)) *
              evalCov I M (1 + m) (T t) (fun k ↦ b (τ k))) := by
      have hsymm :
          ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
            P σ τ t * evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
              evalCov I M (1 + m) T' (fun k ↦ b (τ k)) =
          ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
            P σ τ t * evalCov I M (1 + m) T' (fun k ↦ b (σ k)) *
              evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hPt τ σ, hPt σ τ]
        by_cases h : τ = σ
        · subst h; ring
        · have h' : σ ≠ τ := Ne.symm h
          simp [h, h']
      dsimp only [d]
      simp_rw [add_mul, Finset.sum_add_distrib]
      linarith
    have hterm_inner :
        ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
          P σ τ t * evalCov I M (1 + m) T' (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)) =
        covFormInner I M (1 + m) T' (T t) := by
      rw [covFormInner_eq_sum I M (1 + m) b]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [hPt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    have hterm_var :
        ∑ σ : Fin (1 + m + 1) → ι, ∑ τ : Fin (1 + m + 1) → ι,
          P' σ τ * evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)) =
        2 * ∑ l : Fin (1 + m + 1), ∑ σ : Fin (1 + m + 1) → ι, ∑ j : ι,
          ricciTensorCLM I M x (b (σ l)) (b j) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (T t) (fun k ↦ b (Function.update σ l j k)) := by
      simp_rw [hP'_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext τ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      let φ : (Fin (1 + m + 1) → ι) → ℝ := fun τ ↦
        2 * (ricciTensorCLM I M x (b (σ l)) (b (τ l)) *
          evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
          evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)))
      have hstep1 :
          ∑ τ : Fin (1 + m + 1) → ι,
            (if τ = Function.update σ l (τ l) then (1 : ℝ) else 0) *
              (2 * ricciTensorCLM I M x (b (σ l)) (b (τ l))) *
              evalCov I M (1 + m) (T t) (fun k ↦ b (σ k)) *
              evalCov I M (1 + m) (T t) (fun k ↦ b (τ k)) =
          ∑ j : ι, ∑ τ : Fin (1 + m + 1) → ι,
            if τ = Function.update σ l j then φ τ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        split_ifs with hτ
        · have huniq (j : ι) : (τ = Function.update σ l j) ↔ (τ l = j) := by
            constructor
            · intro h; rw [h]; simp
            · intro h; rw [← h]; exact hτ
          have hsum_j : ∑ j : ι, (if τ = Function.update σ l j then φ τ else 0) = φ τ := by
            have h1 : (∑ j : ι, if τ = Function.update σ l j then φ τ else 0) =
                ∑ j : ι, if τ l = j then φ τ else 0 :=
              Finset.sum_congr rfl fun j _ ↦ if_congr (huniq j) rfl rfl
            rw [h1, Finset.sum_ite_eq]; simp
          rw [hsum_j]; dsimp only [φ]; ring
        · have hnone (j : ι) : τ ≠ Function.update σ l j := fun h ↦ hτ (by rw [h]; simp)
          have hsum_j : ∑ j : ι, (if τ = Function.update σ l j then φ τ else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              split_ifs with h'
              · exact (hnone j h').elim
              · rfl
          rw [hsum_j]; ring
      rw [hstep1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, φ, Function.update_self]
    rw [hsplit, hterm_inner, hterm_var]; ring
  rw [hd_simp, hTt]
  have hboch :
      laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + m) (iteratedRicci I M m y)) x =
        2 * covFormInner I M (1 + m) (covFormLaplacian I M (1 + m) (iteratedRicci I M m) x)
            (iteratedRicci I M m x) +
          2 * covFormNormSq I M (1 + (m + 1)) (iteratedRicci I M (m + 1) x) := by
    rw [iteratedRicci_succ]
    exact laplaceBeltrami_covFormNormSq I M (1 + m) (contMDiff_iteratedRicci I M m) x
  have hinner_split :
      2 * covFormInner I M (1 + m) T' (iteratedRicci I M m x) =
        laplaceBeltrami I (fun y ↦ covFormNormSq I M (1 + m) (iteratedRicci I M m y)) x -
          2 * covFormNormSq I M (1 + (m + 1)) (iteratedRicci I M (m + 1) x) +
          2 * covFormInner I M (1 + m) (evalRicciStar I M (ricciEvolExpr m) x)
            (iteratedRicci I M m x) := by
    dsimp only [T']
    rw [covFormInner_add_left]
    linarith [hboch]
  have hQ_bound :
      2 * covFormInner I M (1 + m) (evalRicciStar I M (ricciEvolExpr m) x)
          (iteratedRicci I M m x) ≤
        2 * (ricciEvolExpr m).const *
          (∑ i : Fin (m + 1),
            Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
              Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x))) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
    have hcs := (le_abs_self _).trans (abs_covFormInner_le I M (1 + m)
      (evalRicciStar I M (ricciEvolExpr m) x) (iteratedRicci I M m x))
    rw [covFormNorm_def, covFormNorm_def] at hcs
    have hstar := sqrt_covFormNormSq_evalRicciStar_le I M hdim (ricciEvolExpr m) x
    have hnn := Real.sqrt_nonneg (covFormNormSq I M (1 + m) (iteratedRicci I M m x))
    nlinarith [mul_le_mul_of_nonneg_right hstar hnn]
  have hvar_bound :
      2 * ∑ l : Fin (1 + m + 1), ∑ σ : Fin (1 + m + 1) → ι, ∑ j : ι,
        ricciTensorCLM I M x (b (σ l)) (b j) *
          evalCov I M (1 + m) (iteratedRicci I M m x) (fun k ↦ b (σ k)) *
          evalCov I M (1 + m) (iteratedRicci I M m x)
            (fun k ↦ b (Function.update σ l j k)) ≤
        4 * (m + 2 : ℕ) *
          (∑ i : Fin (m + 1),
            Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
              Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x))) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
    have hslot :
        ∑ l : Fin (1 + m + 1), ∑ σ : Fin (1 + m + 1) → ι, ∑ j : ι,
          ricciTensorCLM I M x (b (σ l)) (b j) *
            evalCov I M (1 + m) (iteratedRicci I M m x) (fun k ↦ b (σ k)) *
            evalCov I M (1 + m) (iteratedRicci I M m x)
              (fun k ↦ b (Function.update σ l j k)) ≤
        (m + 2 : ℕ) *
          (2 * Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
            covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (1 + m + 1)))) fun l _ ↦
        ricci_metric_variation_slot_bound hdim (1 + m) b (iteratedRicci I M m x) l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      simpa only [show 1 + m + 1 = m + 2 by omega] using hle
    have h0term :
        Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) ≤
        ∑ i : Fin (m + 1),
          Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x)) := by
      have h0 := Finset.single_le_sum
        (f := fun i : Fin (m + 1) ↦
          Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x)))
        (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Finset.mem_univ (0 : Fin (m + 1)))
      simpa only [Fin.val_zero, add_zero, Nat.sub_zero, iteratedRicci_zero] using h0
    have hsq :
        Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) =
        covFormNormSq I M (1 + m) (iteratedRicci I M m x) :=
      Real.mul_self_sqrt (covFormNormSq_nonneg I M (1 + m) _)
    have hnn := Real.sqrt_nonneg (covFormNormSq I M (1 + m) (iteratedRicci I M m x))
    have hprod_le :
        Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
          covFormNormSq I M (1 + m) (iteratedRicci I M m x) ≤
        (∑ i : Fin (m + 1),
          Real.sqrt (covFormNormSq I M (1 + i.val) (iteratedRicci I M i.val x)) *
            Real.sqrt (covFormNormSq I M (1 + (m - i.val)) (iteratedRicci I M (m - i.val) x))) *
          Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
      calc Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
              covFormNormSq I M (1 + m) (iteratedRicci I M m x)
          = (Real.sqrt (covFormNormSq I M 1 (ricciTensorCLM I M x)) *
              Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x))) *
              Real.sqrt (covFormNormSq I M (1 + m) (iteratedRicci I M m x)) := by
            rw [mul_assoc, hsq]
        _ ≤ _ := mul_le_mul_of_nonneg_right h0term hnn
    have hm_nn : (0 : ℝ) ≤ (m + 2 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hprod_le hm_nn]
  rw [hinner_split, shiConst_def]
  linarith

end TimeEvolution

end TauCeti.Manifold
