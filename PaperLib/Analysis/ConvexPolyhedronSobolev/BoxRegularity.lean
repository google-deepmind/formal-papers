module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity

import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global $H^2$ Regularity and Exact Grisvard Equality on Orthogonal Polyhedral Boxes

This module establishes global $W^{2,2}(Q)$ elliptic regularity and the exact
Miranda--Talenti--Grisvard $L^2$ Hessian--Laplacian equality on nonempty bounded open orthogonal
polyhedral boxes $Q = \prod_m (a_m, b_m) \subset \mathbb{R}^n$ ($n \ge 1$). Combining
one-dimensional Fourier sine completeness (`TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`),
Fubini tensor-product density in $L^2(Q)$, and Grisvard's polyhedral $L^2$ Hessian--Laplacian
identity on finite linear combinations of smooth Dirichlet sine modes, we prove that for every
$f \in L^2(Q)$, the unique weak Dirichlet Poisson solution $u \in H^1_0(Q)$ of $-\Delta u = f$ lifts
uniquely to $W \in W^{2,2}(Q)$ whose weak Hessian $H_W$ satisfies $-\mathrm{tr}(H_W) = f$ almost
everywhere on $Q$, $\int_Q \lVert H_W \rVert_{\mathrm{HS}}^2 = \int_Q f^2$, and
$\lVert H_W \rVert_{L^2(Q)} \le \lVert f \rVert_{L^2(Q)}$.

## Main declarations

* `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_polyhedronBox`: existence and
  uniqueness of the weak Dirichlet solution $u \in W^{1,2}_0(Q)$ of $-\Delta u = f$ on an orthogonal
  polyhedral box $Q$ in positive dimension.
* `TauCeti.PDE.existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox`: unique global
  $W^{2,2}(Q)$ lifting $W$ of the weak Dirichlet Poisson solution $u \in W^{1,2}_0(Q)$.
* `TauCeti.PDE.neg_trace_iteratedGradient_ae_eq_and_setIntegral_sq_polyhedronBox`: strong almost-
  everywhere Poisson equation $-\mathrm{tr}(H_W) = f$, exact $L^2$ Hilbert--Schmidt equality
  $\int_Q \lVert H_W \rVert_{\mathrm{HS}}^2 = \int_Q f^2$, and operator-norm $L^2$ bound
  $\lVert H_W \rVert \le \lVert f \rVert$.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Real RealInnerProductSpace Topology

namespace TauCeti

/-! ### Tensor-product Dirichlet sine completeness and synthesis on orthogonal boxes -/

section BoxRegularityInternal

variable {ι : Type*}

private def boxSineFactor (a b : ι → ℝ) (m : ι) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (k * π * (t - a m) / (b m - a m))

private lemma boxSineFactor_def (a b : ι → ℝ) (m : ι) (k : ℕ) :
    boxSineFactor a b m k = fun t ↦ Real.sin (k * π * (t - a m) / (b m - a m)) :=
  rfl

private lemma boxSineFactor_apply (a b : ι → ℝ) (m : ι) (k : ℕ) (t : ℝ) :
    boxSineFactor a b m k t = Real.sin (k * π * (t - a m) / (b m - a m)) :=
  rfl

variable [Fintype ι]

private def boxSineMode (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ m : ι, boxSineFactor a b m (k m : ℕ) (x m)

private def boxSineEigenvalue (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) : ℝ :=
  ∑ m : ι, ((k m : ℕ) * π / (b m - a m)) ^ 2

private lemma contDiff_boxSineMode (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) :
    ContDiff ℝ (⊤ : ℕ∞) (boxSineMode a b k) := by
  classical
  have hfin : ∀ s : Finset ι, ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ ι ↦ ∏ m ∈ s, boxSineFactor a b m (k m : ℕ) (x m)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert m s hm ih =>
      simp_rw [Finset.prod_insert hm]
      have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ ι ↦ x m) :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
      exact (by simp_rw [boxSineFactor_apply]; fun_prop : ContDiff ℝ (⊤ : ℕ∞) _).mul ih
  exact hfin Finset.univ

private lemma laplacian_boxSineMode {a b : ι → ℝ} (k : ι → {k : ℕ // 0 < k})
    (x : EuclideanSpace ℝ ι) :
    Δ (boxSineMode a b k) x = -boxSineEigenvalue a b k * boxSineMode a b k x := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  have hsmooth := contDiff_boxSineMode a b k
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (boxSineMode a b k)) x :=
    ((hsmooth.of_le (by simp) : ContDiff ℝ 2 _).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdf2]
  have hdir : ∀ i : ι, fderiv ℝ (fun y ↦ fderiv ℝ (boxSineMode a b k) y (e i)) x (e i) =
      -((k i : ℕ) * π / (b i - a i)) ^ 2 * boxSineMode a b k x := fun i ↦ by
    set C_i : EuclideanSpace ℝ ι → ℝ :=
      fun y ↦ ∏ m ∈ Finset.univ.erase i, boxSineFactor a b m (k m : ℕ) (y m)
    have hsplit : ∀ y, boxSineMode a b k y = C_i y * boxSineFactor a b i (k i : ℕ) (y i) :=
      fun y ↦ by rw [boxSineMode, mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hCi : ∀ y (t : ℝ), C_i (y + t • e i) = C_i y := fun y t ↦
      Finset.prod_congr rfl fun m hm ↦ by
        simp [e, EuclideanSpace.basisFun_apply, Finset.ne_of_mem_erase hm]
    have hci : ∀ y (t : ℝ), (y + t • e i) i = y i + t := fun y t ↦ by
      simp [e, EuclideanSpace.basisFun_apply]
    have hd1 : ∀ s, HasDerivAt (boxSineFactor a b i (k i : ℕ))
        (Real.cos ((k i : ℕ) * π * (s - a i) / (b i - a i)) * ((k i : ℕ) * π / (b i - a i))) s :=
      fun s ↦ by
        rw [boxSineFactor_def]
        convert ((((hasDerivAt_id' s).sub_const (a i)).const_mul ((k i : ℕ) * π)).div_const
          (b i - a i)).sin using 1; ring
    have hf1 : ∀ y, fderiv ℝ (boxSineMode a b k) y (e i) =
        C_i y * (Real.cos ((k i : ℕ) * π * (y i - a i) / (b i - a i)) *
          ((k i : ℕ) * π / (b i - a i))) := fun y ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e i) (e i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add y
      have hcomp1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
        (hsmooth.differentiable (by simp) y).hasFDerivAt hline (by simp)
      have hshift : HasDerivAt (fun t : ℝ ↦ y i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have hcomp2 := (HasDerivAt.comp_of_eq 0 (hd1 (y i)) hshift (by simp)).const_mul (C_i y)
      rw [mul_one] at hcomp2
      exact (hcomp1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        change C_i y * boxSineFactor a b i (k i : ℕ) (y i + t) = boxSineMode a b k (y + t • e i)
        rw [hsplit, hCi, hci])).unique hcomp2
    have hline_x : HasDerivAt (fun t : ℝ ↦ x + t • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
    have hcomp2_lhs := HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hdf2.clm_apply (differentiableAt_const (e i))).hasFDerivAt hline_x (by simp)
    have hd2 : HasDerivAt (fun s ↦ Real.cos ((k i : ℕ) * π * (s - a i) / (b i - a i)) *
        ((k i : ℕ) * π / (b i - a i)))
        (-((k i : ℕ) * π / (b i - a i)) ^ 2 * boxSineFactor a b i (k i : ℕ) (x i)) (x i) := by
      convert (((((hasDerivAt_id' (x i)).sub_const (a i)).const_mul ((k i : ℕ) * π)).div_const
        (b i - a i)).cos).mul_const ((k i : ℕ) * π / (b i - a i)) using 1
      rw [boxSineFactor_apply]; ring
    have hshift_x : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hcomp2_rhs := (HasDerivAt.comp_of_eq 0 hd2 hshift_x (by simp)).const_mul (C_i x)
    rw [mul_one] at hcomp2_rhs
    rw [(hcomp2_lhs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [hf1, hCi, hci])).unique hcomp2_rhs, hsplit x]
    ring
  simp_rw [hdir, boxSineEigenvalue, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]

private lemma frontier_polyhedronBox_subset (a b : ι → ℝ) :
    frontier (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) ⊆
      {x | ∃ m, x m = a m ∨ x m = b m} := by
  intro x hx
  have hcl : closure (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) ⊆
      {z | ∀ m, a m ≤ z m ∧ z m ≤ b m} := by
    refine closure_minimal (fun z hz m ↦ ⟨(hz m).1.le, (hz m).2.le⟩) ?_
    have heq : {z : EuclideanSpace ℝ ι | ∀ m, a m ≤ z m ∧ z m ≤ b m} =
        ⋂ m : ι, {z : EuclideanSpace ℝ ι | a m ≤ z m ∧ z m ≤ b m} := by ext z; simp
    rw [heq]
    exact isClosed_iInter fun m ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ m)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ m) continuous_const)
  rw [(polyhedronBox a b).isOpen.frontier_eq] at hx
  have hx_le := hcl hx.1
  have hx_not : ¬∀ m, a m < x m ∧ x m < b m := hx.2
  push Not at hx_not
  obtain ⟨m, hm⟩ := hx_not
  refine ⟨m, ?_⟩
  by_cases h1 : a m < x m
  · exact Or.inr (le_antisymm (hx_le m).2 (hm h1))
  · exact Or.inl (le_antisymm (not_lt.1 h1) (hx_le m).1)

private lemma boxSineMode_eq_zero_on_frontier {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    (k : ι → {k : ℕ // 0 < k}) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier (polyhedronBox a b : Set (EuclideanSpace ℝ ι))) :
    boxSineMode a b k x = 0 := by
  obtain ⟨m, hxm | hxm⟩ := frontier_polyhedronBox_subset a b hx
  · refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    simp [boxSineFactor_apply, hxm]
  · refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    rw [boxSineFactor_apply, hxm, mul_div_assoc, div_self (sub_pos.2 (hab m)).ne', mul_one]
    exact Real.sin_nat_mul_pi (k m : ℕ)

private lemma eq_zero_prod_of_forall_inner_eq_zero
    {α β ι₁ ι₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {b₁ : ι₁ → Lp ℝ 2 μ} {b₂ : ι₂ → Lp ℝ 2 ν}
    (hb₁ : ∀ f : Lp ℝ 2 μ, (∀ i, inner ℝ (b₁ i) f = 0) → f = 0)
    (hb₂ : ∀ g : Lp ℝ 2 ν, (∀ j, inner ℝ (b₂ j) g = 0) → g = 0)
    {h : Lp ℝ 2 (μ.prod ν)}
    (hz : ∀ i j, inner ℝ (Lp.prodMul (b₁ i) (b₂ j)) h = 0) :
    h = 0 := by
  have hz_all : ∀ (F : Lp ℝ 2 μ) (G : Lp ℝ 2 ν), inner ℝ (Lp.prodMul F G) h = 0 := fun F G ↦ by
    have step : ∀ i, (innerSL ℝ h).comp (Lp.prodMulL ℝ (b₁ i)) = 0 := fun i ↦ by
      have hd₂ : Dense (Submodule.span ℝ (Set.range b₂) : Set (Lp ℝ 2 ν)) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top,
          Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
        exact fun g hg ↦ hb₂ g fun j ↦ hg _ (Submodule.subset_span ⟨j, rfl⟩)
      apply ContinuousLinearMap.ext_on hd₂
      rintro _ ⟨j, rfl⟩
      simpa [real_inner_comm] using hz i j
    have hd₁ : Dense (Submodule.span ℝ (Set.range b₁) : Set (Lp ℝ 2 μ)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      exact fun f hf ↦ hb₁ f fun i ↦ hf _ (Submodule.subset_span ⟨i, rfl⟩)
    have hzero : (innerSL ℝ h).comp ((Lp.prodMulL ℝ).flip G) = 0 := by
      apply ContinuousLinearMap.ext_on hd₁
      rintro _ ⟨i, rfl⟩
      simpa using DFunLike.congr_fun (step i) G
    simpa [real_inner_comm] using DFunLike.congr_fun hzero F
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero h (by norm_num)
    (fun s _ hs' ↦ integrableOn_Lp_of_measure_ne_top h one_le_two hs'.ne)
    (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner hz_all s hs hs')).trans
    (Lp.coeFn_zero ℝ 2 (μ.prod ν)).symm)

private lemma prod_abs_sin_le_one {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    ∏ m ∈ s, |Real.sin (f m)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.prod_insert hm]
    nlinarith [Real.abs_sin_le_one (f m), abs_nonneg (Real.sin (f m)),
      Finset.prod_nonneg (s := s) (f := fun j ↦ |Real.sin (f j)|) fun _ _ ↦ abs_nonneg _]

private lemma eq_zero_lp_pi_sin_fin :
    ∀ (n : ℕ) {a b : Fin n → ℝ}, (∀ m, a m < b m) →
      ∀ g : Lp ℝ 2 (volume.restrict (univ.pi fun m ↦ Ioo (a m) (b m))),
        (∀ k : Fin n → {k : ℕ // 0 < k},
          ∫ x in (univ.pi fun m ↦ Ioo (a m) (b m)),
            g x * ∏ m : Fin n, Real.sin ((k m : ℕ) * π * (x m - a m) / (b m - a m)) = 0) →
        g = 0
  | 0, a, b, _, g, horth => by
      have huniv : (univ.pi fun m : Fin 0 ↦ Ioo (a m) (b m)) = ({0} : Set (Fin 0 → ℝ)) := by
        ext x; simp [Subsingleton.elim x 0]
      have h0 := horth Fin.elim0
      simp only [huniv, Finset.univ_eq_empty, Finset.prod_empty, mul_one, integral_singleton,
        Measure.real] at h0
      have hvol : (volume : Measure (Fin 0 → ℝ)) {0} = 1 := by
        rw [show ({0} : Set (Fin 0 → ℝ)) = univ.pi fun _ ↦ Icc (0 : ℝ) 1 by
          ext x; simp [Subsingleton.elim x 0], volume_pi_pi]
        simp
      rw [hvol, ENNReal.toReal_one, one_smul] at h0
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (univ.pi fun m : Fin 0 ↦ Ioo (a m) (b m)))]
        with x hx
      rw [hx, Subsingleton.elim x 0]
      exact h0
  | n + 1, a, b, hab, g₀, horth => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod
          (volume : Measure (Fin n → ℝ))) := by
        rw [← Measure.volume_eq_prod]
        exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let S := univ.pi fun m : Fin (n + 1) ↦ Ioo (a m) (b m)
      let I₀ := Ioo (a 0) (b 0)
      let S' := univ.pi fun m : Fin n ↦ Ioo (a m.succ) (b m.succ)
      have heS : e ⁻¹' (I₀ ×ˢ S') = S := by
        ext x; simp only [mem_preimage, mem_prod, mem_univ_pi, S, I₀, S']
        exact ⟨fun ⟨h0, hs⟩ m ↦ Fin.cases h0 hs m, fun h ↦ ⟨h 0, fun m ↦ h m.succ⟩⟩
      have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      have hmp_res : MeasurePreserving e (volume.restrict S)
          ((volume.restrict I₀).prod (volume.restrict S')) := by
        rw [Measure.prod_restrict, ← heS]
        exact hmp.restrict_preimage (measurableSet_Ioo.prod
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo))
      have hmp_symm : MeasurePreserving e.symm
          ((volume.restrict I₀).prod (volume.restrict S')) (volume.restrict S) := by
        have hpre : e.symm ⁻¹' S = I₀ ×ˢ S' := by rw [← heS, preimage_preimage]; simp
        simpa only [hpre, ← Measure.prod_restrict] using hmp.symm.restrict_preimage hS_meas
      have : IsFiniteMeasure (volume.restrict I₀) :=
        isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have : IsFiniteMeasure (volume.restrict S') := isFiniteMeasure_restrict.2 (by
        rw [volume_pi_pi]
        exact (ENNReal.prod_lt_top fun _ _ ↦
          by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top).ne)
      have hm1 : ∀ k : {k : ℕ // 0 < k}, MemLp
          (fun t ↦ Real.sin ((k : ℕ) * π * (t - a 0) / (b 0 - a 0))) 2 (volume.restrict I₀) :=
        fun _ ↦ MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      have hm2 : ∀ k : Fin n → {k : ℕ // 0 < k}, MemLp
          (fun y : Fin n → ℝ ↦ ∏ m : Fin n,
            Real.sin ((k m : ℕ) * π * (y m - a m.succ) / (b m.succ - a m.succ))) 2
          (volume.restrict S') :=
        fun _ ↦ MemLp.of_bound
          ((Finset.measurable_prod Finset.univ fun m _ ↦ by fun_prop).aestronglyMeasurable) 1
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, Finset.abs_prod]; exact prod_abs_sin_le_one Finset.univ _)
      let b₁ : {k : ℕ // 0 < k} → Lp ℝ 2 (volume.restrict I₀) := fun k ↦ (hm1 k).toLp _
      let b₂ : (Fin n → {k : ℕ // 0 < k}) → Lp ℝ 2 (volume.restrict S') := fun k ↦ (hm2 k).toLp _
      have hb₁ : ∀ f : Lp ℝ 2 (volume.restrict I₀), (∀ k, inner ℝ (b₁ k) f = 0) → f = 0 := by
        intro f hfk
        have hf_oc : IntegrableOn f (Ioc (a 0) (b 0)) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioc (a 0) (b 0))) :=
            isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
          exact (show MemLp f 2 (volume.restrict (Ioc (a 0) (b 0))) by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f).integrable one_le_two
        have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_oc fun k hk ↦ by
          rw [intervalIntegral.integral_of_le (hab 0).le, integral_Ioc_eq_integral_Ioo]
          have hin := hfk ⟨k, hk⟩
          rw [L2.inner_def] at hin
          refine (integral_congr_ae ((hm1 ⟨k, hk⟩).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
          change f t * _ = inner ℝ (b₁ ⟨k, hk⟩ t) (f t)
          rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
        exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)
      have hb₂ : ∀ h : Lp ℝ 2 (volume.restrict S'), (∀ k, inner ℝ (b₂ k) h = 0) → h = 0 := by
        intro h hhk
        refine eq_zero_lp_pi_sin_fin n (fun m ↦ hab m.succ) h fun k ↦ ?_
        have hin := hhk k
        rw [L2.inner_def] at hin
        refine (integral_congr_ae ((hm2 k).coeFn_toLp.mono fun y hy ↦ ?_)).trans hin
        change h y * _ = inner ℝ (b₂ k y) (h y)
        rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]
      let G : Lp ℝ 2 ((volume.restrict I₀).prod (volume.restrict S')) :=
        Lp.compMeasurePreserving e.symm hmp_symm g₀
      have hG0 : G = 0 := eq_zero_prod_of_forall_inner_eq_zero hb₁ hb₂ fun k₀ k' ↦ by
        rw [L2.inner_def]
        have hae_b1 := Measure.quasiMeasurePreserving_fst
          (μ := volume.restrict I₀) (ν := volume.restrict S') |>.tendsto_ae.eventually
            (hm1 k₀).coeFn_toLp
        have hae_b2 := Measure.quasiMeasurePreserving_snd
          (μ := volume.restrict I₀) (ν := volume.restrict S') |>.tendsto_ae.eventually
            (hm2 k').coeFn_toLp
        have hae_prod : ⇑(Lp.prodMul (b₁ k₀) (b₂ k')) =ᵐ[(volume.restrict I₀).prod
            (volume.restrict S')] fun p ↦
              Real.sin ((k₀ : ℕ) * π * (p.1 - a 0) / (b 0 - a 0)) *
                ∏ m : Fin n, Real.sin ((k' m : ℕ) * π * (p.2 m - a m.succ) /
                  (b m.succ - a m.succ)) := by
          filter_upwards [Lp.coeFn_prodMul (b₁ k₀) (b₂ k'), hae_b1, hae_b2] with p hp h1 h2
          exact hp.trans (congrArg₂ (· * ·) h1 h2)
        have hint : ∫ p, inner ℝ (Lp.prodMul (b₁ k₀) (b₂ k') p) (G p)
            ∂((volume.restrict I₀).prod (volume.restrict S')) =
            ∫ p, g₀ (e.symm p) *
              (Real.sin ((k₀ : ℕ) * π * (p.1 - a 0) / (b 0 - a 0)) *
                ∏ m : Fin n, Real.sin ((k' m : ℕ) * π * (p.2 m - a m.succ) /
                  (b m.succ - a m.succ)))
            ∂((volume.restrict I₀).prod (volume.restrict S')) := by
          refine integral_congr_ae ?_
          filter_upwards [hae_prod, Lp.coeFn_compMeasurePreserving g₀ hmp_symm] with p hp hgp
          rw [RCLike.inner_apply, conj_trivial, hp, hgp, Function.comp_apply, mul_comm]
        rw [hint, ← hmp_res.integral_comp e.measurableEmbedding _, ← horth (Fin.cases k₀ k')]
        refine setIntegral_congr_fun hS_meas fun x _ ↦ ?_
        have hsymm : e.symm (e x) = x := e.symm_apply_apply x
        simp only [hsymm, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
        rfl
      have hg_back : Lp.compMeasurePreserving e hmp_res G = g₀ := by
        dsimp only [G]
        rw [← Lp.compMeasurePreserving_comp_apply g₀ hmp_symm hmp_res]
        have hid : e.symm ∘ e = id := funext e.symm_apply_apply
        simp only [hid, Lp.compMeasurePreserving_id_apply]
      exact hg_back ▸ by rw [hG0, map_zero]

private lemma eq_zero_lp_of_forall_setIntegral_mul_sin_eq_zero
    {a b : ι → ℝ} (hab : ∀ m, a m < b m) {Q_set : Set (EuclideanSpace ℝ ι)}
    (hQ : Q_set = {x : EuclideanSpace ℝ ι | ∀ m, a m < x m ∧ x m < b m})
    (g : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict Q_set))
    (horth : ∀ k : ι → {k : ℕ // 0 < k}, ∫ x in Q_set, g x * boxSineMode a b k x = 0) :
    g = 0 := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : EuclideanSpace ℝ ι ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ)
  have hmp_Φ : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι)
  let S_fin : Set (Fin (Fintype.card ι) → ℝ) :=
    univ.pi fun m ↦ Ioo (a (σ.symm m)) (b (σ.symm m))
  have hΦ_apply : ∀ (x : EuclideanSpace ℝ ι) (m : Fin (Fintype.card ι)), Φ x m = x (σ.symm m) :=
    fun x m ↦ by
      change MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ x.ofLp m = _
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hpre_Q : Φ ⁻¹' S_fin = Q_set := by
    rw [hQ]; ext x; simp only [mem_preimage, S_fin, mem_univ_pi, mem_Ioo, hΦ_apply, mem_ofPred_eq]
    exact ⟨fun h i ↦ by simpa using h (σ i), fun h m ↦ h (σ.symm m)⟩
  have hS_meas : MeasurableSet S_fin := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQ_meas : MeasurableSet Q_set := hpre_Q ▸ hS_meas.preimage Φ.measurable
  have hmp_res : MeasurePreserving Φ (volume.restrict Q_set) (volume.restrict S_fin) :=
    hpre_Q ▸ hmp_Φ.restrict_preimage hS_meas
  have hmp_symm : MeasurePreserving Φ.symm (volume.restrict S_fin) (volume.restrict Q_set) := by
    have hpre : Φ.symm ⁻¹' Q_set = S_fin := by rw [← hpre_Q, preimage_preimage]; simp
    simpa only [hpre] using hmp_Φ.symm.restrict_preimage hQ_meas
  let G := Lp.compMeasurePreserving Φ.symm hmp_symm g
  have hG0 : G = 0 := eq_zero_lp_pi_sin_fin _ (fun m ↦ hab (σ.symm m)) G fun k ↦ by
    have hae := Lp.coeFn_compMeasurePreserving g hmp_symm
    have hint : ∫ y in S_fin, G y *
          ∏ m, Real.sin ((k m : ℕ) * π * (y m - a (σ.symm m)) / (b (σ.symm m) - a (σ.symm m))) =
        ∫ y in S_fin, g (Φ.symm y) *
          ∏ m, Real.sin ((k m : ℕ) * π * (y m - a (σ.symm m)) / (b (σ.symm m) - a (σ.symm m))) :=
      integral_congr_ae (hae.mono fun y hy ↦ by
        dsimp only; rw [show G y = _ from hy, Function.comp_apply])
    rw [hint, ← hmp_res.integral_comp Φ.measurableEmbedding _, ← horth (fun i ↦ k (σ i))]
    refine setIntegral_congr_fun hQ_meas fun x _ ↦ ?_
    have hsymm : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
    simp only [hsymm, hΦ_apply, boxSineMode, boxSineFactor_apply]
    exact congrArg (g x * ·) ((σ.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ ↦ by simp))
  have hg_back : Lp.compMeasurePreserving Φ hmp_res G = g := by
    dsimp only [G]
    rw [← Lp.compMeasurePreserving_comp_apply g hmp_symm hmp_res]
    have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
    simp only [hid, Lp.compMeasurePreserving_id_apply]
  exact hg_back ▸ by rw [hG0, map_zero]

private lemma exists_w22_of_contDiff_two {Q : Opens (EuclideanSpace ℝ ι)}
    (hbdd : IsBounded (Q : Set (EuclideanSpace ℝ ι))) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContDiff ℝ 2 w) :
    ∃ W : Wkp (volume : Measure (EuclideanSpace ℝ ι)) Q 2 2,
      (Wkp.value 2 W : EuclideanSpace ℝ ι → ℝ) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
        (Q : Set (EuclideanSpace ℝ ι))] w ∧
      (Wkp.iteratedGradient 1 W : EuclideanSpace ℝ ι →
        IteratedGradient (EuclideanSpace ℝ ι) 1) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
          (Q : Set (EuclideanSpace ℝ ι))] iteratedGradientChain w 1 := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ ι)).restrict (Q : Set _)) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i w) 2
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict (Q : Set _)) := by
    intro i hi
    have hci : Continuous (iteratedFDeriv ℝ i w) :=
      hw.continuous_iteratedFDeriv (by exact_mod_cast hi)
    obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hci.continuousOn
    exact MemLp.of_bound (hci.continuousOn.aestronglyMeasurable Q.isOpen.measurableSet) M
      ((ae_restrict_iff' Q.isOpen.measurableSet).2 (Eventually.of_forall fun x hx ↦
        hM x (subset_closure hx)))
  obtain ⟨W, hW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn 2 hw.contDiffOn hmem
  exact ⟨W, hW, Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 W hw.contDiffOn hW⟩

private lemma setIntegral_sq_eq_norm_sq
    {Q : Opens (EuclideanSpace ℝ ι)} {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : μ = volume.restrict (Q : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 μ) :
    ∫ x in Q, (f x) ^ 2 = ‖f‖ ^ 2 := by
  subst hμ
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (f x) ^ 2 = ‖f x‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]

private def hsEntryCLM (i j : ι) : IteratedGradient (EuclideanSpace ℝ ι) 1 →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.basisFun ι ℝ j)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.basisFun ι ℝ i))

private lemma sq_hilbertSchmidtNorm_eq_sum_hsEntryCLM
    (T : IteratedGradient (EuclideanSpace ℝ ι) 1) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i : ι, ∑ j : ι, (hsEntryCLM i j T) ^ 2 := by
  rw [sq_hilbertSchmidtNorm_eq_sum T (EuclideanSpace.basisFun ι ℝ)]
  rfl

private def hsEntryLpL {α : Type*} [MeasurableSpace α] (μ : Measure α) (i j : ι) :
    Lp (IteratedGradient (EuclideanSpace ℝ ι) 1) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (hsEntryCLM i j).compLpL 2 μ

private lemma integrable_sq_hsEntryCLM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (H : Lp (IteratedGradient (EuclideanSpace ℝ ι) 1) 2 μ) (i j : ι) :
    Integrable (fun x ↦ (hsEntryCLM i j (H x)) ^ 2) μ := by
  refine ((Lp.memLp (hsEntryLpL μ i j H)).integrable_norm_pow (by norm_num)).congr ?_
  filter_upwards [(hsEntryCLM i j).coeFn_compLpL H] with x hx
  change ‖(hsEntryLpL μ i j H) x‖ ^ 2 = (hsEntryCLM i j (H x)) ^ 2
  rw [hsEntryLpL, hx, Real.norm_eq_abs, sq_abs]

private lemma integral_sq_hilbertSchmidtNorm_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (H : Lp (IteratedGradient (EuclideanSpace ℝ ι) 1) 2 μ) :
    ∫ x, (H x).hilbertSchmidtNorm ^ 2 ∂μ = ∑ i : ι, ∑ j : ι, ‖hsEntryLpL μ i j H‖ ^ 2 := by
  rw [funext fun x ↦ sq_hilbertSchmidtNorm_eq_sum_hsEntryCLM (H x),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_sq_hsEntryCLM H i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_sq_hsEntryCLM H i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (((hsEntryCLM i j).coeFn_compLpL H).mono fun x hx ↦ ?_)
  change (hsEntryCLM i j (H x)) ^ 2 = ‖(hsEntryLpL μ i j H) x‖ ^ 2
  rw [hsEntryLpL, hx, Real.norm_eq_abs, sq_abs]

private lemma norm_lp_sq_le_sum_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (H : Lp (IteratedGradient (EuclideanSpace ℝ ι) 1) 2 μ) :
    ‖H‖ ^ 2 ≤ ∑ i : ι, ∑ j : ι, ‖hsEntryLpL μ i j H‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_sq_hilbertSchmidtNorm_lp]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((H x).norm_le_hilbertSchmidtNorm (EuclideanSpace.basisFun ι ℝ).toHilbertBasis
        (by rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
            exact ENNReal.ofReal_ne_top)) 2)
  rw [funext fun x ↦ sq_hilbertSchmidtNorm_eq_sum_hsEntryCLM (H x)]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_sq_hsEntryCLM H i j

private lemma firstOrder_mem_of_denseRange
    {Q : Opens (EuclideanSpace ℝ ι)} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L_f : V →ₗ[ℝ] Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))}
    {T : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι))) →L[ℝ] Wkp (volume : Measure (EuclideanSpace ℝ ι)) Q 2 2}
    (hdense : DenseRange L_f)
    (hmem₀ : ∀ x : V, Wkp.firstOrder 1 (T (L_f x)) ∈ w1p0Submodule volume Q 2)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))) :
    Wkp.firstOrder 1 (T f) ∈ w1p0Submodule volume Q 2 := by
  have hc : Continuous (fun h : Lp ℝ 2 _ ↦ Wkp.firstOrder 1 (T h)) := by
    rw [show (fun h ↦ Wkp.firstOrder 1 (T h)) = ⇑((Wkp.firstOrderL 1).comp T) by
      ext h; rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply]]
    exact ((Wkp.firstOrderL 1).comp T).continuous
  exact hdense.induction_on f ((w1p0Submodule volume Q 2).isClosed.preimage hc) hmem₀

private lemma hsNorm_eq_of_denseRange
    {Q : Opens (EuclideanSpace ℝ ι)} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L_f : V →ₗ[ℝ] Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι))))
    (T : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι))) →L[ℝ] Wkp (volume : Measure (EuclideanSpace ℝ ι)) Q 2 2)
    (hdense : DenseRange L_f)
    (hhs₀ : ∀ x : V, ∫ z in Q, (Wkp.iteratedGradient 1 (T (L_f x)) z).hilbertSchmidtNorm ^ 2 =
      ∫ z in Q, (L_f x z) ^ 2)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))) :
    ∫ z in Q, (Wkp.iteratedGradient 1 (T f) z).hilbertSchmidtNorm ^ 2 =
      ∫ z in Q, (f z) ^ 2 ∧ ‖Wkp.iteratedGradient 1 (T f)‖ ≤ ‖f‖ := by
  have hD_cont : Continuous (fun h : Lp ℝ 2 _ ↦ Wkp.iteratedGradient 1 (T h)) := by
    rw [show (fun h ↦ Wkp.iteratedGradient 1 (T h)) = ⇑((Wkp.iteratedGradientL 1).comp T) by
      ext h; rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]]
    exact ((Wkp.iteratedGradientL 1).comp T).continuous
  have hclosed : IsClosed {h : Lp ℝ 2 _ | ∑ i : ι, ∑ j : ι,
      ‖hsEntryLpL ((volume : Measure (EuclideanSpace ℝ ι)).restrict (Q : Set _)) i j
        (Wkp.iteratedGradient 1 (T h))‖ ^ 2 = ‖h‖ ^ 2} := by
    refine isClosed_eq ?_ (continuous_norm.pow 2)
    fun_prop
  have hsum_eq : ∑ i : ι, ∑ j : ι,
      ‖hsEntryLpL ((volume : Measure (EuclideanSpace ℝ ι)).restrict (Q : Set _)) i j
        (Wkp.iteratedGradient 1 (T f))‖ ^ 2 = ‖f‖ ^ 2 :=
    hdense.induction_on f hclosed fun x ↦
      (integral_sq_hilbertSchmidtNorm_lp (Wkp.iteratedGradient 1 (T (L_f x)))).symm.trans
        ((hhs₀ x).trans (setIntegral_sq_eq_norm_sq rfl (L_f x)))
  exact ⟨by rw [integral_sq_hilbertSchmidtNorm_lp, setIntegral_sq_eq_norm_sq rfl]; exact hsum_eq,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((norm_lp_sq_le_sum_norm_sq (Wkp.iteratedGradient 1 (T f))).trans_eq hsum_eq)⟩

private lemma boxSineEigenvalue_pos [Nonempty ι] {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    (k : ι → {k : ℕ // 0 < k}) :
    0 < boxSineEigenvalue a b k := by
  obtain ⟨m₀⟩ := ‹Nonempty ι›
  refine Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  have hk0 : (0 : ℝ) < (k m₀ : ℕ) := Nat.cast_pos.2 (k m₀).property
  have hba : 0 < b m₀ - a m₀ := sub_pos.2 (hab m₀)
  positivity

private lemma memLp_boxSineMode (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) :
    MemLp (boxSineMode a b k) 2
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict
        (polyhedronBox a b : Set (EuclideanSpace ℝ ι))) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 (isBounded_polyhedronBox a b).measure_lt_top.ne
  refine MemLp.of_bound ((contDiff_boxSineMode a b k).continuous.aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, boxSineMode, Finset.abs_prod]
  exact prod_abs_sin_le_one Finset.univ _

private def boxSineModeLp (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι))) :=
  (memLp_boxSineMode a b k).toLp (boxSineMode a b k)

private lemma coeFn_boxSineModeLp (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) :
    (boxSineModeLp a b k : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k :=
  (memLp_boxSineMode a b k).coeFn_toLp

private def boxSineForcingLp (a b : ι → ℝ) (k : ι → {k : ℕ // 0 < k}) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι))) :=
  boxSineEigenvalue a b k • boxSineModeLp a b k

private lemma denseRange_finsupp_boxSineForcingLp [Nonempty ι] {a b : ι → ℝ}
    (hab : ∀ m, a m < b m) :
    DenseRange (Finsupp.linearCombination ℝ (boxSineForcingLp a b)) := by
  let L_f := Finsupp.linearCombination ℝ (boxSineForcingLp a b)
  rw [DenseRange, (LinearMap.coe_range L_f).symm, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  refine eq_zero_lp_of_forall_setIntegral_mul_sin_eq_zero hab (coe_polyhedronBox a b) g fun k ↦ ?_
  have hinner0 : ⟪boxSineForcingLp a b k, g⟫_ℝ = 0 :=
    hg _ ⟨Finsupp.single k 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
  rw [boxSineForcingLp, real_inner_smul_left, mul_eq_zero] at hinner0
  have hφg0 : ⟪boxSineModeLp a b k, g⟫_ℝ = 0 :=
    hinner0.resolve_left (boxSineEigenvalue_pos hab k).ne'
  rw [L2.inner_def] at hφg0
  refine (integral_congr_ae ((coeFn_boxSineModeLp a b k).mono fun x hx ↦ ?_)).trans hφg0
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private lemma inner_gradient_firstOrder_finsupp
    {Q : Opens (EuclideanSpace ℝ ι)} {M_idx : Type*}
    {f_mode : M_idx → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))}
    {W_mode : M_idx → Wkp volume Q 2 2}
    (hW_sol : ∀ (k : M_idx) (v : W1p0 volume Q 2),
      ⟪W1p.gradient (Wkp.firstOrder 1 (W_mode k)), W1p.gradient (v : W1p volume Q 2)⟫ =
        ⟪f_mode k, W1p.value (v : W1p volume Q 2)⟫)
    (α : M_idx →₀ ℝ) (v : W1p0 volume Q 2) :
    ⟪W1p.gradient (Wkp.firstOrder 1 (Finsupp.linearCombination ℝ W_mode α)),
      W1p.gradient (v : W1p volume Q 2)⟫ =
      ⟪Finsupp.linearCombination ℝ f_mode α, W1p.value (v : W1p volume Q 2)⟫ := by
  have h1 : W1p.gradient (Wkp.firstOrder 1 (Finsupp.linearCombination ℝ W_mode α)) =
      ∑ k ∈ α.support, α k • W1p.gradient (Wkp.firstOrder 1 (W_mode k)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Wkp.firstOrderL_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, map_smul, Wkp.firstOrderL_apply]
  rw [h1, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_left, hW_sol k v]

end BoxRegularityInternal

namespace PDE

section BoxRegularity

variable {ι : Type*} [Fintype ι]

section DecidableHelpers

variable [DecidableEq ι]

private lemma weakSolution_of_denseRange
    {Q : Opens (EuclideanSpace ℝ ι)} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L_f : V →ₗ[ℝ] Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))}
    {T : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι))) →L[ℝ] Wkp (volume : Measure (EuclideanSpace ℝ ι)) Q 2 2}
    (hdense : DenseRange L_f)
    (hsol₀ : ∀ (x : V) (v : W1p0 volume Q 2),
      ⟪W1p.gradient (Wkp.firstOrder 1 (T (L_f x))), W1p.gradient (v : W1p volume Q 2)⟫ =
        ⟪L_f x, W1p.value (v : W1p volume Q 2)⟫)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι))))
    (u_f : W1p0 volume Q 2) (hu_f : (u_f : W1p volume Q 2) = Wkp.firstOrder 1 (T f)) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u_f := by
  rw [isWeakSolutionDirichlet_iff]; intro v
  rw [← dirichletForcing_apply_eq_setIntegral, energyFormH1_one_zero_zero_eq_inner,
    dirichletForcing_apply, hu_f]
  have hc0 : Continuous (fun h : Lp ℝ 2 _ ↦ W1p.gradient (Wkp.firstOrder 1 (T h))) := by
    rw [show (fun h ↦ W1p.gradient (Wkp.firstOrder 1 (T h))) =
        ⇑(W1p.gradient.comp ((Wkp.firstOrderL 1).comp T)) by
      ext h; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.firstOrderL_apply]]
    exact (W1p.gradient.comp ((Wkp.firstOrderL 1).comp T)).continuous
  exact hdense.induction_on f
    (isClosed_eq (hc0.inner continuous_const) (continuous_id.inner continuous_const))
    fun x ↦ hsol₀ x v

private lemma neg_trace_iteratedGradient_ae_eq_of_isWeakSolutionDirichlet
    {Q : Opens (EuclideanSpace ℝ ι)}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (Q : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 volume Q 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (W : Wkp volume Q 2 2) (hW : Wkp.lowerOrder 1 W = (u : W1p volume Q 2)) :
    (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ ι)
      (Wkp.iteratedGradient 1 W x)) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
        (Q : Set (EuclideanSpace ℝ ι))] f := by
  have hloc : LocallyIntegrableOn (fun x ↦ -f x) Q volume :=
    (Lp.locallyIntegrableOn f (by norm_num)).neg
  have htr_neg : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ ι)
      (Wkp.iteratedGradient 1 W x)) =ᵐ[volume.restrict (Q : Set _)] fun x ↦ -f x := by
    refine (Wkp.forall_integral_laplacian_smul_value_eq_iff W hloc).1 fun φ ↦ ?_
    have hibp :=
      (W1p.hasWeakFDerivOn (u : W1p volume Q 2)).integral_laplacian_smul_eq_neg_integral_inner φ
    rw [show Wkp.value 2 W = W1p.value (u : W1p volume Q 2) by
      rw [← Wkp.value_lowerOrder_one, hW], hibp]
    have hgrad : energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Q 2)
        (W1p.ofTestFunctionₗ volume Q 2 φ) =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ ι → ℝ) x, W1p.gradient (u : W1p volume Q 2) x⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine (integral_congr_ae
        ((gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx ↦ ?_)).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
      · rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_one_apply]
        exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
      · simp [gradient, fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (φ.tsupport_subset hx')]
    have hrhs : ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (-f x) =
        -∫ x in Q, f x * (φ : EuclideanSpace ℝ ι → ℝ) x := by
      rw [show (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x • (-f x)) =
          fun x ↦ -(f x * (φ : EuclideanSpace ℝ ι → ℝ) x) by ext x; simp [smul_eq_mul, mul_comm],
        integral_neg, neg_inj]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [φ.zero_on_compl hx]).symm
    rw [hrhs, ← hu.energyFormH1_ofTestFunctionₗ φ, hgrad]
  filter_upwards [htr_neg] with x hx
  change -LinearMap.trace ℝ (EuclideanSpace ℝ ι) (Wkp.iteratedGradient 1 W x) = f x
  linarith

end DecidableHelpers

private lemma exists_w22_boxSineMode {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    (k : ι → {k : ℕ // 0 < k}) :
    ∃ W_k : Wkp volume (polyhedronBox a b) 2 2,
      (Wkp.value 2 W_k : EuclideanSpace ℝ ι → ℝ) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
        (polyhedronBox a b : Set (EuclideanSpace ℝ ι))] boxSineMode a b k ∧
      Wkp.firstOrder 1 W_k ∈ w1p0Submodule volume (polyhedronBox a b) 2 ∧
      ∀ v : W1p0 volume (polyhedronBox a b) 2,
        ⟪W1p.gradient (Wkp.firstOrder 1 W_k),
          W1p.gradient (v : W1p volume (polyhedronBox a b) 2)⟫ =
          ⟪boxSineForcingLp a b k, W1p.value (v : W1p volume (polyhedronBox a b) 2)⟫ := by
  classical
  have hQ_bdd := isBounded_polyhedronBox a b
  have hsmooth := contDiff_boxSineMode a b k
  obtain ⟨W_k, hval_k, -⟩ := exists_w22_of_contDiff_two hQ_bdd (hsmooth.of_le (by simp))
  obtain ⟨u_k, hu_val, hu_eq⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := polyhedronBox a b) hQ_bdd (hsmooth.of_le (by simp)).contDiffOn
    hsmooth.continuous.continuousOn (fun x hx ↦ boxSineMode_eq_zero_on_frontier hab k hx)
    (fun x _ ↦ laplacian_boxSineMode k x)
  have hfo_eq : Wkp.firstOrder 1 W_k = (u_k : W1p volume (polyhedronBox a b) 2) := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Wkp.value_firstOrder]
    exact hval_k.trans hu_val.symm
  refine ⟨W_k, hval_k, hfo_eq ▸ u_k.property, fun v ↦ ?_⟩
  rw [hfo_eq, ← energyFormH1_one_zero_zero_eq_inner, hu_eq v]
  have hval_uk : W1p.value (u_k : W1p volume (polyhedronBox a b) 2) = boxSineModeLp a b k := by
    apply Lp.ext
    exact hu_val.trans (coeFn_boxSineModeLp a b k).symm
  rw [hval_uk, boxSineForcingLp, real_inner_smul_left]

private lemma setIntegral_sq_hsNorm_finsupp_eq {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    {W_mode : (ι → {k : ℕ // 0 < k}) → Wkp volume (polyhedronBox a b) 2 2}
    (hW_val : ∀ k, (Wkp.value 2 (W_mode k) : EuclideanSpace ℝ ι → ℝ) =ᵐ[(volume : Measure
      (EuclideanSpace ℝ ι)).restrict (polyhedronBox a b : Set (EuclideanSpace ℝ ι))]
        boxSineMode a b k)
    (α : (ι → {k : ℕ // 0 < k}) →₀ ℝ) :
    ∫ z in polyhedronBox a b,
      (Wkp.iteratedGradient 1 (Finsupp.linearCombination ℝ W_mode α) z).hilbertSchmidtNorm ^ 2 =
    ∫ z in polyhedronBox a b, (Finsupp.linearCombination ℝ (boxSineForcingLp a b) α z) ^ 2 := by
  classical
  let Q := polyhedronBox a b
  let μ_Q := (volume : Measure (EuclideanSpace ℝ ι)).restrict (Q : Set (EuclideanSpace ℝ ι))
  have hQ_bdd := isBounded_polyhedronBox a b
  have : IsFiniteMeasure μ_Q := isFiniteMeasure_restrict.2 hQ_bdd.measure_lt_top.ne
  let w_α : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ k ∈ α.support, α k * boxSineMode a b k x
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w_α :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_boxSineMode a b k)
  have hpart_a :=
    setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_of_eq_zero_on_facets
      norm_polyhedronBoxNormal pairwise_ne_polyhedronBoxNormal (polyhedronBoxThreshold a b)
      (by rw [openPolyhedron_polyhedronBox]; exact hQ_bdd) (hw_smooth.of_le (by simp))
      fun _ x hx ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [boxSineMode_eq_zero_on_frontier hab k
          (by simpa only [openPolyhedron_polyhedronBox] using hx.1), mul_zero]
  rw [openPolyhedron_polyhedronBox] at hpart_a
  have hval_α : (Wkp.value 2 (Finsupp.linearCombination ℝ W_mode α) :
      EuclideanSpace ℝ ι → ℝ) =ᵐ[μ_Q] w_α := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hterm : ∀ k ∈ α.support, (Wkp.value 2 (α k • W_mode k) : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ_Q]
        fun x ↦ α k * boxSineMode a b k x := fun k _ ↦ by
      rw [Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul (α k) (Wkp.value 2 (W_mode k)), hW_val k] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [Wkp.value_finsetSum_ae 2 α.support (fun k ↦ α k • W_mode k),
      (Filter.eventually_all_finset α.support).2 hterm] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun k hk ↦ hx2 k hk)
  have hhess_α := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 _
    (hw_smooth.of_le (by simp)).contDiffOn hval_α
  have hΔ_wα : ∀ x : EuclideanSpace ℝ ι,
      Δ w_α x = -∑ k ∈ α.support, α k * (boxSineEigenvalue a b k * boxSineMode a b k x) := by
    intro x
    have hsum_Δ : ∀ s : Finset (ι → {k : ℕ // 0 < k}),
        Δ (fun y ↦ ∑ k ∈ s, α k * boxSineMode a b k y) x =
          ∑ k ∈ s, α k * Δ (boxSineMode a b k) x := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        have hd1 : ContDiffAt ℝ 2 (fun y ↦ α k * boxSineMode a b k y) x :=
          contDiffAt_const.mul ((contDiff_boxSineMode a b k).of_le (by simp)).contDiffAt
        have hd2 : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, α j * boxSineMode a b j y) x :=
          ContDiffAt.sum fun j _ ↦
            contDiffAt_const.mul ((contDiff_boxSineMode a b j).of_le (by simp)).contDiffAt
        have hsmul : Δ (fun y ↦ α k * boxSineMode a b k y) x =
            α k * Δ (boxSineMode a b k) x := by
          rw [show (fun y ↦ α k * boxSineMode a b k y) = α k • boxSineMode a b k by
            ext y; simp [Pi.smul_apply, smul_eq_mul],
            laplacian_smul (α k) ((contDiff_boxSineMode a b k).of_le (by simp)).contDiffAt,
            smul_eq_mul]
        rw [show (fun y ↦ ∑ j ∈ insert k s, α j * boxSineMode a b j y) =
            (fun y ↦ α k * boxSineMode a b k y) + fun y ↦ ∑ j ∈ s, α j * boxSineMode a b j y by
              ext y; simp [Finset.sum_insert hk],
          hd1.laplacian_add hd2, Finset.sum_insert hk, hsmul, ih]
    rw [hsum_Δ α.support, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [laplacian_boxSineMode]; ring
  have hLf_ae : (Finsupp.linearCombination ℝ (boxSineForcingLp a b) α :
      EuclideanSpace ℝ ι → ℝ) =ᵐ[μ_Q] fun x ↦ -Δ w_α x := by
    have hsum_f : Finsupp.linearCombination ℝ (boxSineForcingLp a b) α =
        ∑ k ∈ α.support, (α k * boxSineEigenvalue a b k) • boxSineModeLp a b k := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [boxSineForcingLp, smul_smul]
    rw [hsum_f]
    have hterm_f : ∀ k ∈ α.support,
        (((α k * boxSineEigenvalue a b k) • boxSineModeLp a b k : Lp ℝ 2 μ_Q) :
          EuclideanSpace ℝ ι → ℝ) =ᵐ[μ_Q]
            fun x ↦ α k * (boxSineEigenvalue a b k * boxSineMode a b k x) := fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (α k * boxSineEigenvalue a b k) (boxSineModeLp a b k),
        coeFn_boxSineModeLp a b k] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, mul_assoc]
    filter_upwards [Lp.coeFn_fun_finsetSum α.support
        (fun k ↦ (α k * boxSineEigenvalue a b k) • boxSineModeLp a b k),
      (Filter.eventually_all_finset α.support).2 hterm_f] with x hx1 hx2
    rw [hx1, hΔ_wα x, neg_neg]
    exact Finset.sum_congr rfl fun k hk ↦ hx2 k hk
  refine (integral_congr_ae (hhess_α.mono fun z hz ↦ ?_)).trans
    (hpart_a.trans (integral_congr_ae (hLf_ae.mono fun z hz ↦ by rw [hz, neg_sq])).symm)
  change (Wkp.iteratedGradient 1 _ z).hilbertSchmidtNorm ^ 2 = _
  rw [hz]

section NonemptyBox

variable [DecidableEq ι] [Nonempty ι]

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

private lemma exists_coercive_laplacian_polyhedronBox (a b : ι → ℝ) :
    ∃ (C : ℝ) (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
        (volume.restrict (polyhedronBox a b : Set (EuclideanSpace ℝ ι)))),
      0 < C ∧ (∀ w : W1p0 volume (polyhedronBox a b) 2,
        C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0
          (w : W1p volume (polyhedronBox a b) 2) (w : W1p volume (polyhedronBox a b) 2)) ∧
      IsCoercive (energyFormH1L0 hcoeff) := by
  let Q := polyhedronBox a b
  have hQ_fin : (volume : Measure (EuclideanSpace ℝ ι)) Q ≠ (∞ : ℝ≥0∞) :=
    (isBounded_polyhedronBox a b).measure_lt_top.ne
  have h1 := uniformlyEllipticOn_const_one_one (n := ι) (Q : Set (EuclideanSpace ℝ ι))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    let ⟨m₀⟩ := ‹Nonempty ι›; ⟨⟨EuclideanSpace.single m₀ 1, 0, by simp⟩⟩
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ (∞ : ℝ≥0∞) ∧ ∀ v : W1p0 volume Q 2,
      eLpNorm (W1p.value (v : W1p volume Q 2)) 2 (volume.restrict (Q : Set _)) ≤
        P * ‖W1p.gradient (v : W1p volume Q 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hQ_fin), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := volume) (p := 2)
        (q := 2) hQ_fin (by norm_num) (δ := 0) (by simp) (by rw [hfin]; positivity) v.property⟩
  have hPR : ∀ v : W1p0 volume Q 2,
      ‖W1p.value (v : W1p volume Q 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p volume Q 2)‖ :=
    fun v ↦ by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  have hC : 0 < 1 / (P.toReal ^ 2 + 1) := by positivity
  have hlower : ∀ w : W1p0 volume Q 2, 1 / (P.toReal ^ 2 + 1) * ‖w‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Q 2) (w : W1p volume Q 2) := fun w ↦
    h1.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ rfl) (gamma := 0) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) (hPR w)
  exact ⟨1 / (P.toReal ^ 2 + 1), hcoeff, hC, hlower, isCoercive_energyFormH1L0 hcoeff hC hlower⟩

/-- **Existence and uniqueness of the weak Dirichlet solution of `-Δ u = f` on an orthogonal
polyhedral box.** On `polyhedronBox a b` in `EuclideanSpace ℝ ι` (`[Nonempty ι]`),
every `f ∈ L²(polyhedronBox a b)` admits a unique weak solution `u ∈ W^{1,2}_0(polyhedronBox a b)`
of `-Δ u = f`. -/
theorem existsUnique_isWeakSolutionDirichlet_laplacian_polyhedronBox (a b : ι → ℝ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι)))) :
    ∃! u : W1p0 volume (polyhedronBox a b) 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u := by
  obtain ⟨_, hcoeff, _, _, hcoercive⟩ := exists_coercive_laplacian_polyhedronBox a b
  exact existsUnique_isWeakSolutionDirichlet hcoeff hcoercive f

private lemma exists_wkp_two_grisvard_polyhedronBox {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι)))) :
    ∃ W : Wkp volume (polyhedronBox a b) 2 2, ∃ u : W1p0 volume (polyhedronBox a b) 2,
      Wkp.lowerOrder 1 W = (u : W1p volume (polyhedronBox a b) 2) ∧
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u ∧
      (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (Wkp.iteratedGradient 1 W x)) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
          (polyhedronBox a b : Set (EuclideanSpace ℝ ι))] f ∧
      ∫ x in polyhedronBox a b, (Wkp.iteratedGradient 1 W x).hilbertSchmidtNorm ^ 2 =
        ∫ x in polyhedronBox a b, (f x) ^ 2 ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤ ‖f‖ := by
  let Q := polyhedronBox a b
  obtain ⟨C, _, hC, hlower, -⟩ := exists_coercive_laplacian_polyhedronBox a b
  choose W_mode hW_val hW_mem hW_sol using exists_w22_boxSineMode hab
  let L_f := Finsupp.linearCombination ℝ (boxSineForcingLp a b)
  let L_W := Finsupp.linearCombination ℝ W_mode
  have hdense : DenseRange L_f := denseRange_finsupp_boxSineForcingLp hab
  have hmem₀ : ∀ α, Wkp.firstOrder 1 (L_W α) ∈ w1p0Submodule volume Q 2 := fun α ↦ by
    have hmap : Wkp.firstOrder 1 (L_W α) =
        ∑ k ∈ α.support, α k • Wkp.firstOrder 1 (W_mode k) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Wkp.firstOrderL_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Wkp.firstOrderL_apply]
    rw [hmap, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hW_mem k))
  have hsol₀ := inner_gradient_firstOrder_finsupp hW_sol
  have hhs₀ := setIntegral_sq_hsNorm_finsupp_eq hab hW_val
  have hbound : ∀ α, ‖L_W α‖ ≤ (1 / C + 1) * ‖L_f α‖ := fun α ↦ by
    let u_α : W1p0 volume Q 2 :=
      ⟨Wkp.firstOrder 1 (L_W α), (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hmem₀ α)⟩
    have hsol_α : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (L_f α) u_α := by
      rw [isWeakSolutionDirichlet_iff]; intro v
      rw [← dirichletForcing_apply_eq_setIntegral, energyFormH1_one_zero_zero_eq_inner,
        dirichletForcing_apply]; exact hsol₀ α v
    have hlow_bound : ‖Wkp.lowerOrder 1 (L_W α)‖ ≤ ‖L_f α‖ / C := by
      have hb := norm_le_of_isWeakSolutionDirichlet hC hlower hsol_α
      rw [← Submodule.norm_coe] at hb
      change ‖Wkp.firstOrder 1 (L_W α)‖ ≤ ‖L_f α‖ / C at hb
      rwa [Wkp.firstOrder_one] at hb
    have hhess_bound : ‖Wkp.iteratedGradient 1 (L_W α)‖ ≤ ‖L_f α‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        ((norm_lp_sq_le_sum_norm_sq _).trans_eq
          ((integral_sq_hilbertSchmidtNorm_lp _).symm.trans
            ((hhs₀ α).trans (setIntegral_sq_eq_norm_sq rfl (L_f α)))))
    calc ‖L_W α‖
        ≤ ‖Wkp.lowerOrder 1 (L_W α)‖ + ‖Wkp.iteratedGradient 1 (L_W α)‖ :=
          Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (L_W α)
      _ ≤ ‖L_f α‖ / C + ‖L_f α‖ := add_le_add hlow_bound hhess_bound
      _ = (1 / C + 1) * ‖L_f α‖ := by ring
  let T := L_W.extendOfNorm L_f
  have hT_eq : ∀ α, T (L_f α) = L_W α := L_W.extendOfNorm_eq hdense ⟨1 / C + 1, hbound⟩
  let W := T f
  have hmem_f := firstOrder_mem_of_denseRange hdense (fun α ↦ by rw [hT_eq α]; exact hmem₀ α) f
  let u_f : W1p0 volume Q 2 :=
    ⟨Wkp.firstOrder 1 W, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hmem_f⟩
  have hlow_f : Wkp.lowerOrder 1 W = (u_f : W1p volume Q 2) := (Wkp.firstOrder_one W).symm
  have hsol_f : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u_f :=
    weakSolution_of_denseRange hdense (fun α v ↦ by rw [hT_eq α]; exact hsol₀ α v) f u_f rfl
  obtain ⟨hhs_f, hop_f⟩ := hsNorm_eq_of_denseRange L_f T hdense
    (fun α ↦ by rw [hT_eq α]; exact hhs₀ α) f
  exact ⟨W, u_f, hlow_f, hsol_f,
    neg_trace_iteratedGradient_ae_eq_of_isWeakSolutionDirichlet hsol_f W hlow_f, hhs_f, hop_f⟩

/-- **Global $H^2$ regularity and exact Miranda--Talenti--Grisvard equality on orthogonal
polyhedral boxes.** Let `Q = polyhedronBox a b` be a nonempty bounded open orthogonal box in
`EuclideanSpace ℝ ι` (`[Nonempty ι]`, `∀ m, a m < b m`), let `f ∈ L²(Q)`, and let `u ∈ W^{1,2}_0(Q)`
be a weak solution of `-Δ u = f` in `Q`. Then there exists a unique `W ∈ W^{2,2}(Q)` whose
first-order part `Wkp.lowerOrder 1 W` equals `u`. -/
theorem existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox
    {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 volume (polyhedronBox a b) 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    ∃! W : Wkp volume (polyhedronBox a b) 2 2,
      Wkp.lowerOrder 1 W = (u : W1p volume (polyhedronBox a b) 2) := by
  obtain ⟨W, u', hlow, hsol', -, -, -⟩ := exists_wkp_two_grisvard_polyhedronBox hab f
  have hu_eq : u' = u :=
    (existsUnique_isWeakSolutionDirichlet_laplacian_polyhedronBox a b f).unique hsol' hu
  refine ⟨W, hlow.trans (congrArg Subtype.val hu_eq), fun W' hW' ↦ ?_⟩
  exact Wkp.ext_lowerOrder 1 (hW'.trans (hlow.trans (congrArg Subtype.val hu_eq)).symm)

/-- **Strong Poisson equation and exact Miranda--Talenti--Grisvard $L^2$ Hessian--Laplacian
identity on orthogonal polyhedral boxes.** Under the hypotheses of
`existsUnique_wkp_two_of_isWeakSolutionDirichlet_polyhedronBox`, every `W ∈ W^{2,2}(Q)` with
`Wkp.lowerOrder 1 W = u` satisfies `-tr(H_W) = f` almost everywhere on `Q`,
`∫_Q ‖H_W(x)‖_HS^2 = ∫_Q f(x)^2`, and the operator-norm $L^2$ bound `‖H_W‖ ≤ ‖f‖`. -/
theorem neg_trace_iteratedGradient_ae_eq_and_setIntegral_sq_polyhedronBox
    {a b : ι → ℝ} (hab : ∀ m, a m < b m)
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ ι)).restrict
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 volume (polyhedronBox a b) 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (W : Wkp volume (polyhedronBox a b) 2 2)
    (hW : Wkp.lowerOrder 1 W = (u : W1p volume (polyhedronBox a b) 2)) :
    (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ ι)
      (Wkp.iteratedGradient 1 W x)) =ᵐ[(volume : Measure (EuclideanSpace ℝ ι)).restrict
        (polyhedronBox a b : Set (EuclideanSpace ℝ ι))] f ∧
    ∫ x in polyhedronBox a b, (Wkp.iteratedGradient 1 W x).hilbertSchmidtNorm ^ 2 =
      ∫ x in polyhedronBox a b, (f x) ^ 2 ∧
    ‖Wkp.iteratedGradient 1 W‖ ≤ ‖f‖ := by
  obtain ⟨W₀, u₀, hlow₀, hsol₀, htr₀, hhs₀, hop₀⟩ := exists_wkp_two_grisvard_polyhedronBox hab f
  have hu_eq : u₀ = u :=
    (existsUnique_isWeakSolutionDirichlet_laplacian_polyhedronBox a b f).unique hsol₀ hu
  have hWW₀ : W = W₀ :=
    Wkp.ext_lowerOrder 1 (hW.trans ((congrArg Subtype.val hu_eq).symm.trans hlow₀.symm))
  subst hWW₀
  exact ⟨htr₀, hhs₀, hop₀⟩

end NonemptyBox

end BoxRegularity

end PDE

end TauCeti

end
