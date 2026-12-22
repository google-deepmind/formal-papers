module

public import Mathlib.Data.Set.Card
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousStartSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Regular Multihomogeneous Systems: Morse--Sard Density and Exact Bézout Count

This module proves that regular square multihomogeneous polynomial systems are dense in
`MultiHomogSystem r d`, that any two regular systems are joined by a two-segment polygonal path
inside `RegularMultiHomogSystems r d`, and that every regular square multihomogeneous system has
finitely many multiprojective zeros with exact cardinality `multihomogBezoutBound r d`.

## Main results

* `PaperLib.AlgebraicGeometry.dense_regularMultiHomogSystems`: regular multihomogeneous systems
  are dense in `MultiHomogSystem r d`.
* `PaperLib.AlgebraicGeometry.exists_regular_two_segment_path`: any two regular multihomogeneous
  systems are connected by a two-segment path inside `RegularMultiHomogSystems r d`.
* `PaperLib.AlgebraicGeometry.ncard_multiProjZeroSet_eq_multihomogBezoutBound_of_mem_regular`:
  every regular square multihomogeneous system has finitely many multiprojective zeros of exact
  cardinality `multihomogBezoutBound r d`.

## References

* A. Morgan and A. Sommese, *"A homotopy for solving general polynomial systems that respects
  m-homogeneous structures"*, Applied Mathematics and Computation **24**(2) (1987), 101–113,
  `doi:10.1016/0096-3003(87)90062-2`.
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific, Hackensack, NJ, 2005, Chapter 8,
  ISBN `978-981-256-184-8`.
* Karthik Sheshadri, *A short proof of a quadratic lower bound on the border determinantal
  complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition*,
  arXiv:2606.11090 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MeasureTheory
open scoped Topology ContDiff

/-! ### 1. Chartwise incidence graph and Morse--Sard regularity -/

section SardRegularity

private def baseExp {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r) (w : Fin K → ℕ) :
    MultiHomogExp r w where
  exp l v := if v = idx l then ⟨w l, Nat.lt_succ_self _⟩ else ⟨0, Nat.succ_pos _⟩
  sum_eq l := by
    rw [Finset.sum_eq_single (idx l)]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h
      exact (h (Finset.mem_univ _)).elim

private abbrev RestExp {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r) (w : Fin K → ℕ) : Type :=
  {e : MultiHomogExp r w // e ≠ baseExp idx w}

private abbrev RestSystem {K R : ℕ} {r : Fin K → ℕ} (d : Fin R → Fin K → ℕ)
    (idx : MultiProjChart r) : Type :=
  ∀ j : Fin R, RestExp idx (d j) → ℂ

private def splitLinearEquiv {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    ((Fin R → ℂ) × RestSystem d idx) ≃ₗ[ℂ] MultiHomogSystem r d where
  toFun p j e := if h : e = baseExp idx (d j) then p.1 j else p.2 j ⟨e, h⟩
  invFun G := (fun j ↦ G j (baseExp idx (d j)), fun j e ↦ G j e.val)
  map_add' p q := by
    ext j e
    by_cases h : e = baseExp idx (d j) <;> simp [h]
  map_smul' a p := by
    ext j e
    by_cases h : e = baseExp idx (d j) <;> simp [h]
  left_inv p := by
    rcases p with ⟨c, g⟩
    ext j e
    · simp
    · simp [e.property]
  right_inv G := by
    ext j e
    by_cases h : e = baseExp idx (d j)
    · subst h; simp
    · simp [h]

private noncomputable def splitEquiv {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    ((Fin R → ℂ) × RestSystem d idx) ≃L[ℂ] MultiHomogSystem r d :=
  (splitLinearEquiv idx).toContinuousLinearEquiv

private def chartMonomial {K : ℕ} {r w : Fin K → ℕ} (idx : MultiProjChart r)
    (e : MultiHomogExp r w) (x : (Σ l : Fin K, Fin (r l)) → ℂ) : ℂ :=
  ∏ l : Fin K, ∏ v : Fin (r l + 1), (chartLift idx x l v) ^ (e.exp l v : ℕ)

private lemma chartMonomial_baseExp {K : ℕ} {r w : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    chartMonomial idx (baseExp idx w) x = 1 := by
  unfold chartMonomial baseExp
  refine Finset.prod_eq_one fun l _ ↦ Finset.prod_eq_one fun v _ ↦ ?_
  by_cases hv : v = idx l
  · subst hv
    simp
  · simp [hv]

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, ContDiff ℂ ∞ (f i)) :
    ContDiff ℂ ∞ fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have h1 : ContDiff ℂ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiff ℂ ∞ fun x ↦ ∏ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul h2

private lemma contDiff_chartMonomial {K : ℕ} {r w : Fin K → ℕ} (idx : MultiProjChart r)
    (e : MultiHomogExp r w) :
    ContDiff ℂ ∞ (chartMonomial idx e) := by
  unfold chartMonomial
  exact contDiff_finset_prod _ fun l _ ↦ contDiff_finset_prod _ fun v _ ↦
    (contDiff_chartLift_coord idx l v).pow _

private def evalRest {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (g : RestSystem d idx)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (j : Fin R) : ℂ :=
  ∑ e : RestExp idx (d j), g j e * chartMonomial idx e.val x

private lemma chartEval_splitEquiv {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (c : Fin R → ℂ) (g : RestSystem d idx)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (j : Fin R) :
    chartEval (splitEquiv idx (c, g)) idx x j = c j + evalRest idx g x j := by
  rw [chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (baseExp idx (d j)))]
  congr 1
  · change splitLinearEquiv idx (c, g) j (baseExp idx (d j)) *
      chartMonomial idx (baseExp idx (d j)) x = c j
    rw [chartMonomial_baseExp, mul_one]
    simp [splitLinearEquiv]
  · unfold evalRest
    change ∑ e ∈ Finset.univ.erase (baseExp idx (d j)),
        splitEquiv idx (c, g) j e * chartMonomial idx e x = _
    refine (Finset.sum_subtype (F := inferInstance) (Finset.univ.erase (baseExp idx (d j)))
      (p := fun e ↦ e ≠ baseExp idx (d j))
      (fun e ↦ by simp)
      (fun e ↦ splitEquiv idx (c, g) j e * chartMonomial idx e x)).trans ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change splitLinearEquiv idx (c, g) j e.val * chartMonomial idx e.val x = _
    simp [splitLinearEquiv, e.property]

private noncomputable def evalAtChartCLM {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    MultiHomogSystem r d →L[ℂ] (Fin R → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G ↦ chartEval G idx x
      map_add' := fun G₁ G₂ ↦ by
        ext j
        rw [Pi.add_apply, chartEval_eq, chartEval_eq, chartEval_eq, evalMultiHomog_eq,
          evalMultiHomog_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum,
          evalMultiHomogPoly_eq_sum, evalMultiHomogPoly_eq_sum]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a G ↦ by
        ext j
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, chartEval_eq, chartEval_eq,
          evalMultiHomog_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum,
          evalMultiHomogPoly_eq_sum]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] }

private lemma evalAtChartCLM_apply {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ) (G : MultiHomogSystem r d) :
    evalAtChartCLM idx x G = chartEval G idx x := rfl

private lemma surjective_evalAtChartCLM {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    Function.Surjective (evalAtChartCLM (d := d) idx x) := fun c ↦ by
  refine ⟨splitEquiv idx (c, 0), ?_⟩
  ext j
  rw [evalAtChartCLM_apply, chartEval_splitEquiv]
  simp [evalRest]

private noncomputable def graphMap {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) → MultiHomogSystem r d :=
  fun p ↦ splitEquiv idx (-evalRest idx p.2 p.1, p.2)

private lemma contDiff_evalRest_pair {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    ContDiff ℂ ∞
      (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦ evalRest idx p.2 p.1) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  unfold evalRest
  refine ContDiff.sum fun e _ ↦ ?_
  have h1 : ContDiff ℂ ∞ (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦ p.2 j e) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : RestExp idx (d j) ↦ ℂ) e).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j' : Fin R ↦ RestExp idx (d j') → ℂ) j).comp
        (ContinuousLinearMap.snd ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx)))).contDiff
  have h2 : ContDiff ℂ ∞
      (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦
        chartMonomial idx e.val p.1) :=
    (contDiff_chartMonomial idx e.val).comp contDiff_fst
  exact h1.mul h2

private lemma contDiff_graphMap {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    ContDiff ℂ ∞ (graphMap (d := d) idx) :=
  (splitEquiv idx).contDiff.comp ((contDiff_evalRest_pair idx).neg.prodMk contDiff_snd)

private lemma chartEval_graphMap {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) :
    chartEval (graphMap (d := d) idx p) idx p.1 = 0 := by
  ext j
  simp [graphMap, chartEval_splitEquiv]

private lemma eq_graphMap_of_chartEval_eq_zero {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) {G : MultiHomogSystem r d} {x : (Σ l : Fin K, Fin (r l)) → ℂ}
    (hz : chartEval G idx x = 0) :
    G = graphMap (d := d) idx (x, ((splitEquiv idx).symm G).2) := by
  set p := (splitEquiv idx).symm G
  have hG : G = splitEquiv idx (p.1, p.2) := by
    simp [p]
  have hc : p.1 = -evalRest idx p.2 x := by
    ext j
    have hj := congrFun hz j
    rw [hG, chartEval_splitEquiv] at hj
    exact eq_neg_of_add_eq_zero_left hj
  calc
    G = splitEquiv idx (p.1, p.2) := hG
    _ = splitEquiv idx (-evalRest idx p.2 x, p.2) := by rw [hc]
    _ = graphMap (d := d) idx (x, p.2) := rfl

private lemma evalAtChartCLM_comp_fderiv_graphMap {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (g : RestSystem d idx) :
    (evalAtChartCLM idx x).comp (fderiv ℂ (graphMap (d := d) idx) (x, g)) =
      -(fderiv ℂ (chartEval (graphMap (d := d) idx (x, g)) idx) x).comp
        (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx)) := by
  set G := graphMap (d := d) idx (x, g)
  have hcomp_deriv :
      HasFDerivAt (fun p ↦ evalAtChartCLM idx x (graphMap (d := d) idx p))
        ((evalAtChartCLM idx x).comp (fderiv ℂ (graphMap (d := d) idx) (x, g))) (x, g) :=
    (evalAtChartCLM idx x).hasFDerivAt.comp (x, g)
      ((contDiff_graphMap idx).differentiable (by simp) (x, g)).hasFDerivAt
  have hfun_eq :
      (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦
          evalAtChartCLM idx x (graphMap (d := d) idx p)) =
        fun p j ↦ ∑ e : RestExp idx (d j),
          p.2 j e * (chartMonomial idx e.val x - chartMonomial idx e.val p.1) := by
    ext p j
    rw [evalAtChartCLM_apply]
    unfold graphMap
    rw [chartEval_splitEquiv]
    unfold evalRest
    simp only [Pi.neg_apply, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hchart_sub :
      (fun y : (Σ l : Fin K, Fin (r l)) → ℂ ↦ chartEval G idx y) =
        fun y j ↦ (-evalRest idx g x j) +
          ∑ e : RestExp idx (d j), g j e * chartMonomial idx e.val y := by
    ext y j
    change chartEval (splitEquiv idx (-evalRest idx g x, g)) idx y j = _
    rw [chartEval_splitEquiv]
    rfl
  have hdirect :
      HasFDerivAt
        (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦
          fun j ↦ ∑ e : RestExp idx (d j),
            p.2 j e * (chartMonomial idx e.val x - chartMonomial idx e.val p.1))
        (-(fderiv ℂ (chartEval G idx) x).comp
          (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx)))
        (x, g) := by
    rw [hasFDerivAt_pi']
    intro j
    have hcoord_G :
        HasFDerivAt (fun y ↦ chartEval G idx y j)
          (∑ e : RestExp idx (d j),
            g j e • fderiv ℂ (chartMonomial idx e.val) x) x := by
      have hfn : (fun y ↦ chartEval G idx y j) =
          fun y ↦ (-evalRest idx g x j) +
            ∑ e : RestExp idx (d j), g j e * chartMonomial idx e.val y :=
        funext fun y ↦ congrFun (congrFun hchart_sub y) j
      rw [hfn]
      have hsum :
          HasFDerivAt (fun y ↦ ∑ e : RestExp idx (d j), g j e * chartMonomial idx e.val y)
            (∑ e : RestExp idx (d j), g j e • fderiv ℂ (chartMonomial idx e.val) x) x := by
        refine HasFDerivAt.fun_sum fun e _ ↦ ?_
        exact ((contDiff_chartMonomial idx e.val).differentiable
            (by simp) x).hasFDerivAt.const_mul _
      exact hsum.const_add (-evalRest idx g x j)
    have hproj_G :
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval G idx) x) =
          ∑ e : RestExp idx (d j), g j e • fderiv ℂ (chartMonomial idx e.val) x := by
      have hG_fd := ((contDiff_chartEval G idx).differentiable (by simp) x).hasFDerivAt
      have h1 : HasFDerivAt (fun y ↦ chartEval G idx y j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval G idx) x)) x :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).hasFDerivAt.comp x hG_fd
      exact h1.unique hcoord_G
    have hsum_pair :
        HasFDerivAt
          (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦
            ∑ e : RestExp idx (d j),
              p.2 j e * (chartMonomial idx e.val x - chartMonomial idx e.val p.1))
          (∑ e : RestExp idx (d j),
            g j e • (-(fderiv ℂ (chartMonomial idx e.val) x).comp
              (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx))))
          (x, g) := by
      refine HasFDerivAt.fun_sum fun e _ ↦ ?_
      have hfst : HasFDerivAt
          (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦ p.2 j e)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : RestExp idx (d j) ↦ ℂ) e).comp
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j' : Fin R ↦ RestExp idx (d j') → ℂ)
              j).comp
              (ContinuousLinearMap.snd ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx))))
          (x, g) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : RestExp idx (d j) ↦ ℂ) e).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j' : Fin R ↦ RestExp idx (d j') → ℂ)
            j).comp
            (ContinuousLinearMap.snd ℂ ((Σ l : Fin K, Fin (r l)) → ℂ)
              (RestSystem d idx)))).hasFDerivAt
      have hsnd : HasFDerivAt
          (fun p : ((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx ↦
            chartMonomial idx e.val x - chartMonomial idx e.val p.1)
          (-(fderiv ℂ (chartMonomial idx e.val) x).comp
            (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx)))
          (x, g) := by
        have hm0 := ((contDiff_chartMonomial idx e.val).differentiable (by simp) x).hasFDerivAt
        have hm := hm0.comp (x, g)
          (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ)
            (RestSystem d idx)).hasFDerivAt
        exact hm.const_sub (chartMonomial idx e.val x)
      simpa [Pi.mul_def, sub_self] using hfst.mul hsnd
    have hderiv_eq :
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (-(fderiv ℂ (chartEval G idx) x).comp
              (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx))) =
          ∑ e : RestExp idx (d j),
            g j e • (-(fderiv ℂ (chartMonomial idx e.val) x).comp
              (ContinuousLinearMap.fst ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) (RestSystem d idx))) := by
      apply ContinuousLinearMap.ext
      intro dp
      have hp := congrArg (fun L : ((Σ l : Fin K, Fin (r l)) → ℂ) →L[ℂ] ℂ ↦ L dp.1) hproj_G
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, neg_apply,
        ContinuousLinearMap.coe_fst', sum_apply, smul_apply, Pi.neg_apply, smul_neg,
        Finset.sum_neg_distrib] at hp ⊢
      rw [hp]
    rw [hderiv_eq]
    exact hsum_pair
  rw [hfun_eq] at hcomp_deriv
  exact hcomp_deriv.unique hdirect

private lemma exists_surjective_functional_annihilating_fderiv_graphMap {K R : ℕ}
    {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (g : RestSystem d idx)
    (hnsurj : ¬Function.Surjective (fderiv ℂ (chartEval (graphMap (d := d) idx (x, g)) idx) x)) :
    ∃ β : MultiHomogSystem r d →ₗ[ℂ] ℂ,
      Function.Surjective β ∧
      ∀ dp, β (fderiv ℝ (graphMap (d := d) idx) (x, g) dp) = 0 := by
  set L : ((Σ l : Fin K, Fin (r l)) → ℂ) →L[ℂ] (Fin R → ℂ) :=
    fderiv ℂ (chartEval (graphMap (d := d) idx (x, g)) idx) x
  set N : Submodule ℂ (Fin R → ℂ) := LinearMap.range L.toLinearMap
  have hN_lt : N < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hnsurj (LinearMap.range_eq_top.mp htop)
  have hq_nontriv : Nontrivial ((Fin R → ℂ) ⧸ N) := by
    obtain ⟨y, hy⟩ : ∃ y : Fin R → ℂ, y ∉ N := by
      by_contra hall
      push Not at hall
      exact hN_lt.ne (eq_top_iff.mpr fun y _ ↦ hall y)
    refine ⟨⟨N.mkQ y, 0, fun h ↦ hy ?_⟩⟩
    have hker : y ∈ LinearMap.ker N.mkQ := h
    rwa [Submodule.ker_mkQ] at hker
  have hq_pos : 0 < Module.finrank ℂ ((Fin R → ℂ) ⧸ N) := Module.finrank_pos
  let b := Module.finBasis ℂ ((Fin R → ℂ) ⧸ N)
  let α : (Fin R → ℂ) →ₗ[ℂ] ℂ := (b.coord ⟨0, hq_pos⟩).comp N.mkQ
  have hα_surj : Function.Surjective α := fun z ↦ by
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective N (b ⟨0, hq_pos⟩)
    refine ⟨z • w, ?_⟩
    simp [α, hw, b.coord_apply, b.repr_self]
  have hα_vanish : ∀ v, α (L v) = 0 := fun v ↦ by
    have hq0 : N.mkQ (L v) = 0 :=
      (LinearMap.mem_ker (f := N.mkQ)).mp (by rw [Submodule.ker_mkQ]; exact ⟨v, rfl⟩)
    simp [α, hq0]
  let β : MultiHomogSystem r d →ₗ[ℂ] ℂ := α.comp (evalAtChartCLM idx x).toLinearMap
  refine ⟨β, hα_surj.comp (surjective_evalAtChartCLM (d := d) idx x), fun dp ↦ ?_⟩
  have hreal : fderiv ℝ (graphMap (d := d) idx) (x, g) dp =
      fderiv ℂ (graphMap (d := d) idx) (x, g) dp := by
    have hcd := ((contDiff_graphMap idx).differentiable (by simp) (x, g)).hasFDerivAt
    have hres := hcd.restrictScalars ℝ
    exact congrArg (fun M ↦ M dp) hres.fderiv
  rw [hreal]
  have hev := congrArg (fun M : _ →L[ℂ] _ ↦ M dp)
    (evalAtChartCLM_comp_fderiv_graphMap idx x g)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_fst'] at hev
  change α (evalAtChartCLM idx x (fderiv ℂ (graphMap (d := d) idx) (x, g) dp)) = 0
  rw [hev, map_neg, hα_vanish dp.1, neg_zero]

private lemma not_surjective_fderiv_real_graphMap_of_not_surjective {K R : ℕ}
    {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (g : RestSystem d idx)
    (hnsurj : ¬Function.Surjective (fderiv ℂ (chartEval (graphMap (d := d) idx (x, g)) idx) x)) :
    ¬Function.Surjective (fderiv ℝ (graphMap (d := d) idx) (x, g)) := by
  obtain ⟨β, hβ_surj, hβ_zero⟩ :=
    exists_surjective_functional_annihilating_fderiv_graphMap idx x g hnsurj
  intro hsurj
  obtain ⟨G, hG⟩ := hβ_surj (1 : ℂ)
  obtain ⟨dp, hdp⟩ := hsurj G
  have h0 := hβ_zero dp
  rw [hdp, hG] at h0
  exact one_ne_zero h0

/-- **Density of regular multihomogeneous systems**: the set `RegularMultiHomogSystems r d` is
dense in `MultiHomogSystem r d`. -/
theorem dense_regularMultiHomogSystems {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ) :
    Dense (RegularMultiHomogSystems r d) := by
  borelize (MultiHomogSystem r d)
  have hsub : (RegularMultiHomogSystems r d)ᶜ ⊆
      ⋃ idx : MultiProjChart r,
        graphMap (d := d) idx ''
          {p | ¬Function.Surjective (fderiv ℝ (graphMap (d := d) idx) p)} := by
    intro G hG
    rw [Set.mem_compl_iff, mem_regularMultiHomogSystems_iff] at hG
    push Not at hG
    obtain ⟨p, hp0, hpnreg⟩ := hG
    obtain ⟨idx, x, rfl⟩ := exists_chartPoint_eq p
    have hch0 : chartEval G idx x = 0 := (isMultiProjZero_chartPoint_iff G idx x).mp hp0
    have hnsurj : ¬Function.Surjective (fderiv ℂ (chartEval G idx) x) := fun hsurj ↦
      hpnreg ((isRegularMultiProjZero_chartPoint_iff G idx x).mpr ⟨hch0, hsurj⟩)
    let g : RestSystem d idx := ((splitEquiv idx).symm G).2
    have hGeq : G = graphMap (d := d) idx (x, g) := eq_graphMap_of_chartEval_eq_zero idx hch0
    rw [hGeq] at hnsurj
    refine Set.mem_iUnion.mpr ⟨idx, (x, g), ?_, hGeq.symm⟩
    exact not_surjective_fderiv_real_graphMap_of_not_surjective idx x g hnsurj
  have hnull : Measure.addHaar (RegularMultiHomogSystems r d)ᶜ = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun idx ↦ ?_)
    exact ((contDiff_graphMap idx).restrict_scalars ℝ).addHaar_image_criticalPoints_eq_zero
      Measure.addHaar (by simp)
  have hint : interior (RegularMultiHomogSystems r d)ᶜ = ∅ :=
    Measure.interior_eq_empty_of_null hnull
  simpa using interior_eq_empty_iff_dense_compl.mp hint

private noncomputable def coneMap {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G₀ : MultiHomogSystem r d) (idx : MultiProjChart r) :
    ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) → MultiHomogSystem r d :=
  fun q ↦ G₀ + (q.1⁻¹ : ℝ) • (graphMap (d := d) idx q.2 - G₀)

private lemma contDiffAt_coneMap {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G₀ : MultiHomogSystem r d) (idx : MultiProjChart r)
    {q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx)} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (coneMap G₀ idx) q := by
  unfold coneMap
  have hinv : ContDiffAt ℝ ∞ (fun q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) ↦
      q.1⁻¹) q :=
    (contDiffAt_inv ℝ hq.ne').comp q contDiffAt_fst
  have hdiff : ContDiffAt ℝ ∞ (fun q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) ↦
      graphMap (d := d) idx q.2 - G₀) q :=
    (((contDiff_graphMap idx).restrict_scalars ℝ).contDiffAt.comp q contDiffAt_snd).sub
      contDiffAt_const
  exact contDiffAt_const.add (hinv.smul hdiff)

private lemma not_surjective_fderiv_coneMap_of_not_surjective {K R : ℕ}
    {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ} (G₀ : MultiHomogSystem r d)
    (idx : MultiProjChart r) (t : ℝ) (ht : 0 < t)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (g : RestSystem d idx)
    (hnsurj : ¬Function.Surjective (fderiv ℂ (chartEval (graphMap (d := d) idx (x, g)) idx) x)) :
    ¬Function.Surjective (fderiv ℝ (coneMap G₀ idx) (t, (x, g))) := by
  obtain ⟨β, hβ_surj, hβ_zero⟩ :=
    exists_surjective_functional_annihilating_fderiv_graphMap idx x g hnsurj
  let βR : MultiHomogSystem r d →ₗ[ℝ] ℂ := β.restrictScalars ℝ
  have hβR_surj : Function.Surjective βR := hβ_surj
  -- Compute the real Fréchet derivative of `coneMap G₀ idx` at `(t, (x, g))`.
  have hinv_f : HasFDerivAt
      (fun q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) ↦ q.1⁻¹)
      ((-(t ^ 2)⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ
        (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx)) (t, (x, g)) := by
    have h1 := (hasDerivAt_inv ht.ne').hasFDerivAt
    have h2 := h1.comp (t, (x, g))
      (ContinuousLinearMap.fst ℝ ℝ
        (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx)).hasFDerivAt
    have hd : (-(t ^ 2)⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ
          (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-(t ^ 2)⁻¹ : ℝ)).comp
          (ContinuousLinearMap.fst ℝ ℝ (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx)) := by
      apply ContinuousLinearMap.ext
      intro dq
      simp
      ring
    rw [hd]
    exact h2
  have hsub_f : HasFDerivAt
      (fun q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) ↦
        graphMap (d := d) idx q.2 - G₀)
      ((fderiv ℝ (graphMap (d := d) idx) (x, g)).comp (ContinuousLinearMap.snd ℝ _ _))
      (t, (x, g)) := by
    have h1 := (((contDiff_graphMap idx).restrict_scalars ℝ).differentiable (by simp)
      (x, g)).hasFDerivAt.comp (t, (x, g)) (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
    simpa using h1.sub (hasFDerivAt_const G₀ (t, (x, g)))
  have hcone_f : HasFDerivAt (coneMap G₀ idx)
      (t⁻¹ • ((fderiv ℝ (graphMap (d := d) idx) (x, g)).comp
          (ContinuousLinearMap.snd ℝ _ _)) +
        ((-(t ^ 2)⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ _ _).smulRight
          (graphMap (d := d) idx (x, g) - G₀)) (t, (x, g)) := by
    simpa [coneMap] using (hasFDerivAt_const G₀ (t, (x, g))).add (hinv_f.smul hsub_f)
  -- Show `βR (fderiv ℝ (coneMap G₀ idx) (t, (x, g)) dq) ∈ ℝ ∙ βR (graphMap idx (x, g) - G₀)`.
  set v₀ : ℂ := βR (graphMap (d := d) idx (x, g) - G₀)
  have hrange_le :
      ∀ dq, βR (fderiv ℝ (coneMap G₀ idx) (t, (x, g)) dq) ∈ Submodule.span ℝ ({v₀} : Set ℂ) := by
    intro dq
    rw [hcone_f.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      map_add, map_smul]
    have h0 : βR (fderiv ℝ (graphMap (d := d) idx) (x, g) dq.2) = 0 := hβ_zero dq.2
    rw [h0, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
  intro hsurj
  have htop : Submodule.span ℝ ({v₀} : Set ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨G, rfl⟩ := hβR_surj z
    obtain ⟨dq, rfl⟩ := hsurj G
    exact hrange_le dq
  by_cases hv : v₀ = 0
  · have h1 : (1 : ℂ) ∈ Submodule.span ℝ ({v₀} : Set ℂ) := htop ▸ Submodule.mem_top
    rw [hv, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    simp at ha
  · have hmem : Complex.I * v₀ ∈ Submodule.span ℝ ({v₀} : Set ℂ) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hEq : (a : ℂ) = Complex.I :=
      mul_right_cancel₀ hv (by simpa [Complex.real_smul] using ha)
    have him := congrArg Complex.im hEq
    simp at him

private lemma addHaar_coneMap_critical_eq_zero {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    [MeasurableSpace (MultiHomogSystem r d)] [BorelSpace (MultiHomogSystem r d)]
    (Gbase : MultiHomogSystem r d) (idx : MultiProjChart r) :
    Measure.addHaar (coneMap Gbase idx ''
      ({q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) | 0 < q.1} ∩
        {q | ¬Function.Surjective (fderiv ℝ (coneMap Gbase idx) q)})) = 0 :=
  TauCeti.addHaar_image_criticalPoints_eq_zero
    (f := coneMap Gbase idx)
    (U := {q : ℝ × (((Σ l : Fin K, Fin (r l)) → ℂ) × RestSystem d idx) | 0 < q.1})
    (n := ∞) Measure.addHaar (fun _ hq ↦ contDiffAt_coneMap Gbase idx hq)
    (WithTop.coe_le_coe.mpr le_top)

/-- **Two-segment path-connectedness of regular multihomogeneous systems**: any two systems
`G₀, G₁ ∈ RegularMultiHomogSystems r d` can be connected via a third system `W` such that both
closed line segments `[G₀, W]` and `[G₁, W]` lie entirely inside `RegularMultiHomogSystems r d`. -/
theorem exists_regular_two_segment_path {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    {G₀ G₁ : MultiHomogSystem r d}
    (hG₀ : G₀ ∈ RegularMultiHomogSystems r d) (hG₁ : G₁ ∈ RegularMultiHomogSystems r d) :
    ∃ W : MultiHomogSystem r d,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • G₀ + t • W ∈ RegularMultiHomogSystems r d) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • G₁ + t • W ∈ RegularMultiHomogSystems r d) := by
  borelize (MultiHomogSystem r d)
  let Bad (Gbase : MultiHomogSystem r d) : Set (MultiHomogSystem r d) :=
    {W | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • Gbase + t • W ∉ RegularMultiHomogSystems r d}
  have hBad_null : ∀ Gbase ∈ RegularMultiHomogSystems r d, Measure.addHaar (Bad Gbase) = 0 := by
    intro Gbase hGbase
    have hsub : Bad Gbase ⊆
        ⋃ idx : MultiProjChart r,
          coneMap Gbase idx ''
            ({q | 0 < q.1} ∩ {q | ¬Function.Surjective (fderiv ℝ (coneMap Gbase idx) q)}) := by
      rintro W ⟨t, ht, hGt_nreg⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun ht0 ↦ by
        rw [← ht0] at hGt_nreg
        simp [hGbase] at hGt_nreg
      set Gt := (1 - t) • Gbase + t • W
      rw [mem_regularMultiHomogSystems_iff] at hGt_nreg
      push Not at hGt_nreg
      obtain ⟨p, hp0, hpnreg⟩ := hGt_nreg
      obtain ⟨idx, x, rfl⟩ := exists_chartPoint_eq p
      have hch0 : chartEval Gt idx x = 0 := (isMultiProjZero_chartPoint_iff Gt idx x).mp hp0
      have hnsurj : ¬Function.Surjective (fderiv ℂ (chartEval Gt idx) x) := fun hsurj ↦
        hpnreg ((isRegularMultiProjZero_chartPoint_iff Gt idx x).mpr ⟨hch0, hsurj⟩)
      let g : RestSystem d idx := ((splitEquiv idx).symm Gt).2
      have hGteq : Gt = graphMap (d := d) idx (x, g) := eq_graphMap_of_chartEval_eq_zero idx hch0
      rw [hGteq] at hnsurj
      have hWeq : coneMap Gbase idx (t, (x, g)) = W := by
        unfold coneMap
        rw [← hGteq]
        have hdiff : Gt - Gbase = t • (W - Gbase) := by
          simp only [Gt, sub_smul, one_smul, smul_sub]
          abel
        rw [hdiff, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
      exact Set.mem_iUnion.mpr ⟨idx, (t, (x, g)),
        ⟨ht_pos, not_surjective_fderiv_coneMap_of_not_surjective Gbase idx t ht_pos x g hnsurj⟩,
        hWeq⟩
    exact measure_mono_null hsub (measure_iUnion_null fun idx ↦
      addHaar_coneMap_critical_eq_zero Gbase idx)
  have hunion_null : Measure.addHaar (Bad G₀ ∪ Bad G₁) = 0 :=
    measure_union_null (hBad_null G₀ hG₀) (hBad_null G₁ hG₁)
  have hdense : Dense (Bad G₀ ∪ Bad G₁)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (Measure.interior_eq_empty_of_null hunion_null)
  obtain ⟨W, hW, _⟩ := hdense.exists_mem_open isOpen_univ Set.univ_nonempty
  refine ⟨W, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_contra hnot
    exact hW (Or.inl ⟨t, ht, hnot⟩)
  · by_contra hnot
    exact hW (Or.inr ⟨t, ht, hnot⟩)

end SardRegularity

/-! ### 2. Local constancy of the regular multiprojective zero count -/

section LocalConstancy

private def sphereProj {K : ℕ} {r : Fin K → ℕ} (u : UnitSphereProd r) : MultiProj r :=
  toMultiProj (sphereToNonzero u)

private def sphereChartOpen {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r) :
    Set (UnitSphereProd r) :=
  {u | ∀ l : Fin K, (u l).val (idx l) ≠ 0}

private noncomputable def sphereToChart {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (u : UnitSphereProd r) : (Σ l : Fin K, Fin (r l)) → ℂ :=
  fun ⟨l, v⟩ ↦ ((u l).val (idx l))⁻¹ * (u l).val ((idx l).succAbove v)

private lemma isOpen_sphereChartOpen {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r) :
    IsOpen (sphereChartOpen idx) := by
  have hEq : sphereChartOpen idx =
      ⋂ l : Fin K, (fun u : UnitSphereProd r ↦ (u l).val (idx l)) ⁻¹' {0}ᶜ := by
    ext u; simp [sphereChartOpen]
  rw [hEq]
  exact isOpen_iInter_of_finite fun l ↦
    isOpen_compl_singleton.preimage
      ((continuous_apply (idx l)).comp (continuous_subtypeVal.comp (continuous_apply l)))

private lemma continuousAt_sphereToChart {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    {u : UnitSphereProd r} (hu : u ∈ sphereChartOpen idx) :
    ContinuousAt (sphereToChart idx) u := by
  refine continuousAt_pi.mpr fun ⟨l, v⟩ ↦ ?_
  have h1 : Continuous (fun w : UnitSphereProd r ↦ (w l).val (idx l)) :=
    (continuous_apply (idx l)).comp (continuous_subtypeVal.comp (continuous_apply l))
  have h2 : Continuous (fun w : UnitSphereProd r ↦ (w l).val ((idx l).succAbove v)) :=
    (continuous_apply ((idx l).succAbove v)).comp
      (continuous_subtypeVal.comp (continuous_apply l))
  exact (h1.continuousAt.inv₀ (hu l)).mul h2.continuousAt

private lemma chartPoint_sphereToChart {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    {u : UnitSphereProd r} (hu : u ∈ sphereChartOpen idx) :
    chartPoint idx (sphereToChart idx u) = sphereProj u := by
  rw [chartPoint_eq_toMultiProj, sphereProj, toMultiProj_eq_iff]
  intro l
  refine ⟨(u l).val (idx l), hu l, ?_⟩
  ext i
  rw [sphereToNonzero_val, Pi.smul_apply, smul_eq_mul, chartNonzero_val]
  refine Fin.succAboveCases (idx l) ?_ ?_ i
  · simp
  · intro v
    simp [sphereToChart, mul_inv_cancel_left₀ (hu l)]

private lemma preimage_sphereProj_image_chartPoint {K : ℕ} {r : Fin K → ℕ}
    (idx : MultiProjChart r) (B : Set ((Σ l : Fin K, Fin (r l)) → ℂ)) :
    sphereProj ⁻¹' (chartPoint idx '' B) =
      sphereChartOpen idx ∩ sphereToChart idx ⁻¹' B := by
  ext u
  constructor
  · rintro ⟨x, hxB, hpt⟩
    have hrel : ∀ l : Fin K, ∃ c : ℂ, c ≠ 0 ∧ (u l).val = c • chartLift idx x l := by
      have h := (toMultiProj_eq_iff (chartNonzero idx x) (sphereToNonzero u)).mp
        (by simpa [chartPoint_eq_toMultiProj, sphereProj] using hpt)
      simpa [chartNonzero_val, sphereToNonzero_val] using h
    have hu : u ∈ sphereChartOpen idx := fun l ↦ by
      obtain ⟨c, hc, hce⟩ := hrel l
      have h1 := congrFun hce (idx l)
      simp only [Pi.smul_apply, smul_eq_mul, chartLift_apply_same, mul_one] at h1
      rw [h1]
      exact hc
    have hxeq : sphereToChart idx u = x := by
      apply chartPoint_injective idx
      rw [chartPoint_sphereToChart idx hu]
      exact hpt.symm
    exact ⟨hu, by change sphereToChart idx u ∈ B; rwa [hxeq]⟩
  · rintro ⟨hu, hxB⟩
    exact ⟨sphereToChart idx u, hxB, chartPoint_sphereToChart idx hu⟩

private lemma isOpen_preimage_sphereProj_image_chartPoint {K : ℕ} {r : Fin K → ℕ}
    (idx : MultiProjChart r) {B : Set ((Σ l : Fin K, Fin (r l)) → ℂ)} (hB : IsOpen B) :
    IsOpen (sphereProj ⁻¹' (chartPoint idx '' B)) := by
  rw [preimage_sphereProj_image_chartPoint, isOpen_iff_mem_nhds]
  rintro u ⟨hu_open, huB⟩
  exact Filter.inter_mem ((isOpen_sphereChartOpen idx).mem_nhds hu_open)
    ((continuousAt_sphereToChart idx hu_open).preimage_mem_nhds (hB.mem_nhds huB))

private lemma compactSpace_unitSphereProd {K : ℕ} (r : Fin K → ℕ) :
    CompactSpace (UnitSphereProd r) := by
  have : ∀ l : Fin K, CompactSpace (Metric.sphere (0 : Fin (r l + 1) → ℂ) 1) := fun l ↦
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Fin (r l + 1) → ℂ) 1)
  exact Pi.compactSpace

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma continuous_finset_prod' {α ι M : Type*} [TopologicalSpace α] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = f a * fun x ↦ ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

private lemma continuous_evalMultiHomog_pair {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ} :
    Continuous
      (fun p : MultiHomogSystem r d × (∀ l : Fin K, Fin (r l + 1) → ℂ) ↦
        evalMultiHomog p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_
  simp_rw [evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
  refine continuous_finset_sum' _ fun e _ ↦ ?_
  have h1 : Continuous
      (fun p : MultiHomogSystem r d × (∀ l : Fin K, Fin (r l + 1) → ℂ) ↦ p.1 j e) :=
    (continuous_apply e).comp ((continuous_apply j).comp continuous_fst)
  have h2 : Continuous
      (fun p : MultiHomogSystem r d × (∀ l : Fin K, Fin (r l + 1) → ℂ) ↦
        ∏ l : Fin K, ∏ v : Fin (r l + 1), (p.2 l v) ^ (e.exp l v : ℕ)) :=
    continuous_finset_prod' _ fun l _ ↦ continuous_finset_prod' _ fun v _ ↦
      (((continuous_apply v).comp ((continuous_apply l).comp continuous_snd)).pow _)
  exact h1.mul h2

private lemma contDiff_paramChartEval {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) :
    ContDiff ℂ ∞
      (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
        chartEval p.1 idx p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  simp_rw [chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
  refine ContDiff.sum fun e _ ↦ ?_
  have h1 : ContDiff ℂ ∞
      (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦ p.1 j e) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiHomogExp r (d j) ↦ ℂ) e).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j' : Fin R ↦ MultiHomogExp r (d j') → ℂ)
        j).comp
        (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
          ((Σ l : Fin K, Fin (r l)) → ℂ)))).contDiff
  have h2 : ContDiff ℂ ∞
      (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
        chartMonomial idx e p.2) :=
    (contDiff_chartMonomial idx e).comp contDiff_snd
  exact h1.mul h2

private lemma hasFDerivAt_paramChartEval {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (idx : MultiProjChart r) (G₀ : MultiHomogSystem r d)
    (x₀ : (Σ l : Fin K, Fin (r l)) → ℂ) :
    HasFDerivAt
      (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
        chartEval p.1 idx p.2)
      ((evalAtChartCLM idx x₀).comp
          (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d) ((Σ l : Fin K, Fin (r l)) → ℂ)) +
        (fderiv ℂ (chartEval G₀ idx) x₀).comp
          (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d) ((Σ l : Fin K, Fin (r l)) → ℂ)))
      (G₀, x₀) := by
  rw [hasFDerivAt_pi']
  intro j
  have hcoord_G₀ :
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
          (fderiv ℂ (chartEval G₀ idx) x₀) =
        ∑ e : MultiHomogExp r (d j), G₀ j e • fderiv ℂ (chartMonomial idx e) x₀ := by
    have h1 : HasFDerivAt (fun x ↦ chartEval G₀ idx x j)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
          (fderiv ℂ (chartEval G₀ idx) x₀)) x₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).hasFDerivAt.comp x₀
        ((contDiff_chartEval G₀ idx).differentiable (by simp) x₀).hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ chartEval G₀ idx x j)
        (∑ e : MultiHomogExp r (d j), G₀ j e • fderiv ℂ (chartMonomial idx e) x₀) x₀ := by
      have hfn : (fun x ↦ chartEval G₀ idx x j) =
          fun x ↦ ∑ e : MultiHomogExp r (d j), G₀ j e * chartMonomial idx e x := funext fun x ↦ by
        rw [chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
        rfl
      rw [hfn]
      refine HasFDerivAt.fun_sum fun e _ ↦ ?_
      exact ((contDiff_chartMonomial idx e).differentiable (by simp) x₀).hasFDerivAt.const_mul _
    exact h1.unique h2
  have hsum :
      HasFDerivAt
        (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
          ∑ e : MultiHomogExp r (d j), p.1 j e * chartMonomial idx e p.2)
        (∑ e : MultiHomogExp r (d j),
          (G₀ j e • ((fderiv ℂ (chartMonomial idx e) x₀).comp
              (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
                ((Σ l : Fin K, Fin (r l)) → ℂ))) +
            chartMonomial idx e x₀ •
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiHomogExp r (d j) ↦ ℂ) e).comp
                ((ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun j' : Fin R ↦ MultiHomogExp r (d j') → ℂ) j).comp
                  (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
                    ((Σ l : Fin K, Fin (r l)) → ℂ)))))) (G₀, x₀) := by
    refine HasFDerivAt.fun_sum fun e _ ↦ ?_
    have h1 : HasFDerivAt
        (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦ p.1 j e)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiHomogExp r (d j) ↦ ℂ) e).comp
          ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun j' : Fin R ↦ MultiHomogExp r (d j') → ℂ) j).comp
            (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
              ((Σ l : Fin K, Fin (r l)) → ℂ)))) (G₀, x₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiHomogExp r (d j) ↦ ℂ) e).comp
        ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun j' : Fin R ↦ MultiHomogExp r (d j') → ℂ) j).comp
          (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
            ((Σ l : Fin K, Fin (r l)) → ℂ)))).hasFDerivAt
    have h2 : HasFDerivAt
        (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
          chartMonomial idx e p.2)
        ((fderiv ℂ (chartMonomial idx e) x₀).comp
          (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
            ((Σ l : Fin K, Fin (r l)) → ℂ))) (G₀, x₀) := by
      have hm := ((contDiff_chartMonomial idx e).differentiable (by simp) x₀).hasFDerivAt
      exact hm.comp (G₀, x₀)
        (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
          ((Σ l : Fin K, Fin (r l)) → ℂ)).hasFDerivAt
    exact h1.mul h2
  have hfn_p : (fun p : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) ↦
      chartEval p.1 idx p.2 j) =
      fun p ↦ ∑ e : MultiHomogExp r (d j), p.1 j e * chartMonomial idx e p.2 :=
    funext fun p ↦ by rw [chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]; rfl
  rw [hfn_p]
  have hd :
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
          ((evalAtChartCLM idx x₀).comp
              (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d) ((Σ l : Fin K, Fin (r l)) → ℂ)) +
            (fderiv ℂ (chartEval G₀ idx) x₀).comp
              (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
                ((Σ l : Fin K, Fin (r l)) → ℂ))) =
        ∑ e : MultiHomogExp r (d j),
          (G₀ j e • ((fderiv ℂ (chartMonomial idx e) x₀).comp
              (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
                ((Σ l : Fin K, Fin (r l)) → ℂ))) +
            chartMonomial idx e x₀ •
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiHomogExp r (d j) ↦ ℂ) e).comp
                ((ContinuousLinearMap.proj (R := ℂ)
                  (φ := fun j' : Fin R ↦ MultiHomogExp r (d j') → ℂ) j).comp
                  (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
                    ((Σ l : Fin K, Fin (r l)) → ℂ))))) := by
    apply ContinuousLinearMap.ext
    intro dp
    have hp := congrArg (fun L : ((Σ l : Fin K, Fin (r l)) → ℂ) →L[ℂ] ℂ ↦ L dp.2) hcoord_G₀
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sum_apply, smul_apply,
      Pi.add_apply, Finset.sum_add_distrib, smul_eq_mul] at hp ⊢
    rw [hp, add_comm]
    congr 1
    rw [evalAtChartCLM_apply, chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  rw [hd]
  exact hsum

private lemma exists_unique_zero_near_regular {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (hcard : R = ∑ l : Fin K, r l) (G₀ : MultiHomogSystem r d) (idx : MultiProjChart r)
    (x₀ : (Σ l : Fin K, Fin (r l)) → ℂ) (hz : chartEval G₀ idx x₀ = 0)
    (hsurj : Function.Surjective (fderiv ℂ (chartEval G₀ idx) x₀))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε > 0, ε ≤ ε₀ ∧ ∃ δ > 0, ∀ G ∈ Metric.ball G₀ δ,
      ∃! x, x ∈ Metric.ball x₀ ε ∧ chartEval G idx x = 0 := by
  set L : ((Σ l : Fin K, Fin (r l)) → ℂ) →L[ℂ] (Fin R → ℂ) := fderiv ℂ (chartEval G₀ idx) x₀
  have hfin : Module.finrank ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) = Module.finrank ℂ (Fin R → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp [hcard]
  have hbij : Function.Bijective L.toLinearMap := by
    refine ⟨?_, hsurj⟩
    have hbal := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin] at hbal
    have hker0 : Module.finrank ℂ (LinearMap.ker L.toLinearMap) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  let Leq : ((Σ l : Fin K, Fin (r l)) → ℂ) ≃L[ℂ] (Fin R → ℂ) :=
    (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  let Ψ : MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ) →
      MultiHomogSystem r d × (Fin R → ℂ) :=
    fun p ↦ (p.1, chartEval p.1 idx p.2)
  let DΨlin : (MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ)) ≃ₗ[ℂ]
      (MultiHomogSystem r d × (Fin R → ℂ)) :=
    { toFun := fun dp ↦ (dp.1, evalAtChartCLM idx x₀ dp.1 + L dp.2)
      invFun := fun dq ↦ (dq.1, Leq.symm (dq.2 - evalAtChartCLM idx x₀ dq.1))
      map_add' := fun a b ↦ by
        ext <;> simp [map_add]
        ring
      map_smul' := fun c a ↦ by
        ext <;> simp [map_smul]
      left_inv := fun ⟨dG, dx⟩ ↦ by
        ext
        · rfl
        · have hL : L dx = Leq dx := rfl
          simp [hL]
      right_inv := fun ⟨dG, dy⟩ ↦ by
        ext
        · rfl
        · have hL : ∀ v, L v = Leq v := fun _ ↦ rfl
          simp [hL] }
  let DΨ : (MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ)) ≃L[ℂ]
      (MultiHomogSystem r d × (Fin R → ℂ)) :=
    DΨlin.toContinuousLinearEquiv
  have hΨ_fderiv : HasFDerivAt Ψ (DΨ : _ →L[ℂ] _) (G₀, x₀) := by
    have h1 := (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d)
      ((Σ l : Fin K, Fin (r l)) → ℂ)).hasFDerivAt (x := (G₀, x₀))
    have h2 := hasFDerivAt_paramChartEval idx G₀ x₀
    have hd : (DΨ : (MultiHomogSystem r d × ((Σ l : Fin K, Fin (r l)) → ℂ)) →L[ℂ]
        (MultiHomogSystem r d × (Fin R → ℂ))) =
        (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d) ((Σ l : Fin K, Fin (r l)) → ℂ)).prod
          ((evalAtChartCLM idx x₀).comp
              (ContinuousLinearMap.fst ℂ (MultiHomogSystem r d) ((Σ l : Fin K, Fin (r l)) → ℂ)) +
            (fderiv ℂ (chartEval G₀ idx) x₀).comp
              (ContinuousLinearMap.snd ℂ (MultiHomogSystem r d)
                ((Σ l : Fin K, Fin (r l)) → ℂ))) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dG, dx⟩
      rfl
    rw [hd]
    exact h1.prodMk h2
  have hΨ_contDiff : ContDiffAt ℂ ∞ Ψ (G₀, x₀) :=
    (contDiff_fst.prodMk (contDiff_paramChartEval idx)).contDiffAt
  have hΨ_strict : HasStrictFDerivAt Ψ (DΨ : _ →L[ℂ] _) (G₀, x₀) :=
    hΨ_contDiff.hasStrictFDerivAt hΨ_fderiv (by simp)
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hsrc : (G₀, x₀) ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  have hopen_src : e.source ∈ 𝓝 (G₀, x₀) := e.open_source.mem_nhds hsrc
  rw [Metric.mem_nhds_iff] at hopen_src
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hopen_src
  let ε : ℝ := min ε₀ r₁
  have hε_pos : 0 < ε := lt_min hε₀ hr₁
  have hball_sub : Metric.ball G₀ r₁ ×ˢ Metric.ball x₀ ε ⊆ e.source := by
    rintro ⟨G, x⟩ ⟨hG, hx⟩
    refine hr₁_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hG, (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)⟩
  have htgt : (G₀, (0 : Fin R → ℂ)) ∈ e.target := by
    have h0 : e (G₀, x₀) = (G₀, 0) := by
      rw [hΨ_strict.toOpenPartialHomeomorph_coe]
      exact Prod.ext rfl hz
    rw [← h0]
    exact e.map_source hsrc
  have hsymm_eq : e.symm (G₀, 0) = (G₀, x₀) := by
    have h0 : e (G₀, x₀) = (G₀, 0) := by
      rw [hΨ_strict.toOpenPartialHomeomorph_coe]
      exact Prod.ext rfl hz
    rw [← h0]
    exact e.left_inv hsrc
  have hsymm_cont : ContinuousAt e.symm (G₀, 0) := e.symm.continuousAt htgt
  have hU_mem : e.target ∩ e.symm ⁻¹' (Metric.ball G₀ r₁ ×ˢ Metric.ball x₀ ε) ∈
      𝓝 (G₀, (0 : Fin R → ℂ)) :=
    Filter.inter_mem (e.open_target.mem_nhds htgt)
      (hsymm_cont.preimage_mem_nhds ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        (by rw [hsymm_eq]; exact ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hε_pos⟩)))
  rw [Metric.mem_nhds_iff] at hU_mem
  obtain ⟨δ', hδ', hδ'_sub⟩ := hU_mem
  let δ : ℝ := min δ' r₁
  have hδ_pos : 0 < δ := lt_min hδ' hr₁
  refine ⟨ε, hε_pos, min_le_left _ _, δ, hδ_pos, fun G hG ↦ ?_⟩
  have hG_tgt : (G, (0 : Fin R → ℂ)) ∈
      e.target ∩ e.symm ⁻¹' (Metric.ball G₀ r₁ ×ˢ Metric.ball x₀ ε) := by
    refine hδ'_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hG).trans_le (min_le_left _ _), hδ'⟩
  set q := e.symm (G, 0)
  have hq_mem : q ∈ Metric.ball G₀ r₁ ×ˢ Metric.ball x₀ ε := hG_tgt.2
  have hq_img : e q = (G, 0) := e.right_inv hG_tgt.1
  rw [hΨ_strict.toOpenPartialHomeomorph_coe] at hq_img
  have hq1 : q.1 = G := congrArg Prod.fst hq_img
  have hq2 : chartEval G idx q.2 = 0 := by
    have h := congrArg Prod.snd hq_img
    dsimp [Ψ] at h
    rwa [hq1] at h
  refine ⟨q.2, ⟨hq_mem.2, hq2⟩, fun x ⟨hx_ball, hx_zero⟩ ↦ ?_⟩
  have hGx_src : (G, x) ∈ e.source :=
    hball_sub ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hG).trans_le (min_le_right _ _)), hx_ball⟩
  have hq_src : q ∈ e.source := hball_sub hq_mem
  have heq_e : e (G, x) = e q := by
    rw [hΨ_strict.toOpenPartialHomeomorph_coe]
    exact Prod.ext hq1.symm (hx_zero.trans (hq1 ▸ hq2).symm)
  exact congrArg Prod.snd (e.injOn hGx_src hq_src heq_e)

private lemma finite_multiProjZeroSet_of_mem_regular {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (hcard : R = ∑ l : Fin K, r l)
    {G₀ : MultiHomogSystem r d} (hG₀ : G₀ ∈ RegularMultiHomogSystems r d) :
    (multiProjZeroSet G₀).Finite := by
  classical
  have : CompactSpace (UnitSphereProd r) := compactSpace_unitSphereProd r
  let Z₀ : Set (UnitSphereProd r) := {u | IsMultiProjZero G₀ (sphereProj u)}
  have hZ₀_closed : IsClosed Z₀ := by
    have hEq : Z₀ = (fun u : UnitSphereProd r ↦ evalMultiHomog G₀ (fun l ↦ (u l).val)) ⁻¹' {0} := by
      ext u
      simp [Z₀, sphereProj, isMultiProjZero_toMultiProj_iff, sphereToNonzero_val, funext_iff]
    rw [hEq]
    refine isClosed_singleton.preimage ?_
    have h2 : Continuous (fun u : UnitSphereProd r ↦ (G₀, fun l ↦ (u l).val)) :=
      continuous_const.prodMk
        (continuous_pi fun l ↦ continuous_subtypeVal.comp (continuous_apply l))
    exact continuous_evalMultiHomog_pair.comp h2
  have hZ₀_comp : IsCompact Z₀ := hZ₀_closed.isCompact
  have hloc : ∀ u ∈ Z₀, ∃ U : Set (UnitSphereProd r),
      IsOpen U ∧ u ∈ U ∧ ∀ v ∈ Z₀ ∩ U, sphereProj v = sphereProj u := fun u hu ↦ by
    obtain ⟨idx, x₀, hx₀⟩ := exists_chartPoint_eq (sphereProj u)
    have hreg := (isRegularMultiProjZero_chartPoint_iff G₀ idx x₀).mp
      ((mem_regularMultiHomogSystems_iff G₀).mp hG₀ _ (hx₀ ▸ hu))
    obtain ⟨ε, hε, _, δ, hδ, huniq⟩ :=
      exists_unique_zero_near_regular hcard G₀ idx x₀ hreg.1 hreg.2 zero_lt_one
    obtain ⟨x₁, _, hx₁_uniq⟩ := huniq G₀ (Metric.mem_ball_self hδ)
    have hx₁_eq : x₀ = x₁ := hx₁_uniq x₀ ⟨Metric.mem_ball_self hε, hreg.1⟩
    let U := sphereProj ⁻¹' (chartPoint idx '' Metric.ball x₀ ε)
    refine ⟨U, isOpen_preimage_sphereProj_image_chartPoint idx Metric.isOpen_ball, ?_, ?_⟩
    · exact ⟨x₀, Metric.mem_ball_self hε, hx₀⟩
    · rintro v ⟨hvZ, x, hx_ball, hxv⟩
      have hch0 : chartEval G₀ idx x = 0 := (isMultiProjZero_chartPoint_iff G₀ idx x).mp (hxv ▸ hvZ)
      have hx_eq : x = x₀ := (hx₁_uniq x ⟨hx_ball, hch0⟩).trans hx₁_eq.symm
      rw [← hxv, hx_eq, hx₀]
  choose U hU_open hU_mem hU_uniq using fun u : Z₀ ↦ hloc u.val u.property
  obtain ⟨s, hs⟩ := hZ₀_comp.elim_finite_subcover (fun u : Z₀ ↦ U u) hU_open fun u hu ↦
    Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hU_mem ⟨u, hu⟩⟩
  refine (s.image (fun u : Z₀ ↦ sphereProj u.val)).finite_toSet.subset ?_
  intro p hp
  obtain ⟨u, rfl⟩ := exists_unitSphereProd_rep p
  have huZ : u ∈ Z₀ := (mem_multiProjZeroSet_iff G₀ _).mp hp
  have hu_cov := hs huZ
  simp only [Set.mem_iUnion] at hu_cov
  obtain ⟨u₀, hu₀_s, hu_mem⟩ := hu_cov
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨u₀, hu₀_s, (hU_uniq u₀ u ⟨huZ, hu_mem⟩).symm⟩

private lemma exists_disjoint_chart_radius {K : ℕ} {r : Fin K → ℕ}
    {idx₁ idx₂ : MultiProjChart r} {x₁ x₂ : (Σ l : Fin K, Fin (r l)) → ℂ}
    (hne : chartPoint idx₁ x₁ ≠ chartPoint idx₂ x₂) :
    ∃ η > 0, ∀ y ∈ Metric.ball x₁ η, ∀ z ∈ Metric.ball x₂ η,
      chartPoint idx₁ y ≠ chartPoint idx₂ z := by
  have hnot_rel :
      ¬∀ l : Fin K, ∃ c : ℂ, c ≠ 0 ∧ chartLift idx₂ x₂ l = c • chartLift idx₁ x₁ l := by
    intro h
    apply hne
    rw [chartPoint_eq_toMultiProj, chartPoint_eq_toMultiProj, toMultiProj_eq_iff]
    simpa [chartNonzero_val] using h
  push Not at hnot_rel
  obtain ⟨l, hl⟩ := hnot_rel
  set c : ℂ := chartLift idx₂ x₂ l (idx₁ l)
  have hminor_ne : ∃ b : Fin (r l + 1),
      chartLift idx₁ x₁ l (idx₁ l) * chartLift idx₂ x₂ l b -
        chartLift idx₁ x₁ l b * chartLift idx₂ x₂ l (idx₁ l) ≠ 0 := by
    by_cases hc : c = 0
    · obtain ⟨b, hb⟩ : ∃ b : Fin (r l + 1), chartLift idx₂ x₂ l b ≠ 0 := by
        by_contra hall
        push Not at hall
        exact chartLift_ne_zero idx₂ x₂ l (funext hall)
      refine ⟨b, ?_⟩
      simpa [c, hc] using hb
    · have hne_vec : chartLift idx₂ x₂ l ≠ c • chartLift idx₁ x₁ l := fun heq ↦ hl c hc heq
      obtain ⟨b, hb⟩ := Function.ne_iff.mp hne_vec
      refine ⟨b, ?_⟩
      simp only [chartLift_apply_same, one_mul, Pi.smul_apply, smul_eq_mul] at hb ⊢
      intro h0
      apply hb
      linear_combination h0
  obtain ⟨b, hb⟩ := hminor_ne
  let minor : (((Σ m : Fin K, Fin (r m)) → ℂ) × ((Σ m : Fin K, Fin (r m)) → ℂ)) → ℂ :=
    fun p ↦ chartLift idx₁ p.1 l (idx₁ l) * chartLift idx₂ p.2 l b -
      chartLift idx₁ p.1 l b * chartLift idx₂ p.2 l (idx₁ l)
  have hminor_cont : Continuous minor := by
    have h1 := ((contDiff_chartLift_coord idx₁ l (idx₁ l)).continuous.comp continuous_fst).mul
      ((contDiff_chartLift_coord idx₂ l b).continuous.comp continuous_snd)
    have h2 := ((contDiff_chartLift_coord idx₁ l b).continuous.comp continuous_fst).mul
      ((contDiff_chartLift_coord idx₂ l (idx₁ l)).continuous.comp continuous_snd)
    exact h1.sub h2
  have hmem : minor ⁻¹' {0}ᶜ ∈ 𝓝 (x₁, x₂) :=
    (isOpen_compl_singleton.preimage hminor_cont).mem_nhds hb
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨η, hη, hη_sub⟩ := hmem
  refine ⟨η, hη, fun y hy z hz hpt ↦ ?_⟩
  have hrel : ∀ m : Fin K, ∃ a : ℂ, a ≠ 0 ∧ chartLift idx₂ z m = a • chartLift idx₁ y m := by
    rw [chartPoint_eq_toMultiProj, chartPoint_eq_toMultiProj, toMultiProj_eq_iff] at hpt
    simpa [chartNonzero_val] using hpt
  obtain ⟨a, _, ha⟩ := hrel l
  have hzero : minor (y, z) = 0 := by
    have h1 := congrFun ha (idx₁ l)
    have h2 := congrFun ha b
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    change chartLift idx₁ y l (idx₁ l) * chartLift idx₂ z l b -
      chartLift idx₁ y l b * chartLift idx₂ z l (idx₁ l) = 0
    rw [h1, h2]
    ring
  have hmem' : (y, z) ∈ Metric.ball (x₁, x₂) η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hy, Metric.mem_ball.mp hz⟩
  exact hη_sub hmem' hzero

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma locally_constant_ncard_multiProjZeroSet {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (hcard : R = ∑ l : Fin K, r l)
    {G₀ : MultiHomogSystem r d} (hG₀ : G₀ ∈ RegularMultiHomogSystems r d) :
    ∃ δ > 0, ∀ G ∈ Metric.ball G₀ δ,
      (multiProjZeroSet G).Finite ∧
        (multiProjZeroSet G).ncard = (multiProjZeroSet G₀).ncard := by
  classical
  have : CompactSpace (UnitSphereProd r) := compactSpace_unitSphereProd r
  have hfin₀ : (multiProjZeroSet G₀).Finite := finite_multiProjZeroSet_of_mem_regular hcard hG₀
  let S₀ : Finset (MultiProj r) := hfin₀.toFinset
  -- Choose a chart `(idx p, x₀ p)` for each `p ∈ S₀`.
  choose idx x₀ hpt using fun p : MultiProj r ↦ exists_chartPoint_eq p
  -- Choose pairwise separation radius `η > 0` for distinct points in `S₀`.
  have hsep_pair : ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q →
      ∃ η > 0, ∀ y ∈ Metric.ball (x₀ p) η, ∀ z ∈ Metric.ball (x₀ q) η,
        chartPoint (idx p) y ≠ chartPoint (idx q) z := fun p _ q _ hpq ↦
    exists_disjoint_chart_radius (by rwa [hpt p, hpt q])
  have hη_all : ∃ η > 0, ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q →
      ∀ y ∈ Metric.ball (x₀ p) η, ∀ z ∈ Metric.ball (x₀ q) η,
        chartPoint (idx p) y ≠ chartPoint (idx q) z := by
    let P : Finset (MultiProj r × MultiProj r) := (S₀ ×ˢ S₀).filter fun pq ↦ pq.1 ≠ pq.2
    have hP : ∀ pq ∈ P, ∃ η > 0, ∀ y ∈ Metric.ball (x₀ pq.1) η, ∀ z ∈ Metric.ball (x₀ pq.2) η,
        chartPoint (idx pq.1) y ≠ chartPoint (idx pq.2) z := fun pq hpq ↦ by
      have hm := Finset.mem_filter.mp hpq
      exact hsep_pair pq.1 (Finset.mem_product.mp hm.1).1 pq.2 (Finset.mem_product.mp hm.1).2 hm.2
    choose ηf hηf_pos hηf_disj using fun pq : P ↦ hP pq.val pq.property
    by_cases hPe : P.Nonempty
    · let η := P.attach.inf' (Finset.attach_nonempty_iff.mpr hPe) ηf
      have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun pq _ ↦ hηf_pos pq
      refine ⟨η, hη_pos, fun p hp q hq hpq y hy z hz ↦ ?_⟩
      have hpqP : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have hle : η ≤ ηf ⟨(p, q), hpqP⟩ := Finset.inf'_le ηf (Finset.mem_attach _ _)
      exact hηf_disj ⟨(p, q), hpqP⟩ y (Metric.ball_subset_ball hle hy) z
        (Metric.ball_subset_ball hle hz)
    · refine ⟨1, zero_lt_one, fun p hp q hq hpq ↦ ?_⟩
      exfalso
      exact hPe ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩
  obtain ⟨η, hη_pos, hη_disj⟩ := hη_all
  -- Apply the IFT at each `p ∈ S₀` with radius bounded by `η`.
  have hift : ∀ p ∈ S₀, ∃ ε > 0, ε ≤ η ∧ ∃ δ > 0, ∀ G ∈ Metric.ball G₀ δ,
      ∃! x, x ∈ Metric.ball (x₀ p) ε ∧ chartEval G (idx p) x = 0 := fun p hp ↦ by
    have hp0 : IsMultiProjZero G₀ p := (mem_multiProjZeroSet_iff G₀ p).mp (hfin₀.mem_toFinset.mp hp)
    have hp0' : IsMultiProjZero G₀ (chartPoint (idx p) (x₀ p)) := by rwa [hpt p]
    have hreg := (isRegularMultiProjZero_chartPoint_iff G₀ (idx p) (x₀ p)).mp
      ((mem_regularMultiHomogSystems_iff G₀).mp hG₀ _ hp0')
    exact exists_unique_zero_near_regular hcard G₀ (idx p) (x₀ p) hreg.1 hreg.2 hη_pos
  choose εp hεp_pos hεp_le δp hδp_pos hδp_uniq using fun p : S₀ ↦ hift p.val p.property
  -- Cover `S₀` on `UnitSphereProd r` by preimages of the disjoint chart balls.
  let Ucov : Set (UnitSphereProd r) :=
    ⋃ p : S₀, sphereProj ⁻¹' (chartPoint (idx p.val) '' Metric.ball (x₀ p.val) (εp p))
  have hUcov_open : IsOpen Ucov :=
    isOpen_iUnion fun p ↦ isOpen_preimage_sphereProj_image_chartPoint (idx p.val) Metric.isOpen_ball
  let Krem : Set (UnitSphereProd r) := Ucovᶜ
  have hKrem_comp : IsCompact Krem := hUcov_open.isClosed_compl.isCompact
  have hG₀_nz_Krem : ∀ u ∈ Krem, evalMultiHomog G₀ (fun l ↦ (u l).val) ≠ 0 := by
    intro u hu h0
    have hp0 : IsMultiProjZero G₀ (sphereProj u) := by
      rw [sphereProj, isMultiProjZero_toMultiProj_iff]
      simp_rw [sphereToNonzero_val]
      exact fun j ↦ congrFun h0 j
    have hpS : sphereProj u ∈ S₀ :=
      hfin₀.mem_toFinset.mpr ((mem_multiProjZeroSet_iff G₀ _).mpr hp0)
    apply hu
    refine Set.mem_iUnion.mpr ⟨⟨sphereProj u, hpS⟩, ?_⟩
    exact ⟨x₀ (sphereProj u), Metric.mem_ball_self (hεp_pos ⟨sphereProj u, hpS⟩), hpt _⟩
  -- Find `δrem > 0` such that no `G ∈ ball G₀ δrem` vanishes on `Krem`.
  have hδrem_ex : ∃ δrem > 0, ∀ G ∈ Metric.ball G₀ δrem, ∀ u ∈ Krem,
      evalMultiHomog G (fun l ↦ (u l).val) ≠ 0 := by
    by_cases hKne : Krem.Nonempty
    · have hcont : Continuous (fun u : UnitSphereProd r ↦ ‖evalMultiHomog G₀ (fun l ↦
        (u l).val)‖) :=
        (continuous_evalMultiHomog_pair.comp (continuous_const.prodMk
          (continuous_pi fun l ↦ continuous_subtypeVal.comp (continuous_apply l)))).norm
      obtain ⟨uₘ, huₘ, hmin⟩ := hKrem_comp.exists_isMinOn hKne hcont.continuousOn
      set c₀ : ℝ := ‖evalMultiHomog G₀ (fun l ↦ (uₘ l).val)‖
      have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hG₀_nz_Krem uₘ huₘ)
      let Ccard : ℝ :=
        (1 + Finset.univ.sup fun j : Fin R ↦ Fintype.card (MultiHomogExp r (d j)) : ℕ)
      have hCcard_pos : 0 < Ccard := by positivity
      refine ⟨c₀ / Ccard, div_pos hc₀_pos hCcard_pos, fun G hG u hu h0 ↦ ?_⟩
      have hdiff_le : ‖evalMultiHomog G (fun l ↦ (u l).val) -
          evalMultiHomog G₀ (fun l ↦ (u l).val)‖ < c₀ := by
        rw [pi_norm_lt_iff hc₀_pos]
        intro j
        have hsub : evalMultiHomog G (fun l ↦ (u l).val) j -
            evalMultiHomog G₀ (fun l ↦ (u l).val) j =
            ∑ e : MultiHomogExp r (d j),
              (G j e - G₀ j e) * ∏ l : Fin K, ∏ v : Fin (r l + 1),
                ((u l).val v) ^ (e.exp l v : ℕ) := by
          rw [evalMultiHomog_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum,
            evalMultiHomogPoly_eq_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
        rw [Pi.sub_apply, hsub]
        have hnorm_le : ‖∑ e : MultiHomogExp r (d j),
            (G j e - G₀ j e) * ∏ l : Fin K, ∏ v : Fin (r l + 1),
              ((u l).val v) ^ (e.exp l v : ℕ)‖ ≤
            (Fintype.card (MultiHomogExp r (d j)) : ℝ) * ‖G - G₀‖ := by
          calc
            ‖∑ e : MultiHomogExp r (d j),
                (G j e - G₀ j e) * ∏ l : Fin K, ∏ v : Fin (r l + 1),
                  ((u l).val v) ^ (e.exp l v : ℕ)‖
                ≤ ∑ e : MultiHomogExp r (d j),
                  ‖(G j e - G₀ j e) * ∏ l : Fin K, ∏ v : Fin (r l + 1),
                    ((u l).val v) ^ (e.exp l v : ℕ)‖ := norm_sum_le _ _
            _ ≤ ∑ _e : MultiHomogExp r (d j), ‖G - G₀‖ := by
                refine Finset.sum_le_sum fun e _ ↦ ?_
                rw [norm_mul]
                have hprod_le :
                    ‖∏ l : Fin K, ∏ v : Fin (r l + 1), ((u l).val v) ^ (e.exp l v : ℕ)‖ ≤ 1 := by
                  rw [norm_prod]
                  calc
                    ∏ l : Fin K, ‖∏ v : Fin (r l + 1), ((u l).val v) ^ (e.exp l v : ℕ)‖
                        ≤ ∏ _l : Fin K, (1 : ℝ) := by
                          refine real_prod_le_prod Finset.univ
                            (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
                          rw [norm_prod]
                          calc
                            ∏ v : Fin (r l + 1), ‖((u l).val v) ^ (e.exp l v : ℕ)‖
                                ≤ ∏ _v : Fin (r l + 1), (1 : ℝ) := by
                                  refine real_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _)
                                    fun v _ ↦ ?_
                                  rw [norm_pow]
                                  have hv_le : ‖(u l).val v‖ ≤ 1 := by
                                    have h1 := norm_le_pi_norm (u l).val v
                                    have h2 : ‖(u l).val‖ = 1 := by
                                      rw [← dist_zero_right]
                                      exact Metric.mem_sphere.mp (u l).property
                                    linarith
                                  exact pow_le_one₀ (norm_nonneg _) hv_le
                            _ = 1 := Finset.prod_const_one
                    _ = 1 := Finset.prod_const_one
                have hcoeff_le : ‖G j e - G₀ j e‖ ≤ ‖G - G₀‖ := by
                  have h1 := norm_le_pi_norm (G j - G₀ j) e
                  have h2 := norm_le_pi_norm (G - G₀) j
                  exact h1.trans h2
                calc
                  ‖G j e - G₀ j e‖ *
                      ‖∏ l : Fin K, ∏ v : Fin (r l + 1), ((u l).val v) ^ (e.exp l v : ℕ)‖
                      ≤ ‖G - G₀‖ * 1 :=
                    mul_le_mul hcoeff_le hprod_le (norm_nonneg _) (norm_nonneg _)
                  _ = ‖G - G₀‖ := mul_one _
            _ = (Fintype.card (MultiHomogExp r (d j)) : ℝ) * ‖G - G₀‖ := by simp
        have hlt_G : ‖G - G₀‖ < c₀ / Ccard := by
          simpa [Metric.mem_ball, dist_eq_norm] using hG
        have hcard_lt : (Fintype.card (MultiHomogExp r (d j)) : ℝ) < Ccard := by
          have hle : Fintype.card (MultiHomogExp r (d j)) ≤
              Finset.univ.sup fun j' : Fin R ↦ Fintype.card (MultiHomogExp r (d j')) :=
            Finset.le_sup (f := fun j' : Fin R ↦ Fintype.card (MultiHomogExp r (d j')))
              (Finset.mem_univ j)
          have hlt_nat : Fintype.card (MultiHomogExp r (d j)) <
              1 + Finset.univ.sup fun j' : Fin R ↦ Fintype.card (MultiHomogExp r (d j')) := by
            omega
          dsimp only [Ccard]
          exact_mod_cast hlt_nat
        calc
          ‖∑ e : MultiHomogExp r (d j),
              (G j e - G₀ j e) * ∏ l : Fin K, ∏ v : Fin (r l + 1),
                ((u l).val v) ^ (e.exp l v : ℕ)‖
              ≤ (Fintype.card (MultiHomogExp r (d j)) : ℝ) * ‖G - G₀‖ := hnorm_le
          _ ≤ (Fintype.card (MultiHomogExp r (d j)) : ℝ) * (c₀ / Ccard) :=
              mul_le_mul_of_nonneg_left hlt_G.le (Nat.cast_nonneg _)
          _ < Ccard * (c₀ / Ccard) :=
              mul_lt_mul_of_pos_right hcard_lt (div_pos hc₀_pos hCcard_pos)
          _ = c₀ := mul_div_cancel₀ c₀ hCcard_pos.ne'
      rw [h0, zero_sub, norm_neg] at hdiff_le
      have hge : c₀ ≤ ‖evalMultiHomog G₀ (fun l ↦ (u l).val)‖ := hmin hu
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun _ _ u hu ↦ (hKne ▸ hu).elim⟩
  obtain ⟨δrem, hδrem_pos, hδrem⟩ := hδrem_ex
  -- Combine `δrem` with all `δp p`.
  have hδ_all : ∃ δ > 0, δ ≤ δrem ∧ ∀ p : S₀, δ ≤ δp p := by
    by_cases hSne : S₀.Nonempty
    · let δs := S₀.attach.inf' (Finset.attach_nonempty_iff.mpr hSne) δp
      have hδs_pos : 0 < δs := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδp_pos p
      refine ⟨min δrem δs, lt_min hδrem_pos hδs_pos, min_le_left _ _, fun p ↦ ?_⟩
      exact (min_le_right _ _).trans (Finset.inf'_le δp (Finset.mem_attach _ p))
    · refine ⟨δrem, hδrem_pos, le_rfl, fun p ↦ (hSne ⟨p.val, p.property⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_rem, hδ_p⟩ := hδ_all
  refine ⟨δ, hδ_pos, fun G hG ↦ ?_⟩
  -- For each `p : S₀`, pick the unique zero `xG p ∈ ball (x₀ p.1) (εp p)` of `G`.
  have hxG_ex : ∀ p : S₀, ∃! x, x ∈ Metric.ball (x₀ p.val) (εp p) ∧ chartEval G (idx p.val) x = 0 :=
    fun p ↦ hδp_uniq p G (Metric.ball_subset_ball (hδ_p p) hG)
  choose xG hxG_spec hxG_uniq using hxG_ex
  let φ : S₀ → MultiProj r := fun p ↦ chartPoint (idx p.val) (xG p)
  have hφ_range : Set.range φ = multiProjZeroSet G := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact (mem_multiProjZeroSet_iff G _).mpr
        ((isMultiProjZero_chartPoint_iff G (idx p.val) (xG p)).mpr (hxG_spec p).2)
    · intro hq
      obtain ⟨u, rfl⟩ := exists_unitSphereProd_rep q
      have hq' : IsMultiProjZero G (sphereProj u) := (mem_multiProjZeroSet_iff G _).mp hq
      have hu_in_Ucov : u ∈ Ucov := by
        by_contra hu_rem
        have hnz := hδrem G (Metric.ball_subset_ball hδ_rem hG) u hu_rem
        apply hnz
        ext j
        have hj := (isMultiProjZero_toMultiProj_iff G (sphereToNonzero u)).mp hq' j
        simpa [sphereToNonzero_val] using hj
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hu_in_Ucov
      obtain ⟨x, hx_ball, hxu⟩ := hp
      have hx0 : chartEval G (idx p.val) x = 0 :=
        (isMultiProjZero_chartPoint_iff G (idx p.val) x).mp (hxu ▸ hq')
      have hx_eq : x = xG p := hxG_uniq p x ⟨hx_ball, hx0⟩
      exact ⟨p, by change chartPoint (idx p.val) (xG p) = sphereProj u; rw [← hxu, hx_eq]⟩
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    by_contra hne
    have hpne : p₁.val ≠ p₂.val := fun h ↦ hne (Subtype.ext h)
    exact hη_disj p₁.val p₁.property p₂.val p₂.property hpne (xG p₁)
      (Metric.ball_subset_ball (hεp_le p₁) (hxG_spec p₁).1) (xG p₂)
      (Metric.ball_subset_ball (hεp_le p₂) (hxG_spec p₂).1) heq
  rw [← hφ_range]
  refine ⟨Set.finite_range φ, ?_⟩
  rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_coe,
    Set.ncard_eq_toFinset_card _ hfin₀]

private lemma ncard_multiProjZeroSet_eq_along_segment {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (hcard : R = ∑ l : Fin K, r l)
    {G₀ G₁ : MultiHomogSystem r d}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • G₀ + t • G₁ ∈ RegularMultiHomogSystems r d) :
    (multiProjZeroSet G₀).ncard = (multiProjZeroSet G₁).ncard := by
  let γ : Set.Icc (0 : ℝ) 1 → MultiHomogSystem r d := fun t ↦ (1 - t.val) • G₀ + t.val • G₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  let f : Set.Icc (0 : ℝ) 1 → ℕ := fun t ↦ (multiProjZeroSet (γ t)).ncard
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨δ, hδ, hloc⟩ := locally_constant_ncard_multiProjZeroSet hcard (hseg t₀.val t₀.property)
    have hev : f =ᶠ[𝓝 t₀] fun _ ↦ f t₀ := by
      filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ t₀) hδ)]
        with t ht
      exact (hloc (γ t) ht).2
    exact continuousAt_const.congr hev.symm
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst := isPreconnected_univ.constant hf_cont.continuousOn
    (Set.mem_univ (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1))
    (Set.mem_univ (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1))
  simpa [f, γ] using hconst

/-- **Exact Bézout count for every regular multihomogeneous system**: for any square
`G ∈ RegularMultiHomogSystems r d` (`R = ∑ l, r l`), the multiprojective zero locus
`multiProjZeroSet G` is finite of exact cardinality `multihomogBezoutBound r d`. -/
theorem ncard_multiProjZeroSet_eq_multihomogBezoutBound_of_mem_regular {K R : ℕ}
    {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ} (hcard : R = ∑ l : Fin K, r l)
    {G : MultiHomogSystem r d} (hG : G ∈ RegularMultiHomogSystems r d) :
    (multiProjZeroSet G).Finite ∧ (multiProjZeroSet G).ncard = multihomogBezoutBound r d := by
  refine ⟨finite_multiProjZeroSet_of_mem_regular hcard hG, ?_⟩
  have hstart_reg := vandermondeStartSystem_mem_regular r d hcard
  have hstart_card := (ncard_multiProjZeroSet_vandermondeStartSystem r d hcard).2
  obtain ⟨W, hseg₁, hseg₂⟩ := exists_regular_two_segment_path hG hstart_reg
  calc
    (multiProjZeroSet G).ncard = (multiProjZeroSet W).ncard :=
      ncard_multiProjZeroSet_eq_along_segment hcard hseg₁
    _ = (multiProjZeroSet (vandermondeStartSystem r d)).ncard :=
      (ncard_multiProjZeroSet_eq_along_segment hcard hseg₂).symm
    _ = multihomogBezoutBound r d := hstart_card

end LocalConstancy

end AlgebraicGeometry

end PaperLib
