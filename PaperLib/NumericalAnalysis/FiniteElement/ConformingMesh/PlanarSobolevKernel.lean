module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar Sobolev Embeddings and Classical/Weak Iterated-Derivative Kernels

This module provides the continuous-representative embedding on bounded open convex planar domains
and classical/weak iterated-derivative kernel theorems used for planar finite element
interpolation:

1. **Continuous-representative embedding**: `exists_boundedContinuousL_of_convex` (combining
   `Convex.isLipschitzDomain_of_affineIsometryEquiv` via `EuclideanSpace.finTwoEquivProd` with
   `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomain`).
2. **Iterated-derivative polynomial kernels**:
   `exists_contDiff_ae_eq_of_iteratedGradient_eq_zero` produces a smooth representative with
   vanishing `(k + 1)`-st Fréchet derivative on arbitrary open `Ω ⊆ Euc[d]`;
   `exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero` proves that any `C^{k+1}` function with
   vanishing `(k + 1)`-st derivative on a nonempty open convex set agrees there with a degree-`≤ k`
   polynomial; and `exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero` combines them for
   `W^{k+1,2}(Ω)`.

## Main declarations

* `FiniteElement.exists_boundedContinuousL_of_convex`.
* `FiniteElement.exists_contDiff_ae_eq_of_iteratedGradient_eq_zero`,
  `FiniteElement.exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero`,
  `FiniteElement.exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero`.

## References

* Xuejun Xu, Shangyou Zhang, *A family of stabilizer-free virtual elements on triangular
  meshes*, arXiv:2309.09660 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Supercritical Continuous Embedding on Convex Planar Domains -/

section PlanarSobolevEmbedding

/-- Continuous representative embedding `W^{k+1,2}(U) →L[ℝ] C_b(closure U)` for any bounded
open convex planar domain `U : Opens Euc[2]` and `k ≥ 1`. -/
theorem exists_boundedContinuousL_of_convex {U : Opens Euc[2]}
    (hconv : Convex ℝ (U : Set Euc[2])) (hbdd : Bornology.IsBounded (U : Set Euc[2]))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Wkp volume U 2 (k + 1) →L[ℝ] (closure (U : Set Euc[2]) →ᵇ ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ U, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := (inferInstance : Fact (1 ≤ (2 : ℝ≥0∞)))
  have hLip : (U : Set Euc[2]).IsLipschitzDomain ℝ :=
    hconv.isLipschitzDomain_of_affineIsometryEquiv U.isOpen
      (EuclideanSpace.finTwoEquivProd ℝ).toAffineIsometryEquiv
  have hkp : (Module.finrank ℝ Euc[2] : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 2 < (k + 1) * 2)
  obtain ⟨H, hH⟩ := Wkp.exists_holderEmbeddingL_of_isLipschitzDomain (mu := volume) (p := (2 : ℝ≥0))
    hkp hLip hbdd
  refine ⟨HolderSpace.toBoundedContinuousFunctionCLM.comp H, fun u ↦ ?_⟩
  filter_upwards [hH u] with x hx hxu
  change HolderSpace.toBoundedContinuousFunctionCLM (H u) ⟨x, subset_closure hxu⟩ = _
  rw [HolderSpace.toBoundedContinuousFunctionCLM_apply,
    HolderSpace.toBoundedContinuousFunction_apply]
  exact hx hxu

end PlanarSobolevEmbedding

/-! ### 2. Iterated-Derivative Polynomial Kernels -/

section PolynomialKernel

private lemma exists_contDiff_ae_eq_of_iteratedGradient_ae_eq {d : ℕ} {Ω : Opens Euc[d]} :
    ∀ (k : ℕ) (u : Wkp volume Ω 2 (k + 1)) (F : Euc[d] → IteratedGradient Euc[d] k),
      ContDiffOn ℝ ∞ F Ω →
      (Wkp.iteratedGradient k u : Euc[d] → IteratedGradient Euc[d] k) =ᵐ[volume.restrict Ω] F →
      ∃ g : Euc[d] → ℝ, ContDiffOn ℝ ∞ g Ω ∧
        (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] g
  | 0, u, F, hF, huF => by
    have hweak := (Wkp.hasWeakFDerivOn_value u).congr_ae_deriv
      (huF.mono fun x hx ↦ show innerSL ℝ (Wkp.iteratedGradient 0 u x) = innerSL ℝ (F x) by
        rw [hx])
    have hIF : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ innerSL ℝ (F x)) Ω :=
      (innerSL ℝ (E := Euc[d])).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
    obtain ⟨g, hg, hug, -⟩ := hweak.exists_contDiffOn_succ_ae_eq hIF
    exact ⟨g, hg.of_le (by simp), hug⟩
  | k + 1, u, F, hF, huF => by
    have hweak := (Wkp.hasWeakFDerivOn_iteratedGradient k u).congr_ae_deriv huF
    obtain ⟨G, hG, huG, -⟩ := hweak.exists_contDiffOn_succ_ae_eq (n := (⊤ : ℕ∞)) hF
    obtain ⟨g, hg, hug⟩ := exists_contDiff_ae_eq_of_iteratedGradient_ae_eq k
      (Wkp.lowerOrder (k + 1) u) G (hG.of_le (by simp)) huG
    exact ⟨g, hg, by simpa only [Wkp.value_succ] using hug⟩

/-- If `Wkp.iteratedGradient k u = 0` on an open set `Ω ⊆ Euc[d]`, then `Wkp.value (k + 1) u`
has a smooth representative `g` on `Ω` with `iteratedFDeriv ℝ (k + 1) g = 0` everywhere on `Ω`. -/
theorem exists_contDiff_ae_eq_of_iteratedGradient_eq_zero {d : ℕ} {Ω : Opens Euc[d]}
    (k : ℕ) {u : Wkp volume Ω 2 (k + 1)} (hu : Wkp.iteratedGradient k u = 0) :
    ∃ g : Euc[d] → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] g ∧
      ∀ x ∈ Ω, iteratedFDeriv ℝ (k + 1) g x = 0 := by
  have huF : (Wkp.iteratedGradient k u : Euc[d] → IteratedGradient Euc[d] k)
      =ᵐ[volume.restrict Ω] 0 := by
    rw [hu]; exact Lp.coeFn_zero _ _ _
  obtain ⟨g, hg, hug⟩ := exists_contDiff_ae_eq_of_iteratedGradient_ae_eq k u 0 contDiffOn_const huF
  have hchain : (iteratedGradientChain g k : Euc[d] → IteratedGradient Euc[d] k)
      =ᵐ[volume.restrict Ω] 0 :=
    (Wkp.iteratedGradient_ae_eq_of_contDiffOn k u (hg.of_le (by simp)) hug).symm.trans huF
  have hcont : ContinuousOn (iteratedGradientChain g k) Ω := fun x hx ↦
    (TauCeti.contDiffAt_iteratedGradientChain
      (hg.contDiffAt (Ω.isOpen.mem_nhds hx)) k (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hzero : EqOn (iteratedGradientChain g k) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hchain Ω.isOpen hcont continuousOn_const
  refine ⟨g, hg, hug, fun x hx ↦ ?_⟩
  rw [← norm_eq_zero, ← TauCeti.norm_iteratedGradientChain g k x, hzero hx, Pi.zero_apply,
    norm_zero]

private lemma continuous_mvPolynomial_eval {d : ℕ} (r : MvPolynomial (Fin d) ℝ) :
    Continuous (fun y : Fin d → ℝ ↦ MvPolynomial.eval y r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private def evalLineMvPoly {d : ℕ} (x₀ : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.aeval fun i ↦
    Polynomial.C (MvPolynomial.C (x₀ i)) +
      Polynomial.C (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * Polynomial.X

private lemma evalLineMvPoly_coeff_mem_restrictTotalDegree {d : ℕ} (x₀ : Fin d → ℝ) :
    ∀ (k : ℕ) (r : MvPolynomial (Fin d) ℝ),
      r ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k →
      ∀ j : ℕ, (evalLineMvPoly x₀ r).coeff j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
  intro k r hr
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩
    change s.degree ≤ k at hs
    clear r
    revert k
    induction s using Finsupp.induction with
    | zero =>
      intro k _ j
      simp only [MvPolynomial.monomial_zero', map_one, Polynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.monomial_mem_restrictTotalDegree (Nat.zero_le k) 1
      · exact Submodule.zero_mem _
    | single_add i a s hi ha ih =>
      intro k hs j
      have hdeg1 : (Finsupp.single i a + s).degree =
          ∑ m : Fin d, (Finsupp.single i a + s) m := by
        change (Finsupp.single i a + s).sum (fun _ n ↦ n) = _
        exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      have hdeg2 : s.degree = ∑ m : Fin d, s m := by
        change s.sum (fun _ n ↦ n) = _
        exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      have hdeg : (Finsupp.single i a + s).degree = a + s.degree := by
        rw [hdeg1, hdeg2]
        simp [Finset.sum_add_distrib, Finsupp.single_apply]
      rw [hdeg] at hs
      clear hdeg hdeg1 hdeg2 ha
      induction a generalizing k j with
      | zero =>
        simp only [zero_add, Finsupp.single_zero] at hs ⊢
        exact ih k hs j
      | succ n ihn =>
        have hstep : (MvPolynomial.monomial (Finsupp.single i (n + 1) + s) (1 : ℝ)) =
            MvPolynomial.X i * MvPolynomial.monomial (Finsupp.single i n + s) (1 : ℝ) := by
          change MvPolynomial.monomial (Finsupp.single i (n + 1) + s) 1 =
            MvPolynomial.monomial (Finsupp.single i 1) 1 *
              MvPolynomial.monomial (Finsupp.single i n + s) 1
          rw [MvPolynomial.monomial_mul_monomial, one_mul, ← add_assoc,
            add_comm (Finsupp.single i 1), ← Finsupp.single_add]
        have hgoal : ∀ (q : MvPolynomial (Fin d) ℝ),
            q = (fun x ↦ MvPolynomial.monomial x (1 : ℝ)) (Finsupp.single i (n + 1) + s) →
            ∀ j, (evalLineMvPoly x₀ q).coeff j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
          rintro _ rfl j
          rw [show (fun x ↦ MvPolynomial.monomial x (1 : ℝ)) (Finsupp.single i (n + 1) + s) =
            MvPolynomial.X i * MvPolynomial.monomial (Finsupp.single i n + s) 1 from hstep,
            map_mul]
          have hX : evalLineMvPoly x₀ (MvPolynomial.X i) =
              Polynomial.C (MvPolynomial.C (x₀ i)) +
                Polynomial.C (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * Polynomial.X := by
            simp [evalLineMvPoly]
          rw [hX, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          have hprev : ∀ m, (evalLineMvPoly x₀ (MvPolynomial.monomial
              (Finsupp.single i n + s) 1)).coeff m ∈
              MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1) :=
            fun m ↦ ihn (k - 1) (by omega) m
          have hc0 : MvPolynomial.C (x₀ i) *
              (evalLineMvPoly x₀ (MvPolynomial.monomial (Finsupp.single i n + s) 1)).coeff j ∈
              MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
            rw [← MvPolynomial.smul_eq_C_mul]
            exact MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.sub_le k 1)
              (Submodule.smul_mem _ (x₀ i) (hprev j))
          refine Submodule.add_mem _ hc0 ?_
          have hl1 : ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1),
              (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * q ∈
                MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
            intro q hq
            rw [sub_mul, MvPolynomial.C_mul']
            refine Submodule.sub_mem _ ?_
              (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.sub_le k 1)
                (Submodule.smul_mem _ (x₀ i) hq))
            rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hXi : (MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_X (R := ℝ) i).le
            omega
          cases j with
          | zero =>
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
            exact Submodule.zero_mem _
          | succ m =>
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
            exact hl1 _ (hprev m)
        exact hgoal _ rfl j
  | zero => intro j; simp
  | add x y _ _ hx hy =>
    intro j
    change ((evalLineMvPoly x₀) (x + y)).coeff j ∈ _
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  | smul c x _ hx =>
    intro j
    change ((evalLineMvPoly x₀) (c • x)).coeff j ∈ _
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]
    exact Submodule.smul_mem _ c (hx j)

private lemma eval_evalLineMvPoly {d : ℕ} (x₀ x : Fin d → ℝ) (t : ℝ)
    (r : MvPolynomial (Fin d) ℝ) :
    ((evalLineMvPoly x₀ r).map (MvPolynomial.eval x)).eval t =
      MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [evalLineMvPoly, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    simp only [evalLineMvPoly, MvPolynomial.aeval_X, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring

private lemma exists_poly_integral_line {d k : ℕ} (x₀ : Fin d → ℝ)
    {r : MvPolynomial (Fin d) ℝ} (hr : r ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
      ∀ x : Fin d → ℝ,
        (∫ t in (0 : ℝ)..1, MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r) =
          MvPolynomial.eval x Q := by
  let R := evalLineMvPoly x₀ r
  let Q : MvPolynomial (Fin d) ℝ :=
    ∑ j ∈ R.support, MvPolynomial.C (((j : ℝ) + 1)⁻¹) * R.coeff j
  refine ⟨Q, Submodule.sum_mem _ fun j _ ↦ ?_, fun x ↦ ?_⟩
  · rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (evalLineMvPoly_coeff_mem_restrictTotalDegree x₀ k r hr j)
  · have hpt : (fun t : ℝ ↦ MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r) =
        fun t ↦ ∑ j ∈ R.support, MvPolynomial.eval x (R.coeff j) * t ^ j := by
      ext t
      rw [← eval_evalLineMvPoly x₀ x t r, Polynomial.eval_eq_sum, Polynomial.sum_def]
      refine (Finset.sum_subset (Polynomial.support_map_subset _ _) fun j _ hj ↦ ?_).trans ?_
      · rw [Polynomial.notMem_support_iff.mp hj, zero_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (R.map (MvPolynomial.eval x)).coeff j * t ^ j =
          MvPolynomial.eval x (R.coeff j) * t ^ j
        rw [Polynomial.coeff_map]
    rw [hpt, intervalIntegral.integral_finsetSum]
    · simp only [Q, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hid : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := fun t _ ↦ by
        convert (hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1) using 1
        push_cast; field_simp
      have hpow : ∫ t in (0 : ℝ)..1, t ^ j = ((j : ℝ) + 1)⁻¹ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hid
          ((continuous_pow j).intervalIntegrable 0 1)]
        simp [one_div]
      rw [intervalIntegral.integral_const_mul, hpow, mul_comm]
    · exact fun j _ ↦ (continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1

/-- Any smooth function `g` on a nonempty open convex domain `Ω ⊆ Euc[d]` satisfying
`iteratedFDeriv ℝ (k + 1) g = 0` on `Ω` agrees on `Ω` with a polynomial in
`Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero {d : ℕ} :
    ∀ (k : ℕ) {Ω : Set Euc[d]} (_hopen : IsOpen Ω) (_hconv : Convex ℝ Ω)
      (_hne : Ω.Nonempty) {g : Euc[d] → ℝ},
      ContDiffOn ℝ (k + 1) g Ω →
      (∀ x ∈ Ω, iteratedFDeriv ℝ (k + 1) g x = 0) →
      ∃ p ∈ Module.polyFunSubmodule Euc[d] k, EqOn g (p : Euc[d] → ℝ) Ω
  | 0, Ω, hopen, hconv, ⟨x₀, hx₀⟩, g, hg, hzero => by
    have hfd : ∀ x ∈ Ω, fderivWithin ℝ g Ω x = 0 := fun x hx ↦ by
      rw [fderivWithin_of_isOpen hopen hx]
      ext v
      have h0 := congrArg (fun M ↦ M ![v]) (hzero x hx)
      simpa [iteratedFDeriv_one_apply] using h0
    have hconst : ∀ x ∈ Ω, g x = g x₀ := fun x hx ↦
      hconv.is_const_of_fderivWithin_eq_zero (hg.differentiableOn (by simp)) hfd hx hx₀
    refine ⟨fun _ ↦ g x₀, ?_, hconst⟩
    exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.C (g x₀), (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
        fun _ ↦ by simp⟩
  | k + 1, Ω, hopen, hconv, ⟨x₀, hx₀⟩, g, hg, hzero => by
    have hfd_at : ∀ x ∈ Ω, ContDiffAt ℝ (k + 1) (fderiv ℝ g) x := fun x hx ↦
      (hg.contDiffAt (hopen.mem_nhds hx)).fderiv_right (by norm_cast)
    have ih_l : ∀ l : Fin d, ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
        EqOn (fun x ↦ fderiv ℝ g x (EuclideanSpace.single l 1)) (p : Euc[d] → ℝ) Ω := by
      intro l
      let e_l := EuclideanSpace.single l (1 : ℝ)
      let L : (Euc[d] →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_l
      let g_l : Euc[d] → ℝ := fun x ↦ fderiv ℝ g x e_l
      have hg_l_cd : ContDiffOn ℝ (k + 1) g_l Ω := fun x hx ↦
        (L.contDiff.contDiffAt.comp x (hfd_at x hx)).contDiffWithinAt
      refine exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero k hopen hconv ⟨x₀, hx₀⟩
        hg_l_cd fun x hx ↦ ?_
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      calc ‖iteratedFDeriv ℝ (k + 1) g_l x‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ g) x‖ :=
            L.norm_iteratedFDeriv_comp_left (hfd_at x hx) le_rfl
        _ = ‖L‖ * ‖iteratedFDeriv ℝ (k + 2) g x‖ := by rw [norm_iteratedFDeriv_fderiv]
        _ = 0 := by rw [hzero x hx, norm_zero, mul_zero]
    choose p hp_mem hp_eq using ih_l
    choose r hr_deg hr_eq using fun l : Fin d ↦
      Module.mem_polyFunSubmodule_euclidean_iff.mp (hp_mem l)
    choose Q hQ_deg hQ_eq using fun l : Fin d ↦ exists_poly_integral_line x₀.ofLp (hr_deg l)
    let R_tot : MvPolynomial (Fin d) ℝ := MvPolynomial.C (g x₀) +
      ∑ l : Fin d, (MvPolynomial.X l - MvPolynomial.C (x₀.ofLp l)) * Q l
    have hR_deg : R_tot ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1) := by
      refine Submodule.add_mem _ (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.zero_le _)
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)))
        (Submodule.sum_mem _ fun l _ ↦ ?_)
      rw [sub_mul, MvPolynomial.C_mul']
      refine Submodule.sub_mem _ ?_ (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.le_succ k)
          (Submodule.smul_mem _ (x₀.ofLp l) (hQ_deg l)))
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hQl := (MvPolynomial.mem_restrictTotalDegree (Fin d) k (Q l)).mp (hQ_deg l)
      have hXl : (MvPolynomial.X l : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X (R := ℝ) l).le
      omega
    refine ⟨fun x ↦ MvPolynomial.eval x.ofLp R_tot,
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨R_tot, hR_deg, fun _ ↦ rfl⟩, fun x hx ↦ ?_⟩
    let γ : ℝ → Euc[d] := fun t ↦ x₀ + t • (x - x₀)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
      have hcomb : γ t = (1 - t) • x₀ + t • x := by
        simp only [γ, smul_sub, sub_smul, one_smul]; module
      rw [hcomb]
      exact hconv hx₀ hx (by linarith [ht.1, ht.2]) ht.1 (by ring)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ t) (x - x₀)) t := fun t ht ↦ by
      have hdiff : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        ((hg.contDiffAt (hopen.mem_nhds (hγ_mem t ht))).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt γ (x - x₀) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
      exact hdiff.comp_hasDerivAt t hline
    have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ g (γ t) (x - x₀) =
        ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l)) := by
      intro t ht
      have hvec : x - x₀ = ∑ l : Fin d, (x.ofLp l - x₀.ofLp l) • EuclideanSpace.single l 1 := by
        ext i
        simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hpl : fderiv ℝ g (γ t) (EuclideanSpace.single l 1) = p l (γ t) :=
        hp_eq l (hγ_mem t ht)
      rw [map_smul, smul_eq_mul, hpl, hr_eq l (γ t)]
      have hcoord : (γ t).ofLp = fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i) := by
        ext i; simp [γ, smul_eq_mul]
      rw [hcoord]
    have hcont_l : ∀ l : Fin d, Continuous fun t : ℝ ↦
        (x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l) :=
      fun l ↦ continuous_const.mul ((continuous_mvPolynomial_eval (r l)).comp
        (continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)))
    have hcont_d : ContinuousOn (fun t ↦ fderiv ℝ g (γ t) (x - x₀)) (Icc 0 1) := by
      have hcont_d' : ContinuousOn (fun t ↦ ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l))) (Icc 0 1) :=
        Continuous.continuousOn (continuous_finsetSum Finset.univ fun l _ ↦ hcont_l l)
      exact hcont_d'.congr fun t ht ↦ hderiv_eq t ht
    have hftc' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    rw [hγ0, hγ1] at hftc'
    have hint_eq : ∫ t in (0 : ℝ)..1, fderiv ℝ g (γ t) (x - x₀) =
        ∑ l : Fin d, (x.ofLp l - x₀.ofLp l) * MvPolynomial.eval x.ofLp (Q l) := by
      have hcongr : EqOn (fun t ↦ fderiv ℝ g (γ t) (x - x₀))
          (fun t ↦ ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
            MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l)))
          (uIcc 0 1) := fun t ht ↦ hderiv_eq t (by simpa [uIcc_of_le zero_le_one] using ht)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, hQ_eq l x.ofLp]
      · exact fun l _ ↦ (hcont_l l).intervalIntegrable 0 1
    simp only [R_tot, map_add, MvPolynomial.eval_C, map_sum, map_mul, map_sub, MvPolynomial.eval_X]
    linarith

/-- On any nonempty open convex `Ω : Opens Euc[d]`, if `u ∈ W^{k+1,2}(Ω)` satisfies
`Wkp.iteratedGradient k u = 0`, then `Wkp.value (k + 1) u` agrees a.e. on `Ω` with a polynomial
in `Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero {d : ℕ} {Ω : Opens Euc[d]}
    (hconv : Convex ℝ (Ω : Set Euc[d])) (hne : (Ω : Set Euc[d]).Nonempty)
    (k : ℕ) {u : Wkp volume Ω 2 (k + 1)} (hu : Wkp.iteratedGradient k u = 0) :
    ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
      (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] (p : Euc[d] → ℝ) := by
  obtain ⟨g, hg, hug, hzero⟩ := exists_contDiff_ae_eq_of_iteratedGradient_eq_zero k hu
  obtain ⟨p, hp, hgp⟩ := exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero k Ω.isOpen hconv
    hne (hg.of_le (by simp)) hzero
  refine ⟨p, hp, hug.trans ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hgp hx

end PolynomialKernel

end FiniteElement

end
