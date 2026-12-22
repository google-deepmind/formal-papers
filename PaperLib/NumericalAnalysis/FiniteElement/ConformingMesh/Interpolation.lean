module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BrambleHilbert
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.ZeroBoundary
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Edge Uniqueness, Boundary Trace Vanishing, and Shared-Point Continuity on Planar Meshes

This module develops the geometric and Sobolev trace-compatibility primitives needed for global
degree-`k` (`k ≥ 1`) conforming Lagrange finite-element interpolation on `(σ, Q)`-conforming planar
simplicial meshes `hmesh : IsConformingMesh Ω mesh σ Q` in `ℝ²`.

## Main declarations

* `FiniteElement.eqOn_segment_of_eq_principalNode`, `FiniteElement.facePrincipalLattice`,
  `FiniteElement.principalNode_facePrincipalLattice`,
  `FiniteElement.simplexFace_eq_segment_succAbove`, `FiniteElement.eqOn_simplexFace_of_sharedFace`:
  degree-`k` edge polynomial uniqueness from `k + 1` equispaced principal lattice nodes on shared
  edges of planar triangles.
* `FiniteElement.exists_ball_interior_of_mem_openSimplexFace`,
  `FiniteElement.openSimplexFace_subset_simplexFace`,
  `FiniteElement.mem_openSimplexFace_iff_mem_simplexFace_ne`,
  `FiniteElement.mem_openSimplexFace_of_simplexFace_eq`: local half-space ball neighborhoods and
  characterizations of open simplicial facets.
* `FiniteElement.triangleWkpToCont_eq_zero_on_boundaryFacet_of_mem_w1p0`,
  `FiniteElement.triangleWkpToCont_eq_zero_of_mem_frontier_of_mem_w1p0`: continuous `W^{k+1,2}`
  trace vanishing on `∂Ω` for `W^{1,2}_0(Ω)` functions, including at pinch and fan boundary
  vertices.
* `FiniteElement.triangleWkpToCont_eq_of_mem_interior_domain`,
  `FiniteElement.triangleWkpToCont_eq_of_mem_inter_of_mem_w1p0`: agreement of `triangleWkpToCont`
  across shared edges and vertices of adjacent triangles.

## References

* Xuejun Xu, Shangyou Zhang, *A family of stabilizer-free virtual elements on triangular
  meshes*, arXiv:2309.09660 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Polynomial
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Edge Polynomial Uniqueness and Principal-Lattice Facet Alignment -/

section EdgeUniqueness

private def evalLineSeg (a b : Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X

private lemma eval_evalLineSeg (a b : Fin 2 → ℝ) (t : ℝ) (r : MvPolynomial (Fin 2) ℝ) :
    (evalLineSeg a b r).eval t = MvPolynomial.eval (fun i ↦ a i + t * (b i - a i)) r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [evalLineSeg]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    simp [evalLineSeg]
    ring

private lemma evalLineSeg_monomial_natDegree_le (a b : Fin 2 → ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    (evalLineSeg a b (MvPolynomial.monomial s c)).natDegree ≤ ∑ i : Fin 2, s i := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  refine (Polynomial.natDegree_C_mul_le c _).trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_pow]
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hdeg1 : (evalLineSeg a b (MvPolynomial.X i)).natDegree ≤ 1 := by
    simp only [evalLineSeg, MvPolynomial.aeval_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  simpa only [mul_one] using Nat.mul_le_mul_left (s i) hdeg1

private lemma evalLineSeg_natDegree_le (a b : Fin 2 → ℝ) {k : ℕ} {r : MvPolynomial (Fin 2) ℝ}
    (hr : r ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    (evalLineSeg a b r).natDegree ≤ k := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have hr_sum : r = ∑ s ∈ r.support, MvPolynomial.monomial s (r.coeff s) := r.as_sum
  rw [hr_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  refine (evalLineSeg_monomial_natDegree_le a b s (r.coeff s)).trans ?_
  have hs_deg : s.sum (fun _ e ↦ e) ≤ k :=
    (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hr
  have hsum : ∑ i : Fin 2, s i = s.sum (fun _ e ↦ e) :=
    (Finsupp.sum_fintype s (fun _ e ↦ e) fun _ ↦ rfl).symm
  exact hsum.le.trans hs_deg

/-- Two planar polynomials of degree at most `k ≥ 1` agreeing at `k + 1` equispaced nodes on
`segment ℝ a b` agree identically on `segment ℝ a b`. -/
theorem eqOn_segment_of_eq_principalNode {k : ℕ} (hk : 1 ≤ k) {p₁ p₂ : Euc[2] → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule Euc[2] k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Euc[2] k) (a b : Euc[2])
    (heq : ∀ j : Fin (k + 1),
      p₁ ((1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b) =
        p₂ ((1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b)) :
    EqOn p₁ p₂ (segment ℝ a b) := by
  have hp : p₁ - p₂ ∈ Module.polyFunSubmodule Euc[2] k :=
    (Module.polyFunSubmodule Euc[2] k).sub_mem hp₁ hp₂
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  let Q : ℝ[X] := evalLineSeg a.ofLp b.ofLp r
  have hQ_deg : Q.natDegree ≤ k := evalLineSeg_natDegree_le a.ofLp b.ofLp hr
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS_inj : Function.Injective (fun j : Fin (k + 1) ↦ (j : ℝ) / k) := fun j₁ j₂ h ↦ by
    have : (j₁ : ℝ) = j₂ := (div_left_inj₀ hkpos.ne').mp h
    exact Fin.ext (Nat.cast_injective this)
  have hS_zero : ∀ j : Fin (k + 1), Q.eval ((j : ℝ) / k) = 0 := by
    intro j
    rw [eval_evalLineSeg]
    have hpt : ((1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b).ofLp =
        fun i ↦ a.ofLp i + ((j : ℝ) / k) * (b.ofLp i - a.ofLp i) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hpt, ← hpr ((1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b)]
    exact sub_eq_zero.mpr (heq j)
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hS_inj hS_zero
    (by rw [Fintype.card_fin]; exact hQ_deg.trans_lt (Nat.lt_succ_self k))
  intro x hx
  rw [segment_eq_image] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have hpt : ((1 - t) • a + t • b).ofLp =
      fun i ↦ a.ofLp i + t * (b.ofLp i - a.ofLp i) := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h0 : Q.eval t = 0 := by simp [hQ0]
  rw [eval_evalLineSeg, ← hpt, ← hpr] at h0
  exact sub_eq_zero.mp h0

private lemma fin_three_succAbove_eq (i : Fin 3) :
    (i = 0 ∧ Fin.succAbove i 0 = 1 ∧ Fin.succAbove i 1 = 2) ∨
    (i = 1 ∧ Fin.succAbove i 0 = 0 ∧ Fin.succAbove i 1 = 2) ∨
    (i = 2 ∧ Fin.succAbove i 0 = 0 ∧ Fin.succAbove i 1 = 1) := by
  fin_cases i <;> decide

/-- `k + 1` principal lattice indices on face `i` of a planar `2`-simplex (`j : Fin (k + 1)`). -/
def facePrincipalLattice (i : Fin 3) (k : ℕ) (j : Fin (k + 1)) :
    MvPolynomial.PrincipalLattice 2 k :=
  ⟨fun m ↦
    if Fin.castSucc m = Fin.succAbove i 0 then k - j.val
    else if Fin.castSucc m = Fin.succAbove i 1 then j.val
    else 0, by
    rw [Fin.sum_univ_two]
    rcases fin_three_succAbove_eq i with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ <;>
      simp [h0, h1]; omega⟩

theorem principalNode_facePrincipalLattice (T : MeshSimplex[2]) (i : Fin 3) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (k + 1)) :
    T.principalNode (facePrincipalLattice i k j) =
      (1 - (j : ℝ) / k) • T.points (Fin.succAbove i 0) +
        ((j : ℝ) / k) • T.points (Fin.succAbove i 1) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hksub : (((k - j.val : ℕ) : ℝ) / k) = 1 - (j : ℝ) / k := by
    rw [Nat.cast_sub (by omega : j.val ≤ k), sub_div, div_self hkpos.ne']
  rw [Affine.Simplex.principalNode_eq_sum_smul, Fin.sum_univ_three]
  change Affine.Simplex.principalWeights 2 k (facePrincipalLattice i k j) (Fin.castSucc 0) •
        T.points 0 +
      Affine.Simplex.principalWeights 2 k (facePrincipalLattice i k j) (Fin.castSucc 1) •
        T.points 1 +
      Affine.Simplex.principalWeights 2 k (facePrincipalLattice i k j) (Fin.last 2) •
        T.points 2 = _
  rw [Affine.Simplex.principalWeights_castSucc_of_pos hk,
    Affine.Simplex.principalWeights_castSucc_of_pos hk,
    Affine.Simplex.principalWeights_last_of_pos hk, MvPolynomial.barycentricSlack_def,
    Fin.sum_univ_two]
  rcases fin_three_succAbove_eq i with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ <;>
    simp [facePrincipalLattice, h0, h1, hksub,
      show k - (k - j.val) = j.val by omega,
      show k - (k - j.val + j.val) = 0 by omega]

theorem simplexFace_eq_segment_succAbove (T : MeshSimplex[2]) (i : Fin 3) :
    simplexFace T i =
      segment ℝ (T.points (Fin.succAbove i 0)) (T.points (Fin.succAbove i 1)) := by
  let a := Fin.succAbove i 0
  let b := Fin.succAbove i 1
  have hai : i ≠ a := (Fin.succAbove_ne i 0).symm
  have hbi : i ≠ b := (Fin.succAbove_ne i 1).symm
  have hab : a ≠ b := (Fin.succAbove_right_injective).ne (by decide)
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, a, b} := by
    ext m
    rcases fin_three_succAbove_eq i with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
      fin_cases m <;> simp [a, b, ha, hb]
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
    have hxi : barycentricCoord T i x = 0 := hx.2
    have hsum := sum_barycentricCoord T x
    rw [huniv, Finset.sum_insert (by simp [hai, hbi]),
      Finset.sum_insert (by simp [hab]), Finset.sum_singleton, hxi, zero_add] at hsum
    have hx_comb := (simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis T).sum_coord_apply_eq_one x), huniv,
      Finset.sum_insert (by simp [hai, hbi]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton] at hx_comb
    simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hx_comb
    rw [hxi, zero_smul, zero_add] at hx_comb
    rw [segment_eq_image]
    refine ⟨barycentricCoord T b x, ⟨hn b, by linarith [hn a]⟩, ?_⟩
    dsimp only
    rw [show 1 - barycentricCoord T b x = barycentricCoord T a x by linarith]
    exact hx_comb
  · rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let w : Fin 3 → ℝ := fun m ↦ if m = a then 1 - t else if m = b then t else 0
    have hw_nn : ∀ m : Fin 3, 0 ≤ w m := fun m ↦ by dsimp only [w]; split_ifs <;> linarith
    have hw_sum : ∑ m : Fin 3, w m = 1 := by
      rw [huniv, Finset.sum_insert (by simp [hai, hbi]), Finset.sum_insert (by simp [hab]),
        Finset.sum_singleton]
      simp [w, hai, hbi, hab.symm]
    have hcomb : Finset.univ.affineCombination ℝ T.points w = (1 - t) • T.points a +
        t • T.points b := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, huniv,
        Finset.sum_insert (by simp [hai, hbi]), Finset.sum_insert (by simp [hab]),
        Finset.sum_singleton]
      simp [w, hai, hbi, hab.symm]
    have hbar : ∀ m : Fin 3, barycentricCoord T m ((1 - t) • T.points a + t • T.points b) = w m :=
      fun m ↦ by
        rw [← hcomb, barycentricCoord_def]
        exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ m) hw_sum
    refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun m ↦ ?_, ?_⟩
    · rw [hbar m]; exact hw_nn m
    · change barycentricCoord T i _ = 0
      rw [hbar i]; simp [w, hai, hbi]

private lemma segment_endpoints_eq_of_eq {a b c d : Euc[2]} (hab : a ≠ b)
    (hseg : segment ℝ a b = segment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hacd : a ∈ segment ℝ c d := hseg ▸ left_mem_segment ℝ a b
  have hbcd : b ∈ segment ℝ c d := hseg ▸ right_mem_segment ℝ a b
  have hcab : c ∈ segment ℝ a b := hseg.symm ▸ left_mem_segment ℝ c d
  have hdab : d ∈ segment ℝ a b := hseg.symm ▸ right_mem_segment ℝ c d
  rw [segment_eq_image] at hacd hbcd hcab hdab
  rcases hacd with ⟨t_a, ⟨hta0, hta1⟩, hta_eq⟩
  rcases hbcd with ⟨t_b, ⟨htb0, htb1⟩, htb_eq⟩
  rcases hcab with ⟨s_c, ⟨hsc0, hsc1⟩, hsc_eq⟩
  rcases hdab with ⟨s_d, ⟨hsd0, hsd1⟩, hsd_eq⟩
  have hne_ba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hta_comb : (1 - t_a) • c + t_a • d =
      a + ((1 - t_a) * s_c + t_a * s_d) • (b - a) := by
    rw [← hsc_eq, ← hsd_eq]; module
  have htb_comb : (1 - t_b) • c + t_b • d =
      a + ((1 - t_b) * s_c + t_b * s_d) • (b - a) := by
    rw [← hsc_eq, ← hsd_eq]; module
  have hca : (1 - t_a) * s_c + t_a * s_d = 0 := by
    have h0 : ((1 - t_a) * s_c + t_a * s_d) • (b - a) = 0 := by
      have := hta_eq.symm.trans hta_comb
      exact add_eq_left.mp this.symm
    exact (smul_eq_zero.mp h0).resolve_right hne_ba
  have hcb : (1 - t_b) * s_c + t_b * s_d = 1 := by
    have h0 : ((1 - t_b) * s_c + t_b * s_d) • (b - a) = (1 : ℝ) • (b - a) := by
      rw [one_smul]
      have hsub : b = a + ((1 - t_b) * s_c + t_b * s_d) • (b - a) := htb_eq.symm.trans htb_comb
      exact eq_sub_of_add_eq' hsub.symm
    exact smul_left_injective ℝ hne_ba h0
  by_cases hta0' : t_a = 0
  · subst hta0'
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hca
    have ha_c : a = c := by rw [← hsc_eq, hca]; simp
    have htb_s : t_b * s_d = 1 := by simpa [hca] using hcb
    have hsd1' : s_d = 1 := by nlinarith
    have hb_d : b = d := by rw [← hsd_eq, hsd1']; simp
    exact Or.inl ⟨ha_c, hb_d⟩
  · have hta_pos : 0 < t_a := lt_of_le_of_ne hta0 (Ne.symm hta0')
    have hsd0' : s_d = 0 := by nlinarith
    have ha_d : a = d := by rw [← hsd_eq, hsd0']; simp
    have hcb' : (1 - t_b) * s_c = 1 := by simpa [hsd0'] using hcb
    have hsc1' : s_c = 1 := by nlinarith
    have hb_c : b = c := by rw [← hsc_eq, hsc1']; simp
    exact Or.inr ⟨ha_d, hb_c⟩

/-- On any shared face `simplexFace T₁ i₁ = simplexFace T₂ i₂` (`k ≥ 1`), the local degree-`k`
Lagrange interpolants `simplexLagrangeInterpFun T₁ k g` and `simplexLagrangeInterpFun T₂ k g`
agree identically. -/
theorem eqOn_simplexFace_of_sharedFace {T₁ T₂ : MeshSimplex[2]} {i₁ i₂ : Fin 3}
    (hface : simplexFace T₁ i₁ = simplexFace T₂ i₂) {k : ℕ} (hk : 1 ≤ k) (g : Euc[2] → ℝ) :
    EqOn (simplexLagrangeInterpFun T₁ k g) (simplexLagrangeInterpFun T₂ k g)
      (simplexFace T₁ i₁) := by
  let a := T₁.points (Fin.succAbove i₁ 0)
  let b := T₁.points (Fin.succAbove i₁ 1)
  let c := T₂.points (Fin.succAbove i₂ 0)
  let d := T₂.points (Fin.succAbove i₂ 1)
  have hab : a ≠ b := T₁.independent.injective.ne ((Fin.succAbove_right_injective).ne (by decide))
  have hseg : segment ℝ a b = segment ℝ c d := by
    rw [← simplexFace_eq_segment_succAbove T₁ i₁, ← simplexFace_eq_segment_succAbove T₂ i₂, hface]
  rw [simplexFace_eq_segment_succAbove T₁ i₁]
  refine eqOn_segment_of_eq_principalNode hk
    (simplexLagrangeInterpFun_mem T₁ k g) (simplexLagrangeInterpFun_mem T₂ k g) a b fun j ↦ ?_
  have hnode₁ : (1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b =
      T₁.principalNode (facePrincipalLattice i₁ k j) :=
    (principalNode_facePrincipalLattice T₁ i₁ hk j).symm
  rw [hnode₁, simplexLagrangeInterpFun_apply_principalNode]
  rcases segment_endpoints_eq_of_eq hab hseg with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · have hnode₂ : T₁.principalNode (facePrincipalLattice i₁ k j) =
        T₂.principalNode (facePrincipalLattice i₂ k j) := by
      rw [principalNode_facePrincipalLattice T₁ i₁ hk j,
        principalNode_facePrincipalLattice T₂ i₂ hk j]
      change (1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b =
        (1 - (j : ℝ) / k) • c + ((j : ℝ) / k) • d
      rw [hac, hbd]
    rw [hnode₂, simplexLagrangeInterpFun_apply_principalNode]
  · let j' : Fin (k + 1) := ⟨k - j.val, by omega⟩
    have hnode₂ : T₁.principalNode (facePrincipalLattice i₁ k j) =
        T₂.principalNode (facePrincipalLattice i₂ k j') := by
      rw [principalNode_facePrincipalLattice T₁ i₁ hk j,
        principalNode_facePrincipalLattice T₂ i₂ hk j']
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hj' : ((j' : ℕ) : ℝ) / k = 1 - (j : ℝ) / k := by
        change ((k - j.val : ℕ) : ℝ) / k = 1 - (j : ℝ) / k
        rw [Nat.cast_sub (by omega : j.val ≤ k), sub_div, div_self hkpos.ne']
      change (1 - (j : ℝ) / k) • a + ((j : ℝ) / k) • b =
        (1 - ((j' : ℕ) : ℝ) / k) • c + (((j' : ℕ) : ℝ) / k) • d
      rw [hj', show 1 - (1 - (j : ℝ) / k) = (j : ℝ) / k by ring, had, hbc, add_comm]
    rw [hnode₂, simplexLagrangeInterpFun_apply_principalNode]

end EdgeUniqueness

/-! ### 2. Boundary Trace Vanishing and Global Continuous Gluing -/

section GlobalContinuityAndTraces

theorem exists_ball_interior_of_mem_openSimplexFace (T : MeshSimplex[2]) (i : Fin 3)
    {x₀ : Euc[2]} (hx₀ : x₀ ∈ openSimplexFace T i) :
    ∃ δ > 0, (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ < simplexFacetThreshold T i →
          z ∈ interior T.closedInterior) ∧
      (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ ≤ simplexFacetThreshold T i → z ∈ T.closedInterior) ∧
      (∀ z ∈ Metric.ball x₀ δ,
        ⟪z, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i → z ∈ openSimplexFace T i) := by
  have hx₀_p : x₀ ∈ openPolyhedronFacet (simplexOutwardNormal T) (simplexFacetThreshold T) i :=
    openSimplexFace_eq_openPolyhedronFacet T i ▸ hx₀
  obtain ⟨δ₀, hδ₀, hopen, hfront⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace
    (norm_simplexOutwardNormal T) (simplexFacetThreshold T) hx₀_p
  have hop : IsOpen {z : Euc[2] | ∀ j : Fin 3, j ≠ i → 0 < barycentricCoord T j z} := by
    have heq : {z : Euc[2] | ∀ j : Fin 3, j ≠ i → 0 < barycentricCoord T j z} =
        ⋂ j ∈ (Finset.univ.filter fun j : Fin 3 ↦ j ≠ i),
          {z : Euc[2] | 0 < barycentricCoord T j z} := by
      ext z; simp
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (barycentricCoord T j).continuous_of_finiteDimensional
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hop x₀ (fun j hj ↦ hx₀.2 j hj)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun z hz hlt ↦ ?_, fun z hz hle ↦ ?_, fun z hz heq ↦ ?_⟩
  · have hz₀ : z ∈ Metric.ball x₀ δ₀ := (Metric.ball_subset_ball (min_le_left _ _)) hz
    rw [interior_closedInterior_eq_openPolyhedron]
    exact ((Set.ext_iff.mp hopen z).mpr ⟨hlt, hz₀⟩).1
  · have hz₀ : z ∈ Metric.ball x₀ δ₀ := (Metric.ball_subset_ball (min_le_left _ _)) hz
    rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset ((interior_closedInterior_eq_openPolyhedron T).symm ▸
        ((Set.ext_iff.mp hopen z).mpr ⟨hlt, hz₀⟩).1)
    · rw [← closure_interior_closedInterior T, interior_closedInterior_eq_openPolyhedron]
      exact frontier_subset_closure (((Set.ext_iff.mp hfront z).mpr
        ⟨mem_polyhedronHyperplane_iff.mpr heq, hz₀⟩).1)
  · have hz₀ : z ∈ Metric.ball x₀ δ₀ := (Metric.ball_subset_ball (min_le_left _ _)) hz
    have hz₁ : z ∈ Metric.ball x₀ δ₁ := (Metric.ball_subset_ball (min_le_right _ _)) hz
    have hz_cl : z ∈ T.closedInterior := by
      rw [← closure_interior_closedInterior T, interior_closedInterior_eq_openPolyhedron]
      exact frontier_subset_closure (((Set.ext_iff.mp hfront z).mpr
        ⟨mem_polyhedronHyperplane_iff.mpr heq, hz₀⟩).1)
    have hz_poly : z ∈ closedPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T) :=
      closedInterior_eq_closedPolyhedron T ▸ hz_cl
    have hne : (openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)).Nonempty :=
      interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T
    have hz_face : z ∈ simplexFace T i := by
      rw [simplexFace_eq_polyhedronFacet, polyhedronFacet_eq_closedPolyhedron_inter hne]
      exact ⟨hz_poly, mem_polyhedronHyperplane_iff.mpr heq⟩
    exact ⟨hz_face.2, fun j hj ↦ hball₁ hz₁ j hj⟩

private noncomputable def normalSplitAffineIsometry (ν : Euc[2]) (hν : ‖ν‖ = 1) :
    WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] Euc[2] :=
  let v₀ := -ν
  let hv₀ : ‖v₀‖ = 1 := by simp [v₀, hν]
  let v₁ : Euc[2] := WithLp.toLp 2 ![-(ν.ofLp 1), ν.ofLp 0]
  have hv₁ : ‖v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    have hsq : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simp only [v₁, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hperp : ⟪v₀, v₁⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v₀, v₁, dotProduct, Fin.sum_univ_two, star_trivial]; ring
  have hortho : Orthonormal ℝ ![v₀, v₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hv₀, hv₁, hperp, real_inner_comm]
  let b : OrthonormalBasis (Fin 2) ℝ Euc[2] :=
    OrthonormalBasis.mk hortho
      (hortho.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).ge
  let L : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Euc[2] :=
    { toLinearEquiv :=
        { toFun := fun p ↦ p.fst • v₀ + p.snd • v₁
          map_add' := fun p q ↦ by simp [add_smul]; module
          map_smul' := fun c p ↦ by simp [smul_smul]
          invFun := fun z ↦ WithLp.toLp 2 (⟪z, v₀⟫, ⟪z, v₁⟫)
          left_inv := fun p ↦ by
            apply (WithLp.ext_iff 2).2
            refine Prod.ext ?_ ?_
            · simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
                hv₀, one_pow, mul_one]
              have hperp' : ⟪v₁, v₀⟫ = 0 := (real_inner_comm v₀ v₁).trans hperp
              rw [hperp', mul_zero, add_zero]
              rfl
            · simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
                hv₁, one_pow, mul_one, hperp, mul_zero, zero_add]
              rfl
          right_inv := fun z ↦ by
            have hbasis := b.sum_repr' z
            simpa [b, Fin.sum_univ_two, real_inner_comm] using hbasis }
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        change ‖p.fst • v₀ + p.snd • v₁‖ ^ 2 = _
        have hL : ‖p.fst • v₀ + p.snd • v₁‖ ^ 2 =
            p.fst ^ 2 * ‖v₀‖ ^ 2 + 2 * (p.fst * p.snd) * ⟪v₀, v₁⟫ + p.snd ^ 2 * ‖v₁‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
          ring
        rw [hL, hv₀, hv₁, hperp]
        simp [Real.norm_eq_abs, sq_abs] }
  L.toAffineIsometryEquiv

private lemma normalSplitAffineIsometry_apply (ν : Euc[2]) (hν : ‖ν‖ = 1)
    (y : WithLp 2 (ℝ × ℝ)) :
    ⟪normalSplitAffineIsometry ν hν y, ν⟫ = -y.fst := by
  let v₁ : Euc[2] := WithLp.toLp 2 ![-(ν.ofLp 1), ν.ofLp 0]
  change ⟪y.fst • (-ν) + y.snd • v₁, ν⟫ = -y.fst
  have hperp : ⟪-ν, v₁⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v₁, dotProduct, Fin.sum_univ_two, star_trivial]; ring
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
    real_inner_self_eq_norm_sq, hν, one_pow, mul_neg, mul_one]
  have hv1 : ⟪v₁, ν⟫ = 0 := by
    have h1 : ⟪v₁, -ν⟫ = 0 := (real_inner_comm (-ν) v₁).trans hperp
    simpa [inner_neg_right] using h1
  rw [hv1, mul_zero, add_zero]

private lemma normalSplitAffineIsometry_symm_fst (ν : Euc[2]) (hν : ‖ν‖ = 1) (z : Euc[2]) :
    ((normalSplitAffineIsometry ν hν).symm z).fst = -⟪z, ν⟫ := by
  have hz := normalSplitAffineIsometry_apply ν hν ((normalSplitAffineIsometry ν hν).symm z)
  rw [AffineIsometryEquiv.apply_symm_apply] at hz
  linarith

private lemma contDiff_normalSplitAffineIsometry (ν : Euc[2]) (hν : ‖ν‖ = 1) :
    ContDiff ℝ ∞ (normalSplitAffineIsometry ν hν) := by
  let v₁ : Euc[2] := WithLp.toLp 2 ![-(ν.ofLp 1), ν.ofLp 0]
  let L : WithLp 2 (ℝ × ℝ) →L[ℝ] Euc[2] :=
    (WithLp.fstL (𝕜 := ℝ) 2 ℝ ℝ).smulRight (-ν) + (WithLp.sndL (𝕜 := ℝ) 2 ℝ ℝ).smulRight v₁
  have hEq : (normalSplitAffineIsometry ν hν : WithLp 2 (ℝ × ℝ) → Euc[2]) = L := by
    ext y; rfl
  rw [hEq]
  exact L.contDiff

private lemma mem_openSimplexFace_midpoint_combination (T : MeshSimplex[2]) (i : Fin 3)
    {x : Euc[2]} (hx : x ∈ simplexFace T i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let x_mid := ((1 / 2 : ℝ) • T.points (Fin.succAbove i 0) +
      (1 / 2 : ℝ) • T.points (Fin.succAbove i 1))
    (1 - θ) • x + θ • x_mid ∈ openSimplexFace T i := by
  intro x_mid
  let a := Fin.succAbove i 0
  let b := Fin.succAbove i 1
  have hai : i ≠ a := (Fin.succAbove_ne i 0).symm
  have hbi : i ≠ b := (Fin.succAbove_ne i 1).symm
  have hab : a ≠ b := (Fin.succAbove_right_injective).ne (by decide)
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, a, b} := by
    ext n
    rcases fin_three_succAbove_eq i with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
      fin_cases n <;> simp [a, b, ha, hb]
  have hbar_mid : ∀ m : Fin 3, barycentricCoord T m x_mid =
      if m = a then 1 / 2 else if m = b then 1 / 2 else 0 := by
    intro m
    let w : Fin 3 → ℝ := fun n ↦ if n = a then 1 / 2 else if n = b then 1 / 2 else 0
    have hw_sum : ∑ n : Fin 3, w n = 1 := by
      rw [huniv, Finset.sum_insert (by simp [hai, hbi]), Finset.sum_insert (by simp [hab]),
        Finset.sum_singleton]
      simp [w, hai, hbi, hab.symm]; norm_num
    have hcomb : Finset.univ.affineCombination ℝ T.points w = x_mid := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, huniv,
        Finset.sum_insert (by simp [hai, hbi]), Finset.sum_insert (by simp [hab]),
        Finset.sum_singleton]
      simp [w, hai, hbi, hab.symm, x_mid, a, b]
    rw [← hcomb, barycentricCoord_def]
    exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ m) hw_sum
  have hbar_aff : ∀ m : Fin 3, barycentricCoord T m ((1 - θ) • x + θ • x_mid) =
      (1 - θ) * barycentricCoord T m x + θ * barycentricCoord T m x_mid := fun m ↦ by
    have hpt : (1 - θ) • x + θ • x_mid = AffineMap.lineMap x x_mid θ := by
      rw [AffineMap.lineMap_apply_module]
    rw [hpt, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  rw [mem_openSimplexFace_iff]
  refine ⟨?_, fun j hji ↦ ?_⟩
  · rw [hbar_aff i, hx.2, hbar_mid i, ite_eq_right (fun h ↦ hai h),
      ite_eq_right (fun h ↦ hbi h)]
    ring
  · rw [hbar_aff j, hbar_mid j]
    have hxj : 0 ≤ barycentricCoord T j x :=
      (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1 j
    have hj_ab : j = a ∨ j = b := by
      rcases fin_three_succAbove_eq i with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
        fin_cases j <;> simp [a, b, ha, hb] at hji ⊢
    rcases hj_ab with rfl | rfl
    · simp only [↓reduceIte]; nlinarith
    · simp only [hab.symm, ↓reduceIte]; nlinarith

/-- Every open simplex facet `openSimplexFace T i` is contained in its closed facet
`simplexFace T i`. -/
theorem openSimplexFace_subset_simplexFace {d : ℕ} (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    openSimplexFace T i ⊆ simplexFace T i := fun x hx ↦ by
  rw [mem_openSimplexFace_iff] at hx
  refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T x).mpr fun j ↦ ?_, hx.1⟩
  by_cases h : j = i
  · subst h; exact hx.1.ge
  · exact (hx.2 j h).le

private lemma w1p0_clm_mem_w1p0 {Ωo : Opens Euc[2]} {H : Opens (WithLp 2 (ℝ × ℝ))}
    (T_op : W1p0 volume Ωo 2 →L[ℝ] W1p volume H 2)
    (htest : ∀ φ : 𝓓(Ωo, ℝ),
      T_op ⟨W1p.ofTestFunctionₗ volume Ωo 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ ∈
        w1p0Submodule volume H 2)
    {v : W1p volume Ωo 2} (hv0 : v ∈ w1p0Submodule volume Ωo 2) :
    T_op ⟨v, hv0⟩ ∈ w1p0Submodule volume H 2 := by
  let s : Set (W1p volume Ωo 2) :=
    Subtype.val '' (T_op ⁻¹' (w1p0Submodule volume H 2 : Set (W1p volume H 2)))
  have hs : IsClosed s :=
    ((w1p0Submodule volume Ωo 2).isClosed.isClosedEmbedding_subtypeVal).isClosedMap _
      ((w1p0Submodule volume H 2).isClosed.preimage T_op.continuous)
  have htest' : ∀ φ : 𝓓(Ωo, ℝ), W1p.ofTestFunctionₗ volume Ωo 2 φ ∈ s := fun φ ↦
    ⟨⟨W1p.ofTestFunctionₗ volume Ωo 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, htest φ, rfl⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := w1p0Submodule_subset_of_isClosed hs htest' hv0
  have hv_eq_w : T_op ⟨v, hv0⟩ = T_op w := congrArg T_op (Subtype.ext hw_eq.symm)
  rw [hv_eq_w]
  exact hw_mem

private lemma w1p0_cutoff_halfSpace_mem {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[2]} {i : Fin 3} (hbd : simplexFace T i ⊆ frontier Ω)
    {x₀ : Euc[2]} {δ : ℝ}
    (hb_face : ∀ z ∈ Metric.ball x₀ δ,
      ⟪z, simplexOutwardNormal T i⟫ = simplexFacetThreshold T i → z ∈ openSimplexFace T i)
    {χ : Euc[2] → ℝ} {M : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_tsupp : tsupport χ ⊆ Metric.ball x₀ δ) (hM0 : 0 ≤ M)
    (hχM : ∀ x : Euc[2], |χ x| ≤ M) (hgradχM : ∀ x : Euc[2], ‖∇ χ x‖ ≤ M)
    {v : W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hv0 : v ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    let ν := simplexOutwardNormal T i
    let a := simplexFacetThreshold T i
    let hν := norm_simplexOutwardNormal T i
    let gMap : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] Euc[2] := normalSplitAffineIsometry ν hν
    let H : Opens (WithLp 2 (ℝ × ℝ)) := normalHalfSpace (-a)
    let Ωo : Opens Euc[2] := ⟨Ω, hmesh.isOpen⟩
    let extOp : W1p0 volume Ωo 2 →L[ℝ] W1p volume H 2 :=
      (W1p.restrictL (le_top : H ≤ ⊤)).comp
        ((W1p.compAffineIsometryEquivL (p := 2) (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ))))
            (V := (⊤ : Opens Euc[2])) gMap rfl).comp
          ((W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).comp
            ((w1p0Submodule volume (⊤ : Opens Euc[2]) 2).toSubmodule.subtypeL.comp
              (W1p0.extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top))))
    extOp ⟨v, hv0⟩ ∈ w1p0Submodule volume H 2 := by
  intro ν a hν gMap H Ωo extOp
  refine w1p0_clm_mem_w1p0 extOp (fun φ ↦ ?_) hv0
  let K : Set (WithLp 2 (ℝ × ℝ)) := gMap.symm '' (tsupport χ ∩ tsupport φ)
  have hK_cpt : IsCompact K :=
    (hχ_cpt.isCompact.inter φ.hasCompactSupport.isCompact).image
      gMap.symm.toHomeomorph.continuous
  have hK_miss : K ∩ {y : WithLp 2 (ℝ × ℝ) | y.fst = -a} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨z, ⟨hzχ, hzφ⟩, rfl⟩, hy_fst⟩
    have hz_ball : z ∈ Metric.ball x₀ δ := hχ_tsupp hzχ
    have hz_thr : ⟪z, ν⟫ = a := by
      have hfst := normalSplitAffineIsometry_symm_fst ν hν z
      change ((normalSplitAffineIsometry ν hν).symm z).fst = -a at hy_fst
      linarith
    have hz_face : z ∈ openSimplexFace T i := hb_face z hz_ball hz_thr
    have hz_fr : z ∈ frontier Ω := hbd (openSimplexFace_subset_simplexFace T i hz_face)
    exact (hmesh.isOpen.frontier_eq ▸ hz_fr).2 (φ.tsupport_subset hzφ)
  let ψFun : WithLp 2 (ℝ × ℝ) → ℝ :=
    fun y ↦ if -a < y.fst then χ (gMap y) * φ (gMap y) else 0
  have hgMap_cd : ContDiff ℝ ∞ gMap := contDiff_normalSplitAffineIsometry ν hν
  have hψ_cd : ContDiff ℝ ∞ ψFun := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases lt_trichotomy (-a) y.fst with hlt | heq | hgt
    · have hnhds : ψFun =ᶠ[𝓝 y] fun w ↦ χ (gMap w) * φ (gMap w) := by
        filter_upwards [(isOpen_lt continuous_const (WithLp.continuous_fst 2 ℝ ℝ)).mem_nhds
          hlt] with w hw
        simp [ψFun, hw]
      have hcψ := (hχ.comp hgMap_cd).mul (φ.contDiff.comp hgMap_cd)
      exact hcψ.contDiffAt.congr_of_eventuallyEq hnhds
    · have hy_nmem : y ∉ K := fun hyK ↦
        Set.eq_empty_iff_forall_notMem.mp hK_miss y ⟨hyK, heq.symm⟩
      have hnhds : ψFun =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hy_nmem] with w hw
        have hzw : gMap w ∉ tsupport χ ∩ tsupport φ := fun hm ↦
          hw ⟨gMap w, hm, gMap.symm_apply_apply w⟩
        have h0 : χ (gMap w) * φ (gMap w) = 0 := by
          by_cases h1 : gMap w ∈ tsupport χ
          · have h2 : gMap w ∉ tsupport φ := fun hm ↦ hzw ⟨h1, hm⟩
            simp [image_eq_zero_of_notMem_tsupport h2]
          · simp [image_eq_zero_of_notMem_tsupport h1]
        simp [ψFun, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hnhds
    · have hnhds : ψFun =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt (WithLp.continuous_fst 2 ℝ ℝ) continuous_const).mem_nhds
          hgt] with w hw
        simp [ψFun, not_lt.mpr hw.le]
      exact contDiffAt_const.congr_of_eventuallyEq hnhds
  have hψ_sub : support ψFun ⊆ K ∩ {y : WithLp 2 (ℝ × ℝ) | -a ≤ y.fst} := by
    intro y hy
    have hlt : -a < y.fst := by
      by_contra hle; simp [ψFun, hle] at hy
    have hmul : χ (gMap y) * φ (gMap y) ≠ 0 := by simpa [ψFun, hlt] using hy
    refine ⟨⟨gMap y, ⟨subset_tsupport _ (left_ne_zero_of_mul hmul),
      subset_tsupport _ (right_ne_zero_of_mul hmul)⟩, gMap.symm_apply_apply y⟩, hlt.le⟩
  have hK_half : IsCompact (K ∩ {y : WithLp 2 (ℝ × ℝ) | -a ≤ y.fst}) :=
    hK_cpt.inter_right (isClosed_le continuous_const (WithLp.continuous_fst 2 ℝ ℝ))
  have hψ_tsupp_sub : tsupport ψFun ⊆ (H : Set (WithLp 2 (ℝ × ℝ))) := by
    intro y hy
    have hy_mem : y ∈ K ∩ {w : WithLp 2 (ℝ × ℝ) | -a ≤ w.fst} :=
      closure_minimal hψ_sub hK_half.isClosed hy
    have hne : y.fst ≠ -a := fun heq ↦
      Set.eq_empty_iff_forall_notMem.mp hK_miss y ⟨hy_mem.1, heq⟩
    exact (mem_normalHalfSpace (-a) y).mpr (lt_of_le_of_ne hy_mem.2 hne.symm)
  let ψ : 𝓓(H, ℝ) := ⟨ψFun, hψ_cd,
    HasCompactSupport.of_support_subset_isCompact hK_half hψ_sub, hψ_tsupp_sub⟩
  have heq_ext : extOp ⟨W1p.ofTestFunctionₗ volume Ωo 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ = W1p.ofTestFunctionₗ volume H 2 ψ := by
    apply W1p.ext_value
    apply Lp.ext
    let Φ : 𝓓((⊤ : Opens Euc[2]), ℝ) := TestFunction.monoCLM ℝ φ
    have hext0 : (W1p0.extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top
        ⟨W1p.ofTestFunctionₗ volume Ωo 2 φ,
          W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p volume (⊤ : Opens Euc[2]) 2) =
        W1p.ofTestFunctionₗ volume (⊤ : Opens Euc[2]) 2 Φ := by
      apply Subtype.ext
      exact (W1p0.coe_extendByZeroL le_top _).trans
        (Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top φ)
    let w_top : W1p volume (⊤ : Opens Euc[2]) 2 :=
      W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
        (W1p.ofTestFunctionₗ volume (⊤ : Opens Euc[2]) 2 Φ)
    have hw_ae : (W1p.value w_top : Euc[2] → ℝ) =ᵐ[volume] fun z ↦ χ z * Φ z := by
      have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens Euc[2]))
        (p := 2) hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
        (W1p.ofTestFunctionₗ volume (⊤ : Opens Euc[2]) 2 Φ)
      have h2 := testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens Euc[2])) 2 Φ
      simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2
      dsimp only [w_top]
      rw [W1p.contDiffSMulL_apply]
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, W1p.value_ofTestFunctionₗ, hz2, smul_eq_mul]
    have hcomp_ae : (W1p.value (W1p.compAffineIsometryEquivL (p := 2)
        (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (V := (⊤ : Opens Euc[2])) gMap rfl w_top) :
        WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume] fun y ↦ χ (gMap y) * Φ (gMap y) := by
      have hc1 := W1p.value_compAffineIsometryEquivL_ae (p := 2)
        (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (V := (⊤ : Opens Euc[2])) gMap rfl w_top
      simp only [Opens.coe_top, Measure.restrict_univ] at hc1
      filter_upwards [hc1, (AffineIsometryEquiv.measurePreserving gMap).quasiMeasurePreserving.ae
        hw_ae] with y hy1 hy2
      exact hy1.trans hy2
    filter_upwards [W1p.value_restrictL_ae (p := 2) (le_top : H ≤ ⊤) _,
      ae_restrict_of_ae hcomp_ae,
      testFunctionLp_apply_ae (mu := volume) (Omega := H) 2 ψ,
      ae_restrict_mem H.isOpen.measurableSet] with y hy1 hy2 hy3 hyH
    have hlt_y : -a < y.fst := (mem_normalHalfSpace (-a) y).mp hyH
    have hψy : (ψ : WithLp 2 (ℝ × ℝ) → ℝ) y = χ (gMap y) * φ (gMap y) := by
      simp [ψ, ψFun, hlt_y]
    have hmono_y : Φ (gMap y) = φ (gMap y) := by
      simp [Φ, TestFunction.monoCLM_apply]
    have hextOp_eq : extOp ⟨W1p.ofTestFunctionₗ volume Ωo 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
        W1p.restrictL (le_top : H ≤ ⊤)
          (W1p.compAffineIsometryEquivL (p := 2)
            (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (V := (⊤ : Opens Euc[2])) gMap rfl w_top) :=
      congrArg (W1p.restrictL (le_top : H ≤ ⊤))
        (congrArg (W1p.compAffineIsometryEquivL (p := 2)
          (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (V := (⊤ : Opens Euc[2])) gMap rfl)
          (congrArg (W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)) hext0))
    rw [hextOp_eq, hy1, hy2, hmono_y, W1p.value_ofTestFunctionₗ, hy3, hψy]
  rw [heq_ext]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

private lemma w1p0_cutoff_halfSpace_ae {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {i : Fin 3}
    {x₀ : Euc[2]} {δ : ℝ}
    (hb_int : ∀ z ∈ Metric.ball x₀ δ,
      ⟪z, simplexOutwardNormal T i⟫ < simplexFacetThreshold T i → z ∈ interior T.closedInterior)
    {χ : Euc[2] → ℝ} {M : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_tsupp : tsupport χ ⊆ Metric.ball x₀ δ) (hM0 : 0 ≤ M)
    (hχM : ∀ x : Euc[2], |χ x| ≤ M) (hgradχM : ∀ x : Euc[2], ‖∇ χ x‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    let ν := simplexOutwardNormal T i
    let a := simplexFacetThreshold T i
    let hν := norm_simplexOutwardNormal T i
    let gMap : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] Euc[2] := normalSplitAffineIsometry ν hν
    let H : Opens (WithLp 2 (ℝ × ℝ)) := normalHalfSpace (-a)
    let Ωo : Opens Euc[2] := ⟨Ω, hmesh.isOpen⟩
    let u_T := Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u
    let g_T := triangleWkpToCont T hk u_T
    let v_H : W1p volume H 2 :=
      ((W1p.restrictL (le_top : H ≤ ⊤)).comp
        ((W1p.compAffineIsometryEquivL (p := 2) (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ))))
            (V := (⊤ : Opens Euc[2])) gMap rfl).comp
          ((W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).comp
            ((w1p0Submodule volume (⊤ : Opens Euc[2]) 2).toSubmodule.subtypeL.comp
              (W1p0.extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top)))))
        ⟨Wkp.firstOrder k u, hu0⟩
    (W1p.value v_H : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict H]
      fun y ↦ χ (gMap y) * g_T (gMap y) := by
  intro ν a hν gMap H Ωo u_T g_T v_H
  let u_top0 : W1p0 volume (⊤ : Opens Euc[2]) 2 :=
    W1p0.extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top
      ⟨Wkp.firstOrder k u, hu0⟩
  let u_top : W1p volume (⊤ : Opens Euc[2]) 2 := u_top0
  let w_top : W1p volume (⊤ : Opens Euc[2]) 2 :=
    W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) u_top
  have hu_top_ae : ∀ᵐ z ∂volume, z ∈ (Ωo : Set Euc[2]) →
      W1p.value u_top z = Wkp.value (k + 1) u z := by
    have h1 : W1p.value u_top =ᵐ[volume.restrict Ωo] Wkp.value (k + 1) u := by
      have hr : W1p.restrictL (le_top : Ωo ≤ (⊤ : Opens Euc[2])) u_top =
          Wkp.firstOrder k u :=
        W1p0.restrictL_extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top
          ⟨Wkp.firstOrder k u, hu0⟩
      have hae := (W1p.value_restrictL_ae (le_top : Ωo ≤ (⊤ : Opens Euc[2])) u_top).symm
      rw [hr, Wkp.value_firstOrder] at hae
      exact hae
    exact (ae_restrict_iff' Ωo.isOpen.measurableSet).mp h1
  have hgT_ae : ∀ᵐ z ∂volume, z ∈ interior T.closedInterior →
      Wkp.value (k + 1) u z = g_T z := by
    have hr : Wkp.value (k + 1) u_T =ᵐ[volume.restrict (interior T.closedInterior)]
        Wkp.value (k + 1) u := by
      rw [← coe_triangleOpens]
      exact Wkp.value_restrictL_ae (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u
    have hcomb := hr.symm.trans (triangleWkpToCont_ae_eq T hk u_T)
    exact (ae_restrict_iff' isOpen_interior.measurableSet).mp hcomb
  have hw_top_ae : (W1p.value w_top : Euc[2] → ℝ) =ᵐ[volume]
      fun z ↦ χ z * W1p.value u_top z := by
    have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens Euc[2]))
      (p := 2) hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) u_top
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    dsimp only [w_top]
    rw [W1p.contDiffSMulL_apply]
    filter_upwards [h1] with z hz
    rw [hz, smul_eq_mul]
  have hc1 := W1p.value_compAffineIsometryEquivL_ae (p := 2)
    (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ)))) (V := (⊤ : Opens Euc[2])) gMap rfl w_top
  simp only [Opens.coe_top, Measure.restrict_univ] at hc1
  filter_upwards [W1p.value_restrictL_ae (p := 2) (le_top : H ≤ ⊤) _,
    ae_restrict_of_ae hc1,
    ae_restrict_of_ae
      ((AffineIsometryEquiv.measurePreserving gMap).quasiMeasurePreserving.ae hw_top_ae),
    ae_restrict_of_ae
      ((AffineIsometryEquiv.measurePreserving gMap).quasiMeasurePreserving.ae hu_top_ae),
    ae_restrict_of_ae
      ((AffineIsometryEquiv.measurePreserving gMap).quasiMeasurePreserving.ae hgT_ae),
    ae_restrict_mem H.isOpen.measurableSet] with y hy1 hy2 hy3 hy4 hy5 hyH
  have hv_eq : W1p.value v_H y = χ (gMap y) * W1p.value u_top (gMap y) := by
    change W1p.value (W1p.restrictL (le_top : H ≤ ⊤)
      (W1p.compAffineIsometryEquivL (p := 2) (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ))))
        (V := (⊤ : Opens Euc[2])) gMap rfl w_top)) y = _
    rw [hy1, hy2, hy3]
  rw [hv_eq]
  by_cases hyb : gMap y ∈ Metric.ball x₀ δ
  · have hy_int : gMap y ∈ interior T.closedInterior := by
      have hlt_y : -a < y.fst := (mem_normalHalfSpace (-a) y).mp hyH
      have happ : ⟪gMap y, ν⟫ = -y.fst := normalSplitAffineIsometry_apply ν hν y
      exact hb_int (gMap y) hyb (by change ⟪gMap y, ν⟫ < a; linarith)
    rw [hy4 (hmesh.interior_subset hT hy_int), hy5 hy_int]
  · have hy_nt : gMap y ∉ tsupport χ := fun hm ↦ hyb (hχ_tsupp hm)
    change χ (gMap y) * W1p.value u_top (gMap y) = χ (gMap y) * g_T (gMap y)
    rw [image_eq_zero_of_notMem_tsupport hy_nt, zero_mul, zero_mul]

/-- If `u ∈ W^{k+1,2}(Ω)` (`k ≥ 1`) satisfies `Wkp.firstOrder k u ∈ W^{1,2}_0(Ω)`, then its
continuous representative on `T` vanishes identically on every boundary facet `simplexFace T i ⊆
frontier Ω`. -/
theorem triangleWkpToCont_eq_zero_on_boundaryFacet_of_mem_w1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {i : Fin 3} (hbd : simplexFace T i ⊆ frontier Ω)
    {k : ℕ} (hk : 1 ≤ k) {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ∀ x ∈ simplexFace T i,
      triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u) x = 0 := by
  let Ωo : Opens Euc[2] := ⟨Ω, hmesh.isOpen⟩
  let u_T := Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u
  let g_T := triangleWkpToCont T hk u_T
  have hcont_g : ContinuousOn g_T T.closedInterior := continuousOn_triangleWkpToCont T hk u_T
  have hopen_zero : ∀ x₀ ∈ openSimplexFace T i, g_T x₀ = 0 := by
    intro x₀ hx₀
    let ν := simplexOutwardNormal T i
    let a := simplexFacetThreshold T i
    have hν : ‖ν‖ = 1 := norm_simplexOutwardNormal T i
    obtain ⟨δ, hδ, hb_int, hb_cl, hb_face⟩ :=
      exists_ball_interior_of_mem_openSimplexFace T i hx₀
    obtain ⟨χ, M, hχ, _, hχ_one, hχ_cpt, hχ_tsupp, hM0, hχM, hgradχM⟩ :=
      (isCompact_closedBall x₀ (δ / 2)).exists_contDiff_cutoff_with_bounds
        isOpen_ball (closedBall_subset_ball (half_lt_self hδ))
    let gMap : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] Euc[2] := normalSplitAffineIsometry ν hν
    let H : Opens (WithLp 2 (ℝ × ℝ)) := normalHalfSpace (-a)
    let extOp : W1p0 volume Ωo 2 →L[ℝ] W1p volume H 2 :=
      (W1p.restrictL (le_top : H ≤ ⊤)).comp
        ((W1p.compAffineIsometryEquivL (p := 2) (U := (⊤ : Opens (WithLp 2 (ℝ × ℝ))))
            (V := (⊤ : Opens Euc[2])) gMap rfl).comp
          ((W1p.contDiffSMulL χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)).comp
            ((w1p0Submodule volume (⊤ : Opens Euc[2]) 2).toSubmodule.subtypeL.comp
              (W1p0.extendByZeroL (Omega := Ωo) (Omega' := (⊤ : Opens Euc[2])) le_top))))
    let v_H : W1p volume H 2 := extOp ⟨Wkp.firstOrder k u, hu0⟩
    have hv_H_mem : v_H ∈ w1p0Submodule volume H 2 :=
      w1p0_cutoff_halfSpace_mem hmesh hbd hb_face hχ hχ_cpt hχ_tsupp hM0 hχM hgradχM hu0
    have hv_H_ae : (W1p.value v_H : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict H]
        fun y ↦ χ (gMap y) * g_T (gMap y) :=
      w1p0_cutoff_halfSpace_ae hmesh hT hb_int hχ hχ_tsupp hM0 hχM hgradχM hk hu0
    let g_ext : WithLp 2 (ℝ × ℝ) → ℝ := fun y ↦ χ (gMap y) * g_T (gMap y)
    have hcont_ext : ContinuousOn g_ext {y : WithLp 2 (ℝ × ℝ) | -a ≤ y.fst} := by
      intro y hy
      by_cases hyb : gMap y ∈ Metric.ball x₀ δ
      · have hopen_ball : IsOpen (gMap ⁻¹' Metric.ball x₀ δ) :=
          isOpen_ball.preimage gMap.toHomeomorph.continuous
        have hmem_T : ∀ w ∈ {w : WithLp 2 (ℝ × ℝ) | -a ≤ w.fst} ∩ gMap ⁻¹' Metric.ball x₀ δ,
            gMap w ∈ T.closedInterior := fun w ⟨hw1, hw2⟩ ↦ by
          have hw1' : -a ≤ w.fst := hw1
          have happ : ⟪gMap w, ν⟫ = -w.fst := normalSplitAffineIsometry_apply ν hν w
          exact hb_cl (gMap w) hw2 (by change ⟪gMap w, ν⟫ ≤ a; linarith)
        have hc1 : ContinuousAt (fun w ↦ χ (gMap w)) y :=
          hχ.continuous.continuousAt.comp gMap.toHomeomorph.continuous.continuousAt
        have hc2 : ContinuousWithinAt (fun w ↦ g_T (gMap w))
            ({w : WithLp 2 (ℝ × ℝ) | -a ≤ w.fst} ∩ gMap ⁻¹' Metric.ball x₀ δ) y :=
          (hcont_g.continuousWithinAt (hmem_T y ⟨hy, hyb⟩)).comp
            gMap.toHomeomorph.continuous.continuousWithinAt hmem_T
        exact (hc1.continuousWithinAt.mul (hc2.mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (hopen_ball.mem_nhds hyb))))
      · have hopen_c : IsOpen (gMap ⁻¹' (tsupport χ)ᶜ) :=
          (isOpen_compl_iff.mpr (isClosed_tsupport (f := χ))).preimage
            gMap.toHomeomorph.continuous
        have hy_nt : gMap y ∉ tsupport χ := fun hm ↦ hyb (hχ_tsupp hm)
        have hzero : g_ext =ᶠ[𝓝[{w : WithLp 2 (ℝ × ℝ) | -a ≤ w.fst}] y] 0 := by
          filter_upwards [nhdsWithin_le_nhds (hopen_c.mem_nhds hy_nt)] with w hw
          change χ (gMap w) * g_T (gMap w) = 0
          rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
        have hy0 : g_ext y = 0 := by
          change χ (gMap y) * g_T (gMap y) = 0
          rw [image_eq_zero_of_notMem_tsupport hy_nt, zero_mul]
        exact continuousWithinAt_const.congr_of_eventuallyEq hzero hy0
    have htr_zero : W1p.halfSpaceTrace ENNReal.ofNat_ne_top (-a) v_H = 0 :=
      W1p.halfSpaceTrace_eq_zero_of_w1p0 ENNReal.ofNat_ne_top (-a) ⟨v_H, hv_H_mem⟩
    have htr_ae : ∀ᵐ s ∂(volume : Measure ℝ), g_ext (WithLp.toLp 2 (-a, s)) = 0 := by
      have hz0 : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top (-a) v_H : ℝ → ℝ) =ᵐ[volume] 0 := by
        rw [htr_zero]; exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top (-a)
        hcont_ext hv_H_ae, hz0] with s hs hz
      rw [hz] at hs
      exact hs.symm
    have hcont_line : Continuous fun s : ℝ ↦ g_ext (WithLp.toLp 2 (-a, s)) := by
      have hmap : Continuous fun s : ℝ ↦ WithLp.toLp 2 (-a, s) := by fun_prop
      exact hcont_ext.comp_continuous hmap fun s ↦ by simp
    have hline_zero : ∀ s : ℝ, g_ext (WithLp.toLp 2 (-a, s)) = 0 := fun s ↦
      (hcont_line.ae_eq_iff_eq volume continuous_const).mp htr_ae |> fun h ↦ congrFun h s
    have hs₀ : WithLp.toLp 2 (-a, (gMap.symm x₀).snd) = gMap.symm x₀ := by
      apply (WithLp.ext_iff 2).2
      refine Prod.ext ?_ rfl
      have hfst := normalSplitAffineIsometry_symm_fst ν hν x₀
      have hx₀_thr : ⟪x₀, ν⟫ = a :=
        (openSimplexFace_eq_openPolyhedronFacet T i ▸ hx₀).2.1
      change (-a) = ((normalSplitAffineIsometry ν hν).symm x₀).fst
      linarith
    have hmul0 := hline_zero (gMap.symm x₀).snd
    rw [hs₀] at hmul0
    dsimp only [g_ext] at hmul0
    rw [AffineIsometryEquiv.apply_symm_apply] at hmul0
    have hχ1 : χ x₀ = 1 := interior_subset (hχ_one (mem_closedBall_self (half_pos hδ).le))
    simpa [hχ1] using hmul0
  intro x hx
  let x_mid := (1 / 2 : ℝ) • T.points (Fin.succAbove i 0) +
    (1 / 2 : ℝ) • T.points (Fin.succAbove i 1)
  have hx_tend : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x +
      ((1 : ℝ) / ((n : ℝ) + 2)) • x_mid) atTop (𝓝 x) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul
      (tendsto_const_nhds (x := x))).add (ht0.smul (tendsto_const_nhds (x := x_mid)))
  have hmem_T : ∀ n : ℕ, (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x +
      ((1 : ℝ) / ((n : ℝ) + 2)) • x_mid ∈ T.closedInterior := fun n ↦
    openSimplexFace_subset_simplexFace T i
      (mem_openSimplexFace_midpoint_combination T i hx (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith)) |>.1
  have hval0 : ∀ n : ℕ, g_T ((1 - (1 : ℝ) / ((n : ℝ) + 2)) • x +
      ((1 : ℝ) / ((n : ℝ) + 2)) • x_mid) = 0 := fun n ↦
    hopen_zero _ (mem_openSimplexFace_midpoint_combination T i hx (by positivity) (by
      rw [div_lt_one (by positivity)]; linarith))
  exact tendsto_nhds_unique
    ((hcont_g x hx.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx_tend, .of_forall hmem_T⟩))
    (tendsto_const_nhds.congr' (.of_forall fun n ↦ (hval0 n).symm))

private lemma isConnected_punctured_ball_euc2 (v : Euc[2]) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball v r \ {v}) :=
  TauCeti.isConnected_ball_sdiff_singleton (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) v hr

/-- Pointwise agreement of `triangleWkpToCont` on `Ω ∩ T₁.closedInterior ∩ T₂.closedInterior`. -/
theorem triangleWkpToCont_eq_of_mem_interior_domain {Ωo : Opens Euc[2]}
    {T₁ T₂ : MeshSimplex[2]} (h₁ : (interior T₁.closedInterior : Set Euc[2]) ⊆ Ωo)
    (h₂ : (interior T₂.closedInterior : Set Euc[2]) ⊆ Ωo) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume Ωo 2 (k + 1)) {x : Euc[2]}
    (hxΩ : x ∈ (Ωo : Set Euc[2])) (hx₁ : x ∈ T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) :
    triangleWkpToCont T₁ hk (Wkp.restrictL h₁ (k + 1) u) x =
      triangleWkpToCont T₂ hk (Wkp.restrictL h₂ (k + 1) u) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ωo.isOpen x hxΩ
  let B : Opens Euc[2] := ⟨Metric.ball x r, isOpen_ball⟩
  have hBΩ : B ≤ Ωo := hball
  let u_B := Wkp.restrictL hBΩ (k + 1) u
  obtain ⟨bcf, hbcf⟩ := exists_boundedContinuousL_of_convex (U := B) (convex_ball x r)
    (by simpa [B] using Metric.isBounded_ball) hk
  let g_B : Euc[2] → ℝ := fun z ↦
    @dite ℝ (z ∈ closure (B : Set Euc[2])) (Classical.dec _)
      (fun hz ↦ bcf u_B ⟨z, hz⟩) (fun _ ↦ 0)
  have hcont_gB : ContinuousOn g_B (B : Set Euc[2]) := by
    have hc : Continuous fun z : closure (B : Set Euc[2]) ↦ bcf u_B z := (bcf u_B).continuous
    have hc_cl : ContinuousOn g_B (closure (B : Set Euc[2])) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hc using 1
      ext ⟨z, hz⟩
      exact dite_eq_left hz
    exact hc_cl.mono subset_closure
  have hae_gB : (Wkp.value (k + 1) u_B : Euc[2] → ℝ) =ᵐ[volume.restrict B] g_B := by
    filter_upwards [ae_restrict_of_ae (hbcf u_B), ae_restrict_mem B.isOpen.measurableSet]
      with z hz hzB
    dsimp only [g_B]
    rw [dite_eq_left (subset_closure hzB)]
    exact (hz hzB).symm
  have hagree : ∀ (T : MeshSimplex[2]) (hT : (interior T.closedInterior : Set Euc[2]) ⊆ Ωo),
      x ∈ T.closedInterior →
      triangleWkpToCont T hk (Wkp.restrictL (U := triangleOpens T) hT (k + 1) u) x = g_B x := by
    intro T hT hxT
    let u_T := Wkp.restrictL (U := triangleOpens T) hT (k + 1) u
    have hcont_T : ContinuousOn (triangleWkpToCont T hk u_T) (B ∩ T.closedInterior) :=
      (continuousOn_triangleWkpToCont T hk u_T).mono inter_subset_right
    have hae_int : EqOn (triangleWkpToCont T hk u_T) g_B
        ((B : Set Euc[2]) ∩ interior T.closedInterior) := by
      have hopen : IsOpen ((B : Set Euc[2]) ∩ interior T.closedInterior) :=
        B.isOpen.inter isOpen_interior
      have hae1 : (triangleWkpToCont T hk u_T : Euc[2] → ℝ)
          =ᵐ[volume.restrict ((B : Set Euc[2]) ∩ interior T.closedInterior)] g_B := by
        have hsub_B : (B : Set Euc[2]) ∩ interior T.closedInterior ⊆ B := inter_subset_left
        have hsub_T : (B : Set Euc[2]) ∩ interior T.closedInterior ⊆ interior T.closedInterior :=
          inter_subset_right
        have hsub_T_op :
            (B : Set Euc[2]) ∩ interior T.closedInterior ⊆ (triangleOpens T : Set Euc[2]) := by
          simp [coe_triangleOpens, hsub_T]
        have hu1 := (Wkp.value_restrictL_ae hBΩ (k + 1) u).filter_mono
          (ae_mono (Measure.restrict_mono hsub_B le_rfl))
        have hu2 := (Wkp.value_restrictL_ae (U := triangleOpens T) hT (k + 1) u).filter_mono
          (ae_mono (Measure.restrict_mono hsub_T_op le_rfl))
        have hgT := (triangleWkpToCont_ae_eq T hk u_T).filter_mono
          (ae_mono (Measure.restrict_mono hsub_T le_rfl))
        have hgB := hae_gB.filter_mono (ae_mono (Measure.restrict_mono hsub_B le_rfl))
        exact (hgT.symm.trans (hu2.trans hu1.symm)).trans hgB
      exact Measure.eqOn_open_of_ae_eq hae1 hopen
        ((continuousOn_triangleWkpToCont T hk u_T).mono (inter_subset_right.trans interior_subset))
        (hcont_gB.mono inter_subset_left)
    obtain ⟨y₀, hy₀⟩ := nonempty_interior_closedInterior T
    have htend : Tendsto (fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • (y₀ - x)) atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x)).add (h0.smul (tendsto_const_nhds (x := y₀ - x)))
    have hev : ∀ᶠ n : ℕ in atTop,
        x + (1 / (n + 1 : ℝ)) • (y₀ - x) ∈ (B : Set Euc[2]) ∩ interior T.closedInterior := by
      filter_upwards [htend.eventually (B.isOpen.mem_nhds (Metric.mem_ball_self hr)),
        Filter.eventually_ge_atTop 1] with n hnB hn1
      refine ⟨hnB, ?_⟩
      have hnpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hnle : (1 / (n + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hmem_int := (T.convexHull_eq_closedInterior ▸
        convex_convexHull ℝ (Set.range T.points)).add_smul_sub_mem_interior hxT hy₀
        ⟨hnpos, hnle⟩
      simpa only [vadd_eq_add, vsub_eq_sub] using hmem_int
    have hval_tend : ∀ᶠ n : ℕ in atTop,
        triangleWkpToCont T hk u_T (x + (1 / (n + 1 : ℝ)) • (y₀ - x)) =
          g_B (x + (1 / (n + 1 : ℝ)) • (y₀ - x)) :=
      hev.mono fun n hn ↦ hae_int hn
    exact tendsto_nhds_unique
      (((hcont_T x ⟨Metric.mem_ball_self hr, hxT⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, hev.mono fun n hn ↦ ⟨hn.1, interior_subset hn.2⟩⟩)))
      (((hcont_gB x (Metric.mem_ball_self hr)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, hev.mono fun n hn ↦ hn.1⟩)).congr'
        (hval_tend.mono fun n hn ↦ hn.symm))
  exact (hagree T₁ h₁ hx₁).trans (hagree T₂ h₂ hx₂).symm

private lemma eq_of_mem_two_simplexFaces (S : MeshSimplex[2]) {i j : Fin 3} (hij : i ≠ j)
    {x y : Euc[2]} (hx : x ∈ simplexFace S i ∩ simplexFace S j)
    (hy : y ∈ simplexFace S i ∩ simplexFace S j) : x = y := by
  have hpoint : ∀ z ∈ simplexFace S i ∩ simplexFace S j, ∀ m : Fin 3, m ≠ i → m ≠ j →
      z = S.points m := by
    intro z ⟨hzi, hzj⟩ m hmi hmj
    have hxi : barycentricCoord S i z = 0 := hzi.2
    have hxj : barycentricCoord S j z = 0 := hzj.2
    have hsum := sum_barycentricCoord S z
    have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, m} := by
      ext n; fin_cases i <;> fin_cases j <;> fin_cases m <;> fin_cases n <;> simp_all
    rw [huniv, Finset.sum_insert (by simp [hij, hmi.symm]), Finset.sum_insert (by simp [hmj.symm]),
      Finset.sum_singleton, hxi, hxj, zero_add, zero_add] at hsum
    have hcomb := (simplexAffineBasis S).affineCombination_coord_eq_self z
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis S).sum_coord_apply_eq_one z), huniv,
      Finset.sum_insert (by simp [hij, hmi.symm]), Finset.sum_insert (by simp [hmj.symm]),
      Finset.sum_singleton] at hcomb
    simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hcomb
    rw [hxi, hxj, zero_smul, zero_smul, zero_add, zero_add, hsum, one_smul] at hcomb
    exact hcomb.symm
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact (hpoint x hx 2 (by decide) (by decide)).trans
      (hpoint y hy 2 (by decide) (by decide)).symm
  · exact (hpoint x hx 1 (by decide) (by decide)).trans
      (hpoint y hy 1 (by decide) (by decide)).symm
  · exact (hpoint x hx 2 (by decide) (by decide)).trans
      (hpoint y hy 2 (by decide) (by decide)).symm
  · exact (hpoint x hx 0 (by decide) (by decide)).trans
      (hpoint y hy 0 (by decide) (by decide)).symm
  · exact (hpoint x hx 1 (by decide) (by decide)).trans
      (hpoint y hy 1 (by decide) (by decide)).symm
  · exact (hpoint x hx 0 (by decide) (by decide)).trans
      (hpoint y hy 0 (by decide) (by decide)).symm

theorem mem_openSimplexFace_iff_mem_simplexFace_ne (S : MeshSimplex[2]) (i : Fin 3)
    {x : Euc[2]} :
    x ∈ openSimplexFace S i ↔
      x ∈ simplexFace S i ∧
        x ≠ S.points (Fin.succAbove i 0) ∧ x ≠ S.points (Fin.succAbove i 1) := by
  let a := Fin.succAbove i 0
  let b := Fin.succAbove i 1
  have hai : a ≠ i := Fin.succAbove_ne i 0
  have hbi : b ≠ i := Fin.succAbove_ne i 1
  have hab : a ≠ b := (Fin.succAbove_right_injective).ne (by decide)
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, a, b} := by
    ext m
    rcases fin_three_succAbove_eq i with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
      fin_cases m <;> simp [a, b, ha, hb]
  constructor
  · intro hx
    refine ⟨openSimplexFace_subset_simplexFace S i hx, ?_, ?_⟩
    · intro h0
      have hb0 := hx.2 b hbi
      rw [h0, barycentricCoord_apply_vertex, ite_eq_right (fun h ↦ hab h.symm)] at hb0
      exact lt_irrefl 0 hb0
    · intro h1
      have ha0 := hx.2 a hai
      rw [h1, barycentricCoord_apply_vertex, ite_eq_right (fun h ↦ hab h)] at ha0
      exact lt_irrefl 0 ha0
  · rintro ⟨hx, hna, hnb⟩
    rw [mem_openSimplexFace_iff]
    refine ⟨hx.2, fun j hji ↦ ?_⟩
    have hj_nn : 0 ≤ barycentricCoord S j x :=
      (mem_closedInterior_iff_barycentricCoord_nonneg S x).mp hx.1 j
    refine lt_of_le_of_ne hj_nn fun h0 ↦ ?_
    have hj_ab : j = a ∨ j = b := by
      rcases fin_three_succAbove_eq i with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ <;>
        fin_cases j <;> simp [a, b, ha, hb] at hji ⊢
    rcases hj_ab with rfl | rfl
    · have hb1 : barycentricCoord S b x = 1 := by
        have hsum := sum_barycentricCoord S x
        rw [huniv, Finset.sum_insert (by simp [hai.symm, hbi.symm]),
          Finset.sum_insert (by simp [hab]), Finset.sum_singleton, hx.2, ← h0] at hsum
        linarith
      have hcomb := (simplexAffineBasis S).affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((simplexAffineBasis S).sum_coord_apply_eq_one x), huniv,
        Finset.sum_insert (by simp [hai.symm, hbi.symm]),
        Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hcomb
      simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hcomb
      rw [hx.2, ← h0, hb1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hcomb
      exact hnb hcomb.symm
    · have ha1 : barycentricCoord S a x = 1 := by
        have hsum := sum_barycentricCoord S x
        rw [huniv, Finset.sum_insert (by simp [hai.symm, hbi.symm]),
          Finset.sum_insert (by simp [hab]), Finset.sum_singleton, hx.2, ← h0] at hsum
        linarith
      have hcomb := (simplexAffineBasis S).affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        ((simplexAffineBasis S).sum_coord_apply_eq_one x), huniv,
        Finset.sum_insert (by simp [hai.symm, hbi.symm]),
        Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hcomb
      simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hcomb
      rw [hx.2, ← h0, ha1, zero_smul, zero_smul, one_smul, zero_add, add_zero] at hcomb
      exact hna hcomb.symm

theorem mem_openSimplexFace_of_simplexFace_eq {S S' : MeshSimplex[2]} {i i' : Fin 3}
    (hface : simplexFace S i = simplexFace S' i') {z : Euc[2]} (hz : z ∈ openSimplexFace S i) :
    z ∈ openSimplexFace S' i' := by
  have hz' := (mem_openSimplexFace_iff_mem_simplexFace_ne S i).mp hz
  have hseg : segment ℝ (S.points (Fin.succAbove i 0)) (S.points (Fin.succAbove i 1)) =
      segment ℝ (S'.points (Fin.succAbove i' 0)) (S'.points (Fin.succAbove i' 1)) := by
    rw [← simplexFace_eq_segment_succAbove S i, ← simplexFace_eq_segment_succAbove S' i', hface]
  have hab : S.points (Fin.succAbove i 0) ≠ S.points (Fin.succAbove i 1) :=
    S.independent.injective.ne ((Fin.succAbove_right_injective).ne (by decide))
  refine (mem_openSimplexFace_iff_mem_simplexFace_ne S' i').mpr ⟨hface ▸ hz'.1, ?_⟩
  rcases segment_endpoints_eq_of_eq hab hseg with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0 ▸ hz'.2.1, h1 ▸ hz'.2.2⟩
  · exact ⟨h1 ▸ hz'.2.2, h0 ▸ hz'.2.1⟩

/-- On any conforming planar mesh, `W^{k+1,2}(Ω) ∩ H¹₀(Ω)` (`k ≥ 1`) vanishes at every point of
`T.closedInterior ∩ frontier Ω`, including pinch/fan boundary vertices not lying on a boundary
facet of `T`. -/
theorem triangleWkpToCont_eq_zero_of_mem_frontier_of_mem_w1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {v : Euc[2]} (hvT : v ∈ T.closedInterior) (hvfr : v ∈ frontier Ω) :
    triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u) v = 0 := by
  classical
  by_contra hnz
  let Ωo : Opens Euc[2] := ⟨Ω, hmesh.isOpen⟩
  let S_all : Finset MeshSimplex[2] := mesh.filter fun S ↦ v ∈ S.closedInterior
  let Good : Finset MeshSimplex[2] := S_all.filter fun S ↦
    ∃ hS : S ∈ mesh,
      triangleWkpToCont S hk (Wkp.restrictL (hmesh.interior_subset hS) (k + 1) u) v ≠ 0
  have hT_good : T ∈ Good := by
    simp only [Good, S_all, Finset.mem_filter]
    exact ⟨⟨hT, hvT⟩, hT, hnz⟩
  have hGood_no_bd : ∀ S ∈ Good, ∀ i : Fin 3, v ∈ simplexFace S i →
      ¬ simplexFace S i ⊆ frontier Ω := by
    intro S hS i hvi hbd
    simp only [Good, S_all, Finset.mem_filter] at hS
    obtain ⟨⟨_, _⟩, hSm, hSnz⟩ := hS
    exact hSnz (triangleWkpToCont_eq_zero_on_boundaryFacet_of_mem_w1p0 hmesh hSm hbd hk hu0 v hvi)
  have hGood_partner : ∀ S ∈ Good, ∀ i : Fin 3, v ∈ simplexFace S i →
      ∃ S' ∈ Good, ∃ i' : Fin 3,
        simplexFace S i = simplexFace S' i' ∧
          simplexOutwardNormal S' i' = -simplexOutwardNormal S i := by
    intro S hS i hvi
    have hS_m : S ∈ mesh := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hSnz := (Finset.mem_filter.mp hS).2
    rcases hmesh.facet_dichotomy hS_m i with hbd | ⟨hopen_sub, S', hS', i', hface, hnorm⟩
    · exact ((hGood_no_bd S hS i hvi) hbd).elim
    · have hvS' : v ∈ S'.closedInterior := (hface ▸ hvi).1
      have hS'nz : triangleWkpToCont S' hk
          (Wkp.restrictL (hmesh.interior_subset hS') (k + 1) u) v ≠ 0 := by
        have hcontS := continuousOn_triangleWkpToCont S hk
          (Wkp.restrictL (hmesh.interior_subset hS_m) (k + 1) u)
        have hcontS' := continuousOn_triangleWkpToCont S' hk
          (Wkp.restrictL (hmesh.interior_subset hS') (k + 1) u)
        have heq_open : EqOn
            (triangleWkpToCont S hk (Wkp.restrictL (hmesh.interior_subset hS_m) (k + 1) u))
            (triangleWkpToCont S' hk (Wkp.restrictL (hmesh.interior_subset hS') (k + 1) u))
            (openSimplexFace S i) := fun z hz ↦
          triangleWkpToCont_eq_of_mem_interior_domain
            (hmesh.interior_subset hS_m) (hmesh.interior_subset hS') hk u (hopen_sub hz)
            (openSimplexFace_subset_simplexFace S i hz).1
            (hface ▸ openSimplexFace_subset_simplexFace S i hz).1
        let x_mid := (1 / 2 : ℝ) • S.points (Fin.succAbove i 0) +
          (1 / 2 : ℝ) • S.points (Fin.succAbove i 1)
        have hseq : ∀ n : ℕ, (1 - (1 : ℝ) / ((n : ℝ) + 2)) • v +
            ((1 : ℝ) / ((n : ℝ) + 2)) • x_mid ∈ openSimplexFace S i := fun n ↦
          mem_openSimplexFace_midpoint_combination S i hvi (by positivity) (by
            rw [div_lt_one (by positivity)]; linarith)
        have htend : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • v +
            ((1 : ℝ) / ((n : ℝ) + 2)) • x_mid) atTop (𝓝 v) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul
            (tendsto_const_nhds (x := v))).add (h0.smul (tendsto_const_nhds (x := x_mid)))
        have heq_v : triangleWkpToCont S hk
            (Wkp.restrictL (hmesh.interior_subset hS_m) (k + 1) u) v =
            triangleWkpToCont S' hk
              (Wkp.restrictL (hmesh.interior_subset hS') (k + 1) u) v :=
          tendsto_nhds_unique
            (((hcontS v (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨htend, .of_forall fun n ↦
                (openSimplexFace_subset_simplexFace S i (hseq n)).1⟩)).congr'
              (.of_forall fun n ↦ heq_open (hseq n)))
            ((hcontS' v hvS').tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨htend, .of_forall fun n ↦
                (hface ▸ openSimplexFace_subset_simplexFace S i (hseq n)).1⟩))
        rw [← heq_v]; exact hSnz.2
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS', hvS'⟩, hS', hS'nz⟩,
        i', hface, hnorm⟩
  let BadFaces : Finset (MeshSimplex[2] × Fin 3) :=
    (Good ×ˢ Finset.univ).filter fun p ↦ p.1 ∈ Good ∧ v ∉ simplexFace p.1 p.2
  let BadClosed : Set Euc[2] := ⋃ p ∈ BadFaces, simplexFace p.1 p.2
  have hBad_closed : IsClosed BadClosed :=
    isClosed_biUnion_finset fun p _ ↦ isClosed_simplexFace p.1 p.2
  have hv_nBad : v ∉ BadClosed := by
    simp only [BadClosed, mem_iUnion, exists_prop, BadFaces, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true]
    rintro ⟨p, ⟨_, _, hv_not⟩, hv_in⟩
    exact hv_not hv_in
  obtain ⟨r, hr, hball_miss⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl v hv_nBad
  let W : Set Euc[2] := ⋃ S ∈ Good, S.closedInterior
  have hW_closed : IsClosed W := isClosed_biUnion_finset fun S _ ↦ isClosed_closedInterior S
  let Bstar : Set Euc[2] := Metric.ball v r \ {v}
  have hconn := isConnected_punctured_ball_euc2 v hr
  have hW_open_Bstar : ∀ z ∈ W ∩ Bstar, ∃ δ > 0, Metric.ball z δ ⊆ W := by
    intro z ⟨hzW, hzB⟩
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hzW
    by_cases hz_int : z ∈ interior S.closedInterior
    · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      exact ⟨δ, hδ, hb.trans (interior_subset.trans (subset_biUnion_of_mem hS))⟩
    · have hz_fr : z ∈ frontier S.closedInterior :=
        (isClosed_closedInterior S).frontier_eq ▸ ⟨hzS, hz_int⟩
      rw [frontier_closedInterior_eq_iUnion_simplexFace] at hz_fr
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz_fr
      have hvi : v ∈ simplexFace S i := by
        by_contra hv_not
        exact hball_miss hzB.1 (mem_iUnion₂.mpr ⟨(S, i),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, Finset.mem_univ i⟩, hS, hv_not⟩,
          hzi⟩)
      have hz_open_i : z ∈ openSimplexFace S i := by
        by_contra hz_not
        have hbar_zero : ∃ j : Fin 3, j ≠ i ∧ barycentricCoord S j z = 0 := by
          by_contra hall
          push Not at hall
          exact hz_not ⟨hzi.2, fun j hj ↦ lt_of_le_of_ne
            ((mem_closedInterior_iff_barycentricCoord_nonneg S z).mp hzi.1 j)
            (Ne.symm (hall j hj))⟩
        obtain ⟨j, hji, hzj⟩ := hbar_zero
        have hvj_not : v ∉ simplexFace S j := fun hvj ↦
          hzB.2 (eq_of_mem_two_simplexFaces S hji.symm ⟨hzi, ⟨hzi.1, hzj⟩⟩ ⟨hvi, hvj⟩)
        exact hball_miss hzB.1 (mem_iUnion₂.mpr ⟨(S, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, Finset.mem_univ j⟩, hS, hvj_not⟩,
          ⟨hzi.1, hzj⟩⟩)
      obtain ⟨S', hS', i', hface, hnorm⟩ := hGood_partner S hS i hvi
      have hz_open_i' : z ∈ openSimplexFace S' i' :=
        mem_openSimplexFace_of_simplexFace_eq hface hz_open_i
      obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace S i hz_open_i
      obtain ⟨δ₂, hδ₂, _, hb₂, _⟩ := exists_ball_interior_of_mem_openSimplexFace S' i' hz_open_i'
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
      have hthr_eq : ⟪z, simplexOutwardNormal S i⟫ = simplexFacetThreshold S i :=
        (openSimplexFace_eq_openPolyhedronFacet S i ▸ hz_open_i).2.1
      have hthr_eq' : ⟪z, simplexOutwardNormal S' i'⟫ = simplexFacetThreshold S' i' :=
        (openSimplexFace_eq_openPolyhedronFacet S' i' ▸ hz_open_i').2.1
      by_cases hside : ⟪w, simplexOutwardNormal S i⟫ ≤ simplexFacetThreshold S i
      · exact mem_biUnion hS (hb₁ w ((Metric.ball_subset_ball (min_le_left _ _)) hw) hside)
      · have hw_other : ⟪w, simplexOutwardNormal S' i'⟫ ≤ simplexFacetThreshold S' i' := by
          have : ⟪z, simplexOutwardNormal S' i'⟫ = -⟪z, simplexOutwardNormal S i⟫ := by
            rw [hnorm, inner_neg_right]
          have : ⟪w, simplexOutwardNormal S' i'⟫ = -⟪w, simplexOutwardNormal S i⟫ := by
            rw [hnorm, inner_neg_right]
          linarith
        exact mem_biUnion hS' (hb₂ w ((Metric.ball_subset_ball (min_le_right _ _)) hw) hw_other)
  have hsub_W : Bstar ⊆ W := by
    have hnonempty_W : (W ∩ Bstar).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := nonempty_interior_closedInterior T
      have htend : Tendsto (fun n : ℕ ↦ v + (1 / (n + 1 : ℝ)) • (y₀ - v)) atTop (𝓝 v) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := v)).add
          (h0.smul (tendsto_const_nhds (x := y₀ - v)))
      obtain ⟨n, hn1, hnB⟩ := ((Filter.eventually_ge_atTop 1).and
        (htend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).exists
      have hnpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hnle : (1 / (n + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hmem_int := (T.convexHull_eq_closedInterior ▸
        convex_convexHull ℝ (Set.range T.points)).add_smul_sub_mem_interior hvT hy₀
        ⟨hnpos, hnle⟩
      have hpt : v + (1 / (n + 1 : ℝ)) • (y₀ - v) ∈ interior T.closedInterior := by
        simpa only [vadd_eq_add, vsub_eq_sub] using hmem_int
      have hne_v : v + (1 / (n + 1 : ℝ)) • (y₀ - v) ≠ v := fun heq ↦ by
        have h0 : (1 / (n + 1 : ℝ)) • (y₀ - v) = 0 := add_eq_left.mp heq
        have h1 : y₀ - v = 0 := (smul_eq_zero.mp h0).resolve_left (by positivity)
        have hv_eq : y₀ = v := sub_eq_zero.mp h1
        exact (hmesh.isOpen.frontier_eq ▸ hvfr).2 (hmesh.interior_subset hT (hv_eq ▸ hy₀))
      exact ⟨_, mem_biUnion hT_good (interior_subset hpt), hnB, hne_v⟩
    have hcl_W : IsClosed ((Subtype.val : Bstar → Euc[2]) ⁻¹' W) :=
      hW_closed.preimage continuous_subtypeVal
    have hop_W : IsOpen ((Subtype.val : Bstar → Euc[2]) ⁻¹' W) := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨z, hzB⟩ hzW
      obtain ⟨δ, hδ, hb⟩ := hW_open_Bstar z ⟨hzW, hzB⟩
      exact Filter.mem_of_superset
        (continuousAt_subtypeVal.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
        fun ⟨w, _⟩ hw ↦ hb hw
    have huniv : ((Subtype.val : Bstar → Euc[2]) ⁻¹' W) = univ := by
      have : PreconnectedSpace Bstar := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
      rcases isClopen_iff.mp ⟨hcl_W, hop_W⟩ with hempty | huniv
      · obtain ⟨z, hzW, hzB⟩ := hnonempty_W
        have : (⟨z, hzB⟩ : Bstar) ∈ (∅ : Set Bstar) := hempty ▸ hzW
        exact this.elim
      · exact huniv
    intro z hzB
    have hz_pre : (⟨z, hzB⟩ : Bstar) ∈ (Subtype.val : Bstar → Euc[2]) ⁻¹' W :=
      huniv ▸ mem_univ _
    exact hz_pre
  have hball_cl : Metric.ball v r ⊆ closure Ω := by
    intro z hz
    have hzW : z ∈ W := by
      by_cases hzv : z = v
      · subst hzv; exact mem_biUnion hT_good hvT
      · exact hsub_W ⟨hz, hzv⟩
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hzW
    exact hmesh.closedInterior_subset_closure
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1 hzS
  have hv_int_cl : v ∈ interior (closure Ω) :=
    mem_interior.mpr ⟨Metric.ball v r, hball_cl, isOpen_ball, Metric.mem_ball_self hr⟩
  rw [hmesh.interior_closure] at hv_int_cl
  exact hvfr.2 (by rwa [hmesh.isOpen.interior_eq])

/-- On any conforming planar mesh, `triangleWkpToCont` agrees at every shared point `x ∈
T₁.closedInterior ∩ T₂.closedInterior` whenever `u ∈ W^{k+1,2}(Ω) ∩ H¹₀(Ω)` (`k ≥ 1`). -/
theorem triangleWkpToCont_eq_of_mem_inter_of_mem_w1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₂ : MeshSimplex[2]} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {x : Euc[2]} (hx₁ : x ∈ T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) :
    triangleWkpToCont T₁ hk (Wkp.restrictL (hmesh.interior_subset hT₁) (k + 1) u) x =
      triangleWkpToCont T₂ hk (Wkp.restrictL (hmesh.interior_subset hT₂) (k + 1) u) x := by
  by_cases hxΩ : x ∈ Ω
  · exact triangleWkpToCont_eq_of_mem_interior_domain
      (hmesh.interior_subset hT₁) (hmesh.interior_subset hT₂) hk u hxΩ hx₁ hx₂
  · have hxfr : x ∈ frontier Ω := by
      rw [hmesh.isOpen.frontier_eq]
      exact ⟨hmesh.closedInterior_subset_closure hT₁ hx₁, hxΩ⟩
    exact (triangleWkpToCont_eq_zero_of_mem_frontier_of_mem_w1p0 hmesh hT₁ hk hu0 hx₁ hxfr).trans
      (triangleWkpToCont_eq_zero_of_mem_frontier_of_mem_w1p0 hmesh hT₂ hk hu0 hx₂ hxfr).symm

end GlobalContinuityAndTraces

end FiniteElement

end
