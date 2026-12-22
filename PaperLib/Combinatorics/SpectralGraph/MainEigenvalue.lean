module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Main Eigenvalues, 2-Walk Linearity, and Internal Paths of Simple Graphs

This module develops main eigenvalues of finite simple graphs, 2-walk `(a, b)`-linearity,
Hagos's theorem characterizing graphs with two main eigenvalues, Hou–Tian integrality, the
Hu–Li–Zhu two-vertex parameter formulas, and internal path length bounds in 2-walk-linear graphs,
reusing `SimpleGraph.neighborDegreeSum` and `SimpleGraph.adjEigenvalues`.

## Main declarations

- **Main eigenvalues**: `IsMainEigenvalue`, `isMainEigenvalue_def`, `isMainEigenvalue_iff`,
  `mainEigenvalues`, `mem_mainEigenvalues_iff`, `isMainEigenvalue_iff_exists_eigenvectorBasis`,
  `finite_mainEigenvalues`, `mainEigenvalues_eq_empty_iff`, `nonempty_mainEigenvalues`,
  `Iso.isMainEigenvalue_iff`, `Iso.mainEigenvalues_eq`, `Iso.ncard_mainEigenvalues_eq`,
  `ncard_mainEigenvalues_eq_one_iff`, `ncard_mainEigenvalues_eq_one_iff_nonempty_and_regular`.
- **2-walk linearity, Hagos, Hou–Tian, Hu–Li–Zhu**: `IsTwoWalkLinearWith`,
  `isTwoWalkLinearWith_def`, `IsTwoWalkLinear`, `isTwoWalkLinear_def`,
  `isTwoWalkLinear_iff_exists_isTwoWalkLinearWith`, `IsTwoWalkLinearWith.eq_of_isTwoWalkLinearWith`,
  `isTwoWalkLinearWith_iff_exists_degree_ne`, `Iso.isTwoWalkLinearWith_iff`,
  `Iso.isTwoWalkLinear_iff`, `IsTwoWalkLinearWith.param_eq_of_degree_ne`,
  `IsTwoWalkLinearWith.exists_int_eq`, `IsTwoWalkLinearWith.sq_eq_of_mem_mainEigenvalues`,
  `ncard_mainEigenvalues_eq_two_iff_isTwoWalkLinear`.
- **Internal paths, cycles, and witnesses**: `Walk.IsInternalPath`, `Walk.isInternalPath_def`,
  `Walk.IsInternalCycle`, `Walk.isInternalCycle_def`, `neighborDegreeSum_eq_add_of_degree_eq_two`,
  `Walk.IsPath.neighborDegreeSum_getVert_eq_of_degree_eq_two`,
  `Walk.IsCycle.neighborDegreeSum_getVert_eq_of_degree_eq_two`,
  `IsTwoWalkLinear.length_le_three_of_isInternalPath`,
  `IsTwoWalkLinear.degree_eq_of_isInternalPath_length_three`,
  `IsTwoWalkLinear.not_exists_degree_two_bridge_of_isInternalPath_length_three`,
  `IsTwoWalkLinear.not_exists_path_length_two_bridge_of_isInternalPath_length_three`,
  `isTwoWalkLinearWith_pathGraph_three`, `isTwoWalkLinear_pathGraph_three`,
  `ncard_mainEigenvalues_pathGraph_three`, `ncard_mainEigenvalues_completeGraph_fin_three`,
  `not_isTwoWalkLinear_completeGraph_fin_three`.

## References

* Xiaoxia Fan, Yanfeng Luo, *Tricyclic graphs with exactly two main eigenvalues*,
  arXiv:1012.0963 (2010) (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Main Eigenvalues and Spectral Decomposition of the All-Ones Vector -/

section MainEigenvalue

variable {V : Type*} [Fintype V]

/-- A real number `μ` is a **main eigenvalue** of a finite simple graph `G` if `G.adjMatrix ℝ`
admits a nonzero real eigenvector `x` with eigenvalue `μ` whose coordinate sum `∑ v, x v` is
nonzero. -/
def IsMainEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ (G.adjMatrix ℝ) *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0

/-- Definitional expansion of `SimpleGraph.IsMainEigenvalue`. -/
theorem isMainEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.IsMainEigenvalue μ ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ (G.adjMatrix ℝ) *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isMainEigenvalue_iff (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.IsMainEigenvalue μ ↔ ∃ x : V → ℝ, (G.adjMatrix ℝ) *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0 :=
  ⟨fun ⟨x, _, hm, hs⟩ ↦ ⟨x, hm, hs⟩,
   fun ⟨x, hm, hs⟩ ↦ ⟨x, fun hx0 ↦ hs (by simp [hx0]), hm, hs⟩⟩

/-- The set of real main eigenvalues of a finite simple graph `G`. -/
def mainEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ := {μ | G.IsMainEigenvalue μ}

@[simp, grind =]
theorem mem_mainEigenvalues_iff (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ G.mainEigenvalues ↔ G.IsMainEigenvalue μ := Iff.rfl

private noncomputable def adjEigenbasis [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

private lemma mulVec_adjEigenbasis [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    (G.adjMatrix ℝ) *ᵥ (G.adjEigenbasis i).ofLp =
      G.adjEigenvalues i • (G.adjEigenbasis i).ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hval : G.isHermitian_adjMatrix_real.eigenvalues (e i) = G.adjEigenvalues i := by
    rw [G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq, adjEigenvalues_def]
  simpa [adjEigenbasis, OrthonormalBasis.reindex_apply, e, hval] using
    G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)

private lemma sum_eq_sum_repr_mul_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ V) :
    ∑ v : V, x.ofLp v = ∑ i : Fin (Fintype.card V),
      ((G.adjEigenbasis.repr x).ofLp i) * (∑ v : V, (G.adjEigenbasis i).ofLp v) := by
  conv_lhs => rw [← G.adjEigenbasis.sum_repr x]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- A real number `μ` is a main eigenvalue of `G` if and only if some eigenvector in the
orthonormal eigenbasis of `G.adjMatrix ℝ` has eigenvalue `μ` and nonzero coordinate sum. -/
theorem isMainEigenvalue_iff_exists_eigenvectorBasis [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    G.IsMainEigenvalue μ ↔
      ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = μ ∧
        ∑ v : V, (G.isHermitian_adjMatrix_real.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i)).ofLp v ≠ 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [isMainEigenvalue_iff]
  constructor
  · rintro ⟨x, hmul, hsum⟩
    let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have hcoeff_zero : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ≠ μ →
        (G.adjEigenbasis.repr xE).ofLp i = 0 := fun i hne ↦ by
      have hsymm := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real)
        (G.adjEigenbasis i) xE).symm
      rw [WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply, xE] using hmul :
          ((G.adjMatrix ℝ).toEuclideanLin xE).ofLp = (μ • xE).ofLp),
        WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using G.mulVec_adjEigenbasis i :
          ((G.adjMatrix ℝ).toEuclideanLin (G.adjEigenbasis i)).ofLp =
            (G.adjEigenvalues i • G.adjEigenbasis i).ofLp),
        inner_smul_right, inner_smul_left, RCLike.conj_to_real,
        ← G.adjEigenbasis.repr_apply_apply] at hsymm
      exact (mul_eq_zero.mp (by linarith :
        (G.adjEigenvalues i - μ) * (G.adjEigenbasis.repr xE).ofLp i = 0)).resolve_left
          (sub_ne_zero.mpr hne)
    have hsumE : ∑ i : Fin (Fintype.card V),
        ((G.adjEigenbasis.repr xE).ofLp i) * (∑ v : V, (G.adjEigenbasis i).ofLp v) ≠ 0 := by
      simpa [xE, ← G.sum_eq_sum_repr_mul_sum xE] using hsum
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumE
    exact ⟨i, by by_contra hne; exact hi (by rw [hcoeff_zero i hne, zero_mul]),
      by simpa [adjEigenbasis, OrthonormalBasis.reindex_apply, e] using (mul_ne_zero_iff.mp hi).2⟩
  · rintro ⟨i, hμ, hsum⟩
    exact ⟨(G.adjEigenbasis i).ofLp, by rw [G.mulVec_adjEigenbasis i, hμ],
      by simpa [adjEigenbasis, OrthonormalBasis.reindex_apply, e] using hsum⟩

/-- Every finite simple graph has finitely many main eigenvalues. -/
theorem finite_mainEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mainEigenvalues.Finite := by
  classical
  refine (Set.finite_range G.adjEigenvalues).subset fun μ hμ ↦ ?_
  rw [mem_mainEigenvalues_iff, isMainEigenvalue_iff_exists_eigenvectorBasis] at hμ
  exact let ⟨i, hi, _⟩ := hμ; ⟨i, hi⟩

/-- The set of main eigenvalues of a finite simple graph is empty if and only if its vertex type
is empty. -/
theorem mainEigenvalues_eq_empty_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mainEigenvalues = ∅ ↔ IsEmpty V := by
  classical
  refine ⟨fun hempty ↦ ?_, fun hempty ↦ Set.ext fun μ ↦ ?_⟩
  · by_contra hne; rw [not_isEmpty_iff] at hne
    let jE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    have hsumj : ∑ v : V, jE.ofLp v ≠ 0 := by simp [jE]
    rw [G.sum_eq_sum_repr_mul_sum jE] at hsumj
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumj
    have hmain : G.adjEigenvalues i ∈ G.mainEigenvalues :=
      (G.isMainEigenvalue_iff_exists_eigenvectorBasis _).mpr ⟨i, rfl,
        by simpa [adjEigenbasis, OrthonormalBasis.reindex_apply] using (mul_ne_zero_iff.mp hi).2⟩
    rw [hempty] at hmain; exact hmain
  · simp only [mem_mainEigenvalues_iff, isMainEigenvalue_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hsum⟩; exact hsum (by simp [Finset.univ_eq_empty])

/-- Every finite simple graph on a nonempty vertex type has at least one main eigenvalue. -/
theorem nonempty_mainEigenvalues [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mainEigenvalues.Nonempty :=
  Set.ne_empty_iff_nonempty.mp (mt G.mainEigenvalues_eq_empty_iff.mp (not_isEmpty_of_nonempty V))

private lemma isMainEigenvalue_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {μ : ℝ} (hG : G.IsMainEigenvalue μ) : H.IsMainEigenvalue μ := by
  rw [isMainEigenvalue_iff] at hG ⊢; rcases hG with ⟨x, hmul, hsum⟩
  refine ⟨x ∘ e.symm, funext fun w ↦ ?_, by simpa [Function.comp_apply] using
    (Fintype.sum_equiv e.symm.toEquiv (x ∘ e.symm) x (fun _ ↦ rfl)).symm ▸ hsum⟩
  have hmul_v := congrFun hmul (e.symm w)
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply] at hmul_v ⊢
  rw [← hmul_v]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ fun u ↦ by
    simp [show H.Adj w u ↔ G.Adj (e.symm w) (e.symm u) by
      simpa using (e.symm.map_rel_iff (a := w) (b := u)).symm]

/-- Graph isomorphisms preserve the property of being a main eigenvalue. -/
theorem Iso.isMainEigenvalue_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) :
    G.IsMainEigenvalue μ ↔ H.IsMainEigenvalue μ :=
  ⟨isMainEigenvalue_of_iso e, isMainEigenvalue_of_iso e.symm⟩

/-- Isomorphic finite simple graphs have the same set of main eigenvalues. -/
theorem Iso.mainEigenvalues_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.mainEigenvalues = H.mainEigenvalues := Set.ext fun μ ↦ e.isMainEigenvalue_iff μ

/-- Isomorphic finite simple graphs have the same number of main eigenvalues. -/
theorem Iso.ncard_mainEigenvalues_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.mainEigenvalues.ncard = H.mainEigenvalues.ncard := by rw [e.mainEigenvalues_eq]

private noncomputable def mainEigProj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) : EuclideanSpace ℝ V :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
    (∑ v : V, (G.adjEigenbasis i).ofLp v) • G.adjEigenbasis i

private lemma mulVec_mainEigProj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) :
    (G.adjMatrix ℝ) *ᵥ (G.mainEigProj r).ofLp = r • (G.mainEigProj r).ofLp := by
  simp only [mainEigProj, WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum,
    Matrix.mulVec_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [G.mulVec_adjEigenbasis i, (Finset.mem_filter.mp hi).2, smul_comm]

private lemma inner_mainEigProj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r s : ℝ) :
    @inner ℝ _ _ (G.mainEigProj r) (G.mainEigProj s) = if r = s then
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
        (∑ v : V, (G.adjEigenbasis i).ofLp v) ^ 2 else 0 := by
  simp only [mainEigProj, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  split_ifs with hrs
  · subst hrs
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [G.adjEigenbasis.orthonormal.2 hji, mul_zero])
      (fun hi' ↦ absurd hi hi'), real_inner_self_eq_norm_sq, G.adjEigenbasis.orthonormal.1 i,
      one_pow, mul_one, sq]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
        (∑ v : V, (G.adjEigenbasis i).ofLp v) *
          @inner ℝ _ _ (G.adjEigenbasis i) (G.adjEigenbasis j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := by
          intro h; subst h
          exact hrs ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
        rw [G.adjEigenbasis.orthonormal.2 hij, mul_zero]
    rw [h0, mul_zero]

private lemma mainEigProj_ne_zero_of_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℝ} (hr : r ∈ G.mainEigenvalues) : (G.mainEigProj r).ofLp ≠ 0 := by
  rw [mem_mainEigenvalues_iff, isMainEigenvalue_iff_exists_eigenvectorBasis] at hr
  rcases hr with ⟨i, hi, hsum⟩; intro hzero
  have hE0 : G.mainEigProj r = 0 := WithLp.ofLp_injective 2 (by simpa using hzero)
  have hinner0 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j = r),
        (∑ v : V, (G.adjEigenbasis j).ofLp v) ^ 2 = 0 := by
    simpa [hE0] using (G.inner_mainEigProj r r).symm
  have hle : (∑ v : V, (G.adjEigenbasis i).ofLp v) ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j = r),
        (∑ v : V, (G.adjEigenbasis j).ofLp v) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (∑ v : V, (G.adjEigenbasis j).ofLp v) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hsi := sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hinner0) (sq_nonneg _))
  exact hsum (by simpa [adjEigenbasis, OrthonormalBasis.reindex_apply] using hsi)

private lemma sum_mainEigProj_eq_allOnes [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset ℝ) (hM : (M : Set ℝ) = G.mainEigenvalues) :
    (∑ r ∈ M, (G.mainEigProj r).ofLp) = fun _ : V ↦ (1 : ℝ) := by
  let jE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hE : ∑ r ∈ M, G.mainEigProj r = jE := by
    have hrepr := (G.adjEigenbasis.sum_repr jE).symm
    have hcoeff : ∀ i, (G.adjEigenbasis.repr jE).ofLp i = ∑ v, (G.adjEigenbasis i).ofLp v := by
      intro i; rw [G.adjEigenbasis.repr_apply_apply, real_inner_comm,
        EuclideanSpace.inner_eq_star_dotProduct]; simp [jE, dotProduct]
    simp_rw [hcoeff] at hrepr; rw [hrepr]; simp only [mainEigProj]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hrs ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hrs (h1.symm.trans h2))]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    by_cases hsum0 : ∑ v : V, (G.adjEigenbasis i).ofLp v = 0
    · simp [hsum0]
    · exfalso; apply hi
      refine Finset.mem_biUnion.mpr ⟨G.adjEigenvalues i, ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [← Finset.mem_coe, hM, mem_mainEigenvalues_iff,
        isMainEigenvalue_iff_exists_eigenvectorBasis]
      exact ⟨i, rfl, by simpa [adjEigenbasis, OrthonormalBasis.reindex_apply] using hsum0⟩
  simpa [jE] using congrArg WithLp.ofLp hE

private lemma sum_smul_mainEigProj_eq_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset ℝ) (hM : (M : Set ℝ) = G.mainEigenvalues) :
    (∑ r ∈ M, r • (G.mainEigProj r).ofLp) = fun v : V ↦ (G.degree v : ℝ) := by
  have hdeg : (G.adjMatrix ℝ) *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun v : V ↦ (G.degree v : ℝ) := by
    ext v; simp
  rw [← hdeg, ← G.sum_mainEigProj_eq_allOnes M hM, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun r _ ↦ (G.mulVec_mainEigProj r).symm

private lemma sum_quad_smul_mainEigProj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset ℝ) (hM : (M : Set ℝ) = G.mainEigenvalues) (c₁ c₀ : ℝ) :
    (∑ r ∈ M, (r ^ 2 - c₁ * r - c₀) • (G.mainEigProj r).ofLp) =
      fun v : V ↦ (G.neighborDegreeSum v : ℝ) - c₁ * (G.degree v : ℝ) - c₀ := by
  have hS :
      (∑ r ∈ M, r ^ 2 • (G.mainEigProj r).ofLp) = fun v : V ↦ (G.neighborDegreeSum v : ℝ) := by
    have hmul : (G.adjMatrix ℝ) *ᵥ (fun v : V ↦ (G.degree v : ℝ)) =
        fun v : V ↦ (G.neighborDegreeSum v : ℝ) := by
      ext v
      have hdeg : (G.adjMatrix ℝ) *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun w : V ↦ (G.degree w : ℝ) := by
        ext w; simp
      rw [← hdeg, Matrix.mulVec_mulVec, ← sq, ← G.sum_adjMatrix_sq_apply_eq_neighborDegreeSum ℝ v]
      simp [Matrix.mulVec, dotProduct]
    rw [← hmul, ← G.sum_smul_mainEigProj_eq_degree M hM, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.mulVec_smul, G.mulVec_mainEigProj r, smul_smul, sq]
  have hstep : ∑ r ∈ M, (r ^ 2 - c₁ * r - c₀) • (G.mainEigProj r).ofLp =
      (∑ r ∈ M, r ^ 2 • (G.mainEigProj r).ofLp) - c₁ • (∑ r ∈ M, r • (G.mainEigProj r).ofLp) -
        c₀ • (∑ r ∈ M, (G.mainEigProj r).ofLp) := by
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [hstep, hS, G.sum_smul_mainEigProj_eq_degree M hM, G.sum_mainEigProj_eq_allOnes M hM]
  ext v; simp

private lemma coeff_eq_zero_of_sum_smul_mainEigProj_eq_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset ℝ) (hM : (M : Set ℝ) = G.mainEigenvalues)
    (c : ℝ → ℝ) (hsum : ∑ r ∈ M, c r • (G.mainEigProj r).ofLp = 0) :
    ∀ r ∈ M, c r = 0 := fun r hr ↦ by
  have hE : ∑ s ∈ M, c s • G.mainEigProj s = 0 := WithLp.ofLp_injective 2 (by simpa using hsum)
  have hinner : @inner ℝ _ _ (G.mainEigProj r) (∑ s ∈ M, c s • G.mainEigProj s) = 0 := by
    rw [hE, inner_zero_right]
  rw [inner_sum] at hinner; simp_rw [inner_smul_right] at hinner
  rw [Finset.sum_eq_single r] at hinner
  · exact (mul_eq_zero.mp hinner).resolve_right fun h0 ↦
      G.mainEigProj_ne_zero_of_mem (hM ▸ Finset.mem_coe.mpr hr)
        (by simp [inner_self_eq_zero.mp h0])
  · intro s _ hsr; simp [G.inner_mainEigProj r s, hsr.symm]
  · exact fun hr' ↦ absurd hr hr'

/-- A finite simple graph on a nonempty vertex type has exactly one main eigenvalue if and only if
it is regular. -/
theorem ncard_mainEigenvalues_eq_one_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mainEigenvalues.ncard = 1 ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  classical
  let M : Finset ℝ := G.finite_mainEigenvalues.toFinset
  have hM : (M : Set ℝ) = G.mainEigenvalues := G.finite_mainEigenvalues.coe_toFinset
  rw [show G.mainEigenvalues.ncard = M.card by rw [← hM, Set.ncard_coe_finset]]
  refine ⟨fun hcard ↦ ?_, fun ⟨d, hreg⟩ ↦ ?_⟩
  · obtain ⟨r, hMr⟩ := Finset.card_eq_one.mp hcard
    have h1 : (G.mainEigProj r).ofLp = fun _ : V ↦ (1 : ℝ) := by
      simpa [hMr] using G.sum_mainEigProj_eq_allOnes M hM
    have hdeg : r • (G.mainEigProj r).ofLp = fun v : V ↦ (G.degree v : ℝ) := by
      simpa [hMr] using G.sum_smul_mainEigProj_eq_degree M hM
    rw [h1] at hdeg; obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ Nat.cast_injective (R := ℝ) ?_⟩
    have hv := congrFun hdeg v; have hv₀ := congrFun hdeg v₀
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hv hv₀; exact hv.symm.trans hv₀
  · have hmem : (d : ℝ) ∈ M := by
      rw [← Finset.mem_coe, hM, mem_mainEigenvalues_iff, isMainEigenvalue_iff]
      exact ⟨fun _ : V ↦ (1 : ℝ), by ext v; simp [hreg.degree_eq v], by simp⟩
    have hsub : M ⊆ {(d : ℝ)} := fun r hr ↦ Finset.mem_singleton.mpr (sub_eq_zero.mp <|
      G.coeff_eq_zero_of_sum_smul_mainEigProj_eq_zero M hM (fun s ↦ s - (d : ℝ)) (by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, G.sum_smul_mainEigProj_eq_degree M hM,
          G.sum_mainEigProj_eq_allOnes M hM]
        ext v; simp [hreg.degree_eq v]) r hr)
    rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton]

/-- Unconditional characterization of graphs with one main eigenvalue: a finite simple graph has
exactly one main eigenvalue if and only if its vertex type is nonempty and it is regular. -/
theorem ncard_mainEigenvalues_eq_one_iff_nonempty_and_regular (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.mainEigenvalues.ncard = 1 ↔ Nonempty V ∧ ∃ d : ℕ, G.IsRegularOfDegree d := by
  by_cases hne : Nonempty V
  · simp [hne, G.ncard_mainEigenvalues_eq_one_iff]
  · simp [hne, G.mainEigenvalues_eq_empty_iff.mpr (not_nonempty_iff.mp hne)]

end MainEigenvalue

/-! ### 2. 2-Walk Linearity, Hu–Li–Zhu Formula, Hou–Tian Integrality, and Hagos's Theorem -/

section TwoWalkLinear

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is **2-walk `(a, b)`-linear** if `S_G(v) = a · d_G(v) + b` holds for
every vertex `v` and the rational pair `(a, b)` is uniquely determined by this identity. -/
def IsTwoWalkLinearWith (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℚ) : Prop :=
  (∀ v : V, (G.neighborDegreeSum v : ℚ) = a * (G.degree v : ℚ) + b) ∧
    ∀ a' b' : ℚ, (∀ v : V, (G.neighborDegreeSum v : ℚ) = a' * (G.degree v : ℚ) + b') →
      a' = a ∧ b' = b

/-- Definitional expansion of `SimpleGraph.IsTwoWalkLinearWith`. -/
theorem isTwoWalkLinearWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℚ) :
    G.IsTwoWalkLinearWith a b ↔
      (∀ v : V, (G.neighborDegreeSum v : ℚ) = a * (G.degree v : ℚ) + b) ∧
        ∀ a' b' : ℚ, (∀ v : V, (G.neighborDegreeSum v : ℚ) = a' * (G.degree v : ℚ) + b') →
          a' = a ∧ b' = b := Iff.rfl

/-- A finite simple graph `G` is **2-walk linear** if there exists a unique rational pair `(a, b)`
such that `S_G(v) = a · d_G(v) + b` for every vertex `v`. -/
def IsTwoWalkLinear (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃! p : ℚ × ℚ, ∀ v : V, (G.neighborDegreeSum v : ℚ) = p.1 * (G.degree v : ℚ) + p.2

/-- Definitional expansion of `SimpleGraph.IsTwoWalkLinear`. -/
theorem isTwoWalkLinear_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTwoWalkLinear ↔ ∃! p : ℚ × ℚ,
      ∀ v : V, (G.neighborDegreeSum v : ℚ) = p.1 * (G.degree v : ℚ) + p.2 := Iff.rfl

/-- `G` is 2-walk linear if and only if it is 2-walk `(a, b)`-linear for some `a, b : ℚ`. -/
theorem isTwoWalkLinear_iff_exists_isTwoWalkLinearWith (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTwoWalkLinear ↔ ∃ a b : ℚ, G.IsTwoWalkLinearWith a b :=
  ⟨fun ⟨⟨a, b⟩, hl, hu⟩ ↦ ⟨a, b, hl, fun a' b' hl' ↦
      ⟨congrArg Prod.fst (hu (a', b') hl'), congrArg Prod.snd (hu (a', b') hl')⟩⟩,
    fun ⟨a, b, hl, hu⟩ ↦ ⟨(a, b), hl, fun ⟨a', b'⟩ hl' ↦
      let ⟨ha, hb⟩ := hu a' b' hl'; Prod.ext ha hb⟩⟩

/-- Uniqueness of the rational parameters `(a, b)` in `IsTwoWalkLinearWith`. -/
theorem IsTwoWalkLinearWith.eq_of_isTwoWalkLinearWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b a' b' : ℚ} (h : G.IsTwoWalkLinearWith a b) (h' : G.IsTwoWalkLinearWith a' b') :
    a' = a ∧ b' = b := h.2 a' b' h'.1

/-- A finite simple graph `G` is 2-walk `(a, b)`-linear if and only if `S_G(v) = a · d_G(v) + b`
holds for all `v` and `G` has two vertices of distinct degrees (i.e., `G` is non-regular). -/
theorem isTwoWalkLinearWith_iff_exists_degree_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℚ) :
    G.IsTwoWalkLinearWith a b ↔
      (∀ v : V, (G.neighborDegreeSum v : ℚ) = a * (G.degree v : ℚ) + b) ∧
        ∃ u v : V, G.degree u ≠ G.degree v := by
  refine ⟨fun ⟨hlin, huniq⟩ ↦ ⟨hlin, ?_⟩, fun ⟨hlin, u, v, huv⟩ ↦ ⟨hlin, fun a' b' hlin' ↦ ?_⟩⟩
  · by_contra hreg; push Not at hreg
    by_cases hne : Nonempty V
    · obtain ⟨v₀⟩ := hne
      have ha := (huniq (a + 1) (b - (G.degree v₀ : ℚ)) fun v ↦ by rw [hlin v, hreg v v₀]; ring).1
      linarith
    · have ha := (huniq (a + 1) b fun v ↦ (not_nonempty_iff.mp hne).elim v).1; linarith
  · have hsub : (a' - a) * ((G.degree u : ℚ) - (G.degree v : ℚ)) = 0 := by
      linarith [hlin u, hlin v, hlin' u, hlin' v]
    have ha : a' = a := sub_eq_zero.mp <| (mul_eq_zero.mp hsub).resolve_right <|
      sub_ne_zero.mpr ((Nat.cast_injective (R := ℚ)).ne huv)
    exact ⟨ha, by linarith [hlin u, ha ▸ hlin' u]⟩

private lemma isTwoWalkLinearWith_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {a b : ℚ}
    (hG : G.IsTwoWalkLinearWith a b) : H.IsTwoWalkLinearWith a b := by
  have hS : ∀ v : V, H.neighborDegreeSum (e v) = G.neighborDegreeSum v := fun v ↦ by
    rw [neighborDegreeSum_def, neighborDegreeSum_def]
    refine Finset.sum_bij (fun u _ ↦ e.symm u)
      (fun u hu ↦ (mem_neighborFinset ..).mpr (by
        simpa using (e.symm.map_rel_iff (a := e v) (b := u)).mpr ((mem_neighborFinset ..).mp hu)))
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun u hu ↦ ⟨e u, (mem_neighborFinset ..).mpr (e.map_rel_iff.mpr
        ((mem_neighborFinset ..).mp hu)), e.symm_apply_apply u⟩)
      (fun u _ ↦ (e.symm.degree_eq u).symm)
  obtain ⟨hlin, u, v, huv⟩ := (G.isTwoWalkLinearWith_iff_exists_degree_ne a b).mp hG
  refine (H.isTwoWalkLinearWith_iff_exists_degree_ne a b).mpr ⟨fun w ↦ ?_, e u, e v,
    by rw [e.degree_eq u, e.degree_eq v]; exact huv⟩
  have h := hlin (e.symm w)
  rwa [← hS (e.symm w), ← e.degree_eq (e.symm w), e.apply_symm_apply] at h

/-- Graph isomorphisms preserve `IsTwoWalkLinearWith a b`. -/
theorem Iso.isTwoWalkLinearWith_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (a b : ℚ) :
    G.IsTwoWalkLinearWith a b ↔ H.IsTwoWalkLinearWith a b :=
  ⟨isTwoWalkLinearWith_of_iso e, isTwoWalkLinearWith_of_iso e.symm⟩

/-- Graph isomorphisms preserve 2-walk linearity. -/
theorem Iso.isTwoWalkLinear_iff {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsTwoWalkLinear ↔ H.IsTwoWalkLinear := by
  simp only [isTwoWalkLinear_iff_exists_isTwoWalkLinearWith]
  exact exists₂_congr fun a b ↦ e.isTwoWalkLinearWith_iff a b

/-- **Hu–Li–Zhu two-vertex parameter formulas**: if `G` is 2-walk `(a, b)`-linear and `v, u` are
vertices with `G.degree v ≠ G.degree u`, then `a` and `b` are explicitly determined by the degrees
and neighbor-degree sums of `v` and `u`. -/
theorem IsTwoWalkLinearWith.param_eq_of_degree_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℚ} (h : G.IsTwoWalkLinearWith a b) {v u : V} (huv : G.degree v ≠ G.degree u) :
    a = ((G.neighborDegreeSum v : ℚ) - (G.neighborDegreeSum u : ℚ)) /
          ((G.degree v : ℚ) - (G.degree u : ℚ)) ∧
      b = ((G.degree v : ℚ) * (G.neighborDegreeSum u : ℚ) -
            (G.degree u : ℚ) * (G.neighborDegreeSum v : ℚ)) /
          ((G.degree v : ℚ) - (G.degree u : ℚ)) := by
  have hden : (G.degree v : ℚ) - (G.degree u : ℚ) ≠ 0 :=
    sub_ne_zero.mpr ((Nat.cast_injective (R := ℚ)).ne huv)
  exact ⟨(eq_div_iff hden).mpr (by linarith [h.1 v, h.1 u]),
    (eq_div_iff hden).mpr (by rw [h.1 v, h.1 u]; ring)⟩

/-- **Hou–Tian Integrality Theorem**: if a finite simple graph `G` is 2-walk `(a, b)`-linear, then
both rational parameters `a` and `b` are integers, and
`(G.neighborDegreeSum v : ℤ) = a₀ * (G.degree v : ℤ) + b₀` holds for every vertex `v`. -/
theorem IsTwoWalkLinearWith.exists_int_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℚ} (h : G.IsTwoWalkLinearWith a b) :
    ∃ a₀ b₀ : ℤ, a = a₀ ∧ b = b₀ ∧
      ∀ v : V, (G.neighborDegreeSum v : ℤ) = a₀ * (G.degree v : ℤ) + b₀ := by
  obtain ⟨hlin, u₀, v₀, huv₀⟩ := (G.isTwoWalkLinearWith_iff_exists_degree_ne a b).mp h
  let p : ℤ := a.num; let q : ℕ := a.den
  have ha_eq : a = (p : ℚ) / (q : ℚ) := (Rat.num_div_den a).symm
  have hcop : IsCoprime p (q : ℤ) := by
    have hnat : IsCoprime (p.natAbs : ℤ) (q : ℤ) := Nat.Coprime.isCoprime a.reduced
    rcases Int.natAbs_eq p with hp | hp
    · rwa [hp]
    · rw [hp]; exact hnat.neg_left
  have hrel : ∀ v : V, (q : ℤ) * ((G.neighborDegreeSum v : ℤ) - (G.neighborDegreeSum v₀ : ℤ)) =
      p * ((G.degree v : ℤ) - (G.degree v₀ : ℤ)) := fun v ↦ by
    have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    exact_mod_cast (by rw [hlin v, hlin v₀, ha_eq]; field_simp [hqne]; ring :
      (q : ℚ) * ((G.neighborDegreeSum v : ℚ) - (G.neighborDegreeSum v₀ : ℚ)) =
        (p : ℚ) * ((G.degree v : ℚ) - (G.degree v₀ : ℚ)))
  have hdvd_step : ∀ m : ℤ, (∀ u : V, m ∣ (G.degree u : ℤ) - (G.degree v₀ : ℤ)) →
      ∀ v : V, m ∣ (G.neighborDegreeSum v : ℤ) - (G.neighborDegreeSum v₀ : ℤ) := fun m hm v ↦ by
    choose k hk using hm
    have hS : ∀ x : V, (G.neighborDegreeSum x : ℤ) =
        (G.degree x : ℤ) * (G.degree v₀ : ℤ) + m * ∑ w ∈ G.neighborFinset x, k w := fun x ↦ by
      rw [neighborDegreeSum_def, Nat.cast_sum, Finset.sum_congr rfl fun w _ ↦
        (by linarith [hk w] : (G.degree w : ℤ) = (G.degree v₀ : ℤ) + m * k w),
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree,
        Finset.mul_sum]
    rw [hS v, hS v₀]
    refine ⟨k v * (G.degree v₀ : ℤ) + ∑ w ∈ G.neighborFinset v, k w -
      ∑ w ∈ G.neighborFinset v₀, k w, ?_⟩
    rw [(by linarith [hk v] : (G.degree v : ℤ) = (G.degree v₀ : ℤ) + m * k v)]; ring
  have hpow_dvd : ∀ t : ℕ, ∀ v : V, ((q : ℤ) ^ t) ∣ (G.degree v : ℤ) - (G.degree v₀ : ℤ) := by
    intro t; induction t with
    | zero => intro v; simp
    | succ t ih =>
      intro v
      exact (hcop.pow_right (n := t + 1)).symm.dvd_of_dvd_mul_left
        (by rw [← hrel v, pow_succ']; exact mul_dvd_mul_left (q : ℤ) (hdvd_step _ ih v))
  have hq1 : q = 1 := by
    by_contra hq_ne
    have hq2 : 2 ≤ q := by have := a.pos; omega
    set d : ℤ := (G.degree u₀ : ℤ) - (G.degree v₀ : ℤ)
    have hnat_pos : 0 < d.natAbs :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr ((Nat.cast_injective (R := ℤ)).ne huv₀))
    have hle : q ^ d.natAbs ≤ d.natAbs := Nat.le_of_dvd hnat_pos
      (Int.natCast_dvd.mp (by simpa [Int.natCast_pow] using hpow_dvd d.natAbs u₀))
    have hlt : d.natAbs < q ^ d.natAbs :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := d.natAbs)) (Nat.pow_le_pow_left hq2 d.natAbs)
    omega
  have ha_int : a = (p : ℚ) := by rw [ha_eq, hq1, Nat.cast_one, div_one]
  let b₀ : ℤ := (G.neighborDegreeSum v₀ : ℤ) - p * (G.degree v₀ : ℤ)
  have hb_int : b = (b₀ : ℚ) := by
    have hv₀ := hlin v₀; rw [ha_int] at hv₀; push_cast [b₀]; linarith
  exact ⟨p, b₀, ha_int, hb_int, fun v ↦ by
    have hv := hlin v; rw [ha_int, hb_int] at hv; exact_mod_cast hv⟩

/-- Every main eigenvalue `μ` of a 2-walk `(a, b)`-linear graph satisfies the quadratic equation
`μ ^ 2 = a * μ + b`. -/
theorem IsTwoWalkLinearWith.sq_eq_of_mem_mainEigenvalues {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℚ} (h : G.IsTwoWalkLinearWith a b) {μ : ℝ}
    (hμ : μ ∈ G.mainEigenvalues) :
    μ ^ 2 = (a : ℝ) * μ + (b : ℝ) := by
  classical
  let M : Finset ℝ := G.finite_mainEigenvalues.toFinset
  have hM : (M : Set ℝ) = G.mainEigenvalues := G.finite_mainEigenvalues.coe_toFinset
  have hzero : ∑ r ∈ M, (r ^ 2 - (a : ℝ) * r - (b : ℝ)) • (G.mainEigProj r).ofLp = 0 := by
    rw [G.sum_quad_smul_mainEigProj M hM (a : ℝ) (b : ℝ)]
    ext v; have hv : (G.neighborDegreeSum v : ℝ) = (a : ℝ) * (G.degree v : ℝ) + (b : ℝ) := by
      exact_mod_cast h.1 v
    simp only [Pi.zero_apply]; linarith
  have hcoeff := G.coeff_eq_zero_of_sum_smul_mainEigProj_eq_zero M hM
    (fun r ↦ r ^ 2 - (a : ℝ) * r - (b : ℝ)) hzero μ (by rw [← Finset.mem_coe, hM]; exact hμ)
  linarith

/-- **Hagos's Theorem**: a finite simple graph `G` has exactly two main eigenvalues if and only if
`G` is 2-walk linear. -/
theorem ncard_mainEigenvalues_eq_two_iff_isTwoWalkLinear (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.mainEigenvalues.ncard = 2 ↔ G.IsTwoWalkLinear := by
  classical
  let M : Finset ℝ := G.finite_mainEigenvalues.toFinset
  have hM : (M : Set ℝ) = G.mainEigenvalues := G.finite_mainEigenvalues.coe_toFinset
  have hncard : G.mainEigenvalues.ncard = M.card := by rw [← hM, Set.ncard_coe_finset]
  rw [hncard, isTwoWalkLinear_iff_exists_isTwoWalkLinearWith]
  constructor
  · intro hcard
    obtain ⟨r₁, r₂, hne, hMeq⟩ := Finset.card_eq_two.mp hcard
    have hnonempty : Nonempty V := by
      by_contra h
      have h0 : M.card = 0 := by
        rw [← hncard, G.mainEigenvalues_eq_empty_iff.mpr (not_nonempty_iff.mp h), Set.ncard_empty]
      omega
    obtain ⟨u, v, huv⟩ : ∃ u v : V, G.degree u ≠ G.degree v := by
      by_contra h; push Not at h; obtain ⟨v₀⟩ := hnonempty
      have h1 : M.card = 1 :=
        hncard ▸ G.ncard_mainEigenvalues_eq_one_iff_nonempty_and_regular.mpr
          ⟨⟨v₀⟩, G.degree v₀, fun v ↦ h v v₀⟩
      omega
    have hreal : ∀ w : V,
        (G.neighborDegreeSum w : ℝ) = (r₁ + r₂) * (G.degree w : ℝ) + (-(r₁ * r₂)) := by
      have hzero :
          ∑ r ∈ M, (r ^ 2 - (r₁ + r₂) * r - (-(r₁ * r₂))) • (G.mainEigProj r).ofLp = 0 := by
        rw [hMeq, Finset.sum_pair hne,
          show r₁ ^ 2 - (r₁ + r₂) * r₁ - -(r₁ * r₂) = 0 by ring,
          show r₂ ^ 2 - (r₁ + r₂) * r₂ - -(r₁ * r₂) = 0 by ring, zero_smul, zero_smul, add_zero]
      rw [G.sum_quad_smul_mainEigProj M hM (r₁ + r₂) (-(r₁ * r₂))] at hzero
      exact fun w ↦ by have hw := congrFun hzero w; simp only [Pi.zero_apply] at hw; linarith
    let a : ℚ := ((G.neighborDegreeSum u : ℚ) - (G.neighborDegreeSum v : ℚ)) /
      ((G.degree u : ℚ) - (G.degree v : ℚ))
    let b : ℚ := (G.neighborDegreeSum v : ℚ) - a * (G.degree v : ℚ)
    have hdenR : (G.degree u : ℝ) - (G.degree v : ℝ) ≠ 0 :=
      sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne huv)
    have haR : (a : ℝ) = r₁ + r₂ := by
      have ha_cast : (a : ℝ) = ((G.neighborDegreeSum u : ℝ) - (G.neighborDegreeSum v : ℝ)) /
          ((G.degree u : ℝ) - (G.degree v : ℝ)) := by push_cast [a]; rfl
      rw [ha_cast, div_eq_iff hdenR]; linarith [hreal u, hreal v]
    have hbR : (b : ℝ) = -(r₁ * r₂) := by push_cast [b]; rw [haR]; linarith [hreal v]
    refine ⟨a, b, (G.isTwoWalkLinearWith_iff_exists_degree_ne a b).mpr ⟨fun w ↦ ?_, u, v, huv⟩⟩
    exact_mod_cast (by rw [haR, hbR]; exact hreal w :
      (G.neighborDegreeSum w : ℝ) = (a : ℝ) * (G.degree w : ℝ) + (b : ℝ))
  · rintro ⟨a, b, hlin⟩
    obtain ⟨_, u, v, huv⟩ := (G.isTwoWalkLinearWith_iff_exists_degree_ne a b).mp hlin
    have hne : Nonempty V := ⟨u⟩
    have hpos : 0 < M.card :=
      hncard ▸ (Set.ncard_pos G.finite_mainEigenvalues).mpr G.nonempty_mainEigenvalues
    have hne1 : M.card ≠ 1 := fun h1 ↦ by
      rcases (G.ncard_mainEigenvalues_eq_one_iff.mp (hncard.trans h1)) with ⟨d, hreg⟩
      exact huv ((hreg.degree_eq u).trans (hreg.degree_eq v).symm)
    have hle2 : M.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨s, hsM, hscard⟩ := Finset.exists_subset_card_eq (show 3 ≤ M.card from hgt)
      obtain ⟨r₁, r₂, r₃, h12, h13, h23, hseq⟩ := Finset.card_eq_three.mp hscard
      have hroot : ∀ r ∈ s, r ^ 2 = (a : ℝ) * r + (b : ℝ) := fun r hr ↦
        hlin.sq_eq_of_mem_mainEigenvalues (hM ▸ Finset.mem_coe.mpr (hsM hr))
      have hr₁ := hroot r₁ (by simp [hseq]); have hr₂ := hroot r₂ (by simp [hseq])
      have hr₃ := hroot r₃ (by simp [hseq])
      have h12' : r₁ + r₂ = (a : ℝ) := sub_eq_zero.mp <| (mul_eq_zero.mp
        (by nlinarith : (r₁ - r₂) * (r₁ + r₂ - (a : ℝ)) = 0)).resolve_left (sub_ne_zero.mpr h12)
      have h13' : r₁ + r₃ = (a : ℝ) := sub_eq_zero.mp <| (mul_eq_zero.mp
        (by nlinarith : (r₁ - r₃) * (r₁ + r₃ - (a : ℝ)) = 0)).resolve_left (sub_ne_zero.mpr h13)
      exact h23 (by linarith)
    omega

end TwoWalkLinear

/-! ### 3. Internal Paths, Internal Cycles, and 2-Walk-Linear Path Bounds -/

section InternalPaths

variable {V : Type*} [Fintype V]

/-- A walk `p : G.Walk u v` is an **internal path** if it is a path of length at least `1` whose
endpoints have degree strictly greater than `2` and whose strictly interior vertices all have
degree `2`. -/
def Walk.IsInternalPath (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ 2 < G.degree u ∧ 2 < G.degree v ∧
    ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2

/-- Definitional expansion of `SimpleGraph.Walk.IsInternalPath`. -/
theorem Walk.isInternalPath_def (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) : p.IsInternalPath ↔ p.IsPath ∧ 1 ≤ p.length ∧ 2 < G.degree u ∧
      2 < G.degree v ∧ ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2 := Iff.rfl

/-- A closed walk `p : G.Walk u u` is an **internal cycle** if it is a cycle whose basepoint `u`
has degree strictly greater than `2` and whose strictly interior vertices all have degree `2`. -/
def Walk.IsInternalCycle (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ 2 < G.degree u ∧ ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2

/-- Definitional expansion of `SimpleGraph.Walk.IsInternalCycle`. -/
theorem Walk.isInternalCycle_def (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (p : G.Walk u u) : p.IsInternalCycle ↔ p.IsCycle ∧ 2 < G.degree u ∧
      ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2 := Iff.rfl

/-- If a vertex `w` has degree `2` and two distinct neighbors `x` and `y`, then its neighbor-degree
sum equals `G.degree x + G.degree y`. -/
theorem neighborDegreeSum_eq_add_of_degree_eq_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {x w y : V} (hxw : G.Adj x w) (hwy : G.Adj w y) (hxy : x ≠ y) (hdeg : G.degree w = 2) :
    G.neighborDegreeSum w = G.degree x + G.degree y := by
  classical
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset w := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl; exacts [hxw.symm, hwy]
  have hcard : ({x, y} : Finset V).card = (G.neighborFinset w).card := by
    rw [Finset.card_pair hxy, G.card_neighborFinset_eq_degree, hdeg]
  rw [neighborDegreeSum_def, (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm,
    Finset.sum_pair hxy]

private lemma neighborDegreeSum_getVert_eq_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} {i : ℕ} (hi0 : 0 < i) (hil : i < p.length)
    (hne : p.getVert (i - 1) ≠ p.getVert (i + 1)) (hdeg : G.degree (p.getVert i) = 2) :
    G.neighborDegreeSum (p.getVert i) =
      G.degree (p.getVert (i - 1)) + G.degree (p.getVert (i + 1)) :=
  G.neighborDegreeSum_eq_add_of_degree_eq_two
    (by simpa [Nat.sub_add_cancel hi0] using p.adj_getVert_succ (i := i - 1) (by omega))
    (p.adj_getVert_succ hil) hne hdeg

/-- At any strictly interior vertex `p.getVert i` (`0 < i < p.length`) of degree `2` on a path `p`,
the neighbor-degree sum equals `G.degree (p.getVert (i - 1)) + G.degree (p.getVert (i + 1))`. -/
theorem Walk.IsPath.neighborDegreeSum_getVert_eq_of_degree_eq_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi0 : 0 < i)
    (hil : i < p.length) (hdeg : G.degree (p.getVert i) = 2) :
    G.neighborDegreeSum (p.getVert i) =
      G.degree (p.getVert (i - 1)) + G.degree (p.getVert (i + 1)) :=
  neighborDegreeSum_getVert_eq_of_ne hi0 hil (fun heq ↦ by
    have hidx := hp.getVert_injOn (show i - 1 ∈ {k | k ≤ p.length} by simp; omega)
      (show i + 1 ∈ {k | k ≤ p.length} by simp; omega) heq; omega) hdeg

/-- At any strictly interior vertex `p.getVert i` (`0 < i < p.length`) of degree `2` on a cycle
`p`, the neighbor-degree sum equals
`G.degree (p.getVert (i - 1)) + G.degree (p.getVert (i + 1))`. -/
theorem Walk.IsCycle.neighborDegreeSum_getVert_eq_of_degree_eq_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {p : G.Walk u u} (hp : p.IsCycle) {i : ℕ} (hi0 : 0 < i)
    (hil : i < p.length) (hdeg : G.degree (p.getVert i) = 2) :
    G.neighborDegreeSum (p.getVert i) =
      G.degree (p.getVert (i - 1)) + G.degree (p.getVert (i + 1)) :=
  neighborDegreeSum_getVert_eq_of_ne hi0 hil
    (hp.getVert_sub_one_ne_getVert_add_one (le_of_lt hil)) hdeg

private lemma neighborDegreeSum_getVert_one_of_isInternalPath {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath) (h3 : 3 ≤ p.length) :
    G.neighborDegreeSum (p.getVert 1) = G.degree u + 2 := by
  rcases hp with ⟨hpath, _, _, _, hint⟩
  have h1 := hpath.neighborDegreeSum_getVert_eq_of_degree_eq_two (i := 1) (by omega) (by omega)
    (hint 1 (by omega) (by omega))
  rwa [show (1 : ℕ) - 1 = 0 by rfl, show (1 : ℕ) + 1 = 2 by rfl, Walk.getVert_zero,
    hint 2 (by omega) (by omega)] at h1

private lemma neighborDegreeSum_eq_of_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTwoWalkLinear) {x y : V} (hdeg : G.degree x = G.degree y) :
    G.neighborDegreeSum x = G.neighborDegreeSum y := by
  obtain ⟨a, b, hlin⟩ := (G.isTwoWalkLinear_iff_exists_isTwoWalkLinearWith).mp hG
  exact Nat.cast_injective (R := ℚ) (by rw [hlin.1 x, hlin.1 y, hdeg])

/-- Every internal path in a 2-walk-linear graph has length at most `3`. -/
theorem IsTwoWalkLinear.length_le_three_of_isInternalPath {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTwoWalkLinear) {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath) : p.length ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hS1 := neighborDegreeSum_getVert_one_of_isInternalPath hp (by omega)
  rcases hp with ⟨hpath, _, hdu, _, hint⟩
  have hS2 : G.neighborDegreeSum (p.getVert 2) = 4 := by
    have h2 := hpath.neighborDegreeSum_getVert_eq_of_degree_eq_two (i := 2) (by omega) (by omega)
      (hint 2 (by omega) (by omega))
    rwa [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
      hint 1 (by omega) (by omega), hint 3 (by omega) (by omega)] at h2
  have := neighborDegreeSum_eq_of_degree_eq hG
    ((hint 1 (by omega) (by omega)).trans (hint 2 (by omega) (by omega)).symm)
  omega

/-- If an internal path in a 2-walk-linear graph has length `3`, then its two endpoints have equal
degrees. -/
theorem IsTwoWalkLinear.degree_eq_of_isInternalPath_length_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoWalkLinear) {u v : V} {p : G.Walk u v}
    (hp : p.IsInternalPath) (hlen : p.length = 3) : G.degree u = G.degree v := by
  have hS1 := neighborDegreeSum_getVert_one_of_isInternalPath hp (by omega)
  rcases hp with ⟨hpath, _, _, _, hint⟩
  have hS2 : G.neighborDegreeSum (p.getVert 2) = 2 + G.degree v := by
    have h2 := hpath.neighborDegreeSum_getVert_eq_of_degree_eq_two (i := 2) (by omega) (by omega)
      (hint 2 (by omega) (by omega))
    rwa [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) + 1 = p.length by omega,
      hint 1 (by omega) (by omega), Walk.getVert_length] at h2
  have := neighborDegreeSum_eq_of_degree_eq hG
    ((hint 1 (by omega) (by omega)).trans (hint 2 (by omega) (by omega)).symm)
  omega

/-- If a 2-walk-linear graph contains an internal path of length `3` starting at `u`, then no
degree-`2` vertex can be adjacent to two distinct vertices of degree `G.degree u`. -/
theorem IsTwoWalkLinear.not_exists_degree_two_bridge_of_isInternalPath_length_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwoWalkLinear) {u v : V} {p : G.Walk u v}
    (hp : p.IsInternalPath) (hlen : p.length = 3) :
    ¬ ∃ y₁ y₂ y₃ : V, G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ y₁ ≠ y₃ ∧
        G.degree y₁ = G.degree u ∧ G.degree y₃ = G.degree u ∧ G.degree y₂ = 2 := by
  rintro ⟨y₁, y₂, y₃, h12, h23, h13, hd1, hd3, hd2⟩
  have hS1 := neighborDegreeSum_getVert_one_of_isInternalPath hp (by omega)
  have hSy2 : G.neighborDegreeSum y₂ = G.degree u + G.degree u := by
    rw [G.neighborDegreeSum_eq_add_of_degree_eq_two h12 h23 h13 hd2, hd1, hd3]
  rcases hp with ⟨_, _, hdu, _, hint⟩
  have := neighborDegreeSum_eq_of_degree_eq hG ((hint 1 (by omega) (by omega)).trans hd2.symm)
  omega

/-- Path-form corollary of `not_exists_degree_two_bridge_of_isInternalPath_length_three`: if a
2-walk-linear graph contains an internal path of length `3` starting at `u`, then it contains no
path `q` of length `2` whose endpoints have degree `G.degree u` and whose midpoint has degree `2`.
-/
theorem IsTwoWalkLinear.not_exists_path_length_two_bridge_of_isInternalPath_length_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwoWalkLinear) {u v : V} {p : G.Walk u v}
    (hp : p.IsInternalPath) (hlen : p.length = 3) :
    ¬ ∃ (y₁ y₃ : V) (q : G.Walk y₁ y₃), q.IsPath ∧ q.length = 2 ∧
        G.degree y₁ = G.degree u ∧ G.degree y₃ = G.degree u ∧ G.degree (q.getVert 1) = 2 := by
  rintro ⟨y₁, y₃, q, hq, hqlen, hd1, hd3, hd2⟩
  exact hG.not_exists_degree_two_bridge_of_isInternalPath_length_three hp hlen ⟨y₁, q.getVert 1, y₃,
    by simpa [Walk.getVert_zero] using q.adj_getVert_succ (i := 0) (by omega),
    by simpa [show (2 : ℕ) = q.length from hqlen.symm, Walk.getVert_length] using
      q.adj_getVert_succ (i := 1) (by omega),
    fun heq ↦ by
      have hidx := hq.getVert_injOn (show 0 ∈ {k | k ≤ q.length} by simp)
        (show q.length ∈ {k | k ≤ q.length} by simp)
        (by simpa [Walk.getVert_zero, Walk.getVert_length] using heq)
      omega, hd1, hd3, hd2⟩

end InternalPaths

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The 3-vertex path graph `pathGraph 3` is 2-walk `(0, 2)`-linear. -/
theorem isTwoWalkLinearWith_pathGraph_three : (pathGraph 3).IsTwoWalkLinearWith 0 2 := by
  rw [isTwoWalkLinearWith_iff_exists_degree_ne]
  have hS : ∀ v : Fin 3, (pathGraph 3).neighborDegreeSum v = 2 := fun v ↦ by fin_cases v <;> decide
  exact ⟨fun v ↦ by rw [hS v]; norm_num, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

/-- The 3-vertex path graph `pathGraph 3` is 2-walk linear. -/
theorem isTwoWalkLinear_pathGraph_three : (pathGraph 3).IsTwoWalkLinear :=
  (isTwoWalkLinear_iff_exists_isTwoWalkLinearWith _).mpr ⟨0, 2, isTwoWalkLinearWith_pathGraph_three⟩

/-- The 3-vertex path graph `pathGraph 3` has exactly `2` main eigenvalues. -/
theorem ncard_mainEigenvalues_pathGraph_three : (pathGraph 3).mainEigenvalues.ncard = 2 :=
  (pathGraph 3).ncard_mainEigenvalues_eq_two_iff_isTwoWalkLinear.mpr isTwoWalkLinear_pathGraph_three

/-- The complete graph `completeGraph (Fin 3)` has exactly `1` main eigenvalue. -/
theorem ncard_mainEigenvalues_completeGraph_fin_three :
    (completeGraph (Fin 3)).mainEigenvalues.ncard = 1 :=
  (completeGraph (Fin 3)).ncard_mainEigenvalues_eq_one_iff.mpr ⟨2, IsRegularOfDegree.top⟩

/-- The complete graph `completeGraph (Fin 3)` is not 2-walk linear. -/
theorem not_isTwoWalkLinear_completeGraph_fin_three : ¬ (completeGraph (Fin 3)).IsTwoWalkLinear :=
  fun h ↦ by
    have := (completeGraph (Fin 3)).ncard_mainEigenvalues_eq_two_iff_isTwoWalkLinear.mpr h
    have := ncard_mainEigenvalues_completeGraph_fin_three; omega

end Witnesses

end SimpleGraph
