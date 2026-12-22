module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic

/-!
# Induced Subgraph Cauchy Interlacing and Rayleigh Adjacency Eigenvalue Bounds

This module develops Cauchy eigenvalue interlacing for induced subgraphs, Courant--Fischer
Rayleigh subspace and orthogonal test-family lower bounds for real adjacency eigenvalues, and
acyclic/tree spectral symmetry corollaries on top of
`PaperLib.Combinatorics.SimpleGraph.Spectrum`,
`PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum`,
`TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues`, and
`TauCeti.Analysis.InnerProductSpace.CourantFischer`, entirely under standard Lean axioms.

## Main declarations

- **Forest and tree spectral symmetry**:
  `SimpleGraph.IsAcyclic.adjEigenvalues_rev`,
  `SimpleGraph.IsTree.adjEigenvalues_rev`.
- **Cauchy interlacing for induced subgraphs** (specializing
  `SimpleGraph.Embedding.adjEigenvalues_le` and `SimpleGraph.Embedding.le_adjEigenvalues` from
  `TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues`):
  `SimpleGraph.adjEigenvalues_induce_le`,
  `SimpleGraph.adjEigenvalues_le_adjEigenvalues_induce`.
- **Courant--Fischer Rayleigh subspace lower bounds**:
  `SimpleGraph.le_adjEigenvalues_of_subspace`,
  `SimpleGraph.le_adjEigenvalues_of_orthogonal_rayleigh`.
- **Concrete non-vacuity and interlacing witnesses**:
  `SimpleGraph.adjEigenvalues_starGraph_zero_ge_sqrt`,
  `SimpleGraph.adjEigenvalues_starGraph_last_le_neg_sqrt`,
  `SimpleGraph.adjEigenvalues_induce_starGraph_le`.

## References

* M. Einollahzadeh, M. A. Nematollahi, *An improved lower bound for the Seidel energy of tree
  graphs*, arXiv:2109.04826 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Forest and Tree Spectral Symmetry -/

section ForestSymmetry

/-- The real adjacency spectrum of any finite forest (acyclic simple graph) is symmetric about
`0`. -/
theorem IsAcyclic.adjEigenvalues_rev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i.rev = -G.adjEigenvalues i :=
  hG.isBipartite.adjEigenvalues_rev i

/-- The real adjacency spectrum of any finite tree is symmetric about `0`. -/
theorem IsTree.adjEigenvalues_rev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i.rev = -G.adjEigenvalues i :=
  hG.isBipartite.adjEigenvalues_rev i

end ForestSymmetry

/-! ### 2. Cauchy Interlacing for Induced Subgraphs -/

section InducedInterlacing

/-- **Cauchy interlacing for induced subgraphs, upper bound.** For any vertex subset `s : Set V`
of a finite simple graph `G`, each sorted real adjacency eigenvalue of `G.induce s` is at most the
corresponding eigenvalue of `G`. -/
theorem adjEigenvalues_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableEq s] [DecidableRel (G.induce s).Adj]
    (i : Fin (Fintype.card s)) :
    (G.induce s).adjEigenvalues i ≤
      G.adjEigenvalues
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ s))) i) := by
  let e : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact e.adjEigenvalues_le i

/-- **Cauchy interlacing for induced subgraphs, lower bound.** For any vertex subset `s : Set V`
of a finite simple graph `G`, `G.adjEigenvalues (i + (|V| - |s|)) ≤ (G.induce s).adjEigenvalues i`
for every `i : Fin (Fintype.card s)`. -/
theorem adjEigenvalues_le_adjEigenvalues_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableEq s] [DecidableRel (G.induce s).Adj]
    (i : Fin (Fintype.card s)) :
    G.adjEigenvalues
        (Fin.cast
          (Nat.add_sub_of_le
            (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ s))))
          (i.addNat (Fintype.card V - Fintype.card s))) ≤
      (G.induce s).adjEigenvalues i := by
  let e : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact e.le_adjEigenvalues i

end InducedInterlacing

/-! ### 3. Courant--Fischer Rayleigh Subspace Lower Bounds -/

section RayleighBounds

/-- **Courant--Fischer subspace lower bound for adjacency eigenvalues.** If a subspace
`W : Submodule ℝ (EuclideanSpace ℝ V)` has dimension at least `k + 1` and the Rayleigh quotient of
`G.adjMatrix ℝ` is at least `c` on every unit vector of `W`, then `c ≤ G.adjEigenvalues k`. -/
theorem le_adjEigenvalues_of_subspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) (k : Fin (Fintype.card V))
    (hW : (k : ℕ) + 1 ≤ Module.finrank ℝ W) {c : ℝ}
    (hc : ∀ x ∈ W, ‖x‖ = 1 → c ≤ inner ℝ ((G.adjMatrix ℝ).toEuclideanLin x) x) :
    c ≤ G.adjEigenvalues k := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  obtain ⟨x, hxW, hx1, hxle⟩ :=
    hsymm.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace k W hW
  rw [adjEigenvalues_def]
  exact (hc x hxW hx1).trans hxle

/-- **Orthogonal Rayleigh test-family lower bound for adjacency eigenvalues.** Given `m` nonzero
vectors `v : Fin m → V → ℝ` that are pairwise orthogonal and pairwise `G.adjMatrix ℝ`-orthogonal,
each with Rayleigh quotient at least `c`, the top `m` real adjacency eigenvalues of `G` all
satisfy `c ≤ G.adjEigenvalues k`. -/
theorem le_adjEigenvalues_of_orthogonal_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (v : Fin m → V → ℝ) {c : ℝ}
    (hne : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0)
    (hAorth : ∀ i j, i ≠ j → v i ⬝ᵥ (G.adjMatrix ℝ *ᵥ v j) = 0)
    (hray : ∀ i, c * (v i ⬝ᵥ v i) ≤ v i ⬝ᵥ (G.adjMatrix ℝ *ᵥ v i))
    (k : Fin (Fintype.card V)) (hk : (k : ℕ) < m) :
    c ≤ G.adjEigenvalues k := by
  let w : Fin m → EuclideanSpace ℝ V := fun i ↦ WithLp.toLp 2 (v i)
  have hw_inner : ∀ i j, inner ℝ (w i) (w j) = v i ⬝ᵥ v j := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hw_ne : ∀ i, w i ≠ 0 := fun i h0 ↦ hne i (by
    have := congrArg WithLp.ofLp h0
    simpa [w] using this)
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hinner : inner ℝ (w i) (∑ j, g j • w j) = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at hinner
    simp only [inner_smul_right] at hinner
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [hw_inner i j, horth i j hji.symm, mul_zero]) (by simp)] at hinner
    have hpos : (0 : ℝ) < inner ℝ (w i) (w i) := real_inner_self_pos.mpr (hw_ne i)
    exact (mul_eq_zero.mp hinner).resolve_right hpos.ne'
  let W : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range w)
  have hWdim : (k : ℕ) + 1 ≤ Module.finrank ℝ W := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    omega
  have hw_Ainner : ∀ i j,
      inner ℝ ((G.adjMatrix ℝ).toEuclideanLin (w i)) (w j) =
        v j ⬝ᵥ (G.adjMatrix ℝ *ᵥ v i) := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  refine G.le_adjEigenvalues_of_subspace W k hWdim fun x hxW hx1 ↦ ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
  have hnorm : inner ℝ x x = ∑ i, (a i) ^ 2 * (v i ⬝ᵥ v i) := by
    rw [← ha, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, hw_inner i j, horth i j hji.symm,
        mul_zero, mul_zero]) (by simp)]
    rw [inner_smul_left, inner_smul_right, hw_inner i i]
    simp only [conj_trivial]
    ring
  have hquad : inner ℝ ((G.adjMatrix ℝ).toEuclideanLin x) x =
      ∑ i, (a i) ^ 2 * (v i ⬝ᵥ (G.adjMatrix ℝ *ᵥ v i)) := by
    rw [← ha, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [map_smul, inner_smul_left, inner_smul_right, hw_Ainner i j,
        hAorth j i hji, mul_zero, mul_zero]) (by simp)]
    rw [map_smul, inner_smul_left, inner_smul_right, hw_Ainner i i]
    simp only [conj_trivial]
    ring
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * inner ℝ x x := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    _ = c * ∑ i, (a i) ^ 2 * (v i ⬝ᵥ v i) := by rw [hnorm]
    _ = ∑ i, (a i) ^ 2 * (c * (v i ⬝ᵥ v i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, (a i) ^ 2 * (v i ⬝ᵥ (G.adjMatrix ℝ *ᵥ v i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hray i) (sq_nonneg _)
    _ = inner ℝ ((G.adjMatrix ℝ).toEuclideanLin x) x := hquad.symm

end RayleighBounds

/-! ### 4. Concrete Non-Vacuity and Interlacing Witnesses -/

section Witnesses

/-- Concrete Rayleigh lower-bound witness on a nontrivial star graph `starGraph r`: for
`d = Fintype.card V - 1 ≥ 1`, the largest real adjacency eigenvalue satisfies
`Real.sqrt d ≤ (starGraph r).adjEigenvalues ⟨0, ...⟩`. -/
theorem adjEigenvalues_starGraph_zero_ge_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hd : 1 ≤ Fintype.card V - 1) :
    Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) ≤
      (starGraph r).adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  set d : ℕ := Fintype.card V - 1 with hd_def
  let u : V → ℝ := fun x ↦ if x = r then Real.sqrt (d : ℝ) else 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu_ne : u ≠ 0 := by
    intro h0
    have hr := congrFun h0 r
    simp only [u, ↓reduceIte, Pi.zero_apply] at hr
    exact (Real.sqrt_pos.mpr hd_pos).ne' hr
  have herase : (Finset.univ.erase r : Finset V).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hdot : u ⬝ᵥ u = 2 * (d : ℝ) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest : ∑ x ∈ Finset.univ.erase r, u x * u x = (d : ℝ) := by
      have h1 : ∀ x ∈ Finset.univ.erase r, u x * u x = 1 := fun x hx ↦ by
        simp [u, Finset.ne_of_mem_erase hx]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, herase, nsmul_eq_mul, mul_one]
    rw [hrest]
    simp only [u, ↓reduceIte, Real.mul_self_sqrt hd_pos.le]
    ring
  have hmulVec : ∀ x : V,
      ((starGraph r).adjMatrix ℝ *ᵥ u) x = if x = r then (d : ℝ) else Real.sqrt (d : ℝ) := by
    intro x
    rw [adjMatrix_mulVec_apply]
    by_cases hxr : x = r
    · subst hxr
      have hnbr : (starGraph x).neighborFinset x = Finset.univ.erase x := by
        ext y
        simp [starGraph_adj, ne_comm]
      rw [hnbr]
      simp only [↓reduceIte]
      have h1 : ∀ y ∈ Finset.univ.erase x, u y = 1 := fun y hy ↦ by
        simp [u, Finset.ne_of_mem_erase hy]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, herase, nsmul_eq_mul, mul_one]
    · have hnbr : (starGraph r).neighborFinset x = {r} := by
        ext y
        simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy, rfl | rfl⟩
          · exact absurd rfl hxr
          · rfl
        · rintro rfl
          exact ⟨hxr, Or.inr rfl⟩
      rw [hnbr, Finset.sum_singleton]
      simp [u, hxr]
  have hA : u ⬝ᵥ ((starGraph r).adjMatrix ℝ *ᵥ u) = Real.sqrt (d : ℝ) * (2 * (d : ℝ)) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest :
        ∑ x ∈ Finset.univ.erase r, u x * ((starGraph r).adjMatrix ℝ *ᵥ u) x =
          (d : ℝ) * Real.sqrt (d : ℝ) := by
      have h1 : ∀ x ∈ Finset.univ.erase r,
          u x * ((starGraph r).adjMatrix ℝ *ᵥ u) x = Real.sqrt (d : ℝ) := fun x hx ↦ by
        have hne : x ≠ r := Finset.ne_of_mem_erase hx
        rw [hmulVec x]
        simp [u, hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, herase, nsmul_eq_mul]
    rw [hrest, hmulVec r]
    simp only [u, ↓reduceIte]
    ring
  exact (starGraph r).le_adjEigenvalues_of_orthogonal_rayleigh (fun _ : Fin 1 ↦ u)
    (fun _ ↦ hu_ne)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ ↦ by rw [hdot, hA])
    ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ zero_lt_one

/-- Combining tree spectral symmetry with the star-graph Rayleigh witness bounds the smallest real
adjacency eigenvalue of `starGraph r` above by `-Real.sqrt (Fintype.card V - 1)`. -/
theorem adjEigenvalues_starGraph_last_le_neg_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hd : 1 ≤ Fintype.card V - 1) :
    (starGraph r).adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨r⟩) zero_lt_one⟩ ≤
      -Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hrev := (isTree_starGraph r).adjEigenvalues_rev ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩
  have hidx : (⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ : Fin (Fintype.card V)).rev =
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨r⟩) zero_lt_one⟩ := by
    ext
    simp
  rw [hidx] at hrev
  rw [hrev]
  exact neg_le_neg (adjEigenvalues_starGraph_zero_ge_sqrt r hd)

/-- Concrete Cauchy interlacing witness on an induced vertex subset of a star graph: for any
subset `s : Set V` of a finite star graph `starGraph r`, the induced subgraph eigenvalues are
bounded above by those of `starGraph r`. -/
theorem adjEigenvalues_induce_starGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (s : Set V) [Fintype s] [DecidableEq s] [DecidableRel ((starGraph r).induce s).Adj]
    (i : Fin (Fintype.card s)) :
    ((starGraph r).induce s).adjEigenvalues i ≤
      (starGraph r).adjEigenvalues
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ s))) i) :=
  (starGraph r).adjEigenvalues_induce_le s i

end Witnesses

end SimpleGraph
