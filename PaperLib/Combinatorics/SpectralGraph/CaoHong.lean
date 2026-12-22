/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Smallest Adjacency Eigenvalues, Component Decomposition, and the Cao–Hong Theorem

This module introduces the smallest real adjacency eigenvalue `SimpleGraph.adjMinEigenvalue` of a
finite simple graph, builds its Rayleigh, isomorphism, bipartite, and complete-bipartite API,
establishes connected-component and disjoint-union spectral decompositions for both
`SimpleGraph.adjSpectralRadius` and `SimpleGraph.adjMinEigenvalue`, proves the Cao–Hong (1995)
spanning bipartite subgraph theorem together with its connected equality characterization, and
verifies concrete `[Nontrivial]` evaluations and connectedness-sharpness witnesses.

## Main declarations

- **Symmetric matrix minimum eigenvalue helpers (`Matrix`)**:
  `Matrix.IsSymm.minEigenvalue_eq_eigenvalues₀_last`, `Matrix.IsSymm.maxEigenvalue_neg`,
  `Matrix.IsSymm.minEigenvalue_neg`, `Matrix.IsSymm.mulVec_eq_minEigenvalue_smul_of_dotProduct`.
- **Smallest adjacency eigenvalue and API (`SimpleGraph`)**:
  `SimpleGraph.adjMinEigenvalue`, `SimpleGraph.adjMinEigenvalue_def`,
  `SimpleGraph.adjMinEigenvalue_congr`, `SimpleGraph.adjMinEigenvalue_isEmpty`,
  `SimpleGraph.adjMinEigenvalue_bot`, `SimpleGraph.adjMinEigenvalue_eq_adjEigenvalues_last`,
  `SimpleGraph.adjMinEigenvalue_nonpos`, `SimpleGraph.neg_adjSpectralRadius_le_adjMinEigenvalue`,
  `SimpleGraph.adjMinEigenvalue_le_adjSpectralRadius`,
  `SimpleGraph.adjMinEigenvalue_mul_dotProduct_le`,
  `SimpleGraph.le_adjMinEigenvalue_of_forall_dotProduct_le`,
  `SimpleGraph.exists_unit_eigenvector_adjMinEigenvalue`, `SimpleGraph.Iso.adjMinEigenvalue_eq`,
  `SimpleGraph.IsBipartite.adjMinEigenvalue_eq_neg_adjSpectralRadius`,
  `SimpleGraph.Connected.adjMinEigenvalue_eq_neg_adjSpectralRadius_iff_isBipartite`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin`.
- **Connected-component and disjoint-sum spectral decomposition (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_induce_supp_le`,
  `SimpleGraph.exists_connectedComponent_adjSpectralRadius_eq`,
  `SimpleGraph.adjMinEigenvalue_le_induce`, `SimpleGraph.adjMinEigenvalue_le_induce_supp`,
  `SimpleGraph.exists_connectedComponent_adjMinEigenvalue_eq`, `SimpleGraph.adjSpectralRadius_sum`,
  `SimpleGraph.adjMinEigenvalue_sum`.
- **Cao–Hong (1995) spanning bipartite subgraph theorem (`SimpleGraph`)**:
  `SimpleGraph.exists_spanning_isBipartite_adjMinEigenvalue_le`,
  `SimpleGraph.IsBipartite.adjMinEigenvalue_le_of_le`,
  `SimpleGraph.Connected.exists_spanning_isBipartite_adjMinEigenvalue_le`,
  `SimpleGraph.Connected.exists_spanning_isBipartite_adjMinEigenvalue_lt_of_not_isBipartite`,
  `SimpleGraph.Connected.exists_spanning_isBipartite_adjMinEigenvalue_lt_iff_not_isBipartite`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.adjMinEigenvalue_completeGraph_fin_three`,
  `SimpleGraph.adjMinEigenvalue_completeBipartiteGraph_fin_two_two`,
  `SimpleGraph.exists_disconnected_caoHong_equality_not_bipartite`.

## References

* Mingqing Zhai, Huiqiu Lin, Shicai Gong, *Spectral conditions for the existence of specified
  paths and cycles in graphs*, arXiv:1309.6700 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

/-! ### 1. Symmetric Matrix Minimum Eigenvalue Helpers -/

namespace Matrix

section SymmMinEigenvalue

variable {V : Type*} [Fintype V] {A : Matrix V V ℝ}

private lemma isHermitian_eigenvalues_congr_decEq (hH : A.IsHermitian) (d₁ d₂ : DecidableEq V) :
    @IsHermitian.eigenvalues _ _ _ _ A d₁ hH = @IsHermitian.eigenvalues _ _ _ _ A d₂ hH := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- On a nonempty finite index type, `hA.minEigenvalue` equals the last entry
`eigenvalues₀ ⟨Fintype.card V - 1, _⟩` of the antitone real eigenvalue list. -/
theorem IsSymm.minEigenvalue_eq_eigenvalues₀_last [DecidableEq V] [Nonempty V] (hA : A.IsSymm) :
    hA.minEigenvalue =
      (isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [IsSymm.minEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq hH (Classical.decEq V) ‹DecidableEq V›]
  refine IsLeast.csInf_eq ⟨⟨e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
    ?_⟩, ?_⟩
  · simp [IsHermitian.eigenvalues, e]
  · rintro _ ⟨j, rfl⟩
    refine hH.eigenvalues₀_antitone ?_
    change (e.symm j : ℕ) ≤ Fintype.card V - 1
    exact Nat.le_sub_one_of_lt (e.symm j).isLt

/-- Negating a real symmetric matrix sends `maxEigenvalue` to `-minEigenvalue`. -/
theorem IsSymm.maxEigenvalue_neg (hA : A.IsSymm) : hA.neg.maxEigenvalue = -hA.minEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [IsSymm.maxEigenvalue_def, IsSymm.minEigenvalue_def, Set.range_eq_empty,
      Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, neg_zero]
  · rw [hA.neg.maxEigenvalue_eq_eigenvalues₀_zero, hA.minEigenvalue_eq_eigenvalues₀_last]
    have hneg := (isHermitian_iff_isSymm.mpr hA).eigenvalues₀_neg ⟨0, Fintype.card_pos⟩
    have hrev : Fin.rev (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      ext
      simp [Fin.rev]
    rw [hrev] at hneg
    exact hneg

/-- Negating a real symmetric matrix sends `minEigenvalue` to `-maxEigenvalue`. -/
theorem IsSymm.minEigenvalue_neg (hA : A.IsSymm) : hA.neg.minEigenvalue = -hA.maxEigenvalue := by
  have h := hA.neg.maxEigenvalue_neg
  have hnn : hA.neg.neg.maxEigenvalue = hA.maxEigenvalue := by
    have hmat : -(-A) = A := neg_neg A
    rw [IsSymm.maxEigenvalue_def, IsSymm.maxEigenvalue_def]
    have heq :
        @Matrix.IsHermitian.eigenvalues _ _ _ _ (-(-A)) (Classical.decEq V)
            (isHermitian_iff_isSymm.mpr hA.neg.neg) =
          @Matrix.IsHermitian.eigenvalues _ _ _ _ A (Classical.decEq V)
            (isHermitian_iff_isSymm.mpr hA) := by
      congr 1
    rw [heq]
  linarith

/-- If a vector `v` achieves equality in the Rayleigh lower bound `λ_min(A) * (v ⬝ᵥ v) =
v ⬝ᵥ (A *ᵥ v)` for a real symmetric matrix `A`, then `v` is an eigenvector of `A` with eigenvalue
`λ_min(A)`. -/
theorem IsSymm.mulVec_eq_minEigenvalue_smul_of_dotProduct (hA : A.IsSymm) {v : V → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = hA.minEigenvalue * (v ⬝ᵥ v)) :
    A *ᵥ v = hA.minEigenvalue • v := by
  have hv_neg : v ⬝ᵥ ((-A) *ᵥ v) = hA.neg.maxEigenvalue * (v ⬝ᵥ v) := by
    rw [neg_mulVec, dotProduct_neg, hv, hA.maxEigenvalue_neg]
    ring
  have heig_neg := hA.neg.mulVec_eq_maxEigenvalue_smul_of_dotProduct hv_neg
  rw [neg_mulVec, hA.maxEigenvalue_neg, neg_smul] at heig_neg
  exact neg_inj.mp heig_neg

end SymmMinEigenvalue

end Matrix

/-! ### 2. Smallest Adjacency Eigenvalue and Basic API -/

namespace SimpleGraph

section AdjMinEigenvalue

variable {V : Type*} [Fintype V]

/-- The smallest real adjacency eigenvalue `λ_min(G)` of a finite simple graph `G`, defined as
`(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue`. -/
noncomputable def adjMinEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue

/-- Definitional unfolding of `SimpleGraph.adjMinEigenvalue`. -/
theorem adjMinEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMinEigenvalue = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue :=
  rfl

/-- `SimpleGraph.adjMinEigenvalue` is independent of the choice of `DecidableRel` instance. -/
theorem adjMinEigenvalue_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @adjMinEigenvalue V _ G d₁ = @adjMinEigenvalue V _ G d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- On an empty vertex type, the smallest adjacency eigenvalue is `0`. -/
@[simp]
theorem adjMinEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMinEigenvalue = 0 := by
  rw [adjMinEigenvalue_def, Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- Lower spectral-radius bound: `-G.adjSpectralRadius ≤ G.adjMinEigenvalue`. -/
theorem neg_adjSpectralRadius_le_adjMinEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    -G.adjSpectralRadius ≤ G.adjMinEigenvalue := by
  rw [adjMinEigenvalue_def, adjSpectralRadius_def]
  exact (G.isSymm_adjMatrix (α := ℝ)).neg_realSpectralRadius_le_minEigenvalue

/-- Upper spectral-radius bound: `G.adjMinEigenvalue ≤ G.adjSpectralRadius`. -/
theorem adjMinEigenvalue_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMinEigenvalue ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjMinEigenvalue_isEmpty, adjSpectralRadius_isEmpty]
  · rw [adjMinEigenvalue_def, adjSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_le_maxEigenvalue

/-- The edgeless graph `⊥` on any finite vertex type has smallest adjacency eigenvalue `0`. -/
@[simp]
theorem adjMinEigenvalue_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjMinEigenvalue = 0 := by
  refine le_antisymm ?_ ?_
  · have h := (⊥ : SimpleGraph V).adjMinEigenvalue_le_adjSpectralRadius
    rwa [adjSpectralRadius_bot] at h
  · have h := (⊥ : SimpleGraph V).neg_adjSpectralRadius_le_adjMinEigenvalue
    rwa [adjSpectralRadius_bot, neg_zero] at h

/-- On a nonempty finite vertex type, `G.adjMinEigenvalue` equals the last ordered adjacency
eigenvalue `G.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
theorem adjMinEigenvalue_eq_adjEigenvalues_last [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjMinEigenvalue =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [adjMinEigenvalue_def, (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_eq_eigenvalues₀_last,
    adjEigenvalues_def]

/-- The smallest adjacency eigenvalue of any finite simple graph is nonpositive:
`G.adjMinEigenvalue ≤ 0`. -/
theorem adjMinEigenvalue_nonpos (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMinEigenvalue ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjMinEigenvalue_isEmpty]
  · have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
    let last : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hle : (Fintype.card V : ℝ) * G.adjMinEigenvalue ≤
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i := by
      rw [adjMinEigenvalue_eq_adjEigenvalues_last]
      calc
        (Fintype.card V : ℝ) * G.adjEigenvalues last
            = ∑ _i : Fin (Fintype.card V), G.adjEigenvalues last := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i :=
              Finset.sum_le_sum fun i _ ↦ G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt)
    rw [hsum] at hle
    exact nonpos_of_mul_nonpos_right hle (Nat.cast_pos.mpr Fintype.card_pos)

/-- Rayleigh lower bound for `SimpleGraph.adjMinEigenvalue`:
`G.adjMinEigenvalue * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)` for all `c : V → ℝ`. -/
theorem adjMinEigenvalue_mul_dotProduct_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) :
    G.adjMinEigenvalue * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) :=
  (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_mul_dotProduct_le c

/-- Rayleigh characterization for lower bounds on `SimpleGraph.adjMinEigenvalue`: if `V` is
nonempty and `lo * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)` for all `c : V → ℝ`, then
`lo ≤ G.adjMinEigenvalue`. -/
theorem le_adjMinEigenvalue_of_forall_dotProduct_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lo : ℝ}
    (hlo : ∀ c : V → ℝ, lo * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c)) :
    lo ≤ G.adjMinEigenvalue :=
  (G.isSymm_adjMatrix (α := ℝ)).le_minEigenvalue_of_forall_dotProduct_le hlo

/-- Every finite simple graph on a nonempty vertex type admits a Euclidean unit eigenvector for
`G.adjMinEigenvalue`. -/
theorem exists_unit_eigenvector_adjMinEigenvalue [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ G.adjMatrix ℝ *ᵥ v = G.adjMinEigenvalue • v :=
  (G.isSymm_adjMatrix (α := ℝ)).exists_unit_eigenvector_minEigenvalue

/-- Isomorphic finite simple graphs have equal smallest adjacency eigenvalues. -/
theorem Iso.adjMinEigenvalue_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.adjMinEigenvalue = H.adjMinEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [adjMinEigenvalue_isEmpty, adjMinEigenvalue_isEmpty]
  · have : Nonempty W := hV.map e
    rw [adjMinEigenvalue_eq_adjEigenvalues_last, adjMinEigenvalue_eq_adjEigenvalues_last,
      e.adjEigenvalues_eq]
    dsimp only [Function.comp_apply]
    congr 1
    ext
    simp [Fintype.card_congr e.toEquiv]

/-- For every finite bipartite simple graph `G` (connected or not),
`G.adjMinEigenvalue = -G.adjSpectralRadius`. -/
theorem IsBipartite.adjMinEigenvalue_eq_neg_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.adjMinEigenvalue = -G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjMinEigenvalue_isEmpty, adjSpectralRadius_isEmpty, neg_zero]
  · have hlast : (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card V)) = Fin.rev ⟨0, Fintype.card_pos⟩ := by
      ext
      simp [Fin.rev]
    rw [adjMinEigenvalue_eq_adjEigenvalues_last, hlast, hG.adjEigenvalues_rev ⟨0, Fintype.card_pos⟩,
      G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- For a connected finite simple graph `G`, `G.adjMinEigenvalue = -G.adjSpectralRadius` if and
only if `G` is bipartite. -/
theorem Connected.adjMinEigenvalue_eq_neg_adjSpectralRadius_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjMinEigenvalue = -G.adjSpectralRadius ↔ G.IsBipartite := by
  classical
  have : Nonempty V := hG.nonempty
  rw [adjMinEigenvalue_eq_adjEigenvalues_last]
  exact hG.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite

end AdjMinEigenvalue

/-- The smallest real adjacency eigenvalue of `completeBipartiteGraph α β` on finite parts `α`
and `β` equals `-√(|α| · |β|)`. -/
theorem adjMinEigenvalue_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).adjMinEigenvalue =
      -Real.sqrt ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  rw [(IsBipartite.completeBipartiteGraph α β).adjMinEigenvalue_eq_neg_adjSpectralRadius,
    adjSpectralRadius_completeBipartiteGraph]

/-- The smallest real adjacency eigenvalue of `completeBipartiteGraph (Fin r) (Fin s)` equals
`-√(r · s)`. -/
@[simp]
theorem adjMinEigenvalue_completeBipartiteGraph_fin (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).adjMinEigenvalue = -Real.sqrt ((r : ℝ) * (s : ℝ)) := by
  rw [adjMinEigenvalue_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]

/-! ### 3. Connected-Component and Disjoint-Sum Spectral Decomposition -/

section ComponentsAndSum

variable {V : Type*} [Fintype V]

private lemma sum_filter_eq_sum_subtype {S : Set V} [Fintype S] [Nonempty S]
    (f : V → ℝ) (g : S → ℝ)
    (h0 : ∀ x, x ∉ S → f x = 0) (heq : ∀ x (hx : x ∈ S), f x = g ⟨x, hx⟩) :
    ∑ x : V, f x = ∑ x : S, g x := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ x ∈ Finset.univ.filter (· ∉ S), f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ h0 x (Finset.mem_filter.mp hx).2
  rw [hzero, add_zero]
  refine Finset.sum_nbij'
    (fun x ↦ if hx : x ∈ S then ⟨x, hx⟩ else Classical.arbitrary S) (fun x ↦ x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
    (fun x hx ↦ by simp only [(Finset.mem_filter.mp hx).2, ↓reduceDIte])
    (fun x _ ↦ by simp only [x.property, ↓reduceDIte])
    (fun x hx ↦ by
      have hxs : x ∈ S := (Finset.mem_filter.mp hx).2
      simp only [hxs, ↓reduceDIte]
      exact heq x hxs)

private lemma adjMatrix_induce_supp_mulVec_of_mulVec_eq_smul (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c.supp]
    [DecidableRel (G.induce c.supp).Adj] {v : V → ℝ} {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ v = r • v) :
    (G.induce c.supp).adjMatrix ℝ *ᵥ (fun y : c.supp ↦ v y.val) =
      r • (fun y : c.supp ↦ v y.val) := by
  classical
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  ext y
  have hy_eq : (G.adjMatrix ℝ *ᵥ v) y.val =
      ((G.induce c.supp).adjMatrix ℝ *ᵥ (fun z : c.supp ↦ v z.val)) y := by
    simp only [Matrix.mulVec, dotProduct]
    refine sum_filter_eq_sum_subtype (fun z ↦ G.adjMatrix ℝ y.val z * v z)
      (fun z ↦ (G.induce c.supp).adjMatrix ℝ y z * v z.val) (fun z hnz ↦ ?_) (fun z hzc ↦ ?_)
    · have hnadj : ¬ G.Adj y.val z := fun hadj ↦ hnz (c.mem_supp_of_adj_mem_supp y.property hadj)
      simp [adjMatrix_apply, hnadj]
    · simp [adjMatrix_apply]
  rw [← hy_eq, heig, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]

private lemma extend_dotProduct_eq {S : Set V} [Fintype S] [Nonempty S] [DecidablePred (· ∈ S)]
    (w : S → ℝ) :
    let v : V → ℝ := fun x ↦ if hx : x ∈ S then w ⟨x, hx⟩ else 0
    v ⬝ᵥ v = w ⬝ᵥ w := by
  intro v
  exact sum_filter_eq_sum_subtype (fun x ↦ v x * v x) (fun x ↦ w x * w x)
    (fun x hx ↦ by simp [v, hx]) (fun x hx ↦ by simp [v, hx])

private lemma extend_dotProduct_adjMatrix_mulVec_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} [Fintype S] [Nonempty S] [DecidablePred (· ∈ S)] [DecidableRel (G.induce S).Adj]
    (w : S → ℝ) :
    let v : V → ℝ := fun x ↦ if hx : x ∈ S then w ⟨x, hx⟩ else 0
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = w ⬝ᵥ ((G.induce S).adjMatrix ℝ *ᵥ w) := by
  intro v
  simp only [dotProduct, Matrix.mulVec]
  refine sum_filter_eq_sum_subtype (fun x ↦ v x * ∑ y : V, G.adjMatrix ℝ x y * v y)
    (fun x ↦ w x * ∑ y : S, (G.induce S).adjMatrix ℝ x y * w y)
    (fun x hx ↦ by simp [v, hx]) (fun x hx ↦ ?_)
  simp only [v, hx, ↓reduceDIte]
  congr 1
  exact sum_filter_eq_sum_subtype (fun y ↦ G.adjMatrix ℝ x y * v y)
    (fun y ↦ (G.induce S).adjMatrix ℝ ⟨x, hx⟩ y * w y)
    (fun y hy ↦ by simp [v, hy]) (fun y hy ↦ by simp [v, hy, adjMatrix_apply])

/-- For every connected component `c` of a finite simple graph `G`, the induced subgraph
`G.induce c.supp` satisfies `(G.induce c.supp).adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem adjSpectralRadius_induce_supp_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj] :
    (G.induce c.supp).adjSpectralRadius ≤ G.adjSpectralRadius :=
  G.adjSpectralRadius_induce_le c.supp

/-- Every nonempty finite simple graph `G` has a connected component `c` whose induced subgraph
`G.induce c.supp` attains the adjacency spectral radius `G.adjSpectralRadius`. -/
theorem exists_connectedComponent_adjSpectralRadius_eq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ c : G.ConnectedComponent, ∀ [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj],
      (G.induce c.supp).adjSpectralRadius = G.adjSpectralRadius := by
  obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
  refine ⟨G.connectedComponentMk x₀, fun [Fintype _] [DecidableRel _] ↦ ?_⟩
  let c := G.connectedComponentMk x₀
  let w : c.supp → ℝ := fun y ↦ v y.val
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨⟨x₀, rfl⟩, hx₀⟩
  have hw_eig := adjMatrix_induce_supp_mulVec_of_mulVec_eq_smul G c heig
  have hge : G.adjSpectralRadius ≤ (G.induce c.supp).adjSpectralRadius := by
    refine (G.induce c.supp).le_adjSpectralRadius_of_dotProduct_mulVec hw_ne ?_
    rw [hw_eig, dotProduct_smul, smul_eq_mul]
  exact le_antisymm (G.adjSpectralRadius_induce_supp_le c) hge

/-- Passing to any induced subgraph `G.induce S` does not decrease `adjMinEigenvalue`:
`G.adjMinEigenvalue ≤ (G.induce S).adjMinEigenvalue`. -/
theorem adjMinEigenvalue_le_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype S] [DecidableRel (G.induce S).Adj] :
    G.adjMinEigenvalue ≤ (G.induce S).adjMinEigenvalue := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty S := hS
    rw [(G.induce S).adjMinEigenvalue_isEmpty]
    exact G.adjMinEigenvalue_nonpos
  · obtain ⟨w, hw1, heig⟩ := (G.induce S).exists_unit_eigenvector_adjMinEigenvalue
    let v : V → ℝ := fun x ↦ if hx : x ∈ S then w ⟨x, hx⟩ else 0
    have hv_dot : v ⬝ᵥ v = 1 := by
      rw [extend_dotProduct_eq w, hw1]
    have hquad : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = (G.induce S).adjMinEigenvalue := by
      rw [extend_dotProduct_adjMatrix_mulVec_eq G w, heig, dotProduct_smul, smul_eq_mul, hw1,
        mul_one]
    have hray := G.adjMinEigenvalue_mul_dotProduct_le v
    rw [hv_dot, mul_one, hquad] at hray
    exact hray

/-- For every connected component `c` of a finite simple graph `G`,
`G.adjMinEigenvalue ≤ (G.induce c.supp).adjMinEigenvalue`. -/
theorem adjMinEigenvalue_le_induce_supp (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj] :
    G.adjMinEigenvalue ≤ (G.induce c.supp).adjMinEigenvalue :=
  G.adjMinEigenvalue_le_induce c.supp

/-- Every nonempty finite simple graph `G` has a connected component `c` whose induced subgraph
`G.induce c.supp` attains the smallest adjacency eigenvalue `G.adjMinEigenvalue`. -/
theorem exists_connectedComponent_adjMinEigenvalue_eq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ c : G.ConnectedComponent, ∀ [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj],
      (G.induce c.supp).adjMinEigenvalue = G.adjMinEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := G.exists_unit_eigenvector_adjMinEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
  refine ⟨G.connectedComponentMk x₀, fun [Fintype _] [DecidableRel _] ↦ ?_⟩
  let c := G.connectedComponentMk x₀
  let w : c.supp → ℝ := fun y ↦ v y.val
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨⟨x₀, rfl⟩, hx₀⟩
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  have hw_eig := adjMatrix_induce_supp_mulVec_of_mulVec_eq_smul G c heig
  have hray := (G.induce c.supp).adjMinEigenvalue_mul_dotProduct_le w
  rw [hw_eig, dotProduct_smul, smul_eq_mul] at hray
  have hle : (G.induce c.supp).adjMinEigenvalue ≤ G.adjMinEigenvalue :=
    le_of_mul_le_mul_right hray hw_pos
  exact le_antisymm hle (G.adjMinEigenvalue_le_induce_supp c)

section SumSpectrum

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma sum_dotProduct_eq (c : V₁ ⊕ V₂ → ℝ) :
    c ⬝ᵥ c = (c ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl) + (c ∘ Sum.inr) ⬝ᵥ (c ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sum_dotProduct_adjMatrix_mulVec_eq (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (c : V₁ ⊕ V₂ → ℝ) :
    c ⬝ᵥ ((G₁ ⊕g G₂).adjMatrix ℝ *ᵥ c) =
      (c ∘ Sum.inl) ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) +
        (c ∘ Sum.inr) ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ (c ∘ Sum.inr)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_apply, adjMatrix_apply,
    sum_adj, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- The adjacency spectral radius of a disjoint sum `G₁ ⊕g G₂` equals
`max G₁.adjSpectralRadius G₂.adjSpectralRadius`. -/
theorem adjSpectralRadius_sum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    (G₁ ⊕g G₂).adjSpectralRadius = max G₁.adjSpectralRadius G₂.adjSpectralRadius := by
  have hge1 : G₁.adjSpectralRadius ≤ (G₁ ⊕g G₂).adjSpectralRadius :=
    (Embedding.sumInl (G := G₁) (H := G₂)).toHom.adjSpectralRadius_le_of_injective
      Sum.inl_injective
  have hge2 : G₂.adjSpectralRadius ≤ (G₁ ⊕g G₂).adjSpectralRadius :=
    (Embedding.sumInr (G := G₁) (H := G₂)).toHom.adjSpectralRadius_le_of_injective
      Sum.inr_injective
  refine le_antisymm ?_ (max_le hge1 hge2)
  rcases isEmpty_or_nonempty (V₁ ⊕ V₂) with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    exact le_max_of_le_left G₁.adjSpectralRadius_nonneg
  · obtain ⟨v, -, hv1, heig⟩ := (G₁ ⊕g G₂).exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hquad :
        (G₁ ⊕g G₂).adjSpectralRadius = v ⬝ᵥ ((G₁ ⊕g G₂).adjMatrix ℝ *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    rw [hquad, sum_dotProduct_adjMatrix_mulVec_eq]
    have h1 := G₁.adjSpectralRadius_dotProduct_mulVec_le (v ∘ Sum.inl)
    have h2 := G₂.adjSpectralRadius_dotProduct_mulVec_le (v ∘ Sum.inr)
    have hdot1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsum_dot :
        (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) = 1 := by
      rw [← sum_dotProduct_eq v, hv1]
    have hm1 : G₁.adjSpectralRadius * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl)) ≤
        max G₁.adjSpectralRadius G₂.adjSpectralRadius * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hdot1
    have hm2 : G₂.adjSpectralRadius * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) ≤
        max G₁.adjSpectralRadius G₂.adjSpectralRadius * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hdot2
    calc
      (v ∘ Sum.inl) ⬝ᵥ (G₁.adjMatrix ℝ *ᵥ (v ∘ Sum.inl)) +
          (v ∘ Sum.inr) ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ (v ∘ Sum.inr))
          ≤ max G₁.adjSpectralRadius G₂.adjSpectralRadius * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl)) +
              max G₁.adjSpectralRadius G₂.adjSpectralRadius *
                ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by linarith
      _ = max G₁.adjSpectralRadius G₂.adjSpectralRadius *
            ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by ring
      _ = max G₁.adjSpectralRadius G₂.adjSpectralRadius := by rw [hsum_dot, mul_one]

private lemma adjMinEigenvalue_sum_le_left (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    (G₁ ⊕g G₂).adjMinEigenvalue ≤ G₁.adjMinEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have : IsEmpty V₁ := hV₁
    rw [G₁.adjMinEigenvalue_isEmpty]
    exact (G₁ ⊕g G₂).adjMinEigenvalue_nonpos
  · obtain ⟨v, hv1, heig⟩ := G₁.exists_unit_eigenvector_adjMinEigenvalue
    let c : V₁ ⊕ V₂ → ℝ := Sum.elim v 0
    have hc1 : c ⬝ᵥ c = 1 := by
      rw [sum_dotProduct_eq]
      have hl : c ∘ Sum.inl = v := rfl
      have hr : c ∘ Sum.inr = 0 := rfl
      rw [hl, hr, zero_dotProduct, add_zero, hv1]
    have hquad : c ⬝ᵥ ((G₁ ⊕g G₂).adjMatrix ℝ *ᵥ c) = G₁.adjMinEigenvalue := by
      rw [sum_dotProduct_adjMatrix_mulVec_eq]
      have hl : c ∘ Sum.inl = v := rfl
      have hr : c ∘ Sum.inr = 0 := rfl
      rw [hl, hr, Matrix.mulVec_zero, dotProduct_zero, add_zero, heig, dotProduct_smul,
        smul_eq_mul, hv1, mul_one]
    have hray := (G₁ ⊕g G₂).adjMinEigenvalue_mul_dotProduct_le c
    rw [hc1, mul_one, hquad] at hray
    exact hray

/-- The smallest adjacency eigenvalue of a disjoint sum `G₁ ⊕g G₂` equals
`min G₁.adjMinEigenvalue G₂.adjMinEigenvalue`. -/
theorem adjMinEigenvalue_sum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    (G₁ ⊕g G₂).adjMinEigenvalue = min G₁.adjMinEigenvalue G₂.adjMinEigenvalue := by
  classical
  have hle1 : (G₁ ⊕g G₂).adjMinEigenvalue ≤ G₁.adjMinEigenvalue :=
    adjMinEigenvalue_sum_le_left G₁ G₂
  have hle2 : (G₁ ⊕g G₂).adjMinEigenvalue ≤ G₂.adjMinEigenvalue := by
    rw [(Iso.sumComm (G := G₁) (H := G₂)).adjMinEigenvalue_eq]
    exact adjMinEigenvalue_sum_le_left G₂ G₁
  refine le_antisymm (le_min hle1 hle2) ?_
  rcases isEmpty_or_nonempty (V₁ ⊕ V₂) with hV | hV
  · have : IsEmpty (V₁ ⊕ V₂) := hV
    have : IsEmpty V₁ := Function.isEmpty (Sum.inl : V₁ → V₁ ⊕ V₂)
    rw [(G₁ ⊕g G₂).adjMinEigenvalue_isEmpty, G₁.adjMinEigenvalue_isEmpty]
    exact min_le_of_left_le le_rfl
  · refine (G₁ ⊕g G₂).le_adjMinEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [sum_dotProduct_eq, sum_dotProduct_adjMatrix_mulVec_eq]
    have hdot1 : 0 ≤ (c ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot2 : 0 ≤ (c ∘ Sum.inr) ⬝ᵥ (c ∘ Sum.inr) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h1 := G₁.adjMinEigenvalue_mul_dotProduct_le (c ∘ Sum.inl)
    have h2 := G₂.adjMinEigenvalue_mul_dotProduct_le (c ∘ Sum.inr)
    have hm1 : min G₁.adjMinEigenvalue G₂.adjMinEigenvalue * ((c ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl)) ≤
        G₁.adjMinEigenvalue * ((c ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hdot1
    have hm2 : min G₁.adjMinEigenvalue G₂.adjMinEigenvalue * ((c ∘ Sum.inr) ⬝ᵥ (c ∘ Sum.inr)) ≤
        G₂.adjMinEigenvalue * ((c ∘ Sum.inr) ⬝ᵥ (c ∘ Sum.inr)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hdot2
    linarith

end SumSpectrum

end ComponentsAndSum

/-! ### 4. Cao–Hong (1995) Spanning Bipartite Subgraph Theorem -/

section CaoHongTheorem

variable {V : Type*}

private lemma adjMinEigenvalue_eq_of_eq [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (h : H = G) :
    H.adjMinEigenvalue = G.adjMinEigenvalue := by
  subst h
  exact adjMinEigenvalue_congr _ _

private def signCutBipartite (G : SimpleGraph V) (x : V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((0 ≤ x u ∧ x v < 0) ∨ (x u < 0 ∧ 0 ≤ x v))
  symm := ⟨fun _ _ ⟨hadj, hsign⟩ ↦
    ⟨hadj.symm, hsign.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun u ⟨huu, _⟩ ↦ G.loopless.irrefl u huu⟩

private lemma signCutBipartite_le (G : SimpleGraph V) (x : V → ℝ) : signCutBipartite G x ≤ G :=
  fun _ _ h ↦ h.1

private lemma signCutBipartite_isBipartite (G : SimpleGraph V) (x : V → ℝ) :
    (signCutBipartite G x).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun v ↦ if 0 ≤ x v then (0 : Fin 2) else 1) ?_⟩
  intro u v ⟨_, hsign⟩
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, not_le.mpr hv]
  · simp [hv, not_le.mpr hu]

private lemma signCutBipartite_entry_mul_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) [DecidableRel (signCutBipartite G x).Adj] (u v : V) :
    0 ≤ (G.adjMatrix ℝ u v - (signCutBipartite G x).adjMatrix ℝ u v) * (x u * x v) := by
  simp only [adjMatrix_apply]
  by_cases huvH : (signCutBipartite G x).Adj u v
  · have huvG : G.Adj u v := huvH.1
    simp [huvH, huvG]
  · by_cases huvG : G.Adj u v
    · have hsign : (0 ≤ x u ∧ 0 ≤ x v) ∨ (x u < 0 ∧ x v < 0) := by
        have hnot : ¬ ((0 ≤ x u ∧ x v < 0) ∨ (x u < 0 ∧ 0 ≤ x v)) :=
          fun h ↦ huvH ⟨huvG, h⟩
        rcases le_or_gt 0 (x u) with hu | hu <;> rcases le_or_gt 0 (x v) with hv | hv
        · exact Or.inl ⟨hu, hv⟩
        · exact absurd (Or.inl ⟨hu, hv⟩) hnot
        · exact absurd (Or.inr ⟨hu, hv⟩) hnot
        · exact Or.inr ⟨hu, hv⟩
      simp only [huvG, ↓reduceIte, huvH, sub_zero, one_mul]
      rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact mul_nonneg hu hv
      · exact mul_nonneg_of_nonpos_of_nonpos hu.le hv.le
    · simp [huvG, huvH]

private lemma dotProduct_signCutBipartite_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) [DecidableRel (signCutBipartite G x).Adj] :
    x ⬝ᵥ ((signCutBipartite G x).adjMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [← sub_nonneg, ← dotProduct_sub, ← Matrix.sub_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  calc
    0 ≤ (G.adjMatrix ℝ u v - (signCutBipartite G x).adjMatrix ℝ u v) * (x u * x v) :=
      signCutBipartite_entry_mul_nonneg G x u v
    _ = x u * ((G.adjMatrix ℝ u v - (signCutBipartite G x).adjMatrix ℝ u v) * x v) := by ring

private lemma signCutBipartite_ne_zero_of_connected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heigG : G.adjMatrix ℝ *ᵥ x = G.adjMinEigenvalue • x)
    [DecidableRel (signCutBipartite G x).Adj]
    (heigH : (signCutBipartite G x).adjMatrix ℝ *ᵥ x =
      (signCutBipartite G x).adjMinEigenvalue • x) (u : V) :
    x u ≠ 0 := by
  let H := signCutBipartite G x
  have hadj_zero : ∀ {a b : V}, x a = 0 → G.Adj a b → x b = 0 := by
    intro a b hxa hab
    have hH_row : ∑ w : V, H.adjMatrix ℝ a w * x w = 0 := by
      have hu := congrFun heigH a
      simpa [Matrix.mulVec, dotProduct, H, hxa] using hu
    have hH_nonpos : ∀ w ∈ (Finset.univ : Finset V), H.adjMatrix ℝ a w * x w ≤ 0 := by
      intro w _
      simp only [adjMatrix_apply]
      split_ifs with hHw
      · have hxa_le : 0 ≤ x a := hxa.symm.le
        rcases hHw.2 with ⟨_, hxw⟩ | ⟨hxa_lt, _⟩
        · linarith
        · linarith
      · simp
    have hH_each : ∀ w ∈ (Finset.univ : Finset V), H.adjMatrix ℝ a w * x w = 0 := by
      have hneg : ∑ w : V, -(H.adjMatrix ℝ a w * x w) = 0 := by
        rw [Finset.sum_neg_distrib, hH_row, neg_zero]
      have hnn := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
        neg_nonneg.mpr (hH_nonpos w hw)).mp hneg
      intro w hw
      exact neg_eq_zero.mp (hnn w hw)
    have hG_nonneg : ∀ w : V, G.Adj a w → 0 ≤ x w := by
      intro w haw
      by_contra! hxw
      have hHw : H.Adj a w := ⟨haw, Or.inl ⟨hxa.symm.le, hxw⟩⟩
      have h0 := hH_each w (Finset.mem_univ w)
      simp only [adjMatrix_apply, hHw, ↓reduceIte, one_mul] at h0
      exact hxw.ne h0
    have hG_row : ∑ w : V, G.adjMatrix ℝ a w * x w = 0 := by
      have hu := congrFun heigG a
      simpa [Matrix.mulVec, dotProduct, hxa] using hu
    have hG_each := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
      simp only [adjMatrix_apply]
      split_ifs with haw
      · simpa using hG_nonneg w haw
      · simp).mp hG_row
    have hb0 := hG_each b (Finset.mem_univ b)
    simpa [adjMatrix_apply, hab] using hb0
  have hwalk_zero : ∀ {a b : V} (p : G.Walk a b), x a = 0 → x b = 0 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj q ih => exact fun h ↦ ih (hadj_zero h hadj)
  intro hxu
  have hx0 : x = 0 := by
    ext w
    obtain ⟨p⟩ := hG u w
    exact hwalk_zero p hxu
  simp [hx0] at hx1

private lemma caoHong_eq_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heigG : G.adjMatrix ℝ *ᵥ x = G.adjMinEigenvalue • x)
    [DecidableRel (signCutBipartite G x).Adj]
    (heq : (signCutBipartite G x).adjMinEigenvalue = G.adjMinEigenvalue) :
    signCutBipartite G x = G := by
  let H := signCutBipartite G x
  have hHG : H ≤ G := signCutBipartite_le G x
  have hG_ray : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjMinEigenvalue := by
    rw [heigG, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hH_le : H.adjMinEigenvalue ≤ x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) := by
    simpa [hx1] using H.adjMinEigenvalue_mul_dotProduct_le x
  have hHG_le : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) :=
    dotProduct_signCutBipartite_le G x
  have hH_att : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = H.adjMinEigenvalue * (x ⬝ᵥ x) := by
    rw [hx1, mul_one]
    exact le_antisymm (hHG_le.trans (hG_ray ▸ heq.symm.le)) hH_le
  have heigH : H.adjMatrix ℝ *ᵥ x = H.adjMinEigenvalue • x :=
    (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_minEigenvalue_smul_of_dotProduct hH_att
  have hx_ne : ∀ u : V, x u ≠ 0 := signCutBipartite_ne_zero_of_connected hG hx1 heigG heigH
  have hdiff_zero : x ⬝ᵥ ((G.adjMatrix ℝ - H.adjMatrix ℝ) *ᵥ x) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hG_ray, hH_att, hx1, mul_one, heq, sub_self]
  have hsum_zero :
      ∑ u : V, ∑ v : V, (G.adjMatrix ℝ u v - H.adjMatrix ℝ u v) * (x u * x v) = 0 := by
    have hrew :
        ∑ u : V, ∑ v : V, (G.adjMatrix ℝ u v - H.adjMatrix ℝ u v) * (x u * x v) =
          x ⬝ᵥ ((G.adjMatrix ℝ - H.adjMatrix ℝ) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rwa [hrew]
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ signCutBipartite_entry_mul_nonneg G x u v).mp hsum_zero
  ext u v
  refine ⟨fun huv ↦ hHG huv, fun huv ↦ ?_⟩
  have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
    signCutBipartite_entry_mul_nonneg G x u w).mp (hrow u (Finset.mem_univ u)) v (Finset.mem_univ v)
  have hsub0 : G.adjMatrix ℝ u v - H.adjMatrix ℝ u v = 0 :=
    (mul_eq_zero.mp hcol).resolve_right (mul_ne_zero (hx_ne u) (hx_ne v))
  by_contra hnH
  dsimp [H] at hsub0
  simp [huv, hnH] at hsub0

private lemma signCutBipartite_adjMinEigenvalue_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjMinEigenvalue • x)
    [DecidableRel (signCutBipartite G x).Adj] :
    (signCutBipartite G x).adjMinEigenvalue ≤ G.adjMinEigenvalue := by
  have hray : (signCutBipartite G x).adjMinEigenvalue ≤
      x ⬝ᵥ ((signCutBipartite G x).adjMatrix ℝ *ᵥ x) := by
    simpa [hx1] using (signCutBipartite G x).adjMinEigenvalue_mul_dotProduct_le x
  have hHG : x ⬝ᵥ ((signCutBipartite G x).adjMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) :=
    dotProduct_signCutBipartite_le G x
  have hG_ray : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjMinEigenvalue := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  exact hray.trans (hHG.trans_eq hG_ray)

/-- **Cao–Hong (1995) spanning bipartite subgraph theorem (general finite graphs)**: every finite
simple graph `G` on a nonempty vertex type admits a spanning bipartite subgraph `H ≤ G` with
`H.adjMinEigenvalue ≤ G.adjMinEigenvalue`. -/
theorem exists_spanning_isBipartite_adjMinEigenvalue_le [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj], H.adjMinEigenvalue ≤ G.adjMinEigenvalue := by
  obtain ⟨x, hx1, heig⟩ := G.exists_unit_eigenvector_adjMinEigenvalue
  exact ⟨signCutBipartite G x, signCutBipartite_le G x, signCutBipartite_isBipartite G x,
    fun [DecidableRel _] ↦ signCutBipartite_adjMinEigenvalue_le hx1 heig⟩

/-- Reverse monotonicity for bipartite graphs: if `G` is a finite bipartite simple graph and
`H ≤ G`, then `G.adjMinEigenvalue ≤ H.adjMinEigenvalue`. -/
theorem IsBipartite.adjMinEigenvalue_le_of_le [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.IsBipartite) (hHG : H ≤ G) :
    G.adjMinEigenvalue ≤ H.adjMinEigenvalue := by
  have hH_bip : H.IsBipartite := hG.elim fun c ↦ ⟨c.comp (Hom.ofLE hHG)⟩
  rw [hG.adjMinEigenvalue_eq_neg_adjSpectralRadius,
    hH_bip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
  exact neg_le_neg (adjSpectralRadius_mono hHG)

/-- **Cao–Hong (1995) spanning bipartite subgraph theorem (connected equality characterization)**:
every connected finite simple graph `G` admits a spanning bipartite subgraph `H ≤ G` such that
`H.adjMinEigenvalue ≤ G.adjMinEigenvalue`, with equality `H.adjMinEigenvalue = G.adjMinEigenvalue`
if and only if `H = G`. -/
theorem Connected.exists_spanning_isBipartite_adjMinEigenvalue_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj],
        H.adjMinEigenvalue ≤ G.adjMinEigenvalue ∧
          (H.adjMinEigenvalue = G.adjMinEigenvalue ↔ H = G) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, hx1, heig⟩ := G.exists_unit_eigenvector_adjMinEigenvalue
  refine ⟨signCutBipartite G x, signCutBipartite_le G x, signCutBipartite_isBipartite G x, ?_⟩
  intro _
  refine ⟨signCutBipartite_adjMinEigenvalue_le hx1 heig,
    ⟨fun heq ↦ caoHong_eq_of_connected hG hx1 heig heq, fun heq ↦ ?_⟩⟩
  · exact adjMinEigenvalue_eq_of_eq heq

/-- Strict Cao–Hong theorem for connected non-bipartite graphs: if `G` is connected and not
bipartite, then `G` admits a spanning bipartite subgraph `H ≤ G` with
`H.adjMinEigenvalue < G.adjMinEigenvalue`. -/
theorem Connected.exists_spanning_isBipartite_adjMinEigenvalue_lt_of_not_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj], H.adjMinEigenvalue < G.adjMinEigenvalue := by
  obtain ⟨H, hHG, hbip, hspec⟩ := hG.exists_spanning_isBipartite_adjMinEigenvalue_le
  refine ⟨H, hHG, hbip, fun [DecidableRel H.Adj] ↦ ?_⟩
  obtain ⟨hle, heq⟩ := hspec
  refine hle.lt_of_ne ?_
  intro h_eq
  rw [heq.mp h_eq] at hbip
  exact hnb hbip

/-- Equivalence characterization of strict Cao–Hong drop on connected finite graphs: a connected
finite simple graph `G` admits a spanning bipartite subgraph `H ≤ G` with
`H.adjMinEigenvalue < G.adjMinEigenvalue` if and only if `G` is not bipartite. -/
theorem Connected.exists_spanning_isBipartite_adjMinEigenvalue_lt_iff_not_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
        ∀ [DecidableRel H.Adj], H.adjMinEigenvalue < G.adjMinEigenvalue) ↔
      ¬ G.IsBipartite := by
  refine ⟨?_, hG.exists_spanning_isBipartite_adjMinEigenvalue_lt_of_not_isBipartite⟩
  rintro ⟨H, hHG, _, hlt⟩ hbip
  classical
  exact not_lt_of_ge (hbip.adjMinEigenvalue_le_of_le hHG) hlt

end CaoHongTheorem

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-bipartite evaluation on `Fin 3`: the triangle `K₃ = completeGraph (Fin 3)` has
smallest adjacency eigenvalue `-1`. -/
theorem adjMinEigenvalue_completeGraph_fin_three :
    (completeGraph (Fin 3)).adjMinEigenvalue = -1 := by
  refine le_antisymm ?_ ?_
  · let v : Fin 3 → ℝ := ![1, -1, 0]
    have hv1 : v ⬝ᵥ v = 2 := by
      simp only [v, dotProduct, Fin.sum_univ_three]
      norm_num
    have hquad : v ⬝ᵥ ((completeGraph (Fin 3)).adjMatrix ℝ *ᵥ v) = -2 := by
      simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, adjMatrix_apply]
      norm_num
    have hray := (completeGraph (Fin 3)).adjMinEigenvalue_mul_dotProduct_le v
    rw [hv1, hquad] at hray
    linarith
  · refine (completeGraph (Fin 3)).le_adjMinEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have hdot : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have hquad : c ⬝ᵥ ((completeGraph (Fin 3)).adjMatrix ℝ *ᵥ c) =
        2 * (c 0 * c 1 + c 0 * c 2 + c 1 * c 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, adjMatrix_apply]
      norm_num
      ring
    rw [hdot, hquad]
    nlinarith [sq_nonneg (c 0 + c 1 + c 2)]

/-- Concrete bipartite evaluation on `Fin 2 ⊕ Fin 2`: the balanced complete bipartite graph
`K_{2,2}` has smallest adjacency eigenvalue `-2`. -/
theorem adjMinEigenvalue_completeBipartiteGraph_fin_two_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjMinEigenvalue = -2 := by
  rw [(IsBipartite.completeBipartiteGraph (Fin 2)
      (Fin 2)).adjMinEigenvalue_eq_neg_adjSpectralRadius,
    adjSpectralRadius_completeBipartiteGraph_fin_two_two]

/-- Sharpness witness showing connectedness is essential for the equality characterization in the
Cao–Hong theorem: on the disconnected `7`-vertex disjoint union `G = K₃ ⊕g K_{2,2}`, `G` is not
bipartite, `G.adjMinEigenvalue = -2`, every spanning bipartite subgraph `H ≤ G` satisfies
`G.adjMinEigenvalue ≤ H.adjMinEigenvalue` while `G ≠ H` and `IsEmpty (G ≃g H)`, and `G` admits a
spanning bipartite subgraph `H ≤ G` attaining equality `H.adjMinEigenvalue = G.adjMinEigenvalue`. -/
theorem exists_disconnected_caoHong_equality_not_bipartite :
    let G : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) :=
      completeGraph (Fin 3) ⊕g completeBipartiteGraph (Fin 2) (Fin 2)
    ¬ G.IsBipartite ∧
      ∀ [DecidableRel G.Adj],
        G.adjMinEigenvalue = -2 ∧
          (∀ (H : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))) [DecidableRel H.Adj],
            H ≤ G → H.IsBipartite →
              G.adjMinEigenvalue ≤ H.adjMinEigenvalue ∧ G ≠ H ∧ IsEmpty (G ≃g H)) ∧
          ∃ H : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)),
            H ≤ G ∧ H.IsBipartite ∧
              ∀ [DecidableRel H.Adj],
                H.adjMinEigenvalue = G.adjMinEigenvalue ∧ G ≠ H ∧ IsEmpty (G ≃g H) := by
  classical
  intro G
  have hnot_bip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    let c3 : (completeGraph (Fin 3)).Coloring (Fin 2) := c.comp Embedding.sumInl.toHom
    have h01 : c3 0 ≠ c3 1 := c3.valid (by decide)
    have h02 : c3 0 ≠ c3 2 := c3.valid (by decide)
    have h12 : c3 1 ≠ c3 2 := c3.valid (by decide)
    omega
  refine ⟨hnot_bip, fun [DecidableRel G.Adj] ↦ ?_⟩
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  have hG_min : G.adjMinEigenvalue = -2 := by
    rw [adjMinEigenvalue_sum, adjMinEigenvalue_completeGraph_fin_three,
      adjMinEigenvalue_completeBipartiteGraph_fin_two_two]
    norm_num
  have hG_rho : G.adjSpectralRadius = 2 := by
    rw [adjSpectralRadius_sum, adjSpectralRadius_completeGraph_fin_three,
      adjSpectralRadius_completeBipartiteGraph_fin_two_two]
    norm_num
  have huniv : ∀ (H : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))) [DecidableRel H.Adj],
      H ≤ G → H.IsBipartite →
        G.adjMinEigenvalue ≤ H.adjMinEigenvalue ∧ G ≠ H ∧ IsEmpty (G ≃g H) := by
    intro H _ hHG hHbip
    refine ⟨?_, fun hEq ↦ hnot_bip (hEq ▸ hHbip), ⟨fun e ↦ ?_⟩⟩
    · rw [hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius, hG_min]
      have hrho : H.adjSpectralRadius ≤ 2 := hG_rho ▸ adjSpectralRadius_mono hHG
      linarith
    · exact hnot_bip (hHbip.elim fun c ↦ ⟨c.comp e.toHom⟩)
  refine ⟨hG_min, huniv, ?_⟩
  obtain ⟨H, hHG, hHbip, hHle⟩ := G.exists_spanning_isBipartite_adjMinEigenvalue_le
  refine ⟨H, hHG, hHbip, fun [DecidableRel H.Adj] ↦ ?_⟩
  obtain ⟨hge, hne, hiso⟩ := huniv H hHG hHbip
  exact ⟨le_antisymm hHle hge, hne, hiso⟩

end Witnesses

end SimpleGraph
