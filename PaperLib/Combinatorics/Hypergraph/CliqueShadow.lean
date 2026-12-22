module

public import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep
public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Clique-Shadow Multigraphs, Co-Occurrence Matrices, and Independent-Set Centrality

Develops the clique-shadow multigraph `∂* H` (`Hypergraph.cliqueShadow`) and co-occurrence matrix
`Hypergraph.cooccurrenceMatrix` of a hypergraph `H`, Cooper–Dutle and Perron–Frobenius principal
eigenpairs, spectral rankings and umbral indices (`Hypergraph.spectralRank`,
`Hypergraph.spectralRankSet`, `Hypergraph.IsOpaque`, `Hypergraph.umbralIndex`,
`Hypergraph.AreCoUmbralMates`), Cioabă's independent-set eigenvector bounds for connected graphs
and uniform hypergraphs (including the exact hyperedge-hitting equality characterization), and the
strict `< 1 / 2` Chebyshev centrality distance bound.

## Main declarations

- **Clique-shadow multigraph & co-occurrence matrix**: `Hypergraph.cliqueShadow`,
  `Hypergraph.loopless_cliqueShadow`, `Hypergraph.cliqueShadow_adj_iff`,
  `Hypergraph.cooccurrenceMatrix`, `Hypergraph.cooccurrenceMatrix_isSymm`,
  `Hypergraph.cooccurrenceMatrix_isHermitian`, `Hypergraph.cooccurrenceMatrix_nonneg`,
  `Hypergraph.cooccurrenceMatrix_pos_iff`, `Hypergraph.cooccurrenceMatrix_mulVec_apply`,
  `Hypergraph.dotProduct_mulVec_cooccurrenceMatrix`,
  `Hypergraph.isIrreducible_cooccurrenceMatrix`.
- **Principal eigenpairs & symmetries**: `Hypergraph.principalEigenvec`,
  `Hypergraph.shadowPrincipalVec`, `Hypergraph.shadowSpectralRadius`,
  `Hypergraph.existsUnique_principalEigenvec_of_isConnected`,
  `Hypergraph.isGreatest_eval_adjTensor_of_isConnected`,
  `Hypergraph.principalEigenvec_comp_perm`, `Hypergraph.shadowPrincipalVec_comp_perm`.
- **Spectral rankings & umbral index**: `Hypergraph.spectralRank`,
  `Hypergraph.spectralRankSet`, `Hypergraph.SameSpectralRanking`,
  `Hypergraph.sameSpectralRanking_iff_le_iff_le`, `Hypergraph.IsOpaque`,
  `Hypergraph.umbralIndex`, `Hypergraph.umbralIndex_eq_zero_iff`,
  `Hypergraph.umbralIndex_eq_one_iff`, `Hypergraph.umbralIndex_eq_iff`,
  `Hypergraph.AreCoUmbralMates`.
- **Cioabă & Chebyshev centrality bounds**: `Matrix.sum_sq_perronVec_le_half`,
  `Matrix.sum_sq_perronVec_eq_half_iff`, `SimpleGraph.sum_sq_perronVec_le_half`,
  `SimpleGraph.sum_sq_perronVec_eq_half_iff`,
  `Hypergraph.sum_pow_principalEigenvec_le_inv`,
  `Hypergraph.sum_pow_principalEigenvec_eq_inv_iff`,
  `Hypergraph.sum_pow_principalEigenvec_eq_inv_of_isPartite`,
  `Hypergraph.chebyshevCentralityDist`, `Hypergraph.chebyshevCentralityDist_lt_half`,
  `Hypergraph.chebyshevCentralityDist_le_half`.
- **Separation witnesses**: `Hypergraph.finFourThreeStar`,
  `Hypergraph.finFourThreeStar_attains_bound_and_not_isPartite`.

## References

* Gregory J. Clark, Felipe Thomaz, Andrew Stephen, *On the Effect of Data Dimensionality on
  Eigenvector Centrality*, arXiv:2201.12034 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

namespace Hypergraph

/-! ### Section 1: Clique-shadow multigraph and co-occurrence matrix -/

section CliqueShadowDefs

variable {V : Type*}

/-- The *clique-shadow* multigraph `∂* H` on `V(H)` whose edges between distinct vertices `u ≠ v`
are indexed by `(s(u, v), k)` for `0 ≤ k < #{e ∈ E(H) | u ∈ e ∧ v ∈ e}`. -/
def cliqueShadow (H : Hypergraph V) : Graph V (Sym2 V × ℕ) where
  vertexSet := V(H)
  IsLink ep u v :=
    u ≠ v ∧ ep.1 = s(u, v) ∧ (ep.2 : ℕ∞) < {e ∈ E(H) | u ∈ e ∧ v ∈ e}.encard
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.trans Sym2.eq_swap, by
    simpa only [and_comm] using h.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink ep u v x y huv hxy := by
    have hsym : s(u, v) = s(x, y) := huv.2.1.symm.trans hxy.2.1
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink ep u v h := by
    obtain ⟨e, he, hu, -⟩ := Set.encard_pos.mp (pos_of_gt h.2.2)
    exact H.mem_vertexSet_of_mem_edgeSet he hu

lemma cliqueShadow_def (H : Hypergraph V) :
    H.cliqueShadow =
      { vertexSet := V(H)
        IsLink := fun ep u v ↦
          u ≠ v ∧ ep.1 = s(u, v) ∧ (ep.2 : ℕ∞) < {e ∈ E(H) | u ∈ e ∧ v ∈ e}.encard
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.trans Sym2.eq_swap, by
          simpa only [and_comm] using h.2.2⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun ep u v x y huv hxy ↦ by
          have hsym : s(u, v) = s(x, y) := huv.2.1.symm.trans hxy.2.1
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        left_mem_of_isLink := fun ep u v h ↦ by
          obtain ⟨e, he, hu, -⟩ := Set.encard_pos.mp (pos_of_gt h.2.2)
          exact H.mem_vertexSet_of_mem_edgeSet he hu } := rfl

@[simp] theorem cliqueShadow_vertexSet (H : Hypergraph V) :
    H.cliqueShadow.vertexSet = V(H) := rfl

@[simp, grind =] theorem cliqueShadow_isLink (H : Hypergraph V) (ep : Sym2 V × ℕ) (u v : V) :
    H.cliqueShadow.IsLink ep u v ↔
      u ≠ v ∧ ep.1 = s(u, v) ∧ (ep.2 : ℕ∞) < {e ∈ E(H) | u ∈ e ∧ v ∈ e}.encard := Iff.rfl

/-- The clique-shadow `∂* H` has no loops. -/
instance loopless_cliqueShadow (H : Hypergraph V) : H.cliqueShadow.Loopless where
  not_isLoopAt e x h := (cliqueShadow_isLink H e x x |>.mp h).1 rfl

/-- Two vertices are adjacent in `∂* H` iff they are distinct and share a hyperedge of `H`. -/
theorem cliqueShadow_adj_iff (H : Hypergraph V) (u v : V) :
    H.cliqueShadow.Adj u v ↔ u ≠ v ∧ ∃ e ∈ E(H), u ∈ e ∧ v ∈ e := by
  simp only [Graph.Adj, cliqueShadow_isLink]
  constructor
  · rintro ⟨⟨p, k⟩, huv, -, hk⟩
    obtain ⟨e, he⟩ := Set.encard_pos.mp (pos_of_gt hk)
    exact ⟨huv, e, he⟩
  · rintro ⟨huv, e, he⟩
    have hpos : (0 : ℕ∞) < {e ∈ E(H) | u ∈ e ∧ v ∈ e}.encard :=
      Set.encard_pos.mpr ⟨e, he⟩
    exact ⟨(s(u, v), 0), huv, rfl, by simpa using hpos⟩

/-- The *co-occurrence matrix* of `H`: `0` on the diagonal and `#{e ∈ E(H) | u ∈ e ∧ v ∈ e}`
off the diagonal. -/
noncomputable def cooccurrenceMatrix (H : Hypergraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    if u = v then 0 else ({e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard : ℝ)

lemma cooccurrenceMatrix_def (H : Hypergraph V) :
    H.cooccurrenceMatrix = by
      classical
      exact Matrix.of fun u v ↦
        if u = v then 0 else ({e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard : ℝ) := rfl

@[simp] theorem cooccurrenceMatrix_apply_self (H : Hypergraph V) (u : V) :
    H.cooccurrenceMatrix u u = 0 := by
  classical simp [cooccurrenceMatrix_def]

theorem cooccurrenceMatrix_apply_of_ne (H : Hypergraph V)
    {u v : V} (huv : u ≠ v) :
    H.cooccurrenceMatrix u v = ({e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard : ℝ) := by
  classical
  rw [cooccurrenceMatrix_def, Matrix.of_apply, ite_eq_right (fun h ↦ (huv h).elim)]

theorem cooccurrenceMatrix_apply_eq_ncard [DecidableEq V] (H : Hypergraph V)
    (u v : V) :
    H.cooccurrenceMatrix u v =
      if u = v then 0 else ({e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard : ℝ) := by
  classical
  rw [cooccurrenceMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

private lemma ncard_pair_mem_eq_card_filter [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (u v : V) :
    {e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard =
      (H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e).card := by
  have hfin : {e ∈ E(H) | u ∈ e ∧ v ∈ e}.Finite :=
    (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun e _ ↦ (Set.toFinite e).toFinset)
    (fun e he ↦ by
      obtain ⟨heE, hu, hv⟩ := (Set.Finite.mem_toFinset hfin).mp he
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by simpa using heE),
        by simpa using hu, by simpa using hv⟩)
    (fun e₁ _ e₂ _ h ↦ by
      have h' := congrArg (fun s : Finset V ↦ (s : Set V)) h
      simpa using h')
    (fun e he ↦ by
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      exact ⟨(e : Set V), (Set.Finite.mem_toFinset hfin).mpr ⟨he.1, he.2.1, he.2.2⟩, by simp⟩)

theorem cooccurrenceMatrix_apply_of_ne_card [Fintype V] [DecidableEq V] (H : Hypergraph V)
    {u v : V} (huv : u ≠ v) :
    H.cooccurrenceMatrix u v = ((H.edgeFinset.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) := by
  rw [H.cooccurrenceMatrix_apply_of_ne huv, H.ncard_pair_mem_eq_card_filter]

/-- The co-occurrence matrix of any hypergraph is symmetric. -/
theorem cooccurrenceMatrix_isSymm (H : Hypergraph V) :
    H.cooccurrenceMatrix.IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, cooccurrenceMatrix_def, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, ↓reduceIte, hvu]
    congr 2; ext e; simp [and_comm]

/-- The co-occurrence matrix of any hypergraph is Hermitian. -/
theorem cooccurrenceMatrix_isHermitian (H : Hypergraph V) :
    H.cooccurrenceMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr H.cooccurrenceMatrix_isSymm

/-- Every entry of `H.cooccurrenceMatrix` is nonnegative. -/
theorem cooccurrenceMatrix_nonneg (H : Hypergraph V) (u v : V) :
    0 ≤ H.cooccurrenceMatrix u v := by
  classical
  rw [cooccurrenceMatrix_def, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- Entry `(u, v)` of `H.cooccurrenceMatrix` is positive iff `u` and `v` are adjacent in `∂* H`. -/
theorem cooccurrenceMatrix_pos_iff [Finite V] (H : Hypergraph V) (u v : V) :
    0 < H.cooccurrenceMatrix u v ↔ H.cliqueShadow.Adj u v := by
  let := Fintype.ofFinite V
  classical
  rw [cooccurrenceMatrix_def, Matrix.of_apply, H.cliqueShadow_adj_iff]
  split_ifs with huv
  · subst huv; simp
  · rw [Nat.cast_pos, H.ncard_pair_mem_eq_card_filter, Finset.card_pos]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨huv, e, mem_edgeFinset.mp (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩, fun ⟨_, e, heE, hu, hv⟩ ↦ ?_⟩
    exact ⟨(Set.toFinite e).toFinset,
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by simpa using heE),
        by simpa using hu, by simpa using hv⟩⟩

/-- Combinatorial action of `H.cooccurrenceMatrix` on `x : V → ℝ`:
`(H.cooccurrenceMatrix *ᵥ x) u = ∑ e ∈ H.incEdgeFinset u, ∑ v ∈ e.erase u, x v`. -/
theorem cooccurrenceMatrix_mulVec_apply [Fintype V] (H : Hypergraph V) (x : V → ℝ) (u : V) :
    (H.cooccurrenceMatrix *ᵥ x) u =
      ∑ e ∈ H.incEdgeFinset u, ∑ v ∈ (by classical exact e.erase u), x v := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  have hrow : ∀ v : V, H.cooccurrenceMatrix u v * x v =
      ∑ e ∈ H.incEdgeFinset u, if v ∈ e.erase u then x v else 0 := fun v ↦ by
    by_cases huv : u = v
    · subst huv
      simp
    · rw [H.cooccurrenceMatrix_apply_of_ne_card huv, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      refine congrArg (· * x v) (congrArg Nat.cast ?_)
      congr 1
      ext e
      simp only [Finset.mem_filter, mem_incEdgeFinset, Finset.mem_erase, mem_edgeFinset]
      tauto
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_ite_mem, Finset.univ_inter]

/-- Quadratic form of `H.cooccurrenceMatrix`:
`x ⬝ᵥ (H.cooccurrenceMatrix *ᵥ x) = ∑ e ∈ H.edgeFinset, ((∑ v ∈ e, x v) ^ 2 - ∑ v ∈ e, x v ^ 2)`. -/
theorem dotProduct_mulVec_cooccurrenceMatrix [Fintype V] (H : Hypergraph V) (x : V → ℝ) :
    x ⬝ᵥ (H.cooccurrenceMatrix *ᵥ x) =
      ∑ e ∈ H.edgeFinset, ((∑ v ∈ e, x v) ^ 2 - ∑ v ∈ e, x v ^ 2) := by
  classical
  have hedge : ∀ e : Finset V, (∑ u ∈ e, x u * ∑ v ∈ e.erase u, x v) =
      (∑ v ∈ e, x v) ^ 2 - ∑ v ∈ e, x v ^ 2 := fun e ↦ by
    have hsplit : (∑ u ∈ e, x u * ∑ v ∈ e, x v) =
        (∑ u ∈ e, x u * x u) + ∑ u ∈ e, x u * ∑ v ∈ e.erase u, x v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.add_sum_erase e x hu, mul_add]
    have hsq1 : (∑ u ∈ e, x u * ∑ v ∈ e, x v) = (∑ v ∈ e, x v) ^ 2 := by
      rw [← Finset.sum_mul, sq]
    have hsq2 : (∑ u ∈ e, x u * x u) = ∑ v ∈ e, x v ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ (sq (x v)).symm
    linarith
  have hswap : (∑ u : V, x u * (H.cooccurrenceMatrix *ᵥ x) u) =
      ∑ e ∈ H.edgeFinset, ∑ u ∈ e, x u * ∑ v ∈ e.erase u, x v := by
    have hmul : ∀ u : V, x u * (H.cooccurrenceMatrix *ᵥ x) u =
        ∑ e ∈ H.incEdgeFinset u, x u * ∑ v ∈ (by classical exact e.erase u), x v := fun u ↦ by
      rw [H.cooccurrenceMatrix_mulVec_apply, Finset.mul_sum]
    have hfil : ∀ u : V,
        (∑ e ∈ H.incEdgeFinset u, x u * ∑ v ∈ (by classical exact e.erase u), x v) =
          ∑ e ∈ H.edgeFinset, if u ∈ e then x u * ∑ v ∈ e.erase u, x v else 0 := fun u ↦ by
      rw [incEdgeFinset_def, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun u _ ↦ (hmul u).trans (hfil u), Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  change (∑ u : V, x u * (H.cooccurrenceMatrix *ᵥ x) u) = _
  rw [hswap]
  exact Finset.sum_congr rfl fun e _ ↦ hedge e

private lemma hasAccess_cooccurrenceMatrix_of_walk [Fintype V] [DecidableEq V] {H : Hypergraph V}
    {u v : V} (w : H.Walk u v) (hw : 1 ≤ w.length) :
    Matrix.HasAccess H.cooccurrenceMatrix u v := by
  classical
  induction w with
  | nil _ => simp at hw
  | @cons a b c e he ha hb hne p ih =>
    have hab : Matrix.HasAccess H.cooccurrenceMatrix a b :=
      Matrix.hasAccess_of_pos ((H.cooccurrenceMatrix_pos_iff a b).mpr
        ((H.cliqueShadow_adj_iff a b).mpr ⟨hne, e, he, ha, hb⟩))
    rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
    · cases p with
      | nil _ => exact hab
      | cons _ _ _ _ _ _ => simp at hp0
    · exact hab.trans H.cooccurrenceMatrix_nonneg (ih hppos)

/-- For a connected hypergraph `H` on a nontrivial finite vertex type `V` with `V(H) = Set.univ`,
the co-occurrence matrix `H.cooccurrenceMatrix` is irreducible. -/
theorem isIrreducible_cooccurrenceMatrix [Finite V] [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) : H.cooccurrenceMatrix.IsIrreducible := by
  let := Fintype.ofFinite V
  classical
  rw [Matrix.isIrreducible_iff_forall_hasAccess H.cooccurrenceMatrix_nonneg]
  intro u v
  by_cases huv : u = v
  · subst huv
    obtain ⟨z, hzu⟩ := exists_ne u
    obtain ⟨wu⟩ := (H.isConnected_iff_exists_walk.mp hConn).2
      (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ z)
    obtain ⟨wv⟩ := (H.isConnected_iff_exists_walk.mp hConn).2
      (hV ▸ Set.mem_univ z) (hV ▸ Set.mem_univ u)
    have hwu : 1 ≤ wu.length := by
      cases wu with
      | nil _ => exact (hzu rfl).elim
      | cons _ _ _ _ _ p => simp
    have hwv : 1 ≤ wv.length := by
      cases wv with
      | nil _ => exact (hzu.symm rfl).elim
      | cons _ _ _ _ _ p => simp
    exact (hasAccess_cooccurrenceMatrix_of_walk wu hwu).trans
      H.cooccurrenceMatrix_nonneg (hasAccess_cooccurrenceMatrix_of_walk wv hwv)
  · obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hConn).2
      (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v)
    have hw : 1 ≤ w.length := by
      cases w with
      | nil _ => exact (huv rfl).elim
      | cons _ _ _ _ _ p => simp
    exact hasAccess_cooccurrenceMatrix_of_walk w hw

end CliqueShadowDefs

/-! ### Section 2: Principal eigenpairs, Cooper–Dutle theorem, and symmetries -/

section PrincipalEigenpairs

variable {V : Type*}

/-- Weak irreducibility of `H.adjTensor k` for connected `k`-uniform hypergraphs (`2 ≤ k`). -/
theorem isWeaklyIrreducible_adjTensor [Finite V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) :
    (H.adjTensor k).IsWeaklyIrreducible := by
  let := Fintype.ofFinite V
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]
  exact (H.isConnected_iff_forall_cut_adjTensor_pos hk hV hU).mp hConn

section FintypePrincipal

variable [Fintype V]

/-- Canonical `ℓ_k`-unit principal eigenvector of `H.adjTensor k` for `2 ≤ k`
(and `0` otherwise). -/
noncomputable def principalEigenvec [Nonempty V] (k : ℕ) (H : Hypergraph V) : V → ℝ :=
  if hk : 2 ≤ k then Hypermatrix.principalEigenvector hk (H.adjTensor k) else 0

lemma principalEigenvec_def [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.principalEigenvec k =
      if hk : 2 ≤ k then Hypermatrix.principalEigenvector hk (H.adjTensor k) else 0 := rfl

@[simp] theorem principalEigenvec_of_two_le [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    (H : Hypergraph V) :
    H.principalEigenvec k = Hypermatrix.principalEigenvector hk (H.adjTensor k) :=
  dite_eq_left hk

/-- Canonical `ℓ_2`-unit principal Perron eigenvector of `H.cooccurrenceMatrix`. -/
noncomputable def shadowPrincipalVec (H : Hypergraph V) : V → ℝ :=
  Matrix.perronVec H.cooccurrenceMatrix

lemma shadowPrincipalVec_def (H : Hypergraph V) :
    H.shadowPrincipalVec = Matrix.perronVec H.cooccurrenceMatrix := rfl

/-- Principal eigenvalue (Perron root) of `H.cooccurrenceMatrix`. -/
noncomputable def shadowSpectralRadius (H : Hypergraph V) : ℝ :=
  Matrix.perronRoot H.cooccurrenceMatrix

lemma shadowSpectralRadius_def (H : Hypergraph V) :
    H.shadowSpectralRadius = Matrix.perronRoot H.cooccurrenceMatrix := rfl

/-- **Cooper–Dutle principal eigenpair theorem**: a connected `k`-uniform
hypergraph (`2 ≤ k`, `[Nontrivial V]`, `V(H) = Set.univ`) has a unique strictly positive `ℓ_k`-unit
eigenvector `H.principalEigenvec k` with eigenvalue `H.spectralRadius k > 0`. -/
theorem existsUnique_principalEigenvec_of_isConnected [Nontrivial V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) :
    ∃! y : V → ℝ, y ∈ Hypermatrix.unitSphereNonneg k V ∧ y ∈ Hypermatrix.posOrthant V ∧
      ∃ ρ : ℝ, (H.adjTensor k).IsEigenvector ρ y :=
  Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k)
    (H.isWeaklyIrreducible_adjTensor hk hV hU hConn)

/-- Variational characterization of `H.spectralRadius k`:
`H.spectralRadius k` is the maximum of `k * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v` on
`unitSphereNonneg k V`. -/
theorem isGreatest_eval_adjTensor_of_isConnected [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) :
    IsGreatest
      ((fun z : V → ℝ ↦ (k : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v) ''
        Hypermatrix.unitSphereNonneg k V)
      (H.spectralRadius k) := by
  have hEq : (fun z : V → ℝ ↦ (k : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v) =
      Hypermatrix.eval (H.adjTensor k) :=
    funext fun z ↦ (H.eval_adjTensor (by omega) hU z).symm
  rw [hEq, spectralRadius_def]
  exact Hypermatrix.isGreatest_eval_unitSphereNonneg hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k)

theorem principalEigenvec_mem_unitSphereNonneg [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    (H : Hypergraph V) : H.principalEigenvec k ∈ Hypermatrix.unitSphereNonneg k V := by
  rw [principalEigenvec_of_two_le hk]
  exact Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (H.adjTensor k)

theorem principalEigenvec_pos [Nonempty V] {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) (v : V) :
    0 < H.principalEigenvec k v := by
  rw [principalEigenvec_of_two_le hk]
  exact Hypermatrix.principalEigenvector_mem_posOrthant hk (H.isNonneg_adjTensor k)
    (H.isWeaklyIrreducible_adjTensor hk hV hU hConn) v

theorem spectralRadius_pos_of_isConnected [Nontrivial V] {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) :
    0 < H.spectralRadius k :=
  Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k)
    (H.isWeaklyIrreducible_adjTensor hk hV hU hConn)

theorem isEigenvector_principalEigenvec [Nonempty V] {k : ℕ} (hk : 2 ≤ k) (H : Hypergraph V) :
    (H.adjTensor k).IsEigenvector (H.spectralRadius k) (H.principalEigenvec k) := by
  rw [principalEigenvec_of_two_le hk, spectralRadius_def]
  exact Hypermatrix.isEigenvector_principalEigenvector hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k)

theorem spectralRadius_mul_principalEigenvec_pow [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (i : V) :
    H.spectralRadius k * H.principalEigenvec k i ^ (k - 1) =
      ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ (by classical exact e.erase i), H.principalEigenvec k v := by
  have hi := congrFun (H.isEigenvector_principalEigenvec hk).2 i
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hi
  rw [← hi, H.contract_adjTensor_apply (by omega) hU]

theorem spectralRadius_eq_mul_sum_prod_principalEigenvec [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) :
    H.spectralRadius k =
      (k : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, H.principalEigenvec k v := by
  rw [spectralRadius_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk
    (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k),
    H.eval_adjTensor (by omega) hU, principalEigenvec_of_two_le hk]

theorem eq_principalEigenvec_of_isEigenvector [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected)
    {μ : ℝ} {z : V → ℝ} (hz_sph : z ∈ Hypermatrix.unitSphereNonneg k V)
    (hz_pos : z ∈ Hypermatrix.posOrthant V) (hz : (H.adjTensor k).IsEigenvector μ z) :
    z = H.principalEigenvec k := by
  rw [principalEigenvec_of_two_le hk]
  exact Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hk
    (H.isNonneg_adjTensor k) (H.isWeaklyIrreducible_adjTensor hk hV hU hConn)
    hz_sph (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (H.adjTensor k))
    hz_pos (Hypermatrix.principalEigenvector_mem_posOrthant hk (H.isNonneg_adjTensor k)
      (H.isWeaklyIrreducible_adjTensor hk hV hU hConn))
    hz (Hypermatrix.isEigenvector_principalEigenvector hk
      (H.isSymmetric_adjTensor k) (H.isNonneg_adjTensor k))

/-- Automorphism invariance of `H.principalEigenvec k`: any permutation of `V` preserving `E(H)`
fixes `H.principalEigenvec k`. -/
theorem principalEigenvec_comp_perm [Nonempty V] {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected)
    (σ : Equiv.Perm V) (hσ : ∀ e : Set V, σ '' e ∈ E(H) ↔ e ∈ E(H)) (v : V) :
    H.principalEigenvec k (σ v) = H.principalEigenvec k v := by
  let y : V → ℝ := H.principalEigenvec k
  let z : V → ℝ := fun u ↦ y (σ u)
  have hy_sph := H.principalEigenvec_mem_unitSphereNonneg hk
  have hz_sph : z ∈ Hypermatrix.unitSphereNonneg k V :=
    ⟨fun u ↦ hy_sph.1 (σ u),
      (Fintype.sum_equiv σ (fun u ↦ y (σ u) ^ k) (fun u ↦ y u ^ k)
        fun _ ↦ rfl).trans hy_sph.2⟩
  have hz_pos : z ∈ Hypermatrix.posOrthant V :=
    fun u ↦ H.principalEigenvec_pos hk hV hU hConn (σ u)
  have hadj : ∀ m : Fin k → V, H.adjTensor k (σ ∘ m) = H.adjTensor k m := fun m ↦ by
    classical
    simp only [adjTensor_apply, Set.range_comp, hσ]
  have hz_eig : (H.adjTensor k).IsEigenvector (H.spectralRadius k) z := by
    refine ⟨fun hz0 ↦ (H.isEigenvector_principalEigenvec hk).1
      (funext fun u ↦ by simpa [z] using congrFun hz0 (σ.symm u)), funext fun u ↦ ?_⟩
    have hcon := congrFun (H.isEigenvector_principalEigenvec hk).2 (σ u)
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcon ⊢
    cases k with
    | zero => omega
    | succ m =>
      simp only [Hypermatrix.contract_apply_succ] at hcon ⊢
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ)
        (fun t ↦ H.adjTensor (m + 1) (Fin.cons u t) * ∏ j : Fin m, z (t j))
        (fun t ↦ H.adjTensor (m + 1) (Fin.cons (σ u) t) * ∏ j : Fin m, y (t j))
        fun t ↦ ?_).trans hcon
      have hcons : Fin.cons (σ u) ((Equiv.piCongrRight fun _ ↦ σ) t) =
          σ ∘ Fin.cons u t := by
        ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      rw [hcons, hadj]
      rfl
  exact congrFun (H.eq_principalEigenvec_of_isEigenvector hk hV hU hConn hz_sph hz_pos hz_eig) v

theorem shadowPrincipalVec_pos [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (v : V) :
    0 < H.shadowPrincipalVec v :=
  Matrix.perronVec_pos (H.isIrreducible_cooccurrenceMatrix hV hConn) v

theorem shadowPrincipalVec_dotProduct_self [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    H.shadowPrincipalVec ⬝ᵥ H.shadowPrincipalVec = 1 :=
  Matrix.perronVec_dotProduct_self (H.isIrreducible_cooccurrenceMatrix hV hConn)

theorem cooccurrenceMatrix_mulVec_shadowPrincipalVec [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    H.cooccurrenceMatrix *ᵥ H.shadowPrincipalVec =
      H.shadowSpectralRadius • H.shadowPrincipalVec :=
  Matrix.mulVec_perronVec (H.isIrreducible_cooccurrenceMatrix hV hConn)

theorem shadowSpectralRadius_pos [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    0 < H.shadowSpectralRadius := by
  have hirr := H.isIrreducible_cooccurrenceMatrix hV hConn
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨v₁, hv₁⟩ := hirr.exists_pos v₀
  have hx := H.shadowPrincipalVec_pos hV hConn
  have heq := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec hV hConn) v₀
  change (∑ j : V, H.cooccurrenceMatrix v₀ j * H.shadowPrincipalVec j) =
    H.shadowSpectralRadius * H.shadowPrincipalVec v₀ at heq
  have hsum_pos : 0 < ∑ j : V, H.cooccurrenceMatrix v₀ j * H.shadowPrincipalVec j :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (H.cooccurrenceMatrix_nonneg v₀ j) (hx j).le)
      ⟨v₁, Finset.mem_univ v₁, mul_pos hv₁ (hx v₁)⟩
  rw [heq] at hsum_pos
  exact pos_of_mul_pos_left hsum_pos (hx v₀).le

theorem eq_shadowPrincipalVec_of_mulVec_eq [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) {μ : ℝ} {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_norm : x ⬝ᵥ x = 1)
    (hx_eig : H.cooccurrenceMatrix *ᵥ x = μ • x) :
    x = H.shadowPrincipalVec :=
  Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm
    (H.isIrreducible_cooccurrenceMatrix hV hConn) hx_nn hx_norm hx_eig

/-- Automorphism invariance of `H.shadowPrincipalVec`: any permutation of `V` preserving
`H.cooccurrenceMatrix` fixes `H.shadowPrincipalVec`. -/
theorem shadowPrincipalVec_comp_perm [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (σ : Equiv.Perm V)
    (hσ : ∀ u v : V, H.cooccurrenceMatrix (σ u) (σ v) = H.cooccurrenceMatrix u v) (v : V) :
    H.shadowPrincipalVec (σ v) = H.shadowPrincipalVec v := by
  let x : V → ℝ := H.shadowPrincipalVec
  let z : V → ℝ := fun u ↦ x (σ u)
  have hz_nn : ∀ u, 0 ≤ z u := fun u ↦ (H.shadowPrincipalVec_pos hV hConn (σ u)).le
  have hz_norm : z ⬝ᵥ z = 1 :=
    (Fintype.sum_equiv σ (fun u ↦ x (σ u) * x (σ u)) (fun u ↦ x u * x u)
      fun _ ↦ rfl).trans (H.shadowPrincipalVec_dotProduct_self hV hConn)
  have hz_eig : H.cooccurrenceMatrix *ᵥ z = H.shadowSpectralRadius • z := by
    funext u
    have hmul := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec hV hConn) (σ u)
    change (∑ w : V, H.cooccurrenceMatrix (σ u) w * x w) =
      H.shadowSpectralRadius * z u at hmul
    change (∑ w : V, H.cooccurrenceMatrix u w * z w) = H.shadowSpectralRadius * z u
    refine (Fintype.sum_equiv σ
      (fun w ↦ H.cooccurrenceMatrix u w * z w)
      (fun w ↦ H.cooccurrenceMatrix (σ u) w * x w)
      fun w ↦ ?_).trans hmul
    rw [hσ u w]
  exact congrFun (H.eq_shadowPrincipalVec_of_mulVec_eq hV hConn hz_nn hz_norm hz_eig) v

end FintypePrincipal

end PrincipalEigenpairs

/-! ### Section 3: Spectral rankings, opacity, umbral index, and co-umbral mates -/

section SpectralRanking

section RankAndUmbral

variable {V : Type*} [Fintype V]

/-- The 1-based *spectral rank* of vertex `u` under centrality vector `w : V → ℝ`:
one plus the number of distinct values in `Finset.univ.image w` strictly exceeding `w u`. -/
noncomputable def spectralRank (w : V → ℝ) (u : V) : ℕ := by
  classical
  exact ((Finset.univ.image w).filter fun c ↦ w u < c).card + 1

lemma spectralRank_def (w : V → ℝ) (u : V) :
    spectralRank w u = by
      classical
      exact ((Finset.univ.image w).filter fun c ↦ w u < c).card + 1 := rfl

theorem one_le_spectralRank (w : V → ℝ) (u : V) : 1 ≤ spectralRank w u := by
  classical rw [spectralRank_def]; omega

/-- The set of vertices of 1-based spectral rank `r` under centrality vector `w : V → ℝ`. -/
noncomputable def spectralRankSet (w : V → ℝ) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ spectralRank w u = r

lemma spectralRankSet_def (w : V → ℝ) (r : ℕ) :
    spectralRankSet w r = by
      classical
      exact Finset.univ.filter fun u ↦ spectralRank w u = r := rfl

@[simp] theorem spectralRankSet_zero (w : V → ℝ) : spectralRankSet w 0 = ∅ := by
  classical
  ext u
  simp only [spectralRankSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  have := one_le_spectralRank w u
  omega

@[simp] theorem mem_spectralRankSet_iff (w : V → ℝ) (r : ℕ) (u : V) :
    u ∈ spectralRankSet w r ↔ spectralRank w u = r := by
  classical simp [spectralRankSet_def]

theorem spectralRank_eq_one_iff (w : V → ℝ) (u : V) :
    spectralRank w u = 1 ↔ ∀ v : V, w v ≤ w u := by
  classical
  rw [spectralRank_def]
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem mem_spectralRankSet_one_iff (w : V → ℝ) (u : V) :
    u ∈ spectralRankSet w 1 ↔ ∀ v : V, w v ≤ w u := by
  rw [mem_spectralRankSet_iff, spectralRank_eq_one_iff]

theorem spectralRank_eq_iff (w : V → ℝ) (u v : V) :
    spectralRank w u = spectralRank w v ↔ w u = w v := by
  classical
  simp only [spectralRank_def, Nat.add_right_cancel_iff]
  refine ⟨fun hcard ↦ ?_, fun h ↦ by rw [h]⟩
  rcases lt_trichotomy (w u) (w v) with huv | huv | hvu
  · have hss : ((Finset.univ.image w).filter fun c ↦ w v < c) ⊂
        ((Finset.univ.image w).filter fun c ↦ w u < c) := by
      rw [Finset.ssubset_iff_of_subset (fun c hc ↦ by
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, huv.trans hc.2⟩)]
      exact ⟨w v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ v), huv⟩,
        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    exact absurd (Finset.card_lt_card hss) (by omega)
  · exact huv
  · have hss : ((Finset.univ.image w).filter fun c ↦ w u < c) ⊂
        ((Finset.univ.image w).filter fun c ↦ w v < c) := by
      rw [Finset.ssubset_iff_of_subset (fun c hc ↦ by
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, hvu.trans hc.2⟩)]
      exact ⟨w u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ u), hvu⟩,
        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    exact absurd (Finset.card_lt_card hss) (by omega)

theorem spectralRank_lt_iff (w : V → ℝ) (u v : V) :
    spectralRank w u < spectralRank w v ↔ w v < w u := by
  classical
  simp only [spectralRank_def, Nat.add_lt_add_iff_right]
  refine ⟨fun hcard ↦ ?_, fun hvu ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hsub : ((Finset.univ.image w).filter fun c ↦ w v < c) ⊆
        ((Finset.univ.image w).filter fun c ↦ w u < c) := fun c hc ↦ by
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_of_le_of_lt hle hc.2⟩
    exact absurd (Finset.card_le_card hsub) (by omega)
  · have hss : ((Finset.univ.image w).filter fun c ↦ w u < c) ⊂
        ((Finset.univ.image w).filter fun c ↦ w v < c) := by
      rw [Finset.ssubset_iff_of_subset (fun c hc ↦ by
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, hvu.trans hc.2⟩)]
      exact ⟨w u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ u), hvu⟩,
        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    exact Finset.card_lt_card hss

theorem spectralRank_le_iff (w : V → ℝ) (u v : V) :
    spectralRank w u ≤ spectralRank w v ↔ w v ≤ w u := by
  rw [← not_lt, spectralRank_lt_iff, not_lt]

/-- Two centrality vectors `w₁, w₂ : V → ℝ` induce the *same spectral ranking* if they have
identical rank-`r` vertex sets for every `r : ℕ`. -/
def SameSpectralRanking (w₁ w₂ : V → ℝ) : Prop :=
  ∀ r : ℕ, spectralRankSet w₁ r = spectralRankSet w₂ r

lemma sameSpectralRanking_def (w₁ w₂ : V → ℝ) :
    SameSpectralRanking w₁ w₂ ↔ ∀ r : ℕ, spectralRankSet w₁ r = spectralRankSet w₂ r := Iff.rfl

theorem sameSpectralRanking_iff_le_iff_le (w₁ w₂ : V → ℝ) :
    SameSpectralRanking w₁ w₂ ↔ ∀ u v : V, w₁ u ≤ w₁ v ↔ w₂ u ≤ w₂ v := by
  constructor
  · intro h u v
    have hu : spectralRank w₁ u = spectralRank w₂ u := by
      have hmem : u ∈ spectralRankSet w₁ (spectralRank w₁ u) :=
        (mem_spectralRankSet_iff _ _ _).mpr rfl
      rw [h (spectralRank w₁ u), mem_spectralRankSet_iff] at hmem
      exact hmem.symm
    have hv : spectralRank w₁ v = spectralRank w₂ v := by
      have hmem : v ∈ spectralRankSet w₁ (spectralRank w₁ v) :=
        (mem_spectralRankSet_iff _ _ _).mpr rfl
      rw [h (spectralRank w₁ v), mem_spectralRankSet_iff] at hmem
      exact hmem.symm
    rw [← spectralRank_le_iff w₁ v u, ← spectralRank_le_iff w₂ v u, hu, hv]
  · intro h r
    ext u
    simp only [mem_spectralRankSet_iff]
    suffices hrank : ∀ x : V, spectralRank w₁ x = spectralRank w₂ x by rw [hrank u]
    intro x
    classical
    simp only [spectralRank_def, Nat.add_right_cancel_iff]
    refine Finset.card_bij
      (fun c hc ↦
        w₂ (Finset.mem_image.mp (Finset.mem_filter.mp hc).1).choose)
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun d hd ↦ ?_)
    · have hc_img := (Finset.mem_filter.mp hc).1
      set z := (Finset.mem_image.mp hc_img).choose
      have hz_eq : w₁ z = c := (Finset.mem_image.mp hc_img).choose_spec.2
      have hlt1 : w₁ x < w₁ z := hz_eq.symm ▸ (Finset.mem_filter.mp hc).2
      have hlt2 : w₂ x < w₂ z := by
        rw [← not_le] at hlt1 ⊢
        exact fun hle ↦ hlt1 ((h z x).mpr hle)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w₂ (Finset.mem_univ z), hlt2⟩
    · have hc₁_img := (Finset.mem_filter.mp hc₁).1
      have hc₂_img := (Finset.mem_filter.mp hc₂).1
      set z₁ := (Finset.mem_image.mp hc₁_img).choose
      set z₂ := (Finset.mem_image.mp hc₂_img).choose
      have hz₁_eq : w₁ z₁ = c₁ := (Finset.mem_image.mp hc₁_img).choose_spec.2
      have hz₂_eq : w₁ z₂ = c₂ := (Finset.mem_image.mp hc₂_img).choose_spec.2
      have h12 : w₁ z₁ ≤ w₁ z₂ := (h z₁ z₂).mpr (le_of_eq heq)
      have h21 : w₁ z₂ ≤ w₁ z₁ := (h z₂ z₁).mpr (le_of_eq heq.symm)
      exact hz₁_eq.symm.trans ((le_antisymm h12 h21).trans hz₂_eq)
    · have hd_img := (Finset.mem_filter.mp hd).1
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd_img
      have hlt2 : w₂ x < w₂ z := (Finset.mem_filter.mp hd).2
      have hlt1 : w₁ x < w₁ z := by
        rw [← not_le] at hlt2 ⊢
        exact fun hle ↦ hlt2 ((h z x).mp hle)
      have hmem1 : w₁ z ∈ (Finset.univ.image w₁).filter fun c ↦ w₁ x < c :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w₁ (Finset.mem_univ z), hlt1⟩
      refine ⟨w₁ z, hmem1, ?_⟩
      set z' := (Finset.mem_image.mp (Finset.mem_filter.mp hmem1).1).choose
      have hz'_eq : w₁ z' = w₁ z :=
        (Finset.mem_image.mp (Finset.mem_filter.mp hmem1).1).choose_spec.2
      exact le_antisymm ((h z' z).mp (le_of_eq hz'_eq)) ((h z z').mp (le_of_eq hz'_eq.symm))

/-- A hypergraph `H` is *opaque* if `H.principalEigenvec k` and `H.shadowPrincipalVec` do not
induce the same spectral ranking. -/
def IsOpaque [Nonempty V] (k : ℕ) (H : Hypergraph V) : Prop :=
  ¬ SameSpectralRanking (H.principalEigenvec k) H.shadowPrincipalVec

lemma isOpaque_def [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.IsOpaque k ↔ ¬ SameSpectralRanking (H.principalEigenvec k) H.shadowPrincipalVec := Iff.rfl

/-- The *umbral index* `𝔲(H)` is the least rank `r` at which `H.principalEigenvec k` and
`H.shadowPrincipalVec` have different rank-`r` vertex sets, or `0` if `H` is not opaque. -/
noncomputable def umbralIndex [Nonempty V] (k : ℕ) (H : Hypergraph V) : ℕ := by
  classical
  exact if h : ∃ r : ℕ, spectralRankSet (H.principalEigenvec k) r ≠
      spectralRankSet H.shadowPrincipalVec r then
    Nat.find h
  else 0

lemma umbralIndex_def [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.umbralIndex k = by
      classical
      exact if h : ∃ r : ℕ, spectralRankSet (H.principalEigenvec k) r ≠
          spectralRankSet H.shadowPrincipalVec r then
        Nat.find h
      else 0 := rfl

theorem umbralIndex_eq_zero_iff [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.umbralIndex k = 0 ↔ ¬ H.IsOpaque k := by
  classical
  rw [umbralIndex_def, isOpaque_def, sameSpectralRanking_def]
  split_ifs with h
  · refine ⟨fun h0 ↦ ?_,
      fun hall ↦ False.elim (hall fun hall' ↦ let ⟨r, hr⟩ := h; absurd (hall' r) hr)⟩
    have hspec : spectralRankSet (H.principalEigenvec k) 0 ≠
        spectralRankSet H.shadowPrincipalVec 0 := h0 ▸ Nat.find_spec h
    simp at hspec
  · push Not at h
    exact ⟨fun _ hall ↦ hall h, fun _ ↦ rfl⟩

theorem isOpaque_iff_umbralIndex_pos [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.IsOpaque k ↔ 0 < H.umbralIndex k := by
  rw [Nat.pos_iff_ne_zero, ne_eq, H.umbralIndex_eq_zero_iff k, not_not]

theorem umbralIndex_eq_one_iff [Nonempty V] (k : ℕ) (H : Hypergraph V) :
    H.umbralIndex k = 1 ↔
      spectralRankSet (H.principalEigenvec k) 1 ≠ spectralRankSet H.shadowPrincipalVec 1 := by
  classical
  rw [umbralIndex_def]
  split_ifs with h
  · constructor
    · intro h1; exact h1 ▸ Nat.find_spec h
    · intro hne
      have hle : Nat.find h ≤ 1 := Nat.find_min' h hne
      have hpos : 0 < Nat.find h := Nat.pos_of_ne_zero fun h0 ↦ by
        have hspec := Nat.find_spec h
        rw [h0] at hspec
        simp at hspec
      omega
  · push Not at h
    simp [h 1]

theorem umbralIndex_eq_iff [Nonempty V] (k : ℕ) (H : Hypergraph V) {r : ℕ} (hr : 1 ≤ r) :
    H.umbralIndex k = r ↔
      (∀ j < r, spectralRankSet (H.principalEigenvec k) j =
        spectralRankSet H.shadowPrincipalVec j) ∧
      spectralRankSet (H.principalEigenvec k) r ≠ spectralRankSet H.shadowPrincipalVec r := by
  classical
  rw [umbralIndex_def]
  split_ifs with h
  · constructor
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, Nat.find_spec h⟩
      by_contra hne
      exact (Nat.find_min h hj) hne
    · rintro ⟨hmin, hne⟩
      exact le_antisymm (Nat.find_min' h hne)
        (le_of_not_gt fun hlt ↦ (Nat.find_spec h) (hmin _ hlt))
  · push Not at h
    refine ⟨fun h0 ↦ by omega, fun ⟨_, hne⟩ ↦ absurd (h r) hne⟩

end RankAndUmbral

section CoUmbralMates

variable {V : Type*}

/-- Two hypergraphs `H₁, H₂` are *co-umbral mates* if `H₁ ≠ H₂` and `∂* H₁ = ∂* H₂`. -/
def AreCoUmbralMates (H₁ H₂ : Hypergraph V) : Prop :=
  H₁ ≠ H₂ ∧ H₁.cliqueShadow = H₂.cliqueShadow

lemma areCoUmbralMates_def (H₁ H₂ : Hypergraph V) :
    AreCoUmbralMates H₁ H₂ ↔ H₁ ≠ H₂ ∧ H₁.cliqueShadow = H₂.cliqueShadow := Iff.rfl

theorem AreCoUmbralMates.cooccurrenceMatrix_eq [Finite V] {H₁ H₂ : Hypergraph V}
    (h : AreCoUmbralMates H₁ H₂) : H₁.cooccurrenceMatrix = H₂.cooccurrenceMatrix := by
  classical
  ext u v
  rw [H₁.cooccurrenceMatrix_apply_eq_ncard, H₂.cooccurrenceMatrix_apply_eq_ncard]
  split_ifs with huv
  · rfl
  · congr 1
    have hfin₁ : {e ∈ E(H₁) | u ∈ e ∧ v ∈ e}.Finite :=
      (H₁.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H₁))).subset fun _ he ↦ he.1
    have hfin₂ : {e ∈ E(H₂) | u ∈ e ∧ v ∈ e}.Finite :=
      (H₂.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H₂))).subset fun _ he ↦ he.1
    have henc : {e ∈ E(H₁) | u ∈ e ∧ v ∈ e}.encard =
        {e ∈ E(H₂) | u ∈ e ∧ v ∈ e}.encard := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
        have h2 : H₂.cliqueShadow.IsLink (s(u, v), k) u v :=
          (H₂.cliqueShadow_isLink _ _ _).mpr ⟨huv, rfl, hk.symm ▸ hlt⟩
        have h1 : H₁.cliqueShadow.IsLink (s(u, v), k) u v := h.2.symm ▸ h2
        exact (lt_irrefl (k : ℕ∞)) (hk ▸ ((H₁.cliqueShadow_isLink _ _ _).mp h1).2.2)
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hgt le_top).ne
        have h1 : H₁.cliqueShadow.IsLink (s(u, v), k) u v :=
          (H₁.cliqueShadow_isLink _ _ _).mpr ⟨huv, rfl, hk.symm ▸ hgt⟩
        have h2 : H₂.cliqueShadow.IsLink (s(u, v), k) u v := h.2 ▸ h1
        exact (lt_irrefl (k : ℕ∞)) (hk ▸ ((H₂.cliqueShadow_isLink _ _ _).mp h2).2.2)
    rw [← Nat.cast_inj (R := ℕ∞), hfin₁.cast_ncard_eq, hfin₂.cast_ncard_eq, henc]

end CoUmbralMates

end SpectralRanking

end Hypergraph

/-! ### Section 4: Cioabă's independent-set centrality bounds and Chebyshev distance -/

namespace Matrix

/-- **Cioabă's independent-set centrality bound for symmetric nonnegative irreducible matrices**:
if `M` is symmetric, entrywise nonnegative, irreducible on `[Nontrivial V]`, and vanishes on
`S × S`, then `∑ i ∈ S, Matrix.perronVec M i ^ 2 ≤ 1 / 2`, with equality iff `M` also vanishes on
`Sᶜ × Sᶜ`. -/
theorem sum_sq_perronVec_le_half {V : Type*} [Fintype V] [Nontrivial V]
    {M : Matrix V V ℝ} (hSym : M.IsSymm) (hnn : ∀ i j, 0 ≤ M i j) (hIrr : M.IsIrreducible)
    {S : Finset V} (hIndep : ∀ i ∈ S, ∀ j ∈ S, M i j = 0) :
    ∑ i ∈ S, Matrix.perronVec M i ^ 2 ≤ 1 / 2 := by
  classical
  set x : V → ℝ := Matrix.perronVec M
  set lam : ℝ := Matrix.perronRoot M
  have hx_pos : ∀ i : V, 0 < x i := Matrix.perronVec_pos hIrr
  have hx_norm : x ⬝ᵥ x = 1 := Matrix.perronVec_dotProduct_self hIrr
  have hx_eig : M *ᵥ x = lam • x := Matrix.mulVec_perronVec hIrr
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨v₁, hv₁⟩ := hIrr.exists_pos v₀
  have hlam_pos : 0 < lam := by
    have heq := congrFun hx_eig v₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at heq
    have hsum : 0 < ∑ j : V, M v₀ j * x j :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn v₀ j) (hx_pos j).le)
        ⟨v₁, Finset.mem_univ v₁, mul_pos hv₁ (hx_pos v₁)⟩
    exact pos_of_mul_pos_left (heq ▸ hsum) (hx_pos v₀).le
  set A : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j * x i * x j
  set B : ℝ := ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, M i j * x i * x j
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hnn i j) (hx_pos i).le) (hx_pos j).le
  have hA_eq : lam * ∑ i ∈ S, x i ^ 2 = A := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have heq := congrFun hx_eig i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at heq
    have hmul : lam * x i ^ 2 = x i * (lam * x i) := by ring
    rw [hmul, ← heq, Finset.mul_sum, ← Finset.sum_add_sum_compl S]
    have hSS : (∑ j ∈ S, x i * (M i j * x j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hIndep i hi j hj, zero_mul, mul_zero]
    rw [hSS, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hSymSum : (∑ i ∈ Sᶜ, ∑ j ∈ S, M i j * x i * x j) = A := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hSym.apply i j]; ring
  have hRay : lam = 2 * A + B := by
    have h1 : lam = x ⬝ᵥ (M *ᵥ x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_sum_compl S]
    have hL : (∑ i ∈ S, ∑ j : V, x i * (M i j * x j)) = A := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      have h0 : (∑ j ∈ S, x i * (M i j * x j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hIndep i hi j hj, zero_mul, mul_zero]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (∑ i ∈ Sᶜ, ∑ j : V, x i * (M i j * x j)) = A + B := by
      rw [← hSymSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hineq : 2 * lam * ∑ i ∈ S, x i ^ 2 ≤ lam := by
    rw [mul_assoc, hA_eq, hRay]; linarith
  have h2lam : 0 < 2 * lam := by linarith
  exact le_of_mul_le_mul_left
    (by linarith : (2 * lam) * ∑ i ∈ S, x i ^ 2 ≤ (2 * lam) * (1 / 2)) h2lam

/-- Exact equality characterization in Cioabă's matrix centrality bound. -/
theorem sum_sq_perronVec_eq_half_iff {V : Type*} [Fintype V] [Nontrivial V]
    {M : Matrix V V ℝ} (hSym : M.IsSymm) (hnn : ∀ i j, 0 ≤ M i j) (hIrr : M.IsIrreducible)
    {S : Finset V} (hIndep : ∀ i ∈ S, ∀ j ∈ S, M i j = 0) :
    ∑ i ∈ S, Matrix.perronVec M i ^ 2 = 1 / 2 ↔ ∀ i ∉ S, ∀ j ∉ S, M i j = 0 := by
  classical
  set x : V → ℝ := Matrix.perronVec M
  set lam : ℝ := Matrix.perronRoot M
  have hx_pos : ∀ i : V, 0 < x i := Matrix.perronVec_pos hIrr
  have hx_norm : x ⬝ᵥ x = 1 := Matrix.perronVec_dotProduct_self hIrr
  have hx_eig : M *ᵥ x = lam • x := Matrix.mulVec_perronVec hIrr
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨v₁, hv₁⟩ := hIrr.exists_pos v₀
  have hlam_pos : 0 < lam := by
    have heq := congrFun hx_eig v₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at heq
    have hsum : 0 < ∑ j : V, M v₀ j * x j :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn v₀ j) (hx_pos j).le)
        ⟨v₁, Finset.mem_univ v₁, mul_pos hv₁ (hx_pos v₁)⟩
    exact pos_of_mul_pos_left (heq ▸ hsum) (hx_pos v₀).le
  set A : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j * x i * x j
  set B : ℝ := ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, M i j * x i * x j
  have hA_eq : lam * ∑ i ∈ S, x i ^ 2 = A := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have heq := congrFun hx_eig i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at heq
    have hmul : lam * x i ^ 2 = x i * (lam * x i) := by ring
    rw [hmul, ← heq, Finset.mul_sum, ← Finset.sum_add_sum_compl S]
    have hSS : (∑ j ∈ S, x i * (M i j * x j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hIndep i hi j hj, zero_mul, mul_zero]
    rw [hSS, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hSymSum : (∑ i ∈ Sᶜ, ∑ j ∈ S, M i j * x i * x j) = A := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hSym.apply i j]; ring
  have hRay : lam = 2 * A + B := by
    have h1 : lam = x ⬝ᵥ (M *ᵥ x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_sum_compl S]
    have hL : (∑ i ∈ S, ∑ j : V, x i * (M i j * x j)) = A := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      have h0 : (∑ j ∈ S, x i * (M i j * x j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hIndep i hi j hj, zero_mul, mul_zero]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (∑ i ∈ Sᶜ, ∑ j : V, x i * (M i j * x j)) = A + B := by
      rw [← hSymSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hB_iff : B = 0 ↔ ∀ i ∉ S, ∀ j ∉ S, M i j = 0 := by
    have hnn_outer : ∀ i ∈ Sᶜ, 0 ≤ ∑ j ∈ Sᶜ, M i j * x i * x j := fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hnn i j) (hx_pos i).le) (hx_pos j).le
    rw [show B = ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, M i j * x i * x j from rfl,
      Finset.sum_eq_zero_iff_of_nonneg hnn_outer]
    refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [h i (Finset.mem_compl.mp hi) j (Finset.mem_compl.mp hj), zero_mul, zero_mul]⟩
    have hnn_inner : ∀ j ∈ Sᶜ, 0 ≤ M i j * x i * x j := fun j _ ↦
      mul_nonneg (mul_nonneg (hnn i j) (hx_pos i).le) (hx_pos j).le
    have hij := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp
      (h i (Finset.mem_compl.mpr hi)) j (Finset.mem_compl.mpr hj)
    rcases mul_eq_zero.mp hij with hij' | hxj
    · rcases mul_eq_zero.mp hij' with hM | hxi
      · exact hM
      · exact absurd hxi (hx_pos i).ne'
    · exact absurd hxj (hx_pos j).ne'
  rw [← hB_iff]
  constructor
  · intro heq
    have h2 : 2 * lam * ∑ i ∈ S, x i ^ 2 = lam := by rw [heq]; ring
    rw [mul_assoc, hA_eq] at h2
    linarith
  · intro hB0
    rw [hB0, add_zero] at hRay
    have hmul : 2 * lam * ∑ i ∈ S, x i ^ 2 = 2 * lam * (1 / 2) := by
      rw [mul_assoc, hA_eq, ← hRay]; ring
    exact mul_left_cancel₀ (by linarith) hmul

end Matrix

namespace SimpleGraph

private lemma isIrreducible_adjMatrix_of_connected {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) :
    (G.adjMatrix ℝ).IsIrreducible := by
  let := Fintype.ofFinite V
  classical
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hwalk : ∀ {a b : V} (w : G.Walk a b), 1 ≤ w.length →
      Matrix.HasAccess (G.adjMatrix ℝ) a b := by
    intro a b w hw
    induction w with
    | nil => simp at hw
    | @cons u v z huv p ih =>
      have hu : Matrix.HasAccess (G.adjMatrix ℝ) u v :=
        Matrix.hasAccess_of_pos (by simp [SimpleGraph.adjMatrix_apply, huv])
      rcases Nat.eq_zero_or_pos p.length with hp0 | hppos
      · cases p with
        | nil => exact hu
        | cons _ _ => simp at hp0
      · exact hu.trans hnn (ih hppos)
  intro u v
  by_cases huv : u = v
  · subst huv
    obtain ⟨z, hzu⟩ := exists_ne u
    obtain ⟨w1⟩ := hConn u z
    obtain ⟨w2⟩ := hConn z u
    have hw1 : 1 ≤ w1.length := by cases w1 with | nil => exact (hzu rfl).elim | cons _ _ => simp
    have hw2 : 1 ≤ w2.length := by
      cases w2 with | nil => exact (hzu.symm rfl).elim | cons _ _ => simp
    exact (hwalk w1 hw1).trans hnn (hwalk w2 hw2)
  · obtain ⟨w⟩ := hConn u v
    have hw : 1 ≤ w.length := by cases w with | nil => exact (huv rfl).elim | cons _ _ => simp
    exact hwalk w hw

/-- **Cioabă's theorem for connected graphs**: if `S` is an independent set of
a connected graph `G` (`[Nontrivial V]`), then
`∑ i ∈ S, perronVec (G.adjMatrix ℝ) i ^ 2 ≤ 1 / 2`. -/
theorem sum_sq_perronVec_le_half {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    {S : Finset V} (hIndep : G.IsIndepSet (S : Set V)) :
    ∑ i ∈ S, Matrix.perronVec (G.adjMatrix ℝ) i ^ 2 ≤ 1 / 2 := by
  refine Matrix.sum_sq_perronVec_le_half (G.isSymm_adjMatrix (α := ℝ))
    (fun i j ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    (isIrreducible_adjMatrix_of_connected hConn) fun i hi j hj ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, hIndep hi hj hij]

/-- **Equality characterization in Cioabă's graph theorem**: equality holds iff
`G` is bipartite with `(S, (S : Set V)ᶜ)` as its bipartition. -/
theorem sum_sq_perronVec_eq_half_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    {S : Finset V} (hIndep : G.IsIndepSet (S : Set V)) :
    ∑ i ∈ S, Matrix.perronVec (G.adjMatrix ℝ) i ^ 2 = 1 / 2 ↔
      G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ := by
  have hind : ∀ i ∈ S, ∀ j ∈ S, G.adjMatrix ℝ i j = 0 := fun i hi j hj ↦ by
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.adjMatrix_apply]
    · simp [SimpleGraph.adjMatrix_apply, hIndep hi hj hij]
  rw [Matrix.sum_sq_perronVec_eq_half_iff (G.isSymm_adjMatrix (α := ℝ))
    (fun i j ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    (isIrreducible_adjMatrix_of_connected hConn) hind]
  constructor
  · intro hcompl
    refine ⟨disjoint_compl_right, fun v w hadj ↦ ?_⟩
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · exact absurd hadj (hIndep hv hw hadj.ne)
    · exact Or.inl ⟨hv, hw⟩
    · exact Or.inr ⟨hv, hw⟩
    · have hadj' := hcompl v hv w hw
      simp [SimpleGraph.adjMatrix_apply, hadj] at hadj'
  · intro hbip i hi j hj
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.adjMatrix_apply]
    · have hnadj : ¬ G.Adj i j := fun hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨his, _⟩ | ⟨_, hjs⟩
        · exact hi his
        · exact hj hjs
      simp [SimpleGraph.adjMatrix_apply, hnadj]

end SimpleGraph

namespace Hypergraph

section CioabaAndChebyshev

/-- Cioabă's centrality bound applied to the clique-shadow `∂* H` of a connected hypergraph `H`. -/
theorem cooccurrenceMatrix_sum_sq_le_half {V : Type*} [Fintype V] [Nontrivial V]
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected)
    {S : Finset V} (hIndep : H.IsTIndepSet 1 (S : Set V)) :
    ∑ i ∈ S, H.shadowPrincipalVec i ^ 2 ≤ 1 / 2 := by
  classical
  rw [shadowPrincipalVec_def]
  refine Matrix.sum_sq_perronVec_le_half H.cooccurrenceMatrix_isSymm
    H.cooccurrenceMatrix_nonneg (H.isIrreducible_cooccurrenceMatrix hV hConn) fun i hi j hj ↦ ?_
  by_cases hij : i = j
  · subst hij; exact H.cooccurrenceMatrix_apply_self i
  · rw [H.cooccurrenceMatrix_apply_eq_ncard, ite_eq_right hij, Nat.cast_eq_zero]
    by_contra hne
    obtain ⟨e, he, hiu, hjv⟩ := Set.nonempty_of_ncard_ne_zero hne
    have hcard := hIndep.ncard_inter_eq_zero_or he
    have htwo : 2 ≤ (e ∩ (S : Set V)).ncard := by
      have hsub : ({i, j} : Set V) ⊆ e ∩ (S : Set V) := by
        intro x hx; rcases hx with rfl | rfl
        · exact ⟨hiu, hi⟩
        · exact ⟨hjv, hj⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite (e ∩ (S : Set V)))
      rwa [Set.ncard_pair hij] at hle
    omega

/-- **Hypergraph independent-set centrality bound** (`Theorem T:k-Sebi`, inequality part):
if `S` is a `1`-independent set of a connected `k`-uniform hypergraph `H` (`2 ≤ k`,
`[Nontrivial V]`, `V(H) = Set.univ`), then
`∑ i ∈ S, H.principalEigenvec k i ^ k ≤ 1 / (k : ℝ)`. -/
theorem sum_pow_principalEigenvec_le_inv {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) {S : Finset V} (hIndep : H.IsTIndepSet 1 (S : Set V)) :
    ∑ i ∈ S, H.principalEigenvec k i ^ k ≤ 1 / (k : ℝ) := by
  classical
  set y : V → ℝ := H.principalEigenvec k
  set ρ : ℝ := H.spectralRadius k
  have hy_pos : ∀ i : V, 0 < y i := H.principalEigenvec_pos hk hV hU hConn
  have hρ_pos : 0 < ρ := H.spectralRadius_pos_of_isConnected hk hV hU hConn
  have hρ_eval : ρ / (k : ℝ) = ∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v := by
    have h := H.spectralRadius_eq_mul_sum_prod_principalEigenvec hk hU
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne] at h ⊢; linarith
  have hS_sum : ρ * ∑ i ∈ S, y i ^ k =
      ∑ e ∈ H.edgeFinset, ((e.filter (· ∈ S)).card : ℝ) * ∏ v ∈ e, y v := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : V, ρ * y i ^ k =
        ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e, y v := fun i ↦ by
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : ρ * y i ^ k = y i * (ρ * y i ^ (k - 1)) := by
        conv_lhs => rw [hk1, pow_succ]
        ring
      rw [hpow, H.spectralRadius_mul_principalEigenvec_pow hk hU i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      exact Finset.mul_prod_erase e y (mem_incEdgeFinset.mp he).2
    simp_rw [hterm]
    have hfil : ∀ i : V, (∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e, y v) =
        ∑ e ∈ H.edgeFinset, if i ∈ e then ∏ v ∈ e, y v else 0 := fun i ↦ by
      rw [incEdgeFinset_def, Finset.sum_filter]
    simp_rw [hfil]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfeq : S.filter (· ∈ e) = e.filter (· ∈ S) := by ext v; simp [and_comm]
    rw [hfeq, Finset.sum_const, nsmul_eq_mul]
  have hdiff : ρ * (1 / (k : ℝ) - ∑ i ∈ S, y i ^ k) =
      ∑ e ∈ H.edgeFinset, (1 - ((e.filter (· ∈ S)).card : ℝ)) * ∏ v ∈ e, y v := by
    rw [mul_sub, mul_one_div, hρ_eval, hS_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hnn : 0 ≤ ∑ e ∈ H.edgeFinset, (1 - ((e.filter (· ∈ S)).card : ℝ)) * ∏ v ∈ e, y v := by
    refine Finset.sum_nonneg fun e he ↦ mul_nonneg ?_
      (Finset.prod_nonneg fun v _ ↦ (hy_pos v).le)
    have hcard : (e.filter (· ∈ S)).card ≤ 1 := by
      have hnc := hIndep.ncard_inter_eq_zero_or (mem_edgeFinset.mp he)
      have hset : ((e : Set V) ∩ (S : Set V)) = ((e.filter (· ∈ S) : Finset V) : Set V) := by
        ext v; simp
      rw [hset, Set.ncard_coe_finset] at hnc
      omega
    have hle1 : ((e.filter (· ∈ S)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  have hle_diff : 0 ≤ 1 / (k : ℝ) - ∑ i ∈ S, y i ^ k :=
    nonneg_of_mul_nonneg_right (hdiff ▸ hnn) hρ_pos
  linarith

/-- **Exact equality characterization in the hypergraph independent-set centrality bound**
(repairing the false `k`-cylinder converse of `Theorem T:k-Sebi`): equality
`∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ)` holds if and only if every hyperedge
`e ∈ E(H)` intersects `S` in a unique vertex (`∀ e ∈ E(H), ∃! v : V, v ∈ e ∧ v ∈ S`). -/
theorem sum_pow_principalEigenvec_eq_inv_iff {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) {S : Finset V} (hIndep : H.IsTIndepSet 1 (S : Set V)) :
    ∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ) ↔
      ∀ e ∈ E(H), ∃! v : V, v ∈ e ∧ v ∈ S := by
  classical
  set y : V → ℝ := H.principalEigenvec k
  set ρ : ℝ := H.spectralRadius k
  have hy_pos : ∀ i : V, 0 < y i := H.principalEigenvec_pos hk hV hU hConn
  have hρ_pos : 0 < ρ := H.spectralRadius_pos_of_isConnected hk hV hU hConn
  have hρ_eval : ρ / (k : ℝ) = ∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v := by
    have h := H.spectralRadius_eq_mul_sum_prod_principalEigenvec hk hU
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne] at h ⊢; linarith
  have hS_sum : ρ * ∑ i ∈ S, y i ^ k =
      ∑ e ∈ H.edgeFinset, ((e.filter (· ∈ S)).card : ℝ) * ∏ v ∈ e, y v := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : V, ρ * y i ^ k =
        ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e, y v := fun i ↦ by
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : ρ * y i ^ k = y i * (ρ * y i ^ (k - 1)) := by
        conv_lhs => rw [hk1, pow_succ]
        ring
      rw [hpow, H.spectralRadius_mul_principalEigenvec_pow hk hU i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      exact Finset.mul_prod_erase e y (mem_incEdgeFinset.mp he).2
    simp_rw [hterm]
    have hfil : ∀ i : V, (∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e, y v) =
        ∑ e ∈ H.edgeFinset, if i ∈ e then ∏ v ∈ e, y v else 0 := fun i ↦ by
      rw [incEdgeFinset_def, Finset.sum_filter]
    simp_rw [hfil]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfeq : S.filter (· ∈ e) = e.filter (· ∈ S) := by ext v; simp [and_comm]
    rw [hfeq, Finset.sum_const, nsmul_eq_mul]
  have hdiff : ρ * (1 / (k : ℝ) - ∑ i ∈ S, y i ^ k) =
      ∑ e ∈ H.edgeFinset, (1 - ((e.filter (· ∈ S)).card : ℝ)) * ∏ v ∈ e, y v := by
    rw [mul_sub, mul_one_div, hρ_eval, hS_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hnn : ∀ e ∈ H.edgeFinset,
      0 ≤ (1 - ((e.filter (· ∈ S)).card : ℝ)) * ∏ v ∈ e, y v := fun e he ↦ by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun v _ ↦ (hy_pos v).le)
    have hcard : (e.filter (· ∈ S)).card ≤ 1 := by
      have hnc := hIndep.ncard_inter_eq_zero_or (mem_edgeFinset.mp he)
      have hset : ((e : Set V) ∩ (S : Set V)) = ((e.filter (· ∈ S) : Finset V) : Set V) := by
        ext v; simp
      rw [hset, Set.ncard_coe_finset] at hnc
      omega
    have hle1 : ((e.filter (· ∈ S)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  have heq_iff : ∑ i ∈ S, y i ^ k = 1 / (k : ℝ) ↔
      ∀ e ∈ H.edgeFinset, (e.filter (· ∈ S)).card = 1 := by
    have hsub0 : ∑ i ∈ S, y i ^ k = 1 / (k : ℝ) ↔
        0 = ρ * (1 / (k : ℝ) - ∑ i ∈ S, y i ^ k) :=
      ⟨fun h ↦ by rw [h, sub_self, mul_zero], fun h ↦ by
        have h1 : 1 / (k : ℝ) - ∑ i ∈ S, y i ^ k = 0 :=
          (mul_eq_zero.mp h.symm).resolve_left hρ_pos.ne'
        linarith⟩
    rw [hsub0, hdiff, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnn]
    refine forall₂_congr fun e _ ↦ ?_
    have hprod_pos : 0 < ∏ v ∈ e, y v := Finset.prod_pos fun v _ ↦ hy_pos v
    rw [mul_eq_zero_iff_right hprod_pos.ne', sub_eq_zero, eq_comm, Nat.cast_eq_one]
  rw [heq_iff]
  constructor
  · intro h e he
    let ef : Finset V := (Set.toFinite e).toFinset
    have hef_mem : ef ∈ H.edgeFinset := mem_edgeFinset.mpr (by simpa [ef] using he)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (h ef hef_mem)
    refine ⟨v, ?_, fun w hw ↦ ?_⟩
    · have hmem : v ∈ ef.filter (· ∈ S) := hv ▸ Finset.mem_singleton_self v
      obtain ⟨hve, hvS⟩ := Finset.mem_filter.mp hmem
      exact ⟨by simpa [ef] using hve, hvS⟩
    · have hmem : w ∈ ef.filter (· ∈ S) :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hw.1, hw.2⟩
      rw [hv, Finset.mem_singleton] at hmem
      exact hmem
  · intro h e he
    obtain ⟨v, ⟨hve, hvS⟩, huniq⟩ := h (e : Set V) (mem_edgeFinset.mp he)
    rw [Finset.card_eq_one]
    refine ⟨v, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hwe, hwS⟩ ↦ huniq w ⟨hwe, hwS⟩, fun hwv ↦ hwv ▸ ⟨hve, hvS⟩⟩

/-- For a connected `k`-partite `k`-uniform hypergraph (`k`-cylinder), every color class `S` is
`1`-independent and attains equality `∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ)`. -/
theorem sum_pow_principalEigenvec_eq_inv_of_isPartite {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) (P : Fin k → Set V)
    (hedges : ∀ e ∈ E(H), ∀ i : Fin k, ∃! v : V, v ∈ e ∧ v ∈ P i)
    (c : Fin k) {S : Finset V} (hS : (S : Set V) = P c) :
    H.IsTIndepSet 1 (S : Set V) ∧ ∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ) := by
  have huniq : ∀ e ∈ E(H), ∃! v : V, v ∈ e ∧ v ∈ S := fun e he ↦ by
    simpa only [Finset.mem_coe, ← hS] using hedges e he c
  have hind : H.IsTIndepSet 1 (S : Set V) := by
    refine ⟨hV ▸ Set.subset_univ _, fun e he ↦ Or.inr ?_⟩
    obtain ⟨v, ⟨hve, hvS⟩, hvuniq⟩ := huniq e he
    have hinter : e ∩ (S : Set V) = {v} := by
      ext w; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ hvuniq w hw, fun hwv ↦ hwv ▸ ⟨hve, hvS⟩⟩
    rw [hinter, Set.ncard_singleton]
  exact ⟨hind, (H.sum_pow_principalEigenvec_eq_inv_iff hk hV hU hConn hind).mpr huniq⟩

/-- **Chebyshev centrality distance** `D(ŷ, x̂) = max_{v ∈ V} |y_v^k - x_v^2|` between the `k`-th
power of the hypergraph principal eigenvector and the square of the clique-shadow principal
eigenvector. -/
noncomputable def chebyshevCentralityDist {V : Type*} [Fintype V] [Nonempty V]
    (k : ℕ) (H : Hypergraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun v : V ↦ |H.principalEigenvec k v ^ k - H.shadowPrincipalVec v ^ 2|

lemma chebyshevCentralityDist_def {V : Type*} [Fintype V] [Nonempty V]
    (k : ℕ) (H : Hypergraph V) :
    H.chebyshevCentralityDist k = Finset.univ.sup' Finset.univ_nonempty
      fun v : V ↦ |H.principalEigenvec k v ^ k - H.shadowPrincipalVec v ^ 2| := rfl

/-- Pointwise strict bound (`< 1 / 2`) on `|y_v^k - x_v^2|` for every vertex `v` of a finite
connected `k`-uniform hypergraph (`2 ≤ k`). -/
theorem abs_principalEigenvec_pow_sub_shadowPrincipalVec_sq_lt_half {V : Type*} [Fintype V]
    [Nontrivial V] {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hConn : H.IsConnected) (v : V) :
    |H.principalEigenvec k v ^ k - H.shadowPrincipalVec v ^ 2| < 1 / 2 := by
  have hind : H.IsTIndepSet 1 (({v} : Finset V) : Set V) := by
    refine ⟨hV ▸ Set.subset_univ _, fun e he ↦ ?_⟩
    by_cases hve : v ∈ e
    · right
      rw [Finset.coe_singleton, Set.inter_comm, Set.singleton_inter_of_mem hve, Set.ncard_singleton]
    · left
      rw [Finset.coe_singleton, Set.inter_comm, Set.singleton_inter_of_notMem hve, Set.ncard_empty]
  have hy_pos : 0 < H.principalEigenvec k v ^ k :=
    pow_pos (H.principalEigenvec_pos hk hV hU hConn v) k
  have hx_pos : 0 < H.shadowPrincipalVec v ^ 2 :=
    sq_pos_of_pos (H.shadowPrincipalVec_pos hV hConn v)
  have hy_le : H.principalEigenvec k v ^ k ≤ 1 / 2 := by
    have hle1 := H.sum_pow_principalEigenvec_le_inv hk hV hU hConn hind
    rw [Finset.sum_singleton] at hle1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact hle1.trans (one_div_le_one_div_of_le (by norm_num) hk2)
  have hx_le : H.shadowPrincipalVec v ^ 2 ≤ 1 / 2 := by
    have hle2 := H.cooccurrenceMatrix_sum_sq_le_half hV hConn hind
    rwa [Finset.sum_singleton] at hle2
  rw [abs_lt]
  constructor <;> linarith

/-- **Strict `< 1 / 2` Chebyshev centrality distance bound** (`Theorem T:Cheby`): every finite
connected `k`-uniform hypergraph (`2 ≤ k`, `[Nontrivial V]`, `V(H) = Set.univ`) satisfies
`H.chebyshevCentralityDist k < 1 / 2` (and in particular `≤ 1 / 2`). -/
theorem chebyshevCentralityDist_lt_half {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hConn : H.IsConnected) :
    H.chebyshevCentralityDist k < 1 / 2 := by
  rw [chebyshevCentralityDist_def, Finset.sup'_lt_iff]
  intro v _
  exact H.abs_principalEigenvec_pow_sub_shadowPrincipalVec_sq_lt_half hk hV hU hConn v

theorem chebyshevCentralityDist_le_half {V : Type*} [Fintype V] [Nontrivial V]
    {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hConn : H.IsConnected) :
    H.chebyshevCentralityDist k ≤ 1 / 2 :=
  (H.chebyshevCentralityDist_lt_half hk hV hU hConn).le

end CioabaAndChebyshev

/-! ### Section 5: Separation and counterexample witnesses -/

section Witnesses

/-- Connected `3`-uniform hypergraph on `Fin 4` with edges `{0, 1, 2}`, `{0, 2, 3}`, `{0, 1, 3}`:
`{0}` is `1`-independent and attains equality `y 0 ^ 3 = 1 / 3` in the hypergraph Cioabă bound,
yet `finFourThreeStar` is not `3`-partite (`3`-cylinder). -/
def finFourThreeStar : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma finFourThreeStar_def :
    finFourThreeStar =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

private lemma finFourThreeStar_isUniform : finFourThreeStar.IsUniform 3 := by
  rintro e (rfl | rfl | rfl)
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

private lemma finFourThreeStar_isConnected : finFourThreeStar.IsConnected := by
  rw [Hypergraph.isConnected_iff_exists_walk]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hto0 : ∀ x : Fin 4, Nonempty (finFourThreeStar.Walk x 0) := fun x ↦ by
    fin_cases x
    · exact ⟨Hypergraph.Walk.nil (Set.mem_univ 0)⟩
    · exact ⟨Hypergraph.Walk.single {0, 1, 2} (Or.inl rfl)
        (by simp) (by simp) (by decide)⟩
    · exact ⟨Hypergraph.Walk.single {0, 1, 2} (Or.inl rfl)
        (by simp) (by simp) (by decide)⟩
    · exact ⟨Hypergraph.Walk.single {0, 2, 3} (Or.inr (Or.inl rfl))
        (by simp) (by simp) (by decide)⟩
  have hfrom0 : ∀ x : Fin 4, Nonempty (finFourThreeStar.Walk 0 x) := fun x ↦ by
    obtain ⟨w⟩ := hto0 x
    exact ⟨w.reverse⟩
  obtain ⟨w1⟩ := hto0 u
  obtain ⟨w2⟩ := hfrom0 v
  exact ⟨w1.append w2⟩

/-- Witness refuting the `k`-cylinder converse of `Theorem T:k-Sebi` for `k = 3`:
`{0}` is `1`-independent in `finFourThreeStar` and attains `∑ i ∈ {0}, y i ^ 3 = 1 / 3`,
yet `¬ finFourThreeStar.IsPartite 3`. -/
theorem finFourThreeStar_attains_bound_and_not_isPartite :
    finFourThreeStar.IsUniform 3 ∧
    finFourThreeStar.IsConnected ∧
    finFourThreeStar.IsTIndepSet 1 (({0} : Finset (Fin 4)) : Set (Fin 4)) ∧
    (∑ i ∈ ({0} : Finset (Fin 4)), finFourThreeStar.principalEigenvec 3 i ^ 3 = 1 / 3) ∧
    ¬ finFourThreeStar.IsPartite 3 := by
  have hU := finFourThreeStar_isUniform
  have hConn := finFourThreeStar_isConnected
  have hV : V(finFourThreeStar) = Set.univ := rfl
  have huniq : ∀ e ∈ E(finFourThreeStar), ∃! v : Fin 4, v ∈ e ∧ v ∈ ({0} : Finset (Fin 4)) := by
    rintro e (rfl | rfl | rfl) <;>
      refine ⟨0, ⟨by simp, Finset.mem_singleton_self 0⟩, fun w hw ↦ ?_⟩ <;>
      simpa using hw.2
  have hind : finFourThreeStar.IsTIndepSet 1 (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    refine ⟨Set.subset_univ _, fun e he ↦ Or.inr ?_⟩
    obtain ⟨v, ⟨hve, hv0⟩, hvuniq⟩ := huniq e he
    have hinter : e ∩ (({0} : Finset (Fin 4)) : Set (Fin 4)) = {v} := by
      ext w; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ hvuniq w hw, fun hwv ↦ hwv ▸ ⟨hve, hv0⟩⟩
    rw [hinter, Set.ncard_singleton]
  have heq : ∑ i ∈ ({0} : Finset (Fin 4)), finFourThreeStar.principalEigenvec 3 i ^ 3 = 1 / 3 := by
    simpa using (finFourThreeStar.sum_pow_principalEigenvec_eq_inv_iff
      (by omega) hV hU hConn hind).mpr huniq
  refine ⟨hU, hConn, hind, heq, fun hp ↦ ?_⟩
  rw [Hypergraph.isPartite_iff_exists_coloring] at hp
  obtain ⟨c, hc⟩ := hp
  have hne : ∀ {e : Set (Fin 4)} (_ : e ∈ E(finFourThreeStar)) {a b : Fin 4}
      (_ : a ∈ e) (_ : b ∈ e) (_ : a ≠ b),
      c ⟨a, Set.mem_univ a⟩ ≠ c ⟨b, Set.mem_univ b⟩ := by
    intro e he a b ha hb hab hceq
    obtain ⟨w, -, hw⟩ := hc e he (c ⟨a, Set.mem_univ a⟩)
    have hwa := hw ⟨a, Set.mem_univ a⟩ ⟨ha, rfl⟩
    have hwb := hw ⟨b, Set.mem_univ b⟩ ⟨hb, hceq.symm⟩
    exact hab (congrArg Subtype.val (hwa.trans hwb.symm))
  have c01 := Fin.val_ne_of_ne
    (hne (Or.inl rfl) (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 1))
  have c02 := Fin.val_ne_of_ne
    (hne (Or.inl rfl) (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 2))
  have c12 := Fin.val_ne_of_ne
    (hne (Or.inl rfl) (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 2))
  have c03 := Fin.val_ne_of_ne
    (hne (Or.inr (Or.inl rfl)) (by simp) (by simp) (by decide : (0 : Fin 4) ≠ 3))
  have c23 := Fin.val_ne_of_ne
    (hne (Or.inr (Or.inl rfl)) (by simp) (by simp) (by decide : (2 : Fin 4) ≠ 3))
  have c13 := Fin.val_ne_of_ne
    (hne (Or.inr (Or.inr rfl)) (by simp) (by simp) (by decide : (1 : Fin 4) ≠ 3))
  have h0 := (c ⟨0, Set.mem_univ 0⟩).isLt
  have h1 := (c ⟨1, Set.mem_univ 1⟩).isLt
  have h2 := (c ⟨2, Set.mem_univ 2⟩).isLt
  have h3 := (c ⟨3, Set.mem_univ 3⟩).isLt
  omega

end Witnesses

end Hypergraph
