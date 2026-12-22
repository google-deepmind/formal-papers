/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.Combinatorics.Digraph.TransferMatrixRank

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Van der Woude's Transfer-Matrix Generic Rank Theorem on Digraphs

This module establishes the achievability and generic-rank half of **Van der Woude's transfer-matrix
rank theorem** for transfer resolvents `((1 - G)⁻¹)_{I, J}` of digraph-supported matrices:

1. **Nilpotent disjoint-path achievability witness**: over every field `K`, there exists a
   `D`-supported matrix `G` (supported on the arcs of a maximum vertex-disjoint `J`–`I` path
   family) with `(1 - G).det = 1` attaining exact rank `D.maxVertexDisjointPaths J I`
   (`Digraph.exists_supported_nilpotent_rank_inv_one_sub_eq`).
2. **Symbolic and polynomial generic rank theorems**: the rational function field generic rank
   theorem `Digraph.rank_inv_one_sub_symbolicAdjMatrix_eq` over
   `FractionRing (MvPolynomial {e : V × V // D.Adj e.1 e.2} K)`, and the nonvanishing polynomial
   generic rank theorem `Digraph.exists_poly_ne_zero_rank_inv_one_sub_eq` (together with its
   embedding variant `Digraph.exists_poly_ne_zero_rank_inv_one_sub_embedding_eq`), holding over
   *every* field `K` (including finite fields).
3. **Concrete `Fin 4` witnesses**: a cyclic bottleneck witness (`D.Adj 0 1 ∧ D.Adj 1 0`,
   rank `1 < 2`), an accidental-cancellation witness (`D.IsMatrixSupported G` with `rank < 2`),
   and an off-support sharpness witness (`¬ D.IsMatrixSupported G` with `rank > 1`).

## Main results

* `Digraph.exists_supported_nilpotent_rank_inv_one_sub_eq`
* `Digraph.rank_inv_one_sub_symbolicAdjMatrix_eq`
* `Digraph.exists_poly_ne_zero_rank_inv_one_sub_eq`,
  `Digraph.exists_poly_ne_zero_rank_inv_one_sub_embedding_eq`
* `Digraph.exists_fin_four_cyclic_rank_inv_one_sub_eq_maxVertexDisjointPaths`,
  `Digraph.exists_fin_four_supported_rank_lt_maxVertexDisjointPaths`,
  `Digraph.exists_fin_four_unsupported_rank_gt_maxVertexDisjointPaths`

## References

* J. W. van der Woude, *A graph-theoretic characterization for the rank of the transfer matrix of
  a structured system*, Mathematics of Control, Signals, and Systems 4 (1991), 33–40,
  doi:10.1007/bf02551379.
* K. Murota, *Matrices and Matroids for Systems Analysis*, Springer, Berlin, 2009,
  doi:10.1007/978-3-642-03994-2.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  doi:10.1017/cbo9781107325708.
* A. Schrijver, *Combinatorial Optimization. Polyhedra and Efficiency*, Springer, Berlin, 2003.
* Antoine Legat, Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability
  -- Full Version*, arXiv:2110.00126 (2021) (source licensed under CC BY 4.0).

## Tags

digraph, transfer matrix, generic rank, vertex-disjoint paths, van der Woude
-/

public section

namespace Digraph

open Finset Matrix TauCeti

section NilpotentWitness

private def consecInList {V : Type*} (L : List V) (u v : V) : Prop :=
  ∃ i : ℕ, ∃ (_ : i + 1 < L.length), L[i] = u ∧ L[i + 1] = v

private lemma consecInList_adj {V : Type*} {D : Digraph V} {s t u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (h : consecInList p.vertices u v) : D.Adj u v := by
  rcases h with ⟨i, hi, rfl, rfl⟩
  exact List.isChain_iff_getElem.mp (Digraph.isChain_vertices p) i hi

private lemma consecInList_mem_left {V : Type*} {L : List V} {u v : V}
    (h : consecInList L u v) : u ∈ L := by
  rcases h with ⟨i, hi, rfl, _⟩
  exact List.getElem_mem (by omega)

private lemma consecInList_mem_right {V : Type*} {L : List V} {u v : V}
    (h : consecInList L u v) : v ∈ L := by
  rcases h with ⟨i, hi, _, rfl⟩
  exact List.getElem_mem hi

private lemma consecInList_idxOf_lt {V : Type*} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    {u v : V} (h : consecInList L u v) : L.idxOf u < L.idxOf v := by
  rcases h with ⟨i, hi, rfl, rfl⟩
  simp [hnd]

private lemma getElem_zero_of_head?_eq_some {V : Type*} {L : List V} {s : V}
    (hs : L.head? = some s) (h0 : 0 < L.length) : L[0] = s := by
  cases L with
  | nil => simp at hs
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    simpa using hs

private lemma not_consecInList_head {V : Type*} {L : List V} (hnd : L.Nodup) {s : V}
    (hs : L.head? = some s) (u : V) : ¬ consecInList L u s := by
  rintro ⟨i, hi, _, hnext⟩
  have hhead : L[0] = s := getElem_zero_of_head?_eq_some hs (by omega)
  have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, by omega⟩)
    (hnext.trans hhead.symm)
  exact Nat.succ_ne_zero i (congrArg Fin.val hinj)

private lemma existsUnique_consecInList_of_mem_ne_head {V : Type*} {L : List V}
    (hnd : L.Nodup) {s v : V} (hs : L.head? = some s) (hv : v ∈ L) (hvs : v ≠ s) :
    ∃! u : V, consecInList L u v := by
  classical
  have hv_lt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have hhead : L[0] = s := getElem_zero_of_head?_eq_some hs (by omega)
  have hv_pos : 0 < L.idxOf v := by
    by_contra h0
    have hidx0 : L.idxOf v = 0 := Nat.eq_zero_of_not_pos h0
    have heq : v = s := by
      rw [← List.getElem_idxOf hv_lt, ← hhead]
      congr 1
    exact hvs heq
  let i := L.idxOf v - 1
  have hi_succ : i + 1 = L.idxOf v := Nat.sub_add_cancel hv_pos
  have hi_lt : i + 1 < L.length := hi_succ ▸ hv_lt
  have hget_eq : L[i + 1] = v := by
    calc L[i + 1] = L[L.idxOf v] := by congr 1
      _ = v := List.getElem_idxOf hv_lt
  refine ⟨L[i], ⟨i, hi_lt, rfl, hget_eq⟩, ?_⟩
  rintro u' ⟨j, hj, rfl, hj_eq⟩
  have hj_succ : j + 1 = i + 1 := by
    have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j + 1, hj⟩)
      (a₂ := ⟨i + 1, hi_lt⟩) (hj_eq.trans hget_eq.symm)
    exact congrArg Fin.val hinj
  have hji : j = i := Nat.succ.inj hj_succ
  subst hji
  rfl

private lemma det_one_sub_eq_one_of_pos_lt {V K : Type*} [CommRing K] [IsDomain K] [Fintype V]
    [DecidableEq V] (G : Matrix V V K) (pos : V → ℕ)
    (hpos_lt : ∀ {v u : V}, G v u ≠ 0 → pos u < pos v) :
    (1 - G).det = 1 := by
  rw [Matrix.det_apply']
  have hdiag_zero : ∀ v : V, G v v = 0 := fun v ↦ by
    by_contra hne
    exact Nat.lt_irrefl (pos v) (hpos_lt hne)
  have hperm_zero : ∀ σ : Equiv.Perm V, σ ≠ 1 → (∏ v : V, (1 - G) (σ v) v) = 0 := by
    intro σ hσ
    by_contra hprod
    change (∏ v ∈ Finset.univ, (1 - G) (σ v) v) ≠ 0 at hprod
    rw [Finset.prod_ne_zero_iff] at hprod
    let S : Finset V := Finset.univ.filter fun v ↦ σ v ≠ v
    have hS_ne : S.Nonempty := by
      by_contra hEmpty
      apply hσ
      ext v
      by_contra hv
      exact hEmpty.elim ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨v₀, hv₀S, hv₀_max⟩ := S.exists_max_image pos hS_ne
    have hv₀_ne : σ v₀ ≠ v₀ := (Finset.mem_filter.mp hv₀S).2
    have hG_ne : G (σ v₀) v₀ ≠ 0 := by
      have hentry := hprod v₀ (Finset.mem_univ v₀)
      simpa [Matrix.sub_apply, Matrix.one_apply_ne hv₀_ne] using hentry
    have hσv₀_S : σ v₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hv₀_ne (σ.injective h)⟩
    exact (hv₀_max (σ v₀) hσv₀_S).not_gt (hpos_lt hG_ne)
  rw [Finset.sum_eq_single (1 : Equiv.Perm V)]
  · simp [Equiv.Perm.sign_one, hdiag_zero]
  · intro σ _ hσ
    rw [hperm_zero σ hσ, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ 1)).elim

/-- **Van der Woude nilpotent path witness and achievability**: over every field `K`, for any
finite digraph `D : Digraph V` and subsets `I, J : Finset V`, there exists a `D`-supported matrix
`G` with `(1 - G).det = 1` (built from a maximum vertex-disjoint `J`–`I` path family) such that
`((1 - G)⁻¹)_{I, J}` has exact rank `D.maxVertexDisjointPaths J I`. -/
theorem exists_supported_nilpotent_rank_inv_one_sub_eq {V K : Type*} [Field K] [Fintype V]
    [DecidableEq V] (D : Digraph V) (I J : Finset V) :
    ∃ G : Matrix V V K,
      D.IsMatrixSupported G ∧ (1 - G).det = 1 ∧
        (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank =
          D.maxVertexDisjointPaths J I := by
  classical
  -- Step 1: Extract a maximum vertex-disjoint `J`–`I` path family and define its arc matrix `G`.
  let k := D.maxVertexDisjointPaths J I
  obtain ⟨a, b, P, ha, hb, hpath, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I
  let G : Matrix V V K := Matrix.of fun v u ↦
    if ∃ r : Fin k, consecInList (P r).vertices u v then 1 else 0
  have hsupp : D.IsMatrixSupported G := by
    intro v u hnot
    change (if ∃ r : Fin k, consecInList (P r).vertices u v then (1 : K) else 0) = 0
    refine ite_eq_right_iff.mpr fun ⟨r, hr⟩ ↦ ?_
    exact (hnot (consecInList_adj (P r) hr)).elim
  -- Step 2: Order vertices by path index so every nonzero entry of `G` strictly increases `pos`.
  let pos : V → ℕ := fun v ↦
    if h : ∃ r : Fin k, v ∈ (P r).vertices then (P h.choose).vertices.idxOf v else 0
  have hpos_lt : ∀ {v u : V}, G v u ≠ 0 → pos u < pos v := by
    intro v u hne
    have hcon : ∃ r : Fin k, consecInList (P r).vertices u v := by
      by_contra hneg
      exact hne (by simp [G, hneg])
    rcases hcon with ⟨r, hr⟩
    have hu_ex : ∃ r' : Fin k, u ∈ (P r').vertices := ⟨r, consecInList_mem_left hr⟩
    have hv_ex : ∃ r' : Fin k, v ∈ (P r').vertices := ⟨r, consecInList_mem_right hr⟩
    have hu_ch : hu_ex.choose = r := by
      by_contra hne_r
      exact hdisj hne_r hu_ex.choose_spec (consecInList_mem_left hr)
    have hv_ch : hv_ex.choose = r := by
      by_contra hne_r
      exact hdisj hne_r hv_ex.choose_spec (consecInList_mem_right hr)
    have hpos_u : pos u = (P r).vertices.idxOf u := by
      simp only [pos, hu_ex, ↓reduceDIte]
      rw [hu_ch]
    have hpos_v : pos v = (P r).vertices.idxOf v := by
      simp only [pos, hv_ex, ↓reduceDIte]
      rw [hv_ch]
    rw [hpos_u, hpos_v]
    exact consecInList_idxOf_lt ((TauCeti.ArrowWalk.isPath_def _).mp (hpath r)) hr
  have hdet : (1 - G).det = 1 := det_one_sub_eq_one_of_pos_lt G pos hpos_lt
  have hdet_unit : IsUnit (1 - G).det := by rw [hdet]; exact isUnit_one
  -- Step 3: Path-indicator vectors satisfy `(1 - G) *ᵥ w s = Pi.single (a s) 1`.
  let w : Fin k → V → K := fun s v ↦ if v ∈ (P s).vertices then 1 else 0
  have hmulVec_w : ∀ s : Fin k, (1 - G) *ᵥ w s = Pi.single (a s) 1 := by
    intro s
    ext v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsum_eq : (∑ u : V, G v u * w s u) =
        ∑ u : V, if consecInList (P s).vertices u v then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hcon : consecInList (P s).vertices u v
      · have hu_mem : u ∈ (P s).vertices := consecInList_mem_left hcon
        have hex : ∃ r : Fin k, consecInList (P r).vertices u v := ⟨s, hcon⟩
        simp [G, w, hcon, hex, hu_mem]
      · by_cases hu_mem : u ∈ (P s).vertices
        · have hno_ex : ¬ ∃ r : Fin k, consecInList (P r).vertices u v := by
            rintro ⟨r, hr⟩
            have hrs : r = s := by
              by_contra hne
              exact hdisj hne (consecInList_mem_left hr) hu_mem
            exact hcon (hrs ▸ hr)
          simp [G, w, hcon, hno_ex]
        · simp [w, hcon, hu_mem]
    rw [hsum_eq]
    have hs_head : (P s).vertices.head? = some (a s) :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ (a s) (b s) (P s)
    have hs_nd : (P s).vertices.Nodup := (TauCeti.ArrowWalk.isPath_def _).mp (hpath s)
    by_cases hv_mem : v ∈ (P s).vertices
    · by_cases hva : v = a s
      · subst hva
        have hsum0 : (∑ u : V, if consecInList (P s).vertices u (a s) then (1 : K) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦
            (not_consecInList_head hs_nd hs_head u h).elim
        simp [w, hv_mem, hsum0]
      · obtain ⟨u₀, hu₀, hu₀_uniq⟩ :=
          existsUnique_consecInList_of_mem_ne_head hs_nd hs_head hv_mem hva
        have hsum1 : (∑ u : V, if consecInList (P s).vertices u v then (1 : K) else 0) = 1 := by
          rw [Finset.sum_eq_single u₀]
          · simp [hu₀]
          · intro u _ hun
            exact ite_eq_right_iff.mpr fun h ↦ (hun (hu₀_uniq u h)).elim
          · intro hnot
            exact (hnot (Finset.mem_univ u₀)).elim
        simp [w, hv_mem, hsum1, hva]
    · have ha_mem : a s ∈ (P s).vertices :=
        @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ (a s) (b s) (P s)
      have hva : v ≠ a s := fun h ↦ hv_mem (h ▸ ha_mem)
      have hsum0 : (∑ u : V, if consecInList (P s).vertices u v then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hv_mem (consecInList_mem_right h)).elim
      simp [w, hv_mem, hsum0, hva]
  -- Step 4: Extract the `k × k` identity submatrix at `(b r, a s)` and combine with upper bound.
  have hinv_entry : ∀ r s : Fin k, ((1 - G)⁻¹) (b r) (a s) = if r = s then 1 else 0 := by
    intro r s
    have hcol : ((1 - G)⁻¹).col (a s) = w s := by
      rw [← Matrix.mulVec_single_one, ← hmulVec_w s, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
    have hval := congrFun hcol (b r)
    change ((1 - G)⁻¹) (b r) (a s) = w s (b r) at hval
    rw [hval]
    have hbr_mem : b r ∈ (P r).vertices :=
      @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ (a r) (b r) (P r)
    by_cases hrs : r = s
    · subst hrs
      simp [w, hbr_mem]
    · have hnot : b r ∉ (P s).vertices := fun hmem ↦ hdisj hrs hbr_mem hmem
      simp [w, hrs, hnot]
  have hsub_id :
      (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix
          (fun r : Fin k ↦ ⟨b r, hb r⟩) (fun s : Fin k ↦ ⟨a s, ha s⟩) =
        (1 : Matrix (Fin k) (Fin k) K) := by
    ext r s
    simp [Matrix.submatrix_apply, hinv_entry r s, Matrix.one_apply]
  have hge : k ≤ (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank := by
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = (1 : Matrix (Fin k) (Fin k) K).rank := Matrix.rank_one.symm
      _ = ((((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix
            (fun r : Fin k ↦ ⟨b r, hb r⟩) (fun s : Fin k ↦ ⟨a s, ha s⟩)).rank := by
          rw [hsub_id]
      _ ≤ (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank :=
          Matrix.rank_submatrix_le _ _ _
  have hle : (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank ≤ k :=
    rank_inv_one_sub_submatrix_le hsupp hdet_unit I J
  exact ⟨G, hsupp, hdet, le_antisymm hle hge⟩

end NilpotentWitness

section GenericRank

private lemma rank_inv_submatrix_eq_rank_adjugate_submatrix {V K : Type*} [Field K] [Fintype V]
    [DecidableEq V] {M : Matrix V V K} (hM : IsUnit M.det) (I J : Finset V) :
    ((M⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank =
      (M.adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank := by
  rw [Matrix.nonsing_inv_apply M hM, Matrix.submatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _
    ((Units.isUnit (hM.unit⁻¹ : Kˣ)).mem_nonZeroDivisors)

private lemma map_eval_one_sub_symbolicAdjMatrix {V K : Type*} [CommRing K] [DecidableEq V]
    (D : Digraph V) (x : {e : V × V // D.Adj e.1 e.2} → K) :
    (1 - D.symbolicAdjMatrix K).map (MvPolynomial.eval x) = 1 - D.arcWeightMatrix x := by
  ext i j
  have hmap := congrFun (congrFun (D.map_eval_symbolicAdjMatrix K x) i) j
  simp only [Matrix.map_apply] at hmap
  simp [Matrix.sub_apply, Matrix.one_apply, hmap]

private lemma exists_eval_det_one_and_adjugate_minor_ne_zero {V K : Type*} [Field K] [Fintype V]
    [DecidableEq V] (D : Digraph V) (I J : Finset V) :
    ∃ (x₀ : {e : V × V // D.Adj e.1 e.2} → K)
      (r : Fin (D.maxVertexDisjointPaths J I) ↪ I)
      (c : Fin (D.maxVertexDisjointPaths J I) ↪ J),
      MvPolynomial.eval x₀ (1 - D.symbolicAdjMatrix K).det = 1 ∧
        MvPolynomial.eval x₀
          (((1 - D.symbolicAdjMatrix K).adjugate.submatrix (fun i : I ↦ i.val)
            (fun j : J ↦ j.val)).submatrix r c).det ≠ 0 := by
  obtain ⟨G₀, hsupp₀, hdet₀, hrank₀⟩ :=
    D.exists_supported_nilpotent_rank_inv_one_sub_eq (K := K) I J
  obtain ⟨x₀, hx₀⟩ := exists_arcWeightMatrix_eq_of_isMatrixSupported hsupp₀
  let A : Matrix V V (MvPolynomial {e : V × V // D.Adj e.1 e.2} K) := 1 - D.symbolicAdjMatrix K
  have hA_eval : A.map (MvPolynomial.eval x₀) = 1 - G₀ := by
    rw [map_eval_one_sub_symbolicAdjMatrix, hx₀]
  have hdet₀_unit : IsUnit (1 - G₀).det := by rw [hdet₀]; exact isUnit_one
  have hrank_adj₀ :
      ((A.adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).map
          (MvPolynomial.eval x₀)).rank = D.maxVertexDisjointPaths J I := by
    rw [← Matrix.submatrix_map, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      RingHom.mapMatrix_apply, hA_eval, ← rank_inv_submatrix_eq_rank_adjugate_submatrix hdet₀_unit]
    exact hrank₀
  obtain ⟨r, c, hminor₀⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank_adj₀.ge
  refine ⟨x₀, r, c, ?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, hA_eval, hdet₀]
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map]
    exact hminor₀

/-- **Van der Woude symbolic generic rank theorem over the rational function field**: over the
field of fractions of `MvPolynomial {e : V × V // D.Adj e.1 e.2} K`, the matrix
`1 - D.symbolicAdjMatrix K` is nonsingular and the transfer submatrix `((1 - S)⁻¹)_{I, J}` has
rank equal to `D.maxVertexDisjointPaths J I`. -/
theorem rank_inv_one_sub_symbolicAdjMatrix_eq {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    (D : Digraph V) (I J : Finset V) :
    let L := FractionRing (MvPolynomial {e : V × V // D.Adj e.1 e.2} K)
    let S : Matrix V V L := (D.symbolicAdjMatrix K).map
      (algebraMap (MvPolynomial {e : V × V // D.Adj e.1 e.2} K) L)
    IsUnit (1 - S).det ∧
      (((1 - S)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank =
        D.maxVertexDisjointPaths J I := by
  classical
  intro L S
  let R := MvPolynomial {e : V × V // D.Adj e.1 e.2} K
  let ι : R →+* L := algebraMap R L
  let A : Matrix V V R := 1 - D.symbolicAdjMatrix K
  obtain ⟨x₀, r, c, hAdet_eval, hminor_eval⟩ :=
    exists_eval_det_one_and_adjugate_minor_ne_zero (K := K) D I J
  have hAdet_ne : A.det ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hAdet_eval
    exact zero_ne_one hAdet_eval
  let m : R := ((A.adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix r c).det
  have hm_ne : m ≠ 0 := fun h ↦ by
    dsimp [m, A] at h
    rw [h, map_zero] at hminor_eval
    exact hminor_eval rfl
  have hinj : Function.Injective ι := IsFractionRing.injective R L
  have hS_eq : 1 - S = A.map ι := by
    ext i j
    simp [S, A, Matrix.sub_apply, Matrix.one_apply]
    rfl
  have hS_det_ne : (1 - S).det ≠ 0 := by
    rw [hS_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff ι hinj).mpr hAdet_ne
  have hS_det : IsUnit (1 - S).det := hS_det_ne.isUnit
  have hS_supp : D.IsMatrixSupported S := (D.isMatrixSupported_symbolicAdjMatrix K).map ι.map_zero
  have hle : (((1 - S)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank ≤
      D.maxVertexDisjointPaths J I :=
    rank_inv_one_sub_submatrix_le hS_supp hS_det I J
  have hminor_L :
      ((((1 - S).adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix r c)).det ≠
        0 := by
    have h_eq :
        ((1 - S).adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix r c =
          ((A.adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix r c).map ι := by
      rw [hS_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
        Matrix.submatrix_map, Matrix.submatrix_map]
    rw [h_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff ι hinj).mpr hm_ne
  have hge : D.maxVertexDisjointPaths J I ≤
      (((1 - S)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank := by
    rw [rank_inv_submatrix_eq_rank_adjugate_submatrix hS_det]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hminor_L⟩
  exact ⟨hS_det, le_antisymm hle hge⟩

/-- **Van der Woude polynomial generic rank theorem** (`Finset` form): over any field `K` (finite
or infinite), there exists a nonzero multivariate polynomial `g` in the arc indeterminates of `D`
such that for every arc-weight evaluation `x` where `MvPolynomial.eval x g ≠ 0`,
`1 - arcWeightMatrix x` is invertible and `((1 - arcWeightMatrix x)⁻¹)_{I, J}` has exact rank
`D.maxVertexDisjointPaths J I`. -/
theorem exists_poly_ne_zero_rank_inv_one_sub_eq {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    (D : Digraph V) (I J : Finset V) :
    ∃ g : MvPolynomial {e : V × V // D.Adj e.1 e.2} K, g ≠ 0 ∧
      ∀ x : {e : V × V // D.Adj e.1 e.2} → K, MvPolynomial.eval x g ≠ 0 →
        IsUnit (1 - D.arcWeightMatrix x).det ∧
          (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank =
            D.maxVertexDisjointPaths J I := by
  classical
  let R := MvPolynomial {e : V × V // D.Adj e.1 e.2} K
  let A : Matrix V V R := 1 - D.symbolicAdjMatrix K
  obtain ⟨x₀, r, c, hAdet₀, hminor₀⟩ :=
    exists_eval_det_one_and_adjugate_minor_ne_zero (K := K) D I J
  let m : R := ((A.adjugate.submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix r c).det
  let g : R := A.det * m
  have heval_m : ∀ x : {e : V × V // D.Adj e.1 e.2} → K,
      MvPolynomial.eval x m =
        (((1 - D.arcWeightMatrix x).adjugate.submatrix (fun i : I ↦ i.val)
          (fun j : J ↦ j.val)).submatrix r c).det := by
    intro x
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map,
      ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
      map_eval_one_sub_symbolicAdjMatrix]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hev_g₀ : MvPolynomial.eval x₀ g = MvPolynomial.eval x₀ A.det * MvPolynomial.eval x₀ m :=
      map_mul _ _ _
    rw [hAdet₀, one_mul] at hev_g₀
    have hg0' : MvPolynomial.eval x₀ g = 0 := by rw [hg0, map_zero]
    exact hminor₀ (hev_g₀.symm.trans hg0')
  refine ⟨g, hg_ne, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  have hdet_ne : MvPolynomial.eval x A.det ≠ 0 := left_ne_zero_of_mul hx
  have hm_ne : MvPolynomial.eval x m ≠ 0 := right_ne_zero_of_mul hx
  have hdet_x : IsUnit (1 - D.arcWeightMatrix x).det := by
    rw [← map_eval_one_sub_symbolicAdjMatrix D x, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet_ne.isUnit
  have hle : (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val)
      (fun j : J ↦ j.val)).rank ≤ D.maxVertexDisjointPaths J I :=
    rank_inv_one_sub_submatrix_le (D.isMatrixSupported_arcWeightMatrix x) hdet_x I J
  have hge : D.maxVertexDisjointPaths J I ≤
      (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank := by
    rw [rank_inv_submatrix_eq_rank_adjugate_submatrix hdet_x]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨r, c, by rwa [← heval_m x]⟩
  exact ⟨hdet_x, le_antisymm hle hge⟩

/-- **Van der Woude polynomial generic rank theorem** (`Embedding` form): for injective embeddings
`ιI : α ↪ V` and `ιJ : β ↪ V`, there exists a nonzero polynomial `g` in the arc indeterminates of
`D` such that whenever `MvPolynomial.eval x g ≠ 0`, `1 - D.arcWeightMatrix x` is invertible and
`((1 - D.arcWeightMatrix x)⁻¹).submatrix ιI ιJ` has rank
`D.maxVertexDisjointPaths (univ.image ιJ) (univ.image ιI)`. -/
theorem exists_poly_ne_zero_rank_inv_one_sub_embedding_eq {V K α β : Type*} [Field K] [Fintype V]
    [DecidableEq V] [Fintype α] [Fintype β] (D : Digraph V) (ιI : α ↪ V) (ιJ : β ↪ V) :
    ∃ g : MvPolynomial {e : V × V // D.Adj e.1 e.2} K, g ≠ 0 ∧
      ∀ x : {e : V × V // D.Adj e.1 e.2} → K, MvPolynomial.eval x g ≠ 0 →
        IsUnit (1 - D.arcWeightMatrix x).det ∧
          (((1 - D.arcWeightMatrix x)⁻¹).submatrix ιI ιJ).rank =
            D.maxVertexDisjointPaths (Finset.univ.image ιJ) (Finset.univ.image ιI) := by
  obtain ⟨g, hg_ne, hg⟩ := D.exists_poly_ne_zero_rank_inv_one_sub_eq (K := K)
    (Finset.univ.image ιI) (Finset.univ.image ιJ)
  refine ⟨g, hg_ne, fun x hx ↦ ?_⟩
  obtain ⟨hdet, hrank⟩ := hg x hx
  rw [rank_submatrix_embedding_eq_image]
  exact ⟨hdet, hrank⟩

end GenericRank

section Witnesses

private lemma maxVertexDisjointPaths_le_one_of_zero_only_to_one {D : Digraph (Fin 4)}
    (h0 : ∀ v : Fin 4, D.Adj 0 v → v = 1) :
    D.maxVertexDisjointPaths {0, 1} {2, 3} ≤ 1 := by
  refine (D.maxVertexDisjointPaths_le_card_of_separator (X := {1}) fun j hj i hi hreach ↦ ?_
    ).trans_eq (Finset.card_singleton 1)
  obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp hreach
  have hj_or : j = 0 ∨ j = 1 := by simpa using hj
  rcases hj_or with rfl | rfl
  · have h0not : (0 : Fin 4) ≠ i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    have hwalk0 : ∀ {u : Fin 4} (q : TauCeti.ArrowWalk D.AdjHom 0 u),
        (∀ v ∈ q.vertices, v ∉ (({1} : Finset (Fin 4)) : Set (Fin 4))) → u = 0 := by
      intro u q hq
      induction q with
      | nil => rfl
      | @cons a b q' e ih =>
        have ha0 : a = 0 := ih fun v hv ↦ hq v <| by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
          exact List.mem_append_left _ hv
        subst ha0
        have hb1 : b = 1 := h0 b e.down
        subst hb1
        exact absurd (hq 1 (by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
          simp)) (by simp)
    exact h0not (hwalk0 p hp).symm
  · exact hp 1 (@Quiver.Path.start_mem_vertices _ ⟨D.AdjHom⟩ _ _ p) (by simp)

private lemma one_sub_mul_one_add_of_mul_self_eq_zero {R : Type*} [Ring R] {g : R}
    (hg : g * g = 0) : (1 - g) * (1 + g) = 1 := by
  calc (1 - g) * (1 + g) = 1 * (1 + g) - g * (1 + g) := sub_mul 1 g (1 + g)
    _ = 1 + g - (g + g * g) := by rw [one_mul, mul_add, mul_one]
    _ = 1 := by rw [hg, add_zero, add_sub_cancel_right]

/-- **Positive cyclic `Fin 4` witness**: on the cyclic digraph `D` on `Fin 4` with directed arcs
`0 → 1`, `1 → 0`, `1 → 2`, `1 → 3`, `2 → 3`, `J = {0, 1}`, and `I = {2, 3}`, vertex `1` forms a
size-`1` bottleneck (`D.maxVertexDisjointPaths J I = 1 < 2`), and over any field `K` a concrete
arc-weight realization gives invertible `1 - D.arcWeightMatrix x` and exact rank `1`. -/
theorem exists_fin_four_cyclic_rank_inv_one_sub_eq_maxVertexDisjointPaths (K : Type*) [Field K] :
    ∃ (D : Digraph (Fin 4)) (I J : Finset (Fin 4))
      (x : {e : Fin 4 × Fin 4 // D.Adj e.1 e.2} → K),
      D.Adj 0 1 ∧ D.Adj 1 0 ∧
      D.maxVertexDisjointPaths J I = 1 ∧
      IsUnit (1 - D.arcWeightMatrix x).det ∧
      (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank =
        D.maxVertexDisjointPaths J I := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
  let J : Finset (Fin 4) := {0, 1}
  let I : Finset (Fin 4) := {2, 3}
  have hmax : D.maxVertexDisjointPaths J I = 1 := by
    have hle : D.maxVertexDisjointPaths J I ≤ 1 := by
      refine maxVertexDisjointPaths_le_one_of_zero_only_to_one fun v hv ↦ ?_
      rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hge : 1 ≤ D.maxVertexDisjointPaths J I := by
      rw [D.le_maxVertexDisjointPaths_iff]
      let p : TauCeti.ArrowWalk D.AdjHom (1 : Fin 4) 2 :=
        (TauCeti.ArrowWalk.nil (1 : Fin 4)).cons
          (PLift.up (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) : D.AdjHom 1 2)
      refine ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ p, fun _ ↦ by simp [J], fun _ ↦ by simp [I],
        fun _ ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
      rw [TauCeti.ArrowWalk.isPath_def]
      change ([1, 2] : List (Fin 4)).Nodup
      decide
    omega
  let G : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then 2
    else if i = 2 ∧ j = 1 then 1
    else if i = 3 ∧ j = 1 then 1
    else if i = 3 ∧ j = 2 then 1
    else 0
  have hsupp : D.IsMatrixSupported G := by
    intro i j hnot
    fin_cases i <;> fin_cases j <;> simp [D] at hnot <;> simp [G]
  let x : {e : Fin 4 × Fin 4 // D.Adj e.1 e.2} → K := fun e ↦ G e.val.2 e.val.1
  have hxG : D.arcWeightMatrix x = G := by
    ext i j
    by_cases h : D.Adj j i
    · simp [x, h]
    · simp [h, hsupp.eq_zero h]
  let M : Matrix (Fin 4) (Fin 4) K := 1 - G
  let Minv : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => -2
    | 1, 0 => -1
    | 1, 1 => -1
    | 2, 0 => -1
    | 2, 1 => -1
    | 2, 2 => 1
    | 3, 0 => -2
    | 3, 1 => -2
    | 3, 2 => 1
    | 3, 3 => 1
    | _, _ => 0
  have hmul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, G, Minv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring
  have hdet_unit : IsUnit M.det := Matrix.isUnit_det_of_right_inverse hmul
  have hMinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hmul
  have hle : (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val)
      (fun j : J ↦ j.val)).rank ≤ 1 := by
    rw [hxG]
    exact (rank_inv_one_sub_submatrix_le hsupp hdet_unit I J).trans_eq hmax
  have hge : 1 ≤ (((1 - D.arcWeightMatrix x)⁻¹).submatrix (fun i : I ↦ i.val)
      (fun j : J ↦ j.val)).rank := by
    rw [hxG]
    have hminor :
        ((((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix
          (fun _ : Fin 1 ↦ (⟨2, by simp [I]⟩ : I))
          (fun _ : Fin 1 ↦ (⟨0, by simp [J]⟩ : J))).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change M⁻¹ 2 0 ≠ 0
      rw [hMinv]
      simp [Minv]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨⟨fun _ ↦ ⟨2, by simp [I]⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
       ⟨fun _ ↦ ⟨0, by simp [J]⟩, fun a b _ ↦ Subsingleton.elim a b⟩, hminor⟩
  refine ⟨D, I, J, x, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), hmax, ?_, ?_⟩
  · simpa [hxG] using hdet_unit
  · rw [hmax]
    exact le_antisymm hle hge

/-- **Accidental-cancellation sharpness witness on `Fin 4`**: on the complete directed bipartite
graph from `J = {0, 1}` to `I = {2, 3}`, `D.maxVertexDisjointPaths J I = 2`, yet assigning unit
weight `1` to all four arcs yields a `D`-supported matrix `G` with `(1 - G).det = 1` whose
transfer submatrix `((1 - G)⁻¹)_{I, J}` collapses to rank `1 < 2`. -/
theorem exists_fin_four_supported_rank_lt_maxVertexDisjointPaths (K : Type*) [Field K] :
    ∃ (D : Digraph (Fin 4)) (I J : Finset (Fin 4)) (G : Matrix (Fin 4) (Fin 4) K),
      D.IsMatrixSupported G ∧ (1 - G).det = 1 ∧
      (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank <
        D.maxVertexDisjointPaths J I := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)⟩
  let J : Finset (Fin 4) := {0, 1}
  let I : Finset (Fin 4) := {2, 3}
  have hmax : D.maxVertexDisjointPaths J I = 2 := by
    have hle : D.maxVertexDisjointPaths J I ≤ 2 :=
      (D.maxVertexDisjointPaths_le_card_left J I).trans_eq (by decide)
    have hge : 2 ≤ D.maxVertexDisjointPaths J I := by
      rw [D.le_maxVertexDisjointPaths_iff]
      let a : Fin 2 → Fin 4 := ![0, 1]
      let b : Fin 2 → Fin 4 := ![2, 3]
      let p0 : TauCeti.ArrowWalk D.AdjHom (a 0) (b 0) :=
        (TauCeti.ArrowWalk.nil 0).cons (PLift.up ⟨Or.inl rfl, Or.inl rfl⟩ : D.AdjHom 0 2)
      let p1 : TauCeti.ArrowWalk D.AdjHom (a 1) (b 1) :=
        (TauCeti.ArrowWalk.nil 1).cons (PLift.up ⟨Or.inr rfl, Or.inr rfl⟩ : D.AdjHom 1 3)
      let P : ∀ i : Fin 2, TauCeti.ArrowWalk D.AdjHom (a i) (b i)
        | 0 => p0
        | 1 => p1
      refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a, J],
        fun i ↦ by fin_cases i <;> simp [b, I], fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> rw [TauCeti.ArrowWalk.isPath_def]
        · change ([0, 2] : List (Fin 4)).Nodup; decide
        · change ([1, 3] : List (Fin 4)).Nodup; decide
      · fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · intro v hv0 hv1
          change v ∈ ([0, 2] : List (Fin 4)) at hv0
          change v ∈ ([1, 3] : List (Fin 4)) at hv1
          fin_cases v <;> simp_all
        · intro v hv0 hv1
          change v ∈ ([1, 3] : List (Fin 4)) at hv0
          change v ∈ ([0, 2] : List (Fin 4)) at hv1
          fin_cases v <;> simp_all
        · exact (hij rfl).elim
    omega
  let G : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
    if (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3) then 1 else 0
  have hsupp : D.IsMatrixSupported G := fun i j hnot ↦ by
    change (if (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3) then (1 : K) else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hG2 : G * G = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_four]
  have hmul : (1 - G) * (1 + G) = 1 := one_sub_mul_one_add_of_mul_self_eq_zero hG2
  have hdet : (1 - G).det = 1 := by
    rw [Matrix.det_succ_row_zero]
    simp [G, Matrix.det_fin_three, Matrix.one_apply]
  have hinv : (1 - G)⁻¹ = 1 + G := Matrix.inv_eq_right_inv hmul
  have hsub_all_one :
      (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)) =
        Matrix.vecMulVec (fun _ : I ↦ (1 : K)) (fun _ : J ↦ (1 : K)) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [hinv]
    fin_cases i <;> fin_cases j <;> simp [I] at hi <;> simp [J] at hj <;>
      simp [G, Matrix.vecMulVec]
  have hrank_le :
      (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank ≤ 1 := by
    rw [hsub_all_one]
    exact Matrix.rank_vecMulVec_le _ _
  refine ⟨D, I, J, G, hsupp, hdet, ?_⟩
  omega

/-- **Support-hypothesis sharpness witness on `Fin 4`**: on the bottleneck digraph
`0 → 1, 1 → 2, 1 → 3` with `J = {0, 1}` and `I = {2, 3}`, `D.maxVertexDisjointPaths J I = 1`,
yet adding an off-support arc weight `G 3 0 = 1` (violating `D.IsMatrixSupported G`) gives a
matrix with `(1 - G).det = 1` whose transfer rank is `2 > 1 = D.maxVertexDisjointPaths J I`. -/
theorem exists_fin_four_unsupported_rank_gt_maxVertexDisjointPaths (K : Type*) [Field K] :
    ∃ (D : Digraph (Fin 4)) (I J : Finset (Fin 4)) (G : Matrix (Fin 4) (Fin 4) K),
      ¬ D.IsMatrixSupported G ∧ IsUnit (1 - G).det ∧
      D.maxVertexDisjointPaths J I <
        (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3)⟩
  let J : Finset (Fin 4) := {0, 1}
  let I : Finset (Fin 4) := {2, 3}
  have hmax : D.maxVertexDisjointPaths J I ≤ 1 := by
    refine maxVertexDisjointPaths_le_one_of_zero_only_to_one fun v hv ↦ ?_
    rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  let G : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ match i, j with
    | 2, 1 => 1
    | 3, 0 => 1
    | _, _ => 0
  have hnot_supp : ¬ D.IsMatrixSupported G := by
    intro hsupp
    have h0 : G 3 0 = 0 := hsupp 3 0 (by simp [D])
    simp [G] at h0
  have hG2 : G * G = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_four]
  have hmul : (1 - G) * (1 + G) = 1 := one_sub_mul_one_add_of_mul_self_eq_zero hG2
  have hdet_unit : IsUnit (1 - G).det := Matrix.isUnit_det_of_right_inverse hmul
  have hinv : (1 - G)⁻¹ = 1 + G := Matrix.inv_eq_right_inv hmul
  let eI : Fin 2 ≃ I :=
    { toFun
        | 0 => ⟨2, by simp [I]⟩
        | 1 => ⟨3, by simp [I]⟩
      invFun x := if x.val = 2 then 0 else 1
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by
        rcases x with ⟨x, hx⟩
        fin_cases x <;> simp [I] at hx ⊢ }
  let eJ : Fin 2 ≃ J :=
    { toFun
        | 0 => ⟨0, by simp [J]⟩
        | 1 => ⟨1, by simp [J]⟩
      invFun x := if x.val = 0 then 0 else 1
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by
        rcases x with ⟨x, hx⟩
        fin_cases x <;> simp [J] at hx ⊢ }
  have hsub_det :
      ((((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).submatrix eI eJ).det ≠
        0 := by
    rw [Matrix.det_fin_two, hinv]
    simp [G, eI, eJ]
  have hrank2 :
      (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank = 2 := by
    rw [← Matrix.rank_submatrix _ eI eJ, Matrix.rank_of_det_ne_zero hsub_det, Fintype.card_fin]
  refine ⟨D, I, J, G, hnot_supp, hdet_unit, ?_⟩
  omega

end Witnesses

end Digraph
