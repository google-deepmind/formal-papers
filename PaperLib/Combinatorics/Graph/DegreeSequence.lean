/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Multigraph Degree Sequences and Hakimi's Realization Theorem

This module characterizes the degree sequences of finite-edge loopless multigraphs on a finite
vertex type `V`, proving Hakimi's 1962 realization theorem: a sequence `d : V → ℕ` is the degree
sequence of a loopless multigraph with finitely many edges if and only if `∑ v, d v` is even and
`2 * d v ≤ ∑ u, d u` (equivalently `d v ≤ ∑ u ∈ Finset.univ.erase v, d u`) for every `v : V`.

We also construct the canonical loopless multigraph `Graph.ofAdjMultiplicity A` associated to any
adjacency multiplicity function `A : V → V → ℕ` (with `min (A x y) (A y x)` parallel edges
between distinct vertices `x ≠ y`), compute its vertex degrees `∑ y, A x y` when `A` is symmetric
and zero-diagonal, and include concrete realizable and non-realizable examples on `Fin 3`.

## Main declarations

* `Graph.IsMultigraphDegreeSeq`, `Graph.isMultigraphDegreeSeq_def`,
  `Graph.isMultigraphDegreeSeq_iff_exists`: predicate characterizing degree sequences realized by
  finite-edge loopless multigraphs on `V` with edge type `Sym2 V × ℕ`.
* `Graph.isMultigraphDegreeSeq_comp_equiv`, `Graph.IsMultigraphDegreeSeq.comp_equiv`: invariance
  of multigraph realizability under vertex relabeling bijections.
* `Graph.IsMultigraphDegreeSeq.even_sum`, `Graph.IsMultigraphDegreeSeq.two_mul_le_sum`,
  `Graph.IsMultigraphDegreeSeq.le_sum_erase`: parity and dominance necessary conditions derived
  from Euler's handshaking identity (`Graph.sum_degree_eq_two_mul_ncard_edgeSet`).
* `Graph.ofAdjMultiplicity`, `Graph.vertexSet_ofAdjMultiplicity`,
  `Graph.isLink_ofAdjMultiplicity_iff`, `Graph.mem_edgeSet_ofAdjMultiplicity_iff`,
  `Graph.ofAdjMultiplicity_loopless`, `Graph.finite_edgeSet_ofAdjMultiplicity`,
  `Graph.degree_ofAdjMultiplicity`, `Graph.isMultigraphDegreeSeq_sum_of_symm_zero_diag`:
  canonical loopless multigraph induced by an adjacency multiplicity function `A : V → V → ℕ`.
* `Graph.isMultigraphDegreeSeq_iff`, `Graph.isMultigraphDegreeSeq_iff_le_sum_erase`,
  `Graph.isMultigraphDegreeSeq_iff_exists_adj`, `Graph.isMultigraphDegreeSeq_const_iff`:
  Hakimi's multigraph degree sequence theorem (1962) and regular-sequence specialization.
* `Graph.isMultigraphDegreeSeq_fin3_const_two`, `Graph.not_isMultigraphDegreeSeq_fin3_odd`,
  `Graph.not_isMultigraphDegreeSeq_fin3_heavy`: concrete realizable and non-realizable examples
  on `Fin 3`.

## References

* Levent Ali Mengütürk, *From Triangular Array Progression to Near-Log-Concave State
  Transitions*, arXiv:2608.03956 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph Sym2

namespace Graph

/-! ### Multigraph Degree Sequences, Relabeling Invariance, and Necessary Conditions -/

section DegreeSeqBasic

variable {V W : Type*}

/-- A sequence `d : V → ℕ` is a *multigraph degree sequence* if there exists a loopless
multigraph `G` with vertex set `Set.univ`, finite edge set `E(G)`, and vertex degrees
`G.degree v = d v` for all `v : V`. -/
@[expose] def IsMultigraphDegreeSeq (d : V → ℕ) : Prop :=
  ∃ G : Graph V (Sym2 V × ℕ),
    G.Loopless ∧ V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v

/-- Unfolding characterization of `Graph.IsMultigraphDegreeSeq`. -/
theorem isMultigraphDegreeSeq_def (d : V → ℕ) :
    IsMultigraphDegreeSeq d ↔
      ∃ G : Graph V (Sym2 V × ℕ),
        G.Loopless ∧ V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v := Iff.rfl

/-- Characterization of `Graph.IsMultigraphDegreeSeq` by existence of a realizing loopless
multigraph. -/
theorem isMultigraphDegreeSeq_iff_exists (d : V → ℕ) :
    IsMultigraphDegreeSeq d ↔
      ∃ G : Graph V (Sym2 V × ℕ),
        G.Loopless ∧ V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v := Iff.rfl

private def relabelSym2Graph (e : V ≃ W)
    (G : Graph W (Sym2 W × ℕ)) : Graph V (Sym2 V × ℕ) where
  vertexSet := Set.univ
  edgeSet := {p | (Sym2.map e p.1, p.2) ∈ E(G)}
  IsLink p x y := G.IsLink (Sym2.map e p.1, p.2) (e x) (e y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.left_eq_or_eq h2 with h | h
    · exact Or.inl (e.injective h)
    · exact Or.inr (e.injective h)
  edge_mem_iff_exists_isLink p := by
    refine ⟨fun hp ↦ ?_, fun ⟨x, y, hxy⟩ ↦ hxy.edge_mem⟩
    obtain ⟨x', y', hxy⟩ := exists_isLink_of_mem_edgeSet hp
    refine ⟨e.symm x', e.symm y', ?_⟩
    simpa only [Equiv.apply_symm_apply] using hxy
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private theorem relabel_isMultigraphDegreeSeq (e : V ≃ W) {d : W → ℕ}
    (hd : IsMultigraphDegreeSeq d) : IsMultigraphDegreeSeq (d ∘ e) := by
  obtain ⟨G, hloop, hV, hE, hdeg⟩ := hd
  let G' := relabelSym2Graph e G
  have hloop' : G'.Loopless := ⟨fun p x hx ↦
    hloop.not_isLoopAt (Sym2.map e p.1, p.2) (e x) hx⟩
  have hinj : Function.Injective (fun p : Sym2 V × ℕ ↦ (Sym2.map e p.1, p.2)) := by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ h.2
    have hq := congrArg (Sym2.map e.symm) h.1
    simpa only [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id', id_eq] using hq
  have hE' : E(G').Finite := hE.preimage hinj.injOn
  let Φ : G'.Iso G :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨e v.val, hV.symm ▸ Set.mem_univ (e v.val)⟩
          invFun := fun w ↦ ⟨e.symm w.val, Set.mem_univ _⟩
          left_inv := fun v ↦ by ext; simp
          right_inv := fun w ↦ by ext; simp }
      edgeEquiv :=
        { toFun := fun p ↦ ⟨(Sym2.map e p.val.1, p.val.2), p.property⟩
          invFun := fun q ↦ ⟨(Sym2.map e.symm q.val.1, q.val.2), by
            change (Sym2.map e (Sym2.map e.symm q.val.1), q.val.2) ∈ E(G)
            rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id]
            exact q.property⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext (by
            change Sym2.map e.symm (Sym2.map e p.val.1) = p.val.1
            rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id_eq]) rfl)
          right_inv := fun q ↦ Subtype.ext (Prod.ext (by
            change Sym2.map e (Sym2.map e.symm q.val.1) = q.val.1
            rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id_eq]) rfl) }
      map_isLink_iff := fun _ _ _ ↦ Iff.rfl }
  refine ⟨G', hloop', rfl, hE', fun v ↦ ?_⟩
  have hiso := Φ.degree_eq ⟨v, Set.mem_univ v⟩
  exact hiso.symm.trans (hdeg (e v))

/-- Relabeling vertices along a bijection preserves and reflects multigraph realizability of a
degree sequence. -/
theorem isMultigraphDegreeSeq_comp_equiv (e : V ≃ W) (d : W → ℕ) :
    IsMultigraphDegreeSeq (d ∘ e) ↔ IsMultigraphDegreeSeq d := by
  refine ⟨fun h ↦ ?_, relabel_isMultigraphDegreeSeq e⟩
  have h' := relabel_isMultigraphDegreeSeq e.symm h
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h'

/-- Dot-notation form of vertex-relabeling invariance for `Graph.IsMultigraphDegreeSeq`. -/
theorem IsMultigraphDegreeSeq.comp_equiv {d : W → ℕ}
    (hd : IsMultigraphDegreeSeq d) (e : V ≃ W) : IsMultigraphDegreeSeq (d ∘ e) :=
  (isMultigraphDegreeSeq_comp_equiv e d).mpr hd

/-- For a finite-edge multigraph `G` with `V(G) = Set.univ` on a `Fintype` vertex type `V`,
the sum of vertex degrees equals `2 * E(G).ncard`. -/
theorem sum_degree_eq_two_mul_ncard_edgeSet_of_vertexSet_univ {β : Type*} [Fintype V]
    {G : Graph V β} (hV : V(G) = Set.univ) (hE : E(G).Finite) :
    ∑ v : V, G.degree v = 2 * E(G).ncard := by
  classical
  have : Finite E(G) := hE.to_subtype
  let e : V ≃ V(G) :=
    { toFun := fun v ↦ ⟨v, hV.symm ▸ Set.mem_univ v⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext rfl }
  have hsum : ∑ v : V, G.degree v = ∑ x : V(G), G.degree x.val :=
    Equiv.sum_comp e (fun x : V(G) ↦ G.degree x.val)
  rw [hsum, G.sum_degree_eq_two_mul_ncard_edgeSet]

/-- Every multigraph-realizable degree sequence on a finite vertex type has even sum. -/
theorem IsMultigraphDegreeSeq.even_sum [Fintype V] {d : V → ℕ}
    (hd : IsMultigraphDegreeSeq d) : Even (∑ v, d v) := by
  obtain ⟨G, _, hV, hE, hdeg⟩ := hd
  have hsum : ∑ v, d v = ∑ v, G.degree v := Finset.sum_congr rfl fun v _ ↦ (hdeg v).symm
  rw [hsum, sum_degree_eq_two_mul_ncard_edgeSet_of_vertexSet_univ hV hE]
  exact even_two_mul E(G).ncard

/-- In any multigraph-realizable degree sequence on a finite vertex type, twice every vertex
degree is at most the total degree sum. -/
theorem IsMultigraphDegreeSeq.two_mul_le_sum [Fintype V] {d : V → ℕ}
    (hd : IsMultigraphDegreeSeq d) (v : V) : 2 * d v ≤ ∑ u, d u := by
  obtain ⟨G, hloop, hV, hE, hdeg⟩ := hd
  have : G.Loopless := hloop
  have hsum : ∑ u, d u = ∑ u, G.degree u := Finset.sum_congr rfl fun u _ ↦ (hdeg u).symm
  rw [hsum, sum_degree_eq_two_mul_ncard_edgeSet_of_vertexSet_univ hV hE, ← hdeg v,
    G.degree_eq_incidenceCount, incidenceCount_def]
  exact Nat.mul_le_mul_left 2 (Set.ncard_le_ncard (G.incidenceSet_subset_edgeSet v) hE)

/-- In any multigraph-realizable degree sequence on a finite vertex type with decidable equality,
each vertex degree is at most the sum of all other vertex degrees. -/
theorem IsMultigraphDegreeSeq.le_sum_erase [Fintype V] [DecidableEq V] {d : V → ℕ}
    (hd : IsMultigraphDegreeSeq d) (v : V) : d v ≤ ∑ u ∈ Finset.univ.erase v, d u := by
  have h := hd.two_mul_le_sum v
  rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ v)] at h
  omega

end DegreeSeqBasic

/-! ### Canonical Multigraph from Adjacency Multiplicities -/

section OfAdjMultiplicity

variable {V : Type*} {A : V → V → ℕ}

/-- Canonical loopless multigraph on vertex set `Set.univ` with edge type `Sym2 V × ℕ` induced
by an adjacency multiplicity function `A : V → V → ℕ`, placing `min (A x y) (A y x)` parallel
edges between distinct vertices `x ≠ y`. -/
@[expose] def ofAdjMultiplicity (A : V → V → ℕ) : Graph V (Sym2 V × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ x y, x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < min (A x y) (A y x)}
  IsLink e x y := x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < min (A x y) (A y x)
  isLink_symm _ _ := ⟨fun x y ⟨hne, he1, he2⟩ ↦
    ⟨hne.symm, he1.trans Sym2.eq_swap, by simpa only [min_comm] using he2⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h1 h2 := by
    have hs : s(x, y) = s(v, w) := h1.2.1.symm.trans h2.2.1
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `Graph.ofAdjMultiplicity A` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_ofAdjMultiplicity (A : V → V → ℕ) :
    V(ofAdjMultiplicity A) = Set.univ := (rfl)

/-- Link characterization of `Graph.ofAdjMultiplicity A`. -/
@[simp, grind =]
theorem isLink_ofAdjMultiplicity_iff (A : V → V → ℕ) (e : Sym2 V × ℕ) (x y : V) :
    (ofAdjMultiplicity A).IsLink e x y ↔
      x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < min (A x y) (A y x) := Iff.rfl

/-- Edge-set membership characterization of `Graph.ofAdjMultiplicity A`. -/
theorem mem_edgeSet_ofAdjMultiplicity_iff (A : V → V → ℕ) (e : Sym2 V × ℕ) :
    e ∈ E(ofAdjMultiplicity A) ↔
      ∃ x y, x ≠ y ∧ e.1 = s(x, y) ∧ e.2 < min (A x y) (A y x) := Iff.rfl

/-- Every multigraph `Graph.ofAdjMultiplicity A` is loopless. -/
theorem ofAdjMultiplicity_loopless (A : V → V → ℕ) : (ofAdjMultiplicity A).Loopless where
  not_isLoopAt e x hx := by
    rw [← isLink_self_iff, isLink_ofAdjMultiplicity_iff] at hx
    exact hx.1 rfl

/-- When `V` is finite, `Graph.ofAdjMultiplicity A` has finitely many edges. -/
theorem finite_edgeSet_ofAdjMultiplicity [Finite V] (A : V → V → ℕ) :
    E(ofAdjMultiplicity A).Finite := by
  have hsub : E(ofAdjMultiplicity A) ⊆
      ⋃ x : V, ⋃ y : V, (fun k ↦ (s(x, y), k)) '' Set.Iio (min (A x y) (A y x)) := by
    rintro ⟨p, k⟩ ⟨x, y, _, hp, hk⟩
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y, ⟨k, hk, Prod.ext hp.symm rfl⟩⟩⟩
  exact (Set.finite_iUnion fun x ↦ Set.finite_iUnion fun y ↦
    (Set.finite_Iio (min (A x y) (A y x))).image _).subset hsub

/-- For a symmetric, zero-diagonal adjacency multiplicity function `A : V → V → ℕ` on a finite
vertex type `V`, the degree of `x` in `Graph.ofAdjMultiplicity A` equals `∑ y, A x y`. -/
theorem degree_ofAdjMultiplicity [Fintype V]
    (hdiag : ∀ u, A u u = 0) (hsym : ∀ u v, A u v = A v u) (x : V) :
    (ofAdjMultiplicity A).degree x = ∑ y, A x y := by
  have : (ofAdjMultiplicity A).Loopless := ofAdjMultiplicity_loopless A
  let F : Finset (Σ _ : V, ℕ) := Finset.univ.sigma fun y ↦ Finset.range (A x y)
  let f : (Σ _ : V, ℕ) → Sym2 V × ℕ := fun p ↦ (s(x, p.1), p.2)
  have hinj : Function.Injective f := by
    rintro ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ h
    simp only [f, Prod.mk.injEq, Sym2.eq_iff] at h
    rcases h.1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.2]
  have himg : (ofAdjMultiplicity A).incidenceSet x = f '' (F : Set (Σ _ : V, ℕ)) := by
    ext ⟨q, k⟩
    simp only [mem_incidenceSet, Inc, isLink_ofAdjMultiplicity_iff, mem_image,
      Finset.mem_coe, F, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and, f,
      Prod.mk.injEq, Sigma.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, _, hq, hk⟩
      have hmin : min (A x y) (A y x) = A x y := by rw [hsym x y, min_self]
      exact ⟨y, k, hmin ▸ hk, hq.symm, rfl⟩
    · rintro ⟨y, k', hk', hq, rfl⟩
      have hne : x ≠ y := by
        rintro rfl
        rw [hdiag x] at hk'
        exact Nat.not_lt_zero k' hk'
      have hmin : min (A x y) (A y x) = A x y := by rw [hsym x y, min_self]
      exact ⟨y, hne, hq.symm, hmin.symm ▸ hk'⟩
  rw [(ofAdjMultiplicity A).degree_eq_incidenceCount, incidenceCount_def, himg,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_sigma]
  simp only [Finset.card_range]

/-- Any symmetric, zero-diagonal adjacency multiplicity function `A : V → V → ℕ` on a finite
vertex type `V` realizes its row-sum sequence `fun x ↦ ∑ y, A x y` as a loopless multigraph
degree sequence. -/
theorem isMultigraphDegreeSeq_sum_of_symm_zero_diag [Fintype V]
    (hdiag : ∀ u, A u u = 0) (hsym : ∀ u v, A u v = A v u) :
    IsMultigraphDegreeSeq (fun x ↦ ∑ y, A x y) :=
  ⟨ofAdjMultiplicity A, ofAdjMultiplicity_loopless A, vertexSet_ofAdjMultiplicity A,
    finite_edgeSet_ofAdjMultiplicity A, degree_ofAdjMultiplicity hdiag hsym⟩

/-- The identically zero degree sequence on any vertex type `V` is multigraph-realizable. -/
theorem isMultigraphDegreeSeq_zero : IsMultigraphDegreeSeq (fun _ : V ↦ 0) := by
  let G := ofAdjMultiplicity (fun _ _ : V ↦ 0)
  have hempty : E(G) = ∅ := by
    ext ⟨p, k⟩
    simp [G, mem_edgeSet_ofAdjMultiplicity_iff]
  refine ⟨G, ofAdjMultiplicity_loopless _, vertexSet_ofAdjMultiplicity _,
    hempty ▸ Set.finite_empty, fun v ↦ ?_⟩
  have hinc : G.incidenceSet v = ∅ :=
    Set.eq_empty_of_subset (G.incidenceSet_subset_edgeSet v) hempty
  have hloop : G.loopSet v = ∅ :=
    Set.eq_empty_of_subset (G.loopSet_subset_incidenceSet v) hinc
  rw [degree_def, eDegree_def, hinc, hloop, Set.encard_empty, add_zero, ENat.toNat_zero]

end OfAdjMultiplicity

/-! ### Hakimi's Multigraph Degree Sequence Theorem (1962) -/

section Hakimi

private theorem exists_adj_of_even_and_two_mul_le_sum {V : Type*} [Fintype V] :
    ∀ (S : ℕ) (d : V → ℕ),
      ∑ v, d v = S → Even S → (∀ v, 2 * d v ≤ S) →
      ∃ A : V → V → ℕ, (∀ u, A u u = 0) ∧ (∀ u v, A u v = A v u) ∧ ∀ x, ∑ y, A x y = d x := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro d hsum heven hbound
    rcases eq_or_ne S 0 with rfl | hS0
    · have hd0 : ∀ v : V, d v = 0 := fun v ↦
        (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
      exact ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ ↦ rfl, fun x ↦ by simp [hd0 x]⟩
    · have huniv : (Finset.univ : Finset V).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        rw [hemp, Finset.sum_empty] at hsum
        exact hS0 hsum.symm
      obtain ⟨v₁, _, hv₁_max⟩ := Finset.exists_max_image Finset.univ d huniv
      have hv₁_pos : 1 ≤ d v₁ := by
        by_contra hlt
        have hv₁_zero : d v₁ = 0 := by omega
        have hd0 : ∀ u : V, d u = 0 := fun u ↦
          Nat.le_zero.mp ((hv₁_max u (Finset.mem_univ u)).trans hv₁_zero.le)
        have hsum0 : ∑ u : V, d u = 0 := Finset.sum_eq_zero fun u _ ↦ hd0 u
        exact hS0 (hsum.symm.trans hsum0)
      have hsum_erase : d v₁ + ∑ u ∈ Finset.univ.erase v₁, d u = S := by
        rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ v₁), hsum]
      have herase_ge : d v₁ ≤ ∑ u ∈ Finset.univ.erase v₁, d u := by
        have hb := hbound v₁
        omega
      have herase_ne : (Finset.univ.erase v₁).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        rw [hemp, Finset.sum_empty] at herase_ge
        omega
      obtain ⟨v₂, hv₂_mem, hv₂_max⟩ := Finset.exists_max_image (Finset.univ.erase v₁) d herase_ne
      have hv₂_ne : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂_mem).1
      have hv₂_le_v₁ : d v₂ ≤ d v₁ := hv₁_max v₂ (Finset.mem_univ v₂)
      have hv₂_pos : 1 ≤ d v₂ := by
        by_contra hlt
        have hv₂_zero : d v₂ = 0 := by omega
        have herase0 : ∑ u ∈ Finset.univ.erase v₁, d u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ Nat.le_zero.mp ((hv₂_max u hu).trans hv₂_zero.le)
        omega
      have hS_ge2 : 2 ≤ S := by omega
      let d' : V → ℕ := fun u ↦ if u = v₁ then d v₁ - 1 else if u = v₂ then d v₂ - 1 else d u
      let R : ℕ := ∑ u ∈ (Finset.univ.erase v₁).erase v₂, d u
      have hsum_split : ∑ u : V, d u = d v₁ + (d v₂ + R) := by
        rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ v₁),
          ← Finset.add_sum_erase (Finset.univ.erase v₁) d hv₂_mem]
      have hsum'_split :
          ∑ u : V, d' u = d' v₁ + (d' v₂ + ∑ u ∈ (Finset.univ.erase v₁).erase v₂, d' u) := by
        rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ v₁),
          ← Finset.add_sum_erase (Finset.univ.erase v₁) d' hv₂_mem]
      have hd'_v₁ : d' v₁ = d v₁ - 1 := by simp only [d', ↓reduceIte]
      have hd'_v₂ : d' v₂ = d v₂ - 1 := by
        simp only [d', hv₂_ne, ↓reduceIte]
      have hR_eq : ∑ u ∈ (Finset.univ.erase v₁).erase v₂, d' u = R := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu₂ : u ≠ v₂ := (Finset.mem_erase.mp hu).1
        have hu₁ : u ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        simp only [d', hu₁, hu₂, ↓reduceIte]
      have hsum' : ∑ u : V, d' u = S - 2 := by
        rw [hsum'_split, hd'_v₁, hd'_v₂, hR_eq]
        omega
      obtain ⟨k, hk⟩ := heven
      have heven' : Even (S - 2) := ⟨k - 1, by omega⟩
      have hbound' : ∀ u : V, 2 * d' u ≤ S - 2 := by
        intro u
        by_cases hu₁ : u = v₁
        · subst hu₁
          rw [hd'_v₁]
          have hb := hbound u
          omega
        · by_cases hu₂ : u = v₂
          · subst hu₂
            rw [hd'_v₂]
            have hb := hbound v₁
            omega
          · have hd'_u : d' u = d u := by simp only [d', hu₁, hu₂, ↓reduceIte]
            rw [hd'_u]
            have hu_mem : u ∈ (Finset.univ.erase v₁).erase v₂ :=
              Finset.mem_erase.mpr ⟨hu₂, Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u⟩⟩
            have hu_le_R : d u ≤ R := by
              have hsplit := Finset.add_sum_erase ((Finset.univ.erase v₁).erase v₂) d hu_mem
              exact Nat.le.intro hsplit
            have hu_le_v₂ : d u ≤ d v₂ :=
              hv₂_max u (Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u⟩)
            omega
      obtain ⟨A', hdiag', hsym', hrow'⟩ := ih (S - 2) (by omega) d' hsum' heven' hbound'
      let A : V → V → ℕ := fun u w ↦
        if (u = v₁ ∧ w = v₂) ∨ (u = v₂ ∧ w = v₁) then A' u w + 1 else A' u w
      refine ⟨A, ?_, ?_, ?_⟩
      · intro u
        have hcond : ¬ ((u = v₁ ∧ u = v₂) ∨ (u = v₂ ∧ u = v₁)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hv₂_ne rfl
        simp only [A, hcond, ↓reduceIte, hdiag' u]
      · intro u w
        have hcond : ((u = v₁ ∧ w = v₂) ∨ (u = v₂ ∧ w = v₁)) ↔
            ((w = v₁ ∧ u = v₂) ∨ (w = v₂ ∧ u = v₁)) := by tauto
        simp only [A, hcond, hsym' u w]
      · intro x
        by_cases hx₁ : x = v₁
        · subst hx₁
          have hrow_v₁ : ∀ y : V, A x y = if y = v₂ then A' x y + 1 else A' x y := by
            intro y
            have hcond : ((x = x ∧ y = v₂) ∨ (x = v₂ ∧ y = x)) ↔ y = v₂ := by
              refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
              rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact h
              · exact absurd h hv₂_ne.symm
            exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
          have hsumA : ∑ y : V, A x y = (∑ y : V, A' x y) + 1 := by
            simp_rw [hrow_v₁]
            rw [← Finset.add_sum_erase Finset.univ (fun y ↦ if y = v₂ then A' x y + 1 else A' x y)
              (Finset.mem_univ v₂),
              ← Finset.add_sum_erase Finset.univ (fun y ↦ A' x y) (Finset.mem_univ v₂)]
            simp only [↓reduceIte]
            have her : ∑ y ∈ Finset.univ.erase v₂, (if y = v₂ then A' x y + 1 else A' x y) =
                ∑ y ∈ Finset.univ.erase v₂, A' x y :=
              Finset.sum_congr rfl fun y hy ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
            rw [her]
            omega
          rw [hsumA, hrow' x, hd'_v₁]
          omega
        · by_cases hx₂ : x = v₂
          · subst hx₂
            have hrow_v₂ : ∀ y : V, A x y = if y = v₁ then A' x y + 1 else A' x y := by
              intro y
              have hcond : ((x = v₁ ∧ y = x) ∨ (x = x ∧ y = v₁)) ↔ y = v₁ := by
                refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
                rintro (⟨h, _⟩ | ⟨_, h⟩)
                · exact absurd h hv₂_ne
                · exact h
              exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
            have hsumA : ∑ y : V, A x y = (∑ y : V, A' x y) + 1 := by
              simp_rw [hrow_v₂]
              rw [← Finset.add_sum_erase Finset.univ (fun y ↦ if y = v₁ then A' x y + 1 else A' x y)
                (Finset.mem_univ v₁),
                ← Finset.add_sum_erase Finset.univ (fun y ↦ A' x y) (Finset.mem_univ v₁)]
              simp only [↓reduceIte]
              have her : ∑ y ∈ Finset.univ.erase v₁, (if y = v₁ then A' x y + 1 else A' x y) =
                  ∑ y ∈ Finset.univ.erase v₁, A' x y :=
                Finset.sum_congr rfl fun y hy ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
              rw [her]
              omega
            rw [hsumA, hrow' x, hd'_v₂]
            omega
          · have hsumA : ∑ y : V, A x y = ∑ y : V, A' x y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              have hcond : ¬ ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩)
                · exact hx₁ h
                · exact hx₂ h
              simp only [A, hcond, ↓reduceIte]
            rw [hsumA, hrow' x]
            simp only [d', hx₁, hx₂, ↓reduceIte]

/-- **Hakimi's Multigraph Degree Sequence Theorem (1962)**: on a finite vertex type `V`, a
sequence `d : V → ℕ` is the degree sequence of a loopless multigraph with finitely many edges if
and only if `∑ v, d v` is even and `2 * d v ≤ ∑ u, d u` for every `v : V`. -/
theorem isMultigraphDegreeSeq_iff {V : Type*} [Fintype V] (d : V → ℕ) :
    IsMultigraphDegreeSeq d ↔ Even (∑ v, d v) ∧ ∀ v, 2 * d v ≤ ∑ u, d u := by
  refine ⟨fun hd ↦ ⟨hd.even_sum, hd.two_mul_le_sum⟩, ?_⟩
  rintro ⟨heven, hbound⟩
  obtain ⟨A, hdiag, hsym, hrow⟩ :=
    exists_adj_of_even_and_two_mul_le_sum (∑ v, d v) d rfl heven hbound
  have hseq := isMultigraphDegreeSeq_sum_of_symm_zero_diag hdiag hsym
  have hfun : (fun x ↦ ∑ y, A x y) = d := funext hrow
  rwa [hfun] at hseq

/-- **Hakimi's Multigraph Degree Sequence Theorem (erase-sum form)**: on a finite vertex type `V`
with decidable equality, `d : V → ℕ` is a loopless multigraph degree sequence if and only if
`∑ v, d v` is even and `d v ≤ ∑ u ∈ Finset.univ.erase v, d u` for every `v : V`. -/
theorem isMultigraphDegreeSeq_iff_le_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) :
    IsMultigraphDegreeSeq d ↔ Even (∑ v, d v) ∧ ∀ v, d v ≤ ∑ u ∈ Finset.univ.erase v, d u := by
  rw [isMultigraphDegreeSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ v)]
  omega

/-- Adjacency-matrix realization equivalence for `Graph.IsMultigraphDegreeSeq`: on a finite
vertex type `V`, `d : V → ℕ` is a loopless multigraph degree sequence if and only if it is the
row-sum vector of a symmetric, zero-diagonal `ℕ`-valued adjacency multiplicity matrix. -/
theorem isMultigraphDegreeSeq_iff_exists_adj {V : Type*} [Fintype V] (d : V → ℕ) :
    IsMultigraphDegreeSeq d ↔
      ∃ A : V → V → ℕ, (∀ u, A u u = 0) ∧ (∀ u v, A u v = A v u) ∧ ∀ x, ∑ y, A x y = d x := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · exact exists_adj_of_even_and_two_mul_le_sum (∑ v, d v) d rfl hd.even_sum hd.two_mul_le_sum
  · rintro ⟨A, hdiag, hsym, hrow⟩
    have hseq := isMultigraphDegreeSeq_sum_of_symm_zero_diag hdiag hsym
    have hfun : (fun x ↦ ∑ y, A x y) = d := funext hrow
    rwa [hfun] at hseq

/-- On a nonempty finite vertex type `V`, the constant degree sequence `fun _ : V ↦ k` is
multigraph-realizable if and only if `Fintype.card V * k` is even and either `k = 0` or
`2 ≤ Fintype.card V`. -/
theorem isMultigraphDegreeSeq_const_iff {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    IsMultigraphDegreeSeq (fun _ : V ↦ k) ↔
      Even (Fintype.card V * k) ∧ (k = 0 ∨ 2 ≤ Fintype.card V) := by
  rw [isMultigraphDegreeSeq_iff]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · have h₀ := h v₀
    rcases eq_or_ne k 0 with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (Nat.le_of_mul_le_mul_right h₀ (Nat.pos_of_ne_zero hk))
  · rcases h with rfl | hcard
    · simp
    · exact Nat.mul_le_mul_right k hcard

end Hakimi

/-! ### Concrete Examples on `Fin 3` -/

section Examples

/-- The constant degree sequence `![2, 2, 2]` on `Fin 3` (realized by the 3-cycle) is
multigraph-realizable. -/
theorem isMultigraphDegreeSeq_fin3_const_two :
    IsMultigraphDegreeSeq (![2, 2, 2] : Fin 3 → ℕ) := by
  rw [isMultigraphDegreeSeq_iff]
  refine ⟨⟨3, by simp [Fin.sum_univ_three]⟩, ?_⟩
  simp [Fin.forall_fin_succ, Fin.sum_univ_three]

/-- The degree sequence `![1, 1, 1]` on `Fin 3` is not multigraph-realizable because its
degree sum `3` is odd. -/
theorem not_isMultigraphDegreeSeq_fin3_odd :
    ¬ IsMultigraphDegreeSeq (![1, 1, 1] : Fin 3 → ℕ) := by
  intro h
  have heven : Even 3 := by simpa [Fin.sum_univ_three] using h.even_sum
  obtain ⟨k, hk⟩ := heven
  omega

/-- The degree sequence `![4, 1, 1]` on `Fin 3` has even degree sum `6`, yet is not
multigraph-realizable because `2 * 4 = 8 > 6`. -/
theorem not_isMultigraphDegreeSeq_fin3_heavy :
    ¬ IsMultigraphDegreeSeq (![4, 1, 1] : Fin 3 → ℕ) := by
  intro h
  have hle := h.two_mul_le_sum 0
  simp [Fin.sum_univ_three] at hle

end Examples

end Graph
