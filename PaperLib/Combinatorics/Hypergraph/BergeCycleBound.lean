module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.Orientation
public import Mathlib.Logic.Equiv.Fin.Rotate

import PaperLib.Combinatorics.Hypergraph.BergeBfsTree
import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Berge Cycle Characterization, Bounded-Load Assignments, and Linear Sparsity

This module develops explicit characterizations of Berge cycles in uniform hypergraphs,
Hall-type bounded-load vertex assignments on finite hyperedge families, the linear sparsity
bound `#(H.induce U).edges ≤ (k - 1).choose r * #U` for Berge-`C_{≥ k}`-free `r`-uniform
hypergraphs (`3 ≤ r`, `r + 3 ≤ k`), bounded-load orientations assigning each hyperedge a vertex
with per-vertex load at most `(k - 1).choose r`, and non-vacuity and cycle-threshold sharpness
witnesses on `complete 3 (Fin 5)`.

## Main declarations

- `Finset.exists_bounded_load_assignment`: Hall-type bounded-load assignment `ψ : F → B` with
  `(ψ e : V) ∈ e.1` and load at most `K` at every vertex `b : B`.
- `TauCeti.UniformHypergraph.containsBerge_cycleGraph_iff`,
  `TauCeti.UniformHypergraph.isBergeFree_cycleGraph_iff`,
  `TauCeti.UniformHypergraph.containsBerge_cycleGraph_iff_finRotate`,
  `TauCeti.UniformHypergraph.isBergeFree_cycleGraph_iff_finRotate`: characterization of Berge
  copies of `SimpleGraph.cycleGraph ℓ` (`3 ≤ ℓ`) via vertex and hyperedge embeddings
  `Fin ℓ ↪ V` and `Fin ℓ ↪ H.edges`.
- `TauCeti.UniformHypergraph.card_edges_le_mul_card_of_isBergeFree_cycleGraph`,
  `TauCeti.UniformHypergraph.card_edges_induce_le_of_isBergeFree_cycleGraph`: linear sparsity
  bound `#H.edges ≤ (k - 1).choose r * Fintype.card V` and induced subhypergraph bound
  `#(H.induce U).edges ≤ (k - 1).choose r * #U` for Berge-`C_{≥ k}`-free `r`-uniform
  hypergraphs (`3 ≤ r`, `r + 3 ≤ k`).
- `TauCeti.UniformHypergraph.exists_bounded_load_orientation`,
  `TauCeti.UniformHypergraph.exists_toHypergraph_orientation_indegree_le`: bounded-load
  orientations of Berge-`C_{≥ k}`-free `r`-uniform hypergraphs (`3 ≤ r`, `r + 3 ≤ k`).
- `Hypergraph.complete_three_fin5_isBergeFree_cycleGraph`,
  `Hypergraph.complete_three_fin5_containsBerge_cycleGraph_five`,
  `Hypergraph.exists_bounded_load_orientation_complete_three_fin5`,
  `Hypergraph.exists_toHypergraph_orientation_complete_three_fin5`,
  `Hypergraph.complete_three_fin5_nonempty_witness`: non-vacuity and cycle-threshold sharpness
  witnesses on `Fin 5`.

## References

* Lihua Feng, Lu Lu, Tingzeng Wu, *Spectral extremal hypergraphs without long Berge cycles*,
  arXiv:2609.25030 (2026) (source licensed under CC0 1.0).
-/

public section

/-! ### Bounded-load vertex assignments via Hall's marriage theorem -/

namespace Finset

/-- **Bounded-load vertex assignment**: given a finite family of vertex subsets
`F : Finset (Finset V)`, a ground finset `B : Finset V`, and an integer capacity `K : ℕ` such
that `#F' ≤ K * #(B.filter (fun b ↦ ∃ e ∈ F', b ∈ e))` for every subfamily `F' ⊆ F`, there
exists `ψ : F → B` satisfying `(ψ e : V) ∈ e.1` for every `e : F` and
`#(Finset.univ.filter (fun e : F ↦ ψ e = b)) ≤ K` for every `b : B`. -/
theorem exists_bounded_load_assignment {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (B : Finset V) {K : ℕ}
    (h : ∀ F' ⊆ F, #F' ≤ K * #(B.filter (fun b ↦ ∃ e ∈ F', b ∈ e))) :
    ∃ ψ : F → B, (∀ e : F, (ψ e : V) ∈ e.val) ∧
      ∀ b : B, #(Finset.univ.filter (fun e : F ↦ ψ e = b)) ≤ K := by
  let t : F → Finset (V × Fin K) :=
    fun e ↦ (B.filter (· ∈ e.val)) ×ˢ (Finset.univ : Finset (Fin K))
  have hhall : ∀ S : Finset F, #S ≤ #(S.biUnion t) := by
    intro S
    let F' : Finset (Finset V) := S.image Subtype.val
    have hF'sub : F' ⊆ F := by
      intro e he
      rcases mem_image.mp he with ⟨e', _, rfl⟩
      exact e'.property
    have hcardS : #S = #F' := (card_image_of_injective S Subtype.coe_injective).symm
    let N : Finset V := B.filter (fun b ↦ ∃ e ∈ F', b ∈ e)
    have hbiUnion : S.biUnion t = N ×ˢ (Finset.univ : Finset (Fin K)) := by
      ext ⟨b, i⟩
      simp only [mem_biUnion, mem_product, mem_filter, mem_univ, and_true, mem_image, F', N, t]
      constructor
      · rintro ⟨e, heS, hbB, hbe⟩
        exact ⟨hbB, e.val, ⟨e, heS, rfl⟩, hbe⟩
      · rintro ⟨hbB, _, ⟨e, heS, rfl⟩, hbe⟩
        exact ⟨e, heS, hbB, hbe⟩
    rw [hbiUnion, card_product, card_univ, Fintype.card_fin, mul_comm, hcardS]
    exact h F' hF'sub
  obtain ⟨f, hf_inj, hf_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let ψ : F → B := fun e ↦ ⟨(f e).1, (mem_filter.mp (mem_product.mp (hf_mem e)).1).1⟩
  refine ⟨ψ, fun e ↦ (mem_filter.mp (mem_product.mp (hf_mem e)).1).2, fun b ↦ ?_⟩
  let Eb : Finset F := univ.filter (fun e : F ↦ ψ e = b)
  have hinj_on : Set.InjOn (fun e : F ↦ (f e).2) (Eb : Set F) := by
    intro e₁ he₁ e₂ he₂ h2
    have hψ1 : ψ e₁ = b := (mem_filter.mp (mem_coe.mp he₁)).2
    have hψ2 : ψ e₂ = b := (mem_filter.mp (mem_coe.mp he₂)).2
    have h1 : (f e₁).1 = (f e₂).1 :=
      (congrArg Subtype.val hψ1).trans (congrArg Subtype.val hψ2).symm
    exact hf_inj (Prod.ext h1 h2)
  change #Eb ≤ K
  rw [← card_image_of_injOn hinj_on]
  exact (card_le_univ _).trans_eq (Fintype.card_fin K)

end Finset

namespace TauCeti.UniformHypergraph

open Finset SimpleGraph
open scoped Hypergraph

/-! ### Characterization of Berge cycles -/

section CycleCharacterization

variable {r : ℕ} {V : Type*}

/-- A uniform hypergraph `H` contains a Berge copy of `SimpleGraph.cycleGraph ℓ` (`3 ≤ ℓ`) if and
only if there exist vertex and hyperedge embeddings `v : Fin ℓ ↪ V` and `e : Fin ℓ ↪ H.edges` such
that `v i ∈ (e i).1` and `v (i + 1) ∈ (e i).1` for every `i : Fin ℓ`. -/
theorem containsBerge_cycleGraph_iff {H : UniformHypergraph r V} {ℓ : ℕ} [NeZero ℓ]
    (hℓ : 3 ≤ ℓ) :
    H.ContainsBerge (cycleGraph ℓ) ↔
      ∃ (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ H.edges),
        ∀ i : Fin ℓ, v i ∈ (e i).val ∧ v (i + 1) ∈ (e i).val := by
  rw [containsBerge_iff]
  constructor
  · rintro ⟨b⟩
    have hedge_inj : Function.Injective (fun i : Fin ℓ ↦
        (⟨s(i, i + 1), (cycleGraph ℓ).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hℓ i)⟩ :
          (cycleGraph ℓ).edgeSet)) := by
      intro i j hEq
      have hsym : s(i, i + 1) = s(j, j + 1) := Subtype.mk.inj hEq
      rcases Sym2.eq_iff.mp hsym with ⟨hij, _⟩ | ⟨hij, hji⟩
      · exact hij
      · have h2 : (1 : Fin ℓ) + 1 = 0 := by
          have hadd : j + ((1 : Fin ℓ) + 1) = j := by
            rw [← add_assoc, ← hij, hji]
          exact add_left_cancel (a := j) (hadd.trans (add_zero j).symm)
        have h2val := congrArg Fin.val h2
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ),
          Nat.mod_eq_of_lt (by omega : 2 < ℓ), Fin.val_zero] at h2val
        omega
    let edgeEmb : Fin ℓ ↪ (cycleGraph ℓ).edgeSet := ⟨_, hedge_inj⟩
    refine ⟨b.toVert, edgeEmb.trans b.toEdge, fun i ↦ ?_⟩
    exact ⟨b.mem_toEdge (edgeEmb i) (Sym2.mem_mk_left i (i + 1)),
      b.mem_toEdge (edgeEmb i) (Sym2.mem_mk_right i (i + 1))⟩
  · rintro ⟨v, e, hinc⟩
    have hex : ∀ ed : (cycleGraph ℓ).edgeSet, ∃ i : Fin ℓ, ed.val = s(i, i + 1) := by
      rintro ⟨ed, hed⟩
      refine Sym2.ind (fun a b hab ↦ ?_) ed hed
      have hadj : (cycleGraph ℓ).Adj a b := (cycleGraph ℓ).mem_edgeSet.mp hab
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact ⟨a, rfl⟩
      · exact ⟨b, Sym2.eq_swap⟩
    choose idx hidx using hex
    have hidx_inj : Function.Injective idx := by
      intro ed₁ ed₂ hEq
      exact Subtype.ext (by rw [hidx ed₁, hidx ed₂, hEq])
    refine Nonempty.intro {
      toVert := v
      toEdge := Function.Embedding.trans ⟨idx, hidx_inj⟩ e
      mem_toEdge := fun ed {w} hw ↦ by
        rw [hidx ed] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (hinc (idx ed)).1
        · exact (hinc (idx ed)).2 }

/-- A uniform hypergraph `H` is Berge-`cycleGraph ℓ`-free (`3 ≤ ℓ`) if and only if no vertex and
hyperedge embeddings `v : Fin ℓ ↪ V` and `e : Fin ℓ ↪ H.edges` satisfy
`∀ i : Fin ℓ, v i ∈ (e i).1 ∧ v (i + 1) ∈ (e i).1`. -/
theorem isBergeFree_cycleGraph_iff {H : UniformHypergraph r V} {ℓ : ℕ} [NeZero ℓ] (hℓ : 3 ≤ ℓ) :
    H.IsBergeFree (cycleGraph ℓ) ↔
      ¬ ∃ (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ H.edges),
        ∀ i : Fin ℓ, v i ∈ (e i).val ∧ v (i + 1) ∈ (e i).val := by
  rw [isBergeFree_iff]
  exact not_congr (containsBerge_cycleGraph_iff hℓ)

/-- `NeZero`-free characterization of Berge copies of `SimpleGraph.cycleGraph ℓ` (`3 ≤ ℓ`) using
`finRotate ℓ`. -/
theorem containsBerge_cycleGraph_iff_finRotate {H : UniformHypergraph r V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) :
    H.ContainsBerge (cycleGraph ℓ) ↔
      ∃ (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ H.edges),
        ∀ i : Fin ℓ, v i ∈ (e i).val ∧ v (finRotate ℓ i) ∈ (e i).val := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [containsBerge_cycleGraph_iff hℓ]
  simp only [finRotate_apply]

/-- `NeZero`-free characterization of Berge-`cycleGraph ℓ`-freeness (`3 ≤ ℓ`) using
`finRotate ℓ`. -/
theorem isBergeFree_cycleGraph_iff_finRotate {H : UniformHypergraph r V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) :
    H.IsBergeFree (cycleGraph ℓ) ↔
      ¬ ∃ (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ H.edges),
        ∀ i : Fin ℓ, v i ∈ (e i).val ∧ v (finRotate ℓ i) ∈ (e i).val := by
  rw [isBergeFree_iff]
  exact not_congr (containsBerge_cycleGraph_iff_finRotate hℓ)

end CycleCharacterization

/-! ### Berge paths, maximal-path degree counting, and linear sparsity bound -/

section SparsityBound

open PaperLib.Combinatorics.Hypergraph (induceSub card_edges_induceSub isBergeFree_induceSub)

private structure BergePath {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (L : ℕ) where
  verts : Fin (L + 1) ↪ V
  edges : Fin L ↪ H.edges
  mem_left : ∀ i : Fin L, verts i.castSucc ∈ (edges i).val
  mem_right : ∀ i : Fin L, verts i.succ ∈ (edges i).val

private def BergePath.prepend {r : ℕ} {V : Type*} {H : UniformHypergraph r V} {L : ℕ}
    (p : BergePath H L) (x : V) (hx : x ∉ Set.range p.verts) (f : Finset V) (hf : f ∈ H.edges)
    (hf_not : f ∉ Set.range (fun i : Fin L ↦ (p.edges i).val))
    (hxf : x ∈ f) (h0f : p.verts 0 ∈ f) : BergePath H (L + 1) where
  verts := ⟨Fin.cases x p.verts, by
    refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ absurd ⟨j, h.symm⟩ hx))
      (fun i ↦ Fin.cases (fun h ↦ absurd ⟨i, h⟩ hx)
        (fun j h ↦ congrArg Fin.succ (p.verts.injective h)))⟩
  edges := ⟨Fin.cases ⟨f, hf⟩ p.edges, by
    refine Fin.cases (Fin.cases (fun _ ↦ rfl)
        (fun j h ↦ absurd ⟨j, (Subtype.ext_iff.mp h).symm⟩ hf_not))
      (fun i ↦ Fin.cases (fun h ↦ absurd ⟨i, Subtype.ext_iff.mp h⟩ hf_not)
        (fun j h ↦ congrArg Fin.succ (p.edges.injective h)))⟩
  mem_left := Fin.cases (by change x ∈ f; exact hxf) (fun i ↦ p.mem_left i)
  mem_right := Fin.cases (by change p.verts 0 ∈ f; exact h0f) (fun i ↦ p.mem_right i)

private lemma BergePath.lt_of_mem_edge_zero {r k : ℕ} {V : Type*} {H : UniformHypergraph r V}
    (hk : 6 ≤ k) (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    {L : ℕ} (p : BergePath H L) (i : Fin L) (h0 : p.verts 0 ∈ (p.edges i).val) :
    i.val + 1 < k := by
  have hi_lt := i.isLt
  by_contra hge
  have hkle : k ≤ i.val + 1 := by omega
  have hℓ3 : 3 ≤ i.val + 1 := by omega
  let v : Fin (i.val + 1) ↪ V :=
    ⟨fun j ↦ p.verts ⟨j.val, by have := j.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (p.verts.injective h))⟩
  let e : Fin (i.val + 1) ↪ H.edges :=
    ⟨fun j ↦ p.edges ⟨j.val, by have := j.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (p.edges.injective h))⟩
  have hinc : ∀ j : Fin (i.val + 1), v j ∈ (e j).val ∧ v (j + 1) ∈ (e j).val := by
    intro j
    have hj_lt := j.isLt
    refine ⟨p.mem_left ⟨j.val, by omega⟩, ?_⟩
    by_cases hlast : j.val + 1 = i.val + 1
    · have hj1 : (j + 1 : Fin (i.val + 1)).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < i.val + 1),
          hlast, Nat.mod_self]
      have hlt1 : (j + 1 : Fin (i.val + 1)).val < L + 1 := by
        have := (j + 1 : Fin (i.val + 1)).isLt
        omega
      have hv_eq : (⟨(j + 1 : Fin (i.val + 1)).val, hlt1⟩ : Fin (L + 1)) = 0 := Fin.ext hj1
      have he_eq : (⟨j.val, by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
      change p.verts ⟨(j + 1 : Fin (i.val + 1)).val, hlt1⟩ ∈ (p.edges ⟨j.val, by omega⟩).val
      rw [hv_eq, he_eq]
      exact h0
    · have hlt : j.val + 1 < i.val + 1 := by omega
      have hj1 : (j + 1 : Fin (i.val + 1)).val = j.val + 1 := Fin.val_add_one_of_lt' hlt
      have hlt1 : (j + 1 : Fin (i.val + 1)).val < L + 1 := by
        have := (j + 1 : Fin (i.val + 1)).isLt
        omega
      have hv_eq : (⟨(j + 1 : Fin (i.val + 1)).val, hlt1⟩ : Fin (L + 1)) =
          (⟨j.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [hj1])
      change p.verts ⟨(j + 1 : Fin (i.val + 1)).val, hlt1⟩ ∈ (p.edges ⟨j.val, by omega⟩).val
      rw [hv_eq]
      exact p.mem_right ⟨j.val, by omega⟩
  exact absurd ((containsBerge_cycleGraph_iff hℓ3).mpr ⟨v, e, hinc⟩)
    (isBergeFree_iff.mp (hfree (i.val + 1) hkle))

private lemma BergePath.lt_of_mem_ext_edge {r k : ℕ} {V : Type*} {H : UniformHypergraph r V}
    (hk : 6 ≤ k) (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    {L : ℕ} (p : BergePath H L) (f : Finset V) (hf : f ∈ H.edges)
    (hf_not : f ∉ Set.range (fun i : Fin L ↦ (p.edges i).val))
    (h0 : p.verts 0 ∈ f) (j : Fin (L + 1)) (hj : p.verts j ∈ f) :
    j.val < k - 1 := by
  have hj_lt := j.isLt
  by_contra hge
  have hk_le : k ≤ j.val + 1 := by omega
  have hℓ3 : 3 ≤ j.val + 1 := by omega
  let v : Fin (j.val + 1) ↪ V :=
    ⟨fun m ↦ p.verts ⟨m.val, by have := m.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (p.verts.injective h))⟩
  let eFun : Fin (j.val + 1) → H.edges :=
    fun m ↦ if hm : m.val < j.val then p.edges ⟨m.val, by omega⟩ else ⟨f, hf⟩
  have he_inj : Function.Injective eFun := by
    intro m₁ m₂ hEq
    have hm₁_lt := m₁.isLt
    have hm₂_lt := m₂.isLt
    dsimp only [eFun] at hEq
    split_ifs at hEq with hm₁ hm₂ hm₂
    · exact Fin.ext (Fin.mk.inj (p.edges.injective hEq))
    · exact False.elim (hf_not ⟨⟨m₁.val, by omega⟩, Subtype.ext_iff.mp hEq⟩)
    · exact False.elim (hf_not ⟨⟨m₂.val, by omega⟩, (Subtype.ext_iff.mp hEq).symm⟩)
    · exact Fin.ext (by omega)
  let e : Fin (j.val + 1) ↪ H.edges := ⟨eFun, he_inj⟩
  have hinc : ∀ m : Fin (j.val + 1), v m ∈ (e m).val ∧ v (m + 1) ∈ (e m).val := by
    intro m
    have hm_lt := m.isLt
    have hlt1 : (m + 1 : Fin (j.val + 1)).val < L + 1 := by
      have := (m + 1 : Fin (j.val + 1)).isLt
      omega
    change p.verts ⟨m.val, by omega⟩ ∈ (eFun m).val ∧
      p.verts ⟨(m + 1 : Fin (j.val + 1)).val, hlt1⟩ ∈ (eFun m).val
    dsimp only [eFun]
    split_ifs with hm
    · refine ⟨p.mem_left ⟨m.val, by omega⟩, ?_⟩
      have hm1 : (m + 1 : Fin (j.val + 1)).val = m.val + 1 := Fin.val_add_one_of_lt' (by omega)
      have hv_eq : (⟨(m + 1 : Fin (j.val + 1)).val, hlt1⟩ : Fin (L + 1)) =
          (⟨m.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [hm1])
      rw [hv_eq]
      exact p.mem_right ⟨m.val, by omega⟩
    · have hm_eq : (⟨m.val, by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp; omega)
      have hm1 : (m + 1 : Fin (j.val + 1)).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < j.val + 1),
          show m.val + 1 = j.val + 1 by omega, Nat.mod_self]
      have hm1_eq : (⟨(m + 1 : Fin (j.val + 1)).val, hlt1⟩ : Fin (L + 1)) = 0 := Fin.ext hm1
      rw [hm_eq, hm1_eq]
      exact ⟨hj, h0⟩
  exact absurd ((containsBerge_cycleGraph_iff hℓ3).mpr ⟨v, e, hinc⟩)
    (isBergeFree_iff.mp (hfree (j.val + 1) hk_le))

private lemma BergePath.subset_range_of_maximal {r : ℕ} {V : Type*} {H : UniformHypergraph r V}
    {L : ℕ} (p : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M))
    {f : Finset V} (hf : f ∈ H.edges) (hf_not : f ∉ Set.range (fun i : Fin L ↦ (p.edges i).val))
    (h0 : p.verts 0 ∈ f) : ∀ x ∈ f, x ∈ Set.range p.verts := by
  intro x hx
  by_contra hx_not
  exact (hmax (L + 1) (Nat.lt_succ_self L)).false (p.prepend x hx_not f hf hf_not hx h0)

private def pathEdges {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    {L : ℕ} (p : BergePath H L) : Finset (Finset V) :=
  (H.incEdges (p.verts 0)).filter (fun e ↦ e ∈ Set.range (fun i : Fin L ↦ (p.edges i).val))

private def extEdges {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    {L : ℕ} (p : BergePath H L) : Finset (Finset V) :=
  (H.incEdges (p.verts 0)).filter (fun e ↦ e ∉ Set.range (fun i : Fin L ↦ (p.edges i).val))

private def extVerts {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    {L : ℕ} (p : BergePath H L) (k : ℕ) : Finset V :=
  (univ.filter (fun j : Fin (L + 1) ↦ 1 ≤ j.val ∧ j.val ≤ k - 2)).image p.verts

private lemma card_pathEdges_add_card_extEdges {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) {L : ℕ} (p : BergePath H L) :
    #(pathEdges H p) + #(extEdges H p) = H.degree (p.verts 0) := by
  classical
  rw [pathEdges, extEdges, degree_def]
  exact card_filter_add_card_filter_not
    (s := H.incEdges (p.verts 0)) (fun e ↦ e ∈ Set.range (fun i : Fin L ↦ (p.edges i).val))

private lemma pathEdges_subset_image {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hk : 6 ≤ k)
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ)) {L : ℕ} (p : BergePath H L) :
    pathEdges H p ⊆ (univ.filter (fun i : Fin L ↦ i.val < k -
        1)).image (fun i ↦ (p.edges i).val) := by
  classical
  intro e he
  rcases mem_filter.mp he with ⟨heInc, i, rfl⟩
  have h0 : p.verts 0 ∈ (p.edges i).val := (mem_incEdges_iff.mp heInc).2
  have hlt : i.val + 1 < k := p.lt_of_mem_edge_zero hk hfree i h0
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, rfl⟩

private lemma card_pathEdges_le {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hk : 6 ≤ k)
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ)) {L : ℕ} (p : BergePath H L) :
    #(pathEdges H p) ≤ k - 1 := by
  have hsub := pathEdges_subset_image hk hfree p
  have hinj : Set.InjOn Fin.val ((univ.filter (fun i : Fin L ↦ i.val < k - 1)) : Set (Fin L)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  have himg : (univ.filter (fun i : Fin L ↦ i.val < k - 1)).image Fin.val ⊆ range (k - 1) := by
    intro m hm
    rcases mem_image.mp hm with ⟨i, hi, rfl⟩
    exact mem_range.mpr (mem_filter.mp hi).2
  calc #(pathEdges H p)
      ≤ #((univ.filter (fun i : Fin L ↦ i.val < k - 1)).image (fun i ↦ (p.edges i).val)) :=
        card_le_card hsub
    _ ≤ #(univ.filter (fun i : Fin L ↦ i.val < k - 1)) := card_image_le
    _ = #((univ.filter (fun i : Fin L ↦ i.val < k - 1)).image Fin.val) :=
        (card_image_of_injOn hinj).symm
    _ ≤ #(range (k - 1)) := card_le_card himg
    _ = k - 1 := card_range (k - 1)

private lemma card_extVerts_le {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) {L : ℕ} (p : BergePath H L) (k : ℕ) :
    #(extVerts H p k) ≤ k - 2 := by
  let J : Finset (Fin (L + 1)) := univ.filter (fun j : Fin (L + 1) ↦ 1 ≤ j.val ∧ j.val ≤ k - 2)
  have hinj : Set.InjOn (fun j : Fin (L + 1) ↦ j.val - 1) (J : Set (Fin (L + 1))) := by
    intro a ha b hb hEq
    have ha1 := (mem_filter.mp (mem_coe.mp ha)).2.1
    have hb1 := (mem_filter.mp (mem_coe.mp hb)).2.1
    dsimp only at hEq
    exact Fin.ext (by omega)
  have himg : J.image (fun j : Fin (L + 1) ↦ j.val - 1) ⊆ range (k - 2) := by
    intro m hm
    rcases mem_image.mp hm with ⟨j, hj, rfl⟩
    have hj_mem := (mem_filter.mp hj).2
    exact mem_range.mpr (by omega)
  calc #(extVerts H p k)
      = #(J.image p.verts) := rfl
    _ ≤ #J := card_image_le
    _ = #(J.image (fun j : Fin (L + 1) ↦ j.val - 1)) := (card_image_of_injOn hinj).symm
    _ ≤ #(range (k - 2)) := card_le_card himg
    _ = k - 2 := card_range (k - 2)

private lemma extEdges_erase_subset_powersetCard {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hk : 6 ≤ k)
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    {L : ℕ} (p : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M)) :
    (extEdges H p).image (fun e ↦ e.erase (p.verts 0)) ⊆
      (extVerts H p k).powersetCard (r - 1) := by
  classical
  intro s hs
  rcases mem_image.mp hs with ⟨e, he, rfl⟩
  have he_f := mem_filter.mp he
  have heInc := mem_incEdges_iff.mp he_f.1
  have heH : e ∈ H.edges := heInc.1
  have h0 : p.verts 0 ∈ e := heInc.2
  have he_not : e ∉ Set.range (fun i : Fin L ↦ (p.edges i).val) := he_f.2
  refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [card_erase_of_mem h0, H.edge_card e heH]⟩
  rcases mem_erase.mp hx with ⟨hx0, hxe⟩
  rcases p.subset_range_of_maximal hmax heH he_not h0 x hxe with ⟨j, rfl⟩
  have hj_lt : j.val < k - 1 := p.lt_of_mem_ext_edge hk hfree e heH he_not h0 j hxe
  have hj_pos : 1 ≤ j.val := by
    by_contra hj0
    have hjz : j = 0 := Fin.ext (by simpa using hj0)
    exact hx0 (congrArg p.verts hjz)
  exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj_pos, by omega⟩, rfl⟩

private lemma card_extEdges_le {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hk : 6 ≤ k)
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    {L : ℕ} (p : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M)) :
    #(extEdges H p) ≤ (k - 2).choose (r - 1) := by
  classical
  have hinj : Set.InjOn (fun e : Finset V ↦ e.erase (p.verts 0))
      (extEdges H p : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ hEq
    dsimp only at hEq
    have h01 : p.verts 0 ∈ e₁ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₁)).1).2
    have h02 : p.verts 0 ∈ e₂ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₂)).1).2
    rw [← insert_erase h01, ← insert_erase h02, hEq]
  calc #(extEdges H p)
      = #((extEdges H p).image (fun e ↦ e.erase (p.verts 0))) :=
        (card_image_of_injOn hinj).symm
    _ ≤ #((extVerts H p k).powersetCard (r - 1)) :=
        card_le_card (extEdges_erase_subset_powersetCard hk hfree p hmax)
    _ = (#(extVerts H p k)).choose (r - 1) := card_powersetCard _ _
    _ ≤ (k - 2).choose (r - 1) := Nat.choose_le_choose (r - 1) (card_extVerts_le H p k)

private lemma add_one_le_choose_of_add_two_le {r m : ℕ} (hr : 3 ≤ r) (hm : r + 2 ≤ m) :
    m + 1 ≤ m.choose r := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsym : (r + 2).choose r = (r + 2).choose 2 := by
      rw [← Nat.choose_symm (by omega : r ≤ r + 2), show r + 2 - r = 2 by omega]
    rw [hsym, Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega]
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
    nlinarith
  | @succ m hm ih =>
    have hr1 : (r - 1) + 1 = r := by omega
    have hch : (m + 1).choose r = m.choose (r - 1) + m.choose r := by
      rw [← hr1, Nat.choose_succ_succ]
      rfl
    have hpos : 1 ≤ m.choose (r - 1) := Nat.choose_pos (by omega)
    omega

private lemma BergePath.eq_card_of_maximal {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 3 ≤ r)
    (hfree : ∀ ℓ : ℕ, r + 3 ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    (hdeg : ∀ v : V, (r + 2).choose r + 1 ≤ H.degree v)
    {L : ℕ} (q : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M)) :
    r + 2 ≤ L ∧
      #(extEdges H q) = (r + 1).choose (r - 1) ∧
      (∀ i : Fin L, i.val < r + 2 → q.verts 0 ∈ (q.edges i).val) := by
  have hk6 : 6 ≤ r + 3 := by omega
  have hp_le : #(pathEdges H q) ≤ r + 2 := by
    simpa using card_pathEdges_le hk6 hfree q
  have he_le : #(extEdges H q) ≤ (r + 1).choose (r - 1) := by
    simpa using card_extEdges_le hk6 hfree q hmax
  have hch : (r + 2).choose r = (r + 1).choose (r - 1) + (r + 1) := by
    have hr1 : (r - 1) + 1 = r := by omega
    have h1 : (r + 2).choose r = (r + 1).choose (r - 1) + (r + 1).choose r := by
      rw [show r + 2 = (r + 1) + 1 by rfl, ← hr1, Nat.choose_succ_succ]
      rfl
    have h2 : (r + 1).choose r = r + 1 := by
      rw [← Nat.choose_symm (by omega : r ≤ r + 1), show r + 1 - r = 1 by omega,
        Nat.choose_one_right]
    rw [h1, h2]
  have hsum : #(pathEdges H q) + #(extEdges H q) = H.degree (q.verts 0) :=
    card_pathEdges_add_card_extEdges H q
  have hdeg0 := hdeg (q.verts 0)
  have hp_eq : #(pathEdges H q) = r + 2 := by omega
  have he_eq : #(extEdges H q) = (r + 1).choose (r - 1) := by omega
  let I : Finset (Fin L) := univ.filter (fun i : Fin L ↦ i.val < r + 2)
  have hsub : pathEdges H q ⊆ I.image (fun i ↦ (q.edges i).val) := by
    simpa [I] using pathEdges_subset_image hk6 hfree q
  have hinj : Set.InjOn Fin.val (I : Set (Fin L)) := fun _ _ _ _ h ↦ Fin.ext h
  have himg : I.image Fin.val ⊆ range (r + 2) := by
    intro m hm
    rcases mem_image.mp hm with ⟨i, hi, rfl⟩
    exact mem_range.mpr (mem_filter.mp hi).2
  have hI_le : #I ≤ r + 2 := by
    calc #I = #(I.image Fin.val) := (card_image_of_injOn hinj).symm
      _ ≤ #(range (r + 2)) := card_le_card himg
      _ = r + 2 := card_range (r + 2)
  have hI_eq : #I = r + 2 := by
    have h1 : #(pathEdges H q) ≤ #I := (card_le_card hsub).trans card_image_le
    omega
  have hL : r + 2 ≤ L := by
    calc r + 2 = #I := hI_eq.symm
      _ ≤ #(univ : Finset (Fin L)) := card_le_univ I
      _ = L := Fintype.card_fin L
  have himg_eq : pathEdges H q = I.image (fun i ↦ (q.edges i).val) :=
    eq_of_subset_of_card_le hsub (card_image_le.trans (by omega))
  refine ⟨hL, he_eq, fun i hi ↦ ?_⟩
  have hmem : (q.edges i).val ∈ pathEdges H q := by
    rw [himg_eq]
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩
  exact (mem_incEdges_iff.mp (mem_filter.mp hmem).1).2

private lemma BergePath.exists_extEdge_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 3 ≤ r)
    (hfree : ∀ ℓ : ℕ, r + 3 ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    {L : ℕ} (p : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M))
    (hL : r + 2 ≤ L) (he_eq : #(extEdges H p) = (r + 1).choose (r - 1))
    (j : Fin (L + 1)) (hj1 : 1 ≤ j.val) (hjr : j.val ≤ r + 1) :
    ∃ fm ∈ extEdges H p, p.verts j ∈ fm := by
  classical
  have hk6 : 6 ≤ r + 3 := by omega
  let W_ext : Finset V := extVerts H p (r + 3)
  let J_ext : Finset (Fin (L + 1)) :=
    univ.filter (fun i : Fin (L + 1) ↦ 1 ≤ i.val ∧ i.val ≤ r + 1)
  have hJ_card : #J_ext = r + 1 := by
    have hbij : #J_ext = Fintype.card (Fin (r + 1)) := by
      refine (card_bij (fun (x : Fin (r + 1)) _ ↦
        (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin (L + 1))) ?_ ?_ ?_).symm
      · intro x _
        have := x.isLt
        exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro x₁ _ x₂ _ hEq
        exact Fin.ext (by have := Fin.mk.inj hEq; omega)
      · intro i hi
        have := i.isLt
        have hi_mem := (mem_filter.mp hi).2
        exact ⟨⟨i.val - 1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact hbij.trans (Fintype.card_fin (r + 1))
  have hW_card : #W_ext = r + 1 := by
    change #(J_ext.image p.verts) = r + 1
    rw [card_image_of_injective J_ext p.verts.injective, hJ_card]
  have himg_ext_eq :
      (extEdges H p).image (fun e ↦ e.erase (p.verts 0)) = W_ext.powersetCard (r - 1) := by
    refine eq_of_subset_of_card_le
      (extEdges_erase_subset_powersetCard hk6 hfree p hmax) ?_
    have hinj : Set.InjOn (fun e : Finset V ↦ e.erase (p.verts 0))
        (extEdges H p : Set (Finset V)) := by
      intro e₁ he₁ e₂ he₂ hEq
      dsimp only at hEq
      have h01 : p.verts 0 ∈ e₁ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₁)).1).2
      have h02 : p.verts 0 ∈ e₂ := (mem_incEdges_iff.mp (mem_filter.mp (mem_coe.mp he₂)).1).2
      rw [← insert_erase h01, ← insert_erase h02, hEq]
    rw [card_powersetCard, hW_card, card_image_of_injOn hinj, he_eq]
  have hw_mem : p.verts j ∈ W_ext :=
    mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj1, hjr⟩, rfl⟩
  have hcard_erase : #(W_ext.erase (p.verts j)) = r := by
    rw [card_erase_of_mem hw_mem, hW_card, Nat.add_sub_cancel]
  obtain ⟨T, hT_sub, hT_card⟩ :=
    exists_subset_card_eq (by omega : r - 2 ≤ #(W_ext.erase (p.verts j)))
  have hw_not_T : p.verts j ∉ T := fun h ↦ (mem_erase.mp (hT_sub h)).1 rfl
  let S : Finset V := insert (p.verts j) T
  have hS_pow : S ∈ W_ext.powersetCard (r - 1) := by
    refine mem_powersetCard.mpr ⟨insert_subset hw_mem (hT_sub.trans (erase_subset _ W_ext)), ?_⟩
    rw [card_insert_of_notMem hw_not_T, hT_card]
    omega
  rw [← himg_ext_eq] at hS_pow
  rcases mem_image.mp hS_pow with ⟨fm, hfm_ext, hfm_erase⟩
  refine ⟨fm, hfm_ext, ?_⟩
  have hwS : p.verts j ∈ S := mem_insert_self _ T
  rw [← hfm_erase] at hwS
  exact mem_of_mem_erase hwS

private lemma BergePath.eq_case_contradiction {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 3 ≤ r)
    (hfree : ∀ ℓ : ℕ, r + 3 ≤ ℓ → H.IsBergeFree (cycleGraph ℓ))
    (hdeg : ∀ v : V, (r + 2).choose r + 1 ≤ H.degree v)
    {L : ℕ} (p : BergePath H L) (hmax : ∀ M, L < M → IsEmpty (BergePath H M)) : False := by
  rcases p.eq_card_of_maximal hr hfree hdeg hmax with ⟨hL, he_eq, h0_path⟩
  have hmem_last : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r),
      p.verts ⟨m, by omega⟩ ∈ (p.edges ⟨r + 1, by omega⟩).val := by
    intro m hm1 hmr
    obtain ⟨fm, hfm_ext, hw_fm⟩ := p.exists_extEdge_mem hr hfree hmax hL he_eq
      ⟨m + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hfm_f := mem_filter.mp hfm_ext
    have hfm_inc := mem_incEdges_iff.mp hfm_f.1
    have hfm_edges : fm ∈ H.edges := hfm_inc.1
    have h0_fm : p.verts 0 ∈ fm := hfm_inc.2
    have hfm_not : fm ∉ Set.range (fun i : Fin L ↦ (p.edges i).val) := hfm_f.2
    let σFun : Fin (L + 1) → Fin (L + 1) :=
      fun j ↦ ⟨if j.val ≤ m then m - j.val else j.val, by have := j.isLt; split_ifs <;> omega⟩
    have hσ_invol : ∀ j : Fin (L + 1), σFun (σFun j) = j := by
      intro j
      ext
      dsimp only [σFun]
      split_ifs <;> omega
    let σ : Fin (L + 1) ↪ Fin (L + 1) :=
      ⟨σFun, fun j₁ j₂ hEq ↦ by rw [← hσ_invol j₁, ← hσ_invol j₂, hEq]⟩
    let edgesFun : Fin L → H.edges := fun i ↦
      if hi : i.val < m then p.edges ⟨m - 1 - i.val, by omega⟩
      else if i.val = m then ⟨fm, hfm_edges⟩
      else p.edges i
    have hedges_inj : Function.Injective edgesFun := by
      intro i₁ i₂ hEq
      have hi₁_lt := i₁.isLt
      have hi₂_lt := i₂.isLt
      dsimp only [edgesFun] at hEq
      split_ifs at hEq with h1 h1' h2 h2' h2 h2'
      · exact Fin.ext (by have := Fin.mk.inj (p.edges.injective hEq); omega)
      · exact False.elim (hfm_not ⟨⟨m - 1 - i₁.val, by omega⟩, congrArg Subtype.val hEq⟩)
      · have hidx := Fin.mk.inj (p.edges.injective hEq)
        omega
      · exact False.elim (hfm_not ⟨⟨m - 1 - i₂.val, by omega⟩, (congrArg Subtype.val hEq).symm⟩)
      · exact Fin.ext (by omega)
      · exact False.elim (hfm_not ⟨i₂, (congrArg Subtype.val hEq).symm⟩)
      · have hidx := Fin.mk.inj (p.edges.injective hEq)
        omega
      · exact False.elim (hfm_not ⟨i₁, congrArg Subtype.val hEq⟩)
      · exact p.edges.injective hEq
    have hσ_val : ∀ x : Fin (L + 1), (σ x).val = if x.val ≤ m then m - x.val else x.val :=
        fun _ ↦ rfl
    let pRot : BergePath H L :=
      { verts := σ.trans p.verts
        edges := ⟨edgesFun, hedges_inj⟩
        mem_left := fun i ↦ by
          have hi_lt := i.isLt
          change p.verts (σ i.castSucc) ∈ (edgesFun i).val
          dsimp only [edgesFun]
          split_ifs with h1 h2
          · have hσ_eq : σ i.castSucc = (⟨m - 1 - i.val, by omega⟩ : Fin L).succ := by
              ext; rw [hσ_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
            rw [hσ_eq]
            exact p.mem_right ⟨m - 1 - i.val, by omega⟩
          · have hσ_eq : σ i.castSucc = 0 := by
              ext; rw [hσ_val]; simp only [Fin.val_castSucc, Fin.val_zero]; split_ifs <;> omega
            rw [hσ_eq]
            exact h0_fm
          · have hσ_eq : σ i.castSucc = i.castSucc := by
              ext; rw [hσ_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega
            rw [hσ_eq]
            exact p.mem_left i
        mem_right := fun i ↦ by
          have hi_lt := i.isLt
          change p.verts (σ i.succ) ∈ (edgesFun i).val
          dsimp only [edgesFun]
          split_ifs with h1 h2
          · have hσ_eq : σ i.succ = (⟨m - 1 - i.val, by omega⟩ : Fin L).castSucc := by
              ext; rw [hσ_val]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
            rw [hσ_eq]
            exact p.mem_left ⟨m - 1 - i.val, by omega⟩
          · have hσ_eq : σ i.succ = ⟨m + 1, by omega⟩ := by
              ext; rw [hσ_val]; simp only [Fin.val_succ]; split_ifs <;> omega
            rw [hσ_eq]
            exact hw_fm
          · have hσ_eq : σ i.succ = i.succ := by
              ext; rw [hσ_val]; simp only [Fin.val_succ]; split_ifs <;> omega
            rw [hσ_eq]
            exact p.mem_right i }
    have hrot_mem := (pRot.eq_card_of_maximal hr hfree hdeg hmax).2.2 ⟨r + 1, by omega⟩
      (by dsimp; omega)
    have hrot_v0 : pRot.verts 0 = p.verts ⟨m, by omega⟩ := by
      change p.verts (σ 0) = p.verts ⟨m, by omega⟩
      congr 1
    have hrot_elast : pRot.edges ⟨r + 1, by omega⟩ = p.edges ⟨r + 1, by omega⟩ := by
      dsimp only [pRot, Function.Embedding.coeFn_mk, edgesFun]
      split_ifs <;> first | omega | rfl
    rwa [hrot_v0, hrot_elast] at hrot_mem
  let eLast : H.edges := p.edges ⟨r + 1, by omega⟩
  let embLast : Fin (r + 3) ↪ V :=
    ⟨fun j ↦ p.verts ⟨j.val, by have := j.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (p.verts.injective h))⟩
  let U : Finset V := univ.image embLast
  have hU_sub : U ⊆ eLast.val := by
    intro v hv
    rcases mem_image.mp hv with ⟨j, _, rfl⟩
    have hj_lt := j.isLt
    change p.verts ⟨j.val, by omega⟩ ∈ eLast.val
    by_cases hj0 : j.val = 0
    · have hjz : (⟨j.val, by omega⟩ : Fin (L + 1)) = 0 := Fin.ext hj0
      rw [hjz]
      exact h0_path ⟨r + 1, by omega⟩ (by dsimp; omega)
    · by_cases hjr : j.val ≤ r
      · exact hmem_last j.val (by omega) hjr
      · by_cases hjr1 : j.val = r + 1
        · have hjl : (⟨j.val, by omega⟩ : Fin (L + 1)) = (⟨r + 1, by omega⟩ : Fin L).castSucc :=
            Fin.ext hjr1
          rw [hjl]
          exact p.mem_left ⟨r + 1, by omega⟩
        · have hjr2 : (⟨j.val, by omega⟩ : Fin (L + 1)) = (⟨r + 1, by omega⟩ : Fin L).succ :=
            Fin.ext (by simp; omega)
          rw [hjr2]
          exact p.mem_right ⟨r + 1, by omega⟩
  have hU_card : #U = r + 3 := by
    rw [card_image_of_injective univ embLast.injective, card_univ, Fintype.card_fin]
  have he_card : #eLast.val = r := H.edge_card eLast.val eLast.property
  have hle := card_le_card hU_sub
  omega

/-- **Linear sparsity bound for Berge-`C_{≥ k}`-free uniform hypergraphs**: for `3 ≤ r` and
`r + 3 ≤ k`, every `r`-uniform hypergraph `H` on a finite vertex type `V` that is
Berge-`cycleGraph ℓ`-free for all `ℓ ≥ k` satisfies `#H.edges ≤ (k - 1).choose r * Fintype.card V`.
-/
theorem card_edges_le_mul_card_of_isBergeFree_cycleGraph
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) {V : Type*} [Fintype V]
    {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ)) :
    #H.edges ≤ (k - 1).choose r * Fintype.card V := by
  classical
  suffices hmain : ∀ (n : ℕ) (W : Type _) [Fintype W] (G : UniformHypergraph r W),
      Fintype.card W = n → (∀ ℓ : ℕ, k ≤ ℓ → G.IsBergeFree (cycleGraph ℓ)) →
      #G.edges ≤ (k - 1).choose r * n from
    hmain (Fintype.card V) V H rfl hfree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hn hGfree
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hemp : G.edges = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        have hc : #e = r := G.edge_card e he
        obtain ⟨x, _⟩ := card_pos.mp (by omega : 0 < #e)
        have hlt : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
        omega
      simp [hemp]
    · by_cases hlow : ∃ v : W, G.degree v ≤ (k - 1).choose r
      · rcases hlow with ⟨v, hv⟩
        let S : Finset W := univ.erase v
        have hS_card : #S = n - 1 := by
          rw [card_erase_of_mem (mem_univ v), card_univ, hn]
        have hih := ih (n - 1) (by omega) S (induceSub G S)
          (by rw [Fintype.card_coe, hS_card])
          (fun ℓ hℓ ↦ isBergeFree_induceSub (hGfree ℓ hℓ) S)
        rw [card_edges_induceSub] at hih
        have hsub : G.edges ⊆ (G.induce S).edges ∪ G.incEdges v := by
          intro e he
          by_cases hve : v ∈ e
          · exact mem_union_right _ (mem_incEdges_iff.mpr ⟨he, hve⟩)
          · exact mem_union_left _
              (mem_induce_edges_iff.mpr ⟨he, subset_erase.mpr ⟨subset_univ e, hve⟩⟩)
        have hdeg_eq : #(G.incEdges v) = G.degree v := (degree_def G v).symm
        calc #G.edges
            ≤ #((G.induce S).edges ∪ G.incEdges v) := card_le_card hsub
          _ ≤ #(G.induce S).edges + #(G.incEdges v) := card_union_le _ _
          _ ≤ (k - 1).choose r * (n - 1) + (k - 1).choose r := by omega
          _ = (k - 1).choose r * n := by
            calc (k - 1).choose r * (n - 1) + (k - 1).choose r
                = (k - 1).choose r * (n - 1) + (k - 1).choose r * 1 := by rw [mul_one]
              _ = (k - 1).choose r * ((n - 1) + 1) := (mul_add _ _ _).symm
              _ = (k - 1).choose r * n := by rw [Nat.sub_add_cancel hn_pos]
      · push Not at hlow
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn_pos.trans_eq hn.symm)
        let p0 : BergePath G 0 :=
          { verts := ⟨fun _ ↦ v₀, fun a b _ ↦ Fin.ext (by omega)⟩
            edges := ⟨Fin.elim0, fun a ↦ a.elim0⟩
            mem_left := fun i ↦ Fin.elim0 i
            mem_right := fun i ↦ Fin.elim0 i }
        let Lset : Finset ℕ := (range (n + 1)).filter (fun M ↦ Nonempty (BergePath G M))
        have h0_mem : 0 ∈ Lset := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos n), ⟨p0⟩⟩
        let L : ℕ := Lset.max' ⟨0, h0_mem⟩
        obtain ⟨p⟩ : Nonempty (BergePath G L) := (mem_filter.mp (max'_mem Lset ⟨0, h0_mem⟩)).2
        have hmax : ∀ M, L < M → IsEmpty (BergePath G M) := by
          intro M hLM
          refine ⟨fun q ↦ ?_⟩
          have hM_le : M + 1 ≤ n := by
            calc M + 1 = Fintype.card (Fin (M + 1)) := (Fintype.card_fin (M + 1)).symm
              _ ≤ Fintype.card W := Fintype.card_le_of_injective q.verts q.verts.injective
              _ = n := hn
          have hM_mem : M ∈ Lset := mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨q⟩⟩
          have hle_L : M ≤ L := le_max' Lset M hM_mem
          omega
        have hk6 : 6 ≤ k := by omega
        by_cases hk_eq : k = r + 3
        · subst hk_eq
          exact False.elim (p.eq_case_contradiction hr hGfree hlow hmax)
        · have hkr4 : r + 4 ≤ k := by omega
          have hp_le := card_pathEdges_le hk6 hGfree p
          have he_le := card_extEdges_le hk6 hGfree p hmax
          have hsum := card_pathEdges_add_card_extEdges G p
          have hdeg0 := hlow (p.verts 0)
          have hch_le : k - 1 ≤ (k - 2).choose r := by
            simpa [show k - 2 + 1 = k - 1 by omega] using
              add_one_le_choose_of_add_two_le hr (by omega : r + 2 ≤ k - 2)
          have hpascal : (k - 2).choose r + (k - 2).choose (r - 1) = (k - 1).choose r := by
            have hr1 : (r - 1) + 1 = r := by omega
            have hk1 : (k - 2) + 1 = k - 1 := by omega
            rw [← hr1, ← hk1, Nat.choose_succ_succ, add_comm]
            rfl
          omega

/-- **Induced subhypergraph sparsity bound**: for `3 ≤ r` and `r + 3 ≤ k`, if an `r`-uniform
hypergraph `H` is Berge-`cycleGraph ℓ`-free for all `ℓ ≥ k`, then every finite vertex subset
`U : Finset V` satisfies `#(H.induce U).edges ≤ (k - 1).choose r * #U`. -/
theorem card_edges_induce_le_of_isBergeFree_cycleGraph
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (cycleGraph ℓ)) (U : Finset V) :
    #(H.induce U).edges ≤ (k - 1).choose r * #U := by
  have h := card_edges_le_mul_card_of_isBergeFree_cycleGraph hr hrk
    (H := induceSub H U) (fun ℓ hℓ ↦ isBergeFree_induceSub (hfree ℓ hℓ) U)
  rwa [card_edges_induceSub, Fintype.card_coe] at h

end SparsityBound

/-! ### Bounded-load orientations of Berge-cycle-free uniform hypergraphs -/

section BoundedLoadOrientation

private noncomputable def edgeEquivToHypergraph {r : ℕ} {V : Type*}
    (H : UniformHypergraph r V) : H.edges ≃ E(H.toHypergraph) where
  toFun e := ⟨(e.val : Set V), coe_mem_toHypergraph_edgeSet.mpr e.property⟩
  invFun s :=
    have hs : ∃ f ∈ H.edges, (f : Set V) = s.val := by
        simpa [H.toHypergraph_edgeSet] using s.property
    ⟨hs.choose, hs.choose_spec.1⟩
  left_inv e := by
    have he : ∃ f ∈ H.edges, (f : Set V) = (e.val : Set V) := ⟨e.val, e.property, rfl⟩
    exact Subtype.ext (Finset.coe_injective he.choose_spec.2)
  right_inv s := by
    have hs : ∃ f ∈ H.edges, (f : Set V) = s.val := by
        simpa [H.toHypergraph_edgeSet] using s.property
    exact Subtype.ext hs.choose_spec.2

/-- **Bounded-load orientation of Berge-`C_{≥ k}`-free uniform hypergraphs**: for `3 ≤ r` and
`r + 3 ≤ k`, if an `r`-uniform hypergraph `H` on `V` is Berge-`cycleGraph ℓ`-free for all `ℓ ≥ k`,
then there exists an assignment `φ : H.edges → V` with `φ e ∈ e.1` for every `e : H.edges` and
`#(Finset.univ.filter (fun e : H.edges ↦ φ e = v)) ≤ (k - 1).choose r` for every `v : V`. -/
theorem exists_bounded_load_orientation
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (SimpleGraph.cycleGraph ℓ)) :
    ∃ φ : H.edges → V, (∀ e : H.edges, φ e ∈ e.val) ∧
      ∀ v : V, #(Finset.univ.filter (fun e : H.edges ↦ φ e = v)) ≤ (k - 1).choose r := by
  let B : Finset V := H.edges.biUnion id
  have hHall : ∀ F' ⊆ H.edges,
      #F' ≤ (k - 1).choose r * #(B.filter (fun b ↦ ∃ e ∈ F', b ∈ e)) := by
    intro F' hF'sub
    let U : Finset V := B.filter (fun b ↦ ∃ e ∈ F', b ∈ e)
    have hsub_ind : F' ⊆ (H.induce U).edges := by
      intro e he
      refine mem_induce_edges_iff.mpr ⟨hF'sub he, fun b hb ↦ ?_⟩
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨e, hF'sub he, hb⟩, e, he, hb⟩
    exact (card_le_card hsub_ind).trans
      (card_edges_induce_le_of_isBergeFree_cycleGraph hr hrk hfree U)
  obtain ⟨ψ, hψ_mem, hψ_load⟩ :=
    Finset.exists_bounded_load_assignment H.edges B hHall
  refine ⟨fun e ↦ (ψ e).val, hψ_mem, fun v ↦ ?_⟩
  by_cases hvB : v ∈ B
  · let b : B := ⟨v, hvB⟩
    have hfilt : (Finset.univ.filter (fun e : H.edges ↦ (ψ e).val = v)) =
        Finset.univ.filter (fun e : H.edges ↦ ψ e = b) := by
      ext e
      simp [b, Subtype.ext_iff]
    rw [hfilt]
    exact hψ_load b
  · have hemp : Finset.univ.filter (fun e : H.edges ↦ (ψ e).val = v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have hEq : (ψ e).val = v := (mem_filter.mp he).2
      exact hvB (hEq ▸ (ψ e).property)
    rw [hemp, card_empty]
    exact Nat.zero_le _

/-- **Set-based hypergraph orientation wrapper**: under the hypotheses of
`exists_bounded_load_orientation`, `H.toHypergraph` admits a `Hypergraph.Orientation` `o` with
`o.indegree v ≤ (k - 1).choose r` for every `v : V`. -/
theorem exists_toHypergraph_orientation_indegree_le
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) {V : Type*}
    {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (SimpleGraph.cycleGraph ℓ)) :
    ∃ o : H.toHypergraph.Orientation, ∀ v : V, o.indegree v ≤ (k - 1).choose r := by
  classical
  obtain ⟨φ, hφ_mem, hφ_load⟩ := exists_bounded_load_orientation hr hrk hfree
  let eqv := edgeEquivToHypergraph H
  let o : H.toHypergraph.Orientation :=
    { head := fun s ↦ φ (eqv.symm s)
      head_mem := fun s ↦ by
        have hcoe : ((eqv.symm s).val : Set V) = s.val :=
          congrArg Subtype.val (eqv.apply_symm_apply s)
        rw [← hcoe]
        exact Finset.mem_coe.mpr (hφ_mem (eqv.symm s)) }
  refine ⟨o, fun v ↦ ?_⟩
  let Efin : Finset H.edges := Finset.univ.filter (fun e : H.edges ↦ φ e = v)
  have hcard_eq : (Efin : Set H.edges).ncard = #Efin := Set.ncard_coe_finset Efin
  have hncard : {s : E(H.toHypergraph) | o.head s = v}.ncard = (Efin : Set H.edges).ncard := by
    refine Set.ncard_congr (fun s _ ↦ eqv.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ eqv.symm.injective h) (fun e he ↦ ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · refine ⟨eqv e, ?_, eqv.symm_apply_apply e⟩
      change φ (eqv.symm (eqv e)) = v
      rw [eqv.symm_apply_apply e]
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
  rw [Hypergraph.Orientation.indegree_def]
  change {s : E(H.toHypergraph) | o.head s = v}.ncard ≤ (k - 1).choose r
  rw [hncard, hcard_eq]
  exact hφ_load v

end BoundedLoadOrientation

end TauCeti.UniformHypergraph

/-! ### Non-vacuity and sharpness witnesses on `Fin 5` -/

namespace Hypergraph

open Finset TauCeti.UniformHypergraph

/-- The complete `3`-uniform hypergraph `K_5^{(3)}` on `Fin 5` is Berge-`cycleGraph ℓ`-free for
every `ℓ ≥ 6`. -/
theorem complete_three_fin5_isBergeFree_cycleGraph :
    ∀ ℓ : ℕ, 6 ≤ ℓ → (complete 3 (Fin 5)).IsBergeFree (SimpleGraph.cycleGraph ℓ) := by
  intro ℓ hℓ
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [isBergeFree_cycleGraph_iff (by omega)]
  rintro ⟨v, _, _⟩
  have hle : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Fin 5) :=
    Fintype.card_le_of_injective v v.injective
  simp only [Fintype.card_fin] at hle
  omega

/-- Sharpness of the cycle-length threshold `6 ≤ ℓ` on `Fin 5`: `K_5^{(3)}` contains a Berge copy
of `SimpleGraph.cycleGraph 5`. -/
theorem complete_three_fin5_containsBerge_cycleGraph_five :
    (complete 3 (Fin 5)).ContainsBerge (SimpleGraph.cycleGraph 5) := by
  rw [containsBerge_cycleGraph_iff (by decide)]
  let eFun : Fin 5 → (complete 3 (Fin 5)).edges := fun i ↦
    ⟨{i, i + 1, i + 2}, mem_edges_complete.mpr (by revert i; decide)⟩
  have he_inj : Function.Injective eFun := by
    intro i j hEq
    have hset : ({i, i + 1, i + 2} : Finset (Fin 5)) = {j, j + 1, j + 2} := Subtype.mk.inj hEq
    by_contra hne
    revert i j hset hne
    decide
  refine ⟨Function.Embedding.refl (Fin 5), ⟨eFun, he_inj⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · exact mem_insert_self i _
  · exact mem_insert_of_mem (mem_insert_self (i + 1) _)

private def fin5MinHead (e : (complete 3 (Fin 5)).edges) : Fin 5 :=
  e.val.min' (card_pos.mp (by rw [mem_edges_complete.mp e.property]; decide))

/-- Explicit bounded-load orientation witness on `K_5^{(3)}` (`r = 3`, `k = 6`). -/
theorem exists_bounded_load_orientation_complete_three_fin5 :
    ∃ φ : (complete 3 (Fin 5)).edges → Fin 5,
      (∀ e : (complete 3 (Fin 5)).edges, φ e ∈ e.val) ∧
      ∀ v : Fin 5,
        #(Finset.univ.filter (fun e : (complete 3 (Fin 5)).edges ↦ φ e = v)) ≤
          (6 - 1).choose 3 := by
  refine ⟨fin5MinHead, fun e ↦ min'_mem _ _, fun v ↦ ?_⟩
  refine le_trans (card_filter_le _ _) ?_
  rw [Finset.card_univ, Fintype.card_coe, card_edges_complete, Fintype.card_fin]

/-- Explicit `Hypergraph.Orientation` witness on `(complete 3 (Fin 5)).toHypergraph` (`r = 3`,
`k = 6`). -/
theorem exists_toHypergraph_orientation_complete_three_fin5 :
    ∃ o : (complete 3 (Fin 5)).toHypergraph.Orientation,
      ∀ v : Fin 5, o.indegree v ≤ (6 - 1).choose 3 :=
  exists_toHypergraph_orientation_indegree_le (by decide) (by decide)
    complete_three_fin5_isBergeFree_cycleGraph

/-- Bundled non-vacuity and cycle-threshold sharpness witness on `Fin 5`: `K_5^{(3)}` has `10`
hyperedges, is Berge-`cycleGraph ℓ`-free for all `ℓ ≥ 6`, contains a Berge copy of
`cycleGraph 5`, satisfies `#(complete 3 (Fin 5)).edges ≤ (6 - 1).choose 3 * Fintype.card (Fin 5)`,
and admits a bounded-load orientation with per-vertex load at most `(6 - 1).choose 3`. -/
theorem complete_three_fin5_nonempty_witness :
    #(complete 3 (Fin 5)).edges = 10 ∧
      (∀ ℓ : ℕ, 6 ≤ ℓ → (complete 3 (Fin 5)).IsBergeFree (SimpleGraph.cycleGraph ℓ)) ∧
      (complete 3 (Fin 5)).ContainsBerge (SimpleGraph.cycleGraph 5) ∧
      #(complete 3 (Fin 5)).edges ≤ (6 - 1).choose 3 * Fintype.card (Fin 5) ∧
      ∃ φ : (complete 3 (Fin 5)).edges → Fin 5,
        (∀ e : (complete 3 (Fin 5)).edges, φ e ∈ e.val) ∧
        ∀ v : Fin 5,
          #(Finset.univ.filter (fun e : (complete 3 (Fin 5)).edges ↦ φ e = v)) ≤
            (6 - 1).choose 3 := by
  have h10 : #(complete 3 (Fin 5)).edges = 10 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  refine ⟨h10, complete_three_fin5_isBergeFree_cycleGraph,
    complete_three_fin5_containsBerge_cycleGraph_five, ?_,
    exists_bounded_load_orientation_complete_three_fin5⟩
  rw [h10, Fintype.card_fin]
  decide

end Hypergraph
