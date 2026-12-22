module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.SymmDiff

/-!
# Token Graphs

This module develops the $k$-token graph `SimpleGraph.tokenGraph G k` of a simple graph `G`
(Alavi--Behzad--Erdős--Lick 1991 for $k = 2$; Fabila-Monroy--Flores-Peñaloza--Huemer--Hurtado--
Urrutia--Wood 2012 in general), defined on the set `{s : Finset V // s.card = k}` of
`k`-element subsets of `V`, where two `k`-subsets `s` and `t` are adjacent if and only if their
symmetric difference `s.1 ∆ t.1` equals `{u, v}` for an edge `G.Adj u v`:

1. **Core definition and adjacency characterizations**: `SimpleGraph.tokenGraph`,
   `SimpleGraph.tokenGraph_def_set`, `SimpleGraph.tokenGraph_adj_set`,
   `SimpleGraph.tokenGraph_def`, `SimpleGraph.tokenGraph_adj`,
   `SimpleGraph.instDecidableRelTokenGraphAdj`,
   `SimpleGraph.tokenGraph_adj_iff_exists_insert_erase`,
   `SimpleGraph.tokenGraph_adj_iff_card_inter_and_symmDiff`, and
   `SimpleGraph.card_symmDiff_eq_two_of_tokenGraph_adj`.
2. **Boundary cases and monotonicity**: edgelessness at `k = 0` (`SimpleGraph.tokenGraph_zero`),
   identification `SimpleGraph.tokenGraphOneIso` at `k = 1`, equality with the Johnson graph on
   complete graphs (`SimpleGraph.tokenGraph_top_eq_johnsonGraph`), monotonicity
   (`SimpleGraph.tokenGraph_mono`), and containment in `johnsonGraph`
   (`SimpleGraph.tokenGraph_le_johnsonGraph`).
3. **Functoriality and complement symmetry**: induced embeddings `SimpleGraph.tokenGraphMap`,
   isomorphisms `SimpleGraph.tokenGraphIso`, complement duality `SimpleGraph.tokenGraphComplIso`,
   and self-complementarity `SimpleGraph.tokenGraphComplIsoSelf` when `Fintype.card V = 2 * k`.
4. **Edge-count formula and concrete witnesses**: Fabila-Monroy et al.'s edge-count identity
   `SimpleGraph.card_edgeFinset_tokenGraph` (`#(tokenGraph G k).edgeFinset =
   (Fintype.card V - 2).choose (k - 1) * #G.edgeFinset` for `1 ≤ k`), together with concrete
   `[Nontrivial]` evaluations on `Fin 4`.

## Main declarations

- `SimpleGraph.tokenGraph`, `SimpleGraph.tokenGraph_def_set`, `SimpleGraph.tokenGraph_adj_set`,
  `SimpleGraph.tokenGraph_def`, `SimpleGraph.tokenGraph_adj`,
  `SimpleGraph.instDecidableRelTokenGraphAdj`,
  `SimpleGraph.tokenGraph_adj_iff_exists_insert_erase`,
  `SimpleGraph.tokenGraph_adj_iff_card_inter_and_symmDiff`,
  `SimpleGraph.card_symmDiff_eq_two_of_tokenGraph_adj`
- `SimpleGraph.tokenGraph_zero`, `SimpleGraph.tokenGraphOneIso`,
  `SimpleGraph.tokenGraphOneIso_apply`, `SimpleGraph.tokenGraphOneIso_symm_apply`,
  `SimpleGraph.tokenGraph_top_eq_johnsonGraph`, `SimpleGraph.tokenGraph_mono`,
  `SimpleGraph.tokenGraph_le_johnsonGraph`
- `SimpleGraph.tokenGraphMap`, `SimpleGraph.tokenGraphMap_apply_val`,
  `SimpleGraph.tokenGraphMap_id`, `SimpleGraph.tokenGraphMap_comp`,
  `SimpleGraph.tokenGraphIso`, `SimpleGraph.tokenGraphIso_apply_val`,
  `SimpleGraph.tokenGraphIso_symm_apply_val`, `SimpleGraph.tokenGraphIso_refl`,
  `SimpleGraph.tokenGraphIso_symm`, `SimpleGraph.tokenGraphIso_trans`,
  `SimpleGraph.tokenGraphComplIso`, `SimpleGraph.tokenGraphComplIso_apply_val`,
  `SimpleGraph.tokenGraphComplIso_symm_apply_val`, `SimpleGraph.tokenGraphComplIsoSelf`,
  `SimpleGraph.tokenGraphComplIsoSelf_apply_val`
- `SimpleGraph.card_edgeFinset_tokenGraph`,
  `SimpleGraph.card_edgeFinset_tokenGraph_cycleGraph_four_two`,
  `SimpleGraph.card_edgeFinset_tokenGraph_bot_fin_four_two`

## References

* Yuanming Luo, *Almost Every Graph Is Reconstructible from Its Token Graphs*, arXiv:2608.22094
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped symmDiff

namespace SimpleGraph

/-! ### 1. Core Definition and Adjacency Characterizations -/

section Core

variable {V : Type*}

/-- The **`k`-token graph** `F_k(G)` of a simple graph `G` on `V`, having vertex set
`{s : Finset V // s.card = k}` and adjacency
`∃ u v, G.Adj u v ∧ symmDiff (s.1 : Set V) (t.1 : Set V) = ({u, v} : Set V)`. -/
@[expose]
def tokenGraph (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {s : Finset V // s.card = k} where
  Adj s t := ∃ u v : V, G.Adj u v ∧
    symmDiff (s.val : Set V) (t.val : Set V) = ({u, v} : Set V)
  symm := ⟨fun _ _ ⟨u, v, huv, hsymm⟩ ↦ ⟨u, v, huv, by rwa [symmDiff_comm]⟩⟩
  loopless := ⟨fun _ ⟨u, _, _, hsymm⟩ ↦ by
    rw [symmDiff_self, Set.bot_eq_empty] at hsymm
    exact hsymm.symm.subset (Set.mem_insert u _)⟩

/-- Set-theoretic definitional unfolding of `SimpleGraph.tokenGraph` adjacency. -/
theorem tokenGraph_def_set (G : SimpleGraph V) (k : ℕ) :
    (tokenGraph G k).Adj = fun s t ↦
      ∃ u v : V, G.Adj u v ∧ symmDiff (s.val : Set V) (t.val : Set V) = ({u, v} : Set V) := rfl

/-- Set-theoretic adjacency characterization for `SimpleGraph.tokenGraph`. -/
@[grind =]
theorem tokenGraph_adj_set (G : SimpleGraph V) (k : ℕ) (s t : {s : Finset V // s.card = k}) :
    (tokenGraph G k).Adj s t ↔
      ∃ u v : V, G.Adj u v ∧ symmDiff (s.val : Set V) (t.val : Set V) = ({u, v} : Set V) := Iff.rfl

/-- Adjacency characterization for `SimpleGraph.tokenGraph`. -/
@[simp, grind =]
theorem tokenGraph_adj [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (tokenGraph G k).Adj s t ↔ ∃ u v : V, G.Adj u v ∧ s.val ∆ t.val = {u, v} := by
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ Finset.coe_injective (by
      rw [Finset.coe_symmDiff, h, Finset.coe_insert, Finset.coe_singleton]),
    fun h ↦ by rw [← Finset.coe_symmDiff, h, Finset.coe_insert, Finset.coe_singleton]⟩

/-- Definitional unfolding of `SimpleGraph.tokenGraph` adjacency. -/
theorem tokenGraph_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    (tokenGraph G k).Adj = fun s t ↦ ∃ u v : V, G.Adj u v ∧ s.val ∆ t.val = {u, v} := by
  funext s t
  exact propext (tokenGraph_adj G k s t)

private lemma mem_sdiff_of_symmDiff_eq_pair [DecidableEq V] {A B : Finset V}
    (hcard : A.card = B.card) {u v : V} (huv : u ≠ v) (hsym : A ∆ B = {u, v}) :
    (u ∈ A ∧ v ∉ A ∧ B = insert v (A.erase u)) ∨
      (v ∈ A ∧ u ∉ A ∧ B = insert u (A.erase v)) := by
  have hmem_u : u ∈ A ∆ B := hsym ▸ Finset.mem_insert_self u {v}
  have hmem_v : v ∈ A ∆ B := hsym ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hu_cases : (u ∈ A \ B) ∨ (u ∈ B \ A) := by
    simpa [Finset.symmDiff_def, Finset.mem_union] using hmem_u
  have hv_cases : (v ∈ A \ B) ∨ (v ∈ B \ A) := by
    simpa [Finset.symmDiff_def, Finset.mem_union] using hmem_v
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hcard_eq : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    omega
  have hsym_card : (A ∆ B).card = 2 := by rw [hsym, Finset.card_pair huv]
  have hsum_card : (A \ B).card + (B \ A).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.symmDiff_def, hsym_card]
  have hcA : (A \ B).card = 1 := by omega
  have hcB : (B \ A).card = 1 := by omega
  rcases hu_cases with huA | huB <;> rcases hv_cases with hvA | hvB
  · have hsub : ({u, v} : Finset V) ⊆ A \ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair huv, hcA] at hle
    omega
  · have hu_mem : u ∈ A := (Finset.mem_sdiff.mp huA).1
    have hu_nmem : u ∉ B := (Finset.mem_sdiff.mp huA).2
    have hv_mem : v ∈ B := (Finset.mem_sdiff.mp hvB).1
    have hv_nmem : v ∉ A := (Finset.mem_sdiff.mp hvB).2
    refine Or.inl ⟨hu_mem, hv_nmem, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxB
      by_cases hxv : x = v
      · exact Or.inl hxv
      · refine Or.inr ⟨fun hxu ↦ hu_nmem (hxu ▸ hxB), ?_⟩
        by_contra hxA
        have hx_sym : x ∈ A ∆ B := Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)
        rw [hsym, Finset.mem_insert, Finset.mem_singleton] at hx_sym
        rcases hx_sym with rfl | rfl
        · exact hu_nmem hxB
        · exact hxv rfl
    · rintro (rfl | ⟨hxu, hxA⟩)
      · exact hv_mem
      · by_contra hxB
        have hx_sym : x ∈ A ∆ B := Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩)
        rw [hsym, Finset.mem_insert, Finset.mem_singleton] at hx_sym
        rcases hx_sym with rfl | rfl
        · exact hxu rfl
        · exact hv_nmem hxA
  · have hv_mem : v ∈ A := (Finset.mem_sdiff.mp hvA).1
    have hv_nmem : v ∉ B := (Finset.mem_sdiff.mp hvA).2
    have hu_mem : u ∈ B := (Finset.mem_sdiff.mp huB).1
    have hu_nmem : u ∉ A := (Finset.mem_sdiff.mp huB).2
    refine Or.inr ⟨hv_mem, hu_nmem, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxB
      by_cases hxu : x = u
      · exact Or.inl hxu
      · refine Or.inr ⟨fun hxv ↦ hv_nmem (hxv ▸ hxB), ?_⟩
        by_contra hxA
        have hx_sym : x ∈ A ∆ B := Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)
        rw [hsym, Finset.mem_insert, Finset.mem_singleton] at hx_sym
        rcases hx_sym with rfl | rfl
        · exact hxu rfl
        · exact hv_nmem hxB
    · rintro (rfl | ⟨hxv, hxA⟩)
      · exact hu_mem
      · by_contra hxB
        have hx_sym : x ∈ A ∆ B := Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩)
        rw [hsym, Finset.mem_insert, Finset.mem_singleton] at hx_sym
        rcases hx_sym with rfl | rfl
        · exact hu_nmem hxA
        · exact hxv rfl
  · have hsub : ({u, v} : Finset V) ⊆ B \ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair huv, hcB] at hle
    omega

private lemma symmDiff_insert_erase_eq [DecidableEq V] {A : Finset V} {u v : V}
    (hu : u ∈ A) (hv : v ∉ A) :
    A ∆ insert v (A.erase u) = {u, v} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all

/-- Single-token-move characterization of adjacency in `SimpleGraph.tokenGraph`: `s` and `t`
are adjacent if and only if `t` is obtained from `s` by sliding one token along an edge
`G.Adj u v`. -/
theorem tokenGraph_adj_iff_exists_insert_erase [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (tokenGraph G k).Adj s t ↔
      ∃ u v : V, G.Adj u v ∧ u ∈ s.val ∧ v ∉ s.val ∧ t.val = insert v (s.val.erase u) := by
  rw [tokenGraph_adj]
  constructor
  · rintro ⟨u, v, huv, hsym⟩
    rcases mem_sdiff_of_symmDiff_eq_pair (s.property.trans t.property.symm) huv.ne hsym with
      ⟨hu, hv, ht⟩ | ⟨hv, hu, ht⟩
    · exact ⟨u, v, huv, hu, hv, ht⟩
    · exact ⟨v, u, huv.symm, hv, hu, ht⟩
  · rintro ⟨u, v, huv, hu, hv, ht⟩
    exact ⟨u, v, huv, ht ▸ symmDiff_insert_erase_eq hu hv⟩

/-- Decidable adjacency instance for `SimpleGraph.tokenGraph` when `[Fintype V]` and
`[DecidableRel G.Adj]`. -/
instance instDecidableRelTokenGraphAdj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (tokenGraph G k).Adj :=
  fun s t ↦ decidable_of_iff
    (∃ u ∈ s.val, ∃ v : V, G.Adj u v ∧ v ∉ s.val ∧ t.val = insert v (s.val.erase u))
    (by
      rw [tokenGraph_adj_iff_exists_insert_erase]
      exact ⟨fun ⟨u, hu, v, huv, hv, ht⟩ ↦ ⟨u, v, huv, hu, hv, ht⟩,
        fun ⟨u, v, huv, hu, hv, ht⟩ ↦ ⟨u, hu, v, huv, hv, ht⟩⟩)

/-- If `s` and `t` are adjacent in `tokenGraph G k`, then `(s.1 ∆ t.1).card = 2`. -/
theorem card_symmDiff_eq_two_of_tokenGraph_adj [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} (hadj : (tokenGraph G k).Adj s t) :
    (s.val ∆ t.val).card = 2 := by
  obtain ⟨u, v, huv, hsym⟩ := (tokenGraph_adj G k s t).mp hadj
  rw [hsym, Finset.card_pair huv.ne]

/-- Intersection and symmetric-difference characterization of adjacency in `tokenGraph G k`:
`s` and `t` are adjacent iff `(s.1 ∩ t.1).card + 1 = k` and the two elements of `s.1 ∆ t.1`
are adjacent in `G`. -/
theorem tokenGraph_adj_iff_card_inter_and_symmDiff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) :
    (tokenGraph G k).Adj s t ↔
      (s.val ∩ t.val).card + 1 = k ∧ ∀ u v : V, u ∈ s.val ∆ t.val → v ∈ s.val ∆ t.val → u ≠ v →
        G.Adj u v := by
  constructor
  · intro hadj
    obtain ⟨u, v, huv, hsym⟩ := (tokenGraph_adj G k s t).mp hadj
    have hcard_sym := card_symmDiff_eq_two_of_tokenGraph_adj hadj
    have hcard_eq : (s.val ∆ t.val).card + 2 * (s.val ∩ t.val).card = s.val.card + t.val.card := by
      have h1 := Finset.card_sdiff_add_card_inter s.val t.val
      have h2 := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm t.val s.val] at h2
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      omega
    rw [hcard_sym, s.property, t.property] at hcard_eq
    refine ⟨by omega, fun x y hx hy hxy ↦ ?_⟩
    rw [hsym, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hxy rfl).elim
  · rintro ⟨hinter, hadj⟩
    have hcard_sym : (s.val ∆ t.val).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_inter s.val t.val
      have h2 := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm t.val s.val] at h2
      rw [s.property] at h1
      rw [t.property] at h2
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      omega
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcard_sym
    have hu : u ∈ s.val ∆ t.val := hpair ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ s.val ∆ t.val := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    exact (tokenGraph_adj G k s t).mpr ⟨u, v, hadj u v hu hv huv, hpair⟩

end Core

/-! ### 2. Boundary Cases and Monotonicity -/

section BoundaryAndMono

variable {V : Type*}

/-- At `k = 0`, `tokenGraph G 0` is edgeless. -/
@[simp, grind =]
theorem tokenGraph_zero (G : SimpleGraph V) : tokenGraph G 0 = ⊥ := by
  ext s t
  simp only [tokenGraph_adj_set, bot_adj, iff_false, not_exists, not_and]
  intro u _ _ hsym
  have hs0 : s.val = ∅ := Finset.card_eq_zero.mp s.property
  have ht0 : t.val = ∅ := Finset.card_eq_zero.mp t.property
  rw [hs0, ht0, Finset.coe_empty, symmDiff_self, Set.bot_eq_empty] at hsym
  exact hsym.symm.subset (Set.mem_insert u _)

/-- Canonical graph isomorphism `tokenGraph G 1 ≃g G` sending `{v}` to `v`. -/
@[expose]
noncomputable def tokenGraphOneIso (G : SimpleGraph V) :
    tokenGraph G 1 ≃g G where
  toEquiv :=
    { toFun := fun s ↦ (Finset.card_eq_one.mp s.property).choose
      invFun := fun v ↦ ⟨{v}, Finset.card_singleton v⟩
      left_inv := fun s ↦ Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec.symm
      right_inv := fun v ↦ by
        have hv := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact Finset.singleton_injective hv.symm }
  map_rel_iff' {s t} := by
    classical
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.property
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp t.property
    have hfa : (Finset.card_eq_one.mp s.property).choose = a :=
      Finset.singleton_injective ((Finset.card_eq_one.mp s.property).choose_spec.symm.trans ha)
    have hfb : (Finset.card_eq_one.mp t.property).choose = b :=
      Finset.singleton_injective ((Finset.card_eq_one.mp t.property).choose_spec.symm.trans hb)
    change G.Adj (Finset.card_eq_one.mp s.property).choose
        (Finset.card_eq_one.mp t.property).choose ↔
      (tokenGraph G 1).Adj s t
    rw [hfa, hfb, tokenGraph_adj_iff_exists_insert_erase]
    constructor
    · intro hab
      refine ⟨a, b, hab, by rw [ha]; exact Finset.mem_singleton_self a, ?_, ?_⟩
      · rw [ha, Finset.mem_singleton]; exact hab.ne.symm
      · rw [ha, hb]; ext x; simp
    · rintro ⟨u, v, huv, hu, _, htb⟩
      rw [ha, Finset.mem_singleton] at hu
      subst hu
      rw [ha, Finset.erase_singleton, hb] at htb
      have hvb : v = b := by simpa [eq_comm] using htb
      rwa [hvb] at huv

/-- Forward evaluation of `SimpleGraph.tokenGraphOneIso` on a singleton `{v}`. -/
@[simp, grind =]
theorem tokenGraphOneIso_apply (G : SimpleGraph V) (v : V) :
    tokenGraphOneIso G ⟨{v}, Finset.card_singleton v⟩ = v :=
  (tokenGraphOneIso G).apply_symm_apply v

/-- Inverse evaluation of `SimpleGraph.tokenGraphOneIso`. -/
@[simp, grind =]
theorem tokenGraphOneIso_symm_apply (G : SimpleGraph V) (v : V) :
    (tokenGraphOneIso G).symm v = ⟨{v}, Finset.card_singleton v⟩ := rfl

/-- The `k`-token graph of the complete graph `⊤ : SimpleGraph V` is `johnsonGraph V k`. -/
@[simp, grind =]
theorem tokenGraph_top_eq_johnsonGraph (V : Type*) [DecidableEq V] (k : ℕ) :
    tokenGraph (⊤ : SimpleGraph V) k = johnsonGraph V k := by
  ext s t
  rw [tokenGraph_adj_iff_card_inter_and_symmDiff, johnsonGraph_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u v _ _ huv ↦ huv⟩⟩

/-- Monotonicity of `SimpleGraph.tokenGraph` with respect to edge inclusion `G ≤ H`. -/
theorem tokenGraph_mono {G H : SimpleGraph V} (h : G ≤ H) (k : ℕ) :
    tokenGraph G k ≤ tokenGraph H k := by
  intro s t hadj
  obtain ⟨u, v, huv, hsym⟩ := (tokenGraph_adj_set G k s t).mp hadj
  exact (tokenGraph_adj_set H k s t).mpr ⟨u, v, h huv, hsym⟩

/-- Every `k`-token graph `tokenGraph G k` is a spanning subgraph of `johnsonGraph V k`. -/
theorem tokenGraph_le_johnsonGraph [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    tokenGraph G k ≤ johnsonGraph V k :=
  (tokenGraph_mono (le_top : G ≤ ⊤) k).trans_eq (tokenGraph_top_eq_johnsonGraph V k)

end BoundaryAndMono

/-! ### 3. Functoriality and Complement Symmetry -/

section FunctorialityAndComplement

variable {V W U : Type*}

/-- Induced graph embedding `tokenGraph G k ↪g tokenGraph H k` from a graph embedding
`f : G ↪g H`. -/
@[expose]
def tokenGraphMap {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (k : ℕ) :
    tokenGraph G k ↪g tokenGraph H k where
  toFun s := ⟨s.val.map f.toEmbedding, by simp [s.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective f.toEmbedding (congrArg Subtype.val h))
  map_rel_iff' {s t} := by
    change (tokenGraph H k).Adj ⟨s.val.map f.toEmbedding, _⟩ ⟨t.val.map f.toEmbedding, _⟩ ↔
      (tokenGraph G k).Adj s t
    rw [tokenGraph_adj_set, tokenGraph_adj_set]
    constructor
    · rintro ⟨a, b, hab, hsym⟩
      have himg : f '' symmDiff (s.val : Set V) (t.val : Set V) = ({a, b} : Set W) := by
        simpa [Finset.coe_map, Set.image_symmDiff f.injective] using hsym
      have ha_mem : a ∈ f '' symmDiff (s.val : Set V) (t.val : Set V) :=
        himg ▸ Set.mem_insert a _
      have hb_mem : b ∈ f '' symmDiff (s.val : Set V) (t.val : Set V) :=
        himg ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
      obtain ⟨u, _, rfl⟩ := ha_mem
      obtain ⟨v, _, rfl⟩ := hb_mem
      refine ⟨u, v, f.map_rel_iff.mp hab, f.injective.image_injective ?_⟩
      rw [himg]
      simp [Set.image_insert_eq]
    · rintro ⟨u, v, huv, hsym⟩
      refine ⟨f u, f v, f.map_rel_iff.mpr huv, ?_⟩
      simp only [Finset.coe_map, RelEmbedding.coe_toEmbedding]
      rw [← Set.image_symmDiff f.injective, hsym]
      simp [Set.image_insert_eq]

/-- Value characterization of `SimpleGraph.tokenGraphMap`. -/
@[simp, grind =]
theorem tokenGraphMap_apply_val
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (k : ℕ)
    (s : {s : Finset V // s.card = k}) :
    (tokenGraphMap f k s).val = s.val.map f.toEmbedding := rfl

/-- `SimpleGraph.tokenGraphMap` preserves identity embeddings. -/
theorem tokenGraphMap_id (G : SimpleGraph V) (k : ℕ) :
    tokenGraphMap (Embedding.refl : G ↪g G) k = Embedding.refl := by
  ext s; simp

/-- `SimpleGraph.tokenGraphMap` respects composition of embeddings. -/
theorem tokenGraphMap_comp
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (g : H ↪g K) (f : G ↪g H) (k : ℕ) :
    tokenGraphMap (g.comp f) k = (tokenGraphMap g k).comp (tokenGraphMap f k) := by
  ext s; simp [Finset.map_map]

/-- Functorial graph isomorphism `tokenGraph G k ≃g tokenGraph H k` induced by `e : G ≃g H`. -/
@[expose]
def tokenGraphIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    tokenGraph G k ≃g tokenGraph H k where
  toFun s := ⟨s.val.map e.toEquiv.toEmbedding, by simp [s.property]⟩
  invFun t := ⟨t.val.map e.symm.toEquiv.toEmbedding, by simp [t.property]⟩
  left_inv s := Subtype.ext <| by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hba⟩ ↦ by rw [← hba, ← hab, e.symm_apply_apply]; exact hb,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv t := Subtype.ext <| by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨b, ⟨a, ha, hab⟩, hba⟩ ↦ by rw [← hba, ← hab, e.apply_symm_apply]; exact ha,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' {s t} :=
    (tokenGraphMap e.toEmbedding k).map_rel_iff' (a := s) (b := t)

/-- Forward value characterization of `SimpleGraph.tokenGraphIso`. -/
@[simp, grind =]
theorem tokenGraphIso_apply_val
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (s : {s : Finset V // s.card = k}) :
    (tokenGraphIso e k s).val = s.val.map e.toEquiv.toEmbedding := rfl

/-- Inverse value characterization of `SimpleGraph.tokenGraphIso`. -/
@[simp, grind =]
theorem tokenGraphIso_symm_apply_val
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (t : {t : Finset W // t.card = k}) :
    ((tokenGraphIso e k).symm t).val = t.val.map e.symm.toEquiv.toEmbedding := rfl

/-- `SimpleGraph.tokenGraphIso` preserves the identity isomorphism. -/
theorem tokenGraphIso_refl (G : SimpleGraph V) (k : ℕ) :
    tokenGraphIso (Iso.refl : G ≃g G) k = Iso.refl := by
  ext s x
  simp only [tokenGraphIso_apply_val, RelIso.refl_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `SimpleGraph.tokenGraphIso` commutes with inverse graph isomorphisms. -/
theorem tokenGraphIso_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    tokenGraphIso e.symm k = (tokenGraphIso e k).symm := by
  ext t y
  simp

/-- `SimpleGraph.tokenGraphIso` respects composition of graph isomorphisms. -/
theorem tokenGraphIso_trans
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (e₁ : G ≃g H) (e₂ : H ≃g K) (k : ℕ) :
    tokenGraphIso (e₁.trans e₂) k = (tokenGraphIso e₁ k).trans (tokenGraphIso e₂ k) := by
  ext s x
  simp only [tokenGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Complement duality `tokenGraph G k ≃g tokenGraph G (Fintype.card V - k)` when
`k ≤ Fintype.card V`, via `sᶜ ∆ tᶜ = s ∆ t`. -/
@[expose]
def tokenGraphComplIso [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    tokenGraph G k ≃g tokenGraph G (Fintype.card V - k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩
  invFun t := ⟨t.valᶜ, by rw [Finset.card_compl, t.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)
  map_rel_iff' {s t} := by
    change (tokenGraph G (Fintype.card V - k)).Adj ⟨s.valᶜ, _⟩ ⟨t.valᶜ, _⟩ ↔
      (tokenGraph G k).Adj s t
    rw [tokenGraph_adj, tokenGraph_adj, compl_symmDiff_compl]

/-- Forward value characterization of `SimpleGraph.tokenGraphComplIso`. -/
@[simp, grind =]
theorem tokenGraphComplIso_apply_val [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (s : {s : Finset V // s.card = k}) :
    (tokenGraphComplIso G hk s).val = s.valᶜ := rfl

/-- Inverse value characterization of `SimpleGraph.tokenGraphComplIso`. -/
@[simp, grind =]
theorem tokenGraphComplIso_symm_apply_val [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (t : {t : Finset V // t.card = Fintype.card V - k}) :
    ((tokenGraphComplIso G hk).symm t).val = t.valᶜ := rfl

/-- When `Fintype.card V = 2 * k`, complementation `s ↦ sᶜ` is a graph automorphism of
`tokenGraph G k`. -/
@[expose]
def tokenGraphComplIsoSelf [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hcard : Fintype.card V = 2 * k) :
    tokenGraph G k ≃g tokenGraph G k where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]; omega⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)
  map_rel_iff' {s t} := by
    change (tokenGraph G k).Adj ⟨s.valᶜ, _⟩ ⟨t.valᶜ, _⟩ ↔ (tokenGraph G k).Adj s t
    rw [tokenGraph_adj, tokenGraph_adj, compl_symmDiff_compl]

/-- Value characterization of `SimpleGraph.tokenGraphComplIsoSelf`. -/
@[simp, grind =]
theorem tokenGraphComplIsoSelf_apply_val [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hcard : Fintype.card V = 2 * k) (s : {s : Finset V // s.card = k}) :
    (tokenGraphComplIsoSelf G hcard s).val = s.valᶜ := rfl

end FunctorialityAndComplement

/-! ### 4. Edge-Count Formula and Concrete Witnesses -/

section EdgeCount

variable {V : Type*}

private lemma card_sdiff_eq_one_of_tokenGraph_adj [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {A B : {s : Finset V // s.card = k}} (hadj : (tokenGraph G k).Adj A B) :
    (A.val \ B.val).card = 1 ∧ (B.val \ A.val).card = 1 := by
  have hinter : (A.val ∩ B.val).card + 1 = k :=
    ((tokenGraph_adj_iff_card_inter_and_symmDiff G k A B).mp hadj).1
  have h1 := Finset.card_sdiff_add_card_inter A.val B.val
  have h2 := Finset.card_sdiff_add_card_inter B.val A.val
  rw [Finset.inter_comm B.val A.val] at h2
  rw [A.property] at h1
  rw [B.property] at h2
  omega

private noncomputable def tokenPairToBaseOpt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Sym2 {s : Finset V // s.card = k} → Option (Sym2 V) :=
  Sym2.lift
    ⟨fun A B ↦
      if h : (tokenGraph G k).Adj A B then
        let hcard := card_sdiff_eq_one_of_tokenGraph_adj h
        let hu := Finset.card_eq_one.mp hcard.1
        let hv := Finset.card_eq_one.mp hcard.2
        some s(hu.choose, hv.choose)
      else none,
    fun A B ↦ by
      by_cases h : (tokenGraph G k).Adj A B
      · have h' : (tokenGraph G k).Adj B A := h.symm
        simp only [h, h', ↓reduceDIte, Option.some.injEq]
        rw [Sym2.eq_swap]
      · have h' : ¬ (tokenGraph G k).Adj B A := fun hba ↦ h hba.symm
        simp only [h, h', ↓reduceDIte]⟩

private lemma tokenPairToBaseOpt_mk [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A B : {s : Finset V // s.card = k}}
    (h : (tokenGraph G k).Adj A B) {u v : V} (hu : A.val \ B.val = {u}) (hv : B.val \ A.val = {v}) :
    tokenPairToBaseOpt G k s(A, B) = some s(u, v) := by
  dsimp [tokenPairToBaseOpt]
  split_ifs
  congr 1
  have h1 := (Finset.card_eq_one.mp (card_sdiff_eq_one_of_tokenGraph_adj h).1).choose_spec
  have h2 := (Finset.card_eq_one.mp (card_sdiff_eq_one_of_tokenGraph_adj h).2).choose_spec
  rw [Finset.singleton_injective (h1.symm.trans hu),
    Finset.singleton_injective (h2.symm.trans hv)]

private lemma tokenPairToBaseOpt_mem_edgeSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {E : Sym2 {s : Finset V // s.card = k}}
    (hE : E ∈ (tokenGraph G k).edgeSet) :
    ∃ e ∈ G.edgeSet, tokenPairToBaseOpt G k E = some e := by
  induction E using Sym2.ind with | _ A B =>
  have hadj : (tokenGraph G k).Adj A B := (SimpleGraph.mem_edgeSet _).mp hE
  have hcard := card_sdiff_eq_one_of_tokenGraph_adj hadj
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard.1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard.2
  have hsym := ((tokenGraph_adj_iff_card_inter_and_symmDiff G k A B).mp hadj).2
  have hu_mem : u ∈ A.val \ B.val := hu ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ B.val \ A.val := hv ▸ Finset.mem_singleton_self v
  have hne : u ≠ v := fun heq ↦
    (Finset.mem_sdiff.mp hu_mem).2 (heq ▸ (Finset.mem_sdiff.mp hv_mem).1)
  have huv : G.Adj u v := hsym u v
    (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hu_mem)))
    (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hv_mem))) hne
  exact ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr huv, tokenPairToBaseOpt_mk hadj hu hv⟩

private def tokenPairToCommon [DecidableEq V] {k : ℕ} :
    Sym2 {s : Finset V // s.card = k} → Finset V :=
  Sym2.lift ⟨fun A B ↦ A.val ∩ B.val, fun _ _ ↦ Finset.inter_comm _ _⟩

private lemma tokenPairToCommon_mk [DecidableEq V] {k : ℕ} (A B : {s : Finset V // s.card = k}) :
    tokenPairToCommon s(A, B) = A.val ∩ B.val := rfl

private lemma mem_tokenPairToCommon_notMem_base [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {E : Sym2 {s : Finset V // s.card = k}}
    (hE : E ∈ (tokenGraph G k).edgeSet) {e : Sym2 V}
    (he : tokenPairToBaseOpt G k E = some e) {x : V} (hx : x ∈ tokenPairToCommon E) : x ∉ e := by
  induction E using Sym2.ind with | _ A B =>
  have hadj : (tokenGraph G k).Adj A B := (SimpleGraph.mem_edgeSet _).mp hE
  have hcard := card_sdiff_eq_one_of_tokenGraph_adj hadj
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard.1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard.2
  have he_eq : some s(u, v) = some e := (tokenPairToBaseOpt_mk hadj hu hv).symm.trans he
  obtain rfl : s(u, v) = e := Option.some.inj he_eq
  rw [tokenPairToCommon_mk] at hx
  have hu_mem : u ∈ A.val \ B.val := hu ▸ Finset.mem_singleton_self u
  have hv_mem : v ∈ B.val \ A.val := hv ▸ Finset.mem_singleton_self v
  simp only [Sym2.mem_iff]
  rintro (rfl | rfl)
  · exact (Finset.mem_sdiff.mp hu_mem).2 (Finset.mem_inter.mp hx).2
  · exact (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_inter.mp hx).1

private lemma card_tokenPairToCommon [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {E : Sym2 {s : Finset V // s.card = k}} (hE : E ∈ (tokenGraph G k).edgeSet) :
    (tokenPairToCommon E).card = k - 1 := by
  induction E using Sym2.ind with | _ A B =>
  have hadj : (tokenGraph G k).Adj A B := (SimpleGraph.mem_edgeSet _).mp hE
  rw [tokenPairToCommon_mk]
  have hinter := ((tokenGraph_adj_iff_card_inter_and_symmDiff G k A B).mp hadj).1
  omega

private def basePairToTokenOpt [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (R : Finset V) (hRcard : R.card = k - 1) :
    Sym2 V → Option (Sym2 {s : Finset V // s.card = k}) :=
  Sym2.lift
    ⟨fun u v ↦
      if h : G.Adj u v ∧ u ∉ R ∧ v ∉ R then
        let A : {s : Finset V // s.card = k} :=
          ⟨insert u R, by rw [Finset.card_insert_of_notMem h.2.1, hRcard]; omega⟩
        let B : {s : Finset V // s.card = k} :=
          ⟨insert v R, by rw [Finset.card_insert_of_notMem h.2.2, hRcard]; omega⟩
        some s(A, B)
      else none,
    fun u v ↦ by
      dsimp only
      split_ifs with h₁ h₂ h₃
      · simp only [Option.some.injEq]
        exact Sym2.eq_swap
      · exact (h₂ ⟨h₁.1.symm, h₁.2.2, h₁.2.1⟩).elim
      · exact (h₁ ⟨h₃.1.symm, h₃.2.2, h₃.2.1⟩).elim
      · rfl⟩

private lemma basePairToTokenOpt_mk [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) {R : Finset V} (hRcard : R.card = k - 1) {u v : V}
    (huv : G.Adj u v) (huR : u ∉ R) (hvR : v ∉ R) :
    basePairToTokenOpt (G := G) hk R hRcard s(u, v) =
      some s(⟨insert u R, by rw [Finset.card_insert_of_notMem huR, hRcard]; omega⟩,
        ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩) := by
  dsimp [basePairToTokenOpt]
  split_ifs with h
  · rfl
  · exact (h ⟨huv, huR, hvR⟩).elim

private lemma basePairToTokenOpt_mem_edgeSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {e : Sym2 V} (he : e ∈ G.edgeSet) {R : Finset V}
    (hRsub : R ⊆ Finset.univ.filter (· ∉ e)) (hRcard : R.card = k - 1) :
    ∃ E ∈ (tokenGraph G k).edgeSet, basePairToTokenOpt (G := G) hk R hRcard e = some E := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := (SimpleGraph.mem_edgeSet _).mp he
  have huR : u ∉ R := fun h ↦ (Finset.mem_filter.mp (hRsub h)).2 (by simp)
  have hvR : v ∉ R := fun h ↦ (Finset.mem_filter.mp (hRsub h)).2 (by simp)
  let A : {s : Finset V // s.card = k} :=
    ⟨insert u R, by rw [Finset.card_insert_of_notMem huR, hRcard]; omega⟩
  let B : {s : Finset V // s.card = k} :=
    ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩
  have hadj : (tokenGraph G k).Adj A B := by
    rw [tokenGraph_adj]
    refine ⟨u, v, huv, ?_⟩
    ext x
    simp only [A, B, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxu : x = u <;> by_cases hxv : x = v <;> by_cases hxR : x ∈ R <;>
      simp_all [huv.ne]
  exact ⟨s(A, B), (SimpleGraph.mem_edgeSet _).mpr hadj, basePairToTokenOpt_mk hk hRcard huv huR hvR⟩

private noncomputable def tokenEdgeEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (tokenGraph G k).edgeSet ≃
      Σ e : G.edgeSet, {R : Finset V // R ⊆ Finset.univ.filter (· ∉ e.val) ∧ R.card = k - 1} where
  toFun E :=
    let h := tokenPairToBaseOpt_mem_edgeSet E.property
    let e : G.edgeSet := ⟨h.choose, h.choose_spec.1⟩
    ⟨e, ⟨tokenPairToCommon E.val,
      fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, mem_tokenPairToCommon_notMem_base E.property h.choose_spec.2 hx⟩,
      card_tokenPairToCommon E.property⟩⟩
  invFun p :=
    let h := basePairToTokenOpt_mem_edgeSet hk p.1.property p.2.property.1 p.2.property.2
    ⟨h.choose, h.choose_spec.1⟩
  left_inv E := by
    rcases E with ⟨E, hE⟩
    induction E using Sym2.ind with | _ A B =>
    have hadj : (tokenGraph G k).Adj A B := (SimpleGraph.mem_edgeSet _).mp hE
    have hcard := card_sdiff_eq_one_of_tokenGraph_adj hadj
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard.1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard.2
    have hto := tokenPairToBaseOpt_mem_edgeSet hE
    have he_eq : hto.choose = s(u, v) := Option.some.inj
      (hto.choose_spec.2.symm.trans (tokenPairToBaseOpt_mk hadj hu hv))
    have hu_mem : u ∈ A.val \ B.val := hu ▸ Finset.mem_singleton_self u
    have hv_mem : v ∈ B.val \ A.val := hv ▸ Finset.mem_singleton_self v
    have hA_eq : insert u (A.val ∩ B.val) = A.val := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · rintro (rfl | ⟨hxA, _⟩); exacts [(Finset.mem_sdiff.mp hu_mem).1, hxA]
      · intro hxA
        by_cases hxB : x ∈ B.val
        · exact Or.inr ⟨hxA, hxB⟩
        · have hx_sd : x ∈ A.val \ B.val := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
          rw [hu, Finset.mem_singleton] at hx_sd
          exact Or.inl hx_sd
    have hB_eq : insert v (A.val ∩ B.val) = B.val := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · rintro (rfl | ⟨_, hxB⟩); exacts [(Finset.mem_sdiff.mp hv_mem).1, hxB]
      · intro hxB
        by_cases hxA : x ∈ A.val
        · exact Or.inr ⟨hxA, hxB⟩
        · have hx_sd : x ∈ B.val \ A.val := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
          rw [hv, Finset.mem_singleton] at hx_sd
          exact Or.inl hx_sd
    have huR : u ∉ A.val ∩ B.val := fun h ↦ (Finset.mem_sdiff.mp hu_mem).2 (Finset.mem_inter.mp h).2
    have hvR : v ∉ A.val ∩ B.val := fun h ↦ (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_inter.mp h).1
    have huv : G.Adj u v := (SimpleGraph.mem_edgeSet _).mp (he_eq ▸ hto.choose_spec.1)
    have hinv := basePairToTokenOpt_mem_edgeSet (G := G) hk hto.choose_spec.1
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, mem_tokenPairToCommon_notMem_base hE hto.choose_spec.2 hx⟩)
      (card_tokenPairToCommon hE)
    have hmk : basePairToTokenOpt (G := G) hk (tokenPairToCommon s(A, B))
        (card_tokenPairToCommon hE) hto.choose = some s(A, B) := by
      rw [he_eq]
      have hcomm : tokenPairToCommon s(A, B) = A.val ∩ B.val := rfl
      have hsub := basePairToTokenOpt_mk (G := G) hk (card_tokenPairToCommon hE) huv
        (by simpa [hcomm] using huR) (by simpa [hcomm] using hvR)
      refine hsub.trans ?_
      congr 1
      have hA_sub : (⟨insert u (tokenPairToCommon s(A, B)), by
          rw [Finset.card_insert_of_notMem (by simpa [hcomm] using huR),
            card_tokenPairToCommon hE]; omega⟩ : {s : Finset V // s.card = k}) = A :=
        Subtype.ext (by simp [hcomm, hA_eq])
      have hB_sub : (⟨insert v (tokenPairToCommon s(A, B)), by
          rw [Finset.card_insert_of_notMem (by simpa [hcomm] using hvR),
            card_tokenPairToCommon hE]; omega⟩ : {s : Finset V // s.card = k}) = B :=
        Subtype.ext (by simp [hcomm, hB_eq])
      rw [hA_sub, hB_sub]
    exact Subtype.ext (Option.some.inj (hinv.choose_spec.2.symm.trans hmk))
  right_inv p := by
    rcases p with ⟨⟨e, he⟩, ⟨R, hRsub, hRcard⟩⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := (SimpleGraph.mem_edgeSet _).mp he
    have huR : u ∉ R := fun h ↦ (Finset.mem_filter.mp (hRsub h)).2 (by simp)
    have hvR : v ∉ R := fun h ↦ (Finset.mem_filter.mp (hRsub h)).2 (by simp)
    let A : {s : Finset V // s.card = k} :=
      ⟨insert u R, by rw [Finset.card_insert_of_notMem huR, hRcard]; omega⟩
    let B : {s : Finset V // s.card = k} :=
      ⟨insert v R, by rw [Finset.card_insert_of_notMem hvR, hRcard]; omega⟩
    have hinv := basePairToTokenOpt_mem_edgeSet (G := G) hk he hRsub hRcard
    have hE_eq : hinv.choose = s(A, B) := Option.some.inj
      (hinv.choose_spec.2.symm.trans (basePairToTokenOpt_mk hk hRcard huv huR hvR))
    have hadj : (tokenGraph G k).Adj A B :=
      (SimpleGraph.mem_edgeSet _).mp (hE_eq ▸ hinv.choose_spec.1)
    have hAB_sdiff1 : A.val \ B.val = {u} := by
      ext x
      simp only [A, B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxR, hnot⟩
        · rfl
        · exact (hnot (Or.inr hxR)).elim
      · rintro rfl
        exact ⟨Or.inl rfl, by rintro (h | h); exacts [huv.ne h, huR h]⟩
    have hAB_sdiff2 : B.val \ A.val = {v} := by
      ext x
      simp only [A, B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxR, hnot⟩
        · rfl
        · exact (hnot (Or.inr hxR)).elim
      · rintro rfl
        exact ⟨Or.inl rfl, by rintro (h | h); exacts [huv.ne.symm h, hvR h]⟩
    have hAB_inter : A.val ∩ B.val = R := by
      ext x
      simp only [A, B, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxR, h2⟩
        · rcases h2 with h | h
          · exact (huv.ne h).elim
          · exact h
        · exact hxR
      · intro hxR
        exact ⟨Or.inr hxR, Or.inr hxR⟩
    have hto := tokenPairToBaseOpt_mem_edgeSet hinv.choose_spec.1
    have hbase : hto.choose = s(u, v) := by
      apply Option.some.inj
      rw [← hto.choose_spec.2, hE_eq]
      exact tokenPairToBaseOpt_mk hadj hAB_sdiff1 hAB_sdiff2
    have hcomm : tokenPairToCommon hinv.choose = R := by
      rw [hE_eq, tokenPairToCommon_mk, hAB_inter]
    exact Sigma.ext (Subtype.ext hbase)
      ((Subtype.heq_iff_coe_eq fun _ ↦ by
        rw [show ((⟨(tokenPairToBaseOpt_mem_edgeSet
          (basePairToTokenOpt_mem_edgeSet hk he hRsub hRcard).choose_spec.1).choose,
          (tokenPairToBaseOpt_mem_edgeSet
            (basePairToTokenOpt_mem_edgeSet hk he hRsub hRcard).choose_spec.1).choose_spec.1⟩ :
          G.edgeSet) : Sym2 V) = s(u, v) from hbase]).mpr hcomm)

/-- **Token-graph edge count** (Fabila-Monroy et al. 2012): for any finite graph `G` on `V` and
every `k ≥ 1`, the number of edges of `tokenGraph G k` equals
`(Fintype.card V - 2).choose (k - 1) * #G.edgeFinset`. -/
theorem card_edgeFinset_tokenGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    #(tokenGraph G k).edgeFinset = (Fintype.card V - 2).choose (k - 1) * #G.edgeFinset := by
  classical
  have hL : #(tokenGraph G k).edgeFinset = Fintype.card (tokenGraph G k).edgeSet := by
    rw [← Set.toFinset_card]; rfl
  have hR : #G.edgeFinset = Fintype.card G.edgeSet := by
    rw [← Set.toFinset_card]; rfl
  rw [hL, hR, Fintype.card_congr (tokenEdgeEquiv G hk), Fintype.card_sigma]
  have hfib : ∀ e : G.edgeSet,
      Fintype.card {R : Finset V // R ⊆ Finset.univ.filter (· ∉ e.val) ∧ R.card = k - 1} =
        (Fintype.card V - 2).choose (k - 1) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := ((SimpleGraph.mem_edgeSet _).mp he).ne
    let U : Finset V := Finset.univ.filter (· ∉ s(u, v))
    have hU_eq : U = (Finset.univ \ {u, v} : Finset V) := by
      ext x; simp [U, Sym2.mem_iff, not_or]
    have hU_card : U.card = Fintype.card V - 2 := by
      rw [hU_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair huv]
    let eR : {R : Finset V // R ⊆ U ∧ R.card = k - 1} ≃ U.powersetCard (k - 1) :=
      { toFun := fun R ↦ ⟨R.val, Finset.mem_powersetCard.mpr R.property⟩
        invFun := fun R ↦ ⟨R.val, Finset.mem_powersetCard.mp R.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eR, Fintype.card_coe, Finset.card_powersetCard, hU_card]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Positive `[Nontrivial]` witness: the `2`-token graph of `cycleGraph 4` has `8` edges. -/
theorem card_edgeFinset_tokenGraph_cycleGraph_four_two :
    #(tokenGraph (cycleGraph 4) 2).edgeFinset = 8 := by
  rw [card_edgeFinset_tokenGraph (cycleGraph 4) (by decide)]
  have hc : #(cycleGraph 4).edgeFinset = 4 := by decide
  rw [hc, Fintype.card_fin]
  decide

/-- Negative/boundary `[Nontrivial]` witness: the `2`-token graph of the edgeless graph
`⊥ : SimpleGraph (Fin 4)` has `0` edges. -/
theorem card_edgeFinset_tokenGraph_bot_fin_four_two :
    #(tokenGraph (⊥ : SimpleGraph (Fin 4)) 2).edgeFinset = 0 := by
  rw [card_edgeFinset_tokenGraph (⊥ : SimpleGraph (Fin 4)) (by decide)]
  simp

end EdgeCount

end SimpleGraph
