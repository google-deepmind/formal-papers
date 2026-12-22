module

public import PaperLib.Combinatorics.Hypergraph.TightComponent
public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# Tight-Cycle Covers, Subhypergraph Ramsey Numbers, and Hypergraph Cycle Conjectures

This module develops total `k`-uniform tight cycles, two-colour vertex-disjoint monochromatic
tight-cycle covers, subhypergraph two-colour Ramsey numbers, and canonical open conjectures for
finite `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`) under standard Lean axioms:

1. **Total `k`-uniform tight cycles** (`namespace Combinatorics`): `tightCycleTotal k m`, defined
   for all `k, m : ℕ` without domain guards, agreeing with `TauCeti.UniformHypergraph.tightCycle`
   when `k ≤ m`, collapsing to `complete k (Fin k)` at `m = k` (`1 ≤ k`) and to `empty k (Fin m)`
   when `m < k`, together with tight-path embeddings `tightPath_embeds_tightCycle` and
   `tightPath_embeds_tightCycleTotal`.
2. **Tight-cycle vertex sets, two-colour covers, and multi-cycle covers**
   (`namespace TauCeti.UniformHypergraph`): `IsTightCycleSet`, `HasDisjointMonoTightCycleCover`,
   and `HasDisjointMonoTightCycleFamily`, with `_def` / `@[simp, grind =] _iff` characterizations,
   monotonicity, colour-swap symmetry, `mapEquiv` / `Iso` invariance, real-threshold equivalence,
   and embedding of two-cycle covers into `t`-cycle families (`2 ≤ t`).
3. **Subhypergraph two-colour Ramsey arrows and Ramsey numbers**
   (`namespace TauCeti.UniformHypergraph`): `IsEdgeRamsey₂`, `IsEdgeRamseyDiag`,
   `edgeRamseyNumber₂`, and `ramseyNumber`, with finiteness via `Finset.exists_isHypergraphRamsey₂`,
   threshold characterizations, host and pattern embedding monotonicity, and colour symmetry.
4. **Approximate Lehel cover property and open conjectures** (`namespace Combinatorics`):
   `HasApproxLehelCover`, the Haxell–Łuczak–Peng–Rödl–Ruciński–Skokan tight-cycle Ramsey
   conjecture (`TightCycleRamseyConjectureAt`, `TightCycleRamseyConjecture`), Pfenninger's
   constant-defect hypergraph Lehel conjecture (`HypergraphLehelDefectConjectureAt`,
   `HypergraphLehelDefectConjecture`), conditional implications, unconditional `k = 1` and
   constant-colouring base cases, and `[Nontrivial]` separation witnesses.

## Main declarations

- `Combinatorics.tightCycleTotal`, `Combinatorics.tightPath_embeds_tightCycle`,
  `Combinatorics.tightPath_embeds_tightCycleTotal`
- `TauCeti.UniformHypergraph.IsTightCycleSet`,
  `TauCeti.UniformHypergraph.HasDisjointMonoTightCycleCover`,
  `TauCeti.UniformHypergraph.HasDisjointMonoTightCycleFamily`
- `TauCeti.UniformHypergraph.IsEdgeRamsey₂`, `TauCeti.UniformHypergraph.IsEdgeRamseyDiag`,
  `TauCeti.UniformHypergraph.edgeRamseyNumber₂`, `TauCeti.UniformHypergraph.ramseyNumber`
- `Combinatorics.HasApproxLehelCover`,
  `Combinatorics.TightCycleRamseyConjectureAt`, `Combinatorics.TightCycleRamseyConjecture`,
  `Combinatorics.HypergraphLehelDefectConjectureAt`,
  `Combinatorics.HypergraphLehelDefectConjecture`
- `Combinatorics.hasDisjointMonoTightCycleCover_const`,
  `Combinatorics.hasDisjointMonoTightCycleCover_one`,
  `Combinatorics.hypergraphLehelDefectConjectureAt_one`,
  `Combinatorics.hasApproxLehelCover_one`,
  `Combinatorics.exists_nontrivial_tightCycleCover_witnesses`

## References

* David Conlon, Jacob Fox, Benjamin Gunby, Xiaoyu He, Dhruv Mubayi, et al., *On Off-Diagonal
  Hypergraph Ramsey Numbers*, arXiv:2404.02021 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Total `k`-Uniform Tight Cycles -/

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph

section TightCycleTotal

/-- The total **`k`-uniform tight cycle** on `Fin m` without requiring `k ≤ m`: its hyperedges
are all length-`k` cyclic arcs `cyclicArcFinset m k i` that have cardinality `k`. -/
def tightCycleTotal (k m : ℕ) : UniformHypergraph k (Fin m) where
  edges := ((univ : Finset (Fin m)).image (cyclicArcFinset m k)).filter (fun e ↦ #e = k)
  edge_card _ he := (mem_filter.mp he).2

/-- Definitional unfolding of `tightCycleTotal k m`. -/
lemma tightCycleTotal_def (k m : ℕ) :
    tightCycleTotal k m =
      ⟨((univ : Finset (Fin m)).image (cyclicArcFinset m k)).filter (fun e ↦ #e = k),
        fun _ he ↦ (mem_filter.mp he).2⟩ := by rfl

/-- The hyperedge finset of `tightCycleTotal k m`. -/
lemma edges_tightCycleTotal (k m : ℕ) :
    (tightCycleTotal k m).edges =
      ((univ : Finset (Fin m)).image (cyclicArcFinset m k)).filter (fun e ↦ #e = k) := by rfl

/-- Membership characterization of `(tightCycleTotal k m).edges`. -/
@[simp, grind =] lemma mem_edges_tightCycleTotal_iff {k m : ℕ} {e : Finset (Fin m)} :
    e ∈ (tightCycleTotal k m).edges ↔ k ≤ m ∧ ∃ i : Fin m, e = cyclicArcFinset m k i := by
  rw [edges_tightCycleTotal, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, _, rfl⟩, hcard⟩
    have hle : #(cyclicArcFinset m k i) ≤ m :=
      (card_le_univ _).trans_eq (Fintype.card_fin m)
    exact ⟨hcard ▸ hle, i, rfl⟩
  · rintro ⟨hkm, i, rfl⟩
    exact ⟨⟨i, mem_univ i, rfl⟩, card_cyclicArcFinset hkm i⟩

/-- Whenever `k ≤ m`, `tightCycleTotal k m` agrees with `tightCycle k m hkm`. -/
theorem tightCycleTotal_eq_tightCycle_of_le {k m : ℕ} (hkm : k ≤ m) :
    tightCycleTotal k m = tightCycle k m hkm := by
  ext e
  rw [mem_edges_tightCycleTotal_iff, mem_tightCycle_edges_iff]
  exact and_iff_right hkm

/-- Whenever `k < m`, `tightCycleTotal k m` agrees with `tightCycle k m hkm.le`. -/
theorem tightCycleTotal_eq_tightCycle {k m : ℕ} (hkm : k < m) :
    tightCycleTotal k m = tightCycle k m hkm.le :=
  tightCycleTotal_eq_tightCycle_of_le hkm.le

/-- When `1 ≤ k`, `tightCycleTotal k k` equals the complete `k`-uniform hypergraph on `Fin k`. -/
theorem tightCycleTotal_self {k : ℕ} (hk : 1 ≤ k) :
    tightCycleTotal k k = complete k (Fin k) := by
  ext e
  rw [mem_edges_tightCycleTotal_iff, mem_edges_complete]
  constructor
  · rintro ⟨_, i, rfl⟩
    rw [cyclicArcFinset_self, card_univ, Fintype.card_fin]
  · intro hcard
    have hEq : e = univ := eq_univ_of_card e (by rw [Fintype.card_fin]; exact hcard)
    exact ⟨le_rfl, ⟨0, hk⟩, hEq.trans (cyclicArcFinset_self k ⟨0, hk⟩).symm⟩

/-- When `m < k`, `tightCycleTotal k m` has no edges and equals `empty k (Fin m)`. -/
theorem tightCycleTotal_eq_empty_of_lt {k m : ℕ} (hmk : m < k) :
    tightCycleTotal k m = empty k (Fin m) := by
  ext e
  rw [mem_edges_tightCycleTotal_iff, edges_empty]
  simp only [notMem_empty, iff_false, not_and]
  omega

/-- For `l ≤ m` and `k < m`, the tight path `tightPath k l` embeds into `tightCycle k m hkm.le`
via `Fin.castLEEmb hlm`. -/
theorem tightPath_embeds_tightCycle {k l m : ℕ} (hlm : l ≤ m) (hkm : k < m) :
    (tightPath k l).Embeds (tightCycle k m hkm.le) := by
  refine (isEmbed_iff.mpr ⟨(Fin.castLEEmb hlm).injective, isHom_iff.mpr fun e he ↦ ?_⟩).embeds
  rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  rw [mem_tightCycle_edges_iff]
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨⟨0, hkm⟩, by simp⟩
  · have hi_lt : i < m := by omega
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    ext x
    simp only [mem_image, mem_tightPathEdge_iff, Fin.castLEEmb_apply, Fin.ext_iff,
      Fin.val_castLE, mem_cyclicArcFinset_iff]
    constructor
    · rintro ⟨a, ⟨hia, haik⟩, hax⟩
      refine ⟨a.val - i, by omega, ?_⟩
      rw [Nat.add_sub_of_le hia, Nat.mod_eq_of_lt (by omega), hax]
    · rintro ⟨j, hjk, hjx⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hjx
      exact ⟨⟨i + j, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hjx⟩

/-- For `1 ≤ k ≤ l ≤ m`, the tight path `tightPath k l` embeds into `tightCycleTotal k m`. -/
theorem tightPath_embeds_tightCycleTotal {k l m : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) :
    (tightPath k l).Embeds (tightCycleTotal k m) := by
  have hkm : k ≤ m := hkl.trans hlm
  rw [tightCycleTotal_eq_tightCycle_of_le hkm]
  by_cases heq : k = m
  · subst heq
    have hlm' : l = k := by omega
    subst hlm'
    refine (isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩).embeds
    rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [mem_tightCycle_edges_iff]
    refine ⟨⟨0, hk⟩, ?_⟩
    ext x
    simp [mem_tightPathEdge_iff, cyclicArcFinset_self, x.isLt]
  · exact tightPath_embeds_tightCycle hlm (lt_of_le_of_ne hkm heq)

end TightCycleTotal

end Combinatorics

/-! ### 2. Tight-Cycle Vertex Covers and Subhypergraph Two-Colour Ramsey Numbers -/

namespace TauCeti.UniformHypergraph

open Combinatorics

section TightCycleCover

/-- A finite vertex subset `S : Finset V` is a **tight-cycle vertex set** in `G` if `S = ∅` or
`k ≤ #S` and some bijection `Fin #S ↪ V` onto `S` embeds `tightCycleTotal k #S` into `G`. -/
def IsTightCycleSet {k : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (S : Finset V) : Prop :=
  S = ∅ ∨ (k ≤ #S ∧ ∃ f : Fin #S ↪ V, univ.map f = S ∧ (tightCycleTotal k #S).IsEmbed G f)

/-- Definitional unfolding of `G.IsTightCycleSet S`. -/
lemma isTightCycleSet_def {k : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (S : Finset V) :
    G.IsTightCycleSet S =
      (S = ∅ ∨ (k ≤ #S ∧
        ∃ f : Fin #S ↪ V, univ.map f = S ∧ (tightCycleTotal k #S).IsEmbed G f)) := by
  rfl

/-- Characterization of `G.IsTightCycleSet S`. -/
@[simp, grind =] lemma isTightCycleSet_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {S : Finset V} :
    G.IsTightCycleSet S ↔
      S = ∅ ∨ (k ≤ #S ∧
        ∃ f : Fin #S ↪ V, univ.map f = S ∧ (tightCycleTotal k #S).IsEmbed G f) :=
  Iff.rfl

/-- The empty vertex set is always a tight-cycle vertex set in `G`. -/
lemma IsTightCycleSet.empty {k : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph k V) :
    G.IsTightCycleSet ∅ := Or.inl rfl

private lemma tightCycleTotal_isEmbed_finCongr {k m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (tightCycleTotal k m₁).IsEmbed (tightCycleTotal k m₂) (finCongr h) := by
  subst h
  refine isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩
  simpa using he

/-- Any embedding of `tightCycleTotal k m` (`k ≤ m`) into `G` realizes its image `univ.map f` as
a tight-cycle vertex set in `G`. -/
theorem IsTightCycleSet.of_isEmbed_tightCycleTotal {k m : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} (hkm : k ≤ m) {f : Fin m ↪ V}
    (hf : (tightCycleTotal k m).IsEmbed G f) :
    G.IsTightCycleSet (univ.map f) := by
  have hcard : #(univ.map f) = m := by rw [card_map, card_fin]
  refine Or.inr ⟨hcard.symm ▸ hkm, (finCongr hcard).toEmbedding.trans f, ?_,
    hf.comp (tightCycleTotal_isEmbed_finCongr hcard)⟩
  ext v
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
    Function.Embedding.trans_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨finCongr hcard x, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨(finCongr hcard).symm y, by simpa using hy⟩⟩

/-- Any embedding of `tightCycle k m hkm` into `G` realizes its image `univ.map f` as a
tight-cycle vertex set in `G`. -/
theorem IsTightCycleSet.of_isEmbed_tightCycle {k m : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} (hkm : k ≤ m) {f : Fin m ↪ V}
    (hf : (tightCycle k m hkm).IsEmbed G f) :
    G.IsTightCycleSet (univ.map f) := by
  rw [← tightCycleTotal_eq_tightCycle_of_le hkm] at hf
  exact IsTightCycleSet.of_isEmbed_tightCycleTotal hkm hf

/-- Pushing a colour class forward along a vertex bijection `φ : V ≃ W` agrees with taking the
colour class of `H.mapEquiv φ` under the pulled-back colouring along `φ.symm`. -/
theorem mapEquiv_colorClass {k : ℕ} {V W : Type*} (H : UniformHypergraph k V)
    (c : Finset V → Bool) (b : Bool) (φ : V ≃ W) :
    (H.colorClass c b).mapEquiv φ =
      (H.mapEquiv φ).colorClass (fun e ↦ c (e.map φ.symm.toEmbedding)) b := by
  ext e
  simp only [mem_mapEquiv_edges_iff, mem_edges_colorClass_iff]

/-- Vertex-bijection transfer for `IsTightCycleSet`: pushing a tight-cycle vertex set `S` forward
along `φ : V ≃ W` yields a tight-cycle vertex set in `G.mapEquiv φ`. -/
theorem IsTightCycleSet.mapEquiv {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : UniformHypergraph k V} {S : Finset V} (hS : G.IsTightCycleSet S) (φ : V ≃ W) :
    (G.mapEquiv φ).IsTightCycleSet (S.map φ.toEmbedding) := by
  rcases isTightCycleSet_iff.mp hS with rfl | ⟨hkS, f, hfS, hfEmb⟩
  · simp
  · have hφEmb : G.IsEmbed (G.mapEquiv φ) φ :=
      isEmbed_iff.mpr ⟨φ.injective, isHom_iff.mpr fun e he ↦
        image_mem_mapEquiv_edges_iff.mpr he⟩
    have hcomp : (tightCycleTotal k #S).IsEmbed (G.mapEquiv φ) (f.trans φ.toEmbedding) :=
      hφEmb.comp hfEmb
    have hmap : univ.map (f.trans φ.toEmbedding) = S.map φ.toEmbedding := by
      rw [← Finset.map_map, hfS]
    rw [← hmap]
    exact IsTightCycleSet.of_isEmbed_tightCycleTotal hkS hcomp

/-- A `k`-uniform hypergraph `H` under a two-colouring `c : Finset V → Bool` has a **disjoint
monochromatic tight-cycle cover of size at least `m`** if there exist disjoint vertex subsets
`S₀, S₁ : Finset V` such that `S₀` is a tight-cycle vertex set in colour `false`, `S₁` is a
tight-cycle vertex set in colour `true`, and `m ≤ #S₀ + #S₁`. -/
def HasDisjointMonoTightCycleCover {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (m : ℕ) : Prop :=
  ∃ S₀ S₁ : Finset V, Disjoint S₀ S₁ ∧ (H.colorClass c false).IsTightCycleSet S₀ ∧
    (H.colorClass c true).IsTightCycleSet S₁ ∧ m ≤ #S₀ + #S₁

/-- Definitional unfolding of `H.HasDisjointMonoTightCycleCover c m`. -/
lemma hasDisjointMonoTightCycleCover_def {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (m : ℕ) :
    H.HasDisjointMonoTightCycleCover c m =
      (∃ S₀ S₁ : Finset V, Disjoint S₀ S₁ ∧ (H.colorClass c false).IsTightCycleSet S₀ ∧
        (H.colorClass c true).IsTightCycleSet S₁ ∧ m ≤ #S₀ + #S₁) := by rfl

/-- Characterization of `H.HasDisjointMonoTightCycleCover c m`. -/
@[simp, grind =] lemma hasDisjointMonoTightCycleCover_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {c : Finset V → Bool} {m : ℕ} :
    H.HasDisjointMonoTightCycleCover c m ↔
      ∃ S₀ S₁ : Finset V, Disjoint S₀ S₁ ∧ (H.colorClass c false).IsTightCycleSet S₀ ∧
        (H.colorClass c true).IsTightCycleSet S₁ ∧ m ≤ #S₀ + #S₁ :=
  Iff.rfl

/-- Every two-coloured `k`-uniform hypergraph admits a trivial cover of size at least `0`. -/
theorem hasDisjointMonoTightCycleCover_zero {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) :
    H.HasDisjointMonoTightCycleCover c 0 :=
  ⟨∅, ∅, disjoint_empty_left _, IsTightCycleSet.empty _, IsTightCycleSet.empty _, Nat.zero_le _⟩

/-- Monotonicity of `HasDisjointMonoTightCycleCover` in the target covered vertex count `m`. -/
theorem HasDisjointMonoTightCycleCover.mono {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {c : Finset V → Bool} {m m' : ℕ}
    (h : H.HasDisjointMonoTightCycleCover c m) (hm : m' ≤ m) :
    H.HasDisjointMonoTightCycleCover c m' := by
  rcases h with ⟨S₀, S₁, hdisj, h0, h1, hle⟩
  exact ⟨S₀, S₁, hdisj, h0, h1, hm.trans hle⟩

/-- Swapping Boolean colours preserves `HasDisjointMonoTightCycleCover`. -/
theorem hasDisjointMonoTightCycleCover_swap {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (m : ℕ) :
    H.HasDisjointMonoTightCycleCover (fun e ↦ !c e) m ↔
      H.HasDisjointMonoTightCycleCover c m := by
  have fwd : ∀ c' : Finset V → Bool, H.HasDisjointMonoTightCycleCover (fun e ↦ !c' e) m →
      H.HasDisjointMonoTightCycleCover c' m := by
    rintro c' ⟨S₀, S₁, hdisj, h0, h1, hle⟩
    rw [colorClass_swap] at h0 h1
    exact ⟨S₁, S₀, hdisj.symm, h1, h0, by omega⟩
  refine ⟨fwd c, fun h ↦ fwd (fun e ↦ !c e) ?_⟩
  simpa [Bool.not_not] using h

/-- Vertex-bijection transfer for `HasDisjointMonoTightCycleCover`. -/
theorem HasDisjointMonoTightCycleCover.mapEquiv {k : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {H : UniformHypergraph k V} {c : Finset V → Bool}
    {m : ℕ} (h : H.HasDisjointMonoTightCycleCover c m) (φ : V ≃ W) :
    (H.mapEquiv φ).HasDisjointMonoTightCycleCover
      (fun e ↦ c (e.map φ.symm.toEmbedding)) m := by
  rcases h with ⟨S₀, S₁, hdisj, h0, h1, hle⟩
  have hdisj' : Disjoint (S₀.map φ.toEmbedding) (S₁.map φ.toEmbedding) :=
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      rcases mem_map.mp hw0 with ⟨v₀, hv₀, rfl⟩
      rcases mem_map.mp hw1 with ⟨v₁, hv₁, hEq⟩
      exact Finset.disjoint_left.mp hdisj hv₀ (φ.injective hEq ▸ hv₁)
  refine ⟨S₀.map φ.toEmbedding, S₁.map φ.toEmbedding, hdisj', ?_, ?_, ?_⟩
  · rw [← mapEquiv_colorClass]
    exact h0.mapEquiv φ
  · rw [← mapEquiv_colorClass]
    exact h1.mapEquiv φ
  · rwa [card_map, card_map]

/-- Equivalence invariance of `HasDisjointMonoTightCycleCover` along a vertex bijection
`φ : V ≃ W`. -/
theorem hasDisjointMonoTightCycleCover_mapEquiv_iff {k : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] (H : UniformHypergraph k V) (φ : V ≃ W)
    (c : Finset W → Bool) (m : ℕ) :
    (H.mapEquiv φ).HasDisjointMonoTightCycleCover c m ↔
      H.HasDisjointMonoTightCycleCover (fun e ↦ c (e.map φ.toEmbedding)) m := by
  constructor
  · intro h
    have h' := h.mapEquiv φ.symm
    have hH : (H.mapEquiv φ).mapEquiv φ.symm = H := by
      rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id]
    simpa [hH] using h'
  · intro h
    have h' := h.mapEquiv φ
    have hc : (fun e : Finset W ↦ c ((e.map φ.symm.toEmbedding).map φ.toEmbedding)) = c := by
      funext e
      have he : (e.map φ.symm.toEmbedding).map φ.toEmbedding = e := by
        ext w
        simp
      rw [he]
    rwa [hc] at h'

/-- Isomorphism invariance of `HasDisjointMonoTightCycleCover` along `φ : H.Iso H'`. -/
theorem hasDisjointMonoTightCycleCover_iff_of_iso {k : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {H : UniformHypergraph k V} {H' : UniformHypergraph k W}
    (φ : H.Iso H') (c : Finset W → Bool) (m : ℕ) :
    H'.HasDisjointMonoTightCycleCover c m ↔
      H.HasDisjointMonoTightCycleCover (fun e ↦ c (e.map φ.toEquiv.toEmbedding)) m := by
  conv_lhs => rw [← φ.mapEquiv_eq]
  exact hasDisjointMonoTightCycleCover_mapEquiv_iff H φ.toEquiv c m

/-- Equivalence between a real-valued vertex-cover threshold `r ≤ (#S₀ + #S₁ : ℝ)` and
`HasDisjointMonoTightCycleCover` at the natural-number ceiling `⌈r⌉₊`. -/
theorem exists_disjoint_isTightCycleSet_real_iff {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (r : ℝ) :
    (∃ S₀ S₁ : Finset V, Disjoint S₀ S₁ ∧ (H.colorClass c false).IsTightCycleSet S₀ ∧
      (H.colorClass c true).IsTightCycleSet S₁ ∧ r ≤ (#S₀ + #S₁ : ℝ)) ↔
      H.HasDisjointMonoTightCycleCover c ⌈r⌉₊ := by
  rw [hasDisjointMonoTightCycleCover_iff]
  refine exists_congr fun S₀ ↦ exists_congr fun S₁ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.ceil_le, Nat.cast_add]

/-- A `k`-uniform hypergraph `H` under a two-colouring `c` has a **disjoint monochromatic
`t`-tight-cycle family covering at least `m` vertices** if there exist `t` pairwise disjoint vertex
subsets `S i` and colours `b i` such that each `S i` is a tight-cycle vertex set in
`H.colorClass c (b i)` and `m ≤ ∑ i, #(S i)`. -/
def HasDisjointMonoTightCycleFamily {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (t m : ℕ) : Prop :=
  ∃ (b : Fin t → Bool) (S : Fin t → Finset V),
    (Set.univ : Set (Fin t)).PairwiseDisjoint S ∧
    (∀ i : Fin t, (H.colorClass c (b i)).IsTightCycleSet (S i)) ∧
    m ≤ ∑ i : Fin t, #(S i)

/-- Definitional unfolding of `H.HasDisjointMonoTightCycleFamily c t m`. -/
lemma hasDisjointMonoTightCycleFamily_def {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (c : Finset V → Bool) (t m : ℕ) :
    H.HasDisjointMonoTightCycleFamily c t m =
      (∃ (b : Fin t → Bool) (S : Fin t → Finset V),
        (Set.univ : Set (Fin t)).PairwiseDisjoint S ∧
        (∀ i : Fin t, (H.colorClass c (b i)).IsTightCycleSet (S i)) ∧
        m ≤ ∑ i : Fin t, #(S i)) := by rfl

/-- Characterization of `H.HasDisjointMonoTightCycleFamily c t m`. -/
@[simp, grind =] lemma hasDisjointMonoTightCycleFamily_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {c : Finset V → Bool} {t m : ℕ} :
    H.HasDisjointMonoTightCycleFamily c t m ↔
      ∃ (b : Fin t → Bool) (S : Fin t → Finset V),
        (Set.univ : Set (Fin t)).PairwiseDisjoint S ∧
        (∀ i : Fin t, (H.colorClass c (b i)).IsTightCycleSet (S i)) ∧
        m ≤ ∑ i : Fin t, #(S i) :=
  Iff.rfl

/-- Any two-colour disjoint tight-cycle cover of size `m` extends to a `t`-cycle disjoint
monochromatic tight-cycle family of size `m` whenever `2 ≤ t` (padding remaining slots with `∅`). -/
theorem HasDisjointMonoTightCycleCover.hasDisjointMonoTightCycleFamily {k : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph k V} {c : Finset V → Bool} {m t : ℕ}
    (h : H.HasDisjointMonoTightCycleCover c m) (ht : 2 ≤ t) :
    H.HasDisjointMonoTightCycleFamily c t m := by
  rcases h with ⟨S₀, S₁, hdisj, h0, h1, hle⟩
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  let b : Fin t → Bool := fun i ↦ if i.val = 1 then true else false
  let S : Fin t → Finset V := fun i ↦ if i.val = 0 then S₀ else if i.val = 1 then S₁ else ∅
  refine ⟨b, S, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    change Disjoint (S i) (S j)
    dsimp only [S]
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · omega
      · by_cases hj1 : j.val = 1
        · simp [hi0, hj1, hdisj]
        · simp [hi0, hj0, hj1]
    · by_cases hi1 : i.val = 1
      · by_cases hj0 : j.val = 0
        · simp [hi1, hj0, hdisj.symm]
        · by_cases hj1 : j.val = 1
          · omega
          · simp [hi1, hj0, hj1]
      · simp [hi0, hi1]
  · intro i
    by_cases hi0 : i.val = 0
    · have hi1 : i.val ≠ 1 := by omega
      simpa [b, S, hi0, hi1] using h0
    · by_cases hi1 : i.val = 1
      · simpa [b, S, hi0, hi1] using h1
      · simp [b, S, hi0, hi1]
  · have hi₀₁ : i₀ ≠ i₁ := fun hEq ↦ by
      have hv : i₀.val = i₁.val := congrArg Fin.val hEq
      dsimp only [i₀, i₁] at hv
      omega
    have hsub : ({i₀, i₁} : Finset (Fin t)) ⊆ univ := subset_univ _
    have hsum : ∑ i ∈ ({i₀, i₁} : Finset (Fin t)), #(S i) ≤ ∑ i : Fin t, #(S i) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hi₀₁] at hsum
    have hS0 : S i₀ = S₀ := by simp [S, i₀]
    have hS1 : S i₁ = S₁ := by simp [S, i₁]
    rw [hS0, hS1] at hsum
    exact hle.trans hsum

end TightCycleCover

/-! ### 3. Subhypergraph Two-Colour Ramsey Arrows and Ramsey Numbers -/

section SubhypergraphRamsey

variable {k : ℕ}

/-- Two-colour subhypergraph **Ramsey arrow** `G → (H₀, H₁)`: every Boolean colouring of
`Finset V` places an embedding of `H₀` in colour `false` or an embedding of `H₁` in colour
`true`. -/
def IsEdgeRamsey₂ {V W₀ W₁ : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁) : Prop :=
  ∀ c : Finset V → Bool, H₀.Embeds (G.colorClass c false) ∨ H₁.Embeds (G.colorClass c true)

/-- Definitional unfolding of `G.IsEdgeRamsey₂ H₀ H₁`. -/
lemma isEdgeRamsey₂_def {V W₀ W₁ : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁) :
    G.IsEdgeRamsey₂ H₀ H₁ =
      ∀ c : Finset V → Bool,
        H₀.Embeds (G.colorClass c false) ∨ H₁.Embeds (G.colorClass c true) := by
  rfl

/-- Characterization of `G.IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =] lemma isEdgeRamsey₂_iff {V W₀ W₁ : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {H₀ : UniformHypergraph k W₀} {H₁ : UniformHypergraph k W₁} :
    G.IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ c : Finset V → Bool, H₀.Embeds (G.colorClass c false) ∨ H₁.Embeds (G.colorClass c true) :=
  Iff.rfl

/-- Diagonal two-colour subhypergraph Ramsey arrow `G → (H, H)`. -/
def IsEdgeRamseyDiag {V W : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (H : UniformHypergraph k W) : Prop :=
  G.IsEdgeRamsey₂ H H

/-- Definitional unfolding of `G.IsEdgeRamseyDiag H`. -/
lemma isEdgeRamseyDiag_def {V W : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (H : UniformHypergraph k W) : G.IsEdgeRamseyDiag H = G.IsEdgeRamsey₂ H H := by rfl

/-- Characterization of `G.IsEdgeRamseyDiag H`. -/
@[simp, grind =] lemma isEdgeRamseyDiag_iff {V W : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {H : UniformHypergraph k W} :
    G.IsEdgeRamseyDiag H ↔ G.IsEdgeRamsey₂ H H := Iff.rfl

/-- The off-diagonal two-colour hypergraph **Ramsey number** `r(H₀, H₁)`: the least `N : ℕ` such
that `complete k (Fin N)` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
noncomputable def edgeRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : UniformHypergraph k W₀)
    (H₁ : UniformHypergraph k W₁) : ℕ :=
  sInf {N : ℕ | (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁}

/-- Definitional unfolding of `H₀.edgeRamseyNumber₂ H₁`. -/
lemma edgeRamseyNumber₂_def {W₀ W₁ : Type*} (H₀ : UniformHypergraph k W₀)
    (H₁ : UniformHypergraph k W₁) :
    H₀.edgeRamseyNumber₂ H₁ = sInf {N : ℕ | (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁} := by rfl

/-- The diagonal two-colour hypergraph **Ramsey number** `r(H)`: the least `N : ℕ` such that
`complete k (Fin N)` satisfies `IsEdgeRamseyDiag H`. -/
noncomputable def ramseyNumber {W : Type*} (H : UniformHypergraph k W) : ℕ :=
  sInf {N : ℕ | (complete k (Fin N)).IsEdgeRamseyDiag H}

/-- Definitional unfolding of `H.ramseyNumber`. -/
lemma ramseyNumber_def {W : Type*} (H : UniformHypergraph k W) :
    H.ramseyNumber = sInf {N : ℕ | (complete k (Fin N)).IsEdgeRamseyDiag H} := by rfl

/-- The diagonal Ramsey number `H.ramseyNumber` equals `H.edgeRamseyNumber₂ H`. -/
theorem ramseyNumber_eq_edgeRamseyNumber₂ {W : Type*} (H : UniformHypergraph k W) :
    H.ramseyNumber = H.edgeRamseyNumber₂ H := by rfl

private lemma embeds_colorClass_of_isEmbed {V V' W : Type*} [DecidableEq V] [DecidableEq V']
    {G : UniformHypergraph k V} {G' : UniformHypergraph k V'} {H : UniformHypergraph k W}
    {f : V → V'} (hf : G.IsEmbed G' f) {c' : Finset V' → Bool} {b : Bool}
    (hH : H.Embeds (G.colorClass (fun e ↦ c' (e.image f)) b)) :
    H.Embeds (G'.colorClass c' b) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rcases embeds_iff.mp hH with ⟨g, hg⟩
  rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  refine (isEmbed_iff.mpr ⟨hfinj.comp hginj, isHom_iff.mpr fun e he ↦ ?_⟩).embeds
  have hmem := mem_edges_colorClass_iff.mp ((isHom_iff.mp hghom) e he)
  rw [← image_image, mem_edges_colorClass_iff]
  exact ⟨(isHom_iff.mp hfhom) (e.image g) hmem.1, hmem.2⟩

/-- Host-embedding monotonicity for `IsEdgeRamsey₂`: if `G` embeds into `G'` and
`G.IsEdgeRamsey₂ H₀ H₁`, then `G'.IsEdgeRamsey₂ H₀ H₁`. -/
theorem IsEdgeRamsey₂.of_embeds_host {V V' W₀ W₁ : Type*} [DecidableEq V] [DecidableEq V']
    {G : UniformHypergraph k V} {G' : UniformHypergraph k V'}
    {H₀ : UniformHypergraph k W₀} {H₁ : UniformHypergraph k W₁}
    (hG : G.Embeds G') (hR : G.IsEdgeRamsey₂ H₀ H₁) : G'.IsEdgeRamsey₂ H₀ H₁ := by
  rcases embeds_iff.mp hG with ⟨f, hf⟩
  rw [isEdgeRamsey₂_iff]
  intro c'
  rcases isEdgeRamsey₂_iff.mp hR (fun e ↦ c' (e.image f)) with h0 | h1
  · exact Or.inl (embeds_colorClass_of_isEmbed hf h0)
  · exact Or.inr (embeds_colorClass_of_isEmbed hf h1)

/-- Colour-swap symmetry for `IsEdgeRamsey₂`. -/
theorem IsEdgeRamsey₂.symm {V W₀ W₁ : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {H₀ : UniformHypergraph k W₀} {H₁ : UniformHypergraph k W₁}
    (hR : G.IsEdgeRamsey₂ H₀ H₁) : G.IsEdgeRamsey₂ H₁ H₀ := by
  rw [isEdgeRamsey₂_iff]
  intro c
  rcases isEdgeRamsey₂_iff.mp hR (fun e ↦ !c e) with h0 | h1
  · rw [colorClass_swap] at h0
    exact Or.inr h0
  · rw [colorClass_swap] at h1
    exact Or.inl h1

/-- Pattern-embedding monotonicity for `IsEdgeRamsey₂`. -/
theorem IsEdgeRamsey₂.of_embeds {V W₀ W₀' W₁ W₁' : Type*} [DecidableEq V]
    [DecidableEq W₀] [DecidableEq W₁]
    {G : UniformHypergraph k V}
    {H₀ : UniformHypergraph k W₀} {H₀' : UniformHypergraph k W₀'}
    {H₁ : UniformHypergraph k W₁} {H₁' : UniformHypergraph k W₁'}
    (h₀ : H₀'.Embeds H₀) (h₁ : H₁'.Embeds H₁) (hR : G.IsEdgeRamsey₂ H₀ H₁) :
    G.IsEdgeRamsey₂ H₀' H₁' := by
  rcases embeds_iff.mp h₀ with ⟨f₀, hf₀⟩
  rcases embeds_iff.mp h₁ with ⟨f₁, hf₁⟩
  rw [isEdgeRamsey₂_iff]
  intro c
  rcases isEdgeRamsey₂_iff.mp hR c with hC0 | hC1
  · rcases embeds_iff.mp hC0 with ⟨g₀, hg₀⟩
    exact Or.inl (hg₀.comp hf₀).embeds
  · rcases embeds_iff.mp hC1 with ⟨g₁, hg₁⟩
    exact Or.inr (hg₁.comp hf₁).embeds

/-- The set `{N : ℕ | (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁}` is always bounded below. -/
theorem bddBelow_edgeRamseySet₂ {W₀ W₁ : Type*} (H₀ : UniformHypergraph k W₀)
    (H₁ : UniformHypergraph k W₁) :
    BddBelow {N : ℕ | (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁} :=
  OrderBot.bddBelow _

private lemma embeds_complete_colorClass_of_mono {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {H : UniformHypergraph k W} {c : Finset V → Bool}
    {c' : {e : Finset V // e.card = k} → Fin 2} {col : Fin 2} {b : Bool}
    (hc : ∀ e : {e : Finset V // e.card = k}, c' e = col → c e.val = b)
    {S : Finset V} (hScard : S.card = Fintype.card W) (hSmono : Finset.IsUniformMono k c' col S) :
    H.Embeds ((complete k V).colorClass c b) := by
  have hcardEq : Fintype.card W = Fintype.card S := by rw [Fintype.card_coe, hScard]
  let eW : W ≃ S := Fintype.equivOfCardEq hcardEq
  let f : W → V := fun w ↦ (eW w).val
  have hinj : Function.Injective f := Subtype.val_injective.comp eW.injective
  refine (isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩).embeds
  have hcard_img : (e.image f).card = k := by
    rw [card_image_of_injective e hinj, H.edge_card e he]
  have hsub : e.image f ⊆ S := by
    intro v hv
    rcases mem_image.mp hv with ⟨w, _, rfl⟩
    exact (eW w).property
  rw [mem_edges_colorClass_iff, mem_edges_complete]
  exact ⟨hcard_img, hc ⟨e.image f, hcard_img⟩ (Finset.isUniformMono_iff.mp hSmono _ hcard_img hsub)⟩

/-- If `Finset.IsHypergraphRamsey₂ k V (Fintype.card W₀) (Fintype.card W₁)`, then `complete k V`
satisfies the two-colour subhypergraph Ramsey arrow `(complete k V).IsEdgeRamsey₂ H₀ H₁`. -/
theorem isEdgeRamsey₂_complete_of_isHypergraphRamsey₂ {V W₀ W₁ : Type*} [Fintype V]
    [DecidableEq V] [Fintype W₀] [Fintype W₁]
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁)
    (hR : Finset.IsHypergraphRamsey₂ k V (Fintype.card W₀) (Fintype.card W₁)) :
    (complete k V).IsEdgeRamsey₂ H₀ H₁ := by
  rw [isEdgeRamsey₂_iff]
  intro c
  let c' : {e : Finset V // e.card = k} → Fin 2 := fun e ↦ if c e.val = false then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp hR c' with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine Or.inl (embeds_complete_colorClass_of_mono ?_ hScard hSmono)
    intro e he
    dsimp [c'] at he
    split_ifs at he with hcf
    · exact hcf
    · exact absurd he (by decide)
  · refine Or.inr (embeds_complete_colorClass_of_mono ?_ hTcard hTmono)
    intro e he
    dsimp [c'] at he
    split_ifs at he with hcf
    · exact absurd he (by decide)
    · cases hce : c e.val
      · exact absurd hce hcf
      · rfl

/-- For finite pattern types `W₀, W₁`, the Ramsey witness set for `(H₀, H₁)` is nonempty. -/
theorem nonempty_edgeRamseySet₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁) :
    {N : ℕ | (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁}.Nonempty := by
  have : Fintype W₀ := Fintype.ofFinite W₀
  have : Fintype W₁ := Fintype.ofFinite W₁
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey₂ k (Fintype.card W₀) (Fintype.card W₁)
  exact ⟨N, isEdgeRamsey₂_complete_of_isHypergraphRamsey₂ H₀ H₁ hN⟩

/-- Every two-colour subhypergraph Ramsey number is bounded above by the corresponding complete
uniform hypergraph Ramsey number. -/
theorem edgeRamseyNumber₂_le_hypergraphRamsey₂ {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁) :
    H₀.edgeRamseyNumber₂ H₁ ≤ Finset.hypergraphRamsey₂ k (Fintype.card W₀) (Fintype.card W₁) :=
  Nat.sInf_le (isEdgeRamsey₂_complete_of_isHypergraphRamsey₂ H₀ H₁
    (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ k (Fintype.card W₀) (Fintype.card W₁)))

/-- `complete k (Fin (H₀.edgeRamseyNumber₂ H₁))` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem isEdgeRamsey₂_complete_edgeRamseyNumber₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : UniformHypergraph k W₀) (H₁ : UniformHypergraph k W₁) :
    (complete k (Fin (H₀.edgeRamseyNumber₂ H₁))).IsEdgeRamsey₂ H₀ H₁ :=
  Nat.sInf_mem (nonempty_edgeRamseySet₂ H₀ H₁)

/-- `complete k (Fin H.ramseyNumber)` satisfies `IsEdgeRamseyDiag H`. -/
theorem isEdgeRamseyDiag_complete_ramseyNumber {W : Type*} [Finite W]
    (H : UniformHypergraph k W) :
    (complete k (Fin H.ramseyNumber)).IsEdgeRamseyDiag H :=
  isEdgeRamsey₂_complete_edgeRamseyNumber₂ H H

/-- Threshold equivalence for `edgeRamseyNumber₂`: `H₀.edgeRamseyNumber₂ H₁ ≤ N` iff
`complete k (Fin N)` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem edgeRamseyNumber₂_le_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : UniformHypergraph k W₀} {H₁ : UniformHypergraph k W₁} {N : ℕ} :
    H₀.edgeRamseyNumber₂ H₁ ≤ N ↔ (complete k (Fin N)).IsEdgeRamsey₂ H₀ H₁ := by
  constructor
  · intro hle
    have hEmb : (complete k (Fin (H₀.edgeRamseyNumber₂ H₁))).Embeds (complete k (Fin N)) :=
      (isEmbed_iff.mpr ⟨(Fin.castLEEmb hle).injective,
        isHom_complete_right_of_injective (Fin.castLEEmb hle).injective⟩).embeds
    exact (isEdgeRamsey₂_complete_edgeRamseyNumber₂ H₀ H₁).of_embeds_host hEmb
  · intro hN
    exact Nat.sInf_le hN

/-- Threshold equivalence for `ramseyNumber`: `H.ramseyNumber ≤ N` iff `complete k (Fin N)`
satisfies `IsEdgeRamseyDiag H`. -/
theorem ramseyNumber_le_iff {W : Type*} [Finite W] {H : UniformHypergraph k W} {N : ℕ} :
    H.ramseyNumber ≤ N ↔ (complete k (Fin N)).IsEdgeRamseyDiag H :=
  edgeRamseyNumber₂_le_iff

/-- Strict lower-bound characterization for `ramseyNumber`: `N < H.ramseyNumber` iff
`complete k (Fin N)` fails `IsEdgeRamseyDiag H`. -/
theorem lt_ramseyNumber_iff {W : Type*} [Finite W] {H : UniformHypergraph k W} {N : ℕ} :
    N < H.ramseyNumber ↔ ¬ (complete k (Fin N)).IsEdgeRamseyDiag H := by
  rw [← not_le, ramseyNumber_le_iff]

/-- Any finite host vertex type `V` with `H.ramseyNumber ≤ Fintype.card V` yields
`(complete k V).IsEdgeRamseyDiag H`. -/
theorem isEdgeRamseyDiag_complete_of_ramseyNumber_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Finite W] {H : UniformHypergraph k W} (hle : H.ramseyNumber ≤ Fintype.card V) :
    (complete k V).IsEdgeRamseyDiag H := by
  have hFin : (complete k (Fin (Fintype.card V))).IsEdgeRamseyDiag H :=
    ramseyNumber_le_iff.mp hle
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hEmb : (complete k (Fin (Fintype.card V))).Embeds (complete k V) :=
    (isEmbed_iff.mpr ⟨e.injective, isHom_complete_right_of_injective e.injective⟩).embeds
  exact hFin.of_embeds_host hEmb

/-- Unconditional symmetry of two-colour subhypergraph Ramsey numbers. -/
theorem edgeRamseyNumber₂_comm {W₀ W₁ : Type*} (H₀ : UniformHypergraph k W₀)
    (H₁ : UniformHypergraph k W₁) :
    H₀.edgeRamseyNumber₂ H₁ = H₁.edgeRamseyNumber₂ H₀ := by
  rw [edgeRamseyNumber₂_def, edgeRamseyNumber₂_def]
  congr 1
  ext N
  exact ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩

/-- Monotonicity of diagonal Ramsey numbers under hypergraph embeddings. -/
theorem ramseyNumber_le_of_embeds {W₁ W₂ : Type*} [Finite W₂] [DecidableEq W₂]
    {H₁ : UniformHypergraph k W₁} {H₂ : UniformHypergraph k W₂} (h : H₁.Embeds H₂) :
    H₁.ramseyNumber ≤ H₂.ramseyNumber :=
  Nat.sInf_le ((isEdgeRamseyDiag_complete_ramseyNumber H₂).of_embeds h h)

end SubhypergraphRamsey

end TauCeti.UniformHypergraph

/-! ### 4. Approximate Lehel Property, Canonical Conjectures, and Base Cases -/

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph

section ConjecturesAndBaseCases

/-- Pushing `complete k V` forward along a bijection `φ : V ≃ W` between finite vertex types
yields `complete k W`. -/
theorem mapEquiv_complete {k : ℕ} {V W : Type*} [Fintype V] [Fintype W] (φ : V ≃ W) :
    (complete k V).mapEquiv φ = complete k W := by
  ext e
  rw [mem_mapEquiv_edges_iff, mem_edges_complete, mem_edges_complete, card_map]

/-- `Fintype` transfer lemma: every two-colouring of `complete k V` admits a disjoint
monochromatic tight-cycle cover of size at least `m` iff the same holds on
`complete k (Fin (Fintype.card V))`. -/
theorem hasDisjointMonoTightCycleCover_complete_iff_fin {k m : ℕ} (V : Type*)
    [Fintype V] [DecidableEq V] :
    (∀ c : Finset V → Bool, (complete k V).HasDisjointMonoTightCycleCover c m) ↔
      (∀ c : Finset (Fin (Fintype.card V)) → Bool,
        (complete k (Fin (Fintype.card V))).HasDisjointMonoTightCycleCover c m) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  constructor
  · intro h c
    rw [← mapEquiv_complete φ, hasDisjointMonoTightCycleCover_mapEquiv_iff]
    exact h _
  · intro h c
    rw [← mapEquiv_complete φ.symm, hasDisjointMonoTightCycleCover_mapEquiv_iff]
    exact h _

/-- The **approximate Lehel tight-cycle cover property** at uniformity `k`: for every `ε > 0`
there exists `n₀ > 0` such that for all `n ≥ n₀`, every two-colouring of `complete k (Fin n)`
admits two disjoint monochromatic tight-cycle vertex sets covering at least `(1 - ε) * n`
vertices. -/
def HasApproxLehelCover (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ c : Finset (Fin n) → Bool,
    ∃ S₀ S₁ : Finset (Fin n), Disjoint S₀ S₁ ∧
      ((complete k (Fin n)).colorClass c false).IsTightCycleSet S₀ ∧
      ((complete k (Fin n)).colorClass c true).IsTightCycleSet S₁ ∧
      (1 - ε) * (n : ℝ) ≤ (#S₀ + #S₁ : ℝ)

/-- Definitional unfolding of `HasApproxLehelCover k`. -/
lemma hasApproxLehelCover_def (k : ℕ) :
    HasApproxLehelCover k =
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ c : Finset (Fin n) → Bool,
        ∃ S₀ S₁ : Finset (Fin n), Disjoint S₀ S₁ ∧
          ((complete k (Fin n)).colorClass c false).IsTightCycleSet S₀ ∧
          ((complete k (Fin n)).colorClass c true).IsTightCycleSet S₁ ∧
          (1 - ε) * (n : ℝ) ≤ (#S₀ + #S₁ : ℝ)) := by rfl

/-- Characterization of `HasApproxLehelCover k`. -/
@[simp, grind =] lemma hasApproxLehelCover_iff {k : ℕ} :
    HasApproxLehelCover k ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ c : Finset (Fin n) → Bool,
        ∃ S₀ S₁ : Finset (Fin n), Disjoint S₀ S₁ ∧
          ((complete k (Fin n)).colorClass c false).IsTightCycleSet S₀ ∧
          ((complete k (Fin n)).colorClass c true).IsTightCycleSet S₁ ∧
          (1 - ε) * (n : ℝ) ≤ (#S₀ + #S₁ : ℝ) :=
  Iff.rfl

/-- Universe-polymorphic equivalence between `HasApproxLehelCover k` formulated on `Fin n` and
formulated over arbitrary finite vertex types `V : Type u` with `[Fintype V] [DecidableEq V]`. -/
theorem hasApproxLehelCover_iff_forall_fintype.{u} {k : ℕ} :
    HasApproxLehelCover k ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
          ∀ c : Finset V → Bool, ∃ S₀ S₁ : Finset V, Disjoint S₀ S₁ ∧
            ((complete k V).colorClass c false).IsTightCycleSet S₀ ∧
            ((complete k V).colorClass c true).IsTightCycleSet S₁ ∧
            (1 - ε) * (Fintype.card V : ℝ) ≤ (#S₀ + #S₁ : ℝ) := by
  constructor
  · intro h ε hε
    rcases hasApproxLehelCover_iff.mp h ε hε with ⟨n₀, hn₀_pos, hn₀⟩
    refine ⟨n₀, hn₀_pos, fun V _ _ hcard c ↦ ?_⟩
    rw [exists_disjoint_isTightCycleSet_real_iff]
    refine (hasDisjointMonoTightCycleCover_complete_iff_fin V).mpr (fun c' ↦ ?_) c
    exact (exists_disjoint_isTightCycleSet_real_iff _ _ _).mp
      (hn₀ (Fintype.card V) hcard c')
  · intro h ε hε
    rcases h ε hε with ⟨n₀, hn₀_pos, hn₀⟩
    refine ⟨n₀, hn₀_pos, fun n hn c ↦ ?_⟩
    rw [exists_disjoint_isTightCycleSet_real_iff]
    let φ : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    rw [← mapEquiv_complete φ, hasDisjointMonoTightCycleCover_mapEquiv_iff]
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hV := hn₀ (ULift.{u} (Fin n)) (hcard.symm ▸ hn) (fun e ↦ c (e.map φ.toEmbedding))
    rw [hcard] at hV
    exact (exists_disjoint_isTightCycleSet_real_iff _ _ _).mp hV

/-- Asymptotic bridge: if `d : ℕ → ℕ` satisfies `d(n) = o(n)` and for all sufficiently large `n`
every two-colouring of `complete k (Fin n)` admits a disjoint monochromatic tight-cycle cover of
size at least `n - d n`, then `HasApproxLehelCover k` holds. -/
theorem hasApproxLehelCover_of_eventually_le_sub {k : ℕ} {d : ℕ → ℕ}
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (d n : ℝ) ≤ ε * (n : ℝ))
    (hcov : ∀ᶠ n : ℕ in Filter.atTop, ∀ c : Finset (Fin n) → Bool,
      (complete k (Fin n)).HasDisjointMonoTightCycleCover c (n - d n)) :
    HasApproxLehelCover k := by
  rw [hasApproxLehelCover_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hd ε hε).and hcov)
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N), fun n hn c ↦ ?_⟩
  have hNn : N ≤ n := (le_max_right 1 N).trans hn
  rcases hN n hNn with ⟨hdn, hcn⟩
  rcases hcn c with ⟨S₀, S₁, hdisj, h0, h1, hle⟩
  refine ⟨S₀, S₁, hdisj, h0, h1, ?_⟩
  have hsub : (n : ℝ) - (d n : ℝ) ≤ ((n - d n : ℕ) : ℝ) := by
    by_cases hdn_le : d n ≤ n
    · rw [Nat.cast_sub hdn_le]
    · have hzero : n - d n = 0 := by omega
      have hlt : (n : ℝ) < (d n : ℝ) := by exact_mod_cast (by omega : n < d n)
      rw [hzero, Nat.cast_zero]
      linarith
  have hle_real : ((n - d n : ℕ) : ℝ) ≤ (#S₀ + #S₁ : ℝ) := by exact_mod_cast hle
  linarith

/-- Residue-class asymptotic tight-cycle Ramsey conjecture at `(k, i)` (Haxell, Łuczak, Peng,
Rödl, Ruciński, and Skokan, *Combin. Probab. Comput.* 18 (2009), 165–203): as `n → ∞`,
`(tightCycle k (k * n + i) _).ramseyNumber` is `(1 ± ε) * ((d + 1) / d) * k * n` where
`d = Nat.gcd k i`. -/
def TightCycleRamseyConjectureAt (k i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ h : k < k * n + i,
    (1 - ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ)) ≤
      ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ∧
    ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ≤
      (1 + ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ))

/-- Definitional unfolding of `TightCycleRamseyConjectureAt k i`. -/
lemma tightCycleRamseyConjectureAt_def (k i : ℕ) :
    TightCycleRamseyConjectureAt k i =
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ h : k < k * n + i,
        (1 - ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ)) ≤
          ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ∧
        ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ≤
          (1 + ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ)) := by rfl

/-- Characterization of `TightCycleRamseyConjectureAt k i`. -/
@[simp, grind =] lemma tightCycleRamseyConjectureAt_iff {k i : ℕ} :
    TightCycleRamseyConjectureAt k i ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ h : k < k * n + i,
        (1 - ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ)) ≤
          ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ∧
        ((tightCycle k (k * n + i) h.le).ramseyNumber : ℝ) ≤
          (1 + ε) * ((((Nat.gcd k i : ℝ) + 1) / (Nat.gcd k i : ℝ)) * ((k * n : ℕ) : ℝ)) :=
  Iff.rfl

/-- The **Haxell–Łuczak–Peng–Rödl–Ruciński–Skokan tight-cycle Ramsey conjecture** (*Combin.
Probab. Comput.* 18 (2009), 165–203): for all uniformities `3 ≤ k` and residue classes `i < k`,
`TightCycleRamseyConjectureAt k i` holds. -/
def TightCycleRamseyConjecture : Prop :=
  ∀ k i : ℕ, 3 ≤ k → i < k → TightCycleRamseyConjectureAt k i

/-- Definitional unfolding of `TightCycleRamseyConjecture`. -/
lemma tightCycleRamseyConjecture_def :
    TightCycleRamseyConjecture =
      ∀ k i : ℕ, 3 ≤ k → i < k → TightCycleRamseyConjectureAt k i := by rfl

/-- Characterization of `TightCycleRamseyConjecture`. -/
@[simp, grind =] lemma tightCycleRamseyConjecture_iff :
    TightCycleRamseyConjecture ↔
      ∀ k i : ℕ, 3 ≤ k → i < k → TightCycleRamseyConjectureAt k i :=
  Iff.rfl

/-- **Pfenninger's constant-defect hypergraph Lehel conjecture** at uniformity `k` (Pfenninger,
*Combinatorica*, 2025): there exist integers `c_k ≥ 1` and `n₀` such that for every `n ≥ n₀`,
every two-colouring of `complete k (Fin n)` admits two disjoint monochromatic tight-cycle vertex
sets covering at least `n - c_k` vertices. -/
def HypergraphLehelDefectConjectureAt (k : ℕ) : Prop :=
  ∃ c_k n₀ : ℕ, 1 ≤ c_k ∧ ∀ n : ℕ, n₀ ≤ n → ∀ col : Finset (Fin n) → Bool,
    (complete k (Fin n)).HasDisjointMonoTightCycleCover col (n - c_k)

/-- Definitional unfolding of `HypergraphLehelDefectConjectureAt k`. -/
lemma hypergraphLehelDefectConjectureAt_def (k : ℕ) :
    HypergraphLehelDefectConjectureAt k =
      (∃ c_k n₀ : ℕ, 1 ≤ c_k ∧ ∀ n : ℕ, n₀ ≤ n → ∀ col : Finset (Fin n) → Bool,
        (complete k (Fin n)).HasDisjointMonoTightCycleCover col (n - c_k)) := by rfl

/-- Characterization of `HypergraphLehelDefectConjectureAt k`. -/
@[simp, grind =] lemma hypergraphLehelDefectConjectureAt_iff {k : ℕ} :
    HypergraphLehelDefectConjectureAt k ↔
      ∃ c_k n₀ : ℕ, 1 ≤ c_k ∧ ∀ n : ℕ, n₀ ≤ n → ∀ col : Finset (Fin n) → Bool,
        (complete k (Fin n)).HasDisjointMonoTightCycleCover col (n - c_k) :=
  Iff.rfl

/-- **Pfenninger's constant-defect hypergraph Lehel conjecture** (*Combinatorica*, 2025): for
every uniformity `k ≥ 3`, `HypergraphLehelDefectConjectureAt k` holds. -/
def HypergraphLehelDefectConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → HypergraphLehelDefectConjectureAt k

/-- Definitional unfolding of `HypergraphLehelDefectConjecture`. -/
lemma hypergraphLehelDefectConjecture_def :
    HypergraphLehelDefectConjecture =
      ∀ k : ℕ, 3 ≤ k → HypergraphLehelDefectConjectureAt k := by rfl

/-- Characterization of `HypergraphLehelDefectConjecture`. -/
@[simp, grind =] lemma hypergraphLehelDefectConjecture_iff :
    HypergraphLehelDefectConjecture ↔
      ∀ k : ℕ, 3 ≤ k → HypergraphLehelDefectConjectureAt k :=
  Iff.rfl

/-- Universe-polymorphic equivalence between `HypergraphLehelDefectConjectureAt k` formulated on
`Fin n` and formulated over arbitrary finite vertex types `V : Type u` with
`[Fintype V] [DecidableEq V]`. -/
theorem hypergraphLehelDefectConjectureAt_iff_forall_fintype.{u} {k : ℕ} :
    HypergraphLehelDefectConjectureAt k ↔
      ∃ c_k n₀ : ℕ, 1 ≤ c_k ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
          ∀ col : Finset V → Bool,
            (complete k V).HasDisjointMonoTightCycleCover col (Fintype.card V - c_k) := by
  constructor
  · rintro ⟨c_k, n₀, hc, hn₀⟩
    exact ⟨c_k, n₀, hc, fun V _ _ hcard ↦
      (hasDisjointMonoTightCycleCover_complete_iff_fin V).mpr (hn₀ (Fintype.card V) hcard)⟩
  · rintro ⟨c_k, n₀, hc, hn₀⟩
    refine ⟨c_k, n₀, hc, fun n hn col ↦ ?_⟩
    let φ : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    rw [← mapEquiv_complete φ, hasDisjointMonoTightCycleCover_mapEquiv_iff]
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    simpa [hcard] using hn₀ (ULift.{u} (Fin n)) (hcard.symm ▸ hn)
      (fun e ↦ col (e.map φ.toEmbedding))

/-- Conditional implication (under standard Lean axioms): `HypergraphLehelDefectConjectureAt k`
implies the approximate Lehel tight-cycle cover property `HasApproxLehelCover k`. -/
theorem HypergraphLehelDefectConjectureAt.hasApproxLehelCover {k : ℕ}
    (h : HypergraphLehelDefectConjectureAt k) : HasApproxLehelCover k := by
  rcases h with ⟨c_k, n₀, _, hn₀⟩
  refine hasApproxLehelCover_of_eventually_le_sub (d := fun _ ↦ c_k) ?_
    (Filter.eventually_atTop.mpr ⟨n₀, hn₀⟩)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((c_k : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlt : (c_k : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hmul : (c_k : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  linarith

/-- Global conditional implication (under standard Lean axioms): `HypergraphLehelDefectConjecture`
implies `HasApproxLehelCover k` for every `k ≥ 3`. -/
theorem HypergraphLehelDefectConjecture.hasApproxLehelCover
    (h : HypergraphLehelDefectConjecture) {k : ℕ} (hk : 3 ≤ k) : HasApproxLehelCover k :=
  (h k hk).hasApproxLehelCover

/-- Unconditional constant-colouring full cover: whenever `k ≤ Fintype.card V`, every constant
two-colouring `fun _ ↦ b` of `complete k V` admits a disjoint monochromatic tight-cycle cover of
all `Fintype.card V` vertices. -/
theorem hasDisjointMonoTightCycleCover_const {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : k ≤ Fintype.card V) (b : Bool) :
    (complete k V).HasDisjointMonoTightCycleCover (fun _ ↦ b) (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hEmb : (tightCycleTotal k (Fintype.card V)).IsEmbed
      ((complete k V).colorClass (fun _ ↦ b) b) e.toEmbedding := by
    refine isEmbed_iff.mpr ⟨e.injective, isHom_iff.mpr fun s hs ↦ ?_⟩
    rw [mem_edges_colorClass_iff, mem_edges_complete]
    exact ⟨by rw [card_image_of_injective s e.toEmbedding.injective,
      (tightCycleTotal k (Fintype.card V)).edge_card s hs], rfl⟩
  have hmap : univ.map e.toEmbedding = (univ : Finset V) := by
    ext v
    simp only [mem_map, mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm v, e.apply_symm_apply v⟩
  have huniv : ((complete k V).colorClass (fun _ ↦ b) b).IsTightCycleSet univ := by
    rw [← hmap]
    exact IsTightCycleSet.of_isEmbed_tightCycleTotal hk hEmb
  cases b
  · exact ⟨univ, ∅, disjoint_empty_right _, huniv, IsTightCycleSet.empty _, by simp⟩
  · exact ⟨∅, univ, disjoint_empty_left _, IsTightCycleSet.empty _, huniv, by simp⟩

private lemma isTightCycleSet_complete_one_filter {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Bool) (b : Bool) :
    ((complete 1 V).colorClass c b).IsTightCycleSet (univ.filter (fun v : V ↦ c {v} = b)) := by
  set S : Finset V := univ.filter (fun v : V ↦ c {v} = b)
  by_cases hS : S = ∅
  · rw [hS]
    exact IsTightCycleSet.empty _
  · have hpos : 1 ≤ #S := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
    let e : Fin #S ≃ S := S.equivFin.symm
    let f : Fin #S ↪ V := ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective⟩
    have hfEmb : (tightCycleTotal 1 #S).IsEmbed ((complete 1 V).colorClass c b) f := by
      refine isEmbed_iff.mpr ⟨f.injective, isHom_iff.mpr fun a ha ↦ ?_⟩
      rcases mem_edges_tightCycleTotal_iff.mp ha with ⟨_, i, rfl⟩
      rw [cyclicArcFinset_one, image_singleton, mem_edges_colorClass_iff, mem_edges_complete]
      exact ⟨card_singleton (f i), (mem_filter.mp (e i).property).2⟩
    have hmap : univ.map f = S := by
      ext v
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hv
        refine ⟨e.symm ⟨v, hv⟩, ?_⟩
        change (e (e.symm ⟨v, hv⟩)).val = v
        rw [e.apply_symm_apply]
    rw [← hmap]
    exact IsTightCycleSet.of_isEmbed_tightCycleTotal hpos hfEmb

/-- Unconditional `k = 1` exact cover: every two-colouring of `complete 1 V` admits a disjoint
monochromatic tight-cycle cover of all `Fintype.card V` vertices. -/
theorem hasDisjointMonoTightCycleCover_one {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Bool) :
    (complete 1 V).HasDisjointMonoTightCycleCover c (Fintype.card V) := by
  set S₀ : Finset V := univ.filter (fun v : V ↦ c {v} = false)
  set S₁ : Finset V := univ.filter (fun v : V ↦ c {v} = true)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦
    Bool.false_ne_true ((mem_filter.mp hv0).2.symm.trans (mem_filter.mp hv1).2)
  have hunion : S₀ ∪ S₁ = univ := by
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, S₀, S₁, iff_true]
    cases hcv : c {v}
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard : #S₀ + #S₁ = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  exact ⟨S₀, S₁, hdisj, isTightCycleSet_complete_one_filter c false,
    isTightCycleSet_complete_one_filter c true, hcard.ge⟩

/-- Unconditional `k = 1` base case of Pfenninger's constant-defect hypergraph Lehel conjecture. -/
theorem hypergraphLehelDefectConjectureAt_one : HypergraphLehelDefectConjectureAt 1 :=
  ⟨1, 0, le_rfl, fun n _ col ↦ (hasDisjointMonoTightCycleCover_one col).mono
    ((Nat.sub_le n 1).trans_eq (Fintype.card_fin n).symm)⟩

/-- Unconditional `k = 1` approximate Lehel tight-cycle cover property. -/
theorem hasApproxLehelCover_one : HasApproxLehelCover 1 :=
  hypergraphLehelDefectConjectureAt_one.hasApproxLehelCover

/-- Concrete `[Nontrivial]` separation witnesses for `IsTightCycleSet`,
`HasDisjointMonoTightCycleCover`, `HasApproxLehelCover`, `HypergraphLehelDefectConjectureAt`, and
`ramseyNumber`:
1. `Fin 4` is nontrivial;
2. `(complete 3 (Fin 4)).IsTightCycleSet univ` holds whereas
   `¬ (complete 3 (Fin 4)).IsTightCycleSet {0, 1}`;
3. `(complete 3 (Fin 4))` with a constant colouring admits a full disjoint tight-cycle cover of
   size `4` (and hence a `3`-cycle family cover of size `4`), while
   `HypergraphLehelDefectConjectureAt 1` and `HasApproxLehelCover 1` hold unconditionally;
4. `(tightCycle 3 4 _).ramseyNumber ≤ 21`. -/
theorem exists_nontrivial_tightCycleCover_witnesses :
    Nontrivial (Fin 4) ∧
      (complete 3 (Fin 4)).IsTightCycleSet univ ∧
      ¬ (complete 3 (Fin 4)).IsTightCycleSet {0, 1} ∧
      (complete 3 (Fin 4)).HasDisjointMonoTightCycleCover (fun _ ↦ false) 4 ∧
      (complete 3 (Fin 4)).HasDisjointMonoTightCycleFamily (fun _ ↦ false) 3 4 ∧
      HypergraphLehelDefectConjectureAt 1 ∧
      HasApproxLehelCover 1 ∧
      (tightCycle 3 4 (by decide)).ramseyNumber ≤ 21 := by
  have hset_univ : (complete 3 (Fin 4)).IsTightCycleSet univ := by
    have hEmb : (tightCycle 3 4 (by decide)).IsEmbed (complete 3 (Fin 4)) id :=
      isEmbed_iff.mpr
        ⟨Function.injective_id, isHom_complete_right_of_injective Function.injective_id⟩
    simpa using IsTightCycleSet.of_isEmbed_tightCycle (by decide)
      (f := Function.Embedding.refl (Fin 4)) hEmb
  have hset_not : ¬ (complete 3 (Fin 4)).IsTightCycleSet {0, 1} := by
    rw [isTightCycleSet_iff]
    rintro (h0 | ⟨hle, _⟩)
    · exact absurd h0 (by decide)
    · have hc : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      omega
  have hconst : (complete 3 (Fin 4)).HasDisjointMonoTightCycleCover (fun _ ↦ false) 4 := by
    simpa [Fintype.card_fin] using
      hasDisjointMonoTightCycleCover_const (k := 3) (V := Fin 4) (by decide) false
  have hle21 : (tightCycle 3 4 (by decide)).ramseyNumber ≤ 21 := by
    have hR := edgeRamseyNumber₂_le_hypergraphRamsey₂ (tightCycle 3 4 (by decide))
      (tightCycle 3 4 (by decide))
    rw [← ramseyNumber_eq_edgeRamseyNumber₂, Fintype.card_fin] at hR
    exact hR.trans Finset.hypergraphRamsey₂_three_four_four_le
  exact ⟨inferInstance, hset_univ, hset_not, hconst,
    hconst.hasDisjointMonoTightCycleFamily (by decide),
    hypergraphLehelDefectConjectureAt_one, hasApproxLehelCover_one, hle21⟩

end ConjecturesAndBaseCases

end Combinatorics
