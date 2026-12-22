module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.Combinatorics.SimpleGraph.EquitableColoring

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Kneser Hypergraphs, Colorability Defects, and Multiplicative Defect Composition

Fixed-palette vertex colorability (`Hypergraph.Colorable`), chromatic numbers
(`Hypergraph.chromaticNumber`, `Hypergraph.chromaticNum`), equitable vertex colorability
(`Hypergraph.EquitablyColorable`) with partition characterizations, fiber bounds, and vertex
trimming, classical and equitable `r`-colorability defects (`Hypergraph.colorabilityDefect`,
`Hypergraph.equitableColorabilityDefect`), complete `r`-uniform hypergraphs
(`Hypergraph.completeUniform`), general `r`-uniform Kneser hypergraphs
(`Hypergraph.kneserHypergraph`), and Alon–Frankl–Lovász multiplicative defect composition
(`Hypergraph.equitableColorabilityDefect_mul_le`).

## Main declarations

- `SimpleGraph.toHypergraph_def`, `SimpleGraph.mem_toHypergraph_edgeSet_iff`,
  `SimpleGraph.hasNonemptyEdges_toHypergraph`, `SimpleGraph.colorable_toHypergraph_iff`,
  `SimpleGraph.colorable_deleteVertices_toHypergraph_iff`,
  `SimpleGraph.chromaticNumber_toHypergraph`, `SimpleGraph.equitablyColorable_toHypergraph_iff`,
  `SimpleGraph.equitablyColorable_deleteVertices_toHypergraph_iff`: hypergraph bridge API.
- `Hypergraph.Colorable`, `Hypergraph.chromaticNumber`, `Hypergraph.chromaticNum`,
  `Hypergraph.colorable_zero_iff`, `Hypergraph.HasNonemptyEdges.colorable_zero_iff`,
  `Hypergraph.colorable_one_iff`, `Hypergraph.colorable_iff_exists_isProperColoring`,
  `Hypergraph.chromaticNumber_le_iff_colorable`, `Hypergraph.chromaticNumber_eq_zero_iff`,
  `Hypergraph.chromaticNumber_eq_one_iff`: proper `k`-colorability and chromatic numbers.
- `Hypergraph.EquitablyColorable`, `Hypergraph.trivialOn_equitablyColorable`,
  `Hypergraph.equitablyColorable_iff_exists_partition`,
  `Hypergraph.ncard_div_le_ncard_fiber_of_equitable`,
  `Hypergraph.ncard_fiber_le_div_add_one_of_equitable`,
  `Hypergraph.ncard_fiber_eq_div_or_div_add_one_of_equitable`,
  `Hypergraph.ncard_fiber_eq_div_of_equitable_of_dvd`,
  `Hypergraph.EquitablyColorable.exists_deleteVertices_ncard_eq`: equitable `k`-colorability,
  partition equivalence, fiber bounds, and equitable vertex trimming.
- `Hypergraph.colorabilityDefect`, `Hypergraph.equitableColorabilityDefect`,
  `Hypergraph.deleteVertices_self_eq_bot`, `Hypergraph.exists_subset_ncard_eq_colorabilityDefect`,
  `Hypergraph.exists_subset_ncard_eq_equitableColorabilityDefect`,
  `Hypergraph.colorabilityDefect_le_equitableColorabilityDefect`,
  `Hypergraph.colorabilityDefect_eq_zero_iff`, `Hypergraph.equitableColorabilityDefect_eq_zero_iff`,
  `Hypergraph.IsSubhypergraph.colorabilityDefect_le`, `Hypergraph.completeUniform`,
  `Hypergraph.colorabilityDefect_completeUniform`,
  `Hypergraph.equitableColorabilityDefect_completeUniform`: colorability defects and evaluation.
- `Hypergraph.kneserHypergraph`, `Hypergraph.isUniform_kneserHypergraph`,
  `Hypergraph.hasNonemptyEdges_kneserHypergraph`,
  `Hypergraph.chromaticNumber_kneserHypergraph_eq_zero_iff`,
  `Hypergraph.chromaticNumber_kneserHypergraph_eq_one_iff`,
  `Hypergraph.colorable_kneserHypergraph_ncard_edgeSet`,
  `Hypergraph.chromaticNumber_kneserHypergraph_mono`: general Kneser hypergraph `KG^r(H)`.
- `Hypergraph.equitableColorabilityDefect_mul_le`: Alon–Frankl–Lovász multiplicative composition.

## References

* Saeed Shaebani, *Concerning Two Conjectures of Frick and Jafari*, arXiv:2206.00836 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Function Hypergraph

namespace SimpleGraph

section ToHypergraphAPI

variable {V : Type*}

/-- Explicit constructor characterization of `SimpleGraph.toHypergraph`. -/
theorem toHypergraph_def (G : SimpleGraph V) :
    G.toHypergraph =
      { vertexSet := Set.univ
        edgeSet := {e : Set V | ∃ u v : V, G.Adj u v ∧ e = {u, v}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :=
  Hypergraph.ext (toHypergraph_vertexSet G) (toHypergraph_edgeSet G)

/-- Membership characterization for hyperedges of `G.toHypergraph`. -/
@[simp low, grind =]
theorem mem_toHypergraph_edgeSet_iff {G : SimpleGraph V} {e : Set V} :
    e ∈ E(G.toHypergraph) ↔ ∃ u v : V, G.Adj u v ∧ e = {u, v} := by
  rw [toHypergraph_edgeSet]; rfl

/-- Every hyperedge of `G.toHypergraph` is nonempty. -/
theorem hasNonemptyEdges_toHypergraph (G : SimpleGraph V) :
    G.toHypergraph.HasNonemptyEdges :=
  G.toHypergraph_isUniform.hasNonemptyEdges (by decide)

end ToHypergraphAPI

end SimpleGraph

namespace Hypergraph

/-! ### 1. Fixed-Palette Colorability and Chromatic Numbers -/

section ColorableAndChromatic

variable {V : Type*}

/-- A hypergraph `H` is *`k`-colorable* if its vertex subtype `V(H)` admits a `Fin k`-coloring
under which every hyperedge `e ∈ E(H)` contains two vertices of distinct colors. -/
def Colorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V(H) → Fin k, ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v

lemma colorable_def (H : Hypergraph V) (k : ℕ) : H.Colorable k =
    (∃ c : V(H) → Fin k,
      ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v) := rfl

/-- Equivalence characterization of `Hypergraph.Colorable`. -/
@[grind =] theorem colorable_iff {H : Hypergraph V} {k : ℕ} : H.Colorable k ↔
    ∃ c : V(H) → Fin k,
      ∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v := Iff.rfl

@[simp] theorem bot_colorable (k : ℕ) : (⊥ : Hypergraph V).Colorable k :=
  ⟨fun v ↦ False.elim v.property, fun _ he ↦ False.elim he⟩

/-- The edgeless hypergraph `trivialOn s` is `k`-colorable whenever `0 < k`. -/
theorem trivialOn_colorable_of_pos (s : Set V) {k : ℕ} (hk : 0 < k) : (trivialOn s).Colorable k :=
  ⟨fun _ ↦ ⟨0, hk⟩, fun _ he ↦ False.elim he⟩

/-- Monotonicity of `Hypergraph.Colorable` in the number of colors. -/
theorem Colorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hc : H.Colorable k₁) :
    H.Colorable k₂ := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun u ↦ Fin.castLE hle (c u), fun e he ↦ ?_⟩
  obtain ⟨u, hue, v, hve, hne⟩ := hc e he
  exact ⟨u, hue, v, hve, fun h ↦ hne (Fin.castLE_inj.mp h)⟩

/-- Subhypergraph monotonicity of `Hypergraph.Colorable`. -/
theorem IsSubhypergraph.colorable {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hc : H₂.Colorable k) : H₁.Colorable k := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun u ↦ c ⟨u.val, hsub.1 u.property⟩, fun e he ↦ ?_⟩
  obtain ⟨u, hue, v, hve, hne⟩ := hc e (hsub.2 he)
  exact ⟨⟨u.val, H₁.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
    ⟨v.val, H₁.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, hne⟩

/-- Subhypergraph monotonicity of `HasNonemptyEdges`. -/
theorem HasNonemptyEdges.of_isSubhypergraph {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) (hne : H₂.HasNonemptyEdges) : H₁.HasNonemptyEdges :=
  fun e he ↦ hne e (hsub.2 he)

/-- A hypergraph is `0`-colorable if and only if it is `⊥`. -/
@[simp] theorem colorable_zero_iff {H : Hypergraph V} : H.Colorable 0 ↔ H = ⊥ :=
  ⟨fun ⟨c, hc⟩ ↦ Hypergraph.ext
    (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (c ⟨x, hx⟩).elim0)
    (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ let ⟨u, _, _⟩ := hc e he; (c u).elim0),
   fun h ↦ h ▸ bot_colorable 0⟩

/-- If `H` has nonempty hyperedges, `H` is `0`-colorable iff `V(H) = ∅`. -/
theorem HasNonemptyEdges.colorable_zero_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.Colorable 0 ↔ V(H) = ∅ := by
  rw [Hypergraph.colorable_zero_iff]
  refine ⟨fun h ↦ by simp [h], fun hV ↦ Hypergraph.ext hV ?_⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨x, hxe⟩ := hne e he
  have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hxe
  rwa [hV] at hxV

/-- A hypergraph is `1`-colorable if and only if `E(H) = ∅`. -/
@[simp] theorem colorable_one_iff {H : Hypergraph V} : H.Colorable 1 ↔ E(H) = ∅ := by
  refine ⟨fun ⟨c, hc⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
    fun hE ↦ ⟨fun _ ↦ 0, fun e he ↦ False.elim (by rw [hE] at he; exact he)⟩⟩
  obtain ⟨u, _, v, _, hne⟩ := hc e he
  exact hne (Subsingleton.elim (c u) (c v))

/-- For `1 ≤ k`, `H.Colorable k` iff `H` admits a global proper coloring `c : V → Fin k`. -/
theorem colorable_iff_exists_isProperColoring {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) :
    H.Colorable k ↔ ∃ c : V → Fin k, H.IsProperColoring c := by
  constructor
  · rintro ⟨c, hc⟩; classical
    refine ⟨fun x ↦ if hx : x ∈ V(H) then c ⟨x, hx⟩ else ⟨0, hk⟩, fun e he ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hc e he
    exact ⟨u.val, hue, v.val, hve, by simpa [u.property, v.property] using hne⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun u ↦ c u.val, fun e he ↦ ?_⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hc e he
    exact ⟨⟨u, H.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
      ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, hne⟩

/-- If `V(H)` is finite and every hyperedge has `ncard ≥ 2`, `H` is `V(H).ncard`-colorable. -/
theorem colorable_ncard_vertexSet_of_forall_two_le_ncard {H : Hypergraph V} (hV : V(H).Finite)
    (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) : H.Colorable V(H).ncard := by
  have hcard : hV.toFinset.card = V(H).ncard := (Set.ncard_eq_toFinset_card V(H) hV).symm
  let eqv : ↥hV.toFinset ≃ Fin V(H).ncard := hV.toFinset.equivFin.trans (finCongr hcard)
  refine ⟨fun u ↦ eqv ⟨u.val, hV.mem_toFinset.mpr u.property⟩, fun e he ↦ ?_⟩
  obtain ⟨u, hue, v, hve, huv⟩ := (Set.one_lt_ncard (H.finite_of_mem_edgeSet hV he)).mp (h2 e he)
  exact ⟨⟨u, H.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
    ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩, hve,
    fun hEq ↦ huv (congrArg Subtype.val (eqv.injective hEq))⟩

/-- The *extended chromatic number* of `H` in `ℕ∞`. -/
noncomputable def chromaticNumber (H : Hypergraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred H.Colorable, (k : ℕ∞)

lemma chromaticNumber_def (H : Hypergraph V) :
    H.chromaticNumber = ⨅ k ∈ Set.ofPred H.Colorable, (k : ℕ∞) := rfl

/-- The *natural chromatic number* `H.chromaticNum` of `H`, defined as `H.chromaticNumber.toNat`. -/
noncomputable def chromaticNum (H : Hypergraph V) : ℕ := H.chromaticNumber.toNat

lemma chromaticNum_def (H : Hypergraph V) : H.chromaticNum = H.chromaticNumber.toNat := rfl

/-- Universal lower-bound characterization of `Hypergraph.chromaticNumber`. -/
theorem le_chromaticNumber_iff_colorable {H : Hypergraph V} {n : ℕ∞} :
    n ≤ H.chromaticNumber ↔ ∀ k : ℕ, H.Colorable k → n ≤ (k : ℕ∞) := by simp [chromaticNumber_def]

/-- If `H` is `k`-colorable, then `H.chromaticNumber ≤ k`. -/
theorem Colorable.chromaticNumber_le {H : Hypergraph V} {k : ℕ} (hc : H.Colorable k) :
    H.chromaticNumber ≤ (k : ℕ∞) := le_chromaticNumber_iff_colorable.mp le_rfl k hc

/-- If `H` is `k`-colorable, then `H.chromaticNumber = ↑(sInf {m | H.Colorable m})`. -/
theorem Colorable.chromaticNumber_eq_sInf {H : Hypergraph V} {k : ℕ} (hc : H.Colorable k) :
    H.chromaticNumber = ((sInf {m : ℕ | H.Colorable m} : ℕ) : ℕ∞) := by
  rw [ENat.natCast_sInf (s := {m : ℕ | H.Colorable m}) ⟨k, hc⟩, chromaticNumber_def]

/-- If `H` is `k`-colorable, then `H.chromaticNumber ≠ ⊤`. -/
theorem Colorable.chromaticNumber_ne_top {H : Hypergraph V} {k : ℕ} (hc : H.Colorable k) :
    H.chromaticNumber ≠ ⊤ := hc.chromaticNumber_eq_sInf ▸ ENat.natCast_ne_top _

/-- If `H` is `k`-colorable, then `(H.chromaticNum : ℕ∞) = H.chromaticNumber`. -/
theorem Colorable.cast_chromaticNum_eq {H : Hypergraph V} {k : ℕ} (hc : H.Colorable k) :
    (H.chromaticNum : ℕ∞) = H.chromaticNumber := ENat.natCast_toNat hc.chromaticNumber_ne_top

/-- If `H` is `k`-colorable, then `H` is colorable with `H.chromaticNum` colors. -/
theorem Colorable.colorable_chromaticNum {H : Hypergraph V} {k : ℕ} (hc : H.Colorable k) :
    H.Colorable H.chromaticNum := by
  have heq : H.chromaticNum = sInf {m : ℕ | H.Colorable m} := by
    rw [chromaticNum_def, hc.chromaticNumber_eq_sInf, ENat.toNat_natCast]
  exact heq ▸ Nat.sInf_mem (s := {m : ℕ | H.Colorable m}) ⟨k, hc⟩

/-- Exact finite-threshold characterization: `H.chromaticNumber ≤ k` iff `H.Colorable k`. -/
theorem chromaticNumber_le_iff_colorable {H : Hypergraph V} {k : ℕ} :
    H.chromaticNumber ≤ (k : ℕ∞) ↔ H.Colorable k := by
  refine ⟨fun hle ↦ ?_, Colorable.chromaticNumber_le⟩
  have hne_top : H.chromaticNumber ≠ ⊤ := (lt_of_le_of_lt hle (ENat.natCast_lt_top k)).ne
  have hex : ∃ m : ℕ, H.Colorable m := by
    by_contra hno; push Not at hno
    exact hne_top (top_le_iff.mp (le_chromaticNumber_iff_colorable.mpr fun m hm ↦ (hno m hm).elim))
  obtain ⟨m, hm⟩ := hex
  exact hm.colorable_chromaticNum.mono (Nat.cast_le (α := ℕ∞).mp (hm.cast_chromaticNum_eq ▸ hle))

/-- Subhypergraph monotonicity of `Hypergraph.chromaticNumber`. -/
theorem IsSubhypergraph.chromaticNumber_le {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) : H₁.chromaticNumber ≤ H₂.chromaticNumber :=
  le_chromaticNumber_iff_colorable.mpr fun _ hc ↦ (hsub.colorable hc).chromaticNumber_le

@[simp] theorem bot_chromaticNumber : (⊥ : Hypergraph V).chromaticNumber = 0 :=
  nonpos_iff_eq_zero.mp ((bot_colorable 0).chromaticNumber_le)

/-- `H.chromaticNumber = 0` if and only if `H = ⊥`. -/
theorem chromaticNumber_eq_zero_iff {H : Hypergraph V} : H.chromaticNumber = 0 ↔ H = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← ENat.natCast_zero, chromaticNumber_le_iff_colorable,
    colorable_zero_iff]

/-- If `H` has nonempty hyperedges, `H.chromaticNumber = 0` iff `V(H) = ∅`. -/
theorem HasNonemptyEdges.chromaticNumber_eq_zero_iff {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) : H.chromaticNumber = 0 ↔ V(H) = ∅ := by
  rw [← nonpos_iff_eq_zero, ← ENat.natCast_zero, chromaticNumber_le_iff_colorable,
    hne.colorable_zero_iff]

/-- `H.chromaticNumber = 1` if and only if `V(H)` is nonempty and `E(H) = ∅`. -/
theorem chromaticNumber_eq_one_iff {H : Hypergraph V} :
    H.chromaticNumber = 1 ↔ V(H).Nonempty ∧ E(H) = ∅ := by
  constructor
  · intro h1
    have hE : E(H) = ∅ := colorable_one_iff.mp (chromaticNumber_le_iff_colorable.mp (by simp [h1]))
    have hne0 : H ≠ ⊥ := fun hbot ↦ by simp [hbot] at h1
    exact ⟨Set.ne_empty_iff_nonempty.mp fun hV ↦ hne0 (Hypergraph.ext hV hE), hE⟩
  · rintro ⟨hV, hE⟩
    have hle1 : H.chromaticNumber ≤ (1 : ℕ∞) :=
      chromaticNumber_le_iff_colorable.mpr (colorable_one_iff.mpr hE)
    have hne0 : H.chromaticNumber ≠ 0 := fun h0 ↦
      hV.ne_empty (by simp [chromaticNumber_eq_zero_iff.mp h0])
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle1 (by decide)).ne
    rw [← hn] at hle1 hne0 ⊢
    have hn1 : n ≤ 1 := Nat.cast_le.mp hle1
    have hn0 : n ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
    simp [show n = 1 by omega]

end ColorableAndChromatic

end Hypergraph

namespace SimpleGraph

section ToHypergraphColorable

variable {V : Type*}

private def induceToHypergraphVertexEquiv (G : SimpleGraph V) (X : Set V) :
    V((G.toHypergraph).induce X) ≃ ↥X where
  toFun v := ⟨v.val, v.property.2⟩
  invFun x := ⟨x.val, ⟨G.toHypergraph_vertexSet ▸ Set.mem_univ x.val, x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def induceUnivGraphIso (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toFun x := x.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def toInduceColoring {G : SimpleGraph V} {X : Set V} {k : ℕ}
    (c : V((G.toHypergraph).induce X) → Fin k)
    (hc : ∀ e ∈ E((G.toHypergraph).induce X),
      ∃ u : V((G.toHypergraph).induce X), (u : V) ∈ e ∧
        ∃ v : V((G.toHypergraph).induce X), (v : V) ∈ e ∧ c u ≠ c v) :
    (G.induce X).Coloring (Fin k) :=
  let eqv := induceToHypergraphVertexEquiv G X
  Coloring.mk (fun x ↦ c (eqv.symm x)) fun {x y} hadj ↦ by
    have he : ({x.val, y.val} : Set V) ∈ E((G.toHypergraph).induce X) := by
      rw [Hypergraph.mem_induce_edgeSet_iff, pair_mem_toHypergraph_edgeSet_iff]
      exact ⟨hadj, fun _ hz ↦ hz.elim (fun h ↦ h ▸ x.property) (fun h ↦ h ▸ y.property)⟩
    obtain ⟨u, hue, v, hve, hne⟩ := hc _ he
    intro hEq
    rcases hue with hux | huy <;> rcases hve with hvx | hvy
    · exact hne (congrArg c (Subtype.ext (hux.trans hvx.symm)))
    · exact hne ((Subtype.ext hux : u = eqv.symm x) ▸ (Subtype.ext hvy : v = eqv.symm y) ▸ hEq)
    · exact hne ((Subtype.ext huy : u = eqv.symm y) ▸
        (Subtype.ext hvx : v = eqv.symm x) ▸ hEq.symm)
    · exact hne (congrArg c (Subtype.ext (huy.trans hvy.symm)))

private lemma fromInduceColoring_valid {G : SimpleGraph V} {X : Set V} {k : ℕ}
    (col : (G.induce X).Coloring (Fin k)) :
    ∀ e ∈ E((G.toHypergraph).induce X),
      ∃ u : V((G.toHypergraph).induce X), (u : V) ∈ e ∧
        ∃ v : V((G.toHypergraph).induce X), (v : V) ∈ e ∧
          col (induceToHypergraphVertexEquiv G X u) ≠
            col (induceToHypergraphVertexEquiv G X v) := by
  let eqv := induceToHypergraphVertexEquiv G X
  intro e he
  rw [Hypergraph.mem_induce_edgeSet_iff, mem_toHypergraph_edgeSet_iff] at he
  obtain ⟨⟨u, v, hadj, rfl⟩, hsub⟩ := he
  have huX : u ∈ X := hsub (Set.mem_insert u {v})
  have hvX : v ∈ X := hsub (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hadj' : (G.induce X).Adj ⟨u, huX⟩ ⟨v, hvX⟩ := hadj
  exact ⟨eqv.symm ⟨u, huX⟩, Set.mem_insert u {v},
    eqv.symm ⟨v, hvX⟩, Set.mem_insert_of_mem u (Set.mem_singleton v), col.valid hadj'⟩

@[simp]
theorem colorable_induce_toHypergraph_iff (G : SimpleGraph V) (X : Set V) (k : ℕ) :
    ((G.toHypergraph).induce X).Colorable k ↔ (G.induce X).Colorable k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨toInduceColoring c hc⟩,
   fun ⟨col⟩ ↦ ⟨fun v ↦ col (induceToHypergraphVertexEquiv G X v), fromInduceColoring_valid col⟩⟩

/-- Deleting vertices `S` from `G.toHypergraph` is `k`-colorable iff `G.induce Sᶜ` is
`k`-colorable, for all `k : ℕ`. -/
@[simp]
theorem colorable_deleteVertices_toHypergraph_iff (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    ((G.toHypergraph).deleteVertices S).Colorable k ↔ (G.induce Sᶜ).Colorable k := by
  rw [Hypergraph.deleteVertices_def, colorable_induce_toHypergraph_iff]

/-- `G.toHypergraph` is `k`-colorable if and only if `G` is `k`-colorable, for all `k : ℕ`. -/
@[simp]
theorem colorable_toHypergraph_iff (G : SimpleGraph V) (k : ℕ) :
    (G.toHypergraph).Colorable k ↔ G.Colorable k := by
  have hind : (G.toHypergraph).induce Set.univ = G.toHypergraph := by ext <;> simp
  rw [← hind, colorable_induce_toHypergraph_iff]
  exact ⟨fun h ↦ h.of_hom (induceUnivGraphIso G).symm.toHom,
    fun h ↦ h.of_hom (induceUnivGraphIso G).toHom⟩

/-- The extended chromatic number of `G.toHypergraph` equals `G.chromaticNumber`. -/
@[simp]
theorem chromaticNumber_toHypergraph (G : SimpleGraph V) :
    (G.toHypergraph).chromaticNumber = G.chromaticNumber := by
  simp_rw [Hypergraph.chromaticNumber_def, SimpleGraph.chromaticNumber_eq_biInf,
    Set.mem_ofPred_eq, colorable_toHypergraph_iff]

end ToHypergraphColorable

end SimpleGraph

namespace Hypergraph

/-! ### 2. Equitable Colorability, Fiber Bounds, and Equitable Trimming -/

section EquitableColoring

variable {V : Type*}

/-- A hypergraph `H` is *equitably `k`-colorable* if its vertex subtype `V(H)` admits a proper
`Fin k`-coloring whose color-class extended cardinalities differ by at most `1`. -/
def EquitablyColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V(H) → Fin k,
    (∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v) ∧
      ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1

lemma equitablyColorable_def (H : Hypergraph V) (k : ℕ) :
    H.EquitablyColorable k =
      (∃ c : V(H) → Fin k,
        (∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v) ∧
          ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1) := rfl

/-- Equivalence characterization of `Hypergraph.EquitablyColorable`. -/
@[grind =]
theorem equitablyColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.EquitablyColorable k ↔
      ∃ c : V(H) → Fin k,
        (∀ e ∈ E(H), ∃ u : V(H), (u : V) ∈ e ∧ ∃ v : V(H), (v : V) ∈ e ∧ c u ≠ c v) ∧
          ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1 :=
  Iff.rfl

/-- Every equitably `k`-colorable hypergraph is `k`-colorable. -/
theorem EquitablyColorable.colorable {H : Hypergraph V} {k : ℕ} (h : H.EquitablyColorable k) :
    H.Colorable k :=
  let ⟨c, hc, _⟩ := h; ⟨c, hc⟩

@[simp]
theorem bot_equitablyColorable (k : ℕ) : (⊥ : Hypergraph V).EquitablyColorable k := by
  let c : V((⊥ : Hypergraph V)) → Fin k := fun v ↦ False.elim v.property
  refine ⟨c, fun _ he ↦ False.elim he, fun i j ↦ ?_⟩
  have hemp : ∀ a : Fin k, {v : V((⊥ : Hypergraph V)) | c v = a} = ∅ :=
    fun _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun v _ ↦ v.property
  rw [hemp i, hemp j]; simp

/-- Spanning edge-subset monotonicity of equitable colorability. -/
theorem EquitablyColorable.of_edgeSet_subset {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hV : V(H₁) = V(H₂)) (hE : E(H₁) ⊆ E(H₂)) (heq : H₂.EquitablyColorable k) :
    H₁.EquitablyColorable k := by
  cases H₁; cases H₂; cases hV
  obtain ⟨c, hprop, hbal⟩ := heq
  exact ⟨c, fun e he ↦ hprop e (hE he), hbal⟩

/-- Every finite edgeless hypergraph `trivialOn s` is equitably `k`-colorable for `1 ≤ k`. -/
theorem trivialOn_equitablyColorable {s : Set V} {k : ℕ} (hs : s.Finite) (hk : 1 ≤ k) :
    (trivialOn s).EquitablyColorable k := by
  have : Finite V(trivialOn s) := hs.to_subtype
  obtain ⟨col, hcol⟩ := SimpleGraph.equitablyColorable_bot (V := V(trivialOn s)) hk
  exact ⟨col, fun _ he ↦ False.elim he, hcol⟩

private lemma encard_fiber_le_add_one_iff_ncard {W : Type*} [Finite W] {k : ℕ}
    (c : W → Fin k) (i j : Fin k) :
    {v : W | c v = i}.encard ≤ {v : W | c v = j}.encard + 1 ↔
      {v : W | c v = i}.ncard ≤ {v : W | c v = j}.ncard + 1 := by
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_le]

private lemma botColoring_isEquitable_of_encard {W : Type*} {k : ℕ} (c : W → Fin k)
    (heq : ∀ i j : Fin k, {v : W | c v = i}.encard ≤ {v : W | c v = j}.encard + 1) :
    (SimpleGraph.Coloring.mk (G := (⊥ : SimpleGraph W)) c (by simp)).IsEquitable := heq

private lemma ncard_fiber_eq_card_filter {W : Type*} [Fintype W] {k : ℕ}
    (c : W → Fin k) (i : Fin k) :
    ({v : W | c v = i} : Set W).ncard = #{v : W | c v = i} := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

private lemma fintype_card_vertexSet_eq_ncard {H : Hypergraph V} (hV : V(H).Finite) :
    @Fintype.card V(H) hV.fintype = V(H).ncard := by
  let _ : Fintype V(H) := hV.fintype
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Lower fiber-size bound for an equitable `Fin k`-map on a finite vertex set `V(H)`. -/
theorem ncard_div_le_ncard_fiber_of_equitable {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    {c : V(H) → Fin k}
    (heq : ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1)
    (i : Fin k) : V(H).ncard / k ≤ {v : V(H) | c v = i}.ncard := by
  let _ : Fintype V(H) := hV.fintype
  have h := SimpleGraph.Coloring.card_div_le_card_filter_of_isEquitable
    (botColoring_isEquitable_of_encard c heq) i
  rw [Fintype.card_fin, fintype_card_vertexSet_eq_ncard hV] at h
  rw [ncard_fiber_eq_card_filter c i]; exact h

/-- Upper fiber-size bound for an equitable `Fin k`-map on a finite vertex set `V(H)`. -/
theorem ncard_fiber_le_div_add_one_of_equitable {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    {c : V(H) → Fin k}
    (heq : ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1)
    (i : Fin k) : {v : V(H) | c v = i}.ncard ≤ V(H).ncard / k + 1 := by
  let _ : Fintype V(H) := hV.fintype
  have h := SimpleGraph.Coloring.card_filter_le_of_isEquitable
    (botColoring_isEquitable_of_encard c heq) i
  rw [Fintype.card_fin, fintype_card_vertexSet_eq_ncard hV] at h
  rw [ncard_fiber_eq_card_filter c i]; exact h

/-- Exact two-value fiber characterization for an equitable `Fin k`-map on finite `V(H)`. -/
theorem ncard_fiber_eq_div_or_div_add_one_of_equitable {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) {c : V(H) → Fin k}
    (heq : ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1)
    (i : Fin k) :
    {v : V(H) | c v = i}.ncard = V(H).ncard / k ∨
      {v : V(H) | c v = i}.ncard = V(H).ncard / k + 1 :=
  Nat.le_and_le_add_one_iff.mp ⟨ncard_div_le_ncard_fiber_of_equitable hV heq i,
    ncard_fiber_le_div_add_one_of_equitable hV heq i⟩

/-- When `k ∣ V(H).ncard`, every fiber of an equitable `Fin k`-map on finite `V(H)` has exact
`ncard` equal to `V(H).ncard / k`. -/
theorem ncard_fiber_eq_div_of_equitable_of_dvd {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    {c : V(H) → Fin k}
    (heq : ∀ i j : Fin k, {v : V(H) | c v = i}.encard ≤ {v : V(H) | c v = j}.encard + 1)
    (hdvd : k ∣ V(H).ncard) (i : Fin k) :
    {v : V(H) | c v = i}.ncard = V(H).ncard / k := by
  let _ : Fintype V(H) := hV.fintype
  have hdvd' : Fintype.card (Fin k) ∣ Fintype.card V(H) := by
    simpa [Fintype.card_fin, fintype_card_vertexSet_eq_ncard hV] using hdvd
  have h := SimpleGraph.Coloring.card_filter_eq_div_of_isEquitable_of_dvd
    (botColoring_isEquitable_of_encard c heq) hdvd' i
  rw [Fintype.card_fin, fintype_card_vertexSet_eq_ncard hV] at h
  rw [ncard_fiber_eq_card_filter c i]; exact h

/-- **Indexed partition characterization of `Hypergraph.EquitablyColorable`.** On a hypergraph
with finite vertex set `V(H)` and `1 ≤ k`, `H.EquitablyColorable k` holds iff `V(H)` admits an
indexed partition `X : Fin k → Set V` whose parts have cardinalities differing by at most `1` and
contain no hyperedge of `H`. -/
theorem equitablyColorable_iff_exists_partition {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hk : 1 ≤ k) :
    H.EquitablyColorable k ↔
      ∃ X : Fin k → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin k, X i) = V(H) ∧
          (∀ i j : Fin k, |((X i).ncard : ℤ) - ((X j).ncard : ℤ)| ≤ 1) ∧
          (∀ e ∈ E(H), ∀ i : Fin k, ¬ e ⊆ X i) := by
  have : Finite V(H) := hV.to_subtype
  constructor
  · rintro ⟨c, hprop, heq⟩
    let X : Fin k → Set V := fun i ↦ Subtype.val '' {v : V(H) | c v = i}
    have hle_ncard : ∀ i j : Fin k, (X i).ncard ≤ (X j).ncard + 1 := fun i j ↦ by
      rw [Subtype.val_injective.injOn.ncard_image, Subtype.val_injective.injOn.ncard_image]
      exact (encard_fiber_le_add_one_iff_ncard c i j).mp (heq i j)
    refine ⟨X, ?_, ?_, fun i j ↦ abs_le.mpr ⟨by have := hle_ncard j i; omega,
      by have := hle_ncard i j; omega⟩, ?_⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, huw⟩
      exact hij (hu.symm.trans ((Subtype.ext huw.symm : u = w) ▸ hw))
    · ext x
      simp only [Set.mem_iUnion, X, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, _, rfl⟩ ↦ hx, fun hx ↦ ⟨c ⟨x, hx⟩, x, hx, rfl, rfl⟩⟩
    · intro e he i hsub
      obtain ⟨u, hue, v, hve, hne⟩ := hprop e he
      obtain ⟨u', hu', hux⟩ := hsub hue
      obtain ⟨v', hv', hvx⟩ := hsub hve
      exact hne (((Subtype.ext hux : u' = u) ▸ hu').trans ((Subtype.ext hvx : v' = v) ▸ hv').symm)
  · rintro ⟨X, hdisj, hunion, hcard, hnotsub⟩
    have hXsub : ∀ i : Fin k, X i ⊆ V(H) := fun i x hx ↦ by
      rw [← hunion]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
    have hv_mem : ∀ v : V(H), (v : V) ∈ ⋃ i : Fin k, X i := fun v ↦ by rw [hunion]; exact v.property
    choose c hc using fun v : V(H) ↦ Set.mem_iUnion.mp (hv_mem v)
    have hc_iff : ∀ (v : V(H)) (i : Fin k), c v = i ↔ (v : V) ∈ X i := fun v i ↦
      ⟨fun h ↦ h ▸ hc v, fun hvi ↦ Classical.byContradiction fun hne ↦
        Set.disjoint_left.mp (hdisj hne) (hc v) hvi⟩
    have himg : ∀ i : Fin k, Subtype.val '' {v : V(H) | c v = i} = X i := fun i ↦ by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, hc_iff]
      exact ⟨fun ⟨_, _, hxi, rfl⟩ ↦ hxi, fun hxi ↦ ⟨x, hXsub i hxi, hxi, rfl⟩⟩
    refine ⟨c, fun e he ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨u₀, hu₀e, _⟩ := Set.not_subset.mp (hnotsub e he ⟨0, hk⟩)
      let u : V(H) := ⟨u₀, H.mem_vertexSet_of_mem_edgeSet he hu₀e⟩
      obtain ⟨v₀, hv₀e, hv₀n⟩ := Set.not_subset.mp (hnotsub e he (c u))
      let v : V(H) := ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he hv₀e⟩
      exact ⟨u, hu₀e, v, hv₀e, fun hEq ↦ hv₀n ((hc_iff v (c u)).mp hEq.symm)⟩
    · rw [encard_fiber_le_add_one_iff_ncard, ← Subtype.val_injective.injOn.ncard_image,
        ← Subtype.val_injective.injOn.ncard_image, himg i, himg j]
      have := (abs_le.mp (hcard i j)).2
      omega

@[simp]
theorem deleteVertices_deleteVertices (H : Hypergraph V) (S₁ S₂ : Set V) :
    (H.deleteVertices S₁).deleteVertices S₂ = H.deleteVertices (S₁ ∪ S₂) := by
  ext x
  · simp [Set.sdiff_sdiff]
  · simp [and_assoc]

private lemma exists_delete_singleton_equitablyColorable {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hk : 1 ≤ k) (heq : H.EquitablyColorable k) (hpos : 1 ≤ V(H).ncard) :
    ∃ w ∈ V(H), (H.deleteVertices {w}).EquitablyColorable k := by
  have : Finite V(H) := hV.to_subtype
  obtain ⟨c, hprop, hbal⟩ := heq
  let f : Fin k → ℕ := fun i ↦ {v : V(H) | c v = i}.ncard
  have hbal_nat : ∀ a b : Fin k, f a ≤ f b + 1 :=
    fun a b ↦ (encard_fiber_le_add_one_iff_ncard c a b).mp (hbal a b)
  obtain ⟨i_max, _, himax⟩ :=
    Finset.exists_max_image Finset.univ f ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos hV).mp hpos
  have hx₀_pos : 1 ≤ f (c ⟨x₀, hx₀⟩) := (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨x₀, hx₀⟩, rfl⟩
  have hf_pos : 1 ≤ f i_max := hx₀_pos.trans (himax (c ⟨x₀, hx₀⟩) (Finset.mem_univ _))
  obtain ⟨w, hw_col⟩ := (Set.ncard_pos (Set.toFinite {v : V(H) | c v = i_max})).mp hf_pos
  have hw_col' : c w = i_max := hw_col
  let H' := H.deleteVertices {w.val}
  have : Finite V(H') := hV.sdiff.to_subtype
  let c' : V(H') → Fin k := fun v ↦ c ⟨v.val, v.property.1⟩
  have hf' : ∀ j : Fin k, {v : V(H') | c' v = j}.ncard =
      if j = i_max then f i_max - 1 else f j := fun j ↦ by
    rw [← Subtype.val_injective.injOn.ncard_image]
    by_cases hj : j = i_max
    · subst hj
      have himg : Subtype.val '' {v : V(H') | c' v = j} =
          (Subtype.val '' {v : V(H) | c v = j}) \ {w.val} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_sdiff,
          Set.mem_singleton_iff, H', deleteVertices_vertexSet, c']
        exact ⟨fun ⟨_, ⟨hyV, hyw⟩, hyc, rfl⟩ ↦ ⟨⟨y, hyV, hyc, rfl⟩, hyw⟩,
          fun ⟨⟨_, hyV, hyc, rfl⟩, hyw⟩ ↦ ⟨y, ⟨hyV, hyw⟩, hyc, rfl⟩⟩
      have hw_mem : w.val ∈ Subtype.val '' {v : V(H) | c v = j} := ⟨w, hw_col', rfl⟩
      simp only [↓reduceIte]
      rw [himg, Set.ncard_sdiff_singleton_of_mem hw_mem, Subtype.val_injective.injOn.ncard_image]
    · have himg : Subtype.val '' {v : V(H') | c' v = j} =
          Subtype.val '' {v : V(H) | c v = j} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, H',
          deleteVertices_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff, c']
        exact ⟨fun ⟨_, ⟨hyV, _⟩, hyc, rfl⟩ ↦ ⟨y, hyV, hyc, rfl⟩,
          fun ⟨_, hyV, hyc, rfl⟩ ↦ ⟨y, ⟨hyV, fun h ↦ hj (hyc.symm.trans (h ▸ hw_col'))⟩, hyc, rfl⟩⟩
      simp only [hj, ↓reduceIte]
      rw [himg, Subtype.val_injective.injOn.ncard_image]
  refine ⟨w.val, w.property, c', fun e he ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨u, hue, v, hve, hne⟩ := hprop e (mem_deleteVertices_edgeSet_iff.mp he).1
    exact ⟨⟨u.val, H'.mem_vertexSet_of_mem_edgeSet he hue⟩, hue,
      ⟨v.val, H'.mem_vertexSet_of_mem_edgeSet he hve⟩, hve, hne⟩
  · rw [encard_fiber_le_add_one_iff_ncard, hf' a, hf' b]
    have := himax a (Finset.mem_univ _)
    have := hbal_nat a b
    have := hbal_nat i_max b
    split_ifs <;> omega

/-- **Equitable vertex trimming lemma.** If `V(H)` is finite, `1 ≤ k`, `H` is equitably
`k`-colorable, and `m ≤ V(H).ncard`, then there exists `S ⊆ V(H)` of cardinality
`V(H).ncard - m` such that `(V(H) \ S).ncard = m` and `H.deleteVertices S` remains equitably
`k`-colorable. -/
theorem EquitablyColorable.exists_deleteVertices_ncard_eq {H : Hypergraph V} {k m : ℕ}
    (hV : V(H).Finite) (hk : 1 ≤ k) (heq : H.EquitablyColorable k) (hm : m ≤ V(H).ncard) :
    ∃ S ⊆ V(H), S.ncard = V(H).ncard - m ∧ (V(H) \ S).ncard = m ∧
      (H.deleteVertices S).EquitablyColorable k := by
  suffices h_ind : ∀ (d : ℕ) (K : Hypergraph V), V(K).Finite → K.EquitablyColorable k →
      m + d = V(K).ncard →
      ∃ S ⊆ V(K), S.ncard = d ∧ (V(K) \ S).ncard = m ∧ (K.deleteVertices S).EquitablyColorable k by
    exact h_ind (V(H).ncard - m) H hV heq (Nat.add_sub_of_le hm)
  intro d
  induction d with
  | zero =>
    intro K _ heqK hd
    exact ⟨∅, Set.empty_subset _, Set.ncard_empty V, by simpa using hd.symm, by simpa using heqK⟩
  | succ d ih =>
    intro K hVK heqK hd
    obtain ⟨w, hwK, heq'⟩ := exists_delete_singleton_equitablyColorable hVK hk heqK (by omega)
    have hcard' : m + d = V(K.deleteVertices {w}).ncard := by
      rw [deleteVertices_vertexSet, Set.ncard_sdiff_singleton_of_mem hwK]; omega
    obtain ⟨S', hS'sub, hS'card, hrem, heq''⟩ := ih (K.deleteVertices {w}) hVK.sdiff heq' hcard'
    have hw_notMem : w ∉ S' := fun hwS' ↦ (hS'sub hwS').2 rfl
    refine ⟨{w} ∪ S', Set.union_subset (Set.singleton_subset_iff.mpr hwK)
      (hS'sub.trans Set.sdiff_subset), ?_, by rwa [← Set.sdiff_sdiff],
      by rwa [← deleteVertices_deleteVertices]⟩
    rw [Set.singleton_union, Set.ncard_insert_of_notMem hw_notMem (hVK.sdiff.subset hS'sub),
      hS'card]

end EquitableColoring

end Hypergraph

namespace SimpleGraph

section ToHypergraphEquitable

variable {V : Type*}

private lemma encard_fiber_comp_equiv {A B α : Type*} (e : A ≃ B) (f : B → α) (a : α) :
    {x : A | f (e x) = a}.encard = {y : B | f y = a}.encard := by
  rw [← e.injective.encard_image]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨e.symm y, by rwa [e.apply_symm_apply], e.apply_symm_apply y⟩⟩

@[simp]
theorem equitablyColorable_induce_toHypergraph_iff (G : SimpleGraph V) (X : Set V) (k : ℕ) :
    ((G.toHypergraph).induce X).EquitablyColorable k ↔ (G.induce X).EquitablyColorable k := by
  let eqv := induceToHypergraphVertexEquiv G X
  constructor
  · rintro ⟨c, hc, hbal⟩
    let col := toInduceColoring c hc
    have hfib : ∀ a : Fin k, {x : ↥X | col x = a}.encard =
        {v : V((G.toHypergraph).induce X) | c v = a}.encard :=
      fun a ↦ encard_fiber_comp_equiv eqv.symm c a
    exact ⟨col, fun i j ↦ by rw [hfib i, hfib j]; exact hbal i j⟩
  · rintro ⟨col, hbal⟩
    exact ⟨fun v ↦ col (eqv v), fromInduceColoring_valid col, fun i j ↦ by
      rw [encard_fiber_comp_equiv eqv col i, encard_fiber_comp_equiv eqv col j]; exact hbal i j⟩

@[simp]
theorem equitablyColorable_deleteVertices_toHypergraph_iff (G : SimpleGraph V) (S : Set V)
    (k : ℕ) :
    ((G.toHypergraph).deleteVertices S).EquitablyColorable k ↔
      (G.induce Sᶜ).EquitablyColorable k := by
  rw [Hypergraph.deleteVertices_def, equitablyColorable_induce_toHypergraph_iff]

/-- `G.toHypergraph` is equitably `k`-colorable if and only if `G` is equitably `k`-colorable,
for all `k : ℕ`. -/
@[simp]
theorem equitablyColorable_toHypergraph_iff (G : SimpleGraph V) (k : ℕ) :
    (G.toHypergraph).EquitablyColorable k ↔ G.EquitablyColorable k := by
  have hind : (G.toHypergraph).induce Set.univ = G.toHypergraph := by ext <;> simp
  rw [← hind, equitablyColorable_induce_toHypergraph_iff]
  exact (induceUnivGraphIso G).equitablyColorable_iff

end ToHypergraphEquitable

end SimpleGraph

namespace Hypergraph

/-! ### 3. Colorability Defects, Equitable Defects, and Complete Uniform Evaluation -/

section ColorabilityDefects

variable {V : Type*}

/-- The *`r`-colorability defect* `cd^r(H)` of a hypergraph `H`: the minimum natural cardinality of
a vertex subset `S ⊆ V(H)` such that `H.deleteVertices S` is `r`-colorable. -/
noncomputable def colorabilityDefect (H : Hypergraph V) (r : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).Colorable r}

lemma colorabilityDefect_def (H : Hypergraph V) (r : ℕ) :
    H.colorabilityDefect r =
      sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).Colorable r} := rfl

/-- The *equitable `r`-colorability defect* `ecd^r(H)` of a hypergraph `H`: the minimum natural
cardinality of a vertex subset `S ⊆ V(H)` such that `H.deleteVertices S` is equitably
`r`-colorable. -/
noncomputable def equitableColorabilityDefect (H : Hypergraph V) (r : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).EquitablyColorable r}

lemma equitableColorabilityDefect_def (H : Hypergraph V) (r : ℕ) :
    H.equitableColorabilityDefect r =
      sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).EquitablyColorable r} := rfl

/-- Deleting the entire vertex set `V(H)` of a hypergraph with nonempty hyperedges yields `⊥`. -/
theorem deleteVertices_self_eq_bot {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.deleteVertices V(H) = ⊥ := by
  ext x
  · simp
  · simp only [mem_deleteVertices_edgeSet_iff, bot_edgeSet, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun he hdisj ↦ let ⟨v, hve⟩ := hne x he
      Set.disjoint_left.mp hdisj hve (H.mem_vertexSet_of_mem_edgeSet he hve)

/-- Deleting `R` from `H.induce X` equals `H.induce (X \ R)`. -/
theorem induce_deleteVertices (H : Hypergraph V) (X R : Set V) :
    (H.induce X).deleteVertices R = H.induce (X \ R) := by
  ext x
  · simp only [deleteVertices_vertexSet, induce_vertexSet, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  · simp only [mem_deleteVertices_edgeSet_iff, mem_induce_edgeSet_iff, Set.subset_sdiff, and_assoc]

/-- Deleting `V(H) \ U` coincides with the induced subhypergraph `H.induce U`. -/
theorem deleteVertices_sdiff_eq_induce (H : Hypergraph V) (U : Set V) :
    H.deleteVertices (V(H) \ U) = H.induce U := by
  ext x
  · simp only [deleteVertices_vertexSet, induce_vertexSet, Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨hxV, hxn⟩ ↦ ⟨hxV, Classical.byContradiction fun hxU ↦ hxn ⟨hxV, hxU⟩⟩,
      fun ⟨hxV, hxU⟩ ↦ ⟨hxV, fun ⟨_, hxnU⟩ ↦ hxnU hxU⟩⟩
  · simp only [mem_deleteVertices_edgeSet_iff, mem_induce_edgeSet_iff, Set.disjoint_left,
      Set.mem_sdiff]
    refine and_congr_right fun he ↦ ⟨fun hdisj v hve ↦ ?_, fun hsub v hve ⟨_, hvn⟩ ↦ hvn (hsub hve)⟩
    exact Classical.byContradiction fun hvU ↦
      hdisj hve ⟨H.mem_vertexSet_of_mem_edgeSet he hve, hvU⟩

/-- Attainment of `Hypergraph.colorabilityDefect` when `H` has nonempty hyperedges. -/
theorem exists_subset_ncard_eq_colorabilityDefect {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (r : ℕ) : ∃ S ⊆ V(H), S.ncard = H.colorabilityDefect r ∧ (H.deleteVertices S).Colorable r :=
  Nat.sInf_mem (s := {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).Colorable r})
    ⟨V(H).ncard, V(H), Set.Subset.rfl, rfl, (deleteVertices_self_eq_bot hne).symm ▸ bot_colorable r⟩

/-- Attainment of `Hypergraph.equitableColorabilityDefect` when `H` has nonempty hyperedges. -/
theorem exists_subset_ncard_eq_equitableColorabilityDefect {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (r : ℕ) :
    ∃ S ⊆ V(H), S.ncard = H.equitableColorabilityDefect r ∧
      (H.deleteVertices S).EquitablyColorable r :=
  Nat.sInf_mem
    (s := {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ (H.deleteVertices S).EquitablyColorable r})
    ⟨V(H).ncard, V(H), Set.Subset.rfl, rfl,
      (deleteVertices_self_eq_bot hne).symm ▸ bot_equitablyColorable r⟩

/-- Upper bound on `H.colorabilityDefect r` from any `r`-coloring witness `S ⊆ V(H)`. -/
theorem colorabilityDefect_le_ncard_of_colorable {H : Hypergraph V} {S : Set V} {r : ℕ}
    (hS : S ⊆ V(H)) (hc : (H.deleteVertices S).Colorable r) : H.colorabilityDefect r ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl, hc⟩

/-- Upper bound on `H.equitableColorabilityDefect r` from any equitable witness `S ⊆ V(H)`. -/
theorem equitableColorabilityDefect_le_ncard_of_equitablyColorable {H : Hypergraph V} {S : Set V}
    {r : ℕ} (hS : S ⊆ V(H)) (hc : (H.deleteVertices S).EquitablyColorable r) :
    H.equitableColorabilityDefect r ≤ S.ncard := Nat.sInf_le ⟨S, hS, rfl, hc⟩

/-- If `H` has nonempty hyperedges, `H.colorabilityDefect r ≤ H.order`. -/
theorem colorabilityDefect_le_order {H : Hypergraph V} (hne : H.HasNonemptyEdges) (r : ℕ) :
    H.colorabilityDefect r ≤ H.order :=
  colorabilityDefect_le_ncard_of_colorable Set.Subset.rfl
    ((deleteVertices_self_eq_bot hne).symm ▸ bot_colorable r)

/-- If `H` has nonempty hyperedges, `H.equitableColorabilityDefect r ≤ H.order`. -/
theorem equitableColorabilityDefect_le_order {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (r : ℕ) : H.equitableColorabilityDefect r ≤ H.order :=
  equitableColorabilityDefect_le_ncard_of_equitablyColorable Set.Subset.rfl
    ((deleteVertices_self_eq_bot hne).symm ▸ bot_equitablyColorable r)

/-- For any hypergraph with nonempty hyperedges, `cd^r(H) ≤ ecd^r(H)`. -/
theorem colorabilityDefect_le_equitableColorabilityDefect {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (r : ℕ) :
    H.colorabilityDefect r ≤ H.equitableColorabilityDefect r := by
  obtain ⟨S, hS, hcard, heq⟩ := exists_subset_ncard_eq_equitableColorabilityDefect hne r
  exact hcard ▸ colorabilityDefect_le_ncard_of_colorable hS heq.colorable

/-- Every `r`-colorable hypergraph has `r`-colorability defect `0`. -/
theorem Colorable.colorabilityDefect_eq_zero {H : Hypergraph V} {r : ℕ} (hc : H.Colorable r) :
    H.colorabilityDefect r = 0 :=
  Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    colorabilityDefect_le_ncard_of_colorable (Set.empty_subset _) (by simpa using hc))

/-- Every equitably `r`-colorable hypergraph has equitable `r`-colorability defect `0`. -/
theorem EquitablyColorable.equitableColorabilityDefect_eq_zero {H : Hypergraph V} {r : ℕ}
    (hc : H.EquitablyColorable r) : H.equitableColorabilityDefect r = 0 :=
  Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    equitableColorabilityDefect_le_ncard_of_equitablyColorable (Set.empty_subset _)
      (by simpa using hc))

/-- On finite `V(H)` with nonempty hyperedges, `H.colorabilityDefect r = 0 ↔ H.Colorable r`. -/
theorem colorabilityDefect_eq_zero_iff {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.colorabilityDefect r = 0 ↔ H.Colorable r := by
  refine ⟨fun h0 ↦ ?_, Colorable.colorabilityDefect_eq_zero⟩
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_colorabilityDefect hne r
  simpa [(Set.ncard_eq_zero (hV.subset hS)).mp (hcard.trans h0)] using hc

/-- On finite `V(H)` with nonempty hyperedges,
`H.equitableColorabilityDefect r = 0 ↔ H.EquitablyColorable r`. -/
theorem equitableColorabilityDefect_eq_zero_iff {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.equitableColorabilityDefect r = 0 ↔ H.EquitablyColorable r := by
  refine ⟨fun h0 ↦ ?_, EquitablyColorable.equitableColorabilityDefect_eq_zero⟩
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_equitableColorabilityDefect hne r
  simpa [(Set.ncard_eq_zero (hV.subset hS)).mp (hcard.trans h0)] using hc

/-- On finite `V(H)` with nonempty hyperedges, `0 < H.colorabilityDefect r ↔ ¬ H.Colorable r`. -/
theorem pos_colorabilityDefect_iff_not_colorable {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : 0 < H.colorabilityDefect r ↔ ¬ H.Colorable r :=
  Nat.pos_iff_ne_zero.trans (not_iff_not.mpr (colorabilityDefect_eq_zero_iff hV hne))

/-- On finite `V(H)` with nonempty hyperedges,
`0 < H.equitableColorabilityDefect r ↔ ¬ H.EquitablyColorable r`. -/
theorem pos_equitableColorabilityDefect_iff_not_equitablyColorable {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    0 < H.equitableColorabilityDefect r ↔ ¬ H.EquitablyColorable r :=
  Nat.pos_iff_ne_zero.trans (not_iff_not.mpr (equitableColorabilityDefect_eq_zero_iff hV hne))

/-- Antitonicity of `Hypergraph.colorabilityDefect` in the palette size `r`. -/
theorem colorabilityDefect_anti_right {H : Hypergraph V} {r₁ r₂ : ℕ} (hne : H.HasNonemptyEdges)
    (hr : r₁ ≤ r₂) : H.colorabilityDefect r₂ ≤ H.colorabilityDefect r₁ := by
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_colorabilityDefect hne r₁
  exact hcard ▸ colorabilityDefect_le_ncard_of_colorable hS (hc.mono hr)

/-- Subhypergraph monotonicity of `Hypergraph.colorabilityDefect`. -/
theorem IsSubhypergraph.colorabilityDefect_le {H₁ H₂ : Hypergraph V} {r : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (hV₂ : V(H₂).Finite) (hne₂ : H₂.HasNonemptyEdges) :
    H₁.colorabilityDefect r ≤ H₂.colorabilityDefect r := by
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_colorabilityDefect hne₂ r
  have hsub_del : (H₁.deleteVertices S).IsSubhypergraph (H₂.deleteVertices S) :=
    ⟨Set.sdiff_subset_sdiff hsub.1 Set.Subset.rfl, fun e he ↦ by
      rw [mem_deleteVertices_edgeSet_iff] at he ⊢; exact ⟨hsub.2 he.1, he.2⟩⟩
  have hc₁ : (H₁.deleteVertices (S ∩ V(H₁))).Colorable r := by
    rw [deleteVertices_inter_vertexSet]; exact hsub_del.colorable hc
  exact (colorabilityDefect_le_ncard_of_colorable Set.inter_subset_right hc₁).trans
    ((Set.ncard_le_ncard Set.inter_subset_left (hV₂.subset hS)).trans_eq hcard)

/-- The *complete `r`-uniform hypergraph* on `V`, with vertex set `Set.univ` and hyperedges all
finite `r`-element subsets of `V`. -/
def completeUniform (V : Type*) (r : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | e.Finite ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma completeUniform_def (V : Type*) (r : ℕ) :
    completeUniform V r = ⟨Set.univ, {e : Set V | e.Finite ∧ e.ncard = r},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem completeUniform_vertexSet (V : Type*) (r : ℕ) :
    V(completeUniform V r) = Set.univ := rfl

theorem completeUniform_edgeSet (V : Type*) (r : ℕ) :
    E(completeUniform V r) = {e : Set V | e.Finite ∧ e.ncard = r} := rfl

@[simp, grind =] theorem mem_completeUniform_edgeSet_iff {e : Set V} {r : ℕ} :
    e ∈ E(completeUniform V r) ↔ e.Finite ∧ e.ncard = r := Iff.rfl

/-- `completeUniform V r` is `r`-uniform. -/
theorem isUniform_completeUniform (V : Type*) (r : ℕ) : (completeUniform V r).IsUniform r :=
  fun _ he ↦ he

/-- For `1 ≤ r`, `completeUniform V r` has nonempty hyperedges. -/
theorem hasNonemptyEdges_completeUniform (V : Type*) {r : ℕ} (hr : 1 ≤ r) :
    (completeUniform V r).HasNonemptyEdges := (isUniform_completeUniform V r).hasNonemptyEdges hr

private lemma le_colorabilityDefect_completeUniform [Fintype V] {r s : ℕ} (hr : 1 ≤ r) :
    Fintype.card V - s * (r - 1) ≤ (completeUniform V r).colorabilityDefect s := by
  obtain ⟨S, _, hScard, c, hprop⟩ :=
    exists_subset_ncard_eq_colorabilityDefect (hasNonemptyEdges_completeUniform V hr) s
  let H' := (completeUniform V r).deleteVertices S
  let _ : Fintype V(H') := (Set.toFinite V(H')).fintype
  have hfib_le : ∀ i : Fin s, #{v : V(H') | c v = i} ≤ r - 1 := fun i ↦ by
    by_contra hgt
    have hge : r ≤ #{v : V(H') | c v = i} := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    let e : Set V := Subtype.val '' (A : Set V(H'))
    have he : e ∈ E(H') := mem_deleteVertices_edgeSet_iff.mpr
      ⟨⟨A.finite_toSet.image Subtype.val,
        by rw [Subtype.val_injective.injOn.ncard_image, Set.ncard_coe_finset, hAcard]⟩,
       Set.disjoint_left.mpr fun _ ⟨v, _, hv⟩ hvS ↦ v.property.2 (hv ▸ hvS)⟩
    obtain ⟨u, ⟨u', hu'A, hu'eq⟩, v, ⟨v', hv'A, hv'eq⟩, hne⟩ := hprop e he
    have hcu : c u = i := (Finset.mem_filter.mp (hAsub hu'A)).2 ▸
      congrArg c (Subtype.ext hu'eq.symm)
    have hcv : c v = i := (Finset.mem_filter.mp (hAsub hv'A)).2 ▸
      congrArg c (Subtype.ext hv'eq.symm)
    exact hne (hcu.trans hcv.symm)
  have hV'card : V(H').ncard ≤ s * (r - 1) := by
    rw [← fintype_card_vertexSet_eq_ncard (Set.toFinite V(H')), ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun i _ ↦ hfib_le i).trans_eq (by simp)
  have hsum : S.ncard + V(H').ncard = Fintype.card V := by
    have heq_compl : V(H') = Sᶜ := by ext x; simp [H']
    rw [heq_compl, Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card]
  omega

private lemma equitableColorabilityDefect_completeUniform_le [Fintype V] {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (completeUniform V r).equitableColorabilityDefect s ≤ Fintype.card V - s * (r - 1) := by
  let m := min (Fintype.card V) (s * (r - 1))
  have huniv_card : V(trivialOn (Set.univ : Set V)).ncard = Fintype.card V := by
    simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  have heq_univ := trivialOn_equitablyColorable (Set.toFinite (Set.univ : Set V)) hs
  obtain ⟨S, _, hScard, hrem, c, _, hbal⟩ := heq_univ.exists_deleteVertices_ncard_eq
    (Set.toFinite _) hs (huniv_card ▸ Nat.min_le_left _ _ : m ≤ _)
  let H' := (completeUniform V r).deleteVertices S
  let T' := (trivialOn (Set.univ : Set V)).deleteVertices S
  have hVT_fin : V(T').Finite := Set.toFinite _
  have hVT_card : V(T').ncard = m := hrem
  have hfib_lt : ∀ i : Fin s, {v : V(T') | c v = i}.ncard < r := fun i ↦ by
    have hm_le : m ≤ s * (r - 1) := Nat.min_le_right _ _
    rcases hm_le.eq_or_lt with hmeq | hmlt
    · have hdvd : s ∣ V(T').ncard := by rw [hVT_card, hmeq]; exact dvd_mul_right s (r - 1)
      rw [ncard_fiber_eq_div_of_equitable_of_dvd hVT_fin hbal hdvd i, hVT_card, hmeq,
        Nat.mul_div_right _ hs]
      omega
    · have hle := ncard_fiber_le_div_add_one_of_equitable hVT_fin hbal i
      rw [hVT_card] at hle
      have hdiv : m / s < r - 1 := Nat.div_lt_of_lt_mul (mul_comm s (r - 1) ▸ hmlt)
      omega
  have heqH' : H'.EquitablyColorable s := by
    refine ⟨c, fun e he ↦ ?_, hbal⟩
    obtain ⟨⟨hefin, hecard⟩, _⟩ := mem_deleteVertices_edgeSet_iff.mp he
    obtain ⟨u₀, hu₀e⟩ := (Set.ncard_pos hefin).mp (by omega)
    let u : V(H') := ⟨u₀, H'.mem_vertexSet_of_mem_edgeSet he hu₀e⟩
    have hnot_sub : ¬ e ⊆ Subtype.val '' {v : V(T') | c v = c u} := fun hsub ↦ by
      have hle_c := Set.ncard_le_ncard hsub ((Set.toFinite _).image Subtype.val)
      rw [hecard, Subtype.val_injective.injOn.ncard_image] at hle_c
      exact (hfib_lt (c u)).not_ge hle_c
    obtain ⟨v₀, hv₀e, hv₀n⟩ := Set.not_subset.mp hnot_sub
    exact ⟨u, hu₀e, ⟨v₀, H'.mem_vertexSet_of_mem_edgeSet he hv₀e⟩, hv₀e,
      fun hEq ↦ hv₀n ⟨_, hEq.symm, rfl⟩⟩
  have hle_def := equitableColorabilityDefect_le_ncard_of_equitablyColorable
    (H := completeUniform V r) (Set.subset_univ S) heqH'
  rw [hScard, huniv_card] at hle_def
  exact hle_def.trans_eq (by simp [m]; omega)

/-- **Exact `s`-colorability defect of `completeUniform V r`.** For finite `V`, `1 ≤ r`, and
`1 ≤ s`, `(completeUniform V r).colorabilityDefect s = Fintype.card V - s * (r - 1)`. -/
theorem colorabilityDefect_completeUniform [Fintype V] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (completeUniform V r).colorabilityDefect s = Fintype.card V - s * (r - 1) :=
  le_antisymm ((colorabilityDefect_le_equitableColorabilityDefect
    (hasNonemptyEdges_completeUniform V hr) s).trans
      (equitableColorabilityDefect_completeUniform_le hr hs))
    (le_colorabilityDefect_completeUniform hr)

/-- **Exact equitable `s`-colorability defect of `completeUniform V r`.** For finite `V`, `1 ≤ r`,
and `1 ≤ s`,
`(completeUniform V r).equitableColorabilityDefect s = Fintype.card V - s * (r - 1)`. -/
theorem equitableColorabilityDefect_completeUniform [Fintype V] {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    (completeUniform V r).equitableColorabilityDefect s = Fintype.card V - s * (r - 1) :=
  le_antisymm (equitableColorabilityDefect_completeUniform_le hr hs)
    ((le_colorabilityDefect_completeUniform hr).trans
      (colorabilityDefect_le_equitableColorabilityDefect
        (hasNonemptyEdges_completeUniform V hr) s))

/-- When `Fintype.card V ≤ s * (r - 1)`, `completeUniform V r` has `s`-colorability defect `0`. -/
theorem colorabilityDefect_completeUniform_eq_zero [Fintype V] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hle : Fintype.card V ≤ s * (r - 1)) :
    (completeUniform V r).colorabilityDefect s = 0 := by
  rw [colorabilityDefect_completeUniform hr hs, Nat.sub_eq_zero_of_le hle]

/-- When `Fintype.card V ≤ s * (r - 1)`, `completeUniform V r` has equitable `s`-colorability
defect `0`. -/
theorem equitableColorabilityDefect_completeUniform_eq_zero [Fintype V] {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hle : Fintype.card V ≤ s * (r - 1)) :
    (completeUniform V r).equitableColorabilityDefect s = 0 := by
  rw [equitableColorabilityDefect_completeUniform hr hs, Nat.sub_eq_zero_of_le hle]

end ColorabilityDefects

/-! ### 4. General `r`-Uniform Kneser Hypergraphs `KG^r(H)` -/

section KneserHypergraph

variable {V : Type*}

/-- The *general `r`-uniform Kneser hypergraph* `KG^r(H)` of `H`, with vertex set `E(H)` and
hyperedges all `r`-element pairwise disjoint subfamilies `F ⊆ E(H)`. -/
def kneserHypergraph (H : Hypergraph V) (r : ℕ) : Hypergraph (Set V) where
  vertexSet := E(H)
  edgeSet := {F : Set (Set V) | F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧ F.Pairwise Disjoint}
  subset_vertexSet_of_mem_edgeSet' _ hF := hF.1

lemma kneserHypergraph_def (H : Hypergraph V) (r : ℕ) :
    H.kneserHypergraph r = ⟨E(H),
      {F : Set (Set V) | F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧ F.Pairwise Disjoint},
      fun _ hF ↦ hF.1⟩ := rfl

@[simp] theorem kneserHypergraph_vertexSet (H : Hypergraph V) (r : ℕ) :
    V(H.kneserHypergraph r) = E(H) := rfl

theorem kneserHypergraph_edgeSet (H : Hypergraph V) (r : ℕ) :
    E(H.kneserHypergraph r) =
      {F : Set (Set V) | F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧ F.Pairwise Disjoint} := rfl

@[simp, grind =] theorem mem_kneserHypergraph_edgeSet_iff {H : Hypergraph V} {r : ℕ}
    {F : Set (Set V)} :
    F ∈ E(H.kneserHypergraph r) ↔ F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧ F.Pairwise Disjoint :=
  Iff.rfl

/-- Every general Kneser hypergraph `H.kneserHypergraph r` is `r`-uniform. -/
theorem isUniform_kneserHypergraph (H : Hypergraph V) (r : ℕ) :
    (H.kneserHypergraph r).IsUniform r :=
  fun _ hF ↦ ⟨hF.2.1, hF.2.2.1⟩

/-- For `1 ≤ r`, `H.kneserHypergraph r` has nonempty hyperedges. -/
theorem hasNonemptyEdges_kneserHypergraph (H : Hypergraph V) {r : ℕ} (hr : 1 ≤ r) :
    (H.kneserHypergraph r).HasNonemptyEdges :=
  (H.isUniform_kneserHypergraph r).hasNonemptyEdges hr

/-- For `1 ≤ r`, `(H.kneserHypergraph r).chromaticNumber = 0` if and only if `E(H) = ∅`. -/
theorem chromaticNumber_kneserHypergraph_eq_zero_iff {H : Hypergraph V} {r : ℕ} (hr : 1 ≤ r) :
    (H.kneserHypergraph r).chromaticNumber = 0 ↔ E(H) = ∅ :=
  (H.hasNonemptyEdges_kneserHypergraph hr).chromaticNumber_eq_zero_iff

/-- `(H.kneserHypergraph r).chromaticNumber = 1` if and only if `E(H)` is nonempty and `H`
contains no `r`-element family of pairwise disjoint hyperedges. -/
theorem chromaticNumber_kneserHypergraph_eq_one_iff {H : Hypergraph V} {r : ℕ} :
    (H.kneserHypergraph r).chromaticNumber = 1 ↔
      E(H).Nonempty ∧ ∀ F ⊆ E(H), F.Finite → F.ncard = r → ¬ F.Pairwise Disjoint := by
  rw [chromaticNumber_eq_one_iff, kneserHypergraph_vertexSet, Set.eq_empty_iff_forall_notMem]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_kneserHypergraph_edgeSet_iff]
  exact ⟨fun h F hF hfin hcard hdisj ↦ h F ⟨hF, hfin, hcard, hdisj⟩,
    fun h F ⟨hF, hfin, hcard, hdisj⟩ ↦ h F hF hfin hcard hdisj⟩

/-- For `2 ≤ r` and finite `E(H)`, `H.kneserHypergraph r` is colorable with `E(H).ncard` colors. -/
theorem colorable_kneserHypergraph_ncard_edgeSet {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) : (H.kneserHypergraph r).Colorable E(H).ncard :=
  colorable_ncard_vertexSet_of_forall_two_le_ncard hE fun _ hF ↦ hF.2.2.1 ▸ hr

/-- For `2 ≤ r` and finite `E(H)`, `(H.kneserHypergraph r).chromaticNumber ≠ ⊤`. -/
theorem chromaticNumber_kneserHypergraph_ne_top {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) : (H.kneserHypergraph r).chromaticNumber ≠ ⊤ :=
  (colorable_kneserHypergraph_ncard_edgeSet hr hE).chromaticNumber_ne_top

/-- For `2 ≤ r` and finite `E(H)`, `↑((H.kneserHypergraph r).chromaticNum)` equals
`(H.kneserHypergraph r).chromaticNumber`. -/
theorem cast_chromaticNum_kneserHypergraph {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) :
    ((H.kneserHypergraph r).chromaticNum : ℕ∞) = (H.kneserHypergraph r).chromaticNumber :=
  (colorable_kneserHypergraph_ncard_edgeSet hr hE).cast_chromaticNum_eq

/-- For `2 ≤ r` and finite `E(H)`, `H.kneserHypergraph r` is properly colorable with
`(H.kneserHypergraph r).chromaticNum` colors. -/
theorem colorable_kneserHypergraph_chromaticNum {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) :
    (H.kneserHypergraph r).Colorable (H.kneserHypergraph r).chromaticNum :=
  (colorable_kneserHypergraph_ncard_edgeSet hr hE).colorable_chromaticNum

/-- Natural-number chromatic zero characterization for `H.kneserHypergraph r`. -/
theorem chromaticNum_kneserHypergraph_eq_zero_iff {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) : (H.kneserHypergraph r).chromaticNum = 0 ↔ E(H) = ∅ := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), cast_chromaticNum_kneserHypergraph hr hE,
    chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)]

/-- Natural-number chromatic one characterization for `H.kneserHypergraph r`. -/
theorem chromaticNum_kneserHypergraph_eq_one_iff {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE : E(H).Finite) :
    (H.kneserHypergraph r).chromaticNum = 1 ↔
      E(H).Nonempty ∧ ∀ F ⊆ E(H), F.Finite → F.ncard = r → ¬ F.Pairwise Disjoint := by
  rw [← Nat.cast_eq_one (R := ℕ∞), cast_chromaticNum_kneserHypergraph hr hE,
    chromaticNumber_kneserHypergraph_eq_one_iff]

/-- Inclusion of hyperedge sets `E(H₁) ⊆ E(H₂)` induces a subhypergraph inclusion on general
Kneser hypergraphs. -/
theorem isSubhypergraph_kneserHypergraph_of_edgeSet_subset {H₁ H₂ : Hypergraph V} {r : ℕ}
    (hE : E(H₁) ⊆ E(H₂)) : (H₁.kneserHypergraph r).IsSubhypergraph (H₂.kneserHypergraph r) :=
  ⟨hE, fun _ hF ↦ ⟨hF.1.trans hE, hF.2⟩⟩

/-- Monotonicity of `(H.kneserHypergraph r).chromaticNumber` under hyperedge-set inclusion. -/
theorem chromaticNumber_kneserHypergraph_mono {H₁ H₂ : Hypergraph V} {r : ℕ}
    (hE : E(H₁) ⊆ E(H₂)) :
    (H₁.kneserHypergraph r).chromaticNumber ≤ (H₂.kneserHypergraph r).chromaticNumber :=
  (isSubhypergraph_kneserHypergraph_of_edgeSet_subset hE).chromaticNumber_le

/-- Monotonicity of `(H.kneserHypergraph r).chromaticNum` under hyperedge-set inclusion when
`2 ≤ r` and `E(H₂)` is finite. -/
theorem chromaticNum_kneserHypergraph_mono {H₁ H₂ : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hE₂ : E(H₂).Finite) (hE : E(H₁) ⊆ E(H₂)) :
    (H₁.kneserHypergraph r).chromaticNum ≤ (H₂.kneserHypergraph r).chromaticNum := by
  rw [← Nat.cast_le (α := ℕ∞), cast_chromaticNum_kneserHypergraph hr (hE₂.subset hE),
    cast_chromaticNum_kneserHypergraph hr hE₂]
  exact chromaticNumber_kneserHypergraph_mono hE

end KneserHypergraph

/-! ### 5. Alon–Frankl–Lovász Multiplicative Defect Composition -/

section MultiplicativeDefect

variable {V : Type*}

private def aflAuxHypergraph (H : Hypergraph V) (r₂ : ℕ) {t : ℕ} (c₀ : Set V → Fin t) :
    Hypergraph V where
  vertexSet := V(H)
  edgeSet := {B : Set V | B ⊆ V(H) ∧ B.Nonempty ∧ ∃ γ : Fin t, ∃ M : Set (Set V),
    M ⊆ E(H) ∧ M.Finite ∧ M.ncard = r₂ ∧ M.Pairwise Disjoint ∧
    (∀ e ∈ M, e ⊆ B) ∧ (∀ e ∈ M, c₀ e = γ)}
  subset_vertexSet_of_mem_edgeSet' _ hB := hB.1

private lemma hasNonemptyEdges_aflAuxHypergraph (H : Hypergraph V) (r₂ : ℕ) {t : ℕ}
    (c₀ : Set V → Fin t) : (aflAuxHypergraph H r₂ c₀).HasNonemptyEdges :=
  fun _ hB ↦ hB.2.1

private lemma colorable_kneser_aflAuxHypergraph {H : Hypergraph V} {r₁ r₂ t : ℕ}
    (hr₁ : 2 ≤ r₁) (hne : H.HasNonemptyEdges) {c₀ : Set V → Fin t}
    (hc₀ : ∀ M ⊆ E(H), M.Finite → M.ncard = r₁ * r₂ → M.Pairwise Disjoint →
      ∀ γ : Fin t, ¬ ∀ e ∈ M, c₀ e = γ) :
    ((aflAuxHypergraph H r₂ c₀).kneserHypergraph r₁).Colorable t := by
  let F := aflAuxHypergraph H r₂ c₀
  let colF : V(F.kneserHypergraph r₁) → Fin t := fun B ↦ B.property.2.2.choose
  refine ⟨colF, fun N hN ↦ ?_⟩
  obtain ⟨hNF, hNfin, hNcard, hNdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hN
  by_contra hmono; push Not at hmono
  obtain ⟨B₀, hB₀N⟩ := (Set.ncard_pos hNfin).mp (by omega)
  let γ₀ : Fin t := colF ⟨B₀, hNF hB₀N⟩
  have hcol_eq : ∀ b : ↥N, colF ⟨b.val, hNF b.property⟩ = γ₀ := fun b ↦
    hmono ⟨b.val, hNF b.property⟩ b.property ⟨B₀, hNF hB₀N⟩ hB₀N
  let mb : ↥N → Set (Set V) := fun b ↦ (hNF b.property).2.2.choose_spec.choose
  have hmb_spec : ∀ b : ↥N, mb b ⊆ E(H) ∧ (mb b).Finite ∧ (mb b).ncard = r₂ ∧
      (mb b).Pairwise Disjoint ∧ (∀ e ∈ mb b, e ⊆ b.val) ∧
      (∀ e ∈ mb b, c₀ e = colF ⟨b.val, hNF b.property⟩) :=
    fun b ↦ (hNF b.property).2.2.choose_spec.choose_spec
  let _ : Fintype ↥N := hNfin.fintype
  classical
  let M_fin : Finset (Set V) := Finset.univ.biUnion fun b : ↥N ↦ (hmb_spec b).2.1.toFinset
  let M_big : Set (Set V) := (M_fin : Set (Set V))
  have hmem_big : ∀ e : Set V, e ∈ M_big ↔ ∃ b : ↥N, e ∈ mb b := fun e ↦ by simp [M_big, M_fin]
  have hpw_mb : Pairwise fun b₁ b₂ : ↥N ↦
      Disjoint ((hmb_spec b₁).2.1.toFinset) ((hmb_spec b₂).2.1.toFinset) := by
    intro b₁ b₂ hbne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he₁' : e ∈ mb b₁ := ((hmb_spec b₁).2.1.mem_toFinset).mp he₁
    have he₂' : e ∈ mb b₂ := ((hmb_spec b₂).2.1.mem_toFinset).mp he₂
    have hdisj_e : Disjoint e e :=
        (hNdisj b₁.property b₂.property (fun h ↦ hbne (Subtype.ext h))).mono
      ((hmb_spec b₁).2.2.2.2.1 e he₁') ((hmb_spec b₂).2.2.2.2.1 e he₂')
    exact (hne e ((hmb_spec b₁).1 he₁')).ne_empty (disjoint_self.mp hdisj_e)
  have hM_card : M_big.ncard = r₁ * r₂ := by
    rw [Set.ncard_coe_finset, Finset.card_biUnion fun b₁ _ b₂ _ hbne ↦ hpw_mb hbne]
    have hcard_each : ∀ b : ↥N, ((hmb_spec b).2.1.toFinset).card = r₂ := fun b ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (hmb_spec b).2.1, (hmb_spec b).2.2.1]
    have hcardN : Fintype.card ↥N = r₁ := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hNcard]
    simp [hcard_each, hcardN]
  have hM_sub : M_big ⊆ E(H) := fun e he ↦ let ⟨b, heb⟩ := (hmem_big e).mp he; (hmb_spec b).1 heb
  have hM_disj : M_big.Pairwise Disjoint := by
    intro e₁ he₁ e₂ he₂ hene
    obtain ⟨b₁, heb₁⟩ := (hmem_big e₁).mp he₁
    obtain ⟨b₂, heb₂⟩ := (hmem_big e₂).mp he₂
    by_cases hb : b₁ = b₂
    · subst hb; exact (hmb_spec b₁).2.2.2.1 heb₁ heb₂ hene
    · exact (hNdisj b₁.property b₂.property (fun h ↦ hb (Subtype.ext h))).mono
        ((hmb_spec b₁).2.2.2.2.1 e₁ heb₁) ((hmb_spec b₂).2.2.2.2.1 e₂ heb₂)
  exact hc₀ M_big hM_sub M_fin.finite_toSet hM_card hM_disj γ₀ fun e he ↦
    let ⟨b, heb⟩ := (hmem_big e).mp he
    ((hmb_spec b).2.2.2.2.2 e heb).trans (hcol_eq b)

private lemma colorable_kneser_induce_of_not_subset {H : Hypergraph V} {r₂ t : ℕ}
    (hr₂ : 2 ≤ r₂) (hne : H.HasNonemptyEdges) {c₀ : Set V → Fin t} {Y : Set V}
    (hYV : Y ⊆ V(H)) (hnotB : ∀ B ∈ E(aflAuxHypergraph H r₂ c₀), ¬ B ⊆ Y) :
    ((H.induce Y).kneserHypergraph r₂).Colorable t := by
  refine ⟨fun e ↦ c₀ e.val, fun M hM ↦ ?_⟩
  obtain ⟨hME, hMfin, hMcard, hMdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hM
  by_contra hmono; push Not at hmono
  obtain ⟨e₀, he₀M⟩ := (Set.ncard_pos hMfin).mp (by omega)
  have he₀E : e₀ ∈ E(H.induce Y) := hME he₀M
  obtain ⟨x₀, hx₀e⟩ := hne e₀ he₀E.1
  have hY_mem : Y ∈ E(aflAuxHypergraph H r₂ c₀) :=
    ⟨hYV, ⟨x₀, he₀E.2 hx₀e⟩, c₀ e₀, M, fun _ he ↦ (hME he).1, hMfin, hMcard, hMdisj,
      fun _ he ↦ (hME he).2, fun e he ↦ hmono ⟨e, hME he⟩ he ⟨e₀, he₀E⟩ he₀M⟩
  exact hnotB Y hY_mem Set.Subset.rfl

private lemma fiber_bounds_of_ncard_eq_or_succ {K : Hypergraph V} {r₂ M : ℕ}
    (hVK : V(K).Finite) (hcard : V(K).ncard = M ∨ V(K).ncard = M + 1)
    {c : V(K) → Fin r₂}
    (heq : ∀ i j : Fin r₂, {v : V(K) | c v = i}.encard ≤ {v : V(K) | c v = j}.encard + 1)
    (b : Fin r₂) :
    M / r₂ ≤ {v : V(K) | c v = b}.ncard ∧ {v : V(K) | c v = b}.ncard ≤ M / r₂ + 1 := by
  have hr₂ : 0 < r₂ := b.pos
  rcases hcard with hM | hM1
  · exact ⟨hM ▸ ncard_div_le_ncard_fiber_of_equitable hVK heq b,
      hM ▸ ncard_fiber_le_div_add_one_of_equitable hVK heq b⟩
  · have hmod := Nat.div_add_mod M r₂
    have hlt := Nat.mod_lt M hr₂
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hrem_lt | hrem_eq
    · have hdiv_eq : (M + 1) / r₂ = M / r₂ := by
        have h1 : M + 1 = (M % r₂ + 1) + r₂ * (M / r₂) := by omega
        rw [h1, Nat.add_mul_div_left _ _ hr₂, Nat.div_eq_zero_iff.mpr (Or.inr hrem_lt), zero_add]
      exact ⟨by rw [← hdiv_eq, ← hM1]; exact ncard_div_le_ncard_fiber_of_equitable hVK heq b,
        by rw [← hdiv_eq, ← hM1]; exact ncard_fiber_le_div_add_one_of_equitable hVK heq b⟩
    · have hm1_eq : M + 1 = r₂ * (M / r₂ + 1) := by nlinarith
      have hdvd : r₂ ∣ V(K).ncard := by rw [hM1, hm1_eq]; exact dvd_mul_right r₂ _
      have hfib := ncard_fiber_eq_div_of_equitable_of_dvd hVK heq hdvd b
      rw [hM1, hm1_eq, Nat.mul_div_right _ hr₂] at hfib
      omega

private lemma equitablyColorable_induce_iUnion {H : Hypergraph V} {r₁ r₂ M : ℕ}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    {Z : Fin r₁ → Set V} (hZV : ∀ a : Fin r₁, Z a ⊆ V(H))
    (hZdisj : Pairwise (Disjoint on Z))
    (hZcard : ∀ a : Fin r₁, (Z a).ncard = M ∨ (Z a).ncard = M + 1)
    (hZeq : ∀ a : Fin r₁, (H.induce (Z a)).EquitablyColorable r₂) :
    (H.induce (⋃ a : Fin r₁, Z a)).EquitablyColorable (r₁ * r₂) := by
  choose col_a hprop_a hbal_a using hZeq
  let U : Set V := ⋃ a : Fin r₁, Z a
  choose idx hidx using fun v : V(H.induce U) ↦ Set.mem_iUnion.mp v.property.2
  have hidx_iff : ∀ (v : V(H.induce U)) (a : Fin r₁), idx v = a ↔ (v : V) ∈ Z a := fun v a ↦
    ⟨fun h ↦ h ▸ hidx v, fun hva ↦ Classical.byContradiction fun hne_a ↦
      Set.disjoint_left.mp (hZdisj hne_a) (hidx v) hva⟩
  let col : V(H.induce U) → Fin (r₁ * r₂) := fun v ↦
    finProdFinEquiv (idx v, col_a (idx v) ⟨v.val, v.property.1, hidx v⟩)
  have : Finite V(H.induce U) := (hV.subset Set.inter_subset_left).to_subtype
  have hcol_eq_iff : ∀ (v : V(H.induce U)) (a : Fin r₁) (b : Fin r₂),
      col v = finProdFinEquiv (a, b) ↔
        ∃ hvZa : v.val ∈ Z a, col_a a ⟨v.val, v.property.1, hvZa⟩ = b := fun v a b ↦ by
    rw [show col v = finProdFinEquiv (idx v, col_a (idx v) ⟨v.val, v.property.1, hidx v⟩) from rfl,
      finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨hvZa, hb⟩ ↦ ?_⟩
    · subst ha; exact ⟨hidx v, hb⟩
    · have ha : idx v = a := (hidx_iff v a).mpr hvZa
      subst ha; exact ⟨rfl, hb⟩
  have hfib_bounds : ∀ p : Fin (r₁ * r₂),
      M / r₂ ≤ {v : V(H.induce U) | col v = p}.ncard ∧
        {v : V(H.induce U) | col v = p}.ncard ≤ M / r₂ + 1 := fun p ↦ by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
    have himg : Subtype.val '' {v : V(H.induce U) | col v = finProdFinEquiv (a, b)} =
        Subtype.val '' {w : V(H.induce (Z a)) | col_a a w = b} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, hcol_eq_iff]
      exact ⟨fun ⟨_, ⟨hxV, _⟩, ⟨hxZa, hcb⟩, rfl⟩ ↦ ⟨x, ⟨hxV, hxZa⟩, hcb, rfl⟩,
        fun ⟨_, ⟨hxV, hxZa⟩, hcb, rfl⟩ ↦ ⟨x, ⟨hxV, Set.mem_iUnion.mpr ⟨a, hxZa⟩⟩, ⟨hxZa, hcb⟩, rfl⟩⟩
    have hcard_eq : {v : V(H.induce U) | col v = finProdFinEquiv (a, b)}.ncard =
        {w : V(H.induce (Z a)) | col_a a w = b}.ncard := by
      rw [← Subtype.val_injective.injOn.ncard_image, himg, Subtype.val_injective.injOn.ncard_image]
    have hVZa_card : V(H.induce (Z a)).ncard = M ∨ V(H.induce (Z a)).ncard = M + 1 := by
      rw [show V(H.induce (Z a)) = Z a from Set.inter_eq_self_of_subset_right (hZV a)]
      exact hZcard a
    rw [hcard_eq]
    exact fiber_bounds_of_ncard_eq_or_succ (hV.subset Set.inter_subset_left) hVZa_card (hbal_a a) b
  rw [equitablyColorable_iff]
  refine ⟨col, fun e he ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · obtain ⟨heH, heU⟩ := mem_induce_edgeSet_iff.mp he
    obtain ⟨u₀, hu₀e⟩ := hne e heH
    let u : V(H.induce U) := ⟨u₀, H.mem_vertexSet_of_mem_edgeSet heH hu₀e, heU hu₀e⟩
    by_cases hsub : e ⊆ Z (idx u)
    · obtain ⟨w₁, hw₁e, w₂, hw₂e, hwne⟩ :=
        hprop_a (idx u) e (mem_induce_edgeSet_iff.mpr ⟨heH, hsub⟩)
      let x₁ : V(H.induce U) := ⟨w₁.val, w₁.property.1, Set.mem_iUnion.mpr ⟨idx u, w₁.property.2⟩⟩
      let x₂ : V(H.induce U) := ⟨w₂.val, w₂.property.1, Set.mem_iUnion.mpr ⟨idx u, w₂.property.2⟩⟩
      have hx₁c : col x₁ = finProdFinEquiv (idx u, col_a (idx u) w₁) :=
        (hcol_eq_iff x₁ (idx u) _).mpr ⟨w₁.property.2, rfl⟩
      have hx₂c : col x₂ = finProdFinEquiv (idx u, col_a (idx u) w₂) :=
        (hcol_eq_iff x₂ (idx u) _).mpr ⟨w₂.property.2, rfl⟩
      exact ⟨x₁, hw₁e, x₂, hw₂e, fun hEq ↦
        hwne (congrArg Prod.snd (finProdFinEquiv.injective (hx₁c.symm.trans (hEq.trans hx₂c))))⟩
    · obtain ⟨v₀, hv₀e, hv₀n⟩ := Set.not_subset.mp hsub
      let v : V(H.induce U) := ⟨v₀, H.mem_vertexSet_of_mem_edgeSet heH hv₀e, heU hv₀e⟩
      exact ⟨u, hu₀e, v, hv₀e, fun hEq ↦
        hv₀n ((hidx_iff v (idx u)).mp (congrArg Prod.fst (finProdFinEquiv.injective hEq)).symm)⟩
  · rw [encard_fiber_le_add_one_iff_ncard (W := V(H.induce U)) col p₁ p₂]
    have := (hfib_bounds p₁).2; have := (hfib_bounds p₂).1; omega

private lemma ncard_iUnion_le_sum {ι : Type*} [Fintype ι] {s : Set V} (hs : s.Finite)
    (A : ι → Set V) (hA : ∀ i : ι, A i ⊆ s) :
    (⋃ i : ι, A i).ncard ≤ ∑ i : ι, (A i).ncard := by
  classical
  have hfin : ∀ i : ι, (A i).Finite := fun i ↦ hs.subset (hA i)
  let B : Finset V := Finset.univ.biUnion fun i : ι ↦ (hfin i).toFinset
  have hcoe : (B : Set V) = ⋃ i : ι, A i := by ext x; simp [B]
  rw [← hcoe, Set.ncard_coe_finset]
  exact Finset.card_biUnion_le.trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card (A i) (hfin i)).symm)

/-- **Alon–Frankl–Lovász multiplicative composition of equitable colorability defects.** Suppose
`2 ≤ r₁` and `2 ≤ r₂`, and suppose that for `r ∈ {r₁, r₂}` every hypergraph `K` on `V` with
`V(K) ⊆ V(H)`, `V(K).Finite`, and `K.HasNonemptyEdges` satisfies
`K.equitableColorabilityDefect r ≤ (r - 1) * (K.kneserHypergraph r).chromaticNum`. Then for a
hypergraph `H` with finite `V(H)` and nonempty hyperedges,
`H.equitableColorabilityDefect (r₁ * r₂) ≤
  (r₁ * r₂ - 1) * (H.kneserHypergraph (r₁ * r₂)).chromaticNum`. -/
theorem equitableColorabilityDefect_mul_le {H : Hypergraph V} {r₁ r₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (h_r₁ : ∀ K : Hypergraph V, V(K) ⊆ V(H) → V(K).Finite → K.HasNonemptyEdges →
      K.equitableColorabilityDefect r₁ ≤ (r₁ - 1) * (K.kneserHypergraph r₁).chromaticNum)
    (h_r₂ : ∀ K : Hypergraph V, V(K) ⊆ V(H) → V(K).Finite → K.HasNonemptyEdges →
      K.equitableColorabilityDefect r₂ ≤ (r₂ - 1) * (K.kneserHypergraph r₂).chromaticNum) :
    H.equitableColorabilityDefect (r₁ * r₂) ≤
      (r₁ * r₂ - 1) * (H.kneserHypergraph (r₁ * r₂)).chromaticNum := by
  have hr₁₂ : 2 ≤ r₁ * r₂ := by nlinarith
  have hEH : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let t := (H.kneserHypergraph (r₁ * r₂)).chromaticNum
  rcases Nat.eq_zero_or_pos t with ht0 | ht
  · have htriv : H = trivialOn V(H) :=
      Hypergraph.ext rfl ((chromaticNum_kneserHypergraph_eq_zero_iff hr₁₂ hEH).mp ht0)
    have heqH : H.EquitablyColorable (r₁ * r₂) :=
      htriv ▸ trivialOn_equitablyColorable hV (by omega)
    simp [heqH.equitableColorabilityDefect_eq_zero]
  · have hc_t : (H.kneserHypergraph (r₁ * r₂)).Colorable t :=
      colorable_kneserHypergraph_chromaticNum hr₁₂ hEH
    obtain ⟨c, hc⟩ := hc_t
    classical
    let c₀ : Set V → Fin t := fun e ↦
      if he : e ∈ V(H.kneserHypergraph (r₁ * r₂)) then c ⟨e, he⟩ else ⟨0, ht⟩
    have hc₀ : ∀ M ⊆ E(H), M.Finite → M.ncard = r₁ * r₂ → M.Pairwise Disjoint →
        ∀ γ : Fin t, ¬ ∀ e ∈ M, c₀ e = γ := by
      intro M hME hMfin hMcard hMdisj γ hmono
      obtain ⟨u, huM, v, hvM, hne_c⟩ :=
        hc M (mem_kneserHypergraph_edgeSet_iff.mpr ⟨hME, hMfin, hMcard, hMdisj⟩)
      have hu0 : c u = γ := by
        have h := hmono u.val huM; simp only [c₀, u.property, ↓reduceDIte] at h; exact h
      have hv0 : c v = γ := by
        have h := hmono v.val hvM; simp only [c₀, v.property, ↓reduceDIte] at h; exact h
      exact hne_c (hu0.trans hv0.symm)
    let F := aflAuxHypergraph H r₂ c₀
    have hF_col : (F.kneserHypergraph r₁).Colorable t :=
      colorable_kneser_aflAuxHypergraph hr₁ hne hc₀
    have hF_ecd : F.equitableColorabilityDefect r₁ ≤ (r₁ - 1) * t :=
      (h_r₁ F Set.Subset.rfl hV (hasNonemptyEdges_aflAuxHypergraph H r₂ c₀)).trans
        (Nat.mul_le_mul_left (r₁ - 1) (ENat.toNat_le_of_le_natCast hF_col.chromaticNumber_le))
    obtain ⟨S₀, hS₀V, hS₀card, c₁, hprop₁, hbal₁⟩ :=
      exists_subset_ncard_eq_equitableColorabilityDefect
        (hasNonemptyEdges_aflAuxHypergraph H r₂ c₀) r₁
    let F' := F.deleteVertices S₀
    let q := V(F').ncard / r₁
    let Y : Fin r₁ → Set V := fun a ↦ Subtype.val '' {v : V(F') | c₁ v = a}
    have hY_sub_sdiff : ∀ a : Fin r₁, Y a ⊆ V(H) \ S₀ := fun a _ ⟨v, _, hvx⟩ ↦ hvx ▸ v.property
    have hY_sub : ∀ a : Fin r₁, Y a ⊆ V(H) := fun a ↦ (hY_sub_sdiff a).trans Set.sdiff_subset
    have hY_disj : Pairwise (Disjoint on Y) := by
      intro a₁ a₂ hne_a
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, huw⟩
      exact hne_a (hu.symm.trans ((Subtype.ext huw.symm : u = w) ▸ hw))
    have hY_union : (⋃ a : Fin r₁, Y a) = V(H) \ S₀ := by
      ext x
      simp only [Set.mem_iUnion, Y, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, _, rfl⟩ ↦ hx, fun hx ↦ ⟨c₁ ⟨x, hx⟩, x, hx, rfl, rfl⟩⟩
    have hY_card : ∀ a : Fin r₁, (Y a).ncard = q ∨ (Y a).ncard = q + 1 := fun a ↦ by
      rw [Subtype.val_injective.injOn.ncard_image]
      exact ncard_fiber_eq_div_or_div_add_one_of_equitable hV.sdiff hbal₁ a
    have hY_notB : ∀ (a : Fin r₁), ∀ B ∈ E(F), ¬ B ⊆ Y a := by
      intro a B hBE hBY
      have hdisj_BS₀ : Disjoint B S₀ :=
        Set.disjoint_sdiff_left.mono_left (hBY.trans (hY_sub_sdiff a))
      obtain ⟨u, huB, v, hvB, hne_uv⟩ :=
        hprop₁ B (mem_deleteVertices_edgeSet_iff.mpr ⟨hBE, hdisj_BS₀⟩)
      obtain ⟨u', hu'c, hu'eq⟩ := hBY huB
      obtain ⟨v', hv'c, hv'eq⟩ := hBY hvB
      exact hne_uv (((Subtype.ext hu'eq : u' = u) ▸ hu'c).trans
        ((Subtype.ext hv'eq : v' = v) ▸ hv'c).symm)
    let D₂ := (r₂ - 1) * t
    let M := q - D₂
    have hex_Z : ∀ a : Fin r₁, ∃ Z_a ⊆ Y a,
        Z_a.ncard = (Y a).ncard - D₂ ∧ (H.induce Z_a).EquitablyColorable r₂ := fun a ↦ by
      let Ka := H.induce (Y a)
      have hVKa : V(Ka) = Y a := Set.inter_eq_self_of_subset_right (hY_sub a)
      have hKa_ne : Ka.HasNonemptyEdges := fun e he ↦ hne e he.1
      have hKa_col : (Ka.kneserHypergraph r₂).Colorable t :=
        colorable_kneser_induce_of_not_subset hr₂ hne (hY_sub a) (hY_notB a)
      have hKa_ecd : Ka.equitableColorabilityDefect r₂ ≤ D₂ :=
        (h_r₂ Ka Set.inter_subset_left (hV.subset Set.inter_subset_left) hKa_ne).trans
          (Nat.mul_le_mul_left (r₂ - 1) (ENat.toNat_le_of_le_natCast hKa_col.chromaticNumber_le))
      obtain ⟨Sa, hSa, hSacard, hKa_del⟩ :=
        exists_subset_ncard_eq_equitableColorabilityDefect hKa_ne r₂
      rw [hVKa] at hSa
      have hKa_del' : (H.induce (Y a \ Sa)).EquitablyColorable r₂ := by
        rwa [← induce_deleteVertices]
      have hV_rem_eq : V(H.induce (Y a \ Sa)) = Y a \ Sa :=
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans (hY_sub a))
      have hV_rem_card : V(H.induce (Y a \ Sa)).ncard = (Y a).ncard - Sa.ncard := by
        rw [hV_rem_eq, Set.ncard_sdiff' hSa (hV.subset (hY_sub a))]
      obtain ⟨Ta, hTa, _, hrem_card, hTa_del⟩ :=
        hKa_del'.exists_deleteVertices_ncard_eq (hV.subset Set.inter_subset_left) (by omega)
          (by rw [hV_rem_card]; omega : (Y a).ncard - D₂ ≤ _)
      rw [hV_rem_eq] at hTa hrem_card
      refine ⟨(Y a \ Sa) \ Ta, Set.sdiff_subset.trans Set.sdiff_subset, hrem_card, ?_⟩
      rwa [← induce_deleteVertices]
    choose Z hZY hZcard_exact hZeq using hex_Z
    have hZV : ∀ a : Fin r₁, Z a ⊆ V(H) := fun a ↦ (hZY a).trans (hY_sub a)
    have hZdisj : Pairwise (Disjoint on Z) := fun a₁ a₂ hne_a ↦
      (hY_disj hne_a).mono (hZY a₁) (hZY a₂)
    have hZcard_M : ∀ a : Fin r₁, (Z a).ncard = M ∨ (Z a).ncard = M + 1 := fun a ↦ by
      rw [hZcard_exact a]; rcases hY_card a with hy | hy <;> omega
    let U : Set V := ⋃ a : Fin r₁, Z a
    have hU_eq : (H.deleteVertices (V(H) \ U)).EquitablyColorable (r₁ * r₂) := by
      rw [deleteVertices_sdiff_eq_induce]
      exact equitablyColorable_induce_iUnion hV hne hZV hZdisj hZcard_M hZeq
    have hsdiff_sub : V(H) \ U ⊆ S₀ ∪ ⋃ a : Fin r₁, (Y a \ Z a) := fun x ⟨hxV, hxU⟩ ↦ by
      by_cases hxS₀ : x ∈ S₀
      · exact Or.inl hxS₀
      · have hxY : x ∈ ⋃ a : Fin r₁, Y a := by rw [hY_union]; exact ⟨hxV, hxS₀⟩
        obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hxY
        exact Or.inr (Set.mem_iUnion.mpr ⟨a, hxa, fun hxZa ↦ hxU (Set.mem_iUnion.mpr ⟨a, hxZa⟩)⟩)
    have hR_le : ∀ a : Fin r₁, (Y a \ Z a).ncard ≤ D₂ := fun a ↦ by
      rw [Set.ncard_sdiff' (hZY a) (hV.subset (hY_sub a)), hZcard_exact a]; omega
    have h_union_fin : (S₀ ∪ ⋃ a : Fin r₁, (Y a \ Z a)).Finite :=
      hV.subset (Set.union_subset hS₀V
        (Set.iUnion_subset fun a ↦ Set.sdiff_subset.trans (hY_sub a)))
    have hcard_del : (V(H) \ U).ncard ≤ (r₁ * r₂ - 1) * t := by
      calc (V(H) \ U).ncard
          ≤ (S₀ ∪ ⋃ a : Fin r₁, (Y a \ Z a)).ncard := Set.ncard_le_ncard hsdiff_sub h_union_fin
        _ ≤ S₀.ncard + (⋃ a : Fin r₁, (Y a \ Z a)).ncard := Set.ncard_union_le S₀ _
        _ ≤ S₀.ncard + ∑ a : Fin r₁, (Y a \ Z a).ncard :=
            Nat.add_le_add_left (ncard_iUnion_le_sum hV (fun a ↦ Y a \ Z a)
              (fun a ↦ Set.sdiff_subset.trans (hY_sub a))) _
        _ ≤ (r₁ - 1) * t + ∑ _a : Fin r₁, D₂ :=
            Nat.add_le_add (hS₀card.trans_le hF_ecd) (Finset.sum_le_sum fun a _ ↦ hR_le a)
        _ = (r₁ - 1) * t + r₁ * ((r₂ - 1) * t) := by simp [D₂]
        _ = (r₁ * r₂ - 1) * t := by
            obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr₁
            obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hr₂
            have h1 : a + 2 - 1 = a + 1 := by omega
            have h2 : b + 2 - 1 = b + 1 := by omega
            have h3 : (a + 2) * (b + 2) - 1 = a * b + 2 * a + 2 * b + 3 := by
              have : (a + 2) * (b + 2) = (a * b + 2 * a + 2 * b + 3) + 1 := by ring
              omega
            rw [h1, h2, h3]; ring
    exact (equitableColorabilityDefect_le_ncard_of_equitablyColorable Set.sdiff_subset hU_eq).trans
      hcard_del

end MultiplicativeDefect

end Hypergraph
