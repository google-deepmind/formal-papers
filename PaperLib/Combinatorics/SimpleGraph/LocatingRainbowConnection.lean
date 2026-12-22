module

public import PaperLib.Combinatorics.SimpleGraph.LocatingChromatic
public import PaperLib.Combinatorics.SimpleGraph.RainbowVertexConnection

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Locating Rainbow Colorings and the Locating Rainbow Connection Number

This module develops locating rainbow vertex colorings and the locating rainbow connection number
$\mathrm{rvc}_L(G)$ of simple graphs (`SimpleGraph V`), combining the rainbow-vertex connection
condition (`SimpleGraph.IsRainbowVertexColoring`) with vertex distinction via color codes
(`SimpleGraph.colorCode`) as introduced by Bustan, Salman, and Putri (2021, 2023):

1. **Locating rainbow colorings (`SimpleGraph.IsLocatingRainbowColoring`)**: a vertex coloring
   `c : V → α` (not necessarily proper) that is rainbow-vertex and induces an injective color-code
   map `G.colorCode c : V → α → ℕ∞`. Develops its definitional API, injective color relabeling,
   isomorphism invariance, preconnected injective colorings, and finite-connected distance
   characterization.
2. **$k$-locating-rainbow colorability and locating rainbow connection number
   (`SimpleGraph.IsKLocatingRainbowColored`, `SimpleGraph.locatingRainbowConnectionNumber`)**:
   the invariant $\mathrm{rvc}_L(G) \in \mathbb{N} \cup \{\infty\}$ defined as the infimum of
   all `k : ℕ` for which `G` admits a locating rainbow `Fin k`-coloring, together with threshold
   equivalences, `0`/`1`/nontrivial characterizations, finiteness iff preconnectedness on finite
   graphs, isomorphism invariance, and the comparison
   `G.rainbowVertexConnectionNumber ≤ G.locatingRainbowConnectionNumber`.
3. **Foundational theorems (Bustan--Salman--Putri 2021, 2023)**:
   - *Metric twin separation*: vertices with identical extended distances to all other vertices
     receive distinct colors under every locating rainbow coloring.
   - *Cycle lower bound*: any connected graph admitting a locating rainbow $2$-coloring is acyclic
     (via an injective edge-unit map into $\mathbb{Z}$), so non-acyclic connected graphs satisfy
     `3 ≤ G.locatingRainbowConnectionNumber`.
   - *Complete graph characterization*: for finite connected graphs with at least $3$ vertices,
     `G.locatingRainbowConnectionNumber = Fintype.card V ↔ G = ⊤`.
   - *Diameter upper bound on order*: for finite connected graphs with at least $3$ vertices,
     `Fintype.card V ≤ r * G.diam ^ (r - 1)` whenever `G` is $r$-locating-rainbow colored.
4. **Nontrivial witnesses**: exact values on `⊤ : SimpleGraph (Fin 3)` (`= 3`),
   `pathGraph 3` (`= 2`), `cycleGraph 4` (`= 3`), and `⊥ : SimpleGraph (Fin 3)` (`= ⊤`), along
   with a separation witness `rvc(P₃) = 1 < rvc_L(P₃) = 2 < χ_L(P₃) = 3`.

## Main declarations

- `SimpleGraph.IsLocatingRainbowColoring`, `SimpleGraph.IsKLocatingRainbowColored`,
  `SimpleGraph.locatingRainbowConnectionNumber`,
  `SimpleGraph.rainbowVertexConnectionNumber_le_locatingRainbowConnectionNumber`
- `SimpleGraph.IsLocatingRainbowColoring.ne_of_edist_eq`,
  `SimpleGraph.locatingRainbowConnectionNumber_top`
- `SimpleGraph.Connected.isAcyclic_of_isKLocatingRainbowColored_two`,
  `SimpleGraph.Connected.three_le_locatingRainbowConnectionNumber_of_not_isAcyclic`
- `SimpleGraph.Connected.locatingRainbowConnectionNumber_eq_card_iff_eq_top`,
  `SimpleGraph.Connected.locatingRainbowConnectionNumber_eq_card_iff_iso_top`
- `SimpleGraph.Connected.card_le_mul_diam_pow_of_isKLocatingRainbowColored`,
  `SimpleGraph.Connected.card_le_mul_diam_pow_of_locatingRainbowConnectionNumber_eq`

## References

* Ariestha Widyastuty Bustan, ANM Salman, Pritta Etriana Putri, *Determining the Locating
  Rainbow Connection Number of Vertex-Transitive Graphs*, arXiv:2403.06004 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Locating Rainbow Colorings -/

section LocatingRainbowColoring

variable {V W α β : Type*}

/-- A vertex coloring `c : V → α` (not necessarily proper) is a *locating rainbow coloring* of
`G` if it is a rainbow-vertex coloring and its color codes `G.colorCode c` distinguish all
vertices. -/
def IsLocatingRainbowColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  G.IsRainbowVertexColoring c ∧ Function.Injective (G.colorCode c)

/-- Definitional expansion of `SimpleGraph.IsLocatingRainbowColoring`. -/
theorem isLocatingRainbowColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsLocatingRainbowColoring c =
      (G.IsRainbowVertexColoring c ∧ Function.Injective (G.colorCode c)) := by
  unfold IsLocatingRainbowColoring
  rfl

/-- Logical equivalence for `SimpleGraph.IsLocatingRainbowColoring`. -/
@[grind =]
theorem isLocatingRainbowColoring_iff {G : SimpleGraph V} {c : V → α} :
    G.IsLocatingRainbowColoring c ↔
      G.IsRainbowVertexColoring c ∧ Function.Injective (G.colorCode c) := by
  unfold IsLocatingRainbowColoring
  rfl

/-- A locating rainbow coloring is in particular a rainbow-vertex coloring. -/
theorem IsLocatingRainbowColoring.isRainbowVertexColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) : G.IsRainbowVertexColoring c :=
  hc.1

/-- The color-code map of a locating rainbow coloring is injective. -/
theorem IsLocatingRainbowColoring.injective_colorCode {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) : Function.Injective (G.colorCode c) :=
  hc.2

/-- Any graph admitting a locating rainbow coloring is preconnected. -/
theorem IsLocatingRainbowColoring.preconnected {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) : G.Preconnected :=
  hc.isRainbowVertexColoring.preconnected

/-- Any graph on a nonempty vertex type admitting a locating rainbow coloring is connected. -/
theorem IsLocatingRainbowColoring.connected [Nonempty V] {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) : G.Connected :=
  hc.isRainbowVertexColoring.connected

/-- Distinct vertices under a locating rainbow coloring differ in extended distance to some color
class. -/
theorem IsLocatingRainbowColoring.exists_colorClassEDist_ne {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) {u v : V} (huv : u ≠ v) :
    ∃ a : α, G.colorClassEDist c u a ≠ G.colorClassEDist c v a := by
  by_contra h
  push Not at h
  exact huv (hc.injective_colorCode (funext h))

private lemma lrc_colorClassEDist_comp_injective (G : SimpleGraph V) (c : V → α)
    {f : α → β} (hf : Function.Injective f) (v : V) (a : α) :
    G.colorClassEDist (f ∘ c) v (f a) = G.colorClassEDist c v a := by
  rw [colorClassEDist_def, colorClassEDist_def]
  congr 1
  ext d
  simp [hf.eq_iff]

/-- Postcomposing a locating rainbow coloring with an injective color map preserves the
property. -/
theorem IsLocatingRainbowColoring.comp_injective {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsLocatingRainbowColoring (f ∘ c) := by
  refine ⟨hc.isRainbowVertexColoring.comp_injective hf, fun u v huv ↦ ?_⟩
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  have heq := congrFun huv (f a)
  simpa only [colorCode_apply, lrc_colorClassEDist_comp_injective G c hf] using heq

/-- Postcomposition with an injective map `f : α → β` preserves and reflects locating rainbow
colorings. -/
@[simp]
theorem isLocatingRainbowColoring_comp_iff_of_injective {G : SimpleGraph V} {c : V → α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsLocatingRainbowColoring (f ∘ c) ↔ G.IsLocatingRainbowColoring c := by
  refine ⟨fun hfc ↦ ⟨(isRainbowVertexColoring_comp_iff_of_injective hf).mp
      hfc.isRainbowVertexColoring, fun u v huv ↦ hfc.injective_colorCode (funext fun b ↦ ?_)⟩,
    fun hc ↦ hc.comp_injective hf⟩
  by_cases hb : ∃ a : α, f a = b
  · obtain ⟨a, rfl⟩ := hb
    simp only [colorCode_apply, lrc_colorClassEDist_comp_injective G c hf]
    exact congrFun huv a
  · have hnot : b ∉ Set.range (f ∘ c) := fun ⟨w, hw⟩ ↦ hb ⟨c w, hw⟩
    rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range hnot,
      colorClassEDist_eq_top_of_notMem_range hnot]

/-- Graph isomorphisms preserve and reflect locating rainbow colorings under precomposition. -/
theorem Iso.isLocatingRainbowColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → α) :
    G.IsLocatingRainbowColoring (c ∘ e) ↔ H.IsLocatingRainbowColoring c := by
  refine ⟨fun hG ↦ ⟨(e.isRainbowVertexColoring_comp_iff c).mp hG.isRainbowVertexColoring,
      fun x y hxy ↦ ?_⟩,
    fun hH ↦ ⟨(e.isRainbowVertexColoring_comp_iff c).mpr hH.isRainbowVertexColoring,
      fun u v huv ↦ ?_⟩⟩
  · have hcode : G.colorCode (c ∘ e) (e.symm x) = G.colorCode (c ∘ e) (e.symm y) := by
      rw [e.colorCode_comp, e.colorCode_comp, e.apply_symm_apply, e.apply_symm_apply, hxy]
    exact e.symm.injective (hG.injective_colorCode hcode)
  · rw [e.colorCode_comp, e.colorCode_comp] at huv
    exact e.injective (hH.injective_colorCode huv)

/-- On a preconnected graph, every injective vertex coloring is a locating rainbow coloring. -/
theorem isLocatingRainbowColoring_of_injective {G : SimpleGraph V} (hG : G.Preconnected)
    {c : V → α} (hc : Function.Injective c) : G.IsLocatingRainbowColoring c := by
  refine ⟨hG.isRainbowVertexColoring_of_injective hc, fun u v huv ↦ ?_⟩
  have heq : G.colorClassEDist c v (c u) = 0 := by
    have hcu := congrFun huv (c u)
    simpa using hcu.symm
  exact hc (colorClassEDist_eq_zero_iff.mp heq).symm

/-- On a connected graph, any locating rainbow coloring has an injective `ℕ`-valued
`colorClassDist` map (even without surjectivity). -/
theorem Connected.injective_colorClassDist_of_isLocatingRainbowColoring {G : SimpleGraph V}
    (hG : G.Connected) {c : V → α} (hc : G.IsLocatingRainbowColoring c) :
    Function.Injective (G.colorClassDist c) := by
  intro u v huv
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  by_cases ha : a ∈ Set.range c
  · rw [colorCode_apply, colorCode_apply, ← hG.coe_colorClassDist_eq_colorClassEDist c u ha,
      ← hG.coe_colorClassDist_eq_colorClassEDist c v ha]
    exact congrArg Nat.cast (congrFun huv a)
  · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range ha,
      colorClassEDist_eq_top_of_notMem_range ha]

/-- On a connected graph, a surjective coloring `c` is locating rainbow iff it is rainbow-vertex
and `G.colorClassDist c` is injective. -/
theorem Connected.isLocatingRainbowColoring_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {c : V → α} (hc : Function.Surjective c) :
    G.IsLocatingRainbowColoring c ↔
      G.IsRainbowVertexColoring c ∧ Function.Injective (G.colorClassDist c) := by
  refine ⟨fun h ↦ ⟨h.isRainbowVertexColoring,
      hG.injective_colorClassDist_of_isLocatingRainbowColoring h⟩, fun ⟨hrb, hinj⟩ ↦ ⟨hrb, ?_⟩⟩
  intro u v huv
  refine hinj (funext fun a ↦ ?_)
  have heq := congrFun huv a
  rw [colorCode_apply, colorCode_apply, ← hG.coe_colorClassDist_eq_colorClassEDist c u (hc a),
    ← hG.coe_colorClassDist_eq_colorClassEDist c v (hc a)] at heq
  exact Nat.cast_injective heq

end LocatingRainbowColoring

/-! ### 2. `k`-Locating-Rainbow Colorability and Connection Number -/

section LocatingRainbowConnectionNumber

variable {V W : Type*} {G H : SimpleGraph V}

/-- Predicate asserting that `G` admits a locating rainbow `k`-coloring using `Fin k`. -/
def IsKLocatingRainbowColored (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsLocatingRainbowColoring c

/-- Definitional expansion of `SimpleGraph.IsKLocatingRainbowColored`. -/
theorem isKLocatingRainbowColored_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKLocatingRainbowColored k = (∃ c : V → Fin k, G.IsLocatingRainbowColoring c) := by
  unfold IsKLocatingRainbowColored
  rfl

/-- Logical equivalence for `SimpleGraph.IsKLocatingRainbowColored`. -/
@[grind =]
theorem isKLocatingRainbowColored_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKLocatingRainbowColored k ↔ ∃ c : V → Fin k, G.IsLocatingRainbowColoring c := by
  unfold IsKLocatingRainbowColored
  rfl

/-- Increasing the color budget preserves `k`-locating-rainbow colorability. -/
theorem IsKLocatingRainbowColored.mono {k l : ℕ} (hkl : k ≤ l)
    (h : G.IsKLocatingRainbowColored k) : G.IsKLocatingRainbowColored l :=
  let ⟨c, hc⟩ := h
  ⟨Fin.castLE hkl ∘ c, hc.comp_injective (Fin.castLE_injective hkl)⟩

/-- Compressing a locating rainbow `k`-coloring onto its image yields a surjective locating
rainbow `l`-coloring with `l ≤ k`. -/
theorem IsKLocatingRainbowColored.exists_surjective {k : ℕ} (h : G.IsKLocatingRainbowColored k) :
    ∃ l ≤ k, ∃ c : V → Fin l, G.IsLocatingRainbowColoring c ∧ Function.Surjective c := by
  classical
  obtain ⟨c, hc⟩ := h
  let S : Finset (Fin k) := Finset.univ.filter fun a ↦ ∃ v : V, c v = a
  let l : ℕ := S.card
  let e : S ≃ Fin l := S.equivFin
  let c' : V → Fin l := fun v ↦ e ⟨c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩
  let f : Fin l → Fin k := fun j ↦ (e.symm j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hfc : f ∘ c' = c := funext fun v ↦ congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨l, (Finset.card_filter_le _ _).trans (by simp), c',
    (isLocatingRainbowColoring_comp_iff_of_injective hf).mp (hfc ▸ hc), fun j ↦ ?_⟩
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp (e.symm j).property).2
  exact ⟨v, hf (by simpa only [Function.comp_apply] using (congrFun hfc v).trans hv)⟩

/-- Every `k`-locating-rainbow colored graph is `k`-rainbow-vertex colored. -/
theorem IsKLocatingRainbowColored.isKRainbowVertexColored {k : ℕ}
    (h : G.IsKLocatingRainbowColored k) : G.IsKRainbowVertexColored k :=
  let ⟨c, hc⟩ := h
  isKRainbowVertexColored_iff.mpr ⟨c, hc.isRainbowVertexColoring⟩

/-- Every `k`-locating-rainbow colored graph is preconnected. -/
theorem IsKLocatingRainbowColored.preconnected {k : ℕ} (h : G.IsKLocatingRainbowColored k) :
    G.Preconnected :=
  let ⟨_, hc⟩ := h
  hc.preconnected

/-- Every `k`-locating-rainbow colored graph on a nonempty vertex type is connected. -/
theorem IsKLocatingRainbowColored.connected [Nonempty V] {k : ℕ}
    (h : G.IsKLocatingRainbowColored k) : G.Connected :=
  ⟨h.preconnected⟩

/-- A graph is `0`-locating-rainbow colored if and only if its vertex type is empty. -/
@[simp]
theorem isKLocatingRainbowColored_zero_iff : G.IsKLocatingRainbowColored 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ Fin.elim0 (c v)⟩, fun _ ↦ ?_⟩
  exact ⟨isEmptyElim, isRainbowVertexColoring_iff.mpr fun u _ _ ↦ (isEmptyElim u),
    fun u _ _ ↦ (isEmptyElim u)⟩

/-- A graph is `1`-locating-rainbow colored if and only if its vertex type is a subsingleton. -/
@[simp]
theorem isKLocatingRainbowColored_one_iff_subsingleton :
    G.IsKLocatingRainbowColored 1 ↔ Subsingleton V := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun u v ↦ ?_⟩, fun _ ↦ ?_⟩
  · refine hc.injective_colorCode (funext fun a ↦ ?_)
    have hcu : G.colorClassEDist c u a = 0 :=
      (Subsingleton.elim (c u) a) ▸ colorClassEDist_self G c u
    have hcv : G.colorClassEDist c v a = 0 :=
      (Subsingleton.elim (c v) a) ▸ colorClassEDist_self G c v
    rw [colorCode_apply, colorCode_apply, hcu, hcv]
  · refine ⟨fun _ ↦ 0, isRainbowVertexColoring_of_subsingleton G _, fun u v _ ↦ ?_⟩
    exact Subsingleton.elim u v

/-- A graph admitting a locating rainbow coloring with a finite color type `α` is
`Fintype.card α`-locating-rainbow colored. -/
theorem IsLocatingRainbowColoring.isKLocatingRainbowColored {α : Type*} [Fintype α]
    {c : V → α} (hc : G.IsLocatingRainbowColoring c) :
    G.IsKLocatingRainbowColored (Fintype.card α) :=
  ⟨Fintype.equivFin α ∘ c, hc.comp_injective (Fintype.equivFin α).injective⟩

/-- Any preconnected finite graph is `Nat.card V`-locating-rainbow colored. -/
theorem Preconnected.isKLocatingRainbowColored_natCard [Finite V] (hG : G.Preconnected) :
    G.IsKLocatingRainbowColored (Nat.card V) :=
  ⟨Finite.equivFin V, isLocatingRainbowColoring_of_injective hG (Finite.equivFin V).injective⟩

/-- Graph isomorphisms preserve `k`-locating-rainbow colorability. -/
theorem Iso.isKLocatingRainbowColored_iff {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} :
    G.IsKLocatingRainbowColored k ↔ G'.IsKLocatingRainbowColored k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.symm.isLocatingRainbowColoring_comp_iff c).mpr hc⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c' ∘ e, (e.isLocatingRainbowColoring_comp_iff c').mpr hc'⟩⟩

/-- The *locating rainbow connection number* $\mathrm{rvc}_L(G) \in \mathbb{N} \cup \{\infty\}$
of a simple graph `G`, defined as the infimum of all `k : ℕ` for which `G` is `k`-locating-rainbow
colored (returning `⊤` when no finite locating rainbow coloring exists). -/
noncomputable def locatingRainbowConnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.IsKLocatingRainbowColored, (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.locatingRainbowConnectionNumber`. -/
theorem locatingRainbowConnectionNumber_def (G : SimpleGraph V) :
    G.locatingRainbowConnectionNumber =
      ⨅ k ∈ Set.ofPred G.IsKLocatingRainbowColored, (k : ℕ∞) := by
  unfold locatingRainbowConnectionNumber
  rfl

/-- Characterization of
`G.locatingRainbowConnectionNumber = sInf {k | G.IsKLocatingRainbowColored k}` whenever `G` is
`k`-locating-rainbow colored for some `k`. -/
theorem IsKLocatingRainbowColored.locatingRainbowConnectionNumber_eq_sInf {k : ℕ}
    (hk : G.IsKLocatingRainbowColored k) :
    G.locatingRainbowConnectionNumber = sInf {n : ℕ | G.IsKLocatingRainbowColored n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, locatingRainbowConnectionNumber]

/-- A `k`-locating-rainbow colored graph satisfies `G.locatingRainbowConnectionNumber ≤ k`. -/
theorem IsKLocatingRainbowColored.locatingRainbowConnectionNumber_le {k : ℕ}
    (hk : G.IsKLocatingRainbowColored k) : G.locatingRainbowConnectionNumber ≤ k := by
  rw [hk.locatingRainbowConnectionNumber_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- `G.locatingRainbowConnectionNumber` is finite iff `G` is `k`-locating-rainbow colored for some
`k : ℕ`. -/
theorem locatingRainbowConnectionNumber_ne_top_iff_exists :
    G.locatingRainbowConnectionNumber ≠ ⊤ ↔ ∃ k : ℕ, G.IsKLocatingRainbowColored k := by
  simp [locatingRainbowConnectionNumber]

/-- Lower-bound characterization of `SimpleGraph.locatingRainbowConnectionNumber`. -/
theorem le_locatingRainbowConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.locatingRainbowConnectionNumber ↔
      ∀ m : ℕ, G.IsKLocatingRainbowColored m → k ≤ m := by
  simp [locatingRainbowConnectionNumber]

/-- Upper-bound threshold characterization: `G.locatingRainbowConnectionNumber ≤ k` iff
`G.IsKLocatingRainbowColored k`. -/
theorem locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored {k : ℕ} :
    G.locatingRainbowConnectionNumber ≤ k ↔ G.IsKLocatingRainbowColored k := by
  refine ⟨fun h ↦ ?_, IsKLocatingRainbowColored.locatingRainbowConnectionNumber_le⟩
  have hne : G.locatingRainbowConnectionNumber ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := locatingRainbowConnectionNumber_ne_top_iff_exists.mp hne
  rw [hm.locatingRainbowConnectionNumber_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsKLocatingRainbowColored (sInf {n : ℕ | G.IsKLocatingRainbowColored n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.IsKLocatingRainbowColored n}.Nonempty)
  exact hmem.mono h

/-- `G.locatingRainbowConnectionNumber = k + 1` iff `G` is `(k + 1)`-locating-rainbow colored and
not `k`-locating-rainbow colored. -/
theorem locatingRainbowConnectionNumber_eq_add_one_iff {k : ℕ} :
    G.locatingRainbowConnectionNumber = k + 1 ↔
      G.IsKLocatingRainbowColored (k + 1) ∧ ¬ G.IsKLocatingRainbowColored k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored, ← Nat.cast_add_one,
    locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored]

/-- `G.locatingRainbowConnectionNumber = 0` iff `V` is empty. -/
@[simp]
theorem locatingRainbowConnectionNumber_eq_zero_iff :
    G.locatingRainbowConnectionNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored,
    isKLocatingRainbowColored_zero_iff]

/-- On any nonempty vertex type, `1 ≤ G.locatingRainbowConnectionNumber`. -/
theorem one_le_locatingRainbowConnectionNumber_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.locatingRainbowConnectionNumber := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  exact locatingRainbowConnectionNumber_eq_zero_iff.not.mpr (not_isEmpty_of_nonempty V)

/-- On any nontrivial vertex type, `2 ≤ G.locatingRainbowConnectionNumber`. -/
theorem two_le_locatingRainbowConnectionNumber_of_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.locatingRainbowConnectionNumber := by
  by_contra! hlt
  have hle' : G.locatingRainbowConnectionNumber ≤ ((1 : ℕ) : ℕ∞) :=
    (ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mp
      (hlt.trans_eq (by decide : (2 : ℕ∞) = (1 : ℕ∞) + 1))
  have hsub : Subsingleton V :=
    isKLocatingRainbowColored_one_iff_subsingleton.mp
      (locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored.mp hle')
  exact not_subsingleton V hsub

/-- On any nonempty vertex type, `G.locatingRainbowConnectionNumber = 1 ↔ Subsingleton V`. -/
theorem locatingRainbowConnectionNumber_eq_one_iff_subsingleton [Nonempty V] (G : SimpleGraph V) :
    G.locatingRainbowConnectionNumber = 1 ↔ Subsingleton V := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ ?_⟩
  · have hle : G.locatingRainbowConnectionNumber ≤ (1 : ℕ) := h1.le
    exact isKLocatingRainbowColored_one_iff_subsingleton.mp
      (locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored.mp hle)
  · exact le_antisymm
      (locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored.mpr
        (isKLocatingRainbowColored_one_iff_subsingleton.mpr ‹_›))
      (one_le_locatingRainbowConnectionNumber_of_nonempty G)

/-- Any graph that is not preconnected has locating rainbow connection number `⊤`. -/
theorem locatingRainbowConnectionNumber_eq_top_of_not_preconnected (h : ¬ G.Preconnected) :
    G.locatingRainbowConnectionNumber = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := locatingRainbowConnectionNumber_ne_top_iff_exists.mp hne
  exact h hk.preconnected

/-- On a preconnected finite graph, `G.locatingRainbowConnectionNumber ≤ Nat.card V`. -/
theorem Preconnected.locatingRainbowConnectionNumber_le_natCard [Finite V] (hG : G.Preconnected) :
    G.locatingRainbowConnectionNumber ≤ Nat.card V :=
  hG.isKLocatingRainbowColored_natCard.locatingRainbowConnectionNumber_le

/-- On a finite graph, `G.locatingRainbowConnectionNumber ≠ ⊤` iff `G.Preconnected`. -/
theorem locatingRainbowConnectionNumber_ne_top_iff_preconnected [Finite V] :
    G.locatingRainbowConnectionNumber ≠ ⊤ ↔ G.Preconnected :=
  ⟨fun hne ↦ let ⟨_, hk⟩ := locatingRainbowConnectionNumber_ne_top_iff_exists.mp hne
    hk.preconnected,
    fun hG ↦ (hG.locatingRainbowConnectionNumber_le_natCard.trans_lt (ENat.natCast_lt_top _)).ne⟩

/-- On a finite graph, `G.locatingRainbowConnectionNumber = ⊤` iff `¬ G.Preconnected`. -/
theorem locatingRainbowConnectionNumber_eq_top_iff_not_preconnected [Finite V] :
    G.locatingRainbowConnectionNumber = ⊤ ↔ ¬ G.Preconnected := by
  rw [← not_iff_not, not_not]
  exact locatingRainbowConnectionNumber_ne_top_iff_preconnected

/-- Whenever `G.locatingRainbowConnectionNumber ≠ ⊤`, `G` is
`G.locatingRainbowConnectionNumber.toNat`-locating-rainbow colored. -/
theorem isKLocatingRainbowColored_toNat_of_ne_top (h : G.locatingRainbowConnectionNumber ≠ ⊤) :
    G.IsKLocatingRainbowColored G.locatingRainbowConnectionNumber.toNat := by
  obtain ⟨k, hk⟩ := locatingRainbowConnectionNumber_ne_top_iff_exists.mp h
  have hmem : G.IsKLocatingRainbowColored (sInf {n : ℕ | G.IsKLocatingRainbowColored n}) :=
    Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | G.IsKLocatingRainbowColored n}.Nonempty)
  rwa [hk.locatingRainbowConnectionNumber_eq_sInf, ENat.toNat_natCast]

/-- On a connected finite graph, `1 ≤ G.locatingRainbowConnectionNumber.toNat`. -/
theorem Connected.one_le_toNat_locatingRainbowConnectionNumber [Finite V] (hG : G.Connected) :
    1 ≤ G.locatingRainbowConnectionNumber.toNat := by
  have hne : G.locatingRainbowConnectionNumber ≠ ⊤ :=
    locatingRainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  have h1 : (1 : ℕ∞) ≤ G.locatingRainbowConnectionNumber :=
    @one_le_locatingRainbowConnectionNumber_of_nonempty _ hG.nonempty G
  rw [← ENat.natCast_toNat hne, ← Nat.cast_one, Nat.cast_le] at h1
  exact h1

/-- Graph isomorphisms preserve the locating rainbow connection number. -/
theorem Iso.locatingRainbowConnectionNumber_eq {G' : SimpleGraph W} (e : G ≃g G') :
    G.locatingRainbowConnectionNumber = G'.locatingRainbowConnectionNumber := by
  refine le_antisymm ?_ ?_
  · rw [locatingRainbowConnectionNumber, locatingRainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKLocatingRainbowColored_iff.mpr hk).locatingRainbowConnectionNumber_le
  · rw [locatingRainbowConnectionNumber, locatingRainbowConnectionNumber]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isKLocatingRainbowColored_iff.mp hk).locatingRainbowConnectionNumber_le

/-- The rainbow vertex connection number never exceeds the locating rainbow connection number. -/
theorem rainbowVertexConnectionNumber_le_locatingRainbowConnectionNumber (G : SimpleGraph V) :
    G.rainbowVertexConnectionNumber ≤ G.locatingRainbowConnectionNumber := by
  rw [locatingRainbowConnectionNumber]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact hk.isKRainbowVertexColored.rainbowVertexConnectionNumber_le

end LocatingRainbowConnectionNumber

/-! ### 3. Foundational Theorems (Bustan--Salman--Putri 2021, 2023) -/

section FoundationalTheorems

variable {V α : Type*}

/-- **Metric twin separation**: if two distinct vertices `u ≠ v` have identical extended distances
to every third vertex `x ∉ {u, v}`, then every locating rainbow coloring assigns them distinct
colors. -/
theorem IsLocatingRainbowColoring.ne_of_edist_eq {G : SimpleGraph V} {c : V → α}
    (hc : G.IsLocatingRainbowColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ x : V, x ≠ u → x ≠ v → G.edist u x = G.edist v x) : c u ≠ c v := by
  intro heq
  apply huv
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  by_cases ha : a = c u
  · subst ha
    rw [colorCode_apply, colorCode_apply, colorClassEDist_self, heq, colorClassEDist_self]
  · rw [colorCode_apply, colorCode_apply, colorClassEDist_def, colorClassEDist_def]
    congr 1
    ext d
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hcw, rfl⟩
      have hwu : w ≠ u := fun h ↦ ha (hcw.symm.trans (congrArg c h))
      have hwv : w ≠ v := fun h ↦ ha (hcw.symm.trans ((congrArg c h).trans heq.symm))
      exact ⟨w, hcw, (hdist w hwu hwv).symm⟩
    · rintro ⟨w, hcw, rfl⟩
      have hwu : w ≠ u := fun h ↦ ha (hcw.symm.trans (congrArg c h))
      have hwv : w ≠ v := fun h ↦ ha (hcw.symm.trans ((congrArg c h).trans heq.symm))
      exact ⟨w, hcw, hdist w hwu hwv⟩

/-- On a connected graph, metric twins with equal `ℕ`-valued distances to all third vertices
receive distinct colors under every locating rainbow coloring. -/
theorem IsLocatingRainbowColoring.ne_of_dist_eq {G : SimpleGraph V} (hG : G.Connected)
    {c : V → α} (hc : G.IsLocatingRainbowColoring c) {u v : V} (huv : u ≠ v)
    (hdist : ∀ x : V, x ≠ u → x ≠ v → G.dist u x = G.dist v x) : c u ≠ c v := by
  refine hc.ne_of_edist_eq huv fun x hxu hxv ↦ ?_
  rw [← (hG u x).coe_dist_eq_edist, ← (hG v x).coe_dist_eq_edist, hdist x hxu hxv]

/-- The locating rainbow connection number of any finite complete graph `⊤` equals
`Fintype.card V`. -/
theorem locatingRainbowConnectionNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).locatingRainbowConnectionNumber = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.card_eq_fintype_card] using
      (preconnected_top (V := V)).locatingRainbowConnectionNumber_le_natCard
  · rw [le_locatingRainbowConnectionNumber_iff]
    rintro m ⟨c, hc⟩
    have hinj : Function.Injective c := fun u v huv ↦ by
      by_contra hne
      exact hc.ne_of_edist_eq hne (fun x hxu hxv ↦ by
        rw [edist_top_of_ne hxu.symm, edist_top_of_ne hxv.symm]) huv
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hinj

private lemma surjective_of_isLocatingRainbowColoring_fin_two {G : SimpleGraph V}
    [Nontrivial V] {c : V → Fin 2} (hc : G.IsLocatingRainbowColoring c) :
    Function.Surjective c := by
  intro a
  by_contra ha
  have hnot : ∀ w : V, c w ≠ a := fun w hw ↦ ha ⟨w, hw⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  apply huv
  refine hc.injective_colorCode (funext fun b ↦ ?_)
  by_cases hb : b = a
  · subst hb
    rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range ha,
      colorClassEDist_eq_top_of_notMem_range ha]
  · have hcu : c u = b := by
      have h1 := Fin.val_ne_of_ne (hnot u)
      have h2 := Fin.val_ne_of_ne hb
      exact Fin.ext (by omega)
    have hcv : c v = b := by
      have h1 := Fin.val_ne_of_ne (hnot v)
      have h2 := Fin.val_ne_of_ne hb
      exact Fin.ext (by omega)
    have hcu0 : G.colorClassEDist c u b = 0 := hcu ▸ colorClassEDist_self G c u
    have hcv0 : G.colorClassEDist c v b = 0 := hcv ▸ colorClassEDist_self G c v
    rw [colorCode_apply, colorCode_apply, hcu0, hcv0]

private lemma colorClassDist_diff_le_one_of_adj {G : SimpleGraph V} (hG : G.Connected)
    (c : V → Fin 2) {u v : V} (huv : G.Adj u v) (a : Fin 2) (ha : a ∈ Set.range c) :
    G.colorClassDist c u a ≤ G.colorClassDist c v a + 1 := by
  obtain ⟨w₀, hw₀⟩ := ha
  have hne : (G.dist v '' {w : V | c w = a}).Nonempty := ⟨G.dist v w₀, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hw_dist⟩ := Nat.sInf_mem hne
  rw [← hG.colorClassDist_eq_sInf_dist c v a] at hw_dist
  have hle_u : G.colorClassDist c u a ≤ G.dist u w :=
    ENat.toNat_le_toNat (colorClassEDist_le_edist hw) (edist_ne_top_iff_reachable.mpr (hG u w))
  have htri : G.dist u w ≤ G.dist u v + G.dist v w := hG.dist_triangle
  rw [dist_eq_one_iff_adj.mpr huv, hw_dist] at htri
  omega

/-- Any connected graph admitting a locating rainbow `2`-coloring is acyclic. -/
theorem Connected.isAcyclic_of_isKLocatingRainbowColored_two {G : SimpleGraph V}
    (hG : G.Connected) (h2 : G.IsKLocatingRainbowColored 2) : G.IsAcyclic := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact IsAcyclic.of_subsingleton
  · obtain ⟨c, hc⟩ := h2
    have hsurj : Function.Surjective c := surjective_of_isLocatingRainbowColoring_fin_two hc
    have hdist_inj : Function.Injective (G.colorClassDist c) :=
      hG.injective_colorClassDist_of_isLocatingRainbowColoring hc
    let φ : V → ℤ := fun v ↦
      if c v = 0 then (G.colorClassDist c v 1 : ℤ) else 1 - (G.colorClassDist c v 0 : ℤ)
    have hpos : ∀ v : V, c v = 0 → 1 ≤ G.colorClassDist c v 1 := fun v hv ↦ by
      have hne : c v ≠ 1 := by rw [hv]; decide
      have he := one_le_colorClassEDist_of_ne (G := G) hne
      rw [← hG.coe_colorClassDist_eq_colorClassEDist c v (hsurj 1)] at he
      exact_mod_cast he
    have hpos0 : ∀ v : V, c v = 1 → 1 ≤ G.colorClassDist c v 0 := fun v hv ↦ by
      have hne : c v ≠ 0 := by rw [hv]; decide
      have he := one_le_colorClassEDist_of_ne (G := G) hne
      rw [← hG.coe_colorClassDist_eq_colorClassEDist c v (hsurj 0)] at he
      exact_mod_cast he
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      refine hdist_inj (funext fun a ↦ ?_)
      dsimp only [φ] at huv
      have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      split_ifs at huv with hu hv hv
      · rcases ha01 with rfl | rfl
        · have h0u : G.colorClassDist c u 0 = 0 := by
            rw [colorClassDist_def, ← hu, colorClassEDist_self]; rfl
          have h0v : G.colorClassDist c v 0 = 0 := by
            rw [colorClassDist_def, ← hv, colorClassEDist_self]; rfl
          rw [h0u, h0v]
        · exact Int.ofNat.inj huv
      · exfalso
        have h1 := hpos u hu
        have h2 : c v = 1 := Fin.ext (by have := Fin.val_ne_of_ne hv; omega)
        have h3 := hpos0 v h2
        omega
      · exfalso
        have h1 : c u = 1 := Fin.ext (by have := Fin.val_ne_of_ne hu; omega)
        have h2 := hpos0 u h1
        have h3 := hpos v hv
        omega
      · have hu1 : c u = 1 := Fin.ext (by have := Fin.val_ne_of_ne hu; omega)
        have hv1 : c v = 1 := Fin.ext (by have := Fin.val_ne_of_ne hv; omega)
        rcases ha01 with rfl | rfl
        · omega
        · have h1u : G.colorClassDist c u 1 = 0 := by
            rw [colorClassDist_def, ← hu1, colorClassEDist_self]; rfl
          have h1v : G.colorClassDist c v 1 = 0 := by
            rw [colorClassDist_def, ← hv1, colorClassEDist_self]; rfl
          rw [h1u, h1v]
    have hφ_adj : ∀ {u v : V}, G.Adj u v → φ u - φ v = 1 ∨ φ v - φ u = 1 := by
      intro u v hadj
      dsimp only [φ]
      split_ifs with hu hv hv
      · have hle1 := colorClassDist_diff_le_one_of_adj hG c hadj 1 (hsurj 1)
        have hle2 := colorClassDist_diff_le_one_of_adj hG c hadj.symm 1 (hsurj 1)
        have hne : G.colorClassDist c u 1 ≠ G.colorClassDist c v 1 := by
          intro heq
          apply hadj.ne
          refine hdist_inj (funext fun a ↦ ?_)
          rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
          · have h0u : G.colorClassDist c u 0 = 0 := by
              rw [colorClassDist_def, ← hu, colorClassEDist_self]; rfl
            have h0v : G.colorClassDist c v 0 = 0 := by
              rw [colorClassDist_def, ← hv, colorClassEDist_self]; rfl
            rw [h0u, h0v]
          · exact heq
        omega
      · have hv1 : c v = 1 := Fin.ext (by have := Fin.val_ne_of_ne hv; omega)
        have heu : G.colorClassEDist c u 1 = 1 :=
          colorClassEDist_eq_one_of_adj hadj hv1 (by rw [hu]; decide)
        have hev : G.colorClassEDist c v 0 = 1 :=
          colorClassEDist_eq_one_of_adj hadj.symm hu (by rw [hv1]; decide)
        rw [colorClassDist_def, heu, colorClassDist_def, hev]
        left
        norm_num
      · have hu1 : c u = 1 := Fin.ext (by have := Fin.val_ne_of_ne hu; omega)
        have heu : G.colorClassEDist c u 0 = 1 :=
          colorClassEDist_eq_one_of_adj hadj hv (by rw [hu1]; decide)
        have hev : G.colorClassEDist c v 1 = 1 :=
          colorClassEDist_eq_one_of_adj hadj.symm hu1 (by rw [hv]; decide)
        rw [colorClassDist_def, heu, colorClassDist_def, hev]
        right
        norm_num
      · have hu1 : c u = 1 := Fin.ext (by have := Fin.val_ne_of_ne hu; omega)
        have hv1 : c v = 1 := Fin.ext (by have := Fin.val_ne_of_ne hv; omega)
        have hle1 := colorClassDist_diff_le_one_of_adj hG c hadj 0 (hsurj 0)
        have hle2 := colorClassDist_diff_le_one_of_adj hG c hadj.symm 0 (hsurj 0)
        have hne : G.colorClassDist c u 0 ≠ G.colorClassDist c v 0 := by
          intro heq
          apply hadj.ne
          refine hdist_inj (funext fun a ↦ ?_)
          rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
          · exact heq
          · have h1u : G.colorClassDist c u 1 = 0 := by
              rw [colorClassDist_def, ← hu1, colorClassEDist_self]; rfl
            have h1v : G.colorClassDist c v 1 = 0 := by
              rw [colorClassDist_def, ← hv1, colorClassEDist_self]; rfl
            rw [h1u, h1v]
        omega
    intro u p hp
    classical
    let S : Finset V := p.support.toFinset
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image φ hSne
    have hw : w ∈ p.support := List.mem_toFinset.mp hwS
    let q : G.Walk w w := p.rotate w hw
    have hq : q.IsCycle := hp.rotate hw
    have hsnd_adj : G.Adj w q.snd := q.adj_snd hq.not_nil
    have hpen_adj : G.Adj w q.penultimate := (q.adj_penultimate hq.not_nil).symm
    have hne : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
    have hsnd_mem : q.snd ∈ S := List.mem_toFinset.mpr <|
      (Walk.mem_support_rotate_iff p w hw).mp (q.getVert_mem_support 1)
    have hpen_mem : q.penultimate ∈ S := List.mem_toFinset.mpr <|
      (Walk.mem_support_rotate_iff p w hw).mp (q.getVert_mem_support (q.length - 1))
    have hsnd_le : φ q.snd ≤ φ w := hwmax q.snd hsnd_mem
    have hpen_le : φ q.penultimate ≤ φ w := hwmax q.penultimate hpen_mem
    have hsnd_eq : φ q.snd = φ w - 1 := by
      rcases hφ_adj hsnd_adj with h | h <;> omega
    have hpen_eq : φ q.penultimate = φ w - 1 := by
      rcases hφ_adj hpen_adj with h | h <;> omega
    exact hne (hφ_inj (hsnd_eq.trans hpen_eq.symm))

/-- Every non-acyclic connected graph has locating rainbow connection number at least `3`. -/
theorem Connected.three_le_locatingRainbowConnectionNumber_of_not_isAcyclic {G : SimpleGraph V}
    (hG : G.Connected) (hcyc : ¬ G.IsAcyclic) : 3 ≤ G.locatingRainbowConnectionNumber := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, le_locatingRainbowConnectionNumber_iff]
  intro m hm
  by_contra hlt
  have hm2 : m ≤ 2 := by omega
  exact hcyc (hG.isAcyclic_of_isKLocatingRainbowColored_two (hm.mono hm2))

/-- A finite connected graph with at least `3` vertices has locating rainbow connection number
equal to its order if and only if it is complete. -/
theorem Connected.locatingRainbowConnectionNumber_eq_card_iff_eq_top [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.locatingRainbowConnectionNumber = Fintype.card V ↔ G = ⊤ := by
  refine ⟨fun hcard ↦ ?_, fun htop ↦ htop ▸ locatingRainbowConnectionNumber_top⟩
  by_contra hne_top
  classical
  obtain ⟨r, s, hrs, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
  have hneV : Nonempty V := hG.nonempty
  obtain ⟨u, -, hu_max⟩ := Finset.univ.exists_max_image (G.dist r) Finset.univ_nonempty
  have hdist_rs : 2 ≤ G.dist r s := hG.one_lt_dist_of_ne_of_not_adj hrs hnadj
  have hdist_ru : 2 ≤ G.dist r u := hdist_rs.trans (hu_max s (Finset.mem_univ s))
  have hru : r ≠ u := fun h ↦ by subst h; simp at hdist_ru
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist r u
  have hp_not_nil : ¬ p.Nil := by
    intro hnil
    rw [hnil.eq, dist_self] at hdist_ru
    omega
  let w : V := p.penultimate
  have hwu : G.Adj w u := p.adj_penultimate hp_not_nil
  have hwu_ne : w ≠ u := hwu.ne
  have hdist_rw : G.dist r w = G.dist r u - 1 := by
    have h1 : G.dist r w ≤ G.dist r u - 1 := by
      have hpdrop : p.dropLast.length = p.length - 1 := by
        rw [← p.concat_dropLast hwu, Walk.length_concat]
        simp
      exact (dist_le p.dropLast).trans_eq (by rw [hpdrop, hp_len])
    have h2 : G.dist r u ≤ G.dist r w + 1 := by
      calc G.dist r u ≤ G.dist r w + G.dist w u := hG.dist_triangle
        _ = G.dist r w + 1 := by rw [dist_eq_one_iff_adj.mpr hwu]
    omega
  have hrw_ne : r ≠ w := fun h ↦ by
    rw [← h, dist_self] at hdist_rw
    omega
  let S : Set V := ({u}ᶜ : Set V)
  let r' : S := ⟨r, hru⟩
  have hG'_conn : (G.induce S).Connected := by
    refine connected_iff _ |>.mpr ⟨fun a b ↦ ?_, ⟨r'⟩⟩
    have hreach : ∀ z : S, (G.induce S).Reachable r' z := fun z ↦ by
      obtain ⟨q, -, hqlen⟩ := hG.exists_path_of_dist r z.val
      have hu_not_mem : u ∉ q.support := by
        intro huq
        have hdecomp := q.take_spec huq
        have hlen_sum : q.length = (q.takeUntil u huq).length + (q.dropUntil u huq).length := by
          conv_lhs => rw [← hdecomp, Walk.length_append]
        have htake : G.dist r u ≤ (q.takeUntil u huq).length := dist_le _
        have hdrop : 1 ≤ (q.dropUntil u huq).length :=
          (hG.pos_dist_of_ne (Ne.symm z.property)).trans_le (dist_le _)
        have hzle := hu_max z.val (Finset.mem_univ z.val)
        omega
      have hmem : ∀ x ∈ q.support, x ∈ S := fun x hx hx_eq ↦ hu_not_mem (hx_eq ▸ hx)
      exact ⟨(q.induce S hmem).copy rfl rfl⟩
    exact (hreach a).symm.trans (hreach b)
  let c : V → S := fun x ↦ if hx : x = u then ⟨w, hwu_ne⟩ else ⟨x, hx⟩
  have hc_inj_compl : ∀ {x y : V}, x ≠ u → y ≠ u → c x = c y → x = y := fun {x y} hx hy hxy ↦ by
    dsimp only [c] at hxy
    split_ifs at hxy with h1
    · exact absurd h1 hx
    · exact Subtype.mk.inj hxy
  have hc_rb : G.IsRainbowVertexColoring c := by
    rw [isRainbowVertexColoring_iff]
    intro x y hxy
    by_cases hxu : x = u
    · subst x
      obtain ⟨q, hq_path⟩ := hG.exists_isPath u y
      refine ⟨q, hq_path, ?_⟩
      rw [Walk.isRainbowVertex_iff]
      have hu_not_int : u ∉ q.internalVertices := fun hu_mem ↦ by
        have hu_tail : u ∈ q.support.tail := List.mem_of_mem_dropLast hu_mem
        have hcons : q.support = u :: q.support.tail := q.cons_tail_support.symm
        have hnodup := hq_path.support_nodup
        rw [hcons, List.nodup_cons] at hnodup
        exact hnodup.1 hu_tail
      have hnodup_int : q.internalVertices.Nodup :=
        hq_path.support_nodup.tail.sublist (List.dropLast_sublist _)
      exact (List.nodup_map_iff_inj_on hnodup_int).mpr fun a ha b hb hab ↦
        hc_inj_compl (fun h ↦ hu_not_int (h ▸ ha)) (fun h ↦ hu_not_int (h ▸ hb)) hab
    · by_cases hyu : y = u
      · subst y
        obtain ⟨q, hq_path⟩ := hG.exists_isPath u x
        refine ⟨q.reverse, hq_path.reverse, ?_⟩
        rw [Walk.isRainbowVertex_reverse_iff, Walk.isRainbowVertex_iff]
        have hu_not_int : u ∉ q.internalVertices := fun hu_mem ↦ by
          have hu_tail : u ∈ q.support.tail := List.mem_of_mem_dropLast hu_mem
          have hcons : q.support = u :: q.support.tail := q.cons_tail_support.symm
          have hnodup := hq_path.support_nodup
          rw [hcons, List.nodup_cons] at hnodup
          exact hnodup.1 hu_tail
        have hnodup_int : q.internalVertices.Nodup :=
          hq_path.support_nodup.tail.sublist (List.dropLast_sublist _)
        exact (List.nodup_map_iff_inj_on hnodup_int).mpr fun a ha b hb hab ↦
          hc_inj_compl (fun h ↦ hu_not_int (h ▸ ha)) (fun h ↦ hu_not_int (h ▸ hb)) hab
      · have hxS : x ∈ S := hxu
        have hyS : y ∈ S := hyu
        obtain ⟨q', hq'_path⟩ := hG'_conn.exists_isPath ⟨x, hxS⟩ ⟨y, hyS⟩
        let q := q'.map (Embedding.induce (G := G) S).toHom
        have hq_path : q.IsPath := hq'_path.map (Embedding.induce (G := G) S).injective
        have hu_not_int : u ∉ q.internalVertices := fun hu_mem ↦ by
          dsimp only [q] at hu_mem
          rw [Walk.internalVertices_map, List.mem_map] at hu_mem
          obtain ⟨a', -, ha'⟩ := hu_mem
          exact a'.property ha'
        have hnodup_int : q.internalVertices.Nodup :=
          hq_path.support_nodup.tail.sublist (List.dropLast_sublist _)
        have hq_rb : q.IsRainbowVertex c := by
          rw [Walk.isRainbowVertex_iff]
          exact (List.nodup_map_iff_inj_on hnodup_int).mpr fun a ha b hb hab ↦
            hc_inj_compl (fun h ↦ hu_not_int (h ▸ ha)) (fun h ↦ hu_not_int (h ▸ hb)) hab
        exact ⟨q, hq_path, hq_rb⟩
  have hc_colorCode_singleton : ∀ (z : S) (v : V), z.val ≠ w →
      G.colorCode c v z = G.edist v z.val := fun z v hzw ↦ by
    rw [colorCode_apply, colorClassEDist_def]
    have hset : {x : V | c x = z} = {z.val} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · dsimp only [c] at hx
        split_ifs at hx
        · exact (hzw (congrArg Subtype.val hx).symm).elim
        · exact congrArg Subtype.val hx
      · subst hx
        dsimp only [c]
        split_ifs with h1
        · exact (z.property h1).elim
        · rfl
    rw [hset, Set.image_singleton, csInf_singleton]
  have hc_inj_code : Function.Injective (G.colorCode c) := by
    intro x y hcode
    by_contra hxy
    by_cases hxu : x = u
    · by_cases hyw : y = w
      · have hcode_r := congrFun hcode r'
        rw [hxu, hyw, hc_colorCode_singleton r' u hrw_ne,
          hc_colorCode_singleton r' w hrw_ne] at hcode_r
        have heq_ed : G.edist r u = G.edist r w := by
          rw [edist_comm (u := r) (v := u), edist_comm (u := r) (v := w)]
          exact hcode_r
        have heq_dist : G.dist r u = G.dist r w := Nat.cast_injective <| by
          rw [(hG r u).coe_dist_eq_edist, (hG r w).coe_dist_eq_edist, heq_ed]
        omega
      · have hyu : y ≠ u := fun h ↦ hxy (hxu.trans h.symm)
        have hcode_y := congrFun hcode ⟨y, hyu⟩
        rw [hxu, hc_colorCode_singleton ⟨y, hyu⟩ u hyw,
          hc_colorCode_singleton ⟨y, hyu⟩ y hyw, edist_self, edist_eq_zero_iff] at hcode_y
        exact hxy (hxu.trans hcode_y)
    · by_cases hxw : x = w
      · by_cases hyu : y = u
        · have hcode_r := congrFun hcode r'
          rw [hxw, hyu, hc_colorCode_singleton r' w hrw_ne,
            hc_colorCode_singleton r' u hrw_ne] at hcode_r
          have heq_ed : G.edist r w = G.edist r u := by
            rw [edist_comm (u := r) (v := w), edist_comm (u := r) (v := u)]
            exact hcode_r
          have heq_dist : G.dist r w = G.dist r u := Nat.cast_injective <| by
            rw [(hG r w).coe_dist_eq_edist, (hG r u).coe_dist_eq_edist, heq_ed]
          omega
        · have hyw : y ≠ w := fun h ↦ hxy (hxw.trans h.symm)
          have hcode_y := congrFun hcode ⟨y, hyu⟩
          rw [hc_colorCode_singleton ⟨y, hyu⟩ x hyw, hc_colorCode_singleton ⟨y, hyu⟩ y hyw,
            edist_self, edist_eq_zero_iff] at hcode_y
          exact hxy hcode_y
      · have hcode_x := congrFun hcode ⟨x, hxu⟩
        rw [hc_colorCode_singleton ⟨x, hxu⟩ x hxw, hc_colorCode_singleton ⟨x, hxu⟩ y hxw,
          edist_self, eq_comm, edist_eq_zero_iff] at hcode_x
        exact hxy hcode_x.symm
  have hcol : G.IsKLocatingRainbowColored (Fintype.card S) :=
    IsLocatingRainbowColoring.isKLocatingRainbowColored ⟨hc_rb, hc_inj_code⟩
  have hcardS : Fintype.card S = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x = u} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl]
    simp
  have hle : G.locatingRainbowConnectionNumber ≤ (Fintype.card V - 1 : ℕ) :=
    hcardS ▸ hcol.locatingRainbowConnectionNumber_le
  rw [hcard, Nat.cast_le] at hle
  omega

/-- Isomorphism characterization of `G.locatingRainbowConnectionNumber = Fintype.card V` for
finite connected graphs with at least `3` vertices. -/
theorem Connected.locatingRainbowConnectionNumber_eq_card_iff_iso_top [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.locatingRainbowConnectionNumber = Fintype.card V ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [hG.locatingRainbowConnectionNumber_eq_card_iff_eq_top hn]
  refine ⟨fun htop ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · subst htop
    let f := Fintype.equivFin V
    exact ⟨{ toEquiv := f, map_rel_iff' := fun {a b} ↦ by simp [f.injective.ne_iff] }⟩
  · ext u v
    refine ⟨Adj.ne, fun huv ↦ ?_⟩
    exact e.map_rel_iff.mp ((top_adj (e u) (e v)).mpr (e.injective.ne huv))

/-- Diameter upper bound on the order of a finite connected `r`-locating-rainbow colored graph
with at least `3` vertices: `Fintype.card V ≤ r * G.diam ^ (r - 1)`. -/
theorem Connected.card_le_mul_diam_pow_of_isKLocatingRainbowColored [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {r : ℕ}
    (hr : G.IsKLocatingRainbowColored r) : Fintype.card V ≤ r * G.diam ^ (r - 1) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos_r : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    exact not_isEmpty_of_nonempty V (isKLocatingRainbowColored_zero_iff.mp hr)
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  subst hr'
  obtain ⟨c, hc⟩ := hr
  have hdiam_ne : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hG
  have hdiam_pos : 0 < G.diam := Nat.pos_of_ne_zero hdiam_ne
  have hediam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hdist_lt : ∀ v (j : Fin r'),
      G.colorClassDist c v ((c v).succAbove j) - 1 < G.diam := by
    intro v j
    set a := (c v).succAbove j
    by_cases ha : a ∈ Set.range c
    · obtain ⟨w, hw⟩ := ha
      have hle_ed : G.colorClassEDist c v a ≤ G.edist v w := colorClassEDist_le_edist hw
      have hle_dist : G.colorClassDist c v a ≤ G.dist v w :=
        ENat.toNat_le_toNat hle_ed (edist_ne_top_iff_reachable.mpr (hG v w))
      have hle_diam : G.colorClassDist c v a ≤ G.diam :=
        hle_dist.trans (dist_le_diam hediam_ne)
      have h1 : 1 ≤ G.colorClassDist c v a := by
        have he1 := one_le_colorClassEDist_of_ne (G := G) (Fin.succAbove_ne (c v) j).symm
        rw [← hG.coe_colorClassDist_eq_colorClassEDist c v ⟨w, hw⟩] at he1
        exact_mod_cast he1
      omega
    · have hemp : {u : V | c u = a} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ha ⟨u, hu⟩
      rw [colorClassDist_def, colorClassEDist_eq_top_of_empty hemp, ENat.toNat_top]
      simpa using hdiam_pos
  let ψ : V → Fin (r' + 1) × (Fin r' → Fin G.diam) := fun v ↦
    (c v, fun j ↦ ⟨G.colorClassDist c v ((c v).succAbove j) - 1, hdist_lt v j⟩)
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    have hcu : c u = c v := congrArg Prod.fst huv
    have hfun : (fun j ↦ (⟨G.colorClassDist c u ((c u).succAbove j) - 1, hdist_lt u j⟩ :
        Fin G.diam)) =
        fun j ↦ ⟨G.colorClassDist c v ((c v).succAbove j) - 1, hdist_lt v j⟩ :=
      congrArg Prod.snd huv
    refine hc.injective_colorCode (funext fun a ↦ ?_)
    by_cases ha_eq : a = c u
    · subst ha_eq
      rw [colorCode_apply, colorCode_apply, colorClassEDist_self, hcu, colorClassEDist_self]
    · by_cases ha_range : a ∈ Set.range c
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ha_eq
        have hj_val := congrArg Fin.val (congrFun hfun j)
        dsimp only at hj_val
        rw [← hcu, hj] at hj_val
        have h1u : 1 ≤ G.colorClassDist c u a := by
          have he := one_le_colorClassEDist_of_ne (G := G) (Ne.symm ha_eq)
          rw [← hG.coe_colorClassDist_eq_colorClassEDist c u ha_range] at he
          exact_mod_cast he
        have h1v : 1 ≤ G.colorClassDist c v a := by
          have he := one_le_colorClassEDist_of_ne (G := G) (hcu ▸ Ne.symm ha_eq)
          rw [← hG.coe_colorClassDist_eq_colorClassEDist c v ha_range] at he
          exact_mod_cast he
        have hduv : G.colorClassDist c u a = G.colorClassDist c v a := by omega
        rw [colorCode_apply, colorCode_apply, ← hG.coe_colorClassDist_eq_colorClassEDist c u
          ha_range, ← hG.coe_colorClassDist_eq_colorClassEDist c v ha_range, hduv]
      · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range ha_range,
          colorClassEDist_eq_top_of_notMem_range ha_range]
  have hle : Fintype.card V ≤ (r' + 1) * G.diam ^ r' := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using
      Fintype.card_le_of_injective ψ hψ_inj
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hle

/-- Diameter upper bound on the order of a finite connected graph in terms of its locating rainbow
connection number: if `G.locatingRainbowConnectionNumber = r` and `3 ≤ Fintype.card V`, then
`Fintype.card V ≤ r * G.diam ^ (r - 1)`. -/
theorem Connected.card_le_mul_diam_pow_of_locatingRainbowConnectionNumber_eq [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {r : ℕ}
    (hr : G.locatingRainbowConnectionNumber = r) : Fintype.card V ≤ r * G.diam ^ (r - 1) :=
  hG.card_le_mul_diam_pow_of_isKLocatingRainbowColored hn
    (locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored.mp hr.le)

end FoundationalTheorems

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- `K₃` (`⊤ : SimpleGraph (Fin 3)`) has locating rainbow connection number `3`. -/
theorem locatingRainbowConnectionNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).locatingRainbowConnectionNumber = 3 := by
  rw [locatingRainbowConnectionNumber_top, Fintype.card_fin]
  rfl

/-- `P₃` (`pathGraph 3`) has locating rainbow connection number `2`. -/
theorem locatingRainbowConnectionNumber_pathGraph_three :
    (pathGraph 3).locatingRainbowConnectionNumber = 2 := by
  have h2 : (2 : ℕ∞) ≤ (pathGraph 3).locatingRainbowConnectionNumber :=
    two_le_locatingRainbowConnectionNumber_of_nontrivial _
  have h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [pathGraph_adj]
  have hn02 : ¬ (pathGraph 3).Adj (0 : Fin 3) 2 := by simp [pathGraph_adj]
  have hdiam : (pathGraph 3).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    · simp
    · exact (edist_le h01.toWalk).trans (by simp)
    · exact (edist_le (Walk.cons h01 h12.toWalk)).trans (by simp)
    · exact (edist_le h01.symm.toWalk).trans (by simp)
    · simp
    · exact (edist_le h12.toWalk).trans (by simp)
    · exact (edist_le (Walk.cons h01 h12.toWalk).reverse).trans (by simp)
    · exact (edist_le h12.symm.toWalk).trans (by simp)
    · simp
  let c : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  have hset1 : {w : Fin 3 | c w = 1} = {2} := by
    ext w
    fin_cases w <;> simp [c]
  have hcol : (pathGraph 3).IsKLocatingRainbowColored 2 := by
    refine ⟨c, isRainbowVertexColoring_of_ediam_le_two hdiam c, fun u v huv ↦ ?_⟩
    have hc_eq : c u = c v := by
      have h0 : (pathGraph 3).colorClassEDist c v (c u) = 0 := by
        simpa [colorCode_apply] using (congrFun huv (c u)).symm
      exact (colorClassEDist_eq_zero_iff.mp h0).symm
    have h1 : (pathGraph 3).edist u 2 = (pathGraph 3).edist v 2 := by
      have hcon := congrFun huv 1
      simpa only [colorCode_apply, colorClassEDist_def, hset1, Set.image_singleton,
        csInf_singleton] using hcon
    fin_cases u <;> fin_cases v <;> first
    | rfl
    | (dsimp only [c] at hc_eq; exact absurd hc_eq (by decide))
    | exact absurd (edist_eq_one_iff_adj.mp (h1.trans (edist_eq_one_iff_adj.mpr h12))) hn02
    | exact absurd (edist_eq_one_iff_adj.mp (h1.symm.trans (edist_eq_one_iff_adj.mpr h12))) hn02
  exact le_antisymm hcol.locatingRainbowConnectionNumber_le h2

/-- `C₄` (`cycleGraph 4`) has locating rainbow connection number `3`. -/
theorem locatingRainbowConnectionNumber_cycleGraph_four :
    (cycleGraph 4).locatingRainbowConnectionNumber = 3 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hnot_acyc : ¬ (cycleGraph 4).IsAcyclic := fun h ↦
    h (cycleGraph.cycle 1) cycleGraph.isCycle_cycle
  have h3 : (3 : ℕ∞) ≤ (cycleGraph 4).locatingRainbowConnectionNumber :=
    hconn.three_le_locatingRainbowConnectionNumber_of_not_isAcyclic hnot_acyc
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  have h30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by decide
  have hn02 : ¬ (cycleGraph 4).Adj (0 : Fin 4) 2 := by decide
  have hdiam : (cycleGraph 4).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    · simp
    · exact (edist_le h01.toWalk).trans (by simp)
    · exact (edist_le (Walk.cons h01 h12.toWalk)).trans (by simp)
    · exact (edist_le h30.symm.toWalk).trans (by simp)
    · exact (edist_le h01.symm.toWalk).trans (by simp)
    · simp
    · exact (edist_le h12.toWalk).trans (by simp)
    · exact (edist_le (Walk.cons h12 h23.toWalk)).trans (by simp)
    · exact (edist_le (Walk.cons h01 h12.toWalk).reverse).trans (by simp)
    · exact (edist_le h12.symm.toWalk).trans (by simp)
    · simp
    · exact (edist_le h23.toWalk).trans (by simp)
    · exact (edist_le h30.toWalk).trans (by simp)
    · exact (edist_le (Walk.cons h12 h23.toWalk).reverse).trans (by simp)
    · exact (edist_le h23.symm.toWalk).trans (by simp)
    · simp
  let c : Fin 4 → Fin 3 := fun i ↦
    if i = 0 ∨ i = 1 then 0 else if i = 2 then 1 else 2
  have hset1 : {w : Fin 4 | c w = 1} = {2} := by
    ext w
    fin_cases w <;> simp [c]
  have hcol : (cycleGraph 4).IsKLocatingRainbowColored 3 := by
    refine ⟨c, isRainbowVertexColoring_of_ediam_le_two hdiam c, fun u v huv ↦ ?_⟩
    have hc_eq : c u = c v := by
      have h0 : (cycleGraph 4).colorClassEDist c v (c u) = 0 := by
        simpa [colorCode_apply] using (congrFun huv (c u)).symm
      exact (colorClassEDist_eq_zero_iff.mp h0).symm
    have h1 : (cycleGraph 4).edist u 2 = (cycleGraph 4).edist v 2 := by
      have hcon := congrFun huv 1
      simpa only [colorCode_apply, colorClassEDist_def, hset1, Set.image_singleton,
        csInf_singleton] using hcon
    fin_cases u <;> fin_cases v <;> first
    | rfl
    | (dsimp only [c] at hc_eq; exact absurd hc_eq (by decide))
    | exact absurd (edist_eq_one_iff_adj.mp (h1.trans (edist_eq_one_iff_adj.mpr h12))) hn02
    | exact absurd (edist_eq_one_iff_adj.mp (h1.symm.trans (edist_eq_one_iff_adj.mpr h12))) hn02
  exact le_antisymm hcol.locatingRainbowConnectionNumber_le h3

/-- The edgeless graph on `Fin 3` has locating rainbow connection number `⊤`. -/
theorem locatingRainbowConnectionNumber_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).locatingRainbowConnectionNumber = ⊤ :=
  locatingRainbowConnectionNumber_eq_top_of_not_preconnected not_preconnected_bot

/-- `P₃` separates all three invariants `rvc(P₃) = 1 < rvc_L(P₃) = 2 < χ_L(P₃) = 3` on a
nontrivial finite graph. -/
theorem exists_nontrivial_locatingRainbowConnection_separation :
    Nontrivial (Fin 3) ∧
      (pathGraph 3).rainbowVertexConnectionNumber = 1 ∧
      (pathGraph 3).locatingRainbowConnectionNumber = 2 ∧
      (pathGraph 3).locatingChromaticNumber = 3 :=
  ⟨inferInstance, rainbowVertexConnectionNumber_pathGraph_three,
    locatingRainbowConnectionNumber_pathGraph_three,
    locatingChromaticNumber_pathGraph (by decide)⟩

end Witnesses

end SimpleGraph
