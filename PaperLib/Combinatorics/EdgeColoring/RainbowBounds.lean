module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Structural Lower Bounds for the Rainbow Connection Number

This module develops structural lower bounds for the rainbow connection number $\mathrm{rc}(G)$
(`SimpleGraph.rainbowConnectionNumber`) on top of
`PaperLib.Combinatorics.EdgeColoring.RainbowConnection` and Mathlib's
`SimpleGraph.EdgeLabeling` and `SimpleGraph.starGraph`:

1. **Symmetric edge-coloring constructor (`SimpleGraph.EdgeLabeling.ofSym2`)**: restricts any
   function `Sym2 V → α` on unordered vertex pairs to a `G.EdgeLabeling α`, with `_def`,
   `@[simp, grind =]` evaluation lemmas, and the equivalence
   `SimpleGraph.isKRainbowConnected_iff_exists_sym2` for `0 < k`.
2. **Two-edge rainbow walks and palette-size length bound**: characterizes rainbow $2$-edge walks
   (`SimpleGraph.Walk.isRainbow_cons_toWalk_iff`) and bounds rainbow walk length by palette
   cardinality (`SimpleGraph.Walk.IsRainbow.length_le_card_of_fintype`).
3. **Two-color common-neighbor forcing**: in any rainbow-connected coloring using at most $2$
   colors (in particular `Fin 2`), every pair of distinct non-adjacent vertices admits a common
   neighbor whose two incident edges receive distinct colors
   (`SimpleGraph.IsRainbowConnectedColoring.exists_common_adj_of_card_le_two`,
   `SimpleGraph.IsRainbowConnectedColoring.exists_common_adj_of_fin_two`).
4. **Unique-neighbor (pendant) lower bounds in `ℕ∞`**: any two distinct pendant vertices sharing a
   unique neighbor `w` must have distinctly colored pendant edges
   (`SimpleGraph.IsRainbowConnectedColoring.ne_of_unique_adj`), yielding the cardinality lower
   bounds `SimpleGraph.encard_le_rainbowConnectionNumber_of_unique_adj`,
   `SimpleGraph.ncard_le_rainbowConnectionNumber_of_unique_adj`,
   `SimpleGraph.ncard_le_rainbowConnectionNumber_of_unique_adj_of_finite`, and
   `SimpleGraph.card_le_rainbowConnectionNumber_of_unique_adj`.
5. **Unique-common-neighbor triple lower bound**: three pairwise distinct, pairwise non-adjacent
   vertices whose pairwise common neighbors all equal a single vertex `w` obstruct
   $2$-rainbow-connectedness (`SimpleGraph.not_isKRainbowConnected_two_of_unique_common_adj`) and
   force `(3 : ℕ∞) ≤ G.rainbowConnectionNumber`
   (`SimpleGraph.three_le_rainbowConnectionNumber_of_unique_common_adj`).
6. **Exact star-graph evaluation and `[Nontrivial]` tightness witnesses**: proves
   `(starGraph r).rainbowConnectionNumber = ({r}ᶜ : Set V).encard` for arbitrary vertex types
   (`SimpleGraph.rainbowConnectionNumber_starGraph`), specializes to finite and `Fin (n + 1)`
   stars, and verifies tightness on $K_{1, 3}$ (`starGraph (0 : Fin 4)`, $\mathrm{rc} = 3$) and on
   the countable infinite star (`starGraph (0 : ℕ)`, $\mathrm{rc} = \top$).

## Main declarations

- `SimpleGraph.EdgeLabeling.ofSym2`, `SimpleGraph.EdgeLabeling.ofSym2_apply`,
  `SimpleGraph.EdgeLabeling.ofSym2_get`
- `SimpleGraph.Walk.isRainbow_cons_toWalk_iff`,
  `SimpleGraph.Walk.IsRainbow.length_le_card_of_fintype`
- `SimpleGraph.isKRainbowConnected_iff_exists_sym2`,
  `SimpleGraph.add_one_le_rainbowConnectionNumber_iff`
- `SimpleGraph.IsRainbowConnectedColoring.exists_common_adj_of_card_le_two`,
  `SimpleGraph.IsRainbowConnectedColoring.exists_common_adj_of_fin_two`
- `SimpleGraph.IsRainbowConnectedColoring.ne_of_unique_adj`,
  `SimpleGraph.IsRainbowConnectedColoring.encard_le_card_of_unique_adj`,
  `SimpleGraph.encard_le_rainbowConnectionNumber_of_unique_adj`,
  `SimpleGraph.ncard_le_rainbowConnectionNumber_of_unique_adj`,
  `SimpleGraph.ncard_le_rainbowConnectionNumber_of_unique_adj_of_finite`,
  `SimpleGraph.card_le_rainbowConnectionNumber_of_unique_adj`
- `SimpleGraph.not_isKRainbowConnected_two_of_unique_common_adj`,
  `SimpleGraph.three_le_rainbowConnectionNumber_of_unique_common_adj`
- `SimpleGraph.rainbowConnectionNumber_starGraph`,
  `SimpleGraph.rainbowConnectionNumber_starGraph_of_fintype`,
  `SimpleGraph.rainbowConnectionNumber_starGraph_fin`,
  `SimpleGraph.not_isKRainbowConnected_starGraph_fin_four_two`,
  `SimpleGraph.isKRainbowConnected_starGraph_fin_four_three`,
  `SimpleGraph.rainbowConnectionNumber_starGraph_fin_four`,
  `SimpleGraph.rainbowConnectionNumber_starGraph_nat`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Symmetric Edge-Coloring Constructor -/

namespace EdgeLabeling

section OfSym2

variable {V V' α β : Type*}

/-- Restrict a coloring `c₀ : Sym2 V → α` of unordered vertex pairs to an edge labeling of `G`. -/
def ofSym2 (G : SimpleGraph V) (c₀ : Sym2 V → α) : G.EdgeLabeling α :=
  fun e ↦ c₀ e.val

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.ofSym2`. -/
lemma ofSym2_def (G : SimpleGraph V) (c₀ : Sym2 V → α) :
    ofSym2 G c₀ = fun e ↦ c₀ e.val := rfl

@[simp, grind =]
theorem ofSym2_apply (G : SimpleGraph V) (c₀ : Sym2 V → α) (e : G.edgeSet) :
    ofSym2 G c₀ e = c₀ e.val := rfl

@[simp, grind =]
theorem ofSym2_get (G : SimpleGraph V) (c₀ : Sym2 V → α) {u v : V} (h : G.Adj u v) :
    (ofSym2 G c₀).get u v h = c₀ s(u, v) := rfl

@[simp]
theorem ofSym2_compRight (G : SimpleGraph V) (c₀ : Sym2 V → α) (f : α → β) :
    (ofSym2 G c₀).compRight f = ofSym2 G (f ∘ c₀) := rfl

@[simp]
theorem ofSym2_pullback {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G →g G')
    (c₀ : Sym2 V' → α) :
    (ofSym2 G' c₀).pullback f = ofSym2 G (c₀ ∘ Sym2.map f) := rfl

end OfSym2

end EdgeLabeling

/-! ### Two-Edge Rainbow Walks and Palette-Size Length Bound -/

namespace Walk

section LengthBound

variable {V α : Type*} {G : SimpleGraph V}

/-- A $2$-edge walk `u - w - v` is rainbow under `c` if and only if its two edges receive distinct
colors. -/
theorem isRainbow_cons_toWalk_iff {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v)
    (c : G.EdgeLabeling α) :
    (Walk.cons h₁ h₂.toWalk).IsRainbow c ↔ c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  change (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsRainbow c ↔ _
  simp

/-- The length of any rainbow walk under a finite color palette `α` is at most
`Fintype.card α`. -/
theorem IsRainbow.length_le_card_of_fintype [Fintype α] {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} (hp : p.IsRainbow c) : p.length ≤ Fintype.card α := by
  have hlen : (p.edgeList.map (c ·)).length ≤ Fintype.card α :=
    (Walk.isRainbow_iff.mp hp).length_le_card
  simpa using hlen

end LengthBound

end Walk

/-! ### Symmetric Characterization and Lower-Bound Thresholds -/

section Thresholds

variable {V : Type*} {G : SimpleGraph V}

/-- For a positive color budget `0 < k`, a graph is `k`-rainbow-connected if and only if it admits
a rainbow-connected edge labeling induced by a map `Sym2 V → Fin k` on all unordered vertex
pairs. -/
theorem isKRainbowConnected_iff_exists_sym2 {k : ℕ} (hk : 0 < k) :
    G.IsKRainbowConnected k ↔
      ∃ c₀ : Sym2 V → Fin k, G.IsRainbowConnectedColoring (EdgeLabeling.ofSym2 G c₀) := by
  rw [isKRainbowConnected_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c₀, hc₀⟩ ↦ ⟨EdgeLabeling.ofSym2 G c₀, hc₀⟩⟩
  classical
  let c₀ : Sym2 V → Fin k := fun e ↦ if he : e ∈ G.edgeSet then c ⟨e, he⟩ else ⟨0, hk⟩
  refine ⟨c₀, ?_⟩
  have hEq : EdgeLabeling.ofSym2 G c₀ = c := by
    funext ⟨e, he⟩
    simp [c₀, he]
  rwa [hEq]

/-- Lower-bound threshold characterization: `(k : ℕ∞) + 1 ≤ G.rainbowConnectionNumber` if and only
if `G` is not `k`-rainbow-connected. -/
theorem add_one_le_rainbowConnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) + 1 ≤ G.rainbowConnectionNumber ↔ ¬ G.IsKRainbowConnected k := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    rainbowConnectionNumber_le_iff_isKRainbowConnected]

/-- If `G` is not `k`-rainbow-connected, then `(k : ℕ∞) + 1 ≤ G.rainbowConnectionNumber`. -/
theorem add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected {k : ℕ}
    (h : ¬ G.IsKRainbowConnected k) : (k : ℕ∞) + 1 ≤ G.rainbowConnectionNumber :=
  add_one_le_rainbowConnectionNumber_iff.mpr h

end Thresholds

/-! ### Two-Color Common-Neighbor Forcing -/

section TwoColorForcing

variable {V α : Type*} {G : SimpleGraph V}

/-- Under any rainbow-connected edge labeling with at most `2` colors, every pair of distinct
non-adjacent vertices has a common neighbor whose two incident edges receive distinct colors. -/
theorem IsRainbowConnectedColoring.exists_common_adj_of_card_le_two [Fintype α]
    {c : G.EdgeLabeling α} (hc : G.IsRainbowConnectedColoring c) (hcard : Fintype.card α ≤ 2)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc huv
  have hlen : p.length ≤ 2 := hp.length_le_card_of_fintype.trans hcard
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ h₁ q =>
    cases q with
    | nil => exact (hnadj h₁).elim
    | cons h₂ r =>
      cases r with
      | nil =>
        exact ⟨w, h₁, h₂, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mp hp⟩
      | cons _ _ =>
        simp at hlen

/-- Under a rainbow-connected `Fin 2`-coloring of `G`, every pair of distinct non-adjacent vertices
has a common neighbor `w` whose edges to `u` and `v` receive distinct colors. -/
theorem IsRainbowConnectedColoring.exists_common_adj_of_fin_two
    {c : G.EdgeLabeling (Fin 2)} (hc : G.IsRainbowConnectedColoring c)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ :=
  hc.exists_common_adj_of_card_le_two (by simp) huv hnadj

end TwoColorForcing

/-! ### Unique-Neighbor (Pendant) Lower Bounds -/

section UniqueNeighbor

variable {V α : Type*} {G : SimpleGraph V}

private lemma mem_edgeList_of_unique_adj {u v w : V} (p : G.Walk u v) (huv : u ≠ v)
    (h : G.Adj u w) (huniq : ∀ z, G.Adj u z → z = w) :
    ⟨s(u, w), h⟩ ∈ p.edgeList := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons ha _ =>
    obtain rfl := huniq _ ha
    simp

/-- In any rainbow-connected coloring of `G`, two distinct pendant vertices `u₁ ≠ u₂` sharing the
same unique neighbor `w` must have distinctly colored incident edges `{u₁, w}` and `{u₂, w}`. -/
theorem IsRainbowConnectedColoring.ne_of_unique_adj {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) {w u₁ u₂ : V} (hu : u₁ ≠ u₂)
    (h₁ : G.Adj u₁ w) (h₂ : G.Adj u₂ w)
    (huniq₁ : ∀ z, G.Adj u₁ z → z = w) (huniq₂ : ∀ z, G.Adj u₂ z → z = w) :
    c ⟨s(u₁, w), h₁⟩ ≠ c ⟨s(u₂, w), h₂⟩ := by
  obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc hu
  cases p with
  | nil => exact (hu rfl).elim
  | cons ha q =>
    obtain rfl := (huniq₁ _ ha).symm
    have hnotmem : c ⟨s(u₁, w), h₁⟩ ∉ q.edgeList.map (c ·) :=
      ((Walk.isRainbow_cons h₁ q c).mp hp).1
    have hmemRev : ⟨s(u₂, w), h₂⟩ ∈ q.reverse.edgeList :=
      mem_edgeList_of_unique_adj q.reverse (G.ne_of_adj h₂) h₂ huniq₂
    have hmem : ⟨s(u₂, w), h₂⟩ ∈ q.edgeList := by
      rw [Walk.edgeList_reverse, List.mem_reverse] at hmemRev
      exact hmemRev
    intro heq
    exact hnotmem (heq ▸ List.mem_map_of_mem hmem)

/-- Under any rainbow-connected coloring `c : G.EdgeLabeling α`, the extended cardinality of any
set `S` of vertices whose unique neighbor is `w` is bounded above by `ENat.card α`. -/
theorem IsRainbowConnectedColoring.encard_le_card_of_unique_adj {c : G.EdgeLabeling α}
    (hc : G.IsRainbowConnectedColoring c) {w : V} {S : Set V}
    (huniq : ∀ u ∈ S, G.Adj u w ∧ ∀ z, G.Adj u z → z = w) :
    S.encard ≤ ENat.card α := by
  let f : S → α := fun u ↦ c ⟨s(u.val, w), (huniq u.val u.property).1⟩
  have hf : Function.Injective f := by
    intro u₁ u₂ hEq
    by_contra hne
    have hu : u₁.val ≠ u₂.val := fun h ↦ hne (Subtype.ext h)
    exact hc.ne_of_unique_adj hu (huniq u₁.val u₁.property).1 (huniq u₂.val u₂.property).1
      (huniq u₁.val u₁.property).2 (huniq u₂.val u₂.property).2 hEq
  rw [← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hf

/-- Pendant lower bound in full `ℕ∞` generality: if every vertex in `S` has `w` as its unique
neighbor in `G`, then `S.encard ≤ G.rainbowConnectionNumber`. -/
theorem encard_le_rainbowConnectionNumber_of_unique_adj {w : V} {S : Set V}
    (huniq : ∀ u ∈ S, G.Adj u w ∧ ∀ z, G.Adj u z → z = w) :
    S.encard ≤ G.rainbowConnectionNumber := by
  by_cases htop : G.rainbowConnectionNumber = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp (isKRainbowConnected_toNat_of_ne_top htop)
    calc
      S.encard ≤ ENat.card (Fin G.rainbowConnectionNumber.toNat) :=
        hc.encard_le_card_of_unique_adj huniq
      _ = (G.rainbowConnectionNumber.toNat : ℕ∞) := by simp
      _ = G.rainbowConnectionNumber := ENat.natCast_toNat htop

/-- Finite-set pendant lower bound: if `S` is finite and every vertex in `S` has `w` as its unique
neighbor in `G`, then `(S.ncard : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem ncard_le_rainbowConnectionNumber_of_unique_adj {w : V} {S : Set V} (hS : S.Finite)
    (huniq : ∀ u ∈ S, G.Adj u w ∧ ∀ z, G.Adj u z → z = w) :
    (S.ncard : ℕ∞) ≤ G.rainbowConnectionNumber := by
  rw [hS.cast_ncard_eq]
  exact encard_le_rainbowConnectionNumber_of_unique_adj huniq

/-- Pendant lower bound on a finite vertex type: if every vertex in `S` has `w` as its unique
neighbor in `G`, then `(S.ncard : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem ncard_le_rainbowConnectionNumber_of_unique_adj_of_finite [Finite V] {w : V} {S : Set V}
    (huniq : ∀ u ∈ S, G.Adj u w ∧ ∀ z, G.Adj u z → z = w) :
    (S.ncard : ℕ∞) ≤ G.rainbowConnectionNumber :=
  ncard_le_rainbowConnectionNumber_of_unique_adj (Set.toFinite S) huniq

/-- `Finset` pendant lower bound: if every vertex in `S : Finset V` has `w` as its unique neighbor
in `G`, then `(S.card : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem card_le_rainbowConnectionNumber_of_unique_adj {w : V} {S : Finset V}
    (huniq : ∀ u ∈ S, G.Adj u w ∧ ∀ z, G.Adj u z → z = w) :
    (S.card : ℕ∞) ≤ G.rainbowConnectionNumber := by
  simpa using encard_le_rainbowConnectionNumber_of_unique_adj (S := (S : Set V)) huniq

end UniqueNeighbor

/-! ### Unique-Common-Neighbor Triple Lower Bound -/

section UniqueCommonNeighborTriple

variable {V : Type*} {G : SimpleGraph V}

/-- Three pairwise distinct, pairwise non-adjacent vertices whose pairwise common neighbors all
equal a single vertex `w` obstruct $2$-rainbow-connectedness: `¬ G.IsKRainbowConnected 2`. -/
theorem not_isKRainbowConnected_two_of_unique_common_adj {u₁ u₂ u₃ w : V}
    (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    (hnadj₁₂ : ¬ G.Adj u₁ u₂) (hnadj₁₃ : ¬ G.Adj u₁ u₃) (hnadj₂₃ : ¬ G.Adj u₂ u₃)
    (hcommon₁₂ : ∀ z, G.Adj u₁ z → G.Adj u₂ z → z = w)
    (hcommon₁₃ : ∀ z, G.Adj u₁ z → G.Adj u₃ z → z = w)
    (hcommon₂₃ : ∀ z, G.Adj u₂ z → G.Adj u₃ z → z = w) :
    ¬ G.IsKRainbowConnected 2 := by
  intro h2
  obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp h2
  obtain ⟨z₁₂, ha₁₂, hb₁₂, hne₁₂⟩ := hc.exists_common_adj_of_fin_two h₁₂ hnadj₁₂
  obtain rfl := (hcommon₁₂ z₁₂ ha₁₂ hb₁₂.symm).symm
  obtain ⟨z₁₃, ha₁₃, hb₁₃, hne₁₃⟩ := hc.exists_common_adj_of_fin_two h₁₃ hnadj₁₃
  obtain rfl := (hcommon₁₃ z₁₃ ha₁₃ hb₁₃.symm).symm
  obtain ⟨z₂₃, ha₂₃, hb₂₃, hne₂₃⟩ := hc.exists_common_adj_of_fin_two h₂₃ hnadj₂₃
  obtain rfl := (hcommon₂₃ z₂₃ ha₂₃ hb₂₃.symm).symm
  have h12 : c ⟨s(u₁, w), ha₁₂⟩ ≠ c ⟨s(u₂, w), hb₁₂.symm⟩ := by
    simpa [Sym2.eq_swap] using hne₁₂
  have h13 : c ⟨s(u₁, w), ha₁₂⟩ ≠ c ⟨s(u₃, w), hb₁₃.symm⟩ := by
    simpa [Sym2.eq_swap] using hne₁₃
  have h23 : c ⟨s(u₂, w), hb₁₂.symm⟩ ≠ c ⟨s(u₃, w), hb₁₃.symm⟩ := by
    simpa [Sym2.eq_swap] using hne₂₃
  have h12v : (c ⟨s(u₁, w), ha₁₂⟩).val ≠ (c ⟨s(u₂, w), hb₁₂.symm⟩).val :=
    fun h ↦ h12 (Fin.ext h)
  have h13v : (c ⟨s(u₁, w), ha₁₂⟩).val ≠ (c ⟨s(u₃, w), hb₁₃.symm⟩).val :=
    fun h ↦ h13 (Fin.ext h)
  have h23v : (c ⟨s(u₂, w), hb₁₂.symm⟩).val ≠ (c ⟨s(u₃, w), hb₁₃.symm⟩).val :=
    fun h ↦ h23 (Fin.ext h)
  omega

/-- Three pairwise distinct, pairwise non-adjacent vertices whose pairwise common neighbors all
equal a single vertex `w` force `(3 : ℕ∞) ≤ G.rainbowConnectionNumber`. -/
theorem three_le_rainbowConnectionNumber_of_unique_common_adj {u₁ u₂ u₃ w : V}
    (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    (hnadj₁₂ : ¬ G.Adj u₁ u₂) (hnadj₁₃ : ¬ G.Adj u₁ u₃) (hnadj₂₃ : ¬ G.Adj u₂ u₃)
    (hcommon₁₂ : ∀ z, G.Adj u₁ z → G.Adj u₂ z → z = w)
    (hcommon₁₃ : ∀ z, G.Adj u₁ z → G.Adj u₃ z → z = w)
    (hcommon₂₃ : ∀ z, G.Adj u₂ z → G.Adj u₃ z → z = w) :
    (3 : ℕ∞) ≤ G.rainbowConnectionNumber :=
  add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected (k := 2)
    (not_isKRainbowConnected_two_of_unique_common_adj h₁₂ h₁₃ h₂₃ hnadj₁₂ hnadj₁₃ hnadj₂₃
      hcommon₁₂ hcommon₁₃ hcommon₂₃)

end UniqueCommonNeighborTriple

/-! ### Exact Rainbow Connection Number of Star Graphs and Tightness Witnesses -/

section StarGraph

variable {V : Type*}

private lemma edgeSet_starGraph (r : V) :
    (starGraph r).edgeSet = (fun u ↦ s(u, r)) '' ({r}ᶜ : Set V) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, starGraph_adj, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxy, rfl | rfl⟩
      · exact ⟨y, hxy.symm, Sym2.eq_swap⟩
      · exact ⟨x, hxy, rfl⟩
    · rintro ⟨u, hur, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hur, Or.inr rfl⟩
      · exact ⟨Ne.symm hur, Or.inl rfl⟩

/-- Exact rainbow connection number of any star graph `SimpleGraph.starGraph r` (finite or
infinite): `(starGraph r).rainbowConnectionNumber = ({r}ᶜ : Set V).encard`. -/
theorem rainbowConnectionNumber_starGraph (r : V) :
    (starGraph r).rainbowConnectionNumber = ({r}ᶜ : Set V).encard := by
  refine le_antisymm ?_ ?_
  · by_cases hfin : ({r}ᶜ : Set V).Finite
    · have hInj : Set.InjOn (fun u : V ↦ s(u, r)) ({r}ᶜ : Set V) := by
        intro u₁ hu₁ u₂ hu₂ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hu₁ h).elim
      have hEdgeFin : (starGraph r).edgeSet.Finite := by
        rw [edgeSet_starGraph]
        exact hfin.image _
      have : Finite (starGraph r).edgeSet := hEdgeFin.to_subtype
      calc
        (starGraph r).rainbowConnectionNumber ≤ ((starGraph r).edgeSet.ncard : ℕ∞) :=
          (connected_starGraph r).rainbowConnectionNumber_le_ncard_edgeSet
        _ = (starGraph r).edgeSet.encard := hEdgeFin.cast_ncard_eq
        _ = ({r}ᶜ : Set V).encard := by rw [edgeSet_starGraph, hInj.encard_image]
    · rw [Set.encard_eq_top_iff.mpr hfin]
      exact le_top
  · refine encard_le_rainbowConnectionNumber_of_unique_adj (w := r) fun u hu ↦ ?_
    have hur : u ≠ r := hu
    exact ⟨starGraph_center_adj' hur.symm, fun _ hz ↦ (starGraph_adj.mp hz).2.resolve_left hur⟩

/-- Exact rainbow connection number of a finite star graph:
`(starGraph r).rainbowConnectionNumber = ((Fintype.card V - 1 : ℕ) : ℕ∞)`. -/
theorem rainbowConnectionNumber_starGraph_of_fintype [Fintype V] (r : V) :
    (starGraph r).rainbowConnectionNumber = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  rw [rainbowConnectionNumber_starGraph, ← Finset.coe_singleton, ← Finset.coe_compl,
    Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, Finset.card_singleton]

/-- Exact rainbow connection number of the $n$-leaf star graph $K_{1, n}$ on `Fin (n + 1)`:
`(starGraph (0 : Fin (n + 1))).rainbowConnectionNumber = n`. -/
theorem rainbowConnectionNumber_starGraph_fin (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).rainbowConnectionNumber = n := by
  simpa using rainbowConnectionNumber_starGraph_of_fintype (0 : Fin (n + 1))

/-- Explicit `Sym2 (Fin 4) → Fin 3` edge coloring of $K_{1, 3}$ (`starGraph (0 : Fin 4)`),
assigning distinct colors `0`, `1`, `2` to the three pendant edges `{0, 1}`, `{0, 2}`, `{0, 3}`. -/
private def starGraphFinFourSym2Coloring : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨fun i j ↦ ⟨max i.val j.val - 1, by omega⟩, by
    intro i j
    simp [max_comm]⟩

private lemma starGraphFinFourSym2Coloring_zero (i : Fin 4) :
    starGraphFinFourSym2Coloring s(0, i) = ⟨i.val - 1, by omega⟩ := by
  simp [starGraphFinFourSym2Coloring]

private lemma starGraphFinFourSym2Coloring_zero_right (i : Fin 4) :
    starGraphFinFourSym2Coloring s(i, 0) = ⟨i.val - 1, by omega⟩ := by
  rw [Sym2.eq_swap]
  exact starGraphFinFourSym2Coloring_zero i

/-- Tightness witness for `not_isKRainbowConnected_two_of_unique_common_adj`: the star graph
$K_{1, 3}$ (`starGraph (0 : Fin 4)`) is not $2$-rainbow-connected. -/
theorem not_isKRainbowConnected_starGraph_fin_four_two :
    ¬ (starGraph (0 : Fin 4)).IsKRainbowConnected 2 := by
  have huniq : ∀ {u z : Fin 4}, u ≠ 0 → (starGraph (0 : Fin 4)).Adj u z → z = 0 :=
    fun hu h ↦ (starGraph_adj.mp h).2.resolve_left hu
  exact not_isKRainbowConnected_two_of_unique_common_adj (u₁ := 1) (u₂ := 2) (u₃ := 3) (w := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ h1 _ ↦ huniq (by decide) h1) (fun _ h1 _ ↦ huniq (by decide) h1)
    (fun _ h2 _ ↦ huniq (by decide) h2)

/-- Explicit $3$-coloring witness: $K_{1, 3}$ (`starGraph (0 : Fin 4)`) is $3$-rainbow-connected
via `EdgeLabeling.ofSym2`. -/
theorem isKRainbowConnected_starGraph_fin_four_three :
    (starGraph (0 : Fin 4)).IsKRainbowConnected 3 := by
  rw [isKRainbowConnected_iff_exists_sym2 (by decide)]
  refine ⟨starGraphFinFourSym2Coloring, fun u v huv ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    have hadj : (starGraph (0 : Fin 4)).Adj 0 v := starGraph_center_adj huv
    exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
  · by_cases hv : v = 0
    · subst hv
      have hadj : (starGraph (0 : Fin 4)).Adj u 0 := starGraph_center_adj' huv.symm
      exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
    · have h₁ : (starGraph (0 : Fin 4)).Adj u 0 := starGraph_center_adj' (Ne.symm hu)
      have h₂ : (starGraph (0 : Fin 4)).Adj 0 v := starGraph_center_adj (Ne.symm hv)
      refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
      simp only [EdgeLabeling.ofSym2_apply, starGraphFinFourSym2Coloring_zero_right u,
        starGraphFinFourSym2Coloring_zero v]
      intro heq
      apply huv
      have hval : u.val - 1 = v.val - 1 := congrArg Fin.val heq
      have hu0 : 0 < u.val := Nat.pos_of_ne_zero (fun h ↦ hu (Fin.ext h))
      have hv0 : 0 < v.val := Nat.pos_of_ne_zero (fun h ↦ hv (Fin.ext h))
      exact Fin.ext (by omega)

/-- Exact rainbow connection number of the $3$-leaf star $K_{1, 3}$ on `Fin 4`:
`(starGraph (0 : Fin 4)).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_starGraph_fin_four :
    (starGraph (0 : Fin 4)).rainbowConnectionNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_starGraph_fin_four_three,
    not_isKRainbowConnected_starGraph_fin_four_two⟩

/-- `[Nontrivial]` tightness witness for the pendant and unique-common-neighbor lower bounds on
$K_{1, 3}$ (`starGraph (0 : Fin 4)`). -/
theorem exists_nontrivial_starGraph_rainbowConnectionNumber_three :
    Nontrivial (Fin 4) ∧ (starGraph (0 : Fin 4)).rainbowConnectionNumber = 3 :=
  ⟨inferInstance, rainbowConnectionNumber_starGraph_fin_four⟩

/-- Infinite-valence tightness witness: the countable star graph `starGraph (0 : ℕ)` has infinite
rainbow connection number `⊤`. -/
theorem rainbowConnectionNumber_starGraph_nat :
    (starGraph (0 : ℕ)).rainbowConnectionNumber = ⊤ := by
  rw [rainbowConnectionNumber_starGraph, Set.encard_eq_top_iff]
  exact (Set.finite_singleton (0 : ℕ)).infinite_compl

end StarGraph

end SimpleGraph
