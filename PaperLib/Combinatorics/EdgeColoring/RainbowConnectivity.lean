module

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Higher Rainbow $k$-Connectivity of Edge-Colored Graphs

This module develops the theory of rainbow $k$-connected edge colorings and the rainbow
$k$-connection number $\mathrm{rc}_k(G)$ of simple graphs (`SimpleGraph V`), introduced by
Chartrand, Johns, McKeon, and Zhang (2009), connecting `PaperLib`'s rainbow-walk infrastructure
(`PaperLib.Combinatorics.EdgeColoring.RainbowBounds`) with `TauCeti`'s vertex connectivity and
Menger's theorem (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`):

1. **Short rainbow path constructors and internal-disjointness criteria (`SimpleGraph.Walk`)**:
   explicit $2$-, $3$-, and $4$-edge walk constructors (`Walk.twoStep`, `Walk.threeStep`,
   `Walk.fourStep`) with `@[simp, grind =]` characterizations of `support`, `length`, `edgeList`,
   `IsPath`, and `IsRainbow`, together with transport lemmas for `Walk.InternallyDisjoint` and
   reusable internal-vertex-set criteria (`Walk.injective_and_pairwise_internallyDisjoint_of_sets`,
   `Walk.injective_and_pairwise_internallyDisjoint_cons_toWalk`).
2. **Rainbow $k$-connected edge colorings (`SimpleGraph.IsRainbowKConnectedColoring`)**: an edge
   labeling `c : G.EdgeLabeling α` is rainbow $k$-connected if every pair of distinct vertices
   `u ≠ v` is joined by an injective `Fin k`-indexed family of pairwise internally disjoint rainbow
   paths. Establishes reversal symmetry, $k = 0$ and $k = 1$ characterizations (agreeing with
   `IsRainbowConnectedColoring` at $k = 1$), antitonicity in $k$, injective color relabeling,
   transport along bijective-on-vertices graph homomorphisms, spanning-supergraph monotonicity, and
   isomorphism invariance.
3. **Palette predicate and rainbow $k$-connection number
   (`SimpleGraph.HasRainbowKConnectedColoring`, `SimpleGraph.rainbowKConnectionNumber`)**:
   `ℕ∞`-valued infimum of palette sizes `ℓ : ℕ` admitting a rainbow $k$-connected `Fin ℓ`-coloring
   via `sInf`, with threshold equivalences, agreement $\mathrm{rc}_1(G) = \mathrm{rc}(G)$,
   monotonicity in $k$, and spanning-supergraph / bijective-homomorphism antitonicity for $1 \le k$.
4. **Structural lower bounds and Menger vertex-connectivity bridge**: universal lower bound
   $2 \le \mathrm{rc}_k(G)$ for $2 \le k$ on nontrivial graphs, parity obstruction
   $3 \le \mathrm{rc}_k(G)$ for $2 \le k$ on nontrivial bipartite graphs, unconditional necessity
   of $k$-vertex-connectivity (`IsRainbowKConnectedColoring.isVertexConnected`), and the finite
   Menger characterization $\mathrm{rc}_k(G) \ne \top \iff G.\mathrm{IsVertexConnected}\ k$ with
   edge-count upper bound $\mathrm{rc}_k(G) \le |E(G)|$.
5. **Exact small-graph evaluations**: proves $\mathrm{rc}_2(K_3) = 3$, $\mathrm{rc}_3(K_3) = \top$,
   $\mathrm{rc}_2(K_{2, 3}) = 3$ (achieving tightness of the bipartite parity bound), and
   $\mathrm{rc}_2(K_4) = 2$ (achieving tightness of the universal $2 \le \mathrm{rc}_k$ bound).

## Main declarations

- `SimpleGraph.Walk.twoStep`, `SimpleGraph.Walk.threeStep`, `SimpleGraph.Walk.fourStep`
- `SimpleGraph.Walk.InternallyDisjoint.reverse`,
  `SimpleGraph.Walk.internallyDisjoint_map_iff_of_injective`,
  `SimpleGraph.Walk.injective_and_pairwise_internallyDisjoint_of_sets`,
  `SimpleGraph.Walk.injective_and_pairwise_internallyDisjoint_cons_toWalk`
- `SimpleGraph.IsRainbowKConnectedColoring`, `SimpleGraph.isRainbowKConnectedColoring_one_iff`,
  `SimpleGraph.IsRainbowKConnectedColoring.anti`,
  `SimpleGraph.IsRainbowKConnectedColoring.of_pullback_bijective`,
  `SimpleGraph.IsRainbowKConnectedColoring.exists_of_bijective_hom`,
  `SimpleGraph.IsRainbowKConnectedColoring.mono`,
  `SimpleGraph.Iso.isRainbowKConnectedColoring_pullback_iff`
- `SimpleGraph.HasRainbowKConnectedColoring`, `SimpleGraph.rainbowKConnectionNumber`,
  `SimpleGraph.rainbowKConnectionNumber_le_iff`,
  `SimpleGraph.rainbowKConnectionNumber_eq_add_one_iff`,
  `SimpleGraph.rainbowKConnectionNumber_one`,
  `SimpleGraph.rainbowKConnectionNumber_mono_k`,
  `SimpleGraph.rainbowKConnectionNumber_anti`,
  `SimpleGraph.rainbowKConnectionNumber_le_of_bijective_hom`,
  `SimpleGraph.Iso.rainbowKConnectionNumber_eq`
- `SimpleGraph.not_hasRainbowKConnectedColoring_one_of_two_le`,
  `SimpleGraph.two_le_rainbowKConnectionNumber`,
  `SimpleGraph.IsBipartite.not_hasRainbowKConnectedColoring_two`,
  `SimpleGraph.IsBipartite.three_le_rainbowKConnectionNumber`
- `SimpleGraph.IsRainbowKConnectedColoring.isVertexConnected`,
  `SimpleGraph.rainbowKConnectionNumber_eq_top_of_not_isVertexConnected`,
  `SimpleGraph.IsVertexConnected.rainbowKConnectionNumber_le_ncard_edgeSet`,
  `SimpleGraph.rainbowKConnectionNumber_ne_top_iff_isVertexConnected`
- `SimpleGraph.rainbowKConnectionNumber_top_fin_three_two`,
  `SimpleGraph.rainbowKConnectionNumber_top_fin_three_three`,
  `SimpleGraph.rainbowKConnectionNumber_completeBipartiteGraph_fin_two_three`,
  `SimpleGraph.rainbowKConnectionNumber_top_fin_four_two`

## References

* Igor Araujo, Kareem Benaissa, Richard Bi, Sean English, Shengan Wu, et al., *Rainbow
  Connection for Complete Multipartite Graphs*, arXiv:2210.12291 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Short Rainbow Path Constructors and Internal-Disjointness Criteria -/

namespace Walk

section ShortWalks

variable {V α : Type*} {G : SimpleGraph V}

/-- The $2$-edge walk `u - w - v` obtained from `h₁ : G.Adj u w` and `h₂ : G.Adj w v`. -/
def twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) : G.Walk u v :=
  Walk.cons h₁ h₂.toWalk

/-- Definitional expansion of `SimpleGraph.Walk.twoStep`. -/
lemma twoStep_def {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    twoStep h₁ h₂ = Walk.cons h₁ h₂.toWalk := rfl

@[simp, grind =]
theorem support_twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (twoStep h₁ h₂).support = [u, w, v] := rfl

@[simp, grind =]
theorem length_twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (twoStep h₁ h₂).length = 2 := rfl

@[simp, grind =]
theorem edgeList_twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (twoStep h₁ h₂).edgeList = [⟨s(u, w), h₁⟩, ⟨s(w, v), h₂⟩] := rfl

@[simp]
theorem isPath_twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (twoStep h₁ h₂).IsPath ↔ u ≠ v := by
  simp [isPath_def, h₁.ne, h₂.ne]

@[simp]
theorem isRainbow_twoStep {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v) (c : G.EdgeLabeling α) :
    (twoStep h₁ h₂).IsRainbow c ↔ c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
  simp [isRainbow_iff]

/-- Characterization of `(twoStep h₁ h₂).IsRainbow c` in terms of `EdgeLabeling.get`. -/
theorem isRainbow_twoStep_get {u w v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w v)
    (c : G.EdgeLabeling α) :
    (twoStep h₁ h₂).IsRainbow c ↔ c.get u w h₁ ≠ c.get w v h₂ :=
  isRainbow_twoStep h₁ h₂ c

/-- The $3$-edge walk `u - x - y - v` obtained from three consecutive adjacencies. -/
def threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) : G.Walk u v :=
  Walk.cons h₁ (Walk.cons h₂ h₃.toWalk)

/-- Definitional expansion of `SimpleGraph.Walk.threeStep`. -/
lemma threeStep_def {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) :
    threeStep h₁ h₂ h₃ = Walk.cons h₁ (Walk.cons h₂ h₃.toWalk) := rfl

@[simp, grind =]
theorem support_threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) :
    (threeStep h₁ h₂ h₃).support = [u, x, y, v] := rfl

@[simp, grind =]
theorem length_threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) :
    (threeStep h₁ h₂ h₃).length = 3 := rfl

@[simp, grind =]
theorem edgeList_threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) :
    (threeStep h₁ h₂ h₃).edgeList = [⟨s(u, x), h₁⟩, ⟨s(x, y), h₂⟩, ⟨s(y, v), h₃⟩] := rfl

@[simp]
theorem isPath_threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v) :
    (threeStep h₁ h₂ h₃).IsPath ↔ u ≠ y ∧ x ≠ v ∧ u ≠ v := by
  simp only [isPath_def, support_threeStep, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, h₁.ne, h₂.ne, h₃.ne]
  tauto

@[simp]
theorem isRainbow_threeStep {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v)
    (c : G.EdgeLabeling α) :
    (threeStep h₁ h₂ h₃).IsRainbow c ↔
      c ⟨s(u, x), h₁⟩ ≠ c ⟨s(x, y), h₂⟩ ∧ c ⟨s(u, x), h₁⟩ ≠ c ⟨s(y, v), h₃⟩ ∧
      c ⟨s(x, y), h₂⟩ ≠ c ⟨s(y, v), h₃⟩ := by
  simp only [isRainbow_iff, edgeList_threeStep, List.map_cons, List.map_nil, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  tauto

/-- Characterization of `(threeStep h₁ h₂ h₃).IsRainbow c` in terms of `EdgeLabeling.get`. -/
theorem isRainbow_threeStep_get {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y)
    (h₃ : G.Adj y v) (c : G.EdgeLabeling α) :
    (threeStep h₁ h₂ h₃).IsRainbow c ↔
      c.get u x h₁ ≠ c.get x y h₂ ∧ c.get u x h₁ ≠ c.get y v h₃ ∧
      c.get x y h₂ ≠ c.get y v h₃ :=
  isRainbow_threeStep h₁ h₂ h₃ c

/-- The $4$-edge walk `u - x - y - z - v` obtained from four consecutive adjacencies. -/
def fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) : G.Walk u v :=
  Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ h₄.toWalk))

/-- Definitional expansion of `SimpleGraph.Walk.fourStep`. -/
lemma fourStep_def {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) :
    fourStep h₁ h₂ h₃ h₄ = Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ h₄.toWalk)) := rfl

@[simp, grind =]
theorem support_fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) : (fourStep h₁ h₂ h₃ h₄).support = [u, x, y, z, v] := rfl

@[simp, grind =]
theorem length_fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) : (fourStep h₁ h₂ h₃ h₄).length = 4 := rfl

@[simp, grind =]
theorem edgeList_fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) :
    (fourStep h₁ h₂ h₃ h₄).edgeList =
      [⟨s(u, x), h₁⟩, ⟨s(x, y), h₂⟩, ⟨s(y, z), h₃⟩, ⟨s(z, v), h₄⟩] := rfl

@[simp]
theorem isPath_fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) :
    (fourStep h₁ h₂ h₃ h₄).IsPath ↔ u ≠ y ∧ u ≠ z ∧ u ≠ v ∧ x ≠ z ∧ x ≠ v ∧ y ≠ v := by
  simp only [isPath_def, support_fourStep, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, h₁.ne, h₂.ne, h₃.ne, h₄.ne]
  tauto

@[simp]
theorem isRainbow_fourStep {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y z)
    (h₄ : G.Adj z v) (c : G.EdgeLabeling α) :
    (fourStep h₁ h₂ h₃ h₄).IsRainbow c ↔
      c ⟨s(u, x), h₁⟩ ≠ c ⟨s(x, y), h₂⟩ ∧ c ⟨s(u, x), h₁⟩ ≠ c ⟨s(y, z), h₃⟩ ∧
      c ⟨s(u, x), h₁⟩ ≠ c ⟨s(z, v), h₄⟩ ∧ c ⟨s(x, y), h₂⟩ ≠ c ⟨s(y, z), h₃⟩ ∧
      c ⟨s(x, y), h₂⟩ ≠ c ⟨s(z, v), h₄⟩ ∧ c ⟨s(y, z), h₃⟩ ≠ c ⟨s(z, v), h₄⟩ := by
  simp only [isRainbow_iff, edgeList_fourStep, List.map_cons, List.map_nil, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  tauto

/-- Characterization of `(fourStep h₁ h₂ h₃ h₄).IsRainbow c` in terms of `EdgeLabeling.get`. -/
theorem isRainbow_fourStep_get {u x y z v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y)
    (h₃ : G.Adj y z) (h₄ : G.Adj z v) (c : G.EdgeLabeling α) :
    (fourStep h₁ h₂ h₃ h₄).IsRainbow c ↔
      c.get u x h₁ ≠ c.get x y h₂ ∧ c.get u x h₁ ≠ c.get y z h₃ ∧
      c.get u x h₁ ≠ c.get z v h₄ ∧ c.get x y h₂ ≠ c.get y z h₃ ∧
      c.get x y h₂ ≠ c.get z v h₄ ∧ c.get y z h₃ ≠ c.get z v h₄ :=
  isRainbow_fourStep h₁ h₂ h₃ h₄ c

end ShortWalks

section InternallyDisjoint

open Function

variable {V V' : Type*} {G H : SimpleGraph V} {G' : SimpleGraph V'}

/-- Reversing two internally disjoint walks yields internally disjoint reversed walks. -/
theorem InternallyDisjoint.reverse {u v : V} {p q : G.Walk u v}
    (h : p.InternallyDisjoint q) : p.reverse.InternallyDisjoint q.reverse := by
  rw [internallyDisjoint_def] at h ⊢
  intro w hwp hwq
  rw [support_reverse, List.mem_reverse] at hwp hwq
  exact (h w hwp hwq).symm

/-- Reversing two walks preserves and reflects internal disjointness. -/
theorem internallyDisjoint_reverse_iff {u v : V} (p q : G.Walk u v) :
    p.reverse.InternallyDisjoint q.reverse ↔ p.InternallyDisjoint q :=
  ⟨fun h ↦ by simpa using h.reverse, InternallyDisjoint.reverse⟩

/-- Endpoint casting via `Walk.copy` preserves and reflects internal disjointness. -/
theorem internallyDisjoint_copy {u v u' v' : V} (p q : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).InternallyDisjoint (q.copy hu hv) ↔ p.InternallyDisjoint q := by
  subst_vars; rfl

/-- A single-edge walk `h.toWalk` has no internal vertices and is therefore internally disjoint
from every walk with the same endpoints. -/
theorem toWalk_internallyDisjoint {u v : V} (h : G.Adj u v) (q : G.Walk u v) :
    h.toWalk.InternallyDisjoint q := by
  rw [internallyDisjoint_def]
  intro w hw _
  simpa using hw

/-- Every walk is internally disjoint from a single-edge walk `h.toWalk` with the same
endpoints. -/
theorem internallyDisjoint_toWalk {u v : V} (p : G.Walk u v) (h : G.Adj u v) :
    p.InternallyDisjoint h.toWalk :=
  (toWalk_internallyDisjoint h p).symm

/-- Mapping walks along a vertex-injective graph homomorphism preserves and reflects internal
disjointness. -/
theorem internallyDisjoint_map_iff_of_injective {f : G →g G'} (hf : Function.Injective f)
    {u v : V} (p q : G.Walk u v) :
    (p.map f).InternallyDisjoint (q.map f) ↔ p.InternallyDisjoint q := by
  simp only [internallyDisjoint_def, support_map, List.mem_map]
  refine ⟨fun h w hwp hwq ↦ ?_, fun h y ⟨x₁, hx₁, heq₁⟩ ⟨x₂, hx₂, heq₂⟩ ↦ ?_⟩
  · exact (h (f w) ⟨w, hwp, rfl⟩ ⟨w, hwq, rfl⟩).imp (fun hfu ↦ hf hfu) (fun hfv ↦ hf hfv)
  · obtain rfl := hf (heq₁.trans heq₂.symm)
    exact (h x₁ hx₁ hx₂).imp (fun hxu ↦ heq₁.symm.trans (congrArg f hxu))
      (fun hxv ↦ heq₁.symm.trans (congrArg f hxv))

/-- Mapping internally disjoint walks along a vertex-injective graph homomorphism preserves
internal disjointness. -/
theorem InternallyDisjoint.map_of_injective {f : G →g G'} (hf : Function.Injective f)
    {u v : V} {p q : G.Walk u v} (h : p.InternallyDisjoint q) :
    (p.map f).InternallyDisjoint (q.map f) :=
  (internallyDisjoint_map_iff_of_injective hf p q).mpr h

/-- Pushing internally disjoint walks into a spanning supergraph `G ≤ H` preserves internal
disjointness. -/
theorem InternallyDisjoint.mapLe (hle : G ≤ H) {u v : V} {p q : G.Walk u v}
    (h : p.InternallyDisjoint q) : (p.mapLe hle).InternallyDisjoint (q.mapLe hle) := by
  rw [internallyDisjoint_def] at h ⊢
  simpa using h

/-- Internal-vertex-set criterion for injectivity and pairwise internal disjointness of a walk
family `P : ι → G.Walk u v`: if each `P i` visits at least one vertex in `S i`, each `S i`
avoids `{u, v}`, every support vertex of `P i` lies in `{u, v} ∪ S i`, and the sets `S i` are
pairwise disjoint, then `P` is injective and pairwise internally disjoint. -/
theorem injective_and_pairwise_internallyDisjoint_of_sets {ι : Type*} {u v : V}
    {P : ι → G.Walk u v} {S : ι → Set V}
    (hvisit : ∀ i, ∃ w ∈ (P i).support, w ∈ S i)
    (hend : ∀ i, ∀ w ∈ S i, w ≠ u ∧ w ≠ v)
    (hsupp : ∀ i, ∀ w ∈ (P i).support, w = u ∨ w = v ∨ w ∈ S i)
    (hdisj : Pairwise (Disjoint on S)) :
    Function.Injective P ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  have hpair : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
    intro i j hij
    rw [internallyDisjoint_def]
    intro w hwi hwj
    rcases hsupp i w hwi with rfl | rfl | hwSi
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hsupp j w hwj with rfl | rfl | hwSj
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp (hdisj hij) hwSi hwSj).elim
  refine ⟨fun i j hij_eq ↦ ?_, hpair⟩
  by_contra hij
  obtain ⟨w, hwi, hwS⟩ := hvisit i
  rcases (internallyDisjoint_def.mp (hpair hij)) w hwi (hij_eq ▸ hwi) with rfl | rfl
  · exact (hend i w hwS).1 rfl
  · exact (hend i w hwS).2 rfl

/-- Adjoining the direct edge `hadj.toWalk` to a `Fin m`-indexed walk family satisfying the
internal-vertex-set criterion yields an injective, pairwise internally disjoint
`Fin (m + 1)`-indexed family. -/
theorem injective_and_pairwise_internallyDisjoint_cons_toWalk {m : ℕ} {u v : V}
    (hadj : G.Adj u v) {P : Fin m → G.Walk u v} {S : Fin m → Set V}
    (hvisit : ∀ i, ∃ w ∈ (P i).support, w ∈ S i)
    (hend : ∀ i, ∀ w ∈ S i, w ≠ u ∧ w ≠ v)
    (hsupp : ∀ i, ∀ w ∈ (P i).support, w = u ∨ w = v ∨ w ∈ S i)
    (hdisj : Pairwise (Disjoint on S)) :
    Function.Injective (Fin.cons hadj.toWalk P : Fin (m + 1) → G.Walk u v) ∧
      Pairwise fun i j ↦
        (Fin.cons (α := fun _ ↦ G.Walk u v) hadj.toWalk P i).InternallyDisjoint
          (Fin.cons (α := fun _ ↦ G.Walk u v) hadj.toWalk P j) := by
  obtain ⟨hinjP, hpairP⟩ :=
    injective_and_pairwise_internallyDisjoint_of_sets hvisit hend hsupp hdisj
  have hne_toWalk : ∀ i : Fin m, hadj.toWalk ≠ P i := by
    intro i heq
    obtain ⟨w, hwi, hwS⟩ := hvisit i
    have hw_edge : w ∈ hadj.toWalk.support := heq.symm ▸ hwi
    rcases (by simpa using hw_edge : w = u ∨ w = v) with rfl | rfl
    · exact (hend i w hwS).1 rfl
    · exact (hend i w hwS).2 rfl
  refine ⟨fun i j hij_eq ↦ ?_, fun i j hij ↦ ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (hne_toWalk j hij_eq).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hne_toWalk i hij_eq.symm).elim
      | succ j => exact congrArg Fin.succ (hinjP hij_eq)
  · induction i using Fin.cases with
    | zero => simp [Fin.cons_zero, toWalk_internallyDisjoint]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [Fin.cons_zero, Fin.cons_succ, internallyDisjoint_toWalk]
      | succ j =>
        simp only [Fin.cons_succ]
        exact hpairP (fun h ↦ hij (congrArg Fin.succ h))

end InternallyDisjoint

end Walk

/-! ### Rainbow `k`-Connected Edge Colorings -/

section RainbowKConnectedColoring

variable {V W α β : Type*} {G H : SimpleGraph V}

/-- An edge labeling `c : G.EdgeLabeling α` is *rainbow `k`-connected* if every pair of distinct
vertices `u ≠ v` is joined by `k` distinct, pairwise internally disjoint rainbow paths in `G`. -/
def IsRainbowKConnectedColoring (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v →
    ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)

/-- Definitional expansion of `SimpleGraph.IsRainbowKConnectedColoring`. -/
lemma isRainbowKConnectedColoring_def (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) :
    G.IsRainbowKConnectedColoring k c =
      (∀ ⦃u v : V⦄, u ≠ v →
        ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
          (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) := rfl

@[grind =]
theorem isRainbowKConnectedColoring_iff {G : SimpleGraph V} {k : ℕ} {c : G.EdgeLabeling α} :
    G.IsRainbowKConnectedColoring k c ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
          (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := Iff.rfl

/-- Reversing every path in an injective, pairwise internally disjoint rainbow path family from `u`
to `v` produces a family with the same properties from `v` to `u`. -/
theorem exists_injective_isPath_isRainbow_internallyDisjoint_symm {u v : V} {k : ℕ}
    {c : G.EdgeLabeling α}
    (h : ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    ∃ P : Fin k → G.Walk v u, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := h
  exact ⟨fun i ↦ (P i).reverse, Walk.reverse_injective.comp hinj,
    fun i ↦ (hpath i).reverse, fun i ↦ (hrb i).reverse, fun i j hij ↦ (hdisj hij).reverse⟩

/-- Restricting an injective, pairwise internally disjoint rainbow `u`–`v` path family of size `m`
to its first `k ≤ m` paths yields a witness family of size `k`. -/
theorem exists_injective_isPath_isRainbow_internallyDisjoint_of_le {u v : V} {k m : ℕ}
    (hkm : k ≤ m) {c : G.EdgeLabeling α}
    (h : ∃ P : Fin m → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := h
  exact ⟨P ∘ Fin.castLE hkm, hinj.comp (Fin.castLE_injective hkm),
    fun i ↦ hpath _, fun i ↦ hrb _, fun i j hij ↦ hdisj ((Fin.castLE_injective hkm).ne hij)⟩

/-- Rainbow `k`-connectedness is antitone in the connectivity threshold `k`. -/
theorem IsRainbowKConnectedColoring.anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {c : G.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k₂ c) : G.IsRainbowKConnectedColoring k₁ c :=
  fun _ _ huv ↦ exists_injective_isPath_isRainbow_internallyDisjoint_of_le hk (hc huv)

/-- Pointwise larger rainbow path families imply rainbow `k`-connectedness: if every distinct pair
`u ≠ v` admits `m` distinct internally disjoint rainbow paths for some `m ≥ k`, then `c` is
rainbow `k`-connected. -/
theorem isRainbowKConnectedColoring_of_ge {k : ℕ} {c : G.EdgeLabeling α}
    (h : ∀ ⦃u v : V⦄, u ≠ v → ∃ m : ℕ, k ≤ m ∧
      ∃ P : Fin m → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, (P i).IsRainbow c) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    G.IsRainbowKConnectedColoring k c := by
  intro u v huv
  obtain ⟨m, hkm, hP⟩ := h huv
  exact exists_injective_isPath_isRainbow_internallyDisjoint_of_le hkm hP

/-- Every edge labeling is vacuously rainbow `0`-connected via the empty path family. -/
@[simp]
theorem isRainbowKConnectedColoring_zero (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsRainbowKConnectedColoring 0 c :=
  fun _ _ _ ↦ ⟨Fin.elim0, Function.injective_of_subsingleton _,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Rainbow `1`-connectedness of an edge labeling coincides with ordinary rainbow-connectedness
(`SimpleGraph.IsRainbowConnectedColoring`). -/
@[simp]
theorem isRainbowKConnectedColoring_one_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsRainbowKConnectedColoring 1 c ↔ G.IsRainbowConnectedColoring c := by
  rw [isRainbowConnectedColoring_iff_isPath]
  refine ⟨fun hc u v ↦ ?_, fun hc u v huv ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil, Walk.IsPath.nil, Walk.isRainbow_nil c⟩
    · obtain ⟨P, _, hpath, hrb, _⟩ := hc huv
      exact ⟨P 0, hpath 0, hrb 0⟩
  · obtain ⟨p, hp, hrb⟩ := hc u v
    exact ⟨fun _ ↦ p, Function.injective_of_subsingleton _, fun _ ↦ hp, fun _ ↦ hrb,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- Every edge labeling on a subsingleton vertex type is vacuously rainbow `k`-connected. -/
theorem IsRainbowKConnectedColoring.of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (k : ℕ) (c : G.EdgeLabeling α) : G.IsRainbowKConnectedColoring k c :=
  fun u v huv ↦ (huv (Subsingleton.elim u v)).elim

/-- Post-composing a rainbow `k`-connected edge labeling with an injective color map preserves
rainbow `k`-connectedness. -/
theorem IsRainbowKConnectedColoring.compRight_of_injective {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k c) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowKConnectedColoring k (c.compRight f) := by
  intro u v huv
  obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := hc huv
  exact ⟨P, hinj, hpath, fun i ↦ (hrb i).compRight_of_injective hf, hdisj⟩

/-- Post-composing an edge labeling with an injective color map preserves and reflects rainbow
`k`-connectedness. -/
@[simp]
theorem isRainbowKConnectedColoring_compRight_iff_of_injective {k : ℕ} {c : G.EdgeLabeling α}
    {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowKConnectedColoring k (c.compRight f) ↔ G.IsRainbowKConnectedColoring k c := by
  simp only [isRainbowKConnectedColoring_iff, Walk.isRainbow_compRight_iff_of_injective _ _ hf]

/-- If `f : G →g G'` is bijective on vertices and the pullback `c'.pullback f` is rainbow
`k`-connected on `G`, then `c'` is rainbow `k`-connected on `G'`. -/
theorem IsRainbowKConnectedColoring.of_pullback_bijective {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Bijective f) {k : ℕ} {c' : G'.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k (c'.pullback f)) :
    G'.IsRainbowKConnectedColoring k c' := by
  intro u' v' huv'
  obtain ⟨u, hu⟩ := hf.surjective u'
  obtain ⟨v, hv⟩ := hf.surjective v'
  have huv : u ≠ v := fun h ↦ huv' (hu ▸ hv ▸ congrArg f h)
  obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := hc huv
  refine ⟨fun i ↦ ((P i).map f).copy hu hv, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · have hmap : (P i).map f = (P j).map f := by
      simpa using congrArg (fun w ↦ w.copy hu.symm hv.symm) hij
    exact hinj (Walk.map_injective_of_injective hf.injective u v hmap)
  · rw [Walk.isPath_copy, Walk.isPath_map_iff_of_injective hf.injective]
    exact hpath i
  · rw [Walk.isRainbow_copy]
    exact (hrb i).map
  · dsimp only
    rw [Walk.internallyDisjoint_copy]
    exact (hdisj hij).map_of_injective hf.injective

/-- Transporting a rainbow `k`-connected edge labeling along a bijective-on-vertices graph
homomorphism `f : G →g G'` (with nonempty palette `α`) yields a rainbow `k`-connected edge
labeling on `G'`. -/
theorem IsRainbowKConnectedColoring.exists_of_bijective_hom {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Bijective f) {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k c) [Nonempty α] :
    ∃ c' : G'.EdgeLabeling α, G'.IsRainbowKConnectedColoring k c' := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hf_edge : Function.Injective f.mapEdgeSet := fun ⟨e₁, _⟩ ⟨e₂, _⟩ heq ↦
    Subtype.ext (Sym2.map.injective hf.injective (congrArg Subtype.val heq))
  let c' : G'.EdgeLabeling α := Function.extend f.mapEdgeSet c (fun _ ↦ a₀)
  refine ⟨c', IsRainbowKConnectedColoring.of_pullback_bijective hf ?_⟩
  have hpb : c'.pullback f = c := funext fun e ↦ hf_edge.extend_apply c (fun _ ↦ a₀) e
  rwa [hpb]

/-- If `G ≤ H` and `c.pullback (.ofLE h)` is rainbow `k`-connected on `G`, then `c` is rainbow
`k`-connected on `H`. -/
theorem IsRainbowKConnectedColoring.mono (h : G ≤ H) {k : ℕ} {c : H.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k (c.pullback (.ofLE h))) :
    H.IsRainbowKConnectedColoring k c :=
  hc.of_pullback_bijective Function.bijective_id

/-- Extending a rainbow `k`-connected edge labeling `c : G.EdgeLabeling α` to a spanning
supergraph `G ≤ H` using any fallback color in `α` yields a rainbow `k`-connected edge labeling of
`H`. -/
theorem IsRainbowKConnectedColoring.exists_of_le (h : G ≤ H) {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowKConnectedColoring k c) [Nonempty α] :
    ∃ c' : H.EdgeLabeling α, H.IsRainbowKConnectedColoring k c' :=
  hc.exists_of_bijective_hom (f := .ofLE h) Function.bijective_id

/-- Graph isomorphisms preserve and reflect rainbow `k`-connected edge labelings under pullback. -/
theorem Iso.isRainbowKConnectedColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ}
    (c' : G'.EdgeLabeling α) :
    G.IsRainbowKConnectedColoring k (c'.pullback e.toHom) ↔
      G'.IsRainbowKConnectedColoring k c' := by
  refine ⟨fun h ↦ h.of_pullback_bijective e.bijective, fun h ↦ ?_⟩
  have hEq : (c'.pullback e.toHom).pullback e.symm.toHom = c' := by
    funext ⟨x, hx⟩
    change c' (e.mapEdgeSet (e.mapEdgeSet.symm ⟨x, hx⟩)) = c' ⟨x, hx⟩
    rw [Equiv.apply_symm_apply]
  have hpull : G'.IsRainbowKConnectedColoring k ((c'.pullback e.toHom).pullback e.symm.toHom) := by
    rwa [hEq]
  exact hpull.of_pullback_bijective e.symm.bijective

end RainbowKConnectedColoring

/-! ### Palette Predicate and Rainbow `k`-Connection Number -/

section RainbowKConnectionNumber

variable {V W : Type*} {G H : SimpleGraph V}

/-- `G.HasRainbowKConnectedColoring k ℓ` asserts that `G` admits a rainbow `k`-connected edge
labeling using the `ℓ`-color palette `Fin ℓ`. -/
def HasRainbowKConnectedColoring (G : SimpleGraph V) (k ℓ : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin ℓ), G.IsRainbowKConnectedColoring k c

/-- Definitional expansion of `SimpleGraph.HasRainbowKConnectedColoring`. -/
lemma hasRainbowKConnectedColoring_def (G : SimpleGraph V) (k ℓ : ℕ) :
    G.HasRainbowKConnectedColoring k ℓ =
      (∃ c : G.EdgeLabeling (Fin ℓ), G.IsRainbowKConnectedColoring k c) := rfl

@[grind =]
theorem hasRainbowKConnectedColoring_iff {G : SimpleGraph V} {k ℓ : ℕ} :
    G.HasRainbowKConnectedColoring k ℓ ↔
      ∃ c : G.EdgeLabeling (Fin ℓ), G.IsRainbowKConnectedColoring k c := Iff.rfl

/-- The *rainbow `k`-connection number* $\mathrm{rc}_k(G) \in \mathbb{N} \cup \{\infty\}$ of a
simple graph `G`, defined as the infimum in `ℕ∞` of all palette sizes `ℓ : ℕ` for which `G` admits
a rainbow `k`-connected `Fin ℓ`-coloring (`⊤` when no finite palette suffices). -/
noncomputable def rainbowKConnectionNumber (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | G.HasRainbowKConnectedColoring k ℓ})

/-- Definitional expansion of `SimpleGraph.rainbowKConnectionNumber`. -/
lemma rainbowKConnectionNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.rainbowKConnectionNumber k =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | G.HasRainbowKConnectedColoring k ℓ}) := rfl

/-- Increasing the color budget `ℓ` preserves `HasRainbowKConnectedColoring`. -/
theorem HasRainbowKConnectedColoring.mono_colors {k ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : G.HasRainbowKConnectedColoring k ℓ₁) : G.HasRainbowKConnectedColoring k ℓ₂ :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hℓ), hc.compRight_of_injective (Fin.castLE_injective hℓ)⟩

/-- Decreasing the path-multiplicity parameter `k` preserves `HasRainbowKConnectedColoring`. -/
theorem HasRainbowKConnectedColoring.anti_k {k₁ k₂ ℓ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.HasRainbowKConnectedColoring k₂ ℓ) : G.HasRainbowKConnectedColoring k₁ ℓ :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.anti hk⟩

/-- On a subsingleton vertex type, every graph admits a rainbow `k`-connected `ℓ`-coloring for all
`k, ℓ : ℕ` (including `ℓ = 0`, since `G.edgeSet` is empty). -/
theorem hasRainbowKConnectedColoring_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (k ℓ : ℕ) : G.HasRainbowKConnectedColoring k ℓ := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj he (Subsingleton.elim u v)⟩
  exact ⟨fun e ↦ isEmptyElim e, IsRainbowKConnectedColoring.of_subsingleton G k _⟩

/-- For `1 ≤ k`, a bijective-on-vertices graph homomorphism `f : G →g G'` transports
`HasRainbowKConnectedColoring k ℓ` from `G` to `G'`. -/
theorem HasRainbowKConnectedColoring.of_bijective_hom {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Bijective f) {k ℓ : ℕ} (hk : 1 ≤ k)
    (h : G.HasRainbowKConnectedColoring k ℓ) : G'.HasRainbowKConnectedColoring k ℓ := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · have hsubV : Subsingleton V := ⟨fun u v ↦ by
      by_contra huv
      obtain ⟨P, _, _, _, _⟩ := (hc.anti hk) huv
      cases hP : P 0 with
      | nil => exact huv rfl
      | @cons _ z _ hadj _ => exact Fin.elim0 (c ⟨s(u, z), hadj⟩)⟩
    have hsubW : Subsingleton W := hf.surjective.subsingleton
    exact hasRainbowKConnectedColoring_of_subsingleton G' k 0
  · have : Nonempty (Fin ℓ) := ⟨⟨0, hpos⟩⟩
    exact hc.exists_of_bijective_hom hf

/-- For `1 ≤ k`, adding edges to a graph preserves `HasRainbowKConnectedColoring k ℓ`. -/
theorem HasRainbowKConnectedColoring.mono_graph (hGH : G ≤ H) {k ℓ : ℕ} (hk : 1 ≤ k)
    (h : G.HasRainbowKConnectedColoring k ℓ) : H.HasRainbowKConnectedColoring k ℓ :=
  h.of_bijective_hom (f := .ofLE hGH) Function.bijective_id hk

/-- Graph isomorphisms preserve and reflect `HasRainbowKConnectedColoring` for all `k, ℓ : ℕ`. -/
theorem Iso.hasRainbowKConnectedColoring_iff {G' : SimpleGraph W} (e : G ≃g G') {k ℓ : ℕ} :
    G.HasRainbowKConnectedColoring k ℓ ↔ G'.HasRainbowKConnectedColoring k ℓ :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback e.symm.toHom,
      (e.symm.isRainbowKConnectedColoring_pullback_iff c).mpr hc⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c'.pullback e.toHom,
      (e.isRainbowKConnectedColoring_pullback_iff c').mpr hc'⟩⟩

/-- At `k = 1`, `G.HasRainbowKConnectedColoring 1 ℓ` coincides with `G.IsKRainbowConnected ℓ`. -/
@[simp]
theorem hasRainbowKConnectedColoring_one_iff {G : SimpleGraph V} {ℓ : ℕ} :
    G.HasRainbowKConnectedColoring 1 ℓ ↔ G.IsKRainbowConnected ℓ := by
  simp [HasRainbowKConnectedColoring, isKRainbowConnected_iff]

/-- For a positive palette size `0 < ℓ`, `G` admits a rainbow `k`-connected `ℓ`-coloring if and
only if it admits one induced via `EdgeLabeling.ofSym2` by a symmetric pair map
`Sym2 V → Fin ℓ`. -/
theorem hasRainbowKConnectedColoring_iff_exists_sym2 {k ℓ : ℕ} (hℓ : 0 < ℓ) :
    G.HasRainbowKConnectedColoring k ℓ ↔
      ∃ c₀ : Sym2 V → Fin ℓ, G.IsRainbowKConnectedColoring k (EdgeLabeling.ofSym2 G c₀) := by
  rw [hasRainbowKConnectedColoring_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c₀, hc₀⟩ ↦ ⟨EdgeLabeling.ofSym2 G c₀, hc₀⟩⟩
  classical
  let c₀ : Sym2 V → Fin ℓ := fun e ↦ if he : e ∈ G.edgeSet then c ⟨e, he⟩ else ⟨0, hℓ⟩
  refine ⟨c₀, ?_⟩
  have hEq : EdgeLabeling.ofSym2 G c₀ = c := funext fun ⟨e, he⟩ ↦ by simp [c₀, he]
  rwa [hEq]

/-- Any witness `G.HasRainbowKConnectedColoring k ℓ` bounds `G.rainbowKConnectionNumber k` above
by `ℓ`. -/
theorem HasRainbowKConnectedColoring.rainbowKConnectionNumber_le {k ℓ : ℕ}
    (h : G.HasRainbowKConnectedColoring k ℓ) : G.rainbowKConnectionNumber k ≤ ℓ :=
  sInf_le ⟨ℓ, h, rfl⟩

/-- Any rainbow `k`-connected edge labeling with a finite color palette `α` bounds
`G.rainbowKConnectionNumber k` above by `Fintype.card α`. -/
theorem IsRainbowKConnectedColoring.rainbowKConnectionNumber_le {α : Type*} [Fintype α] {k : ℕ}
    {c : G.EdgeLabeling α} (hc : G.IsRainbowKConnectedColoring k c) :
    G.rainbowKConnectionNumber k ≤ Fintype.card α :=
  HasRainbowKConnectedColoring.rainbowKConnectionNumber_le
    ⟨c.compRight (Fintype.equivFin α), hc.compRight_of_injective (Fintype.equivFin α).injective⟩

/-- Lower-bound characterization of `SimpleGraph.rainbowKConnectionNumber`. -/
theorem le_rainbowKConnectionNumber_iff {k m : ℕ} :
    (m : ℕ∞) ≤ G.rainbowKConnectionNumber k ↔
      ∀ ℓ : ℕ, G.HasRainbowKConnectedColoring k ℓ → m ≤ ℓ := by
  rw [rainbowKConnectionNumber, le_sInf_iff]
  simp

/-- `G.rainbowKConnectionNumber k` is finite (`≠ ⊤`) if and only if `G` admits a rainbow
`k`-connected `ℓ`-coloring for some `ℓ : ℕ`. -/
theorem rainbowKConnectionNumber_ne_top_iff_exists {k : ℕ} :
    G.rainbowKConnectionNumber k ≠ ⊤ ↔ ∃ ℓ : ℕ, G.HasRainbowKConnectedColoring k ℓ := by
  refine ⟨fun hne ↦ ?_, fun ⟨ℓ, hℓ⟩ ↦
    (hℓ.rainbowKConnectionNumber_le.trans_lt (ENat.natCast_lt_top ℓ)).ne⟩
  by_contra! hemp
  have hS : {ℓ : ℕ | G.HasRainbowKConnectedColoring k ℓ} = ∅ :=
    Set.eq_empty_of_forall_notMem hemp
  exact hne (by rw [rainbowKConnectionNumber, hS, Set.image_empty, sInf_empty])

/-- Upper-bound threshold equivalence: `G.rainbowKConnectionNumber k ≤ ℓ` if and only if
`G.HasRainbowKConnectedColoring k ℓ`. -/
theorem rainbowKConnectionNumber_le_iff {k ℓ : ℕ} :
    G.rainbowKConnectionNumber k ≤ ℓ ↔ G.HasRainbowKConnectedColoring k ℓ := by
  refine ⟨fun hle ↦ ?_, HasRainbowKConnectedColoring.rainbowKConnectionNumber_le⟩
  obtain ⟨m, hm⟩ := rainbowKConnectionNumber_ne_top_iff_exists.mp
    (hle.trans_lt (ENat.natCast_lt_top ℓ)).ne
  let ℓ₀ := sInf {n : ℕ | G.HasRainbowKConnectedColoring k n}
  have hmem : G.HasRainbowKConnectedColoring k ℓ₀ :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.HasRainbowKConnectedColoring k n}.Nonempty)
  have hℓ₀_le : (ℓ₀ : ℕ∞) ≤ G.rainbowKConnectionNumber k :=
    le_rainbowKConnectionNumber_iff.mpr fun n hn ↦ Nat.sInf_le hn
  exact hmem.mono_colors (Nat.cast_le.mp (hℓ₀_le.trans hle))

/-- Strict lower-bound threshold equivalence: `(ℓ : ℕ∞) + 1 ≤ G.rainbowKConnectionNumber k` if and
only if `G` does not admit a rainbow `k`-connected `ℓ`-coloring. -/
theorem add_one_le_rainbowKConnectionNumber_iff {k ℓ : ℕ} :
    (ℓ : ℕ∞) + 1 ≤ G.rainbowKConnectionNumber k ↔ ¬ G.HasRainbowKConnectedColoring k ℓ := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top ℓ), ← not_le, rainbowKConnectionNumber_le_iff]

/-- Exact value characterization: `G.rainbowKConnectionNumber k = ℓ + 1` if and only if `G` admits
a rainbow `k`-connected `(ℓ + 1)`-coloring and no rainbow `k`-connected `ℓ`-coloring. -/
theorem rainbowKConnectionNumber_eq_add_one_iff {k ℓ : ℕ} :
    G.rainbowKConnectionNumber k = ℓ + 1 ↔
      G.HasRainbowKConnectedColoring k (ℓ + 1) ∧ ¬ G.HasRainbowKConnectedColoring k ℓ := by
  rw [eq_iff_le_not_lt, not_lt, add_one_le_rainbowKConnectionNumber_iff, ← Nat.cast_add_one,
    rainbowKConnectionNumber_le_iff]

/-- Agreement at `k = 1`: `G.rainbowKConnectionNumber 1 = G.rainbowConnectionNumber`. -/
@[simp]
theorem rainbowKConnectionNumber_one (G : SimpleGraph V) :
    G.rainbowKConnectionNumber 1 = G.rainbowConnectionNumber :=
  ENat.eq_of_forall_natCast_le_iff fun _ ↦ by
    simp [le_rainbowKConnectionNumber_iff, le_rainbowConnectionNumber_iff]

/-- Every graph on a subsingleton vertex type has rainbow `k`-connection number `0`. -/
@[simp]
theorem rainbowKConnectionNumber_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.rainbowKConnectionNumber k = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, rainbowKConnectionNumber_le_iff]
  exact hasRainbowKConnectedColoring_of_subsingleton G k 0

/-- At `k = 0`, every graph satisfies `G.rainbowKConnectionNumber 0 ≤ 1`. -/
theorem rainbowKConnectionNumber_zero_le_one (G : SimpleGraph V) :
    G.rainbowKConnectionNumber 0 ≤ 1 := by
  rw [← Nat.cast_one, rainbowKConnectionNumber_le_iff]
  exact ⟨fun _ ↦ 0, isRainbowKConnectedColoring_zero G _⟩

/-- Monotonicity of `rainbowKConnectionNumber` in the path-multiplicity parameter `k`. -/
@[gcongr]
theorem rainbowKConnectionNumber_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.rainbowKConnectionNumber k₁ ≤ G.rainbowKConnectionNumber k₂ :=
  le_sInf fun _ ⟨_, hℓ, hEq⟩ ↦ hEq ▸ (hℓ.anti_k hk).rainbowKConnectionNumber_le

/-- For `1 ≤ k`, a bijective-on-vertices graph homomorphism `f : G →g G'` cannot increase the
rainbow `k`-connection number: `G'.rainbowKConnectionNumber k ≤ G.rainbowKConnectionNumber k`. -/
theorem rainbowKConnectionNumber_le_of_bijective_hom {G' : SimpleGraph W} {f : G →g G'}
    (hf : Function.Bijective f) {k : ℕ} (hk : 1 ≤ k) :
    G'.rainbowKConnectionNumber k ≤ G.rainbowKConnectionNumber k :=
  le_sInf fun _ ⟨_, hℓ, hEq⟩ ↦ hEq ▸ (hℓ.of_bijective_hom hf hk).rainbowKConnectionNumber_le

/-- For `1 ≤ k`, adding edges cannot increase the rainbow `k`-connection number: if `G ≤ H`, then
`H.rainbowKConnectionNumber k ≤ G.rainbowKConnectionNumber k`. -/
theorem rainbowKConnectionNumber_anti (hGH : G ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    H.rainbowKConnectionNumber k ≤ G.rainbowKConnectionNumber k :=
  rainbowKConnectionNumber_le_of_bijective_hom (f := .ofLE hGH) Function.bijective_id hk

/-- Graph isomorphisms preserve the rainbow `k`-connection number for every `k : ℕ`. -/
theorem Iso.rainbowKConnectionNumber_eq {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.rainbowKConnectionNumber k = G'.rainbowKConnectionNumber k :=
  le_antisymm
    (le_sInf fun _ ⟨_, hℓ, hEq⟩ ↦
      hEq ▸ (e.hasRainbowKConnectedColoring_iff.mpr hℓ).rainbowKConnectionNumber_le)
    (le_sInf fun _ ⟨_, hℓ, hEq⟩ ↦
      hEq ▸ (e.hasRainbowKConnectedColoring_iff.mp hℓ).rainbowKConnectionNumber_le)

end RainbowKConnectionNumber

/-! ### Structural Lower Bounds and Menger Vertex-Connectivity Bridge -/

section LowerBoundsAndMenger

variable {V α : Type*} {G : SimpleGraph V}

/-- On any nontrivial vertex type and for `2 ≤ k`, no `1`-coloring of `G` can be rainbow
`k`-connected, because a simple graph has at most one walk of length at most `1` between any two
distinct vertices. -/
theorem not_hasRainbowKConnectedColoring_one_of_two_le [Nontrivial V] {k : ℕ} (hk : 2 ≤ k) :
    ¬ G.HasRainbowKConnectedColoring k 1 := by
  rintro ⟨c, hc⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨P, hinj, _, hrb, _⟩ := (hc.anti hk) huv
  have heq : (0 : Fin 2) = 1 := hinj (Walk.eq_of_length_le_one
    (hrb 0).length_le_one_of_subsingleton (hrb 1).length_le_one_of_subsingleton)
  exact absurd heq (by decide)

/-- Universal lower bound for `2 ≤ k`: on any nontrivial vertex type,
`2 ≤ G.rainbowKConnectionNumber k`. -/
theorem two_le_rainbowKConnectionNumber [Nontrivial V] {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℕ∞) ≤ G.rainbowKConnectionNumber k := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, add_one_le_rainbowKConnectionNumber_iff]
  exact not_hasRainbowKConnectedColoring_one_of_two_le hk

private lemma coloring_fin_two_eq_iff_even_length (C : G.Coloring (Fin 2)) {u v : V}
    (p : G.Walk u v) : C u = C v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hne : C u ≠ C w := C.valid hadj
    have hfin : C u = C v ↔ C w ≠ C v := by
      have := (C u).isLt; have := (C w).isLt; have := (C v).isLt
      have : (C u).val ≠ (C w).val := fun h ↦ hne (Fin.ext h)
      refine ⟨fun h h' ↦ hne (h.trans h'.symm), fun h ↦ Fin.ext ?_⟩
      have : (C w).val ≠ (C v).val := fun h' ↦ h (Fin.ext h')
      omega
    rw [Walk.length_cons, Nat.even_add_one, hfin, ne_eq, ih]

/-- Bipartite parity obstruction: on any nontrivial bipartite graph `G` and for `2 ≤ k`, no
`2`-coloring of `G` is rainbow `k`-connected, because every walk between adjacent vertices has odd
length and any rainbow walk in `2` colors has length at most `2`. -/
theorem IsBipartite.not_hasRainbowKConnectedColoring_two [Nontrivial V] (hG : G.IsBipartite)
    {k : ℕ} (hk : 2 ≤ k) : ¬ G.HasRainbowKConnectedColoring k 2 := by
  obtain ⟨C⟩ := hG
  rintro ⟨c, hc⟩
  have hc₂ : G.IsRainbowKConnectedColoring 2 c := hc.anti hk
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  obtain ⟨P₀, _, _, _, _⟩ := hc₂ huv₀
  obtain ⟨u, w, hadj⟩ : ∃ u w : V, G.Adj u w := by
    cases hP₀ : P₀ 0 with
    | nil => exact (huv₀ rfl).elim
    | @cons _ w _ hadj _ => exact ⟨u₀, w, hadj⟩
  obtain ⟨P, hinj, _, hrb, _⟩ := hc₂ (G.ne_of_adj hadj)
  have hlen_le_one : ∀ i : Fin 2, (P i).length ≤ 1 := fun i ↦ by
    have hle2 : (P i).length ≤ 2 := by simpa using (hrb i).length_le_card_of_fintype
    have hnot_even : ¬ Even (P i).length := fun hev ↦
      C.valid hadj ((coloring_fin_two_eq_iff_even_length C (P i)).mpr hev)
    rcases Nat.even_or_odd (P i).length with hev | ⟨_, hm⟩
    · exact (hnot_even hev).elim
    · omega
  have heq : (0 : Fin 2) = 1 := hinj (Walk.eq_of_length_le_one (hlen_le_one 0) (hlen_le_one 1))
  exact absurd heq (by decide)

/-- Bipartite parity lower bound: on any nontrivial bipartite graph `G` and for `2 ≤ k`,
`3 ≤ G.rainbowKConnectionNumber k`. -/
theorem IsBipartite.three_le_rainbowKConnectionNumber [Nontrivial V] (hG : G.IsBipartite)
    {k : ℕ} (hk : 2 ≤ k) : (3 : ℕ∞) ≤ G.rainbowKConnectionNumber k := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, add_one_le_rainbowKConnectionNumber_iff]
  exact hG.not_hasRainbowKConnectedColoring_two hk

/-- **Vertex-connectivity necessity.** On any nontrivial vertex type (finite or infinite) and for
any `k : ℕ`, a graph admitting a rainbow `k`-connected edge labeling is `k`-vertex-connected. -/
theorem IsRainbowKConnectedColoring.isVertexConnected [Nontrivial V] {k : ℕ}
    {c : G.EdgeLabeling α} (hc : G.IsRainbowKConnectedColoring k c) :
    G.IsVertexConnected k := by
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · cases finite_or_infinite V with
    | inr _ =>
      rw [ENat.card_eq_top_of_infinite]
      exact le_top
    | inl _ =>
      classical
      have : Fintype V := Fintype.ofFinite V
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      obtain ⟨P, hinj, hpath, _, hdisj⟩ := hc huv
      let X : Finset V := Finset.univ \ {u, v}
      have huX : u ∉ X := by simp [X]
      have hvX : v ∉ X := by simp [X]
      have hnot_reach :
          ¬ ((G.deleteEdges {s(u, v)}).induce (X : Set V)ᶜ).Reachable ⟨u, huX⟩ ⟨v, hvX⟩ := by
        rintro ⟨p⟩
        cases p with
        | nil => exact huv rfl
        | @cons _ z _ hadj _ =>
          by_cases hzu : z.val = u
          · exact hadj.ne (Subtype.ext hzu.symm)
          · have hzv : z.val = v := by
              by_contra hzv
              exact z.property (by simp [X, hzu, hzv])
            have hdel : (G.deleteEdges {s(u, v)}).Adj u z.val := hadj
            rw [hzv] at hdel
            simp at hdel
      have hcard_le : Fintype.card (Fin k) ≤ X.card + 1 :=
        card_le_card_add_one_of_not_reachable_induce_deleteEdges hinj hpath hdisj huX hvX
          hnot_reach
      have hpair_sub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hpair_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      have hX_card : X.card = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_univ, hpair_card]
      have htwo_le : 2 ≤ Fintype.card V := hpair_card ▸ Finset.card_le_card hpair_sub
      rw [Fintype.card_fin, hX_card] at hcard_le
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast (by omega : k + 1 ≤ Fintype.card V)
  · obtain rfl | huv := eq_or_ne u v
    · exact .rfl
    · obtain ⟨P, _, _, _, hdisj⟩ := hc huv
      exact isVertexReachable_of_pairwise_internallyDisjoint hdisj

/-- On any nontrivial vertex type, if `G` is not `k`-vertex-connected then
`G.rainbowKConnectionNumber k = ⊤`. -/
theorem rainbowKConnectionNumber_eq_top_of_not_isVertexConnected [Nontrivial V] {k : ℕ}
    (h : ¬ G.IsVertexConnected k) : G.rainbowKConnectionNumber k = ⊤ := by
  by_contra hne
  obtain ⟨_, _, hc⟩ := rainbowKConnectionNumber_ne_top_iff_exists.mp hne
  exact h hc.isVertexConnected

/-- **Menger edge-count upper bound.** On a finite vertex type, any `k`-vertex-connected graph `G`
satisfies `G.rainbowKConnectionNumber k ≤ G.edgeSet.ncard` via the injective edge labeling
`id : G.EdgeLabeling G.edgeSet`. -/
theorem IsVertexConnected.rainbowKConnectionNumber_le_ncard_edgeSet [Finite V] {k : ℕ}
    (hG : G.IsVertexConnected k) : G.rainbowKConnectionNumber k ≤ G.edgeSet.ncard := by
  have hk_lt : k < Nat.card V := Nat.lt_of_succ_le hG.add_one_le_natCard
  have hpaths := (isVertexConnected_iff_forall_exists_paths hk_lt).mp hG
  have hc : G.IsRainbowKConnectedColoring k (id : G.EdgeLabeling G.edgeSet) := fun u v huv ↦ by
    obtain ⟨P, hinj, hpath, hdisj⟩ := hpaths u v huv
    exact ⟨P, hinj, hpath,
      fun i ↦ (hpath i).isTrail.isRainbow_of_injective Function.injective_id, hdisj⟩
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hle := hc.rainbowKConnectionNumber_le
  rwa [Set.fintypeCard_eq_ncard] at hle

/-- **Finite Menger characterization of finite rainbow `k`-connection number.** For any finite
graph `G` on at least two vertices and any `k : ℕ`, `G.rainbowKConnectionNumber k ≠ ⊤` if and only
if `G` is `k`-vertex-connected. -/
theorem rainbowKConnectionNumber_ne_top_iff_isVertexConnected [Finite V] [Nontrivial V] {k : ℕ} :
    G.rainbowKConnectionNumber k ≠ ⊤ ↔ G.IsVertexConnected k :=
  ⟨fun hne ↦ let ⟨_, _, hc⟩ := rainbowKConnectionNumber_ne_top_iff_exists.mp hne
      hc.isVertexConnected,
    fun hG ↦ (hG.rainbowKConnectionNumber_le_ncard_edgeSet.trans_lt (ENat.natCast_lt_top _)).ne⟩

/-- Negated form of `rainbowKConnectionNumber_ne_top_iff_isVertexConnected`: on a finite nontrivial
vertex type, `G.rainbowKConnectionNumber k = ⊤` iff `¬ G.IsVertexConnected k`. -/
theorem rainbowKConnectionNumber_eq_top_iff_not_isVertexConnected [Finite V] [Nontrivial V]
    {k : ℕ} : G.rainbowKConnectionNumber k = ⊤ ↔ ¬ G.IsVertexConnected k := by
  rw [← not_iff_not, not_not]
  exact rainbowKConnectionNumber_ne_top_iff_isVertexConnected

end LowerBoundsAndMenger

/-! ### Exact Small-Graph Evaluations and Separation Witnesses -/

section SmallGraphEvaluations

private lemma eq_toWalk_of_monochromatic_twoStep_fin_three
    {c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)} {a b w : Fin 3}
    (hab : (⊤ : SimpleGraph (Fin 3)).Adj a b) (haw : (⊤ : SimpleGraph (Fin 3)).Adj a w)
    (hwb : (⊤ : SimpleGraph (Fin 3)).Adj w b) (hmono : c ⟨s(a, w), haw⟩ = c ⟨s(w, b), hwb⟩)
    {p : (⊤ : SimpleGraph (Fin 3)).Walk a b} (hp : p.IsPath) (hrb : p.IsRainbow c) :
    p = hab.toWalk := by
  cases p with
  | nil => exact (hab.ne rfl).elim
  | @cons _ z _ h₁ q =>
    cases q with
    | nil => rfl
    | @cons _ y _ h₂ r =>
      cases r with
      | nil =>
        have hzw : z = w := by
          have := h₁.ne.symm; have := h₂.ne; have := haw.ne; have := hwb.ne; have := hab.ne
          fin_cases a <;> fin_cases b <;> fin_cases w <;> fin_cases z <;> simp_all
        subst hzw
        exact (((Walk.isRainbow_twoStep h₁ h₂ c).mp hrb) hmono).elim
      | cons _ _ =>
        have hnd := hp.support_nodup.length_le_card
        simp at hnd; omega

private lemma not_hasRainbowKConnectedColoring_top_fin_three_two_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasRainbowKConnectedColoring 2 2 := by
  rintro ⟨c, hc⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  obtain ⟨a, b, w, hab, haw, hwb, hmono⟩ :
      ∃ (a b w : Fin 3) (hab : (⊤ : SimpleGraph (Fin 3)).Adj a b)
        (haw : (⊤ : SimpleGraph (Fin 3)).Adj a w) (hwb : (⊤ : SimpleGraph (Fin 3)).Adj w b),
        c ⟨s(a, w), haw⟩ = c ⟨s(w, b), hwb⟩ := by
    let x01 := c ⟨s(0, 1), h01⟩; let x12 := c ⟨s(1, 2), h12⟩; let x02 := c ⟨s(0, 2), h02⟩
    by_cases h1 : x01 = x12
    · exact ⟨0, 2, 1, h02, h01, h12, h1⟩
    · by_cases h2 : x02 = x12
      · exact ⟨0, 1, 2, h01, h02, h12.symm, by simpa [Sym2.eq_swap] using h2⟩
      · refine ⟨1, 2, 0, h12, h01.symm, h02, ?_⟩
        have := x01.isLt; have := x12.isLt; have := x02.isLt
        have : x01.val ≠ x12.val := fun h ↦ h1 (Fin.ext h)
        have : x02.val ≠ x12.val := fun h ↦ h2 (Fin.ext h)
        have heq : x01 = x02 := Fin.ext (by omega)
        simpa [Sym2.eq_swap] using heq
  obtain ⟨P, hinj, hpath, hrb, _⟩ := hc hab.ne
  have hP0 := eq_toWalk_of_monochromatic_twoStep_fin_three hab haw hwb hmono (hpath 0) (hrb 0)
  have hP1 := eq_toWalk_of_monochromatic_twoStep_fin_three hab haw hwb hmono (hpath 1) (hrb 1)
  exact absurd (hinj (hP0.trans hP1.symm)) (by decide)

/-- Exact rainbow `2`-connection number of $K_3$ (`⊤ : SimpleGraph (Fin 3)`):
`(⊤ : SimpleGraph (Fin 3)).rainbowKConnectionNumber 2 = 3`. -/
theorem rainbowKConnectionNumber_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).rainbowKConnectionNumber 2 = 3 := by
  refine le_antisymm ?_ ?_
  · have hvc : (⊤ : SimpleGraph (Fin 3)).IsVertexConnected 2 := by
      simp only [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
        Nat.cast_ofNat]
      decide
    have hle := hvc.rainbowKConnectionNumber_le_ncard_edgeSet
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
      decide
    rwa [hcard] at hle
  · rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, add_one_le_rainbowKConnectionNumber_iff]
    exact not_hasRainbowKConnectedColoring_top_fin_three_two_two

/-- Because $K_3$ has only $3 < 3 + 1$ vertices, it is not $3$-vertex-connected and satisfies
`(⊤ : SimpleGraph (Fin 3)).rainbowKConnectionNumber 3 = ⊤`. -/
theorem rainbowKConnectionNumber_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).rainbowKConnectionNumber 3 = ⊤ := by
  apply rainbowKConnectionNumber_eq_top_of_not_isVertexConnected
  simp only [Nat.cast_ofNat, isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, not_le]
  decide

/-- Explicit cyclic $3$-edge-coloring of $K_{2, 3}$ (`completeBipartiteGraph (Fin 2) (Fin 3)`),
assigning color `(i + j) mod 3` to each edge `{inl i, inr j}`. -/
private def k23Sym2Coloring : Sym2 (Fin 2 ⊕ Fin 3) → Fin 3 :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl i, .inr j | .inr j, .inl i => ⟨(i.val + j.val) % 3, Nat.mod_lt _ (by decide)⟩
    | _, _ => 0, by intro x y; cases x <;> cases y <;> rfl⟩

private lemma k23_inl_inr_witness (i : Fin 2) (j : Fin 3) :
    ∃ P : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (.inl i) (.inr j),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin 3)) k23Sym2Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let G₂₃ := completeBipartiteGraph (Fin 2) (Fin 3)
  let c := EdgeLabeling.ofSym2 G₂₃ k23Sym2Coloring
  have hadj : G₂₃.Adj (.inl i) (.inr j) := Or.inl ⟨rfl, rfl⟩
  let i' : Fin 2 := ⟨1 - i.val, by omega⟩
  let j' : Fin 3 := ⟨(j.val + if i.val = 0 then 2 else 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hij_ne : j' ≠ j := by fin_cases i <;> fin_cases j <;> decide
  have hii_ne : i' ≠ i := by fin_cases i <;> decide
  have h₁ : G₂₃.Adj (.inl i) (.inr j') := Or.inl ⟨rfl, rfl⟩
  have h₂ : G₂₃.Adj (.inr j') (.inl i') := Or.inr ⟨rfl, rfl⟩
  have h₃ : G₂₃.Adj (.inl i') (.inr j) := Or.inl ⟨rfl, rfl⟩
  let q : G₂₃.Walk (.inl i) (.inr j) := Walk.threeStep h₁ h₂ h₃
  let S : Fin 1 → Set (Fin 2 ⊕ Fin 3) := fun _ ↦ {.inr j', .inl i'}
  obtain ⟨hinj, hdisj⟩ :=
    Walk.injective_and_pairwise_internallyDisjoint_cons_toWalk hadj (P := fun _ ↦ q) (S := S)
      (fun _ ↦ ⟨.inr j', by simp [q, Walk.support_threeStep], by simp [S]⟩)
      (fun _ w hw ↦ by
        rcases hw with rfl | rfl
        · exact ⟨by simp, by simpa using hij_ne⟩
        · exact ⟨by simpa using hii_ne, by simp⟩)
      (fun _ w hw ↦ by
        dsimp only [q] at hw
        rw [Walk.support_threeStep] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl))
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
  refine ⟨Fin.cons hadj.toWalk (fun _ ↦ q), hinj, fun t ↦ ?_, fun t ↦ ?_, hdisj⟩
  · induction t using Fin.cases with
    | zero => exact hadj.isPath_toWalk
    | succ _ =>
      rw [Fin.cons_succ]
      change q.IsPath
      rw [Walk.isPath_threeStep]
      exact ⟨by simpa using hii_ne.symm, by simpa using hij_ne, by simp⟩
  · induction t using Fin.cases with
    | zero => exact Walk.isRainbow_toWalk hadj c
    | succ _ =>
      rw [Fin.cons_succ]
      change q.IsRainbow c
      rw [Walk.isRainbow_threeStep]
      simp only [c, EdgeLabeling.ofSym2_apply]
      fin_cases i <;> fin_cases j <;> decide

private lemma k23_inl_inl_witness {i₁ i₂ : Fin 2} (huv : (Sum.inl i₁ : Fin 2 ⊕ Fin 3) ≠ .inl i₂) :
    ∃ P : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (.inl i₁) (.inl i₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin 3)) k23Sym2Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let G₂₃ := completeBipartiteGraph (Fin 2) (Fin 3)
  let c := EdgeLabeling.ofSym2 G₂₃ k23Sym2Coloring
  let mid : Fin 2 → Fin 3 := fun t ↦ ⟨t.val, by omega⟩
  have h₁ : ∀ t : Fin 2, G₂₃.Adj (.inl i₁) (.inr (mid t)) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have h₂ : ∀ t : Fin 2, G₂₃.Adj (.inr (mid t)) (.inl i₂) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  let P : Fin 2 → G₂₃.Walk (.inl i₁) (.inl i₂) := fun t ↦ Walk.twoStep (h₁ t) (h₂ t)
  let S : Fin 2 → Set (Fin 2 ⊕ Fin 3) := fun t ↦ {.inr (mid t)}
  obtain ⟨hinj, hdisj⟩ :=
    Walk.injective_and_pairwise_internallyDisjoint_of_sets (P := P) (S := S)
      (fun t ↦ ⟨.inr (mid t), by simp [P], by simp [S]⟩)
      (fun t w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; simp)
      (fun t w hw ↦ by
        simp only [P, Walk.support_twoStep, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Set.mem_singleton _))
        · exact Or.inr (Or.inl rfl))
      (fun s t hst ↦ Set.disjoint_singleton.mpr fun h ↦ hst (by
        have h' := congrArg Fin.val (Sum.inr.inj h)
        exact Fin.ext h'))
  refine ⟨P, hinj, fun t ↦ (Walk.isPath_twoStep (h₁ t) (h₂ t)).mpr huv, fun t ↦ ?_, hdisj⟩
  rw [show P t = Walk.twoStep (h₁ t) (h₂ t) from rfl, Walk.isRainbow_twoStep]
  simp only [EdgeLabeling.ofSym2_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases t <;> first | contradiction | decide

private lemma k23_inr_inr_witness {j₁ j₂ : Fin 3} (huv : (Sum.inr j₁ : Fin 2 ⊕ Fin 3) ≠ .inr j₂) :
    ∃ P : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (.inr j₁) (.inr j₂),
      Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow
        (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin 3)) k23Sym2Coloring)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let G₂₃ := completeBipartiteGraph (Fin 2) (Fin 3)
  let c := EdgeLabeling.ofSym2 G₂₃ k23Sym2Coloring
  have h₁ : ∀ t : Fin 2, G₂₃.Adj (.inr j₁) (.inl t) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  have h₂ : ∀ t : Fin 2, G₂₃.Adj (.inl t) (.inr j₂) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  let P : Fin 2 → G₂₃.Walk (.inr j₁) (.inr j₂) := fun t ↦ Walk.twoStep (h₁ t) (h₂ t)
  let S : Fin 2 → Set (Fin 2 ⊕ Fin 3) := fun t ↦ {.inl t}
  obtain ⟨hinj, hdisj⟩ :=
    Walk.injective_and_pairwise_internallyDisjoint_of_sets (P := P) (S := S)
      (fun t ↦ ⟨.inl t, by simp [P], by simp [S]⟩)
      (fun t w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; simp)
      (fun t w hw ↦ by
        simp only [P, Walk.support_twoStep, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Set.mem_singleton _))
        · exact Or.inr (Or.inl rfl))
      (fun s t hst ↦ Set.disjoint_singleton.mpr fun h ↦ hst (Sum.inl.inj h))
  refine ⟨P, hinj, fun t ↦ (Walk.isPath_twoStep (h₁ t) (h₂ t)).mpr huv, fun t ↦ ?_, hdisj⟩
  rw [show P t = Walk.twoStep (h₁ t) (h₂ t) from rfl, Walk.isRainbow_twoStep]
  simp only [EdgeLabeling.ofSym2_apply]
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases t <;> first | contradiction | decide

private lemma isRainbowKConnectedColoring_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsRainbowKConnectedColoring 2
      (EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin 2) (Fin 3)) k23Sym2Coloring) := by
  intro u v huv
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ => exact k23_inl_inl_witness huv
    | inr j => exact k23_inl_inr_witness i₁ j
  | inr j₁ =>
    cases v with
    | inl i =>
      exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (k23_inl_inr_witness i j₁)
    | inr j₂ => exact k23_inr_inr_witness huv

/-- Exact rainbow `2`-connection number of $K_{2, 3}$, demonstrating tightness of the bipartite
parity lower bound `IsBipartite.three_le_rainbowKConnectionNumber`:
`(completeBipartiteGraph (Fin 2) (Fin 3)).rainbowKConnectionNumber 2 = 3`. -/
theorem rainbowKConnectionNumber_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).rainbowKConnectionNumber 2 = 3 :=
  le_antisymm
    (HasRainbowKConnectedColoring.rainbowKConnectionNumber_le (ℓ := 3)
      ⟨_, isRainbowKConnectedColoring_k23⟩)
    ((IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)).three_le_rainbowKConnectionNumber
      (by decide))

/-- Explicit $2$-edge-coloring of $K_4$ (`⊤ : SimpleGraph (Fin 4)`), decomposing $E(K_4)$ into the
$3$-edge path `0 - 1 - 2 - 3` of color `0` and its complementary $3$-edge path `1 - 3 - 0 - 2` of
color `1`. -/
private def k4Sym2Coloring : Sym2 (Fin 4) → Fin 2 :=
  Sym2.lift ⟨fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 0 else 1,
    fun _ _ ↦ by simp [or_comm]⟩

private lemma k4_pair_witness {u v : Fin 4} (huv : u ≠ v) (w : Fin 4) (hwu : w ≠ u) (hwv : w ≠ v)
    (hcol : k4Sym2Coloring s(u, w) ≠ k4Sym2Coloring s(w, v)) :
    ∃ P : Fin 2 → (⊤ : SimpleGraph (Fin 4)).Walk u v,
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow (EdgeLabeling.ofSym2 (⊤ : SimpleGraph (Fin 4)) k4Sym2Coloring)) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  have hadj : (⊤ : SimpleGraph (Fin 4)).Adj u v := (top_adj u v).mpr huv
  let q := Walk.twoStep ((top_adj u w).mpr hwu.symm) ((top_adj w v).mpr hwv)
  obtain ⟨hinj, hdisj⟩ :=
    Walk.injective_and_pairwise_internallyDisjoint_cons_toWalk hadj
      (P := fun _ : Fin 1 ↦ q) (S := fun _ : Fin 1 ↦ ({w} : Set (Fin 4)))
      (fun _ ↦ ⟨w, by simp [q], rfl⟩)
      (fun _ x hx ↦ by rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨hwu, hwv⟩)
      (fun _ x hx ↦ by
        simp only [q, Walk.support_twoStep, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl))
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
  refine ⟨Fin.cons hadj.toWalk (fun _ ↦ q), hinj, fun i ↦ ?_, fun i ↦ ?_, hdisj⟩
  · induction i using Fin.cases with
    | zero => exact hadj.isPath_toWalk
    | succ _ => simp [q, huv]
  · induction i using Fin.cases with
    | zero => exact Walk.isRainbow_toWalk hadj _
    | succ _ => simpa [q, Walk.isRainbow_twoStep] using hcol

private lemma k4_lt_witness {u v : Fin 4} (huv : u < v) :
    ∃ P : Fin 2 → (⊤ : SimpleGraph (Fin 4)).Walk u v,
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, (P i).IsRainbow (EdgeLabeling.ofSym2 (⊤ : SimpleGraph (Fin 4)) k4Sym2Coloring)) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  fin_cases u <;> fin_cases v
  all_goals try (exfalso; exact absurd huv (by decide))
  · exact k4_pair_witness (by decide) 2 (by decide) (by decide) (by decide)
  · exact k4_pair_witness (by decide) 3 (by decide) (by decide) (by decide)
  · exact k4_pair_witness (by decide) 1 (by decide) (by decide) (by decide)
  · exact k4_pair_witness (by decide) 0 (by decide) (by decide) (by decide)
  · exact k4_pair_witness (by decide) 0 (by decide) (by decide) (by decide)
  · exact k4_pair_witness (by decide) 1 (by decide) (by decide) (by decide)

/-- Exact rainbow `2`-connection number of $K_4$ (`⊤ : SimpleGraph (Fin 4)`), demonstrating
tightness of `two_le_rainbowKConnectionNumber`:
`(⊤ : SimpleGraph (Fin 4)).rainbowKConnectionNumber 2 = 2`. -/
theorem rainbowKConnectionNumber_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).rainbowKConnectionNumber 2 = 2 := by
  refine le_antisymm ?_ (two_le_rainbowKConnectionNumber (by decide))
  refine HasRainbowKConnectedColoring.rainbowKConnectionNumber_le (ℓ := 2)
    ⟨EdgeLabeling.ofSym2 (⊤ : SimpleGraph (Fin 4)) k4Sym2Coloring, fun u v huv ↦ ?_⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact k4_lt_witness hlt
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm (k4_lt_witness hgt)

end SmallGraphEvaluations

end SimpleGraph
