module

public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Reed's Chromatic–Clique–Degree Conjecture and Vizing's Triangle-Free Problem

Reusable infrastructure around **Reed's conjecture** (1998) and **Vizing's triangle-free
problem** (1968) on canonical `SimpleGraph` carriers:
1. **Bound functions & ceiling calculus**: `SimpleGraph.reedBound` (`⌊(ω + Δ + 2) / 2⌋`) and
   `SimpleGraph.vizingTriangleFreeBound` (`⌊Δ / 2⌋ + 2`), monotonicity, shift identities, `ℝ` and
   `ℚ` `Nat.ceil` characterizations (`⌈(ω + Δ + 1) / 2⌉₊ = reedBound ω Δ` and
   `⌈(Δ + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound Δ`), and the invariant sandwich
   `ω(G) ≤ reedBound ω(G) Δ(G) ≤ Δ(G) + 1`.
2. **Canonical open conjecture predicates (`PaperLib/CONJECTURES.md`)**:
   `SimpleGraph.SatisfiesReedBound`, `SimpleGraph.ReedConjecture`,
   `SimpleGraph.SatisfiesVizingTriangleFreeBound`, and `SimpleGraph.VizingTriangleFreeConjecture`,
   with `_def`/`@[simp, grind =]` APIs, isomorphism invariance, universe-polymorphic `Fintype`
   equivalences, upper-bound parameter equivalences, and connected-component reductions.
3. **Conditional reductions & independent-set peeling (under standard Lean axioms)**:
   `SimpleGraph.SatisfiesReedBound.satisfiesVizingTriangleFreeBound`,
   `SimpleGraph.ReedConjecture.vizingTriangleFreeConjecture`, and the clique-and-degree-dropping
   peeling step `SimpleGraph.satisfiesReedBound_of_isIndepSet_induce_compl`.
4. **Unconditional regimes**: edgeless graphs (`SimpleGraph.satisfiesReedBound_bot`), complete
   graphs (`SimpleGraph.chromaticNumber_top_eq_reedBound`, `SimpleGraph.satisfiesReedBound_top`),
   bipartite graphs (`SimpleGraph.satisfiesReedBound_of_isBipartite`), graphs with `Δ ≤ 2`
   (`SimpleGraph.satisfiesReedBound_of_maxDegree_le_two`), the Brooks high-clique regime
   `Δ(G) ≤ ω(G) + 2` (`SimpleGraph.satisfiesReedBound_of_maxDegree_le_cliqueNum_add_two`), and
   triangle-free graphs with `Δ ≤ 4`
   (`SimpleGraph.satisfiesReedBound_of_cliqueFree_three_of_maxDegree_le_four`,
   `SimpleGraph.satisfiesVizingTriangleFreeBound_of_maxDegree_le_four`).
5. **Tightness & hypothesis-sharpness witnesses**: exact equality on `cycleGraph 5` (`Δ = 2`) and
   the Petersen graph `kneserGraph (Fin 5) 2` (`Δ = 3`, via general Kneser regularity
   `SimpleGraph.degree_kneserGraph`), plus sharpness of `CliqueFree 3` on `⊤ : SimpleGraph (Fin 4)`
   and of `[Nonempty V]` on `⊤ : SimpleGraph (Fin 0)`.

## Main declarations

- **Bounds**: `SimpleGraph.reedBound`, `SimpleGraph.vizingTriangleFreeBound`,
  `SimpleGraph.ceil_clique_add_maxDegree_eq_reedBound`,
  `SimpleGraph.ceil_clique_add_maxDegree_rat_eq_reedBound`,
  `SimpleGraph.reedBound_two_left`, `SimpleGraph.vizingTriangleFreeBound_eq_div_add_one`,
  `SimpleGraph.ceil_half_add_one_add_one_eq_vizingTriangleFreeBound`,
  `SimpleGraph.ceil_half_add_one_add_one_rat_eq_vizingTriangleFreeBound`,
  `SimpleGraph.cliqueNum_le_reedBound_cliqueNum_maxDegree`,
  `SimpleGraph.reedBound_cliqueNum_maxDegree_le_maxDegree_add_one`.
- **Conjectures & structural equivalences**: `SimpleGraph.SatisfiesReedBound`,
  `SimpleGraph.ReedConjecture`, `SimpleGraph.reedConjecture_iff_forall_fintype`,
  `SimpleGraph.reedConjecture_iff_forall_cliqueNum_le_maxDegree_le`,
  `SimpleGraph.reedConjecture_iff_forall_connected`,
  `SimpleGraph.SatisfiesVizingTriangleFreeBound`, `SimpleGraph.VizingTriangleFreeConjecture`,
  `SimpleGraph.vizingTriangleFreeConjecture_iff_forall_fintype`,
  `SimpleGraph.vizingTriangleFreeConjecture_iff_forall_maxDegree_le`,
  `SimpleGraph.vizingTriangleFreeConjecture_iff_forall_connected`.
- **Reductions & unconditional base cases**:
  `SimpleGraph.SatisfiesReedBound.satisfiesVizingTriangleFreeBound`,
  `SimpleGraph.ReedConjecture.vizingTriangleFreeConjecture`,
  `SimpleGraph.satisfiesReedBound_of_isIndepSet_induce_compl`,
  `SimpleGraph.satisfiesReedBound_bot`, `SimpleGraph.chromaticNumber_top_eq_reedBound`,
  `SimpleGraph.satisfiesReedBound_top`, `SimpleGraph.satisfiesReedBound_of_isBipartite`,
  `SimpleGraph.satisfiesReedBound_of_maxDegree_le_two`,
  `SimpleGraph.satisfiesReedBound_of_maxDegree_le_cliqueNum_add_two`,
  `SimpleGraph.satisfiesReedBound_of_maxDegree_le_four`,
  `SimpleGraph.satisfiesReedBound_of_cliqueFree_three_of_maxDegree_le_four`,
  `SimpleGraph.satisfiesVizingTriangleFreeBound_of_maxDegree_le_four`.
- **Tightness & sharpness witnesses**: `SimpleGraph.cliqueFree_cycleGraph_five_three`,
  `SimpleGraph.maxDegree_cycleGraph_five`,
  `SimpleGraph.chromaticNumber_cycleGraph_five_eq_reedBound`,
  `SimpleGraph.chromaticNumber_cycleGraph_five_eq_vizingTriangleFreeBound`,
  `SimpleGraph.degree_kneserGraph`, `SimpleGraph.isRegularOfDegree_kneserGraph`,
  `SimpleGraph.isRegularOfDegree_kneserGraph_fin_five_two`,
  `SimpleGraph.maxDegree_kneserGraph_fin_five_two`,
  `SimpleGraph.cliqueFree_kneserGraph_fin_five_two_three`,
  `SimpleGraph.chromaticNumber_kneserGraph_fin_five_two_eq_reedBound`,
  `SimpleGraph.chromaticNumber_kneserGraph_fin_five_two_eq_vizingTriangleFreeBound`,
  `SimpleGraph.not_chromaticNumber_le_vizingTriangleFreeBound_top_fin_four`,
  `SimpleGraph.chromaticNumber_top_fin_zero_lt_reedBound`.

## References

* Ross J. Kang, Matthieu Rosenfeld, *On Vizing's problem for triangle-free graphs*,
  arXiv:2309.10876 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Reed's Chromatic–Clique–Degree Bound and Vizing's Triangle-Free Bound -/

section Bounds

variable {V : Type*}

/-- **Reed's chromatic–clique–degree bound** `(ω + Δ + 2) / 2`, equal to `⌈(ω + Δ + 1) / 2⌉`
for natural numbers `ω` and `Δ`. -/
def reedBound (ω Δ : ℕ) : ℕ :=
  (ω + Δ + 2) / 2

/-- Definitional expansion of `SimpleGraph.reedBound`. -/
lemma reedBound_def (ω Δ : ℕ) : reedBound ω Δ = (ω + Δ + 2) / 2 :=
  rfl

/-- `SimpleGraph.reedBound` is symmetric in `ω` and `Δ`. -/
theorem reedBound_comm (ω Δ : ℕ) : reedBound ω Δ = reedBound Δ ω := by
  simp only [reedBound_def]; omega

/-- Evaluation of `SimpleGraph.reedBound` at `(0, 0)`. -/
@[simp, grind =]
theorem reedBound_zero_zero : reedBound 0 0 = 1 :=
  rfl

/-- `SimpleGraph.reedBound` is always at least `1`. -/
theorem one_le_reedBound (ω Δ : ℕ) : 1 ≤ reedBound ω Δ := by
  rw [reedBound_def]; omega

/-- Incrementing both `ω` and `Δ` by `1` increments `SimpleGraph.reedBound` by `1`. -/
@[simp, grind =]
theorem reedBound_add_one_add_one (ω Δ : ℕ) : reedBound (ω + 1) (Δ + 1) = reedBound ω Δ + 1 := by
  simp only [reedBound_def]; omega

/-- `SimpleGraph.reedBound` is monotone in its first argument `ω`. -/
theorem reedBound_mono_left {ω₁ ω₂ Δ : ℕ} (h : ω₁ ≤ ω₂) : reedBound ω₁ Δ ≤ reedBound ω₂ Δ := by
  simp only [reedBound_def]; omega

/-- `SimpleGraph.reedBound` is monotone in its second argument `Δ`. -/
theorem reedBound_mono_right {ω Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) : reedBound ω Δ₁ ≤ reedBound ω Δ₂ := by
  simp only [reedBound_def]; omega

/-- Joint monotonicity of `SimpleGraph.reedBound` in both arguments. -/
theorem reedBound_mono {ω₁ ω₂ Δ₁ Δ₂ : ℕ} (hω : ω₁ ≤ ω₂) (hΔ : Δ₁ ≤ Δ₂) :
    reedBound ω₁ Δ₁ ≤ reedBound ω₂ Δ₂ := by
  simp only [reedBound_def]; omega

private lemma ceil_div_two_eq {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorSemiring 𝕜] {m : ℕ} (hm : 1 ≤ m) :
    ⌈(m : 𝕜) / 2⌉₊ = (m + 1) / 2 := by
  set k : ℕ := (m + 1) / 2
  have hk : 1 ≤ k := by omega
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ two_pos]
    exact_mod_cast (show m ≤ k * 2 by omega)
  · have hlt : k - 1 < ⌈(m : 𝕜) / 2⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ two_pos]
      exact_mod_cast (show (k - 1) * 2 < m by omega)
    omega

/-- Real ceiling characterization: `⌈((ω : ℝ) + Δ + 1) / 2⌉₊ = reedBound ω Δ`. -/
@[simp]
theorem ceil_clique_add_maxDegree_eq_reedBound (ω Δ : ℕ) :
    ⌈((ω : ℝ) + Δ + 1) / 2⌉₊ = reedBound ω Δ := by
  have hcast : ((ω : ℝ) + Δ + 1) = ((ω + Δ + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, ceil_div_two_eq (by omega : 1 ≤ ω + Δ + 1), reedBound_def]

/-- Rational ceiling characterization: `⌈((ω : ℚ) + Δ + 1) / 2⌉₊ = reedBound ω Δ`. -/
@[simp]
theorem ceil_clique_add_maxDegree_rat_eq_reedBound (ω Δ : ℕ) :
    ⌈((ω : ℚ) + Δ + 1) / 2⌉₊ = reedBound ω Δ := by
  have hcast : ((ω : ℚ) + Δ + 1) = ((ω + Δ + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, ceil_div_two_eq (by omega : 1 ≤ ω + Δ + 1), reedBound_def]

/-- **Vizing's triangle-free chromatic bound** `Δ / 2 + 2`, equal to `⌈(Δ + 1) / 2⌉ + 1` and
`reedBound 2 Δ`. -/
def vizingTriangleFreeBound (Δ : ℕ) : ℕ :=
  Δ / 2 + 2

/-- Definitional expansion of `SimpleGraph.vizingTriangleFreeBound`. -/
lemma vizingTriangleFreeBound_def (Δ : ℕ) : vizingTriangleFreeBound Δ = Δ / 2 + 2 :=
  rfl

/-- Evaluation of `SimpleGraph.vizingTriangleFreeBound` at `0`. -/
@[simp, grind =]
theorem vizingTriangleFreeBound_zero : vizingTriangleFreeBound 0 = 2 :=
  rfl

/-- `SimpleGraph.vizingTriangleFreeBound` is always at least `2`. -/
theorem two_le_vizingTriangleFreeBound (Δ : ℕ) : 2 ≤ vizingTriangleFreeBound Δ := by
  rw [vizingTriangleFreeBound_def]; omega

/-- Incrementing `Δ` by `2` increments `SimpleGraph.vizingTriangleFreeBound` by `1`. -/
@[simp, grind =]
theorem vizingTriangleFreeBound_add_two (Δ : ℕ) :
    vizingTriangleFreeBound (Δ + 2) = vizingTriangleFreeBound Δ + 1 := by
  simp only [vizingTriangleFreeBound_def]; omega

/-- Monotonicity of `SimpleGraph.vizingTriangleFreeBound`. -/
theorem vizingTriangleFreeBound_mono {Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) :
    vizingTriangleFreeBound Δ₁ ≤ vizingTriangleFreeBound Δ₂ := by
  simp only [vizingTriangleFreeBound_def]; omega

/-- Specializing `SimpleGraph.reedBound` at `ω = 2` gives `SimpleGraph.vizingTriangleFreeBound`. -/
@[simp, grind =]
theorem reedBound_two_left (Δ : ℕ) : reedBound 2 Δ = vizingTriangleFreeBound Δ := by
  rw [reedBound_def, vizingTriangleFreeBound_def]; omega

/-- Quotient shift form of `SimpleGraph.vizingTriangleFreeBound`: `(Δ + 2) / 2 + 1`. -/
theorem vizingTriangleFreeBound_eq_div_add_one (Δ : ℕ) :
    vizingTriangleFreeBound Δ = (Δ + 2) / 2 + 1 := by
  rw [vizingTriangleFreeBound_def]; omega

/-- Real ceiling characterization: `⌈((Δ : ℝ) + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound Δ`. -/
@[simp]
theorem ceil_half_add_one_add_one_eq_vizingTriangleFreeBound (Δ : ℕ) :
    ⌈((Δ : ℝ) + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound Δ := by
  have hcast : ((Δ : ℝ) + 1) = ((Δ + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, ceil_div_two_eq (by omega : 1 ≤ Δ + 1), vizingTriangleFreeBound_eq_div_add_one]

/-- Rational ceiling characterization: `⌈((Δ : ℚ) + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound Δ`. -/
@[simp]
theorem ceil_half_add_one_add_one_rat_eq_vizingTriangleFreeBound (Δ : ℕ) :
    ⌈((Δ : ℚ) + 1) / 2⌉₊ + 1 = vizingTriangleFreeBound Δ := by
  have hcast : ((Δ : ℚ) + 1) = ((Δ + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, ceil_div_two_eq (by omega : 1 ≤ Δ + 1), vizingTriangleFreeBound_eq_div_add_one]

private lemma cliqueNum_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.cliqueNum ≤ G.maxDegree + 1 := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [← hs.card_eq, Finset.card_empty]; omega
  · have hsub : s.erase v ⊆ G.neighborFinset v := fun w hw ↦
      (mem_neighborFinset G v w).mpr (hs.isClique hv (Finset.mem_of_mem_erase hw)
        (Finset.ne_of_mem_erase hw).symm)
    have hcard := (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G v).trans_le (G.degree_le_maxDegree v))
    rw [Finset.card_erase_of_mem hv, hs.card_eq] at hcard
    have : 1 ≤ G.cliqueNum := hs.card_eq ▸ Finset.card_pos.mpr ⟨v, hv⟩
    omega

/-- For every finite simple graph `G`, `ω(G) ≤ reedBound ω(G) Δ(G)`. -/
theorem cliqueNum_le_reedBound_cliqueNum_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.cliqueNum ≤ reedBound G.cliqueNum G.maxDegree := by
  have := G.cliqueNum_le_maxDegree_add_one
  rw [reedBound_def]; omega

/-- For every finite simple graph `G`, `reedBound ω(G) Δ(G) ≤ Δ(G) + 1`. -/
theorem reedBound_cliqueNum_maxDegree_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : reedBound G.cliqueNum G.maxDegree ≤ G.maxDegree + 1 := by
  have := G.cliqueNum_le_maxDegree_add_one
  rw [reedBound_def]; omega

end Bounds

/-! ### 2. Canonical Open Conjecture Predicates and Structural Equivalences -/

section Conjectures

universe u

private lemma maxDegree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (G.degree_le_maxDegree v.val)

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

private lemma cliqueFree_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : G.CliqueFree k ↔ H.CliqueFree k := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · refine h (s.map e.symm.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.card_eq⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.symm.map_adj_iff.mpr (hs.isClique ha' hb' fun hEq ↦ hab (congrArg e.symm hEq))
  · refine h (s.map e.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.card_eq⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.map_adj_iff.mpr (hs.isClique ha' hb' fun hEq ↦ hab (congrArg e hEq))

/-- A finite simple graph `G` **satisfies Reed's bound** if
`G.chromaticNumber ≤ (reedBound G.cliqueNum G.maxDegree : ℕ)`. -/
def SatisfiesReedBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.chromaticNumber ≤ (reedBound G.cliqueNum G.maxDegree : ℕ)

/-- Definitional expansion of `SimpleGraph.SatisfiesReedBound`. -/
lemma satisfiesReedBound_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.SatisfiesReedBound = (G.chromaticNumber ≤ (reedBound G.cliqueNum G.maxDegree : ℕ)) :=
  rfl

@[simp, grind =]
theorem satisfiesReedBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesReedBound ↔ G.chromaticNumber ≤ (reedBound G.cliqueNum G.maxDegree : ℕ) :=
  Iff.rfl

/-- `G.SatisfiesReedBound` holds iff `G` is `reedBound G.cliqueNum G.maxDegree`-colorable. -/
theorem satisfiesReedBound_iff_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesReedBound ↔ G.Colorable (reedBound G.cliqueNum G.maxDegree) :=
  chromaticNumber_le_iff_colorable

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesReedBound`. -/
theorem Iso.satisfiesReedBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.SatisfiesReedBound ↔ H.SatisfiesReedBound := by
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  have hχ : G.chromaticNumber = H.chromaticNumber := chromaticNumber_congr e
  have hω : G.cliqueNum = H.cliqueNum := cliqueNum_eq_of_iso e
  simp only [SatisfiesReedBound, hΔ, hχ, hω]

/-- **Reed's Conjecture (1998)** (open): every finite simple graph satisfies
`χ(G) ≤ ⌈(ω(G) + Δ(G) + 1) / 2⌉` (`SimpleGraph.SatisfiesReedBound`). -/
def ReedConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesReedBound

/-- Definitional expansion of `SimpleGraph.ReedConjecture`. -/
lemma reedConjecture_def :
    ReedConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesReedBound :=
  rfl

/-- `SimpleGraph.ReedConjecture` holds if and only if every finite simple graph on an arbitrary
`[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesReedBound`. -/
theorem reedConjecture_iff_forall_fintype :
    ReedConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.SatisfiesReedBound :=
  ⟨fun h V _ G _ ↦ by
      classical
      exact ((isoMapEquiv G (Fintype.equivFin V)).satisfiesReedBound_iff).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact ((isoMapEquiv G (Equiv.ulift.{u}.symm)).satisfiesReedBound_iff).mpr (h _)⟩

/-- Upper-bound parameter equivalence for `SimpleGraph.ReedConjecture`. -/
theorem reedConjecture_iff_forall_cliqueNum_le_maxDegree_le :
    ReedConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω Δ : ℕ),
        G.cliqueNum ≤ ω → G.maxDegree ≤ Δ → G.chromaticNumber ≤ (reedBound ω Δ : ℕ) := by
  rw [reedConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h V _ G _ ω Δ hω hΔ ↦ (h G).trans (by exact_mod_cast reedBound_mono hω hΔ),
    fun h V _ G _ ↦ h G G.cliqueNum G.maxDegree le_rfl le_rfl⟩

/-- A finite simple graph `G` **satisfies Vizing's triangle-free bound** if `G.CliqueFree 3`
implies `G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)`. -/
def SatisfiesVizingTriangleFreeBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 3 → G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)

/-- Definitional expansion of `SimpleGraph.SatisfiesVizingTriangleFreeBound`. -/
lemma satisfiesVizingTriangleFreeBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.SatisfiesVizingTriangleFreeBound =
      (G.CliqueFree 3 → G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)) :=
  rfl

@[simp, grind =]
theorem satisfiesVizingTriangleFreeBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.SatisfiesVizingTriangleFreeBound ↔
      (G.CliqueFree 3 → G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)) :=
  Iff.rfl

/-- `G.SatisfiesVizingTriangleFreeBound` in terms of `SimpleGraph.Colorable`. -/
theorem satisfiesVizingTriangleFreeBound_iff_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.SatisfiesVizingTriangleFreeBound ↔
      (G.CliqueFree 3 → G.Colorable (vizingTriangleFreeBound G.maxDegree)) := by
  rw [satisfiesVizingTriangleFreeBound_iff, chromaticNumber_le_iff_colorable]

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesVizingTriangleFreeBound`. -/
theorem Iso.satisfiesVizingTriangleFreeBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.SatisfiesVizingTriangleFreeBound ↔ H.SatisfiesVizingTriangleFreeBound := by
  have hcf : G.CliqueFree 3 ↔ H.CliqueFree 3 := cliqueFree_congr e
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  have hχ : G.chromaticNumber = H.chromaticNumber := chromaticNumber_congr e
  simp only [SatisfiesVizingTriangleFreeBound, hcf, hΔ, hχ]

/-- **Vizing's Triangle-Free Conjecture (1968)** (open): every finite triangle-free simple graph
satisfies `χ(G) ≤ ⌊Δ(G) / 2⌋ + 2` (`SimpleGraph.SatisfiesVizingTriangleFreeBound`). -/
def VizingTriangleFreeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.SatisfiesVizingTriangleFreeBound

/-- Definitional expansion of `SimpleGraph.VizingTriangleFreeConjecture`. -/
lemma vizingTriangleFreeConjecture_def :
    VizingTriangleFreeConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.SatisfiesVizingTriangleFreeBound :=
  rfl

/-- `SimpleGraph.VizingTriangleFreeConjecture` holds if and only if every finite simple graph on
an arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesVizingTriangleFreeBound`. -/
theorem vizingTriangleFreeConjecture_iff_forall_fintype :
    VizingTriangleFreeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.SatisfiesVizingTriangleFreeBound :=
  ⟨fun h V _ G _ ↦ by
      classical
      exact ((isoMapEquiv G (Fintype.equivFin V)).satisfiesVizingTriangleFreeBound_iff).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact ((isoMapEquiv G (Equiv.ulift.{u}.symm)).satisfiesVizingTriangleFreeBound_iff).mpr
        (h _)⟩

/-- Upper-bound degree equivalence for `SimpleGraph.VizingTriangleFreeConjecture`. -/
theorem vizingTriangleFreeConjecture_iff_forall_maxDegree_le :
    VizingTriangleFreeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
        G.CliqueFree 3 → G.maxDegree ≤ Δ → G.chromaticNumber ≤ (vizingTriangleFreeBound Δ : ℕ) := by
  rw [vizingTriangleFreeConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h V _ G _ Δ hcf hΔ ↦
      (h G hcf).trans (by exact_mod_cast vizingTriangleFreeBound_mono hΔ),
    fun h V _ G _ hcf ↦ h G G.maxDegree hcf le_rfl⟩

/-- Connected-component sufficiency for `SimpleGraph.SatisfiesReedBound`: if every connected
component of `G` satisfies Reed's bound, then `G` satisfies Reed's bound. -/
theorem satisfiesReedBound_of_forall_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj],
      (G.induce C.supp).SatisfiesReedBound) :
    G.SatisfiesReedBound := by
  classical
  rw [satisfiesReedBound_iff_colorable, colorable_iff_forall_connectedComponent]
  intro C
  change (G.induce C.supp).Colorable _
  exact ((satisfiesReedBound_iff_colorable.mp (h C)).mono
    (reedBound_mono (G.cliqueNum_induce_le C.supp) maxDegree_induce_le))

/-- Connected-component sufficiency for `SimpleGraph.SatisfiesVizingTriangleFreeBound`. -/
theorem satisfiesVizingTriangleFreeBound_of_forall_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj],
      (G.induce C.supp).SatisfiesVizingTriangleFreeBound) :
    G.SatisfiesVizingTriangleFreeBound := by
  classical
  rw [satisfiesVizingTriangleFreeBound_iff_colorable]
  intro hcf
  rw [colorable_iff_forall_connectedComponent]
  intro C
  change (G.induce C.supp).Colorable _
  have hcfC : (G.induce C.supp).CliqueFree 3 := fun s hs ↦
    hcf (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨fun a ha b hb hab ↦ by
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hs.isClique ha' hb' (fun hEq ↦ hab
          (congrArg Subtype.val hEq)), by simpa using hs.card_eq⟩
  exact (satisfiesVizingTriangleFreeBound_iff_colorable.mp (h C) hcfC).mono
    (vizingTriangleFreeBound_mono maxDegree_induce_le)

/-- `SimpleGraph.ReedConjecture` holds if and only if it holds for all finite connected simple
graphs. -/
theorem reedConjecture_iff_forall_connected :
    ReedConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → G.SatisfiesReedBound := by
  rw [reedConjecture_iff_forall_fintype.{u}]
  exact ⟨fun h V _ G _ _ ↦ h G, fun h V _ G _ ↦
    satisfiesReedBound_of_forall_connectedComponent fun C _ _ ↦
      h (G.induce C.supp) C.connected_toSimpleGraph⟩

/-- `SimpleGraph.VizingTriangleFreeConjecture` holds if and only if it holds for all finite
connected simple graphs. -/
theorem vizingTriangleFreeConjecture_iff_forall_connected :
    VizingTriangleFreeConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → G.SatisfiesVizingTriangleFreeBound := by
  rw [vizingTriangleFreeConjecture_iff_forall_fintype.{u}]
  exact ⟨fun h V _ G _ _ ↦ h G, fun h V _ G _ ↦
    satisfiesVizingTriangleFreeBound_of_forall_connectedComponent fun C _ _ ↦
      h (G.induce C.supp) C.connected_toSimpleGraph⟩

end Conjectures

/-! ### 3. Conditional Reductions and Independent-Set Peeling (under standard Lean axioms) -/

section Reductions

variable {V : Type*}

private lemma cliqueNum_le_of_cliqueFree_succ {G : SimpleGraph V} {k : ℕ}
    (hcf : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra hgt; push Not at hgt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (hs.card_eq.symm ▸ hgt)
  exact hcf t ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), htcard⟩

/-- Every finite simple graph satisfying Reed's bound satisfies Vizing's triangle-free bound. -/
theorem SatisfiesReedBound.satisfiesVizingTriangleFreeBound [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.SatisfiesReedBound) : G.SatisfiesVizingTriangleFreeBound :=
  fun hcf ↦ h.trans <| by
    have hω : G.cliqueNum ≤ 2 := cliqueNum_le_of_cliqueFree_succ hcf
    rw [← reedBound_two_left]
    exact_mod_cast reedBound_mono_left hω

/-- **Reed's conjecture implies Vizing's triangle-free conjecture.** -/
theorem ReedConjecture.vizingTriangleFreeConjecture (h : ReedConjecture) :
    VizingTriangleFreeConjecture :=
  fun n G _ ↦ (h n G).satisfiesVizingTriangleFreeBound

/-- **Independent-set clique-and-degree peeling lemma**: if `I` is an independent set of `G` whose
deletion drops both `cliqueNum` and `maxDegree` by at least `1` and `G.induce Iᶜ` satisfies Reed's
bound, then `G` satisfies Reed's bound. -/
theorem satisfiesReedBound_of_isIndepSet_induce_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Set V} [Fintype (Iᶜ : Set V)]
    [DecidableRel (G.induce (Iᶜ : Set V)).Adj] (hI : G.IsIndepSet I)
    (hReed : (G.induce (Iᶜ : Set V)).SatisfiesReedBound)
    (hω : (G.induce (Iᶜ : Set V)).cliqueNum + 1 ≤ G.cliqueNum)
    (hΔ : (G.induce (Iᶜ : Set V)).maxDegree + 1 ≤ G.maxDegree) :
    G.SatisfiesReedBound := by
  obtain ⟨c'⟩ := satisfiesReedBound_iff_colorable.mp hReed
  set k := reedBound (G.induce (Iᶜ : Set V)).cliqueNum (G.induce (Iᶜ : Set V)).maxDegree
  have hcol : G.Colorable (k + 1) := by
    classical
    refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ I then Fin.last k else (c' ⟨v, hv⟩).castSucc) ?_⟩
    intro a b hab
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exact (hI ha hb (G.ne_of_adj hab) hab).elim
    · simp [ha, hb, (Fin.castSucc_lt_last _).ne']
    · simp [ha, hb, (Fin.castSucc_lt_last _).ne]
    · simp only [ha, hb, ↓reduceDIte, ne_eq, Fin.castSucc_inj]
      exact c'.valid hab
  have hbound : k + 1 ≤ reedBound G.cliqueNum G.maxDegree := by
    rw [← reedBound_add_one_add_one]
    exact reedBound_mono hω hΔ
  exact satisfiesReedBound_iff_colorable.mpr (hcol.mono hbound)

end Reductions

/-! ### 4. Unconditional Base Cases and Brooks Regimes -/

section Unconditional

variable {V : Type*}

private lemma chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.chromaticNumber_le_degeneracy_add_one.trans
    (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)

private lemma two_le_cliqueNum_of_one_le_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) : 2 ≤ G.cliqueNum := by
  classical
  have hne : Nonempty V := by_contra fun he ↦ by
    rw [not_nonempty_iff] at he
    have : G.maxDegree = 0 := by simp [maxDegree]
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, ← hv]; omega)
  have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
  have hcl : G.IsNClique 2 {v, w} := ⟨by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact (hab rfl).elim
    · rw [Finset.mem_singleton.mp hb']; exact hadj
    · rw [Finset.mem_singleton.mp ha']; exact hadj.symm
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact (hab rfl).elim,
    Finset.card_pair hadj.ne⟩
  exact hcl.card_eq ▸ hcl.isClique.card_le_cliqueNum

/-- Every finite edgeless graph `⊥ : SimpleGraph V` satisfies Reed's bound. -/
theorem satisfiesReedBound_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).SatisfiesReedBound := by
  rw [satisfiesReedBound_iff_colorable]
  exact Colorable.mono (one_le_reedBound _ _)
    ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) fun h ↦ False.elim h⟩

/-- Every nonempty finite complete graph `⊤ : SimpleGraph V` attains exact equality in Reed's
bound: `χ(K_V) = reedBound ω(K_V) Δ(K_V)`. -/
theorem chromaticNumber_top_eq_reedBound [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).chromaticNumber =
      (reedBound (⊤ : SimpleGraph V).cliqueNum (⊤ : SimpleGraph V).maxDegree : ℕ) := by
  classical
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [mem_neighborFinset, eq_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hΔ : (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := hreg.maxDegree_eq
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [chromaticNumber_top, cliqueNum_top, Nat.card_eq_fintype_card, hΔ, reedBound_def]
  exact_mod_cast (show Fintype.card V =
    (Fintype.card V + (Fintype.card V - 1) + 2) / 2 by omega)

/-- Every finite complete graph `⊤ : SimpleGraph V` (empty or nonempty) satisfies Reed's bound. -/
theorem satisfiesReedBound_top [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).SatisfiesReedBound := by
  rcases isEmpty_or_nonempty V with hE | _
  · rw [satisfiesReedBound_iff, chromaticNumber_eq_zero_iff.mpr hE]; exact zero_le
  · exact chromaticNumber_top_eq_reedBound.le

/-- Every finite bipartite simple graph satisfies Reed's bound. -/
theorem satisfiesReedBound_of_isBipartite [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) : G.SatisfiesReedBound := by
  by_cases hΔ : 1 ≤ G.maxDegree
  · have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_one_le_maxDegree hΔ
    exact satisfiesReedBound_iff_colorable.mpr
      (hbip.mono (by rw [reedBound_def]; omega))
  · exact (chromaticNumber_le_maxDegree_add_one G).trans
      (by have := one_le_reedBound G.cliqueNum G.maxDegree; exact_mod_cast (by omega))

/-- Every finite simple graph with `G.maxDegree ≤ 2` satisfies Reed's bound. -/
theorem satisfiesReedBound_of_maxDegree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : G.SatisfiesReedBound := by
  by_cases h1 : 1 ≤ G.maxDegree
  · have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_one_le_maxDegree h1
    exact (chromaticNumber_le_maxDegree_add_one G).trans
      (by rw [reedBound_def]; exact_mod_cast (show G.maxDegree + 1 ≤
        (G.cliqueNum + G.maxDegree + 2) / 2 by omega))
  · exact (chromaticNumber_le_maxDegree_add_one G).trans
      (by have := one_le_reedBound G.cliqueNum G.maxDegree; exact_mod_cast (by omega))

/-- **Brooks high-clique regime**: every finite simple graph with `G.maxDegree ≤ G.cliqueNum + 2`
satisfies Reed's bound unconditionally. -/
theorem satisfiesReedBound_of_maxDegree_le_cliqueNum_add_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔω : G.maxDegree ≤ G.cliqueNum + 2) : G.SatisfiesReedBound := by
  by_cases h3 : 3 ≤ G.maxDegree
  · by_cases hcf : G.CliqueFree (G.maxDegree + 1)
    · exact satisfiesReedBound_iff_colorable.mpr <|
        (colorable_of_maxDegree_le_of_cliqueFree h3 le_rfl hcf).mono
          (by rw [reedBound_def]; omega)
    · rw [CliqueFree] at hcf; push Not at hcf
      obtain ⟨s, hs⟩ := hcf
      have hω : G.maxDegree + 1 ≤ G.cliqueNum := hs.card_eq ▸ hs.isClique.card_le_cliqueNum
      exact (chromaticNumber_le_maxDegree_add_one G).trans
        (by rw [reedBound_def]; exact_mod_cast (show G.maxDegree + 1 ≤
          (G.cliqueNum + G.maxDegree + 2) / 2 by omega))
  · exact satisfiesReedBound_of_maxDegree_le_two (by omega)

/-- Every finite simple graph with `G.maxDegree ≤ 4` satisfies Reed's bound unconditionally. -/
theorem satisfiesReedBound_of_maxDegree_le_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 4) : G.SatisfiesReedBound := by
  by_cases h1 : 1 ≤ G.maxDegree
  · have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_one_le_maxDegree h1
    exact satisfiesReedBound_of_maxDegree_le_cliqueNum_add_two (by omega)
  · exact satisfiesReedBound_of_maxDegree_le_two (by omega)

/-- **Brooks base case for Reed's conjecture on triangle-free graphs (`Δ ≤ 4`)**: every finite
triangle-free simple graph with `G.maxDegree ≤ 4` satisfies Reed's bound. -/
theorem satisfiesReedBound_of_cliqueFree_three_of_maxDegree_le_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hΔ : G.maxDegree ≤ 4) :
    G.SatisfiesReedBound := by
  by_cases h3 : 3 ≤ G.maxDegree
  · have hω : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_one_le_maxDegree (by omega)
    exact satisfiesReedBound_iff_colorable.mpr <|
      (colorable_of_maxDegree_le_of_cliqueFree h3 le_rfl (hcf.mono (by omega))).mono
        (by rw [reedBound_def]; omega)
  · exact satisfiesReedBound_of_maxDegree_le_two (by omega)

/-- **Brooks base case for Vizing's triangle-free conjecture (`Δ ≤ 4`)**: every finite simple
graph with `G.maxDegree ≤ 4` satisfies Vizing's triangle-free bound. -/
theorem satisfiesVizingTriangleFreeBound_of_maxDegree_le_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 4) : G.SatisfiesVizingTriangleFreeBound :=
  fun hcf ↦ (satisfiesReedBound_of_cliqueFree_three_of_maxDegree_le_four hcf hΔ
    ).satisfiesVizingTriangleFreeBound hcf

end Unconditional

/-! ### 5. Tightness and Hypothesis-Sharpness Witnesses -/

section Witnesses

variable {V : Type*}

/-- The `5`-cycle `cycleGraph 5` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_cycleGraph_five_three : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (by rw [hs.card_eq]; decide : 2 < #s)
  have hex : ∃ a b c : Fin 5, (cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧
      (cycleGraph 5).Adj c a :=
          ⟨a, b, c, hs.isClique ha hb hab, hs.isClique hb hc hbc, hs.isClique hc ha hac.symm⟩
  revert hex; decide

/-- The `5`-cycle `cycleGraph 5` has maximum degree `2`. -/
theorem maxDegree_cycleGraph_five : (cycleGraph 5).maxDegree = 2 :=
  (show (cycleGraph 5).IsRegularOfDegree 2 from
    fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)).maxDegree_eq

private lemma cliqueNum_cycleGraph_five_eq_two : (cycleGraph 5).cliqueNum = 2 :=
  le_antisymm (cliqueNum_le_of_cliqueFree_succ cliqueFree_cycleGraph_five_three)
    (two_le_cliqueNum_of_one_le_maxDegree (by rw [maxDegree_cycleGraph_five]; decide))

private lemma chromaticNumber_cycleGraph_five_eq_three :
    (cycleGraph 5).chromaticNumber = 3 := by
  have hle : (cycleGraph 5).chromaticNumber ≤ (3 : ℕ) := by
    simpa [maxDegree_cycleGraph_five] using chromaticNumber_le_maxDegree_add_one (cycleGraph 5)
  have hgt : ¬ (cycleGraph 5).chromaticNumber ≤ (2 : ℕ) := fun h ↦
    not_colorable_cycleGraph_five_two (chromaticNumber_le_iff_colorable.mp h)
  have hc_eq : (cycleGraph 5).chromaticNumber = (cycleGraph 5).chromaticNumber.toNat :=
    (ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr
      ⟨5, (cycleGraph 5).colorable_of_fintype⟩)).symm
  rw [hc_eq] at hle hgt ⊢
  have hle' : (cycleGraph 5).chromaticNumber.toNat ≤ 3 := by exact_mod_cast hle
  have hgt' : ¬ (cycleGraph 5).chromaticNumber.toNat ≤ 2 := by exact_mod_cast hgt
  exact_mod_cast (show (cycleGraph 5).chromaticNumber.toNat = 3 by omega)

/-- Tightness of Reed's bound on `cycleGraph 5`: `χ(C_5) = reedBound ω(C_5) Δ(C_5) = 3`. -/
theorem chromaticNumber_cycleGraph_five_eq_reedBound :
    (cycleGraph 5).chromaticNumber =
      (reedBound (cycleGraph 5).cliqueNum (cycleGraph 5).maxDegree : ℕ) := by
  rw [chromaticNumber_cycleGraph_five_eq_three, cliqueNum_cycleGraph_five_eq_two,
    maxDegree_cycleGraph_five]
  rfl

/-- Tightness of Vizing's triangle-free bound on `cycleGraph 5`:
`χ(C_5) = vizingTriangleFreeBound Δ(C_5) = 3`. -/
theorem chromaticNumber_cycleGraph_five_eq_vizingTriangleFreeBound :
    (cycleGraph 5).chromaticNumber =
      (vizingTriangleFreeBound (cycleGraph 5).maxDegree : ℕ) := by
  rw [chromaticNumber_cycleGraph_five_eq_three, maxDegree_cycleGraph_five]
  rfl

/-- For every finite vertex type `V` and `1 ≤ r`, every vertex of `kneserGraph V r` has degree
`(Fintype.card V - r).choose r`. -/
theorem degree_kneserGraph [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Finset V // s.card = r}) :
    (kneserGraph V r).degree s = (Fintype.card V - r).choose r := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : ((kneserGraph V r).neighborFinset s).card =
      ((Finset.univ \ s.val).powersetCard r).card := by
    refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
    · have hadj := (mem_neighborFinset (kneserGraph V r) s t).mp ht
      have hdisj := (kneserGraph_adj_iff_disjoint hr s t).mp hadj
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj.symm⟩, t.property⟩
    · obtain ⟨husub, hucard⟩ := Finset.mem_powersetCard.mp hu
      refine ⟨⟨u, hucard⟩, (mem_neighborFinset (kneserGraph V r) s ⟨u, hucard⟩).mpr
        ((kneserGraph_adj_iff_disjoint hr s ⟨u, hucard⟩).mpr
          (Finset.subset_sdiff.mp husub).2.symm), rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, s.property]

/-- For `1 ≤ r`, `kneserGraph V r` is `(Fintype.card V - r).choose r`-regular. -/
theorem isRegularOfDegree_kneserGraph [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) :
    (kneserGraph V r).IsRegularOfDegree ((Fintype.card V - r).choose r) :=
  degree_kneserGraph hr

/-- The Petersen graph `kneserGraph (Fin 5) 2` is `3`-regular. -/
theorem isRegularOfDegree_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).IsRegularOfDegree 3 := by
  simpa using isRegularOfDegree_kneserGraph (V := Fin 5) (by omega : 1 ≤ 2)

/-- The Petersen graph `kneserGraph (Fin 5) 2` has maximum degree `3`. -/
theorem maxDegree_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).maxDegree = 3 := by
  have : Nonempty {s : Finset (Fin 5) // s.card = 2} :=
    Fintype.card_pos_iff.mp (by rw [card_finset_card_eq]; decide)
  exact isRegularOfDegree_kneserGraph_fin_five_two.maxDegree_eq

/-- The Petersen graph `kneserGraph (Fin 5) 2` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_kneserGraph_fin_five_two_three :
    (kneserGraph (Fin 5) 2).CliqueFree 3 := fun s hs ↦ by
  have hle := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq, cliqueNum_kneserGraph_fin_five_two] at hle
  omega

private lemma chromaticNumber_kneserGraph_fin_five_two_eq_three :
    (kneserGraph (Fin 5) 2).chromaticNumber = 3 := by
  have hle : (kneserGraph (Fin 5) 2).chromaticNumber ≤ (3 : ℕ) := by
    have hreed := satisfiesReedBound_of_cliqueFree_three_of_maxDegree_le_four
      cliqueFree_kneserGraph_fin_five_two_three
      (by rw [maxDegree_kneserGraph_fin_five_two]; decide)
    rw [satisfiesReedBound_iff, cliqueNum_kneserGraph_fin_five_two,
      maxDegree_kneserGraph_fin_five_two] at hreed
    exact hreed
  have hgt : ¬ (kneserGraph (Fin 5) 2).chromaticNumber ≤ (2 : ℕ) := fun h ↦ by
    obtain ⟨S, hS⟩ := exists_isNIndepSet_of_colorable (chromaticNumber_le_iff_colorable.mp h)
      (n := 5) (by rw [card_finset_card_eq]; decide)
    have hind := hS.isIndepSet.card_le_indepNum
    rw [hS.card_eq, indepNum_kneserGraph_fin_five_two] at hind
    omega
  have hc_eq : (kneserGraph (Fin 5) 2).chromaticNumber =
      (kneserGraph (Fin 5) 2).chromaticNumber.toNat :=
    (ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, (kneserGraph (Fin 5) 2).colorable_of_fintype⟩)).symm
  rw [hc_eq] at hle hgt ⊢
  have hle' : (kneserGraph (Fin 5) 2).chromaticNumber.toNat ≤ 3 := by exact_mod_cast hle
  have hgt' : ¬ (kneserGraph (Fin 5) 2).chromaticNumber.toNat ≤ 2 := by exact_mod_cast hgt
  exact_mod_cast (show (kneserGraph (Fin 5) 2).chromaticNumber.toNat = 3 by omega)

/-- Tightness of Reed's bound on the Petersen graph `kneserGraph (Fin 5) 2`:
`χ(K(5, 2)) = reedBound ω(K(5, 2)) Δ(K(5, 2)) = 3`. -/
theorem chromaticNumber_kneserGraph_fin_five_two_eq_reedBound :
    (kneserGraph (Fin 5) 2).chromaticNumber =
      (reedBound (kneserGraph (Fin 5) 2).cliqueNum (kneserGraph (Fin 5) 2).maxDegree : ℕ) := by
  rw [chromaticNumber_kneserGraph_fin_five_two_eq_three, cliqueNum_kneserGraph_fin_five_two,
    maxDegree_kneserGraph_fin_five_two]
  rfl

/-- Tightness of Vizing's triangle-free bound on the Petersen graph `kneserGraph (Fin 5) 2`:
`χ(K(5, 2)) = vizingTriangleFreeBound Δ(K(5, 2)) = 3`. -/
theorem chromaticNumber_kneserGraph_fin_five_two_eq_vizingTriangleFreeBound :
    (kneserGraph (Fin 5) 2).chromaticNumber =
      (vizingTriangleFreeBound (kneserGraph (Fin 5) 2).maxDegree : ℕ) := by
  rw [chromaticNumber_kneserGraph_fin_five_two_eq_three, maxDegree_kneserGraph_fin_five_two]
  rfl

/-- Sharpness of `CliqueFree 3` for `SimpleGraph.vizingTriangleFreeBound`: the complete graph
`⊤ : SimpleGraph (Fin 4)` has `maxDegree = 3` and `vizingTriangleFreeBound 3 = 3`, while
`chromaticNumber = 4 > 3`. -/
theorem not_chromaticNumber_le_vizingTriangleFreeBound_top_fin_four :
    ¬ ((⊤ : SimpleGraph (Fin 4)).chromaticNumber ≤
      (vizingTriangleFreeBound (⊤ : SimpleGraph (Fin 4)).maxDegree : ℕ)) := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; revert v; decide
  rw [hreg.maxDegree_eq, chromaticNumber_top, Fintype.card_fin]
  intro h
  have : 4 ≤ vizingTriangleFreeBound 3 := by exact_mod_cast h
  rw [vizingTriangleFreeBound_def] at this; omega

/-- Sharpness of `[Nonempty V]` in `SimpleGraph.chromaticNumber_top_eq_reedBound`: on `Fin 0`,
`χ(K_0) = 0 < 1 = reedBound ω(K_0) Δ(K_0)`. -/
theorem chromaticNumber_top_fin_zero_lt_reedBound :
    (⊤ : SimpleGraph (Fin 0)).chromaticNumber <
      (reedBound (⊤ : SimpleGraph (Fin 0)).cliqueNum (⊤ : SimpleGraph (Fin 0)).maxDegree : ℕ) := by
  rw [chromaticNumber_eq_zero_iff.mpr (inferInstance : IsEmpty (Fin 0))]
  exact_mod_cast one_le_reedBound _ _

end Witnesses

end SimpleGraph
