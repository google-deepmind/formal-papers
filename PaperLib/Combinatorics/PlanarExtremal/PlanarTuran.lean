module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference

/-!
# Planar Turán Numbers

Defines the planar Turán number `SimpleGraph.planarExtremalNumber` and the planar extremality
predicate `SimpleGraph.IsPlanarExtremal` on canonical `SimpleGraph` carriers, develops their
order, congruence, monotonicity, and existence properties alongside bridges to
`SimpleGraph.extremalNumber`, Euler's planar edge bound, and `SimpleGraph.HasCycleOfLength`, and
proves the exact triangle-free planar Turán formula $\mathrm{ex}_{\mathcal{P}}(n, C_3) = 2n - 4$
for all $n \ge 4$.

## Main declarations

* `SimpleGraph.planarExtremalNumber`, `SimpleGraph.planarExtremalNumber_def`: maximum number of
  edges in an $H$-free topologically planar simple graph on `n` vertices.
* `SimpleGraph.IsPlanarExtremal`, `SimpleGraph.isPlanarExtremal_def`,
  `SimpleGraph.isPlanarExtremal_iff`: edge-maximality predicate among $H$-free topologically
  planar simple graphs on a fixed vertex type, together with `[Nontrivial]` positive and negative
  witnesses (`SimpleGraph.exists_nontrivial_isPlanarExtremal`,
  `SimpleGraph.exists_nontrivial_not_isPlanarExtremal`).
* `SimpleGraph.IsTopologicallyPlanar.ncard_edgeSet_le_planarExtremalNumber`,
  `SimpleGraph.card_edgeFinset_le_planarExtremalNumber`,
  `SimpleGraph.exists_isPlanarExtremal`,
  `SimpleGraph.planarExtremalNumber_le_iff`,
  `SimpleGraph.le_planarExtremalNumber_of_exists`,
  `SimpleGraph.lt_planarExtremalNumber_of_exists_real`: upper/lower bound and extremal attainment
  interface across arbitrary universes.
* `SimpleGraph.planarExtremalNumber_le_extremalNumber`,
  `SimpleGraph.planarExtremalNumber_le_three_mul_sub_six`,
  `SimpleGraph.planarExtremalNumber_congr`,
  `SimpleGraph.planarExtremalNumber_mono`: comparison with classical Turán numbers and Euler's
  $3n - 6$ bound, isomorphism invariance, and subgraph monotonicity.
* `SimpleGraph.cycleGraph_free_iff_not_hasCycleOfLength`,
  `SimpleGraph.cycleGraph_three_free_iff_cliqueFree_three`,
  `SimpleGraph.planarExtremalNumber_cycleGraph_three`: cycle-freeness bridges and the exact
  formula `planarExtremalNumber n (cycleGraph 3) = 2 * n - 4` for `4 ≤ n`.

## References

* Daniel W. Cranston, Bernard Lidický, Xiaonan Liu, Abhinav Shantanam, *Planar Tur\'{a}n Numbers
  of Cycles: A Counterexample*, arXiv:2110.02043 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section PlanarExtremalNumber

variable {V W W₁ W₂ : Type*}

/-- The *planar Turán number* $\mathrm{ex}_{\mathcal{P}}(n, H)$ is the maximum number of edges in
an `H`-free topologically planar simple graph on `n` vertices (equal to `0` if no `H`-free
topologically planar graph on `n` vertices exists). -/
noncomputable def planarExtremalNumber (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ H.Free G ∧
    G.edgeSet.ncard = m}

/-- Definitional expansion of `SimpleGraph.planarExtremalNumber`. -/
theorem planarExtremalNumber_def (n : ℕ) (H : SimpleGraph W) :
    planarExtremalNumber n H =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ H.Free G ∧
        G.edgeSet.ncard = m} := rfl

/-- A simple graph `G` on `V` is *planar-extremal* for forbidding `H` if `G` is topologically
planar, `H`-free, and has at least as many edges (`edgeSet.ncard`) as every other `H`-free
topologically planar simple graph on `V`. -/
def IsPlanarExtremal (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.IsTopologicallyPlanar ∧ H.Free G ∧
    ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → H.Free G' →
      G'.edgeSet.ncard ≤ G.edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.IsPlanarExtremal`. -/
theorem isPlanarExtremal_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsPlanarExtremal H =
      (G.IsTopologicallyPlanar ∧ H.Free G ∧
        ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → H.Free G' →
          G'.edgeSet.ncard ≤ G.edgeSet.ncard) := rfl

@[simp, grind =]
theorem isPlanarExtremal_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsPlanarExtremal H ↔
      G.IsTopologicallyPlanar ∧ H.Free G ∧
        ∀ G' : SimpleGraph V, G'.IsTopologicallyPlanar → H.Free G' →
          G'.edgeSet.ncard ≤ G.edgeSet.ncard := Iff.rfl

private lemma ncard_edgeSet_eq_of_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma bddAbove_planarExtremalSet (n : ℕ) (H : SimpleGraph W) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ H.Free G ∧
      G.edgeSet.ncard = m} := by
  classical
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, _, rfl⟩
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact Finset.card_le_univ G.edgeFinset

/-- On any finite vertex type `V`, every `H`-free topologically planar simple graph `G` has at
most `planarExtremalNumber (Nat.card V) H` edges. -/
theorem IsTopologicallyPlanar.ncard_edgeSet_le_planarExtremalNumber [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hpl : G.IsTopologicallyPlanar) (hfree : H.Free G) :
    G.edgeSet.ncard ≤ planarExtremalNumber (Nat.card V) H := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  refine le_csSup (bddAbove_planarExtremalSet (Nat.card V) H) ⟨G.map e.toEmbedding, ?_, ?_, ?_⟩
  · exact iso.isTopologicallyPlanar_iff.mp hpl
  · exact (free_congr_right iso).mp hfree
  · exact (ncard_edgeSet_eq_of_iso iso).symm

/-- `Fintype` / `edgeFinset` version: if `G` is topologically planar and `H`-free, then
`G.edgeFinset.card ≤ planarExtremalNumber (Fintype.card V) H`. -/
theorem card_edgeFinset_le_planarExtremalNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hpl : G.IsTopologicallyPlanar)
    (hfree : H.Free G) :
    G.edgeFinset.card ≤ planarExtremalNumber (Fintype.card V) H := by
  rw [← Set.ncard_coe_finset, G.coe_edgeFinset, ← Nat.card_eq_fintype_card]
  exact hpl.ncard_edgeSet_le_planarExtremalNumber hfree

/-- Whenever at least one `H`-free topologically planar graph on `Fin n` exists, there is a
planar-extremal graph `G : SimpleGraph (Fin n)` attaining `planarExtremalNumber n H`. -/
theorem exists_isPlanarExtremal {n : ℕ} {H : SimpleGraph W}
    (hex : ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ H.Free G) :
    ∃ G : SimpleGraph (Fin n), G.IsPlanarExtremal H ∧
      G.edgeSet.ncard = planarExtremalNumber n H := by
  rcases hex with ⟨G₀, hpl₀, hfree₀⟩
  have hmem : planarExtremalNumber n H ∈
      {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧ H.Free G ∧
        G.edgeSet.ncard = m} :=
    Nat.sSup_mem ⟨G₀.edgeSet.ncard, G₀, hpl₀, hfree₀, rfl⟩ (bddAbove_planarExtremalSet n H)
  rcases hmem with ⟨G, hpl, hfree, hedge⟩
  refine ⟨G, ⟨hpl, hfree, fun G' hpl' hfree' ↦ ?_⟩, hedge⟩
  have hle := hpl'.ncard_edgeSet_le_planarExtremalNumber hfree'
  rw [Nat.card_fin] at hle
  rwa [hedge]

/-- Unconditional upper-bound characterization on `ℕ`: `planarExtremalNumber n H ≤ m` holds if and
only if every `H`-free topologically planar simple graph on `Fin n` has at most `m` edges. -/
theorem planarExtremalNumber_le_iff {n m : ℕ} {H : SimpleGraph W} :
    planarExtremalNumber n H ≤ m ↔
      ∀ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar → H.Free G → G.edgeSet.ncard ≤ m := by
  constructor
  · intro hle G hpl hfree
    have hcard := hpl.ncard_edgeSet_le_planarExtremalNumber hfree
    rw [Nat.card_fin] at hcard
    exact hcard.trans hle
  · intro hall
    refine csSup_le' ?_
    rintro _ ⟨G, hpl, hfree, rfl⟩
    exact hall G hpl hfree

/-- Lower-bound witness principle across arbitrary universes: if `G : SimpleGraph V` on a finite
vertex type with `Nat.card V = n` is topologically planar, `H`-free, and satisfies
`m ≤ G.edgeSet.ncard`, then `m ≤ planarExtremalNumber n H`. -/
theorem le_planarExtremalNumber_of_exists [Finite V] {n m : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} (hcard : Nat.card V = n) (hpl : G.IsTopologicallyPlanar)
    (hfree : H.Free G) (hm : m ≤ G.edgeSet.ncard) :
    m ≤ planarExtremalNumber n H := by
  subst hcard
  exact hm.trans (hpl.ncard_edgeSet_le_planarExtremalNumber hfree)

/-- Real-valued strict lower-bound witness principle: if `G : SimpleGraph V` on a finite vertex
type with `Nat.card V = n` is topologically planar, `H`-free, and satisfies
`x < (G.edgeSet.ncard : ℝ)`, then `x < (planarExtremalNumber n H : ℝ)`. -/
theorem lt_planarExtremalNumber_of_exists_real [Finite V] {n : ℕ} {x : ℝ} {G : SimpleGraph V}
    {H : SimpleGraph W} (hcard : Nat.card V = n) (hpl : G.IsTopologicallyPlanar)
    (hfree : H.Free G) (hx : x < (G.edgeSet.ncard : ℝ)) :
    x < (planarExtremalNumber n H : ℝ) := by
  have hle : G.edgeSet.ncard ≤ planarExtremalNumber n H :=
    le_planarExtremalNumber_of_exists hcard hpl hfree le_rfl
  exact hx.trans_le (by exact_mod_cast hle)

/-- The planar Turán number never exceeds the classical Turán number
`SimpleGraph.extremalNumber`. -/
theorem planarExtremalNumber_le_extremalNumber (n : ℕ) (H : SimpleGraph W) :
    planarExtremalNumber n H ≤ extremalNumber n H := by
  classical
  rw [planarExtremalNumber_le_iff]
  intro G _ hfree
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

/-- Euler's universal upper bound on planar Turán numbers: for `3 ≤ n`,
`planarExtremalNumber n H ≤ 3 * n - 6`. -/
theorem planarExtremalNumber_le_three_mul_sub_six {n : ℕ} (hn : 3 ≤ n) (H : SimpleGraph W) :
    planarExtremalNumber n H ≤ 3 * n - 6 := by
  rw [planarExtremalNumber_le_iff]
  intro G hpl _
  have hEuler := hpl.ncard_edgeSet_add_six_le (by simpa only [Nat.card_fin] using hn)
  rw [Nat.card_fin] at hEuler
  omega

/-- Graph-isomorphic forbidden graphs have equal planar Turán numbers. -/
@[congr]
theorem planarExtremalNumber_congr {n₁ n₂ : ℕ} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hn : n₁ = n₂) (e : H₁ ≃g H₂) :
    planarExtremalNumber n₁ H₁ = planarExtremalNumber n₂ H₂ := by
  subst hn
  simp only [planarExtremalNumber_def, free_congr_left e]

/-- Subgraph monotonicity of planar Turán numbers: if `H₁ ⊑ H₂`, then
`planarExtremalNumber n H₁ ≤ planarExtremalNumber n H₂`. -/
theorem planarExtremalNumber_mono {n : ℕ} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : H₁ ⊑ H₂) : planarExtremalNumber n H₁ ≤ planarExtremalNumber n H₂ := by
  rw [planarExtremalNumber_le_iff]
  intro G hpl hfree
  have hfree₂ : H₂.Free G := fun h₂ ↦ hfree (h.trans h₂)
  have hle := hpl.ncard_edgeSet_le_planarExtremalNumber hfree₂
  rwa [Nat.card_fin] at hle

end PlanarExtremalNumber

section CyclePlanarExtremal

variable {V : Type*}

/-- For `3 ≤ ℓ`, `G` is `(cycleGraph ℓ)`-free if and only if `G` contains no cycle of length `ℓ`. -/
theorem cycleGraph_free_iff_not_hasCycleOfLength {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (cycleGraph ℓ).Free G ↔ ¬ G.HasCycleOfLength ℓ := by
  rw [Free, cycleGraph_isContained_iff (by omega : 2 < ℓ), hasCycleOfLength_iff]

/-- A simple graph `G` is `(cycleGraph 3)`-free if and only if `G` is triangle-free
(`G.CliqueFree 3`). -/
theorem cycleGraph_three_free_iff_cliqueFree_three {G : SimpleGraph V} :
    (cycleGraph 3).Free G ↔ G.CliqueFree 3 := by
  rw [cycleGraph_three_eq_top, cliqueFree_iff_free_top_fin]

private lemma cliqueFree_three_completeBipartiteGraph (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 := hs.isClique (by simp) (by simp) hab
  have h2 := hs.isClique (by simp) (by simp) hac
  have h3 := hs.isClique (by simp) (by simp) hbc
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;> simp at h1 h2 h3

private lemma ncard_edgeSet_completeBipartiteGraph_fin (k m : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin m)).edgeSet.ncard = k * m := by
  have henc := encard_edgeSet_completeBipartiteGraph (W₁ := Fin k) (W₂ := Fin m)
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin] at henc
  exact_mod_cast henc

/-- **Triangle-Free Planar Turán Formula**: for all `n ≥ 4`, the planar Turán number of $C_3$ is
$\mathrm{ex}_{\mathcal{P}}(n, C_3) = 2n - 4$. -/
theorem planarExtremalNumber_cycleGraph_three {n : ℕ} (hn : 4 ≤ n) :
    planarExtremalNumber n (cycleGraph 3) = 2 * n - 4 := by
  apply le_antisymm
  · rw [planarExtremalNumber_le_iff]
    intro G hpl hfree
    have hcf : G.CliqueFree 3 := cycleGraph_three_free_iff_cliqueFree_three.mp hfree
    have hEuler := hpl.ncard_edgeSet_add_four_le_of_cliqueFree
      (by rw [Nat.card_fin]; omega) hcf
    rw [Nat.card_fin] at hEuler
    omega
  · refine le_planarExtremalNumber_of_exists
      (G := completeBipartiteGraph (Fin 2) (Fin (n - 2)))
      ?_ (isTopologicallyPlanar_completeBipartiteGraph_fin2 (n - 2))
      (cycleGraph_three_free_iff_cliqueFree_three.mpr
        (cliqueFree_three_completeBipartiteGraph (Fin 2) (Fin (n - 2))))
      ?_
    · rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · rw [ncard_edgeSet_completeBipartiteGraph_fin]
      omega

/-- Nontrivial positive witness for `SimpleGraph.IsPlanarExtremal`: $K_{2,2}$ on `Fin 2 ⊕ Fin 2`
is planar-extremal for forbidding $C_3$. -/
theorem exists_nontrivial_isPlanarExtremal :
    ∃ V : Type, Nontrivial V ∧
      ∃ G : SimpleGraph V, G.IsPlanarExtremal (cycleGraph 3) := by
  refine ⟨Fin 2 ⊕ Fin 2, ⟨Sum.inl 0, Sum.inr 0, by simp⟩,
    completeBipartiteGraph (Fin 2) (Fin 2),
    isTopologicallyPlanar_completeBipartiteGraph_fin2 2,
    cycleGraph_three_free_iff_cliqueFree_three.mpr
      (cliqueFree_three_completeBipartiteGraph (Fin 2) (Fin 2)),
    fun G' hpl' hfree' ↦ ?_⟩
  have hle := hpl'.ncard_edgeSet_le_planarExtremalNumber hfree'
  have hcard : Nat.card (Fin 2 ⊕ Fin 2) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  rw [hcard, planarExtremalNumber_cycleGraph_three (le_refl 4)] at hle
  rw [ncard_edgeSet_completeBipartiteGraph_fin]
  exact hle

/-- Nontrivial negative witness for `SimpleGraph.IsPlanarExtremal`: the complete graph $K_5$ on
`Fin 5` is not planar-extremal for forbidding $C_3$. -/
theorem exists_nontrivial_not_isPlanarExtremal :
    ∃ V : Type, Nontrivial V ∧
      ∃ G : SimpleGraph V, ¬ G.IsPlanarExtremal (cycleGraph 3) :=
  ⟨Fin 5, inferInstance, completeGraph (Fin 5),
    fun h ↦ not_isTopologicallyPlanar_completeGraph_fin5 h.1⟩

end CyclePlanarExtremal

end SimpleGraph
