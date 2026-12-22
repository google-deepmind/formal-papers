module

public import PaperLib.Combinatorics.SimpleGraph.BrooksStability.Defs
public import PaperLib.Meta.Megatheorem

/-!
# The Molloy–Reed Brooks Stability Theorem and Critical-Subgraph Corollaries

Declares the canonical `megatheorem` for Theorem 1 of Molloy and Reed (*J. Combin. Theory Ser. B*
**109** (2014), 134–195), characterizing `c`-colorability of finite simple graphs of large maximum
degree `Δ` when `c ≥ Δ + 1 - k_Δ` (`k_Δ = brooksThresholdK Δ`) via `c`-colorability of induced
subgraphs on at most `Δ + 1` vertices, together with its universe-polymorphic `[Fintype V]` and
`(c + 1)`-vertex-critical subgraph `@[megatheorem_corollary]` consequences.

Foundations under standard Lean axioms, the unconditional `c ≥ Δ ≥ 3` Brooks base case, and Reed's
infinite family of `(c + 1)`-vertex-critical sharpness counterexamples at `c = Δ - k_Δ` live in
`PaperLib.Combinatorics.SimpleGraph.BrooksStability.Defs`.

## Main declarations

- `PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin`
  (`megatheorem`)
- `PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK`
  (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_molloy_reed_threshold` (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_induce_isVertexCritical_card_le` (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_subgraph_isVertexCritical_card_le` (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_forall_isVertexCritical_card_le` (`@[megatheorem_corollary]`)
- `PaperLib.SimpleGraph.exists_forall_subgraph_isVertexCritical_card_le`
  (`@[megatheorem_corollary]`)

## References

* Stijn Cambie, John Haslegrave, Ross J. Kang, *When removing an independent set is optimal for
  reducing the chromatic number*, arXiv:2203.13833 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical Molloy–Reed Megatheorem (`Fin n`) -/

/-- **Molloy–Reed Brooks Stability Theorem** (Molloy & Reed, *J. Combin. Theory Ser. B* 109
(2014), 134–195, Theorem 1): for all sufficiently large `Δ`, a finite simple graph `G` of
maximum degree at most `Δ` is `c`-colorable (for `c ≥ Δ + 1 - k_Δ`) if and only if every induced
subgraph of `G` on at most `Δ + 1` vertices is `c`-colorable. -/
megatheorem exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        (G.Colorable c ↔
          ∀ S : Finset (Fin n), #S ≤ Δ + 1 → (G.induce (S : Set (Fin n))).Colorable c)

/-! ### 2. Polymorphic and Critical-Subgraph Corollaries -/

section Corollaries

universe u

private lemma maxDegree_comap_equiv_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    [DecidableRel (G.comap e.symm).Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) :
    (G.comap e.symm).maxDegree ≤ Δ := by
  refine maxDegree_le_of_forall_degree_le _ Δ fun w ↦ ?_
  have hle : (G.comap e.symm).degree w ≤ G.degree (e.symm w) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn e.symm
      (fun z hz ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.comap e.symm) w z).mp hz)))
      (fun _ _ _ _ h ↦ e.symm.injective h)
  exact hle.trans ((G.degree_le_maxDegree (e.symm w)).trans hdeg)

private lemma coe_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : G.Subgraph) [Fintype H.verts] [DecidableRel H.coe.Adj] :
    H.coe.maxDegree ≤ G.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ G.maxDegree fun v ↦ ?_
  have hle : H.coe.degree v ≤ G.degree v.val := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr
          (H.coe_adj_sub v w ((mem_neighborFinset H.coe v w).mp hw))))
      (fun _ _ _ _ h ↦ Subtype.ext h)
  exact hle.trans (G.degree_le_maxDegree v.val)

/-- **Polymorphic Molloy–Reed Brooks Stability Theorem**: there exists `Δ₀ : ℕ` such that for all
`Δ ≥ Δ₀`, every finite simple graph `G` on `V : Type u` with `G.maxDegree ≤ Δ`, and every color
count `c` satisfying `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, `G` is `c`-colorable if and only if
every induced subgraph of `G` on at most `Δ + 1` vertices is `c`-colorable. -/
@[megatheorem_corollary]
theorem exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        (G.Colorable c ↔
          ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c) := by
  obtain ⟨Δ₀, hMR⟩ := exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin
  refine ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ ?_⟩
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp [G'] }
  have hdeg' : G'.maxDegree ≤ Δ := maxDegree_comap_equiv_le G e hdeg
  exact (colorable_congr φ).trans
    ((hMR hΔ G' hdeg' hc).trans φ.forall_induce_card_le_colorable_iff.symm)

/-- **Combined uniform Molloy–Reed threshold**: there exists a single threshold `Δ₀ : ℕ` such that
for all `Δ ≥ Δ₀`, all finite vertex types `V : Type u`, all `G : SimpleGraph V` with
`G.maxDegree ≤ Δ`, and all `c : ℕ` with `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`:
1. `G` is `c`-colorable iff every induced subgraph on at most `Δ + 1` vertices is `c`-colorable;
2. if `¬ G.Colorable c`, `G` has an induced `(c + 1)`-vertex-critical subgraph on `≤ Δ + 1`
   vertices;
3. if `¬ G.Colorable c`, `G` has a `(c + 1)`-vertex-critical subgraph `H` with
   `Nat.card H.verts ≤ Δ + 1`;
4. if `G` is `(c + 1)`-vertex-critical, then `Fintype.card V ≤ Δ + 1`;
5. every `(c + 1)`-vertex-critical induced subgraph `G.induce S` satisfies `#S ≤ Δ + 1`, and every
   `(c + 1)`-vertex-critical subgraph `H : G.Subgraph` satisfies `Nat.card H.verts ≤ Δ + 1`. -/
@[megatheorem_corollary]
theorem exists_molloy_reed_threshold :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        (G.Colorable c ↔
            ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c) ∧
          (¬ G.Colorable c →
            ∃ S : Finset V, #S ≤ Δ + 1 ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1)) ∧
          (¬ G.Colorable c →
            ∃ H : G.Subgraph, Nat.card H.verts ≤ Δ + 1 ∧ H.coe.IsVertexCritical (c + 1)) ∧
          (G.IsVertexCritical (c + 1) → Fintype.card V ≤ Δ + 1) ∧
          (∀ S : Finset V, (G.induce (S : Set V)).IsVertexCritical (c + 1) → #S ≤ Δ + 1) ∧
          (∀ H : G.Subgraph, H.coe.IsVertexCritical (c + 1) → Nat.card H.verts ≤ Δ + 1) := by
  obtain ⟨Δ₀, hMR⟩ := exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK.{u}
  refine ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ ?_⟩
  have hequiv := hMR hΔ G hdeg hc
  have hind : ¬ G.Colorable c →
      ∃ S : Finset V, #S ≤ Δ + 1 ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1) := by
    intro hnc
    have hnot_all : ¬ ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c :=
      fun hall ↦ hnc (hequiv.mpr hall)
    push Not at hnot_all
    obtain ⟨S₀, hS₀, hnc₀⟩ := hnot_all
    obtain ⟨S, _, hSle, hcrit⟩ := exists_subset_card_le_isVertexCritical_of_not_colorable hS₀ hnc₀
    exact ⟨S, hSle, hcrit⟩
  have hsub : ¬ G.Colorable c →
      ∃ H : G.Subgraph, Nat.card H.verts ≤ Δ + 1 ∧ H.coe.IsVertexCritical (c + 1) := by
    intro hnc
    obtain ⟨S, hSle, hcrit⟩ := hind hnc
    exact exists_induce_card_le_isVertexCritical_iff_exists_subgraph.mp ⟨S, hSle, hcrit⟩
  have hcard : G.IsVertexCritical (c + 1) → Fintype.card V ≤ Δ + 1 :=
    fun hcrit ↦ hcrit.card_le_of_colorable_iff_forall_induce_card_le hequiv
  have hall_sub : ∀ H : G.Subgraph, H.coe.IsVertexCritical (c + 1) → Nat.card H.verts ≤ Δ + 1 := by
    intro H hHcrit
    classical
    have hHdeg : H.coe.maxDegree ≤ Δ := (coe_maxDegree_le H).trans hdeg
    have hHcard : Fintype.card H.verts ≤ Δ + 1 :=
      hHcrit.card_le_of_colorable_iff_forall_induce_card_le (hMR hΔ H.coe hHdeg hc)
    simpa [Nat.card_eq_fintype_card] using hHcard
  have hall_ind : ∀ S : Finset V, (G.induce (S : Set V)).IsVertexCritical (c + 1) → #S ≤ Δ + 1 := by
    intro S hScrit
    have h := hall_sub ((⊤ : G.Subgraph).induce (S : Set V))
      (G.induce_eq_coe_induce_top (S : Set V) ▸ hScrit)
    simpa [Subgraph.induce_verts] using h
  exact ⟨hequiv, hind, hsub, hcard, hall_ind, hall_sub⟩

/-- For sufficiently large `Δ`, any non-`c`-colorable finite simple graph `G` with
`G.maxDegree ≤ Δ` and `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` contains an induced
`(c + 1)`-vertex-critical subgraph on at most `Δ + 1` vertices. -/
@[megatheorem_corollary]
theorem exists_induce_isVertexCritical_card_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c → ¬ G.Colorable c →
        ∃ S : Finset V, #S ≤ Δ + 1 ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1) := by
  obtain ⟨Δ₀, h⟩ := exists_molloy_reed_threshold.{u}
  exact ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ (h hΔ G hdeg hc).2.1⟩

/-- For sufficiently large `Δ`, any non-`c`-colorable finite simple graph `G` with
`G.maxDegree ≤ Δ` and `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` contains a `(c + 1)`-vertex-critical
subgraph `H : G.Subgraph` satisfying `Nat.card H.verts ≤ Δ + 1`. -/
@[megatheorem_corollary]
theorem exists_subgraph_isVertexCritical_card_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c → ¬ G.Colorable c →
        ∃ H : G.Subgraph, Nat.card H.verts ≤ Δ + 1 ∧ H.coe.IsVertexCritical (c + 1) := by
  obtain ⟨Δ₀, h⟩ := exists_molloy_reed_threshold.{u}
  exact ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ (h hΔ G hdeg hc).2.2.1⟩

/-- For sufficiently large `Δ`, every finite `(c + 1)`-vertex-critical graph `G` on `V : Type u`
with `G.maxDegree ≤ Δ` and `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` has at most `Δ + 1` vertices. -/
@[megatheorem_corollary]
theorem exists_forall_isVertexCritical_card_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.IsVertexCritical (c + 1) → Fintype.card V ≤ Δ + 1 := by
  obtain ⟨Δ₀, h⟩ := exists_molloy_reed_threshold.{u}
  exact ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ (h hΔ G hdeg hc).2.2.2.1⟩

/-- For sufficiently large `Δ`, in any finite simple graph `G` with `G.maxDegree ≤ Δ` and
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, every `(c + 1)`-vertex-critical subgraph `H : G.Subgraph`
satisfies `Nat.card H.verts ≤ Δ + 1`. -/
@[megatheorem_corollary]
theorem exists_forall_subgraph_isVertexCritical_card_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ H : G.Subgraph, H.coe.IsVertexCritical (c + 1) → Nat.card H.verts ≤ Δ + 1 := by
  obtain ⟨Δ₀, h⟩ := exists_molloy_reed_threshold.{u}
  exact ⟨Δ₀, fun {Δ} hΔ {V} _ G _ {c} hdeg hc ↦ (h hΔ G hdeg hc).2.2.2.2.2⟩

end Corollaries

end PaperLib.SimpleGraph
