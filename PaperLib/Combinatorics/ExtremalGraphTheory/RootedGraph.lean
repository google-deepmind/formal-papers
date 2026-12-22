module

public import PaperLib.Combinatorics.Ramsey.StarClique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rooted Graphs, Rooted Powers, Hub-Subdivisions, and Extremal Conjectures

Reusable extremal graph theory infrastructure for rooted simple graphs, rooted powers,
hub-subdivisions, and `1`-subdivisions on canonical Mathlib `SimpleGraph` carriers:

1. **Incident edges, rooted density, balancedness, and root-edge deletion**:
   building on `SimpleGraph.incidentEdgeFinset`, we develop subset/subgraph monotonicity,
   universal-set and isomorphism invariance, incident edge density `SimpleGraph.rootedDensityOn`,
   rooted density `SimpleGraph.rootedDensity`, balanced rooted graphs
   `SimpleGraph.IsBalancedRooted`, and root-edge deletion `SimpleGraph.deleteRootEdges`
   ($H \setminus E(H[R])$).
2. **Rooted $\ell$-th power $H^\ell$**:
   `SimpleGraph.RootedPowerVertex` and `SimpleGraph.rootedPower`, subgraph containment
   monotonicity, explicit `2`-coloring transfer `SimpleGraph.rootedPowerColoring` and
   bipartiteness preservation, connectedness preservation, star realization
   $(K_2)^{\ell} \simeq K_{1,\ell}$, and the linear star extremal bound
   $\mathrm{ex}(n, K_{1,\ell}) \le \ell n$.
3. **Hub-subdivision $H_k$ and $1$-subdivision $H'$**:
   `SimpleGraph.HubSubdivVertex` and `SimpleGraph.hubSubdivision` relative to a `2`-coloring of
   $H$, parity-aware `2`-colorings `SimpleGraph.hubSubdivisionColoring` proving bipartiteness for
   all $k \ge 1$, connectedness for nontrivial connected $H$, color-swap isomorphism and coloring
   independence on connected graphs, together with `SimpleGraph.OneSubdivVertex` and
   `SimpleGraph.oneSubdivision`.
4. **Canonical open conjectures (`PaperLib/CONJECTURES.md`)**:
   `SimpleGraph.BukhConlonRootedTreeConjecture` and
   `SimpleGraph.KangKimLiuSubdivisionConjecture` as (under standard Lean axioms) `Prop`s, paired
   with
   arbitrary
   finite-vertex-type transfer theorems.
5. **Nontrivial positive and negative witnesses**:
   $(K_2, \{0\})$ as a balanced rooted graph of density `1`, and a `4`-vertex rooted tree on
   `Fin 4` with independent roots $\{0, 1\}$ and rooted density `3 / 2` that fails balancedness
   at $\{3\}$ (`1 < 3 / 2`).

## Main declarations

- `SimpleGraph.rootedDensityOn`, `SimpleGraph.rootedDensity`, `SimpleGraph.IsBalancedRooted`,
  `SimpleGraph.deleteRootEdges`.
- `SimpleGraph.RootedPowerVertex`, `SimpleGraph.rootedPower`, `SimpleGraph.rootedPowerColoring`,
  `SimpleGraph.rootedPower_isContained_of_le`, `SimpleGraph.rootedPower_isBipartite`,
  `SimpleGraph.rootedPower_connected`, `SimpleGraph.rootedPowerCompleteGraphFinTwoIsoStar`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_one_le`.
- `SimpleGraph.HubSubdivVertex`, `SimpleGraph.hubSubdivision`,
  `SimpleGraph.hubSubdivisionColoring`, `SimpleGraph.isBipartite_hubSubdivision`,
  `SimpleGraph.connected_hubSubdivision`, `SimpleGraph.hubSubdivisionIsoOfColoringSwap`,
  `SimpleGraph.hubSubdivision_nonempty_iso_of_connected`, `SimpleGraph.OneSubdivVertex`,
  `SimpleGraph.oneSubdivision`, `SimpleGraph.isBipartite_oneSubdivision`.
- `SimpleGraph.BukhConlonRootedTreeConjecture`, `SimpleGraph.KangKimLiuSubdivisionConjecture`,
  `SimpleGraph.BukhConlonRootedTreeConjecture.extremalNumber_rootedPower_le`,
  `SimpleGraph.bukhConlonRootedTreeConjecture_iff_forall_fintype`,
  `SimpleGraph.KangKimLiuSubdivisionConjecture.extremalNumber_oneSubdivision_le`,
  `SimpleGraph.kangKimLiuSubdivisionConjecture_iff_forall_finite`.
- `SimpleGraph.isBalancedRooted_completeGraph_fin_two`,
  `SimpleGraph.unbalancedRootedWitnessGraph`,
  `SimpleGraph.not_isBalancedRooted_unbalancedRootedWitnessGraph`.

## References

* Rao Tabish, Muhammad Kamran Jamil, Muhammad Waheed, *Further Results on Topological Indices of
  Two Corona Variants of Graph Products*, arXiv:2111.11006 (2021) (source licensed under CC0
  1.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Incident Edges, Rooted Density, Balancedness, and Root-Edge Deletion -/

section RootedDensity

variable {V W : Type*}

section IncidentEdges

variable [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Subset monotonicity of `SimpleGraph.incidentEdgeFinset`. -/
lemma incidentEdgeFinset_mono {S T : Finset V} (hST : S ⊆ T) :
    H.incidentEdgeFinset S ⊆ H.incidentEdgeFinset T := fun _ he ↦ by
  obtain ⟨heH, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
  exact mem_incidentEdgeFinset.mpr ⟨heH, u, hST huS, hue⟩

/-- Cardinality monotonicity of `SimpleGraph.incidentEdgeFinset`. -/
lemma card_incidentEdgeFinset_mono {S T : Finset V} (hST : S ⊆ T) :
    #(H.incidentEdgeFinset S) ≤ #(H.incidentEdgeFinset T) :=
  Finset.card_le_card (H.incidentEdgeFinset_mono hST)

/-- Every edge of `H` is incident to `Finset.univ`. -/
@[simp]
lemma incidentEdgeFinset_univ : H.incidentEdgeFinset Finset.univ = H.edgeFinset := by
  ext e
  refine ⟨fun he ↦ (mem_incidentEdgeFinset.mp he).1, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  exact mem_incidentEdgeFinset.mpr ⟨he, u, Finset.mem_univ u, Sym2.mem_mk_left u v⟩

end IncidentEdges

section IncidentEdgesMulti

variable [Fintype V] [DecidableEq V]

/-- Subgraph monotonicity of `SimpleGraph.incidentEdgeFinset`. -/
lemma incidentEdgeFinset_mono_graph {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ ≤ H₂) (S : Finset V) :
    H₁.incidentEdgeFinset S ⊆ H₂.incidentEdgeFinset S := fun _ he ↦ by
  obtain ⟨he₁, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
  exact mem_incidentEdgeFinset.mpr ⟨edgeFinset_mono h he₁, u, huS, hue⟩

/-- Graph isomorphisms preserve the number of edges incident to a vertex subset. -/
theorem Iso.card_incidentEdgeFinset_map [Fintype W] [DecidableEq W] {H : SimpleGraph V}
    [DecidableRel H.Adj] {H' : SimpleGraph W} [DecidableRel H'.Adj] (φ : H ≃g H')
    (S : Finset V) :
    #(H'.incidentEdgeFinset (S.map φ.toEquiv.toEmbedding)) = #(H.incidentEdgeFinset S) := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.map φ) ?_ ?_ ?_
  · intro e he
    obtain ⟨heH, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
    refine mem_incidentEdgeFinset.mpr
      ⟨mem_edgeFinset.mpr (φ.map_rel_iff.mpr (mem_edgeFinset.mp heH)),
        φ u, Finset.mem_map.mpr ⟨u, huS, rfl⟩, ?_⟩
    rcases Sym2.mem_iff.mp hue with rfl | rfl <;> simp
  · intro e₁ _ e₂ _ hmap
    exact Sym2.map.injective φ.injective hmap
  · intro e' he'
    obtain ⟨heH', w, hwS, hwe'⟩ := mem_incidentEdgeFinset.mp he'
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hwS
    refine ⟨e'.map φ.symm, ?_, ?_⟩
    · induction e' using Sym2.ind with | _ a b =>
      refine mem_incidentEdgeFinset.mpr
        ⟨mem_edgeFinset.mpr (φ.symm.map_rel_iff.mpr (mem_edgeFinset.mp heH')), u, huS, ?_⟩
      rcases Sym2.mem_iff.mp hwe' with hwa | hwb
      · simp [← hwa]
      · simp [← hwb]
    · simp [Sym2.map_map]

end IncidentEdgesMulti

section DensityAndBalanced

variable [Fintype V] [DecidableEq V]

/-- The incident edge density $\rho_H(S) = |E_H(S)| / |S|$ of a finite simple graph `H` on a
vertex subset `S` (taking the value `0` when `S = ∅`). -/
noncomputable def rootedDensityOn (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : ℝ :=
  (#(H.incidentEdgeFinset S) : ℝ) / (#S : ℝ)

lemma rootedDensityOn_def (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    H.rootedDensityOn S = (#(H.incidentEdgeFinset S) : ℝ) / (#S : ℝ) := rfl

@[simp, grind =]
lemma rootedDensityOn_empty (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.rootedDensityOn ∅ = 0 := by
  simp [rootedDensityOn_def]

lemma rootedDensityOn_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    0 ≤ H.rootedDensityOn S := by
  rw [rootedDensityOn_def]
  positivity

/-- Exact cross-multiplied lower bound characterization of `rootedDensityOn` on nonempty `S`. -/
theorem le_rootedDensityOn_iff {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V}
    (hS : S.Nonempty) {x : ℝ} :
    x ≤ H.rootedDensityOn S ↔ x * (#S : ℝ) ≤ (#(H.incidentEdgeFinset S) : ℝ) := by
  have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [rootedDensityOn_def, le_div_iff₀ hpos]

/-- Exact cross-multiplied upper bound characterization of `rootedDensityOn` on nonempty `S`. -/
theorem rootedDensityOn_le_iff {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V}
    (hS : S.Nonempty) {x : ℝ} :
    H.rootedDensityOn S ≤ x ↔ (#(H.incidentEdgeFinset S) : ℝ) ≤ x * (#S : ℝ) := by
  have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [rootedDensityOn_def, div_le_iff₀ hpos]

/-- The rooted density $\rho(H, R) = \rho_H(V \setminus R)$ of a finite simple graph `H` with
respect to a root set `R`. -/
noncomputable def rootedDensity (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) : ℝ :=
  H.rootedDensityOn (Finset.univ \ R)

lemma rootedDensity_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) :
    H.rootedDensity R = H.rootedDensityOn (Finset.univ \ R) := rfl

lemma rootedDensity_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) :
    0 ≤ H.rootedDensity R :=
  H.rootedDensityOn_nonneg _

/-- Graph isomorphisms preserve `rootedDensityOn`. -/
theorem Iso.rootedDensityOn_map [Fintype W] [DecidableEq W] {H : SimpleGraph V}
    {H' : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel H'.Adj] (φ : H ≃g H')
    (S : Finset V) :
    H'.rootedDensityOn (S.map φ.toEquiv.toEmbedding) = H.rootedDensityOn S := by
  rw [rootedDensityOn_def, rootedDensityOn_def, φ.card_incidentEdgeFinset_map S, Finset.card_map]

private lemma map_sdiff_univ [Fintype W] [DecidableEq W] (e : V ≃ W) (R : Finset V) :
    (Finset.univ \ R).map e.toEmbedding = Finset.univ \ R.map e.toEmbedding := by
  ext w
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  refine ⟨?_, fun hw ↦ ⟨e.symm w, fun hR ↦ hw ⟨e.symm w, hR, e.apply_symm_apply w⟩,
    e.apply_symm_apply w⟩⟩
  rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
  exact hv (e.injective heq ▸ hv')

/-- Graph isomorphisms preserve `rootedDensity`. -/
theorem Iso.rootedDensity_map [Fintype W] [DecidableEq W] {H : SimpleGraph V}
    {H' : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel H'.Adj] (φ : H ≃g H')
    (R : Finset V) :
    H'.rootedDensity (R.map φ.toEquiv.toEmbedding) = H.rootedDensity R := by
  rw [rootedDensity_def, rootedDensity_def, ← map_sdiff_univ φ.toEquiv R, φ.rootedDensityOn_map]

/-- A finite simple graph `H` is a **balanced rooted graph** on root set `R` if both `R` and
`Finset.univ \ R` are nonempty and every nonempty non-root subset `S ⊆ Finset.univ \ R` has
incident edge density at least `H.rootedDensity R`. -/
def IsBalancedRooted (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) : Prop :=
  R.Nonempty ∧ (Finset.univ \ R).Nonempty ∧
    ∀ S : Finset V, S.Nonempty → S ⊆ Finset.univ \ R → H.rootedDensity R ≤ H.rootedDensityOn S

lemma isBalancedRooted_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) :
    H.IsBalancedRooted R ↔
      R.Nonempty ∧ (Finset.univ \ R).Nonempty ∧
        ∀ S : Finset V, S.Nonempty → S ⊆ Finset.univ \ R →
          H.rootedDensity R ≤ H.rootedDensityOn S := Iff.rfl

@[simp, grind =]
lemma isBalancedRooted_iff {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V} :
    H.IsBalancedRooted R ↔
      R.Nonempty ∧ (Finset.univ \ R).Nonempty ∧
        ∀ S : Finset V, S.Nonempty → S ⊆ Finset.univ \ R →
          H.rootedDensity R ≤ H.rootedDensityOn S := Iff.rfl

/-- Polynomial (denominator-free) characterization of `IsBalancedRooted`. -/
theorem isBalancedRooted_iff_mul_le {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V} :
    H.IsBalancedRooted R ↔
      R.Nonempty ∧ (Finset.univ \ R).Nonempty ∧
        ∀ S : Finset V, S ⊆ Finset.univ \ R →
          #(H.incidentEdgeFinset (Finset.univ \ R)) * #S ≤
            #(H.incidentEdgeFinset S) * #(Finset.univ \ R) := by
  rw [isBalancedRooted_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hU ↦ ⟨fun h S hS ↦ ?_, fun h S hSne hS ↦ ?_⟩
  · by_cases hSne : S.Nonempty
    · have hle := (le_rootedDensityOn_iff hSne).mp (h S hSne hS)
      rw [rootedDensity_def, rootedDensityOn_def,
        div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hU.card_pos)] at hle
      exact_mod_cast hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp
  · rw [le_rootedDensityOn_iff hSne, rootedDensity_def, rootedDensityOn_def,
      div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hU.card_pos)]
    exact_mod_cast h S hS

/-- Graph isomorphisms preserve `IsBalancedRooted`. -/
theorem Iso.isBalancedRooted_map_iff [Fintype W] [DecidableEq W] {H : SimpleGraph V}
    {H' : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel H'.Adj] (φ : H ≃g H')
    (R : Finset V) :
    H'.IsBalancedRooted (R.map φ.toEquiv.toEmbedding) ↔ H.IsBalancedRooted R := by
  rw [isBalancedRooted_iff, isBalancedRooted_iff, Finset.map_nonempty,
    ← map_sdiff_univ φ.toEquiv R, Finset.map_nonempty, φ.rootedDensity_map R]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h S hSne hS ↦ ?_,
    fun h S' hS'ne hS' ↦ ?_⟩
  · simpa only [φ.rootedDensityOn_map S] using
      h (S.map φ.toEquiv.toEmbedding) (Finset.map_nonempty.mpr hSne)
        (Finset.map_subset_map.mpr hS)
  · let S := S'.map φ.symm.toEquiv.toEmbedding
    have hmap : S.map φ.toEquiv.toEmbedding = S' := by
      ext w
      simp only [S, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨?_, fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩⟩
      rintro ⟨u, ⟨w', hw', rfl⟩, rfl⟩
      simpa using hw'
    have hS_sub : S ⊆ Finset.univ \ R := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
      have hw' := hS' hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw'
      simpa using hv
    rw [← hmap, φ.rootedDensityOn_map]
    exact h S (Finset.map_nonempty.mpr hS'ne) hS_sub

end DensityAndBalanced

section DeleteRootEdges

/-- The spanning subgraph $H \setminus E(H[R])$ obtained from `H` by deleting all edges having both
endpoints in `R`. -/
def deleteRootEdges (H : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ¬(u ∈ R ∧ v ∈ R)
  symm := ⟨fun _ _ ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, fun ⟨hv, hu⟩ ↦ hnot ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ H.loopless.irrefl _ hadj⟩

lemma deleteRootEdges_def (H : SimpleGraph V) (R : Finset V) :
    H.deleteRootEdges R =
      { Adj := fun u v ↦ H.Adj u v ∧ ¬(u ∈ R ∧ v ∈ R)
        symm := ⟨fun _ _ ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, fun ⟨hv, hu⟩ ↦ hnot ⟨hu, hv⟩⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ H.loopless.irrefl _ hadj⟩ } := rfl

@[simp, grind =]
lemma deleteRootEdges_adj {H : SimpleGraph V} {R : Finset V} {u v : V} :
    (H.deleteRootEdges R).Adj u v ↔ H.Adj u v ∧ ¬(u ∈ R ∧ v ∈ R) := Iff.rfl

/-- Decidability of adjacency in `H.deleteRootEdges R`. -/
instance instDecidableRelDeleteRootEdges [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset V) : DecidableRel (H.deleteRootEdges R).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj u v ∧ ¬(u ∈ R ∧ v ∈ R)))

/-- Deleting edges internal to `R` yields a spanning subgraph of `H`. -/
theorem deleteRootEdges_le (H : SimpleGraph V) (R : Finset V) : H.deleteRootEdges R ≤ H :=
  fun _ _ h ↦ h.1

/-- The root set `R` forms an independent set in `H.deleteRootEdges R`. -/
theorem deleteRootEdges_not_adj_of_mem (H : SimpleGraph V) (R : Finset V) {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) : ¬(H.deleteRootEdges R).Adj u v :=
  fun ⟨_, hnot⟩ ↦ hnot ⟨hu, hv⟩

/-- Deleting edges internal to `R` preserves bipartiteness. -/
theorem IsBipartite.deleteRootEdges {H : SimpleGraph V} (hH : H.IsBipartite) (R : Finset V) :
    (H.deleteRootEdges R).IsBipartite := by
  obtain ⟨c⟩ := hH
  exact ⟨c.comap (Hom.ofLE (H.deleteRootEdges_le R))⟩

/-- Deleting edges inside `R` leaves incident edges on any subset `S ⊆ Finset.univ \ R`
unchanged. -/
theorem incidentEdgeFinset_deleteRootEdges_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {R S : Finset V} (hS : S ⊆ Finset.univ \ R) :
    (H.deleteRootEdges R).incidentEdgeFinset S = H.incidentEdgeFinset S := by
  ext e
  refine ⟨fun he ↦ incidentEdgeFinset_mono_graph (H.deleteRootEdges_le R) S he, fun he ↦ ?_⟩
  obtain ⟨heH, u, huS, hue⟩ := mem_incidentEdgeFinset.mp he
  have huR : u ∉ R := (Finset.mem_sdiff.mp (hS huS)).2
  refine mem_incidentEdgeFinset.mpr ⟨?_, u, huS, hue⟩
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeFinset, mem_edgeSet, deleteRootEdges_adj]
  refine ⟨mem_edgeFinset.mp heH, fun ⟨haR, hbR⟩ ↦ ?_⟩
  rcases Sym2.mem_iff.mp hue with rfl | rfl <;> exact huR ‹_›

/-- Deleting edges inside `R` preserves `rootedDensityOn` for every `S ⊆ Finset.univ \ R`. -/
theorem rootedDensityOn_deleteRootEdges_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {R S : Finset V} (hS : S ⊆ Finset.univ \ R) :
    (H.deleteRootEdges R).rootedDensityOn S = H.rootedDensityOn S := by
  rw [rootedDensityOn_def, rootedDensityOn_def, H.incidentEdgeFinset_deleteRootEdges_eq hS]

/-- Deleting edges inside `R` preserves the rooted density `rootedDensity`. -/
@[simp]
theorem rootedDensity_deleteRootEdges_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset V) :
    (H.deleteRootEdges R).rootedDensity R = H.rootedDensity R :=
  H.rootedDensityOn_deleteRootEdges_eq Subset.rfl

/-- Deleting edges inside `R` preserves balancedness of `(H, R)`. -/
theorem isBalancedRooted_deleteRootEdges_iff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (R : Finset V) :
    (H.deleteRootEdges R).IsBalancedRooted R ↔ H.IsBalancedRooted R := by
  rw [isBalancedRooted_iff, isBalancedRooted_iff, H.rootedDensity_deleteRootEdges_eq R]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun S ↦
    imp_congr_right fun _ ↦ imp_congr_right fun hS ↦ ?_
  rw [H.rootedDensityOn_deleteRootEdges_eq hS]

end DeleteRootEdges

end RootedDensity

/-! ### 2. Rooted $\ell$-th Power $H^\ell$ and Star Extremal Bounds -/

/-- The vertex type `{v : V // v ∈ R} ⊕ (Fin ℓ × {v : V // v ∉ R})` of the $\ell$-th rooted power
$H^\ell$ of a graph on `V` with respect to root set `R`. -/
abbrev RootedPowerVertex {V : Type*} (R : Finset V) (ℓ : ℕ) : Type _ :=
  {v : V // v ∈ R} ⊕ (Fin ℓ × {v : V // v ∉ R})

section RootedPower

variable {V W : Type*}

/-- The $\ell$-th **rooted power** $H^\ell$ of a simple graph `H` with respect to root set `R`,
obtained by gluing $\ell$ copies of `H` along `R`. -/
def rootedPower (H : SimpleGraph V) (R : Finset V) (ℓ : ℕ) :
    SimpleGraph (RootedPowerVertex R ℓ) where
  Adj
    | .inl u, .inl v => H.Adj u.val v.val
    | .inl u, .inr (_, v) => H.Adj u.val v.val
    | .inr (_, u), .inl v => H.Adj u.val v.val
    | .inr (i, u), .inr (j, v) => i = j ∧ H.Adj u.val v.val
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact H.loopless.irrefl u.val h
    | inr iu => exact H.loopless.irrefl iu.2.val h.2⟩

lemma rootedPower_def (H : SimpleGraph V) (R : Finset V) (ℓ : ℕ) (x y : RootedPowerVertex R ℓ) :
    (H.rootedPower R ℓ).Adj x y ↔
      match x, y with
      | .inl u, .inl v => H.Adj u.val v.val
      | .inl u, .inr (_, v) => H.Adj u.val v.val
      | .inr (_, u), .inl v => H.Adj u.val v.val
      | .inr (i, u), .inr (j, v) => i = j ∧ H.Adj u.val v.val := by
  cases x <;> cases y <;> rfl

/-- Decidability of adjacency in `H.rootedPower R ℓ`. -/
instance instDecidableRelRootedPower (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V)
    (ℓ : ℕ) : DecidableRel (H.rootedPower R ℓ).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (H.Adj u.val v.val))
  | .inl u, .inr (_, v) => inferInstanceAs (Decidable (H.Adj u.val v.val))
  | .inr (_, u), .inl v => inferInstanceAs (Decidable (H.Adj u.val v.val))
  | .inr (i, u), .inr (j, v) => inferInstanceAs (Decidable (i = j ∧ H.Adj u.val v.val))

@[simp, grind =]
lemma rootedPower_adj_inl_inl {H : SimpleGraph V} {R : Finset V} {ℓ : ℕ}
    {u v : {x : V // x ∈ R}} :
    (H.rootedPower R ℓ).Adj (.inl u) (.inl v) ↔ H.Adj u.val v.val := Iff.rfl

@[simp, grind =]
lemma rootedPower_adj_inl_inr {H : SimpleGraph V} {R : Finset V} {ℓ : ℕ}
    {u : {x : V // x ∈ R}} {i : Fin ℓ} {v : {x : V // x ∉ R}} :
    (H.rootedPower R ℓ).Adj (.inl u) (.inr (i, v)) ↔ H.Adj u.val v.val := Iff.rfl

@[simp, grind =]
lemma rootedPower_adj_inr_inl {H : SimpleGraph V} {R : Finset V} {ℓ : ℕ}
    {i : Fin ℓ} {u : {x : V // x ∉ R}} {v : {x : V // x ∈ R}} :
    (H.rootedPower R ℓ).Adj (.inr (i, u)) (.inl v) ↔ H.Adj u.val v.val := Iff.rfl

@[simp, grind =]
lemma rootedPower_adj_inr_inr {H : SimpleGraph V} {R : Finset V} {ℓ : ℕ}
    {i j : Fin ℓ} {u v : {x : V // x ∉ R}} :
    (H.rootedPower R ℓ).Adj (.inr (i, u)) (.inr (j, v)) ↔ i = j ∧ H.Adj u.val v.val := Iff.rfl

/-- Subgraph monotonicity of `rootedPower` on the identical vertex type. -/
theorem rootedPower_mono {H' H : SimpleGraph V} (h : H' ≤ H) (R : Finset V) (ℓ : ℕ) :
    H'.rootedPower R ℓ ≤ H.rootedPower R ℓ := by
  intro x y hadj
  cases x <;> cases y
  · exact h hadj
  · exact h hadj
  · exact h hadj
  · exact ⟨hadj.1, h hadj.2⟩

/-- If `H' ≤ H`, then `H'.rootedPower R ℓ` is contained as a subgraph copy in
`H.rootedPower R ℓ`. -/
theorem rootedPower_isContained_of_le {H' H : SimpleGraph V} (h : H' ≤ H) (R : Finset V) (ℓ : ℕ) :
    H'.rootedPower R ℓ ⊑ H.rootedPower R ℓ :=
  IsContained.of_le (rootedPower_mono h R ℓ)

/-- Deleting edges internal to `R` yields a subgraph copy inside `H.rootedPower R ℓ`. -/
theorem rootedPower_deleteRootEdges_isContained (H : SimpleGraph V) (R : Finset V) (ℓ : ℕ) :
    (H.deleteRootEdges R).rootedPower R ℓ ⊑ H.rootedPower R ℓ :=
  rootedPower_isContained_of_le (H.deleteRootEdges_le R) R ℓ

/-- Graph isomorphisms induce isomorphisms of `rootedPower`s along mapped root sets. -/
def Iso.rootedPowerMap {H : SimpleGraph V} {H' : SimpleGraph W}
    (φ : H ≃g H') (R : Finset V) (ℓ : ℕ) :
    H.rootedPower R ℓ ≃g H'.rootedPower (R.map φ.toEquiv.toEmbedding) ℓ where
  toFun
    | .inl u => .inl ⟨φ u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
    | .inr (i, u) => .inr (i, ⟨φ u.val, fun hmem ↦ by
        obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hmem
        exact u.property (φ.injective heq ▸ hv)⟩)
  invFun
    | .inl w => .inl ⟨φ.symm w.val, by
        obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp w.property
        simpa [← heq] using hu⟩
    | .inr (i, w) => .inr (i, ⟨φ.symm w.val, fun hu ↦
        w.property (Finset.mem_map.mpr ⟨φ.symm w.val, hu, φ.apply_symm_apply w.val⟩)⟩)
  left_inv x := by
    rcases x with u | ⟨i, u⟩ <;> simp
  right_inv y := by
    rcases y with w | ⟨i, w⟩ <;> simp
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩ <;> simp [φ.map_rel_iff]

/-- Explicit proper coloring of `H.rootedPower R ℓ` inherited from any proper coloring of `H`. -/
def rootedPowerColoring {α : Type*} {H : SimpleGraph V} (c : H.Coloring α) (R : Finset V)
    (ℓ : ℕ) : (H.rootedPower R ℓ).Coloring α :=
  Coloring.mk
    (fun
      | .inl u => c u.val
      | .inr (_, u) => c u.val)
    (fun {x y} hadj ↦ by
      rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩
      · exact c.valid hadj
      · exact c.valid hadj
      · exact c.valid hadj
      · exact c.valid hadj.2)

@[simp]
lemma rootedPowerColoring_apply_inl {α : Type*} {H : SimpleGraph V} (c : H.Coloring α)
    (R : Finset V) (ℓ : ℕ) (u : {x : V // x ∈ R}) :
    rootedPowerColoring c R ℓ (.inl u) = c u.val := rfl

@[simp]
lemma rootedPowerColoring_apply_inr {α : Type*} {H : SimpleGraph V} (c : H.Coloring α)
    (R : Finset V) (ℓ : ℕ) (i : Fin ℓ) (u : {x : V // x ∉ R}) :
    rootedPowerColoring c R ℓ (.inr (i, u)) = c u.val := rfl

/-- If `H` is bipartite, then every rooted power `H.rootedPower R ℓ` is bipartite. -/
theorem rootedPower_isBipartite {H : SimpleGraph V} (hH : H.IsBipartite) (R : Finset V) (ℓ : ℕ) :
    (H.rootedPower R ℓ).IsBipartite := by
  obtain ⟨c⟩ := hH
  exact ⟨rootedPowerColoring c R ℓ⟩

/-- Canonical sheet homomorphism embedding the `i`-th copy of `H` into `H.rootedPower R ℓ`. -/
private def rootedPowerSheetHom [DecidableEq V] (H : SimpleGraph V) (R : Finset V) {ℓ : ℕ}
    (i : Fin ℓ) : H →g H.rootedPower R ℓ where
  toFun v := if hv : v ∈ R then .inl ⟨v, hv⟩ else .inr (i, ⟨v, hv⟩)
  map_rel' {u v} hadj := by
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv, hadj]

/-- If `H` is connected, `R` is nonempty, and `1 ≤ ℓ`, then `H.rootedPower R ℓ` is connected. -/
theorem rootedPower_connected {H : SimpleGraph V} (hH : H.Connected) {R : Finset V}
    (hR : R.Nonempty) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (H.rootedPower R ℓ).Connected := by
  classical
  obtain ⟨r₀, hr₀⟩ := hR
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl ⟨r₀, hr₀⟩, fun z ↦ ?_⟩
  cases z with
  | inl u =>
    let f := rootedPowerSheetHom H R ⟨0, hℓ⟩
    have hr : f r₀ = .inl ⟨r₀, hr₀⟩ := by simp [f, rootedPowerSheetHom, hr₀]
    have hu : f u.val = .inl u := by simp [f, rootedPowerSheetHom, u.property]
    rw [← hr, ← hu]
    exact (hH.preconnected r₀ u.val).map f
  | inr iu =>
    let f := rootedPowerSheetHom H R iu.1
    have hr : f r₀ = .inl ⟨r₀, hr₀⟩ := by simp [f, rootedPowerSheetHom, hr₀]
    have hu : f iu.2.val = .inr iu := by simp [f, rootedPowerSheetHom, iu.2.property]
    rw [← hr, ← hu]
    exact (hH.preconnected r₀ iu.2.val).map f

/-- For $H = K_2$ (`completeGraph (Fin 2)`) rooted at `R = {0}`, the $\ell$-th rooted power is
isomorphic to the star $K_{1, \ell}$ (`completeBipartiteGraph (Fin 1) (Fin ℓ)`). -/
def rootedPowerCompleteGraphFinTwoIsoStar (ℓ : ℕ) :
    (completeGraph (Fin 2)).rootedPower ({0} : Finset (Fin 2)) ℓ ≃g
      completeBipartiteGraph (Fin 1) (Fin ℓ) where
  toFun
    | .inl _ => .inl 0
    | .inr (i, _) => .inr i
  invFun
    | .inl _ => .inl ⟨0, Finset.mem_singleton_self 0⟩
    | .inr i => .inr (i, ⟨1, by decide⟩)
  left_inv x := by
    rcases x with ⟨u, hu⟩ | ⟨i, ⟨u, hu⟩⟩
    · have hu0 : u = 0 := Finset.mem_singleton.mp hu
      subst hu0
      rfl
    · have hu1 : u = 1 := by
        fin_cases u
        · exact False.elim (hu (Finset.mem_singleton_self 0))
        · rfl
      subst hu1
      rfl
  right_inv y := by
    rcases y with u | i
    · simp [Fin.eq_zero u]
    · rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | ⟨i, ⟨u, hu⟩⟩ <;> rcases y with ⟨v, hv⟩ | ⟨j, ⟨v, hv⟩⟩
    · have hu0 : u = 0 := Finset.mem_singleton.mp hu
      have hv0 : v = 0 := Finset.mem_singleton.mp hv
      simp [hu0, hv0]
    · have hu0 : u = 0 := Finset.mem_singleton.mp hu
      have hv1 : v ≠ 0 := fun h ↦ hv (Finset.mem_singleton.mpr h)
      simp [hu0, hv1.symm]
    · have hu1 : u ≠ 0 := fun h ↦ hu (Finset.mem_singleton.mpr h)
      have hv0 : v = 0 := Finset.mem_singleton.mp hv
      simp [hu1, hv0]
    · have hu1 : u = 1 := by
        fin_cases u
        · exact False.elim (hu (Finset.mem_singleton_self 0))
        · rfl
      have hv1 : v = 1 := by
        fin_cases v
        · exact False.elim (hv (Finset.mem_singleton_self 0))
        · rfl
      simp [hu1, hv1]

/-- Linear Turán bound for stars: for every `n ℓ : ℕ`,
`extremalNumber n (completeBipartiteGraph (Fin 1) (Fin ℓ)) ≤ ℓ * n`. -/
theorem extremalNumber_completeBipartiteGraph_one_le (n ℓ : ℕ) :
    extremalNumber n (completeBipartiteGraph (Fin 1) (Fin ℓ)) ≤ ℓ * n := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [zero_mul, Nat.le_zero, ← Fintype.card_fin n]
    rw [← Nat.le_zero, extremalNumber_le_iff]
    intro G _ hfree
    by_cases hn : n = 0
    · subst hn
      simp [Subsingleton.elim G ⊥]
    · exfalso
      apply hfree
      rw [completeBipartiteGraph_isContained_iff]
      refine ⟨{⟨0, Nat.pos_of_ne_zero hn⟩}, ∅, by simp, by simp, ?_⟩
      intro _ _ _ hb
      simp at hb
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hdeg : ∀ v : Fin n, G.degree v ≤ ℓ - 1 := by
      intro v
      by_contra! hlt
      have hcard : ℓ ≤ #(G.neighborFinset v) := by
        rw [card_neighborFinset_eq_degree]
        omega
      obtain ⟨right, hsub, hcard_right⟩ := Finset.exists_subset_card_eq hcard
      have hcomp : G.IsCompleteBetween ({v} : Finset (Fin n)) right := by
        intro a ha b hb
        rw [Finset.mem_coe, Finset.mem_singleton] at ha
        subst ha
        exact (G.mem_neighborFinset a b).mp (hsub (Finset.mem_coe.mp hb))
      apply hfree
      rw [completeBipartiteGraph_isContained_iff]
      exact ⟨{v}, right, by simp, by simpa using hcard_right, hcomp⟩
    have hsum : 2 * #G.edgeFinset ≤ n * (ℓ - 1) := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, (ℓ - 1) := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = n * (ℓ - 1) := by simp
    have hmul : n * (ℓ - 1) ≤ 2 * (ℓ * n) := by
      calc
        n * (ℓ - 1) ≤ n * ℓ := Nat.mul_le_mul_left n (Nat.sub_le ℓ 1)
        _ = ℓ * n := Nat.mul_comm n ℓ
        _ ≤ 2 * (ℓ * n) := Nat.le_mul_of_pos_left _ zero_lt_two
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hcard]
    omega

end RootedPower

/-! ### 3. Hub-Subdivision $H_k$ and $1$-Subdivision $H'$ -/

/-- The vertex type `Fin 2 ⊕ V ⊕ ({e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0} × Fin (k - 1))`
of the hub-subdivision $H_k$ of a `2`-colored simple graph `(H, c)`. -/
abbrev HubSubdivVertex {V : Type*} (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ) : Type _ :=
  Fin 2 ⊕ V ⊕ ({e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0} × Fin (k - 1))

section HubSubdivision

variable {V : Type*}

/-- The **hub-subdivision** $H_k$ of a `2`-colored simple graph `(H, c)`: for `k ≥ 1`, each
oriented edge `(u, v)` with `c u = 0` is replaced by a path of length `k` through `k - 1`
internal vertices, while hub `0` is joined to color class `0` and hub `1` is joined to color
class `1`. -/
def hubSubdivision (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ) :
    SimpleGraph (HubSubdivVertex H c k) where
  Adj
    | .inl b, .inr (.inl v) => c v = b
    | .inr (.inl v), .inl b => c v = b
    | .inr (.inl u), .inr (.inl v) => k = 1 ∧ H.Adj u v
    | .inr (.inl u), .inr (.inr (e, j)) =>
        (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)
    | .inr (.inr (e, j)), .inr (.inl u) =>
        (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)
    | .inr (.inr (e₁, j₁)), .inr (.inr (e₂, j₂)) =>
        e₁ = e₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with b₁ | (u₁ | ⟨e₁, j₁⟩) <;> rcases y with b₂ | (u₂ | ⟨e₂, j₂⟩)
    all_goals first | exact h | exact ⟨h.1, h.2.symm⟩ | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with b | (u | ⟨e, j⟩)
    · exact h
    · exact H.loopless.irrefl u h.2
    · rcases h.2 with hstep | hstep <;> omega⟩

lemma hubSubdivision_def (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ)
    (x y : HubSubdivVertex H c k) :
    (H.hubSubdivision c k).Adj x y ↔
      match x, y with
      | .inl b, .inr (.inl v) => c v = b
      | .inr (.inl v), .inl b => c v = b
      | .inr (.inl u), .inr (.inl v) => k = 1 ∧ H.Adj u v
      | .inr (.inl u), .inr (.inr (e, j)) =>
          (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)
      | .inr (.inr (e, j)), .inr (.inl u) =>
          (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)
      | .inr (.inr (e₁, j₁)), .inr (.inr (e₂, j₂)) =>
          e₁ = e₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
      | _, _ => False := by
  rcases x with b₁ | (u₁ | ⟨e₁, j₁⟩) <;> rcases y with b₂ | (u₂ | ⟨e₂, j₂⟩) <;> rfl

/-- Decidability of adjacency in `H.hubSubdivision c k`. -/
instance instDecidableRelHubSubdivision [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) (k : ℕ) :
    DecidableRel (H.hubSubdivision c k).Adj
  | .inl b, .inr (.inl v) => inferInstanceAs (Decidable (c v = b))
  | .inr (.inl v), .inl b => inferInstanceAs (Decidable (c v = b))
  | .inr (.inl u), .inr (.inl v) => inferInstanceAs (Decidable (k = 1 ∧ H.Adj u v))
  | .inr (.inl u), .inr (.inr (e, j)) =>
      inferInstanceAs (Decidable ((u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)))
  | .inr (.inr (e, j)), .inr (.inl u) =>
      inferInstanceAs (Decidable ((u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k)))
  | .inr (.inr (e₁, j₁)), .inr (.inr (e₂, j₂)) =>
      inferInstanceAs (Decidable (e₁ = e₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)

@[simp]
lemma hubSubdivision_adj_inl_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {b₁ b₂ : Fin 2} :
    ¬(H.hubSubdivision c k).Adj (.inl b₁) (.inl b₂) := id

@[simp]
lemma hubSubdivision_adj_inl_inr_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {b : Fin 2} {v : V} :
    (H.hubSubdivision c k).Adj (.inl b) (.inr (.inl v)) ↔ c v = b := Iff.rfl

@[simp]
lemma hubSubdivision_adj_inr_inl_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {v : V} {b : Fin 2} :
    (H.hubSubdivision c k).Adj (.inr (.inl v)) (.inl b) ↔ c v = b := Iff.rfl

@[simp]
lemma hubSubdivision_adj_inl_inr_inr {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {b : Fin 2} {p : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0} × Fin (k - 1)} :
    ¬(H.hubSubdivision c k).Adj (.inl b) (.inr (.inr p)) := id

@[simp]
lemma hubSubdivision_adj_inr_inr_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {p : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0} × Fin (k - 1)} {b : Fin 2} :
    ¬(H.hubSubdivision c k).Adj (.inr (.inr p)) (.inl b) := id

@[simp]
lemma hubSubdivision_adj_inr_inl_inr_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {u v : V} :
    (H.hubSubdivision c k).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ k = 1 ∧ H.Adj u v := Iff.rfl

@[simp]
lemma hubSubdivision_adj_inr_inl_inr_inr {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {u : V} {e : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}} {j : Fin (k - 1)} :
    (H.hubSubdivision c k).Adj (.inr (.inl u)) (.inr (.inr (e, j))) ↔
      (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k) := Iff.rfl

@[simp]
lemma hubSubdivision_adj_inr_inr_inr_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {e : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}} {j : Fin (k - 1)} {u : V} :
    (H.hubSubdivision c k).Adj (.inr (.inr (e, j))) (.inr (.inl u)) ↔
      (u = e.val.1 ∧ j.val = 0) ∨ (u = e.val.2 ∧ j.val + 2 = k) := Iff.rfl

@[simp]
lemma hubSubdivision_adj_inr_inr_inr_inr {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    {e₁ e₂ : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}} {j₁ j₂ : Fin (k - 1)} :
    (H.hubSubdivision c k).Adj (.inr (.inr (e₁, j₁))) (.inr (.inr (e₂, j₂))) ↔
      e₁ = e₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := Iff.rfl

private lemma fin_two_dichotomy (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin_two_eq_one_of_ne_zero {a : Fin 2} (ha : a ≠ 0) : a = 1 := by
  rcases fin_two_dichotomy a with rfl | rfl
  · exact False.elim (ha rfl)
  · rfl

private lemma fin_two_eq_zero_of_ne_one {a : Fin 2} (ha : a ≠ 1) : a = 0 := by
  rcases fin_two_dichotomy a with rfl | rfl
  · rfl
  · exact False.elim (ha rfl)

private lemma coloring_snd_eq_one {H : SimpleGraph V} (c : H.Coloring (Fin 2))
    (e : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}) : c e.val.2 = 1 := by
  have hne : c e.val.1 ≠ c e.val.2 := c.valid e.property.1
  rw [e.property.2] at hne
  exact fin_two_eq_one_of_ne_zero hne.symm

/-- Explicit proper `2`-coloring of `H.hubSubdivision c k` for every `k : ℕ`, handling both odd
`k` (where original vertices keep `c` and hubs flip `c`) and even `k` (where all original vertices
receive color `0`, both hubs receive color `1`, and internal path vertices alternate). -/
def hubSubdivisionColoring (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ) :
    (H.hubSubdivision c k).Coloring (Fin 2) :=
  Coloring.mk
    (fun
      | .inl b => if k % 2 = 1 then 1 - b else 1
      | .inr (.inl v) => if k % 2 = 1 then c v else 0
      | .inr (.inr (_, j)) => ⟨(j.val + 1) % 2, Nat.mod_lt _ zero_lt_two⟩)
    (fun {x y} hadj ↦ by
      rcases x with b₁ | (u₁ | ⟨e₁, j₁⟩) <;> rcases y with b₂ | (u₂ | ⟨e₂, j₂⟩)
      · exact False.elim hadj
      · rw [hubSubdivision_adj_inl_inr_inl] at hadj
        subst hadj
        by_cases hodd : k % 2 = 1
        · rcases fin_two_dichotomy (c u₂) with hc | hc <;> simp [hodd, hc]
        · simp [hodd]
      · exact False.elim hadj
      · rw [hubSubdivision_adj_inr_inl_inl] at hadj
        subst hadj
        by_cases hodd : k % 2 = 1
        · rcases fin_two_dichotomy (c u₁) with hc | hc <;> simp [hodd, hc]
        · simp [hodd]
      · rcases hadj with ⟨rfl, hadj⟩
        simpa using c.valid hadj
      · rcases hadj with ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩
        · have hc0 := e₂.property.2
          by_cases hodd : k % 2 = 1 <;> simp [hodd, hc0, hj0]
        · have hc1 := coloring_snd_eq_one c e₂
          by_cases hodd : k % 2 = 1
          · have hmod : (j₂.val + 1) % 2 = 0 := by omega
            simp [hodd, hc1, hmod]
          · have hmod : (j₂.val + 1) % 2 = 1 := by omega
            simp [hodd, hmod]
      · exact False.elim hadj
      · rcases hadj with ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩
        · have hc0 := e₁.property.2
          by_cases hodd : k % 2 = 1 <;> simp [hodd, hc0, hj0]
        · have hc1 := coloring_snd_eq_one c e₁
          by_cases hodd : k % 2 = 1
          · have hmod : (j₁.val + 1) % 2 = 0 := by omega
            simp [hodd, hc1, hmod]
          · have hmod : (j₁.val + 1) % 2 = 1 := by omega
            simp [hodd, hmod]
      · rcases hadj with ⟨_, hstep | hstep⟩ <;>
        · intro heq
          have hval : (j₁.val + 1) % 2 = (j₂.val + 1) % 2 := congrArg Fin.val heq
          omega)

/-- For every `k : ℕ`, the hub-subdivision `H.hubSubdivision c k` is bipartite. -/
theorem isBipartite_hubSubdivision (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ) :
    (H.hubSubdivision c k).IsBipartite :=
  ⟨H.hubSubdivisionColoring c k⟩

private lemma reachable_inr_inl_inr_inr_of_le {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {k : ℕ} (e : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}) (m : ℕ) (hm : m < k - 1) :
    (H.hubSubdivision c k).Reachable (.inr (.inl e.val.1)) (.inr (.inr (e, ⟨m, hm⟩))) := by
  induction m with
  | zero =>
    exact Adj.reachable (hubSubdivision_adj_inr_inl_inr_inr.mpr (Or.inl ⟨rfl, rfl⟩))
  | succ m ih =>
    have hm' : m < k - 1 := Nat.lt_of_succ_lt hm
    exact (ih hm').trans (Adj.reachable
      (hubSubdivision_adj_inr_inr_inr_inr.mpr ⟨rfl, Or.inl rfl⟩))

private lemma reachable_inr_inl_of_oriented_edge {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {k : ℕ} (hk : 1 ≤ k) (e : {e : V × V // H.Adj e.1 e.2 ∧ c e.1 = 0}) :
    (H.hubSubdivision c k).Reachable (.inr (.inl e.val.1)) (.inr (.inl e.val.2)) := by
  by_cases hk1 : k = 1
  · exact Adj.reachable (hubSubdivision_adj_inr_inl_inr_inl.mpr ⟨hk1, e.property.1⟩)
  · have hlast_lt : k - 2 < k - 1 := by omega
    have h1 := reachable_inr_inl_inr_inr_of_le (k := k) e (k - 2) hlast_lt
    have h2 : (H.hubSubdivision c k).Adj (.inr (.inr (e, ⟨k - 2, hlast_lt⟩)))
        (.inr (.inl e.val.2)) := by
      rw [hubSubdivision_adj_inr_inr_inr_inl]
      refine Or.inr ⟨rfl, ?_⟩
      change (k - 2) + 2 = k
      omega
    exact h1.trans h2.reachable

private lemma reachable_inr_inl_of_adj {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) {u v : V} (hadj : H.Adj u v) :
    (H.hubSubdivision c k).Reachable (.inr (.inl u)) (.inr (.inl v)) := by
  rcases fin_two_dichotomy (c u) with hcu0 | hcu1
  · exact reachable_inr_inl_of_oriented_edge hk ⟨(u, v), hadj, hcu0⟩
  · have hcv0 : c v = 0 := by
      have hne : c u ≠ c v := c.valid hadj
      rw [hcu1] at hne
      exact fin_two_eq_zero_of_ne_one hne.symm
    exact (reachable_inr_inl_of_oriented_edge hk ⟨(v, u), hadj.symm, hcv0⟩).symm

private lemma reachable_inr_inl_of_reachable {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {k : ℕ}
    (hk : 1 ≤ k) {u v : V} (hr : H.Reachable u v) :
    (H.hubSubdivision c k).Reachable (.inr (.inl u)) (.inr (.inl v)) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons hadj _ ih => exact (reachable_inr_inl_of_adj hk hadj).trans ih

/-- If `H` is connected on a nontrivial vertex type (`[Nontrivial V]`) and `1 ≤ k`, then its
hub-subdivision `H.hubSubdivision c k` is connected. (Nontriviality of `V` is necessary so that
both color classes of `c` are nonempty and neither hub is isolated.) -/
theorem connected_hubSubdivision [Nontrivial V] {H : SimpleGraph V} (hH : H.Connected)
    (c : H.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k) :
    (H.hubSubdivision c k).Connected := by
  obtain ⟨v₀, w₀, hvw₀⟩ := exists_pair_ne V
  have hmem : v₀ ∈ H.support := mem_support_of_reachable hvw₀ (hH.preconnected v₀ w₀)
  obtain ⟨u₀, hadj₀⟩ := (mem_support H).mp hmem
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inr (.inl v₀), fun z ↦ ?_⟩
  rcases z with b | (v | ⟨e, j⟩)
  · by_cases hb : c v₀ = b
    · exact Adj.reachable (hubSubdivision_adj_inr_inl_inl.mpr hb)
    · have hu₀b : c u₀ = b := by
        have hne : c v₀ ≠ c u₀ := c.valid hadj₀
        rcases fin_two_dichotomy b with rfl | rfl <;>
          rcases fin_two_dichotomy (c v₀) with hv0 | hv0 <;>
          rcases fin_two_dichotomy (c u₀) with hu0 | hu0 <;> simp_all
      exact (reachable_inr_inl_of_adj hk hadj₀).trans
        (Adj.reachable (hubSubdivision_adj_inr_inl_inl.mpr hu₀b))
  · exact reachable_inr_inl_of_reachable hk (hH.preconnected v₀ v)
  · exact (reachable_inr_inl_of_reachable hk (hH.preconnected v₀ e.val.1)).trans
      (reachable_inr_inl_inr_inr_of_le e j.val j.isLt)

/-- The opposite `2`-coloring `1 - c` obtained by swapping colors `0` and `1` in `Fin 2`. -/
def swapColoring {H : SimpleGraph V} (c : H.Coloring (Fin 2)) : H.Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ 1 - c v) (fun {u v} hadj h ↦ by
    apply c.valid hadj
    rcases fin_two_dichotomy (c u) with hu | hu <;>
      rcases fin_two_dichotomy (c v) with hv | hv <;> simp_all)

@[simp]
lemma swapColoring_apply {H : SimpleGraph V} (c : H.Coloring (Fin 2)) (v : V) :
    swapColoring c v = 1 - c v := rfl

@[simp]
lemma swapColoring_swapColoring {H : SimpleGraph V} (c : H.Coloring (Fin 2)) :
    swapColoring (swapColoring c) = c := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  simp only [swapColoring_apply]
  rcases fin_two_dichotomy (c v) with hv | hv <;> simp [hv]

/-- Swapping the two colors of `c` produces an isomorphic hub-subdivision via hub transposition
and path reversal. -/
def hubSubdivisionIsoOfColoringSwap (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (k : ℕ) :
    H.hubSubdivision c k ≃g H.hubSubdivision (swapColoring c) k where
  toFun
    | .inl b => .inl (1 - b)
    | .inr (.inl v) => .inr (.inl v)
    | .inr (.inr (e, j)) =>
        .inr (.inr (⟨(e.val.2, e.val.1), e.property.1.symm, by
          have hc1 := coloring_snd_eq_one c e
          simp [hc1]⟩,
          ⟨k - 2 - j.val, by omega⟩))
  invFun
    | .inl b => .inl (1 - b)
    | .inr (.inl v) => .inr (.inl v)
    | .inr (.inr (e, j)) =>
        .inr (.inr (⟨(e.val.2, e.val.1), e.property.1.symm, by
          have hc1 := coloring_snd_eq_one (swapColoring c) e
          rw [swapColoring_apply] at hc1
          rcases fin_two_dichotomy (c e.val.2) with h2 | h2 <;> simp_all⟩,
          ⟨k - 2 - j.val, by omega⟩))
  left_inv x := by
    rcases x with b | (v | ⟨e, j⟩)
    · rcases fin_two_dichotomy b with rfl | rfl <;> rfl
    · rfl
    · have hj : j.val < k - 1 := j.isLt
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]
      omega
  right_inv y := by
    rcases y with b | (v | ⟨e, j⟩)
    · rcases fin_two_dichotomy b with rfl | rfl <;> rfl
    · rfl
    · have hj : j.val < k - 1 := j.isLt
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]
      omega
  map_rel_iff' {x y} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases x with b₁ | (u₁ | ⟨e₁, j₁⟩) <;> rcases y with b₂ | (u₂ | ⟨e₂, j₂⟩)
    · exact iff_of_false hubSubdivision_adj_inl_inl hubSubdivision_adj_inl_inl
    · rw [hubSubdivision_adj_inl_inr_inl, hubSubdivision_adj_inl_inr_inl, swapColoring_apply]
      rcases fin_two_dichotomy b₁ with rfl | rfl <;>
        rcases fin_two_dichotomy (c u₂) with hu₂ | hu₂ <;> simp [hu₂]
    · exact iff_of_false hubSubdivision_adj_inl_inr_inr hubSubdivision_adj_inl_inr_inr
    · rw [hubSubdivision_adj_inr_inl_inl, hubSubdivision_adj_inr_inl_inl, swapColoring_apply]
      rcases fin_two_dichotomy b₂ with rfl | rfl <;>
        rcases fin_two_dichotomy (c u₁) with hu₁ | hu₁ <;> simp [hu₁]
    · exact Iff.rfl
    · rw [hubSubdivision_adj_inr_inl_inr_inr, hubSubdivision_adj_inr_inl_inr_inr]
      have hj₂ : j₂.val < k - 1 := j₂.isLt
      change (u₁ = e₂.val.2 ∧ k - 2 - j₂.val = 0 ∨ u₁ = e₂.val.1 ∧ (k - 2 - j₂.val) + 2 = k) ↔
        (u₁ = e₂.val.1 ∧ j₂.val = 0 ∨ u₁ = e₂.val.2 ∧ j₂.val + 2 = k)
      constructor <;> rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    · exact iff_of_false hubSubdivision_adj_inr_inr_inl hubSubdivision_adj_inr_inr_inl
    · rw [hubSubdivision_adj_inr_inr_inr_inl, hubSubdivision_adj_inr_inr_inr_inl]
      have hj₁ : j₁.val < k - 1 := j₁.isLt
      change (u₂ = e₁.val.2 ∧ k - 2 - j₁.val = 0 ∨ u₂ = e₁.val.1 ∧ (k - 2 - j₁.val) + 2 = k) ↔
        (u₂ = e₁.val.1 ∧ j₁.val = 0 ∨ u₂ = e₁.val.2 ∧ j₁.val + 2 = k)
      constructor <;> rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    · rw [hubSubdivision_adj_inr_inr_inr_inr, hubSubdivision_adj_inr_inr_inr_inr]
      have hj₁ : j₁.val < k - 1 := j₁.isLt
      have hj₂ : j₂.val < k - 1 := j₂.isLt
      rcases e₁ with ⟨⟨a₁, b₁⟩, ha₁⟩
      rcases e₂ with ⟨⟨a₂, b₂⟩, ha₂⟩
      constructor
      · rintro ⟨heq, hstep⟩
        have hab : b₁ = b₂ ∧ a₁ = a₂ := Prod.mk.inj (Subtype.mk.inj heq)
        rcases hab with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        change (k - 2 - j₁.val) + 1 = k - 2 - j₂.val ∨
            (k - 2 - j₂.val) + 1 = k - 2 - j₁.val at hstep
        omega
      · rintro ⟨heq, hstep⟩
        have hab : a₁ = a₂ ∧ b₁ = b₂ := Prod.mk.inj (Subtype.mk.inj heq)
        rcases hab with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        change (k - 2 - j₁.val) + 1 = k - 2 - j₂.val ∨ (k - 2 - j₂.val) + 1 = k - 2 - j₁.val
        omega

/-- Equal `2`-colorings yield canonically isomorphic hub-subdivisions. -/
def hubSubdivisionIsoOfEq (H : SimpleGraph V) {c₁ c₂ : H.Coloring (Fin 2)} (h : c₁ = c₂)
    (k : ℕ) : H.hubSubdivision c₁ k ≃g H.hubSubdivision c₂ k :=
  h ▸ Iso.refl

/-- On a connected graph, any two `2`-colorings agree or are opposite (`swapColoring`). -/
theorem eq_or_eq_swapColoring_of_connected {H : SimpleGraph V} (hH : H.Connected)
    (c₁ c₂ : H.Coloring (Fin 2)) : c₂ = c₁ ∨ c₂ = swapColoring c₁ := by
  obtain ⟨v₀⟩ := hH.nonempty
  have hstep : ∀ {u v : V}, H.Adj u v → (c₂ u = c₁ u ↔ c₂ v = c₁ v) := by
    intro u v hadj
    have h₁ : c₁ u ≠ c₁ v := c₁.valid hadj
    have h₂ : c₂ u ≠ c₂ v := c₂.valid hadj
    rcases fin_two_dichotomy (c₁ u) with h1u | h1u <;>
      rcases fin_two_dichotomy (c₁ v) with h1v | h1v <;>
      rcases fin_two_dichotomy (c₂ u) with h2u | h2u <;>
      rcases fin_two_dichotomy (c₂ v) with h2v | h2v <;> simp_all
  have hwalk : ∀ {u v : V}, H.Reachable u v → (c₂ u = c₁ u ↔ c₂ v = c₁ v) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  by_cases h0 : c₂ v₀ = c₁ v₀
  · left
    exact DFunLike.ext _ _ fun v ↦ (hwalk (hH.preconnected v₀ v)).mp h0
  · right
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hne : c₂ v ≠ c₁ v := fun hv ↦ h0 ((hwalk (hH.preconnected v₀ v)).mpr hv)
    rw [swapColoring_apply]
    rcases fin_two_dichotomy (c₁ v) with h1v | h1v <;>
      rcases fin_two_dichotomy (c₂ v) with h2v | h2v <;> simp_all

/-- On a connected graph, the hub-subdivision `H.hubSubdivision c k` is independent up to graph
isomorphism of the chosen `2`-coloring `c`. -/
theorem hubSubdivision_nonempty_iso_of_connected {H : SimpleGraph V} (hH : H.Connected)
    (c₁ c₂ : H.Coloring (Fin 2)) (k : ℕ) :
    Nonempty (H.hubSubdivision c₁ k ≃g H.hubSubdivision c₂ k) := by
  rcases eq_or_eq_swapColoring_of_connected hH c₁ c₂ with rfl | rfl
  · exact ⟨Iso.refl⟩
  · exact ⟨H.hubSubdivisionIsoOfColoringSwap c₁ k⟩

end HubSubdivision

/-- The vertex type `V ⊕ {e : Sym2 V // e ∈ H.edgeSet}` of the `1`-subdivision $H'$ of a simple
graph `H`. -/
abbrev OneSubdivVertex {V : Type*} (H : SimpleGraph V) : Type _ :=
  V ⊕ {e : Sym2 V // e ∈ H.edgeSet}

section OneSubdivision

variable {V W : Type*}

/-- Finite vertex-type instance for `H.OneSubdivVertex`. -/
noncomputable instance instFintypeOneSubdivVertex [Fintype V] (H : SimpleGraph V) :
    Fintype (OneSubdivVertex H) := by
  classical
  exact inferInstanceAs (Fintype (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}))

/-- The **`1`-subdivision** $H'$ of a simple graph `H`, obtained by replacing every edge
`e ∈ H.edgeSet` with a path of length `2` through a midpoint vertex `Sum.inr e`. -/
def oneSubdivision (H : SimpleGraph V) : SimpleGraph (OneSubdivVertex H) where
  Adj
    | .inl v, .inr e => v ∈ e.val
    | .inr e, .inl v => v ∈ e.val
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

lemma oneSubdivision_def (H : SimpleGraph V) (x y : OneSubdivVertex H) :
    H.oneSubdivision.Adj x y ↔
      match x, y with
      | .inl v, .inr e => v ∈ e.val
      | .inr e, .inl v => v ∈ e.val
      | _, _ => False := by
  cases x <;> cases y <;> rfl

/-- Decidability of adjacency in `H.oneSubdivision`. -/
instance instDecidableRelOneSubdivision [DecidableEq V] (H : SimpleGraph V) :
    DecidableRel H.oneSubdivision.Adj
  | .inl v, .inr e => inferInstanceAs (Decidable (v ∈ e.val))
  | .inr e, .inl v => inferInstanceAs (Decidable (v ∈ e.val))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

@[simp]
lemma oneSubdivision_adj_inl_inl {H : SimpleGraph V} {u v : V} :
    ¬H.oneSubdivision.Adj (.inl u) (.inl v) := id

@[simp]
lemma oneSubdivision_adj_inr_inr {H : SimpleGraph V} {e₁ e₂ : {e : Sym2 V // e ∈ H.edgeSet}} :
    ¬H.oneSubdivision.Adj (.inr e₁) (.inr e₂) := id

@[simp, grind =]
lemma oneSubdivision_adj_inl_inr {H : SimpleGraph V} {v : V}
    {e : {e : Sym2 V // e ∈ H.edgeSet}} :
    H.oneSubdivision.Adj (.inl v) (.inr e) ↔ v ∈ e.val := Iff.rfl

@[simp, grind =]
lemma oneSubdivision_adj_inr_inl {H : SimpleGraph V} {e : {e : Sym2 V // e ∈ H.edgeSet}}
    {v : V} :
    H.oneSubdivision.Adj (.inr e) (.inl v) ↔ v ∈ e.val := Iff.rfl

/-- Every `1`-subdivision `H.oneSubdivision` is bipartite, with original vertices in color `0`
and edge-midpoint vertices in color `1`. -/
theorem isBipartite_oneSubdivision (H : SimpleGraph V) : H.oneSubdivision.IsBipartite :=
  ⟨Coloring.mk
    (fun
      | .inl _ => 0
      | .inr _ => 1)
    (fun {x y} hadj ↦ by cases x <;> cases y <;> simp at hadj ⊢)⟩

/-- Graph isomorphisms induce isomorphisms of `1`-subdivisions. -/
def Iso.oneSubdivisionCongr {H : SimpleGraph V} {H' : SimpleGraph W} (φ : H ≃g H') :
    H.oneSubdivision ≃g H'.oneSubdivision where
  toFun
    | .inl v => .inl (φ v)
    | .inr e => .inr (φ.toHom.mapEdgeSet e)
  invFun
    | .inl w => .inl (φ.symm w)
    | .inr e' => .inr (φ.symm.toHom.mapEdgeSet e')
  left_inv x := by
    rcases x with v | e
    · simp
    · simp only [Sum.inr.injEq]
      ext1
      simp [Hom.mapEdgeSet_coe, Sym2.map_map]
  right_inv y := by
    rcases y with w | e'
    · simp
    · simp only [Sum.inr.injEq]
      ext1
      simp [Hom.mapEdgeSet_coe, Sym2.map_map]
  map_rel_iff' {x y} := by
    rcases x with v | ⟨e, he⟩ <;> rcases y with w | ⟨e', he'⟩
    · simp
    · induction e' using Sym2.ind with | _ a b =>
      simp [Hom.mapEdgeSet_coe, φ.injective.eq_iff]
    · induction e using Sym2.ind with | _ a b =>
      simp [Hom.mapEdgeSet_coe, φ.injective.eq_iff]
    · simp

end OneSubdivision

/-! ### 4. Canonical Open Conjectures (Bukh–Conlon and Kang–Kim–Liu) -/

section Conjectures

/-- **Bukh–Conlon Rooted Tree Conjecture**: for every finite balanced rooted tree `(T, R)` on
`Fin m` and every `ℓ ≥ 1`, $\mathrm{ex}(n, T^\ell) = O_\ell(n^{2 - 1 / \rho(T, R)})$. -/
def BukhConlonRootedTreeConjecture : Prop :=
  ∀ (m : ℕ) (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (R : Finset (Fin m)),
    T.IsTree → T.IsBalancedRooted R → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (extremalNumber n (T.rootedPower R ℓ) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.rootedDensity R)

lemma bukhConlonRootedTreeConjecture_def :
    BukhConlonRootedTreeConjecture ↔
      ∀ (m : ℕ) (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (R : Finset (Fin m)),
        T.IsTree → T.IsBalancedRooted R → ∀ ℓ : ℕ, 1 ≤ ℓ →
          ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
            (extremalNumber n (T.rootedPower R ℓ) : ℝ) ≤
              C * (n : ℝ) ^ (2 - 1 / T.rootedDensity R) := Iff.rfl

/-- Finite-type transfer for `BukhConlonRootedTreeConjecture`: under the conjecture, any balanced
rooted tree `(T, R)` on an arbitrary finite vertex type `[Fintype V]` satisfies the conjectured
rooted-power Turán bound. -/
theorem BukhConlonRootedTreeConjecture.extremalNumber_rootedPower_le
    (hBC : BukhConlonRootedTreeConjecture) {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (R : Finset V) (hT : T.IsTree)
    (hR : T.IsBalancedRooted R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n (T.rootedPower R ℓ) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / T.rootedDensity R) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.map e.toEmbedding
  let φ : T ≃g T' := Iso.map e T
  let R' : Finset (Fin (Fintype.card V)) := R.map φ.toEquiv.toEmbedding
  have hT' : T'.IsTree := φ.isTree_iff.mp hT
  have hR' : T'.IsBalancedRooted R' := (φ.isBalancedRooted_map_iff R).mpr hR
  obtain ⟨C, hC, hbound⟩ := hBC (Fintype.card V) T' R' hT' hR' ℓ hℓ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hex : extremalNumber n (T.rootedPower R ℓ) = extremalNumber n (T'.rootedPower R' ℓ) :=
    extremalNumber_congr_right (φ.rootedPowerMap R ℓ)
  rw [hex, ← φ.rootedDensity_map R]
  exact hbound n hn

/-- Equivalence of `BukhConlonRootedTreeConjecture` with its formulation over arbitrary finite
vertex types `V : Type`. -/
theorem bukhConlonRootedTreeConjecture_iff_forall_fintype :
    BukhConlonRootedTreeConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
        (R : Finset V), T.IsTree → T.IsBalancedRooted R → ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
          (extremalNumber n (T.rootedPower R ℓ) : ℝ) ≤
            C * (n : ℝ) ^ (2 - 1 / T.rootedDensity R) :=
  ⟨fun hBC _ _ _ T _ R hT hR _ hℓ ↦ hBC.extremalNumber_rootedPower_le T R hT hR hℓ,
   fun h m T _ R hT hR ℓ hℓ ↦ h (Fin m) T R hT hR ℓ hℓ⟩

/-- **Kang–Kim–Liu Subdivision Conjecture**: for every finite bipartite graph `F` on `Fin m` and
every real `α > 0`, if $\mathrm{ex}(n, F) = O(n^{1 + \alpha})$, then the `1`-subdivision
`F.oneSubdivision` satisfies $\mathrm{ex}(n, F') = O(n^{1 + \alpha / 2})$. -/
def KangKimLiuSubdivisionConjecture : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) {α : ℝ},
    F.IsBipartite → 0 < α →
      (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + α)) →
      ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (extremalNumber n F.oneSubdivision : ℝ) ≤ C' * (n : ℝ) ^ (1 + α / 2)

lemma kangKimLiuSubdivisionConjecture_def :
    KangKimLiuSubdivisionConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)) {α : ℝ},
        F.IsBipartite → 0 < α →
          (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + α)) →
          ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
            (extremalNumber n F.oneSubdivision : ℝ) ≤ C' * (n : ℝ) ^ (1 + α / 2) := Iff.rfl

/-- Finite-type transfer for `KangKimLiuSubdivisionConjecture`: under the conjecture, any bipartite
graph `F` on an arbitrary finite vertex type `[Finite V]` with
$\mathrm{ex}(n, F) = O(n^{1 + \alpha})$ (`α > 0`) satisfies
$\mathrm{ex}(n, F') = O(n^{1 + \alpha / 2})$. -/
theorem KangKimLiuSubdivisionConjecture.extremalNumber_oneSubdivision_le
    (hKKL : KangKimLiuSubdivisionConjecture) {V : Type*} [Finite V] (F : SimpleGraph V)
    {α : ℝ} (hF : F.IsBipartite) (hα : 0 < α)
    (hbound : ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + α)) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n F.oneSubdivision : ℝ) ≤ C' * (n : ℝ) ^ (1 + α / 2) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F' : SimpleGraph (Fin (Fintype.card V)) := F.map e.toEmbedding
  let φ : F ≃g F' := Iso.map e F
  have hF' : F'.IsBipartite := by
    obtain ⟨c⟩ := hF
    exact ⟨c.comap φ.symm.toHom⟩
  obtain ⟨C, hC, hCbound⟩ := hbound
  have hbound' : ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n F' : ℝ) ≤ C * (n : ℝ) ^ (1 + α) := by
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    rw [← extremalNumber_congr_right φ]
    exact hCbound n hn
  obtain ⟨C', hC', hC'bound⟩ := hKKL (Fintype.card V) F' hF' hα hbound'
  refine ⟨C', hC', fun n hn ↦ ?_⟩
  rw [extremalNumber_congr_right φ.oneSubdivisionCongr]
  exact hC'bound n hn

/-- Equivalence of `KangKimLiuSubdivisionConjecture` with its formulation over arbitrary finite
vertex types `V : Type`. -/
theorem kangKimLiuSubdivisionConjecture_iff_forall_finite :
    KangKimLiuSubdivisionConjecture ↔
      ∀ (V : Type) [Finite V] (F : SimpleGraph V) {α : ℝ},
        F.IsBipartite → 0 < α →
          (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + α)) →
          ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
            (extremalNumber n F.oneSubdivision : ℝ) ≤ C' * (n : ℝ) ^ (1 + α / 2) :=
  ⟨fun hKKL _ _ F {_} hF hα hb ↦ hKKL.extremalNumber_oneSubdivision_le F hF hα hb,
   fun h m F {_} hF hα hb ↦ h (Fin m) F hF hα hb⟩

end Conjectures

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The rooted density of `completeGraph (Fin 2)` rooted at `{0}` equals `1`. -/
theorem rootedDensity_completeGraph_fin_two :
    (completeGraph (Fin 2)).rootedDensity ({0} : Finset (Fin 2)) = 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hinc : #((completeGraph (Fin 2)).incidentEdgeFinset ({1} : Finset (Fin 2))) = 1 := by decide
  rw [rootedDensity_def, hU, rootedDensityOn_def, hinc]
  norm_num

/-- Positive `[Nontrivial]` witness: `completeGraph (Fin 2)` rooted at `{0}` is balanced. -/
theorem isBalancedRooted_completeGraph_fin_two :
    (completeGraph (Fin 2)).IsBalancedRooted ({0} : Finset (Fin 2)) := by
  have hU : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  refine ⟨by simp, by rw [hU]; simp, fun S hSne hS ↦ ?_⟩
  rw [hU] at hS
  have hS1 : S = {1} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hSne, fun x hx ↦ Finset.mem_singleton.mp (hS hx)⟩
  subst hS1
  rw [← hU, ← rootedDensity_def]

/-- Four-vertex tree on `Fin 4` with edges `0-2`, `1-2`, `2-3`, serving as a sharp negative
witness for `IsBalancedRooted` when rooted at `{0, 1}`. -/
def unbalancedRootedWitnessGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Decidability of adjacency in `unbalancedRootedWitnessGraph`. -/
instance instDecidableRelUnbalancedRootedWitnessGraph :
    DecidableRel unbalancedRootedWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
     (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- On `unbalancedRootedWitnessGraph` with root set `R = {0, 1}`, the non-root set `U = {2, 3}`
has `3` incident edges and rooted density `3 / 2`, whereas `{3} ⊆ U` has `1` incident edge and
density `1`. -/
theorem rootedDensity_unbalancedRootedWitnessGraph :
    unbalancedRootedWitnessGraph.rootedDensity ({0, 1} : Finset (Fin 4)) = 3 / 2 ∧
      unbalancedRootedWitnessGraph.rootedDensityOn ({3} : Finset (Fin 4)) = 1 := by
  have hU : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
  have hincU :
      #(unbalancedRootedWitnessGraph.incidentEdgeFinset ({2, 3} : Finset (Fin 4))) = 3 := by
    decide
  have hinc3 :
      #(unbalancedRootedWitnessGraph.incidentEdgeFinset ({3} : Finset (Fin 4))) = 1 := by
    decide
  have hcardU : #({2, 3} : Finset (Fin 4)) = 2 := by decide
  constructor
  · rw [rootedDensity_def, hU, rootedDensityOn_def, hincU, hcardU]
    norm_num
  · rw [rootedDensityOn_def, hinc3]
    norm_num

/-- Negative `[Nontrivial]` witness: `unbalancedRootedWitnessGraph` rooted at `{0, 1}` is not
balanced because `rootedDensityOn {3} = 1 < 3 / 2 = rootedDensity {0, 1}`. -/
theorem not_isBalancedRooted_unbalancedRootedWitnessGraph :
    ¬unbalancedRootedWitnessGraph.IsBalancedRooted ({0, 1} : Finset (Fin 4)) := by
  intro hbal
  obtain ⟨hρ, hρ3⟩ := rootedDensity_unbalancedRootedWitnessGraph
  have hsub : ({3} : Finset (Fin 4)) ⊆ Finset.univ \ {0, 1} := by decide
  have hle := hbal.2.2 {3} (by simp) hsub
  rw [hρ, hρ3] at hle
  norm_num at hle

end Witnesses

end SimpleGraph
