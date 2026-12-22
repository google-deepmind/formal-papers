module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import TauCeti.Combinatorics.Digraph.Connectivity

/-!
# Directed Eccentricity, Diameter, Radius, Distance Layers, and Connectivity Bounds

This module develops finite and extended directed metric invariants (`dist`, `eccent`, `ecc`,
`ediam`, `diam`, `eradius`, `radius`, `averageEccentricity`, `averageDist`) together with distance
layers (`distLayer`) and `k`-vertex-strong layer-size and diameter bounds for directed graphs
(`Digraph V`, permitting self-loops unless looplessness is assumed explicitly).

### Boundary regimes
Extended metric invariants (`eccent`, `ediam`, `eradius`) take values in `ℕ∞` and avoid junk values
on disconnected or empty digraphs: on an empty vertex type `ediam = 0` and `eradius = ⊤`, while on
a nontrivial disconnected digraph unreachable pairs contribute `⊤`. Finite projections (`dist`,
`ecc`, `diam`, `radius`) apply `ENat.toNat` (mapping `⊤` to `0`) and agree with their extended
counterparts under `Digraph.IsStronglyConnected` (and `[Finite V]` / `[Nonempty V]` where maxima or
minima are taken). Average eccentricity and average distance divide by `|V|` and `|V|(|V| - 1)` in
`ℝ`, guarded by `[Nonempty V]` and `[Nontrivial V]` when clearing denominators.

## Main declarations

- `Digraph.dist`, `Digraph.dist_self`, `Digraph.IsStronglyConnected.natCast_dist_eq_edist`,
  `Digraph.IsStronglyConnected.dist_triangle`, `Digraph.dist_reverse`, `Digraph.Iso.dist_eq`
- `Digraph.eccent`, `Digraph.ecc`, `Digraph.ediam`, `Digraph.diam`, `Digraph.eradius`,
  `Digraph.radius`, `Digraph.isStronglyConnected_iff_ediam_ne_top`
- `Digraph.averageEccentricity`, `Digraph.averageDist`,
  `Digraph.IsStronglyConnected.radius_le_averageEccentricity`,
  `Digraph.IsStronglyConnected.averageEccentricity_le_diam`
- `Digraph.distLayer`, `Digraph.exists_mem_vertices_distLayer_of_edist_gt`,
  `Digraph.isVertexStrong_one_iff_nontrivial_and_isStronglyConnected`,
  `Digraph.le_ncard_distLayer_of_isVertexStrong`,
  `Digraph.two_add_mul_diam_sub_one_le_card_of_isVertexStrong`,
  `Digraph.diam_le_div_of_isVertexStrong`
- `Digraph.cycleFinThree_metric_witness`, `Digraph.ediam_bot_fin_three`

## References

* Patrick Hompe, *Proof of the Caccetta–Häggkvist conjecture for digraphs with small
  independence number*, arXiv:1908.02902 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation Set

namespace Digraph

section Dist
variable {V W : Type*}

/-- The `ℕ`-valued directed distance from `u` to `v` in `D`, defined as `(D.edist u v).toNat`
(taking the junk value `0` when `v` is not reachable from `u`). -/
noncomputable def dist (D : Digraph V) (u v : V) : ℕ := (D.edist u v).toNat

/-- Definitional unfolding of `Digraph.dist`. -/
lemma dist_def (D : Digraph V) (u v : V) : D.dist u v = (D.edist u v).toNat := rfl

/-- The directed distance from any vertex to itself is `0`. -/
@[simp, grind =] theorem dist_self (D : Digraph V) (v : V) : D.dist v v = 0 := by
  simp [dist_def]

/-- In a strongly connected digraph, every pair of vertices has finite extended directed distance.
-/
theorem IsStronglyConnected.edist_ne_top {D : Digraph V} (hD : D.IsStronglyConnected) (u v : V) :
    D.edist u v ≠ ⊤ :=
  edist_ne_top_iff_reflTransGen.mpr (hD u v)

/-- In a strongly connected digraph, `(D.dist u v : ℕ∞)` agrees with `D.edist u v`. -/
@[grind =] theorem IsStronglyConnected.natCast_dist_eq_edist {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) : (D.dist u v : ℕ∞) = D.edist u v :=
  ENat.natCast_toNat (hD.edist_ne_top u v)

/-- In a strongly connected digraph, `D.dist u v = 0` holds if and only if `u = v`. -/
theorem IsStronglyConnected.dist_eq_zero_iff {D : Digraph V} (hD : D.IsStronglyConnected)
    {u v : V} : D.dist u v = 0 ↔ u = v := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), hD.natCast_dist_eq_edist, edist_eq_zero_iff]

/-- In a strongly connected digraph, distinct vertices have positive directed distance. -/
theorem IsStronglyConnected.dist_pos_of_ne {D : Digraph V} (hD : D.IsStronglyConnected) {u v : V}
    (hne : u ≠ v) : 0 < D.dist u v :=
  Nat.pos_of_ne_zero (hD.dist_eq_zero_iff.not.mpr hne)

/-- In a strongly connected digraph, an arc `(u, v)` forces `D.dist u v ≤ 1`. -/
theorem IsStronglyConnected.dist_le_of_adj {D : Digraph V} (hD : D.IsStronglyConnected) {u v : V}
    (h : D.Adj u v) : D.dist u v ≤ 1 := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist, Nat.cast_one]
  exact edist_le_of_adj h

/-- In a strongly connected digraph, an arc `(u, v)` between distinct vertices gives
`D.dist u v = 1`. -/
theorem IsStronglyConnected.dist_eq_one_of_adj_of_ne {D : Digraph V} (hD : D.IsStronglyConnected)
    {u v : V} (h : D.Adj u v) (hne : u ≠ v) : D.dist u v = 1 :=
  le_antisymm (hD.dist_le_of_adj h) (hD.dist_pos_of_ne hne)

/-- In a strongly connected digraph, `D.dist u v = 1` holds if and only if `D.Adj u v` and
`u ≠ v`. -/
theorem IsStronglyConnected.dist_eq_one_iff {D : Digraph V} (hD : D.IsStronglyConnected)
    {u v : V} : D.dist u v = 1 ↔ D.Adj u v ∧ u ≠ v := by
  rw [← Nat.cast_inj (R := ℕ∞), hD.natCast_dist_eq_edist, Nat.cast_one, edist_eq_one_iff]

/-- **Directed triangle inequality** for finite distance in a strongly connected digraph. -/
theorem IsStronglyConnected.dist_triangle {D : Digraph V} (hD : D.IsStronglyConnected)
    (u v w : V) : D.dist u w ≤ D.dist u v + D.dist v w := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, hD.natCast_dist_eq_edist,
    hD.natCast_dist_eq_edist, hD.natCast_dist_eq_edist]
  exact D.edist_triangle u v w

/-- In a strongly connected digraph, `D.dist u v` is at most the length of any directed walk from
`u` to `v`. -/
theorem IsStronglyConnected.dist_le_length {D : Digraph V} (hD : D.IsStronglyConnected) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : D.dist u v ≤ p.length := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist]
  exact edist_le_length p

/-- In a strongly connected digraph, `D.dist u v ≤ n` holds if and only if there is a directed
walk from `u` to `v` of length at most `n`. -/
theorem IsStronglyConnected.dist_le_iff_exists_arrowWalk {D : Digraph V}
    (hD : D.IsStronglyConnected) {u v : V} {n : ℕ} :
    D.dist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist, edist_le_iff_exists_arrowWalk]

/-- In a strongly connected digraph, `D.dist u v ≤ n` holds if and only if there is a simple
directed path from `u` to `v` of length at most `n`. -/
theorem IsStronglyConnected.dist_le_iff_exists_isPath {D : Digraph V}
    (hD : D.IsStronglyConnected) {u v : V} {n : ℕ} :
    D.dist u v ≤ n ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist, edist_le_iff_exists_isPath]

/-- In a strongly connected digraph, every pair `(u, v)` is joined by a simple directed path of
length `D.dist u v`. -/
theorem IsStronglyConnected.exists_isPath_length_eq_dist {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = D.dist u v :=
  exists_isPath_length_eq_of_edist_eq_coe (hD.natCast_dist_eq_edist u v).symm

/-- Reversing all arcs swaps the arguments of `Digraph.dist`. -/
theorem dist_reverse (D : Digraph V) (u v : V) : D.reverse.dist u v = D.dist v u := by
  rw [dist_def, dist_def, edist_reverse]

/-- Digraph isomorphisms preserve `Digraph.dist`. -/
theorem Iso.dist_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    E.dist (φ u) (φ v) = D.dist u v := by
  rw [dist_def, dist_def, φ.edist_eq]

end Dist

section EccentricityDiamRadius
variable {V W : Type*}

/-- The extended out-eccentricity of a vertex `u` in `D`: the supremum in `ℕ∞` of `D.edist u v`
over all `v : V`. -/
noncomputable def eccent (D : Digraph V) (u : V) : ℕ∞ := ⨆ v, D.edist u v

/-- Definitional unfolding of `Digraph.eccent`. -/
lemma eccent_def (D : Digraph V) (u : V) : D.eccent u = ⨆ v, D.edist u v := rfl

/-- The extended directed distance from `u` to `v` is bounded above by `D.eccent u`. -/
theorem edist_le_eccent {D : Digraph V} {u v : V} : D.edist u v ≤ D.eccent u :=
  le_iSup (D.edist u) v

/-- Upper-bound characterization of `Digraph.eccent`. -/
theorem eccent_le_iff {D : Digraph V} {u : V} {k : ℕ∞} :
    D.eccent u ≤ k ↔ ∀ v, D.edist u v ≤ k :=
  iSup_le_iff

/-- On a finite vertex type, the extended eccentricity of `u` is attained at some vertex `v`. -/
theorem exists_edist_eq_eccent_of_finite [Finite V] (D : Digraph V) (u : V) :
    ∃ v, D.edist u v = D.eccent u :=
  have : Nonempty V := ⟨u⟩
  exists_eq_ciSup_of_finite

/-- On a subsingleton vertex type, every vertex has extended eccentricity `0`. -/
theorem eccent_eq_zero_of_subsingleton [Subsingleton V] (D : Digraph V) (u : V) :
    D.eccent u = 0 := by
  simpa [eccent_def, edist_eq_zero_iff] using Subsingleton.elim u

/-- On a vertex type with at least two vertices, no vertex has extended eccentricity `0`. -/
theorem eccent_ne_zero [Nontrivial V] (D : Digraph V) (u : V) : D.eccent u ≠ 0 := by
  obtain ⟨v, huv⟩ := exists_ne u
  intro h
  rw [eccent_def, ENat.iSup_eq_zero] at h
  exact huv (edist_eq_zero_iff.mp (h v)).symm

/-- `D.eccent u = 0` holds if and only if `V` is a subsingleton. -/
@[simp] theorem eccent_eq_zero_iff {D : Digraph V} (u : V) :
    D.eccent u = 0 ↔ Subsingleton V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ D.eccent_eq_zero_of_subsingleton u⟩
  contrapose! h
  exact D.eccent_ne_zero u

/-- `0 < D.eccent u` holds if and only if `V` is nontrivial. -/
theorem eccent_pos_iff {D : Digraph V} (u : V) : 0 < D.eccent u ↔ Nontrivial V := by
  rw [pos_iff_ne_zero, ← not_subsingleton_iff_nontrivial, ← eccent_eq_zero_iff u]

/-- In a strongly connected finite digraph, every vertex has finite extended eccentricity. -/
theorem IsStronglyConnected.eccent_ne_top [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : D.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := D.exists_edist_eq_eccent_of_finite u
  rw [← hv]
  exact hD.edist_ne_top u v

/-- `D.eccent u ≤ 1` holds if and only if `u` has an arc to every vertex distinct from `u`. -/
theorem eccent_le_one_iff {D : Digraph V} {u : V} :
    D.eccent u ≤ 1 ↔ ∀ v, u ≠ v → D.Adj u v := by
  rw [eccent_le_iff]
  refine ⟨fun h v huv ↦ ?_, fun h v ↦ ?_⟩
  · have h1 : 1 ≤ D.edist u v := Order.one_le_iff_pos.mpr (edist_pos_of_ne huv)
    exact (edist_eq_one_iff.mp (le_antisymm (h v) h1)).1
  · rcases eq_or_ne u v with rfl | huv
    · simp
    · exact edist_le_of_adj (h v huv)

/-- On a nontrivial vertex type, `D.eccent u = 1` holds if and only if `u` has an arc to every
other vertex. -/
theorem eccent_eq_one_iff [Nontrivial V] {D : Digraph V} {u : V} :
    D.eccent u = 1 ↔ ∀ v, u ≠ v → D.Adj u v := by
  have h1 : 1 ≤ D.eccent u := Order.one_le_iff_ne_zero.mpr (D.eccent_ne_zero u)
  rw [← h1.ge_iff_eq', eccent_le_one_iff]

/-- In a loopless digraph on a nontrivial vertex type, `D.eccent u = 1` holds if and only if the
out-neighborhood of `u` is `{u}ᶜ`. -/
theorem IsLoopless.eccent_eq_one_iff_forall_ne_adj [Nontrivial V] {D : Digraph V}
    (hD : D.IsLoopless) {u : V} :
    D.eccent u = 1 ↔ ∀ v, D.Adj u v ↔ u ≠ v := by
  rw [eccent_eq_one_iff]
  exact ⟨fun h v ↦ ⟨hD.ne_of_adj, h v⟩, fun h v huv ↦ (h v).mpr huv⟩

/-- Digraph isomorphisms preserve extended eccentricity. -/
theorem Iso.eccent_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u : V) :
    E.eccent (φ u) = D.eccent u := by
  rw [eccent_def, eccent_def, ← φ.toEquiv.iSup_comp (g := fun w ↦ E.edist (φ u) w)]
  exact iSup_congr fun v ↦ φ.edist_eq u v

/-- Extended eccentricity is antitone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem eccent_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (u : V) :
    D₂.eccent u ≤ D₁.eccent u :=
  iSup_mono fun v ↦ edist_anti h u v

/-- The `ℕ`-valued out-eccentricity of `u` in `D`, defined as `(D.eccent u).toNat`. -/
noncomputable def ecc (D : Digraph V) (u : V) : ℕ := (D.eccent u).toNat

/-- Definitional unfolding of `Digraph.ecc`. -/
lemma ecc_def (D : Digraph V) (u : V) : D.ecc u = (D.eccent u).toNat := rfl

/-- In a strongly connected finite digraph, `(D.ecc u : ℕ∞)` agrees with `D.eccent u`. -/
@[grind =] theorem IsStronglyConnected.natCast_ecc_eq_eccent [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : (D.ecc u : ℕ∞) = D.eccent u :=
  ENat.natCast_toNat (hD.eccent_ne_top u)

/-- In a strongly connected finite digraph, `D.dist u v ≤ D.ecc u` for all `u, v : V`. -/
theorem IsStronglyConnected.dist_le_ecc [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) : D.dist u v ≤ D.ecc u := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist, hD.natCast_ecc_eq_eccent]
  exact edist_le_eccent

/-- Upper-bound characterization of `Digraph.ecc` in a strongly connected finite digraph. -/
theorem IsStronglyConnected.ecc_le_iff [Finite V] {D : Digraph V} (hD : D.IsStronglyConnected)
    {u : V} {k : ℕ} : D.ecc u ≤ k ↔ ∀ v, D.dist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_ecc_eq_eccent, eccent_le_iff]
  exact forall_congr' fun v ↦ by rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist]

/-- In a strongly connected finite digraph, `D.ecc u` is attained at some vertex `v`. -/
theorem IsStronglyConnected.exists_dist_eq_ecc [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : ∃ v, D.dist u v = D.ecc u := by
  obtain ⟨v, hv⟩ := D.exists_edist_eq_eccent_of_finite u
  exact ⟨v, Nat.cast_injective (R := ℕ∞)
    ((hD.natCast_dist_eq_edist u v).trans (hv.trans (hD.natCast_ecc_eq_eccent u).symm))⟩

/-- In a strongly connected finite digraph, `D.ecc u = Finset.univ.sup (D.dist u)`. -/
theorem IsStronglyConnected.ecc_eq_sup [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : D.ecc u = Finset.univ.sup (D.dist u) := by
  refine le_antisymm ?_ (Finset.sup_le fun v _ ↦ hD.dist_le_ecc u v)
  obtain ⟨v, hv⟩ := hD.exists_dist_eq_ecc u
  exact hv ▸ Finset.le_sup (f := D.dist u) (Finset.mem_univ v)

/-- Digraph isomorphisms preserve `Digraph.ecc`. -/
theorem Iso.ecc_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u : V) :
    E.ecc (φ u) = D.ecc u := by
  rw [ecc_def, ecc_def, φ.eccent_eq]

/-- The extended diameter of a digraph `D`: the supremum in `ℕ∞` of `D.eccent u` over `u : V`. -/
noncomputable def ediam (D : Digraph V) : ℕ∞ := ⨆ u, D.eccent u

/-- Definitional unfolding of `Digraph.ediam`. -/
lemma ediam_def (D : Digraph V) : D.ediam = ⨆ u, D.eccent u := rfl

/-- Product-indexed supremum representation of `Digraph.ediam`. -/
theorem ediam_eq_iSup_prod (D : Digraph V) : D.ediam = ⨆ p : V × V, D.edist p.1 p.2 := by
  rw [ediam_def, iSup_prod]
  rfl

/-- Every vertex has extended eccentricity at most `D.ediam`. -/
theorem eccent_le_ediam {D : Digraph V} {u : V} : D.eccent u ≤ D.ediam :=
  le_iSup D.eccent u

/-- Every ordered pair of vertices has extended distance at most `D.ediam`. -/
theorem edist_le_ediam {D : Digraph V} {u v : V} : D.edist u v ≤ D.ediam :=
  edist_le_eccent.trans eccent_le_ediam

/-- Upper-bound characterization of `Digraph.ediam`. -/
theorem ediam_le_iff {D : Digraph V} {k : ℕ∞} : D.ediam ≤ k ↔ ∀ u v, D.edist u v ≤ k := by
  simp only [ediam_def, eccent_def, iSup_le_iff]

/-- On a finite nonempty vertex type, `D.ediam` is attained as `D.eccent u` at some vertex `u`. -/
theorem exists_eccent_eq_ediam_of_finite [Nonempty V] [Finite V] (D : Digraph V) :
    ∃ u, D.eccent u = D.ediam :=
  exists_eq_ciSup_of_finite

/-- On a finite nonempty vertex type, `D.ediam` is attained as `D.edist u v` at some pair `(u, v)`.
-/
theorem exists_edist_eq_ediam_of_finite [Nonempty V] [Finite V] (D : Digraph V) :
    ∃ u v, D.edist u v = D.ediam := by
  obtain ⟨u, hu⟩ := D.exists_eccent_eq_ediam_of_finite
  obtain ⟨v, hv⟩ := D.exists_edist_eq_eccent_of_finite u
  exact ⟨u, v, hv.trans hu⟩

/-- A finite digraph is strongly connected if and only if its extended diameter is not `⊤`. -/
theorem isStronglyConnected_iff_ediam_ne_top [Finite V] {D : Digraph V} :
    D.IsStronglyConnected ↔ D.ediam ≠ ⊤ := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨fun _ ↦ ?_, fun _ u ↦ hE.elim u⟩
    simp [ediam_def]
  · refine ⟨fun hD ↦ ?_, fun h u v ↦ ?_⟩
    · obtain ⟨u, v, huv⟩ := D.exists_edist_eq_ediam_of_finite
      exact huv ▸ hD.edist_ne_top u v
    · exact edist_ne_top_iff_reflTransGen.mp (ne_top_of_le_ne_top h edist_le_ediam)

/-- Arc reversal preserves the extended diameter. -/
@[simp] theorem ediam_reverse (D : Digraph V) : D.reverse.ediam = D.ediam := by
  simp only [ediam_def, eccent_def, edist_reverse]
  exact iSup_comm

/-- Digraph isomorphisms preserve the extended diameter. -/
theorem Iso.ediam_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.ediam = D.ediam := by
  rw [ediam_def, ediam_def, ← φ.toEquiv.iSup_comp (g := E.eccent)]
  exact iSup_congr φ.eccent_eq

/-- Extended diameter is antitone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem ediam_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : D₂.ediam ≤ D₁.ediam :=
  iSup_mono fun u ↦ eccent_anti h u

/-- The `ℕ`-valued diameter of a digraph `D`, defined as `D.ediam.toNat`. -/
noncomputable def diam (D : Digraph V) : ℕ := D.ediam.toNat

/-- Definitional unfolding of `Digraph.diam`. -/
lemma diam_def (D : Digraph V) : D.diam = D.ediam.toNat := rfl

/-- In a strongly connected finite digraph, `(D.diam : ℕ∞)` agrees with `D.ediam`. -/
@[grind =] theorem IsStronglyConnected.natCast_diam_eq_ediam [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (D.diam : ℕ∞) = D.ediam :=
  ENat.natCast_toNat (isStronglyConnected_iff_ediam_ne_top.mp hD)

/-- In a strongly connected finite digraph, every vertex satisfies `D.ecc u ≤ D.diam`. -/
theorem IsStronglyConnected.ecc_le_diam [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : D.ecc u ≤ D.diam := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_ecc_eq_eccent, hD.natCast_diam_eq_ediam]
  exact eccent_le_ediam

/-- In a strongly connected finite digraph, every pair satisfies `D.dist u v ≤ D.diam`. -/
theorem IsStronglyConnected.dist_le_diam [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u v : V) : D.dist u v ≤ D.diam :=
  (hD.dist_le_ecc u v).trans (hD.ecc_le_diam u)

/-- Upper-bound characterization of `Digraph.diam` in a strongly connected finite digraph. -/
theorem IsStronglyConnected.diam_le_iff [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {k : ℕ} : D.diam ≤ k ↔ ∀ u v, D.dist u v ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_diam_eq_ediam, ediam_le_iff]
  exact forall₂_congr fun u v ↦ by rw [← Nat.cast_le (α := ℕ∞), hD.natCast_dist_eq_edist]

/-- In a strongly connected finite nonempty digraph, `D.diam` is attained as `D.ecc u`. -/
theorem IsStronglyConnected.exists_ecc_eq_diam [Nonempty V] [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : ∃ u, D.ecc u = D.diam := by
  obtain ⟨u, hu⟩ := D.exists_eccent_eq_ediam_of_finite
  exact ⟨u, Nat.cast_injective (R := ℕ∞)
    ((hD.natCast_ecc_eq_eccent u).trans (hu.trans hD.natCast_diam_eq_ediam.symm))⟩

/-- In a strongly connected finite nonempty digraph, `D.diam` is attained as `D.dist u v`. -/
theorem IsStronglyConnected.exists_dist_eq_diam [Nonempty V] [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : ∃ u v, D.dist u v = D.diam := by
  obtain ⟨u, v, huv⟩ := D.exists_edist_eq_ediam_of_finite
  exact ⟨u, v, Nat.cast_injective (R := ℕ∞)
    ((hD.natCast_dist_eq_edist u v).trans (huv.trans hD.natCast_diam_eq_ediam.symm))⟩

/-- Arc reversal preserves `Digraph.diam`. -/
@[simp] theorem diam_reverse (D : Digraph V) : D.reverse.diam = D.diam := by
  rw [diam_def, diam_def, ediam_reverse]

/-- Digraph isomorphisms preserve `Digraph.diam`. -/
theorem Iso.diam_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.diam = D.diam := by
  rw [diam_def, diam_def, φ.ediam_eq]

/-- The extended out-radius of a digraph `D`: the infimum in `ℕ∞` of `D.eccent u` over `u : V`
(`⊤` when `V` is empty). -/
noncomputable def eradius (D : Digraph V) : ℕ∞ := ⨅ u, D.eccent u

/-- Definitional unfolding of `Digraph.eradius`. -/
lemma eradius_def (D : Digraph V) : D.eradius = ⨅ u, D.eccent u := rfl

/-- The `ℕ`-valued out-radius of a digraph `D`, defined as `D.eradius.toNat`. -/
noncomputable def radius (D : Digraph V) : ℕ := D.eradius.toNat

/-- Definitional unfolding of `Digraph.radius`. -/
lemma radius_def (D : Digraph V) : D.radius = D.eradius.toNat := rfl

/-- The extended radius is at most the extended eccentricity of every vertex. -/
theorem eradius_le_eccent {D : Digraph V} {u : V} : D.eradius ≤ D.eccent u :=
  iInf_le D.eccent u

/-- On a nonempty vertex type, the extended radius is at most the extended diameter. -/
theorem eradius_le_ediam [Nonempty V] (D : Digraph V) : D.eradius ≤ D.ediam :=
  iInf_le_iSup

/-- In a strongly connected finite nonempty digraph, `(D.radius : ℕ∞)` agrees with `D.eradius`. -/
@[grind =] theorem IsStronglyConnected.natCast_radius_eq_eradius [Nonempty V] [Finite V]
    {D : Digraph V} (hD : D.IsStronglyConnected) : (D.radius : ℕ∞) = D.eradius := by
  refine ENat.natCast_toNat (ne_top_of_le_ne_top ?_ D.eradius_le_ediam)
  exact isStronglyConnected_iff_ediam_ne_top.mp hD

/-- In a strongly connected finite digraph, `D.radius ≤ D.ecc u` for every vertex `u`. -/
theorem IsStronglyConnected.radius_le_ecc [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) : D.radius ≤ D.ecc u := by
  have : Nonempty V := ⟨u⟩
  rw [← Nat.cast_le (α := ℕ∞), hD.natCast_radius_eq_eradius, hD.natCast_ecc_eq_eccent]
  exact eradius_le_eccent

/-- In a strongly connected finite nonempty digraph, `D.radius ≤ D.diam`. -/
theorem IsStronglyConnected.radius_le_diam [Nonempty V] [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.radius ≤ D.diam :=
  let ⟨u⟩ := ‹Nonempty V›
  (hD.radius_le_ecc u).trans (hD.ecc_le_diam u)

/-- Digraph isomorphisms preserve `Digraph.eradius`. -/
theorem Iso.eradius_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.eradius = D.eradius := by
  rw [eradius_def, eradius_def, ← φ.toEquiv.iInf_comp (g := E.eccent)]
  exact iInf_congr φ.eccent_eq

/-- Digraph isomorphisms preserve `Digraph.radius`. -/
theorem Iso.radius_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : E.radius = D.radius := by
  rw [radius_def, radius_def, φ.eradius_eq]

end EccentricityDiamRadius

section AverageMetrics
variable {V W : Type*}

/-- The average out-eccentricity `(∑ v, D.ecc v) / |V|` of a finite digraph `D` in `ℝ`. -/
noncomputable def averageEccentricity [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v : V, (D.ecc v : ℝ)) / Fintype.card V

/-- Definitional unfolding of `Digraph.averageEccentricity`. -/
lemma averageEccentricity_def [Fintype V] (D : Digraph V) :
    D.averageEccentricity = (∑ v : V, (D.ecc v : ℝ)) / Fintype.card V := rfl

/-- Clearing the denominator on a finite nonempty digraph recovers the total eccentricity sum. -/
theorem card_mul_averageEccentricity [Fintype V] [Nonempty V] (D : Digraph V) :
    (Fintype.card V : ℝ) * D.averageEccentricity = ∑ v : V, (D.ecc v : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageEccentricity_def, mul_div_cancel₀ _ hne]

/-- Average eccentricity is always nonnegative. -/
theorem averageEccentricity_nonneg [Fintype V] (D : Digraph V) : 0 ≤ D.averageEccentricity :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound on `D.averageEccentricity` from a pointwise real upper bound on eccentricities. -/
theorem averageEccentricity_le_of_forall_ecc_le [Fintype V] [Nonempty V] {D : Digraph V} {B : ℝ}
    (hB : ∀ v : V, (D.ecc v : ℝ) ≤ B) : D.averageEccentricity ≤ B := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageEccentricity_def, div_le_iff₀ hpos]
  calc
    ∑ v : V, (D.ecc v : ℝ) ≤ ∑ _v : V, B := Finset.sum_le_sum fun v _ ↦ hB v
    _ = B * Fintype.card V := by simp [mul_comm]

/-- Lower bound on `D.averageEccentricity` from a pointwise real lower bound on eccentricities. -/
theorem le_averageEccentricity_of_forall_le_ecc [Fintype V] [Nonempty V] {D : Digraph V} {B : ℝ}
    (hB : ∀ v : V, B ≤ (D.ecc v : ℝ)) : B ≤ D.averageEccentricity := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageEccentricity_def, le_div_iff₀ hpos]
  calc
    B * Fintype.card V = ∑ _v : V, B := by simp [mul_comm]
    _ ≤ ∑ v : V, (D.ecc v : ℝ) := Finset.sum_le_sum fun v _ ↦ hB v

/-- In a strongly connected finite nonempty digraph, `(D.radius : ℝ) ≤ D.averageEccentricity`. -/
theorem IsStronglyConnected.radius_le_averageEccentricity [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (D.radius : ℝ) ≤ D.averageEccentricity :=
  le_averageEccentricity_of_forall_le_ecc fun v ↦ Nat.cast_le.mpr (hD.radius_le_ecc v)

/-- In a strongly connected finite nonempty digraph, `D.averageEccentricity ≤ (D.diam : ℝ)`. -/
theorem IsStronglyConnected.averageEccentricity_le_diam [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.averageEccentricity ≤ D.diam :=
  averageEccentricity_le_of_forall_ecc_le fun v ↦ Nat.cast_le.mpr (hD.ecc_le_diam v)

/-- Digraph isomorphisms preserve `Digraph.averageEccentricity`. -/
theorem Iso.averageEccentricity_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.averageEccentricity = D.averageEccentricity := by
  rw [averageEccentricity_def, averageEccentricity_def, Fintype.card_congr φ.toEquiv,
    ← φ.toEquiv.sum_comp (fun w ↦ (E.ecc w : ℝ))]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast (φ.ecc_eq v)

/-- The mean directed distance over all ordered pairs of distinct vertices of a finite digraph `D`:
`(∑_{u ≠ v} D.dist u v) / (|V| (|V| - 1))` in `ℝ`. -/
noncomputable def averageDist [Fintype V] (D : Digraph V) : ℝ :=
  (∑ p ∈ @Finset.filter (V × V) (fun p ↦ p.1 ≠ p.2) (fun p ↦ Classical.dec (p.1 ≠ p.2))
      Finset.univ, (D.dist p.1 p.2 : ℝ)) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Definitional unfolding of `Digraph.averageDist`. -/
lemma averageDist_def [Fintype V] (D : Digraph V) :
    D.averageDist =
      (∑ p ∈ @Finset.filter (V × V) (fun p ↦ p.1 ≠ p.2) (fun p ↦ Classical.dec (p.1 ≠ p.2))
          Finset.univ, (D.dist p.1 p.2 : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := rfl

/-- Evaluation of `Digraph.averageDist` using any `[DecidableEq V]` instance. -/
theorem averageDist_eq_sum_filter [Fintype V] [DecidableEq V] (D : Digraph V) :
    D.averageDist =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2), (D.dist p.1 p.2 : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [averageDist_def]
  congr 2
  ext p
  simp

/-- Average directed distance is always nonnegative. -/
theorem averageDist_nonneg [Fintype V] (D : Digraph V) : 0 ≤ D.averageDist := by
  classical
  rw [averageDist_eq_sum_filter]
  rcases le_or_gt (Fintype.card V) 1 with hcard | hcard
  · have hzero : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases hzero with h0 | h1
    · simp [h0]
    · simp [h1]
  · refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg ?_ ?_)
    · exact Nat.cast_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
      linarith

/-- Digraph isomorphisms preserve `Digraph.averageDist`. -/
theorem Iso.averageDist_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.averageDist = D.averageDist := by
  classical
  rw [averageDist_eq_sum_filter, averageDist_eq_sum_filter, Fintype.card_congr φ.toEquiv]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ (φ.symm p.1, φ.symm p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact φ.symm.injective.ne hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (φ.symm.injective (congrArg Prod.fst h))
      (φ.symm.injective (congrArg Prod.snd h))
  · intro q hq
    refine ⟨(φ q.1, φ q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact φ.injective.ne hq
  · intro p _
    have h := Iso.dist_eq φ.symm p.1 p.2
    exact congrArg Nat.cast h.symm

end AverageMetrics

section DistLayersAndConnectivity
variable {V : Type*}

/-- The `i`-th out-distance layer `{w : V | D.edist u w = i}` from a root vertex `u` in `D`. -/
def distLayer (D : Digraph V) (u : V) (i : ℕ) : Set V := {w : V | D.edist u w = i}

/-- Definitional unfolding of `Digraph.distLayer`. -/
lemma distLayer_def (D : Digraph V) (u : V) (i : ℕ) :
    D.distLayer u i = {w : V | D.edist u w = i} := rfl

/-- Membership characterization for `Digraph.distLayer`. -/
@[simp, grind =] theorem mem_distLayer_iff {D : Digraph V} {u w : V} {i : ℕ} :
    w ∈ D.distLayer u i ↔ D.edist u w = i := .rfl

/-- The `0`-th distance layer from `u` is the singleton `{u}`. -/
@[simp] theorem distLayer_zero (D : Digraph V) (u : V) : D.distLayer u 0 = {u} := by
  ext w
  simp [mem_distLayer_iff, eq_comm]

/-- Distinct distance layers from the same root `u` are disjoint. -/
theorem pairwise_disjoint_distLayer (D : Digraph V) (u : V) :
    Pairwise (Disjoint on D.distLayer u) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun w hwi hwj ↦
    hij (Nat.cast_injective (R := ℕ∞) (hwi.symm.trans hwj))

/-- In a strongly connected digraph, `w ∈ D.distLayer u i` holds if and only if `D.dist u w = i`. -/
theorem IsStronglyConnected.mem_distLayer_iff_dist {D : Digraph V} (hD : D.IsStronglyConnected)
    {u w : V} {i : ℕ} : w ∈ D.distLayer u i ↔ D.dist u w = i := by
  rw [mem_distLayer_iff, ← hD.natCast_dist_eq_edist u w, Nat.cast_inj]

/-- In a strongly connected finite digraph, every nonempty layer index `i` satisfies `i ≤ D.ecc u`.
-/
theorem IsStronglyConnected.mem_distLayer_le_ecc [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {u w : V} {i : ℕ} (hw : w ∈ D.distLayer u i) : i ≤ D.ecc u := by
  rw [hD.mem_distLayer_iff_dist] at hw
  exact hw ▸ hD.dist_le_ecc u w

/-- In a strongly connected finite digraph, the distance layers `0, …, D.ecc u` partition
`Set.univ`. -/
theorem IsStronglyConnected.biUnion_distLayer_eq_univ [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) :
    (⋃ i ∈ Finset.range (D.ecc u + 1), D.distLayer u i) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
  exact ⟨D.dist u w, Nat.lt_succ_of_le (hD.dist_le_ecc u w),
    (hD.mem_distLayer_iff_dist).mpr rfl⟩

/-- In a strongly connected finite digraph, the cardinalities of `D.distLayer u i` for
`0 ≤ i ≤ D.ecc u` sum to `Fintype.card V`. -/
theorem IsStronglyConnected.sum_ncard_distLayer_eq_card [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) :
    ∑ i ∈ Finset.range (D.ecc u + 1), (D.distLayer u i).ncard = Fintype.card V := by
  classical
  let s : Finset ℕ := Finset.range (D.ecc u + 1)
  have hdisj : (s : Set ℕ).PairwiseDisjoint (fun i ↦ (D.distLayer u i).toFinset) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hwi hwj ↦
      Set.disjoint_left.mp (D.pairwise_disjoint_distLayer u hij)
        (Set.mem_toFinset.mp hwi) (Set.mem_toFinset.mp hwj)
  have hcard : ∑ i ∈ s, (D.distLayer u i).ncard =
      #(s.biUnion fun i ↦ (D.distLayer u i).toFinset) := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card' _
  have huniv : (s.biUnion fun i ↦ (D.distLayer u i).toFinset) = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_univ, iff_true, s]
    exact ⟨D.dist u w, Finset.mem_range.mpr (Nat.lt_succ_of_le (hD.dist_le_ecc u w)),
      (hD.mem_distLayer_iff_dist).mpr rfl⟩
  rw [hcard, huniv, Finset.card_univ]

/-- **Layer separation theorem**: if `(i : ℕ∞) < D.edist u v`, then every directed walk `p` from `u`
to `v` contains a vertex in the `i`-th distance layer `D.distLayer u i`. -/
theorem exists_mem_vertices_distLayer_of_edist_gt {D : Digraph V} {u v : V} {i : ℕ}
    (h : (i : ℕ∞) < D.edist u v) (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ w ∈ p.vertices, w ∈ D.distLayer u i := by
  induction p with
  | nil => simp at h
  | @cons x y q e ih =>
    have hstep : D.edist u y ≤ D.edist u x + 1 :=
      (D.edist_triangle u x y).trans (add_le_add_right (edist_le_of_adj e.down) (D.edist u x))
    rcases lt_or_ge (i : ℕ∞) (D.edist u x) with hlt | hle
    · obtain ⟨w, hwq, hwi⟩ := ih hlt
      refine ⟨w, ?_, hwi⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl hwq
    · have htop : D.edist u x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle
      lift D.edist u x to ℕ using htop with d hd
      have hlt_add : (i : ℕ∞) < (d : ℕ∞) + 1 := h.trans_le (hd ▸ hstep)
      have hdeq : d = i := by
        have h1 : d ≤ i := Nat.cast_le.mp hle
        have h2 : i < d + 1 := by exact_mod_cast hlt_add
        omega
      refine ⟨x, ?_, hd.symm.trans (congrArg Nat.cast hdeq)⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u x q)

/-- In a strongly connected finite digraph, every distance layer `D.distLayer u i` with
`i ≤ D.ecc u` is nonempty. -/
theorem IsStronglyConnected.distLayer_nonempty_of_le_ecc [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {u : V} {i : ℕ} (hi : i ≤ D.ecc u) :
    (D.distLayer u i).Nonempty := by
  obtain ⟨v, hv⟩ := hD.exists_dist_eq_ecc u
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact ⟨v, (hD.mem_distLayer_iff_dist).mpr hv⟩
  · obtain ⟨p, _, _⟩ := hD.exists_isPath_length_eq_dist u v
    have hlt' : (i : ℕ∞) < D.edist u v := by
      rw [← hD.natCast_dist_eq_edist, hv]
      exact Nat.cast_lt.mpr hlt
    obtain ⟨w, _, hw⟩ := exists_mem_vertices_distLayer_of_edist_gt hlt' p
    exact ⟨w, hw⟩

/-- A digraph is `1`-vertex-strong if and only if its vertex type is nontrivial and `D` is strongly
connected (`Digraph.IsStronglyConnected`). -/
theorem isVertexStrong_one_iff_nontrivial_and_isStronglyConnected {D : Digraph V} :
    TauCeti.IsVertexStrong D.AdjHom 1 ↔ Nontrivial V ∧ D.IsStronglyConnected :=
  Digraph.isVertexStrong_one_iff

/-- Every `k`-vertex-strong digraph with `1 ≤ k` has a nontrivial vertex type, is strongly
connected, and satisfies `(k : ℕ∞) < ENat.card V`. -/
theorem isStronglyConnected_of_isVertexStrong {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : TauCeti.IsVertexStrong D.AdjHom k) :
    Nontrivial V ∧ D.IsStronglyConnected ∧ (k : ℕ∞) < ENat.card V :=
  ⟨(isVertexStrong_one_iff_nontrivial_and_isStronglyConnected.mp (h.anti hk)).1,
    (isVertexStrong_one_iff_nontrivial_and_isStronglyConnected.mp (h.anti hk)).2,
    h.lt_card⟩

/-- **Layer-size lower bound in `k`-vertex-strong digraphs**: every intermediate distance layer
`1 ≤ i < D.ecc u` of a `k`-vertex-strong finite digraph (`1 ≤ k`) contains at least `k` vertices. -/
theorem le_ncard_distLayer_of_isVertexStrong [Finite V] {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsVertexStrong D.AdjHom k) (hk : 1 ≤ k) (u : V) {i : ℕ} (hi1 : 1 ≤ i)
    (hilt : i < D.ecc u) : k ≤ (D.distLayer u i).ncard := by
  classical
  have := Fintype.ofFinite V
  have hD : D.IsStronglyConnected := (isStronglyConnected_of_isVertexStrong hk h).2.1
  obtain ⟨v, hv⟩ := hD.exists_dist_eq_ecc u
  by_contra! hlt
  let X : Finset V := (D.distLayer u i).toFinset
  have hXcard : #X < k := by
    simpa [X, Set.ncard_eq_toFinset_card'] using hlt
  have huX : u ∉ X := by
    simp only [X, Set.mem_toFinset, hD.mem_distLayer_iff_dist, dist_self]
    omega
  have hvX : v ∉ X := by
    simp only [X, Set.mem_toFinset, hD.mem_distLayer_iff_dist, hv]
    omega
  obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp (h.reachableAvoiding hXcard huX hvX)
  have hed : (i : ℕ∞) < D.edist u v := by
    rw [← hD.natCast_dist_eq_edist, hv]
    exact Nat.cast_lt.mpr hilt
  obtain ⟨w, hwp, hwi⟩ := exists_mem_vertices_distLayer_of_edist_gt hed p
  exact hp w hwp (by simpa [X] using hwi)

/-- **Cardinality-diameter inequality for `k`-vertex-strong digraphs**: if `1 ≤ k` and `D` is
`k`-vertex-strong on a finite vertex type `V`, then `2 + k * (D.diam - 1) ≤ Fintype.card V`. -/
theorem two_add_mul_diam_sub_one_le_card_of_isVertexStrong [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : TauCeti.IsVertexStrong D.AdjHom k) :
    2 + k * (D.diam - 1) ≤ Fintype.card V := by
  obtain ⟨hnt, hD, _⟩ := isStronglyConnected_of_isVertexStrong hk h
  have : Nonempty V := hnt.to_nonempty
  obtain ⟨u, hu⟩ := hD.exists_ecc_eq_diam
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hdiam_pos : 1 ≤ D.diam :=
    Nat.succ_le_of_lt ((hD.dist_pos_of_ne hxy).trans_le (hD.dist_le_diam x y))
  have hsum := hD.sum_ncard_distLayer_eq_card u
  rw [hu] at hsum
  have h0 : (D.distLayer u 0).ncard = 1 := by simp [distLayer_zero]
  have htop : 1 ≤ (D.distLayer u D.diam).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (hD.distLayer_nonempty_of_le_ecc (hu.symm.le))
  have hsplit1 :
      ∑ i ∈ Finset.range (D.diam + 1), (D.distLayer u i).ncard =
        (∑ i ∈ Finset.range D.diam, (D.distLayer u i).ncard) + (D.distLayer u D.diam).ncard :=
    Finset.sum_range_succ _ D.diam
  obtain ⟨m, hm⟩ : ∃ m, D.diam = m + 1 := ⟨D.diam - 1, (Nat.sub_add_cancel hdiam_pos).symm⟩
  have hmid : 1 + k * m ≤ ∑ i ∈ Finset.range (m + 1), (D.distLayer u i).ncard := by
    rw [Finset.sum_range_succ']
    have hinner : k * m ≤ ∑ j ∈ Finset.range m, (D.distLayer u (j + 1)).ncard := by
      calc
        k * m = ∑ _j ∈ Finset.range m, k := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.range m, (D.distLayer u (j + 1)).ncard :=
          Finset.sum_le_sum fun j hj ↦
            le_ncard_distLayer_of_isVertexStrong h hk u (Nat.succ_pos j)
              (by
                rw [hu, hm]
                exact Nat.succ_lt_succ (Finset.mem_range.mp hj))
    rw [h0]
    omega
  rw [hm] at hsum hsplit1 htop ⊢
  simp only [Nat.add_sub_cancel]
  omega

/-- **Diameter upper bound for `k`-vertex-strong digraphs**: if `1 ≤ k` and `D` is `k`-vertex-strong
on a finite vertex type `V`, then `(D.diam : ℝ) ≤ (Fintype.card V + k - 2 : ℝ) / k`. -/
theorem diam_le_div_of_isVertexStrong [Fintype V] {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : TauCeti.IsVertexStrong D.AdjHom k) :
    (D.diam : ℝ) ≤ (Fintype.card V + k - 2 : ℝ) / k := by
  obtain ⟨hnt, hD, _⟩ := isStronglyConnected_of_isVertexStrong hk h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hdiam_pos : 1 ≤ D.diam :=
    Nat.succ_le_of_lt ((hD.dist_pos_of_ne hxy).trans_le (hD.dist_le_diam x y))
  have hnat := two_add_mul_diam_sub_one_le_card_of_isVertexStrong hk h
  have hreal : (2 : ℝ) + (k : ℝ) * ((D.diam : ℝ) - 1) ≤ Fintype.card V := by
    have hcast : ((2 + k * (D.diam - 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hdiam_pos, Nat.cast_one] at hcast
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hkpos]
  linarith

end DistLayersAndConnectivity

section Witnesses

private lemma cycleFinThree_ecc_eq_two : ∀ u : Fin 3, cycleFinThree.ecc u = 2 := by
  have hsc := isStronglyConnected_cycleFinThree
  have hd_step : ∀ u : Fin 3, cycleFinThree.dist u (u + 1) = 1 := fun u ↦
    hsc.dist_eq_one_of_adj_of_ne
      (by fin_cases u <;> simp [cycleFinThree_adj])
      (by fin_cases u <;> decide)
  have hd_two : ∀ u : Fin 3, cycleFinThree.dist u (u + 2) = 2 := fun u ↦ by
    refine le_antisymm ?_ ?_
    · calc
        cycleFinThree.dist u (u + 2)
            ≤ cycleFinThree.dist u (u + 1) + cycleFinThree.dist (u + 1) (u + 2) :=
          hsc.dist_triangle u (u + 1) (u + 2)
        _ = 1 + 1 := by
          have h2 : u + 2 = (u + 1) + 1 := by fin_cases u <;> rfl
          rw [hd_step u, h2, hd_step (u + 1)]
        _ = 2 := rfl
    · have hne0 : cycleFinThree.dist u (u + 2) ≠ 0 :=
        hsc.dist_eq_zero_iff.not.mpr (by fin_cases u <;> decide)
      have hne1 : cycleFinThree.dist u (u + 2) ≠ 1 := by
        intro h1
        have hadj := (hsc.dist_eq_one_iff.mp h1).1
        fin_cases u <;> simp [cycleFinThree_adj] at hadj
      omega
  intro u
  refine le_antisymm ?_ (hd_two u ▸ hsc.dist_le_ecc u (u + 2))
  rw [hsc.ecc_le_iff]
  intro v
  fin_cases u <;> fin_cases v
  · simp
  · exact (hd_step 0).le.trans (by decide)
  · exact (hd_two 0).le
  · exact (hd_two 1).le
  · simp
  · exact (hd_step 1).le.trans (by decide)
  · exact (hd_step 2).le.trans (by decide)
  · exact (hd_two 2).le
  · simp

/-- Nontrivial active witness on `Fin 3`: the directed 3-cycle `cycleFinThree` is `1`-vertex-strong
and satisfies `ecc u = 2` for every vertex, `diam = 2`, `radius = 2`, and
`averageEccentricity = 2`. -/
theorem cycleFinThree_metric_witness :
    TauCeti.IsVertexStrong cycleFinThree.AdjHom 1 ∧
      (∀ u : Fin 3, cycleFinThree.ecc u = 2) ∧
      cycleFinThree.diam = 2 ∧
      cycleFinThree.radius = 2 ∧
      cycleFinThree.averageEccentricity = 2 := by
  have hsc := isStronglyConnected_cycleFinThree
  have hecc := cycleFinThree_ecc_eq_two
  have hvs : TauCeti.IsVertexStrong cycleFinThree.AdjHom 1 :=
    isVertexStrong_one_iff_nontrivial_and_isStronglyConnected.mpr ⟨inferInstance, hsc⟩
  have hdiam : cycleFinThree.diam = 2 := by
    obtain ⟨u, hu⟩ := hsc.exists_ecc_eq_diam
    rw [← hu, hecc u]
  have hrad : cycleFinThree.radius = 2 := by
    refine le_antisymm (by simpa [hecc 0] using hsc.radius_le_ecc 0) ?_
    have herad : ((2 : ℕ) : ℕ∞) ≤ (cycleFinThree.radius : ℕ∞) := by
      rw [hsc.natCast_radius_eq_eradius]
      exact le_iInf fun u ↦ by rw [← hsc.natCast_ecc_eq_eccent u, hecc u]
    exact Nat.cast_le.mp herad
  have havec : cycleFinThree.averageEccentricity = 2 :=
    le_antisymm (by simpa [hdiam] using hsc.averageEccentricity_le_diam)
      (by simpa [hrad] using hsc.radius_le_averageEccentricity)
  exact ⟨hvs, hecc, hdiam, hrad, havec⟩

/-- Negative witness on the nontrivial carrier `Fin 3`: the empty digraph `⊥` is not strongly
connected and has extended diameter `⊤` (so its `ℕ`-valued `diam` takes the default value `0`). -/
theorem ediam_bot_fin_three :
    ¬ (⊥ : Digraph (Fin 3)).IsStronglyConnected ∧
      (⊥ : Digraph (Fin 3)).ediam = ⊤ ∧
      (⊥ : Digraph (Fin 3)).diam = 0 := by
  have hnsc : ¬ (⊥ : Digraph (Fin 3)).IsStronglyConnected :=
    not_isStronglyConnected_bot_of_nontrivial
  have hediam : (⊥ : Digraph (Fin 3)).ediam = ⊤ :=
    not_not.mp (isStronglyConnected_iff_ediam_ne_top.not.mp hnsc)
  exact ⟨hnsc, hediam, by simp [diam_def, hediam]⟩

end Witnesses

end Digraph
