module

public import PaperLib.GroupTheory.GeometricGroupTheory.CoarseBoundedness
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The Milnor--Schwarz Lemma for Transitive Graph Actions

This module establishes $0$-rough geodesicity of group word-metric spaces (`Group.WithWordDist`) and
connected simple-graph edge-path metric spaces (`SimpleGraph.WithGraphDist`), formalizes isometric
group actions on simple graphs (`SimpleGraph.IsIsometricAction`) together with the unit displacement
subset (`SimpleGraph.unitDisplacementSet`), and proves the combinatorial, topological, and
hyperbolic forms of the Milnor--Schwarz lemma for vertex-transitive graph actions.

## Main declarations

- `Group.isRoughlyGeodesicWith_zero_withWordDist`, `Group.instIsRoughlyGeodesicWithWordDist`:
  $0$-rough geodesicity of `(G, d_A)` for any generating subset $A \subseteq G$.
- `SimpleGraph.realDist`, `SimpleGraph.WithGraphDist`, `SimpleGraph.metricSpaceWithGraphDist`,
  `SimpleGraph.instMetricSpaceWithGraphDist`,
  `SimpleGraph.isRoughlyGeodesicWith_zero_withGraphDist`,
  `SimpleGraph.instIsRoughlyGeodesicWithGraphDist`: real edge-path distance and $0$-roughly geodesic
  metric space structure on connected simple graphs.
- `SimpleGraph.IsIsometricAction`, `SimpleGraph.mulActionIso`, `SimpleGraph.unitDisplacementSet`,
  `SimpleGraph.isIsometricAction_completeGraph_perm_fin2`,
  `SimpleGraph.not_isIsometricAction_singleEdge_perm_fin3`: isometric graph actions, bundled
  automorphisms, the unit displacement subset $S_{v_0}$, and `[Nontrivial]` witnesses.
- `SimpleGraph.exists_mem_unitDisplacementSet_pow_smul_eq`,
  `SimpleGraph.Connected.mem_unitDisplacementSet_pow_dist_succ`,
  `SimpleGraph.Connected.closure_unitDisplacementSet_eq_top`,
  `SimpleGraph.Connected.isSymmetricGeneratingSet_unitDisplacementSet`,
  `SimpleGraph.Connected.wordDist_unitDisplacementSet_sub_one_le_realDist`,
  `SimpleGraph.Connected.realDist_le_wordDist_unitDisplacementSet`,
  `SimpleGraph.isQuasiIsometry_orbit_unitDisplacementSet`: walk lifting, symmetric generation by
  $S_{v_0}$, exact two-sided orbit-distance bounds, and $(1, 1)$-quasi-isometry of the orbit map.
- `SimpleGraph.isQuasiIsometry_orbit_of_bounded`,
  `SimpleGraph.exists_isQuasiIsometry_orbit_of_bounded`,
  `SimpleGraph.isQuasiIsometric_withWordDist_of_bounded`,
  `SimpleGraph.exists_isQuasiIsometry_orbit_of_isCoarselyBoundedNhds`,
  `SimpleGraph.exists_isQuasiIsometry_orbit_of_separableSpace`,
  `SimpleGraph.exists_isQuasiIsometry_orbit_of_openSubgroup`,
  `SimpleGraph.isNonElementaryHyperbolic_withWordDist_iff_of_bounded`,
  `SimpleGraph.isNonElementaryHyperbolic_withWordDist_of_bounded`: combinatorial, Rosendal
  topological, and non-elementary Gromov hyperbolic Milnor--Schwarz theorems.

## References

* Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, *On a Subset Metric*,
  arXiv:2302.13433 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Group

section WordMetricRoughGeodesic

variable {G : Type*} [Group G]

/-- For any generating subset $A \subseteq G$ ($\langle A \rangle = G$), the word-metric space
`Group.WithWordDist A` is $0$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_zero_withWordDist {A : Set G} [Fact (Subgroup.closure A = ⊤)] :
    Metric.IsRoughlyGeodesicWith 0 (WithWordDist A) := by
  refine Metric.isRoughlyGeodesicWith_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩
  obtain ⟨γ, h0, hN, hγ⟩ := exists_isometric_geodesic_withWordDist x y
  refine ⟨wordLength A (x.toGroup⁻¹ * y.toGroup), γ, h0, hN, fun i j hij hjN ↦ ?_⟩
  rw [hγ i (hij.trans hjN) j hjN, abs_sub_comm (i : ℝ) (j : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), sub_self, abs_zero]

/-- For any generating subset $A \subseteq G$, `Group.WithWordDist A` is roughly geodesic. -/
instance instIsRoughlyGeodesicWithWordDist {A : Set G} [Fact (Subgroup.closure A = ⊤)] :
    Metric.IsRoughlyGeodesic (WithWordDist A) :=
  isRoughlyGeodesicWith_zero_withWordDist.isRoughlyGeodesic

end WordMetricRoughGeodesic

end Group

namespace SimpleGraph

section RealDist

variable {V : Type*} (Γ : SimpleGraph V)

/-- Real-valued edge-path distance $d_\Gamma(u, v) \in \mathbb{R}$ on a simple graph $\Gamma$,
equal to the shortest walk length `Γ.dist u v` when $u$ and $v$ are reachable and $0$ otherwise. -/
noncomputable def realDist (u v : V) : ℝ := (Γ.dist u v : ℝ)

/-- Definitional unfolding of `SimpleGraph.realDist`. -/
lemma realDist_def (u v : V) : Γ.realDist u v = (Γ.dist u v : ℝ) := rfl

/-- Self-distance under `SimpleGraph.realDist` vanishes. -/
@[simp, grind =] lemma realDist_self (u : V) : Γ.realDist u u = 0 := by simp [realDist_def]

/-- Symmetry of `SimpleGraph.realDist`. -/
lemma realDist_comm (u v : V) : Γ.realDist u v = Γ.realDist v u := by
  simp only [realDist_def, dist_comm]

/-- Nonnegativity of `SimpleGraph.realDist`. -/
lemma realDist_nonneg (u v : V) : 0 ≤ Γ.realDist u v := Nat.cast_nonneg _

variable {Γ}

/-- Unreachable vertices have default real edge-path distance $0$. -/
lemma realDist_eq_zero_of_not_reachable {u v : V} (h : ¬ Γ.Reachable u v) : Γ.realDist u v = 0 := by
  simp [realDist_def, dist_eq_zero_of_not_reachable h]

/-- Real edge-path distance equals $1$ if and only if the vertices are adjacent. -/
@[simp] lemma realDist_eq_one_iff_adj {u v : V} : Γ.realDist u v = 1 ↔ Γ.Adj u v := by
  rw [realDist_def, Nat.cast_eq_one, dist_eq_one_iff_adj]

/-- For reachable vertices, `SimpleGraph.realDist` vanishes if and only if the vertices coincide. -/
protected theorem Reachable.realDist_eq_zero_iff {u v : V} (hr : Γ.Reachable u v) :
    Γ.realDist u v = 0 ↔ u = v := by
  rw [realDist_def, Nat.cast_eq_zero, hr.dist_eq_zero_iff]

/-- Triangle inequality for `SimpleGraph.realDist` on a connected simple graph. -/
protected theorem Connected.realDist_triangle (hconn : Γ.Connected) (u v w : V) :
    Γ.realDist u w ≤ Γ.realDist u v + Γ.realDist v w := by
  simp only [realDist_def]; exact_mod_cast hconn.dist_triangle (u := u) (v := v) (w := w)

/-- On a connected simple graph, `SimpleGraph.realDist` vanishes if and only if the vertices
coincide. -/
protected theorem Connected.realDist_eq_zero_iff (hconn : Γ.Connected) {u v : V} :
    Γ.realDist u v = 0 ↔ u = v := (hconn u v).realDist_eq_zero_iff

end RealDist

section WithGraphDistCarrier

variable {V : Type*}

/-- Type copy of $V$ carrying the edge-path metric of a connected simple graph $\Gamma$. -/
@[ext] structure WithGraphDist (Γ : SimpleGraph V) where
  /-- Wraps a vertex $v \in V$ in `SimpleGraph.WithGraphDist Γ`. -/
  ofVert ::
  /-- Extracts the underlying vertex in $V$. -/
  toVert : V

/-- Unwrapping `WithGraphDist.ofVert v` recovers $v$. -/
@[simp] lemma WithGraphDist.toVert_ofVert {Γ : SimpleGraph V} (v : V) :
    (WithGraphDist.ofVert (Γ := Γ) v).toVert = v := rfl

/-- Re-wrapping `x.toVert` in `SimpleGraph.WithGraphDist Γ` recovers `x`. -/
@[simp] lemma WithGraphDist.ofVert_toVert {Γ : SimpleGraph V} (x : Γ.WithGraphDist) :
    WithGraphDist.ofVert x.toVert = x := rfl

/-- `SimpleGraph.WithGraphDist Γ` inherits `Inhabited` from $V$. -/
instance instInhabitedWithGraphDist (Γ : SimpleGraph V) [Inhabited V] :
    Inhabited Γ.WithGraphDist := ⟨.ofVert default⟩

/-- `SimpleGraph.WithGraphDist Γ` inherits `Nontrivial` from $V$. -/
instance instNontrivialWithGraphDist (Γ : SimpleGraph V) [Nontrivial V] :
    Nontrivial Γ.WithGraphDist := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  exact ⟨.ofVert u, .ofVert v, fun h ↦ hne (congrArg WithGraphDist.toVert h)⟩

end WithGraphDistCarrier

section WithGraphDistMetric

variable {V : Type*} {Γ : SimpleGraph V}

/-- Explicit `MetricSpace` structure on `SimpleGraph.WithGraphDist Γ` for a connected graph
$\Gamma$. -/
@[instance_reducible]
noncomputable def metricSpaceWithGraphDist (hconn : Γ.Connected) :
    MetricSpace Γ.WithGraphDist where
  dist x y := Γ.realDist x.toVert y.toVert
  dist_self x := Γ.realDist_self x.toVert
  dist_comm x y := Γ.realDist_comm x.toVert y.toVert
  dist_triangle x y z := hconn.realDist_triangle x.toVert y.toVert z.toVert
  eq_of_dist_eq_zero h := WithGraphDist.ext (hconn.realDist_eq_zero_iff.mp h)

/-- Typeclass `MetricSpace` instance on `SimpleGraph.WithGraphDist Γ` under `[Fact Γ.Connected]`. -/
noncomputable instance instMetricSpaceWithGraphDist [hconn : Fact Γ.Connected] :
    MetricSpace Γ.WithGraphDist :=
  metricSpaceWithGraphDist hconn.out

/-- Distance in `SimpleGraph.WithGraphDist Γ` evaluates `SimpleGraph.realDist` on underlying
vertices. -/
@[simp, grind =] lemma dist_withGraphDist [Fact Γ.Connected] (x y : Γ.WithGraphDist) :
    Dist.dist x y = Γ.realDist x.toVert y.toVert := rfl

private lemma dist_getVert_add_le (hconn : Γ.Connected) {u v : V} (p : Γ.Walk u v) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ p.length → Γ.dist (p.getVert i) (p.getVert (i + k)) ≤ k
  | 0, _ => by simp
  | k + 1, hik => by
    have hadj : Γ.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) :=
      p.adj_getVert_succ (by omega)
    have htri := hconn.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    have h1 : Γ.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    have ih := dist_getVert_add_le hconn p i k (by omega)
    rw [← Nat.add_assoc]; omega

/-- For any connected simple graph $\Gamma$, `(V, d_Γ)` (`SimpleGraph.WithGraphDist Γ`) is
$0$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_zero_withGraphDist [hconn : Fact Γ.Connected] :
    Metric.IsRoughlyGeodesicWith 0 Γ.WithGraphDist := by
  refine Metric.isRoughlyGeodesicWith_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist x.toVert y.toVert
  refine ⟨p.length, fun i ↦ .ofVert (p.getVert i), by ext; exact p.getVert_zero,
    by ext; exact p.getVert_length, fun i j hij hjN ↦ ?_⟩
  have h_0i : Γ.dist x.toVert (p.getVert i) ≤ i := by
    simpa [p.getVert_zero] using dist_getVert_add_le hconn.out p 0 i (by simpa using hij.trans hjN)
  have h_ij : Γ.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have h := dist_getVert_add_le hconn.out p i (j - i) (by omega)
    rwa [Nat.add_sub_of_le hij] at h
  have h_jN : Γ.dist (p.getVert j) y.toVert ≤ p.length - j := by
    have h := dist_getVert_add_le hconn.out p j (p.length - j) (by omega)
    rwa [Nat.add_sub_of_le hjN, p.getVert_length] at h
  have htri₁ := hconn.out.dist_triangle (u := x.toVert) (v := p.getVert i) (w := y.toVert)
  have htri₂ := hconn.out.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := y.toVert)
  have heq : Γ.dist (p.getVert i) (p.getVert j) = j - i := by omega
  dsimp only
  rw [dist_withGraphDist, realDist_def, heq, Nat.cast_sub hij, sub_self, abs_zero]

/-- Every connected simple graph defines a roughly geodesic metric space `Γ.WithGraphDist`. -/
instance instIsRoughlyGeodesicWithGraphDist [Fact Γ.Connected] :
    Metric.IsRoughlyGeodesic Γ.WithGraphDist :=
  isRoughlyGeodesicWith_zero_withGraphDist.isRoughlyGeodesic

end WithGraphDistMetric

section IsometricActionAndUnitBall

variable {V : Type*} (Γ : SimpleGraph V)

/-- A group $G$ acting on $V$ acts isometrically (by graph automorphisms) on $\Gamma$ if every
$g \in G$ preserves and reflects adjacency: $g \cdot u \sim_\Gamma g \cdot v \iff u \sim_\Gamma v$
for all $u, v \in V$. -/
class IsIsometricAction (G : Type*) [Group G] [MulAction G V] : Prop where
  /-- Adjacency invariance under left scalar action of $G$ on $V$. -/
  adj_smul_iff : ∀ (g : G) {u v : V}, Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v

/-- Logical characterization of `SimpleGraph.IsIsometricAction`. -/
@[simp, grind =]
theorem isIsometricAction_iff {G : Type*} [Group G] [MulAction G V] :
    Γ.IsIsometricAction G ↔ ∀ (g : G) {u v : V}, Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v :=
  ⟨fun h ↦ h.adj_smul_iff, fun h ↦ ⟨h⟩⟩

/-- Adjacency invariance under an isometric group action on a simple graph. -/
@[simp, grind =]
theorem adj_smul {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] (g : G) (u v : V) :
    Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v :=
  IsIsometricAction.adj_smul_iff g

/-- Bundled graph automorphism $\Gamma \simeq_g \Gamma$ induced by $g \in G$ under an isometric
graph action. -/
def mulActionIso {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] (g : G) :
    Γ ≃g Γ where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_rel_iff' := IsIsometricAction.adj_smul_iff g

/-- Definitional unfolding of `SimpleGraph.mulActionIso`. -/
lemma mulActionIso_def {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] (g : G) :
    Γ.mulActionIso g =
      { toFun := (g • ·), invFun := (g⁻¹ • ·), left_inv := inv_smul_smul g,
        right_inv := smul_inv_smul g, map_rel_iff' := IsIsometricAction.adj_smul_iff g } := rfl

/-- Evaluation of `SimpleGraph.mulActionIso` on a vertex. -/
@[simp, grind =]
lemma mulActionIso_apply {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (g : G) (v : V) : Γ.mulActionIso g v = g • v := rfl

/-- Inverse of `SimpleGraph.mulActionIso g` equals `SimpleGraph.mulActionIso g⁻¹`. -/
@[simp, grind =]
lemma mulActionIso_symm {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] (g : G) :
    (Γ.mulActionIso g).symm = Γ.mulActionIso g⁻¹ := by ext v; rfl

/-- The identity group element acts as the identity graph automorphism. -/
@[simp, grind =]
lemma mulActionIso_one {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] :
    Γ.mulActionIso (1 : G) = Iso.refl := by ext v; simp

/-- Group multiplication corresponds to composition of graph automorphisms. -/
@[simp, grind =]
lemma mulActionIso_mul {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G] (g h : G) :
    Γ.mulActionIso (g * h) = (Γ.mulActionIso h).trans (Γ.mulActionIso g) := by
  ext v; exact mul_smul g h v

/-- Pushing a walk forward along `(Γ.mulActionIso g).toHom` preserves walk length. -/
@[simp]
theorem length_map_mulActionIso {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (g : G) {u v : V} (p : Γ.Walk u v) : (p.map (Γ.mulActionIso g).toHom).length = p.length :=
  p.length_map _

/-- Reachability invariance under an isometric group action on $\Gamma$. -/
@[simp, grind =]
theorem reachable_smul_iff {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (g : G) {u v : V} : Γ.Reachable (g • u) (g • v) ↔ Γ.Reachable u v :=
  ⟨fun ⟨p⟩ ↦ ⟨(p.map (Γ.mulActionIso g⁻¹).toHom).copy (inv_smul_smul g u) (inv_smul_smul g v)⟩,
    fun ⟨p⟩ ↦ ⟨p.map (Γ.mulActionIso g).toHom⟩⟩

/-- Invariance of integer-valued graph distance `SimpleGraph.dist` under an isometric action. -/
@[simp, grind =]
theorem dist_smul {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (g : G) (u v : V) : Γ.dist (g • u) (g • v) = Γ.dist u v :=
  (Γ.mulActionIso g).dist_eq u v

/-- Invariance of real-valued graph distance `SimpleGraph.realDist` under an isometric action. -/
@[simp, grind =]
theorem realDist_smul {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (g : G) (u v : V) : Γ.realDist (g • u) (g • v) = Γ.realDist u v := by
  simp [realDist_def]

/-- Under `[Fact Γ.Connected]`, every $g \in G$ acts by an isometry of `Γ.WithGraphDist`. -/
theorem isometry_withGraphDist_smul {G : Type*} [Group G] [MulAction G V] [Fact Γ.Connected]
    [Γ.IsIsometricAction G] (g : G) :
    Isometry (fun x : Γ.WithGraphDist ↦ WithGraphDist.ofVert (Γ := Γ) (g • x.toVert)) :=
  Isometry.of_dist_eq fun x y ↦ by simp

/-- The unit displacement subset
$S_{v_0} = \{ g \in G \mid \mathrm{Reachable}_\Gamma(v_0, g \cdot v_0) \wedge
d_\Gamma(v_0, g \cdot v_0) \le 1 \}$ associated to a base vertex $v_0 \in V$. -/
def unitDisplacementSet (G : Type*) [Group G] [MulAction G V] (v₀ : V) : Set G :=
  {g : G | Γ.Reachable v₀ (g • v₀) ∧ Γ.realDist v₀ (g • v₀) ≤ 1}

/-- Equational unfolding of `SimpleGraph.unitDisplacementSet`. -/
lemma unitDisplacementSet_def (G : Type*) [Group G] [MulAction G V] (v₀ : V) :
    Γ.unitDisplacementSet G v₀ =
      {g : G | Γ.Reachable v₀ (g • v₀) ∧ Γ.realDist v₀ (g • v₀) ≤ 1} := rfl

/-- Membership characterization for `SimpleGraph.unitDisplacementSet`. -/
@[simp, grind =]
lemma mem_unitDisplacementSet_iff {G : Type*} [Group G] [MulAction G V] {v₀ : V} {g : G} :
    g ∈ Γ.unitDisplacementSet G v₀ ↔ Γ.Reachable v₀ (g • v₀) ∧ Γ.realDist v₀ (g • v₀) ≤ 1 :=
  Iff.rfl

/-- An element $g \in G$ lies in $S_{v_0}$ if and only if $g \cdot v_0 = v_0$ or
$v_0 \sim_\Gamma g \cdot v_0$. -/
theorem mem_unitDisplacementSet_iff_eq_or_adj {G : Type*} [Group G] [MulAction G V] {v₀ : V}
    {g : G} : g ∈ Γ.unitDisplacementSet G v₀ ↔ g • v₀ = v₀ ∨ Γ.Adj v₀ (g • v₀) := by
  rw [mem_unitDisplacementSet_iff, realDist_def]
  refine ⟨fun ⟨hr, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hd : Γ.dist v₀ (g • v₀) ≤ 1 := by exact_mod_cast hle
    by_cases heq : g • v₀ = v₀
    · exact Or.inl heq
    · refine Or.inr (by_contra fun hnadj ↦ ?_)
      have hgt := hr.one_lt_dist_of_ne_of_not_adj (Ne.symm heq) hnadj
      omega
  · rcases h with heq | hadj
    · rw [heq]; exact ⟨Reachable.refl v₀, by simp⟩
    · exact ⟨hadj.reachable, by simp [dist_eq_one_iff_adj.mpr hadj]⟩

/-- On a connected graph $\Gamma$, $g \in S_{v_0}$ holds iff $d_\Gamma(v_0, g \cdot v_0) \le 1$. -/
protected theorem Connected.mem_unitDisplacementSet_iff_realDist_le_one {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {G : Type*} [Group G] [MulAction G V] {v₀ : V} {g : G} :
    g ∈ Γ.unitDisplacementSet G v₀ ↔ Γ.realDist v₀ (g • v₀) ≤ 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hconn v₀ (g • v₀), h⟩⟩

/-- On a connected graph $\Gamma$, $g \in S_{v_0}$ holds iff
$\mathrm{dist}_\Gamma(v_0, g \cdot v_0) \le 1$. -/
protected theorem Connected.mem_unitDisplacementSet_iff_dist_le_one {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {G : Type*} [Group G] [MulAction G V] {v₀ : V} {g : G} :
    g ∈ Γ.unitDisplacementSet G v₀ ↔ Γ.dist v₀ (g • v₀) ≤ 1 := by
  rw [hconn.mem_unitDisplacementSet_iff_realDist_le_one, realDist_def, Nat.cast_le_one]

/-- The point stabilizer $\mathrm{Stab}_G(v_0)$ is contained in $S_{v_0}$. -/
theorem stabilizer_subset_unitDisplacementSet {G : Type*} [Group G] [MulAction G V] (v₀ : V) :
    (MulAction.stabilizer G v₀ : Set G) ⊆ Γ.unitDisplacementSet G v₀ :=
  fun _ hg ↦ (Γ.mem_unitDisplacementSet_iff_eq_or_adj).mpr (Or.inl hg)

/-- The group identity $1 \in G$ lies in $S_{v_0}$. -/
theorem one_mem_unitDisplacementSet {G : Type*} [Group G] [MulAction G V] (v₀ : V) :
    (1 : G) ∈ Γ.unitDisplacementSet G v₀ :=
  Γ.stabilizer_subset_unitDisplacementSet v₀ (Subgroup.one_mem _)

/-- Inversion closure of $S_{v_0}$ under an isometric graph action. -/
theorem inv_mem_unitDisplacementSet {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    {v₀ : V} {g : G} (hg : g ∈ Γ.unitDisplacementSet G v₀) :
    g⁻¹ ∈ Γ.unitDisplacementSet G v₀ := by
  rcases (Γ.mem_unitDisplacementSet_iff_eq_or_adj).mp hg with heq | hadj
  · exact (Γ.mem_unitDisplacementSet_iff_eq_or_adj).mpr (Or.inl (inv_smul_eq_iff.mpr heq.symm))
  · refine (Γ.mem_unitDisplacementSet_iff_eq_or_adj).mpr (Or.inr ?_)
    have h := (Γ.adj_smul g⁻¹ (g • v₀) v₀).mpr hadj.symm
    rwa [inv_smul_smul] at h

/-- Under an isometric graph action, $S_{v_0}^{-1} = S_{v_0}$. -/
@[simp]
theorem inv_unitDisplacementSet {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (v₀ : V) : (Γ.unitDisplacementSet G v₀)⁻¹ = Γ.unitDisplacementSet G v₀ := by
  ext g
  exact ⟨fun hg ↦ inv_inv g ▸ Γ.inv_mem_unitDisplacementSet (Set.mem_inv.mp hg),
    fun hg ↦ Set.mem_inv.mpr (Γ.inv_mem_unitDisplacementSet hg)⟩

/-- Under an isometric graph action, $\widetilde{S_{v_0}} = S_{v_0}$. -/
@[simp]
theorem symmUnit_unitDisplacementSet {G : Type*} [Group G] [MulAction G V] [Γ.IsIsometricAction G]
    (v₀ : V) : Group.symmUnit (Γ.unitDisplacementSet G v₀) = Γ.unitDisplacementSet G v₀ := by
  ext g
  rw [Group.mem_symmUnit_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim
    (fun hinv ↦ inv_inv g ▸ Γ.inv_mem_unitDisplacementSet hinv)
    (fun h1 ↦ h1 ▸ Γ.one_mem_unitDisplacementSet v₀), fun h ↦ Or.inl h⟩

end IsometricActionAndUnitBall

section ActionWitnesses

/-- Every permutation group `Equiv.Perm V` acts by graph automorphisms on `completeGraph V`. -/
instance instIsIsometricActionCompleteGraphPerm (V : Type*) :
    (completeGraph V).IsIsometricAction (Equiv.Perm V) where
  adj_smul_iff _ := by simp [completeGraph_eq_top]

/-- Positive `[Nontrivial]` witness: $\mathrm{Sym}(2)$ acts by graph automorphisms on $K_2$. -/
theorem isIsometricAction_completeGraph_perm_fin2 :
    (completeGraph (Fin 2)).IsIsometricAction (Equiv.Perm (Fin 2)) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: $\mathrm{Sym}(3)$ does not act by graph automorphisms on the
single-edge graph on $\{0, 1, 2\}$ with sole edge $\{0, 1\}$. -/
theorem not_isIsometricAction_singleEdge_perm_fin3 :
    ¬ (fromEdgeSet {s((0 : Fin 3), 1)}).IsIsometricAction (Equiv.Perm (Fin 3)) := by
  intro hAct
  let Γ₃ : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), 1)}
  have : Γ₃.IsIsometricAction (Equiv.Perm (Fin 3)) := hAct
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hadj01 : Γ₃.Adj 0 1 := by simp [Γ₃, fromEdgeSet_adj]
  have hadj_img : Γ₃.Adj (σ • (0 : Fin 3)) (σ • (1 : Fin 3)) := (Γ₃.adj_smul σ 0 1).mpr hadj01
  have h0 : σ • (0 : Fin 3) = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h1 : σ • (1 : Fin 3) = 2 := Equiv.swap_apply_left 1 2
  rw [h0, h1] at hadj_img
  have hmem : s((0 : Fin 3), 2) = s((0 : Fin 3), 1) := by
    simpa [Γ₃, fromEdgeSet_adj] using hadj_img.1
  exact absurd hmem (by decide)

end ActionWitnesses

section MilnorSchwarz

variable {V G : Type*} [Group G] [MulAction G V]

/-- Walk lifting along a transitive isometric graph action: for every walk $p$ from $u$ to $w$ in
$\Gamma$ and every $g_u \in G$ with $g_u \cdot v_0 = u$, there exists $h \in S_{v_0}^{|p|}$ such
that $(g_u h) \cdot v_0 = w$. -/
theorem exists_mem_unitDisplacementSet_pow_smul_eq {Γ : SimpleGraph V} [Γ.IsIsometricAction G]
    [MulAction.IsPretransitive G V] (v₀ : V) {u w : V} (p : Γ.Walk u w) {g_u : G}
    (hgu : g_u • v₀ = u) :
    ∃ h ∈ Γ.unitDisplacementSet G v₀ ^ p.length, (g_u * h) • v₀ = w := by
  induction p generalizing g_u with
  | nil => exact ⟨1, by simp, by simpa using hgu⟩
  | @cons u u' w hadj q ih =>
    obtain ⟨s, hs⟩ := MulAction.exists_smul_eq G v₀ (g_u⁻¹ • u')
    have hgus : (g_u * s) • v₀ = u' := by rw [mul_smul, hs, smul_inv_smul]
    have hadj_s : Γ.Adj v₀ (s • v₀) :=
      (Γ.adj_smul g_u v₀ (s • v₀)).mp (by rwa [hgu, ← mul_smul, hgus])
    have hs_mem : s ∈ Γ.unitDisplacementSet G v₀ :=
      (Γ.mem_unitDisplacementSet_iff_eq_or_adj).mpr (Or.inr hadj_s)
    obtain ⟨h', hh', hwh'⟩ := ih hgus
    refine ⟨s * h', ?_, by rwa [← mul_assoc]⟩
    rw [Walk.length_cons, pow_succ']
    exact Set.mul_mem_mul hs_mem hh'

/-- Every $g \in G$ belongs to $S_{v_0}^{\mathrm{dist}_\Gamma(v_0, g \cdot v_0) + 1}$ when $G$
acts transitively by automorphisms on a connected graph $\Gamma$. -/
protected theorem Connected.mem_unitDisplacementSet_pow_dist_succ {Γ : SimpleGraph V}
    (hconn : Γ.Connected) [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V)
    (g : G) : g ∈ Γ.unitDisplacementSet G v₀ ^ (Γ.dist v₀ (g • v₀) + 1) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ (g • v₀)
  obtain ⟨h, hh, hhv⟩ := exists_mem_unitDisplacementSet_pow_smul_eq v₀ p (one_smul G v₀)
  rw [one_mul] at hhv
  have hstab : h⁻¹ * g ∈ Γ.unitDisplacementSet G v₀ := by
    refine Γ.stabilizer_subset_unitDisplacementSet v₀ ?_
    change (h⁻¹ * g) • v₀ = v₀
    rw [mul_smul, ← hhv, inv_smul_smul]
  have hprod : h * (h⁻¹ * g) ∈ Γ.unitDisplacementSet G v₀ ^ (p.length + 1) := by
    rw [pow_succ]; exact Set.mul_mem_mul hh hstab
  simpa only [mul_inv_cancel_left, hp] using hprod

/-- Under a transitive isometric action on a connected graph $\Gamma$, $S_{v_0}$ generates $G$. -/
protected theorem Connected.closure_unitDisplacementSet_eq_top {Γ : SimpleGraph V}
    (hconn : Γ.Connected) [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) :
    Subgroup.closure (Γ.unitDisplacementSet G v₀) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ Group.mem_closure_iff_exists_mem_symmUnit_pow.mpr ?_
  refine ⟨Γ.dist v₀ (g • v₀) + 1, ?_⟩
  exact Set.pow_subset_pow_left (Group.subset_symmUnit _)
    (hconn.mem_unitDisplacementSet_pow_dist_succ v₀ g)

/-- Under a transitive isometric action on a connected graph $\Gamma$, $S_{v_0}$ is a symmetric
generating set of $G$. -/
protected theorem Connected.isSymmetricGeneratingSet_unitDisplacementSet {Γ : SimpleGraph V}
    (hconn : Γ.Connected) [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) :
    Group.IsSymmetricGeneratingSet (Γ.unitDisplacementSet G v₀) :=
  Group.isSymmetricGeneratingSet_iff.mpr
    ⟨Γ.inv_unitDisplacementSet v₀, hconn.closure_unitDisplacementSet_eq_top v₀⟩

/-- `Fact (Subgroup.closure S_{v₀} = ⊤)` instance for `Group.WithWordDist` synthesis. -/
instance instFactClosureUnitDisplacementSetEqTop {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
    [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) :
    Fact (Subgroup.closure (Γ.unitDisplacementSet G v₀) = ⊤) :=
  ⟨hconn.out.closure_unitDisplacementSet_eq_top v₀⟩

private lemma dist_smul_le_of_mem_unitDisplacementSet_pow {Γ : SimpleGraph V} (hconn : Γ.Connected)
    [Γ.IsIsometricAction G] (v₀ : V) :
    ∀ {k : ℕ} {g : G}, g ∈ Γ.unitDisplacementSet G v₀ ^ k → Γ.dist v₀ (g • v₀) ≤ k
  | 0, _, hg => by rw [pow_zero, Set.mem_one] at hg; simp [hg]
  | k + 1, _, hg => by
    rw [pow_succ] at hg
    rcases Set.mem_mul.mp hg with ⟨a, ha, s, hs, rfl⟩
    have hs1 : Γ.dist v₀ (s • v₀) ≤ 1 := (hconn.mem_unitDisplacementSet_iff_dist_le_one).mp hs
    have htri := hconn.dist_triangle (u := v₀) (v := a • v₀) (w := (a * s) • v₀)
    have hstep : Γ.dist (a • v₀) ((a * s) • v₀) = Γ.dist v₀ (s • v₀) := by
      rw [mul_smul, Γ.dist_smul]
    have ih := dist_smul_le_of_mem_unitDisplacementSet_pow hconn v₀ ha
    omega

/-- Lower displacement bound: $d_{S_{v_0}}(x, y) - 1 \le d_\Gamma(x \cdot v_0, y \cdot v_0)$ for
all $x, y \in G$. -/
protected theorem Connected.wordDist_unitDisplacementSet_sub_one_le_realDist {Γ : SimpleGraph V}
    (hconn : Γ.Connected) [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V)
    (x y : G) :
    Group.wordDist (Γ.unitDisplacementSet G v₀) x y - 1 ≤ Γ.realDist (x • v₀) (y • v₀) := by
  have hmem := Set.pow_subset_pow_left (Group.subset_symmUnit _)
    (hconn.mem_unitDisplacementSet_pow_dist_succ v₀ (x⁻¹ * y))
  have hlen : Group.wordLength (Γ.unitDisplacementSet G v₀) (x⁻¹ * y) ≤
      Γ.dist v₀ ((x⁻¹ * y) • v₀) + 1 :=
    Group.wordLength_le_of_mem_symmUnit_pow hmem
  have hd_eq : Γ.dist v₀ ((x⁻¹ * y) • v₀) = Γ.dist (x • v₀) (y • v₀) := by
    rw [← Γ.dist_smul x v₀ ((x⁻¹ * y) • v₀), ← mul_smul, mul_inv_cancel_left]
  rw [hd_eq] at hlen
  have hreal : (Group.wordLength (Γ.unitDisplacementSet G v₀) (x⁻¹ * y) : ℝ) ≤
      (Γ.dist (x • v₀) (y • v₀) : ℝ) + 1 := by exact_mod_cast hlen
  rw [Group.wordDist_def, realDist_def]; linarith

/-- Upper displacement bound: $d_\Gamma(x \cdot v_0, y \cdot v_0) \le d_{S_{v_0}}(x, y)$ for all
$x, y \in G$. -/
protected theorem Connected.realDist_le_wordDist_unitDisplacementSet {Γ : SimpleGraph V}
    (hconn : Γ.Connected) [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V)
    (x y : G) :
    Γ.realDist (x • v₀) (y • v₀) ≤ Group.wordDist (Γ.unitDisplacementSet G v₀) x y := by
  let S := Γ.unitDisplacementSet G v₀
  have hmem : x⁻¹ * y ∈ S ^ Group.wordLength S (x⁻¹ * y) := by
    simpa only [S, Γ.symmUnit_unitDisplacementSet v₀] using
      Group.mem_symmUnit_pow_wordLength (hconn.closure_unitDisplacementSet_eq_top v₀) (x⁻¹ * y)
  have hd : Γ.dist v₀ ((x⁻¹ * y) • v₀) ≤ Group.wordLength S (x⁻¹ * y) :=
    dist_smul_le_of_mem_unitDisplacementSet_pow hconn v₀ hmem
  have hd_eq : Γ.dist (x • v₀) (y • v₀) = Γ.dist v₀ ((x⁻¹ * y) • v₀) := by
    rw [← Γ.dist_smul x v₀ ((x⁻¹ * y) • v₀), ← mul_smul, mul_inv_cancel_left]
  rw [realDist_def, Group.wordDist_def, hd_eq]
  exact_mod_cast hd

/-- Combinatorial unit-ball Milnor--Schwarz lemma: the orbit map $g \mapsto g \cdot v_0$ is a
$(1, 1)$-quasi-isometry from `(G, d_{S_{v_0}})` onto `(V, d_Γ)`. -/
theorem isQuasiIsometry_orbit_unitDisplacementSet {Γ : SimpleGraph V} [hconn : Fact Γ.Connected]
    [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) :
    Metric.IsQuasiIsometry 1 1
      (fun x : Group.WithWordDist (Γ.unitDisplacementSet G v₀) ↦
        WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) := by
  refine Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩, fun w ↦ ?_⟩
  · simp only [Group.dist_withWordDist, dist_withGraphDist, inv_one, one_mul]
    exact ⟨hconn.out.wordDist_unitDisplacementSet_sub_one_le_realDist v₀ x.toGroup x'.toGroup,
      (hconn.out.realDist_le_wordDist_unitDisplacementSet v₀ x.toGroup x'.toGroup).trans
        (by linarith)⟩
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G v₀ w.toVert
    exact ⟨.ofGroup g, by simp [hg]⟩

/-- Quantitative Milnor--Schwarz lemma for a generating set $B \subseteq G$ mutually word-bounded
with $S_{v_0}$: if $B \subseteq \widetilde{S_{v_0}}^m$ and $S_{v_0} \subseteq \widetilde{B}^n$,
the orbit map `(G, d_B) → (V, d_Γ)` is a $(\max(\max(m, n), 1), 1)$-quasi-isometry. -/
theorem isQuasiIsometry_orbit_of_bounded {Γ : SimpleGraph V} [Fact Γ.Connected]
    [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) {B : Set G}
    [Fact (Subgroup.closure B = ⊤)] {m n : ℕ}
    (hBS : B ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ m)
    (hSB : Γ.unitDisplacementSet G v₀ ⊆ Group.symmUnit B ^ n) :
    Metric.IsQuasiIsometry ((max (max m n) 1 : ℕ) : ℝ) 1
      (fun x : Group.WithWordDist B ↦ WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) := by
  have h_id := Group.isQuasiIsometry_withWordDist_of_bounded hBS hSB
  have h_orb := isQuasiIsometry_orbit_unitDisplacementSet (Γ := Γ) (G := G) v₀
  have h_emb := h_orb.isQuasiIsometricEmbedding.comp h_id.isQuasiIsometricEmbedding
  rw [mul_one, mul_zero, zero_add] at h_emb
  refine Metric.isQuasiIsometry_iff.mpr ⟨h_emb, fun w ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G v₀ w.toVert
  exact ⟨.ofGroup g, by simp [hg]⟩

/-- Existential Milnor--Schwarz quasi-isometry for any generating set $B \subseteq G$ mutually
word-bounded with $S_{v_0}$. -/
theorem exists_isQuasiIsometry_orbit_of_bounded {Γ : SimpleGraph V} [Fact Γ.Connected]
    [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) {B : Set G}
    [Fact (Subgroup.closure B = ⊤)] {m n : ℕ}
    (hBS : B ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ m)
    (hSB : Γ.unitDisplacementSet G v₀ ⊆ Group.symmUnit B ^ n) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : Group.WithWordDist B ↦ WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) :=
  ⟨_, _, isQuasiIsometry_orbit_of_bounded v₀ hBS hSB⟩

/-- Under mutual word-boundedness between $B$ and $S_{v_0}$, `(G, d_B)` and `(V, d_Γ)` are
quasi-isometric. -/
theorem isQuasiIsometric_withWordDist_of_bounded {Γ : SimpleGraph V} [Fact Γ.Connected]
    [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V) {B : Set G}
    [Fact (Subgroup.closure B = ⊤)] {m n : ℕ}
    (hBS : B ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ m)
    (hSB : Γ.unitDisplacementSet G v₀ ⊆ Group.symmUnit B ^ n) :
    Metric.IsQuasiIsometric (Group.WithWordDist B) Γ.WithGraphDist :=
  (isQuasiIsometry_orbit_of_bounded v₀ hBS hSB).isQuasiIsometric

/-- Topological Milnor--Schwarz lemma (neighborhood word-bounded form): if $S_{v_0}$ and $B$ are
neighborhood word-bounded and $\widetilde{S_{v_0}}^{m_S}, \widetilde{B}^{m_B} \in \mathcal{N}(1)$,
then the orbit map `(G, d_B) → (V, d_Γ)` is a quasi-isometry. -/
theorem exists_isQuasiIsometry_orbit_of_isCoarselyBoundedNhds {Γ : SimpleGraph V}
    [hconn : Fact Γ.Connected] [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V]
    [TopologicalSpace G] (v₀ : V) {B : Set G} [hB : Fact (Subgroup.closure B = ⊤)] {mS mB : ℕ}
    (hS_cb : Group.IsCoarselyBoundedNhds (Γ.unitDisplacementSet G v₀))
    (hB_cb : Group.IsCoarselyBoundedNhds B)
    (hS_nhds : Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ mS ∈ nhds (1 : G))
    (hB_nhds : Group.symmUnit B ^ mB ∈ nhds (1 : G)) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : Group.WithWordDist B ↦ WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) := by
  rw [Group.symmUnit_def] at hS_nhds hB_nhds
  obtain ⟨m, hBS⟩ := hB_cb.exists_subset_symmUnit_pow
    (hconn.out.closure_unitDisplacementSet_eq_top v₀) hS_nhds
  obtain ⟨n, hSB⟩ := hS_cb.exists_subset_symmUnit_pow hB.out hB_nhds
  rw [← Group.symmUnit_def] at hBS hSB
  exact exists_isQuasiIsometry_orbit_of_bounded v₀ hBS hSB

/-- Rosendal Milnor--Schwarz lemma on separable topological groups: if $\mathrm{Stab}_G(v_0) \in
\mathcal{N}(1)$, $\widetilde{B}^{m_B} \in \mathcal{N}(1)$, and $S_{v_0}$ and $B$ are coarsely
bounded, then the orbit map `(G, d_B) → (V, d_Γ)` is a quasi-isometry. -/
theorem exists_isQuasiIsometry_orbit_of_separableSpace {Γ : SimpleGraph V}
    [Fact Γ.Connected] [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G]
    (v₀ : V) {B : Set G} [Fact (Subgroup.closure B = ⊤)] {mB : ℕ}
    (hS_cb : Group.IsCoarselyBounded (Γ.unitDisplacementSet G v₀))
    (hB_cb : Group.IsCoarselyBounded B)
    (hStab : (MulAction.stabilizer G v₀ : Set G) ∈ nhds (1 : G))
    (hB_nhds : Group.symmUnit B ^ mB ∈ nhds (1 : G)) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : Group.WithWordDist B ↦ WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) := by
  have hS_nhds : Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ 1 ∈ nhds (1 : G) := by
    rw [pow_one]
    exact Filter.mem_of_superset hStab
      ((Γ.stabilizer_subset_unitDisplacementSet v₀).trans (Group.subset_symmUnit _))
  exact exists_isQuasiIsometry_orbit_of_isCoarselyBoundedNhds v₀
    hS_cb.isCoarselyBoundedNhds hB_cb.isCoarselyBoundedNhds hS_nhds hB_nhds

/-- Topological Milnor--Schwarz lemma (open-subgroup form): if $S_{v_0}$ and $B$ are coarsely
bounded and $\widetilde{S_{v_0}}^{m_S}, \widetilde{B}^{m_B}$ contain open subgroups of $G$, then
the orbit map `(G, d_B) → (V, d_Γ)` is a quasi-isometry. -/
theorem exists_isQuasiIsometry_orbit_of_openSubgroup {Γ : SimpleGraph V}
    [hconn : Fact Γ.Connected] [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V]
    [TopologicalSpace G] (v₀ : V) {B : Set G} [hB : Fact (Subgroup.closure B = ⊤)]
    {mS mB : ℕ} {HS HB : Subgroup G}
    (hS_cb : Group.IsCoarselyBounded (Γ.unitDisplacementSet G v₀))
    (hB_cb : Group.IsCoarselyBounded B)
    (hHS_open : IsOpen (HS : Set G)) (hHB_open : IsOpen (HB : Set G))
    (hHS_sub : (HS : Set G) ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ mS)
    (hHB_sub : (HB : Set G) ⊆ Group.symmUnit B ^ mB) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : Group.WithWordDist B ↦ WithGraphDist.ofVert (Γ := Γ) (x.toGroup • v₀)) := by
  rw [Group.symmUnit_def] at hHS_sub hHB_sub
  obtain ⟨m, hBS⟩ := hB_cb.exists_subset_symmUnit_pow_of_openSubgroup hHS_open
    (hconn.out.closure_unitDisplacementSet_eq_top v₀) hHS_sub
  obtain ⟨n, hSB⟩ := hS_cb.exists_subset_symmUnit_pow_of_openSubgroup hHB_open hB.out hHB_sub
  rw [← Group.symmUnit_def] at hBS hSB
  exact exists_isQuasiIsometry_orbit_of_bounded v₀ hBS hSB

/-- Non-elementary Gromov hyperbolicity equivalence across a Milnor--Schwarz quasi-isometry: under
mutual word-boundedness between $B$ and $S_{v_0}$, `(G, d_B)` is non-elementarily Gromov hyperbolic
if and only if `(V, d_Γ)` is non-elementarily Gromov hyperbolic. -/
theorem isNonElementaryHyperbolic_withWordDist_iff_of_bounded {Γ : SimpleGraph V}
    [Fact Γ.Connected] [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V)
    {B : Set G} [Fact (Subgroup.closure B = ⊤)] {m n : ℕ}
    (hBS : B ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ m)
    (hSB : Γ.unitDisplacementSet G v₀ ⊆ Group.symmUnit B ^ n) :
    Metric.IsNonElementaryHyperbolic (Group.WithWordDist B) ↔
      Metric.IsNonElementaryHyperbolic Γ.WithGraphDist :=
  (isQuasiIsometric_withWordDist_of_bounded v₀ hBS hSB).isNonElementaryHyperbolic_iff

/-- Pullback of non-elementary Gromov hyperbolicity from `(V, d_Γ)` to `(G, d_B)` under mutual
word-boundedness between $B$ and $S_{v_0}$. -/
theorem isNonElementaryHyperbolic_withWordDist_of_bounded {Γ : SimpleGraph V}
    [Fact Γ.Connected] [Γ.IsIsometricAction G] [MulAction.IsPretransitive G V] (v₀ : V)
    {B : Set G} [Fact (Subgroup.closure B = ⊤)] {m n : ℕ}
    (hBS : B ⊆ Group.symmUnit (Γ.unitDisplacementSet G v₀) ^ m)
    (hSB : Γ.unitDisplacementSet G v₀ ⊆ Group.symmUnit B ^ n)
    [hHyp : Metric.IsNonElementaryHyperbolic Γ.WithGraphDist] :
    Metric.IsNonElementaryHyperbolic (Group.WithWordDist B) :=
  (isNonElementaryHyperbolic_withWordDist_iff_of_bounded v₀ hBS hSB).mpr hHyp

end MilnorSchwarz

end SimpleGraph

end
