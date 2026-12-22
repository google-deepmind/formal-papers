module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Bond and Site Percolation on Graphs, Random-Graph Bridge, and Embedding Monotonicity

Specializing Bernoulli product measures
(`PaperLib.Probability.Percolation.BernoulliProduct` and
`PaperLib.Probability.Percolation.CorrelationInequality`) to simple undirected graphs
`SimpleGraph V`, this module develops the canonical bond and site percolation models, countable
measurability, Tonelli extended-real susceptibility identities, parameter monotonicity, boundary
evaluations at $p = 0$ and $p = 1$, the complete-graph bridge to `SimpleGraph.binomialRandom`,
and the complete-graph pushforward bridge to binomial random graphs.

## Main declarations

- `SimpleGraph.bondMeasure`, `SimpleGraph.bondOpenGraph`, `SimpleGraph.bondCluster`,
  `SimpleGraph.bondConnEvent`, `SimpleGraph.bondInfClusterEvent`,
  `SimpleGraph.bondGlobalInfEvent`, `SimpleGraph.bondTwoPoint`,
  `SimpleGraph.bondSusceptibility`, `SimpleGraph.bondTheta`, `SimpleGraph.bondCritProb`:
  canonical bond percolation model on `G.edgeSet → Bool`.
- `SimpleGraph.siteMeasure`, `SimpleGraph.siteOpenGraph`, `SimpleGraph.siteCluster`,
  `SimpleGraph.siteConnEvent`, `SimpleGraph.siteInfClusterEvent`,
  `SimpleGraph.siteGlobalInfEvent`, `SimpleGraph.siteTwoPoint`,
  `SimpleGraph.siteSusceptibility`, `SimpleGraph.siteTheta`, `SimpleGraph.siteCritProb`:
  canonical site percolation model on `V → Bool`.
- `SimpleGraph.lintegral_encard_bondCluster`, `SimpleGraph.lintegral_encard_siteCluster`,
  `SimpleGraph.map_bondOpenGraph_top`: Tonelli cluster-size identities and the binomial random
  graph bridge.

## References

* Hesam Nikpey, Jungyeol Kim, Xingran Chen, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group
  Testing With Correlation Under Edge-Faulty Graphs*, arXiv:2202.02467 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Bond and site percolation carriers, open subgraphs, clusters, and percolation functions -/

private lemma sSup_image_unitInterval_mem_Icc (S : Set unitInterval) :
    sSup ((Subtype.val : unitInterval → ℝ) '' S) ∈ Set.Icc (0 : ℝ) 1 := by
  set I := (Subtype.val : unitInterval → ℝ) '' S
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, Real.sSup_empty]
    exact ⟨le_rfl, zero_le_one⟩
  · have hI' := hI
    obtain ⟨_, ⟨q, hq, rfl⟩⟩ := hI
    exact ⟨q.property.1.trans (le_csSup (bddAbove_Icc.mono
        (Subtype.coe_image_subset _ _)) ⟨q, hq, rfl⟩),
      csSup_le hI' (by rintro _ ⟨r, _, rfl⟩; exact r.property.2)⟩

private lemma sSup_image_unitInterval_eq_one {P : unitInterval → Prop} (hP : ∀ q, P q) :
    sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | P q}) = 1 := by
  rw [show (Subtype.val : unitInterval → ℝ) '' {q | P q} = Set.Icc (0 : ℝ) 1 from
    Set.ext fun x ↦ ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.property, fun hx ↦ ⟨⟨x, hx⟩, hP _, rfl⟩⟩,
    csSup_Icc zero_le_one]

section BondDefinitions

variable {V : Type*} (G : SimpleGraph V)

/-- Homogeneous bond percolation measure $\mathbb{P}_{G, p}^{\mathrm{bond}}$ on
`G.edgeSet → Bool`. -/
noncomputable def bondMeasure (p : unitInterval) : Measure (G.edgeSet → Bool) :=
  bernoulliHomMeasure G.edgeSet p

/-- Definitional expansion of `bondMeasure`. -/
theorem bondMeasure_def (p : unitInterval) :
    G.bondMeasure p = bernoulliHomMeasure G.edgeSet p := rfl

/-- Every homogeneous bond percolation measure is a probability measure. -/
instance instIsProbabilityMeasureBondMeasure (p : unitInterval) :
    IsProbabilityMeasure (G.bondMeasure p) := by
  rw [bondMeasure_def]; infer_instance

/-- Spanning open bond subgraph $G_\omega^{\mathrm{bond}}$ retaining edges marked `true`. -/
def bondOpenGraph (ω : G.edgeSet → Bool) : SimpleGraph V :=
  ⟨fun u v ↦ ∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = true,
    ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩,
    ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩⟩

/-- Definitional expansion of `bondOpenGraph`. -/
theorem bondOpenGraph_def (ω : G.edgeSet → Bool) :
    G.bondOpenGraph ω =
      ⟨fun u v ↦ ∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = true,
        ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩,
        ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩⟩ := rfl

/-- Adjacency characterization in the open bond subgraph `G.bondOpenGraph ω`. -/
@[simp, grind =]
theorem bondOpenGraph_adj (ω : G.edgeSet → Bool) (u v : V) :
    (G.bondOpenGraph ω).Adj u v ↔
      ∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = true := Iff.rfl

/-- Every open bond subgraph is a spanning subgraph of $G$. -/
theorem bondOpenGraph_le (ω : G.edgeSet → Bool) : G.bondOpenGraph ω ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Edge-set characterization of the open bond subgraph `G.bondOpenGraph ω`. -/
@[simp]
theorem bondOpenGraph_edgeSet (ω : G.edgeSet → Bool) :
    (G.bondOpenGraph ω).edgeSet = {e : Sym2 V | ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true} := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e; simp

/-- When all edges are closed (`false`), `G.bondOpenGraph` is the empty graph `⊥`. -/
@[simp]
theorem bondOpenGraph_false : G.bondOpenGraph (fun _ ↦ false) = ⊥ := by
  ext u v; simp

/-- When all edges are open (`true`), `G.bondOpenGraph` equals the ambient graph $G$. -/
@[simp]
theorem bondOpenGraph_true : G.bondOpenGraph (fun _ ↦ true) = G := by
  ext u v; simp

/-- `bondOpenGraph` is monotone with respect to the pointwise order on edge configurations. -/
theorem bondOpenGraph_mono : Monotone G.bondOpenGraph :=
  fun _ _ hle _ _ ⟨h, hω⟩ ↦ ⟨h, Bool.le_iff_imp.mp (hle _) hω⟩

/-- Open bond cluster $C_\omega^{\mathrm{bond}}(v)$ of $v \in V$ in configuration $\omega$. -/
def bondCluster (ω : G.edgeSet → Bool) (v : V) : Set V :=
  {u | (G.bondOpenGraph ω).Reachable v u}

/-- Definitional expansion of `bondCluster`. -/
theorem bondCluster_def (ω : G.edgeSet → Bool) (v : V) :
    G.bondCluster ω v = {u : V | (G.bondOpenGraph ω).Reachable v u} := rfl

/-- Membership characterization of the open bond cluster `G.bondCluster ω v`. -/
@[simp, grind =]
theorem mem_bondCluster (ω : G.edgeSet → Bool) (v u : V) :
    u ∈ G.bondCluster ω v ↔ (G.bondOpenGraph ω).Reachable v u := Iff.rfl

/-- Every vertex belongs to its own open bond cluster. -/
theorem self_mem_bondCluster (ω : G.edgeSet → Bool) (v : V) : v ∈ G.bondCluster ω v :=
  Reachable.refl v

/-- Open bond clusters grow monotonically with the edge configuration. -/
theorem bondCluster_mono (v : V) : Monotone (fun ω ↦ G.bondCluster ω v) :=
  fun _ _ hle _ hu ↦ Reachable.mono (G.bondOpenGraph_mono hle) hu

/-- Two-point bond connectivity event $\{u \xleftrightarrow{\mathrm{bond}} v\}_G$. -/
def bondConnEvent (u v : V) : Set (G.edgeSet → Bool) :=
  {ω | (G.bondOpenGraph ω).Reachable u v}

/-- Definitional expansion of `bondConnEvent`. -/
theorem bondConnEvent_def (u v : V) :
    G.bondConnEvent u v = {ω | (G.bondOpenGraph ω).Reachable u v} := rfl

/-- Membership characterization of `G.bondConnEvent u v`. -/
@[simp, grind =]
theorem mem_bondConnEvent (u v : V) (ω : G.edgeSet → Bool) :
    ω ∈ G.bondConnEvent u v ↔ (G.bondOpenGraph ω).Reachable u v := Iff.rfl

/-- Local infinite bond-cluster event $\{\lvert C^{\mathrm{bond}}(v) \rvert = \infty\}$. -/
def bondInfClusterEvent (v : V) : Set (G.edgeSet → Bool) :=
  {ω | (G.bondCluster ω v).Infinite}

/-- Definitional expansion of `bondInfClusterEvent`. -/
theorem bondInfClusterEvent_def (v : V) :
    G.bondInfClusterEvent v = {ω | (G.bondCluster ω v).Infinite} := rfl

/-- Membership characterization of `G.bondInfClusterEvent v`. -/
@[simp, grind =]
theorem mem_bondInfClusterEvent (v : V) (ω : G.edgeSet → Bool) :
    ω ∈ G.bondInfClusterEvent v ↔ (G.bondCluster ω v).Infinite := Iff.rfl

/-- Global infinite bond-cluster event $\mathcal{I}_G^{\mathrm{bond}}$. -/
def bondGlobalInfEvent : Set (G.edgeSet → Bool) :=
  {ω | ∃ v : V, (G.bondCluster ω v).Infinite}

/-- Definitional expansion of `bondGlobalInfEvent`. -/
theorem bondGlobalInfEvent_def :
    G.bondGlobalInfEvent = {ω | ∃ v : V, (G.bondCluster ω v).Infinite} := rfl

/-- Membership characterization of `G.bondGlobalInfEvent`. -/
@[simp, grind =]
theorem mem_bondGlobalInfEvent (ω : G.edgeSet → Bool) :
    ω ∈ G.bondGlobalInfEvent ↔ ∃ v : V, (G.bondCluster ω v).Infinite := Iff.rfl

/-- Two-point bond connectivity function $\tau_{G, p}^{\mathrm{bond}}(u, v) \in [0, 1]$. -/
noncomputable def bondTwoPoint (p : unitInterval) (u v : V) : ℝ :=
  (G.bondMeasure p).real (G.bondConnEvent u v)

/-- Definitional expansion of `bondTwoPoint`. -/
theorem bondTwoPoint_def (p : unitInterval) (u v : V) :
    G.bondTwoPoint p u v = (G.bondMeasure p).real (G.bondConnEvent u v) := rfl

/-- Every vertex is connected to itself with probability $1$ in bond percolation. -/
@[simp]
theorem bondTwoPoint_self (p : unitInterval) (v : V) : G.bondTwoPoint p v v = 1 := by
  simp [bondTwoPoint_def, show G.bondConnEvent v v = Set.univ from Set.ext fun _ ↦ by simp]

/-- Extended-real bond susceptibility $\chi_{G, p}^{\mathrm{bond}}(v) \in [1, \infty]$. -/
noncomputable def bondSusceptibility (p : unitInterval) (v : V) : ℝ≥0∞ :=
  ∑' u : V, ENNReal.ofReal (G.bondTwoPoint p v u)

/-- Definitional expansion of `bondSusceptibility`. -/
theorem bondSusceptibility_def (p : unitInterval) (v : V) :
    G.bondSusceptibility p v = ∑' u : V, ENNReal.ofReal (G.bondTwoPoint p v u) := rfl

/-- `bondSusceptibility` equals the `ℝ≥0∞` series of `bondMeasure` two-point masses. -/
theorem bondSusceptibility_eq_tsum_measure (p : unitInterval) (v : V) :
    G.bondSusceptibility p v = ∑' u : V, G.bondMeasure p (G.bondConnEvent v u) :=
  tsum_congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Local bond percolation probability $\theta_G^{\mathrm{bond}}(p, v) \in [0, 1]$. -/
noncomputable def bondTheta (p : unitInterval) (v : V) : ℝ :=
  (G.bondMeasure p).real (G.bondInfClusterEvent v)

/-- Definitional expansion of `bondTheta`. -/
theorem bondTheta_def (p : unitInterval) (v : V) :
    G.bondTheta p v = (G.bondMeasure p).real (G.bondInfClusterEvent v) := rfl

/-- Bond critical probability $\sup\{q \in [0, 1] \mid \theta_G^{\mathrm{bond}}(q, v) = 0\}$. -/
noncomputable def bondCritProb (v : V) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.bondTheta q v = 0})

/-- Definitional expansion of `bondCritProb`. -/
theorem bondCritProb_def (v : V) :
    G.bondCritProb v =
      sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.bondTheta q v = 0}) := rfl

/-- The subcritical parameter set for `bondCritProb` is bounded above by $1$. -/
theorem bddAbove_image_bondTheta_eq_zero (v : V) :
    BddAbove ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.bondTheta q v = 0}) :=
  bddAbove_Icc.mono (Subtype.coe_image_subset _ _)

/-- The supercritical parameter set for `bondCritProb` is bounded below by $0$. -/
theorem bddBelow_image_bondTheta_pos (v : V) :
    BddBelow ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | 0 < G.bondTheta q v}) :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact q.property.1⟩

/-- For every graph $G$ and vertex $v$, $p_c^{\mathrm{bond}}(G, v) \in [0, 1]$. -/
theorem bondCritProb_mem_Icc (v : V) : G.bondCritProb v ∈ Set.Icc (0 : ℝ) 1 :=
  sSup_image_unitInterval_mem_Icc _

end BondDefinitions

section SiteDefinitions

/-- Homogeneous site percolation measure $\mathbb{P}_{G, p}^{\mathrm{site}}$ on `V → Bool`. -/
noncomputable def siteMeasure {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    Measure (V → Bool) :=
  let _ := G
  bernoulliHomMeasure V p

variable {V : Type*} (G : SimpleGraph V)

/-- Definitional expansion of `siteMeasure`. -/
theorem siteMeasure_def (p : unitInterval) :
    G.siteMeasure p = bernoulliHomMeasure V p := rfl

/-- Every homogeneous site percolation measure is a probability measure. -/
instance instIsProbabilityMeasureSiteMeasure (p : unitInterval) :
    IsProbabilityMeasure (G.siteMeasure p) := by
  rw [siteMeasure_def]; infer_instance

/-- Spanning open site subgraph $G_\sigma^{\mathrm{site}}$ retaining edges with open endpoints. -/
def siteOpenGraph (σ : V → Bool) : SimpleGraph V :=
  ⟨fun u v ↦ G.Adj u v ∧ σ u = true ∧ σ v = true,
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
    ⟨fun v h ↦ G.loopless.irrefl v h.1⟩⟩

/-- Definitional expansion of `siteOpenGraph`. -/
theorem siteOpenGraph_def (σ : V → Bool) :
    G.siteOpenGraph σ =
      ⟨fun u v ↦ G.Adj u v ∧ σ u = true ∧ σ v = true,
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
        ⟨fun v h ↦ G.loopless.irrefl v h.1⟩⟩ := rfl

/-- Adjacency characterization in the open site subgraph `G.siteOpenGraph σ`. -/
@[simp, grind =]
theorem siteOpenGraph_adj (σ : V → Bool) (u v : V) :
    (G.siteOpenGraph σ).Adj u v ↔ G.Adj u v ∧ σ u = true ∧ σ v = true := Iff.rfl

private lemma siteOpenGraph_le (σ : V → Bool) : G.siteOpenGraph σ ≤ G :=
  fun _ _ h ↦ h.1

/-- When all vertices are open (`true`), `G.siteOpenGraph` equals the ambient graph $G$. -/
@[simp]
theorem siteOpenGraph_true : G.siteOpenGraph (fun _ ↦ true) = G := by
  ext; simp

/-- `siteOpenGraph` is monotone with respect to the pointwise order on vertex configurations. -/
theorem siteOpenGraph_mono : Monotone G.siteOpenGraph :=
  fun _ _ hle u v ⟨h, hu, hv⟩ ↦
    ⟨h, Bool.le_iff_imp.mp (hle u) hu, Bool.le_iff_imp.mp (hle v) hv⟩

/-- Active open site cluster $C_\sigma^{\mathrm{site}}(v)$ of $v \in V$. -/
def siteCluster (σ : V → Bool) (v : V) : Set V :=
  {u : V | σ v = true ∧ (G.siteOpenGraph σ).Reachable v u}

/-- Definitional expansion of `siteCluster`. -/
theorem siteCluster_def (σ : V → Bool) (v : V) :
    G.siteCluster σ v = {u : V | σ v = true ∧ (G.siteOpenGraph σ).Reachable v u} := rfl

/-- Membership characterization of the open site cluster `G.siteCluster σ v`. -/
@[simp, grind =]
theorem mem_siteCluster (σ : V → Bool) (v u : V) :
    u ∈ G.siteCluster σ v ↔ σ v = true ∧ (G.siteOpenGraph σ).Reachable v u := Iff.rfl

/-- If vertex $v$ is closed (`σ v = false`), its open site cluster is empty. -/
@[simp]
theorem siteCluster_of_false {σ : V → Bool} {v : V} (hv : σ v = false) :
    G.siteCluster σ v = ∅ := by
  ext u; simp [hv]

private lemma walk_siteOpenGraph_true {σ : V → Bool} :
    ∀ {x y : V} (p : (G.siteOpenGraph σ).Walk x y), σ x = true → ∀ w ∈ p.support, σ w = true
  | _, _, .nil, hx, _, hw => (List.mem_singleton.mp hw) ▸ hx
  | _, _, .cons hadj q, _, w, hw =>
    (List.mem_cons.mp hw).elim (fun h ↦ h.symm ▸ hadj.2.1) (walk_siteOpenGraph_true q hadj.2.2 w)

private lemma siteOpenGraph_reachable_of_walk {σ : V → Bool} :
    ∀ {x y : V} (p : G.Walk x y),
      (∀ w ∈ p.support, σ w = true) → (G.siteOpenGraph σ).Reachable x y
  | _, _, .nil, _ => .refl _
  | _, _, .cons hadj q, hp => by
    have hq : ∀ w ∈ q.support, σ w = true :=
      fun w hw ↦ hp w (Walk.support_cons hadj q ▸ List.mem_cons_of_mem _ hw)
    exact (show (G.siteOpenGraph σ).Adj _ _ from
      ⟨hadj, hp _ (Walk.start_mem_support _), hq _ q.start_mem_support⟩).reachable.trans
      (siteOpenGraph_reachable_of_walk q hq)

/-- Every vertex belonging to `G.siteCluster σ v` is open (`σ u = true`). -/
theorem true_of_mem_siteCluster {σ : V → Bool} {v u : V} (h : u ∈ G.siteCluster σ v) :
    σ u = true := by
  rcases h with ⟨hv, ⟨p⟩⟩
  exact walk_siteOpenGraph_true G p hv u p.end_mem_support

/-- $u \in C_\sigma^{\mathrm{site}}(v)$ iff an open-vertex walk in $G$ connects $v$ to $u$. -/
theorem mem_siteCluster_iff_exists_walk (σ : V → Bool) (v u : V) :
    u ∈ G.siteCluster σ v ↔ ∃ p : G.Walk v u, ∀ w ∈ p.support, σ w = true :=
  ⟨fun ⟨hv, ⟨p⟩⟩ ↦ ⟨p.map (Hom.ofLE (G.siteOpenGraph_le σ)), fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hw)
    exact walk_siteOpenGraph_true G p hv z hz⟩,
    fun ⟨p, hp⟩ ↦ ⟨hp v p.start_mem_support, siteOpenGraph_reachable_of_walk G p hp⟩⟩

/-- Active site clusters grow monotonically with the vertex configuration. -/
theorem siteCluster_mono (v : V) : Monotone (fun σ ↦ G.siteCluster σ v) :=
  fun _ _ hle _ ⟨hv, hr⟩ ↦
    ⟨Bool.le_iff_imp.mp (hle v) hv, Reachable.mono (G.siteOpenGraph_mono hle) hr⟩

/-- Two-point site connectivity event $\{u \xleftrightarrow{\mathrm{site}} v\}_G$. -/
def siteConnEvent (u v : V) : Set (V → Bool) :=
  {σ | v ∈ G.siteCluster σ u}

/-- Definitional expansion of `siteConnEvent`. -/
theorem siteConnEvent_def (u v : V) :
    G.siteConnEvent u v = {σ | v ∈ G.siteCluster σ u} := rfl

/-- Membership characterization of `G.siteConnEvent u v`. -/
@[simp, grind =]
theorem mem_siteConnEvent (u v : V) (σ : V → Bool) :
    σ ∈ G.siteConnEvent u v ↔ σ u = true ∧ (G.siteOpenGraph σ).Reachable u v := Iff.rfl

/-- Local infinite site-cluster event $\{\lvert C^{\mathrm{site}}(v) \rvert = \infty\}$. -/
def siteInfClusterEvent (v : V) : Set (V → Bool) :=
  {σ | (G.siteCluster σ v).Infinite}

/-- Definitional expansion of `siteInfClusterEvent`. -/
theorem siteInfClusterEvent_def (v : V) :
    G.siteInfClusterEvent v = {σ | (G.siteCluster σ v).Infinite} := rfl

/-- Membership characterization of `G.siteInfClusterEvent v`. -/
@[simp, grind =]
theorem mem_siteInfClusterEvent (v : V) (σ : V → Bool) :
    σ ∈ G.siteInfClusterEvent v ↔ (G.siteCluster σ v).Infinite := Iff.rfl

/-- Global infinite site-cluster event $\mathcal{I}_G^{\mathrm{site}}$. -/
def siteGlobalInfEvent : Set (V → Bool) :=
  {σ | ∃ v : V, (G.siteCluster σ v).Infinite}

/-- Definitional expansion of `siteGlobalInfEvent`. -/
theorem siteGlobalInfEvent_def :
    G.siteGlobalInfEvent = {σ | ∃ v : V, (G.siteCluster σ v).Infinite} := rfl

/-- Membership characterization of `G.siteGlobalInfEvent`. -/
@[simp, grind =]
theorem mem_siteGlobalInfEvent (σ : V → Bool) :
    σ ∈ G.siteGlobalInfEvent ↔ ∃ v : V, (G.siteCluster σ v).Infinite := Iff.rfl

/-- Two-point site connectivity function $\tau_{G, p}^{\mathrm{site}}(u, v) \in [0, 1]$. -/
noncomputable def siteTwoPoint (p : unitInterval) (u v : V) : ℝ :=
  (G.siteMeasure p).real (G.siteConnEvent u v)

/-- Definitional expansion of `siteTwoPoint`. -/
theorem siteTwoPoint_def (p : unitInterval) (u v : V) :
    G.siteTwoPoint p u v = (G.siteMeasure p).real (G.siteConnEvent u v) := rfl

/-- Extended-real site susceptibility $\chi_{G, p}^{\mathrm{site}}(v) \in [0, \infty]$. -/
noncomputable def siteSusceptibility (p : unitInterval) (v : V) : ℝ≥0∞ :=
  ∑' u : V, ENNReal.ofReal (G.siteTwoPoint p v u)

/-- Definitional expansion of `siteSusceptibility`. -/
theorem siteSusceptibility_def (p : unitInterval) (v : V) :
    G.siteSusceptibility p v = ∑' u : V, ENNReal.ofReal (G.siteTwoPoint p v u) := rfl

/-- `siteSusceptibility` equals the `ℝ≥0∞` series of `siteMeasure` two-point masses. -/
theorem siteSusceptibility_eq_tsum_measure (p : unitInterval) (v : V) :
    G.siteSusceptibility p v = ∑' u : V, G.siteMeasure p (G.siteConnEvent v u) :=
  tsum_congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Local site percolation probability $\theta_G^{\mathrm{site}}(p, v) \in [0, 1]$. -/
noncomputable def siteTheta (p : unitInterval) (v : V) : ℝ :=
  (G.siteMeasure p).real (G.siteInfClusterEvent v)

/-- Definitional expansion of `siteTheta`. -/
theorem siteTheta_def (p : unitInterval) (v : V) :
    G.siteTheta p v = (G.siteMeasure p).real (G.siteInfClusterEvent v) := rfl

private lemma siteMeasure_zero_real_eq_zero {A : Set (V → Bool)} {w : V}
    (hsub : A ⊆ {σ : V → Bool | σ w = true}) :
    (G.siteMeasure 0).real A = 0 := by
  have hnull : G.siteMeasure 0 {σ : V → Bool | σ w = true} = 0 := by
    rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true]; simp
  rw [measureReal_def, Measure.mono_null hsub hnull, ENNReal.toReal_zero]

/-- At $p = 0$, the two-point site connectivity probability vanishes identically. -/
@[simp]
theorem siteTwoPoint_zero (u v : V) : G.siteTwoPoint 0 u v = 0 :=
  G.siteMeasure_zero_real_eq_zero fun _ h ↦ h.1

/-- At $p = 0$, the site susceptibility vanishes identically. -/
@[simp]
theorem siteSusceptibility_zero (v : V) : G.siteSusceptibility 0 v = 0 := by
  rw [siteSusceptibility_def]; simp

/-- At $p = 0$, the local site percolation probability vanishes. -/
@[simp]
theorem siteTheta_zero (v : V) : G.siteTheta 0 v = 0 :=
  G.siteMeasure_zero_real_eq_zero fun σ hσ ↦ by
    cases h : σ v
    exacts [False.elim (hσ (by simp [G.siteCluster_of_false h])), h]

/-- Site critical probability $\sup\{q \in [0, 1] \mid \theta_G^{\mathrm{site}}(q, v) = 0\}$. -/
noncomputable def siteCritProb (v : V) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.siteTheta q v = 0})

/-- Definitional expansion of `siteCritProb`. -/
theorem siteCritProb_def (v : V) :
    G.siteCritProb v =
      sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.siteTheta q v = 0}) := rfl

/-- The subcritical parameter set for `siteCritProb` is nonempty (containing $0$). -/
theorem nonempty_siteTheta_eq_zero (v : V) :
    {q : unitInterval | G.siteTheta q v = 0}.Nonempty :=
  ⟨0, G.siteTheta_zero v⟩

/-- The subcritical parameter set for `siteCritProb` is bounded above by $1$. -/
theorem bddAbove_image_siteTheta_eq_zero (v : V) :
    BddAbove ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.siteTheta q v = 0}) :=
  bddAbove_Icc.mono (Subtype.coe_image_subset _ _)

/-- For every graph $G$ and vertex $v$, $p_c^{\mathrm{site}}(G, v) \in [0, 1]$. -/
theorem siteCritProb_mem_Icc (v : V) : G.siteCritProb v ∈ Set.Icc (0 : ℝ) 1 :=
  sSup_image_unitInterval_mem_Icc _

end SiteDefinitions

/-! ### Monotonicity, boundary parameters, binomial random graph bridge, and graph embeddings -/

section UpperSetsAndFiniteCritProb

variable {V : Type*} (G : SimpleGraph V)

/-- Over an arbitrary vertex set, `bondConnEvent u v` is an upper set. -/
theorem isUpperSet_bondConnEvent (u v : V) : IsUpperSet (G.bondConnEvent u v) :=
  fun _ _ hle hω ↦ G.bondCluster_mono u hle hω

/-- Over an arbitrary vertex set, `bondInfClusterEvent v` is an upper set. -/
theorem isUpperSet_bondInfClusterEvent (v : V) : IsUpperSet (G.bondInfClusterEvent v) :=
  fun _ _ hle hω ↦ hω.mono (G.bondCluster_mono v hle)

/-- Over an arbitrary vertex set, `bondGlobalInfEvent` is an upper set. -/
theorem isUpperSet_bondGlobalInfEvent : IsUpperSet G.bondGlobalInfEvent :=
  fun _ _ hle ⟨v, hv⟩ ↦ ⟨v, hv.mono (G.bondCluster_mono v hle)⟩

/-- Over an arbitrary vertex set, `siteConnEvent u v` is an upper set. -/
theorem isUpperSet_siteConnEvent (u v : V) : IsUpperSet (G.siteConnEvent u v) :=
  fun _ _ hle hσ ↦ G.siteCluster_mono u hle hσ

/-- Over an arbitrary vertex set, `siteInfClusterEvent v` is an upper set. -/
theorem isUpperSet_siteInfClusterEvent (v : V) : IsUpperSet (G.siteInfClusterEvent v) :=
  fun _ _ hle hσ ↦ hσ.mono (G.siteCluster_mono v hle)

/-- Over an arbitrary vertex set, `siteGlobalInfEvent` is an upper set. -/
theorem isUpperSet_siteGlobalInfEvent : IsUpperSet G.siteGlobalInfEvent :=
  fun _ _ hle ⟨v, hv⟩ ↦ ⟨v, hv.mono (G.siteCluster_mono v hle)⟩

/-- If the connected component of $v$ in $G$ is finite, `bondTheta` vanishes for all $p$. -/
theorem bondTheta_eq_zero_of_finite_reachable {v : V} (hfin : {u : V | G.Reachable v u}.Finite)
    (p : unitInterval) : G.bondTheta p v = 0 := by
  have he : G.bondInfClusterEvent v = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
    hω (hfin.subset fun _ hu ↦ Reachable.mono (G.bondOpenGraph_le ω) hu)
  rw [bondTheta_def, he, measureReal_empty]

/-- If the connected component of $v$ in $G$ is finite, `siteTheta` vanishes for all $p$. -/
theorem siteTheta_eq_zero_of_finite_reachable {v : V} (hfin : {u : V | G.Reachable v u}.Finite)
    (p : unitInterval) : G.siteTheta p v = 0 := by
  have he : G.siteInfClusterEvent v = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ ↦
    hσ (hfin.subset fun _ hu ↦ Reachable.mono (G.siteOpenGraph_le σ) hu.2)
  rw [siteTheta_def, he, measureReal_empty]

/-- At $p = 1$, `bondTheta` vanishes when the connected component of $v$ in $G$ is finite. -/
theorem bondTheta_one_of_finite {v : V} (h : {u : V | G.Reachable v u}.Finite) :
    G.bondTheta 1 v = 0 :=
  G.bondTheta_eq_zero_of_finite_reachable h 1

/-- At $p = 1$, `siteTheta` vanishes when the connected component of $v$ in $G$ is finite. -/
theorem siteTheta_one_of_finite {v : V} (h : {u : V | G.Reachable v u}.Finite) :
    G.siteTheta 1 v = 0 :=
  G.siteTheta_eq_zero_of_finite_reachable h 1

/-- If the connected component of $v$ in $G$ is finite, then $p_c^{\mathrm{bond}}(G, v) = 1$. -/
theorem bondCritProb_eq_one_of_finite_reachable {v : V}
    (hfin : {u : V | G.Reachable v u}.Finite) : G.bondCritProb v = 1 :=
  sSup_image_unitInterval_eq_one (G.bondTheta_eq_zero_of_finite_reachable hfin)

/-- If the connected component of $v$ in $G$ is finite, then $p_c^{\mathrm{site}}(G, v) = 1$. -/
theorem siteCritProb_eq_one_of_finite_reachable {v : V}
    (hfin : {u : V | G.Reachable v u}.Finite) : G.siteCritProb v = 1 :=
  sSup_image_unitInterval_eq_one (G.siteTheta_eq_zero_of_finite_reachable hfin)

end UpperSetsAndFiniteCritProb

section FiniteGraphCritProb

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- On any finite graph $G$, the bond percolation probability `G.bondTheta p v` vanishes. -/
@[simp]
theorem bondTheta_eq_zero_of_finite (p : unitInterval) (v : V) : G.bondTheta p v = 0 :=
  G.bondTheta_eq_zero_of_finite_reachable (Set.toFinite _) p

/-- On any finite graph $G$, the site percolation probability `G.siteTheta p v` vanishes. -/
@[simp]
theorem siteTheta_eq_zero_of_finite (p : unitInterval) (v : V) : G.siteTheta p v = 0 :=
  G.siteTheta_eq_zero_of_finite_reachable (Set.toFinite _) p

/-- On any finite graph $G$, the bond critical probability `G.bondCritProb v` equals $1$. -/
@[simp]
theorem bondCritProb_eq_one_of_finite (v : V) : G.bondCritProb v = 1 :=
  G.bondCritProb_eq_one_of_finite_reachable (Set.toFinite _)

/-- On any finite graph $G$, the site critical probability `G.siteCritProb v` equals $1$. -/
@[simp]
theorem siteCritProb_eq_one_of_finite (v : V) : G.siteCritProb v = 1 :=
  G.siteCritProb_eq_one_of_finite_reachable (Set.toFinite _)

end FiniteGraphCritProb

section CountablePercolationTheory

private lemma reachable_of_fin_tuple {V : Type*} (H : SimpleGraph V) : ∀ (k : ℕ) {u v : V}
    (w : Fin (k + 1) → V), w 0 = u → w (Fin.last k) = v →
      (∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ)) → H.Reachable u v
  | 0, _, _, w, h0, hlast, _ => h0 ▸ hlast ▸ Reachable.refl (w 0)
  | k + 1, _, _, w, h0, hlast, hadj => (h0 ▸ (hadj 0).reachable).trans
      (reachable_of_fin_tuple H k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
        simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma reachable_iff_exists_fin_tuple {V : Type*} (H : SimpleGraph V) (u v : V) :
    H.Reachable u v ↔ ∃ (k : ℕ) (w : Fin (k + 1) → V),
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length, fun j ↦ by
    simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt⟩,
    fun ⟨k, w, h0, hlast, hadj⟩ ↦ reachable_of_fin_tuple H k w h0 hlast hadj⟩

private lemma measurableSet_reachable_of_adj {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    (H : Ω → SimpleGraph V) (hH : ∀ x y : V, MeasurableSet {ω : Ω | (H ω).Adj x y}) (u v : V) :
    MeasurableSet {ω : Ω | (H ω).Reachable u v} := by
  rw [show {ω : Ω | (H ω).Reachable u v} = ⋃ (k : ℕ) (w : Fin (k + 1) → V) (_ : w 0 = u)
      (_ : w (Fin.last k) = v), ⋂ j : Fin k, {ω : Ω | (H ω).Adj (w j.castSucc) (w j.succ)} by
    ext; simp only [Set.mem_ofPred_eq, reachable_iff_exists_fin_tuple, Set.mem_iUnion,
      Set.mem_iInter, exists_prop]]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iInter fun _ ↦ hH _ _

/-- Over a countable index set $V$, the event that $\{u : V \mid u \in C(\omega)\}$ is infinite is
measurable whenever each point-membership event $\{\omega \mid u \in C(\omega)\}$ is
measurable. -/
theorem measurableSet_infinite_of_forall_mem {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    {C : Ω → Set V} (hC : ∀ u : V, MeasurableSet {ω : Ω | u ∈ C ω}) :
    MeasurableSet {ω : Ω | (C ω).Infinite} := by
  obtain hfin | hinf := finite_or_infinite V
  · rw [show {ω : Ω | (C ω).Infinite} = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦
      h (Set.toFinite _)]; exact .empty
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := V)
    rw [show {ω : Ω | (C ω).Infinite} = ⋂ N : ℕ, ⋃ (m : ℕ) (_ : N ≤ m), {ω | e m ∈ C ω} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
      refine ⟨fun h N ↦ ?_, fun h hfinC ↦ ?_⟩
      · by_contra! hn; have hs : e ⁻¹' C ω ⊆ ↑(Finset.range N) := fun m hm ↦ by
          simpa using not_le.mp fun hNm ↦ hn m hNm hm
        exact h (((Finset.finite_toSet _).subset hs).image e |>.subset
          (by simp [e.surjective.image_preimage]))
      · classical let S : Finset ℕ := (hfinC.preimage e.injective.injOn).toFinset
        obtain ⟨m, hSm, hm⟩ := h (S.sup id + 1); exact (Nat.not_succ_le_self _)
          (hSm.trans (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hm)))]
    exact .iInter fun _ ↦ .iUnion fun m ↦ .iUnion fun _ ↦ hC (e m)

private lemma lintegral_encard_eq_tsum_measure {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    (μ : Measure Ω) {C : Ω → Set V} (hC : ∀ u : V, MeasurableSet {ω : Ω | u ∈ C ω}) :
    ∫⁻ ω, ((C ω).encard : ℝ≥0∞) ∂μ = ∑' u : V, μ {ω : Ω | u ∈ C ω} := by
  simp_rw [fun ω ↦ ((ENNReal.tsum_set_one (C ω)).symm.trans (tsum_subtype (C ω) 1)).trans
    (tsum_congr fun u ↦ by
      by_cases hu : u ∈ C ω <;> simp [hu] : _ = ∑' u : V, {ω' | u ∈ C ω'}.indicator 1 ω)]
  rw [lintegral_tsum fun u ↦ (measurable_one.indicator (hC u)).aemeasurable]
  exact tsum_congr fun u ↦ lintegral_indicator_one (hC u)

private lemma hom_real_eq_of_mem {ι : Type*} {p : unitInterval} {a : ι → Bool}
    (hp : bernoulliHomMeasure ι p = Measure.dirac a) {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (ha : a ∈ A) : (bernoulliHomMeasure ι p).real A = 1 := by
  rw [hp, measureReal_def, Measure.dirac_apply' a hA, Set.indicator_of_mem ha, Pi.one_apply,
    ENNReal.toReal_one]

private lemma hom_real_eq_of_notMem {ι : Type*} {p : unitInterval} {a : ι → Bool}
    (hp : bernoulliHomMeasure ι p = Measure.dirac a) {A : Set (ι → Bool)}
    (hA : MeasurableSet A) (ha : a ∉ A) : (bernoulliHomMeasure ι p).real A = 0 := by
  rw [hp, measureReal_def, Measure.dirac_apply' a hA, Set.indicator_of_notMem ha]
  exact ENNReal.toReal_zero

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- When the vertex set $V$ is countable, `G.edgeSet` is countable. -/
theorem countable_edgeSet : Countable G.edgeSet := inferInstance

/-- Over countable $V$, every two-point bond connectivity event is measurable. -/
theorem measurableSet_bondConnEvent (u v : V) : MeasurableSet (G.bondConnEvent u v) :=
  measurableSet_reachable_of_adj G.bondOpenGraph (fun x y ↦ by
    by_cases h : G.Adj x y
    · simp only [bondOpenGraph_adj, h, exists_true_left]
      exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
    · simp [h]) u v

/-- Over countable $V$, every local infinite bond-cluster event is measurable. -/
theorem measurableSet_bondInfClusterEvent (v : V) : MeasurableSet (G.bondInfClusterEvent v) :=
  measurableSet_infinite_of_forall_mem fun u ↦ G.measurableSet_bondConnEvent v u

/-- Over countable $V$, `bondGlobalInfEvent` is measurable. -/
theorem measurableSet_bondGlobalInfEvent : MeasurableSet G.bondGlobalInfEvent := by
  rw [show G.bondGlobalInfEvent = ⋃ v : V, G.bondInfClusterEvent v by ext; simp]
  exact MeasurableSet.iUnion G.measurableSet_bondInfClusterEvent

/-- Over countable $V$, every two-point site connectivity event is measurable. -/
theorem measurableSet_siteConnEvent (u v : V) : MeasurableSet (G.siteConnEvent u v) :=
  ((measurableSet_singleton true).preimage (measurable_pi_apply u)).inter
    (measurableSet_reachable_of_adj G.siteOpenGraph (fun x y ↦ by
      by_cases h : G.Adj x y
      · simp only [siteOpenGraph_adj, h, true_and]
        exact ((measurableSet_singleton true).preimage (measurable_pi_apply x)).inter
          ((measurableSet_singleton true).preimage (measurable_pi_apply y))
      · simp [h]) u v)

/-- Over countable $V$, every local infinite site-cluster event is measurable. -/
theorem measurableSet_siteInfClusterEvent (v : V) : MeasurableSet (G.siteInfClusterEvent v) :=
  measurableSet_infinite_of_forall_mem fun u ↦ G.measurableSet_siteConnEvent v u

/-- Over countable $V$, `siteGlobalInfEvent` is measurable. -/
theorem measurableSet_siteGlobalInfEvent : MeasurableSet G.siteGlobalInfEvent := by
  rw [show G.siteGlobalInfEvent = ⋃ v : V, G.siteInfClusterEvent v by ext; simp]
  exact MeasurableSet.iUnion G.measurableSet_siteInfClusterEvent

/-- **Tonelli identity for bond susceptibility** over countable $V$. -/
theorem lintegral_encard_bondCluster (p : unitInterval) (v : V) :
    ∫⁻ ω, (G.bondCluster ω v).encard.toENNReal ∂G.bondMeasure p = G.bondSusceptibility p v := by
  rw [bondSusceptibility_eq_tsum_measure]
  exact lintegral_encard_eq_tsum_measure (G.bondMeasure p) (G.measurableSet_bondConnEvent v)

/-- **Tonelli identity for site susceptibility** over countable $V$. -/
theorem lintegral_encard_siteCluster (p : unitInterval) (v : V) :
    ∫⁻ σ, (G.siteCluster σ v).encard.toENNReal ∂G.siteMeasure p = G.siteSusceptibility p v := by
  rw [siteSusceptibility_eq_tsum_measure]
  exact lintegral_encard_eq_tsum_measure (G.siteMeasure p) (G.measurableSet_siteConnEvent v)

/-- `bondTwoPoint` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem bondTwoPoint_mono {p q : unitInterval} (hpq : p ≤ q) (u v : V) :
    G.bondTwoPoint p u v ≤ G.bondTwoPoint q u v :=
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq (G.isUpperSet_bondConnEvent u v)
    (G.measurableSet_bondConnEvent u v)

/-- `bondSusceptibility` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem bondSusceptibility_mono {p q : unitInterval} (hpq : p ≤ q) (v : V) :
    G.bondSusceptibility p v ≤ G.bondSusceptibility q v :=
  tsum_le_tsum fun u ↦ ENNReal.ofReal_le_ofReal (G.bondTwoPoint_mono hpq v u)

/-- `bondTheta` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem bondTheta_mono {p q : unitInterval} (hpq : p ≤ q) (v : V) :
    G.bondTheta p v ≤ G.bondTheta q v :=
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq (G.isUpperSet_bondInfClusterEvent v)
    (G.measurableSet_bondInfClusterEvent v)

/-- `siteTwoPoint` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem siteTwoPoint_mono {p q : unitInterval} (hpq : p ≤ q) (u v : V) :
    G.siteTwoPoint p u v ≤ G.siteTwoPoint q u v :=
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq (G.isUpperSet_siteConnEvent u v)
    (G.measurableSet_siteConnEvent u v)

/-- `siteSusceptibility` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem siteSusceptibility_mono {p q : unitInterval} (hpq : p ≤ q) (v : V) :
    G.siteSusceptibility p v ≤ G.siteSusceptibility q v :=
  tsum_le_tsum fun u ↦ ENNReal.ofReal_le_ofReal (G.siteTwoPoint_mono hpq v u)

/-- `siteTheta` is monotone in $p \in [0, 1]$ over countable $V$. -/
theorem siteTheta_mono {p q : unitInterval} (hpq : p ≤ q) (v : V) :
    G.siteTheta p v ≤ G.siteTheta q v :=
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq (G.isUpperSet_siteInfClusterEvent v)
    (G.measurableSet_siteInfClusterEvent v)

/-- At $p = 0$, distinct vertices have zero two-point bond connectivity. -/
theorem bondTwoPoint_zero_of_ne {u v : V} (huv : u ≠ v) : G.bondTwoPoint 0 u v = 0 :=
  hom_real_eq_of_notMem (bernoulliHomMeasure_zero _) (G.measurableSet_bondConnEvent u v)
    (by simp [huv])

/-- At $p = 0$, the bond susceptibility at every vertex equals $1$. -/
@[simp]
theorem bondSusceptibility_zero (v : V) : G.bondSusceptibility 0 v = 1 := by
  rw [bondSusceptibility_def, tsum_eq_single v fun u huv ↦ by
    rw [G.bondTwoPoint_zero_of_ne huv.symm, ENNReal.ofReal_zero]]; simp

/-- At $p = 0$, the local bond percolation probability vanishes. -/
@[simp]
theorem bondTheta_zero (v : V) : G.bondTheta 0 v = 0 :=
  hom_real_eq_of_notMem (bernoulliHomMeasure_zero _) (G.measurableSet_bondInfClusterEvent v)
    (fun h ↦ h ((Set.finite_singleton v).subset fun _ hu ↦ by simpa [eq_comm] using hu))

/-- Over countable $V$, `{q : unitInterval | G.bondTheta q v = 0}` is nonempty (containing
$0$). -/
theorem nonempty_bondTheta_eq_zero (v : V) :
    {q : unitInterval | G.bondTheta q v = 0}.Nonempty :=
  ⟨0, G.bondTheta_zero v⟩

/-- At $p = 1$, `bondTwoPoint` equals $1$ when $u$ reaches $v$ in $G$. -/
theorem bondTwoPoint_one_of_reachable {u v : V} (h : G.Reachable u v) :
    G.bondTwoPoint 1 u v = 1 :=
  hom_real_eq_of_mem (bernoulliHomMeasure_one _) (G.measurableSet_bondConnEvent u v) (by simp [h])

/-- At $p = 1$, `bondTwoPoint` equals $0$ when $u$ does not reach $v$ in $G$. -/
theorem bondTwoPoint_one_of_not_reachable {u v : V} (h : ¬G.Reachable u v) :
    G.bondTwoPoint 1 u v = 0 :=
  hom_real_eq_of_notMem (bernoulliHomMeasure_one _) (G.measurableSet_bondConnEvent u v)
    (by simp [h])

/-- At $p = 1$, `siteTwoPoint` equals $1$ when $u$ reaches $v$ in $G$. -/
theorem siteTwoPoint_one_of_reachable {u v : V} (h : G.Reachable u v) :
    G.siteTwoPoint 1 u v = 1 :=
  hom_real_eq_of_mem (bernoulliHomMeasure_one _) (G.measurableSet_siteConnEvent u v) (by simp [h])

/-- At $p = 1$, `siteTwoPoint` equals $0$ when $u$ does not reach $v$ in $G$. -/
theorem siteTwoPoint_one_of_not_reachable {u v : V} (h : ¬G.Reachable u v) :
    G.siteTwoPoint 1 u v = 0 :=
  hom_real_eq_of_notMem (bernoulliHomMeasure_one _) (G.measurableSet_siteConnEvent u v)
    (by simp [h])

/-- At $p = 1$, `bondTheta` equals $1$ when the connected component of $v$ in $G$ is infinite. -/
theorem bondTheta_one_of_infinite {v : V} (h : {u : V | G.Reachable v u}.Infinite) :
    G.bondTheta 1 v = 1 :=
  hom_real_eq_of_mem (bernoulliHomMeasure_one _) (G.measurableSet_bondInfClusterEvent v)
    (by simpa [mem_bondInfClusterEvent, bondCluster_def] using h)

/-- At $p = 1$, `siteTheta` equals $1$ when the connected component of $v$ in $G$ is infinite. -/
theorem siteTheta_one_of_infinite {v : V} (h : {u : V | G.Reachable v u}.Infinite) :
    G.siteTheta 1 v = 1 :=
  hom_real_eq_of_mem (bernoulliHomMeasure_one _) (G.measurableSet_siteInfClusterEvent v)
    (by simpa [mem_siteInfClusterEvent, siteCluster_def] using h)

end CountablePercolationTheory

section BinomialRandomGraphBridge

private lemma map_image_subtype_bernoulliHomMeasure {ι : Type*} (U : Set ι) (p : unitInterval) :
    (bernoulliHomMeasure U p).map (fun ω : U → Bool ↦ Subtype.val '' {x : U | ω x = true}) =
      setBer(U, p) := by
  classical let pU : ι → unitInterval := fun i ↦ if i ∈ U then p else 0
  let liftCfg : (U → Bool) → (ι → Bool) :=
    fun ω ↦ (splitSetMeasurableEquiv U).symm (ω, fun _ ↦ false)
  have hm_pair : Measurable (fun ω : U → Bool ↦ (ω, fun _ : (Uᶜ : Set ι) ↦ false)) :=
    measurable_id.prodMk measurable_const
  have hlift_meas : Measurable liftCfg := (splitSetMeasurableEquiv U).symm.measurable.comp hm_pair
  have hmap_lift : (bernoulliHomMeasure U p).map liftCfg = bernoulliProdMeasure pU := by
    rw [← (measurePreserving_splitSetMeasurableEquiv pU U).symm.map_eq,
      show bernoulliProdMeasure (fun x : U ↦ pU x) = bernoulliHomMeasure U p by
        rw [bernoulliHomMeasure_def]; congr 1 with x; simp [pU, x.property],
      show bernoulliProdMeasure (fun y : (Uᶜ : Set ι) ↦ pU y) = Measure.dirac (fun _ ↦ false) by
        rw [show (fun y : (Uᶜ : Set ι) ↦ pU y) =
            0 by ext y; simp [pU, show (y : ι) ∉ U from y.property],
          bernoulliProdMeasure_zero],
      Measure.prod_dirac _,
      Measure.map_map (splitSetMeasurableEquiv U).symm.measurable hm_pair]; rfl
  rw [setBernoulli_eq_map]
  have hcomp : (fun ω : U → Bool ↦ Subtype.val '' {x : U | ω x = true}) =
      (fun q : ι → Prop ↦ {i | q i}) ∘ (fun η : ι → Bool ↦ fun i : ι ↦ η i = true) ∘ liftCfg := by
    ext ω i; simp only [Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    by_cases hi : i ∈ U <;> simp [liftCfg, hi]
  have hm2 : Measurable (fun η : ι → Bool ↦ fun i : ι ↦ η i = true) :=
    Measurable.of_eval fun i ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map (g := fun q : ι → Prop ↦ {i | q i})
    MeasurableEquiv.setOfPred.measurable (hm2.comp hlift_meas), ← Measure.map_map hm2 hlift_meas,
    hmap_lift, bernoulliProdMeasure_def,
    Measure.infinitePi_map_pi _ (fun _ : ι ↦ measurable_of_countable (· = true))]
  congr 2 with i; rw [map_bernoulliMeasure' true false (measurable_of_countable _) (pU i)]
  by_cases hi : i ∈ U <;> simp [pU, hi]

/-- **Complete-graph binomial random graph bridge** to `SimpleGraph.binomialRandom V p`. -/
theorem map_bondOpenGraph_top (V : Type*) [Countable V] (p : unitInterval) :
    ((⊤ : SimpleGraph V).bondMeasure p).map (⊤ : SimpleGraph V).bondOpenGraph =
      SimpleGraph.binomialRandom V p := by
  let U : Set (Sym2 V) := (⊤ : SimpleGraph V).edgeSet
  have hcomp : (⊤ : SimpleGraph V).bondOpenGraph =
      SimpleGraph.fromEdgeSet ∘ fun ω : U → Bool ↦ Subtype.val '' {x : U | ω x = true} := by
    ext ω u v; simp only [bondOpenGraph_adj, top_adj, Function.comp_apply, fromEdgeSet_adj,
      Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨huv, hω⟩ ↦ ⟨⟨s(u, v), huv, hω, rfl⟩, huv⟩,
      fun ⟨⟨_, _, hω, he_eq⟩, huv⟩ ↦ ⟨huv, by subst he_eq; exact hω⟩⟩
  have hm_img : Measurable (fun ω : U → Bool ↦ Subtype.val '' {x : U | ω x = true}) := by
    rw [measurable_set_iff]; intro e; by_cases he : e ∈ U
    · rw [show (fun ω : U → Bool ↦ e ∈ Subtype.val '' {x : U | ω x = true}) =
          fun ω ↦ ω ⟨e, he⟩ = true by ext; simp [he]]
      exact (measurable_of_countable (· = true)).comp (measurable_pi_apply (⟨e, he⟩ : U))
    · rw [show (fun ω : U → Bool ↦ e ∈ Subtype.val '' {x : U | ω x = true}) = fun _ ↦ False by
          ext; simp [he]]; exact measurable_const
  rw [binomialRandom_eq_map, ← edgeSet_top, bondMeasure_def, hcomp,
    ← Measure.map_map measurable_fromEdgeSet hm_img, map_image_subtype_bernoulliHomMeasure]

end BinomialRandomGraphBridge

section GraphEmbeddings

/-- Pulling back coordinates along an injection `g : α → β` pushes `bernoulliHomMeasure β p`
forward to `bernoulliHomMeasure α p`. -/
theorem map_precomp_bernoulliHomMeasure {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (p : unitInterval) :
    (bernoulliHomMeasure β p).map (fun η a ↦ η (g a)) = bernoulliHomMeasure α p := by
  let S : Set β := Set.range g
  let e : α ≃ S := Equiv.ofInjective g hg
  let em : (S → Bool) ≃ᵐ (α → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm
  have hcomp : (fun η : β → Bool ↦ fun a : α ↦ η (g a)) = em ∘ S.domRestrict := by
    ext η a; simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e]; rfl
  rw [hcomp, ← Measure.map_map em.measurable
    (Measurable.of_eval fun x : S ↦ measurable_pi_apply x.val), bernoulliHomMeasure_def,
    map_domRestrict_bernoulliProdMeasure, bernoulliHomMeasure_def]
  exact map_piCongrLeft_bernoulliProdMeasure (fun _ : α ↦ p) e.symm

/-- Monotone probability comparison along coordinate pullback by an injection `g : α → β`. -/
theorem precomp_bernoulliHomMeasure_real_le {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (p : unitInterval) {A : Set (α → Bool)} {B : Set (β → Bool)}
    (hmA : MeasurableSet A) (hsub : ∀ η : β → Bool, (fun a ↦ η (g a)) ∈ A → η ∈ B) :
    (bernoulliHomMeasure α p).real A ≤ (bernoulliHomMeasure β p).real B := by
  rw [← map_precomp_bernoulliHomMeasure hg p,
    map_measureReal_apply (Measurable.of_eval fun a ↦ measurable_pi_apply (g a)) hmA]
  exact measureReal_mono hsub

end GraphEmbeddings

section NonVacuityWitnesses

/-- Positive and negative non-vacuity witness on `Fin 2`: on `⊤ : SimpleGraph (Fin 2)` at $p = 1$,
`bondTwoPoint 1 0 1 = 1 > 0`, whereas on `⊥ : SimpleGraph (Fin 2)` at $p = 1$,
`bondTwoPoint 1 0 1 = 0`. -/
theorem exists_nontrivial_bondTwoPoint_pos_and_zero_witness :
    ∃ G H : SimpleGraph (Fin 2),
      G.bondTwoPoint 1 0 1 = 1 ∧ H.bondTwoPoint 1 0 1 = 0 :=
  ⟨⊤, ⊥, (⊤ : SimpleGraph (Fin 2)).bondTwoPoint_one_of_reachable (connected_top 0 1),
    (⊥ : SimpleGraph (Fin 2)).bondTwoPoint_one_of_not_reachable
      (by simp [reachable_bot])⟩

end NonVacuityWitnesses

end SimpleGraph
