module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.Independence.ZeroOne

/-!
# Graph Distance Powers, Strong Dependency Graphs, and the Zero–One Law

This module develops distance powers of simple graphs, nearest-neighbor line graphs on `ℤ` and `ℕ`,
strong dependency graphs and `k`-independence of vertex-indexed random fields, lifting of finite
tuple independence to arbitrary disjoint non-adjacent block `σ`-algebras
(`TauCeti.Probability.blockSigma`), finite-support block-factor functoriality, the zero–one law for
the cofinite tail `σ`-algebra on locally finite dependency graphs, and the moving two-block
conjunction separation on `ℕ`.

## Main declarations

- `SimpleGraph.graphPower`, `SimpleGraph.finite_edist_le`,
  `SimpleGraph.instLocallyFiniteGraphPower`:
  distance powers of simple graphs (`u ≠ v ∧ G.edist u v ≤ k`) and their local finiteness.
- `SimpleGraph.intLineGraph`, `SimpleGraph.natLineGraph`: nearest-neighbor line graphs on `ℤ` and
  `ℕ`, with `SimpleGraph.edist_intLineGraph` and `SimpleGraph.edist_natLineGraph`.
- `ProbabilityTheory.IsStrongDependencyGraph`: strong dependency graph predicate, with
  `ProbabilityTheory.IsStrongDependencyGraph.iIndepFun_indepSet`,
  `ProbabilityTheory.isStrongDependencyGraph_bot_iff`,
  `ProbabilityTheory.IsStrongDependencyGraph.indep_blockSigma`, and
  `ProbabilityTheory.isStrongDependencyGraph_blockFactor`.
- `ProbabilityTheory.IsKIndependent`, `ProbabilityTheory.isKIndependent_iff_indep_blockSigma`:
  `k`-independence via `G.graphPower k` and its `TauCeti.Probability.blockSigma` characterization.
- `ProbabilityTheory.tailSigmaAlgebra`,
  `ProbabilityTheory.IsStrongDependencyGraph.measure_eq_zero_or_one_of_tail`,
  `ProbabilityTheory.IsKIndependent.measure_eq_zero_or_one_of_tail`: cofinite tail `σ`-algebra and
  local-dependence zero–one laws.
- `ProbabilityTheory.movingConjField`, `ProbabilityTheory.movingConjSiteTwoField`: two-block moving
  conjunction separation on `ℕ → Bool` and site-`2` negative witness.

## References

* Dipayan Chakraborty, Soumen Nandi, Sagnik Sen, D K Supraja, *A linear algorithm for radio
  $k$-coloring of powers of paths having small diameters*, arXiv:2106.07424 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- Distance power $G^{(k)}$: $u \sim v \iff u \ne v \wedge \mathrm{edist}_G(u, v) \le k$. -/
def graphPower (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.graphPower`. -/
theorem graphPower_def (G : SimpleGraph V) (k : ℕ) :
    (G.graphPower k).Adj = fun u v ↦ u ≠ v ∧ G.edist u v ≤ k := by rfl

/-- Adjacency characterization in the $k$-th distance power `SimpleGraph.graphPower`. -/
@[simp, grind =]
theorem graphPower_adj {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (G.graphPower k).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ k := by rfl

/-- The $0$-th distance power of any simple graph is the edgeless graph $\bot$. -/
@[simp]
theorem graphPower_zero (G : SimpleGraph V) : G.graphPower 0 = ⊥ := by
  ext u v
  simp only [graphPower_adj, CharP.cast_eq_zero, nonpos_iff_eq_zero, edist_eq_zero_iff, bot_adj,
    not_and_self_iff]

/-- The $1$-st distance power of any simple graph $G$ equals $G$. -/
@[simp]
theorem graphPower_one (G : SimpleGraph V) : G.graphPower 1 = G := by
  ext u v
  rw [graphPower_adj, Nat.cast_one, edist_le_one_iff_adj_or_eq]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun hadj ↦ ⟨hadj.ne, Or.inl hadj⟩⟩

/-- Monotonicity of `graphPower`: $G \le H$ and $k_1 \le k_2$ imply $G^{(k_1)} \le H^{(k_2)}$. -/
theorem graphPower_mono {G H : SimpleGraph V} {k₁ k₂ : ℕ} (hGH : G ≤ H) (hk : k₁ ≤ k₂) :
    G.graphPower k₁ ≤ H.graphPower k₂ := fun _ _ huv ↦
  ⟨huv.1, (edist_anti hGH).trans (huv.2.trans (Nat.cast_le.mpr hk))⟩

/-- Closed balls $\{u : \mathrm{edist}_G(v, u) \le k\}$ are finite when $G$ is locally finite. -/
theorem finite_edist_le (G : SimpleGraph V) [LocallyFinite G] (v : V) :
    ∀ k : ℕ, {u : V | G.edist v u ≤ k}.Finite
  | 0 => (Set.finite_singleton v).subset fun _ hu ↦ Set.mem_singleton_iff.mpr (by simpa using hu)
  | k + 1 => by
    have ih := finite_edist_le G v k
    have hfin : ({v} ∪ ⋃ w ∈ {w : V | G.edist v w ≤ k}, G.neighborSet w).Finite :=
      (Set.finite_singleton v).union (ih.biUnion fun w _ ↦ Set.toFinite (G.neighborSet w))
    refine hfin.subset fun u (hu : G.edist v u ≤ ((k + 1 : ℕ) : ℕ∞)) ↦ ?_
    by_cases huv : u = v
    · exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr huv)
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hu)
      cases hprev : p.reverse with
      | nil => exact False.elim (huv rfl)
      | @cons _ w _ hadj q =>
        refine Set.mem_union_right _ (Set.mem_biUnion ?_ hadj.symm)
        have h1 : p.reverse.length = q.length + 1 := by simp [hprev]
        rw [Walk.length_reverse] at h1
        have hplen : p.length ≤ k + 1 := Nat.cast_le.mp (hp ▸ hu)
        have hqlen : q.reverse.length ≤ k := by rw [Walk.length_reverse]; omega
        exact (edist_le q.reverse).trans (Nat.cast_le.mpr hqlen)

/-- The $k$-th distance power of a locally finite simple graph is locally finite. -/
noncomputable instance instLocallyFiniteGraphPower (G : SimpleGraph V) [LocallyFinite G] (k : ℕ) :
    LocallyFinite (G.graphPower k) :=
  fun v ↦ ((G.finite_edist_le v k).subset fun _ hu ↦ by
    rw [mem_neighborSet, graphPower_adj] at hu; exact hu.2).fintype

/-- Disjoint non-adjacent subsets in $G^{(k)}$ coincide with $\mathrm{edist}_G(a, b) > k$. -/
theorem disjoint_and_forall_not_graphPower_adj_iff_lt_edist (G : SimpleGraph V) {k : ℕ}
    {s t : Set V} :
    (Disjoint s t ∧ ∀ a ∈ s, ∀ b ∈ t, ¬ (G.graphPower k).Adj a b) ↔
      ∀ a ∈ s, ∀ b ∈ t, (k : ℕ∞) < G.edist a b := by
  simp_rw [Set.disjoint_left, graphPower_adj, not_and, not_le]
  refine ⟨fun ⟨hd, ha⟩ a has b hbt ↦ ha a has b hbt fun h ↦ hd has (h ▸ hbt), fun h ↦ ⟨?_, ?_⟩⟩
  · intro a has hat
    have hlt := h a has a hat
    simp only [edist_self, not_lt_zero] at hlt
  · exact fun a has b hbt _ ↦ h a has b hbt

/-- Disjoint non-adjacent subsets in $G$ coincide with $1 < \mathrm{edist}_G(a, b)$. -/
theorem disjoint_and_forall_not_adj_iff_one_lt_edist (G : SimpleGraph V) {s t : Set V} :
    (Disjoint s t ∧ ∀ a ∈ s, ∀ b ∈ t, ¬ G.Adj a b) ↔
      ∀ a ∈ s, ∀ b ∈ t, 1 < G.edist a b := by
  simpa only [G.graphPower_one, Nat.cast_one] using
    G.disjoint_and_forall_not_graphPower_adj_iff_lt_edist (k := 1) (s := s) (t := t)

/-- Nearest-neighbor integer line graph on $\mathbb{Z}$ with adjacency $|a - b| = 1$. -/
def intLineGraph : SimpleGraph ℤ where
  Adj a b := |a - b| = 1
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun _ h ↦ by norm_num at h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.intLineGraph`. -/
theorem intLineGraph_def : intLineGraph.Adj = fun a b : ℤ ↦ |a - b| = 1 := by rfl

/-- Adjacency characterization $|a - b| = 1$ in `SimpleGraph.intLineGraph`. -/
@[simp, grind =]
theorem intLineGraph_adj {a b : ℤ} : intLineGraph.Adj a b ↔ |a - b| = 1 := by rfl

/-- Adjacency in `SimpleGraph.intLineGraph` is decidable. -/
instance instDecidableRelIntLineGraphAdj : DecidableRel intLineGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (|a - b| = 1))

/-- Every integer $a \in \mathbb{Z}$ has neighbor set $\{a - 1, a + 1\}$ in `intLineGraph`. -/
instance instFintypeNeighborSetIntLineGraph (a : ℤ) : Fintype (intLineGraph.neighborSet a) :=
  Fintype.ofFinset ({a - 1, a + 1} : Finset ℤ) fun b ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet, intLineGraph_adj]
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- The integer line graph `SimpleGraph.intLineGraph` is locally finite. -/
instance instLocallyFiniteIntLineGraph : LocallyFinite intLineGraph :=
  fun a ↦ instFintypeNeighborSetIntLineGraph a

private lemma natAbs_sub_le_length_walk_intLineGraph {u v : ℤ} (p : intLineGraph.Walk u v) :
    (u - v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hw := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (intLineGraph_adj.mp hadj)
    simp only [Walk.length_cons]; omega

private lemma edist_intLineGraph_add_nat_le (u : ℤ) :
    ∀ d : ℕ, intLineGraph.edist u (u + d) ≤ d
  | 0 => by simp
  | d + 1 => by
    have hadj : intLineGraph.Adj (u + d) (u + ((d + 1 : ℕ) : ℤ)) := by
      rw [intLineGraph_adj]
      have hsub : (u + d) - (u + ((d + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      rw [hsub]; norm_num
    refine (intLineGraph.edist_triangle (v := u + d)).trans ?_
    refine (add_le_add (edist_intLineGraph_add_nat_le u d)
      (edist_eq_one_iff_adj.mpr hadj).le).trans_eq (by norm_cast)

/-- The extended walk distance in `SimpleGraph.intLineGraph` equals $|u - v|$. -/
@[simp]
theorem edist_intLineGraph (u v : ℤ) : intLineGraph.edist u v = (u - v).natAbs := by
  refine le_antisymm ?_ (le_iInf fun p ↦ Nat.cast_le.mpr (natAbs_sub_le_length_walk_intLineGraph p))
  rcases le_total u v with huv | hvu
  · have hv : v = u + (v - u).natAbs := by omega
    have hnat : (v - u).natAbs = (u - v).natAbs := by omega
    conv_lhs => rw [hv]
    simpa only [hnat] using edist_intLineGraph_add_nat_le u (v - u).natAbs
  · rw [edist_comm]
    have hu : u = v + (u - v).natAbs := by omega
    conv_lhs => rw [hu]
    exact edist_intLineGraph_add_nat_le v (u - v).natAbs

/-- Nearest-neighbor natural-number line graph on $\mathbb{N}$ with $|(a : \mathbb{Z}) - b| = 1$. -/
def natLineGraph : SimpleGraph ℕ where
  Adj a b := |(a : ℤ) - b| = 1
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun _ h ↦ by norm_num at h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.natLineGraph`. -/
theorem natLineGraph_def : natLineGraph.Adj = fun a b : ℕ ↦ |(a : ℤ) - b| = 1 := by rfl

/-- Adjacency characterization $|(a : \mathbb{Z}) - b| = 1$ in `SimpleGraph.natLineGraph`. -/
@[simp, grind =]
theorem natLineGraph_adj {a b : ℕ} : natLineGraph.Adj a b ↔ |(a : ℤ) - b| = 1 := by rfl

/-- Adjacency in `SimpleGraph.natLineGraph` is decidable. -/
instance instDecidableRelNatLineGraphAdj : DecidableRel natLineGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (|(a : ℤ) - b| = 1))

/-- Every natural number has finitely many neighbors in `SimpleGraph.natLineGraph`. -/
instance instFintypeNeighborSetNatLineGraph (a : ℕ) : Fintype (natLineGraph.neighborSet a) :=
  Fintype.ofFinset ((Finset.range (a + 2)).filter fun b ↦ |(a : ℤ) - b| = 1) fun b ↦ by
    simp only [Finset.mem_filter, Finset.mem_range, mem_neighborSet, natLineGraph_adj]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have hb := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h; omega

/-- The natural-number line graph `SimpleGraph.natLineGraph` is locally finite. -/
instance instLocallyFiniteNatLineGraph : LocallyFinite natLineGraph :=
  fun a ↦ instFintypeNeighborSetNatLineGraph a

private lemma edist_natLineGraph_add_le (u : ℕ) :
    ∀ d : ℕ, natLineGraph.edist u (u + d) ≤ d
  | 0 => by simp
  | d + 1 => by
    have hadj : natLineGraph.Adj (u + d) (u + (d + 1)) := by
      rw [natLineGraph_adj]
      have hsub : ((u + d : ℕ) : ℤ) - ((u + (d + 1) : ℕ) : ℤ) = -1 := by push_cast; ring
      rw [hsub]; norm_num
    refine (natLineGraph.edist_triangle (v := u + d)).trans ?_
    refine (add_le_add (edist_natLineGraph_add_le u d)
      (edist_eq_one_iff_adj.mpr hadj).le).trans_eq (by norm_cast)

/-- The extended walk distance in `SimpleGraph.natLineGraph` equals $|(u : \mathbb{Z}) - v|$. -/
@[simp]
theorem edist_natLineGraph (u v : ℕ) : natLineGraph.edist u v = ((u : ℤ) - v).natAbs := by
  let hcast : natLineGraph →g intLineGraph := ⟨Nat.cast, fun hadj ↦ hadj⟩
  refine le_antisymm ?_
    ((edist_intLineGraph u v).symm.trans_le (hcast.edist_le u v))
  rcases le_total u v with huv | hvu
  · conv_lhs => rw [(Nat.add_sub_of_le huv).symm]
    exact (edist_natLineGraph_add_le u (v - u)).trans_eq (by congr 1; omega)
  · rw [edist_comm]
    conv_lhs => rw [(Nat.add_sub_of_le hvu).symm]
    exact (edist_natLineGraph_add_le v (u - v)).trans_eq (by congr 1; omega)

end SimpleGraph

section DependencyAndTail

open MeasureTheory

namespace ProbabilityTheory

section MeasureFree

variable {V Ω : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)]

private lemma iSup_blockSigma_finset_subset (X : ∀ v, Ω → α v) (U : Set V) :
    (⨆ A : {A : Finset V // (A : Set V) ⊆ U},
      TauCeti.Probability.blockSigma X (A.val : Set V)) =
      TauCeti.Probability.blockSigma X U := by
  refine le_antisymm (iSup_le fun A ↦ TauCeti.Probability.blockSigma_mono A.property) ?_
  rw [TauCeti.Probability.blockSigma_le_iff]
  intro u hu
  have hmem : u ∈ (({u} : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_singleton_self u)
  have hle := le_iSup
    (fun A : {A : Finset V // (A : Set V) ⊆ U} ↦ TauCeti.Probability.blockSigma X (A.val : Set V))
    ⟨{u}, by simpa using hu⟩
  exact Measurable.of_comap_le
    ((TauCeti.Probability.measurable_blockSigma_of_mem hmem).comap_le.trans hle)

private lemma directed_blockSigma_finset_subset (X : ∀ v, Ω → α v) (U : Set V) :
    Directed (· ≤ ·)
      (fun A : {A : Finset V // (A : Set V) ⊆ U} ↦
        TauCeti.Probability.blockSigma X (A.val : Set V)) := by
  classical
  exact fun A₁ A₂ ↦ ⟨⟨A₁.val ∪ A₂.val, by simp [Set.union_subset_iff, A₁.property, A₂.property]⟩,
    TauCeti.Probability.blockSigma_mono (Finset.coe_subset.mpr Finset.subset_union_left),
    TauCeti.Probability.blockSigma_mono (Finset.coe_subset.mpr Finset.subset_union_right)⟩

/-- Cofinite tail $\sigma$-algebra $\mathcal{T}(X)$ over complements of finite subsets of $V$. -/
@[instance_reducible]
def tailSigmaAlgebra (X : ∀ v : V, Ω → α v) : MeasurableSpace Ω :=
  ⨅ F : Finset V, TauCeti.Probability.blockSigma X (F : Set V)ᶜ

/-- Definitional unfolding of `ProbabilityTheory.tailSigmaAlgebra`. -/
theorem tailSigmaAlgebra_def (X : ∀ v : V, Ω → α v) :
    tailSigmaAlgebra X = ⨅ F : Finset V, TauCeti.Probability.blockSigma X (F : Set V)ᶜ := by rfl

/-- Measurability in `ProbabilityTheory.tailSigmaAlgebra` across all cofinite blocks. -/
@[simp]
theorem measurableSet_tailSigmaAlgebra_iff {X : ∀ v : V, Ω → α v} {s : Set Ω} :
    MeasurableSet[tailSigmaAlgebra X] s ↔
      ∀ F : Finset V, MeasurableSet[TauCeti.Probability.blockSigma X (F : Set V)ᶜ] s := by
  rw [tailSigmaAlgebra_def, MeasurableSpace.measurableSet_iInf]

/-- `tailSigmaAlgebra X` is contained in `TauCeti.Probability.blockSigma X (F : Set V)ᶜ`. -/
theorem tailSigmaAlgebra_le_blockSigma_compl (X : ∀ v : V, Ω → α v) (F : Finset V) :
    tailSigmaAlgebra X ≤ TauCeti.Probability.blockSigma X (F : Set V)ᶜ :=
  fun _ hs ↦ measurableSet_tailSigmaAlgebra_iff.mp hs F

/-- `tailSigmaAlgebra X` lies inside `TauCeti.Probability.blockSigma X Set.univ`. -/
theorem tailSigmaAlgebra_le_blockSigma_univ (X : ∀ v : V, Ω → α v) :
    tailSigmaAlgebra X ≤ TauCeti.Probability.blockSigma X Set.univ :=
  (tailSigmaAlgebra_le_blockSigma_compl X ∅).trans_eq (by simp)

/-- If every $X_v$ is measurable, `tailSigmaAlgebra X` lies below the ambient $\sigma$-algebra. -/
theorem tailSigmaAlgebra_le [mΩ : MeasurableSpace Ω] {X : ∀ v : V, Ω → α v}
    (hX : ∀ v, Measurable (X v)) : tailSigmaAlgebra X ≤ mΩ :=
  (tailSigmaAlgebra_le_blockSigma_univ X).trans
    (TauCeti.Probability.blockSigma_le Set.univ fun v _ ↦ hX v)

end MeasureFree

variable {V W ι Ω : Type*} [MeasurableSpace Ω] {α : V → Type*} [∀ v, MeasurableSpace (α v)]

/-- A simple graph $G$ on $V$ is a *strong dependency graph* for $X : \forall v : V, \Omega \to
\alpha_v$ under $\mu$ if every $X_v$ is measurable and disjoint non-adjacent finite subsets
$A, B \subseteq V$ have independent restricted tuple maps under $\mu$. -/
def IsStrongDependencyGraph (G : SimpleGraph V) (X : ∀ v, Ω → α v)
    (μ : Measure Ω := by volume_tac) : Prop :=
  (∀ v, Measurable (X v)) ∧
    ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      IndepFun (fun ω (a : A) ↦ X a.val ω) (fun ω (b : B) ↦ X b.val ω) μ

/-- Definitional unfolding of `ProbabilityTheory.IsStrongDependencyGraph`. -/
theorem isStrongDependencyGraph_def (G : SimpleGraph V) (X : ∀ v, Ω → α v) (μ : Measure Ω) :
    IsStrongDependencyGraph G X μ =
      ((∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun ω (a : A) ↦ X a.val ω) (fun ω (b : B) ↦ X b.val ω) μ) := by rfl

/-- Logical equivalence characterizing `ProbabilityTheory.IsStrongDependencyGraph`. -/
@[simp, grind =]
theorem isStrongDependencyGraph_iff {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω} :
    IsStrongDependencyGraph G X μ ↔
      (∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun ω (a : A) ↦ X a.val ω) (fun ω (b : B) ↦ X b.val ω) μ := by rfl

/-- Every coordinate $X_v$ of a random field with strong dependency graph $G$ is measurable. -/
theorem IsStrongDependencyGraph.measurable {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (h : IsStrongDependencyGraph G X μ) (v : V) : Measurable (X v) :=
  (isStrongDependencyGraph_iff.mp h).1 v

/-- Disjoint non-adjacent finite subsets $A, B \subseteq V$ have independent tuple restrictions. -/
theorem IsStrongDependencyGraph.indepFun_finset {G : SimpleGraph V} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} (h : IsStrongDependencyGraph G X μ) {A B : Finset V} (hAB : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    IndepFun (fun ω (a : A) ↦ X a.val ω) (fun ω (b : B) ↦ X b.val ω) μ :=
  (isStrongDependencyGraph_iff.mp h).2 A B hAB hadj

/-- Distinct non-adjacent vertices $u \ne v$ in $G$ index independent variables $X_u$ and $X_v$. -/
theorem IsStrongDependencyGraph.indepFun {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (h : IsStrongDependencyGraph G X μ) {u v : V} (hadj : ¬ G.Adj u v) (hne : u ≠ v) :
    IndepFun (X u) (X v) μ := by
  have hno : ∀ a ∈ ({u} : Finset V), ∀ b ∈ ({v} : Finset V), ¬ G.Adj a b := by
    intro a ha b hb; rw [Finset.mem_singleton] at ha hb; rwa [ha, hb]
  exact (h.indepFun_finset (Finset.disjoint_singleton.mpr hne) hno).comp
    (measurable_pi_apply ⟨u, Finset.mem_singleton_self u⟩)
    (measurable_pi_apply ⟨v, Finset.mem_singleton_self v⟩)

/-- Upward monotonicity in $G \le H$ for strong dependency graphs. -/
theorem IsStrongDependencyGraph.mono {G H : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (hGH : G ≤ H) (h : IsStrongDependencyGraph G X μ) : IsStrongDependencyGraph H X μ := by
  rw [isStrongDependencyGraph_iff] at h ⊢
  exact ⟨h.1, fun A B hAB hadj ↦ h.2 A B hAB fun a ha b hb hG ↦ hadj a ha b hb (hGH hG)⟩

/-- Coordinatewise postcomposition by measurable maps preserves strong dependency graphs. -/
theorem IsStrongDependencyGraph.comp {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (h : IsStrongDependencyGraph G X μ) {γ : V → Type*} [∀ v, MeasurableSpace (γ v)]
    {φ : ∀ v, α v → γ v} (hφ : ∀ v, Measurable (φ v)) :
    IsStrongDependencyGraph G (fun v ω ↦ φ v (X v ω)) μ := by
  rw [isStrongDependencyGraph_iff]
  refine ⟨fun v ↦ (hφ v).comp (h.measurable v), fun A B hAB hadj ↦ ?_⟩
  have hA : Measurable (fun (g : ∀ a : A, α a.val) (a : A) ↦ φ a.val (g a)) :=
    Measurable.of_eval fun a ↦ (hφ a.val).comp (measurable_pi_apply a)
  have hB : Measurable (fun (g : ∀ b : B, α b.val) (b : B) ↦ φ b.val (g b)) :=
    Measurable.of_eval fun b ↦ (hφ b.val).comp (measurable_pi_apply b)
  exact (h.indepFun_finset hAB hadj).comp hA hB

/-- Injective vertex pullback along $f : W \to V$ pulls back $G$ to `G.comap f`. -/
theorem IsStrongDependencyGraph.comap {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    {f : W → V} (hf : Function.Injective f) (h : IsStrongDependencyGraph G X μ) :
    IsStrongDependencyGraph (G.comap f) (fun w ↦ X (f w)) μ := by
  rw [isStrongDependencyGraph_iff]
  let emb : W ↪ V := ⟨f, hf⟩
  refine ⟨fun w ↦ h.measurable (f w), fun A B hAB hadj ↦ ?_⟩
  have hno : ∀ a' ∈ A.map emb, ∀ b' ∈ B.map emb, ¬ G.Adj a' b' := by
    intro a' ha' b' hb'
    rcases Finset.mem_map.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hb' with ⟨b, hb, rfl⟩
    exact hadj a ha b hb
  have hA : Measurable (fun (g : ∀ x : A.map emb, α x.val) (a : A) ↦
      g ⟨f a.val, Finset.mem_map_of_mem emb a.property⟩) :=
    Measurable.of_eval fun a ↦
      measurable_pi_apply (⟨f a.val, Finset.mem_map_of_mem emb a.property⟩ : A.map emb)
  have hB : Measurable (fun (g : ∀ y : B.map emb, α y.val) (b : B) ↦
      g ⟨f b.val, Finset.mem_map_of_mem emb b.property⟩) :=
    Measurable.of_eval fun b ↦
      measurable_pi_apply (⟨f b.val, Finset.mem_map_of_mem emb b.property⟩ : B.map emb)
  exact (h.indepFun_finset ((Finset.disjoint_map emb).mpr hAB) hno).comp hA hB

private lemma measure_biInter_preimage_of_isIndepSet {G : SimpleGraph V}
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    {sets : ∀ v : V, Set (α v)} (hsets : ∀ v ∈ S, MeasurableSet (sets v)) :
    μ (⋂ v ∈ S, X v ⁻¹' sets v) = ∏ v ∈ S, μ (X v ⁻¹' sets v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v₀ T hv₀ ih =>
    have hT : G.IsIndepSet (T : Set V) :=
      hS.mono (Finset.coe_subset.mpr (Finset.subset_insert v₀ T))
    have hadj : ∀ a ∈ ({v₀} : Finset V), ∀ b ∈ T, ¬ G.Adj a b := by
      intro a ha b hb; rw [Finset.mem_singleton] at ha; subst ha
      exact hS (by simp) (by simp [hb]) (fun h_eq ↦ hv₀ (h_eq ▸ hb))
    have hind : IndepFun (X v₀) (fun ω (t : T) ↦ X t.val ω) μ :=
      (h.indepFun_finset (Finset.disjoint_singleton_left.mpr hv₀) hadj).comp
        (measurable_pi_apply (⟨v₀, Finset.mem_singleton_self v₀⟩ : ({v₀} : Finset V)))
        measurable_id
    have hpi_meas : MeasurableSet (Set.univ.pi fun t : T ↦ sets t.val) :=
      MeasurableSet.univ_pi fun t ↦ hsets t.val (Finset.mem_insert_of_mem t.property)
    have hpre : (fun ω (t : T) ↦ X t.val ω) ⁻¹' (Set.univ.pi fun t : T ↦ sets t.val) =
        ⋂ v ∈ T, X v ⁻¹' sets v := by ext ω; simp
    have hinter : (⋂ v ∈ insert v₀ T, X v ⁻¹' sets v) =
        X v₀ ⁻¹' sets v₀ ∩ ⋂ v ∈ T, X v ⁻¹' sets v := by ext ω; simp
    rw [hinter, Finset.prod_insert hv₀, ← hpre,
      hind.measure_inter_preimage_eq_mul _ _ (hsets v₀ (Finset.mem_insert_self v₀ T)) hpi_meas,
      hpre, ih hT (fun v hv ↦ hsets v (Finset.mem_insert_of_mem hv))]

/-- On a probability space, any `G.IsIndepSet s` carries a mutually independent subfamily. -/
theorem IsStrongDependencyGraph.iIndepFun_indepSet {G : SimpleGraph V} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : IsStrongDependencyGraph G X μ) {s : Set V}
    (hs : G.IsIndepSet s) : iIndepFun (fun v : s ↦ X v.val) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let emb : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset V := S.map emb
  let sets' : ∀ v : V, Set (α v) := fun v ↦ if hv : v ∈ s then sets ⟨v, hv⟩ else Set.univ
  have hsets'_coe : ∀ x : s, sets' x.val = sets x := fun x ↦ by simp [sets', x.property]
  have hS'_sub : (S' : Set V) ⊆ s := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.property
  have hsets' : ∀ v ∈ S', MeasurableSet (sets' v) := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
    change MeasurableSet (sets' x.val); rw [hsets'_coe x]; exact hsets x hx
  have hinter : (⋂ x ∈ S, X x.val ⁻¹' sets x) = ⋂ v ∈ S', X v ⁻¹' sets' v := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_map, S', emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hω x hx ↦ by simpa only [hsets'_coe x] using hω x.val ⟨x, hx, rfl⟩⟩
    rintro hω _ ⟨x, hx, rfl⟩
    rw [hsets'_coe x]; exact hω x hx
  have hprod : (∏ x ∈ S, μ (X x.val ⁻¹' sets x)) = ∏ v ∈ S', μ (X v ⁻¹' sets' v) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun x _ ↦ by
      change μ (X x.val ⁻¹' sets x) = μ (X x.val ⁻¹' sets' x.val)
      rw [hsets'_coe x]
  rw [hinter, hprod]
  exact measure_biInter_preimage_of_isIndepSet h (hs.mono hS'_sub) hsets'

/-- On a probability space, `IsStrongDependencyGraph ⊥ X μ` iff measurable and `iIndepFun`. -/
@[simp high]
theorem isStrongDependencyGraph_bot_iff {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    IsStrongDependencyGraph (⊥ : SimpleGraph V) X μ ↔
      (∀ v, Measurable (X v)) ∧ iIndepFun X μ := by
  refine ⟨fun h ↦ ⟨h.measurable, ?_⟩, fun ⟨hmeas, hind⟩ ↦
    isStrongDependencyGraph_iff.mpr ⟨hmeas, fun A B hAB _ ↦ hind.indepFun_finset A B hAB hmeas⟩⟩
  have huniv : (⊥ : SimpleGraph V).IsIndepSet (Set.univ : Set V) :=
    fun _ _ _ _ _ hadj ↦ by simp at hadj
  exact (h.iIndepFun_indepSet huniv).precomp
    (g := fun v : V ↦ (⟨v, Set.mem_univ v⟩ : (Set.univ : Set V)))
    (fun _ _ h_eq ↦ congrArg Subtype.val h_eq)

/-- Disjoint non-adjacent finite sets have independent `TauCeti.Probability.blockSigma` algebras. -/
theorem IsStrongDependencyGraph.indep_blockSigma_finset {G : SimpleGraph V} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} (h : IsStrongDependencyGraph G X μ) {A B : Finset V} (hAB : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    Indep (TauCeti.Probability.blockSigma X (A : Set V))
      (TauCeti.Probability.blockSigma X (B : Set V)) μ := by
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict,
    TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  exact (IndepFun_iff_Indep _ _ _).mp (h.indepFun_finset hAB hadj)

/-- Infinite-subset block $\sigma$-algebra lifting for disjoint non-adjacent $U, W \subseteq V$. -/
theorem IsStrongDependencyGraph.indep_blockSigma {G : SimpleGraph V} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : IsStrongDependencyGraph G X μ) {U W : Set V}
    (hUW : Disjoint U W) (hadj : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) :
    Indep (TauCeti.Probability.blockSigma X U) (TauCeti.Probability.blockSigma X W) μ := by
  have hfin_B : ∀ B : {B : Finset V // (B : Set V) ⊆ W},
      Indep (TauCeti.Probability.blockSigma X U)
        (TauCeti.Probability.blockSigma X (B.val : Set V)) μ := by
    intro B
    rw [← iSup_blockSigma_finset_subset X U]
    refine indep_iSup_of_directed_le ?_ ?_ ?_ (directed_blockSigma_finset_subset X U)
    · exact fun A ↦
        h.indep_blockSigma_finset (Finset.disjoint_coe.mp (hUW.mono A.property B.property))
        fun a ha b hb ↦ hadj a (A.property ha) b (B.property hb)
    · exact fun A ↦ TauCeti.Probability.blockSigma_le (A.val : Set V) fun a _ ↦ h.measurable a
    · exact TauCeti.Probability.blockSigma_le (B.val : Set V) fun b _ ↦ h.measurable b
  rw [← iSup_blockSigma_finset_subset X W]
  refine (indep_iSup_of_directed_le ?_ ?_ ?_ (directed_blockSigma_finset_subset X W)).symm
  · exact fun B ↦ (hfin_B B).symm
  · exact fun B ↦ TauCeti.Probability.blockSigma_le (B.val : Set V) fun b _ ↦ h.measurable b
  · exact TauCeti.Probability.blockSigma_le U fun u _ ↦ h.measurable u

/-- Block $\sigma$-algebra independence when $1 < \mathrm{edist}_G(u, w)$ ($u \in U, w \in W$). -/
theorem IsStrongDependencyGraph.indep_blockSigma_of_one_lt_edist {G : SimpleGraph V}
    {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) {U W : Set V}
    (hed : ∀ u ∈ U, ∀ w ∈ W, 1 < G.edist u w) :
    Indep (TauCeti.Probability.blockSigma X U) (TauCeti.Probability.blockSigma X W) μ := by
  obtain ⟨hUW, hadj⟩ := G.disjoint_and_forall_not_adj_iff_one_lt_edist.mpr hed
  exact h.indep_blockSigma hUW hadj

/-- Block-factor functoriality: measurable maps of finite supports $S(v)$ of a mutually independent
family $Y$ have strong dependency graph $H$ when overlapping supports are $H$-adjacent. -/
theorem isStrongDependencyGraph_blockFactor {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Y : ∀ i, Ω → β i} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ) (S : V → Finset ι)
    (φ : ∀ v : V, (∀ i : S v, β i.val) → α v) (hφ : ∀ v, Measurable (φ v))
    (hX : ∀ v ω, X v ω = φ v (fun i : S v ↦ Y i.val ω)) (H : SimpleGraph V)
    (hH : ∀ u v, u ≠ v → ¬ Disjoint (S u) (S v) → H.Adj u v) :
    IsStrongDependencyGraph H X μ := by
  rw [show X = fun v ω ↦ φ v (fun i : S v ↦ Y i.val ω) from funext₂ hX, isStrongDependencyGraph_iff]
  refine ⟨fun v ↦ (hφ v).comp (Measurable.of_eval fun i ↦ hY_meas i.val), fun A B hAB hadj ↦ ?_⟩
  classical
  let SA : Finset ι := A.biUnion S
  let SB : Finset ι := B.biUnion S
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rcases Finset.mem_biUnion.mp hiA with ⟨a, ha, hia⟩
    rcases Finset.mem_biUnion.mp hiB with ⟨b, hb, hib⟩
    exact hadj a ha b hb (hH a b (fun h_eq ↦ Finset.disjoint_left.mp hAB ha (h_eq ▸ hb))
      (Finset.not_disjoint_iff.mpr ⟨i, hia, hib⟩))
  have hΦA : Measurable (fun (g : ∀ i : SA, β i.val) (a : A) ↦
      φ a.val (fun j : S a.val ↦ g ⟨j.val, Finset.mem_biUnion.mpr ⟨a.val, a.property,
        j.property⟩⟩)) :=
    Measurable.of_eval fun a ↦ (hφ a.val).comp (Measurable.of_eval fun j ↦
      measurable_pi_apply (⟨j.val, Finset.mem_biUnion.mpr ⟨a.val, a.property, j.property⟩⟩ : SA))
  have hΦB : Measurable (fun (g : ∀ i : SB, β i.val) (b : B) ↦
      φ b.val (fun j : S b.val ↦ g ⟨j.val, Finset.mem_biUnion.mpr ⟨b.val, b.property,
        j.property⟩⟩)) :=
    Measurable.of_eval fun b ↦ (hφ b.val).comp (Measurable.of_eval fun j ↦
      measurable_pi_apply (⟨j.val, Finset.mem_biUnion.mpr ⟨b.val, b.property, j.property⟩⟩ : SB))
  exact (hY_indep.indepFun_finset SA SB hdisj hY_meas).comp hΦA hΦB

/-- $k$-independence of $X$ on $G$ under $\mu$, defined via `G.graphPower k`. -/
def IsKIndependent (G : SimpleGraph V) (k : ℕ) (X : ∀ v, Ω → α v)
    (μ : Measure Ω := by volume_tac) : Prop :=
  IsStrongDependencyGraph (G.graphPower k) X μ

/-- Definitional unfolding of `ProbabilityTheory.IsKIndependent`. -/
theorem isKIndependent_def (G : SimpleGraph V) (k : ℕ) (X : ∀ v, Ω → α v) (μ : Measure Ω) :
    IsKIndependent G k X μ = IsStrongDependencyGraph (G.graphPower k) X μ := by rfl

/-- Equivalence of `ProbabilityTheory.IsKIndependent` with strong dependency on `G.graphPower k`. -/
theorem isKIndependent_iff_isStrongDependencyGraph {G : SimpleGraph V} {k : ℕ}
    {X : ∀ v, Ω → α v} {μ : Measure Ω} :
    IsKIndependent G k X μ ↔ IsStrongDependencyGraph (G.graphPower k) X μ := by rfl

/-- Every coordinate $X_v$ of a $k$-independent random field is measurable. -/
theorem IsKIndependent.measurable {G : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (h : IsKIndependent G k X μ) (v : V) : Measurable (X v) :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).measurable v

/-- On a probability space, `0`-independence coincides with measurability plus `iIndepFun`. -/
@[simp]
theorem isKIndependent_zero_iff {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    IsKIndependent G 0 X μ ↔ (∀ v, Measurable (X v)) ∧ iIndepFun X μ := by
  rw [isKIndependent_iff_isStrongDependencyGraph, G.graphPower_zero,
    isStrongDependencyGraph_bot_iff]

/-- $1$-independence with respect to $G$ coincides with having $G$ as a strong dependency graph. -/
@[simp]
theorem isKIndependent_one_iff {G : SimpleGraph V} {X : ∀ v, Ω → α v} {μ : Measure Ω} :
    IsKIndependent G 1 X μ ↔ IsStrongDependencyGraph G X μ := by
  rw [isKIndependent_iff_isStrongDependencyGraph, G.graphPower_one]

/-- Monotonicity in $k$: $k_1 \le k_2$ implies $k_1$-independence $\implies$ $k_2$-independence. -/
theorem IsKIndependent.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (hk : k₁ ≤ k₂) (h : IsKIndependent G k₁ X μ) : IsKIndependent G k₂ X μ :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).mono (SimpleGraph.graphPower_mono le_rfl hk)

/-- Monotonicity in the graph: $G \le H$ implies $k$-independence on $G$ $\implies$ $H$. -/
theorem IsKIndependent.mono_graph {G H : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (hGH : G ≤ H) (h : IsKIndependent G k X μ) : IsKIndependent H k X μ :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).mono (SimpleGraph.graphPower_mono hGH le_rfl)

/-- Coordinatewise postcomposition by measurable maps preserves $k$-independence. -/
theorem IsKIndependent.comp {G : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    (h : IsKIndependent G k X μ) {γ : V → Type*} [∀ v, MeasurableSpace (γ v)]
    {φ : ∀ v, α v → γ v} (hφ : ∀ v, Measurable (φ v)) :
    IsKIndependent G k (fun v ω ↦ φ v (X v ω)) μ :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).comp hφ

/-- Finite-subset extended-distance characterization of $k$-independence. -/
theorem isKIndependent_iff_lt_edist {G : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} :
    IsKIndependent G k X μ ↔
      (∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, (k : ℕ∞) < G.edist a b) →
          IndepFun (fun ω (a : A) ↦ X a.val ω) (fun ω (b : B) ↦ X b.val ω) μ := by
  rw [isKIndependent_iff_isStrongDependencyGraph, isStrongDependencyGraph_iff]
  refine and_congr_right' ⟨fun h A B hed ↦ ?_, fun h A B hAB hadj ↦ ?_⟩
  · obtain ⟨hAB, hadj⟩ := (G.disjoint_and_forall_not_graphPower_adj_iff_lt_edist (k := k)
      (s := (A : Set V)) (t := (B : Set V))).mpr fun a ha b hb ↦ hed a ha b hb
    exact h A B (Finset.disjoint_coe.mp hAB) fun a ha b hb ↦ hadj a ha b hb
  · exact h A B fun a ha b hb ↦ (G.disjoint_and_forall_not_graphPower_adj_iff_lt_edist (k := k)
      (s := (A : Set V)) (t := (B : Set V))).mp ⟨Finset.disjoint_coe.mpr hAB, hadj⟩ a ha b hb

/-- Block $\sigma$-algebra independence under $\mathrm{edist}_G(u, w) > k$ ($u \in U, w \in W$). -/
theorem IsKIndependent.indep_blockSigma {G : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : IsKIndependent G k X μ) {U W : Set V}
    (hed : ∀ u ∈ U, ∀ w ∈ W, (k : ℕ∞) < G.edist u w) :
    Indep (TauCeti.Probability.blockSigma X U) (TauCeti.Probability.blockSigma X W) μ := by
  obtain ⟨hUW, hadj⟩ :=
    (G.disjoint_and_forall_not_graphPower_adj_iff_lt_edist (k := k)).mpr hed
  exact (isKIndependent_iff_isStrongDependencyGraph.mp h).indep_blockSigma hUW hadj

/-- Block $\sigma$-algebra and extended-distance characterization of $k$-independence on a
probability space. -/
theorem isKIndependent_iff_indep_blockSigma {G : SimpleGraph V} {k : ℕ} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsKIndependent G k X μ ↔
      (∀ v, Measurable (X v)) ∧
        ∀ U W : Set V, (∀ u ∈ U, ∀ w ∈ W, (k : ℕ∞) < G.edist u w) →
          Indep (TauCeti.Probability.blockSigma X U) (TauCeti.Probability.blockSigma X W) μ := by
  refine ⟨fun h ↦ ⟨h.measurable, fun _ _ hed ↦ h.indep_blockSigma hed⟩,
    fun ⟨hmeas, h⟩ ↦ isKIndependent_iff_lt_edist.mpr ⟨hmeas, fun A B hed ↦ ?_⟩⟩
  have hind := h (A : Set V) (B : Set V) fun a ha b hb ↦ hed a ha b hb
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict,
    TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict] at hind
  exact (IndepFun_iff_Indep _ _ _).mpr hind

/-- Arbitrary-subset block $\sigma$-algebra characterization of `IsStrongDependencyGraph` on a
probability space. -/
theorem isStrongDependencyGraph_iff_indep_blockSigma {G : SimpleGraph V} {X : ∀ v, Ω → α v}
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsStrongDependencyGraph G X μ ↔
      (∀ v, Measurable (X v)) ∧
        ∀ U W : Set V, (∀ u ∈ U, ∀ w ∈ W, 1 < G.edist u w) →
          Indep (TauCeti.Probability.blockSigma X U) (TauCeti.Probability.blockSigma X W) μ := by
  simpa only [isKIndependent_one_iff, Nat.cast_one] using
    isKIndependent_iff_indep_blockSigma (G := G) (k := 1) (X := X) (μ := μ)

/-- Finite block $\sigma$-algebras are independent of `tailSigmaAlgebra X` on locally finite $G$. -/
theorem IsStrongDependencyGraph.indep_blockSigma_finset_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) (A : Finset V) :
    Indep (TauCeti.Probability.blockSigma X (A : Set V)) (tailSigmaAlgebra X) μ := by
  let N : Set V := (A : Set V) ∪ ⋃ a ∈ (A : Set V), G.neighborSet a
  have hN : N.Finite :=
    A.finite_toSet.union (A.finite_toSet.biUnion fun a _ ↦ Set.toFinite (G.neighborSet a))
  let F : Finset V := hN.toFinset
  have hAF : Disjoint (A : Set V) (F : Set V)ᶜ := by
    rw [Set.disjoint_compl_right_iff_subset, Set.Finite.coe_toFinset]; exact Set.subset_union_left
  have hadj : ∀ a ∈ (A : Set V), ∀ w ∈ (F : Set V)ᶜ, ¬ G.Adj a w := fun a ha w hw hadj_aw ↦
    hw (by rw [Set.Finite.coe_toFinset]; exact Set.mem_union_right _ (Set.mem_biUnion ha hadj_aw))
  exact indep_of_indep_of_le (h.indep_blockSigma hAF hadj) le_rfl
    (tailSigmaAlgebra_le_blockSigma_compl X F)

/-- `TauCeti.Probability.blockSigma X Set.univ` is independent of `tailSigmaAlgebra X`. -/
theorem IsStrongDependencyGraph.indep_blockSigma_univ_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) :
    Indep (TauCeti.Probability.blockSigma X Set.univ) (tailSigmaAlgebra X) μ := by
  rw [← iSup_blockSigma_finset_subset X (Set.univ : Set V)]
  refine indep_iSup_of_directed_le (fun A ↦ h.indep_blockSigma_finset_tail A.val)
    (fun A ↦ TauCeti.Probability.blockSigma_le (A.val : Set V) fun a _ ↦ h.measurable a)
    (tailSigmaAlgebra_le h.measurable) (directed_blockSigma_finset_subset X (Set.univ : Set V))

/-- On a probability space, if $G$ is a locally finite strong dependency graph for $X$, then
`tailSigmaAlgebra X` is independent of itself under $\mu$. -/
theorem IsStrongDependencyGraph.indep_self_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) :
    Indep (tailSigmaAlgebra X) (tailSigmaAlgebra X) μ :=
  indep_of_indep_of_le h.indep_blockSigma_univ_tail (tailSigmaAlgebra_le_blockSigma_univ X) le_rfl

/-- Zero–one law on locally finite strong dependency graphs. -/
theorem IsStrongDependencyGraph.measure_eq_zero_or_one_of_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) {E : Set Ω} (hE : MeasurableSet[tailSigmaAlgebra X] E) :
    μ E = 0 ∨ μ E = 1 :=
  measure_eq_zero_or_one_of_indep_self h.indep_self_tail hE

/-- Real-valued zero–one law on locally finite strong dependency graphs. -/
theorem IsStrongDependencyGraph.measureReal_eq_zero_or_one_of_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {X : ∀ v, Ω → α v} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsStrongDependencyGraph G X μ) {E : Set Ω} (hE : MeasurableSet[tailSigmaAlgebra X] E) :
    μ.real E = 0 ∨ μ.real E = 1 :=
  (h.measure_eq_zero_or_one_of_tail hE).imp (fun h0 ↦ by simp [Measure.real, h0])
    (fun h1 ↦ by simp [Measure.real, h1])

/-- Full-field independence from `tailSigmaAlgebra X` for $k$-independent fields. -/
theorem IsKIndependent.indep_blockSigma_univ_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsKIndependent G k X μ) :
    Indep (TauCeti.Probability.blockSigma X Set.univ) (tailSigmaAlgebra X) μ :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).indep_blockSigma_univ_tail

/-- Self-independence of `tailSigmaAlgebra X` for $k$-independent fields on locally finite $G$. -/
theorem IsKIndependent.indep_self_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsKIndependent G k X μ) :
    Indep (tailSigmaAlgebra X) (tailSigmaAlgebra X) μ :=
  (isKIndependent_iff_isStrongDependencyGraph.mp h).indep_self_tail

/-- Zero–one law for $k$-independent random fields on a locally finite graph $G$. -/
theorem IsKIndependent.measure_eq_zero_or_one_of_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsKIndependent G k X μ) {E : Set Ω}
    (hE : MeasurableSet[tailSigmaAlgebra X] E) :
    μ E = 0 ∨ μ E = 1 :=
  measure_eq_zero_or_one_of_indep_self h.indep_self_tail hE

/-- Real-valued zero–one law for $k$-independent fields on a locally finite graph $G$. -/
theorem IsKIndependent.measureReal_eq_zero_or_one_of_tail {G : SimpleGraph V}
    [SimpleGraph.LocallyFinite G] {k : ℕ} {X : ∀ v, Ω → α v} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsKIndependent G k X μ) {E : Set Ω}
    (hE : MeasurableSet[tailSigmaAlgebra X] E) :
    μ.real E = 0 ∨ μ.real E = 1 :=
  (h.measure_eq_zero_or_one_of_tail hE).imp (fun h0 ↦ by simp [Measure.real, h0])
    (fun h1 ↦ by simp [Measure.real, h1])

section MovingConjunctionSeparation

open unitInterval
open scoped ENNReal

/-- The two-block moving conjunction field $M_n(\omega) = \omega_n \wedge \omega_{n + 1}$ on
$\mathbb{N} \to \mathrm{Bool}$. -/
def movingConjField (n : ℕ) (ω : ℕ → Bool) : Bool := ω n && ω (n + 1)

/-- Definitional unfolding of `ProbabilityTheory.movingConjField`. -/
theorem movingConjField_def :
    movingConjField = fun (n : ℕ) (ω : ℕ → Bool) ↦ ω n && ω (n + 1) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.movingConjField`. -/
@[simp, grind =]
theorem movingConjField_apply (n : ℕ) (ω : ℕ → Bool) :
    movingConjField n ω = (ω n && ω (n + 1)) := by rfl

/-- Every coordinate of `ProbabilityTheory.movingConjField` is measurable. -/
theorem measurable_movingConjField (n : ℕ) : Measurable (movingConjField n) := by
  have hand : Measurable (fun x : Bool × Bool ↦ x.1 && x.2) := measurable_of_countable _
  have h1 : Measurable (fun ω : ℕ → Bool ↦ ω n) := measurable_pi_apply n
  have h2 : Measurable (fun ω : ℕ → Bool ↦ ω (n + 1)) := measurable_pi_apply (n + 1)
  exact hand.comp (h1.prodMk h2)

/-- Under any product Bernoulli measure on $\mathbb{N} \to \mathrm{Bool}$,
`SimpleGraph.natLineGraph` is a strong dependency graph for `movingConjField`. -/
theorem isStrongDependencyGraph_natLineGraph_movingConjField (p : I) :
    IsStrongDependencyGraph SimpleGraph.natLineGraph movingConjField
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  let S : ℕ → Finset ℕ := fun n ↦ {n, n + 1}
  let φ : ∀ n : ℕ, (S n → Bool) → Bool := fun n g ↦
    g ⟨n, by simp [S]⟩ && g ⟨n + 1, by simp [S]⟩
  have hY_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false p)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hφ : ∀ n : ℕ, Measurable (φ n) := fun n ↦ by
    have hand : Measurable (fun x : Bool × Bool ↦ x.1 && x.2) := measurable_of_countable _
    have h1 : Measurable (fun g : S n → Bool ↦ g ⟨n, by simp [S]⟩) := measurable_pi_apply _
    have h2 : Measurable (fun g : S n → Bool ↦ g ⟨n + 1, by simp [S]⟩) := measurable_pi_apply _
    exact hand.comp (h1.prodMk h2)
  refine isStrongDependencyGraph_blockFactor measurable_pi_apply hY_indep S φ hφ
    (fun _ _ ↦ by simp [φ]) SimpleGraph.natLineGraph fun u v huv hov ↦ ?_
  rcases Finset.not_disjoint_iff.mp hov with ⟨i, hiu, hiv⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiu hiv
  rw [SimpleGraph.natLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- Under any product Bernoulli measure on $\mathbb{N} \to \mathrm{Bool}$, `movingConjField` is
$1$-independent with respect to `SimpleGraph.natLineGraph`. -/
theorem isKIndependent_one_natLineGraph_movingConjField (p : I) :
    IsKIndependent SimpleGraph.natLineGraph 1 movingConjField
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) :=
  isKIndependent_one_iff.mpr (isStrongDependencyGraph_natLineGraph_movingConjField p)

private lemma measure_infinitePi_bernoulli_pi_true (p : I) (S : Finset ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)
        ((S : Set ℕ).pi fun _ ↦ ({true} : Set Bool)) =
      ((toNNReal p : ℝ≥0∞)) ^ S.card := by
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
  have hsing : bernoulliMeasure true false p ({true} : Set Bool) = (toNNReal p : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide)
  simp

private lemma coe_toNNReal_half :
    ((toNNReal (⟨1 / 2, by norm_num⟩ : I) : ℝ≥0∞)) = (2 : ℝ≥0∞)⁻¹ := by
  have hnn : toNNReal (⟨1 / 2, by norm_num⟩ : I) = (2 : NNReal)⁻¹ := by
    ext; norm_num [coe_toNNReal]
  rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- Under parameter $p \in [0, 1]$, $\{M_n = \mathrm{true}\}$ has probability $p^2$. -/
theorem measure_movingConjField_true (p : I) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)
        (movingConjField n ⁻¹' {true}) = ((toNNReal p : ℝ≥0∞)) ^ 2 := by
  have hpre : movingConjField n ⁻¹' ({true} : Set Bool) =
      (({n, n + 1} : Finset ℕ) : Set ℕ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω; simp [movingConjField_apply]
  rw [hpre, measure_infinitePi_bernoulli_pi_true, Finset.card_pair (by omega)]

/-- At $p = 1/2$, $\{M_n = \mathrm{true}\}$ has probability $1 / 4$ (including $n = 0, 1$). -/
theorem measure_movingConjField_true_half (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (movingConjField n ⁻¹' {true}) = 1 / 4 := by
  rw [measure_movingConjField_true, coe_toNNReal_half, ← ENNReal.inv_pow]; norm_num

/-- At $p = 1/2$, $\{M_0 = \mathrm{true}\}$ has probability $1 / 4$. -/
theorem measure_movingConjField_zero_true_half :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (movingConjField 0 ⁻¹' {true}) = 1 / 4 :=
  measure_movingConjField_true_half 0

/-- At $p = 1/2$, $\{M_1 = \mathrm{true}\}$ has probability $1 / 4$. -/
theorem measure_movingConjField_one_true_half :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (movingConjField 1 ⁻¹' {true}) = 1 / 4 :=
  measure_movingConjField_true_half 1

/-- Under parameter $p \in [0, 1]$, $\{M_0 = \mathrm{true}\} \cap \{M_1 = \mathrm{true}\}$ has
probability $p^3$. -/
theorem measure_movingConjField_zero_inter_one_true (p : I) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)
        (movingConjField 0 ⁻¹' {true} ∩ movingConjField 1 ⁻¹' {true}) =
      ((toNNReal p : ℝ≥0∞)) ^ 3 := by
  have hpre : movingConjField 0 ⁻¹' ({true} : Set Bool) ∩
        movingConjField 1 ⁻¹' ({true} : Set Bool) =
      (({0, 1, 2} : Finset ℕ) : Set ℕ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, movingConjField_apply,
      Bool.and_eq_true, zero_add, Finset.coe_insert, Finset.coe_singleton, Set.mem_pi,
      Set.mem_insert_iff]
    exact ⟨fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ i hi ↦ by rcases hi with rfl | rfl | rfl <;> assumption,
      fun h ↦ ⟨⟨h 0 (Or.inl rfl), h 1 (Or.inr (Or.inl rfl))⟩,
        ⟨h 1 (Or.inr (Or.inl rfl)), h 2 (Or.inr (Or.inr rfl))⟩⟩⟩
  rw [hpre, measure_infinitePi_bernoulli_pi_true]; rfl

/-- At $p = 1/2$, $\{M_0 = \mathrm{true}\} \cap \{M_1 = \mathrm{true}\}$ has probability $1 / 8$. -/
theorem measure_movingConjField_zero_inter_one_true_half :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (movingConjField 0 ⁻¹' {true} ∩ movingConjField 1 ⁻¹' {true}) = 1 / 8 := by
  rw [measure_movingConjField_zero_inter_one_true, coe_toNNReal_half, ← ENNReal.inv_pow]; norm_num

/-- For $p \in (0, 1)$ (in particular $p = 1/2$, where $1 / 8 \ne 1 / 16$), $M_0$ and $M_1$ are not
independent. -/
theorem not_indepFun_movingConjField_zero_one {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ IndepFun (movingConjField 0) (movingConjField 1)
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  intro hind
  have hmul := hind.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  rw [measure_movingConjField_zero_inter_one_true, measure_movingConjField_true,
    measure_movingConjField_true] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  have hcoe : ((toNNReal p : NNReal) : ℝ) = (p : ℝ) := rfl
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, hcoe] at hreal
  have hlt : (p : ℝ) ^ 2 * (p : ℝ) ^ 2 < (p : ℝ) ^ 3 := by
    calc (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (p : ℝ) ^ 3 * (p : ℝ) := by ring
      _ < (p : ℝ) ^ 3 * 1 := mul_lt_mul_of_pos_left hp1 (pow_pos hp0 3)
      _ = (p : ℝ) ^ 3 := mul_one _
  linarith

/-- For $p \in (0, 1)$, $\bot$ is not a strong dependency graph for `movingConjField`. -/
theorem not_isStrongDependencyGraph_bot_movingConjField {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ¬ IsStrongDependencyGraph (⊥ : SimpleGraph ℕ) movingConjField
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) :=
  fun h ↦ not_indepFun_movingConjField_zero_one hp0 hp1
    (h.indepFun (by simp) (by decide : (0 : ℕ) ≠ 1))

/-- For $p \in (0, 1)$, `movingConjField` is not $0$-independent on `SimpleGraph.natLineGraph`. -/
theorem not_isKIndependent_zero_natLineGraph_movingConjField {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ¬ IsKIndependent SimpleGraph.natLineGraph 0 movingConjField
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  rw [isKIndependent_iff_isStrongDependencyGraph, SimpleGraph.natLineGraph.graphPower_zero]
  exact not_isStrongDependencyGraph_bot_movingConjField hp0 hp1

/-- The site-$2$ modified moving conjunction field $\widetilde{M}$ on $\mathbb{N} \to
\mathrm{Bool}$, replacing site $2$ by $M_1$ while matching `movingConjField` elsewhere. -/
def movingConjSiteTwoField (n : ℕ) (ω : ℕ → Bool) : Bool :=
  if n = 2 then movingConjField 1 ω else movingConjField n ω

/-- Definitional unfolding of `ProbabilityTheory.movingConjSiteTwoField`. -/
theorem movingConjSiteTwoField_def :
    movingConjSiteTwoField = fun (n : ℕ) (ω : ℕ → Bool) ↦
      if n = 2 then movingConjField 1 ω else movingConjField n ω := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.movingConjSiteTwoField`. -/
@[simp, grind =]
theorem movingConjSiteTwoField_apply (n : ℕ) (ω : ℕ → Bool) :
    movingConjSiteTwoField n ω =
      (if n = 2 then movingConjField 1 ω else movingConjField n ω) := by rfl

/-- Every coordinate of `ProbabilityTheory.movingConjSiteTwoField` is measurable. -/
theorem measurable_movingConjSiteTwoField (n : ℕ) : Measurable (movingConjSiteTwoField n) := by
  by_cases hn : n = 2
  · rw [show movingConjSiteTwoField n = movingConjField 1 by ext ω; simp [hn]]
    exact measurable_movingConjField 1
  · rw [show movingConjSiteTwoField n = movingConjField n by ext ω; simp [hn]]
    exact measurable_movingConjField n

/-- For $p \in (0, 1)$, `SimpleGraph.natLineGraph` fails to be a strong dependency graph for
`ProbabilityTheory.movingConjSiteTwoField`. -/
theorem not_isStrongDependencyGraph_natLineGraph_movingConjSiteTwoField {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ IsStrongDependencyGraph SimpleGraph.natLineGraph movingConjSiteTwoField
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  intro h
  have h02 := h.indepFun (by norm_num [SimpleGraph.natLineGraph_adj]) (by decide : (0 : ℕ) ≠ 2)
  rw [show movingConjSiteTwoField 0 = movingConjField 0 by ext ω; simp,
    show movingConjSiteTwoField 2 = movingConjField 1 by ext ω; simp] at h02
  exact not_indepFun_movingConjField_zero_one hp0 hp1 h02

/-- Nontrivial positive witness for `ProbabilityTheory.IsStrongDependencyGraph`. -/
theorem exists_nontrivial_isStrongDependencyGraph :
    ∃ (V Ω : Type) (_ : Nontrivial V) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω)
      (G : SimpleGraph V) (_ : SimpleGraph.LocallyFinite G) (_ : ∃ u v, G.Adj u v)
      (_ : ∃ u v, (1 : ℕ∞) < G.edist u v) (X : V → Ω → Bool) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ), ¬ IsStrongDependencyGraph ⊥ X μ ∧
      IsStrongDependencyGraph G X μ := by
  let p : I := ⟨1 / 2, by norm_num⟩
  exact ⟨ℕ, ℕ → Bool, inferInstance, inferInstance, inferInstance, SimpleGraph.natLineGraph,
    inferInstance, ⟨0, 1, by norm_num [SimpleGraph.natLineGraph_adj]⟩,
    ⟨0, 2, by norm_num [SimpleGraph.edist_natLineGraph]⟩, movingConjField,
    Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p, inferInstance,
    ⟨not_isStrongDependencyGraph_bot_movingConjField (by norm_num [p]) (by norm_num [p]),
      isStrongDependencyGraph_natLineGraph_movingConjField p⟩⟩

/-- Nontrivial negative witness for `ProbabilityTheory.IsStrongDependencyGraph`. -/
theorem exists_nontrivial_not_isStrongDependencyGraph :
    ∃ (V Ω : Type) (_ : Nontrivial V) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω)
      (G : SimpleGraph V) (_ : SimpleGraph.LocallyFinite G) (_ : ∃ u v, G.Adj u v)
      (_ : ∃ u v, (1 : ℕ∞) < G.edist u v) (X : V → Ω → Bool) (_ : ∀ v, Measurable (X v))
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
      ¬ IsStrongDependencyGraph G X μ := by
  let p : I := ⟨1 / 2, by norm_num⟩
  exact ⟨ℕ, ℕ → Bool, inferInstance, inferInstance, inferInstance, SimpleGraph.natLineGraph,
    inferInstance, ⟨0, 1, by norm_num [SimpleGraph.natLineGraph_adj]⟩,
    ⟨0, 2, by norm_num [SimpleGraph.edist_natLineGraph]⟩, movingConjSiteTwoField,
    measurable_movingConjSiteTwoField,
    Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p, inferInstance,
    not_isStrongDependencyGraph_natLineGraph_movingConjSiteTwoField
      (by norm_num [p]) (by norm_num [p])⟩

/-- Nontrivial positive witness for `ProbabilityTheory.IsKIndependent` ($1$-independent yet not
$0$-independent). -/
theorem exists_nontrivial_isKIndependent :
    ∃ (V Ω : Type) (_ : Nontrivial V) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω)
      (G : SimpleGraph V) (_ : SimpleGraph.LocallyFinite G) (_ : ∃ u v, G.Adj u v)
      (_ : ∃ u v, (1 : ℕ∞) < G.edist u v) (X : V → Ω → Bool) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ), ¬ IsKIndependent G 0 X μ ∧ IsKIndependent G 1 X μ := by
  let p : I := ⟨1 / 2, by norm_num⟩
  exact ⟨ℕ, ℕ → Bool, inferInstance, inferInstance, inferInstance, SimpleGraph.natLineGraph,
    inferInstance, ⟨0, 1, by norm_num [SimpleGraph.natLineGraph_adj]⟩,
    ⟨0, 2, by norm_num [SimpleGraph.edist_natLineGraph]⟩, movingConjField,
    Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p, inferInstance,
    ⟨not_isKIndependent_zero_natLineGraph_movingConjField (by norm_num [p]) (by norm_num [p]),
      isKIndependent_one_natLineGraph_movingConjField p⟩⟩

/-- Nontrivial negative witness for `ProbabilityTheory.IsKIndependent`. -/
theorem exists_nontrivial_not_isKIndependent :
    ∃ (V Ω : Type) (_ : Nontrivial V) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω)
      (G : SimpleGraph V) (_ : SimpleGraph.LocallyFinite G) (_ : ∃ u v, G.Adj u v)
      (_ : ∃ u v, (1 : ℕ∞) < G.edist u v) (X : V → Ω → Bool) (_ : ∀ v, Measurable (X v))
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
      ¬ IsKIndependent G 0 X μ := by
  let p : I := ⟨1 / 2, by norm_num⟩
  exact ⟨ℕ, ℕ → Bool, inferInstance, inferInstance, inferInstance, SimpleGraph.natLineGraph,
    inferInstance, ⟨0, 1, by norm_num [SimpleGraph.natLineGraph_adj]⟩,
    ⟨0, 2, by norm_num [SimpleGraph.edist_natLineGraph]⟩, movingConjField,
    measurable_movingConjField, Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p,
    inferInstance,
    not_isKIndependent_zero_natLineGraph_movingConjField (by norm_num [p]) (by norm_num [p])⟩

end MovingConjunctionSeparation

end ProbabilityTheory

end DependencyAndTail
