module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Domination
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Combinatorics.Grid.IntLattice

/-!
# Closed-Ball Vietoris–Rips Complexes, Integer Lattice Bridges, and Zaremsky's Conjecture

This module develops closed-ball (`≤ r`) Vietoris–Rips complexes on arbitrary pseudometric spaces,
`1`-skeleton and flag-complex structure for `SimpleGraph.ripsComplex`, isometric induced-subgraph
restriction identities (including coordinatewise boxes in `SimpleGraph.intLatticeGraph`), the
canonical simplicial and geometric-realization equivalence between
`(SimpleGraph.intLatticeGraph n).ripsComplex r` and
`AbstractSimplicialComplex.vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) r`, and the canonical
formulation of Zaremsky's Vietoris–Rips contractibility conjecture for $\mathbb{Z}^n$ together with
unconditional proofs for $n = 0, 1$ and the $r = 0 < n$ sharpness counterexample.

## Main declarations

- `AbstractSimplicialComplex.vietorisRipsComplexLE`,
  `AbstractSimplicialComplex.mem_vietorisRipsComplexLE_iff_diam_le`,
  `AbstractSimplicialComplex.vietorisRipsComplexLE_eq_cliqueComplex`,
  `AbstractSimplicialComplex.oneSkeleton_vietorisRipsComplexLE`,
  `AbstractSimplicialComplex.isFlag_vietorisRipsComplexLE`:
  closed-ball (`dist x y ≤ r`) Vietoris–Rips complexes on pseudometric spaces, diameter
  characterization, `1`-skeleton graph, and flagness.
- `SimpleGraph.ripsGraph`, `SimpleGraph.ripsComplex_eq_cliqueComplex_ripsGraph`,
  `SimpleGraph.oneSkeleton_ripsComplex`, `SimpleGraph.isFlag_ripsComplex`,
  `SimpleGraph.induce_ripsComplex_eq_restrict`,
  `SimpleGraph.intLatticeGraph_induce_Icc_ripsComplex_eq_restrict`:
  the scale-`r` Rips graph of a simple graph, flagness of `SimpleGraph.ripsComplex`, and isometric
  induced-subgraph restriction identities.
- `SimpleGraph.dist_piLp_one_int_eq_intL1Dist`,
  `SimpleGraph.intLatticeRipsToVietorisRipsLE`,
  `SimpleGraph.vietorisRipsLEToIntLatticeRips`,
  `SimpleGraph.intLatticeRipsRealizationHomeomorph`:
  exact metric, simplicial, and realization bridges between `(intLatticeGraph n).ripsComplex r`
  and `vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) r`.
- `SimpleGraph.ZaremskyRipsContractibilityConjectureAt`,
  `SimpleGraph.ZaremskyRipsContractibilityConjecture`,
  `SimpleGraph.zaremskyRipsContractibilityConjectureAt_iff_vietorisRipsComplexLE`,
  `SimpleGraph.zaremskyRipsContractibilityConjectureAt_zero`,
  `SimpleGraph.zaremskyRipsContractibilityConjectureAt_one`,
  `SimpleGraph.not_contractibleSpace_intLatticeGraph_ripsComplex_zero`:
  Zaremsky's conjecture for $\mathrm{VR}(\mathbb{Z}^n; r)$, proved base cases $n = 0, 1$, and
  sharpness witness at $r = 0 < n$.

## References

* Raju Kumar Gupta, Sourav Sarkar, Samir Shukla, *On the Vietoris-Rips Complexes of Integer
  Lattices*, arXiv:2511.04238 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.SetLike

/-! ### 1. Closed-Ball Vietoris–Rips Complexes on Pseudometric Spaces -/

namespace AbstractSimplicialComplex
section ClosedVietorisRips

open PreAbstractSimplicialComplex (SimplicialMap)

/-- The closed-ball Vietoris–Rips complex $\mathrm{VR}_{\le}(X; r)$ of a pseudometric space $X$ at
scale $r \ge 0$, whose faces are all nonempty finite subsets $\sigma \subseteq X$ satisfying
$\mathrm{dist}(x, y) \le r$ for all $x, y \in \sigma$. -/
def vietorisRipsComplexLE (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    AbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]; exact hr⟩

/-- Definitional equation for `AbstractSimplicialComplex.vietorisRipsComplexLE`. -/
lemma vietorisRipsComplexLE_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    (vietorisRipsComplexLE X r hr).faces =
      {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r} := rfl

/-- Membership characterization for `vietorisRipsComplexLE`. -/
@[simp, grind =] theorem mem_vietorisRipsComplexLE_iff {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {hr : 0 ≤ r} {σ : Finset X} :
    σ ∈ vietorisRipsComplexLE X r hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := Iff.rfl

/-- Diameter characterization: `σ ∈ vietorisRipsComplexLE X r hr` iff `σ` is nonempty and
`Metric.diam (σ : Set X) ≤ r`. -/
theorem mem_vietorisRipsComplexLE_iff_diam_le {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {hr : 0 ≤ r} {σ : Finset X} :
    σ ∈ vietorisRipsComplexLE X r hr ↔ σ.Nonempty ∧ Metric.diam (σ : Set X) ≤ r := by
  rw [mem_vietorisRipsComplexLE_iff]
  exact ⟨fun ⟨hσ, hdist⟩ ↦ ⟨hσ, Metric.diam_le_of_forall_dist_le hr hdist⟩,
    fun ⟨hσ, hdiam⟩ ↦ ⟨hσ, fun x hx y hy ↦
      (Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy).trans hdiam⟩⟩

/-- Monotonicity of `vietorisRipsComplexLE` in the scale parameter `r`. -/
theorem vietorisRipsComplexLE_mono (X : Type*) [PseudoMetricSpace X] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) :
    vietorisRipsComplexLE X r₁ hr₁ ≤ vietorisRipsComplexLE X r₂ hr₂ :=
  fun _ ⟨hσ, hd⟩ ↦ ⟨hσ, fun x hx y hy ↦ (hd x hx y hy).trans h⟩

/-- Strict-threshold Vietoris–Rips subcomplex inclusion
$\mathrm{VR}_{<}(X; r) \le \mathrm{VR}_{\le}(X; r)$ for every $r > 0$. -/
theorem vietorisRipsComplex_le_vietorisRipsComplexLE (X : Type*) [PseudoMetricSpace X]
    (r : ℝ) (hr : 0 < r) :
    vietorisRipsComplex X r hr ≤ vietorisRipsComplexLE X r hr.le :=
  fun _ ⟨hσ, hd⟩ ↦ ⟨hσ, fun x hx y hy ↦ (hd x hx y hy).le⟩

/-- Scale-interleaving subcomplex inclusion
$\mathrm{VR}_{\le}(X; r_1) \le \mathrm{VR}_{<}(X; r_2)$ whenever $0 \le r_1 < r_2$. -/
theorem vietorisRipsComplexLE_le_vietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (h : r₁ < r₂) :
    vietorisRipsComplexLE X r₁ hr₁ ≤ vietorisRipsComplex X r₂ hr₂ :=
  fun _ ⟨hσ, hd⟩ ↦ ⟨hσ, fun x hx y hy ↦ (hd x hx y hy).trans_lt h⟩

/-- Canonical simplicial inclusion
$\mathrm{VR}_{\le}(X; r_1) \to \mathrm{VR}_{\le}(X; r_2)$ for $r_1 \le r_2$. -/
def vietorisRipsComplexLEInclusion (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) :
    SimplicialMap (vietorisRipsComplexLE X r₁ hr₁).toPreAbstractSimplicialComplex
      (vietorisRipsComplexLE X r₂ hr₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (vietorisRipsComplexLE_mono X hr₁ hr₂ h)

@[simp] theorem vietorisRipsComplexLEInclusion_apply (X : Type*) [PseudoMetricSpace X]
    [DecidableEq X] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) (x : X) :
    vietorisRipsComplexLEInclusion X hr₁ hr₂ h x = x :=
  SimplicialMap.inclusion_apply _ x

/-- `vietorisRipsComplexLE X r hr` coincides with the Whitney clique complex of the threshold graph
`SimpleGraph.fromRel (fun x y : X ↦ dist x y ≤ r)`. -/
theorem vietorisRipsComplexLE_eq_cliqueComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ)
    (hr : 0 ≤ r) :
    vietorisRipsComplexLE X r hr =
      (SimpleGraph.fromRel (fun x y : X ↦ dist x y ≤ r)).cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_vietorisRipsComplexLE_iff, SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.isClique_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hne ↦ ⟨hne, Or.inl (h x hx y hy)⟩,
    fun h x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [dist_self]; exact hr
  · rcases (h hx hy hxy).2 with h1 | h2
    · exact h1
    · rwa [dist_comm]

/-- The `1`-skeleton of `vietorisRipsComplexLE X r hr` is
`SimpleGraph.fromRel (fun x y : X ↦ dist x y ≤ r)`. -/
theorem oneSkeleton_vietorisRipsComplexLE (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    (vietorisRipsComplexLE X r hr).oneSkeleton =
      SimpleGraph.fromRel (fun x y : X ↦ dist x y ≤ r) := by
  rw [vietorisRipsComplexLE_eq_cliqueComplex, SimpleGraph.oneSkeleton_cliqueComplex]

/-- Adjacency in `(vietorisRipsComplexLE X r hr).oneSkeleton` holds iff `x ≠ y` and
`dist x y ≤ r`. -/
@[simp, grind =] theorem oneSkeleton_vietorisRipsComplexLE_adj {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {hr : 0 ≤ r} {x y : X} :
    (vietorisRipsComplexLE X r hr).oneSkeleton.Adj x y ↔ x ≠ y ∧ dist x y ≤ r := by
  rw [oneSkeleton_vietorisRipsComplexLE, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (fun h' ↦ dist_comm x y ▸ h'), Or.inl⟩

/-- Every closed-ball Vietoris–Rips complex `vietorisRipsComplexLE X r hr` is a flag complex. -/
theorem isFlag_vietorisRipsComplexLE (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    (vietorisRipsComplexLE X r hr).IsFlag := by
  rw [vietorisRipsComplexLE_eq_cliqueComplex]
  exact SimpleGraph.isFlag_cliqueComplex _

/-- Restricting `vietorisRipsComplexLE X r hr` to `S ⊆ X` yields `vietorisRipsComplexLE S r hr`. -/
@[simp] theorem restrict_vietorisRipsComplexLE (X : Type*) [PseudoMetricSpace X] (S : Set X)
    (r : ℝ) (hr : 0 ≤ r) :
    (vietorisRipsComplexLE X r hr).restrict S = vietorisRipsComplexLE S r hr := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_restrict_iff, mem_vietorisRipsComplexLE_iff, mem_vietorisRipsComplexLE_iff,
    Finset.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · exact h x.val (Finset.mem_image_of_mem _ hx) y.val (Finset.mem_image_of_mem _ hy)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact h a ha b hb

/-- On a metric space `X`, the scale-`0` closed-ball Vietoris–Rips complex is the discrete complex
`⊥`. -/
@[simp] theorem vietorisRipsComplexLE_zero (X : Type*) [MetricSpace X] :
    vietorisRipsComplexLE X 0 le_rfl = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_vietorisRipsComplexLE_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  refine ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩, ?_⟩
  · rw [Finset.mem_singleton]
    exact dist_le_zero.mp (h y hy x hx)
  · rwa [Finset.mem_singleton.mp hy]
  · rintro ⟨x, rfl⟩
    exact ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]⟩

/-- Separation witness on `ℤ`: `{0, 1}` belongs to `vietorisRipsComplexLE ℤ 1`. -/
theorem pair_zero_one_mem_vietorisRipsComplexLE_int :
    ({0, 1} : Finset ℤ) ∈ vietorisRipsComplexLE ℤ 1 zero_le_one := by
  rw [mem_vietorisRipsComplexLE_iff]
  refine ⟨Finset.insert_nonempty 0 {1}, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
    rcases Finset.mem_insert.mp hy with rfl | hy1
  · simp
  · rw [Finset.mem_singleton.mp hy1]; simp [Int.dist_eq]
  · rw [Finset.mem_singleton.mp hx1]; simp
  · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1]; simp

/-- Separation witness on `ℤ`: `{0, 1}` does not belong to the strict-threshold complex
`vietorisRipsComplex ℤ 1`. -/
theorem pair_zero_one_notMem_vietorisRipsComplex_int :
    ({0, 1} : Finset ℤ) ∉ vietorisRipsComplex ℤ 1 zero_lt_one := by
  rw [mem_vietorisRipsComplex_iff]
  rintro ⟨_, h⟩
  have h01 := h 0 (Finset.mem_insert_self 0 {1}) 1
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  simp [Int.dist_eq] at h01

end ClosedVietorisRips
end AbstractSimplicialComplex

/-! ### 2. `SimpleGraph.ripsGraph`, Flagness of `ripsComplex`, and Isometric Subgraphs -/

namespace SimpleGraph
section RipsGraphAndInduce

variable {V : Type*}

/-- The scale-`r` Vietoris–Rips threshold graph `G.ripsGraph r` of a simple graph `G`, in which
`u` and `v` are adjacent iff `u ≠ v`, `G.Reachable u v`, and `G.dist u v ≤ r`. -/
def ripsGraph (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r
  symm := ⟨fun _ _ ⟨hne, hreach, hd⟩ ↦ ⟨hne.symm, hreach.symm, G.dist_comm ▸ hd⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `SimpleGraph.ripsGraph`. -/
lemma ripsGraph_def (G : SimpleGraph V) (r : ℕ) :
    G.ripsGraph r =
      { Adj := fun u v ↦ u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r
        symm := ⟨fun _ _ ⟨hne, hreach, hd⟩ ↦ ⟨hne.symm, hreach.symm, G.dist_comm ▸ hd⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.ripsGraph`. -/
@[simp, grind =] theorem ripsGraph_adj {G : SimpleGraph V} {r : ℕ} {u v : V} :
    (G.ripsGraph r).Adj u v ↔ u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r := Iff.rfl

/-- `SimpleGraph.ripsGraph` is monotone in the scale parameter `r`. -/
theorem ripsGraph_mono (G : SimpleGraph V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.ripsGraph r₁ ≤ G.ripsGraph r₂ :=
  fun _ _ ⟨hne, hr, hd⟩ ↦ ⟨hne, hr, hd.trans h⟩

/-- At scale `0`, `G.ripsGraph 0` is the edgeless graph `⊥`. -/
@[simp] theorem ripsGraph_zero (G : SimpleGraph V) : G.ripsGraph 0 = ⊥ := by
  ext u v
  simp only [ripsGraph_adj, bot_adj, Nat.le_zero, iff_false, not_and]
  intro hne hreach hd0
  exact absurd hd0 (hreach.pos_dist_of_ne hne).ne'

/-- At scale `1`, `G.ripsGraph 1` recovers `G`. -/
@[simp] theorem ripsGraph_one (G : SimpleGraph V) : G.ripsGraph 1 = G := by
  ext u v
  simp only [ripsGraph_adj]
  refine ⟨fun ⟨hne, hreach, hd⟩ ↦ ?_, fun hadj ↦ ⟨hadj.ne, hadj.reachable, ?_⟩⟩
  · have hpos : 0 < G.dist u v := hreach.pos_dist_of_ne hne
    exact dist_eq_one_iff_adj.mp (by omega)
  · rw [dist_eq_one_iff_adj.mpr hadj]

/-- `G.ripsComplex r` coincides with the Whitney clique complex `(G.ripsGraph r).cliqueComplex`. -/
theorem ripsComplex_eq_cliqueComplex_ripsGraph (G : SimpleGraph V) (r : ℕ) :
    G.ripsComplex r = (G.ripsGraph r).cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_ripsComplex_iff, mem_cliqueComplex_iff, isClique_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv hne ↦ ⟨hne, (h u hu v hv).1, (h u hu v hv).2⟩,
    fun h u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨Reachable.refl u, by simp⟩
  · exact ⟨(h hu hv huv).2.1, (h hu hv huv).2.2⟩

/-- The `1`-skeleton of `G.ripsComplex r` is `G.ripsGraph r`. -/
@[simp] theorem oneSkeleton_ripsComplex (G : SimpleGraph V) (r : ℕ) :
    (G.ripsComplex r).oneSkeleton = G.ripsGraph r := by
  rw [ripsComplex_eq_cliqueComplex_ripsGraph, oneSkeleton_cliqueComplex]

/-- Every graph Vietoris–Rips complex `G.ripsComplex r` is a flag complex. -/
theorem isFlag_ripsComplex (G : SimpleGraph V) (r : ℕ) : (G.ripsComplex r).IsFlag := by
  rw [ripsComplex_eq_cliqueComplex_ripsGraph]
  exact isFlag_cliqueComplex _

/-- At scale `0`, `G.ripsComplex 0` is the discrete abstract simplicial complex `⊥`. -/
@[simp] theorem ripsComplex_zero (G : SimpleGraph V) : G.ripsComplex 0 = ⊥ := by
  rw [ripsComplex_eq_cliqueComplex_ripsGraph, ripsGraph_zero, cliqueComplex_bot]

/-- At scale `1`, `G.ripsComplex 1` coincides with the Whitney clique complex `G.cliqueComplex`. -/
@[simp] theorem ripsComplex_one (G : SimpleGraph V) : G.ripsComplex 1 = G.cliqueComplex := by
  rw [ripsComplex_eq_cliqueComplex_ripsGraph, ripsGraph_one]

/-- If `S : Set V` is isometrically embedded in `G` (preserving reachability and graph distance),
then `(G.induce S).ripsGraph r = (G.ripsGraph r).induce S`. -/
theorem induce_ripsGraph_eq {G : SimpleGraph V} {S : Set V}
    (hreach : ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
      (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ G.Reachable u v)
    (hdist : ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
      (G.induce S).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v)
    (r : ℕ) :
    (G.induce S).ripsGraph r = (G.ripsGraph r).induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [ripsGraph_adj, induce_adj, ne_eq, Subtype.mk.injEq, hreach hu hv, hdist hu hv]

/-- **Isometric induced-subgraph restriction identity**: if `S : Set V` preserves reachability and
graph distance in `G.induce S`, then `(G.induce S).ripsComplex r = (G.ripsComplex r).restrict S`. -/
theorem induce_ripsComplex_eq_restrict {G : SimpleGraph V} {S : Set V}
    (hreach : ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
      (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ G.Reachable u v)
    (hdist : ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
      (G.induce S).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v)
    (r : ℕ) :
    (G.induce S).ripsComplex r = (G.ripsComplex r).restrict S := by
  rw [ripsComplex_eq_cliqueComplex_ripsGraph, induce_ripsGraph_eq hreach hdist,
    ← restrict_cliqueComplex, ← ripsComplex_eq_cliqueComplex_ripsGraph]

end RipsGraphAndInduce

section IntLatticeBoxes

open Combinatorics.Grid

private lemma exists_walk_induce_Icc_length_eq_intL1Dist {n : ℕ} {a b : Fin n → ℤ}
    (x y : Set.Icc a b) :
    ∃ w : ((intLatticeGraph n).induce (Set.Icc a b)).Walk x y,
      w.length = intL1Dist x.val y.val := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, intL1Dist x.val y.val = k := ⟨intL1Dist x.val y.val, rfl⟩
  induction k generalizing x with
  | zero =>
    have hxy : x = y := Subtype.ext (intL1Dist_eq_zero_iff.mp hk)
    subst hxy
    exact ⟨Walk.nil, by simp⟩
  | succ k ih =>
    have hne : x.val ≠ y.val := fun h ↦ by rw [h, intL1Dist_self] at hk; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x.val i ≠ y.val i := by
      by_contra! hall; exact hne (funext hall)
    let step : ℤ := if x.val i < y.val i then 1 else -1
    let x'_val : Fin n → ℤ := x.val + intAxisPoint n i step
    have hx'_mem : x'_val ∈ Set.Icc a b := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j = i
        · rw [hj]
          have hxa : a i ≤ x.val i := x.property.1 i
          have hya : a i ≤ y.val i := y.property.1 i
          simp only [x'_val, Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step]
          split_ifs with hlt <;> omega
        · simpa [x'_val, hj] using x.property.1 j
      · by_cases hj : j = i
        · rw [hj]
          have hxb : x.val i ≤ b i := x.property.2 i
          have hyb : y.val i ≤ b i := y.property.2 i
          simp only [x'_val, Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step]
          split_ifs with hlt <;> omega
        · simpa [x'_val, hj] using x.property.2 j
    have hadj : (intLatticeGraph n).Adj x.val x'_val := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [x'_val, hj], ?_⟩
      simp only [x'_val, Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
      split_ifs <;> omega
    have hdist : intL1Dist x'_val y.val = k := by
      have hcast : (intL1Dist x'_val y.val : ℤ) = (intL1Dist x.val y.val : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x'_val j - y.val j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x.val j - y.val j|) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |x'_val j - y.val j| =
            ∑ j ∈ Finset.univ.erase i, |x.val j - y.val j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [x'_val, Finset.ne_of_mem_erase hj]
        rw [hrest, show x'_val i = x.val i + step by simp [x'_val]]
        simp only [step, ← Int.natCast_natAbs]
        split_ifs <;> omega
      omega
    obtain ⟨p, hp⟩ := ih ⟨x'_val, hx'_mem⟩ hdist
    have hadj_ind : ((intLatticeGraph n).induce (Set.Icc a b)).Adj x ⟨x'_val, hx'_mem⟩ :=
      induce_adj.mpr hadj
    exact ⟨Walk.cons hadj_ind p, by rw [Walk.length_cons, hp, hdist, hk]⟩

/-- Any two lattice points in an axis-aligned box `Set.Icc a b` are reachable inside the induced
subgraph `(intLatticeGraph n).induce (Set.Icc a b)`. -/
theorem intLatticeGraph_induce_Icc_reachable {n : ℕ} {a b : Fin n → ℤ}
    (x y : Set.Icc a b) :
    ((intLatticeGraph n).induce (Set.Icc a b)).Reachable x y :=
  let ⟨w, _⟩ := exists_walk_induce_Icc_length_eq_intL1Dist x y; ⟨w⟩

/-- Axis-aligned boxes `Set.Icc a b` are isometrically embedded in `intLatticeGraph n`. -/
@[simp] theorem intLatticeGraph_induce_Icc_dist {n : ℕ} {a b : Fin n → ℤ}
    (x y : Set.Icc a b) :
    ((intLatticeGraph n).induce (Set.Icc a b)).dist x y = intL1Dist x.val y.val := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_induce_Icc_length_eq_intL1Dist x y
    exact (((intLatticeGraph n).induce (Set.Icc a b)).dist_le w).trans hw.le
  · obtain ⟨w, hw⟩ := (intLatticeGraph_induce_Icc_reachable x y).exists_walk_length_eq_dist
    have hmap : (w.map (Embedding.induce (Set.Icc a b)).toHom).length = w.length :=
      Walk.length_map _ _
    exact (intL1Dist_le_walk_length (w.map (Embedding.induce (Set.Icc a b)).toHom)).trans
      (hmap.trans hw).le

/-- On any axis-aligned box `Set.Icc a b` in $\mathbb{Z}^n$, the Rips complex of the induced
subgraph coincides with the vertex restriction of `(intLatticeGraph n).ripsComplex r`. -/
@[simp] theorem intLatticeGraph_induce_Icc_ripsComplex_eq_restrict {n : ℕ} (a b : Fin n → ℤ)
    (r : ℕ) :
    ((intLatticeGraph n).induce (Set.Icc a b)).ripsComplex r =
      ((intLatticeGraph n).ripsComplex r).restrict (Set.Icc a b) :=
  induce_ripsComplex_eq_restrict
    (fun _ hu _ hv ↦
      ⟨fun _ ↦ (connected_intLatticeGraph n) _ _,
        fun _ ↦ intLatticeGraph_induce_Icc_reachable ⟨_, hu⟩ ⟨_, hv⟩⟩)
    (fun _ hu _ hv ↦
      (intLatticeGraph_induce_Icc_dist ⟨_, hu⟩ ⟨_, hv⟩).trans
        (intLatticeGraph_dist_eq_intL1Dist _ _).symm)
    r

end IntLatticeBoxes

/-! ### 3. Metric and Simplicial Bridge to `PiLp 1 (fun _ : Fin n ↦ ℤ)` -/

section PiLpBridge

open Combinatorics.Grid

/-- The $\ell_1$ metric on `PiLp 1 (fun _ : Fin n ↦ ℤ)` equals the real cast of
`Combinatorics.Grid.intL1Dist`. -/
theorem dist_piLp_one_int_eq_intL1Dist {n : ℕ}
    (x y : PiLp 1 (fun _ : Fin n ↦ ℤ)) :
    Dist.dist x y = (intL1Dist (WithLp.ofLp x) (WithLp.ofLp y) : ℝ) := by
  rw [PiLp.dist_eq_sum (by simp), ENNReal.toReal_one, div_one, Real.rpow_one,
    intL1Dist_def, intL1Norm_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_one, Int.dist_eq]
  have hcast : ((WithLp.ofLp x i : ℝ) - (WithLp.ofLp y i : ℝ)) =
      ((WithLp.ofLp x i - WithLp.ofLp y i : ℤ) : ℝ) := (Int.cast_sub _ _).symm
  rw [hcast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; rfl

/-- Canonical simplicial map from `(intLatticeGraph n).ripsComplex r` to
`vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) r` via `WithLp.toLp 1`. -/
def intLatticeRipsToVietorisRipsLE (n r : ℕ) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((intLatticeGraph n).ripsComplex r).toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.vietorisRipsComplexLE
        (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ)
        (Nat.cast_nonneg r)).toPreAbstractSimplicialComplex where
  toFun := WithLp.toLp 1
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_ripsComplex_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_vietorisRipsComplexLE_iff]
    refine ⟨hσ.1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [dist_piLp_one_int_eq_intL1Dist, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Nat.cast_le,
      ← intLatticeGraph_dist_eq_intL1Dist]
    exact (hσ.2 u hu v hv).2

/-- Definitional equation for `SimpleGraph.intLatticeRipsToVietorisRipsLE`. -/
lemma intLatticeRipsToVietorisRipsLE_def (n r : ℕ) :
    ⇑(intLatticeRipsToVietorisRipsLE n r) = WithLp.toLp 1 := rfl

@[simp, grind =] theorem intLatticeRipsToVietorisRipsLE_apply (n r : ℕ) (x : Fin n → ℤ) :
    intLatticeRipsToVietorisRipsLE n r x = WithLp.toLp 1 x := rfl

/-- Canonical inverse simplicial map from
`vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) r` to `(intLatticeGraph n).ripsComplex r` via
`WithLp.ofLp`. -/
def vietorisRipsLEToIntLatticeRips (n r : ℕ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (AbstractSimplicialComplex.vietorisRipsComplexLE
        (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ)
        (Nat.cast_nonneg r)).toPreAbstractSimplicialComplex
      ((intLatticeGraph n).ripsComplex r).toPreAbstractSimplicialComplex where
  toFun := WithLp.ofLp
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_vietorisRipsComplexLE_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_ripsComplex_iff]
    refine ⟨hσ.1.image _, fun u hu v hv ↦ ⟨(connected_intLatticeGraph n) u v, ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hd := hσ.2 x hx y hy
    rwa [dist_piLp_one_int_eq_intL1Dist, Nat.cast_le,
      ← intLatticeGraph_dist_eq_intL1Dist] at hd

/-- Definitional equation for `SimpleGraph.vietorisRipsLEToIntLatticeRips`. -/
lemma vietorisRipsLEToIntLatticeRips_def (n r : ℕ) :
    ⇑(vietorisRipsLEToIntLatticeRips n r) = WithLp.ofLp := rfl

@[simp, grind =] theorem vietorisRipsLEToIntLatticeRips_apply (n r : ℕ)
    (x : PiLp 1 (fun _ : Fin n ↦ ℤ)) :
    vietorisRipsLEToIntLatticeRips n r x = WithLp.ofLp x := rfl

/-- Canonical homeomorphism between the geometric realizations of
`(intLatticeGraph n).ripsComplex r` and
`vietorisRipsComplexLE (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)`. -/
def intLatticeRipsRealizationHomeomorph (n r : ℕ) :
    ((intLatticeGraph n).ripsComplex r).Realization ≃ₜ
      (AbstractSimplicialComplex.vietorisRipsComplexLE
        (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization :=
  (intLatticeRipsToVietorisRipsLE n r).realizationHomeomorph
    (vietorisRipsLEToIntLatticeRips n r)
    (DFunLike.ext _ _ fun x ↦ by simp)
    (DFunLike.ext _ _ fun x ↦ by simp)

/-- Definitional equation for `SimpleGraph.intLatticeRipsRealizationHomeomorph`. -/
lemma intLatticeRipsRealizationHomeomorph_def (n r : ℕ) :
    intLatticeRipsRealizationHomeomorph n r =
      (intLatticeRipsToVietorisRipsLE n r).realizationHomeomorph
        (vietorisRipsLEToIntLatticeRips n r)
        (DFunLike.ext _ _ fun x ↦ by simp)
        (DFunLike.ext _ _ fun x ↦ by simp) := rfl

@[simp] theorem intLatticeRipsRealizationHomeomorph_apply (n r : ℕ)
    (z : ((intLatticeGraph n).ripsComplex r).Realization) :
    intLatticeRipsRealizationHomeomorph n r z =
      (intLatticeRipsToVietorisRipsLE n r).realizationMap z := by
  rw [intLatticeRipsRealizationHomeomorph_def]
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply _ _ _ _ z

@[simp] theorem intLatticeRipsRealizationHomeomorph_symm_apply (n r : ℕ)
    (z : (AbstractSimplicialComplex.vietorisRipsComplexLE
      (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization) :
    (intLatticeRipsRealizationHomeomorph n r).symm z =
      (vietorisRipsLEToIntLatticeRips n r).realizationMap z := by
  rw [intLatticeRipsRealizationHomeomorph_def]
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply _ _ _ _ z

end PiLpBridge

/-! ### 4. Zaremsky's Conjecture, Unconditional Base Cases, and Sharpness Witness -/

section ZaremskyConjecture

open Combinatorics.Grid

/-- **Zaremsky's Vietoris–Rips Contractibility Conjecture at dimension $n$**: for every integer
scale $r \ge n$, the geometric realization of the Vietoris–Rips complex
`((SimpleGraph.intLatticeGraph n).ripsComplex r).Realization` of $\mathbb{Z}^n$ equipped with the
Manhattan ($\ell_1$ word) metric is contractible.

References:
- Matthew C. B. Zaremsky, *"Contractible Vietoris–Rips complexes of $\mathbb{Z}^n$"*,
  *Proc. Amer. Math. Soc.*, 2025.
- Žiga Virk, *"Contractibility of the Rips complexes of integer lattices via local domination"*,
  *Trans. Amer. Math. Soc.* **378** (2025), no. 3, 1755–1770, Section 6. -/
def ZaremskyRipsContractibilityConjectureAt (n : ℕ) : Prop :=
  ∀ r : ℕ, n ≤ r → ContractibleSpace (((intLatticeGraph n).ripsComplex r).Realization)

/-- Definitional equation for `SimpleGraph.ZaremskyRipsContractibilityConjectureAt`. -/
lemma zaremskyRipsContractibilityConjectureAt_def (n : ℕ) :
    ZaremskyRipsContractibilityConjectureAt n =
      (∀ r : ℕ, n ≤ r → ContractibleSpace (((intLatticeGraph n).ripsComplex r).Realization)) := rfl

/-- Unfolding characterization of `SimpleGraph.ZaremskyRipsContractibilityConjectureAt`. -/
@[simp, grind =] theorem zaremskyRipsContractibilityConjectureAt_iff {n : ℕ} :
    ZaremskyRipsContractibilityConjectureAt n ↔
      ∀ r : ℕ, n ≤ r → ContractibleSpace (((intLatticeGraph n).ripsComplex r).Realization) :=
  Iff.rfl

/-- Equivalence of `ZaremskyRipsContractibilityConjectureAt n` with contractibility of the
closed-ball pseudometric Vietoris–Rips complex on `PiLp 1 (fun _ : Fin n ↦ ℤ)`. -/
theorem zaremskyRipsContractibilityConjectureAt_iff_vietorisRipsComplexLE {n : ℕ} :
    ZaremskyRipsContractibilityConjectureAt n ↔
      ∀ r : ℕ, n ≤ r →
        ContractibleSpace
          (AbstractSimplicialComplex.vietorisRipsComplexLE
            (PiLp 1 (fun _ : Fin n ↦ ℤ)) (r : ℝ) (Nat.cast_nonneg r)).Realization := by
  rw [zaremskyRipsContractibilityConjectureAt_iff]
  refine forall₂_congr fun r _ ↦ ?_
  let e := intLatticeRipsRealizationHomeomorph n r
  exact ⟨fun _ ↦ e.symm.contractibleSpace, fun _ ↦ e.contractibleSpace⟩

/-- **Zaremsky's Vietoris–Rips Contractibility Conjecture**: for all dimensions $n \in \mathbb{N}$
and integer scales $r \ge n$, the Vietoris–Rips complex of $\mathbb{Z}^n$ in the Manhattan metric is
contractible.

References:
- Matthew C. B. Zaremsky, *"Contractible Vietoris–Rips complexes of $\mathbb{Z}^n$"*,
  *Proc. Amer. Math. Soc.*, 2025.
- Žiga Virk, *"Contractibility of the Rips complexes of integer lattices via local domination"*,
  *Trans. Amer. Math. Soc.* **378** (2025), no. 3, 1755–1770, Section 6. -/
def ZaremskyRipsContractibilityConjecture : Prop :=
  ∀ n : ℕ, ZaremskyRipsContractibilityConjectureAt n

/-- Definitional equation for `SimpleGraph.ZaremskyRipsContractibilityConjecture`. -/
lemma zaremskyRipsContractibilityConjecture_def :
    ZaremskyRipsContractibilityConjecture =
      (∀ n : ℕ, ZaremskyRipsContractibilityConjectureAt n) := rfl

/-- Unfolding characterization of `SimpleGraph.ZaremskyRipsContractibilityConjecture`. -/
@[simp, grind =] theorem zaremskyRipsContractibilityConjecture_iff :
    ZaremskyRipsContractibilityConjecture ↔
      ∀ n : ℕ, ZaremskyRipsContractibilityConjectureAt n := Iff.rfl

/-- Unconditional proof of `ZaremskyRipsContractibilityConjectureAt 0`: $\mathbb{Z}^0$ has a single
point, so its Vietoris–Rips complex at every scale $r$ is a cone and hence contractible. -/
theorem zaremskyRipsContractibilityConjectureAt_zero :
    ZaremskyRipsContractibilityConjectureAt 0 := by
  intro r _
  let L := (intLatticeGraph 0).ripsComplex r
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := 0)
    ⟨L.singleton_mem 0, fun σ hσ ↦ ?_⟩
  have heq : insert (0 : Fin 0 → ℤ) σ = σ :=
    Finset.insert_eq_of_mem <| by
      obtain ⟨u, hu⟩ := (L.isRelLowerSet_faces hσ).1
      rwa [Subsingleton.elim 0 u]
  rwa [heq]

/-- `ZaremskyRipsContractibilityConjecture` is equivalent to holding for all positive dimensions
$n > 0$. -/
theorem zaremskyRipsContractibilityConjecture_iff_forall_pos :
    ZaremskyRipsContractibilityConjecture ↔
      ∀ n : ℕ, 0 < n → ZaremskyRipsContractibilityConjectureAt n := by
  rw [zaremskyRipsContractibilityConjecture_iff]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact zaremskyRipsContractibilityConjectureAt_zero
  · exact h n hpos

private lemma contractibleSpace_ripsComplex_intLattice_one_restrict_interval {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k : ℕ) (a b : ℤ), a ≤ b → (b - a).toNat = k →
      ContractibleSpace
        (((intLatticeGraph 1).ripsComplex r).restrict
          {x : Fin 1 → ℤ | a ≤ x 0 ∧ x 0 ≤ b}).Realization := by
  intro k
  induction k with
  | zero =>
    intro a b hab hlen
    have hab_eq : a = b := by omega
    subst hab_eq
    let S : Set (Fin 1 → ℤ) := {x : Fin 1 → ℤ | a ≤ x 0 ∧ x 0 ≤ a}
    let x₀ : S := ⟨fun _ ↦ a, le_rfl, le_rfl⟩
    have hsub : Subsingleton S := ⟨fun u v ↦ Subtype.ext <| funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i]
      exact le_antisymm (u.property.2.trans v.property.1) (v.property.2.trans u.property.1)⟩
    let L := ((intLatticeGraph 1).ripsComplex r).restrict S
    exact AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := x₀)
      ⟨L.singleton_mem x₀, fun σ hσ ↦ by
        obtain ⟨u, hu⟩ := (L.isRelLowerSet_faces hσ).1
        rwa [Finset.insert_eq_of_mem (Subsingleton.elim x₀ u ▸ hu)]⟩
  | succ k ih =>
    intro a b hab hlen
    have hab_lt : a < b := by omega
    let K := (intLatticeGraph 1).ripsComplex r
    let S : Set (Fin 1 → ℤ) := {x : Fin 1 → ℤ | a ≤ x 0 ∧ x 0 ≤ b}
    let B : Set (Fin 1 → ℤ) := {x : Fin 1 → ℤ | a + 1 ≤ x 0 ∧ x 0 ≤ b}
    have hBS : B ⊆ S := fun x hx ↦ ⟨by have := hx.1; omega, hx.2⟩
    have hdiff : S \ B = {fun _ : Fin 1 ↦ a} := by
      ext x
      simp only [Set.mem_sdiff, S, B, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨ha, _⟩, hnot⟩ ↦ funext fun i ↦ ?_, fun hEq ↦ ?_⟩
      · rw [Fin.fin_one_eq_zero i]; omega
      · rw [hEq]; refine ⟨⟨le_rfl, hab⟩, ?_⟩; dsimp only; omega
    have hfin : (S \ B).Finite := by rw [hdiff]; exact Set.finite_singleton _
    let y₀ : Fin 1 → ℤ := fun _ ↦ a + 1
    have hy₀B : y₀ ∈ B := ⟨le_rfl, by dsimp only [y₀]; omega⟩
    have hdom : ∀ x ∈ S, x ∉ B → ∃ y ∈ B, ∀ z ∈ S,
        (z = x ∨ K.oneSkeleton.Adj x z) → (z = y ∨ K.oneSkeleton.Adj y z) := by
      intro x hxS hxB
      refine ⟨y₀, hy₀B, fun z hzS hxz ↦ ?_⟩
      have hxa : x = fun _ ↦ a := by
        have hmem : x ∈ S \ B := ⟨hxS, hxB⟩
        rwa [hdiff, Set.mem_singleton_iff] at hmem
      have hdist_xz : intL1Dist x z ≤ r := by
        rcases hxz with rfl | hadj
        · simp
        · rw [oneSkeleton_ripsComplex, ripsGraph_adj, intLatticeGraph_dist_eq_intL1Dist] at hadj
          exact hadj.2.2
      have hdist_xz0 : (x 0 - z 0).natAbs ≤ r := by
        simpa [intL1Dist_def, intL1Norm_def] using hdist_xz
      have hza : a ≤ z 0 := hzS.1
      have hx0 : x 0 = a := congrFun hxa 0
      have hdist_yz0 : (y₀ 0 - z 0).natAbs ≤ r := by dsimp only [y₀]; omega
      have hdist_yz : intL1Dist y₀ z ≤ r := by
        simpa [intL1Dist_def, intL1Norm_def] using hdist_yz0
      by_cases hzy : z = y₀
      · exact Or.inl hzy
      · refine Or.inr ?_
        rw [oneSkeleton_ripsComplex, ripsGraph_adj, intLatticeGraph_dist_eq_intL1Dist]
        exact ⟨Ne.symm hzy, (connected_intLatticeGraph 1) y₀ z, hdist_yz⟩
    obtain ⟨e⟩ := (isFlag_ripsComplex (intLatticeGraph 1)
      r).nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset hBS hfin hdom
    have hcB : ContractibleSpace (K.restrict B).Realization :=
      ih (a + 1) b (by omega) (by omega)
    exact e.contractibleSpace

/-- **Unconditional proof of Zaremsky's Conjecture for $n = 1$**: for every integer scale $r \ge 1$,
the Vietoris–Rips complex `((intLatticeGraph 1).ripsComplex r).Realization` of $\mathbb{Z}$ is
contractible. -/
theorem zaremskyRipsContractibilityConjectureAt_one :
    ZaremskyRipsContractibilityConjectureAt 1 := by
  intro r hr
  have : Nonempty (Fin 1 → ℤ) := ⟨0⟩
  refine ((intLatticeGraph 1).ripsComplex
    r).contractibleSpace_realization_of_forall_finset_subset_contractible fun F ↦ ?_
  let M : ℕ := F.sup fun x ↦ (x 0).natAbs
  refine ⟨{x : Fin 1 → ℤ | -(M : ℤ) ≤ x 0 ∧ x 0 ≤ (M : ℤ)}, fun x hx ↦ ?_,
    contractibleSpace_ripsComplex_intLattice_one_restrict_interval hr
      (2 * M) (-(M : ℤ)) (M : ℤ) (by omega) (by omega)⟩
  have hle : (x 0).natAbs ≤ M := Finset.le_sup (f := fun z : Fin 1 → ℤ ↦ (z 0).natAbs) hx
  exact ⟨by omega, by omega⟩

/-- **Sharpness witness ($r = 0 < n$, path-connectedness)**: for every $n \ge 1$, the scale-$0$
Vietoris–Rips complex of $\mathbb{Z}^n$ is not path-connected. -/
theorem not_pathConnectedSpace_intLatticeGraph_ripsComplex_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ PathConnectedSpace (((intLatticeGraph n).ripsComplex 0).Realization) := by
  rw [ripsComplex_zero]
  intro hpc
  let L : AbstractSimplicialComplex (Fin n → ℤ) := ⊥
  let e₁ : Fin n → ℤ := fun _ ↦ 1
  have hne : (0 : Fin n → ℤ) ≠ e₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [e₁] at h0
  obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ hpc (L.vertex 0) (L.vertex e₁)
  have hconn := (isConnected_range γ.continuous).isPreconnected
  have hsub : Set.range γ ⊆ ({L.vertex 0} : Set L.Realization) :=
    hconn.subset_left_of_subset_union (isOpen_discrete _) (isOpen_discrete _)
      disjoint_compl_right (fun x _ ↦ em (x ∈ ({L.vertex 0} : Set L.Realization)))
      ⟨L.vertex 0, Set.mem_range.mpr ⟨0, γ.source⟩, rfl⟩
  have hmem : L.vertex e₁ ∈ ({L.vertex 0} : Set L.Realization) :=
    hsub (Set.mem_range.mpr ⟨1, γ.target⟩)
  exact hne (L.vertex_injective (Set.mem_singleton_iff.mp hmem).symm)

/-- **Sharpness witness ($r = 0 < n$, contractibility)**: for every $n \ge 1$, the scale-$0$
Vietoris–Rips complex of $\mathbb{Z}^n$ is not contractible, showing that the lower bound $r \ge n$
in `ZaremskyRipsContractibilityConjectureAt n` cannot be dropped. -/
theorem not_contractibleSpace_intLatticeGraph_ripsComplex_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContractibleSpace (((intLatticeGraph n).ripsComplex 0).Realization) := by
  intro hc
  have hpc : PathConnectedSpace (((intLatticeGraph n).ripsComplex 0).Realization) :=
    ((TopologicalSpace.isConnBelow_one_iff _).mp
      (TopologicalSpace.IsConnBelow.of_contractibleSpace 1)).2
  exact not_pathConnectedSpace_intLatticeGraph_ripsComplex_zero hn hpc

end ZaremskyConjecture
end SimpleGraph
