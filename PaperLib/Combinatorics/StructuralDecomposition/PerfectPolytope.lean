module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Berge
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.StrongPerfectGraphTheorem
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Stable-Set Polytopes, Lovász's Size-Product Criterion, and Polyhedral Perfect Duality

This module develops the polyhedral, combinatorial, and optimization characterizations of perfect
and Berge graphs on top of the Strong Perfect Graph Theorem in
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.StrongPerfectGraphTheorem`, all under
standard Lean axioms: every deep polyhedral and size-product equivalence is derived directly from
`PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`.

1. **Stable-set and fractional clique-constrained polytopes (`def:sd_stab_qstab`,
   `prop:sd_polytope_basic_and_gap`)**:
   - `PaperLib.SimpleGraph.stableSetPolytope` ($\mathrm{STAB}(G)$) and
     `PaperLib.SimpleGraph.fractionalStableSetPolytope` ($\mathrm{QSTAB}(G)$), convexity,
     compactness,
     closedness, the universal inclusion $\mathrm{STAB}(G) \subseteq \mathrm{QSTAB}(G)$, and
     Krein–Milman extreme-point characterizations of $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$.
   - Under standard Lean axioms, integrality gaps on odd holes and odd antiholes (in particular
     $C_5$ with the uniform
     $\frac{1}{2}$-vector), hereditary closure of $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$ under
     induced embeddings, and the unconditional implication
     `PaperLib.SimpleGraph.stableSetPolytope_eq_fractionalStableSetPolytope_imp_isBerge`.
   - Vertex-weight replication `PaperLib.SimpleGraph.weightReplication` and (under standard
     Lean axioms) Berge preservation `PaperLib.SimpleGraph.IsBerge.weightReplication`.
2. **Lovász size-product criterion, clique partitions, Ramsey bounds, and linear optimization
   (`prop:sd_polytope_basic_and_gap`)**:
   - `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct`, complement symmetry, isomorphism
     invariance, unconditional perfection implication
     `PaperLib.SimpleGraph.IsPerfect.satisfiesLovaszSizeProduct`, unconditional Berge implication
     `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct.isBerge`, and non-vacuity / non-tautology
     witnesses.
   - `PaperLib.SimpleGraph.IsCliquePartition`, duality with complement colorability
     `PaperLib.SimpleGraph.colorable_compl_iff_exists_isCliquePartition`, and clique-cover
     lower bound
     `PaperLib.SimpleGraph.indepNum_le_of_isCliquePartition`.
   - Polynomial Ramsey bounds on finite perfect graphs (`|V| \le \alpha(G)\,\omega(G)`,
     `\lceil \sqrt{|V|} \rceil \le \max\{\alpha(G), \omega(G)\}`) and weighted linear maximization
     over $\mathrm{STAB}(G)$ via `PaperLib.SimpleGraph.vertexWeightLinearMap`.
3. **Consequences of the Strong Perfect Graph Theorem (`cor:sd_spgt_polyhedral_and_ramsey`)**:
   - Chvátal–Fulkerson polyhedral characterization
     `PaperLib.SimpleGraph.IsBerge.stableSetPolytope_eq_fractionalStableSetPolytope` and
     `PaperLib.SimpleGraph.isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope`
     (proved via
     vertex-weight replication, complement coloring, and Hahn–Banach separation), extreme-point
     integrality characterizations, Lovász's size-product equivalence
     `PaperLib.SimpleGraph.isPerfect_iff_satisfiesLovaszSizeProduct`, and the five-way `List.TFAE`
     characterization `PaperLib.SimpleGraph.tfae_isPerfect`.
   - König clique-cover duality for `2`-colorable (bipartite) graphs, polynomial Ramsey bounds on
     Berge graphs, and exact weighted linear optimization over $\mathrm{QSTAB}(G)$ on Berge graphs.

## Main declarations

- `PaperLib.SimpleGraph.stableSetPolytope`, `PaperLib.SimpleGraph.fractionalStableSetPolytope`,
  `PaperLib.SimpleGraph.stableSetPolytope_subset_fractionalStableSetPolytope`,
  `PaperLib.SimpleGraph.extremePoints_stableSetPolytope`,
  `PaperLib.SimpleGraph.stableSetPolytope_eq_fractionalStableSetPolytope_iff_integral_extremePoints`
- `PaperLib.SimpleGraph.stableSetPolytope_cycleGraph_five_ssubset_fractionalStableSetPolytope`,
  `PaperLib.SimpleGraph.stableSetPolytope_eq_fractionalStableSetPolytope_imp_isBerge`,
  `PaperLib.SimpleGraph.weightReplication`, `PaperLib.SimpleGraph.IsBerge.weightReplication`
- `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct`,
  `PaperLib.SimpleGraph.IsPerfect.satisfiesLovaszSizeProduct`,
  `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct.isBerge`,
  `PaperLib.SimpleGraph.IsCliquePartition`,
  `PaperLib.SimpleGraph.colorable_compl_iff_exists_isCliquePartition`,
  `PaperLib.SimpleGraph.vertexWeightLinearMap`,
  `PaperLib.SimpleGraph.exists_isIndepSet_isGreatest_stableSetPolytope`
- `PaperLib.SimpleGraph.IsBerge.stableSetPolytope_eq_fractionalStableSetPolytope`,
  `PaperLib.SimpleGraph.isPerfect_iff_satisfiesLovaszSizeProduct`,
  `PaperLib.SimpleGraph.isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope`,
  `PaperLib.SimpleGraph.tfae_isPerfect`,
  `PaperLib.SimpleGraph.Colorable.chromaticNumber_compl_eq_indepNum_of_two`,
  `PaperLib.SimpleGraph.IsBerge.ceil_sqrt_natCard_le_max_indepNum_cliqueNum`,
  `PaperLib.SimpleGraph.IsBerge.sSup_weight_eq_sSup_fractionalStableSetPolytope`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Stable-set and fractional clique-constrained polytopes -/

section StableSetPolytopes

variable {V : Type*}

/-- The **stable-set polytope** $\mathrm{STAB}(G) \subseteq \mathbb{R}^V$ of a simple graph $G$,
defined as the convex hull over $\mathbb{R}$ of the characteristic vectors $\mathbf{1}_I$ of all
independent sets $I \subseteq V$ of $G$. -/
@[expose]
noncomputable def stableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ ((fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I})

/-- Definitional expansion of `PaperLib.SimpleGraph.stableSetPolytope`. -/
lemma stableSetPolytope_def (G : SimpleGraph V) :
    (stableSetPolytope G) =
      convexHull ℝ
        ((fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I}) :=
  rfl

/-- The **fractional clique-constrained stable-set polytope**
$\mathrm{QSTAB}(G) \subseteq \mathbb{R}^V$ of a simple graph $G$, consisting of all nonnegative
vectors $x \in \mathbb{R}^V$ whose sum over every finite clique $K$ of $G$ is at most $1$. -/
@[expose]
def fractionalStableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  {x : V → ℝ | (∀ v : V, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1}

/-- Definitional expansion of `PaperLib.SimpleGraph.fractionalStableSetPolytope`. -/
lemma fractionalStableSetPolytope_def (G : SimpleGraph V) :
    (fractionalStableSetPolytope G) =
      {x : V → ℝ |
        (∀ v : V, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.fractionalStableSetPolytope`. -/
@[grind =]
lemma mem_fractionalStableSetPolytope_iff (G : SimpleGraph V) (x : V → ℝ) :
    x ∈ fractionalStableSetPolytope G ↔
      (∀ v : V, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1 :=
  Iff.rfl

/-- The characteristic vector $\mathbf{1}_I$ of any independent set $I$ belongs to
$\mathrm{STAB}(G)$. -/
lemma indicator_mem_stableSetPolytope {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ stableSetPolytope G :=
  subset_convexHull ℝ _ ⟨I, hI, rfl⟩

/-- The zero vector belongs to $\mathrm{STAB}(G)$ for every simple graph $G$. -/
@[simp]
lemma zero_mem_stableSetPolytope (G : SimpleGraph V) :
    (0 : V → ℝ) ∈ stableSetPolytope G := by
  have h0 : Set.indicator (∅ : Set V) (1 : V → ℝ) = 0 := by ext; simp
  exact h0 ▸ indicator_mem_stableSetPolytope (by simp : G.IsIndepSet ∅)

/-- For every simple graph $G$, the stable-set polytope $\mathrm{STAB}(G)$ is nonempty. -/
lemma stableSetPolytope_nonempty (G : SimpleGraph V) : (stableSetPolytope G).Nonempty :=
  ⟨0, zero_mem_stableSetPolytope G⟩

/-- For every simple graph $G$, the stable-set polytope $\mathrm{STAB}(G)$ is convex over
$\mathbb{R}$. -/
theorem convex_stableSetPolytope (G : SimpleGraph V) : Convex ℝ (stableSetPolytope G) :=
  convex_convexHull ℝ _

/-- For every simple graph $G$, the fractional clique-constrained polytope $\mathrm{QSTAB}(G)$ is
convex over $\mathbb{R}$. -/
theorem convex_fractionalStableSetPolytope (G : SimpleGraph V) :
    Convex ℝ (fractionalStableSetPolytope G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)), fun K hK ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ v ∈ K, x v + b * ∑ v ∈ K, y v ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 K hK) ha)
        (mul_le_mul_of_nonneg_left (hy.2 K hK) hb)
    _ = 1 := by linarith

/-- Every coordinate of a vector $x \in \mathrm{QSTAB}(G)$ is at most $1$. -/
lemma le_one_of_mem_fractionalStableSetPolytope {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ fractionalStableSetPolytope G) (v : V) : x v ≤ 1 := by
  simpa using hx.2 {v} (by simp)

/-- The fractional polytope $\mathrm{QSTAB}(G)$ is contained in the unit hypercube $[0, 1]^V$. -/
lemma fractionalStableSetPolytope_subset_univ_pi_Icc (G : SimpleGraph V) :
    (fractionalStableSetPolytope G) ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 :=
  fun _ hx v _ ↦ ⟨hx.1 v, le_one_of_mem_fractionalStableSetPolytope hx v⟩

/-- The fractional clique-constrained polytope $\mathrm{QSTAB}(G)$ is closed in $\mathbb{R}^V$. -/
theorem isClosed_fractionalStableSetPolytope (G : SimpleGraph V) :
    IsClosed (fractionalStableSetPolytope G) := by
  have h1 : IsClosed {x : V → ℝ | ∀ v : V, 0 ≤ x v} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun v : V ↦ isClosed_le continuous_const (continuous_apply v)
  have h2 : IsClosed {x : V → ℝ | ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun K : Finset V ↦ ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦
      isClosed_le (continuous_finsetSum K fun v _ ↦ continuous_apply v) continuous_const
  exact h1.inter h2

/-- For every simple graph $G$, the fractional clique-constrained polytope $\mathrm{QSTAB}(G)$ is
compact in the product topology on $\mathbb{R}^V$ (as a closed subset of $[0, 1]^V$). -/
theorem isCompact_fractionalStableSetPolytope (G : SimpleGraph V) :
    IsCompact (fractionalStableSetPolytope G) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_fractionalStableSetPolytope G) (fractionalStableSetPolytope_subset_univ_pi_Icc G)

/-- On a finite vertex type, the stable-set polytope $\mathrm{STAB}(G)$ is compact. -/
theorem isCompact_stableSetPolytope [Finite V] (G : SimpleGraph V) :
    IsCompact (stableSetPolytope G) :=
  ((Set.toFinite {I : Set V | G.IsIndepSet I}).image _).isCompact_convexHull ℝ

/-- On a finite vertex type, the stable-set polytope $\mathrm{STAB}(G)$ is closed in
$\mathbb{R}^V$. -/
theorem isClosed_stableSetPolytope [Finite V] (G : SimpleGraph V) :
    IsClosed (stableSetPolytope G) :=
  (isCompact_stableSetPolytope G).isClosed

private lemma card_filter_mem_le_one_of_isIndepSet_of_isClique {G : SimpleGraph V}
    {I : Set V} [DecidablePred (· ∈ I)] {K : Finset V} (hI : G.IsIndepSet I)
    (hK : G.IsClique (K : Set V)) : (K.filter (· ∈ I)).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hu _ hv ↦ by_contra fun huv ↦
    hI (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
      (hK (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv)

/-- For every independent set $I$ and clique $K$ of $G$, $|I \cap K| \le 1$. -/
theorem ncard_inter_le_one_of_isIndepSet_of_isClique {G : SimpleGraph V} {I K : Set V}
    (hI : G.IsIndepSet I) (hK : G.IsClique K) : (I ∩ K).ncard ≤ 1 := by
  have hsub : (I ∩ K).Subsingleton := fun _ hu _ hv ↦
    by_contra fun huv ↦ hI hu.1 hv.1 huv (hK hu.2 hv.2 huv)
  exact (Set.ncard_le_one_iff hsub.finite).mpr fun ha hb ↦ hsub ha hb

private lemma sum_indicator_one_eq_card_filter {I : Set V} [DecidablePred (· ∈ I)]
    (K : Finset V) :
    ∑ v ∈ K, Set.indicator I (1 : V → ℝ) v = ((K.filter (· ∈ I)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv]

private lemma sum_indicator_le_one_of_isIndepSet_of_isClique {G : SimpleGraph V} {I : Set V}
    {K : Finset V} (hI : G.IsIndepSet I) (hK : G.IsClique (K : Set V)) :
    ∑ v ∈ K, Set.indicator I (1 : V → ℝ) v ≤ 1 := by
  classical
  rw [sum_indicator_one_eq_card_filter]
  exact_mod_cast card_filter_mem_le_one_of_isIndepSet_of_isClique hI hK

/-- The characteristic vector $\mathbf{1}_I$ of any independent set $I$ belongs to
$\mathrm{QSTAB}(G)$. -/
lemma indicator_mem_fractionalStableSetPolytope {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ fractionalStableSetPolytope G := by
  rw [mem_fractionalStableSetPolytope_iff]
  refine ⟨fun v ↦ ?_, fun K hK ↦ sum_indicator_le_one_of_isIndepSet_of_isClique hI hK⟩
  by_cases hv : v ∈ I <;> simp [hv]

/-- For every simple graph $G$, the stable-set polytope is contained in the fractional
clique-constrained polytope: $\mathrm{STAB}(G) \subseteq \mathrm{QSTAB}(G)$. -/
theorem stableSetPolytope_subset_fractionalStableSetPolytope (G : SimpleGraph V) :
    (stableSetPolytope G) ⊆ fractionalStableSetPolytope G := by
  refine convexHull_min ?_ (convex_fractionalStableSetPolytope G)
  rintro _ ⟨I, hI, rfl⟩
  exact indicator_mem_fractionalStableSetPolytope hI

/-- A characteristic vector $\mathbf{1}_I$ belongs to $\mathrm{STAB}(G)$ if and only if $I$ is an
independent set of $G$. -/
@[simp]
theorem indicator_mem_stableSetPolytope_iff {G : SimpleGraph V} {I : Set V} :
    Set.indicator I (1 : V → ℝ) ∈ stableSetPolytope G ↔ G.IsIndepSet I := by
  refine ⟨fun hx u hu v hv huv hadj ↦ ?_, indicator_mem_stableSetPolytope⟩
  classical
  have hfrac := stableSetPolytope_subset_fractionalStableSetPolytope G hx
  have hK : G.IsClique (({u, v} : Finset V) : Set V) := by
    simp [isClique_iff, Set.Pairwise, huv, hadj, hadj.symm]
  have hsum := hfrac.2 {u, v} hK
  simp only [Finset.sum_pair huv, Set.indicator_of_mem hu, Set.indicator_of_mem hv,
    Pi.one_apply] at hsum
  norm_num at hsum

/-- For every simple graph $G$, the fractional clique-constrained polytope $\mathrm{QSTAB}(G)$ is
nonempty (it contains the zero vector). -/
theorem fractionalStableSetPolytope_nonempty (G : SimpleGraph V) :
    (fractionalStableSetPolytope G).Nonempty :=
  (stableSetPolytope_nonempty G).mono (stableSetPolytope_subset_fractionalStableSetPolytope G)

end StableSetPolytopes

/-! ### Extreme points, odd-hole integrality gaps, and vertex-weight replication -/

section ExtremePointsAndReplication

variable {V W : Type*}

private lemma mem_extremePoints_of_subset_univ_pi_Icc_of_zero_or_one {S : Set (V → ℝ)}
    (hS : S ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1) {x : V → ℝ} (hx : x ∈ S)
    (h01 : ∀ v : V, x v = 0 ∨ x v = 1) : x ∈ S.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨hx, fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hyI := hS hy
  have hzI := hS hz
  have hpt : ∀ v : V, y v = x v ∧ z v = x v := by
    intro v
    have hv : a * y v + b * z v = x v := by simpa using congr_fun hcomb v
    obtain ⟨hy0, hy1⟩ := hyI v (Set.mem_univ v)
    obtain ⟨hz0, hz1⟩ := hzI v (Set.mem_univ v)
    rcases h01 v with hv0 | hv1
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨funext fun v ↦ (hpt v).1, funext fun v ↦ (hpt v).2⟩

/-- A vector $x \in \mathrm{QSTAB}(G)$ is $\{0, 1\}$-valued if and only if $x = \mathbf{1}_I$ for
some independent set $I \subseteq V$ of $G$. -/
theorem mem_fractionalStableSetPolytope_and_zero_or_one_iff (G : SimpleGraph V) (x : V → ℝ) :
    (x ∈ fractionalStableSetPolytope G ∧ ∀ v : V, x v = 0 ∨ x v = 1) ↔
      x ∈ (fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I} := by
  constructor
  · rintro ⟨hx, h01⟩
    classical
    refine ⟨{v : V | x v = 1}, ?_, ?_⟩
    · intro u hu v hv huv hadj
      have hK : G.IsClique (({u, v} : Finset V) : Set V) := by
        simp [isClique_iff, Set.Pairwise, huv, hadj, hadj.symm]
      have hsum := hx.2 {u, v} hK
      rw [Finset.sum_pair huv] at hsum
      simp only [Set.mem_ofPred_eq] at hu hv
      linarith
    · ext v
      rcases h01 v with hv | hv <;> simp [Set.indicator, hv]
  · rintro ⟨I, hI, rfl⟩
    refine ⟨indicator_mem_fractionalStableSetPolytope hI, fun v ↦ ?_⟩
    by_cases hv : v ∈ I <;> simp [hv]

private lemma indicator_mem_extremePoints_fractionalStableSetPolytope {G : SimpleGraph V}
    {I : Set V} (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ (fractionalStableSetPolytope G).extremePoints ℝ := by
  refine mem_extremePoints_of_subset_univ_pi_Icc_of_zero_or_one
    (fractionalStableSetPolytope_subset_univ_pi_Icc G)
    (indicator_mem_fractionalStableSetPolytope hI) fun v ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv]

private lemma indicator_mem_extremePoints_stableSetPolytope {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) :
    Set.indicator I (1 : V → ℝ) ∈ (stableSetPolytope G).extremePoints ℝ := by
  refine mem_extremePoints_of_subset_univ_pi_Icc_of_zero_or_one
    ((stableSetPolytope_subset_fractionalStableSetPolytope G).trans
      (fractionalStableSetPolytope_subset_univ_pi_Icc G))
    (indicator_mem_stableSetPolytope hI) fun v ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv]

/-- The extreme points of the stable-set polytope $\mathrm{STAB}(G)$ are precisely the
characteristic vectors $\mathbf{1}_I$ of independent sets $I$ of $G$. -/
@[simp]
theorem extremePoints_stableSetPolytope (G : SimpleGraph V) :
    (stableSetPolytope G).extremePoints ℝ =
      (fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I} := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨I, hI, rfl⟩
  exact indicator_mem_extremePoints_stableSetPolytope hI

/-- On a finite vertex type, $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$ if and only if the extreme
points of $\mathrm{QSTAB}(G)$ are precisely the characteristic vectors of independent sets of
$G$. -/
theorem stableSetPolytope_eq_fractionalStableSetPolytope_iff_extremePoints [Finite V]
    (G : SimpleGraph V) :
    (stableSetPolytope G) = fractionalStableSetPolytope G ↔
      (fractionalStableSetPolytope G).extremePoints ℝ =
        (fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I} := by
  constructor
  · intro h
    rw [← h, extremePoints_stableSetPolytope]
  · intro hext
    have hkm : closure (stableSetPolytope G) = fractionalStableSetPolytope G := by
      rw [stableSetPolytope, ← hext]
      exact closure_convexHull_extremePoints (isCompact_fractionalStableSetPolytope G)
        (convex_fractionalStableSetPolytope G)
    rwa [(isClosed_stableSetPolytope G).closure_eq] at hkm

/-- On a finite vertex type, $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$ if and only if every extreme
point of $\mathrm{QSTAB}(G)$ is an integral $\{0, 1\}$-vector. -/
theorem stableSetPolytope_eq_fractionalStableSetPolytope_iff_integral_extremePoints [Finite V]
    (G : SimpleGraph V) :
    (stableSetPolytope G) = fractionalStableSetPolytope G ↔
      ∀ x ∈ (fractionalStableSetPolytope G).extremePoints ℝ, ∀ v : V, x v = 0 ∨ x v = 1 := by
  rw [stableSetPolytope_eq_fractionalStableSetPolytope_iff_extremePoints]
  constructor
  · intro hext x hx
    rw [hext, ← mem_fractionalStableSetPolytope_and_zero_or_one_iff] at hx
    exact hx.2
  · intro hint
    refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
    · rw [← mem_fractionalStableSetPolytope_and_zero_or_one_iff]
      exact ⟨extremePoints_subset hx, hint x hx⟩
    · rintro _ ⟨I, hI, rfl⟩
      exact indicator_mem_extremePoints_fractionalStableSetPolytope hI

private lemma Embedding.image_stableSetPolytope_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) :
    (LinearMap.funLeft ℝ ℝ f) '' (stableSetPolytope H) ⊆ stableSetPolytope G := by
  rw [stableSetPolytope, stableSetPolytope, LinearMap.image_convexHull, ← Set.image_comp]
  refine convexHull_mono ?_
  rintro _ ⟨J, hJ, rfl⟩
  refine ⟨f ⁻¹' J, fun u hu v hv huv hadj ↦ hJ hu hv (f.injective.ne huv) (f.map_adj_iff.mpr hadj),
    ?_⟩
  ext v
  by_cases hv : f v ∈ J <;> simp [LinearMap.funLeft, hv]

/-- The polyhedral identity $\mathrm{STAB}(H) = \mathrm{QSTAB}(H)$ is hereditary under induced
graph embeddings $G \hookrightarrow_g H$. -/
theorem Embedding.stableSetPolytope_eq_fractionalStableSetPolytope {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H)
    (hH : stableSetPolytope H = fractionalStableSetPolytope H) :
    (stableSetPolytope G) = fractionalStableSetPolytope G := by
  refine Set.Subset.antisymm (stableSetPolytope_subset_fractionalStableSetPolytope G) fun x hx ↦ ?_
  classical
  let y : W → ℝ := Function.extend f x 0
  have hy_apply : ∀ v : V, y (f v) = x v := fun v ↦ f.injective.extend_apply x 0 v
  have hy_mem : y ∈ fractionalStableSetPolytope H := by
    refine ⟨fun w ↦ ?_, fun K hK ↦ ?_⟩
    · by_cases hw : w ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hw
        rw [hy_apply]
        exact hx.1 v
      · simp [y, Function.extend_apply' _ _ _ hw]
    · let K' : Finset V := K.preimage f f.injective.injOn
      have hK' : G.IsClique (K' : Set V) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
        exact f.map_adj_iff.mp (hK hu hv (f.injective.ne huv))
      have hsum : ∑ w ∈ K, y w = ∑ v ∈ K', x v := by
        have hfilt : ∑ w ∈ K, y w = ∑ w ∈ K.filter (· ∈ Set.range f), y w := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
          have hnr : w ∉ Set.range f := fun h ↦ hw (Finset.mem_filter.mpr ⟨‹_›, h⟩)
          exact Function.extend_apply' _ _ _ hnr
        rw [hfilt]
        have himg : K'.image f = K.filter (· ∈ Set.range f) := by
          ext w
          simp only [K', Finset.mem_image, Finset.mem_preimage, Finset.mem_filter, Set.mem_range]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨hv, v, rfl⟩
          · rintro ⟨hwK, v, rfl⟩
            exact ⟨v, hwK, rfl⟩
        rw [← himg, Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
        exact Finset.sum_congr rfl fun v _ ↦ hy_apply v
      rw [hsum]
      exact hx.2 K' hK'
  rw [← hH] at hy_mem
  have hpull : LinearMap.funLeft ℝ ℝ f y = x := funext hy_apply
  exact hpull ▸ Embedding.image_stableSetPolytope_subset f ⟨y, hy_mem, rfl⟩

/-- Graph isomorphisms preserve the polyhedral identity
$\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$. -/
theorem Iso.stableSetPolytope_eq_fractionalStableSetPolytope_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    (stableSetPolytope G) = fractionalStableSetPolytope G ↔
      (stableSetPolytope H) = fractionalStableSetPolytope H :=
  ⟨Embedding.stableSetPolytope_eq_fractionalStableSetPolytope e.symm.toEmbedding,
    Embedding.stableSetPolytope_eq_fractionalStableSetPolytope e.toEmbedding⟩

/-- Every vector $x \in \mathrm{STAB}(G)$ on a finite graph satisfies
$\sum_{v \in V} x_v \le \alpha(G)$. -/
theorem sum_le_indepNum_of_mem_stableSetPolytope [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ stableSetPolytope G) : ∑ v : V, x v ≤ G.indepNum := by
  have hconv : Convex ℝ {y : V → ℝ | ∑ v : V, y v ≤ (G.indepNum : ℝ)} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hy₁ hy₂ ⊢
    nlinarith
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨I, hI, rfl⟩
  classical
  have hind : G.IsIndepSet ((Finset.univ.filter (· ∈ I) : Finset V) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hI hu hv huv
  rw [Set.mem_ofPred_eq, sum_indicator_one_eq_card_filter]
  exact_mod_cast hind.card_le_indepNum

private lemma halfVec_mem_fractionalStableSetPolytope_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (fun _ : Fin n ↦ (1 / 2 : ℝ)) ∈ fractionalStableSetPolytope (cycleGraph n) := by
  refine ⟨fun _ ↦ by norm_num, fun K hK ↦ ?_⟩
  have hcard : K.card ≤ 2 := hK.card_le_cliqueNum.trans_eq (cliqueNum_cycleGraph_of_four_le hn)
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (K.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  linarith

private lemma halfVec_notMem_stableSetPolytope_cycleGraph_of_odd_five_le {k : ℕ} (hk : 2 ≤ k) :
    (fun _ : Fin (2 * k + 1) ↦ (1 / 2 : ℝ)) ∉ (stableSetPolytope (cycleGraph (2 * k + 1))) := by
  intro hmem
  have hle := sum_le_indepNum_of_mem_stableSetPolytope hmem
  have hind : (cycleGraph (2 * k + 1)).indepNum = k := by
    rw [← cliqueNum_compl]
    exact cliqueNum_compl_cycleGraph_of_odd_five_le hk
  rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

/-- On the $5$-cycle $C_5$, the uniform $\frac{1}{2}$-vector belongs to $\mathrm{QSTAB}(C_5)$. -/
theorem halfVec_mem_fractionalStableSetPolytope_cycleGraph_five :
    (fun _ : Fin 5 ↦ (1 / 2 : ℝ)) ∈ fractionalStableSetPolytope (cycleGraph 5) :=
  halfVec_mem_fractionalStableSetPolytope_cycleGraph_of_four_le (by omega)

/-- On the $5$-cycle $C_5$, the uniform $\frac{1}{2}$-vector does not belong to
$\mathrm{STAB}(C_5)$ because $\sum_v \frac{1}{2} = \frac{5}{2} > 2 = \alpha(C_5)$. -/
theorem halfVec_notMem_stableSetPolytope_cycleGraph_five :
    (fun _ : Fin 5 ↦ (1 / 2 : ℝ)) ∉ (stableSetPolytope (cycleGraph 5)) :=
  halfVec_notMem_stableSetPolytope_cycleGraph_of_odd_five_le (k := 2) le_rfl

/-- Strict polyhedral gap on the odd hole $C_5$:
$\mathrm{STAB}(C_5) \subsetneq \mathrm{QSTAB}(C_5)$. -/
theorem stableSetPolytope_cycleGraph_five_ssubset_fractionalStableSetPolytope :
    (stableSetPolytope (cycleGraph 5)) ⊂ fractionalStableSetPolytope (cycleGraph 5) :=
  Set.ssubset_iff_of_subset (stableSetPolytope_subset_fractionalStableSetPolytope (cycleGraph 5))
    |>.mpr ⟨_, halfVec_mem_fractionalStableSetPolytope_cycleGraph_five,
      halfVec_notMem_stableSetPolytope_cycleGraph_five⟩

/-- On the odd hole $C_5$, the stable-set polytope does not equal the fractional clique-constrained
polytope: $\mathrm{STAB}(C_5) \ne \mathrm{QSTAB}(C_5)$. -/
theorem stableSetPolytope_cycleGraph_five_ne_fractionalStableSetPolytope :
    (stableSetPolytope (cycleGraph 5)) ≠ fractionalStableSetPolytope (cycleGraph 5) :=
  stableSetPolytope_cycleGraph_five_ssubset_fractionalStableSetPolytope.ne

private lemma stableSetPolytope_ne_fractionalStableSetPolytope_compl_cycleGraph_of_odd_five_le
    {k : ℕ} (hk : 2 ≤ k) :
    (stableSetPolytope (cycleGraph (2 * k + 1))ᶜ) ≠
      (fractionalStableSetPolytope (cycleGraph (2 * k + 1))ᶜ) := by
  intro heq
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let x : Fin (2 * k + 1) → ℝ := fun _ ↦ (1 : ℝ) / (k : ℝ)
  have hxQ : x ∈ fractionalStableSetPolytope (cycleGraph (2 * k + 1))ᶜ := by
    refine ⟨fun _ ↦ by positivity, fun K hK ↦ ?_⟩
    have hcard : K.card ≤ k :=
      hK.card_le_cliqueNum.trans_eq (cliqueNum_compl_cycleGraph_of_odd_five_le hk)
    have hcardR : (K.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
    simp only [x, Finset.sum_const, nsmul_eq_mul]
    rw [mul_one_div, div_le_one hkpos]
    exact hcardR
  have hxS : x ∈ stableSetPolytope (cycleGraph (2 * k + 1))ᶜ := heq.symm ▸ hxQ
  have hle := sum_le_indepNum_of_mem_stableSetPolytope hxS
  rw [indepNum_compl, cliqueNum_cycleGraph_of_four_le (by omega)] at hle
  simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div] at hle
  rw [div_le_iff₀ hkpos] at hle
  push_cast at hle
  linarith

/-- **Under standard Lean axioms, backward Chvátal–Fulkerson implication**: any simple graph $G$
(on an arbitrary
vertex type $V$) satisfying $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$ is a Berge graph. -/
theorem stableSetPolytope_eq_fractionalStableSetPolytope_imp_isBerge {G : SimpleGraph V}
    (hG : stableSetPolytope G = fractionalStableSetPolytope G) : IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ⟨k, rfl⟩, hn, ⟨f⟩⟩
    have hk : 2 ≤ k := by omega
    have hEq := Embedding.stableSetPolytope_eq_fractionalStableSetPolytope f hG
    exact halfVec_notMem_stableSetPolytope_cycleGraph_of_odd_five_le hk
      (hEq.symm ▸ halfVec_mem_fractionalStableSetPolytope_cycleGraph_of_four_le (by omega))
  · rintro ⟨n, ⟨k, rfl⟩, hn, ⟨f⟩⟩
    have hk : 2 ≤ k := by omega
    let f' : (cycleGraph (2 * k + 1))ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
    exact stableSetPolytope_ne_fractionalStableSetPolytope_compl_cycleGraph_of_odd_five_le hk
      (Embedding.stableSetPolytope_eq_fractionalStableSetPolytope f' hG)

/-- The **vertex-weight replication graph** of `G` with multiplicity function `w : V → ℕ`: each
vertex `v : V` is replaced by `w v` pairwise non-adjacent false twins `(v, i)` (`i : Fin (w v)`),
with `(v, i)` adjacent to `(u, j)` if and only if `G.Adj v u`. -/
@[expose]
def weightReplication (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph ((v : V) × Fin (w v)) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.weightReplication`. -/
lemma weightReplication_def (G : SimpleGraph V) (w : V → ℕ) :
    (weightReplication G) w =
      { Adj := fun p q ↦ G.Adj p.1 q.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩ } :=
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.weightReplication`. -/
@[simp, grind =]
lemma weightReplication_adj {G : SimpleGraph V} {w : V → ℕ} {p q : (v : V) × Fin (w v)} :
    ((weightReplication G) w).Adj p q ↔ G.Adj p.1 q.1 :=
  Iff.rfl

private lemma fin_ofNat_ne_zero {n m : ℕ} [NeZero n] (hm0 : 0 < m) (hmn : m < n) :
    (Fin.ofNat n m) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hmn, Fin.val_zero] at hval
  omega

/-- **Vertex-weight replication preserves the Berge property (under standard Lean axioms)**: for
every Berge simple
graph `G` on an arbitrary vertex type `V` and every weight function `w : V → ℕ`, the replicated
graph `(weightReplication G) w` is Berge. -/
theorem IsBerge.weightReplication {G : SimpleGraph V} (hG : IsBerge G) (w : V → ℕ) :
    (IsBerge ((weightReplication G) w)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    have : NeZero n := ⟨by omega⟩
    have hinj : Function.Injective (fun i : Fin n ↦ (f i).1) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hsame : ∀ k : Fin n, (cycleGraph n).Adj i k ↔ (cycleGraph n).Adj j k := fun k ↦ by
        rw [← f.map_adj_iff, ← f.map_adj_iff, weightReplication_adj, weightReplication_adj, hij]
      have hji1 : (cycleGraph n).Adj j (i + 1) :=
        (hsame (i + 1)).mp (TauCeti.cycleGraph_adj_add_one (by omega) i)
      have hji2 : (cycleGraph n).Adj j (i - 1) := by
        refine (hsame (i - 1)).mp ?_
        have h := (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) (i - 1)).symm
        rwa [sub_add_cancel] at h
      have h1 : j = i + 1 + 1 := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hji1 with h | h
        · exact absurd (add_right_cancel h) hne
        · exact h
      have h2 : i - 1 = j + 1 := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hji2 with h | h
        · exact h
        · rw [sub_add_cancel] at h
          exact absurd h.symm hne
      have h4 : (Fin.ofNat n 4) = 0 := by
        have hadd : i + (1 + 1 + 1 + 1) = i := by
          calc
            i + (1 + 1 + 1 + 1) = (i + 1 + 1 + 1) + 1 := by abel
            _ = (j + 1) + 1 := by rw [← h1]
            _ = (i - 1) + 1 := by rw [← h2]
            _ = i := sub_add_cancel i 1
        have h0 : (1 + 1 + 1 + 1 : Fin n) = 0 := add_left_cancel (hadd.trans (add_zero i).symm)
        have h4eq : Fin.ofNat n 4 = (1 + 1 + 1 + 1 : Fin n) := by
          ext
          simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 3 < n),
            Nat.mod_eq_of_lt (by omega : 4 < n)]
        exact h4eq.trans h0
      exact fin_ofNat_ne_zero (by omega) (by omega) h4
    exact hG.not_hasOddHole ⟨n, hodd, hn, ⟨⟨⟨fun i ↦ (f i).1, hinj⟩, f.map_adj_iff⟩⟩⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    have : NeZero n := ⟨by omega⟩
    have hinj : Function.Injective (fun i : Fin n ↦ (f i).1) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hadj_ij : (cycleGraph n).Adj i j := by
        rw [← f.map_adj_iff, compl_adj, weightReplication_adj, hij]
        exact ⟨f.injective.ne hne, G.loopless.irrefl _⟩
      have step : ∀ a b : Fin n, b = a + 1 → (f a).1 = (f b).1 → False := fun a b hba hab ↦ by
        have hka : (cycleGraph n).Adj (a - 1) a := by
          have h := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) (a - 1)
          rwa [sub_add_cancel] at h
        have hkb_ne : a - 1 ≠ b := by
          intro h
          have hadd : a + (1 + 1) = a := by
            calc
              a + (1 + 1) = (a + 1) + 1 := by abel
              _ = b + 1 := by rw [← hba]
              _ = (a - 1) + 1 := by rw [← h]
              _ = a := sub_add_cancel a 1
          have h0 : (1 + 1 : Fin n) = 0 := add_left_cancel (hadd.trans (add_zero a).symm)
          have h2eq : Fin.ofNat n 2 = (1 + 1 : Fin n) := by
            ext
            simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one',
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]
          exact fin_ofNat_ne_zero (by omega) (by omega) (h2eq.trans h0)
        have hnG : ¬ G.Adj (f (a - 1)).1 (f a).1 := by
          have := f.map_adj_iff.mpr hka
          rw [compl_adj, weightReplication_adj] at this
          exact this.2
        have hkb : (cycleGraph n).Adj (a - 1) b := by
          rw [← f.map_adj_iff, compl_adj, weightReplication_adj, ← hab]
          exact ⟨f.injective.ne hkb_ne, hnG⟩
        rw [hba] at hkb
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hkb with h | h
        · rw [sub_add_cancel] at h
          have h0 : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero a).symm)
          have h1eq : Fin.ofNat n 1 = (1 : Fin n) := rfl
          exact fin_ofNat_ne_zero (by omega) (by omega) (h1eq.trans h0)
        · have hadd : a + (1 + 1 + 1) = a := by
            calc
              a + (1 + 1 + 1) = ((a + 1) + 1) + 1 := by abel
              _ = (a - 1) + 1 := by rw [← h]
              _ = a := sub_add_cancel a 1
          have h0 : (1 + 1 + 1 : Fin n) = 0 := add_left_cancel (hadd.trans (add_zero a).symm)
          have h3eq : Fin.ofNat n 3 = (1 + 1 + 1 : Fin n) := by
            ext
            simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one',
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n),
              Nat.mod_eq_of_lt (by omega : 3 < n)]
          exact fin_ofNat_ne_zero (by omega) (by omega) (h3eq.trans h0)
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ij with h | h
      · exact step i j h hij
      · exact step j i h hij.symm
    refine hG.not_hasOddHole_compl ⟨n, hodd, hn, ⟨⟨⟨fun i ↦ (f i).1, hinj⟩, ?_⟩⟩⟩
    intro i j
    rw [compl_adj, ← f.map_adj_iff, compl_adj, weightReplication_adj]
    refine and_congr ?_ Iff.rfl
    change (f i).1 ≠ (f j).1 ↔ f i ≠ f j
    rw [hinj.ne_iff, f.injective.ne_iff]

end ExtremePointsAndReplication

/-! ### Lovász size-product criterion, clique partitions, Ramsey bounds, and optimization -/

section LovaszCriterionAndFoundations

variable {V W : Type*}

private lemma induce_compl_eq (G : SimpleGraph V) (U : Set V) :
    Gᶜ.induce U = (G.induce U)ᶜ := by
  ext u v
  simp only [induce_adj, compl_adj, ne_eq, Subtype.coe_inj]

private lemma indepNum_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  rw [← G.cliqueNum_compl, ← H.cliqueNum_compl]
  exact cliqueNum_congr e.compl

/-- A simple graph $G$ on an arbitrary vertex type $V$ satisfies **Lovász's size-product
criterion** if every finite induced subgraph $H = G[U]$ satisfies
$|U| \le \alpha(H)\,\omega(H)$. -/
@[expose]
def SatisfiesLovaszSizeProduct (G : SimpleGraph V) : Prop :=
  ∀ U : Set V, U.Finite → Nat.card U ≤ (G.induce U).indepNum * (G.induce U).cliqueNum

/-- Definitional expansion of `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct`. -/
lemma satisfiesLovaszSizeProduct_def (G : SimpleGraph V) :
    (SatisfiesLovaszSizeProduct G) =
      ∀ U : Set V, U.Finite → Nat.card U ≤ (G.induce U).indepNum * (G.induce U).cliqueNum :=
  rfl

-- `@[simp]` omitted so `satisfiesLovaszSizeProduct_compl_iff` stays in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct`. -/
@[grind =]
theorem satisfiesLovaszSizeProduct_iff {G : SimpleGraph V} :
    (SatisfiesLovaszSizeProduct G) ↔
      ∀ U : Set V, U.Finite → Nat.card U ≤ (G.induce U).indepNum * (G.induce U).cliqueNum :=
  Iff.rfl

/-- On a finite vertex type, a simple graph $G$ satisfies Lovász's size-product criterion if and
only if $|U| \le \alpha(G[U])\,\omega(G[U])$ holds for every subset $U \subseteq V$. -/
theorem satisfiesLovaszSizeProduct_iff_forall_set [Finite V] {G : SimpleGraph V} :
    (SatisfiesLovaszSizeProduct G) ↔
      ∀ U : Set V, Nat.card U ≤ (G.induce U).indepNum * (G.induce U).cliqueNum :=
  ⟨fun h U ↦ h U (Set.toFinite U), fun h U _ ↦ h U⟩

/-- Complement symmetry of Lovász's size-product criterion: $G^{\mathrm{c}}$ satisfies the
size-product bound on all finite induced subgraphs if and only if $G$ does. -/
@[simp]
theorem satisfiesLovaszSizeProduct_compl_iff {G : SimpleGraph V} :
    (SatisfiesLovaszSizeProduct Gᶜ) ↔ SatisfiesLovaszSizeProduct G := by
  simp only [satisfiesLovaszSizeProduct_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · have hU' := h U hU
    rwa [induce_compl_eq, indepNum_compl, cliqueNum_compl, mul_comm] at hU'
  · rw [induce_compl_eq, indepNum_compl, cliqueNum_compl, mul_comm]
    exact h U hU

private lemma Embedding.satisfiesLovaszSizeProduct {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : SatisfiesLovaszSizeProduct H) : SatisfiesLovaszSizeProduct G := by
  intro U hU
  let fU : G.induce U ↪g H := f.comp (Embedding.induce U)
  have hrange : Set.range fU = f '' U := by
    ext y
    simp [fU]
  let iso : G.induce U ≃g H.induce (Set.range fU) := fU.isoInduceRange
  have hcard : Nat.card U = Nat.card (Set.range fU : Set W) := Nat.card_congr iso.toEquiv
  rw [hcard, indepNum_congr iso, cliqueNum_congr iso]
  exact hH (Set.range fU) (hrange ▸ hU.image f)

/-- Graph isomorphisms preserve Lovász's size-product criterion. -/
theorem Iso.satisfiesLovaszSizeProduct_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : SatisfiesLovaszSizeProduct G ↔ SatisfiesLovaszSizeProduct H :=
  ⟨Embedding.satisfiesLovaszSizeProduct e.symm.toEmbedding,
    Embedding.satisfiesLovaszSizeProduct e.toEmbedding⟩

private lemma card_le_mul_indepNum_of_colorable [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hcol : G.Colorable k) : Fintype.card V ≤ k * G.indepNum := by
  classical
  obtain ⟨c⟩ := hcol
  have hfiber : ∀ a : Fin k, (Finset.univ.filter fun v : V ↦ c v = a).card ≤ G.indepNum :=
    fun a ↦ by
      have hind : G.IsIndepSet ((Finset.univ.filter fun v : V ↦ c v = a : Finset V) : Set V) := by
        intro u hu v hv _ hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact c.valid hadj (hu.trans hv.symm)
      exact hind.card_le_indepNum
  calc
    Fintype.card V = ∑ a : Fin k, (Finset.univ.filter fun v : V ↦ c v = a).card := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (f := c) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    _ ≤ ∑ _a : Fin k, G.indepNum := Finset.sum_le_sum fun a _ ↦ hfiber a
    _ = k * G.indepNum := by simp

/-- Every Berge-perfect simple graph on an arbitrary vertex type $V$ satisfies Lovász's
size-product criterion $|U| \le \alpha(G[U])\,\omega(G[U])$ on all finite subsets $U \subseteq V$
(under standard Lean axioms). -/
theorem IsPerfect.satisfiesLovaszSizeProduct {G : SimpleGraph V} (hG : G.IsPerfect) :
    (SatisfiesLovaszSizeProduct G) := by
  intro U hU
  have : Finite U := hU.to_subtype
  let _ : Fintype U := Fintype.ofFinite U
  have hcol : (G.induce U).Colorable (G.induce U).cliqueNum :=
    chromaticNumber_le_iff_colorable.mp (hG hU).le
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact card_le_mul_indepNum_of_colorable hcol

private lemma not_satisfiesLovaszSizeProduct_cycleGraph_of_odd_five_le {n : ℕ}
    (hodd : Odd n) (hn : 5 ≤ n) : ¬ SatisfiesLovaszSizeProduct (cycleGraph n) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 2 ≤ k := by omega
  intro h
  have huniv := h Set.univ (Set.toFinite Set.univ)
  rw [Nat.card_congr (induceUnivIso (cycleGraph (2 * k + 1))).toEquiv, Nat.card_fin,
    indepNum_congr (induceUnivIso (cycleGraph (2 * k + 1))),
    cliqueNum_congr (induceUnivIso (cycleGraph (2 * k + 1))),
    ← cliqueNum_compl, cliqueNum_compl_cycleGraph_of_odd_five_le hk,
    cliqueNum_cycleGraph_of_four_le (by omega)] at huniv
  omega

/-- **standard Lean axioms Lovász size-product to Berge implication**: every simple graph $G$
(on an arbitrary
vertex type $V$) satisfying Lovász's size-product criterion is a Berge graph. -/
theorem SatisfiesLovaszSizeProduct.isBerge {G : SimpleGraph V}
    (hG : SatisfiesLovaszSizeProduct G) : IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_satisfiesLovaszSizeProduct_cycleGraph_of_odd_five_le hodd hn
      (Embedding.satisfiesLovaszSizeProduct f hG)
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_satisfiesLovaszSizeProduct_cycleGraph_of_odd_five_le hodd hn
      (Embedding.satisfiesLovaszSizeProduct f (satisfiesLovaszSizeProduct_compl_iff.mpr hG))

/-- The odd hole $C_5$ violates Lovász's size-product criterion because $|V(C_5)| = 5 > 2 \cdot 2 =
\alpha(C_5)\,\omega(C_5)$. -/
theorem not_satisfiesLovaszSizeProduct_cycleGraph_five :
    ¬ SatisfiesLovaszSizeProduct (cycleGraph 5) :=
  not_satisfiesLovaszSizeProduct_cycleGraph_of_odd_five_le ⟨2, rfl⟩ le_rfl

/-- Non-vacuity witness for `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct` on a nontrivial vertex
type. -/
theorem exists_nontrivial_satisfiesLovaszSizeProduct :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), (SatisfiesLovaszSizeProduct G) :=
  ⟨Fin 3, inferInstance, ⊤, IsPerfect.satisfiesLovaszSizeProduct isChordal_top.isPerfect⟩

/-- Non-tautology witness for `PaperLib.SimpleGraph.SatisfiesLovaszSizeProduct` on a nontrivial
vertex type. -/
theorem exists_nontrivial_not_satisfiesLovaszSizeProduct :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ SatisfiesLovaszSizeProduct G :=
  ⟨Fin 5, inferInstance, cycleGraph 5, not_satisfiesLovaszSizeProduct_cycleGraph_five⟩

/-- An indexed family $P : \mathrm{Fin}\,k \to \mathcal{P}(V)$ is a **clique partition** of $G$ if
each part $P_i$ is a clique of $G$, distinct parts are disjoint, and $\bigcup_i P_i = V$. -/
@[expose]
def IsCliquePartition (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) : Prop :=
  (∀ i : Fin k, G.IsClique (P i)) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
    ⋃ i : Fin k, P i = Set.univ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCliquePartition`. -/
lemma isCliquePartition_def (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) :
    (IsCliquePartition G) P =
      ((∀ i : Fin k, G.IsClique (P i)) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
        ⋃ i : Fin k, P i = Set.univ) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCliquePartition`. -/
@[grind =]
lemma isCliquePartition_iff (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) :
    (IsCliquePartition G) P ↔
      (∀ i : Fin k, G.IsClique (P i)) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j)) ∧
        ⋃ i : Fin k, P i = Set.univ :=
  Iff.rfl

/-- Proper $k$-colorings of the complement $G^{\mathrm{c}}$ correspond in existence to partitions
of $V$ into $k$ cliques of $G$. -/
theorem colorable_compl_iff_exists_isCliquePartition (G : SimpleGraph V) (k : ℕ) :
    Gᶜ.Colorable k ↔ ∃ P : Fin k → Set V, (IsCliquePartition G) P := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun i ↦ {v : V | c v = i}, fun i u hu v hv huv ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hu hv
      by_contra hnot
      exact c.valid ((G.compl_adj u v).mpr ⟨huv, hnot⟩) (hu.trans hv.symm)
    · rw [Set.disjoint_left]
      intro v hvi hvj
      exact hij (hvi.symm.trans hvj)
    · ext v
      simp
  · rintro ⟨P, hcl, _, huniv⟩
    have hmem : ∀ v : V, ∃ i : Fin k, v ∈ P i := fun v ↦ by
      have hv : v ∈ ⋃ i : Fin k, P i := huniv ▸ Set.mem_univ v
      simpa using hv
    choose c hc using hmem
    refine ⟨Coloring.mk c fun {u v} hadj heq ↦ ?_⟩
    rw [compl_adj] at hadj
    exact hadj.2 (hcl (c u) (hc u) (heq ▸ hc v) hadj.1)

/-- Every clique partition of a simple graph $G$ into $k$ cliques forces $\alpha(G) \le k$. -/
theorem indepNum_le_of_isCliquePartition {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (hP : IsCliquePartition G P) : G.indepNum ≤ k := by
  have hcol : Gᶜ.Colorable k := (colorable_compl_iff_exists_isCliquePartition G k).mpr ⟨P, hP⟩
  have hle : (Gᶜ.cliqueNum : ℕ∞) ≤ k :=
    Gᶜ.cliqueNum_le_chromaticNumber.trans hcol.chromaticNumber_le
  rw [cliqueNum_compl] at hle
  exact_mod_cast hle

/-- Non-vacuity witness for `PaperLib.SimpleGraph.IsCliquePartition` on nontrivial vertex and index
types. -/
theorem exists_nontrivial_isCliquePartition :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (P : Fin 2 → Set V),
      (IsCliquePartition G) P :=
  ⟨Fin 2, inferInstance, ⊤, fun i ↦ {i}, fun i ↦ isClique_singleton i,
    fun _ _ hij ↦ Set.disjoint_singleton.mpr hij, Set.iUnion_of_singleton (Fin 2)⟩

/-- Non-tautology witness for `PaperLib.SimpleGraph.IsCliquePartition` on nontrivial vertex and
index types. -/
theorem exists_nontrivial_not_isCliquePartition :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (P : Fin 2 → Set V),
      ¬ IsCliquePartition G P := by
  refine ⟨Fin 2, inferInstance, ⊤, fun _ ↦ Set.univ, fun h ↦ ?_⟩
  rw [isCliquePartition_iff] at h
  exact Set.disjoint_left.mp (h.2.1 0 1 (by decide)) (Set.mem_univ (0 : Fin 2))
    (Set.mem_univ (0 : Fin 2))

/-- For every finite perfect graph $G = (V, E)$, $|V| \le \alpha(G)\,\omega(G)$ (`Nat.card`
form). -/
theorem IsPerfect.natCard_le_indepNum_mul_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : Nat.card V ≤ G.indepNum * G.cliqueNum := by
  have huniv := IsPerfect.satisfiesLovaszSizeProduct hG Set.univ (Set.toFinite Set.univ)
  rwa [Nat.card_congr (induceUnivIso _).toEquiv, indepNum_congr (induceUnivIso _),
    cliqueNum_congr (induceUnivIso _)] at huniv

/-- `Fintype.card` form of $|V| \le \alpha(G)\,\omega(G)$ for finite perfect graphs. -/
theorem IsPerfect.card_le_indepNum_mul_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : Fintype.card V ≤ G.indepNum * G.cliqueNum := by
  simpa [Nat.card_eq_fintype_card] using IsPerfect.natCard_le_indepNum_mul_cliqueNum hG

/-- Real-valued polynomial Ramsey bound on finite perfect graphs:
$\sqrt{|V|} \le \max\{\alpha(G), \omega(G)\}$. -/
theorem IsPerfect.sqrt_card_le_max_indepNum_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPerfect) :
    Real.sqrt (Fintype.card V) ≤ max (G.indepNum : ℝ) (G.cliqueNum : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcard : Fintype.card V ≤ max G.indepNum G.cliqueNum * max G.indepNum G.cliqueNum :=
    (IsPerfect.card_le_indepNum_mul_cliqueNum hG).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
  have hcast : ((max G.indepNum G.cliqueNum : ℕ) : ℝ) = max (G.indepNum : ℝ) (G.cliqueNum : ℝ) :=
    Nat.cast_max G.indepNum G.cliqueNum
  rw [← hcast, sq]
  exact_mod_cast hcard

/-- Integer-ceiling polynomial Ramsey bound on finite perfect graphs:
$\lceil \sqrt{|V|} \rceil \le \max\{\alpha(G), \omega(G)\}$. -/
theorem IsPerfect.ceil_sqrt_card_le_max_indepNum_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPerfect) :
    ⌈Real.sqrt (Fintype.card V)⌉₊ ≤ max G.indepNum G.cliqueNum := by
  rw [Nat.ceil_le, Nat.cast_max]
  exact IsPerfect.sqrt_card_le_max_indepNum_cliqueNum hG

/-- `Nat.card` form of $\lceil \sqrt{|V|} \rceil \le \max\{\alpha(G), \omega(G)\}$ for finite
perfect graphs. -/
theorem IsPerfect.ceil_sqrt_natCard_le_max_indepNum_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) :
    ⌈Real.sqrt (Nat.card V)⌉₊ ≤ max G.indepNum G.cliqueNum := by
  let _ : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using IsPerfect.ceil_sqrt_card_le_max_indepNum_cliqueNum hG

/-- The $\mathbb{R}$-linear vertex-weight functional $x \mapsto \sum_{v \in V} w_v x_v$ on
$\mathbb{R}^V$. -/
@[expose]
def vertexWeightLinearMap [Fintype V] (w : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v : V, w v * x v
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring

/-- Definitional expansion of `PaperLib.SimpleGraph.vertexWeightLinearMap`. -/
lemma vertexWeightLinearMap_def [Fintype V] (w : V → ℝ) :
    (vertexWeightLinearMap w : (V → ℝ) → ℝ) = fun x ↦ ∑ v : V, w v * x v :=
  rfl

/-- Evaluation formula for `PaperLib.SimpleGraph.vertexWeightLinearMap`. -/
@[simp, grind =]
lemma vertexWeightLinearMap_apply [Fintype V] (w x : V → ℝ) :
    vertexWeightLinearMap w x = ∑ v : V, w v * x v :=
  rfl

/-- Evaluating `PaperLib.SimpleGraph.vertexWeightLinearMap w` at $\mathbf{1}_I$ yields
$\sum_{v \in I} w_v$. -/
lemma vertexWeightLinearMap_indicator_one [Fintype V] (w : V → ℝ) (I : Finset V) :
    vertexWeightLinearMap w (Set.indicator (I : Set V) (1 : V → ℝ)) = ∑ v ∈ I, w v := by
  classical
  have h : ∀ v : V, w v * Set.indicator (I : Set V) (1 : V → ℝ) v = if v ∈ I then w v else 0 := by
    intro v
    by_cases hv : v ∈ I <;> simp [hv]
  simp [vertexWeightLinearMap_apply, h]

/-- For every finite simple graph $G$ and arbitrary weight vector $w \in \mathbb{R}^V$, there
exists an independent set $I_0 \subseteq V$ whose weight $\sum_{v \in I_0} w_v$ simultaneously
attains the maximum over all independent sets of $G$ and the maximum of $\sum_{v \in V} w_v x_v$
over $\mathrm{STAB}(G)$. -/
theorem exists_isIndepSet_isGreatest_stableSetPolytope [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ I₀ : Finset V, G.IsIndepSet ↑I₀ ∧
      IsGreatest ((fun I : Finset V ↦ ∑ v ∈ I, w v) '' {I : Finset V | G.IsIndepSet ↑I})
        (∑ v ∈ I₀, w v) ∧
      IsGreatest ((fun x : V → ℝ ↦ ∑ v : V, w v * x v) '' (stableSetPolytope G))
        (∑ v ∈ I₀, w v) := by
  classical
  let S : Set (Finset V) := {I : Finset V | G.IsIndepSet ↑I}
  have hSne : S.toFinset.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ :=
    S.toFinset.exists_max_image (fun I : Finset V ↦ ∑ v ∈ I, w v) hSne
  have hI₀ : G.IsIndepSet ↑I₀ := by simpa [S] using hI₀_mem
  have hmaxI : ∀ I : Finset V, G.IsIndepSet ↑I → ∑ v ∈ I, w v ≤ ∑ v ∈ I₀, w v :=
    fun I hI ↦ hI₀_max I (by simpa [S] using hI)
  have hhalf : stableSetPolytope G ⊆ {x : V → ℝ | ∑ v : V, w v * x v ≤ ∑ v ∈ I₀, w v} := by
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ ⟨J, hJ, rfl⟩
      let Jf : Finset V := J.toFinset
      have hJf_coe : (Jf : Set V) = J := Set.coe_toFinset J
      have heq : ∑ v : V, w v * Set.indicator J (1 : V → ℝ) v = ∑ v ∈ Jf, w v := by
        rw [← hJf_coe, ← vertexWeightLinearMap_apply, vertexWeightLinearMap_indicator_one]
      simp only [Set.mem_ofPred_eq, heq]
      exact hmaxI Jf (hJf_coe.symm ▸ hJ)
    · simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have hlin := (vertexWeightLinearMap w).map_add (a • x) (b • y)
      rw [LinearMap.map_smul, LinearMap.map_smul] at hlin
      simp only [vertexWeightLinearMap_apply, smul_eq_mul] at hlin
      rw [hlin]
      calc
        a * ∑ v : V, w v * x v + b * ∑ v : V, w v * y v
            ≤ a * ∑ v ∈ I₀, w v + b * ∑ v ∈ I₀, w v :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * ∑ v ∈ I₀, w v := by ring
        _ = ∑ v ∈ I₀, w v := by rw [hab, one_mul]
  refine ⟨I₀, hI₀, ⟨⟨I₀, hI₀, rfl⟩, ?_⟩, ⟨⟨Set.indicator (I₀ : Set V) 1,
    indicator_mem_stableSetPolytope hI₀, vertexWeightLinearMap_indicator_one w I₀⟩, ?_⟩⟩
  · rintro _ ⟨I, hI, rfl⟩
    exact hmaxI I hI
  · rintro _ ⟨x, hx, rfl⟩
    exact hhalf hx

/-- For every finite simple graph $G$ and weight vector $w \in \mathbb{R}^V$, the maximum
independent-set weight equals the linear maximum over $\mathrm{STAB}(G)$. -/
theorem sSup_indepSet_weight_eq_sSup_stableSetPolytope [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    sSup ((fun I : Finset V ↦ ∑ v ∈ I, w v) '' {I : Finset V | G.IsIndepSet ↑I}) =
      sSup ((fun x : V → ℝ ↦ ∑ v : V, w v * x v) '' (stableSetPolytope G)) := by
  obtain ⟨I₀, _, hmaxI, hmaxP⟩ := exists_isIndepSet_isGreatest_stableSetPolytope G w
  rw [hmaxI.csSup_eq, hmaxP.csSup_eq]

end LovaszCriterionAndFoundations

/-! ### Polyhedral, size-product, König, Ramsey, and optimization corollaries of SPGT -/

section SPGTCorollaries

variable {V : Type*}

/-- Weighted clique-cover bound on finite Berge graphs: for every nonnegative integer weight
vector `w : V → ℕ`, if every independent set `I` of `G` satisfies `∑ v ∈ I, w v ≤ M`, then every
`x ∈ QSTAB(G)` satisfies `∑ v : V, (w v : ℝ) * x v ≤ M`. -/
private lemma sum_natWeight_mul_le_of_isBerge [Fintype V] {G : SimpleGraph V} (hG : IsBerge G)
    (w : V → ℕ) {M : ℕ} (hM : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ M)
    {x : V → ℝ} (hx : x ∈ fractionalStableSetPolytope G) :
    ∑ v : V, (w v : ℝ) * x v ≤ (M : ℝ) := by
  classical
  let H := weightReplication G w
  have hHc_berge : IsBerge Hᶜ := (hG.weightReplication w).compl
  have hcl_le : Hᶜ.cliqueNum ≤ M := by
    obtain ⟨S, hS⟩ := Hᶜ.exists_isNClique_cliqueNum
    have hS_indep : H.IsIndepSet (S : Set ((v : V) × Fin (w v))) := H.isClique_compl.mp hS.isClique
    let I : Finset V := S.image Sigma.fst
    have hI : G.IsIndepSet (I : Set V) := by
      intro u hu v hv huv hadj
      simp only [I, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨p, hp, rfl⟩ := hu
      obtain ⟨q, hq, rfl⟩ := hv
      exact hS_indep hp hq (fun heq ↦ huv (congrArg Sigma.fst heq)) hadj
    have hsub : S ⊆ I.sigma fun v ↦ (Finset.univ : Finset (Fin (w v))) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hp, Finset.mem_univ _⟩
    have hcard : S.card ≤ ∑ v ∈ I, w v := by
      calc
        S.card ≤ (I.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))).card :=
          Finset.card_le_card hsub
        _ = ∑ v ∈ I, w v := by simp [Finset.card_sigma]
    exact hS.card_eq ▸ hcard.trans (hM I hI)
  obtain ⟨c⟩ := hHc_berge.colorable_cliqueNum.mono hcl_le
  let fiber (a : Fin M) : Finset ((v : V) × Fin (w v)) := Finset.univ.filter fun p ↦ c p = a
  have hfiber_sum : ∀ a : Fin M, ∑ p ∈ fiber a, x p.1 ≤ 1 := fun a ↦ by
    have hinj : Set.InjOn Sigma.fst (fiber a : Set ((v : V) × Fin (w v))) := by
      intro p hp q hq hpq
      by_contra hne
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hadj : Hᶜ.Adj p q := by
        rw [compl_adj, weightReplication_adj, hpq]
        exact ⟨hne, G.loopless.irrefl _⟩
      exact c.valid hadj (hp.trans hq.symm)
    let K : Finset V := (fiber a).image Sigma.fst
    have hK : G.IsClique (K : Set V) := by
      intro u hu v hv huv
      simp only [K, fiber, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu hv
      obtain ⟨p, hp, rfl⟩ := hu
      obtain ⟨q, hq, rfl⟩ := hv
      have hpq : p ≠ q := fun h ↦ huv (congrArg Sigma.fst h)
      by_contra hnadj
      exact c.valid ((H.compl_adj p q).mpr ⟨hpq, hnadj⟩) (hp.trans hq.symm)
    have heq : ∑ p ∈ fiber a, x p.1 = ∑ v ∈ K, x v := (Finset.sum_image hinj).symm
    exact heq ▸ hx.2 K hK
  have hsum_sigma : ∑ v : V, (w v : ℝ) * x v = ∑ p : (v : V) × Fin (w v), x p.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sigma]
  have hpart : ∑ p : (v : V) × Fin (w v), x p.1 = ∑ a : Fin M, ∑ p ∈ fiber a, x p.1 := by
    simpa [fiber] using (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := c) (f := fun p ↦ x p.1)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hpart]
  calc
    ∑ a : Fin M, ∑ p ∈ fiber a, x p.1 ≤ ∑ _a : Fin M, (1 : ℝ) :=
      Finset.sum_le_sum fun a _ ↦ hfiber_sum a
    _ = (M : ℝ) := by simp

/-- **Chvátal–Fulkerson Polyhedral Theorem (forward direction from SPGT)**: for every finite Berge
simple graph $G$, its stable-set polytope equals its fractional clique-constrained polytope,
$\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$. -/
theorem IsBerge.stableSetPolytope_eq_fractionalStableSetPolytope [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : stableSetPolytope G = fractionalStableSetPolytope G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine Set.Subset.antisymm (stableSetPolytope_subset_fractionalStableSetPolytope G) fun x hx ↦ ?_
  by_contra hxS
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point (convex_stableSetPolytope G)
      (isClosed_stableSetPolytope G) hxS
  let r : V → ℝ := fun v ↦ f (Pi.single v (1 : ℝ))
  have hf_eq : ∀ y : V → ℝ, f y = ∑ v : V, r v * y v := fun y ↦ by
    have hy : y = ∑ v : V, y v • Pi.single v (1 : ℝ) := by
      ext v
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let r' : V → ℝ := fun v ↦ max (r v) 0
  have hr'_nonneg : ∀ v : V, 0 ≤ r' v := fun v ↦ le_max_right _ _
  have hr'_x : u < ∑ v : V, r' v * x v := by
    calc
      u < f x := hux
      _ = ∑ v : V, r v * x v := hf_eq x
      _ ≤ ∑ v : V, r' v * x v :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hx.1 v)
  have hr'_indep : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, r' v < u := fun I hI ↦ by
    let I' : Finset V := I.filter fun v ↦ 0 ≤ r v
    have hI' : G.IsIndepSet (I' : Set V) :=
      hI.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hsum_eq : ∑ v ∈ I, r' v = ∑ v ∈ I', r v := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun v ↦ 0 ≤ r v)]
      have h1 : ∑ v ∈ I', r' v = ∑ v ∈ I', r v :=
        Finset.sum_congr rfl fun v hv ↦ max_eq_left (Finset.mem_filter.mp hv).2
      have h2 : ∑ v ∈ I.filter (fun v ↦ ¬ 0 ≤ r v), r' v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ max_eq_right (le_of_not_ge (Finset.mem_filter.mp hv).2)
      rw [h1, h2, add_zero]
    rw [hsum_eq]
    have hmem : Set.indicator (I' : Set V) (1 : V → ℝ) ∈ stableSetPolytope G :=
      indicator_mem_stableSetPolytope hI'
    have hval : f (Set.indicator (I' : Set V) (1 : V → ℝ)) = ∑ v ∈ I', r v := by
      rw [hf_eq, ← vertexWeightLinearMap_apply, vertexWeightLinearMap_indicator_one]
    exact hval ▸ hfu _ hmem
  let δ : ℝ := (∑ v : V, r' v * x v) - u
  have hδ : 0 < δ := sub_pos.mpr hr'_x
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  let w : V → ℕ := fun v ↦ ⌊(N : ℝ) * r' v⌋₊
  let S : Set (Finset V) := {I : Finset V | G.IsIndepSet (I : Set V)}
  have hSne : S.toFinset.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ :=
    S.toFinset.exists_max_image (fun I : Finset V ↦ ∑ v ∈ I, w v) hSne
  have hI₀ : G.IsIndepSet (I₀ : Set V) := by simpa [S] using hI₀_mem
  let M : ℕ := ∑ v ∈ I₀, w v
  have hM : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ M :=
    fun I hI ↦ hI₀_max I (by simpa [S] using hI)
  have hM_le : (M : ℝ) ≤ (N : ℝ) * u := by
    calc
      (M : ℝ) = ∑ v ∈ I₀, (w v : ℝ) := by simp [M]
      _ ≤ ∑ v ∈ I₀, (N : ℝ) * r' v :=
        Finset.sum_le_sum fun v _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hr'_nonneg v))
      _ = (N : ℝ) * ∑ v ∈ I₀, r' v := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * u := mul_le_mul_of_nonneg_left (hr'_indep I₀ hI₀).le (Nat.cast_nonneg N)
  have hwx_le : ∑ v : V, (w v : ℝ) * x v ≤ (M : ℝ) :=
    sum_natWeight_mul_le_of_isBerge hG w hM hx
  have hNr_le : (N : ℝ) * (∑ v : V, r' v * x v) ≤ ∑ v : V, (w v : ℝ) * x v + Fintype.card V := by
    rw [Finset.mul_sum]
    have hcard : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hfloor : (N : ℝ) * r' v ≤ (w v : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hx1 : x v ≤ 1 := le_one_of_mem_fractionalStableSetPolytope hx v
    have hx0 : 0 ≤ x v := hx.1 v
    calc
      (N : ℝ) * (r' v * x v) = ((N : ℝ) * r' v) * x v := by ring
      _ ≤ ((w v : ℝ) + 1) * x v := mul_le_mul_of_nonneg_right hfloor hx0
      _ = (w v : ℝ) * x v + x v := by ring
      _ ≤ (w v : ℝ) * x v + 1 := by linarith
  have hN_mul : (Fintype.card V : ℝ) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hcontra : (N : ℝ) * δ ≤ (Fintype.card V : ℝ) := by
    dsimp [δ]
    linarith
  linarith

/-- **Lovász Size-Product Perfect Graph Theorem**: a simple graph $G$ on an arbitrary vertex type
$V$ is Berge-perfect if and only if every finite induced subgraph $G[U]$ satisfies
$|U| \le \alpha(G[U])\,\omega(G[U])$. -/
theorem isPerfect_iff_satisfiesLovaszSizeProduct {G : SimpleGraph V} :
    G.IsPerfect ↔ SatisfiesLovaszSizeProduct G :=
  ⟨IsPerfect.satisfiesLovaszSizeProduct, fun h ↦ h.isBerge.isPerfect⟩

/-- **Chvátal–Fulkerson Polyhedral Perfect Graph Theorem**: a finite simple graph $G$ is
Berge-perfect if and only if $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$. -/
theorem isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope [Finite V]
    {G : SimpleGraph V} :
    G.IsPerfect ↔ stableSetPolytope G = fractionalStableSetPolytope G :=
  ⟨fun h ↦ (IsPerfect.isBerge h).stableSetPolytope_eq_fractionalStableSetPolytope,
    fun h ↦ (stableSetPolytope_eq_fractionalStableSetPolytope_imp_isBerge h).isPerfect⟩

/-- **Extreme-Point Characterization of Finite Perfect Graphs**: a finite simple graph $G$ is
Berge-perfect if and only if the extreme points of $\mathrm{QSTAB}(G)$ are precisely the
characteristic vectors of independent sets of $G$. -/
theorem isPerfect_iff_extremePoints_fractionalStableSetPolytope [Finite V] {G : SimpleGraph V} :
    G.IsPerfect ↔
      (fractionalStableSetPolytope G).extremePoints ℝ =
        (fun I : Set V ↦ Set.indicator I (1 : V → ℝ)) '' {I : Set V | G.IsIndepSet I} :=
  isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope.trans
    (stableSetPolytope_eq_fractionalStableSetPolytope_iff_extremePoints G)

/-- **Integral Extreme-Point Characterization of Finite Perfect Graphs**: a finite simple graph
$G$ is Berge-perfect if and only if every extreme point of $\mathrm{QSTAB}(G)$ lies in
$\{0, 1\}^V$. -/
theorem isPerfect_iff_integral_extremePoints_fractionalStableSetPolytope [Finite V]
    {G : SimpleGraph V} :
    G.IsPerfect ↔
      ∀ x ∈ (fractionalStableSetPolytope G).extremePoints ℝ, ∀ v : V, x v = 0 ∨ x v = 1 :=
  isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope.trans
    (stableSetPolytope_eq_fractionalStableSetPolytope_iff_integral_extremePoints G)

/-- **Five-Way Equivalence for Finite Perfect Graphs**: for every finite simple graph $G$, the
following are equivalent:
(1) $G$ is Berge-perfect;
(2) $G$ is a Berge graph;
(3) the complement $G^{\mathrm{c}}$ is Berge-perfect;
(4) $G$ satisfies Lovász's size-product criterion; and
(5) $\mathrm{STAB}(G) = \mathrm{QSTAB}(G)$. -/
theorem tfae_isPerfect [Finite V] (G : SimpleGraph V) :
    List.TFAE
      [G.IsPerfect, (IsBerge G), Gᶜ.IsPerfect, (SatisfiesLovaszSizeProduct G),
        (stableSetPolytope G) = fractionalStableSetPolytope G] := by
  tfae_have 1 ↔ 2 := isPerfect_iff_isBerge
  tfae_have 1 ↔ 3 := isPerfect_compl_iff.symm
  tfae_have 1 ↔ 4 := isPerfect_iff_satisfiesLovaszSizeProduct
  tfae_have 1 ↔ 5 := isPerfect_iff_stableSetPolytope_eq_fractionalStableSetPolytope
  tfae_finish

/-- **König Clique-Cover Duality**: for every finite `2`-colorable (bipartite) simple graph $G$,
the chromatic number of $G^{\mathrm{c}}$ equals the independence number $\alpha(G)$. -/
theorem Colorable.chromaticNumber_compl_eq_indepNum_of_two [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : Gᶜ.chromaticNumber = G.indepNum := by
  have hperf := Colorable.isPerfect_compl_of_two hG (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _),
    cliqueNum_compl] at hperf

/-- Natural-number form of König clique-cover duality: for every finite `2`-colorable simple graph
$G$, $\chi(G^{\mathrm{c}}).\mathrm{toNat} = \alpha(G)$. -/
theorem Colorable.toNat_chromaticNumber_compl_eq_indepNum_of_two [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : Gᶜ.chromaticNumber.toNat = G.indepNum := by
  rw [Colorable.chromaticNumber_compl_eq_indepNum_of_two hG, ENat.toNat_natCast]

/-- Explicit clique-partition existence in König's clique-cover duality: every finite `2`-colorable
simple graph $G$ admits a partition of $V$ into $\alpha(G)$ cliques of $G$. -/
theorem Colorable.exists_isCliquePartition_indepNum_of_two [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ∃ P : Fin G.indepNum → Set V, (IsCliquePartition G) P := by
  rw [← colorable_compl_iff_exists_isCliquePartition]
  exact chromaticNumber_le_iff_colorable.mp
    (Colorable.chromaticNumber_compl_eq_indepNum_of_two hG).le

/-- Every finite Berge graph $G = (V, E)$ satisfies $|V| \le \alpha(G)\,\omega(G)$ (`Nat.card`
form). -/
theorem IsBerge.natCard_le_indepNum_mul_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : Nat.card V ≤ G.indepNum * G.cliqueNum :=
  IsPerfect.natCard_le_indepNum_mul_cliqueNum hG.isPerfect

/-- Every finite Berge graph $G = (V, E)$ satisfies $|V| \le \alpha(G)\,\omega(G)$ (`Fintype.card`
form). -/
theorem IsBerge.card_le_indepNum_mul_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : IsBerge G) : Fintype.card V ≤ G.indepNum * G.cliqueNum :=
  IsPerfect.card_le_indepNum_mul_cliqueNum hG.isPerfect

/-- Real-valued polynomial Ramsey bound on finite Berge graphs:
$\sqrt{|V|} \le \max\{\alpha(G), \omega(G)\}$. -/
theorem IsBerge.sqrt_card_le_max_indepNum_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : IsBerge G) :
    Real.sqrt (Fintype.card V) ≤ max (G.indepNum : ℝ) (G.cliqueNum : ℝ) :=
  IsPerfect.sqrt_card_le_max_indepNum_cliqueNum hG.isPerfect

/-- Integer-ceiling polynomial Ramsey bound on finite Berge graphs:
$\lceil \sqrt{|V|} \rceil \le \max\{\alpha(G), \omega(G)\}$ (`Fintype.card` form). -/
theorem IsBerge.ceil_sqrt_card_le_max_indepNum_cliqueNum [Fintype V] {G : SimpleGraph V}
    (hG : IsBerge G) :
    ⌈Real.sqrt (Fintype.card V)⌉₊ ≤ max G.indepNum G.cliqueNum :=
  IsPerfect.ceil_sqrt_card_le_max_indepNum_cliqueNum hG.isPerfect

/-- Integer-ceiling polynomial Ramsey bound on finite Berge graphs:
$\lceil \sqrt{|V|} \rceil \le \max\{\alpha(G), \omega(G)\}$ (`Nat.card` form). -/
theorem IsBerge.ceil_sqrt_natCard_le_max_indepNum_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) :
    ⌈Real.sqrt (Nat.card V)⌉₊ ≤ max G.indepNum G.cliqueNum :=
  IsPerfect.ceil_sqrt_natCard_le_max_indepNum_cliqueNum hG.isPerfect

/-- **Weighted Linear Optimization over $\mathrm{QSTAB}(G)$ on Berge Graphs** (attainment form):
for every finite Berge graph $G = (V, E)$ and every weight vector $w \in \mathbb{R}^V$, there
exists an independent set $I_0 \subseteq V$ whose weight $\sum_{v \in I_0} w_v$ simultaneously
attains both the maximum over all independent sets of $G$ and the linear-programming maximum of
$\sum_{v \in V} w_v x_v$ over $\mathrm{QSTAB}(G)$. -/
theorem IsBerge.exists_isGreatest_fractionalStableSetPolytope [Fintype V] {G : SimpleGraph V}
    (hG : IsBerge G) (w : V → ℝ) :
    ∃ I₀ : Finset V, G.IsIndepSet ↑I₀ ∧
      IsGreatest ((fun I : Finset V ↦ ∑ v ∈ I, w v) '' {I : Finset V | G.IsIndepSet ↑I})
        (∑ v ∈ I₀, w v) ∧
      IsGreatest ((fun x : V → ℝ ↦ ∑ v : V, w v * x v) '' (fractionalStableSetPolytope G))
        (∑ v ∈ I₀, w v) := by
  rw [← hG.stableSetPolytope_eq_fractionalStableSetPolytope]
  exact exists_isIndepSet_isGreatest_stableSetPolytope G w

/-- **Weighted Linear Optimization over $\mathrm{QSTAB}(G)$ on Berge Graphs** (supremum equality
form): for every finite Berge graph $G = (V, E)$ and every weight vector $w \in \mathbb{R}^V$,
$\sup_{I \text{ indep.}} \sum_{v \in I} w_v =
\sup_{x \in \mathrm{QSTAB}(G)} \sum_{v \in V} w_v x_v$. -/
theorem IsBerge.sSup_weight_eq_sSup_fractionalStableSetPolytope [Fintype V] {G : SimpleGraph V}
    (hG : IsBerge G) (w : V → ℝ) :
    sSup ((fun I : Finset V ↦ ∑ v ∈ I, w v) '' {I : Finset V | G.IsIndepSet ↑I}) =
      sSup ((fun x : V → ℝ ↦ ∑ v : V, w v * x v) '' (fractionalStableSetPolytope G)) := by
  rw [← hG.stableSetPolytope_eq_fractionalStableSetPolytope]
  exact sSup_indepSet_weight_eq_sSup_stableSetPolytope G w

private lemma isIndepSet_iff_induce_eq_bot {G : SimpleGraph V} {I : Set V} :
    G.IsIndepSet I ↔ G.induce I = ⊥ := by
  constructor
  · intro hI
    ext u v
    simp only [induce_adj, bot_adj, iff_false]
    intro hadj
    exact hI u.2 v.2 (G.ne_of_adj hadj) hadj
  · intro hbot u hu v hv _ hadj
    have h : (G.induce I).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [hbot] at h
    exact h

/-- Induced-edgeless formulation of weighted linear optimization on Berge graphs: for every finite
Berge graph $G = (V, E)$ and weight vector $w \in \mathbb{R}^V$,
$\sup\{\sum_{v \in V} (\mathbf{1}_I w)_v : I \subseteq V,\, G[I] = \bot\} =
\sup\{\sum_{v \in V} w_v x_v : x \in \mathrm{QSTAB}(G)\}$. -/
theorem IsBerge.sSup_induce_bot_eq_sSup_fractionalStableSetPolytope [Fintype V]
    {G : SimpleGraph V} (hG : IsBerge G) (w : V → ℝ) :
    sSup ((fun I : Set V ↦ ∑ v : V, Set.indicator I w v) '' {I : Set V | G.induce I = ⊥}) =
      sSup ((fun x : V → ℝ ↦ ∑ v : V, w v * x v) '' (fractionalStableSetPolytope G)) := by
  classical
  have hsum (J : Finset V) : ∑ v : V, Set.indicator (J : Set V) w v = ∑ v ∈ J, w v := by
    rw [← vertexWeightLinearMap_indicator_one w J, vertexWeightLinearMap_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ J <;> simp [hv]
  have himg : ((fun I : Set V ↦ ∑ v : V, Set.indicator I w v) '' {I : Set V | G.induce I = ⊥}) =
      ((fun I : Finset V ↦ ∑ v ∈ I, w v) '' {I : Finset V | G.IsIndepSet ↑I}) := by
    ext r
    constructor
    · rintro ⟨I, hI, rfl⟩
      refine ⟨I.toFinset, ?_, by simpa [Set.coe_toFinset] using (hsum I.toFinset).symm⟩
      simpa [Set.coe_toFinset] using isIndepSet_iff_induce_eq_bot.mpr hI
    · rintro ⟨I, hI, rfl⟩
      exact ⟨↑I, isIndepSet_iff_induce_eq_bot.mp hI, hsum I⟩
  rw [himg]
  exact hG.sSup_weight_eq_sSup_fractionalStableSetPolytope w

end SPGTCorollaries

end PaperLib.SimpleGraph
