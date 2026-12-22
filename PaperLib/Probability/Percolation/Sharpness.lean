module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.GraphPercolation

import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.DisjointOccurrence
import PaperLib.Probability.Percolation.PivotalRusso
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Duminil-Copin–Tassion Sharpness of the Phase Transition on $\mathbb{Z}^d$

This module formalizes the Duminil-Copin–Tassion (2016) sharpness inequalities for homogeneous
Bernoulli bond percolation on the $d$-dimensional integer lattice `SimpleGraph.intLatticeGraph d`:

1. **Induced-subgraph connectivity, set-reachability, oriented boundary, and $\varphi_p(S)$**:
   `SimpleGraph.bondInduceConnEvent`, `SimpleGraph.bondReachSetEvent`,
   `SimpleGraph.intLatticeOrientedBoundary`, and `SimpleGraph.dctPhi`, together with measurability,
   monotonicity in $p$, nonnegativity, and the singleton evaluation $\varphi_p(\{0\}) = 2dp$.
2. **Subcritical exponential decay via $\varphi_p(S)$**
   (`SimpleGraph.bondMeasure_real_intLatticeGraph_reachOutside_le_dctPhi_pow`):
   for any finite $S \subseteq \mathbb{Z}^d$ with $0 \in S$ contained strictly inside the
   $\ell_1$-ball of radius $L > 0$, the probability of reaching $\{z \in \mathbb{Z}^d \mid
   \|z\|_1 \ge kL\}$ from $0$ is at most $\varphi_p(S)^k$ for all $k \in \mathbb{N}$.
3. **Supercritical mean-field lower bound**
   (`SimpleGraph.sub_div_one_sub_le_bondTheta_intLatticeGraph`):
   for $d \ge 1$ and $p_0 \le p$ with $p_0 < 1$, if $\varphi_{p_0}(S) \ge 1$ for every finite
   $S \ni 0$, then $(p - p_0) / (1 - p_0) \le \theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0)$.

## Main declarations

- `SimpleGraph.bondInduceConnEvent`, `SimpleGraph.bondReachSetEvent`: bond connectivity within a
  vertex subset $S$ and reachability from a vertex to a target set $A$.
- `SimpleGraph.intLatticeOrientedBoundary`, `SimpleGraph.dctPhi`: oriented edge boundary
  $\Delta S$ of a finite lattice set $S$ and the Duminil-Copin–Tassion quantity $\varphi_p(S)$.
- `SimpleGraph.bondMeasure_real_intLatticeGraph_reachOutside_le_dctPhi_pow`: iterative three-fold
  BK bound $\mathbb{P}_p(0 \leftrightarrow \{\|z\|_1 \ge kL\}) \le \varphi_p(S)^k$.
- `SimpleGraph.sub_div_one_sub_le_bondTheta_intLatticeGraph`: Margulis–Russo differential
  inequality and mean-field lower bound $(p - p_0) / (1 - p_0) \le \theta_p(0)$.

## References

* Yacine Aoun, *Short proof of the sharpness of the phase transition for the random-cluster
  model with $q=2$*, arXiv:2012.03276 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Induced-subgraph connectivity, set-reachability, oriented boundary, and $\varphi_p(S)$ -/

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- Event that $u$ and $v$ are connected by an open bond walk whose support lies entirely in
$S \subseteq V$. -/
def bondInduceConnEvent (S : Set V) (u v : V) : Set (G.edgeSet → Bool) :=
  {ω | ∃ w : (G.bondOpenGraph ω).Walk u v, ∀ x ∈ w.support, x ∈ S}

/-- Definitional expansion of `bondInduceConnEvent`. -/
theorem bondInduceConnEvent_def (S : Set V) (u v : V) :
    G.bondInduceConnEvent S u v =
      {ω | ∃ w : (G.bondOpenGraph ω).Walk u v, ∀ x ∈ w.support, x ∈ S} := rfl

/-- Membership characterization of `G.bondInduceConnEvent S u v`. -/
@[simp, grind =]
theorem mem_bondInduceConnEvent {S : Set V} {u v : V} {ω : G.edgeSet → Bool} :
    ω ∈ G.bondInduceConnEvent S u v ↔
      ∃ w : (G.bondOpenGraph ω).Walk u v, ∀ x ∈ w.support, x ∈ S := Iff.rfl

/-- `bondInduceConnEvent` is an increasing (upper-set) event on `G.edgeSet → Bool`. -/
theorem isUpperSet_bondInduceConnEvent (S : Set V) (u v : V) :
    IsUpperSet (G.bondInduceConnEvent S u v) := by
  rintro ω ω' hle ⟨w, hwS⟩
  refine ⟨w.mapLe (G.bondOpenGraph_mono hle), fun x hx ↦ ?_⟩
  rw [Walk.mapLe, Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hwS y hy

/-- If $v \in S$, then `G.bondInduceConnEvent S v v = Set.univ`. -/
@[simp]
theorem bondInduceConnEvent_self {S : Set V} {v : V} (hv : v ∈ S) :
    G.bondInduceConnEvent S v v = Set.univ := by
  ext ω
  simp only [mem_bondInduceConnEvent, Set.mem_univ, iff_true]
  exact ⟨Walk.nil, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv⟩

/-- Event that vertex $v$ reaches some vertex in $A \subseteq V$ in `G.bondOpenGraph ω`. -/
def bondReachSetEvent (v : V) (A : Set V) : Set (G.edgeSet → Bool) :=
  {ω | ∃ u ∈ A, (G.bondOpenGraph ω).Reachable v u}

/-- Definitional expansion of `bondReachSetEvent`. -/
theorem bondReachSetEvent_def (v : V) (A : Set V) :
    G.bondReachSetEvent v A = {ω | ∃ u ∈ A, (G.bondOpenGraph ω).Reachable v u} := rfl

/-- Membership characterization of `G.bondReachSetEvent v A`. -/
@[simp, grind =]
theorem mem_bondReachSetEvent {v : V} {A : Set V} {ω : G.edgeSet → Bool} :
    ω ∈ G.bondReachSetEvent v A ↔ ∃ u ∈ A, (G.bondOpenGraph ω).Reachable v u := Iff.rfl

/-- `bondReachSetEvent` is an increasing (upper-set) event on `G.edgeSet → Bool`. -/
theorem isUpperSet_bondReachSetEvent (v : V) (A : Set V) :
    IsUpperSet (G.bondReachSetEvent v A) :=
  fun _ _ hle ⟨u, huA, hvu⟩ ↦ ⟨u, huA, Reachable.mono (G.bondOpenGraph_mono hle) hvu⟩

/-- Reaching an empty target set is the empty event. -/
@[simp]
theorem bondReachSetEvent_empty (v : V) : G.bondReachSetEvent v ∅ = ∅ := by ext; simp

/-- Reaching a set containing $v$ is the full event `Set.univ`. -/
theorem bondReachSetEvent_of_mem {v : V} {A : Set V} (hv : v ∈ A) :
    G.bondReachSetEvent v A = Set.univ := by
  ext ω
  simp only [mem_bondReachSetEvent, Set.mem_univ, iff_true]
  exact ⟨v, hv, Reachable.refl v⟩

private lemma bondInduceConnEvent_eq_preimage_induce {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    G.bondInduceConnEvent S u v =
      (fun ω : G.edgeSet → Bool ↦ fun e : (G.induce S).edgeSet ↦
        ω ((Embedding.induce S).mapEdgeSet e)) ⁻¹'
          (G.induce S).bondConnEvent ⟨u, hu⟩ ⟨v, hv⟩ := by
  ext ω
  simp only [mem_bondInduceConnEvent, Set.mem_preimage, mem_bondConnEvent]
  constructor
  · rintro ⟨w, hwS⟩
    refine ⟨(w.induce S hwS).transfer ((G.induce S).bondOpenGraph _) fun e he ↦ ?_⟩
    have he' := (w.induce S hwS).edges_subset_edgeSet he
    refine Sym2.ind (fun a b hab ↦ ?_) e he'
    simp only [mem_edgeSet, induce_adj, bondOpenGraph_adj] at hab ⊢
    rcases hab with ⟨hadj, hω⟩
    exact ⟨hadj, hω⟩
  · rintro ⟨w⟩
    refine ⟨w.map ⟨Subtype.val, fun {a b} hab ↦ hab⟩, fun x hx ↦ ?_⟩
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property

/-- Over a countable vertex type $V$, `G.bondInduceConnEvent S u v` is measurable. -/
theorem measurableSet_bondInduceConnEvent [Countable V] (S : Set V) (u v : V) :
    MeasurableSet (G.bondInduceConnEvent S u v) := by
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · rw [G.bondInduceConnEvent_eq_preimage_induce hu hv]
      exact ((G.induce S).measurableSet_bondConnEvent ⟨u, hu⟩ ⟨v, hv⟩).preimage
        (Measurable.of_eval fun e ↦ measurable_pi_apply ((Embedding.induce S).mapEdgeSet e))
    · have hempty : G.bondInduceConnEvent S u v = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨w, hwS⟩ ↦ hv (hwS v w.end_mem_support)
      rw [hempty]; exact .empty
  · have hempty : G.bondInduceConnEvent S u v = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨w, hwS⟩ ↦ hu (hwS u w.start_mem_support)
    rw [hempty]; exact .empty

/-- Over a countable vertex type $V$, `G.bondReachSetEvent v A` is measurable. -/
theorem measurableSet_bondReachSetEvent [Countable V] (v : V) (A : Set V) :
    MeasurableSet (G.bondReachSetEvent v A) := by
  have heq : G.bondReachSetEvent v A = ⋃ u : A, G.bondConnEvent v u.val := by
    ext ω
    simp only [Set.mem_iUnion, mem_bondReachSetEvent, mem_bondConnEvent,
      Subtype.exists, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦ G.measurableSet_bondConnEvent v u.val

/-- The oriented edge boundary $\Delta S$ of a finite set $S \subseteq \mathbb{Z}^d$: all ordered
pairs $(x, y)$ with $x \in S$, $y \notin S$, and $x \sim y$ in `intLatticeGraph d`. -/
def intLatticeOrientedBoundary (d : ℕ) (S : Finset (Fin d → ℤ)) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (S.biUnion fun x ↦
    (intLatticeNeighbors x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩).filter
    fun e ↦ e.2 ∉ S

/-- Definitional expansion of `intLatticeOrientedBoundary`. -/
theorem intLatticeOrientedBoundary_def (d : ℕ) (S : Finset (Fin d → ℤ)) :
    intLatticeOrientedBoundary d S =
      (S.biUnion fun x ↦
        (intLatticeNeighbors x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩).filter
        fun e ↦ e.2 ∉ S := rfl

/-- Membership characterization of `intLatticeOrientedBoundary d S`:
$(x, y) \in \Delta S$ iff $x \in S$, $y \notin S$, and `intLatticeGraph d` has edge $\{x, y\}$. -/
@[simp, grind =]
theorem mem_intLatticeOrientedBoundary {d : ℕ} {S : Finset (Fin d → ℤ)}
    {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ intLatticeOrientedBoundary d S ↔
      e.1 ∈ S ∧ e.2 ∉ S ∧ (intLatticeGraph d).Adj e.1 e.2 := by
  rcases e with ⟨x, y⟩
  simp only [intLatticeOrientedBoundary_def, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_map, mem_intLatticeNeighbors]
  constructor
  · rintro ⟨⟨x', hx', y', hadj, heq⟩, hy⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hx', hy, hadj⟩
  · rintro ⟨hx, hy, hadj⟩
    exact ⟨⟨x, hx, y, hadj, rfl⟩, hy⟩

/-- The Duminil-Copin–Tassion functional
$\varphi_p(S) = p \sum_{(x, y) \in \Delta S} \mathbb{P}_p(0 \xleftrightarrow{S} x)$
for a finite set $S \subseteq \mathbb{Z}^d$. -/
noncomputable def dctPhi (d : ℕ) (p : unitInterval) (S : Finset (Fin d → ℤ)) : ℝ :=
  (p : ℝ) * ∑ e ∈ intLatticeOrientedBoundary d S,
    ((intLatticeGraph d).bondMeasure p).real
      ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1)

/-- Definitional expansion of `dctPhi`. -/
theorem dctPhi_def (d : ℕ) (p : unitInterval) (S : Finset (Fin d → ℤ)) :
    dctPhi d p S =
      (p : ℝ) * ∑ e ∈ intLatticeOrientedBoundary d S,
        ((intLatticeGraph d).bondMeasure p).real
          ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1) := rfl

/-- `dctPhi d p S` is nonnegative for all $d, p, S$. -/
theorem dctPhi_nonneg (d : ℕ) (p : unitInterval) (S : Finset (Fin d → ℤ)) :
    0 ≤ dctPhi d p S :=
  mul_nonneg p.property.1 (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- `dctPhi d · S` is monotone in $p \in [0, 1]$. -/
theorem dctPhi_mono (d : ℕ) (S : Finset (Fin d → ℤ)) {p q : unitInterval} (hpq : p ≤ q) :
    dctPhi d p S ≤ dctPhi d q S := by
  rw [dctPhi_def, dctPhi_def]
  refine mul_le_mul hpq (Finset.sum_le_sum fun e _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) q.property.1
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    ((intLatticeGraph d).isUpperSet_bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1)
    ((intLatticeGraph d).measurableSet_bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1)

/-- Explicit evaluation of `dctPhi` on the singleton $\{0\}$:
$\varphi_p(\{0\}) = 2 d p$. -/
@[simp]
theorem dctPhi_singleton_zero (d : ℕ) (p : unitInterval) :
    dctPhi d p {0} = 2 * (d : ℝ) * (p : ℝ) := by
  rw [dctPhi_def]
  let emb : (Fin d → ℤ) ↪ (Fin d → ℤ) × (Fin d → ℤ) :=
    ⟨fun y ↦ (0, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hbd : intLatticeOrientedBoundary d {0} = (intLatticeNeighbors (0 : Fin d → ℤ)).map emb := by
    ext ⟨x, y⟩
    simp only [mem_intLatticeOrientedBoundary, Finset.mem_singleton, Finset.mem_map,
      mem_intLatticeNeighbors]
    constructor
    · rintro ⟨rfl, _, hadj⟩
      exact ⟨y, hadj, rfl⟩
    · rintro ⟨y', hadj, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, fun h0 ↦ (intLatticeGraph d).loopless.irrefl 0 (h0 ▸ hadj), hadj⟩
  rw [hbd, Finset.sum_map]
  have hterm : ∀ y : Fin d → ℤ,
      ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondInduceConnEvent (({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
          0 (emb y).1) = 1 := fun _ ↦ by
    change ((intLatticeGraph d).bondMeasure p).real
      ((intLatticeGraph d).bondInduceConnEvent (({0} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
        0 0) = 1
    rw [Finset.coe_singleton,
      bondInduceConnEvent_self (intLatticeGraph d) (Set.mem_singleton (0 : Fin d → ℤ)),
      probReal_univ]
  simp_rw [hterm]
  simp only [Finset.sum_const, card_intLatticeNeighbors, nsmul_eq_mul, mul_one, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

/-- Non-vacuity witness: for $d \ge 1$ and $p = 1/2$, $\varphi_{1/2}(\{0\}) = d \ge 1$. -/
theorem exists_nontrivial_dctPhi_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : unitInterval, dctPhi d p {0} = (d : ℝ) ∧ 1 ≤ dctPhi d p {0} := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have heq : dctPhi d half {0} = (d : ℝ) := by
    rw [dctPhi_singleton_zero]; simp only [half]; ring
  exact ⟨half, heq, heq ▸ hd_r⟩

end Definitions

/-! ### Duminil-Copin–Tassion Theorem 1: iterative BK bound -/

section SubcriticalDecayBound

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.val y.val)
        (p₁ : G.Walk u x.val) (p₂ : G.Walk y.val v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
    by_cases hw : w ∈ S
    · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
      refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
      rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
      · exact hu
      · exact hq₁S z hz'
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q,
        fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

private def intLatticeBallEdgeSet (d r : ℕ) : Set (intLatticeGraph d).edgeSet :=
  {e | ∀ v ∈ e.val, intL1Norm v ≤ r}

private lemma finite_intLatticeBallEdgeSet (d r : ℕ) : (intLatticeBallEdgeSet d r).Finite := by
  let B : Set (Fin d → ℤ) := (intL1Ball (0 : Fin d → ℤ) r : Set (Fin d → ℤ))
  have hB : B.Finite := (intL1Ball (0 : Fin d → ℤ) r).finite_toSet
  have himg : ((fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ s(p.1, p.2)) '' (B ×ˢ B)).Finite :=
    (hB.prod hB).image _
  refine (himg.preimage Subtype.val_injective.injOn).subset fun e he ↦ ?_
  rcases e with ⟨e_val, he_mem⟩
  change e_val ∈ (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ s(p.1, p.2)) '' (B ×ˢ B)
  have he' : ∀ v ∈ e_val, intL1Norm v ≤ r := he
  revert he'
  refine Sym2.ind (fun x y hxy ↦ ?_) e_val
  simp only [Set.mem_image, Set.mem_prod, B, Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
  exact ⟨(x, y), ⟨hxy x (Sym2.mem_mk_left x y), hxy y (Sym2.mem_mk_right x y)⟩, rfl⟩

private lemma intL1Norm_le_of_mem_walk_support {d : ℕ} {u v : Fin d → ℤ}
    (w : (intLatticeGraph d).Walk u v) {z : Fin d → ℤ} (hz : z ∈ w.support) :
    intL1Norm z ≤ intL1Norm u + w.length := by
  induction w with
  | nil =>
    rw [List.mem_singleton.mp hz]; simp
  | @cons a b c hadj q ih =>
    rcases List.mem_cons.mp (Walk.support_cons hadj q ▸ hz) with rfl | hz'
    · simp
    · have hstep : intL1Norm b ≤ intL1Norm a + 1 := by
        have h1 := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hadj
        simp only [intL1Dist_zero_left, ← Int.natCast_natAbs] at h1
        omega
      have hq := ih hz'
      rw [Walk.length_cons]
      omega

private lemma walk_edges_subset_intLatticeBallEdgeSet {d : ℕ} {u v : Fin d → ℤ}
    (w : (intLatticeGraph d).Walk u v) {R : ℕ} (hR : intL1Norm u + w.length ≤ R)
    {e : (intLatticeGraph d).edgeSet} (he : e.val ∈ w.edges) :
    e ∈ intLatticeBallEdgeSet d R := by
  intro z hz
  have hsupp : z ∈ w.support := w.mem_support_of_mem_edges he hz
  exact (intL1Norm_le_of_mem_walk_support w hsupp).trans hR

private def reachOutsideBoundEvent (d L k R : ℕ) : Set ((intLatticeGraph d).edgeSet → Bool) :=
  {ω | ∃ u : Fin d → ℤ, k * L ≤ intL1Norm u ∧
    ∃ w : ((intLatticeGraph d).bondOpenGraph ω).Walk 0 u, w.length ≤ R}

private def reachOutsideFromEvent (d L k R : ℕ) (y : Fin d → ℤ) :
    Set ((intLatticeGraph d).edgeSet → Bool) :=
  {ω | ∃ u : Fin d → ℤ, k * L ≤ intL1Dist y u ∧
    ∃ w : ((intLatticeGraph d).bondOpenGraph ω).Walk y u, w.length ≤ R}

private lemma reachOutsideBoundEvent_eq_from_zero (d L k R : ℕ) :
    reachOutsideBoundEvent d L k R = reachOutsideFromEvent d L k R 0 := by
  ext ω; simp [reachOutsideBoundEvent, reachOutsideFromEvent]

private lemma reachOutsideBoundEvent_zero (d L R : ℕ) :
    reachOutsideBoundEvent d L 0 R = Set.univ := by
  ext ω
  simp only [reachOutsideBoundEvent, zero_mul, Nat.zero_le, true_and, Set.mem_univ, iff_true,
    Set.mem_ofPred_eq]
  exact ⟨0, Walk.nil, Nat.zero_le R⟩

private lemma measurableSet_reachOutsideFromEvent (d L k R : ℕ) (y : Fin d → ℤ) :
    MeasurableSet (reachOutsideFromEvent d L k R y) := by
  have heq : reachOutsideFromEvent d L k R y =
      ⋃ (r : Fin (R + 1))
        (w : (intLatticeGraph d).finsetRootedWalkLength r.val y)
        (_ : k * L ≤ intL1Dist y w.val.1),
        {ω : (intLatticeGraph d).edgeSet → Bool |
          ∀ e ∈ w.val.2.edges, ∃ he : e ∈ (intLatticeGraph d).edgeSet, ω ⟨e, he⟩ = true} := by
    ext ω
    simp only [reachOutsideFromEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists,
      mem_finsetRootedWalkLength, exists_prop]
    constructor
    · rintro ⟨u, hdist, w, hlen⟩
      refine ⟨⟨w.length, Nat.lt_succ_of_le hlen⟩,
        ⟨u, w.mapLe ((intLatticeGraph d).bondOpenGraph_le ω)⟩, by simp, hdist, fun e he ↦ ?_⟩
      have he' := w.edges_subset_edgeSet (w.edges_mapLe_eq_edges _ ▸ he)
      rwa [bondOpenGraph_edgeSet] at he'
    · rintro ⟨⟨r, hr⟩, ⟨u, w⟩, hlen, hdist, hopen⟩
      refine ⟨u, hdist, w.transfer ((intLatticeGraph d).bondOpenGraph ω) fun e he ↦ ?_, ?_⟩
      · rw [bondOpenGraph_edgeSet]; exact hopen e he
      · simp [hlen, Nat.lt_succ_iff.mp hr]
  rw [heq]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hfin : {ω : (intLatticeGraph d).edgeSet → Bool |
      ∀ e ∈ w.val.2.edges, ∃ he : e ∈ (intLatticeGraph d).edgeSet, ω ⟨e, he⟩ = true} =
      ⋂ e : w.val.2.edges.toFinset,
        {ω | ∃ he : e.val ∈ (intLatticeGraph d).edgeSet, ω ⟨e.val, he⟩ = true} := by
    ext ω; simp
  rw [hfin]
  refine MeasurableSet.iInter fun e ↦ ?_
  by_cases he : e.val ∈ (intLatticeGraph d).edgeSet
  · simp only [he, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · simp [he]

private lemma bondMeasure_real_reachOutsideFromEvent_eq (d L k R : ℕ) (p : unitInterval)
    (y : Fin d → ℤ) :
    ((intLatticeGraph d).bondMeasure p).real (reachOutsideFromEvent d L k R y) =
      ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) := by
  let τ : intLatticeGraph d ≃g intLatticeGraph d := intLatticeTranslateIso y
  let f : (intLatticeGraph d).edgeSet ≃ (intLatticeGraph d).edgeSet := τ.mapEdgeSet
  have hpre : reachOutsideFromEvent d L k R y =
      (fun ω : (intLatticeGraph d).edgeSet → Bool ↦ fun e ↦ ω (f e)) ⁻¹'
        reachOutsideBoundEvent d L k R := by
    ext ω
    simp only [reachOutsideBoundEvent, reachOutsideFromEvent, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hdist, w, hlen⟩
      have hdist' : k * L ≤ intL1Norm (u - y) := by
        rwa [← intL1Dist_def, intL1Dist_comm]
      have h0 : τ.symm y = 0 := by simp [τ]
      let hom : (intLatticeGraph d).bondOpenGraph ω →g
          (intLatticeGraph d).bondOpenGraph (fun e ↦ ω (f e)) :=
        ⟨τ.symm, fun {a b} hab ↦ by
          rcases hab with ⟨hG, hω⟩
          refine ⟨τ.symm.map_adj_iff.mpr hG, ?_⟩
          have hfe : f ⟨s(τ.symm a, τ.symm b),
              (intLatticeGraph d).mem_edgeSet.mpr (τ.symm.map_adj_iff.mpr hG)⟩ =
              ⟨s(a, b), (intLatticeGraph d).mem_edgeSet.mpr hG⟩ := by
            ext; simp [f, τ]
          dsimp only
          rwa [hfe]⟩
      have h0 : hom y = 0 := by simp [hom, τ]
      have hu : hom u = u - y := by simp [hom, τ]
      let w' : ((intLatticeGraph d).bondOpenGraph (fun e ↦ ω (f e))).Walk 0 (u - y) :=
        (w.map hom).copy h0 hu
      have hlen' : w'.length = w.length := by
        dsimp only [w']; rw [Walk.length_copy, Walk.length_map]
      exact ⟨u - y, hdist', w', hlen'.le.trans hlen⟩
    · rintro ⟨u, hdist, w, hlen⟩
      have hdist' : k * L ≤ intL1Dist y (u + y) := by
        simpa [intL1Dist_def] using hdist
      let hom : (intLatticeGraph d).bondOpenGraph (fun e ↦ ω (f e)) →g
          (intLatticeGraph d).bondOpenGraph ω :=
        ⟨τ, fun {a b} hab ↦ by
          rcases hab with ⟨hG, hω⟩
          refine ⟨τ.map_adj_iff.mpr hG, ?_⟩
          have hfe : f ⟨s(a, b), (intLatticeGraph d).mem_edgeSet.mpr hG⟩ =
              ⟨s(τ a, τ b), (intLatticeGraph d).mem_edgeSet.mpr (τ.map_adj_iff.mpr hG)⟩ := rfl
          simpa only [← hfe] using hω⟩
      have hy0 : hom 0 = y := by simp [hom, τ]
      have hu : hom u = u + y := by simp [hom, τ]
      let w' : ((intLatticeGraph d).bondOpenGraph ω).Walk y (u + y) := (w.map hom).copy hy0 hu
      have hlen' : w'.length = w.length := by
        dsimp only [w']; rw [Walk.length_copy, Walk.length_map]
      exact ⟨u + y, hdist', w', hlen'.le.trans hlen⟩
  have hmeas : Measurable (fun ω : (intLatticeGraph d).edgeSet → Bool ↦ fun e ↦ ω (f e)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (f e)
  have hm0 : MeasurableSet (reachOutsideBoundEvent d L k R) := by
    rw [reachOutsideBoundEvent_eq_from_zero]
    exact measurableSet_reachOutsideFromEvent d L k R 0
  rw [hpre, ← map_measureReal_apply hmeas hm0, bondMeasure_def,
    map_precomp_bernoulliHomMeasure f.injective p]

private lemma bondMeasure_real_reachOutsideBoundEvent_succ_le (d L k R : ℕ) (p : unitInterval)
    (S : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ S)
    (hS : ∀ x ∈ S, intL1Norm x < L) :
    ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L (k + 1) R) ≤
      dctPhi d p S * ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) := by
  classical
  let F : Set (intLatticeGraph d).edgeSet := intLatticeBallEdgeSet d (R + L)
  have _ : Finite F := finite_intLatticeBallEdgeSet d (R + L)
  have hres_meas :
      Measurable (F.domRestrict : ((intLatticeGraph d).edgeSet → Bool) → (F → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.val
  have hmap_F :
      ((intLatticeGraph d).bondMeasure p).map F.domRestrict = bernoulliHomMeasure F p := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure]
  let liftF : (F → Bool) → ((intLatticeGraph d).edgeSet → Bool) :=
    fun η e ↦ if he : e ∈ F then η ⟨e, he⟩ else false
  have hlift_mono : Monotone liftF := fun η₁ η₂ hle e ↦ by
    by_cases he : e ∈ F
    · simp only [liftF, he, ↓reduceDIte]; exact hle ⟨e, he⟩
    · simp [liftF, he]
  let A_F : (Fin d → ℤ) → Set (F → Bool) := fun x ↦
    {η | liftF η ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x}
  let B_F : ∀ (x y : Fin d → ℤ), (intLatticeGraph d).Adj x y → Set (F → Bool) :=
    fun x y hxy ↦ {η | liftF η ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ = true}
  let C_F : (Fin d → ℤ) → Set (F → Bool) := fun y ↦
    {η | liftF η ∈ reachOutsideFromEvent d L k R y}
  let E_F : Set (F → Bool) := {η | liftF η ∈ reachOutsideBoundEvent d L (k + 1) R}
  have hA_up : ∀ x, IsUpperSet (A_F x) := fun x _ _ hle hη ↦
    (intLatticeGraph d).isUpperSet_bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x (hlift_mono hle) hη
  have hB_up : ∀ x y hxy, IsUpperSet (B_F x y hxy) := fun _ _ _ _ _ hle hη ↦
    Bool.le_iff_imp.mp (hlift_mono hle _) hη
  have hC_up : ∀ y, IsUpperSet (C_F y) := fun y _ _ hle ⟨u, hd, w, hl⟩ ↦
    ⟨u, hd, w.mapLe ((intLatticeGraph d).bondOpenGraph_mono (hlift_mono hle)), by simpa using hl⟩
  have hwalk_lift : ∀ (ω : (intLatticeGraph d).edgeSet → Bool) {u v : Fin d → ℤ}
      (w : ((intLatticeGraph d).bondOpenGraph ω).Walk u v),
      (∀ e ∈ w.edges, ∃ he : e ∈ (intLatticeGraph d).edgeSet, ⟨e, he⟩ ∈ F) →
      ∃ w' : ((intLatticeGraph d).bondOpenGraph (liftF (F.domRestrict ω))).Walk u v,
        w'.length = w.length ∧ w'.support = w.support := by
    intro ω u v w hwF
    let wG : (intLatticeGraph d).Walk u v := w.mapLe ((intLatticeGraph d).bondOpenGraph_le ω)
    have htrans : ∀ e ∈ wG.edges,
        e ∈ ((intLatticeGraph d).bondOpenGraph (liftF (F.domRestrict ω))).edgeSet := by
      intro e he
      rw [Walk.edges_mapLe_eq_edges] at he
      obtain ⟨heG, heF⟩ := hwF e he
      have hopen := w.edges_subset_edgeSet he
      rw [bondOpenGraph_edgeSet] at hopen ⊢
      exact ⟨heG, by simpa [liftF, heF] using hopen.2⟩
    refine ⟨wG.transfer _ htrans, by simp [wG], by simp [wG]⟩
  have hlift_le : ∀ ω : (intLatticeGraph d).edgeSet → Bool, liftF (F.domRestrict ω) ≤ ω := by
    intro ω e
    by_cases he : e ∈ F
    · simp [liftF, he]
    · simp [liftF, he]
  have hE_eq : reachOutsideBoundEvent d L (k + 1) R = F.domRestrict ⁻¹' E_F := by
    ext ω
    simp only [Set.mem_preimage, E_F, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hdist, w, hlen⟩
      have hwF : ∀ e ∈ w.edges, ∃ he : e ∈ (intLatticeGraph d).edgeSet, ⟨e, he⟩ ∈ F := by
        intro e he
        have heG : e ∈ (intLatticeGraph d).edgeSet :=
          (w.mapLe ((intLatticeGraph d).bondOpenGraph_le ω)).edges_subset_edgeSet
            (by simpa using he)
        refine ⟨heG, walk_edges_subset_intLatticeBallEdgeSet
          (w.mapLe ((intLatticeGraph d).bondOpenGraph_le ω)) ?_ (by simpa using he)⟩
        simp only [intL1Norm_zero, Walk.length_mapLe, zero_add]
        omega
      obtain ⟨w', hl', _⟩ := hwalk_lift ω w hwF
      exact ⟨u, hdist, w', hl' ▸ hlen⟩
    · rintro ⟨u, hdist, w, hlen⟩
      exact ⟨u, hdist, w.mapLe ((intLatticeGraph d).bondOpenGraph_mono (hlift_le ω)),
        by simpa using hlen⟩
  have hA_pre : ∀ x ∈ S, F.domRestrict ⁻¹' (A_F x) ⊆
      (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x := fun x _ ω hω ↦
    (intLatticeGraph d).isUpperSet_bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x (hlift_le ω) hω
  have hB_pre : ∀ x y (hxy : (intLatticeGraph d).Adj x y),
      F.domRestrict ⁻¹' (B_F x y hxy) ⊆
        {ω : (intLatticeGraph d).edgeSet → Bool |
          ω ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ = true} := fun x y hxy ω hω ↦
    Bool.le_iff_imp.mp (hlift_le ω _) hω
  have hC_pre : ∀ y, F.domRestrict ⁻¹' (C_F y) ⊆ reachOutsideFromEvent d L k R y := by
    rintro y ω ⟨u, hdist, w, hlen⟩
    exact ⟨u, hdist, w.mapLe ((intLatticeGraph d).bondOpenGraph_mono (hlift_le ω)),
      by simpa using hlen⟩
  have hcover : E_F ⊆ ⋃ e ∈ intLatticeOrientedBoundary d S,
      if hxy : (intLatticeGraph d).Adj e.1 e.2 then
        disjointOccur (disjointOccur (A_F e.1) (B_F e.1 e.2 hxy)) (C_F e.2)
      else ∅ := by
    intro η hη
    rcases hη with ⟨u, hu_norm, w₀, hw₀_len⟩
    let w : ((intLatticeGraph d).bondOpenGraph (liftF η)).Walk 0 u := w₀.bypass
    have hw_path : w.IsPath := w₀.bypass_isPath
    have hw_len : w.length ≤ R := (Walk.length_bypass_le_length w₀).trans hw₀_len
    have hu_notS : u ∉ (S : Set (Fin d → ℤ)) := fun huS ↦ by
      have := hS u (Finset.mem_coe.mp huS)
      have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos k)
      omega
    obtain ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hxy_open, p₁, p₂, hp₁S, hw_eq⟩ :=
      exists_first_exit_walk w (Finset.mem_coe.mpr h0) hu_notS
    have hxy : (intLatticeGraph d).Adj x y := hxy_open.1
    have hbd_mem : (x, y) ∈ intLatticeOrientedBoundary d S :=
      mem_intLatticeOrientedBoundary.mpr ⟨Finset.mem_coe.mp hxS, by simpa using hyS, hxy⟩
    have hnodup := hw_path.edges_nodup
    rw [hw_eq, Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hcons_nd, hdisj₁⟩
    rcases List.nodup_cons.mp hcons_nd with ⟨hnot₂, _⟩
    have h_edge_F : ∀ {a b : Fin d → ℤ}
        (q : ((intLatticeGraph d).bondOpenGraph (liftF η)).Walk a b),
        q.edges ⊆ w.edges → ∀ e ∈ q.edges,
          ∃ (heG : e ∈ (intLatticeGraph d).edgeSet) (heF : ⟨e, heG⟩ ∈ F),
            η ⟨⟨e, heG⟩, heF⟩ = true := by
      intro a b q hqsub e he
      have hopen := w.edges_subset_edgeSet (hqsub he)
      rw [bondOpenGraph_edgeSet] at hopen
      rcases hopen with ⟨heG, hlift_true⟩
      by_cases heF : ⟨e, heG⟩ ∈ F
      · exact ⟨heG, heF, by simpa [liftF, heF] using hlift_true⟩
      · simp [liftF, heF] at hlift_true
    let e₀G : (intLatticeGraph d).edgeSet := ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩
    have he₀_in_w : s(x, y) ∈ w.edges := by
      rw [hw_eq, Walk.edges_append, Walk.edges_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have he₀_open := w.edges_subset_edgeSet he₀_in_w
    rw [bondOpenGraph_edgeSet] at he₀_open
    have he₀F : e₀G ∈ F := by
      by_contra hnotF
      have h2 := he₀_open.2
      simp [liftF, e₀G, hnotF] at h2
    let e₀F : F := ⟨e₀G, he₀F⟩
    let K₁ : Set F := {e | e.val.val ∈ p₁.edges}
    let K₂ : Set F := {e₀F}
    let K₃ : Set F := {e | e.val.val ∈ p₂.edges}
    have hp₁_sub : p₁.edges ⊆ w.edges := fun e he ↦ by
      rw [hw_eq, Walk.edges_append]; exact List.mem_append_left _ he
    have hp₂_sub : p₂.edges ⊆ w.edges := fun e he ↦ by
      rw [hw_eq, Walk.edges_append, Walk.edges_cons]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    have hK₁_η : K₁ ⊆ openCoords η := fun e he ↦ by
      obtain ⟨heG, heF, htrue⟩ := h_edge_F p₁ hp₁_sub e.val.val he
      have : e = ⟨⟨e.val.val, heG⟩, heF⟩ := Subtype.ext (Subtype.ext rfl)
      rwa [mem_openCoords, this]
    have hK₂_η : K₂ ⊆ openCoords η := fun e he ↦ by
      rw [Set.mem_singleton_iff.mp he, mem_openCoords]
      have h2 := he₀_open.2
      simpa [liftF, e₀F, e₀G, he₀F] using h2
    have hK₃_η : K₃ ⊆ openCoords η := fun e he ↦ by
      obtain ⟨heG, heF, htrue⟩ := h_edge_F p₂ hp₂_sub e.val.val he
      have : e = ⟨⟨e.val.val, heG⟩, heF⟩ := Subtype.ext (Subtype.ext rfl)
      rwa [mem_openCoords, this]
    have hd₁₂ : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun e he₁ he₂ ↦
      hdisj₁ e.val.val he₁ s(x, y) List.mem_cons_self
        (congrArg (fun z : F ↦ z.val.val) (Set.mem_singleton_iff.mp he₂))
    have hd₁₃ : Disjoint K₁ K₃ := Set.disjoint_left.mpr fun e he₁ he₃ ↦
      hdisj₁ e.val.val he₁ e.val.val (List.mem_cons_of_mem _ he₃) rfl
    have hd₂₃ : Disjoint K₂ K₃ := Set.disjoint_left.mpr fun e he₂ he₃ ↦ by
      have he_eq : e.val.val = s(x, y) :=
        congrArg (fun z : F ↦ z.val.val) (Set.mem_singleton_iff.mp he₂)
      exact hnot₂ (he_eq ▸ he₃)
    have hmem₁ : indicatorConfig K₁ ∈ A_F x := by
      let p₁G := p₁.mapLe ((intLatticeGraph d).bondOpenGraph_le (liftF η))
      refine ⟨p₁G.transfer ((intLatticeGraph d).bondOpenGraph (liftF (indicatorConfig K₁)))
          fun e he ↦ ?_, fun z hz ↦ ?_⟩
      · rw [Walk.edges_mapLe_eq_edges] at he
        obtain ⟨heG, heF, _⟩ := h_edge_F p₁ hp₁_sub e he
        rw [bondOpenGraph_edgeSet]
        refine ⟨heG, ?_⟩
        simp only [liftF, heF, ↓reduceDIte, indicatorConfig_apply_eq_true, K₁, Set.mem_ofPred_eq]
        exact he
      · rw [Walk.support_transfer] at hz
        dsimp only [p₁G] at hz
        rw [Walk.mapLe, Walk.support_map] at hz
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
        exact hp₁S z' hz'
    have hmem₂ : indicatorConfig K₂ ∈ B_F x y hxy := by
      simp only [B_F, Set.mem_ofPred_eq, liftF,
        show ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ ∈ F from he₀F,
        ↓reduceDIte, indicatorConfig_apply_eq_true, K₂, Set.mem_singleton_iff]
      rfl
    have hmem₃ : indicatorConfig K₃ ∈ C_F y := by
      have hy_norm : intL1Norm y ≤ L := by
        have hxL : intL1Norm x < L := hS x (Finset.mem_coe.mp hxS)
        have hstep := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hxy
        simp only [intL1Dist_zero_left, ← Int.natCast_natAbs] at hstep
        omega
      have hdist_yu : k * L ≤ intL1Dist y u := by
        have htri := intL1Dist_triangle (0 : Fin d → ℤ) y u
        simp only [intL1Dist_zero_left] at htri
        have : (k + 1) * L = k * L + L := Nat.add_mul k 1 L |> fun h ↦ by simpa using h
        omega
      have hp₂_len : p₂.length ≤ R := by
        have hlen_eq : w.length = p₁.length + (p₂.length + 1) := by
          rw [hw_eq, Walk.length_append, Walk.length_cons]
        omega
      let p₂G := p₂.mapLe ((intLatticeGraph d).bondOpenGraph_le (liftF η))
      refine ⟨u, hdist_yu,
        p₂G.transfer ((intLatticeGraph d).bondOpenGraph (liftF (indicatorConfig K₃)))
          fun e he ↦ ?_, by simpa [p₂G] using hp₂_len⟩
      rw [Walk.edges_mapLe_eq_edges] at he
      obtain ⟨heG, heF, _⟩ := h_edge_F p₂ hp₂_sub e he
      rw [bondOpenGraph_edgeSet]
      refine ⟨heG, ?_⟩
      simp only [liftF, heF, ↓reduceDIte, indicatorConfig_apply_eq_true, K₃, Set.mem_ofPred_eq]
      exact he
    refine Set.mem_biUnion hbd_mem ?_
    simp only [hxy, ↓reduceDIte]
    exact (mem_disjointOccur_three_iff_of_isUpperSet (hA_up x) (hB_up x y hxy) (hC_up y)).mpr
      ⟨K₁, K₂, K₃, hK₁_η, hK₂_η, hK₃_η, hd₁₂, hd₁₃, hd₂₃, hmem₁, hmem₂, hmem₃⟩
  have hprob_eq : ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L (k + 1) R) =
      (bernoulliHomMeasure F p).real E_F := by
    rw [hE_eq, ← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
  have hprobA_le : ∀ x ∈ S, (bernoulliHomMeasure F p).real (A_F x) ≤
      ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x) := fun x hx ↦ by
    rw [← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
    exact measureReal_mono (hA_pre x hx)
  have hprobB_le : ∀ x y (hxy : (intLatticeGraph d).Adj x y),
      (bernoulliHomMeasure F p).real (B_F x y hxy) ≤ (p : ℝ) := fun x y hxy ↦ by
    rw [← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
    refine (measureReal_mono (hB_pre x y hxy)).trans (le_of_eq ?_)
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  have hprobC_le : ∀ y, (bernoulliHomMeasure F p).real (C_F y) ≤
      ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) := fun y ↦ by
    rw [← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _)),
      ← bondMeasure_real_reachOutsideFromEvent_eq d L k R p y]
    exact measureReal_mono (hC_pre y)
  rw [hprob_eq, dctPhi_def, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
  have he_mem := mem_intLatticeOrientedBoundary.mp he
  simp only [he_mem.2.2, ↓reduceDIte]
  have hbk := bernoulliHomMeasure_real_disjointOccur_three_le p
    (hA_up e.1) (hB_up e.1 e.2 he_mem.2.2) (hC_up e.2)
  have h1 := hprobA_le e.1 he_mem.1
  have h2 := hprobB_le e.1 e.2 he_mem.2.2
  have h3 := hprobC_le e.2
  have hnn1 : 0 ≤ (bernoulliHomMeasure F p).real (A_F e.1) := measureReal_nonneg
  have hnn2 : 0 ≤ (bernoulliHomMeasure F p).real (B_F e.1 e.2 he_mem.2.2) := measureReal_nonneg
  have hnn3 : 0 ≤ (bernoulliHomMeasure F p).real (C_F e.2) := measureReal_nonneg
  have hnnA : 0 ≤ ((intLatticeGraph d).bondMeasure p).real
      ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1) := measureReal_nonneg
  have hnnC : 0 ≤ ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) :=
    measureReal_nonneg
  have hmul12 : (bernoulliHomMeasure F p).real (A_F e.1) *
      (bernoulliHomMeasure F p).real (B_F e.1 e.2 he_mem.2.2) ≤
      ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1) * (p : ℝ) :=
    mul_le_mul h1 h2 hnn2 hnnA
  have hmul123 : (bernoulliHomMeasure F p).real (A_F e.1) *
      (bernoulliHomMeasure F p).real (B_F e.1 e.2 he_mem.2.2) *
      (bernoulliHomMeasure F p).real (C_F e.2) ≤
      ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 e.1) * (p : ℝ) *
        ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) :=
    mul_le_mul hmul12 h3 hnn3 (mul_nonneg hnnA p.property.1)
  linarith [hbk, hmul123]

private lemma bondMeasure_real_reachOutsideBoundEvent_le (d L k R : ℕ) (p : unitInterval)
    (S : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ S)
    (hS : ∀ x ∈ S, intL1Norm x < L) :
    ((intLatticeGraph d).bondMeasure p).real (reachOutsideBoundEvent d L k R) ≤
      (dctPhi d p S) ^ k := by
  induction k with
  | zero =>
    rw [reachOutsideBoundEvent_zero, probReal_univ, pow_zero]
  | succ k ih =>
    rw [pow_succ']
    exact (bondMeasure_real_reachOutsideBoundEvent_succ_le d L k R p S h0 hS).trans
      (mul_le_mul_of_nonneg_left ih (dctPhi_nonneg d p S))

/-- **Duminil-Copin–Tassion Subcritical Decay Inequality**: for any finite
$S \subseteq \mathbb{Z}^d$ containing $0$ with $\max_{x \in S} \|x\|_1 < L$, and every
$k \in \mathbb{N}$,
$\mathbb{P}_p(0 \leftrightarrow \{z \in \mathbb{Z}^d \mid \|z\|_1 \ge k L\}) \le
\varphi_p(S)^k$. -/
theorem bondMeasure_real_intLatticeGraph_reachOutside_le_dctPhi_pow (d : ℕ) (p : unitInterval)
    (S : Finset (Fin d → ℤ)) {L : ℕ} (h0 : (0 : Fin d → ℤ) ∈ S)
    (hS : ∀ x ∈ S, intL1Norm x < L) (k : ℕ) :
    ((intLatticeGraph d).bondMeasure p).real
        ((intLatticeGraph d).bondReachSetEvent 0 {z : Fin d → ℤ | k * L ≤ intL1Norm z}) ≤
      (dctPhi d p S) ^ k := by
  have hunion : (intLatticeGraph d).bondReachSetEvent 0 {z : Fin d → ℤ | k * L ≤ intL1Norm z} =
      ⋃ R : ℕ, reachOutsideBoundEvent d L k R := by
    ext ω
    simp only [mem_bondReachSetEvent, Set.mem_ofPred_eq, Set.mem_iUnion, reachOutsideBoundEvent]
    constructor
    · rintro ⟨u, hnorm, ⟨w⟩⟩
      exact ⟨w.length, u, hnorm, w, le_rfl⟩
    · rintro ⟨R, u, hnorm, w, _⟩
      exact ⟨u, hnorm, ⟨w⟩⟩
  have hmono : Monotone (reachOutsideBoundEvent d L k) := fun R₁ R₂ hR ω ⟨u, hn, w, hl⟩ ↦
    ⟨u, hn, w, hl.trans hR⟩
  have htend_enn : Filter.Tendsto (fun R : ℕ ↦ (intLatticeGraph d).bondMeasure p
      (reachOutsideBoundEvent d L k R)) Filter.atTop
      (nhds ((intLatticeGraph d).bondMeasure p (⋃ R : ℕ, reachOutsideBoundEvent d L k R))) :=
    tendsto_measure_iUnion_atTop hmono
  have htend : Filter.Tendsto (fun R : ℕ ↦ ((intLatticeGraph d).bondMeasure p).real
      (reachOutsideBoundEvent d L k R)) Filter.atTop
      (nhds (((intLatticeGraph d).bondMeasure p).real
        (⋃ R : ℕ, reachOutsideBoundEvent d L k R))) := by
    simp only [measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  rw [hunion]
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun R ↦
    bondMeasure_real_reachOutsideBoundEvent_le d L k R p S h0 hS)

end SubcriticalDecayBound

/-! ### Duminil-Copin–Tassion Theorem 2: Margulis–Russo differential inequality -/

section SupercriticalMeanFieldBound

/-- Zero-extension of a partial configuration on $U \subseteq E(\mathbb{Z}^d)$ to all edges. -/
private noncomputable def zeroExtend {d : ℕ} (U : Set (intLatticeGraph d).edgeSet)
    (η : U → Bool) (e : (intLatticeGraph d).edgeSet) : Bool := by
  classical
  exact if he : e ∈ U then η ⟨e, he⟩ else false

private lemma zeroExtend_of_mem {d : ℕ} {U : Set (intLatticeGraph d).edgeSet}
    (η : U → Bool) {e : (intLatticeGraph d).edgeSet} (he : e ∈ U) :
    zeroExtend U η e = η ⟨e, he⟩ := by classical simp [zeroExtend, he]

private lemma zeroExtend_of_notMem {d : ℕ} {U : Set (intLatticeGraph d).edgeSet}
    (η : U → Bool) {e : (intLatticeGraph d).edgeSet} (he : e ∉ U) :
    zeroExtend U η e = false := by classical simp [zeroExtend, he]

private lemma zeroExtend_mono {d : ℕ} (U : Set (intLatticeGraph d).edgeSet) :
    Monotone (zeroExtend U) := fun _ _ hle e ↦ by
  by_cases he : e ∈ U
  · rw [zeroExtend_of_mem _ he, zeroExtend_of_mem _ he]; exact hle ⟨e, he⟩
  · rw [zeroExtend_of_notMem _ he, zeroExtend_of_notMem _ he]

private lemma measurable_zeroExtend {d : ℕ} (U : Set (intLatticeGraph d).edgeSet) :
    Measurable (zeroExtend U) := by
  refine Measurable.of_eval fun e ↦ ?_
  by_cases he : e ∈ U
  · have : (fun η : U → Bool ↦ zeroExtend U η e) = fun η ↦ η ⟨e, he⟩ := by
      ext η; exact zeroExtend_of_mem η he
    rw [this]; exact measurable_pi_apply _
  · have : (fun η : U → Bool ↦ zeroExtend U η e) = fun _ ↦ false := by
      ext η; exact zeroExtend_of_notMem η he
    rw [this]; exact measurable_const

private def ballCrossEvent (d n : ℕ) : Set ((intLatticeGraph d).edgeSet → Bool) :=
  {ω | ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
    ω ∈ (intLatticeGraph d).bondInduceConnEvent
      (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) 0 u}

private noncomputable def ballDisconnectedSet (d n : ℕ)
    (ω : (intLatticeGraph d).edgeSet → Bool) : Finset (Fin d → ℤ) := by
  classical
  exact (intL1Ball (0 : Fin d → ℤ) n).filter fun x ↦
    ¬ ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
      ω ∈ (intLatticeGraph d).bondInduceConnEvent
        (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) x u

private lemma mem_ballDisconnectedSet {d n : ℕ} {ω : (intLatticeGraph d).edgeSet → Bool}
    {x : Fin d → ℤ} :
    x ∈ ballDisconnectedSet d n ω ↔
      intL1Norm x ≤ n ∧ ¬ ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
        ω ∈ (intLatticeGraph d).bondInduceConnEvent
          (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) x u := by
  classical simp [ballDisconnectedSet, mem_intL1Ball, intL1Dist_zero_left]

private lemma ballDisconnectedSet_subset_ball (d n : ℕ)
    (ω : (intLatticeGraph d).edgeSet → Bool) :
    ballDisconnectedSet d n ω ⊆ intL1Ball (0 : Fin d → ℤ) n := by
  classical exact Finset.filter_subset _ _

private lemma norm_lt_of_mem_ballDisconnectedSet {d n : ℕ}
    {ω : (intLatticeGraph d).edgeSet → Bool} {x : Fin d → ℤ}
    (hx : x ∈ ballDisconnectedSet d n ω) : intL1Norm x < n := by
  obtain ⟨hle, hnot⟩ := mem_ballDisconnectedSet.mp hx
  refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨x, by simp [mem_intL1Sphere, heq], Walk.nil,
    fun z hz ↦ by
      rw [List.mem_singleton.mp hz, Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
      exact hle⟩

private lemma zero_mem_ballDisconnectedSet_iff {d n : ℕ}
    {ω : (intLatticeGraph d).edgeSet → Bool} :
    (0 : Fin d → ℤ) ∈ ballDisconnectedSet d n ω ↔ ω ∉ ballCrossEvent d n := by
  simp [mem_ballDisconnectedSet, ballCrossEvent]

private lemma measurableSet_ballCrossEvent (d n : ℕ) :
    MeasurableSet (ballCrossEvent d n) := by
  have heq : ballCrossEvent d n = ⋃ u : intL1Sphere (0 : Fin d → ℤ) n,
      (intLatticeGraph d).bondInduceConnEvent
        (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) 0 u.val := by ext ω; simp [ballCrossEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ (intLatticeGraph d).measurableSet_bondInduceConnEvent _ _ _

private lemma ballCrossEvent_of_walk_exit {d n : ℕ} {ω : (intLatticeGraph d).edgeSet → Bool}
    {u : Fin d → ℤ} (w : ((intLatticeGraph d).bondOpenGraph ω).Walk 0 u) (hn : n ≠ 0)
    (hu : u ∉ (intL1Ball (0 : Fin d → ℤ) (n - 1) : Set (Fin d → ℤ))) :
    ω ∈ ballCrossEvent d n := by
  have h0in : (0 : Fin d → ℤ) ∈ (intL1Ball (0 : Fin d → ℤ) (n - 1) : Set (Fin d → ℤ)) := by
    simp [mem_intL1Ball]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, p₁, _, hp₁, _⟩ := exists_first_exit_walk w h0in hu
  have hxn : intL1Norm x ≤ n - 1 := by simpa [mem_intL1Ball] using hx
  have hyn : n - 1 < intL1Norm y := by
    simp only [Set.mem_compl_iff, Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left] at hy; omega
  have hstep : intL1Norm y ≤ intL1Norm x + 1 := by
    have h1 := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hxy.1
    simp only [intL1Dist_zero_left, ← Int.natCast_natAbs] at h1; omega
  have hy_eq : intL1Norm y = n := by omega
  refine ⟨y, by simp [mem_intL1Sphere, hy_eq], p₁.append (Walk.cons hxy Walk.nil), fun z hz ↦ ?_⟩
  rw [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with hz1 | hz2
  · have := hp₁ z hz1
    simp only [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left] at this; omega
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz2
    subst hz2; exact hy_eq.le

private lemma ballCrossEvent_anti (d : ℕ) : Antitone (ballCrossEvent d) := by
  intro n m hnm ω ⟨u, huS, w, _⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, by simp, Walk.nil, fun z hz ↦ by
      rw [List.mem_singleton.mp hz, Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]; simp⟩
  · have hu_norm : intL1Norm u = m := by simpa [mem_intL1Sphere] using huS
    exact ballCrossEvent_of_walk_exit w hn0 (by
      simp only [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]; omega)

private lemma iInter_ballCrossEvent_eq_bondInfClusterEvent (d : ℕ) :
    (⋂ n : ℕ, ballCrossEvent d n) = (intLatticeGraph d).bondInfClusterEvent 0 := by
  ext ω
  simp only [Set.mem_iInter, mem_bondInfClusterEvent]
  constructor
  · intro hAll hfin
    let M : ℕ := hfin.toFinset.sup intL1Norm
    obtain ⟨u, huS, w, _⟩ := hAll (M + 1)
    have hle : intL1Norm u ≤ M := Finset.le_sup (f := intL1Norm)
      ((Set.Finite.mem_toFinset hfin).mpr ⟨w⟩)
    have heq : intL1Norm u = M + 1 := by simpa [mem_intL1Sphere] using huS
    omega
  · intro hinf n
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, by simp, Walk.nil, fun z hz ↦ by
        rw [List.mem_singleton.mp hz, Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]; simp⟩
    · have hnot_sub : ¬ (intLatticeGraph d).bondCluster ω 0 ⊆
          (intL1Ball (0 : Fin d → ℤ) (n - 1) : Set (Fin d → ℤ)) := fun hsub ↦
        hinf ((intL1Ball (0 : Fin d → ℤ) (n - 1)).finite_toSet.subset hsub)
      obtain ⟨u, ⟨w⟩, huNot⟩ := Set.not_subset.mp hnot_sub
      exact ballCrossEvent_of_walk_exit w hn0 huNot

private def internalEdges (d : ℕ) (S : Finset (Fin d → ℤ)) : Set (intLatticeGraph d).edgeSet :=
  {e | ∀ v ∈ e.val, v ∈ S}

private lemma walk_mem_induce_of_agree {d : ℕ} {S : Finset (Fin d → ℤ)}
    {ω₁ ω₂ : (intLatticeGraph d).edgeSet → Bool}
    (hagree : ∀ e ∈ internalEdges d S, ω₁ e = ω₂ e)
    {u v : Fin d → ℤ} (w : ((intLatticeGraph d).bondOpenGraph ω₁).Walk u v)
    (hwS : ∀ z ∈ w.support, z ∈ (S : Set (Fin d → ℤ))) :
    ω₂ ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) u v := by
  let wG := w.mapLe ((intLatticeGraph d).bondOpenGraph_le ω₁)
  refine ⟨wG.transfer ((intLatticeGraph d).bondOpenGraph ω₂) fun e he ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Walk.edges_mapLe_eq_edges] at he
    have hopen := w.edges_subset_edgeSet he
    rw [bondOpenGraph_edgeSet] at hopen ⊢
    rcases hopen with ⟨heG, htrue⟩
    have hint : ⟨e, heG⟩ ∈ internalEdges d S := fun z hz ↦
      Finset.mem_coe.mp (hwS z (w.mem_support_of_mem_edges he hz))
    exact ⟨heG, (hagree ⟨e, heG⟩ hint).symm.trans htrue⟩
  · rw [Walk.support_transfer] at hz; dsimp only [wG] at hz
    rw [Walk.mapLe, Walk.support_map] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz; exact hwS z' hz'

private lemma measurableSet_comap_internalEdges_bondInduceConnEvent (d : ℕ)
    (S : Finset (Fin d → ℤ)) (u v : Fin d → ℤ) :
    MeasurableSet[MeasurableSpace.comap (internalEdges d S).domRestrict MeasurableSpace.pi]
      ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) u v) := by
  have heq : (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) u v =
      (internalEdges d S).domRestrict ⁻¹'
        {η | zeroExtend (internalEdges d S) η ∈
          (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) u v} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hwS⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
        rw [zeroExtend_of_mem _ he]; rfl) w hwS,
      fun ⟨w, hwS⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
        rw [zeroExtend_of_mem _ he]; rfl) w hwS⟩
  rw [heq]
  exact ⟨_, (measurable_zeroExtend (internalEdges d S))
    ((intLatticeGraph d).measurableSet_bondInduceConnEvent _ _ _), rfl⟩

private lemma ballDisconnectedSet_eq_iff (d n : ℕ) (S : Finset (Fin d → ℤ))
    (ω : (intLatticeGraph d).edgeSet → Bool) :
    ballDisconnectedSet d n ω = S ↔
      (∀ x ∈ S, intL1Norm x < n) ∧
      (∀ x ∈ intL1Ball (0 : Fin d → ℤ) n \ S, ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
        ω ∈ (intLatticeGraph d).bondInduceConnEvent
          ((intL1Ball (0 : Fin d → ℤ) n \ S : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) x u) ∧
      (∀ e ∈ intLatticeOrientedBoundary d S,
        ∀ (hxy : (intLatticeGraph d).Adj e.1 e.2),
          ω ⟨s(e.1, e.2), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ = false) := by
  constructor
  · rintro rfl
    refine ⟨fun x hx ↦ norm_lt_of_mem_ballDisconnectedSet hx, fun x hx ↦ ?_, fun e he hxy ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxNot⟩
      have hxC : ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
          ω ∈ (intLatticeGraph d).bondInduceConnEvent
            (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) x u := by
        by_contra hnot
        exact hxNot (mem_ballDisconnectedSet.mpr ⟨by simpa [mem_intL1Ball] using hxB, hnot⟩)
      rcases hxC with ⟨u, huS, w, hwB⟩
      refine ⟨u, huS, w, fun z hz ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_sdiff]
      refine ⟨Finset.mem_coe.mp (hwB z hz), fun hzD ↦ ?_⟩
      obtain ⟨_, hnotz⟩ := mem_ballDisconnectedSet.mp hzD
      exact hnotz ⟨u, huS, w.dropUntil z hz, fun a ha ↦
        hwB a (w.support_dropUntil_subset_support hz ha)⟩
    · rcases mem_intLatticeOrientedBoundary.mp he with ⟨he1, he2, _⟩
      cases hval : ω ⟨s(e.1, e.2), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩
      · rfl
      · exfalso
        have he1_lt : intL1Norm e.1 < n := norm_lt_of_mem_ballDisconnectedSet he1
        have he2_le : intL1Norm e.2 ≤ n := by
          have hstep := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hxy
          simp only [intL1Dist_zero_left, ← Int.natCast_natAbs] at hstep; omega
        have he2_conn : ∃ u ∈ intL1Sphere (0 : Fin d → ℤ) n,
            ω ∈ (intLatticeGraph d).bondInduceConnEvent
              (intL1Ball (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) e.2 u := by
          by_contra hnot; exact he2 (mem_ballDisconnectedSet.mpr ⟨he2_le, hnot⟩)
        rcases he2_conn with ⟨u, huS, w, hwB⟩
        refine (mem_ballDisconnectedSet.mp he1).2 ⟨u, huS, Walk.cons ⟨hxy, hval⟩ w, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hz'
        · rw [Finset.mem_coe, mem_intL1Ball, intL1Dist_zero_left]; omega
        · exact hwB z hz'
  · rintro ⟨hSlt, hOutside, hBdryClosed⟩
    ext x; rw [mem_ballDisconnectedSet]
    constructor
    · rintro ⟨hxle, hnot⟩; by_contra hxNotS
      obtain ⟨u, huS, w, hw⟩ := hOutside x
        (Finset.mem_sdiff.mpr ⟨by simp [mem_intL1Ball, hxle], hxNotS⟩)
      exact hnot ⟨u, huS, w, fun z hz ↦
        Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hw z hz))).1⟩
    · intro hxS; refine ⟨(hSlt x hxS).le, ?_⟩
      rintro ⟨u, huS, w, _⟩
      have huNotS : u ∉ (S : Set (Fin d → ℤ)) := fun hu ↦ by
        have h1 := hSlt u (Finset.mem_coe.mp hu)
        have h2 : intL1Norm u = n := by simpa [mem_intL1Sphere] using huS
        omega
      obtain ⟨⟨a, haS⟩, ⟨b, hbS⟩, hab_open, _, _, _, _⟩ :=
        exists_first_exit_walk w (Finset.mem_coe.mpr hxS) huNotS
      have hbd : (a, b) ∈ intLatticeOrientedBoundary d S :=
        mem_intLatticeOrientedBoundary.mpr ⟨Finset.mem_coe.mp haS, by simpa using hbS, hab_open.1⟩
      have hclosed := hBdryClosed (a, b) hbd hab_open.1
      have hopen := hab_open.2
      simp [hclosed] at hopen

private lemma measurableSet_comap_compl_internalEdges_ballDisconnectedSet (d n : ℕ)
    (S : Finset (Fin d → ℤ)) :
    MeasurableSet[MeasurableSpace.comap (internalEdges d S)ᶜ.domRestrict MeasurableSpace.pi]
      {ω : (intLatticeGraph d).edgeSet → Bool | ballDisconnectedSet d n ω = S} := by
  let complE : Set (intLatticeGraph d).edgeSet := (internalEdges d S)ᶜ
  have hdisj_int : ∀ e ∈ internalEdges d (intL1Ball (0 : Fin d → ℤ) n \ S), e ∈ complE := by
    intro e he hint; rcases e with ⟨e_val, _⟩
    have h1 : ∀ v ∈ e_val, v ∈ intL1Ball (0 : Fin d → ℤ) n \ S := he
    have h2 : ∀ v ∈ e_val, v ∈ S := hint; revert h1 h2
    refine Sym2.ind (fun x y h1 h2 ↦ ?_) e_val
    exact (Finset.mem_sdiff.mp (h1 x (Sym2.mem_mk_left x y))).2 (h2 x (Sym2.mem_mk_left x y))
  have hbd_compl : ∀ (e : (Fin d → ℤ) × (Fin d → ℤ))
      (_ : e ∈ intLatticeOrientedBoundary d S) (hxy : (intLatticeGraph d).Adj e.1 e.2),
      ⟨s(e.1, e.2), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ ∈ complE := fun e he hxy hint ↦
    (mem_intLatticeOrientedBoundary.mp he).2.1 (hint e.2 (Sym2.mem_mk_right e.1 e.2))
  have hpre : {ω | ballDisconnectedSet d n ω = S} =
      complE.domRestrict ⁻¹' {η | ballDisconnectedSet d n (zeroExtend complE η) = S} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ballDisconnectedSet_eq_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · refine forall₂_congr fun x _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
        ⟨fun ⟨w, hw⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
            rw [zeroExtend_of_mem _ (hdisj_int e he)]; rfl) w hw,
          fun ⟨w, hw⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
            rw [zeroExtend_of_mem _ (hdisj_int e he)]; rfl) w hw⟩
    · refine forall₂_congr fun e he ↦ forall_congr' fun hxy ↦ ?_
      rw [zeroExtend_of_mem _ (hbd_compl e he hxy)]; rfl
  have hmeas_full : MeasurableSet {ω | ballDisconnectedSet d n ω = S} := by
    have heq : {ω | ballDisconnectedSet d n ω = S} =
        {ω | ∀ x ∈ S, intL1Norm x < n} ∩
        (⋂ x : (intL1Ball (0 : Fin d → ℤ) n \ S : Finset (Fin d → ℤ)),
          ⋃ u : intL1Sphere (0 : Fin d → ℤ) n,
            (intLatticeGraph d).bondInduceConnEvent
              ((intL1Ball (0 : Fin d → ℤ) n \ S : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
              x.val u.val) ∩
        (⋂ e : intLatticeOrientedBoundary d S,
          {ω : (intLatticeGraph d).edgeSet → Bool |
            ω ⟨s(e.val.1, e.val.2), (intLatticeGraph d).mem_edgeSet.mpr
              (mem_intLatticeOrientedBoundary.mp e.property).2.2⟩ = false}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, ballDisconnectedSet_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_iUnion, Subtype.forall, Subtype.exists, exists_prop]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun e he ↦
          h3 e he (mem_intLatticeOrientedBoundary.mp he).2.2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun e he _ ↦ h3 e he⟩⟩
    rw [heq]
    refine ((MeasurableSet.const _).inter (MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦
        (intLatticeGraph d).measurableSet_bondInduceConnEvent _ _ _)).inter
      (MeasurableSet.iInter fun e ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply _))
  rw [hpre]; exact ⟨_, (measurable_zeroExtend complE) hmeas_full, rfl⟩

private lemma indepSet_ballDisconnectedSet_bondInduceConnEvent (d n : ℕ) (p : unitInterval)
    (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    IndepSet {ω | ballDisconnectedSet d n ω = S}
      ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x)
      ((intLatticeGraph d).bondMeasure p) := by
  rw [bondMeasure_def, bernoulliHomMeasure_def]
  exact (indep_comap_domRestrict_bernoulliProdMeasure _
    (disjoint_compl_left : Disjoint (internalEdges d S)ᶜ (internalEdges d S)))
      |>.indepSet_of_measurableSet
        (measurableSet_comap_compl_internalEdges_ballDisconnectedSet d n S)
        (measurableSet_comap_internalEdges_bondInduceConnEvent d S 0 x)

private lemma mem_pivotalSet_ballCrossEvent_and_false_iff {d n : ℕ}
    {ω : (intLatticeGraph d).edgeSet → Bool} {e : (intLatticeGraph d).edgeSet}
    (heB : e ∈ intLatticeBallEdgeSet d n) :
    (ω ∈ pivotalSet (ballCrossEvent d n) e ∧ ω e = false) ↔
      (0 : Fin d → ℤ) ∈ ballDisconnectedSet d n ω ∧
      ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d (ballDisconnectedSet d n ω) ∧
        e.val = s(x, y) ∧
        ω ∈ (intLatticeGraph d).bondInduceConnEvent
          (ballDisconnectedSet d n ω : Set (Fin d → ℤ)) 0 x := by
  let S := ballDisconnectedSet d n ω
  have hS_eq : ballDisconnectedSet d n ω = S := rfl
  constructor
  · rintro ⟨⟨hopen, hclosed⟩, he_false⟩
    have hnotE : ω ∉ ballCrossEvent d n := by
      rwa [show setCoord ω e false = ω by rw [← he_false, setCoord_self]] at hclosed
    have h0S : (0 : Fin d → ℤ) ∈ S := zero_mem_ballDisconnectedSet_iff.mpr hnotE
    refine ⟨h0S, ?_⟩
    rcases hopen with ⟨u, huS, w₀, _⟩
    have huNotS : u ∉ (S : Set (Fin d → ℤ)) := fun hu ↦ by
      have h1 := norm_lt_of_mem_ballDisconnectedSet (Finset.mem_coe.mp hu)
      have h2 : intL1Norm u = n := by simpa [mem_intL1Sphere] using huS
      omega
    obtain ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hxy_open, p₁, _, hp₁S, _⟩ :=
      exists_first_exit_walk w₀ (Finset.mem_coe.mpr h0S) huNotS
    have hxy : (intLatticeGraph d).Adj x y := hxy_open.1
    have hbd : (x, y) ∈ intLatticeOrientedBoundary d S :=
      mem_intLatticeOrientedBoundary.mpr ⟨Finset.mem_coe.mp hxS, by simpa using hyS, hxy⟩
    have hbd_closed := ((ballDisconnectedSet_eq_iff d n S ω).mp hS_eq).2.2 (x, y) hbd hxy
    have he_eq : e = ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ := by
      by_contra hne; have hval := hxy_open.2
      rw [setCoord_of_ne ω true (Ne.symm hne)] at hval; simp [hbd_closed] at hval
    refine ⟨x, y, hbd, congrArg Subtype.val he_eq, walk_mem_induce_of_agree
      (ω₁ := setCoord ω e true) (ω₂ := ω) (fun e' he' ↦ ?_) p₁ hp₁S⟩
    refine setCoord_of_ne ω true fun heq ↦ ?_
    rw [heq, he_eq] at he'
    exact hyS (Finset.mem_coe.mpr (he' y (Sym2.mem_mk_right x y)))
  · rintro ⟨h0S, x, y, hbd, he_val, hconn⟩
    have hbd_mem := mem_intLatticeOrientedBoundary.mp hbd
    have hxy : (intLatticeGraph d).Adj x y := hbd_mem.2.2
    have he_eq : e = ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr hxy⟩ := Subtype.ext he_val
    have he_false : ω e = false := by
      rw [he_eq]; exact ((ballDisconnectedSet_eq_iff d n S ω).mp hS_eq).2.2 (x, y) hbd hxy
    refine ⟨⟨?_, by rw [← he_false, setCoord_self]; exact zero_mem_ballDisconnectedSet_iff.mp h0S⟩,
      he_false⟩
    have hy_in_B : y ∈ intL1Ball (0 : Fin d → ℤ) n := by
      rw [mem_intL1Ball, intL1Dist_zero_left]; exact heB y (he_val ▸ Sym2.mem_mk_right x y)
    obtain ⟨u, huS, w₂, hw₂⟩ := ((ballDisconnectedSet_eq_iff d n S ω).mp hS_eq).2.1 y
      (Finset.mem_sdiff.mpr ⟨hy_in_B, hbd_mem.2.1⟩)
    rcases hconn with ⟨w₁, hw₁S⟩
    have hle : ω ≤ setCoord ω e true := le_setCoord_true ω e
    have hadj_xy : ((intLatticeGraph d).bondOpenGraph (setCoord ω e true)).Adj x y :=
      ⟨hxy, by rw [← he_eq, setCoord_same]⟩
    let w₁' := w₁.mapLe ((intLatticeGraph d).bondOpenGraph_mono hle)
    let w₂' := w₂.mapLe ((intLatticeGraph d).bondOpenGraph_mono hle)
    refine ⟨u, huS, w₁'.append (Walk.cons hadj_xy w₂'), fun z hz ↦ ?_⟩
    rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · dsimp only [w₁'] at hz1; rw [Walk.mapLe, Walk.support_map] at hz1
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz1
      exact Finset.mem_coe.mpr
        (ballDisconnectedSet_subset_ball d n ω (Finset.mem_coe.mp (hw₁S z' hz')))
    · simp only [Walk.support_cons, List.tail_cons] at hz2
      dsimp only [w₂'] at hz2; rw [Walk.mapLe, Walk.support_map] at hz2
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz2
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hw₂ z' hz'))).1

private lemma ballCrossEvent_eq_preimage_zeroExtend (d n : ℕ) :
    ballCrossEvent d n = (intLatticeBallEdgeSet d n).domRestrict ⁻¹'
      {η | zeroExtend (intLatticeBallEdgeSet d n) η ∈ ballCrossEvent d n} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ballCrossEvent]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun ⟨w, hwB⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
        rw [zeroExtend_of_mem _ (fun v hv ↦ by simpa [mem_intL1Ball] using he v hv)]; rfl) w hwB,
      fun ⟨w, hwB⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ by
        rw [zeroExtend_of_mem _ (fun v hv ↦ by simpa [mem_intL1Ball] using he v hv)]; rfl) w hwB⟩

private lemma one_sub_le_one_sub_mul_sum_pivotal (d n : ℕ) (q : unitInterval)
    (hphi : ∀ S : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∈ S → 1 ≤ dctPhi d q S) :
    let F := intLatticeBallEdgeSet d n
    have _ : Finite F := finite_intLatticeBallEdgeSet d n
    let _ : Fintype F := Fintype.ofFinite F
    let E_F : Set (F → Bool) := {η | zeroExtend F η ∈ ballCrossEvent d n}
    1 - (bernoulliHomMeasure F q).real E_F ≤
      (1 - (q : ℝ)) * ∑ e : F, (bernoulliHomMeasure F q).real (pivotalSet E_F e) := by
  classical
  intro F hfinF _ E_F
  have hres_meas :
      Measurable (F.domRestrict : ((intLatticeGraph d).edgeSet → Bool) → (F → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.val
  have hmap_F :
      ((intLatticeGraph d).bondMeasure q).map F.domRestrict = bernoulliHomMeasure F q := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure]
  have hE_pre : ballCrossEvent d n = F.domRestrict ⁻¹' E_F :=
    ballCrossEvent_eq_preimage_zeroExtend d n
  have hPiv_pre : ∀ e : F, pivotalSet (ballCrossEvent d n) e.val =
      F.domRestrict ⁻¹' (pivotalSet E_F e) := fun e ↦ by
    ext ω; simp only [Set.mem_preimage, mem_pivotalSet, hE_pre]
    have hcomm : ∀ b : Bool, F.domRestrict (setCoord ω e.val b) =
        setCoord (F.domRestrict ω) e b := by
      intro b; ext e'; by_cases hee : e' = e
      · subst hee; simp
      · simp [Set.domRestrict_apply, setCoord_of_ne _ _ hee,
          setCoord_of_ne _ _ (fun h ↦ hee (Subtype.ext h))]
    simp [hcomm]
  have hE_prob : (bernoulliHomMeasure F q).real E_F =
      ((intLatticeGraph d).bondMeasure q).real (ballCrossEvent d n) := by
    rw [hE_pre, ← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
  have hPiv_prob : ∀ e : F, (1 - (q : ℝ)) * (bernoulliHomMeasure F q).real (pivotalSet E_F e) =
      ((intLatticeGraph d).bondMeasure q).real
        (pivotalSet (ballCrossEvent d n) e.val ∩ {ω | ω e.val = false}) := fun e ↦ by
    have hpiv_eq : (bernoulliHomMeasure F q).real (pivotalSet E_F e) =
        ((intLatticeGraph d).bondMeasure q).real (pivotalSet (ballCrossEvent d n) e.val) := by
      rw [hPiv_pre e, ← hmap_F,
        map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
    have hm_compl :
        MeasurableSet[MeasurableSpace.comap ({e.val} : Set (intLatticeGraph d).edgeSet).domRestrict
          MeasurableSpace.pi] {ω : (intLatticeGraph d).edgeSet → Bool | ω e.val = false} :=
      ⟨(fun η : ({e.val} : Set (intLatticeGraph d).edgeSet) → Bool ↦ η ⟨e.val, rfl⟩) ⁻¹' {false},
        (measurableSet_singleton false).preimage (measurable_pi_apply _), rfl⟩
    have hind : IndepSet (pivotalSet (ballCrossEvent d n) e.val) {ω | ω e.val = false}
        ((intLatticeGraph d).bondMeasure q) := by
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ ↦ q)
        (disjoint_compl_left : Disjoint ({e.val}ᶜ : Set (intLatticeGraph d).edgeSet) {e.val}))
        |>.indepSet_of_measurableSet
          (measurableSet_comap_compl_pivotalSet (measurableSet_ballCrossEvent d n) e.val) hm_compl
    rw [hpiv_eq, measureReal_def (s := _ ∩ _), hind.measure_inter_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, bondMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_false, mul_comm]
  rw [hE_prob, Finset.mul_sum]; simp_rw [hPiv_prob]
  let candidates : Finset (Finset (Fin d → ℤ)) :=
    (intL1Ball (0 : Fin d → ℤ) n).powerset.filter fun S ↦ (0 : Fin d → ℤ) ∈ S
  have hpart_compl : (ballCrossEvent d n)ᶜ =
      ⋃ S ∈ candidates, {ω | ballDisconnectedSet d n ω = S} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, candidates,
      Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hnot ↦ ⟨ballDisconnectedSet d n ω,
        ⟨ballDisconnectedSet_subset_ball d n ω, zero_mem_ballDisconnectedSet_iff.mpr hnot⟩, rfl⟩,
      fun ⟨_, ⟨_, h0S⟩, hEq⟩ ↦ zero_mem_ballDisconnectedSet_iff.mp (hEq.symm ▸ h0S)⟩
  have hdisj_S : Set.PairwiseDisjoint (candidates : Set (Finset (Fin d → ℤ)))
      (fun S ↦ {ω : (intLatticeGraph d).edgeSet → Bool | ballDisconnectedSet d n ω = S}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_S : ∀ S : Finset (Fin d → ℤ),
      MeasurableSet {ω : (intLatticeGraph d).edgeSet → Bool | ballDisconnectedSet d n ω = S} :=
    fun S ↦ (Measurable.of_eval fun e : ((internalEdges d S)ᶜ : Set (intLatticeGraph d).edgeSet) ↦
      measurable_pi_apply e.val).comap_le _
        (measurableSet_comap_compl_internalEdges_ballDisconnectedSet d n S)
  have h1_sub : 1 - ((intLatticeGraph d).bondMeasure q).real (ballCrossEvent d n) =
      ∑ S ∈ candidates,
        ((intLatticeGraph d).bondMeasure q).real {ω | ballDisconnectedSet d n ω = S} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_ballCrossEvent d n), hpart_compl,
      measureReal_biUnion_finset hdisj_S (fun S _ ↦ hmeas_S S)]
  have hterm_eq : ∀ e : F,
      ((intLatticeGraph d).bondMeasure q).real
        (pivotalSet (ballCrossEvent d n) e.val ∩ {ω | ω e.val = false}) =
      ∑ S ∈ candidates,
        ((intLatticeGraph d).bondMeasure q).real
          ({ω | ballDisconnectedSet d n ω = S} ∩
            {ω | ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ e.val.val = s(x, y) ∧
              ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x}) := by
    intro e
    have hsplit : pivotalSet (ballCrossEvent d n) e.val ∩ {ω | ω e.val = false} =
        ⋃ S ∈ candidates,
          ({ω | ballDisconnectedSet d n ω = S} ∩
            {ω | ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ e.val.val = s(x, y) ∧
              ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, candidates,
        Finset.mem_filter, Finset.mem_powerset]
      rw [mem_pivotalSet_ballCrossEvent_and_false_iff e.property]
      exact ⟨fun ⟨h0S, x, y, hbd, heq, hconn⟩ ↦ ⟨ballDisconnectedSet d n ω,
          ⟨ballDisconnectedSet_subset_ball d n ω, h0S⟩, rfl, x, y, hbd, heq, hconn⟩,
        fun ⟨_, ⟨_, h0S⟩, rfl, x, y, hbd, heq, hconn⟩ ↦ ⟨h0S, x, y, hbd, heq, hconn⟩⟩
    rw [hsplit]
    refine measureReal_biUnion_finset
      (fun _ h₁ _ h₂ hne ↦ (hdisj_S h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      fun S _ ↦ (hmeas_S S).inter ?_
    have hu : {ω : (intLatticeGraph d).edgeSet → Bool |
        ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ e.val.val = s(x, y) ∧
          ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x} =
        ⋃ p : intLatticeOrientedBoundary d S, ⋃ (_ : e.val.val = s(p.val.1, p.val.2)),
          (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 p.val.1 := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Prod.exists]
      exact ⟨fun ⟨x, y, hbd, heq, hconn⟩ ↦ ⟨x, y, hbd, heq, hconn⟩,
        fun ⟨x, y, hbd, heq, hconn⟩ ↦ ⟨x, y, hbd, heq, hconn⟩⟩
    rw [hu]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (intLatticeGraph d).measurableSet_bondInduceConnEvent _ _ _
  simp_rw [hterm_eq]; rw [Finset.sum_comm, h1_sub]
  refine Finset.sum_le_sum fun S hScand ↦ ?_
  have h0S : (0 : Fin d → ℤ) ∈ S := (Finset.mem_filter.mp hScand).2
  by_cases hS_lt : ∀ x ∈ S, intL1Norm x < n
  · have hbd_in_F : ∀ (p : (Fin d → ℤ) × (Fin d → ℤ))
        (hp : p ∈ intLatticeOrientedBoundary d S),
        ⟨s(p.1, p.2), (intLatticeGraph d).mem_edgeSet.mpr
          (mem_intLatticeOrientedBoundary.mp hp).2.2⟩ ∈ F := fun p hp ↦ by
      rcases mem_intLatticeOrientedBoundary.mp hp with ⟨hp1, _, hadj⟩
      intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (hS_lt p.1 hp1).le
      · have hstep := abs_intL1Dist_sub_eq_one_of_adj (0 : Fin d → ℤ) hadj
        simp only [intL1Dist_zero_left, ← Int.natCast_natAbs] at hstep
        have := hS_lt p.1 hp1; omega
    let edgeOf : intLatticeOrientedBoundary d S → F := fun p ↦
      ⟨⟨s(p.val.1, p.val.2), (intLatticeGraph d).mem_edgeSet.mpr
        (mem_intLatticeOrientedBoundary.mp p.property).2.2⟩, hbd_in_F p.val p.property⟩
    have hedgeOf_inj : Function.Injective edgeOf := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
      have hsym : s(x₁, y₁) = s(x₂, y₂) := congrArg (fun z : F ↦ z.val.val) heq
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim ((mem_intLatticeOrientedBoundary.mp h₁).2.1
          (mem_intLatticeOrientedBoundary.mp h₂).1)
    let term : F → ℝ := fun e ↦ ((intLatticeGraph d).bondMeasure q).real
      ({ω | ballDisconnectedSet d n ω = S} ∩
        {ω | ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ e.val.val = s(x, y) ∧
          ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x})
    have hsum_bd : ∑ e : F, term e =
        ∑ p ∈ intLatticeOrientedBoundary d S,
          ((intLatticeGraph d).bondMeasure q).real {ω | ballDisconnectedSet d n ω = S} *
            ((intLatticeGraph d).bondMeasure q).real
              ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 p.1) := by
      have hsub_sum : ∑ p ∈ (Finset.univ : Finset (intLatticeOrientedBoundary d S)),
          term (edgeOf p) = ∑ e : F, term e := by
        rw [← Finset.sum_image (f := term) (g := edgeOf) (fun _ _ _ _ h ↦ hedgeOf_inj h)]
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ heNot ↦ ?_
        have hempty_e : {ω : (intLatticeGraph d).edgeSet → Bool |
            ∃ x y : Fin d → ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ e.val.val = s(x, y) ∧
              ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hbd, heq, _⟩ ↦ heNot <|
            Finset.mem_image.mpr
              ⟨⟨(x, y), hbd⟩, Finset.mem_univ _, Subtype.ext (Subtype.ext heq.symm)⟩
        simp only [term, hempty_e, Set.inter_empty, measureReal_empty]
      rw [← hsub_sum, ← Finset.sum_attach (intLatticeOrientedBoundary d S),
        show (Finset.univ : Finset (intLatticeOrientedBoundary d S)) =
          (intLatticeOrientedBoundary d S).attach by ext x; simp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hset_eq : {ω : (intLatticeGraph d).edgeSet → Bool |
          ∃ x y : Fin d →
              ℤ, (x, y) ∈ intLatticeOrientedBoundary d S ∧ (edgeOf p).val.val = s(x, y) ∧
            ω ∈ (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 x} =
          (intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 p.val.1 := by
        ext ω; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨x, y, hxy_bd, heq, hconn⟩ ↦ ?_, fun hconn ↦ ⟨p.val.1, p.val.2, p.property,
            rfl, hconn⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hconn
        · exact False.elim ((mem_intLatticeOrientedBoundary.mp p.property).2.1
            (mem_intLatticeOrientedBoundary.mp hxy_bd).1)
      simp only [term, hset_eq]
      rw [measureReal_def,
        (indepSet_ballDisconnectedSet_bondInduceConnEvent d n q S p.val.1).measure_inter_eq_mul,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    change _ ≤ ∑ e : F, term e
    rw [hsum_bd, ← Finset.mul_sum]
    have hphi_S := hphi S h0S; rw [dctPhi_def] at hphi_S
    have hsum_ge : 1 ≤ ∑ p ∈ intLatticeOrientedBoundary d S,
        ((intLatticeGraph d).bondMeasure q).real
          ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 p.1) := by
      have hq1 : (q : ℝ) ≤ 1 := q.property.2
      nlinarith [Finset.sum_nonneg (s := intLatticeOrientedBoundary d S)
        (f := fun p ↦ ((intLatticeGraph d).bondMeasure q).real
          ((intLatticeGraph d).bondInduceConnEvent (S : Set (Fin d → ℤ)) 0 p.1))
        (fun _ _ ↦ measureReal_nonneg)]
    have hnn : 0 ≤ ((intLatticeGraph d).bondMeasure q).real {ω | ballDisconnectedSet d n ω = S} :=
      measureReal_nonneg
    nlinarith
  · have hempty : {ω : (intLatticeGraph d).edgeSet → Bool | ballDisconnectedSet d n ω = S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hEq ↦ hS_lt fun x hx ↦
        norm_lt_of_mem_ballDisconnectedSet (hEq.symm ▸ hx)
    rw [hempty, measureReal_empty]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

private lemma sub_div_one_sub_le_ballCrossEvent {d : ℕ} {p₀ p : unitInterval}
    (hp : (p : ℝ) < 1) (hle : p₀ ≤ p)
    (hphi : ∀ S : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∈ S → 1 ≤ dctPhi d p₀ S) (n : ℕ) :
    ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) ≤
      ((intLatticeGraph d).bondMeasure p).real (ballCrossEvent d n) := by
  classical
  let F : Set (intLatticeGraph d).edgeSet := intLatticeBallEdgeSet d n
  have _ : Finite F := finite_intLatticeBallEdgeSet d n
  let _ : Fintype F := Fintype.ofFinite F
  let E_F : Set (F → Bool) := {η | zeroExtend F η ∈ ballCrossEvent d n}
  have hE_up : IsUpperSet E_F := fun _ _ hle_η ⟨u, huS, w, hwB⟩ ↦
    ⟨u, huS, (intLatticeGraph d).isUpperSet_bondInduceConnEvent _ 0 u
      (zeroExtend_mono F hle_η) ⟨w, hwB⟩⟩
  have hres_meas :
      Measurable (F.domRestrict : ((intLatticeGraph d).edgeSet → Bool) → (F → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.val
  have hprob_eq : ∀ q : unitInterval,
      ((intLatticeGraph d).bondMeasure q).real (ballCrossEvent d n) =
        multilinearExt E_F (fun _ ↦ (q : ℝ)) := fun q ↦ by
    rw [multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
    have hmap_F :
        ((intLatticeGraph d).bondMeasure q).map F.domRestrict = bernoulliHomMeasure F q := by
      rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
        map_domRestrict_bernoulliProdMeasure]
    rw [ballCrossEvent_eq_preimage_zeroExtend d n, ← hmap_F,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
  let θ : ℝ → ℝ := fun s ↦ multilinearExt E_F (fun _ ↦ s)
  let g : ℝ → ℝ := fun s ↦ (1 - θ s) / (1 - s)
  have hθ_cont : Continuous θ :=
    (ContDiff.comp (contDiff_multilinearExt E_F)
      (contDiff_pi.mpr fun _ ↦ contDiff_id)).continuous
  have hIcc_lt1 : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ), s < 1 := fun _ hs ↦ lt_of_le_of_lt hs.2 hp
  have hIcc_ne1 : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ), 1 - s ≠ 0 :=
    fun s hs ↦ sub_ne_zero.mpr (hIcc_lt1 s hs).ne'
  have hg_cont : ContinuousOn g (Set.Icc (p₀ : ℝ) (p : ℝ)) :=
    (continuousOn_const.sub hθ_cont.continuousOn).div
      (continuousOn_const.sub continuousOn_id) hIcc_ne1
  have hg_deriv : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ),
      ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    let qs : unitInterval := ⟨s, p₀.property.1.trans hs.1, (hIcc_lt1 s hs).le⟩
    have hθ_hd : HasDerivAt θ
        (∑ e : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F e)) s :=
      hasDerivAt_multilinearExt_const_of_isUpperSet hE_up qs
    have hnum_hd : HasDerivAt (fun t : ℝ ↦ 1 - θ t)
        (0 - ∑ e : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F e)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub hθ_hd
    have hden_hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have hne : 1 - s ≠ 0 := hIcc_ne1 s hs
    refine ⟨_, hnum_hd.div hden_hd hne, ?_⟩
    have hphi_qs : ∀ S : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∈ S → 1 ≤ dctPhi d qs S := fun S h0S ↦
      (hphi S h0S).trans (dctPhi_mono d S hs.1)
    have hineq := one_sub_le_one_sub_mul_sum_pivotal d n qs hphi_qs
    have hθ_qs : θ s = (bernoulliHomMeasure F qs).real E_F :=
      multilinearExt_const_coe_eq_bernoulliHomMeasure_real qs E_F
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg (1 - s))
    rw [hθ_qs]; dsimp only [qs] at hineq; linarith
  have hg_anti : AntitoneOn g (Set.Icc (p₀ : ℝ) (p : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (p₀ : ℝ) (p : ℝ)) hg_cont
      (fun s hs ↦
        (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨g', hg', hle0⟩ := hg_deriv s (interior_subset hs)
        rwa [hg'.deriv])
  have hgp_le : g (p : ℝ) ≤ g (p₀ : ℝ) := hg_anti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p₀_pos : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr (lt_of_le_of_lt hle hp)
  have hθp₀_nn : 0 ≤ θ (p₀ : ℝ) := by
    change 0 ≤ multilinearExt E_F (fun _ ↦ (p₀ : ℝ))
    rw [← hprob_eq p₀]; exact measureReal_nonneg
  have hstep : (1 - θ (p : ℝ)) / (1 - (p : ℝ)) ≤ 1 / (1 - (p₀ : ℝ)) :=
    hgp_le.trans (div_le_div_of_nonneg_right (by linarith) h1p₀_pos.le)
  have hstep' : 1 - θ (p : ℝ) ≤ (1 - (p : ℝ)) / (1 - (p₀ : ℝ)) := by
    rw [div_le_iff₀ h1p_pos] at hstep
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hstep
  rw [hprob_eq p]
  have hident : ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) = 1 - (1 - (p : ℝ)) / (1 - (p₀ : ℝ)) := by
    field_simp [h1p₀_pos.ne']; ring
  change _ ≤ θ (p : ℝ); linarith

/-- **Duminil-Copin–Tassion Supercritical Mean-Field Lower Bound**: for $d \ge 1$ and
$p_0 \le p \in [0, 1]$ with $p_0 < 1$, if $\varphi_{p_0}(S) \ge 1$ for every finite
$S \subseteq \mathbb{Z}^d$ containing $0$, then
$\frac{p - p_0}{1 - p_0} \le \theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0)$. -/
theorem sub_div_one_sub_le_bondTheta_intLatticeGraph {d : ℕ} (hd : 1 ≤ d)
    {p₀ p : unitInterval} (hp₀ : (p₀ : ℝ) < 1) (hle : p₀ ≤ p)
    (hphi : ∀ S : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∈ S → 1 ≤ dctPhi d p₀ S) :
    ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) ≤ (intLatticeGraph d).bondTheta p 0 := by
  by_cases hp1 : (p : ℝ) = 1
  · have hp_eq : p = 1 := Subtype.ext hp1
    subst hp_eq
    have _ : Infinite (Fin d → ℤ) :=
      Infinite.of_injective (fun m : ℤ ↦ intAxisPoint d ⟨0, hd⟩ m) fun _ _ h ↦ by
        simpa using congr_fun h ⟨0, hd⟩
    rw [(intLatticeGraph d).bondTheta_one_of_infinite
      (Set.infinite_univ.mono fun y _ ↦ (connected_intLatticeGraph d) 0 y)]
    simp [div_self (sub_ne_zero.mpr hp₀.ne')]
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 hp1
    have htend_enn : Filter.Tendsto
        (fun n : ℕ ↦ (intLatticeGraph d).bondMeasure p (ballCrossEvent d n)) Filter.atTop
        (nhds ((intLatticeGraph d).bondMeasure p (⋂ n : ℕ, ballCrossEvent d n))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_ballCrossEvent d n).nullMeasurableSet)
        (ballCrossEvent_anti d) ⟨0, measure_ne_top _ _⟩
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ ((intLatticeGraph d).bondMeasure p).real (ballCrossEvent d n)) Filter.atTop
        (nhds (((intLatticeGraph d).bondMeasure p).real (⋂ n : ℕ, ballCrossEvent d n))) := by
      simp only [measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
    rw [bondTheta_def, ← iInter_ballCrossEvent_eq_bondInfClusterEvent d]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      sub_div_one_sub_le_ballCrossEvent hp_lt hle hphi n)

end SupercriticalMeanFieldBound

end SimpleGraph
