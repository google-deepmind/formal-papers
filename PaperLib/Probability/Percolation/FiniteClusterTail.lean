module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Percolation.UniqueCluster

import PaperLib.Probability.Percolation.KestenSupercritical
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarCrossing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Finite-Cluster Volume Tails and Single-Edge Cluster Sensitivity on $\mathbb{Z}^d$

This module develops deterministic single-edge cluster sensitivity and $2$-edge-connectivity on
$\mathbb{Z}^d$, measurability of finite open-cluster cardinalities, the canonical supercritical
finite-cluster volume tail megatheorem of Kesten–Zhang, Grimmett–Marstrand, Grimmett, and Cerf on
`SimpleGraph.intLatticeGraph d` ($d \ge 2$), its edge-closed sub-Weibull and $L^q$-moment
consequences, and standard Lean axioms boundary and hypothesis-sharpness counterexamples:

1. **Deterministic single-edge sensitivity, $2$-edge-connectivity, and measurability**:
   closing a single edge of the all-open configuration on $\mathbb{Z}^d$ ($d \ge 2$) preserves
   graph connectivity; changing a single bond $e = \{u, v\}$ modifies
   `SimpleGraph.uniqueInfBondCluster` only inside the finite
   $\omega^{e \leftarrow \mathrm{false}}$-clusters of $u$ and $v$; every finite open cluster on
   $\mathbb{Z}^d$ reaching $z$ from $u$ has cardinality at least $\|z - u\|_\infty + 1$; and
   `PaperLib.SimpleGraph.finiteBondClusterCard` is measurable.
2. **Canonical supercritical finite-cluster tail megatheorem**:
   `PaperLib.SimpleGraph.kesten_zhang_finite_bondCluster_tail` states the surface-order
   stretched-exponential tail
   $\mathbb{P}_p(|C(x)| < \infty,\, |C(x)| \ge n) \le C \exp(-c n^{(d - 1) / d})$
   for all $d \ge 2$ and $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d)$.
3. **Edge-closed sub-Weibull tails and polynomial $L^q$-moment growth**:
   uniform tail, `ProbabilityTheory.HasSubWeibullTail`, and explicit $L^q$-moment bounds for
   `finiteBondClusterCard d x (setCoord ω e false)` across all edges $e$ and vertices $x$.
4. **Boundary evaluations and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   an interior supercritical non-vacuity witness at $d = 2, p = 3 / 4$, vanishing of the
   finite-cluster tail at $p = 1$, failure of stretched-exponential decay when the finiteness
   condition $|C(0)| < \infty$ is omitted in the supercritical phase, and failure of
   stretched-exponential one-arm decay at the planar critical point $d = 2, p = 1 / 2$.

## Main definitions

- `PaperLib.SimpleGraph.finiteBondClusterCard`: real-valued truncated finite-cluster cardinality
  observable $|C_\omega(x)| \cdot \mathbf{1}_{|C_\omega(x)| < \infty}$ on `intLatticeGraph d`.

## Main results

- `PaperLib.SimpleGraph.bondOpenGraph_allTrue_setCoord_false_connected`: $2$-edge-connectivity of
  `intLatticeGraph d` for $d \ge 2$.
- `PaperLib.SimpleGraph.uniqueInfBondCluster_setCoord_false_subset_true`,
  `PaperLib.SimpleGraph.uniqueInfBondCluster_setCoord_symmDiff`,
  `PaperLib.SimpleGraph.uniqueInfBondCluster_setCoord_diff_subset`,
  `PaperLib.SimpleGraph.finite_uniqueInfBondCluster_setCoord_diff`,
  `PaperLib.SimpleGraph.ncard_uniqueInfBondCluster_setCoord_diff_le`,
  `PaperLib.SimpleGraph.ncard_uniqueInfBondCluster_setCoord_symmDiff_le`,
  `PaperLib.SimpleGraph.cast_ncard_uniqueInfBondCluster_setCoord_symmDiff_le`: deterministic
  single-edge sensitivity bounds for `uniqueInfBondCluster`.
- `PaperLib.SimpleGraph.intLInfDist_add_one_le_ncard_bondCluster_of_reachable`:
  $\ell_\infty$-diameter lower bound on finite open bond clusters in $\mathbb{Z}^d$.
- `PaperLib.SimpleGraph.finiteBondClusterCard_true`,
  `PaperLib.SimpleGraph.one_le_finiteBondClusterCard_of_finite`,
  `PaperLib.SimpleGraph.measurableSet_encard_bondCluster_ge`,
  `PaperLib.SimpleGraph.measurableSet_finite_and_le_ncard_bondCluster`,
  `PaperLib.SimpleGraph.measurable_finiteBondClusterCard`: boundary values and measurability of
  cluster-size events and `finiteBondClusterCard`.
- `PaperLib.SimpleGraph.kesten_zhang_finite_bondCluster_tail`: canonical supercritical
  finite-cluster stretched-exponential tail `megatheorem`.
- `PaperLib.SimpleGraph.hasSubWeibullTail_finiteBondClusterCard`,
  `PaperLib.SimpleGraph.integral_rpow_finiteBondClusterCard_le`,
  `PaperLib.SimpleGraph.rpow_integral_rpow_finiteBondClusterCard_le`,
  `PaperLib.SimpleGraph.kesten_zhang_finite_bondCluster_setCoord_false_tail`,
  `PaperLib.SimpleGraph.hasSubWeibullTail_finiteBondClusterCard_setCoord_false`,
  `PaperLib.SimpleGraph.integral_rpow_finiteBondClusterCard_setCoord_false_le`,
  `PaperLib.SimpleGraph.rpow_integral_rpow_finiteBondClusterCard_setCoord_false_le`:
  `@[megatheorem_corollary]` uniform sub-Weibull and $L^q$-moment bounds (unperturbed and under
  single-edge closure).
- `PaperLib.SimpleGraph.bondMeasure_one_finite_bondCluster_eq_zero`,
  `PaperLib.SimpleGraph.not_supercritical_bondCluster_tail_without_finite`,
  `PaperLib.SimpleGraph.exists_supercritical_not_bondCluster_tail_without_finite`,
  `PaperLib.SimpleGraph.not_critical_planar_reachOutside_stretched_exp`: standard Lean axioms
  positive boundary case and hypothesis-sharpness counterexamples.

## Implementation notes

The 1-to-1 mathematical outline companion lives.

## References

* H. Kesten and Y. Zhang, *The probability of a large finite cluster in supercritical Bernoulli
  percolation*, Ann. Probab. **18** (1990), no. 2, 537–555 (DOI: 10.1214/aop/1176990844),
  Theorem 1.
* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A **430** (1990), no. 1879, 439–457, Theorem A.
* G. R. Grimmett, *Percolation*, 2nd ed., Grundlehren der mathematischen Wissenschaften **321**,
  Springer, 1999, Theorem 8.65.
* R. Cerf, *Large Deviations for Three Dimensional Supercritical Percolation*, Lecture Notes in
  Math. **1743**, Springer, 2000.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory symmDiff

/-! ### 1. Deterministic Single-Edge Sensitivity, $2$-Edge-Connectivity, and Measurability -/

section DeterministicSensitivityAndMeasurability

private lemma infinite_intLattice_univ {d : ℕ} (hd : 1 ≤ d) :
    (Set.univ : Set (Fin d → ℤ)).Infinite :=
  Set.infinite_univ_iff.mpr <| Infinite.of_injective
    (fun n : ℕ ↦ intAxisPoint d ⟨0, by omega⟩ (n : ℤ)) fun m n h ↦ by
      exact_mod_cast (by simpa only [intAxisPoint_apply_self] using congrFun h ⟨0, by omega⟩ :
        (m : ℤ) = (n : ℤ))

private lemma reachable_allTrue_setCoord_false_axisStep {d : ℕ} (hd : 2 ≤ d)
    (e : (intLatticeGraph d).edgeSet) (u : Fin d → ℤ) (i : Fin d) :
    ((intLatticeGraph d).bondOpenGraph (setCoord (fun _ ↦ true) e false)).Reachable
      u (u + intAxisPoint d i 1) := by
  let H := (intLatticeGraph d).bondOpenGraph (setCoord (fun _ ↦ true) e false)
  let v := u + intAxisPoint d i 1
  have hadj_uv : (intLatticeGraph d).Adj u v :=
    mem_intLatticeNeighbors.mp
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  by_cases he : (⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr hadj_uv⟩ :
      (intLatticeGraph d).edgeSet) = e
  · let j : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := fun h ↦ by
      have hval := congrArg Fin.val h
      by_cases hi0 : i.val = 0
      · simp [j, hi0] at hval
      · simp [j, hi0] at hval; omega
    let u₁ := u + intAxisPoint d j 1
    let u₂ := u + intAxisPoint d i 1 + intAxisPoint d j 1
    have hnot_mem : ∀ w : Fin d → ℤ, w j = u j + 1 → w ∉ e.val := fun w hw hwe ↦ by
      have hwe' : w ∈ s(u, v) := by
        have hsub := congrArg Subtype.val he; rwa [← hsub] at hwe
      rcases Sym2.mem_iff.mp hwe' with rfl | rfl
      · omega
      · have hvj : v j = u j := by simp [v, hji]
        omega
    have hu₁j : u₁ j = u j + 1 := by simp [u₁]
    have hu₂j : u₂ j = u j + 1 := by simp [u₂, hji]
    have hopen_of_adj : ∀ {a b : Fin d → ℤ}, (intLatticeGraph d).Adj a b →
        (a ∉ e.val ∨ b ∉ e.val) → H.Adj a b := fun {a b} hab hne ↦
      ⟨hab, setCoord_of_ne (fun _ ↦ true) false fun hEq ↦ by
        have hs : s(a, b) = e.val := congrArg Subtype.val hEq
        rcases hne with ha | hb
        · exact ha (hs ▸ Sym2.mem_mk_left a b)
        · exact hb (hs ▸ Sym2.mem_mk_right a b)⟩
    have hadj1 : (intLatticeGraph d).Adj u u₁ :=
      mem_intLatticeNeighbors.mp
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hadj2 : (intLatticeGraph d).Adj u₁ u₂ := by
      have hrew : u₂ = u₁ + intAxisPoint d i 1 := by
        dsimp [u₁, u₂]; rw [add_right_comm]
      rw [hrew]
      exact mem_intLatticeNeighbors.mp
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hadj3 : (intLatticeGraph d).Adj u₂ v := by
      have hrew : v = u₂ - intAxisPoint d j 1 := by simp [u₂, v]
      rw [hrew]
      exact mem_intLatticeNeighbors.mp
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact (hopen_of_adj hadj1 (Or.inr (hnot_mem u₁ hu₁j))).reachable.trans <|
      (hopen_of_adj hadj2 (Or.inl (hnot_mem u₁ hu₁j))).reachable.trans
        (hopen_of_adj hadj3 (Or.inl (hnot_mem u₂ hu₂j))).reachable
  · exact (show H.Adj u v from ⟨hadj_uv, setCoord_of_ne (fun _ ↦ true) false he⟩).reachable

/-- **$2$-edge-connectivity of $\mathbb{Z}^d$ for $d \ge 2$**: closing any single edge $e$ in the
all-open configuration on `intLatticeGraph d` leaves the open bond subgraph connected. -/
theorem bondOpenGraph_allTrue_setCoord_false_connected {d : ℕ} (hd : 2 ≤ d)
    (e : (intLatticeGraph d).edgeSet) :
    ((intLatticeGraph d).bondOpenGraph (setCoord (fun _ ↦ true) e false)).Connected where
  nonempty := ⟨0⟩
  preconnected x y := by
    obtain ⟨w⟩ := (connected_intLatticeGraph d).preconnected x y
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      have hstep :
          ((intLatticeGraph d).bondOpenGraph (setCoord (fun _ ↦ true) e false)).Reachable a b := by
        rcases Finset.mem_union.mp (mem_intLatticeNeighbors.mpr hab) with hpos | hneg
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpos
          exact reachable_allTrue_setCoord_false_axisStep hd e a i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hneg
          have h := reachable_allTrue_setCoord_false_axisStep hd e (a - intAxisPoint d i 1) i
          rw [sub_add_cancel] at h
          exact h.symm
      exact hstep.trans ih

/-- Monotonicity of `uniqueInfBondCluster` across single-edge updates from `false` to `true`. -/
theorem uniqueInfBondCluster_setCoord_false_subset_true {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) :
    G.uniqueInfBondCluster (setCoord ω e false) ⊆
      G.uniqueInfBondCluster (setCoord ω e true) :=
  fun v hv ↦ hv.mono (G.bondCluster_mono v (setCoord_mono_right ω e (Bool.false_le true)))

/-- Because `uniqueInfBondCluster` is monotone in each coordinate, the symmetric difference between
`setCoord ω e true` and `setCoord ω e false` equals their set difference. -/
theorem uniqueInfBondCluster_setCoord_symmDiff {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) :
    G.uniqueInfBondCluster (setCoord ω e true) ∆
        G.uniqueInfBondCluster (setCoord ω e false) =
      G.uniqueInfBondCluster (setCoord ω e true) \
        G.uniqueInfBondCluster (setCoord ω e false) := by
  have hsub := uniqueInfBondCluster_setCoord_false_subset_true G ω e
  ext z
  simp only [Set.mem_symmDiff, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim id fun ⟨hz0, hz1⟩ ↦ (hz1 (hsub hz0)).elim, Or.inl⟩

private lemma walk_bondOpenGraph_setCoord_true {V : Type*} (G : SimpleGraph V) (ω : G.BondConfig)
    (e : G.edgeSet) {u v : V} (he : e.val = s(u, v)) {a w : V}
    (p : (G.bondOpenGraph (setCoord ω e true)).Walk a w) :
    (G.bondOpenGraph (setCoord ω e false)).Reachable a w ∨
      (G.bondOpenGraph (setCoord ω e false)).Reachable a u ∨
      (G.bondOpenGraph (setCoord ω e false)).Reachable a v := by
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons a b _ hadj _ ih =>
    obtain ⟨hab, hω₁⟩ := hadj
    by_cases heq : (⟨s(a, b), G.mem_edgeSet.mpr hab⟩ : G.edgeSet) = e
    · have hs : s(a, b) = s(u, v) := (congrArg Subtype.val heq).trans he
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inl (Reachable.refl a))
      · exact Or.inr (Or.inr (Reachable.refl a))
    · have hω₀ : setCoord ω e false ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ = true := by
        rwa [setCoord_of_ne ω false heq, ← setCoord_of_ne ω true heq]
      have hstep : (G.bondOpenGraph (setCoord ω e false)).Reachable a b :=
        (show (G.bondOpenGraph (setCoord ω e false)).Adj a b from ⟨hab, hω₀⟩).reachable
      rcases ih with hrw | hru | hrv
      · exact Or.inl (hstep.trans hrw)
      · exact Or.inr (Or.inl (hstep.trans hru))
      · exact Or.inr (Or.inr (hstep.trans hrv))

/-- **Single-edge cluster sensitivity inclusion**: opening a single edge $e = \{u, v\}$ can add
vertices to `G.uniqueInfBondCluster` only from whichever of the open clusters of $u$ and $v$ in
`setCoord ω e false` are finite. -/
theorem uniqueInfBondCluster_setCoord_diff_subset {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) {u v : V} (he : e.val = s(u, v)) :
    G.uniqueInfBondCluster (setCoord ω e true) \
        G.uniqueInfBondCluster (setCoord ω e false) ⊆
      @ite _ (G.bondCluster (setCoord ω e false) u).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) u) ∅ ∪
      @ite _ (G.bondCluster (setCoord ω e false) v).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) v) ∅ := by
  intro z ⟨hz₁, hz₀⟩
  rw [mem_uniqueInfBondCluster] at hz₁ hz₀
  have hz₀_fin : (G.bondCluster (setCoord ω e false) z).Finite := Set.not_infinite.mp hz₀
  have hreach_uv : (G.bondOpenGraph (setCoord ω e false)).Reachable z u ∨
      (G.bondOpenGraph (setCoord ω e false)).Reachable z v := by
    by_contra! hnot
    refine hz₁ (hz₀_fin.subset fun w hw ↦ ?_)
    obtain ⟨p⟩ := hw
    rcases walk_bondOpenGraph_setCoord_true G ω e he p with hrw | hru | hrv
    · exact hrw
    · exact (hnot.1 hru).elim
    · exact (hnot.2 hrv).elim
  rcases hreach_uv with hzu | hzv
  · have hcl : G.bondCluster (setCoord ω e false) u = G.bondCluster (setCoord ω e false) z :=
      Set.ext fun w ↦ ⟨hzu.trans, hzu.symm.trans⟩
    have hu_fin : (G.bondCluster (setCoord ω e false) u).Finite := hcl ▸ hz₀_fin
    exact Set.mem_union_left _ (by rw [ite_eq_left hu_fin]; exact hzu.symm)
  · have hcl : G.bondCluster (setCoord ω e false) v = G.bondCluster (setCoord ω e false) z :=
      Set.ext fun w ↦ ⟨hzv.trans, hzv.symm.trans⟩
    have hv_fin : (G.bondCluster (setCoord ω e false) v).Finite := hcl ▸ hz₀_fin
    exact Set.mem_union_right _ (by rw [ite_eq_left hv_fin]; exact hzv.symm)

/-- Flipping a single bond $e$ modifies `G.uniqueInfBondCluster` on at most a finite vertex set in
every configuration $\omega$. -/
theorem finite_uniqueInfBondCluster_setCoord_diff {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) :
    (G.uniqueInfBondCluster (setCoord ω e true) \
      G.uniqueInfBondCluster (setCoord ω e false)).Finite := by
  classical
  obtain ⟨u, v, he⟩ : ∃ u v : V, e.val = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e.val
  have hfu : (@ite _ (G.bondCluster (setCoord ω e false) u).Finite (Classical.propDecidable _)
      (G.bondCluster (setCoord ω e false) u) ∅).Finite := by
    split_ifs with h
    exacts [h, Set.finite_empty]
  have hfv : (@ite _ (G.bondCluster (setCoord ω e false) v).Finite (Classical.propDecidable _)
      (G.bondCluster (setCoord ω e false) v) ∅).Finite := by
    split_ifs with h
    exacts [h, Set.finite_empty]
  exact (hfu.union hfv).subset (uniqueInfBondCluster_setCoord_diff_subset G ω e he)

/-- **Single-edge cluster volume sensitivity**: for any subset $B \subseteq V$ and edge
$e = \{u, v\}$, the number of vertices in $B$ added to `G.uniqueInfBondCluster` upon opening $e$ is
at most the sum of the truncated finite cluster sizes of $u$ and $v$ in `setCoord ω e false`. -/
theorem ncard_uniqueInfBondCluster_setCoord_diff_le {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) {u v : V} (he : e.val = s(u, v)) (B : Set V) :
    ((G.uniqueInfBondCluster (setCoord ω e true) \
        G.uniqueInfBondCluster (setCoord ω e false)) ∩ B).ncard ≤
      @ite _ (G.bondCluster (setCoord ω e false) u).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) u).ncard 0 +
      @ite _ (G.bondCluster (setCoord ω e false) v).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) v).ncard 0 := by
  classical
  let Su : Set V := @ite _ (G.bondCluster (setCoord ω e false) u).Finite (Classical.propDecidable _)
    (G.bondCluster (setCoord ω e false) u) ∅
  let Sv : Set V := @ite _ (G.bondCluster (setCoord ω e false) v).Finite (Classical.propDecidable _)
    (G.bondCluster (setCoord ω e false) v) ∅
  have hSu : Su.Finite := by dsimp [Su]; split_ifs with h <;> [exact h; exact Set.finite_empty]
  have hSv : Sv.Finite := by dsimp [Sv]; split_ifs with h <;> [exact h; exact Set.finite_empty]
  have hsub : (G.uniqueInfBondCluster (setCoord ω e true) \
      G.uniqueInfBondCluster (setCoord ω e false)) ∩ B ⊆ Su ∪ Sv :=
    Set.inter_subset_left.trans (uniqueInfBondCluster_setCoord_diff_subset G ω e he)
  have hcard_u : Su.ncard = @ite _ (G.bondCluster (setCoord ω e false) u).Finite
      (Classical.propDecidable _) (G.bondCluster (setCoord ω e false) u).ncard 0 := by
    dsimp [Su]; split_ifs <;> simp
  have hcard_v : Sv.ncard = @ite _ (G.bondCluster (setCoord ω e false) v).Finite
      (Classical.propDecidable _) (G.bondCluster (setCoord ω e false) v).ncard 0 := by
    dsimp [Sv]; split_ifs <;> simp
  calc
    ((G.uniqueInfBondCluster (setCoord ω e true) \
        G.uniqueInfBondCluster (setCoord ω e false)) ∩ B).ncard
      ≤ (Su ∪ Sv).ncard := Set.ncard_le_ncard hsub (hSu.union hSv)
    _ ≤ Su.ncard + Sv.ncard := Set.ncard_union_le Su Sv
    _ = _ := by rw [hcard_u, hcard_v]

/-- Symmetric-difference formulation of single-edge cluster volume sensitivity on any simple
graph $G$. -/
theorem ncard_uniqueInfBondCluster_setCoord_symmDiff_le {V : Type*} (G : SimpleGraph V)
    (ω : G.BondConfig) (e : G.edgeSet) {u v : V} (he : e.val = s(u, v)) (B : Set V) :
    ((G.uniqueInfBondCluster (setCoord ω e true) ∆
        G.uniqueInfBondCluster (setCoord ω e false)) ∩ B).ncard ≤
      @ite _ (G.bondCluster (setCoord ω e false) u).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) u).ncard 0 +
      @ite _ (G.bondCluster (setCoord ω e false) v).Finite (Classical.propDecidable _)
        (G.bondCluster (setCoord ω e false) v).ncard 0 := by
  rw [uniqueInfBondCluster_setCoord_symmDiff G ω e]
  exact ncard_uniqueInfBondCluster_setCoord_diff_le G ω e he B

private lemma exists_mem_bondCluster_intLInfDist_eq {d : ℕ} {ω : (intLatticeGraph d).BondConfig}
    {z u : Fin d → ℤ} {k : ℕ} {a : Fin d → ℤ}
    (p : ((intLatticeGraph d).bondOpenGraph ω).Walk a u)
    (hza : intLInfDist z a ≤ k) (hzu : k ≤ intLInfDist z u) :
    ∃ y ∈ (intLatticeGraph d).bondCluster ω u, intLInfDist z y = k := by
  induction p with
  | nil => exact ⟨_, Reachable.refl _, le_antisymm hza hzu⟩
  | @cons a b _ hadj rest ih =>
    by_cases hEq : intLInfDist z a = k
    · exact ⟨a, (Walk.cons hadj rest).reverse.reachable, hEq⟩
    · have hzb : intLInfDist z b ≤ k := by
        have hstep := intLInfDist_le_add_one_of_adj z hadj.1.symm
        omega
      exact ih hzb hzu

/-- **$\ell_\infty$-diameter lower bound on finite open bond clusters**: if the open cluster of
$u \in \mathbb{Z}^d$ is finite and contains $z$, then its cardinality is at least
$\|z - u\|_\infty + 1$. -/
theorem intLInfDist_add_one_le_ncard_bondCluster_of_reachable {d : ℕ}
    {ω : (intLatticeGraph d).BondConfig} {u z : Fin d → ℤ}
    (hfin : ((intLatticeGraph d).bondCluster ω u).Finite)
    (hz : z ∈ (intLatticeGraph d).bondCluster ω u) :
    intLInfDist z u + 1 ≤ ((intLatticeGraph d).bondCluster ω u).ncard := by
  obtain ⟨w⟩ := hz.symm
  let m := intLInfDist z u
  have hex : ∀ k : Fin (m + 1),
      ∃ y ∈ (intLatticeGraph d).bondCluster ω u, intLInfDist z y = k.val := fun k ↦
    exists_mem_bondCluster_intLInfDist_eq w (by simp) (Nat.le_of_lt_succ k.isLt)
  choose f hf_mem hf_dist using hex
  have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    rw [← hf_dist i, ← hf_dist j, hij]
  let S : Finset (Fin d → ℤ) := Finset.univ.image f
  have hsub : (S : Set (Fin d → ℤ)) ⊆ (intLatticeGraph d).bondCluster ω u := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hf_mem k
  calc
    m + 1 = S.card := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    _ = (S : Set (Fin d → ℤ)).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ ((intLatticeGraph d).bondCluster ω u).ncard := Set.ncard_le_ncard hsub hfin

/-- Truncated finite open bond cluster cardinality
$|C_\omega(x)| \cdot \mathbf{1}_{|C_\omega(x)| < \infty}$ at $x \in \mathbb{Z}^d$ on
`intLatticeGraph d`, taking value $0$ when the open cluster is infinite. -/
@[expose] noncomputable def finiteBondClusterCard (d : ℕ) (x : Fin d → ℤ)
    (ω : (intLatticeGraph d).BondConfig) : ℝ :=
  @ite ℝ ((intLatticeGraph d).bondCluster ω x).Finite (Classical.propDecidable _)
    (((intLatticeGraph d).bondCluster ω x).ncard : ℝ) 0

/-- Definitional unfolding of `finiteBondClusterCard`. -/
theorem finiteBondClusterCard_def (d : ℕ) (x : Fin d → ℤ)
    (ω : (intLatticeGraph d).BondConfig) :
    finiteBondClusterCard d x ω =
      @ite ℝ ((intLatticeGraph d).bondCluster ω x).Finite (Classical.propDecidable _)
        (((intLatticeGraph d).bondCluster ω x).ncard : ℝ) 0 := rfl

/-- On configurations where `bondCluster ω x` is finite, `finiteBondClusterCard` equals its
`ncard`. -/
theorem finiteBondClusterCard_of_finite {d : ℕ} {x : Fin d → ℤ}
    {ω : (intLatticeGraph d).BondConfig}
    (h : ((intLatticeGraph d).bondCluster ω x).Finite) :
    finiteBondClusterCard d x ω = (((intLatticeGraph d).bondCluster ω x).ncard : ℝ) := by
  rw [finiteBondClusterCard_def, ite_eq_left h]

/-- On configurations where `bondCluster ω x` is infinite, `finiteBondClusterCard` vanishes. -/
theorem finiteBondClusterCard_of_infinite {d : ℕ} {x : Fin d → ℤ}
    {ω : (intLatticeGraph d).BondConfig}
    (h : ((intLatticeGraph d).bondCluster ω x).Infinite) :
    finiteBondClusterCard d x ω = 0 := by
  rw [finiteBondClusterCard_def, ite_eq_right h]

/-- In the all-closed bond configuration, every vertex forms a singleton cluster of size $1$. -/
@[simp, grind =]
theorem finiteBondClusterCard_false (d : ℕ) (x : Fin d → ℤ) :
    finiteBondClusterCard d x (fun _ ↦ false) = 1 := by
  have hcl : (intLatticeGraph d).bondCluster (fun _ ↦ false) x = {x} := by
    ext y; simp [mem_bondCluster, bondOpenGraph_false, reachable_bot, eq_comm]
  rw [finiteBondClusterCard_def, hcl, ite_eq_left (Set.finite_singleton x), Set.ncard_singleton,
    Nat.cast_one]

/-- In the all-open bond configuration on $\mathbb{Z}^d$ ($d \ge 1$), every vertex lies in the
unique infinite cluster $\mathbb{Z}^d$, so `finiteBondClusterCard` vanishes. -/
theorem finiteBondClusterCard_true {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    finiteBondClusterCard d x (fun _ ↦ true) = 0 := by
  have huniv : (intLatticeGraph d).bondCluster (fun _ ↦ true) x = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ by
      rw [mem_bondCluster, bondOpenGraph_true]
      exact (connected_intLatticeGraph d).preconnected x y
  exact finiteBondClusterCard_of_infinite (huniv ▸ infinite_intLattice_univ hd)

/-- Whenever the open bond cluster of $x \in \mathbb{Z}^d$ is finite, `finiteBondClusterCard` is
at least $1$. -/
theorem one_le_finiteBondClusterCard_of_finite {d : ℕ} {x : Fin d → ℤ}
    {ω : (intLatticeGraph d).BondConfig}
    (h : ((intLatticeGraph d).bondCluster ω x).Finite) :
    1 ≤ finiteBondClusterCard d x ω := by
  rw [finiteBondClusterCard_of_finite h]
  have hpos : 0 < ((intLatticeGraph d).bondCluster ω x).ncard :=
    (Set.ncard_pos h).mpr ⟨x, Reachable.refl _⟩
  exact_mod_cast hpos

/-- `finiteBondClusterCard` is pointwise nonnegative. -/
theorem finiteBondClusterCard_nonneg (d : ℕ) (x : Fin d → ℤ)
    (ω : (intLatticeGraph d).BondConfig) :
    0 ≤ finiteBondClusterCard d x ω := by
  rw [finiteBondClusterCard_def]; split_ifs <;> positivity

/-- Because `finiteBondClusterCard` is nonnegative, its absolute value equals itself. -/
@[simp, grind =]
theorem abs_finiteBondClusterCard (d : ℕ) (x : Fin d → ℤ)
    (ω : (intLatticeGraph d).BondConfig) :
    |finiteBondClusterCard d x ω| = finiteBondClusterCard d x ω :=
  abs_of_nonneg (finiteBondClusterCard_nonneg d x ω)

/-- Real-valued single-edge volume sensitivity on `intLatticeGraph d` expressed via
`finiteBondClusterCard`. -/
theorem cast_ncard_uniqueInfBondCluster_setCoord_symmDiff_le {d : ℕ}
    (ω : (intLatticeGraph d).BondConfig) (e : (intLatticeGraph d).edgeSet)
    {u v : Fin d → ℤ} (he : e.val = s(u, v)) (B : Set (Fin d → ℤ)) :
    ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) ∆
        (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩ B).ncard : ℝ) ≤
      finiteBondClusterCard d u (setCoord ω e false) +
        finiteBondClusterCard d v (setCoord ω e false) := by
  have hnat : _ ≤ _ :=
    Nat.cast_le (α := ℝ).mpr
      (ncard_uniqueInfBondCluster_setCoord_symmDiff_le (intLatticeGraph d) ω e he B)
  refine hnat.trans_eq ?_
  rw [Nat.cast_add, finiteBondClusterCard_def, finiteBondClusterCard_def]
  congr 1 <;> split_ifs <;> simp

/-- Over a countable vertex set $V$, the event
$\{(G.\mathrm{bondCluster}\;\omega\;x).\mathrm{encard} \ge n\}$ is measurable for every $x \in V$
and $n \in \mathbb{N}$. -/
theorem measurableSet_encard_bondCluster_ge {V : Type*} [Countable V] (G : SimpleGraph V)
    (x : V) (n : ℕ) :
    MeasurableSet {ω : G.BondConfig | (n : ℕ∞) ≤ (G.bondCluster ω x).encard} := by
  classical
  have hiff : ∀ ω : G.BondConfig, (n : ℕ∞) ≤ (G.bondCluster ω x).encard ↔
      ∃ f : Fin n → V, Function.Injective f ∧ ∀ i : Fin n, f i ∈ G.bondCluster ω x := fun ω ↦ by
    refine ⟨fun hn ↦ ?_, fun ⟨f, hfinj, hfmem⟩ ↦ ?_⟩
    · obtain ⟨t, htS, hcard⟩ := Set.exists_subset_encard_eq hn
      have htfin := Set.finite_of_encard_eq_coe hcard
      have hcard' : htfin.toFinset.card = n := by
        have h := Set.encard_coe_eq_coe_finsetCard htfin.toFinset
        rw [Set.Finite.coe_toFinset, hcard] at h
        exact_mod_cast h.symm
      let eqv : Fin n ≃ htfin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard'])).symm
      exact ⟨fun i ↦ (eqv i).val, fun i j hij ↦ eqv.injective (Subtype.ext hij),
        fun i ↦ htS (htfin.mem_toFinset.mp (eqv i).property)⟩
    · rw [show (n : ℕ∞) = (Finset.univ.image f : Set V).encard by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hfinj,
          Finset.card_fin]]
      exact Set.encard_le_encard fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hfmem i
  rw [show {ω : G.BondConfig | (n : ℕ∞) ≤ (G.bondCluster ω x).encard} =
      ⋃ f : Fin n → V, if Function.Injective f then ⋂ i : Fin n, G.bondConnEvent x (f i) else ∅ by
    ext ω
    simp only [Set.mem_ofPred_eq, hiff, Set.mem_iUnion]
    refine ⟨fun ⟨f, hfinj, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
    · rw [ite_eq_left hfinj]
      exact Set.mem_iInter.mpr fun i ↦ hf i
    · by_cases hfinj : Function.Injective f
      · rw [ite_eq_left hfinj, Set.mem_iInter] at hf
        exact ⟨f, hfinj, hf⟩
      · simp [hfinj] at hf]
  exact .iUnion fun f ↦ by
    split_ifs
    · exact .iInter fun i ↦ G.measurableSet_bondConnEvent x (f i)
    · exact .empty

/-- Over a countable vertex set $V$, the finite-cluster volume tail event is measurable for every
$x \in V$ and $n \in \mathbb{N}$. -/
theorem measurableSet_finite_and_le_ncard_bondCluster {V : Type*} [Countable V]
    (G : SimpleGraph V) (x : V) (n : ℕ) :
    MeasurableSet
      {ω : G.BondConfig | (G.bondCluster ω x).Finite ∧ n ≤ (G.bondCluster ω x).ncard} := by
  rw [show {ω : G.BondConfig | (G.bondCluster ω x).Finite ∧ n ≤ (G.bondCluster ω x).ncard} =
      (G.bondInfClusterEvent x)ᶜ ∩ {ω | (n : ℕ∞) ≤ (G.bondCluster ω x).encard} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, mem_bondInfClusterEvent,
      Set.not_infinite]
    exact and_congr_right fun hfin ↦ by
      rw [← hfin.cast_ncard_eq, Nat.cast_le]]
  exact (G.measurableSet_bondInfClusterEvent x).compl.inter
    (measurableSet_encard_bondCluster_ge G x n)

/-- Measurability of the truncated finite-cluster cardinality observable
`finiteBondClusterCard d x`. -/
theorem measurable_finiteBondClusterCard (d : ℕ) (x : Fin d → ℤ) :
    Measurable (finiteBondClusterCard d x) := by
  classical
  let g : (intLatticeGraph d).BondConfig → ℕ := fun ω ↦
    if ((intLatticeGraph d).bondCluster ω x).Finite then
      ((intLatticeGraph d).bondCluster ω x).ncard
    else 0
  have hcomp : finiteBondClusterCard d x = (Nat.cast : ℕ → ℝ) ∘ g := by
    ext ω; dsimp [finiteBondClusterCard_def, g]; split_ifs <;> simp
  have hg_ge : ∀ m : ℕ, 1 ≤ m → MeasurableSet {ω | m ≤ g ω} := fun m hm ↦ by
    rw [show {ω | m ≤ g ω} =
        {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
          m ≤ ((intLatticeGraph d).bondCluster ω x).ncard} by
      ext ω; simp only [Set.mem_ofPred_eq, g]
      split_ifs with hfin <;> [simp [hfin]; exact ⟨fun h ↦ by omega, fun h ↦ (hfin h.1).elim⟩]]
    exact measurableSet_finite_and_le_ncard_bondCluster (intLatticeGraph d) x m
  have hg_meas : Measurable g := measurable_to_countable' fun k ↦ by
    cases k with
    | zero =>
      rw [show g ⁻¹' {0} = {ω | 1 ≤ g ω}ᶜ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq]; omega]
      exact (hg_ge 1 le_rfl).compl
    | succ m =>
      rw [show g ⁻¹' {m + 1} = {ω | m + 1 ≤ g ω} \ {ω | m + 2 ≤ g ω} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega]
      exact (hg_ge (m + 1) (by omega)).diff (hg_ge (m + 2) (by omega))
  rw [hcomp]
  exact measurable_from_top.comp hg_meas

private lemma mul_bernoulliProdMeasure_real_setCoord_false_le {ι : Type*} (q : ι → unitInterval)
    (i : ι) {S : Set (ι → Bool)} (hS : MeasurableSet S) :
    (1 - (q i : ℝ)) * (bernoulliProdMeasure q).real {ω | setCoord ω i false ∈ S} ≤
      (bernoulliProdMeasure q).real S := by
  have hm_set : Measurable[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi,
      MeasurableSpace.pi] (fun ω : ι → Bool ↦ setCoord ω i false) := by
    refine @Measurable.of_eval (ι → Bool) _ _
      (MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi) _ _ fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa only [setCoord_same] using measurable_const
    · have hmem : j ∈ ({i}ᶜ : Set ι) := hji
      have heq : (fun ω : ι → Bool ↦ setCoord ω i false j) =
          (fun η : ({i}ᶜ : Set ι) → Bool ↦ η ⟨j, hmem⟩) ∘ ({i}ᶜ : Set ι).domRestrict := by
        ext ω; exact setCoord_of_ne ω false hji
      rw [heq]
      exact (measurable_pi_apply (⟨j, hmem⟩ : ({i}ᶜ : Set ι))).comp (Measurable.of_comap_le le_rfl)
  have hm1 : MeasurableSet[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | setCoord ω i false ∈ S} := hm_set hS
  have hm2 : MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = false} :=
    ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {false},
      (measurableSet_singleton false).preimage (measurable_pi_apply _), rfl⟩
  have hind : IndepSet {ω | setCoord ω i false ∈ S} {ω | ω i = false} (bernoulliProdMeasure q) :=
    (indep_comap_domRestrict_bernoulliProdMeasure q
      (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet hm1 hm2
  have hprod : (bernoulliProdMeasure q).real ({ω | setCoord ω i false ∈ S} ∩ {ω | ω i = false}) =
      (1 - (q i : ℝ)) * (bernoulliProdMeasure q).real {ω | setCoord ω i false ∈ S} := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, bernoulliProdMeasure_real_eval_false, mul_comm]
  have hinter_sub : {ω | setCoord ω i false ∈ S} ∩ {ω | ω i = false} ⊆ S := by
    intro ω ⟨hωS, hωi⟩
    change setCoord ω i false ∈ S at hωS
    change ω i = false at hωi
    rwa [show setCoord ω i false = ω by rw [← hωi, setCoord_self]] at hωS
  linarith [hprod, measureReal_mono (μ := bernoulliProdMeasure q) hinter_sub]

private lemma gamma_add_one_le_rpow_self {y : ℝ} (hy : 1 ≤ y) :
    Real.Gamma (y + 1) ≤ y ^ y := by
  let n : ℕ := ⌊y⌋₊
  let s : ℝ := y - (n : ℝ)
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hy_lt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have : 0 ≤ s := sub_nonneg.mpr hn_le
  have : s ≤ 1 := by dsimp [s]; linarith
  have hrec : ∀ k : ℕ, Real.Gamma (s + 1 + (k : ℝ)) ≤ (s + (k : ℝ)) ^ k := by
    intro k
    induction k with
    | zero =>
      simpa using gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩
    | succ m ih =>
      have hpos : 0 < s + 1 + (m : ℝ) := by positivity
      calc
        Real.Gamma (s + 1 + ((m + 1 : ℕ) : ℝ))
          = Real.Gamma ((s + 1 + (m : ℝ)) + 1) := by push_cast; ring_nf
        _ = (s + 1 + (m : ℝ)) * Real.Gamma (s + 1 + (m : ℝ)) := Real.Gamma_add_one hpos.ne'
        _ ≤ (s + 1 + (m : ℝ)) * (s + (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left ih hpos.le
        _ ≤ (s + ((m + 1 : ℕ) : ℝ)) * (s + ((m + 1 : ℕ) : ℝ)) ^ m := by
          refine mul_le_mul (by push_cast; linarith)
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m) (by positivity)
            (by positivity)
        _ = (s + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := (pow_succ' _ m).symm
  have hsn : s + (n : ℝ) = y := sub_add_cancel y (n : ℝ)
  have hs1n : s + 1 + (n : ℝ) = y + 1 := by dsimp [s]; ring
  calc
    Real.Gamma (y + 1) = Real.Gamma (s + 1 + (n : ℝ)) := by rw [hs1n]
    _ ≤ (s + (n : ℝ)) ^ n := hrec n
    _ = y ^ (n : ℝ) := by rw [hsn, Real.rpow_natCast]
    _ ≤ y ^ y := Real.rpow_le_rpow_of_exponent_le hy hn_le

end DeterministicSensitivityAndMeasurability

/-! ### 2. Canonical `megatheorem`: Supercritical Finite-Cluster Stretched-Exponential Tail -/

section SupercriticalFiniteClusterTailPillar

/-- **Supercritical Finite-Cluster Volume Tail Theorem**
(H. Kesten and Y. Zhang, *The probability of a large finite cluster in supercritical Bernoulli
percolation*, *Ann. Probab.* **18** (1990), no. 2, 537–555, Theorem 1;
G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
*Proc. Roy. Soc. London Ser. A* **430** (1990), no. 1879, 439–457, Theorem A; G. R. Grimmett,
*Percolation*, 2nd ed., *Grundlehren der mathematischen Wissenschaften* **321**, Springer, 1999,
Theorem 8.65; R. Cerf, *Large Deviations for Three Dimensional Supercritical Percolation*,
*Lecture Notes in Math.* **1743**, Springer, 2000): for every dimension $d \ge 2$ and every
supercritical parameter $p \in [0, 1]$ with $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exist
constants $C, c > 0$ such that for every vertex $x \in \mathbb{Z}^d$ and every $n \in \mathbb{N}$,
the probability that the open bond cluster of $x$ is finite and has cardinality at least $n$ is at
most $C \exp(-c n^{(d - 1) / d})$. -/
megatheorem kesten_zhang_finite_bondCluster_tail {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : Fin d → ℤ) (n : ℕ),
        ((intLatticeGraph d).bondMeasure p).real
            {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
              n ≤ ((intLatticeGraph d).bondCluster ω x).ncard} ≤
          C * Real.exp (-c * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))

end SupercriticalFiniteClusterTailPillar

/-! ### 3. `@[megatheorem_corollary]` Consequences: Edge-Closed Tails, Sub-Weibull, and Moments -/

section MegatheoremCorollaries

/-- **Uniform supercritical finite-cluster tail under single-edge closure**: for every $d \ge 2$ and
$p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exist $C, c > 0$ independent of the closed edge
$e$, vertex $x$, and threshold $n$ bounding
$\mathbb{P}_p(|C_{\omega^{e \leftarrow \mathrm{false}}}(x)| < \infty,\,
|C_{\omega^{e \leftarrow \mathrm{false}}}(x)| \ge n) \le C \exp(-c n^{(d - 1) / d})$. -/
@[megatheorem_corollary]
theorem kesten_zhang_finite_bondCluster_setCoord_false_tail {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (e : (intLatticeGraph d).edgeSet) (x : Fin d → ℤ) (n : ℕ),
        ((intLatticeGraph d).bondMeasure p).real
            {ω | ((intLatticeGraph d).bondCluster (setCoord ω e false) x).Finite ∧
              n ≤ ((intLatticeGraph d).bondCluster (setCoord ω e false) x).ncard} ≤
          C * Real.exp (-c * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by
  rcases eq_or_lt_of_le p.property.2 with hp1 | hp_lt
  · have hp_eq : p = 1 := Subtype.ext hp1
    subst hp_eq
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun e x n ↦ ?_⟩
    let B : Set (intLatticeGraph d).BondConfig :=
      {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
        n ≤ ((intLatticeGraph d).bondCluster ω x).ncard}
    have hmA : MeasurableSet {ω | setCoord ω e false ∈ B} :=
      (measurableSet_finite_and_le_ncard_bondCluster (intLatticeGraph d) x n).preimage
        (measurable_setCoord e false)
    have hnot : (fun _ : (intLatticeGraph d).edgeSet ↦ true) ∉ {ω | setCoord ω e false ∈ B} := by
      intro hmem
      have huniv : (intLatticeGraph d).bondCluster (setCoord (fun _ ↦ true) e false) x =
          Set.univ := Set.eq_univ_of_forall fun y ↦
        (bondOpenGraph_allTrue_setCoord_false_connected hd e).preconnected x y
      exact infinite_intLattice_univ (by omega) (huniv ▸ hmem.1)
    have hzero : ((intLatticeGraph d).bondMeasure 1).real {ω | setCoord ω e false ∈ B} = 0 := by
      rw [bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
        Measure.dirac_apply' _ hmA, Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    change ((intLatticeGraph d).bondMeasure 1).real {ω | setCoord ω e false ∈ B} ≤ _
    rw [hzero]
    positivity
  · obtain ⟨C₀, c, hC₀, hc, htail⟩ := kesten_zhang_finite_bondCluster_tail hd hp
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    refine ⟨C₀ / (1 - (p : ℝ)), c, div_pos hC₀ h1p, hc, fun e x n ↦ ?_⟩
    let B : Set (intLatticeGraph d).BondConfig :=
      {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
        n ≤ ((intLatticeGraph d).bondCluster ω x).ncard}
    have hmul : (1 - (p : ℝ)) *
        ((intLatticeGraph d).bondMeasure p).real {ω | setCoord ω e false ∈ B} ≤
        ((intLatticeGraph d).bondMeasure p).real B := by
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact mul_bernoulliProdMeasure_real_setCoord_false_le (fun _ ↦ p) e
        (measurableSet_finite_and_le_ncard_bondCluster (intLatticeGraph d) x n)
    have hdiv : ((intLatticeGraph d).bondMeasure p).real {ω | setCoord ω e false ∈ B} ≤
        ((intLatticeGraph d).bondMeasure p).real B / (1 - (p : ℝ)) :=
      (le_div_iff₀' h1p).mpr hmul
    calc
      ((intLatticeGraph d).bondMeasure p).real
          {ω | ((intLatticeGraph d).bondCluster (setCoord ω e false) x).Finite ∧
            n ≤ ((intLatticeGraph d).bondCluster (setCoord ω e false) x).ncard}
        ≤ ((intLatticeGraph d).bondMeasure p).real B / (1 - (p : ℝ)) := hdiv
      _ ≤ (C₀ * Real.exp (-c * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) / (1 - (p : ℝ)) :=
        div_le_div_of_nonneg_right (htail x n) h1p.le
      _ = (C₀ / (1 - (p : ℝ))) * Real.exp (-c * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) :=
        div_mul_eq_mul_div .. |>.symm

private lemma hasSubWeibullTail_finiteBondClusterCard_of_tail {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} {C₀ c : ℝ} (hc : 0 < c)
    (g : (intLatticeGraph d).BondConfig → (intLatticeGraph d).BondConfig)
    (htail : ∀ (x : Fin d → ℤ) (n : ℕ),
      ((intLatticeGraph d).bondMeasure p).real
          {ω | ((intLatticeGraph d).bondCluster (g ω) x).Finite ∧
            n ≤ ((intLatticeGraph d).bondCluster (g ω) x).ncard} ≤
        C₀ * Real.exp (-c * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) :
    0 < max 1 C₀ ∧
      0 < c⁻¹ ^ ((((d - 1 : ℕ) : ℝ) / (d : ℝ))⁻¹) ∧
      ∀ x : Fin d → ℤ,
        HasSubWeibullTail (fun ω ↦ finiteBondClusterCard d x (g ω))
          ((intLatticeGraph d).bondMeasure p) (max 1 C₀)
          (c⁻¹ ^ ((((d - 1 : ℕ) : ℝ) / (d : ℝ))⁻¹)) (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  let r : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  let C : ℝ := max 1 C₀
  let K : ℝ := c⁻¹ ^ r⁻¹
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hK : 0 < K := Real.rpow_pos_of_pos (inv_pos.mpr hc) r⁻¹
  have hKr : K ^ r = c⁻¹ := by
    dsimp [K]
    rw [← Real.rpow_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine ⟨hC, hK, fun x ↦
    hasSubWeibullTail_iff_measureReal.mpr ⟨hC, hK, hr, fun t ht ↦ ?_⟩⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_div, Real.zero_rpow hr.ne', neg_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (le_max_left 1 C₀)
  · let n : ℕ := ⌈t⌉₊
    have hsub : {ω : (intLatticeGraph d).BondConfig |
          t ≤ |finiteBondClusterCard d x (g ω)|} ⊆
        {ω | ((intLatticeGraph d).bondCluster (g ω) x).Finite ∧
          n ≤ ((intLatticeGraph d).bondCluster (g ω) x).ncard} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, abs_finiteBondClusterCard, finiteBondClusterCard_def] at hω
      split_ifs at hω with hfin
      · exact ⟨hfin, Nat.ceil_le.mpr hω⟩
      · linarith
    have htK : (t / K) ^ r = c * t ^ r := by
      rw [Real.div_rpow ht_pos.le hK.le, hKr, div_inv_eq_mul, mul_comm]
    have htn : t ^ r ≤ (n : ℝ) ^ r := Real.rpow_le_rpow ht_pos.le (Nat.le_ceil t) hr.le
    calc
      ((intLatticeGraph d).bondMeasure p).real {ω | t ≤ |finiteBondClusterCard d x (g ω)|}
        ≤ ((intLatticeGraph d).bondMeasure p).real
            {ω | ((intLatticeGraph d).bondCluster (g ω) x).Finite ∧
              n ≤ ((intLatticeGraph d).bondCluster (g ω) x).ncard} :=
        measureReal_mono hsub
      _ ≤ C₀ * Real.exp (-c * (n : ℝ) ^ r) := htail x n
      _ ≤ C * Real.exp (-(t / K) ^ r) := by
        refine mul_le_mul (le_max_right 1 C₀)
          (Real.exp_le_exp.mpr (by rw [htK]; nlinarith)) (Real.exp_nonneg _) hC.le

private lemma integral_rpow_finiteBondClusterCard_le_of_hasSubWeibullTail {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} {C₀ K : ℝ} (hK : 0 < K)
    (g : (intLatticeGraph d).BondConfig → (intLatticeGraph d).BondConfig) (hg_meas : Measurable g)
    (hsw₀ : ∀ x : Fin d → ℤ,
      HasSubWeibullTail (fun ω ↦ finiteBondClusterCard d x (g ω))
        ((intLatticeGraph d).bondMeasure p) C₀ K (((d - 1 : ℕ) : ℝ) / (d : ℝ))) :
    0 < max 1 C₀ * K * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ∧
      ∀ (x : Fin d → ℤ) {q : ℝ}, 1 ≤ q →
        Integrable (fun ω ↦ finiteBondClusterCard d x (g ω) ^ q)
          ((intLatticeGraph d).bondMeasure p) ∧
        ∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p ≤
          (max 1 C₀ * K * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) *
            q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ q := by
  let C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let r : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  let s : ℝ := (d : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := div_pos hd_pos hd1_pos
  have h1_le_s : 1 ≤ s := (one_le_div hd1_pos).mpr (Nat.cast_le.mpr (by omega))
  let B : ℝ := C * K * s ^ s
  have hB : 0 < B := mul_pos (mul_pos hC hK) (Real.rpow_pos_of_pos hs_pos s)
  refine ⟨hB, fun x {q} hq ↦ ?_⟩
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsw : HasSubWeibullTail (fun ω ↦ finiteBondClusterCard d x (g ω))
      ((intLatticeGraph d).bondMeasure p) C K r :=
    (hsw₀ x).mono (le_max_right 1 C₀) le_rfl
  have hm : AEMeasurable (fun ω ↦ finiteBondClusterCard d x (g ω))
      ((intLatticeGraph d).bondMeasure p) :=
    ((measurable_finiteBondClusterCard d x).comp hg_meas).aemeasurable
  have hint : Integrable (fun ω ↦ finiteBondClusterCard d x (g ω) ^ q)
      ((intLatticeGraph d).bondMeasure p) := by
    simpa only [abs_finiteBondClusterCard] using hsw.integrable_abs_rpow hm hq_pos
  refine ⟨hint, ?_⟩
  have hmom : ∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p ≤
      C * K ^ q * Real.Gamma (q / r + 1) := by
    simpa only [abs_finiteBondClusterCard] using hsw.integral_abs_rpow_le hm hq_pos
  have hqr_eq : q / r = q * s := by
    dsimp [r, s]; rw [div_div_eq_mul_div, mul_div_assoc]
  have h1_le_qs : 1 ≤ q * s := one_le_mul_of_one_le_of_one_le hq h1_le_s
  have hgam : Real.Gamma (q / r + 1) ≤ (s ^ s * q ^ s) ^ q := by
    rw [hqr_eq]
    refine (gamma_add_one_le_rpow_self h1_le_qs).trans_eq ?_
    rw [show (q * s) ^ (q * s) = ((s * q) ^ s) ^ q by
      rw [mul_comm q s, Real.rpow_mul (by positivity)],
      Real.mul_rpow hs_pos.le hq_pos.le]
  have hCq : C ≤ C ^ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC1 hq
  calc
    ∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p
      ≤ C * K ^ q * Real.Gamma (q / r + 1) := hmom
    _ ≤ C ^ q * K ^ q * (s ^ s * q ^ s) ^ q := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hCq (Real.rpow_nonneg hK.le q)) hgam
        (Real.Gamma_pos_of_pos (by rw [hqr_eq]; positivity)).le (by positivity)
    _ = (B * q ^ s) ^ q := by
      dsimp [B]
      rw [← Real.mul_rpow hC.le hK.le, ← Real.mul_rpow (mul_nonneg hC.le hK.le) (by positivity),
        mul_assoc (C * K)]

private lemma rpow_integral_rpow_of_integral_bound {d : ℕ} {p : unitInterval}
    (g : (intLatticeGraph d).BondConfig → (intLatticeGraph d).BondConfig) {B : ℝ} (hB : 0 < B)
    {x : Fin d → ℤ} {q : ℝ} (hq : 1 ≤ q)
    (hbd : ∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p ≤
      (B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ q) :
    (∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p) ^ (1 / q) ≤
      B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hnn : 0 ≤ ∫ ω, finiteBondClusterCard d x (g ω) ^ q ∂(intLatticeGraph d).bondMeasure p :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (finiteBondClusterCard_nonneg d x _) q
  have hbase_nn : 0 ≤ B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
    mul_nonneg hB.le (Real.rpow_nonneg hq_pos.le _)
  calc
    (∫ ω, finiteBondClusterCard d x (g ω) ^ q
        ∂(intLatticeGraph d).bondMeasure p) ^ (1 / q)
      ≤ ((B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow hnn hbd (by positivity)
    _ = B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- **Uniform sub-Weibull tail for unperturbed truncated finite-cluster volume**: for every
$d \ge 2$ and $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exist $C, K > 0$ independent of
$x \in \mathbb{Z}^d$ such that `finiteBondClusterCard d x` satisfies `HasSubWeibullTail` with
shape exponent $(d - 1) / d$. -/
@[megatheorem_corollary]
theorem hasSubWeibullTail_finiteBondClusterCard {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ x : Fin d → ℤ,
        HasSubWeibullTail (fun ω ↦ finiteBondClusterCard d x ω)
          ((intLatticeGraph d).bondMeasure p) C K (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  obtain ⟨_, c, _, hc, htail⟩ := kesten_zhang_finite_bondCluster_tail hd hp
  exact ⟨_, _, hasSubWeibullTail_finiteBondClusterCard_of_tail hd hc id htail⟩

/-- **Uniform polynomial $L^q$-moment growth of truncated finite-cluster volume**: for every
$d \ge 2$ and $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exists $B > 0$ such that for all
vertices $x \in \mathbb{Z}^d$ and exponents $q \ge 1$, `finiteBondClusterCard d x ω ^ q` is
integrable and its expectation is at most $(B q^{d / (d - 1)})^q$. -/
@[megatheorem_corollary]
theorem integral_rpow_finiteBondClusterCard_le {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (x : Fin d → ℤ) {q : ℝ}, 1 ≤ q →
        Integrable (fun ω ↦ finiteBondClusterCard d x ω ^ q)
          ((intLatticeGraph d).bondMeasure p) ∧
        ∫ ω, finiteBondClusterCard d x ω ^ q ∂(intLatticeGraph d).bondMeasure p ≤
          (B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ q := by
  obtain ⟨C₀, K, _, hK, hsw₀⟩ := hasSubWeibullTail_finiteBondClusterCard hd hp
  exact ⟨_, integral_rpow_finiteBondClusterCard_le_of_hasSubWeibullTail hd hK id measurable_id hsw₀⟩

/-- $L^q$-norm form `(∫ X^q)^(1 / q) ≤ B * q ^ (d / (d - 1))` for the truncated finite-cluster
volume observable ($q \ge 1$). -/
@[megatheorem_corollary]
theorem rpow_integral_rpow_finiteBondClusterCard_le {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (x : Fin d → ℤ) {q : ℝ}, 1 ≤ q →
        (∫ ω, finiteBondClusterCard d x ω ^ q
            ∂(intLatticeGraph d).bondMeasure p) ^ (1 / q) ≤
          B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨B, hB, hbd⟩ := integral_rpow_finiteBondClusterCard_le hd hp
  exact ⟨B, hB, fun x {q} hq ↦ rpow_integral_rpow_of_integral_bound id hB hq (hbd x hq).2⟩

/-- **Uniform sub-Weibull tail for truncated finite-cluster volume under single-edge closure**: for
every $d \ge 2$ and $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exist $C, K > 0$ independent
of $e$ and $x$ such that `fun ω ↦ finiteBondClusterCard d x (setCoord ω e false)` satisfies
`HasSubWeibullTail` with shape exponent $(d - 1) / d$. -/
@[megatheorem_corollary]
theorem hasSubWeibullTail_finiteBondClusterCard_setCoord_false {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (e : (intLatticeGraph d).edgeSet) (x : Fin d → ℤ),
        HasSubWeibullTail (fun ω ↦ finiteBondClusterCard d x (setCoord ω e false))
          ((intLatticeGraph d).bondMeasure p) C K (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  obtain ⟨C₀, c, _, hc, htail⟩ := kesten_zhang_finite_bondCluster_setCoord_false_tail hd hp
  let r : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  let C : ℝ := max 1 C₀
  let K : ℝ := c⁻¹ ^ r⁻¹
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hK : 0 < K := Real.rpow_pos_of_pos (inv_pos.mpr hc) r⁻¹
  refine ⟨C, K, hC, hK, fun e x ↦
    (hasSubWeibullTail_finiteBondClusterCard_of_tail hd hc
      (fun ω ↦ setCoord ω e false) (htail e)).2.2 x⟩

/-- **Uniform polynomial $L^q$-moment growth of edge-closed finite-cluster volume**: for every
$d \ge 2$ and $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exists $B > 0$ such that for all
edges $e$, vertices $x \in \mathbb{Z}^d$, and exponents $q \ge 1$,
`finiteBondClusterCard d x (setCoord ω e false) ^ q` is integrable and its expectation is at most
$(B q^{d / (d - 1)})^q$. -/
@[megatheorem_corollary]
theorem integral_rpow_finiteBondClusterCard_setCoord_false_le {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (e : (intLatticeGraph d).edgeSet) (x : Fin d → ℤ) {q : ℝ}, 1 ≤ q →
        Integrable (fun ω ↦ finiteBondClusterCard d x (setCoord ω e false) ^ q)
          ((intLatticeGraph d).bondMeasure p) ∧
        ∫ ω, finiteBondClusterCard d x (setCoord ω e false) ^ q
            ∂(intLatticeGraph d).bondMeasure p ≤
          (B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ^ q := by
  obtain ⟨C₀, K, _, hK, hsw₀⟩ := hasSubWeibullTail_finiteBondClusterCard_setCoord_false hd hp
  let s : ℝ := (d : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let B : ℝ := max 1 C₀ * K * s ^ s
  have hB : 0 < B :=
    mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)) hK)
      (Real.rpow_pos_of_pos (div_pos hd_pos hd1_pos) s)
  refine ⟨B, hB, fun e x {q} hq ↦ ?_⟩
  exact (integral_rpow_finiteBondClusterCard_le_of_hasSubWeibullTail hd hK
    (fun ω ↦ setCoord ω e false) (measurable_setCoord e false) (hsw₀ e)).2 x hq

/-- $L^q$-norm form `(∫ X^q)^(1 / q) ≤ B * q ^ (d / (d - 1))` for the edge-closed finite-cluster
volume observable ($q \ge 1$). -/
@[megatheorem_corollary]
theorem rpow_integral_rpow_finiteBondClusterCard_setCoord_false_le {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (e : (intLatticeGraph d).edgeSet) (x : Fin d → ℤ) {q : ℝ}, 1 ≤ q →
        (∫ ω, finiteBondClusterCard d x (setCoord ω e false) ^ q
            ∂(intLatticeGraph d).bondMeasure p) ^ (1 / q) ≤
          B * q ^ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨B, hB, hbd⟩ := integral_rpow_finiteBondClusterCard_setCoord_false_le hd hp
  exact ⟨B, hB, fun e x {q} hq ↦
    rpow_integral_rpow_of_integral_bound (fun ω ↦ setCoord ω e false) hB hq (hbd e x hq).2⟩

end MegatheoremCorollaries

/-! ### 4. Positive Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)
-/

section StandardLeanAxiomsWitnessesAndSharpness

/-- **Interior supercritical non-vacuity witness for `kesten_zhang_finite_bondCluster_tail`**:
at $d = 2$ and $p = 3 / 4 \in (0, 1)$, all hypotheses of `kesten_zhang_finite_bondCluster_tail`
hold strictly inside the supercritical regime on `SimpleGraph.intLatticeGraph 2`. -/
private theorem exists_kesten_zhang_finite_bondCluster_tail_witness :
    ∃ (d : ℕ) (p : unitInterval),
      2 ≤ d ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ (intLatticeGraph d).bondCritProb 0 < (p : ℝ) := by
  refine ⟨2, ⟨3 / 4, by norm_num⟩, le_rfl, by norm_num, by norm_num, ?_⟩
  exact lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half le_rfl 0) (by norm_num)

/-- **Degenerate supercritical base case at $p = 1$**: for every dimension $d \ge 1$, vertex
$x \in \mathbb{Z}^d$, and $n \in \mathbb{N}$, the finite-cluster volume tail event has exact
probability $0$ under `(intLatticeGraph d).bondMeasure 1`. -/
theorem bondMeasure_one_finite_bondCluster_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℤ) (n : ℕ) :
    ((intLatticeGraph d).bondMeasure 1).real
      {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
        n ≤ ((intLatticeGraph d).bondCluster ω x).ncard} = 0 := by
  let E : Set (intLatticeGraph d).BondConfig :=
    {ω | ((intLatticeGraph d).bondCluster ω x).Finite ∧
      n ≤ ((intLatticeGraph d).bondCluster ω x).ncard}
  have hmE : MeasurableSet E :=
    measurableSet_finite_and_le_ncard_bondCluster (intLatticeGraph d) x n
  have hnot : (fun _ : (intLatticeGraph d).edgeSet ↦ true) ∉ E := fun hmem ↦ by
    have huniv : (intLatticeGraph d).bondCluster (fun _ ↦ true) x = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ by
        rw [mem_bondCluster, bondOpenGraph_true]
        exact (connected_intLatticeGraph d).preconnected x y
    exact infinite_intLattice_univ hd (huniv ▸ hmem.1)
  change ((intLatticeGraph d).bondMeasure 1).real E = 0
  rw [bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ hmE, Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-- **Sharpness of the `.Finite` hypothesis in `kesten_zhang_finite_bondCluster_tail`**: whenever
$p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, omitting the finiteness restriction $|C(0)| < \infty$
destroys stretched-exponential decay of the cluster size tail
$\mathbb{P}_p(\mathrm{ENat.card}\,C(0) \ge n)$, since the LHS stays bounded below by
$\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0) > 0$. -/
theorem not_supercritical_bondCluster_tail_without_finite {d : ℕ} {p : unitInterval}
    (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ¬∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧
      ∀ n : ℕ,
        ((intLatticeGraph d).bondMeasure p).real
          {ω | (n : ℕ∞) ≤ ENat.card ((intLatticeGraph d).bondCluster ω 0)} ≤
            C * Real.exp (-c * (n : ℝ) ^ α) := by
  rintro ⟨C, c, α, -, hc, hα, hbound⟩
  have hθ : 0 < (intLatticeGraph d).bondTheta p 0 :=
    (intLatticeGraph d).bondTheta_pos_of_bondCritProb_lt (connected_intLatticeGraph d) hp 0
  have hlow : ∀ n : ℕ, (intLatticeGraph d).bondTheta p 0 ≤
      ((intLatticeGraph d).bondMeasure p).real
        {ω | (n : ℕ∞) ≤ ENat.card ((intLatticeGraph d).bondCluster ω 0)} := fun n ↦ by
    rw [bondTheta_def]
    refine measureReal_mono fun ω hω ↦ ?_
    change (n : ℕ∞) ≤ ENat.card ↥((intLatticeGraph d).bondCluster ω 0)
    rw [ENat.card_coe_set_eq, hω.encard_eq]
    exact le_top
  have htend_arg : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * Real.exp (-c * (n : ℝ) ^ α))
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ) ^ α)))
        Filter.atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp htend_arg
    simpa only [neg_mul, mul_zero] using hexp.const_mul C
  have hle0 : (intLatticeGraph d).bondTheta p 0 ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ (hlow n).trans (hbound n))
  linarith

/-- Concrete interior supercritical witness in every dimension $d \ge 2$: at
$p = 3 / 4 \in (p_c, 1)$, the untruncated cluster volume tail fails stretched-exponential decay. -/
theorem exists_supercritical_not_bondCluster_tail_without_finite {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : unitInterval, (p : ℝ) < 1 ∧ (intLatticeGraph d).bondCritProb 0 < (p : ℝ) ∧
      ¬∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧
        ∀ n : ℕ,
          ((intLatticeGraph d).bondMeasure p).real
            {ω | (n : ℕ∞) ≤ ENat.card ((intLatticeGraph d).bondCluster ω 0)} ≤
              C * Real.exp (-c * (n : ℝ) ^ α) := by
  let p : unitInterval := ⟨3 / 4, by norm_num⟩
  have hp_gt : (intLatticeGraph d).bondCritProb 0 < (p : ℝ) :=
    lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half hd 0) (by norm_num [p])
  exact ⟨p, by norm_num [p], hp_gt, not_supercritical_bondCluster_tail_without_finite hp_gt⟩

/-- **Critical boundary sharpness at $d = 2, p = 1 / 2$**: at the planar critical threshold
$p = 1 / 2 = p_c^{\mathrm{bond}}(\mathbb{Z}^2, 0)$, the one-arm event
$\{\exists z \in \mathbb{Z}^2,\, \|z\|_1 \ge n \land 0 \leftrightarrow z\}$ admits no
stretched-exponential upper bound $C \exp(-c n^\alpha)$ ($C, c, \alpha > 0$), since its probability
is at least $1 / (2 n)$ for all $n \ge 1$. -/
theorem not_critical_planar_reachOutside_stretched_exp :
    ¬∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧
      ∀ n : ℕ, 1 ≤ n →
        ((intLatticeGraph 2).bondMeasure ⟨1 / 2, by norm_num⟩).real
          {ω | ∃ z : Fin 2 → ℤ, n ≤ intL1Norm z ∧
            ((intLatticeGraph 2).bondOpenGraph ω).Reachable 0 z} ≤
            C * Real.exp (-c * (n : ℝ) ^ α) := by
  rintro ⟨C, c, α, -, hc, hα, hbound⟩
  have hlow : ∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / 2 ≤ C * ((n : ℝ) * Real.exp (-c * (n : ℝ) ^ α)) := fun n hn ↦ by
    have h1 := half_le_mul_bondMeasure_real_intLatticeGraph_two_reachOutside hn
    have h2 := mul_le_mul_of_nonneg_left (hbound n hn) (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * (C * Real.exp (-c * (n : ℝ) ^ α)) =
      C * ((n : ℝ) * Real.exp (-c * (n : ℝ) ^ α)) by ring]
  have htend_u : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have htend_prod : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α))
      Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) c hc).comp htend_u
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα.ne', Real.rpow_one]
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * Real.exp (-c * (n : ℝ) ^ α)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htend_prod.const_mul C
  have hle0 : (1 : ℝ) / 2 ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hlow⟩)
  linarith

end StandardLeanAxiomsWitnessesAndSharpness

end PaperLib.SimpleGraph

