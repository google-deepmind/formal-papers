module

public import PaperLib.Analysis.Normed.Lp.TreeHaagerup
public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Discrete Haagerup Inequality for Sphere-Sum Operators on Rooted Trees

This module proves the discrete Haagerup `ℓ^p` inequality (`1 ≤ p ≤ ∞`) for sphere-sum operators
`(S_n f)(x) = ∑_{dist(x, y) = n} f(y)` on locally finite trees of bounded degree:

1. **Descendant shell geometry (`SimpleGraph.IsTree.descendantFinset`,
   `SimpleGraph.IsTree.disjoint_descendantFinset`,
   `SimpleGraph.IsTree.card_descendantFinset_mul_le`)**:
   confluent `(i, j)` decomposition of distance-`n` pairs and uniform shell-product bounds
   `|(desc(c, i))| * |(desc(c, n - i))| ≤ (d + 1)^2 * d^n`.
2. **`ℓ²` Haagerup bound (`SimpleGraph.IsTree.norm_sphereSumCLM_two_le`)**:
   `‖S_n‖_{ℓ² → ℓ²} ≤ (n + 1) * (d + 1) * d ^ (n / 2)`.
3. **Riesz–Thorin and duality interpolation
   (`SimpleGraph.IsTree.norm_sphereSumCLM_le_rpow_of_norm_two`,
   `SimpleGraph.IsTree.norm_sphereSumCLM_haagerup_le`)**:
   `‖S_n‖_{ℓ^p → ℓ^p} ≤ M ^ |2 / p - 1| * ((n + 1) * (d + 1) * d ^ (n / 2)) ^ (1 - |2 / p - 1|)`
   for all `1 ≤ p ≤ ∞`.
4. **Concrete witnesses (`SimpleGraph.norm_sphereSumCLM_hasse_int_le`,
   `SimpleGraph.norm_sphereSumCLM_homogeneousTree_two_le`)** on `SimpleGraph.hasse ℤ` and
   `SimpleGraph.homogeneousTree 2`.

## Main declarations

- `SimpleGraph.IsTree.descendantFinset`, `SimpleGraph.IsTree.mem_descendantFinset_iff`,
  `SimpleGraph.IsTree.disjoint_descendantFinset`, `SimpleGraph.IsTree.ancestorAtDist`,
  `SimpleGraph.IsTree.descendantFinset_zero`, `SimpleGraph.IsTree.descendantFinset_succ`,
  `SimpleGraph.IsTree.card_descendantFinset_le_of_pos`,
  `SimpleGraph.IsTree.card_descendantFinset_mul_le`.
- `SimpleGraph.IsTree.sphereSumCLM`, `SimpleGraph.IsTree.sphereSumCLM_apply`,
  `SimpleGraph.IsTree.norm_sphereSumCLM_le`, `SimpleGraph.IsTree.norm_sphereSumCLM_two_le`,
  `SimpleGraph.IsTree.norm_sphereSumCLM_le_rpow_of_norm_two`,
  `SimpleGraph.IsTree.norm_sphereSumCLM_haagerup_le`.
- `SimpleGraph.norm_sphereSumCLM_hasse_int_le`,
  `SimpleGraph.norm_sphereSumCLM_homogeneousTree_two_le`.

## References

* Enrico Casadio Tarabusi, Massimo A. Picardello, *Spherical functions and spectrum of the
  Laplacian on semi-homogeneous trees*, arXiv:2208.00910 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped ENNReal NNReal

namespace SimpleGraph

namespace IsTree

section SphereSum

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]

/-- The Finset of descendants of `c` at distance `m` below `c` in the tree `(G, o)`. -/
@[expose] noncomputable def descendantFinset (o c : V) (m : ℕ) : Finset V := by
  classical
  exact (hG.ballFinset o (G.dist o c + m)).filter fun x ↦ hG.IsAncestor o c x ∧ G.dist c x = m

/-- Membership characterization for `descendantFinset`. -/
@[simp]
theorem mem_descendantFinset_iff {o c x : V} {m : ℕ} :
    x ∈ hG.descendantFinset o c m ↔ hG.IsAncestor o c x ∧ G.dist c x = m := by
  classical
  simp only [descendantFinset, Finset.mem_filter, hG.mem_ballFinset_iff, vertexLength_def]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [← (hG.isAncestor_iff_dist_add_dist_eq).mp h.1, h.2]

/-- Descendant shells of distinct vertices at the same depth `m` are disjoint. -/
theorem disjoint_descendantFinset (o : V) {c₁ c₂ : V} (hc : c₁ ≠ c₂) (m : ℕ) :
    Disjoint (hG.descendantFinset o c₁ m) (hG.descendantFinset o c₂ m) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_descendantFinset_iff] at hx₁ hx₂
  apply hc
  refine hG.eq_of_isAncestor_of_dist_eq hx₁.1 hx₂.1 ?_
  have hd₁ : G.dist o c₁ + m = G.dist o x := by
    simpa [hx₁.2] using (hG.isAncestor_iff_dist_add_dist_eq).mp hx₁.1
  have hd₂ : G.dist o c₂ + m = G.dist o x := by
    simpa [hx₂.2] using (hG.isAncestor_iff_dist_add_dist_eq).mp hx₂.1
  omega

/-- The unique ancestor of `x` at distance `m` above `x` (returning `o` if `G.dist o x < m`). -/
@[expose] noncomputable def ancestorAtDist (o : V) (m : ℕ) (x : V) : V :=
  (hG.uniquePath o x).getVert (G.dist o x - m)

/-- At `m = 0`, `descendantFinset o c 0 = {c}`. -/
@[simp]
theorem descendantFinset_zero (o c : V) : hG.descendantFinset o c 0 = {c} := by
  ext x
  simp only [mem_descendantFinset_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨hG.isAncestor_refl o x, dist_self⟩⟩
  have hd : G.dist o c + 0 = G.dist o x := by
    simpa [h.2] using (hG.isAncestor_iff_dist_add_dist_eq).mp h.1
  exact (hG.eq_of_isAncestor_of_dist_eq h.1 (hG.isAncestor_refl o x) (by omega)).symm

/-- Inductive step for `descendantFinset o c (m + 1)` as disjoint union of `childrenFinset`. -/
theorem descendantFinset_succ [DecidableEq V] (o c : V) (m : ℕ) :
    hG.descendantFinset o c (m + 1) =
      (hG.descendantFinset o c m).biUnion (hG.childrenFinset o) := by
  ext x
  simp only [mem_descendantFinset_iff, Finset.mem_biUnion, hG.mem_childrenFinset_iff]
  constructor
  · rintro ⟨hanc, hdist⟩
    have hx_ne_c : x ≠ c := by rintro rfl; simp at hdist
    have hx_ne_o : x ≠ o := by
      rintro rfl
      exact hx_ne_c ((hG.isAncestor_root_iff).mp hanc).symm
    refine ⟨hG.treeParent o x, ⟨?_, ?_⟩, hG.isChild_treeParent hx_ne_o⟩
    · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne_o).mp hanc with rfl | h'
      · exact (hx_ne_c rfl).elim
      · exact h'
    · have hd1 : G.dist o (hG.treeParent o x) + 1 = G.dist o x := by
        simpa [vertexLength_def] using hG.vertexLength_treeParent_add_one hx_ne_o
      have hd2 : G.dist o c + (m + 1) = G.dist o x := by
        simpa [hdist] using (hG.isAncestor_iff_dist_add_dist_eq).mp hanc
      have hd3 : G.dist o c + G.dist c (hG.treeParent o x) = G.dist o (hG.treeParent o x) := by
        refine (hG.isAncestor_iff_dist_add_dist_eq).mp ?_
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne_o).mp hanc with rfl | h'
        · exact (hx_ne_c rfl).elim
        · exact h'
      omega
  · rintro ⟨u, ⟨hanc, hdist⟩, hchild⟩
    refine ⟨hG.isAncestor_trans hanc hchild.isAncestor, ?_⟩
    have hd1 : G.dist o x = G.dist o u + 1 := by
      simpa [vertexLength_def] using hchild.vertexLength_eq
    have hd2 : G.dist o c + m = G.dist o u := by
      simpa [hdist] using (hG.isAncestor_iff_dist_add_dist_eq).mp hanc
    have hd3 : G.dist o c + G.dist c x = G.dist o x :=
      (hG.isAncestor_iff_dist_add_dist_eq).mp (hG.isAncestor_trans hanc hchild.isAncestor)
    omega

/-- Cardinality bound `(hG.childrenFinset o v).card ≤ d + 1` under `G.degree v ≤ d + 1`. -/
theorem card_childrenFinset_le_of_degree_le (o v : V) {d : ℕ} (hdeg : G.degree v ≤ d + 1) :
    (hG.childrenFinset o v).card ≤ d + 1 := by
  classical
  calc (hG.childrenFinset o v).card
      ≤ (G.neighborFinset v).card := Finset.card_le_card fun w hw ↦ by
        rw [mem_neighborFinset]
        exact ((hG.mem_childrenFinset_iff).mp hw).adj
    _ = G.degree v := rfl
    _ ≤ d + 1 := hdeg

/-- Cardinality bound `(hG.childrenFinset o v).card ≤ d` for `v ≠ o` under `G.degree v ≤ d + 1`. -/
theorem card_childrenFinset_le_of_ne_root (o : V) {v : V} (hv : v ≠ o) {d : ℕ}
    (hdeg : G.degree v ≤ d + 1) :
    (hG.childrenFinset o v).card ≤ d := by
  classical
  have hp_mem : hG.treeParent o v ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]
    exact (hG.adj_treeParent hv).symm
  have hsub : hG.childrenFinset o v ⊆ (G.neighborFinset v).erase (hG.treeParent o v) := by
    intro w hw
    rw [Finset.mem_erase, mem_neighborFinset]
    have hch := (hG.mem_childrenFinset_iff).mp hw
    refine ⟨fun heq ↦ ?_, hch.adj⟩
    have hd1 : G.dist o w = G.dist o v + 1 := by
      simpa [vertexLength_def] using hch.vertexLength_eq
    have hd2 : G.dist o (hG.treeParent o v) + 1 = G.dist o v := by
      simpa [vertexLength_def] using hG.vertexLength_treeParent_add_one hv
    rw [heq] at hd1
    omega
  calc (hG.childrenFinset o v).card
      ≤ ((G.neighborFinset v).erase (hG.treeParent o v)).card := Finset.card_le_card hsub
    _ = G.degree v - 1 := by rw [Finset.card_erase_of_mem hp_mem]; rfl
    _ ≤ d := by omega

/-- Refined cardinality bound for `m ≥ 1`:
`(hG.descendantFinset o c m).card ≤ (d + 1) * d ^ (m - 1)`. -/
theorem card_descendantFinset_le_of_pos (o c : V) {m : ℕ} (hm : 0 < m) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) :
    (hG.descendantFinset o c m).card ≤ (d + 1) * d ^ (m - 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one]
  induction k with
  | zero =>
    rw [descendantFinset_succ, descendantFinset_zero, Finset.singleton_biUnion, pow_zero, mul_one]
    exact hG.card_childrenFinset_le_of_degree_le o c (hdeg c)
  | succ k ih =>
    rw [descendantFinset_succ]
    have hne : ∀ u ∈ hG.descendantFinset o c (k + 1), u ≠ o := by
      intro u hu hroot
      rw [mem_descendantFinset_iff] at hu
      have hd : G.dist o c + (k + 1) = G.dist o u := by
        simpa [hu.2] using (hG.isAncestor_iff_dist_add_dist_eq).mp hu.1
      rw [hroot, dist_self] at hd
      omega
    calc ((hG.descendantFinset o c (k + 1)).biUnion (hG.childrenFinset o)).card
        ≤ ∑ u ∈ hG.descendantFinset o c (k + 1), (hG.childrenFinset o u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ hG.descendantFinset o c (k + 1), d :=
          Finset.sum_le_sum fun u hu ↦
            hG.card_childrenFinset_le_of_ne_root o (hne u hu) (hdeg u)
      _ = (hG.descendantFinset o c (k + 1)).card * d := by simp
      _ ≤ ((d + 1) * d ^ k) * d := Nat.mul_le_mul_right d (ih (Nat.succ_pos k))
      _ = (d + 1) * d ^ (k + 1) := by rw [pow_succ, mul_assoc]

/-- Pairwise product bound on descendant-shell sizes for `i + j = n` and `1 ≤ d`:
`(desc(c, i)).card * (desc(c, j)).card ≤ (d + 1) ^ 2 * d ^ n`. -/
theorem card_descendantFinset_mul_le (o c : V) {i j n : ℕ} (hij : i + j = n) {d : ℕ}
    (hd1 : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    (hG.descendantFinset o c i).card * (hG.descendantFinset o c j).card ≤ (d + 1) ^ 2 * d ^ n := by
  have hd_pos : 0 < d := by omega
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · have hn0 : n = 0 := by omega
      rw [hn0, descendantFinset_zero, Finset.card_singleton, one_mul, pow_zero, mul_one]
      exact Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
    · calc (hG.descendantFinset o c 0).card * (hG.descendantFinset o c j).card
          = (hG.descendantFinset o c j).card := by
            rw [descendantFinset_zero, Finset.card_singleton, one_mul]
        _ ≤ (d + 1) * d ^ (j - 1) :=
            hG.card_descendantFinset_le_of_pos o c (Nat.pos_of_ne_zero hj) hdeg
        _ ≤ (d + 1) * ((d + 1) * d ^ (j - 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
        _ ≤ (d + 1) ^ 2 * d ^ n := by
            rw [sq, mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hd_pos (by omega)))
  · rcases eq_or_ne j 0 with rfl | hj
    · calc (hG.descendantFinset o c i).card * (hG.descendantFinset o c 0).card
          = (hG.descendantFinset o c i).card := by
            rw [descendantFinset_zero, Finset.card_singleton, mul_one]
        _ ≤ (d + 1) * d ^ (i - 1) :=
            hG.card_descendantFinset_le_of_pos o c (Nat.pos_of_ne_zero hi) hdeg
        _ ≤ (d + 1) * ((d + 1) * d ^ (i - 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
        _ ≤ (d + 1) ^ 2 * d ^ n := by
            rw [sq, mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hd_pos (by omega)))
    · have hi' := hG.card_descendantFinset_le_of_pos o c (Nat.pos_of_ne_zero hi) hdeg
      have hj' := hG.card_descendantFinset_le_of_pos o c (Nat.pos_of_ne_zero hj) hdeg
      calc (hG.descendantFinset o c i).card * (hG.descendantFinset o c j).card
          ≤ ((d + 1) * d ^ (i - 1)) * ((d + 1) * d ^ (j - 1)) := Nat.mul_le_mul hi' hj'
        _ = (d + 1) ^ 2 * d ^ ((i - 1) + (j - 1)) := by
            rw [pow_add, sq]
            ring
        _ ≤ (d + 1) ^ 2 * d ^ n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd_pos (by omega))

/-- The sphere-sum operator `(S_n f)(x) = ∑_{dist(x, y) = n} f(y)` on `lp (fun _ : V ↦ ℂ) p`. -/
@[expose] noncomputable def sphereSumCLM (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ}
    (hM : ∀ x, (hG.levelFinset x n).card ≤ M) :
    lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p := by
  classical
  refine lp.boundedKernelCLM (fun x y ↦ if G.dist x y = n then (1 : ℂ) else 0) p
    (Nat.cast_nonneg M) (Nat.cast_nonneg M) (fun x ↦ ?_) (fun y ↦ ?_)
  · refine ⟨summable_of_ne_finset_zero (s := hG.levelFinset x n) fun z hz ↦ ?_, ?_⟩
    · have hne : G.dist x z ≠ n := fun h ↦ hz (hG.mem_levelFinset_iff.mpr h)
      simp [hne]
    · rw [tsum_eq_sum (s := hG.levelFinset x n) fun z hz ↦ ?_]
      · have hsum1 : ∑ z ∈ hG.levelFinset x n, ‖if G.dist x z = n then (1 : ℂ) else 0‖ =
            ((hG.levelFinset x n).card : ℝ) := by
          calc ∑ z ∈ hG.levelFinset x n, ‖if G.dist x z = n then (1 : ℂ) else 0‖
              = ∑ _z ∈ hG.levelFinset x n, (1 : ℝ) :=
                Finset.sum_congr rfl fun z hz ↦ by simp [hG.mem_levelFinset_iff.mp hz]
            _ = ((hG.levelFinset x n).card : ℝ) := by simp
        rw [hsum1]
        exact Nat.cast_le.mpr (hM x)
      · have hne : G.dist x z ≠ n := fun h ↦ hz (hG.mem_levelFinset_iff.mpr h)
        simp [hne]
  · refine ⟨summable_of_ne_finset_zero (s := hG.levelFinset y n) fun z hz ↦ ?_, ?_⟩
    · have hne : G.dist z y ≠ n := fun h ↦
        hz (hG.mem_levelFinset_iff.mpr (by rwa [G.dist_comm]))
      simp [hne]
    · rw [tsum_eq_sum (s := hG.levelFinset y n) fun z hz ↦ ?_]
      · have hsum1 : ∑ z ∈ hG.levelFinset y n, ‖if G.dist z y = n then (1 : ℂ) else 0‖ =
            ((hG.levelFinset y n).card : ℝ) := by
          calc ∑ z ∈ hG.levelFinset y n, ‖if G.dist z y = n then (1 : ℂ) else 0‖
              = ∑ _z ∈ hG.levelFinset y n, (1 : ℝ) :=
                Finset.sum_congr rfl fun z hz ↦ by
                  have hzy : G.dist z y = n := by
                    rw [G.dist_comm]
                    exact hG.mem_levelFinset_iff.mp hz
                  simp [hzy]
            _ = ((hG.levelFinset y n).card : ℝ) := by simp
        rw [hsum1]
        exact Nat.cast_le.mpr (hM y)
      · have hne : G.dist z y ≠ n := fun h ↦
          hz (hG.mem_levelFinset_iff.mpr (by rwa [G.dist_comm]))
        simp [hne]

/-- Pointwise evaluation of `sphereSumCLM`. -/
@[simp, grind =]
theorem sphereSumCLM_apply (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ}
    (hM : ∀ x, (hG.levelFinset x n).card ≤ M)
    (f : lp (fun _ : V ↦ ℂ) p) (x : V) :
    hG.sphereSumCLM n p hM f x = ∑ y ∈ hG.levelFinset x n, f y := by
  classical
  change ∑' y, (if G.dist x y = n then (1 : ℂ) else 0) * f y = ∑ y ∈ hG.levelFinset x n, f y
  rw [tsum_eq_sum (s := hG.levelFinset x n) fun y hy ↦ ?_]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [hG.mem_levelFinset_iff.mp hy]
  · have hne : G.dist x y ≠ n := fun h ↦ hy (hG.mem_levelFinset_iff.mpr h)
    simp [hne]

/-- Uniform `ℓ^p` operator norm bound `‖sphereSumCLM n p hM‖ ≤ M`. -/
theorem norm_sphereSumCLM_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ}
    (hM : ∀ x, (hG.levelFinset x n).card ≤ M) :
    ‖hG.sphereSumCLM n p hM‖ ≤ M := by
  have h : ‖hG.sphereSumCLM n p hM‖ ≤ (M : ℝ) ^ (1 - 1 / p.toReal) * (M : ℝ) ^ (1 / p.toReal) :=
    lp.norm_boundedKernelCLM_le (fun x y : V ↦ if G.dist x y = n then (1 : ℂ) else 0) p
      (Nat.cast_nonneg M) (Nat.cast_nonneg M) _ _
  have hexp1 : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · have h1p : (1 : ℝ) ≤ p.toReal := by
        have hle := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr
          (Fact.out : (1 : ℝ≥0∞) ≤ p)
        simpa using hle
      have hdiv : 1 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr h1p
      linarith
  have hrpow : (M : ℝ) ^ (1 - 1 / p.toReal) * (M : ℝ) ^ (1 / p.toReal) = M := by
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg M) hexp1 (by positivity),
      sub_add_cancel, Real.rpow_one]
  exact h.trans_eq hrpow

/-- **Tree Haagerup `ℓ²` bound**: on a tree of maximum degree at most `d + 1` (`1 ≤ d`),
`‖S_n‖_{ℓ² → ℓ²} ≤ (n + 1) * (d + 1) * d ^ (n / 2)`. -/
theorem norm_sphereSumCLM_two_le (o : V) (n : ℕ) {d M : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hM : ∀ x, (hG.levelFinset x n).card ≤ M) :
    ‖hG.sphereSumCLM n 2 hM‖ ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have hconst_nonneg : 0 ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hconst_nonneg fun f ↦ ?_
  let T := hG.sphereSumCLM n 2 hM
  change ‖T f‖ ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖f‖
  have hnorm_eq : ‖T f‖ ^ 2 = ‖inner ℂ (T f) (T f)‖ := by
    simp [inner_self_eq_norm_sq_to_K]
  suffices hinner : ∀ g : lp (fun _ : V ↦ ℂ) 2,
      ‖inner ℂ g (T f)‖ ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ by
    rcases eq_or_ne ‖T f‖ 0 with h0 | hpos
    · rw [h0]; positivity
    · have h1 := hinner (T f)
      rw [← hnorm_eq] at h1
      have htf_pos : 0 < ‖T f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpos)
      refine le_of_mul_le_mul_left ?_ htf_pos
      calc ‖T f‖ * ‖T f‖ = ‖T f‖ ^ 2 := (sq _).symm
        _ ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖T f‖ * ‖f‖ := h1
        _ = ‖T f‖ * ((n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖f‖) := by ring
  intro g
  have hinner_tsum : inner ℂ g (T f) = ∑' x : V, T f x * starRingEnd ℂ (g x) := by
    rw [lp.inner_eq_tsum]
    rfl
  have hsum_pair : Summable fun x : V ↦ ‖T f x * starRingEnd ℂ (g x)‖ := by
    simpa only [norm_mul, starRingEnd_apply, norm_star] using
      lp.summable_mul (by norm_num [Real.holderConjugate_iff]) (T f) g
  have hshell_sq : ∀ (m : ℕ) (u : lp (fun _ : V ↦ ℂ) 2),
      Summable (fun c : V ↦ ∑ x ∈ hG.descendantFinset o c m, ‖u x‖ ^ 2) ∧
        (∑' c : V, ∑ x ∈ hG.descendantFinset o c m, ‖u x‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    intro m u
    have hu2 : Summable fun x : V ↦ ‖u x‖ ^ 2 := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp u)
    have hfin_le : ∀ F : Finset V,
        (∑ c ∈ F, ∑ x ∈ hG.descendantFinset o c m, ‖u x‖ ^ 2) ≤ ‖u‖ ^ 2 := by
      intro F
      rw [← Finset.sum_biUnion fun c₁ _ c₂ _ hne ↦ hG.disjoint_descendantFinset o hne m]
      exact (hu2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
        (by simpa using
          (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (f := u)).symm)
    refine ⟨summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfin_le, ?_⟩
    exact Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfin_le
  have hsplit_i : ∀ i ∈ Finset.range (n + 1),
      Summable (fun c : V ↦
        (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
          (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ∧
      (∑' c : V,
        (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
          (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ≤
        (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let j := n - i
    have hij : i + j = n := Nat.add_sub_of_le hi_le
    let C0 : ℝ := (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2)
    have hC0_sq : ∀ c : V,
        ((hG.descendantFinset o c i).card : ℝ) * ((hG.descendantFinset o c j).card : ℝ) ≤
          C0 ^ 2 := by
      intro c
      have hcard := Nat.cast_le (α := ℝ).mpr (hG.card_descendantFinset_mul_le o c hij hd1 hdeg)
      push_cast at hcard
      refine hcard.trans (le_of_eq ?_)
      dsimp [C0]
      rw [mul_pow, ← Real.rpow_natCast (d : ℝ) n,
        ← Real.rpow_natCast ((d : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num
    have hterm_c : ∀ c : V,
        (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖) ≤
          C0 * Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
            Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
      intro c
      have hcs1 : ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ≤
          Real.sqrt ((hG.descendantFinset o c i).card : ℝ) *
            Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (hG.descendantFinset o c i)
          (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖g x‖)
      have hcs2 : ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ≤
          Real.sqrt ((hG.descendantFinset o c j).card : ℝ) *
            Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (hG.descendantFinset o c j)
          (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖f y‖)
      calc (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖)
          ≤ (Real.sqrt ((hG.descendantFinset o c i).card : ℝ) *
              Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2)) *
            (Real.sqrt ((hG.descendantFinset o c j).card : ℝ) *
              Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) :=
            mul_le_mul hcs1 hcs2 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = Real.sqrt (((hG.descendantFinset o c i).card : ℝ) *
              ((hG.descendantFinset o c j).card : ℝ)) *
            Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
            Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
        _ ≤ C0 * Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
            Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                ((Real.sqrt_le_sqrt (hC0_sq c)).trans_eq (Real.sqrt_sq (by positivity)))
                (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hg_sh := hshell_sq i g
    have hf_sh := hshell_sq j f
    have hprod_sum : Summable fun c : V ↦
        C0 * Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
          Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
      have hdom : Summable fun c : V ↦
          C0 * ((∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
            (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) :=
        (hg_sh.1.add hf_sh.1).mul_left C0
      refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun c ↦ ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha : 0 ≤ Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) := Real.sqrt_nonneg _
      have hb : 0 ≤ Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) ^ 2 +
          Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) ^ 2 =
          (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
            (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      nlinarith [sq_nonneg (Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) -
        Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2))]
    have hsumm_c : Summable fun c : V ↦
        (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖) :=
      hprod_sum.of_nonneg_of_le (fun _ ↦ by positivity) hterm_c
    refine ⟨hsumm_c, ?_⟩
    rcases eq_or_ne ‖g‖ 0 with hg0 | hgpos
    · have hg_zero : ∀ c : V, ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ = 0 := by
        intro c
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g x
        rw [hg0] at hle
        exact le_antisymm hle (norm_nonneg _)
      simp only [hg_zero, zero_mul, tsum_zero]
      positivity
    rcases eq_or_ne ‖f‖ 0 with hf0 | hfpos
    · have hf_zero : ∀ c : V, ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ = 0 := by
        intro c
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f y
        rw [hf0] at hle
        exact le_antisymm hle (norm_nonneg _)
      simp only [j, hf_zero, mul_zero, tsum_zero]
      positivity
    have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hgpos)
    have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hfpos)
    have hdom2 : Summable fun c : V ↦
        C0 * ((‖f‖ / (2 * ‖g‖)) * (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
          (‖g‖ / (2 * ‖f‖)) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) :=
      ((hg_sh.1.mul_left _).add (hf_sh.1.mul_left _)).mul_left C0
    calc ∑' c : V, (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
          (∑ y ∈ hG.descendantFinset o c j, ‖f y‖)
        ≤ ∑' c : V, C0 * Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
            Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) :=
          hsumm_c.tsum_le_tsum hterm_c hprod_sum
      _ ≤ ∑' c : V, C0 * ((‖f‖ / (2 * ‖g‖)) * (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
            (‖g‖ / (2 * ‖f‖)) * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) := by
          refine hprod_sum.tsum_le_tsum (fun c ↦ ?_) hdom2
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 0 ≤ (‖f‖ * Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) -
              ‖g‖ * Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) ^ 2 := sq_nonneg _
          have hsq1 : Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) ^ 2 =
              ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hsq2 : Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) ^ 2 =
              ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have h2 : 2 * ‖g‖ * ‖f‖ *
              (Real.sqrt (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) *
                Real.sqrt (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) ≤
              ‖f‖ ^ 2 * (∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
                ‖g‖ ^ 2 * (∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2) := by
            nlinarith
          have hpos_gf : 0 < 2 * ‖g‖ * ‖f‖ := by positivity
          rw [← mul_le_mul_iff_right₀ hpos_gf]
          convert h2 using 1; field_simp
      _ = C0 * ((‖f‖ / (2 * ‖g‖)) * (∑' c : V, ∑ x ∈ hG.descendantFinset o c i, ‖g x‖ ^ 2) +
            (‖g‖ / (2 * ‖f‖)) * (∑' c : V, ∑ y ∈ hG.descendantFinset o c j, ‖f y‖ ^ 2)) := by
          rw [tsum_mul_left, (hg_sh.1.mul_left _).tsum_add (hf_sh.1.mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ ≤ C0 * ((‖f‖ / (2 * ‖g‖)) * ‖g‖ ^ 2 + (‖g‖ / (2 * ‖f‖)) * ‖f‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hg_sh.2 (by positivity))
            (mul_le_mul_of_nonneg_left hf_sh.2 (by positivity))) (by positivity)
      _ = C0 * ‖g‖ * ‖f‖ := by field_simp; ring
  have hsum_biUnion_nat : ∀ (s : Finset ℕ) (t : ℕ → Finset (V × V))
      (φ : V × V → ℝ), (∀ x, 0 ≤ φ x) →
      (∑ x ∈ s.biUnion t, φ x) ≤ ∑ i ∈ s, ∑ x ∈ t i, φ x := by
    intro s t φ hφ
    have h1 : (∑ i ∈ s, ∑ x ∈ t i, φ x) =
        ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      calc ∑ x ∈ t i, φ x
          = ∑ x ∈ t i, if x ∈ t i then φ x else 0 :=
            Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        _ = ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 :=
            Finset.sum_subset (Finset.subset_biUnion_of_mem t hi)
              fun x _ hx ↦ by simp [hx]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases Finset.mem_biUnion.mp hx with ⟨i₀, hi₀, hxi₀⟩
    calc φ x = ∑ i ∈ ({i₀} : Finset ℕ), if x ∈ t i then φ x else 0 := by simp [hxi₀]
      _ ≤ ∑ i ∈ s, if x ∈ t i then φ x else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi₀)
          fun i _ _ ↦ by split_ifs <;> [exact hφ x; exact le_rfl]
  have hsum_biUnion_vert : ∀ (s : Finset V) (t : V → Finset (V × V))
      (φ : V × V → ℝ), (∀ x, 0 ≤ φ x) →
      (∑ x ∈ s.biUnion t, φ x) ≤ ∑ i ∈ s, ∑ x ∈ t i, φ x := by
    intro s t φ hφ
    have h1 : (∑ i ∈ s, ∑ x ∈ t i, φ x) =
        ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      calc ∑ x ∈ t i, φ x
          = ∑ x ∈ t i, if x ∈ t i then φ x else 0 :=
            Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        _ = ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 :=
            Finset.sum_subset (Finset.subset_biUnion_of_mem t hi)
              fun x _ hx ↦ by simp [hx]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rcases Finset.mem_biUnion.mp hx with ⟨i₀, hi₀, hxi₀⟩
    calc φ x = ∑ i ∈ ({i₀} : Finset V), if x ∈ t i then φ x else 0 := by simp [hxi₀]
      _ ≤ ∑ i ∈ s, if x ∈ t i then φ x else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi₀)
          fun i _ _ ↦ by split_ifs <;> [exact hφ x; exact le_rfl]
  have hfin_pair : ∀ F : Finset V,
      (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖) ≤
        ∑ i ∈ Finset.range (n + 1), ∑' c : V,
          (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
            (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) := by
    intro F
    let P : Finset (V × V) := F.biUnion fun x ↦ (hG.levelFinset x n).image fun y ↦ (x, y)
    have hP_sum : (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖) =
        ∑ p ∈ P, ‖g p.1‖ * ‖f p.2‖ := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_image]
        intro y₁ _ y₂ _ h12
        exact (Prod.mk.inj h12).2
      · intro x₁ _ x₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨y₂, _, h12⟩
        exact hne (Prod.mk.inj h12).1.symm
    let C : Finset V := P.image fun p ↦ hG.confluent o p.1 p.2
    let t₂ : V → ℕ → Finset (V × V) := fun c i ↦
      (hG.descendantFinset o c i) ×ˢ (hG.descendantFinset o c (n - i))
    let t₁ : ℕ → Finset (V × V) := fun i ↦ C.biUnion fun c ↦ t₂ c i
    have hP_sub : P ⊆ (Finset.range (n + 1)).biUnion t₁ := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨x, hxF, hyp⟩
      rcases Finset.mem_image.mp hyp with ⟨y, hyL, rfl⟩
      rw [hG.mem_levelFinset_iff] at hyL
      have hdist_eq := hG.dist_eq_dist_confluent_add o x y
      rw [hyL, G.dist_comm] at hdist_eq
      set c := hG.confluent o x y
      set i := G.dist c x
      have hi_le : i ≤ n := by omega
      have hni : n - i = G.dist c y := by omega
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le), Finset.mem_biUnion.mpr ?_⟩
      refine ⟨c, Finset.mem_image_of_mem _ hp, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact hG.mem_descendantFinset_iff.mpr ⟨hG.confluent_isAncestor_left o x y, rfl⟩
      · exact hG.mem_descendantFinset_iff.mpr ⟨hG.confluent_isAncestor_right o x y, hni.symm⟩
    let φ : V × V → ℝ := fun p ↦ ‖g p.1‖ * ‖f p.2‖
    have hφ_nonneg : ∀ p : V × V, 0 ≤ φ p := fun _ ↦ by positivity
    calc (∑ x ∈ F, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖)
        = ∑ p ∈ P, φ p := hP_sum
      _ ≤ ∑ p ∈ (Finset.range (n + 1)).biUnion t₁, φ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ hφ_nonneg _
      _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ c ∈ C, ∑ p ∈ t₂ c i, φ p := by
          refine (hsum_biUnion_nat (Finset.range (n + 1)) t₁ φ hφ_nonneg).trans ?_
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [t₁]
          exact hsum_biUnion_vert C (fun c ↦ t₂ c i) φ hφ_nonneg
      _ = ∑ i ∈ Finset.range (n + 1), ∑ c ∈ C,
            (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
              (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp [t₂, φ]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ∑' c : V,
            (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
              (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (hsplit_i i hi).1.sum_le_tsum C fun _ _ ↦ by positivity
  have hRHS_le : (∑ i ∈ Finset.range (n + 1), ∑' c : V,
      (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
        (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖)) ≤
      (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ := by
    calc (∑ i ∈ Finset.range (n + 1), ∑' c : V,
          (∑ x ∈ hG.descendantFinset o c i, ‖g x‖) *
            (∑ y ∈ hG.descendantFinset o c (n - i), ‖f y‖))
        ≤ ∑ _i ∈ Finset.range (n + 1), (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ :=
          Finset.sum_le_sum fun i hi ↦ (hsplit_i i hi).2
      _ = (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hLHS_summ : Summable fun x : V ↦ ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun F ↦ (hfin_pair F).trans hRHS_le
  have hLHS_tsum : (∑' x : V, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖) ≤
      (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ :=
    Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      fun F ↦ (hfin_pair F).trans hRHS_le
  rw [hinner_tsum]
  calc ‖∑' x : V, T f x * starRingEnd ℂ (g x)‖
      ≤ ∑' x : V, ‖T f x * starRingEnd ℂ (g x)‖ := norm_tsum_le_tsum_norm hsum_pair
    _ ≤ ∑' x : V, ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ := by
        refine hsum_pair.tsum_le_tsum (fun x ↦ ?_) hLHS_summ
        rw [norm_mul, starRingEnd_apply, norm_star, sphereSumCLM_apply]
        calc ‖∑ y ∈ hG.levelFinset x n, f y‖ * ‖g x‖
            ≤ (∑ y ∈ hG.levelFinset x n, ‖f y‖) * ‖g x‖ :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ y ∈ hG.levelFinset x n, ‖g x‖ * ‖f y‖ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    _ ≤ (n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2) * ‖g‖ * ‖f‖ := hLHS_tsum

/-- Riesz–Thorin + duality interpolation for `sphereSumCLM` across all `1 ≤ p ≤ ∞`:
given `‖S_n‖_{ℓ¹ → ℓ¹} ≤ M` and `‖S_n‖_{ℓ² → ℓ²} ≤ M₂`, we have
`‖S_n‖_{ℓ^p → ℓ^p} ≤ M ^ |2 / p - 1| * M₂ ^ (1 - |2 / p - 1|)`. -/
theorem norm_sphereSumCLM_le_rpow_of_norm_two (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ}
    (hM : ∀ x, (hG.levelFinset x n).card ≤ M) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (h2 : ‖hG.sphereSumCLM n 2 hM‖ ≤ M₂) :
    ‖hG.sphereSumCLM n p hM‖ ≤
      (M : ℝ) ^ |2 / p.toReal - 1| * M₂ ^ (1 - |2 / p.toReal - 1|) := by
  classical
  have : Countable V := hG.countable_of_locallyFinite
  have hM₁ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h_one_two : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], (1 : ℝ≥0∞) < r → r < 2 →
      ‖hG.sphereSumCLM n r hM‖ ≤
        (M : ℝ) ^ (2 / r.toReal - 1) * M₂ ^ (2 - 2 / r.toReal) := by
    intro r _ h1r hr2
    have hrtop : r ≠ ∞ := (hr2.trans (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
    have hr0 : r ≠ 0 := (zero_lt_one.trans h1r).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    have hr_gt1 : 1 < r.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrtop).mpr h1r
      simpa using this
    have hr_lt2 : r.toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hrtop (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hr2
      simpa using this
    rcases eq_or_ne M 0 with rfl | hMpos
    · have hzero_M : ∀ x, hG.levelFinset x n = ∅ := fun x ↦
        Finset.card_eq_zero.mp (Nat.le_zero.mp (hM x))
      have hT0 : hG.sphereSumCLM n r hM = 0 := by
        ext f x
        simp [hzero_M x]
      rw [hT0, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg 0) _) (Real.rpow_nonneg hM₂ _)
    let θ : ℝ := 2 * (1 - 1 / r.toReal)
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have : 1 / r.toReal < 1 := (div_lt_one hr_pos).mpr hr_gt1
        dsimp [θ]; linarith
      · have : 1 / 2 < 1 / r.toReal := one_div_lt_one_div_of_lt hr_pos hr_lt2
        dsimp [θ]; linarith
    have h1θ : 1 - θ = 2 / r.toReal - 1 := by dsimp [θ]; ring
    have hθ_eq : θ = 2 - 2 / r.toReal := by dsimp [θ]; ring
    have hinterp : r⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have h1 : r⁻¹ = ENNReal.ofReal r.toReal⁻¹ := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hrtop]
        exact (ENNReal.ofReal_inv_of_pos hr_pos).symm
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      have hnonneg2 : 0 ≤ θ * (2 : ℝ)⁻¹ := mul_nonneg (le_of_lt hθ_mem.1) (by positivity)
      rw [h1, h2, inv_one, mul_one, ← ENNReal.ofReal_mul (le_of_lt hθ_mem.1),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hθ_mem.2.le) hnonneg2]
      congr 1
      dsimp [θ]
      field_simp
      ring
    let mV : MeasurableSpace V := ⊤
    have : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let U : MeasureTheory.SimpleFunc V ℂ →ₗ[ℂ]
        (V →ₘ[(MeasureTheory.Measure.count : MeasureTheory.Measure V)] ℂ) :=
      { toFun := fun s ↦ MeasureTheory.AEEqFun.mk (fun x ↦ ∑ y ∈ hG.levelFinset x n, s y)
          (Measurable.aestronglyMeasurable fun _ _ ↦ trivial)
        map_add' := fun s₁ s₂ ↦ by
          rw [MeasureTheory.AEEqFun.mk_add_mk]
          refine congrArg (fun φ : V → ℂ ↦
            MeasureTheory.AEEqFun.mk φ (Measurable.aestronglyMeasurable fun _ _ ↦ trivial)) ?_
          funext x
          simp [add_apply, Finset.sum_add_distrib]
        map_smul' := fun c s ↦ by
          rw [MeasureTheory.AEEqFun.smul_mk]
          refine congrArg (fun φ : V → ℂ ↦
            MeasureTheory.AEEqFun.mk φ (Measurable.aestronglyMeasurable fun _ _ ↦ trivial)) ?_
          funext x
          simp [smul_apply, Finset.mul_sum] }
    let μ : MeasureTheory.Measure V := MeasureTheory.Measure.count
    let M₁nn : ℝ≥0 := ⟨(M : ℝ), hM₁⟩
    let M₂nn : ℝ≥0 := ⟨M₂, hM₂⟩
    have hM₁_ne : M₁nn ≠ 0 := ne_of_apply_ne NNReal.toReal (Nat.cast_ne_zero.mpr hMpos)
    have h0 : ∀ s : MeasureTheory.SimpleFunc V ℂ,
        MeasureTheory.eLpNorm (U s) 1 μ ≤ M₁nn * MeasureTheory.eLpNorm s 1 μ := by
      intro s
      rcases eq_or_ne (MeasureTheory.eLpNorm s 1 μ) ∞ with hinf | hfin
      · rw [hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hM₁_ne)]
        exact le_top
      · have hs_mem : Memℓp (⇑s) 1 :=
          (MeasureTheory.memℓp_iff_eLpNorm_count_lt_top one_ne_zero).mpr
            (lt_top_iff_ne_top.mpr hfin)
        let slp : lp (fun _ : V ↦ ℂ) 1 := ⟨⇑s, hs_mem⟩
        have hae : (U s : V →ₘ[μ] ℂ) =ᵐ[μ] ⇑(hG.sphereSumCLM n 1 hM slp) :=
          (MeasureTheory.AEEqFun.coeFn_mk _ _).trans <| Filter.Eventually.of_forall fun x ↦ by
            simp [slp]
        change MeasureTheory.eLpNorm (U s) 1 MeasureTheory.Measure.count ≤
          M₁nn * MeasureTheory.eLpNorm (⇑slp) 1 MeasureTheory.Measure.count
        rw [MeasureTheory.eLpNorm_congr_ae hae, lp.eLpNorm_count, lp.eLpNorm_count]
        have hnorm1 : ‖hG.sphereSumCLM n 1 hM‖ ≤ (M₁nn : ℝ) :=
          hG.norm_sphereSumCLM_le n 1 hM
        calc (‖hG.sphereSumCLM n 1 hM slp‖ₑ : ℝ≥0∞)
            ≤ ENNReal.ofReal (M₁nn * ‖slp‖) := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hG.sphereSumCLM n 1 hM).le_opNorm slp |>.trans
                (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg slp)))
          _ = M₁nn * ‖slp‖ₑ := by
              rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
                ← ofReal_norm]
    have h1 : ∀ s : MeasureTheory.SimpleFunc V ℂ,
        MeasureTheory.eLpNorm (U s) 2 μ ≤ M₂nn * MeasureTheory.eLpNorm s 2 μ := by
      intro s
      rcases eq_or_ne (MeasureTheory.eLpNorm s 2 μ) ∞ with hinf | hfin
      · rcases eq_or_ne M₂nn 0 with hM₂0 | hM₂pos
        · have hM₂_zero : M₂ = 0 := congrArg NNReal.toReal hM₂0
          have hT20 : hG.sphereSumCLM n 2 hM = 0 := by
            rw [hM₂_zero] at h2
            exact norm_le_zero_iff.mp h2
          have hae : (U s : V →ₘ[μ] ℂ) =ᵐ[μ] 0 :=
            (MeasureTheory.AEEqFun.coeFn_mk _ _).trans <| Filter.Eventually.of_forall fun x ↦ by
              have hxy : ∀ y ∈ hG.levelFinset x n, s y = 0 := by
                intro y hy
                have hsing := ContinuousLinearMap.ext_iff.mp hT20 (lp.single 2 y (1 : ℂ))
                have hsingx := congrArg (fun u : lp (fun _ : V ↦ ℂ) 2 ↦ u x) hsing
                simp only [zero_apply, sphereSumCLM_apply] at hsingx
                have hsum1 : ∑ z ∈ hG.levelFinset x n, (lp.single 2 y (1 : ℂ)) z = 1 := by
                  rw [Finset.sum_eq_single y]
                  · simp
                  · intro z _ hzy; simp [lp.single_apply, hzy]
                  · intro hny; exact (hny hy).elim
                rw [hsum1] at hsingx
                exact (zero_ne_one hsingx.symm).elim
              simp [Finset.sum_eq_zero hxy]
          rw [MeasureTheory.eLpNorm_congr_ae hae, MeasureTheory.eLpNorm_zero]
          exact bot_le
        · rw [hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hM₂pos)]
          exact le_top
      · have hs_mem : Memℓp (⇑s) 2 :=
          (MeasureTheory.memℓp_iff_eLpNorm_count_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
            (lt_top_iff_ne_top.mpr hfin)
        let slp : lp (fun _ : V ↦ ℂ) 2 := ⟨⇑s, hs_mem⟩
        have hae : (U s : V →ₘ[μ] ℂ) =ᵐ[μ] ⇑(hG.sphereSumCLM n 2 hM slp) :=
          (MeasureTheory.AEEqFun.coeFn_mk _ _).trans <| Filter.Eventually.of_forall fun x ↦ by
            simp [slp]
        change MeasureTheory.eLpNorm (U s) 2 MeasureTheory.Measure.count ≤
          M₂nn * MeasureTheory.eLpNorm (⇑slp) 2 MeasureTheory.Measure.count
        rw [MeasureTheory.eLpNorm_congr_ae hae, lp.eLpNorm_count, lp.eLpNorm_count]
        calc (‖hG.sphereSumCLM n 2 hM slp‖ₑ : ℝ≥0∞)
            ≤ ENNReal.ofReal (M₂nn * ‖slp‖) := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hG.sphereSumCLM n 2 hM).le_opNorm slp |>.trans
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg slp)))
          _ = M₂nn * ‖slp‖ₑ := by
              rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
                ← ofReal_norm]
    let Cnn : ℝ≥0 := M₁nn ^ (1 - θ) * M₂nn ^ θ
    have hCnn_eq : (Cnn : ℝ) = (M : ℝ) ^ (2 / r.toReal - 1) * M₂ ^ (2 - 2 / r.toReal) := by
      change (M₁nn : ℝ) ^ (1 - θ) * (M₂nn : ℝ) ^ θ = _
      rw [h1θ, hθ_eq]
      rfl
    have hRT : ∀ s : MeasureTheory.SimpleFunc V ℂ,
        MeasureTheory.eLpNorm (U s) r μ ≤ Cnn * MeasureTheory.eLpNorm s r μ :=
      TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top le_rfl (by norm_num)
        hθ_mem hinterp hinterp hrtop h0 h1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hfin_bound : ∀ F : Finset V,
        ‖hG.sphereSumCLM n r hM (∑ y ∈ F, lp.single r y (f y))‖ ≤
          (Cnn : ℝ) * ‖∑ y ∈ F, lp.single r y (f y)‖ := by
      intro F
      let gF : V → ℂ := (F : Set V).indicator (⇑f)
      have hgF_fin : (Set.range gF).Finite := by
        refine ((F.finite_toSet.image (⇑f)).insert 0).subset ?_
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ F
        · exact Or.inr ⟨x, hx, by simp [gF, hx]⟩
        · exact Or.inl (by simp [gF, hx])
      let sF : MeasureTheory.SimpleFunc V ℂ :=
        MeasureTheory.SimpleFunc.mk gF (fun _ ↦ trivial) hgF_fin
      have hsum_eval : ∀ (T₀ : Finset V) (u : V → lp (fun _ : V ↦ ℂ) r) (z : V),
          (∑ y ∈ T₀, u y) z = ∑ y ∈ T₀, (u y) z := by
        intro T₀ u z
        induction T₀ using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((u a) z + ·) ih
      have hsF_apply : ∀ x : V, sF x = (∑ y ∈ F, lp.single r y (f y)) x := by
        intro x
        change gF x = (∑ y ∈ F, lp.single r y (f y)) x
        rw [hsum_eval]
        by_cases hx : x ∈ F
        · simp only [gF, Set.indicator_of_mem (Finset.mem_coe.mpr hx)]
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [lp.single_apply, hyx.symm]
          · intro hnx; exact (hnx hx).elim
        · simp only [gF, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx)]
          refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
          have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
          simp [lp.single_apply, hxy]
      have hae : (U sF : V →ₘ[μ] ℂ) =ᵐ[μ]
          ⇑(hG.sphereSumCLM n r hM (∑ y ∈ F, lp.single r y (f y))) :=
        (MeasureTheory.AEEqFun.coeFn_mk _ _).trans <| Filter.Eventually.of_forall fun x ↦ by
          change ∑ z ∈ hG.levelFinset x n, sF z =
            (hG.sphereSumCLM n r hM (∑ y ∈ F, lp.single r y (f y))) x
          simp_rw [hsF_apply, hsum_eval]
          rw [map_sum, hsum_eval]
          simp_rw [SimpleGraph.IsTree.sphereSumCLM_apply]
          exact Finset.sum_comm
      have h1 := hRT sF
      change MeasureTheory.eLpNorm (U sF) r MeasureTheory.Measure.count ≤
        Cnn * MeasureTheory.eLpNorm (⇑sF) r MeasureTheory.Measure.count at h1
      rw [MeasureTheory.eLpNorm_congr_ae hae, lp.eLpNorm_count,
        MeasureTheory.eLpNorm_congr_ae (Filter.Eventually.of_forall hsF_apply),
        lp.eLpNorm_count] at h1
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal] using h1
    have hhasSum := lp.hasSum_single (hp := hrtop) f
    have ht1 : Filter.Tendsto (fun F : Finset V ↦
        ‖hG.sphereSumCLM n r hM (∑ y ∈ F, lp.single r y (f y))‖) Filter.atTop
        (nhds ‖hG.sphereSumCLM n r hM f‖) :=
      (((hG.sphereSumCLM n r hM).continuous.tendsto f).comp hhasSum).norm
    have ht2 : Filter.Tendsto (fun F : Finset V ↦
        (Cnn : ℝ) * ‖∑ y ∈ F, lp.single r y (f y)‖) Filter.atTop
        (nhds ((Cnn : ℝ) * ‖f‖)) :=
      (hhasSum.norm).const_mul (Cnn : ℝ)
    exact (le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hfin_bound)).trans_eq
      (congrArg (· * ‖f‖) hCnn_eq)
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [ENNReal.toReal_top, div_zero, zero_sub, abs_neg, abs_one, Real.rpow_one,
      sub_self, Real.rpow_zero, mul_one]
    exact hG.norm_sphereSumCLM_le n ∞ hM
  have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
  rcases h1p.eq_or_lt with rfl | h1ltp
  · simp only [ENNReal.toReal_one]
    norm_num
    exact hG.norm_sphereSumCLM_le n 1 hM
  rcases lt_trichotomy p 2 with hplt2 | rfl | h2ltp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans h1ltp).ne' hptop
    have hp_lt2 : p.toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hptop (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hplt2
      simpa using this
    have habs : |2 / p.toReal - 1| = 2 / p.toReal - 1 :=
      abs_of_nonneg (by have : 1 < 2 / p.toReal := (one_lt_div hp_pos).mpr hp_lt2; linarith)
    rw [habs, show 1 - (2 / p.toReal - 1) = 2 - 2 / p.toReal by ring]
    exact h_one_two p h1ltp hplt2
  · have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htwo]
    norm_num
    exact h2
  · let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hpq : p.HolderConjugate q := by
      refine ENNReal.holderConjugate_iff.mpr ?_
      have hpinv : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr h1ltp
      rw [inv_inv]
      exact add_tsub_cancel_of_le hpinv.le
    have : p.HolderConjugate q := hpq
    have hqtop : q ≠ ∞ := by
      have : (0 : ℝ≥0∞) < 1 - p⁻¹ := tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr h1ltp)
      rw [← ENNReal.inv_ne_zero]
      simpa [q] using this.ne'
    have hpq_real := ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
    have hq_inv : 1 / q.toReal = 1 - 1 / p.toReal := by
      have := hpq_real.inv_add_inv_eq_one; simp only [one_div]; linarith
    have hp_gt2 : 2 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hptop).mpr h2ltp
      simpa using this
    have hq_pos : 0 < q.toReal := hpq_real.symm.pos
    have hq_gt1 : 1 < q.toReal := hpq_real.symm.lt
    have hq_lt2 : q.toReal < 2 := by
      have hpinv_lt : 1 / p.toReal < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp_gt2
      have hqinv_gt : 1 / 2 < 1 / q.toReal := by linarith
      have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 2) hqinv_gt
      simpa using this
    have hq1 : (1 : ℝ≥0∞) < q := by
      rw [← ENNReal.ofReal_toReal hqtop, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one |>.mpr hq_gt1
    have hq2 : q < 2 := by
      rw [← ENNReal.ofReal_toReal hqtop, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hq_lt2
    have : Fact (1 ≤ q) := ⟨hq1.le⟩
    have hdual : ‖hG.sphereSumCLM n p hM‖ ≤ ‖hG.sphereSumCLM n q hM‖ := by
      classical
      have hsymm : (fun y x : V ↦ if G.dist x y = n then (1 : ℂ) else 0) =
          (fun y x : V ↦ if G.dist y x = n then (1 : ℂ) else 0) := by
        ext y x; simp [dist_comm]
      have hrow : ∀ x : V, (Summable fun y : V ↦ ‖if G.dist x y = n then (1 : ℂ) else 0‖) ∧
          (∑' y : V, ‖if G.dist x y = n then (1 : ℂ) else 0‖) ≤ (M : ℝ) := by
        intro x
        refine ⟨summable_of_ne_finset_zero (s := hG.levelFinset x n) fun z hz ↦ ?_, ?_⟩
        · have hne : G.dist x z ≠ n := fun h ↦ hz (hG.mem_levelFinset_iff.mpr h)
          simp [hne]
        · rw [tsum_eq_sum (s := hG.levelFinset x n) fun z hz ↦ ?_]
          · calc ∑ z ∈ hG.levelFinset x n, ‖if G.dist x z = n then (1 : ℂ) else 0‖
                = ∑ _z ∈ hG.levelFinset x n, (1 : ℝ) :=
                  Finset.sum_congr rfl fun z hz ↦ by simp [hG.mem_levelFinset_iff.mp hz]
              _ = ((hG.levelFinset x n).card : ℝ) := by simp
              _ ≤ M := Nat.cast_le.mpr (hM x)
          · have hne : G.dist x z ≠ n := fun h ↦ hz (hG.mem_levelFinset_iff.mpr h)
            simp [hne]
      have hcol : ∀ y : V, (Summable fun x : V ↦ ‖if G.dist x y = n then (1 : ℂ) else 0‖) ∧
          (∑' x : V, ‖if G.dist x y = n then (1 : ℂ) else 0‖) ≤ (M : ℝ) := by
        intro y
        simpa only [G.dist_comm] using hrow y
      have h := lp.norm_boundedKernelCLM_le_dual
        (fun x y : V ↦ if G.dist x y = n then (1 : ℂ) else 0)
        (p := p) (q := q) hqtop (Nat.cast_nonneg M) (Nat.cast_nonneg M) hrow hcol
      simpa only [sphereSumCLM, hsymm] using h
    have habs : |2 / p.toReal - 1| = 1 - 2 / p.toReal := by
      have hlt1 : 2 / p.toReal < 1 := (div_lt_one (by linarith : (0 : ℝ) < p.toReal)).mpr hp_gt2
      exact (abs_of_neg (sub_neg.mpr hlt1)).trans (neg_sub _ _)
    have hq_exp : 2 / q.toReal - 1 = 1 - 2 / p.toReal := by
      calc 2 / q.toReal - 1 = 2 * (1 / q.toReal) - 1 := by ring
        _ = 2 * (1 - 1 / p.toReal) - 1 := by rw [hq_inv]
        _ = 1 - 2 / p.toReal := by ring
    refine hdual.trans ((h_one_two q hq1 hq2).trans_eq ?_)
    rw [habs, hq_exp, show 2 - 2 / q.toReal = 1 - (1 - 2 / p.toReal) by linarith]

/-- **Full `1 ≤ p ≤ ∞` Haagerup inequality on rooted trees**: on a tree of maximum degree at
most `d + 1` (`1 ≤ d`) with `|S_G(x, n)| ≤ M`,
`‖S_n‖_{ℓ^p → ℓ^p} ≤ ((n + 1) * (d + 1) * d ^ (n / 2)) ^ (1 - |2 / p - 1|) * M ^ |2 / p - 1|`. -/
theorem norm_sphereSumCLM_haagerup_le (o : V) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {d M : ℕ}
    (hd1 : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hM : ∀ x, (hG.levelFinset x n).card ≤ M) :
    ‖hG.sphereSumCLM n p hM‖ ≤
      (M : ℝ) ^ |2 / p.toReal - 1| *
        ((n + 1 : ℝ) * (d + 1 : ℝ) * (d : ℝ) ^ ((n : ℝ) / 2)) ^ (1 - |2 / p.toReal - 1|) :=
  hG.norm_sphereSumCLM_le_rpow_of_norm_two n p hM (by positivity)
    (hG.norm_sphereSumCLM_two_le o n hd1 hdeg hM)

end SphereSum

end IsTree

section Witnesses

/-- Concrete Haagerup witness on `SimpleGraph.intLineGraph` (`d = 1`, `M = 2`). -/
theorem norm_sphereSumCLM_hasse_int_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hM : ∀ x : ℤ, ((SimpleGraph.isTree_intLineGraph).levelFinset x n).card ≤ 2) :
    ‖(SimpleGraph.isTree_intLineGraph).sphereSumCLM n p hM‖ ≤
      (2 : ℝ) ^ |2 / p.toReal - 1| *
        ((n + 1 : ℝ) * 2 * (1 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 - |2 / p.toReal - 1|) := by
  have hdeg : ∀ v : ℤ, SimpleGraph.intLineGraph.degree v ≤ 1 + 1 := by
    intro v
    have hsub : SimpleGraph.intLineGraph.neighborFinset v ⊆ {v - 1, v + 1} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.intLineGraph_adj,
        abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc SimpleGraph.intLineGraph.degree v
        = (SimpleGraph.intLineGraph.neighborFinset v).card := rfl
      _ ≤ ({v - 1, v + 1} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  have h := (SimpleGraph.isTree_intLineGraph).norm_sphereSumCLM_haagerup_le (0 : ℤ) n p
    le_rfl hdeg hM
  norm_num at h ⊢
  exact h

/-- Concrete Haagerup witness on `SimpleGraph.homogeneousTree 2` (`d = 2`). -/
theorem norm_sphereSumCLM_homogeneousTree_two_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {M : ℕ}
    (hM : ∀ x : SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2),
      ((SimpleGraph.isTree_homogeneousTree 2).levelFinset x n).card ≤ M) :
    ‖(SimpleGraph.isTree_homogeneousTree 2).sphereSumCLM n p hM‖ ≤
      (M : ℝ) ^ |2 / p.toReal - 1| *
        ((n + 1 : ℝ) * 3 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 - |2 / p.toReal - 1|) := by
  have hdeg : ∀ v : SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2),
      (SimpleGraph.homogeneousTree 2).degree v ≤ 2 + 1 := by
    intro v
    have htree := SimpleGraph.isTree_homogeneousTree 2
    by_cases hv : v = .root _
    · subst hv
      have hch : htree.childrenFinset (.root _) (.root _) =
          (SimpleGraph.homogeneousTree 2).neighborFinset (.root _) := by
        ext w
        simp [htree.mem_childrenFinset_iff, htree.isChild_def]
      calc (SimpleGraph.homogeneousTree 2).degree (.root _)
          = ((SimpleGraph.homogeneousTree 2).neighborFinset (.root _)).card := rfl
        _ = (htree.childrenFinset (.root _) (.root _)).card := by rw [hch]
        _ = 2 := SimpleGraph.card_childrenFinset_homogeneousTree 2 (.root _)
        _ ≤ 2 + 1 := by omega
    · have hch_sub : (SimpleGraph.homogeneousTree 2).neighborFinset v ⊆
          insert (htree.treeParent (.root _) v) (htree.childrenFinset (.root _) v) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp only [Finset.mem_insert, htree.mem_childrenFinset_iff]
        rcases (htree.adj_iff_isChild_or_isChild (o := .root _)).mp hw with h1 | h2
        · exact Or.inr h1
        · exact Or.inl ((htree.treeParent_eq_iff hv).mpr h2).symm
      calc (SimpleGraph.homogeneousTree 2).degree v
          = ((SimpleGraph.homogeneousTree 2).neighborFinset v).card := rfl
        _ ≤ (insert (htree.treeParent (.root _) v) (htree.childrenFinset (.root _) v)).card :=
            Finset.card_le_card hch_sub
        _ ≤ (htree.childrenFinset (.root _) v).card + 1 := Finset.card_insert_le _ _
        _ = 2 + 1 := by rw [SimpleGraph.card_childrenFinset_homogeneousTree]
  have h := (SimpleGraph.isTree_homogeneousTree 2).norm_sphereSumCLM_haagerup_le
    (.root _) n p (by omega) hdeg hM
  norm_num at h ⊢
  exact h

end Witnesses

end SimpleGraph
