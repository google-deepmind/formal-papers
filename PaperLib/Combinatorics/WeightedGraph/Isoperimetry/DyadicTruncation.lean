/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Coarea

/-!
# Dyadic Level Decomposition, Truncation Operators, and Telescoping Energy Bounds

This module develops the Bakry–Coulhon–Ledoux–Saloff-Coste dyadic level sets $U_k(f)$, $V_k(f)$,
$W_k(f)$ and dyadic truncation operators $f_k$, proving pointwise telescoping of differences,
the quadratic Dirichlet energy inequality
$\sum_{k \in \mathbb{Z}} h_{b, 0}(f_k) \le h_{b, 0}(f)$ for `finsuppDirichletEnergy`, and dyadic
superlevel bounds for weighted $\ell^p$ norms.

## Main declarations

- **Dyadic level sets and truncation operators**: `WeightedGraph.dyadicLowerSet`,
  `WeightedGraph.dyadicShellSet`, `WeightedGraph.dyadicUpperSet`,
  `WeightedGraph.dyadicShellFinset`, `WeightedGraph.dyadicUpperFinset`,
  `WeightedGraph.pairwiseDisjoint_dyadicShellFinset`,
  `WeightedGraph.existsUnique_mem_dyadicShellFinset`, `WeightedGraph.dyadicTrunc`,
  `WeightedGraph.dyadicTrunc_of_mem_dyadicLowerSet`,
  `WeightedGraph.dyadicTrunc_of_mem_dyadicShellSet`,
  `WeightedGraph.dyadicTrunc_of_mem_dyadicUpperSet`,
  `WeightedGraph.support_dyadicTrunc_subset_dyadicUpperFinset`,
  `WeightedGraph.support_dyadicTrunc_subset`.
- **Telescoping energy and dyadic norm bounds**: `WeightedGraph.summable_abs_dyadicTrunc_sub`,
  `WeightedGraph.tsum_abs_dyadicTrunc_sub_eq`, `WeightedGraph.tsum_abs_dyadicTrunc_sub_le`,
  `WeightedGraph.summable_sq_dyadicTrunc_sub`, `WeightedGraph.tsum_sq_dyadicTrunc_sub_le`,
  `WeightedGraph.finsuppDirichletEnergy`,
  `WeightedGraph.finsuppDirichletEnergy_eq_schrodingerForm`,
  `WeightedGraph.summable_tsum_weight_mul_sq_dyadicTrunc_sub`,
  `WeightedGraph.tsum_finsuppDirichletEnergy_dyadicTrunc_le`,
  `WeightedGraph.summable_finsuppDirichletEnergy_dyadicTrunc`,
  `WeightedGraph.tsum_finsuppDirichletEnergy_comp_dyadicTrunc_le`,
  `WeightedGraph.summable_dyadic_vertexMeasure`, `WeightedGraph.sum_rpow_weightedDegree_le_dyadic`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Dyadic Level Sets and Truncation Operators -/

section DyadicTruncations

variable {X : Type*}

/-- Lower dyadic level set $U_k(f) = \{x \in X \mid |f(x)| < 2^k\}$ at scale $k \in \mathbb{Z}$. -/
def dyadicLowerSet (f : X → ℝ) (k : ℤ) : Set X := {x | |f x| < (2 : ℝ) ^ k}

lemma dyadicLowerSet_def (f : X → ℝ) (k : ℤ) : dyadicLowerSet f k = {x | |f x| < (2 : ℝ) ^ k} := rfl

@[simp, grind =] lemma mem_dyadicLowerSet_iff {f : X → ℝ} {k : ℤ} {x : X} :
    x ∈ dyadicLowerSet f k ↔ |f x| < (2 : ℝ) ^ k := Iff.rfl

/-- The dyadic shell level set $V_k(f) = \{x \in X \mid 2^k \le |f(x)| < 2^{k + 1}\}$ at scale
$k \in \mathbb{Z}$. -/
def dyadicShellSet (f : X → ℝ) (k : ℤ) : Set X :=
  {x | (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1)}

lemma dyadicShellSet_def (f : X → ℝ) (k : ℤ) :
    dyadicShellSet f k = {x | (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1)} := rfl

@[simp, grind =] lemma mem_dyadicShellSet_iff {f : X → ℝ} {k : ℤ} {x : X} :
    x ∈ dyadicShellSet f k ↔ (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1) := Iff.rfl

/-- The upper dyadic superlevel set $W_k(f) = \{x \in X \mid 2^{k + 1} \le |f(x)|\}$ at scale
$k \in \mathbb{Z}$. -/
def dyadicUpperSet (f : X → ℝ) (k : ℤ) : Set X := {x | (2 : ℝ) ^ (k + 1) ≤ |f x|}

lemma dyadicUpperSet_def (f : X → ℝ) (k : ℤ) :
    dyadicUpperSet f k = {x | (2 : ℝ) ^ (k + 1) ≤ |f x|} := rfl

@[simp, grind =] lemma mem_dyadicUpperSet_iff {f : X → ℝ} {k : ℤ} {x : X} :
    x ∈ dyadicUpperSet f k ↔ (2 : ℝ) ^ (k + 1) ≤ |f x| := Iff.rfl

/-- The finite dyadic shell $V_k(f) = \{x \in \mathrm{supp}(f) \mid 2^k \le |f(x)| < 2^{k + 1}\}$
of $f \in C_c(X)$. -/
noncomputable def dyadicShellFinset (f : X →₀ ℝ) (k : ℤ) : Finset X :=
  f.support.filter fun x ↦ (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1)

lemma dyadicShellFinset_def (f : X →₀ ℝ) (k : ℤ) : dyadicShellFinset f k =
    f.support.filter fun x ↦ (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1) := rfl

@[simp, grind =] lemma mem_dyadicShellFinset_iff {f : X →₀ ℝ} {k : ℤ} {x : X} :
    x ∈ dyadicShellFinset f k ↔ (2 : ℝ) ^ k ≤ |f x| ∧ |f x| < (2 : ℝ) ^ (k + 1) := by
  rw [dyadicShellFinset_def, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨abs_pos.mp (lt_of_lt_of_le (by positivity) h.1), h⟩⟩

@[simp] lemma coe_dyadicShellFinset (f : X →₀ ℝ) (k : ℤ) :
    (dyadicShellFinset f k : Set X) = dyadicShellSet f k := by ext x; simp

/-- The finite upper dyadic superlevel set
$W_k(f) = \{x \in \mathrm{supp}(f) \mid 2^{k + 1} \le |f(x)|\}$ of $f \in C_c(X)$. -/
noncomputable def dyadicUpperFinset (f : X →₀ ℝ) (k : ℤ) : Finset X :=
  f.support.filter fun x ↦ (2 : ℝ) ^ (k + 1) ≤ |f x|

lemma dyadicUpperFinset_def (f : X →₀ ℝ) (k : ℤ) :
    dyadicUpperFinset f k = f.support.filter fun x ↦ (2 : ℝ) ^ (k + 1) ≤ |f x| := rfl

@[simp, grind =] lemma mem_dyadicUpperFinset_iff {f : X →₀ ℝ} {k : ℤ} {x : X} :
    x ∈ dyadicUpperFinset f k ↔ (2 : ℝ) ^ (k + 1) ≤ |f x| := by
  rw [dyadicUpperFinset_def, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨abs_pos.mp (lt_of_lt_of_le (by positivity) h), h⟩⟩

@[simp] lemma coe_dyadicUpperFinset (f : X →₀ ℝ) (k : ℤ) :
    (dyadicUpperFinset f k : Set X) = dyadicUpperSet f k := by ext x; simp

/-- At every scale $k \in \mathbb{Z}$, $X = U_k(f) \cup V_k(f) \cup W_k(f)$. -/
theorem dyadicLowerSet_union_dyadicShellSet_union_dyadicUpperSet (f : X → ℝ) (k : ℤ) :
    dyadicLowerSet f k ∪ dyadicShellSet f k ∪ dyadicUpperSet f k = Set.univ := by
  ext x; simp only [Set.mem_union, mem_dyadicLowerSet_iff, mem_dyadicShellSet_iff,
    mem_dyadicUpperSet_iff, Set.mem_univ, iff_true]
  exact (lt_or_ge |f x| ((2 : ℝ) ^ k)).elim (Or.inl ∘ Or.inl) fun h1 ↦
    (lt_or_ge |f x| ((2 : ℝ) ^ (k + 1))).imp (fun h2 ↦ Or.inr ⟨h1, h2⟩) id

lemma disjoint_dyadicLowerSet_dyadicShellSet (f : X → ℝ) (k : ℤ) :
    Disjoint (dyadicLowerSet f k) (dyadicShellSet f k) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1

lemma disjoint_dyadicLowerSet_dyadicUpperSet (f : X → ℝ) (k : ℤ) :
    Disjoint (dyadicLowerSet f k) (dyadicUpperSet f k) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_le_of_gt (h1.trans (zpow_lt_zpow_right₀ (one_lt_two (α := ℝ)) (lt_add_one k))) h2

lemma disjoint_dyadicShellSet_dyadicUpperSet (f : X → ℝ) (k : ℤ) :
    Disjoint (dyadicShellSet f k) (dyadicUpperSet f k) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2

lemma dyadicUpperSet_subset_pred (f : X → ℝ) (k : ℤ) :
    dyadicUpperSet f k ⊆ dyadicUpperSet f (k - 1) := fun _ hx ↦ by
  rw [mem_dyadicUpperSet_iff, sub_add_cancel]
  exact (zpow_le_zpow_right₀ one_le_two (le_add_of_nonneg_right zero_le_one)).trans hx

lemma dyadicUpperFinset_subset_pred (f : X →₀ ℝ) (k : ℤ) :
    dyadicUpperFinset f k ⊆ dyadicUpperFinset f (k - 1) := by
  rw [← Finset.coe_subset, coe_dyadicUpperFinset, coe_dyadicUpperFinset]
  exact dyadicUpperSet_subset_pred f k

/-- Each shell $V_k(f)$ is the set difference $W_{k - 1}(f) \setminus W_k(f)$. -/
theorem dyadicShellSet_eq_sdiff (f : X → ℝ) (k : ℤ) :
    dyadicShellSet f k = dyadicUpperSet f (k - 1) \ dyadicUpperSet f k := by
  ext x; simp [mem_dyadicShellSet_iff, mem_dyadicUpperSet_iff, sub_add_cancel]

lemma dyadicShellFinset_eq_sdiff [DecidableEq X] (f : X →₀ ℝ) (k : ℤ) :
    dyadicShellFinset f k = dyadicUpperFinset f (k - 1) \ dyadicUpperFinset f k := by
  ext x; simp [mem_dyadicShellFinset_iff, mem_dyadicUpperFinset_iff, sub_add_cancel]

lemma dyadicShellFinset_subset_support (f : X →₀ ℝ) (k : ℤ) :
    dyadicShellFinset f k ⊆ f.support := Finset.filter_subset _ _

lemma dyadicUpperFinset_subset_support (f : X →₀ ℝ) (k : ℤ) :
    dyadicUpperFinset f k ⊆ f.support := Finset.filter_subset _ _

/-- The finite dyadic shells $\{V_k(f)\}_{k \in \mathbb{Z}}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicShellFinset (f : X →₀ ℝ) :
    Set.PairwiseDisjoint Set.univ (dyadicShellFinset f) := fun k _ m _ hne ↦
  Finset.disjoint_left.mpr fun x hxk hxm ↦ by
    rw [mem_dyadicShellFinset_iff] at hxk hxm
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · exact not_le_of_gt
        (hxk.2.trans_le (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hlt))) hxm.1
    · exact hne rfl
    · exact not_le_of_gt
        (hxm.2.trans_le (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hgt))) hxk.1

/-- Every vertex $x \in \mathrm{supp}(f)$ belongs to a unique dyadic shell $V_k(f)$. -/
theorem existsUnique_mem_dyadicShellFinset {f : X →₀ ℝ} {x : X} (hx : x ∈ f.support) :
    ∃! k : ℤ, x ∈ dyadicShellFinset f k := by
  obtain ⟨k, hk_le, hk_lt⟩ := exists_mem_Ico_zpow
    (abs_pos.mpr (Finsupp.mem_support_iff.mp hx)) (one_lt_two (α := ℝ))
  refine ⟨k, mem_dyadicShellFinset_iff.mpr ⟨hk_le, hk_lt⟩, fun m hm ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp
    (pairwiseDisjoint_dyadicShellFinset f (Set.mem_univ m) (Set.mem_univ k) hne)
    hm (mem_dyadicShellFinset_iff.mpr ⟨hk_le, hk_lt⟩)

/-- The $k$-th dyadic truncation $f_k \in C_c(X)$ of $f \in C_c(X)$ at scale $k \in \mathbb{Z}$,
defined pointwise by $f_k(x) = \min(\max(|f(x)| - 2^k, 0), 2^k)$. -/
noncomputable def dyadicTrunc (f : X →₀ ℝ) (k : ℤ) : X →₀ ℝ :=
  f.mapRange (fun y ↦ min (max (|y| - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k)) (by
    have hk : 0 ≤ (2 : ℝ) ^ k := by positivity
    rw [abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr hk), min_eq_left hk])

lemma dyadicTrunc_def (f : X →₀ ℝ) (k : ℤ) :
    dyadicTrunc f k = f.mapRange (fun y ↦ min (max (|y| - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k)) (by
      have hk : 0 ≤ (2 : ℝ) ^ k := by positivity
      rw [abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr hk), min_eq_left hk]) := rfl

@[simp, grind =] lemma dyadicTrunc_apply (f : X →₀ ℝ) (k : ℤ) (x : X) :
    dyadicTrunc f k x = min (max (|f x| - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k) := Finsupp.mapRange_apply

@[simp, grind =] lemma dyadicTrunc_zero (k : ℤ) : dyadicTrunc (0 : X →₀ ℝ) k = 0 :=
  Finsupp.mapRange_zero

lemma dyadicTrunc_nonneg (f : X →₀ ℝ) (k : ℤ) (x : X) : 0 ≤ dyadicTrunc f k x := by
  rw [dyadicTrunc_apply]; exact le_min (le_max_right _ _) (by positivity)

lemma dyadicTrunc_le (f : X →₀ ℝ) (k : ℤ) (x : X) : dyadicTrunc f k x ≤ (2 : ℝ) ^ k := by
  rw [dyadicTrunc_apply]; exact min_le_right _ _

/-- On $U_k(f) = \{|f| < 2^k\}$, the truncation $f_k$ vanishes. -/
theorem dyadicTrunc_of_mem_dyadicLowerSet {f : X →₀ ℝ} {k : ℤ} {x : X}
    (hx : x ∈ dyadicLowerSet f k) : dyadicTrunc f k x = 0 := by
  rw [mem_dyadicLowerSet_iff] at hx
  rw [dyadicTrunc_apply, max_eq_right (by linarith), min_eq_left (by positivity)]

/-- On $V_k(f) = \{2^k \le |f| < 2^{k + 1}\}$, $f_k(x) = |f(x)| - 2^k$. -/
theorem dyadicTrunc_of_mem_dyadicShellSet {f : X →₀ ℝ} {k : ℤ} {x : X}
    (hx : x ∈ dyadicShellSet f k) : dyadicTrunc f k x = |f x| - (2 : ℝ) ^ k := by
  rcases mem_dyadicShellSet_iff.mp hx with ⟨h1, h2⟩
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring
  rw [dyadicTrunc_apply, max_eq_left (by linarith), min_eq_left (by linarith)]

/-- On $W_k(f) = \{|f| \ge 2^{k + 1}\}$, $f_k(x) = 2^k$. -/
theorem dyadicTrunc_of_mem_dyadicUpperSet {f : X →₀ ℝ} {k : ℤ} {x : X}
    (hx : x ∈ dyadicUpperSet f k) : dyadicTrunc f k x = (2 : ℝ) ^ k := by
  rw [mem_dyadicUpperSet_iff] at hx; have hk : 0 < (2 : ℝ) ^ k := by positivity
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring
  rw [dyadicTrunc_apply, max_eq_left (by linarith), min_eq_right (by linarith)]

/-- The support of $f_k$ is contained in $W_{k - 1}(f) = \{x \mid 2^k \le |f(x)|\}$. -/
theorem support_dyadicTrunc_subset_dyadicUpperFinset (f : X →₀ ℝ) (k : ℤ) :
    (dyadicTrunc f k).support ⊆ dyadicUpperFinset f (k - 1) := fun x hx ↦ by
  rw [Finsupp.mem_support_iff] at hx; rw [mem_dyadicUpperFinset_iff, sub_add_cancel]
  by_contra hlt; exact hx (dyadicTrunc_of_mem_dyadicLowerSet (not_le.mp hlt))

/-- Every vertex in $W_k(f)$ lies in $\mathrm{supp}(f_k)$ (where $f_k \equiv 2^k > 0$). -/
theorem dyadicUpperFinset_subset_support_dyadicTrunc (f : X →₀ ℝ) (k : ℤ) :
    dyadicUpperFinset f k ⊆ (dyadicTrunc f k).support := fun x hx ↦ by
  rw [Finsupp.mem_support_iff, dyadicTrunc_of_mem_dyadicUpperSet (mem_dyadicUpperFinset_iff.mp hx)]
  positivity

/-- The support of $f_k$ is contained in $\mathrm{supp}(f)$. -/
theorem support_dyadicTrunc_subset (f : X →₀ ℝ) (k : ℤ) :
    (dyadicTrunc f k).support ⊆ f.support := Finsupp.support_mapRange

end DyadicTruncations

/-! ### Telescoping Energy Bound and Dyadic Norm Estimates -/

section TelescopingAndEnergy

variable {X : Type*}

private lemma sum_Icc_min_max_zpow (t : ℝ) {L M : ℤ} (hLM : L ≤ M) :
    ∑ k ∈ Finset.Icc L M, min (max (t - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k) =
      min (max (t - (2 : ℝ) ^ L) 0) ((2 : ℝ) ^ (M + 1) - (2 : ℝ) ^ L) := by
  obtain ⟨d, rfl⟩ := Int.le.dest hLM
  induction d with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
    have h2L : (2 : ℝ) ^ (L + 1) - (2 : ℝ) ^ L = (2 : ℝ) ^ L := by
      rw [zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring
    rw [h2L]
  | succ d ih =>
    set m : ℤ := L + d
    have hd1 : L + ↑(d + 1) = m + 1 := by dsimp [m]; ring
    have h_ins : Finset.Icc L (m + 1) = insert (m + 1) (Finset.Icc L m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hd1, h_ins, Finset.sum_insert (by simp), add_comm, ih (by omega)]
    have hL_pos : 0 < (2 : ℝ) ^ L := by positivity
    have hm1_pos : 0 < (2 : ℝ) ^ (m + 1) := by positivity
    have hLm1 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (m + 1) := zpow_le_zpow_right₀ one_le_two (by omega)
    have hm2 : (2 : ℝ) ^ (m + 1 + 1) = 2 * (2 : ℝ) ^ (m + 1) := by
      rw [zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring
    rcases le_or_gt t ((2 : ℝ) ^ L) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
        min_eq_left (by linarith), min_eq_left (by linarith), add_zero]
    · rcases le_or_gt t ((2 : ℝ) ^ (m + 1)) with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
          min_eq_left (by linarith), min_eq_left (by linarith), add_zero]
      · rcases le_or_gt t ((2 : ℝ) ^ (m + 1 + 1)) with h3 | h3
        · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
            min_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
            min_eq_right (by linarith), min_eq_right (by linarith), hm2]; ring

private lemma mono_dyadicTruncProfile (k : ℤ) :
    Monotone (fun t : ℝ ↦ min (max (t - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k)) :=
  fun _ _ huv ↦ min_le_min_right _ (max_le_max_right _ (sub_le_sub_right huv _))

private lemma max_sub_min_eq_abs_sub (u v : ℝ) : max u v - min u v = |u - v| := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private lemma abs_dyadicTrunc_sub_eq_max_min (f : X →₀ ℝ) (k : ℤ) (x y : X) :
    |dyadicTrunc f k y - dyadicTrunc f k x| =
      min (max (max |f y| |f x| - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k) -
        min (max (min |f y| |f x| - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k) := by
  let φ : ℝ → ℝ := fun t ↦ min (max (t - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k)
  have hmono : Monotone φ := mono_dyadicTruncProfile k
  change |φ (|f y|) - φ (|f x|)| = φ (max |f y| |f x|) - φ (min |f y| |f x|)
  rcases le_total |f y| |f x| with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono h))]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (hmono h))]

private lemma sum_Icc_abs_dyadicTrunc_sub (f : X →₀ ℝ) (x y : X) {L M : ℤ} (hLM : L ≤ M)
    (hM : max |f y| |f x| ≤ (2 : ℝ) ^ (M + 1)) :
    ∑ k ∈ Finset.Icc L M, |dyadicTrunc f k y - dyadicTrunc f k x| =
      max (max |f y| |f x| - (2 : ℝ) ^ L) 0 - max (min |f y| |f x| - (2 : ℝ) ^ L) 0 := by
  simp_rw [abs_dyadicTrunc_sub_eq_max_min, Finset.sum_sub_distrib, sum_Icc_min_max_zpow _ hLM]
  have hL_pos : 0 < (2 : ℝ) ^ L := by positivity
  have hLM1 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (M + 1) := zpow_le_zpow_right₀ one_le_two (by omega)
  have hb_le : min |f y| |f x| ≤ max |f y| |f x| := min_le_max
  rw [min_eq_left (max_le (by linarith) (by linarith)),
    min_eq_left (max_le (by linarith) (by linarith))]

private lemma exists_zpow_two_ge (a : ℝ) : ∃ M : ℤ, a ≤ (2 : ℝ) ^ (M + 1) := by
  rcases le_or_gt a 1 with ha | ha
  · exact ⟨0, ha.trans (by norm_num)⟩
  · exact let ⟨M, _, hlt⟩ := exists_mem_Ico_zpow (zero_lt_one.trans ha) (one_lt_two (α := ℝ))
      ⟨M, hlt.le⟩

private lemma sum_finset_abs_dyadicTrunc_sub_le (f : X →₀ ℝ) (x y : X) (s : Finset ℤ) :
    ∑ k ∈ s, |dyadicTrunc f k y - dyadicTrunc f k x| ≤ |(|f y| - |f x|)| := by
  obtain ⟨M₀, hM₀⟩ := exists_zpow_two_ge (max |f y| |f x|)
  by_cases hs : s.Nonempty
  · let L : ℤ := min (s.min' hs) M₀; let M : ℤ := max (s.max' hs) M₀
    have hLM : L ≤ M := (min_le_right _ _).trans (le_max_right _ _)
    have hsub : s ⊆ Finset.Icc L M := fun k hk ↦ Finset.mem_Icc.mpr
      ⟨(min_le_left _ _).trans (s.min'_le k hk), (s.le_max' k hk).trans (le_max_left _ _)⟩
    have hle_sum : ∑ k ∈ s, |dyadicTrunc f k y - dyadicTrunc f k x| ≤
        ∑ k ∈ Finset.Icc L M, |dyadicTrunc f k y - dyadicTrunc f k x| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    rw [sum_Icc_abs_dyadicTrunc_sub f x y hLM
      (hM₀.trans (zpow_le_zpow_right₀ one_le_two (by omega)))] at hle_sum
    have hab := max_sub_min_eq_abs_sub |f y| |f x|
    have hb_le : min |f y| |f x| ≤ max |f y| |f x| := min_le_max
    rcases le_or_gt (max |f y| |f x| - (2 : ℝ) ^ L) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)] at hle_sum; linarith
    · rw [max_eq_left h1.le] at hle_sum; linarith [le_max_left (min |f y| |f x| - (2 : ℝ) ^ L) 0]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]; exact abs_nonneg _

/-- For all $x, y \in X$, the dyadic gradient series $\sum_{k \in \mathbb{Z}} |f_k(y) - f_k(x)|$ is
summable. -/
theorem summable_abs_dyadicTrunc_sub (f : X →₀ ℝ) (x y : X) :
    Summable fun k : ℤ ↦ |dyadicTrunc f k y - dyadicTrunc f k x| :=
  summable_of_sum_le (fun _ ↦ abs_nonneg _) (sum_finset_abs_dyadicTrunc_sub_le f x y)

/-- Pointwise dyadic telescoping identity:
$\sum_{k \in \mathbb{Z}} |f_k(y) - f_k(x)| = ||f(y)| - |f(x)||$. -/
theorem tsum_abs_dyadicTrunc_sub_eq (f : X →₀ ℝ) (x y : X) :
    ∑' k : ℤ, |dyadicTrunc f k y - dyadicTrunc f k x| = |(|f y| - |f x|)| := by
  have hsum := summable_abs_dyadicTrunc_sub f x y
  refine le_antisymm
    (Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (sum_finset_abs_dyadicTrunc_sub_le f x y)) ?_
  by_contra hlt; push Not at hlt
  set S := ∑' k : ℤ, |dyadicTrunc f k y - dyadicTrunc f k x|
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨M₀, hM₀⟩ := exists_zpow_two_ge (max |f y| |f x|)
  let L : ℤ := -(N : ℤ); let M : ℤ := max M₀ L
  have hle_S := hsum.sum_le_tsum (Finset.Icc L M) fun _ _ ↦ abs_nonneg _
  rw [sum_Icc_abs_dyadicTrunc_sub f x y (le_max_right _ _)
    (hM₀.trans (zpow_le_zpow_right₀ one_le_two (by omega)))] at hle_S
  have h2L : (2 : ℝ) ^ L < |(|f y| - |f x|)| - S := by
    rwa [show (2 : ℝ) ^ L = (1 / 2 : ℝ) ^ N by simp [L, zpow_neg, zpow_natCast, inv_pow]]
  have hab := max_sub_min_eq_abs_sub |f y| |f x|
  have hL_pos : 0 < (2 : ℝ) ^ L := by positivity
  have hmax2 : max (min |f y| |f x| - (2 : ℝ) ^ L) 0 ≤ min |f y| |f x| :=
    max_le (by linarith) (le_min (abs_nonneg _) (abs_nonneg _))
  linarith [le_max_left (max |f y| |f x| - (2 : ℝ) ^ L) 0]

/-- Reverse triangle inequality bound for the dyadic gradient series:
$\sum_{k \in \mathbb{Z}} |f_k(y) - f_k(x)| \le |f(y) - f(x)|$. -/
theorem tsum_abs_dyadicTrunc_sub_le (f : X →₀ ℝ) (x y : X) :
    ∑' k : ℤ, |dyadicTrunc f k y - dyadicTrunc f k x| ≤ |f y - f x| :=
  (tsum_abs_dyadicTrunc_sub_eq f x y).le.trans (abs_abs_sub_abs_le (f y) (f x))

/-- For all $x, y \in X$, the squared dyadic gradient series
$\sum_{k \in \mathbb{Z}} (f_k(y) - f_k(x))^2$ is summable. -/
theorem summable_sq_dyadicTrunc_sub (f : X →₀ ℝ) (x y : X) :
    Summable fun k : ℤ ↦ (dyadicTrunc f k y - dyadicTrunc f k x) ^ 2 := by
  have hu := summable_abs_dyadicTrunc_sub f x y
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (hu.mul_left (∑' j : ℤ, |dyadicTrunc f j y - dyadicTrunc f j x|))
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hu.le_tsum k fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

/-- Pointwise quadratic dyadic energy bound:
$\sum_{k \in \mathbb{Z}} (f_k(y) - f_k(x))^2 \le (f(y) - f(x))^2$. -/
theorem tsum_sq_dyadicTrunc_sub_le (f : X →₀ ℝ) (x y : X) :
    ∑' k : ℤ, (dyadicTrunc f k y - dyadicTrunc f k x) ^ 2 ≤ (f y - f x) ^ 2 := by
  have hu := summable_abs_dyadicTrunc_sub f x y
  set S := ∑' k : ℤ, |dyadicTrunc f k y - dyadicTrunc f k x|
  have hle1 : ∑' k : ℤ, (dyadicTrunc f k y - dyadicTrunc f k x) ^ 2 ≤ S * S := by
    rw [← tsum_mul_left]
    refine (summable_sq_dyadicTrunc_sub f x y).tsum_le_tsum (fun k ↦ ?_) (hu.mul_left S)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hu.le_tsum k fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  exact hle1.trans ((mul_self_le_mul_self (tsum_nonneg fun _ ↦ abs_nonneg _)
    (tsum_abs_dyadicTrunc_sub_le f x y)).trans_eq (by rw [← sq, sq_abs]))

/-- The discrete Dirichlet energy
$h_{b, 0}(f) = \frac{1}{2} \sum_{(x, y) \in X \times X} b(x, y) (f(y) - f(x))^2$ of
$f \in C_c(X)$. -/
noncomputable def finsuppDirichletEnergy (b : X → X → ℝ) (f : X →₀ ℝ) : ℝ :=
  (1 / 2) * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2

lemma finsuppDirichletEnergy_def (b : X → X → ℝ) (f : X →₀ ℝ) :
    finsuppDirichletEnergy b f = (1 / 2) * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := rfl

/-- `finsuppDirichletEnergy b f` coincides with the zero-potential quadratic Schrödinger form
`schrodingerForm b 0 f`. -/
theorem finsuppDirichletEnergy_eq_schrodingerForm (b : X → X → ℝ) (f : X →₀ ℝ) :
    finsuppDirichletEnergy b f = schrodingerForm b 0 f := by
  rw [finsuppDirichletEnergy_def, schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact congrArg _ (tsum_congr fun _ ↦ by ring)

@[simp, grind =] lemma finsuppDirichletEnergy_zero (b : X → X → ℝ) :
    finsuppDirichletEnergy b (0 : X →₀ ℝ) = 0 := by simp [finsuppDirichletEnergy_def]

lemma finsuppDirichletEnergy_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) :
    0 ≤ finsuppDirichletEnergy b f :=
  mul_nonneg (by norm_num) (tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _))

lemma two_mul_finsuppDirichletEnergy (b : X → X → ℝ) (f : X →₀ ℝ) :
    2 * finsuppDirichletEnergy b f = ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  rw [finsuppDirichletEnergy_def]; ring

private lemma summable_prod_dyadicTrunc_sq_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) : Summable fun p : ℤ × (X × X) ↦
      b p.2.1 p.2.2 * (dyadicTrunc f p.1 p.2.2 - dyadicTrunc f p.1 p.2.1) ^ 2 := by
  let G : (X × X) × ℤ → ℝ := fun r ↦
    b r.1.1 r.1.2 * (dyadicTrunc f r.2 r.1.2 - dyadicTrunc f r.2 r.1.1) ^ 2
  have hG_nn : ∀ r, 0 ≤ G r := fun r ↦ mul_nonneg (hb.nonneg r.1.1 r.1.2) (sq_nonneg _)
  refine (Equiv.prodComm (X × X) ℤ).summable_iff.mp ((summable_prod_of_nonneg hG_nn).mpr
    ⟨fun q ↦ (summable_sq_dyadicTrunc_sub f q.1 q.2).mul_left (b q.1 q.2), ?_⟩)
  refine Summable.of_nonneg_of_le (fun q ↦ tsum_nonneg fun k ↦ hG_nn (q, k)) (fun q ↦ ?_)
    (summable_weight_mul_sq_sub hb f)
  dsimp only [G]; rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_sq_dyadicTrunc_sub_le f q.1 q.2) (hb.nonneg q.1 q.2)

/-- Summability over $k \in \mathbb{Z}$ of the unnormalized Dirichlet energies of $f_k$. -/
theorem summable_tsum_weight_mul_sq_dyadicTrunc_sub {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) : Summable fun k : ℤ ↦
      ∑' q : X × X, b q.1 q.2 * (dyadicTrunc f k q.2 - dyadicTrunc f k q.1) ^ 2 :=
  ((summable_prod_of_nonneg (fun p : ℤ × (X × X) ↦
    mul_nonneg (hb.nonneg p.2.1 p.2.2) (sq_nonneg _))).mp
    (summable_prod_dyadicTrunc_sq_sub hb f)).2

/-- **Tonelli dyadic energy bound**: the sum over $k \in \mathbb{Z}$ of the quadratic edge sums of
$f_k$ is bounded above by the quadratic edge sum of $f$. -/
theorem tsum_finsuppDirichletEnergy_dyadicTrunc_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) :
    (∑' k : ℤ, ∑' q : X × X, b q.1 q.2 * (dyadicTrunc f k q.2 - dyadicTrunc f k q.1) ^ 2) ≤
      ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  have hprod := summable_prod_dyadicTrunc_sq_sub hb f
  rw [← hprod.tsum_comm' (fun k ↦ summable_weight_mul_sq_sub hb (dyadicTrunc f k))
    (fun q ↦ (summable_sq_dyadicTrunc_sub f q.1 q.2).mul_left (b q.1 q.2))]
  have h1 := ((summable_prod_of_nonneg (fun r : (X × X) × ℤ ↦
    mul_nonneg (hb.nonneg r.1.1 r.1.2) (sq_nonneg _))).mp
    ((Equiv.prodComm (X × X) ℤ).summable_iff.mpr hprod)).2
  refine h1.tsum_le_tsum (fun q ↦ ?_) (summable_weight_mul_sq_sub hb f)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_sq_dyadicTrunc_sub_le f q.1 q.2) (hb.nonneg q.1 q.2)

/-- Summability over $k \in \mathbb{Z}$ of `finsuppDirichletEnergy b (dyadicTrunc f k)`. -/
theorem summable_finsuppDirichletEnergy_dyadicTrunc {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) :
    Summable fun k : ℤ ↦ finsuppDirichletEnergy b (dyadicTrunc f k) :=
  (summable_tsum_weight_mul_sq_dyadicTrunc_sub hb f).mul_left (1 / 2)

/-- `finsuppDirichletEnergy` formulation of `tsum_finsuppDirichletEnergy_dyadicTrunc_le`. -/
theorem tsum_finsuppDirichletEnergy_comp_dyadicTrunc_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    (f : X →₀ ℝ) :
    ∑' k : ℤ, finsuppDirichletEnergy b (dyadicTrunc f k) ≤ finsuppDirichletEnergy b f := by
  simp_rw [finsuppDirichletEnergy_def]; rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_finsuppDirichletEnergy_dyadicTrunc_le hb f) (by norm_num)

private lemma summable_and_rpow_le_tsum_zpow {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (Summable fun k : ℤ ↦ if (2 : ℝ) ^ k ≤ t then (2 : ℝ) ^ (p * (k : ℝ)) else 0) ∧
      t ^ p ≤ ((2 : ℝ) ^ p - 1) *
        ∑' k : ℤ, if (2 : ℝ) ^ k ≤ t then (2 : ℝ) ^ (p * (k : ℝ)) else 0 := by
  set r : ℝ := (2 : ℝ) ^ p
  have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two hp
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_inv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hr_inv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
  obtain ⟨K, hK_le, hK_lt⟩ := exists_mem_Ico_zpow ht (one_lt_two (α := ℝ))
  have hiff : ∀ k : ℤ, (2 : ℝ) ^ k ≤ t ↔ k ≤ K := fun k ↦
    ⟨fun hk ↦ by
      by_contra hgt
      exact not_lt_of_ge
        ((zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr (not_le.mp hgt))).trans hk) hK_lt,
     fun hk ↦ (zpow_le_zpow_right₀ one_le_two hk).trans hK_le⟩
  let g : ℤ → ℝ := fun k ↦ if k ≤ K then r ^ k else 0
  rw [show (fun k : ℤ ↦ if (2 : ℝ) ^ k ≤ t then (2 : ℝ) ^ (p * (k : ℝ)) else 0) = g by
    ext k; simp [g, r, hiff k, Real.rpow_mul two_pos.le, Real.rpow_intCast]]
  let e : ℕ → ℤ := fun n ↦ K - (n : ℤ)
  have he_inj : Function.Injective e := fun _ _ hmn ↦ by dsimp only [e] at hmn; omega
  have hg_vanish : ∀ k ∉ Set.range e, g k = 0 := fun k hk ↦ by
    have hgt : ¬ k ≤ K := fun hle ↦ hk ⟨(K - k).toNat, by
      dsimp only [e]; have := sub_nonneg.mpr hle; omega⟩
    simp [g, hgt]
  have hge_term : g ∘ e = fun n : ℕ ↦ r ^ K * (r⁻¹) ^ n := by
    ext n; have hle : K - (n : ℤ) ≤ K := by omega
    simp only [Function.comp_apply, g, e, hle, ↓reduceIte]
    rw [sub_eq_add_neg, zpow_add₀ hr_pos.ne', zpow_neg, zpow_natCast, inv_pow]
  refine ⟨(he_inj.summable_iff hg_vanish).mp <|
    hge_term ▸ (summable_geometric_of_lt_one hr_inv_nn hr_inv_lt1).mul_left (r ^ K), ?_⟩
  have htsum : ∑' k : ℤ, g k = r ^ K * (1 - r⁻¹)⁻¹ := by
    rw [← he_inj.tsum_eq fun k hk ↦ by by_contra hnot; exact hk (hg_vanish k hnot)]
    change (∑' n : ℕ, (g ∘ e) n) = _
    rw [hge_term, tsum_mul_left, tsum_geometric_of_lt_one hr_inv_nn hr_inv_lt1]
  rw [htsum, show (r - 1) * (r ^ K * (1 - r⁻¹)⁻¹) = r ^ (K + 1) by
    have h1 : 1 - r⁻¹ ≠ 0 := sub_ne_zero.mpr hr_inv_lt1.ne'
    rw [zpow_add_one₀ hr_pos.ne']; field_simp [h1, hr_pos.ne']]
  refine (Real.rpow_le_rpow ht.le hK_lt.le hp.le).trans_eq ?_
  rw [← Real.rpow_intCast 2 (K + 1), ← Real.rpow_mul two_pos.le, mul_comm,
    Real.rpow_mul two_pos.le, Real.rpow_intCast]

private lemma dyadic_vertexMeasure_eq_sum_support (b : X → X → ℝ) (p : ℝ) (f : X →₀ ℝ) (k : ℤ) :
    (2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1)) = ∑ x ∈ f.support,
      (if (2 : ℝ) ^ k ≤ |f x| then (2 : ℝ) ^ (p * (k : ℝ)) else 0) * weightedDegree b x := by
  rw [vertexMeasure_def, dyadicUpperFinset_def, sub_add_cancel, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- For every $p > 0$ and $f \in C_c(X)$, the dyadic superlevel series
$\sum_{k \in \mathbb{Z}} 2^{p k} \mu(W_{k - 1}(f))$ is summable. -/
theorem summable_dyadic_vertexMeasure (b : X → X → ℝ) {p : ℝ} (hp : 0 < p) (f : X →₀ ℝ) :
    Summable fun k : ℤ ↦
      (2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1)) := by
  simp_rw [dyadic_vertexMeasure_eq_sum_support]; exact summable_sum fun x hx ↦
    (summable_and_rpow_le_tsum_zpow hp (abs_pos.mpr (Finsupp.mem_support_iff.mp hx))).1.mul_right _

/-- Upper bound for the weighted $\ell^p$ norm of $f \in C_c(X)$ ($p > 0$) in terms of the dyadic
superlevel series:
$\sum_{x \in \mathrm{supp}(f)} |f(x)|^p \deg_b(x) \le
(2^p - 1) \sum_{k \in \mathbb{Z}} 2^{p k} \mu(W_{k - 1}(f))$. -/
theorem sum_rpow_weightedDegree_le_dyadic {b : X → X → ℝ} (hb : IsGraphWeight b) {p : ℝ}
    (hp : 0 < p) (f : X →₀ ℝ) : ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x ≤
      ((2 : ℝ) ^ p - 1) *
        ∑' k : ℤ, (2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1)) := by
  simp_rw [dyadic_vertexMeasure_eq_sum_support]
  rw [Summable.tsum_finsetSum fun x hx ↦ (summable_and_rpow_le_tsum_zpow hp
    (abs_pos.mpr (Finsupp.mem_support_iff.mp hx))).1.mul_right (weightedDegree b x), Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [tsum_mul_right, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (summable_and_rpow_le_tsum_zpow hp (abs_pos.mpr (Finsupp.mem_support_iff.mp hx))).2
    (weightedDegree_nonneg hb x)

end TelescopingAndEnergy

end WeightedGraph
