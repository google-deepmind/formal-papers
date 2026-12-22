/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tailed $\ell_0$-Approximation, Hard Thresholding, and Splitting Equivalence

This module develops the foundational theory of the $m$-sparse set
$\Omega_m := \{w \in \mathbb{R}^\iota : \|w\|_0 \le m\}$, its characteristic indicator $\iota_m$,
$m$-largest-absolute-value ($m$-LAV) index sets, the set-valued $m$-hard-thresholding operator
$\mathcal{S}_m$, and the tailed $\ell_0$-approximation $\tilde{\iota}_{m, \gamma}$.

We prove that $\mathcal{S}_m(w)$ coincides with both the Euclidean metric projection set
`NormedSpace.metricProjSet (sparseSet ι m) w` and the Moreau–Yosida resolvent of $\iota_m$, that
$\tilde{\iota}_{m, \gamma}$ equals the Moreau–Yosida envelope of $\iota_m$ and converges
monotonically to $\iota_m$ in $\overline{\mathbb{R}}$ as $\gamma \searrow 0$, and that replacing
$\iota_m(A v)$ by $\tilde{\iota}_{m, \gamma}(A v)$ in any composite objective $P(v) +
\tilde{\iota}_{m, \gamma}(A v)$ is equivalent to two-variable splitting over $(v, y)$.

## Main definitions

* `PaperLib.Optimization.sparseSet`: the $m$-sparse set on `EuclideanSpace ℝ ι`.
* `PaperLib.Optimization.sparseIndicator`: the characteristic indicator $\iota_m$ of `sparseSet`.
* `PaperLib.Optimization.IsTopKSupport`: predicate for $m$-largest-absolute-value ($m$-LAV) index
  sets.
* `PaperLib.Optimization.restrictSupport`: coordinate restriction of a vector to a finite index
  set.
* `PaperLib.Optimization.hardThresholdSet`: the set-valued $m$-hard-thresholding operator
  $\mathcal{S}_m$.
* `PaperLib.Optimization.tailedL0Approx`: the tailed $\ell_0$-approximation
  $\tilde{\iota}_{m, \gamma}$.

## Main results

* `PaperLib.Optimization.isClosed_sparseSet`, `PaperLib.Optimization.isSemialgebraic_sparseSet`,
  `PaperLib.Optimization.lowerSemicontinuous_sparseIndicator`,
  `PaperLib.Optimization.isSemialgebraicEReal_sparseIndicator`: topological and semialgebraic
  regularity of $\Omega_m$ and $\iota_m$.
* `PaperLib.Optimization.exists_isTopKSupport`, `PaperLib.Optimization.IsTopKSupport.sum_sq_ge`,
  `PaperLib.Optimization.IsTopKSupport.sum_sq_eq`,
  `PaperLib.Optimization.IsTopKSupport.eq_zero_of_notMem_of_l0Norm_le`: existence, squared-norm
  maximality, and invariance of $m$-LAV supports.
* `PaperLib.Optimization.mem_hardThresholdSet_iff_forall_norm_sub_sq_le`,
  `PaperLib.Optimization.mem_hardThresholdSet_iff_mem_metricProjSet`,
  `PaperLib.Optimization.moreauYosidaResolvent_sparseIndicator_eq_hardThresholdSet`:
  best-approximation, metric-projection, and Moreau–Yosida resolvent characterizations of
  $\mathcal{S}_m$.
* `PaperLib.Optimization.tailedL0Approx_eq_of_isTopKSupport`,
  `PaperLib.Optimization.tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet`,
  `PaperLib.Optimization.antitoneOn_tailedL0Approx`,
  `PaperLib.Optimization.tendsto_tailedL0Approx_atTop_of_lt_l0Norm`,
  `PaperLib.Optimization.tendsto_coe_tailedL0Approx_eq_sparseIndicator`,
  `PaperLib.Optimization.moreauYosida_sparseIndicator_eq_tailedL0Approx`:
  well-definedness, monotone convergence as $\gamma \searrow 0$, and Moreau–Yosida envelope
  identity for $\tilde{\iota}_{m, \gamma}$.
* `PaperLib.Optimization.tailedSplit_eq_of_mem_hardThresholdSet`,
  `PaperLib.Optimization.tailedSplit_le_of_mem_hardThresholdSet`,
  `PaperLib.Optimization.mem_hardThresholdSet_of_isMinOn_tailedSplit`,
  `PaperLib.Optimization.isMinOn_tailedSplit_iff`:
  two-variable splitting equivalence for composite tailed $\ell_0$-minimization.

## References

* T. Blumensath and M. E. Davies, *Iterative hard thresholding for compressed sensing*,
  Applied and Computational Harmonic Analysis (2009), DOI `10.1016/j.acha.2009.04.002`.
* T. Blumensath and M. E. Davies, *Normalized iterative hard thresholding: guaranteed stability
  and performance*, IEEE Journal of Selected Topics in Signal Processing (2010),
  DOI `10.1109/jstsp.2010.2042411`.
* S. Foucart, *Hard thresholding pursuit: an algorithm for compressive sensing*,
  SIAM Journal on Numerical Analysis (2011), DOI `10.1137/100806278`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2017), DOI `10.1007/978-3-319-48311-5`.
* A. Beck, *First-Order Methods in Optimization*, SIAM (2017), DOI `10.1137/1.9781611974997`.
* Yizun Lin, Yangyu Zhang, Zhao-Rong Lai, Cheng Li, *Autonomous Sparse Mean-CVaR Portfolio
  Optimization*, arXiv:2405.08047 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace PaperLib.Optimization

/-! ### 1. The $m$-sparse set $\Omega_m$ and its characteristic indicator $\iota_m$ -/

section SparseSet

/-- The $m$-sparse set $\Omega_m := \{w \in \mathbb{R}^\iota : \|w\|_0 \le m\}$ on
`EuclideanSpace ℝ ι`. -/
def sparseSet (ι : Type*) [Fintype ι] (m : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {w : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm w ≤ m}

/-- Definitional expansion of `PaperLib.Optimization.sparseSet`. -/
theorem sparseSet_def (ι : Type*) [Fintype ι] (m : ℕ) :
    sparseSet ι m = {w : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm w ≤ m} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sparseSet`. -/
@[simp, grind =]
theorem mem_sparseSet_iff {ι : Type*} [Fintype ι] {m : ℕ} {w : EuclideanSpace ℝ ι} :
    w ∈ sparseSet ι m ↔ EuclideanSpace.l0Norm w ≤ m := Iff.rfl

private lemma mem_sparseSet_iff_exists_finset {ι : Type*} [Fintype ι] {m : ℕ}
    {w : EuclideanSpace ℝ ι} :
    w ∈ sparseSet ι m ↔ ∃ S : Finset ι, S.card ≤ m ∧ ∀ i : ι, i ∉ S → w i = 0 := by
  classical
  rw [mem_sparseSet_iff, EuclideanSpace.l0Norm_def]
  refine ⟨fun h ↦ ⟨Finset.univ.filter (fun i : ι ↦ w i ≠ 0), h, fun i hi ↦ ?_⟩,
    fun ⟨S, hS, hzero⟩ ↦ (Finset.card_le_card fun i hi ↦ ?_).trans hS⟩
  · by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  · by_contra hiS
    exact (Finset.mem_filter.mp hi).2 (hzero i hiS)

/-- The zero vector belongs to `PaperLib.Optimization.sparseSet ι m` for every sparsity level
$m$. -/
theorem zero_mem_sparseSet (ι : Type*) [Fintype ι] (m : ℕ) :
    (0 : EuclideanSpace ℝ ι) ∈ sparseSet ι m := by
  rw [mem_sparseSet_iff, EuclideanSpace.l0Norm_zero]
  exact Nat.zero_le m

/-- `PaperLib.Optimization.sparseSet ι m` is always nonempty (it contains `0`). -/
theorem sparseSet_nonempty (ι : Type*) [Fintype ι] (m : ℕ) :
    (sparseSet ι m).Nonempty :=
  ⟨0, zero_mem_sparseSet ι m⟩

/-- `PaperLib.Optimization.sparseSet ι m` is a closed subset of `EuclideanSpace ℝ ι`. -/
theorem isClosed_sparseSet (ι : Type*) [Fintype ι] (m : ℕ) :
    IsClosed (sparseSet ι m) := by
  rw [show sparseSet ι m =
      ⋃ S ∈ {S : Finset ι | S.card ≤ m},
        ⋂ i ∈ {i : ι | i ∉ S}, (fun w : EuclideanSpace ℝ ι ↦ w i) ⁻¹' {0} by
    ext w
    rw [mem_sparseSet_iff_exists_finset]
    simp]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦
    isClosed_biInter fun _ _ ↦ isClosed_singleton.preimage (by fun_prop)

/-- In coordinates `Fin n → ℝ`, `PaperLib.Optimization.sparseSet (Fin n) m` is semialgebraic. -/
theorem isSemialgebraic_sparseSet (n m : ℕ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | WithLp.toLp 2 x ∈ sparseSet (Fin n) m} := by
  rw [show {x : Fin n → ℝ | WithLp.toLp 2 x ∈ sparseSet (Fin n) m} =
      ⋃ S ∈ {S : Finset (Fin n) | S.card ≤ m},
        ⋂ i ∈ {i : Fin n | i ∉ S},
          {x : Fin n → ℝ | MvPolynomial.eval x (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = 0} by
    ext x
    simp only [Set.mem_ofPred_eq, mem_sparseSet_iff_exists_finset, Set.mem_iUnion, Set.mem_iInter,
      MvPolynomial.eval_X, exists_prop]]
  exact TauCeti.IsSemialgebraic.biUnion (Set.toFinite _) fun _ _ ↦
    TauCeti.IsSemialgebraic.biInter (Set.toFinite _) fun _ _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _

/-- The characteristic indicator $\iota_m := \delta_{\Omega_m} : \mathbb{R}^\iota \to
\overline{\mathbb{R}}$ of the $m$-sparse set `PaperLib.Optimization.sparseSet ι m`. -/
noncomputable def sparseIndicator (ι : Type*) [Fintype ι] (m : ℕ) :
    EuclideanSpace ℝ ι → EReal :=
  VariationalAnalysis.charIndicator (sparseSet ι m)

/-- Definitional expansion of `PaperLib.Optimization.sparseIndicator`. -/
theorem sparseIndicator_def (ι : Type*) [Fintype ι] (m : ℕ) :
    sparseIndicator ι m = VariationalAnalysis.charIndicator (sparseSet ι m) := by rfl

/-- On any $m$-sparse vector $w \in \Omega_m$, `PaperLib.Optimization.sparseIndicator ι m w = 0`. -/
@[simp, grind =]
theorem sparseIndicator_of_mem {ι : Type*} [Fintype ι] {m : ℕ} {w : EuclideanSpace ℝ ι}
    (hw : w ∈ sparseSet ι m) : sparseIndicator ι m w = 0 :=
  VariationalAnalysis.charIndicator_of_mem hw

/-- Outside $\Omega_m$, `PaperLib.Optimization.sparseIndicator ι m w = ⊤`. -/
@[simp, grind =]
theorem sparseIndicator_of_notMem {ι : Type*} [Fintype ι] {m : ℕ} {w : EuclideanSpace ℝ ι}
    (hw : w ∉ sparseSet ι m) : sparseIndicator ι m w = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hw

/-- `PaperLib.Optimization.sparseIndicator ι m` never takes the value $-\infty$. -/
@[simp, grind .]
theorem sparseIndicator_ne_bot (ι : Type*) [Fintype ι] (m : ℕ) (w : EuclideanSpace ℝ ι) :
    sparseIndicator ι m w ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot (sparseSet ι m) w

/-- `PaperLib.Optimization.sparseIndicator ι m` is everywhere nonnegative. -/
theorem sparseIndicator_nonneg (ι : Type*) [Fintype ι] (m : ℕ) (w : EuclideanSpace ℝ ι) :
    0 ≤ sparseIndicator ι m w :=
  VariationalAnalysis.charIndicator_nonneg (sparseSet ι m) w

/-- `PaperLib.Optimization.sparseIndicator ι m` is lower semicontinuous on `EuclideanSpace ℝ ι`. -/
theorem lowerSemicontinuous_sparseIndicator (ι : Type*) [Fintype ι] (m : ℕ) :
    LowerSemicontinuous (sparseIndicator ι m) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_sparseSet ι m)

/-- In coordinates `Fin n → ℝ`, `PaperLib.Optimization.sparseIndicator (Fin n) m` is
`VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_sparseIndicator (n m : ℕ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin n → ℝ ↦ sparseIndicator (Fin n) m (WithLp.toLp 2 x)) := by
  have heq : (fun x : Fin n → ℝ ↦ sparseIndicator (Fin n) m (WithLp.toLp 2 x)) =
      VariationalAnalysis.charIndicator
        {x : Fin n → ℝ | WithLp.toLp 2 x ∈ sparseSet (Fin n) m} := by
    ext x
    by_cases hx : WithLp.toLp 2 x ∈ sparseSet (Fin n) m
    · rw [sparseIndicator_of_mem hx,
        VariationalAnalysis.charIndicator_of_mem (S := {x | WithLp.toLp 2 x ∈ sparseSet (Fin n) m})
          hx]
    · rw [sparseIndicator_of_notMem hx,
        VariationalAnalysis.charIndicator_of_notMem
          (S := {x | WithLp.toLp 2 x ∈ sparseSet (Fin n) m}) hx]
  rw [heq]
  exact VariationalAnalysis.isSemialgebraicEReal_charIndicator (isSemialgebraic_sparseSet n m)

end SparseSet

/-! ### 2. $m$-LAV supports (`IsTopKSupport`) -/

section TopKSupport

variable {ι : Type*} [Fintype ι]

/-- A subset $J \subseteq \iota$ is an $m$-largest-absolute-value ($m$-LAV) index set of
$w \in \mathbb{R}^\iota$ if $|J| = \min(m, |\iota|)$ and $|w_j| \le |w_i|$ for all $i \in J$ and
$j \notin J$. -/
def IsTopKSupport (m : ℕ) (w : EuclideanSpace ℝ ι) (J : Finset ι) : Prop :=
  Matrix.IsTopMagnitudeSupport m (WithLp.ofLp w) J

/-- Definitional expansion of `PaperLib.Optimization.IsTopKSupport`. -/
theorem isTopKSupport_def (m : ℕ) (w : EuclideanSpace ℝ ι) (J : Finset ι) :
    IsTopKSupport m w J = Matrix.IsTopMagnitudeSupport m (WithLp.ofLp w) J := by rfl

/-- Simplification equivalence for `PaperLib.Optimization.IsTopKSupport`. -/
@[grind =]
theorem isTopKSupport_iff {m : ℕ} {w : EuclideanSpace ℝ ι} {J : Finset ι} :
    IsTopKSupport m w J ↔
      J.card = min m (Fintype.card ι) ∧ ∀ i ∈ J, ∀ j ∉ J, |w j| ≤ |w i| :=
  Matrix.isTopMagnitudeSupport_iff

/-- Every vector $w \in \mathbb{R}^\iota$ admits at least one $m$-LAV index set. -/
theorem exists_isTopKSupport (m : ℕ) (w : EuclideanSpace ℝ ι) :
    ∃ J : Finset ι, IsTopKSupport m w J :=
  Matrix.exists_isTopMagnitudeSupport m (WithLp.ofLp w)

/-- Every $m$-LAV index set has cardinality at most $m$. -/
theorem IsTopKSupport.card_le {m : ℕ} {w : EuclideanSpace ℝ ι} {J : Finset ι}
    (hJ : IsTopKSupport m w J) : J.card ≤ m :=
  (isTopKSupport_iff.mp hJ).1 ▸ min_le_left m (Fintype.card ι)

/-- Squared-norm maximality of an $m$-LAV index set over all subsets of cardinality at most $m$. -/
theorem IsTopKSupport.sum_sq_ge {m : ℕ} {w : EuclideanSpace ℝ ι} {J : Finset ι}
    (hJ : IsTopKSupport m w J) {T : Finset ι} (hT : T.card ≤ m) :
    ∑ i ∈ T, w i ^ 2 ≤ ∑ i ∈ J, w i ^ 2 := by
  classical
  have ⟨hJ_card, hJ_ord⟩ := isTopKSupport_iff.mp hJ
  have hT_le_J : T.card ≤ J.card := hJ_card ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ J).card ≤ (J \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T J
    have h2 := Finset.card_sdiff_add_card_inter J T
    rw [Finset.inter_comm J T] at h2
    omega
  have hsdiff_le : ∑ j ∈ T \ J, w j ^ 2 ≤ ∑ i ∈ J \ T, w i ^ 2 := by
    by_cases hemp : T \ J = ∅
    · rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (T \ J) (fun j ↦ w j ^ 2)
      (Finset.ne_empty_iff_nonempty.mp hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (sq_nonneg (w j₀)) hcard_sdiff)).trans <|
      Finset.card_nsmul_le_sum (J \ T) (fun i ↦ w i ^ 2) (w j₀ ^ 2) fun i hi ↦ by
        rw [← sq_abs (w j₀), ← sq_abs (w i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hJ_ord i (Finset.mem_sdiff.mp hi).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T J) (f := fun i ↦ w i ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter J T) (f := fun i ↦ w i ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2
  rw [Finset.inter_comm J T] at h2
  linarith

/-- Any two $m$-LAV index sets of the same vector $w$ share identical head and tail squared
sums. -/
theorem IsTopKSupport.sum_sq_eq [DecidableEq ι] {m : ℕ} {w : EuclideanSpace ℝ ι}
    {J₁ J₂ : Finset ι} (h₁ : IsTopKSupport m w J₁) (h₂ : IsTopKSupport m w J₂) :
    (∑ i ∈ J₁, w i ^ 2 = ∑ i ∈ J₂, w i ^ 2) ∧
      (∑ j ∈ J₁ᶜ, w j ^ 2 = ∑ j ∈ J₂ᶜ, w j ^ 2) := by
  classical
  have hhead : ∑ i ∈ J₁, w i ^ 2 = ∑ i ∈ J₂, w i ^ 2 :=
    le_antisymm (h₂.sum_sq_ge h₁.card_le) (h₁.sum_sq_ge h₂.card_le)
  have hcompl : ∀ J : Finset ι, ∑ j ∈ Jᶜ, w j ^ 2 = (∑ i : ι, w i ^ 2) - ∑ i ∈ J, w i ^ 2 := by
    intro J
    have hsplit := Finset.sum_add_sum_compl J (fun i : ι ↦ w i ^ 2)
    linarith
  exact ⟨hhead, by rw [hcompl J₁, hcompl J₂, hhead]⟩

/-- If $\|w\|_0 \le m$, then every $m$-LAV index set $J$ of $w$ contains all nonzero coordinates
of $w$, i.e., $w_j = 0$ for all $j \notin J$. -/
theorem IsTopKSupport.eq_zero_of_notMem_of_l0Norm_le {m : ℕ} {w : EuclideanSpace ℝ ι}
    {J : Finset ι} (hJ : IsTopKSupport m w J) (hw : EuclideanSpace.l0Norm w ≤ m)
    {j : ι} (hj : j ∉ J) : w j = 0 := by
  classical
  by_contra hwj
  have ⟨hJ_card, hJ_ord⟩ := isTopKSupport_iff.mp hJ
  have hpos : ∀ i ∈ insert j J, w i ≠ 0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiJ
    · exact hwj
    · intro hwi
      have hle := hJ_ord i hiJ j hj
      rw [hwi, abs_zero] at hle
      exact hwj (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have hsub : insert j J ⊆ Finset.univ.filter (fun i : ι ↦ w i ≠ 0) :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos i hi⟩
  have hcard_le : (insert j J).card ≤ EuclideanSpace.l0Norm w := by
    rw [EuclideanSpace.l0Norm_def]
    exact Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj, hJ_card] at hcard_le
  have hle_univ : EuclideanSpace.l0Norm w ≤ Fintype.card ι := EuclideanSpace.l0Norm_le_card w
  have : min m (Fintype.card ι) + 1 ≤ min m (Fintype.card ι) :=
    hcard_le.trans (le_min hw hle_univ)
  omega

private lemma isTopKSupport_of_max_sum_sq {m : ℕ} {w : EuclideanSpace ℝ ι} {J : Finset ι}
    (hcard : J.card = min m (Fintype.card ι))
    (hmax : ∀ T : Finset ι, T.card ≤ m → ∑ i ∈ T, w i ^ 2 ≤ ∑ i ∈ J, w i ^ 2) :
    IsTopKSupport m w J := by
  classical
  refine isTopKSupport_iff.mpr ⟨hcard, fun i hi j hj ↦ ?_⟩
  have hj_not : j ∉ J.erase i := fun hm ↦ hj (Finset.mem_of_mem_erase hm)
  have hle := hmax (insert j (J.erase i)) (by
    rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hcard]
    exact min_le_left _ _)
  rw [Finset.sum_insert hj_not] at hle
  have hJ := Finset.add_sum_erase J (fun k ↦ w k ^ 2) hi
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs, sq_abs]; linarith)

end TopKSupport

/-! ### 3. Coordinate restriction and set-valued hard thresholding $\mathcal{S}_m$ -/

section RestrictSupport

variable {ι : Type*}

/-- Coordinate restriction of $w \in \mathbb{R}^\iota$ to a finite index set $J \subseteq \iota$:
keeps $w_i$ for $i \in J$ and sets $0$ for $i \notin J$. -/
noncomputable def restrictSupport (J : Finset ι) (w : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := by
  classical exact WithLp.toLp 2 fun i ↦ if i ∈ J then w i else 0

/-- Definitional expansion of `PaperLib.Optimization.restrictSupport`. -/
theorem restrictSupport_def (J : Finset ι) (w : EuclideanSpace ℝ ι) :
    restrictSupport J w = (by classical exact WithLp.toLp 2 fun i ↦ if i ∈ J then w i else 0) :=
  by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.restrictSupport`. -/
@[simp, grind =]
theorem restrictSupport_apply [DecidableEq ι] (J : Finset ι) (w : EuclideanSpace ℝ ι) (i : ι) :
    restrictSupport J w i = if i ∈ J then w i else 0 := by
  classical simp [restrictSupport]

end RestrictSupport

section HardThreshold

variable {ι : Type*} [Fintype ι]

/-- If $|J| \le m$, then `PaperLib.Optimization.restrictSupport J w` belongs to `sparseSet ι m`. -/
theorem restrictSupport_mem_sparseSet {m : ℕ} {J : Finset ι} (hJ : J.card ≤ m)
    (w : EuclideanSpace ℝ ι) : restrictSupport J w ∈ sparseSet ι m := by
  classical
  refine mem_sparseSet_iff_exists_finset.mpr ⟨J, hJ, fun i hi ↦ ?_⟩
  simp [hi]

/-- Exact squared Euclidean distance from $w$ to its restriction onto $J$:
$\|w - \mathrm{restrict}_J(w)\|_2^2 = \sum_{j \in J^c} w_j^2$. -/
theorem norm_sub_restrictSupport_sq_eq_sum_compl [DecidableEq ι] (J : Finset ι)
    (w : EuclideanSpace ℝ ι) :
    ‖w - restrictSupport J w‖ ^ 2 = ∑ j ∈ Jᶜ, w j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsplit := (Finset.sum_add_sum_compl J (fun i : ι ↦ (w - restrictSupport J w) i ^ 2)).symm
  rw [hsplit]
  have hJ0 : ∑ i ∈ J, (w - restrictSupport J w) i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  have hJc : ∑ j ∈ Jᶜ, (w - restrictSupport J w) j ^ 2 = ∑ j ∈ Jᶜ, w j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]
  rw [hJ0, zero_add, hJc]

/-- The set-valued $m$-hard-thresholding operator
$\mathcal{S}_m(w) := \{\mathrm{restrict}_J(w) : J \text{ is an } m\text{-LAV support of } w\}$. -/
def hardThresholdSet (m : ℕ) (w : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {y : EuclideanSpace ℝ ι | ∃ J : Finset ι, IsTopKSupport m w J ∧ y = restrictSupport J w}

/-- Definitional expansion of `PaperLib.Optimization.hardThresholdSet`. -/
theorem hardThresholdSet_def (m : ℕ) (w : EuclideanSpace ℝ ι) :
    hardThresholdSet m w =
      {y : EuclideanSpace ℝ ι | ∃ J : Finset ι, IsTopKSupport m w J ∧ y = restrictSupport J w} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.hardThresholdSet`. -/
@[grind =]
theorem mem_hardThresholdSet_iff {m : ℕ} {w y : EuclideanSpace ℝ ι} :
    y ∈ hardThresholdSet m w ↔ ∃ J : Finset ι, IsTopKSupport m w J ∧ y = restrictSupport J w :=
  Iff.rfl

/-- The hard-thresholding set $\mathcal{S}_m(w)$ is always nonempty. -/
theorem hardThresholdSet_nonempty (m : ℕ) (w : EuclideanSpace ℝ ι) :
    (hardThresholdSet m w).Nonempty := by
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  exact ⟨restrictSupport J w, J, hJ, rfl⟩

/-- Every vector in $\mathcal{S}_m(w)$ is $m$-sparse. -/
theorem hardThresholdSet_subset_sparseSet (m : ℕ) (w : EuclideanSpace ℝ ι) :
    hardThresholdSet m w ⊆ sparseSet ι m := by
  rintro y ⟨J, hJ, rfl⟩
  exact restrictSupport_mem_sparseSet hJ.card_le w

/-- If $w \in \Omega_m$, then $\mathcal{S}_m(w) = \{w\}$. -/
theorem hardThresholdSet_eq_singleton_of_mem_sparseSet {m : ℕ} {w : EuclideanSpace ℝ ι}
    (hw : w ∈ sparseSet ι m) : hardThresholdSet m w = {w} := by
  classical
  ext y
  rw [mem_hardThresholdSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨J, hJ, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hy
    ext i
    rw [restrictSupport_apply]
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, hJ.eq_zero_of_notMem_of_l0Norm_le hw hi]
  · rw [hy]
    obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
    refine ⟨J, hJ, ?_⟩
    ext i
    rw [restrictSupport_apply]
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, hJ.eq_zero_of_notMem_of_l0Norm_le hw hi]

private lemma sum_sub_sq_split (w y : EuclideanSpace ℝ ι) {S : Finset ι}
    (hy : ∀ i : ι, i ∉ S → y i = 0) :
    ‖w - y‖ ^ 2 = (∑ i ∈ S, (w i - y i) ^ 2) + ((∑ i : ι, w i ^ 2) - ∑ i ∈ S, w i ^ 2) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 := (Finset.sum_add_sum_compl S (fun i : ι ↦ (w - y) i ^ 2)).symm
  have h2 := (Finset.sum_add_sum_compl S (fun i : ι ↦ w i ^ 2)).symm
  have hSc : ∑ j ∈ Sᶜ, (w - y) j ^ 2 = ∑ j ∈ Sᶜ, w j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [hy j (Finset.mem_compl.mp hj)]
  have hS : ∑ i ∈ S, (w - y) i ^ 2 = ∑ i ∈ S, (w i - y i) ^ 2 := rfl
  linarith

private lemma pad_max_sum_sq_support {m : ℕ} {w : EuclideanSpace ℝ ι} {S₀ : Finset ι}
    (hcard : S₀.card ≤ m)
    (hmax : ∀ T : Finset ι, T.card ≤ m → ∑ i ∈ T, w i ^ 2 ≤ ∑ i ∈ S₀, w i ^ 2) :
    ∃ J : Finset ι, IsTopKSupport m w J ∧ restrictSupport J w = restrictSupport S₀ w := by
  classical
  let r := min m (Fintype.card ι)
  have hle_r : S₀.card ≤ r := le_min hcard (Finset.card_le_univ S₀)
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := S₀ᶜ) (n := r - S₀.card) (by
    rw [Finset.card_compl]
    have : r ≤ Fintype.card ι := min_le_right _ _
    omega)
  have hdisj : Disjoint S₀ E :=
    Finset.disjoint_left.mpr fun i hiS hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiS
  have hE_zero : ∀ i ∈ E, w i = 0 := fun i hiE ↦ by
    have hlt : S₀.card < r := by
      by_contra hge
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp (by omega : E.card = 0) ▸ hiE)
    have hi_not : i ∉ S₀ := Finset.mem_compl.mp (hE_sub hiE)
    have hle := hmax (insert i S₀) (by
      rw [Finset.card_insert_of_notMem hi_not]
      have : r ≤ m := min_le_left _ _
      omega)
    rw [Finset.sum_insert hi_not] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hsum_eq : ∑ i ∈ S₀ ∪ E, w i ^ 2 = ∑ i ∈ S₀, w i ^ 2 := by
    rw [Finset.sum_union hdisj, Finset.sum_eq_zero (s := E) fun i hi ↦ by simp [hE_zero i hi],
      add_zero]
  refine ⟨S₀ ∪ E, isTopKSupport_of_max_sum_sq
    (by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega)
    (fun T hT ↦ hsum_eq ▸ hmax T hT), ?_⟩
  ext i
  rw [restrictSupport_apply, restrictSupport_apply]
  by_cases hiS₀ : i ∈ S₀ <;> by_cases hiE : i ∈ E <;> simp [hiS₀, hiE, hE_zero]

/-- Exact best-approximation characterization of `PaperLib.Optimization.hardThresholdSet`:
$y \in \mathcal{S}_m(w)$ if and only if $y \in \Omega_m$ minimizes $\|w - z\|_2^2$ over
$z \in \Omega_m$. -/
theorem mem_hardThresholdSet_iff_forall_norm_sub_sq_le {m : ℕ} {w y : EuclideanSpace ℝ ι} :
    y ∈ hardThresholdSet m w ↔
      y ∈ sparseSet ι m ∧ ∀ z ∈ sparseSet ι m, ‖w - y‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  classical
  have hcompl : ∀ J : Finset ι,
      ∑ j ∈ Jᶜ, w j ^ 2 = (∑ i : ι, w i ^ 2) - ∑ i ∈ J, w i ^ 2 := fun J ↦ by
    have hsplit := Finset.sum_add_sum_compl J (fun i : ι ↦ w i ^ 2)
    linarith
  refine ⟨fun hy ↦ ?_, fun ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  · refine ⟨hardThresholdSet_subset_sparseSet m w hy, fun z hz ↦ ?_⟩
    rcases mem_hardThresholdSet_iff.mp hy with ⟨J, hJ, rfl⟩
    obtain ⟨S, hS_card, hS_zero⟩ := mem_sparseSet_iff_exists_finset.mp hz
    rw [norm_sub_restrictSupport_sq_eq_sum_compl, hcompl J, sum_sub_sq_split w z hS_zero]
    linarith [hJ.sum_sq_ge hS_card, Finset.sum_nonneg (s := S) fun i _ ↦ sq_nonneg (w i - z i)]
  · obtain ⟨J₀, hJ₀⟩ := exists_isTopKSupport m w
    have hJ₀_mem : restrictSupport J₀ w ∈ sparseSet ι m :=
      restrictSupport_mem_sparseSet hJ₀.card_le w
    obtain ⟨S, hS_card, hS_zero⟩ := mem_sparseSet_iff_exists_finset.mp hy_mem
    have hle_J₀ : ‖w - y‖ ^ 2 ≤ ‖w - restrictSupport J₀ w‖ ^ 2 := hy_min _ hJ₀_mem
    rw [sum_sub_sq_split w y hS_zero, norm_sub_restrictSupport_sq_eq_sum_compl, hcompl J₀] at hle_J₀
    have hdiff_nn : 0 ≤ ∑ i ∈ S, (w i - y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgap_nn : 0 ≤ (∑ i ∈ J₀, w i ^ 2) - ∑ i ∈ S, w i ^ 2 :=
      sub_nonneg.mpr (hJ₀.sum_sq_ge hS_card)
    have hdiff_zero : ∑ i ∈ S, (w i - y i) ^ 2 = 0 := by linarith
    have hsum_eq : ∑ i ∈ S, w i ^ 2 = ∑ i ∈ J₀, w i ^ 2 := by linarith
    have hy_eq : y = restrictSupport S w := by
      ext i
      rw [restrictSupport_apply]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hdiff_zero i hi
        linarith [sq_eq_zero_iff.mp hi0]
      · simp [hi, hS_zero i hi]
    obtain ⟨J, hJ, hJ_eq⟩ :=
      pad_max_sum_sq_support hS_card (fun T hT ↦ hsum_eq.symm ▸ hJ₀.sum_sq_ge hT)
    exact mem_hardThresholdSet_iff.mpr ⟨J, hJ, hy_eq.trans hJ_eq.symm⟩

/-- `PaperLib.Optimization.hardThresholdSet m w` coincides with the Euclidean metric projection set
`NormedSpace.metricProjSet (sparseSet ι m) w`. -/
theorem mem_hardThresholdSet_iff_mem_metricProjSet {m : ℕ} {w y : EuclideanSpace ℝ ι} :
    y ∈ hardThresholdSet m w ↔ y ∈ NormedSpace.metricProjSet (sparseSet ι m) w := by
  rw [mem_hardThresholdSet_iff_forall_norm_sub_sq_le,
    NormedSpace.mem_metricProjSet_iff_forall_dist_le (sparseSet_nonempty ι m)]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Exact Moreau–Yosida resolvent identity for `PaperLib.Optimization.sparseIndicator`:
for every $\tau > 0$, $\mathrm{prox}_{\tau \iota_m}(w) = \mathcal{S}_m(w)$. -/
theorem moreauYosidaResolvent_sparseIndicator_eq_hardThresholdSet (m : ℕ) {τ : ℝ≥0} (hτ : 0 < τ)
    (w : EuclideanSpace ℝ ι) :
    TauCeti.moreauYosidaResolvent (sparseIndicator ι m) τ w = hardThresholdSet m w := by
  rw [sparseIndicator_def, VariationalAnalysis.moreauYosidaResolvent_charIndicator_eq_metricProjSet
    (sparseSet_nonempty ι m) hτ w]
  ext y
  exact mem_hardThresholdSet_iff_mem_metricProjSet.symm

end HardThreshold

/-! ### 4. Tailed $\ell_0$-approximation $\tilde{\iota}_{m, \gamma}$ and Moreau–Yosida envelope -/

section TailedL0Approx

variable {ι : Type*} [Fintype ι]

/-- The tailed $\ell_0$-approximation $\tilde{\iota}_{m, \gamma}(w) :=
\frac{1}{2\gamma} \sum_{j \notin J} w_j^2$, where $J$ is an $m$-LAV index set of $w$. -/
noncomputable def tailedL0Approx (m : ℕ) (γ : ℝ) (w : EuclideanSpace ℝ ι) : ℝ := by
  classical exact (1 / (2 * γ)) * ∑ j ∈ (exists_isTopKSupport m w).chooseᶜ, w j ^ 2

/-- Definitional expansion of `PaperLib.Optimization.tailedL0Approx`. -/
theorem tailedL0Approx_def (m : ℕ) (γ : ℝ) (w : EuclideanSpace ℝ ι) :
    tailedL0Approx m γ w =
      (by classical exact (1 / (2 * γ)) * ∑ j ∈ (exists_isTopKSupport m w).chooseᶜ, w j ^ 2) := by
  rfl

/-- `PaperLib.Optimization.tailedL0Approx m γ w` equals $\frac{1}{2\gamma} \sum_{j \in J^c} w_j^2$
for **any** $m$-LAV index set $J$ of $w$. -/
theorem tailedL0Approx_eq_of_isTopKSupport [DecidableEq ι] {m : ℕ} (γ : ℝ)
    {w : EuclideanSpace ℝ ι} {J : Finset ι} (hJ : IsTopKSupport m w J) :
    tailedL0Approx m γ w = (1 / (2 * γ)) * ∑ j ∈ Jᶜ, w j ^ 2 := by
  classical
  rw [tailedL0Approx_def]
  have hcompl := ((exists_isTopKSupport m w).choose_spec.sum_sq_eq hJ).2
  congr 1
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans hcompl
  ext x
  simp

/-- For any $y \in \mathcal{S}_m(w)$,
$\tilde{\iota}_{m, \gamma}(w) = \frac{1}{2\gamma} \|w - y\|_2^2$. -/
theorem tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet {m : ℕ} (γ : ℝ)
    {w y : EuclideanSpace ℝ ι} (hy : y ∈ hardThresholdSet m w) :
    tailedL0Approx m γ w = (1 / (2 * γ)) * ‖w - y‖ ^ 2 := by
  classical
  rcases mem_hardThresholdSet_iff.mp hy with ⟨J, hJ, rfl⟩
  rw [tailedL0Approx_eq_of_isTopKSupport γ hJ, norm_sub_restrictSupport_sq_eq_sum_compl]

/-- If $\|w\|_0 \le m$, then $\tilde{\iota}_{m, \gamma}(w) = 0$. -/
theorem tailedL0Approx_of_l0Norm_le {m : ℕ} (γ : ℝ) {w : EuclideanSpace ℝ ι}
    (hw : EuclideanSpace.l0Norm w ≤ m) : tailedL0Approx m γ w = 0 := by
  classical
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  rw [tailedL0Approx_eq_of_isTopKSupport γ hJ]
  have hzero : ∑ j ∈ Jᶜ, w j ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hJ.eq_zero_of_notMem_of_l0Norm_le hw (Finset.mem_compl.mp hj), zero_pow two_ne_zero]
  rw [hzero, mul_zero]

private lemma tail_sum_sq_pos_of_lt_l0Norm [DecidableEq ι] {m : ℕ} {w : EuclideanSpace ℝ ι}
    (hw : m < EuclideanSpace.l0Norm w) {J : Finset ι} (hJ : IsTopKSupport m w J) :
    0 < ∑ j ∈ Jᶜ, w j ^ 2 := by
  classical
  have hsub_not : ¬ Finset.univ.filter (fun i : ι ↦ w i ≠ 0) ⊆ J := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    rw [← EuclideanSpace.l0Norm_def] at hcard
    have := hcard.trans hJ.card_le
    omega
  obtain ⟨j₀, hj₀_supp, hj₀_notJ⟩ := Finset.not_subset.mp hsub_not
  have hwj₀ : w j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_supp).2
  have hpos_j₀ : 0 < w j₀ ^ 2 := sq_pos_of_ne_zero hwj₀
  exact lt_of_lt_of_le hpos_j₀
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_compl.mpr hj₀_notJ))

/-- If $m < \|w\|_0$ and $0 < \gamma$, then $\tilde{\iota}_{m, \gamma}(w) > 0$. -/
theorem tailedL0Approx_pos_of_lt_l0Norm {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {w : EuclideanSpace ℝ ι} (hw : m < EuclideanSpace.l0Norm w) :
    0 < tailedL0Approx m γ w := by
  classical
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  rw [tailedL0Approx_eq_of_isTopKSupport γ hJ]
  exact mul_pos (by positivity) (tail_sum_sq_pos_of_lt_l0Norm hw hJ)

/-- For $0 < \gamma$, $\tilde{\iota}_{m, \gamma}(w) \ge 0$. -/
theorem tailedL0Approx_nonneg {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ ι) :
    0 ≤ tailedL0Approx m γ w := by
  classical
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  rw [tailedL0Approx_eq_of_isTopKSupport γ hJ]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For fixed $m$ and $w$, $\gamma \mapsto \tilde{\iota}_{m, \gamma}(w)$ is antitone on
$(0, \infty)$. -/
theorem antitoneOn_tailedL0Approx (m : ℕ) (w : EuclideanSpace ℝ ι) :
    AntitoneOn (fun γ : ℝ ↦ tailedL0Approx m γ w) (Set.Ioi 0) := by
  classical
  intro γ₁ hγ₁ γ₂ _ hle
  dsimp only
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  rw [tailedL0Approx_eq_of_isTopKSupport γ₁ hJ, tailedL0Approx_eq_of_isTopKSupport γ₂ hJ]
  have hinv : 1 / (2 * γ₂) ≤ 1 / (2 * γ₁) :=
    one_div_le_one_div_of_le (mul_pos two_pos hγ₁) (mul_le_mul_of_nonneg_left hle zero_le_two)
  exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When $m < \|w\|_0$, $\tilde{\iota}_{m, \gamma}(w) \to +\infty$ as $\gamma \searrow 0$. -/
theorem tendsto_tailedL0Approx_atTop_of_lt_l0Norm {m : ℕ} {w : EuclideanSpace ℝ ι}
    (hw : m < EuclideanSpace.l0Norm w) :
    Tendsto (fun γ : ℝ ↦ tailedL0Approx m γ w) (𝓝[>] 0) atTop := by
  classical
  obtain ⟨J, hJ⟩ := exists_isTopKSupport m w
  set c : ℝ := (∑ j ∈ Jᶜ, w j ^ 2) / 2
  have hc : 0 < c := half_pos (tail_sum_sq_pos_of_lt_l0Norm hw hJ)
  have hfun : (fun γ : ℝ ↦ tailedL0Approx m γ w) = fun γ : ℝ ↦ c * γ⁻¹ := by
    ext γ
    rw [tailedL0Approx_eq_of_isTopKSupport γ hJ]
    dsimp only [c]
    ring
  rw [hfun]
  exact Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero

/-- Monotone convergence in $\overline{\mathbb{R}}$: for every $w \in \mathbb{R}^\iota$,
$(\tilde{\iota}_{m, \gamma}(w) : \overline{\mathbb{R}}) \to \iota_m(w)$ as $\gamma \searrow 0$. -/
theorem tendsto_coe_tailedL0Approx_eq_sparseIndicator (m : ℕ) (w : EuclideanSpace ℝ ι) :
    Tendsto (fun γ : ℝ ↦ (tailedL0Approx m γ w : EReal)) (𝓝[>] 0)
      (𝓝 (sparseIndicator ι m w)) := by
  by_cases hw : EuclideanSpace.l0Norm w ≤ m
  · have hmem : w ∈ sparseSet ι m := mem_sparseSet_iff.mpr hw
    rw [sparseIndicator_of_mem hmem]
    simp_rw [tailedL0Approx_of_l0Norm_le _ hw, EReal.coe_zero]
    exact tendsto_const_nhds
  · have hnot : w ∉ sparseSet ι m := fun hm ↦ hw (mem_sparseSet_iff.mp hm)
    rw [sparseIndicator_of_notMem hnot]
    exact EReal.tendsto_coe_nhds_top_iff.mpr
      (tendsto_tailedL0Approx_atTop_of_lt_l0Norm (Nat.lt_of_not_ge hw))

/-- Exact Moreau–Yosida envelope identity for `PaperLib.Optimization.sparseIndicator`:
for every $\tau > 0$, $(\iota_m)_\tau(w) = \tilde{\iota}_{m, \tau}(w)$. -/
theorem moreauYosida_sparseIndicator_eq_tailedL0Approx (m : ℕ) {τ : ℝ≥0} (hτ : 0 < τ)
    (w : EuclideanSpace ℝ ι) :
    TauCeti.moreauYosida (sparseIndicator ι m) τ w =
      ((tailedL0Approx m (τ : ℝ) w : ℝ) : EReal) := by
  obtain ⟨y, hy⟩ := hardThresholdSet_nonempty m w
  have hy_res : y ∈ TauCeti.moreauYosidaResolvent (sparseIndicator ι m) τ w := by
    rw [moreauYosidaResolvent_sparseIndicator_eq_hardThresholdSet m hτ w]
    exact hy
  have hEq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.mp hy_res).2
  rw [← hEq, sparseIndicator_of_mem (hardThresholdSet_subset_sparseSet m w hy), zero_add,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
    tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet (τ : ℝ) hy, EReal.coe_eq_coe_iff]
  ring

end TailedL0Approx

/-! ### 5. Two-variable splitting equivalence (`thm:tailed_splitting_equiv`) -/

section TailedSplitting

variable {V ι : Type*} [Fintype ι]

/-- Splitting objective equality on $\mathcal{S}_m(A v)$: whenever $y \in \mathcal{S}_m(A v)$,
$P(v) + \tilde{\iota}_{m, \gamma}(A v) = P(v) + \frac{1}{2\gamma}\|A v - y\|_2^2 + \iota_m(y)$. -/
theorem tailedSplit_eq_of_mem_hardThresholdSet (P : V → EReal) (A : V → EuclideanSpace ℝ ι)
    {m : ℕ} (γ : ℝ) {v : V} {y : EuclideanSpace ℝ ι} (hy : y ∈ hardThresholdSet m (A v)) :
    P v + (tailedL0Approx m γ (A v) : EReal) =
      P v + (((1 / (2 * γ)) * ‖A v - y‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m y := by
  rw [sparseIndicator_of_mem (hardThresholdSet_subset_sparseSet m (A v) hy), add_zero,
    tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet γ hy]

/-- Inner-block optimality in the $y$ variable: for fixed $v$ and $0 < \gamma$, every
$\tilde{y} \in \mathcal{S}_m(A v)$ minimizes
$y \mapsto P(v) + \frac{1}{2\gamma}\|A v - y\|_2^2 + \iota_m(y)$ over $\mathbb{R}^\iota$. -/
theorem tailedSplit_le_of_mem_hardThresholdSet {P : V → EReal} (hP_bot : ∀ v, P v ≠ ⊥)
    (A : V → EuclideanSpace ℝ ι) {m : ℕ} {γ : ℝ} (hγ : 0 < γ) {v : V}
    {yTilde : EuclideanSpace ℝ ι} (hyTilde : yTilde ∈ hardThresholdSet m (A v))
    (y : EuclideanSpace ℝ ι) :
    P v + (((1 / (2 * γ)) * ‖A v - yTilde‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m yTilde ≤
      P v + (((1 / (2 * γ)) * ‖A v - y‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m y := by
  rw [sparseIndicator_of_mem (hardThresholdSet_subset_sparseSet m (A v) hyTilde), add_zero]
  by_cases hy : y ∈ sparseSet ι m
  · rw [sparseIndicator_of_mem hy, add_zero]
    have hsq := (mem_hardThresholdSet_iff_forall_norm_sub_sq_le.mp hyTilde).2 y hy
    have hquad : (1 / (2 * γ)) * ‖A v - yTilde‖ ^ 2 ≤ (1 / (2 * γ)) * ‖A v - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact add_le_add_right (EReal.coe_le_coe_iff.mpr hquad) (P v)
  · rw [sparseIndicator_of_notMem hy,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hP_bot v, EReal.coe_ne_bot _⟩)]
    exact le_top

/-- Any global minimizer $(v^*, y^*)$ of the two-variable splitting objective with
$P(v^*) \ne +\infty$ necessarily satisfies $y^* \in \mathcal{S}_m(A v^*)$. -/
theorem mem_hardThresholdSet_of_isMinOn_tailedSplit {P : V → EReal} (hP_bot : ∀ v, P v ≠ ⊥)
    (A : V → EuclideanSpace ℝ ι) {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {vStar : V} {yStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn
      (fun p : V × EuclideanSpace ℝ ι ↦
        P p.1 + (((1 / (2 * γ)) * ‖A p.1 - p.2‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m p.2)
      Set.univ (vStar, yStar))
    (hPv_top : P vStar ≠ ⊤) :
    yStar ∈ hardThresholdSet m (A vStar) := by
  have hmin' : ∀ p : V × EuclideanSpace ℝ ι,
      P vStar + (((1 / (2 * γ)) * ‖A vStar - yStar‖ ^ 2 : ℝ) : EReal) +
        sparseIndicator ι m yStar ≤
      P p.1 + (((1 / (2 * γ)) * ‖A p.1 - p.2‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m p.2 :=
    isMinOn_univ_iff.mp hmin
  have hPv_coe : ((P vStar).toReal : EReal) = P vStar :=
    EReal.coe_toReal hPv_top (hP_bot vStar)
  have hy_mem : yStar ∈ sparseSet ι m := by
    by_contra hnot
    have h0 := hmin' (vStar, 0)
    rw [sparseIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hP_bot vStar, EReal.coe_ne_bot _⟩),
      sparseIndicator_of_mem (zero_mem_sparseSet ι m), add_zero, ← hPv_coe, ← EReal.coe_add,
      top_le_iff] at h0
    exact EReal.coe_ne_top _ h0
  refine mem_hardThresholdSet_iff_forall_norm_sub_sq_le.mpr ⟨hy_mem, fun z hz ↦ ?_⟩
  have hle := hmin' (vStar, z)
  rw [sparseIndicator_of_mem hy_mem, sparseIndicator_of_mem hz, add_zero, add_zero,
    ← hPv_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hquad : (1 / (2 * γ)) * ‖A vStar - yStar‖ ^ 2 ≤ (1 / (2 * γ)) * ‖A vStar - z‖ ^ 2 := by
    linarith
  have hpos : (0 : ℝ) < 1 / (2 * γ) := by positivity
  exact le_of_mul_le_mul_left hquad hpos

/-- **Two-variable splitting equivalence for tailed $\ell_0$-minimization.**
Whenever $P : V \to \overline{\mathbb{R}}$ satisfies $P(v) \ne -\infty$ for all $v$ and is proper
($\exists v_0,\ P(v_0) \ne +\infty$), a pair $(v^*, y^*)$ minimizes the two-variable splitting
objective $G(v, y) = P(v) + \frac{1}{2\gamma}\|A v - y\|_2^2 + \iota_m(y)$ globally if and only
if $v^*$ minimizes $\Psi(v) = P(v) + \tilde{\iota}_{m, \gamma}(A v)$ globally and
$y^* \in \mathcal{S}_m(A v^*)$. -/
theorem isMinOn_tailedSplit_iff {P : V → EReal} (hP_bot : ∀ v, P v ≠ ⊥)
    (hP_proper : ∃ v₀ : V, P v₀ ≠ ⊤)
    (A : V → EuclideanSpace ℝ ι) {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {vStar : V} {yStar : EuclideanSpace ℝ ι} :
    IsMinOn
      (fun p : V × EuclideanSpace ℝ ι ↦
        P p.1 + (((1 / (2 * γ)) * ‖A p.1 - p.2‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m p.2)
      Set.univ (vStar, yStar) ↔
      IsMinOn (fun v : V ↦ P v + (tailedL0Approx m γ (A v) : EReal)) Set.univ vStar ∧
        yStar ∈ hardThresholdSet m (A vStar) := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hminΨ, hyStar⟩ ⟨v, y⟩ ↦ ?_⟩
  · have hPv_top : P vStar ≠ ⊤ := by
      intro htop
      obtain ⟨v₀, hv₀⟩ := hP_proper
      have h0 := hmin (v₀, 0)
      have hPv₀_coe : ((P v₀).toReal : EReal) = P v₀ := EReal.coe_toReal hv₀ (hP_bot v₀)
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (sparseIndicator_ne_bot ι m yStar),
        sparseIndicator_of_mem (zero_mem_sparseSet ι m), add_zero, ← hPv₀_coe, ← EReal.coe_add,
        top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    have hyStar : yStar ∈ hardThresholdSet m (A vStar) :=
      mem_hardThresholdSet_of_isMinOn_tailedSplit hP_bot A hγ (isMinOn_univ_iff.mpr hmin) hPv_top
    refine ⟨fun v ↦ ?_, hyStar⟩
    obtain ⟨yTilde, hyTilde⟩ := hardThresholdSet_nonempty m (A v)
    rw [tailedSplit_eq_of_mem_hardThresholdSet P A γ hyStar,
      tailedSplit_eq_of_mem_hardThresholdSet P A γ hyTilde]
    exact hmin (v, yTilde)
  · obtain ⟨yTilde, hyTilde⟩ := hardThresholdSet_nonempty m (A v)
    calc P vStar + (((1 / (2 * γ)) * ‖A vStar - yStar‖ ^ 2 : ℝ) : EReal) +
            sparseIndicator ι m yStar
        = P vStar + (tailedL0Approx m γ (A vStar) : EReal) :=
            (tailedSplit_eq_of_mem_hardThresholdSet P A γ hyStar).symm
      _ ≤ P v + (tailedL0Approx m γ (A v) : EReal) := hminΨ v
      _ = P v + (((1 / (2 * γ)) * ‖A v - yTilde‖ ^ 2 : ℝ) : EReal) +
            sparseIndicator ι m yTilde :=
            tailedSplit_eq_of_mem_hardThresholdSet P A γ hyTilde
      _ ≤ P v + (((1 / (2 * γ)) * ‖A v - y‖ ^ 2 : ℝ) : EReal) + sparseIndicator ι m y :=
            tailedSplit_le_of_mem_hardThresholdSet hP_bot A hγ hyTilde y

end TailedSplitting

/-! ### 6. Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 3)` with $m = 1$ and
$\gamma = 1$:
1. The $1$-sparse vector $w_1 = (2, 0, 0)$ satisfies $w_1 \in \Omega_1$,
   $\mathcal{S}_1(w_1) = \{w_1\}$, and $\tilde{\iota}_{1, 1}(w_1) = 0$.
2. The non-sparse vector $w_2 = (3, 2, 1)$ satisfies $w_2 \notin \Omega_1$,
   $\tilde{\iota}_{1, 1}(w_2) = 5 / 2 > 0$, and $(3, 0, 0) \in \mathcal{S}_1(w_2)$.
3. The tie vector $w_3 = (1, 1, 0)$ satisfies $(1, 0, 0), (0, 1, 0) \in \mathcal{S}_1(w_3)$ with
   $(1, 0, 0) \ne (0, 1, 0)$, while $\tilde{\iota}_{1, 1}(w_3) = 1 / 2$ agrees on both. -/
private theorem exists_tailedL0_fin3_witnesses :
    ∃ (w₁ w₂ w₃ y₁ y₂ : EuclideanSpace ℝ (Fin 3)),
      (w₁ ∈ sparseSet (Fin 3) 1 ∧ hardThresholdSet 1 w₁ = {w₁} ∧
        tailedL0Approx 1 1 w₁ = 0) ∧
      (w₂ ∉ sparseSet (Fin 3) 1 ∧ tailedL0Approx 1 1 w₂ = 5 / 2) ∧
      (y₁ ∈ hardThresholdSet 1 w₃ ∧ y₂ ∈ hardThresholdSet 1 w₃ ∧ y₁ ≠ y₂ ∧
        tailedL0Approx 1 1 w₃ = 1 / 2 ∧
        (1 / (2 * (1 : ℝ))) * ‖w₃ - y₁‖ ^ 2 = tailedL0Approx 1 1 w₃ ∧
        (1 / (2 * (1 : ℝ))) * ‖w₃ - y₂‖ ^ 2 = tailedL0Approx 1 1 w₃) := by
  let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let w₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 1]
  let w₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let y₁ : EuclideanSpace ℝ (Fin 3) := restrictSupport ({0} : Finset (Fin 3)) w₃
  let y₂ : EuclideanSpace ℝ (Fin 3) := restrictSupport ({1} : Finset (Fin 3)) w₃
  have hw₁_mem : w₁ ∈ sparseSet (Fin 3) 1 := by
    refine mem_sparseSet_iff_exists_finset.mpr ⟨{0}, by simp, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all [w₁]
  have hw₂_not : w₂ ∉ sparseSet (Fin 3) 1 := by
    intro hmem
    obtain ⟨S, hS_card, hS_zero⟩ := mem_sparseSet_iff_exists_finset.mp hmem
    have h0 : (0 : Fin 3) ∈ S := by
      by_contra h; have := hS_zero 0 h; norm_num [w₂] at this
    have h1 : (1 : Fin 3) ∈ S := by
      by_contra h; have := hS_zero 1 h; norm_num [w₂] at this
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi1
      · exact h0
      · exact Finset.mem_singleton.mp hi1 ▸ h1
    have hle := (Finset.card_le_card hsub).trans hS_card
    norm_num at hle
  have hJ₂ : IsTopKSupport 1 w₂ {0} := by
    refine isTopKSupport_iff.mpr ⟨by simp, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [w₂]; norm_num
  have hw₂_val : tailedL0Approx 1 1 w₂ = 5 / 2 := by
    rw [tailedL0Approx_eq_of_isTopKSupport 1 hJ₂]
    have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
    rw [hcompl]
    norm_num [w₂]
  have hJ₃_0 : IsTopKSupport 1 w₃ {0} := by
    refine isTopKSupport_iff.mpr ⟨by simp, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [w₃]
  have hJ₃_1 : IsTopKSupport 1 w₃ {1} := by
    refine isTopKSupport_iff.mpr ⟨by simp, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [w₃]
  have hy₁_mem : y₁ ∈ hardThresholdSet 1 w₃ := ⟨{0}, hJ₃_0, rfl⟩
  have hy₂_mem : y₂ ∈ hardThresholdSet 1 w₃ := ⟨{1}, hJ₃_1, rfl⟩
  have hy_ne : y₁ ≠ y₂ := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [y₁, y₂, w₃] at h0
  have hw₃_val : tailedL0Approx 1 1 w₃ = 1 / 2 := by
    rw [tailedL0Approx_eq_of_isTopKSupport 1 hJ₃_0]
    have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
    rw [hcompl]
    norm_num [w₃]
  refine ⟨w₁, w₂, w₃, y₁, y₂,
    ⟨hw₁_mem, hardThresholdSet_eq_singleton_of_mem_sparseSet hw₁_mem,
      tailedL0Approx_of_l0Norm_le 1 (mem_sparseSet_iff.mp hw₁_mem)⟩,
    ⟨hw₂_not, hw₂_val⟩,
    ⟨hy₁_mem, hy₂_mem, hy_ne, hw₃_val,
      (tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet 1 hy₁_mem).symm,
      (tailedL0Approx_eq_norm_sub_sq_of_mem_hardThresholdSet 1 hy₂_mem).symm⟩⟩

end Witnesses

end PaperLib.Optimization
