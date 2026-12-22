module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multidimensional Asymptotic Natural Density for `Fin`-Indexed Tuples

This module develops $l$-dimensional asymptotic natural density for subsets
$A \subseteq \mathbb{N}^l$ (modeled as `Set (Fin l → ℕ)`), comparing full box counting
(`boxFinset`, `tupleCount`, `tupleDensity`, `HasTupleDensity`) with strictly increasing tuple
counting (`incFinset`, `incCount`, `incDensity`, `HasIncreasingDensity`) and
factorial-normalized raw density (`rawTupleDensity`, `HasRawDensity`), proved under standard
Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.boxFinset`, `PaperLib.ProbabilityTheory.tupleCount`,
  `PaperLib.ProbabilityTheory.tupleDensity`, `PaperLib.ProbabilityTheory.HasTupleDensity`:
  $l$-dimensional positive boxes $\{1, \dots, n\}^l$, tuple counting, empirical tuple density,
  and $l$-dimensional asymptotic natural density.
* `PaperLib.ProbabilityTheory.incFinset`, `PaperLib.ProbabilityTheory.incCount`,
  `PaperLib.ProbabilityTheory.incDensity`, `PaperLib.ProbabilityTheory.HasIncreasingDensity`:
  strictly increasing $l$-tuple boxes, counts, factorial-normalized empirical density, and
  ordered asymptotic density.
* `PaperLib.ProbabilityTheory.rawTupleDensity`, `PaperLib.ProbabilityTheory.HasRawDensity`:
  factorial-weighted raw empirical and asymptotic box densities.

## Main results

* `PaperLib.ProbabilityTheory.card_boxFinset`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.unique`,
  `PaperLib.ProbabilityTheory.tupleDensity_nonneg`,
  `PaperLib.ProbabilityTheory.tupleDensity_le_one`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.nonneg`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.le_one`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_empty`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_univ`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.compl`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.inter_one`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.mono_one`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.mono_zero`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.union_disjoint`: box cardinality, `[0, 1]` bounds,
  empty/univ, complement, monotonicity, finite intersection, and disjoint union laws.
* `PaperLib.ProbabilityTheory.card_incFinset`,
  `PaperLib.ProbabilityTheory.tendsto_factorial_mul_choose_div_pow`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_iff_hasRawDensity`,
  `PaperLib.ProbabilityTheory.hasRawDensity_univ`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_not_injective_zero`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_iff_hasIncreasingDensity_of_perm`: factorial-binomial
  normalization, raw density equivalence, vanishing density of non-injective tuples, and
  equivalence of `HasTupleDensity` and `HasIncreasingDensity` on permutation-invariant sets.
* `PaperLib.ProbabilityTheory.hasTupleDensity_pi_univ`,
  `PaperLib.ProbabilityTheory.hasRawDensity_pi_univ`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_pi_univ_one_iff`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_pi_univ_Ici_one`,
  `PaperLib.ProbabilityTheory.hasIncreasingDensity_pi_univ_Ici_one`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_one_iff`,
  `PaperLib.ProbabilityTheory.HasTupleDensity.of_comp_strictMono_of_density_one`,
  `PaperLib.ProbabilityTheory.hasTupleDensity_pi_univ_even`,
  `PaperLib.ProbabilityTheory.exists_hasTupleDensity`,
  `PaperLib.ProbabilityTheory.exists_not_hasTupleDensity`: Cartesian power density, tail-box
  density, one-dimensional density bridge, pushforward along density-one strictly monotone
  subsequences, and nontrivial density witnesses.

## References

* R. C. Buck, *Generalized asymptotic density*, Amer. J. Math. **75** (1953), no. 2, 335–346,
  `doi:10.2307/2372456`.
* F. Móricz, *Statistical convergence of multiple sequences*, Arch. Math. **81** (2003), no. 1,
  82–89, `doi:10.1007/s00013-003-0506-9`.
* H. I. Miller, *A measure theoretical subsequence characterization of statistical convergence*,
  Trans. Amer. Math. Soc. **347** (1995), no. 5, 1811–1819,
  `doi:10.1090/s0002-9947-1995-1260176-6`.
* J. Boos and P. Cass, *Classical and Modern Methods in Summability*, Oxford Univ. Press, 2000,
  `ISBN:9780198501657`.
* Rasoul Abazari, *Statistical convergence in g-metric spaces*, arXiv:2103.05527 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter Set
open _root_.ProbabilityTheory
open scoped Topology

/-! ### Box finsets, tuple counts, and multidimensional tuple density -/

/-- The positive $l$-dimensional coordinate box $\{1, \dots, n\}^l$ in `Fin l → ℕ`. -/
@[expose] def boxFinset (l n : ℕ) : Finset (Fin l → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 n

/-- Unfolding formula for `PaperLib.ProbabilityTheory.boxFinset`. -/
lemma boxFinset_def (l n : ℕ) :
    boxFinset l n = Fintype.piFinset fun _ ↦ Finset.Icc 1 n := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.boxFinset`. -/
@[simp, grind =]
lemma mem_boxFinset {l n : ℕ} {v : Fin l → ℕ} :
    v ∈ boxFinset l n ↔ ∀ j : Fin l, 1 ≤ v j ∧ v j ≤ n := by
  simp [boxFinset_def]

/-- The $l$-dimensional box $\{1, \dots, n\}^l$ has cardinality $n^l$. -/
@[simp]
theorem card_boxFinset (l n : ℕ) : (boxFinset l n).card = n ^ l := by
  rw [boxFinset_def, Fintype.card_piFinset]
  simp [Nat.card_Icc]

/-- Count of elements of $A \subseteq \mathbb{N}^l$ in the box $\{1, \dots, n\}^l$. -/
@[expose] noncomputable def tupleCount (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℕ := by
  classical exact ((boxFinset l n).filter (· ∈ A)).card

/-- Unfolding formula for `PaperLib.ProbabilityTheory.tupleCount`. -/
lemma tupleCount_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    tupleCount l A n = by classical exact ((boxFinset l n).filter (· ∈ A)).card := rfl

/-- Filter-cardinality representation of `PaperLib.ProbabilityTheory.tupleCount` given decidable
membership in $A$. -/
lemma tupleCount_eq_card_filter (l : ℕ) (A : Set (Fin l → ℕ)) [DecidablePred (· ∈ A)] (n : ℕ) :
    tupleCount l A n = ((boxFinset l n).filter (· ∈ A)).card := by
  rw [tupleCount_def]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simp)

/-- The box tuple count of $\emptyset \subseteq \mathbb{N}^l$ is $0$. -/
@[simp, grind =]
lemma tupleCount_empty (l n : ℕ) : tupleCount l ∅ n = 0 := by
  classical
  rw [tupleCount_eq_card_filter]
  simp

/-- The box tuple count of `Set.univ` in $\{1, \dots, n\}^l$ equals $n^l$. -/
@[simp, grind =]
lemma tupleCount_univ (l n : ℕ) : tupleCount l Set.univ n = n ^ l := by
  classical
  rw [tupleCount_eq_card_filter]
  simp

/-- The box tuple count of $A \subseteq \mathbb{N}^l$ up to $n$ is at most $n^l$. -/
lemma tupleCount_le (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : tupleCount l A n ≤ n ^ l := by
  classical
  rw [tupleCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (card_boxFinset l n)

/-- Monotonicity of `PaperLib.ProbabilityTheory.tupleCount` under set inclusion. -/
lemma tupleCount_mono_set {l : ℕ} {A B : Set (Fin l → ℕ)} (h : A ⊆ B) (n : ℕ) :
    tupleCount l A n ≤ tupleCount l B n := by
  classical
  rw [tupleCount_eq_card_filter, tupleCount_eq_card_filter]
  exact Finset.card_le_card fun v hv ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h (Finset.mem_filter.mp hv).2⟩

/-- Complement partition identity for box tuple counts:
`tupleCount l A n + tupleCount l Aᶜ n = n ^ l`. -/
lemma tupleCount_add_compl (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    tupleCount l A n + tupleCount l Aᶜ n = n ^ l := by
  classical
  rw [tupleCount_eq_card_filter, tupleCount_eq_card_filter]
  have hcompl : (boxFinset l n).filter (· ∈ Aᶜ) = (boxFinset l n).filter (fun v ↦ v ∉ A) :=
    Finset.ext fun v ↦ by simp
  rw [hcompl, Finset.card_filter_add_card_filter_not, card_boxFinset]

/-- Finite additivity of `PaperLib.ProbabilityTheory.tupleCount` for disjoint subsets of
`Fin l → ℕ`. -/
lemma tupleCount_union_disjoint {l : ℕ} {A B : Set (Fin l → ℕ)} (h : Disjoint A B) (n : ℕ) :
    tupleCount l (A ∪ B) n = tupleCount l A n + tupleCount l B n := by
  classical
  rw [tupleCount_eq_card_filter, tupleCount_eq_card_filter, tupleCount_eq_card_filter]
  have hunion : (boxFinset l n).filter (· ∈ A ∪ B) =
      (boxFinset l n).filter (· ∈ A) ∪ (boxFinset l n).filter (· ∈ B) := by
    ext v
    simp [Finset.mem_filter, Set.mem_union, and_or_left]
  have hdisj : Disjoint ((boxFinset l n).filter (· ∈ A)) ((boxFinset l n).filter (· ∈ B)) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.mp h (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Finite subadditivity of `PaperLib.ProbabilityTheory.tupleCount` under union. -/
lemma tupleCount_union_le (l : ℕ) (A B : Set (Fin l → ℕ)) (n : ℕ) :
    tupleCount l (A ∪ B) n ≤ tupleCount l A n + tupleCount l B n := by
  classical
  rw [tupleCount_eq_card_filter, tupleCount_eq_card_filter, tupleCount_eq_card_filter]
  have hunion : (boxFinset l n).filter (· ∈ A ∪ B) =
      (boxFinset l n).filter (· ∈ A) ∪ (boxFinset l n).filter (· ∈ B) := by
    ext v
    simp [Finset.mem_filter, Set.mem_union, and_or_left]
  rw [hunion]
  exact Finset.card_union_le _ _

/-- Empirical $l$-dimensional box density $|A \cap \{1, \dots, n\}^l| / n^l$
($0$ when $n^l = 0$). -/
@[expose] noncomputable def tupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℝ :=
  (tupleCount l A n : ℝ) / ((n : ℝ) ^ l)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.tupleDensity`. -/
lemma tupleDensity_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    tupleDensity l A n = (tupleCount l A n : ℝ) / ((n : ℝ) ^ l) := rfl

/-- The empirical $l$-dimensional box density of $\emptyset$ is $0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma tupleDensity_empty (l n : ℕ) : tupleDensity l ∅ n = 0 := by
  simp [tupleDensity_def]

/-- Every empirical $l$-dimensional box density is nonnegative. -/
theorem tupleDensity_nonneg (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : 0 ≤ tupleDensity l A n :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Every empirical $l$-dimensional box density is at most $1$. -/
theorem tupleDensity_le_one (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : tupleDensity l A n ≤ 1 := by
  rcases eq_or_ne ((n : ℝ) ^ l) 0 with hzero | hne
  · simp [tupleDensity_def, hzero]
  · have hpos : 0 < (n : ℝ) ^ l := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    rw [tupleDensity_def, div_le_one hpos]
    exact_mod_cast tupleCount_le l A n

/-- For $n \ne 0$, the empirical $l$-dimensional box density of `Set.univ` equals $1$. -/
theorem tupleDensity_univ {l n : ℕ} (hn : n ≠ 0) : tupleDensity l Set.univ n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [tupleDensity_def, pow_ne_zero l hn']

/-- Complement identity for empirical $l$-dimensional box density when $n \ne 0$:
`tupleDensity l Aᶜ n = 1 - tupleDensity l A n`. -/
theorem tupleDensity_compl {l : ℕ} (A : Set (Fin l → ℕ)) {n : ℕ} (hn : n ≠ 0) :
    tupleDensity l Aᶜ n = 1 - tupleDensity l A n := by
  have hpow : (n : ℝ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hn)
  have h := congrArg (Nat.cast (R := ℝ)) (tupleCount_add_compl l A n)
  push_cast at h
  rw [tupleDensity_def, tupleDensity_def, eq_sub_iff_add_eq, ← add_div, add_comm, h,
    div_self hpow]

/-- Monotonicity of `PaperLib.ProbabilityTheory.tupleDensity` under set inclusion. -/
theorem tupleDensity_mono_set {l : ℕ} {A B : Set (Fin l → ℕ)} (h : A ⊆ B) (n : ℕ) :
    tupleDensity l A n ≤ tupleDensity l B n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (tupleCount_mono_set h n)) (by positivity)

/-- Disjoint union additivity of `PaperLib.ProbabilityTheory.tupleDensity`. -/
theorem tupleDensity_union_disjoint {l : ℕ} {A B : Set (Fin l → ℕ)} (h : Disjoint A B) (n : ℕ) :
    tupleDensity l (A ∪ B) n = tupleDensity l A n + tupleDensity l B n := by
  simp only [tupleDensity_def, tupleCount_union_disjoint h, Nat.cast_add, add_div]

/-- Finite subadditivity of `PaperLib.ProbabilityTheory.tupleDensity` under union. -/
theorem tupleDensity_union_le (l : ℕ) (A B : Set (Fin l → ℕ)) (n : ℕ) :
    tupleDensity l (A ∪ B) n ≤ tupleDensity l A n + tupleDensity l B n := by
  rw [tupleDensity_def, tupleDensity_def, tupleDensity_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast tupleCount_union_le l A B n) (by positivity)

/-- Multidimensional ($l$-dimensional) asymptotic natural density of $A \subseteq \mathbb{N}^l$:
$\lim_{n \to \infty} \lvert A \cap \{1, \dots, n\}^l \rvert / n^l = d$ in $\mathbb{R}$. -/
@[expose] def HasTupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (tupleDensity l A) Filter.atTop (𝓝 d)

/-- Unfolding characterization of `PaperLib.ProbabilityTheory.HasTupleDensity`. -/
@[simp, grind =]
lemma hasTupleDensity_iff {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasTupleDensity l A d ↔ Filter.Tendsto (tupleDensity l A) Filter.atTop (𝓝 d) := Iff.rfl

/-- Uniqueness of the $l$-dimensional asymptotic natural density of a subset of `Fin l → ℕ`. -/
theorem HasTupleDensity.unique {l : ℕ} {A : Set (Fin l → ℕ)} {d₁ d₂ : ℝ}
    (h₁ : HasTupleDensity l A d₁) (h₂ : HasTupleDensity l A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Any $l$-dimensional asymptotic natural density $d$ satisfies $0 \le d$. -/
theorem HasTupleDensity.nonneg {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ}
    (h : HasTupleDensity l A d) : 0 ≤ d :=
  ge_of_tendsto' h (tupleDensity_nonneg l A)

/-- Any $l$-dimensional asymptotic natural density $d$ satisfies $d \le 1$. -/
theorem HasTupleDensity.le_one {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ}
    (h : HasTupleDensity l A d) : d ≤ 1 :=
  le_of_tendsto' h (tupleDensity_le_one l A)

/-- The empty set $\emptyset \subseteq \mathbb{N}^l$ has $l$-dimensional density $0$. -/
theorem hasTupleDensity_empty (l : ℕ) : HasTupleDensity l ∅ 0 := by
  rw [hasTupleDensity_iff, funext (tupleDensity_empty l)]
  exact tendsto_const_nhds

/-- The full set `Set.univ : Set (Fin l → ℕ)` has $l$-dimensional density $1$. -/
theorem hasTupleDensity_univ (l : ℕ) : HasTupleDensity l Set.univ 1 := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ne_atTop 0] with n hn using (tupleDensity_univ hn).symm

/-- Complement rule for $l$-dimensional asymptotic natural density: if $A$ has density $d$, then
$A^c$ has density $1 - d$. -/
theorem HasTupleDensity.compl {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ}
    (h : HasTupleDensity l A d) : HasTupleDensity l Aᶜ (1 - d) := by
  refine Tendsto.congr' ?_ (tendsto_const_nhds.sub h)
  filter_upwards [eventually_ne_atTop 0] with n hn using (tupleDensity_compl A hn).symm

/-- Monotonicity of $l$-dimensional density zero: every subset of a density-$0$ set has density
$0$. -/
theorem HasTupleDensity.mono_zero {l : ℕ} {A B : Set (Fin l → ℕ)} (hsub : A ⊆ B)
    (hB : HasTupleDensity l B 0) : HasTupleDensity l A 0 :=
  squeeze_zero (tupleDensity_nonneg l A) (tupleDensity_mono_set hsub) hB

/-- Monotonicity of $l$-dimensional density one: every superset of a density-$1$ set has density
$1$. -/
theorem HasTupleDensity.mono_one {l : ℕ} {A B : Set (Fin l → ℕ)} (hsub : A ⊆ B)
    (hA : HasTupleDensity l A 1) : HasTupleDensity l B 1 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds
    (tupleDensity_mono_set hsub) (tupleDensity_le_one l B)

/-- Comparison rule for $l$-dimensional asymptotic natural density under set inclusion. -/
theorem HasTupleDensity.le_of_subset {l : ℕ} {A B : Set (Fin l → ℕ)} {d₁ d₂ : ℝ}
    (hsub : A ⊆ B) (h₁ : HasTupleDensity l A d₁) (h₂ : HasTupleDensity l B d₂) : d₁ ≤ d₂ :=
  le_of_tendsto_of_tendsto' h₁ h₂ (tupleDensity_mono_set hsub)

/-- Disjoint union rule for $l$-dimensional asymptotic natural density. -/
theorem HasTupleDensity.union_disjoint {l : ℕ} {A B : Set (Fin l → ℕ)} {d₁ d₂ : ℝ}
    (hd : Disjoint A B) (h₁ : HasTupleDensity l A d₁) (h₂ : HasTupleDensity l B d₂) :
    HasTupleDensity l (A ∪ B) (d₁ + d₂) := by
  rw [hasTupleDensity_iff, funext (tupleDensity_union_disjoint hd)]
  exact h₁.add h₂

/-- Union of two $l$-dimensional density-$0$ sets has $l$-dimensional density $0$. -/
theorem HasTupleDensity.union_zero {l : ℕ} {A B : Set (Fin l → ℕ)}
    (hA : HasTupleDensity l A 0) (hB : HasTupleDensity l B 0) :
    HasTupleDensity l (A ∪ B) 0 := by
  refine squeeze_zero (tupleDensity_nonneg l (A ∪ B)) (tupleDensity_union_le l A B) ?_
  simpa only [add_zero] using hA.add hB

/-- Finite intersection rule for $l$-dimensional density one: if $A$ and $B$ each have density
$1$, then $A \cap B$ has density $1$. -/
theorem HasTupleDensity.inter_one {l : ℕ} {A B : Set (Fin l → ℕ)}
    (hA : HasTupleDensity l A 1) (hB : HasTupleDensity l B 1) :
    HasTupleDensity l (A ∩ B) 1 := by
  have hAc : HasTupleDensity l Aᶜ 0 := by simpa only [sub_self] using hA.compl
  have hBc : HasTupleDensity l Bᶜ 0 := by simpa only [sub_self] using hB.compl
  have hABc : HasTupleDensity l (A ∩ B)ᶜ 0 := by
    rw [Set.compl_inter]
    exact hAc.union_zero hBc
  simpa only [compl_compl, sub_zero] using hABc.compl

/-! ### Strictly increasing tuples, factorial-normalized densities, and permutation invariance -/

/-- The finset of strictly increasing $l$-tuples in $\{1, \dots, n\}^l$. -/
@[expose] def incFinset (l n : ℕ) : Finset (Fin l → ℕ) :=
  (boxFinset l n).filter StrictMono

/-- Unfolding formula for `PaperLib.ProbabilityTheory.incFinset`. -/
lemma incFinset_def (l n : ℕ) :
    incFinset l n = (boxFinset l n).filter StrictMono := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.incFinset`. -/
@[simp, grind =]
lemma mem_incFinset {l n : ℕ} {v : Fin l → ℕ} :
    v ∈ incFinset l n ↔ (∀ j : Fin l, 1 ≤ v j ∧ v j ≤ n) ∧ StrictMono v := by
  simp [incFinset_def]

/-- The finset of strictly increasing $l$-tuples in $\{1, \dots, n\}^l$ has cardinality
$\binom{n}{l}$. -/
@[simp]
theorem card_incFinset (l n : ℕ) : (incFinset l n).card = n.choose l := by
  classical
  have hbij : (incFinset l n).card = ((Finset.Icc 1 n).powersetCard l).card := by
    refine Finset.card_bij'
      (fun v _ ↦ Finset.univ.image v)
      (fun s hs ↦ if hcard : s.card = l then (s.orderEmbOfFin hcard : Fin l → ℕ) else fun _ ↦ 0)
      ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_incFinset] at hv
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Icc.mpr (hv.1 j)
      · rw [Finset.card_image_of_injective _ hv.2.injective, Finset.card_univ, Fintype.card_fin]
    · intro s hs
      obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
      simp only [hs_card, ↓reduceDIte, mem_incFinset]
      refine ⟨fun j ↦ Finset.mem_Icc.mp (hs_sub (Finset.orderEmbOfFin_mem s hs_card j)), ?_⟩
      exact (s.orderEmbOfFin hs_card).strictMono
    · intro v hv
      rw [mem_incFinset] at hv
      have hcard : (Finset.univ.image v).card = l := by
        rw [Finset.card_image_of_injective _ hv.2.injective, Finset.card_univ, Fintype.card_fin]
      simp only [hcard, ↓reduceDIte]
      exact (Finset.orderEmbOfFin_unique hcard (fun j ↦ Finset.mem_image_of_mem v
        (Finset.mem_univ j)) hv.2).symm
    · intro s hs
      obtain ⟨_, hs_card⟩ := Finset.mem_powersetCard.mp hs
      simp only [hs_card, ↓reduceDIte]
      exact Finset.image_orderEmbOfFin_univ s hs_card
  rw [hbij, Finset.card_powersetCard, Nat.card_Icc]
  have hlen : n + 1 - 1 = n := by omega
  rw [hlen]

/-- Asymptotic equivalence normalization: $l! \binom{n}{l} / n^l \to 1$ as $n \to \infty$. -/
theorem tendsto_factorial_mul_choose_div_pow (l : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (l.factorial : ℝ) * (n.choose l : ℝ) / (n : ℝ) ^ l)
      Filter.atTop (𝓝 1) := by
  have heq := isEquivalent_choose l
  have hnz : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) ^ l / (l.factorial : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hl_pos : (0 : ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos l)
    positivity
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq
  refine hlim.congr fun n ↦ ?_
  rw [Pi.div_apply, div_div_eq_mul_div, mul_comm (n.choose l : ℝ) (l.factorial : ℝ)]

/-- Count of elements of $A \subseteq \mathbb{N}^l$ among strictly increasing $l$-tuples in
$\{1, \dots, n\}^l$. -/
@[expose] noncomputable def incCount (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℕ := by
  classical exact ((incFinset l n).filter (· ∈ A)).card

/-- Unfolding formula for `PaperLib.ProbabilityTheory.incCount`. -/
lemma incCount_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    incCount l A n = by classical exact ((incFinset l n).filter (· ∈ A)).card := rfl

/-- Filter-cardinality representation of `PaperLib.ProbabilityTheory.incCount` given decidable
membership in $A$. -/
lemma incCount_eq_card_filter (l : ℕ) (A : Set (Fin l → ℕ)) [DecidablePred (· ∈ A)] (n : ℕ) :
    incCount l A n = ((incFinset l n).filter (· ∈ A)).card := by
  rw [incCount_def]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simp)

/-- The strictly increasing tuple count of $\emptyset \subseteq \mathbb{N}^l$ is $0$. -/
@[simp, grind =]
lemma incCount_empty (l n : ℕ) : incCount l ∅ n = 0 := by
  classical
  rw [incCount_eq_card_filter]
  simp

/-- The strictly increasing tuple count of `Set.univ` in $\{1, \dots, n\}^l$ equals
$\binom{n}{l}$. -/
@[simp, grind =]
lemma incCount_univ (l n : ℕ) : incCount l Set.univ n = n.choose l := by
  classical
  rw [incCount_eq_card_filter]
  simp

/-- The strictly increasing tuple count of $A$ up to $n$ is at most $\binom{n}{l}$. -/
lemma incCount_le (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : incCount l A n ≤ n.choose l := by
  classical
  rw [incCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (card_incFinset l n)

/-- Monotonicity of `PaperLib.ProbabilityTheory.incCount` under set inclusion. -/
lemma incCount_mono_set {l : ℕ} {A B : Set (Fin l → ℕ)} (h : A ⊆ B) (n : ℕ) :
    incCount l A n ≤ incCount l B n := by
  classical
  rw [incCount_eq_card_filter, incCount_eq_card_filter]
  exact Finset.card_le_card fun v hv ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h (Finset.mem_filter.mp hv).2⟩

/-- Empirical factorial-normalized density $(l! / n^l) \cdot \mathrm{incCount}_l(A, n)$ over
strictly increasing tuples in $\{1, \dots, n\}^l$. -/
@[expose] noncomputable def incDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℝ :=
  (l.factorial : ℝ) / ((n : ℝ) ^ l) * (incCount l A n : ℝ)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.incDensity`. -/
lemma incDensity_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    incDensity l A n = (l.factorial : ℝ) / ((n : ℝ) ^ l) * (incCount l A n : ℝ) := rfl

/-- The empirical increasing density of $\emptyset$ is $0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma incDensity_empty (l n : ℕ) : incDensity l ∅ n = 0 := by
  simp [incDensity_def]

/-- Every empirical increasing density is nonnegative. -/
theorem incDensity_nonneg (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : 0 ≤ incDensity l A n :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)

/-- Evaluation of `PaperLib.ProbabilityTheory.incDensity` on `Set.univ`:
$l! \binom{n}{l} / n^l$. -/
lemma incDensity_univ (l n : ℕ) :
    incDensity l Set.univ n = (l.factorial : ℝ) * (n.choose l : ℝ) / (n : ℝ) ^ l := by
  rw [incDensity_def, incCount_univ, div_mul_eq_mul_div]

/-- Asymptotic natural density measured over strictly increasing $l$-tuples in
$\{1, \dots, n\}^l$: $\lim_{n \to \infty} (l! / n^l) \cdot \mathrm{incCount}_l(A, n) = d$. -/
@[expose] def HasIncreasingDensity (l : ℕ) (A : Set (Fin l → ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (incDensity l A) Filter.atTop (𝓝 d)

/-- Unfolding characterization of `PaperLib.ProbabilityTheory.HasIncreasingDensity`. -/
@[simp, grind =]
lemma hasIncreasingDensity_iff {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasIncreasingDensity l A d ↔ Filter.Tendsto (incDensity l A) Filter.atTop (𝓝 d) := Iff.rfl

/-- The full set `Set.univ : Set (Fin l → ℕ)` has increasing density $1$. -/
theorem hasIncreasingDensity_univ (l : ℕ) : HasIncreasingDensity l Set.univ 1 := by
  rw [hasIncreasingDensity_iff, funext (incDensity_univ l)]
  exact tendsto_factorial_mul_choose_div_pow l

/-- Empirical factorial-weighted raw box density
$(l! / n^l) \cdot \mathrm{tupleCount}_l(A, n)$. -/
@[expose] noncomputable def rawTupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) : ℝ :=
  (l.factorial : ℝ) / ((n : ℝ) ^ l) * (tupleCount l A n : ℝ)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.rawTupleDensity`. -/
lemma rawTupleDensity_def (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    rawTupleDensity l A n = (l.factorial : ℝ) / ((n : ℝ) ^ l) * (tupleCount l A n : ℝ) := rfl

/-- The empirical raw box density of $\emptyset$ is $0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma rawTupleDensity_empty (l n : ℕ) : rawTupleDensity l ∅ n = 0 := by
  simp [rawTupleDensity_def]

/-- Relation between `PaperLib.ProbabilityTheory.rawTupleDensity` and
`PaperLib.ProbabilityTheory.tupleDensity`:
`rawTupleDensity l A n = l! * tupleDensity l A n`. -/
lemma rawTupleDensity_eq_factorial_mul_tupleDensity (l : ℕ) (A : Set (Fin l → ℕ)) (n : ℕ) :
    rawTupleDensity l A n = (l.factorial : ℝ) * tupleDensity l A n := by
  rw [rawTupleDensity_def, tupleDensity_def]
  ring

/-- Raw factorial-weighted asymptotic natural density on `Fin l → ℕ`:
$\lim_{n \to \infty} (l! / n^l) \cdot |A \cap \{1, \dots, n\}^l| = d$. -/
@[expose] def HasRawDensity (l : ℕ) (A : Set (Fin l → ℕ)) (d : ℝ) : Prop :=
  Filter.Tendsto (rawTupleDensity l A) Filter.atTop (𝓝 d)

/-- Unfolding characterization of `PaperLib.ProbabilityTheory.HasRawDensity`. -/
@[simp, grind =]
lemma hasRawDensity_iff {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasRawDensity l A d ↔ Filter.Tendsto (rawTupleDensity l A) Filter.atTop (𝓝 d) := Iff.rfl

/-- `HasTupleDensity l A d` holds if and only if `HasRawDensity l A (l! * d)`. -/
theorem hasTupleDensity_iff_hasRawDensity {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ} :
    HasTupleDensity l A d ↔ HasRawDensity l A ((l.factorial : ℝ) * d) := by
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [hasTupleDensity_iff, hasRawDensity_iff,
    funext (rawTupleDensity_eq_factorial_mul_tupleDensity l A)]
  constructor
  · intro h
    exact h.const_mul (l.factorial : ℝ)
  · intro h
    have hmul := h.const_mul (l.factorial : ℝ)⁻¹
    simpa only [inv_mul_cancel_left₀ hfac] using hmul

/-- The full set `Set.univ : Set (Fin l → ℕ)` has raw factorial-weighted density $l!$. -/
theorem hasRawDensity_univ (l : ℕ) : HasRawDensity l Set.univ (l.factorial : ℝ) := by
  simpa only [mul_one] using hasTupleDensity_iff_hasRawDensity.mp (hasTupleDensity_univ l)

private noncomputable def permOfInjectiveBox {l n : ℕ} {v : Fin l → ℕ}
    (hv : v ∈ (boxFinset l n).filter Function.Injective) : Equiv.Perm (Fin l) := by
  classical
  have hinj : Function.Injective v := (Finset.mem_filter.mp hv).2
  have hcard : (Finset.univ.image v).card = l := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let f : Fin l → Fin l := fun i ↦
    ((Finset.univ.image v).orderIsoOfFin hcard).symm
      ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg (fun x ↦ ((Finset.univ.image v).orderIsoOfFin hcard x : ℕ)) hab
    simp only [f, OrderIso.apply_symm_apply] at hval
    exact hinj hval
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

private lemma orderEmb_comp_permOfInjectiveBox {l n : ℕ} {v : Fin l → ℕ}
    (hv : v ∈ (boxFinset l n).filter Function.Injective) :
    let hinj : Function.Injective v := (Finset.mem_filter.mp hv).2
    let hcard : (Finset.univ.image v).card = l := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    (fun i ↦ (Finset.univ.image v).orderEmbOfFin hcard (permOfInjectiveBox hv i)) = v := by
  classical
  ext i
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [permOfInjectiveBox]

private lemma card_filter_injective_mem_boxFinset (l : ℕ) (A : Set (Fin l → ℕ))
    [DecidablePred (· ∈ A)]
    (hperm : ∀ (σ : Equiv.Perm (Fin l)) (v : Fin l → ℕ), v ∘ σ ∈ A ↔ v ∈ A) (n : ℕ) :
    (((boxFinset l n).filter Function.Injective).filter (· ∈ A)).card =
      l.factorial * incCount l A n := by
  classical
  have hperm_card : l.factorial = (Finset.univ : Finset (Equiv.Perm (Fin l))).card := by
    simp [Fintype.card_perm]
  rw [incCount_eq_card_filter, hperm_card, mul_comm, ← Finset.card_product]
  refine Finset.card_bij'
    (fun v hv ↦
      have hv_inj : v ∈ (boxFinset l n).filter Function.Injective := (Finset.mem_filter.mp hv).1
      have hcard : (Finset.univ.image v).card = l := by
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hv_inj).2,
          Finset.card_univ, Fintype.card_fin]
      (((Finset.univ.image v).orderEmbOfFin hcard : Fin l → ℕ), permOfInjectiveBox hv_inj))
    (fun p _ ↦ p.1 ∘ p.2)
    ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv_inj, hvA⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv_box, hinj⟩ := Finset.mem_filter.mp hv_inj
    have hcard : (Finset.univ.image v).card = l := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_incFinset.mpr ⟨?_, ?_⟩, ?_⟩,
      Finset.mem_univ _⟩
    · intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem (Finset.univ.image v)
        hcard j)
      dsimp only
      exact hi ▸ (mem_boxFinset.mp hv_box i)
    · exact ((Finset.univ.image v).orderEmbOfFin hcard).strictMono
    · have hcomp : ((Finset.univ.image v).orderEmbOfFin hcard : Fin l → ℕ) ∘
          permOfInjectiveBox hv_inj = v := orderEmb_comp_permOfInjectiveBox hv_inj
      rwa [← hperm (permOfInjectiveBox hv_inj) _, hcomp]
  · intro ⟨u, σ⟩ hp
    obtain ⟨hu, _⟩ := Finset.mem_product.mp hp
    obtain ⟨hu_inc, huA⟩ := Finset.mem_filter.mp hu
    rw [mem_incFinset] at hu_inc
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boxFinset.mpr ?_, ?_⟩, ?_⟩
    · intro j
      exact hu_inc.1 (σ j)
    · exact hu_inc.2.injective.comp σ.injective
    · exact (hperm σ u).mpr huA
  · intro v hv
    exact orderEmb_comp_permOfInjectiveBox (Finset.mem_filter.mp hv).1
  · intro ⟨u, σ⟩ hp
    obtain ⟨hu, _⟩ := Finset.mem_product.mp hp
    obtain ⟨hu_inc, _⟩ := Finset.mem_filter.mp hu
    rw [mem_incFinset] at hu_inc
    have hinj : Function.Injective (u ∘ σ) := hu_inc.2.injective.comp σ.injective
    have himg : Finset.univ.image (u ∘ σ) = Finset.univ.image u := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simp [hj]⟩⟩
    have hcard : (Finset.univ.image (u ∘ σ)).card = l := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hu_eq : ((Finset.univ.image (u ∘ σ)).orderEmbOfFin hcard : Fin l → ℕ) = u := by
      refine (Finset.orderEmbOfFin_unique hcard (fun j ↦ ?_) hu_inc.2).symm
      rw [himg]
      exact Finset.mem_image_of_mem u (Finset.mem_univ j)
    ext1
    · exact hu_eq
    · refine Equiv.ext fun j ↦ ?_
      have hv_inj : u ∘ σ ∈ (boxFinset l n).filter Function.Injective :=
        Finset.mem_filter.mpr ⟨mem_boxFinset.mpr fun i ↦ hu_inc.1 (σ i), hinj⟩
      have hcomp := congrFun (orderEmb_comp_permOfInjectiveBox hv_inj) j
      have hcomp' : u (permOfInjectiveBox hv_inj j) = u (σ j) := by
        simpa [hu_eq] using hcomp
      exact hu_inc.2.injective hcomp'

private lemma card_filter_injective_boxFinset (l n : ℕ) :
    ((boxFinset l n).filter Function.Injective).card = l.factorial * n.choose l := by
  classical
  have h := card_filter_injective_mem_boxFinset l Set.univ (fun _ _ ↦ Iff.rfl) n
  simpa [incCount_univ] using h

/-- Non-injective $l$-tuples in $\mathbb{N}^l$ have $l$-dimensional asymptotic natural density
$0$. -/
theorem hasTupleDensity_not_injective_zero (l : ℕ) :
    HasTupleDensity l {v : Fin l → ℕ | ¬ Function.Injective v} 0 := by
  classical
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (l.factorial : ℝ) * (n.choose l : ℝ) / (n : ℝ) ^ l)
      Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_factorial_mul_choose_div_pow l)
  rw [hasTupleDensity_iff]
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_ne : (n : ℝ) ^ l ≠ 0 := by positivity
  have hsum : ((boxFinset l n).filter Function.Injective).card +
      ((boxFinset l n).filter (fun v ↦ ¬ Function.Injective v)).card = n ^ l := by
    rw [Finset.card_filter_add_card_filter_not, card_boxFinset]
  have hinj_card : ((boxFinset l n).filter Function.Injective).card = l.factorial * n.choose l :=
    card_filter_injective_boxFinset l n
  have hnot : tupleCount l {v : Fin l → ℕ | ¬ Function.Injective v} n =
      n ^ l - l.factorial * n.choose l := by
    rw [tupleCount_eq_card_filter]
    have hfilt : (boxFinset l n).filter (· ∈ {v : Fin l → ℕ | ¬ Function.Injective v}) =
        (boxFinset l n).filter (fun v ↦ ¬ Function.Injective v) := Finset.ext fun v ↦ by simp
    rw [hfilt]
    omega
  have hle : l.factorial * n.choose l ≤ n ^ l := by
    rw [← hinj_card]
    exact (Finset.card_filter_le _ _).trans_eq (card_boxFinset l n)
  rw [tupleDensity_def, hnot, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, sub_div,
    div_self hpow_ne]

/-- Equivalence of `HasTupleDensity` and `HasIncreasingDensity` on permutation-invariant subsets of
`Fin l → ℕ`. -/
theorem hasTupleDensity_iff_hasIncreasingDensity_of_perm {l : ℕ} {A : Set (Fin l → ℕ)} {d : ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin l)) (v : Fin l → ℕ), v ∘ σ ∈ A ↔ v ∈ A) :
    HasTupleDensity l A d ↔ HasIncreasingDensity l A d := by
  classical
  have hbound : ∀ n : ℕ, incDensity l A n ≤ tupleDensity l A n ∧
      tupleDensity l A n ≤ incDensity l A n +
        tupleDensity l {v : Fin l → ℕ | ¬ Function.Injective v} n := by
    intro n
    have hsplit : tupleCount l A n =
        (((boxFinset l n).filter Function.Injective).filter (· ∈ A)).card +
        (((boxFinset l n).filter (fun v ↦ ¬ Function.Injective v)).filter (· ∈ A)).card := by
      rw [tupleCount_eq_card_filter]
      have h1 : (boxFinset l n).filter (· ∈ A) =
          ((boxFinset l n).filter Function.Injective).filter (· ∈ A) ∪
          ((boxFinset l n).filter (fun v ↦ ¬ Function.Injective v)).filter (· ∈ A) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      have h2 : Disjoint (((boxFinset l n).filter Function.Injective).filter (· ∈ A))
          (((boxFinset l n).filter (fun v ↦ ¬ Function.Injective v)).filter (· ∈ A)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      rw [h1, Finset.card_union_of_disjoint h2]
    have hnotinj : (((boxFinset l n).filter (fun v ↦ ¬ Function.Injective v)).filter
        (· ∈ A)).card ≤ tupleCount l {v : Fin l → ℕ | ¬ Function.Injective v} n := by
      rw [tupleCount_eq_card_filter]
      refine Finset.card_le_card fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨(Finset.mem_filter.mp hv.1).1, (Finset.mem_filter.mp hv.1).2⟩
    have hpinj := card_filter_injective_mem_boxFinset l A hperm n
    have hcount_lo : l.factorial * incCount l A n ≤ tupleCount l A n := by omega
    have hcount_hi : tupleCount l A n ≤ l.factorial * incCount l A n +
        tupleCount l {v : Fin l → ℕ | ¬ Function.Injective v} n := by omega
    have hinc_eq : incDensity l A n = ((l.factorial * incCount l A n : ℕ) : ℝ) / (n : ℝ) ^ l := by
      rw [incDensity_def, Nat.cast_mul, div_mul_eq_mul_div]
    constructor
    · rw [hinc_eq, tupleDensity_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount_lo) (by positivity)
    · rw [hinc_eq, tupleDensity_def, tupleDensity_def, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount_hi) (by positivity)
  have hzero := hasTupleDensity_not_injective_zero l
  rw [hasTupleDensity_iff] at hzero
  constructor
  · intro hT
    have hlo : Filter.Tendsto
        (fun n : ℕ ↦ tupleDensity l A n -
          tupleDensity l {v : Fin l → ℕ | ¬ Function.Injective v} n)
        Filter.atTop (𝓝 d) := by
      simpa only [sub_zero] using hT.sub hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hT ?_ ?_
    · intro n; linarith [(hbound n).2]
    · intro n; exact (hbound n).1
  · intro hI
    have hhi : Filter.Tendsto
        (fun n : ℕ ↦ incDensity l A n +
          tupleDensity l {v : Fin l → ℕ | ¬ Function.Injective v} n)
        Filter.atTop (𝓝 d) := by
      simpa only [add_zero] using hI.add hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hI hhi ?_ ?_
    · intro n; exact (hbound n).1
    · intro n; exact (hbound n).2

/-! ### Cartesian powers, tail boxes, 1D bridge, and subsequence pushforward -/

private lemma tupleCount_pi_univ (l : ℕ) (S : Set ℕ) (n : ℕ) :
    tupleCount l (Set.pi Set.univ fun _ : Fin l ↦ S) n = Dynamics.prefixCardIcc S n ^ l := by
  classical
  have hfilter : (boxFinset l n).filter (· ∈ Set.pi Set.univ fun _ : Fin l ↦ S) =
      Fintype.piFinset fun _ : Fin l ↦ (Finset.Icc 1 n).filter (· ∈ S) := by
    ext v
    simp only [Finset.mem_filter, mem_boxFinset, Fintype.mem_piFinset, Finset.mem_Icc,
      Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [tupleCount_eq_card_filter, hfilter, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Dynamics.prefixCardIcc_eq_card_filter]

private lemma tupleDensity_pi_univ (l : ℕ) (S : Set ℕ) (n : ℕ) :
    tupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ S) n =
      ((Dynamics.prefixCardIcc S n : ℝ) / (n : ℝ)) ^ l := by
  rw [tupleDensity_def, tupleCount_pi_univ, Nat.cast_pow, div_pow]

/-- Cartesian power theorem for multidimensional asymptotic natural density: if $1 \le l$ and
$S \subseteq \mathbb{N}$ has asymptotic natural density $d$, then $S^l \subseteq \mathbb{N}^l$ has
$l$-dimensional density $d^l$. -/
theorem hasTupleDensity_pi_univ {l : ℕ} {S : Set ℕ} {d : ℝ} (hl : 1 ≤ l)
    (hS : HasAsymptoticDensity S d) :
    HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ S) (d ^ l) := by
  cases l with
  | zero => exact absurd hl (by decide)
  | succ k =>
    rw [hasAsymptoticDensity_iff_tendsto_prefixCardIcc] at hS
    rw [hasTupleDensity_iff, funext (tupleDensity_pi_univ (k + 1) S)]
    exact hS.pow (k + 1)

/-- Cartesian power theorem for raw factorial-weighted $l$-dimensional density: if $1 \le l$ and
$S \subseteq \mathbb{N}$ has asymptotic natural density $d$, then $S^l$ has raw density
$l! \cdot d^l$. -/
theorem hasRawDensity_pi_univ {l : ℕ} {S : Set ℕ} {d : ℝ} (hl : 1 ≤ l)
    (hS : HasAsymptoticDensity S d) :
    HasRawDensity l (Set.pi Set.univ fun _ : Fin l ↦ S) ((l.factorial : ℝ) * d ^ l) :=
  hasTupleDensity_iff_hasRawDensity.mp (hasTupleDensity_pi_univ hl hS)

/-- For $1 \le l$, the Cartesian power $S^l \subseteq \mathbb{N}^l$ has $l$-dimensional density $1$
if and only if $S \subseteq \mathbb{N}$ has asymptotic natural density $1$. -/
theorem hasTupleDensity_pi_univ_one_iff {l : ℕ} {S : Set ℕ} (hl : 1 ≤ l) :
    HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ S) 1 ↔ HasAsymptoticDensity S 1 := by
  constructor
  · intro h
    rw [hasTupleDensity_iff, funext (tupleDensity_pi_univ l S)] at h
    rw [hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
    · intro n
      simpa only [pow_one] using pow_le_pow_of_le_one
        (Dynamics.prefixCardIcc_div_nonneg S n) (Dynamics.prefixCardIcc_div_le_one S n) hl
    · intro n
      exact Dynamics.prefixCardIcc_div_le_one S n
  · intro hS
    simpa only [one_pow] using hasTupleDensity_pi_univ hl hS

/-- Tail boxes $\{v \in \mathbb{N}^l \mid \forall j, N \le v_j\}$ have $l$-dimensional asymptotic
natural density $1$ for every $l, N \in \mathbb{N}$. -/
theorem hasTupleDensity_pi_univ_Ici_one (l N : ℕ) :
    HasTupleDensity l {v : Fin l → ℕ | ∀ j : Fin l, N ≤ v j} 1 := by
  have hset : {v : Fin l → ℕ | ∀ j : Fin l, N ≤ v j} =
      Set.pi Set.univ fun _ : Fin l ↦ Set.Ici N := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]
  rw [hset]
  cases l with
  | zero =>
    have huniv : (Set.pi Set.univ fun _ : Fin 0 ↦ Set.Ici N) = Set.univ := by
      ext v
      simp
    rw [huniv]
    exact hasTupleDensity_univ 0
  | succ k =>
    have hfin : (Set.Ici N : Set ℕ)ᶜ = Set.Iio N := by
      ext m
      simp
    have hIc : HasAsymptoticDensity (Set.Ici N) 1 := by
      have h0 : HasAsymptoticDensity (Set.Ici N)ᶜ 0 := by
        rw [hfin]
        exact (Set.finite_Iio N).hasAsymptoticDensity_zero
      simpa only [compl_compl, sub_zero] using h0.compl
    simpa only [one_pow] using hasTupleDensity_pi_univ (Nat.succ_pos k) hIc

/-- Tail boxes $\{v \in \mathbb{N}^l \mid \forall j, N \le v_j\}$ have increasing $l$-dimensional
density $1$ for every $l, N \in \mathbb{N}$. -/
theorem hasIncreasingDensity_pi_univ_Ici_one (l N : ℕ) :
    HasIncreasingDensity l {v : Fin l → ℕ | ∀ j : Fin l, N ≤ v j} 1 := by
  refine (hasTupleDensity_iff_hasIncreasingDensity_of_perm (l := l)
    (A := {v : Fin l → ℕ | ∀ j : Fin l, N ≤ v j}) (d := 1) fun σ v ↦ ?_).mp
    (hasTupleDensity_pi_univ_Ici_one l N)
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩

/-- One-dimensional bridge: `HasTupleDensity 1 A d` coincides with `HasAsymptoticDensity` on
the induced subset $\{k \in \mathbb{N} \mid (\mathrm{fun}\; \_ \mapsto k) \in A\} \subseteq
\mathbb{N}$. -/
theorem hasTupleDensity_one_iff {A : Set (Fin 1 → ℕ)} {d : ℝ} :
    HasTupleDensity 1 A d ↔ HasAsymptoticDensity {k : ℕ | (fun _ : Fin 1 ↦ k) ∈ A} d := by
  classical
  have hcount : ∀ n : ℕ,
      tupleCount 1 A n = Dynamics.prefixCardIcc {k : ℕ | (fun _ : Fin 1 ↦ k) ∈ A} n := by
    intro n
    rw [tupleCount_eq_card_filter, Dynamics.prefixCardIcc_eq_card_filter]
    refine Finset.card_bij'
      (fun v _ ↦ v 0)
      (fun k _ _ ↦ k)
      ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_box, hvA⟩ := Finset.mem_filter.mp hv
      rw [mem_boxFinset] at hv_box
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hv_box 0), ?_⟩
      rwa [Set.mem_ofPred_eq, show (fun _ : Fin 1 ↦ v 0) = v from
        funext fun j ↦ congrArg v (Subsingleton.elim 0 j)]
    · intro k hk
      obtain ⟨hk_icc, hkA⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr fun _ ↦ Finset.mem_Icc.mp hk_icc, hkA⟩
    · intro v _
      exact funext fun j ↦ congrArg v (Subsingleton.elim 0 j)
    · intro k _
      rfl
  have hdens : ∀ n : ℕ, tupleDensity 1 A n =
      (Dynamics.prefixCardIcc {k : ℕ | (fun _ : Fin 1 ↦ k) ∈ A} n : ℝ) / (n : ℝ) := by
    intro n
    rw [tupleDensity_def, hcount n, pow_one]
  rw [hasTupleDensity_iff, hasAsymptoticDensity_iff_tendsto_prefixCardIcc, funext hdens]

private lemma tupleCount_comp_le_of_strictMono {l : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {P : (Fin l → ℕ) → Prop} {m n : ℕ} (hm : φ m ≤ n) :
    tupleCount l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} m ≤
      tupleCount l {v : Fin l → ℕ | P v} n := by
  classical
  rw [tupleCount_eq_card_filter, tupleCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun u j ↦ φ (u j)) ?_ ?_
  · intro u hu
    obtain ⟨hu_box, huP⟩ := Finset.mem_filter.mp hu
    rw [mem_boxFinset] at hu_box
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_boxFinset.mpr fun j ↦ ?_, huP⟩)
    have h1 : 1 ≤ φ (u j) := by
      have hlt : φ 0 < φ (u j) := hφ (hu_box j).1
      omega
    have h2 : φ (u j) ≤ n := (hφ.monotone (hu_box j).2).trans hm
    exact ⟨h1, h2⟩
  · intro u₁ _ u₂ _ heq
    ext j
    exact hφ.injective (congrFun heq j)

/-- Subsequence pushforward for $l$-dimensional density one: if
$\varphi : \mathbb{N} \to \mathbb{N}$ is strictly increasing with
$\delta(\mathrm{range}(\varphi)) = 1$ and $u \mapsto P(\varphi \circ u)$ holds on a set of
$l$-dimensional density $1$, then $P$ holds on a set of $l$-dimensional density $1$. -/
theorem HasTupleDensity.of_comp_strictMono_of_density_one {l : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hφd : HasAsymptoticDensity (Set.range φ) 1) {P : (Fin l → ℕ) → Prop}
    (hP : HasTupleDensity l {u : Fin l → ℕ | P (fun j ↦ φ (u j))} 1) :
    HasTupleDensity l {v : Fin l → ℕ | P v} 1 := by
  classical
  let A : Set (Fin l → ℕ) := {v : Fin l → ℕ | P v}
  let B : Set (Fin l → ℕ) := {u : Fin l → ℕ | P (fun j ↦ φ (u j))}
  let c0 : ℕ → ℕ := fun n ↦ natInitialCount (Set.range φ) (n + 1)
  let m : ℕ → ℕ := fun n ↦ c0 n - 1
  have hc0_atTop : Filter.Tendsto c0 Filter.atTop Filter.atTop :=
    (hφd.tendsto_natInitialCount_atTop_of_pos zero_lt_one).comp (tendsto_add_atTop_nat 1)
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop :=
    (tendsto_sub_atTop_nat 1).comp hc0_atTop
  have hc0_ge_two : ∀ n : ℕ, φ 1 ≤ n → 2 ≤ c0 n := by
    intro n hn
    have hsub : (Finset.range 2).image φ ⊆ (Finset.range (n + 1)).filter (· ∈ Set.range φ) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨k, rfl⟩⟩
      exact Nat.lt_succ_of_le ((hφ.monotone hk1).trans hn)
    calc 2 = (Finset.range 2).card := (Finset.card_range 2).symm
      _ = ((Finset.range 2).image φ).card := (Finset.card_image_of_injective _ hφ.injective).symm
      _ ≤ ((Finset.range (n + 1)).filter (· ∈ Set.range φ)).card := Finset.card_le_card hsub
      _ = c0 n := (natInitialCount_eq_card_filter (Set.range φ) (n + 1)).symm
  have hphi_m_le : ∀ n : ℕ, φ 1 ≤ n → φ (m n) ≤ n := by
    intro n hn
    have hc2 : 2 ≤ c0 n := hc0_ge_two n hn
    by_contra! hgt
    have hsub : (Finset.range (n + 1)).filter (· ∈ Set.range φ) ⊆ (Finset.range (m n)).image φ := by
      intro y hy
      obtain ⟨hy_lt, k, rfl⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra! hge
      have hle : n < φ k := lt_of_lt_of_le hgt (hφ.monotone hge)
      rw [Finset.mem_range] at hy_lt
      omega
    have hcard := Finset.card_le_card hsub
    rw [← natInitialCount_eq_card_filter, Finset.card_image_of_injective _ hφ.injective,
      Finset.card_range] at hcard
    change c0 n ≤ c0 n - 1 at hcard
    omega
  have hm_ratio : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
    have hdens : Filter.Tendsto (fun n : ℕ ↦ natInitialDensity (Set.range φ) (n + 1))
        Filter.atTop (𝓝 1) :=
      (hasAsymptoticDensity_iff.mp hφd).comp (tendsto_add_atTop_nat 1)
    have hquot : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (𝓝 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hsub_zero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    have hcomb : Filter.Tendsto
        (fun n : ℕ ↦ natInitialDensity (Set.range φ) (n + 1) * (((n : ℝ) + 1) / (n : ℝ)) -
          1 / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa only [mul_one, sub_zero] using (hdens.mul hquot).sub hsub_zero
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (max (φ 1) 1)] with n hn
    have h1 : 1 ≤ c0 n := by have := hc0_ge_two n (le_trans (le_max_left _ _) hn); omega
    have hn' : (n : ℝ) ≠ 0 := by
      have hpos : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact Nat.cast_ne_zero.mpr (by omega)
    have hn1' : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [m, Nat.cast_sub h1, Nat.cast_one, natInitialDensity_def, c0]
    push_cast
    field_simp
  have hlower : Filter.Tendsto
      (fun n : ℕ ↦ tupleDensity l B (m n) * ((m n : ℝ) / (n : ℝ)) ^ l) Filter.atTop (𝓝 1) := by
    have hPm : Filter.Tendsto (fun n : ℕ ↦ tupleDensity l B (m n)) Filter.atTop (𝓝 1) :=
      (hasTupleDensity_iff.mp hP).comp hm_atTop
    simpa only [one_pow, mul_one] using hPm.mul (hm_ratio.pow l)
  rw [hasTupleDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_
    (Filter.Eventually.of_forall (tupleDensity_le_one l A))
  filter_upwards [eventually_ge_atTop (max (φ 1) 1)] with n hn
  have hn_phi : φ 1 ≤ n := le_trans (le_max_left _ _) hn
  have hm_pos : 0 < m n := by have := hc0_ge_two n hn_phi; change 0 < c0 n - 1; omega
  have hm_pow_ne : ((m n : ℝ) ^ l) ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hm_pos.ne')
  have heq : tupleDensity l B (m n) * ((m n : ℝ) / (n : ℝ)) ^ l =
      (tupleCount l B (m n) : ℝ) / (n : ℝ) ^ l := by
    rw [tupleDensity_def, div_pow]
    field_simp
  rw [heq, tupleDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (tupleCount_comp_le_of_strictMono hφ (hphi_m_le n hn_phi))) (by positivity)

/-- For $1 \le l$, the Cartesian power of the even natural numbers has $l$-dimensional asymptotic
natural density $(1 / 2)^l$. -/
theorem hasTupleDensity_pi_univ_even {l : ℕ} (hl : 1 ≤ l) :
    HasTupleDensity l (Set.pi Set.univ fun _ : Fin l ↦ {n : ℕ | Even n}) ((1 / 2 : ℝ) ^ l) :=
  hasTupleDensity_pi_univ hl hasAsymptoticDensity_even

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.HasTupleDensity` at nontrivial density
$(1 / 2)^l$. -/
lemma exists_hasTupleDensity {l : ℕ} (hl : 1 ≤ l) :
    ∃ A : Set (Fin l → ℕ), HasTupleDensity l A ((1 / 2 : ℝ) ^ l) :=
  ⟨_, hasTupleDensity_pi_univ_even hl⟩

/-- Non-tautology witness for `PaperLib.ProbabilityTheory.HasTupleDensity`: $\emptyset$ does not
have $l$-dimensional density $1 / 2$. -/
lemma exists_not_hasTupleDensity (l : ℕ) :
    ∃ A : Set (Fin l → ℕ), ¬ HasTupleDensity l A (1 / 2) :=
  ⟨∅, fun h ↦ by have h0 := h.unique (hasTupleDensity_empty l); norm_num at h0⟩

end PaperLib.ProbabilityTheory
