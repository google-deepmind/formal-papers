module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Vapnik–Chervonenkis Dimension, Pajor's Lemma, and the Sauer–Shelah–Perles Theorem

This module develops the combinatorial theory of Vapnik–Chervonenkis (VC) classes over arbitrary
universe-polymorphic ambient types $\alpha$: set-system traces (projections), shattering, the
growth function $\Pi_{\mathcal{F}}(n)$, and the VC dimension $\mathrm{vc}(\mathcal{F})
\in \mathbb{N} \cup \{\infty\}$.

Building directly on Mathlib's down-compression proof of Pajor's lemma
(`Finset.card_le_card_shatterer`) and Radon's theorem (`Convex.radon_partition`), we establish:

- **Pajor's shattering inequality** (`Statistics.VapnikChervonenkis.pajor_shattered_card_ge`):
  $|\mathcal{F}|_X| \le |\{S \subseteq X : \mathcal{F} \text{ shatters } S\}|$.
- **Exact Sauer–Shelah–Perles lemma** (`Statistics.VapnikChervonenkis.sauer_shelah_perles_le`)
  and its polynomial bound $(e |X| / d)^d$ (`Statistics.VapnikChervonenkis.sauer_shelah_rpow_le`).
- **Logarithmic cardinality bound** (`Statistics.VapnikChervonenkis.vcDim_le_logb_card`):
  $\mathrm{vc}(\mathcal{F}) \le \log_2 |\mathcal{F}|$ for finite nonempty $\mathcal{F}$.
- **Linear threshold and Radon–convexity VC bounds**:
  `Statistics.VapnikChervonenkis.vcDim_linearSignClass_le` ($\mathrm{vc}(\mathrm{sgn}(V))
  \le \dim_{\mathbb{R}} V$) and `Statistics.VapnikChervonenkis.vcDim_of_convex_compl_le`
  ($\mathrm{vc}(\mathcal{F}) \le \dim_{\mathbb{R}} E + 1$ via Radon's theorem).
- **Boolean stability**: invariance under complements (`Statistics.VapnikChervonenkis.vcDim_compl`)
  and the $k$-fold union and intersection bound
  (`Statistics.VapnikChervonenkis.vcDim_union_inter_bound`).
- **Exact witnesses**: one-dimensional closed half-rays (`vcDim = 1`,
  `Statistics.VapnikChervonenkis.vcDim_halfspaces_oneDim`) and closed intervals (`vcDim = 2`,
  `Statistics.VapnikChervonenkis.vcDim_closedIntervals`).

## References

* Abhinandan Nath, *Coresets for $k$-median clustering under Fréchet and Hausdorff distances*,
  arXiv:2104.12141 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Statistics.VapnikChervonenkis

section TraceAndShattering

variable {α : Type*}

/-- Set-theoretic trace (projection) $\{F \cap S \mid F \in \mathcal{F}\}$ of a set family
$\mathcal{F}$ onto a subset $S \subseteq \alpha$. -/
def trace (ℱ : Set (Set α)) (S : Set α) : Set (Set α) :=
  (fun F ↦ F ∩ S) '' ℱ

/-- Definitional unfolding of `trace`. -/
lemma trace_def (ℱ : Set (Set α)) (S : Set α) :
    trace ℱ S = (fun F ↦ F ∩ S) '' ℱ := by rfl

/-- Membership characterization for `trace`. -/
@[simp, grind =] lemma mem_trace_iff {ℱ : Set (Set α)} {S T : Set α} :
    T ∈ trace ℱ S ↔ ∃ F ∈ ℱ, F ∩ S = T := by exact Iff.rfl

/-- Every element of `trace ℱ S` is a subset of $S$. -/
theorem trace_subset_powerset (ℱ : Set (Set α)) (S : Set α) :
    trace ℱ S ⊆ Set.powerset S := by
  rintro T ⟨F, _, rfl⟩
  exact Set.inter_subset_right

/-- Monotonicity of `trace` in the set family. -/
theorem trace_mono_left {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) (S : Set α) :
    trace ℱ S ⊆ trace 𝒢 S :=
  Set.image_mono h

/-- Trace of the empty family is empty. -/
@[simp] theorem trace_empty_family (S : Set α) : trace (∅ : Set (Set α)) S = ∅ := by
  simp [trace_def]

/-- Finite trace of a set family $\mathcal{F}$ on a finite set $X \subseteq \alpha$:
the finset of all $T \subseteq X$ realized as $F \cap X$ for some $F \in \mathcal{F}$. -/
noncomputable def finsetTrace (ℱ : Set (Set α)) (X : Finset α) : Finset (Finset α) := by
  classical
  exact X.powerset.filter fun (T : Finset α) ↦ ∃ F ∈ ℱ, F ∩ (X : Set α) = (T : Set α)

/-- Definitional unfolding of `finsetTrace`. -/
lemma finsetTrace_def (ℱ : Set (Set α)) (X : Finset α) [DecidablePred fun T : Finset α ↦
    ∃ F ∈ ℱ, F ∩ (X : Set α) = (T : Set α)] :
    finsetTrace ℱ X =
      X.powerset.filter fun (T : Finset α) ↦ ∃ F ∈ ℱ, F ∩ (X : Set α) = (T : Set α) := by
  classical
  ext T
  simp [finsetTrace]

/-- Membership characterization for `finsetTrace`. -/
@[simp, grind =] theorem mem_finsetTrace_iff {ℱ : Set (Set α)} {X T : Finset α} :
    T ∈ finsetTrace ℱ X ↔ T ⊆ X ∧ ∃ F ∈ ℱ, F ∩ (X : Set α) = (T : Set α) := by
  classical
  simp [finsetTrace]

/-- Every member of `finsetTrace ℱ X` is a subset of $X$. -/
theorem finsetTrace_subset_powerset (ℱ : Set (Set α)) (X : Finset α) :
    finsetTrace ℱ X ⊆ X.powerset := by
  classical
  exact Finset.filter_subset _ _

/-- Monotonicity of `finsetTrace` in the set family. -/
theorem finsetTrace_mono {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) (X : Finset α) :
    finsetTrace ℱ X ⊆ finsetTrace 𝒢 X := by
  intro T hT
  rcases mem_finsetTrace_iff.mp hT with ⟨hTX, F, hF, hEq⟩
  exact mem_finsetTrace_iff.mpr ⟨hTX, F, h hF, hEq⟩

/-- The finite trace of the empty family is empty. -/
@[simp] theorem finsetTrace_empty_family (X : Finset α) :
    finsetTrace (∅ : Set (Set α)) X = ∅ := by
  ext T
  simp

/-- The finite trace of a nonempty family on $X$ is nonempty. -/
theorem finsetTrace_nonempty_iff {ℱ : Set (Set α)} {X : Finset α} :
    (finsetTrace ℱ X).Nonempty ↔ ℱ.Nonempty := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    rcases (mem_finsetTrace_iff.mp hT).2 with ⟨F, hF, _⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    refine ⟨X.filter (· ∈ F), mem_finsetTrace_iff.mpr ⟨Finset.filter_subset _ _, F, hF, ?_⟩⟩
    ext a
    simp [and_comm]

/-- Trivial exponential bound $|\mathcal{F}|_X| \le 2^{|X|}$. -/
theorem card_finsetTrace_le_two_pow (ℱ : Set (Set α)) (X : Finset α) :
    (finsetTrace ℱ X).card ≤ 2 ^ X.card := by
  simpa [Finset.card_powerset] using Finset.card_le_card (finsetTrace_subset_powerset ℱ X)

/-- A set family $\mathcal{F}$ *shatters* a subset $S \subseteq \alpha$ if every subset
$T \subseteq S$ is realized as $F \cap S$ for some $F \in \mathcal{F}$. -/
def Shatters (ℱ : Set (Set α)) (S : Set α) : Prop :=
  ∀ T ⊆ S, ∃ F ∈ ℱ, F ∩ S = T

/-- Definitional unfolding of `Shatters`. -/
lemma shatters_def (ℱ : Set (Set α)) (S : Set α) :
    Shatters ℱ S = ∀ T ⊆ S, ∃ F ∈ ℱ, F ∩ S = T := by rfl

/-- Logical characterization of `Shatters`. -/
@[simp, grind =] lemma shatters_iff {ℱ : Set (Set α)} {S : Set α} :
    Shatters ℱ S ↔ ∀ T ⊆ S, ∃ F ∈ ℱ, F ∩ S = T := by exact Iff.rfl

/-- `Shatters ℱ S` holds if and only if the trace of $\mathcal{F}$ onto $S$ is the full powerset
$\mathcal{P}(S)$. -/
theorem shatters_iff_trace_eq_powerset {ℱ : Set (Set α)} {S : Set α} :
    Shatters ℱ S ↔ trace ℱ S = Set.powerset S := by
  constructor
  · intro h
    refine Set.Subset.antisymm (trace_subset_powerset ℱ S) fun T hT ↦ ?_
    exact mem_trace_iff.mpr (h T hT)
  · intro h T hT
    have hmem : T ∈ trace ℱ S := h ▸ hT
    exact mem_trace_iff.mp hmem

/-- Monotonicity of `Shatters` in the set family. -/
theorem Shatters.mono_left {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) {S : Set α} (hS : Shatters ℱ S) :
    Shatters 𝒢 S := by
  intro T hT
  rcases hS T hT with ⟨F, hF, hEq⟩
  exact ⟨F, h hF, hEq⟩

/-- Anti-monotonicity of `Shatters` in the ground set: shattering passes to subsets. -/
theorem Shatters.mono_right {ℱ : Set (Set α)} {S' S : Set α} (h : S' ⊆ S) (hS : Shatters ℱ S) :
    Shatters ℱ S' := by
  intro T hT
  rcases hS T (hT.trans h) with ⟨F, hF, hEq⟩
  refine ⟨F, hF, ?_⟩
  calc
    F ∩ S' = F ∩ (S ∩ S') := by rw [Set.inter_eq_right.mpr h]
    _ = (F ∩ S) ∩ S' := (Set.inter_assoc F S S').symm
    _ = T ∩ S' := by rw [hEq]
    _ = T := Set.inter_eq_left.mpr hT

/-- The empty set is shattered by $\mathcal{F}$ if and only if $\mathcal{F}$ is nonempty. -/
theorem shatters_empty_iff {ℱ : Set (Set α)} :
    Shatters ℱ (∅ : Set α) ↔ ℱ.Nonempty := by
  constructor
  · intro h
    rcases h ∅ Set.Subset.rfl with ⟨F, hF, _⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩ T hT
    rw [Set.subset_empty_iff.mp hT]
    exact ⟨F, hF, Set.inter_empty F⟩

/-- Any family that shatters some set is nonempty. -/
theorem Shatters.nonempty {ℱ : Set (Set α)} {S : Set α} (h : Shatters ℱ S) : ℱ.Nonempty :=
  shatters_empty_iff.mp (h.mono_right (Set.empty_subset S))

/-- The full powerset family shatters every subset. -/
theorem shatters_univ (S : Set α) : Shatters (Set.univ : Set (Set α)) S :=
  fun T hT ↦ ⟨T, Set.mem_univ T, Set.inter_eq_left.mpr hT⟩

/-- Shattering is invariant under taking complements of every set in the family. -/
theorem shatters_compl_iff {ℱ : Set (Set α)} {S : Set α} :
    Shatters (compl '' ℱ) S ↔ Shatters ℱ S := by
  constructor <;> intro h T hT
  · rcases h (S \ T) Set.sdiff_subset with ⟨G, ⟨F, hF, rfl⟩, hEq⟩
    refine ⟨F, hF, ?_⟩
    ext x
    constructor
    · rintro ⟨hxF, hxS⟩
      by_contra hxT
      have hx_diff : x ∈ S \ T := ⟨hxS, hxT⟩
      rw [← hEq] at hx_diff
      exact hx_diff.1 hxF
    · intro hxT
      have hxS : x ∈ S := hT hxT
      refine ⟨?_, hxS⟩
      by_contra hxF
      have hx_in : x ∈ Fᶜ ∩ S := ⟨hxF, hxS⟩
      rw [hEq] at hx_in
      exact hx_in.2 hxT
  · rcases h (S \ T) Set.sdiff_subset with ⟨F, hF, hEq⟩
    refine ⟨Fᶜ, ⟨F, hF, rfl⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨hxF, hxS⟩
      by_contra hxT
      have hx_diff : x ∈ S \ T := ⟨hxS, hxT⟩
      rw [← hEq] at hx_diff
      exact hxF hx_diff.1
    · intro hxT
      have hxS : x ∈ S := hT hxT
      refine ⟨?_, hxS⟩
      intro hxF
      have hx_in : x ∈ F ∩ S := ⟨hxF, hxS⟩
      rw [hEq] at hx_in
      exact hx_in.2 hxT

/-- A family $\mathcal{F}$ shatters a finset $X$ if and only if its finite trace equals
`X.powerset`. -/
theorem shatters_finset_iff_finsetTrace_eq_powerset {ℱ : Set (Set α)} {X : Finset α} :
    Shatters ℱ (X : Set α) ↔ finsetTrace ℱ X = X.powerset := by
  classical
  constructor
  · intro h
    refine Finset.Subset.antisymm (finsetTrace_subset_powerset ℱ X) fun T hT ↦ ?_
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    rcases h (T : Set α) (by exact_mod_cast hTX) with ⟨F, hF, hEq⟩
    exact mem_finsetTrace_iff.mpr ⟨hTX, F, hF, hEq⟩
  · intro h T hT
    let U : Finset α := X.filter (· ∈ T)
    have hU_coe : (U : Set α) = T := by
      ext a
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun ha ↦ hT ha
    have hU_mem : U ∈ finsetTrace ℱ X := by
      rw [h]
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rcases (mem_finsetTrace_iff.mp hU_mem).2 with ⟨F, hF, hEq⟩
    exact ⟨F, hF, hEq.trans hU_coe⟩

/-- A family $\mathcal{F}$ shatters a finset $X$ if and only if $|\mathcal{F}|_X| = 2^{|X|}$. -/
theorem shatters_finset_iff_card_finsetTrace_eq {ℱ : Set (Set α)} {X : Finset α} :
    Shatters ℱ (X : Set α) ↔ (finsetTrace ℱ X).card = 2 ^ X.card := by
  rw [shatters_finset_iff_finsetTrace_eq_powerset]
  constructor
  · intro h
    rw [h, Finset.card_powerset]
  · intro h
    exact Finset.eq_of_subset_of_card_le (finsetTrace_subset_powerset ℱ X)
      (by rw [Finset.card_powerset, h])

/-- Exact bridge to Mathlib's `Finset.shatterer`: the shatterer of `finsetTrace ℱ X` consists
precisely of the subsets $S \subseteq X$ shattered by $\mathcal{F}$. -/
theorem shatterer_finsetTrace_eq [DecidableEq α] (ℱ : Set (Set α)) (X : Finset α)
    [DecidablePred fun S : Finset α ↦ Shatters ℱ (S : Set α)] :
    (finsetTrace ℱ X).shatterer =
      X.powerset.filter fun (S : Finset α) ↦ Shatters ℱ (S : Set α) := by
  classical
  ext S
  simp only [Finset.mem_shatterer, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hS
    obtain ⟨U, hU_mem, hSU⟩ := hS.exists_superset
    have hSX : S ⊆ X := hSU.trans (mem_finsetTrace_iff.mp hU_mem).1
    refine ⟨hSX, fun T hT ↦ ?_⟩
    let V : Finset α := S.filter (· ∈ T)
    have hVS : V ⊆ S := Finset.filter_subset _ _
    have hV_coe : (V : Set α) = T := by
      ext a
      simp only [V, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun ha ↦ hT ha
    obtain ⟨W, hW_mem, hSW⟩ := hS hVS
    rcases (mem_finsetTrace_iff.mp hW_mem).2 with ⟨F, hF, hEq⟩
    refine ⟨F, hF, ?_⟩
    calc
      F ∩ (S : Set α) = F ∩ ((X : Set α) ∩ (S : Set α)) := by
        rw [Set.inter_eq_right.mpr (show (S : Set α) ⊆ (X : Set α) by exact_mod_cast hSX)]
      _ = (F ∩ (X : Set α)) ∩ (S : Set α) := (Set.inter_assoc _ _ _).symm
      _ = (W : Set α) ∩ (S : Set α) := by rw [hEq]
      _ = ((S ∩ W : Finset α) : Set α) := by rw [Finset.coe_inter, Set.inter_comm]
      _ = (V : Set α) := by rw [hSW]
      _ = T := hV_coe
  · rintro ⟨hSX, hS⟩ V hVS
    rcases hS (V : Set α) (by exact_mod_cast hVS) with ⟨F, hF, hFS⟩
    let W : Finset α := X.filter (· ∈ F)
    have hWX : W ⊆ X := Finset.filter_subset _ _
    have hW_coe : (W : Set α) = F ∩ (X : Set α) := by
      ext a
      simp [W, and_comm]
    refine ⟨W, mem_finsetTrace_iff.mpr ⟨hWX, F, hF, hW_coe.symm⟩, ?_⟩
    ext a
    simp only [Finset.mem_inter, W, Finset.mem_filter]
    constructor
    · rintro ⟨haS, -, haF⟩
      have haV : a ∈ (V : Set α) := hFS ▸ ⟨haF, haS⟩
      exact Finset.mem_coe.mp haV
    · intro haV
      have haS : a ∈ S := hVS haV
      have ha_inter : a ∈ F ∩ (S : Set α) := hFS.symm ▸ Finset.mem_coe.mpr haV
      exact ⟨haS, hSX haS, ha_inter.1⟩

/-- Bridge to Mathlib's `Finset.Shatters`: `Shatters ℱ X` holds iff `(finsetTrace ℱ X).Shatters X`.
-/
theorem shatters_finset_iff_finsetShatters [DecidableEq α] {ℱ : Set (Set α)} {X : Finset α} :
    Shatters ℱ (X : Set α) ↔ (finsetTrace ℱ X).Shatters X := by
  classical
  have h := congrArg (X ∈ ·) (shatterer_finsetTrace_eq ℱ X)
  simpa [Finset.mem_shatterer] using h.symm

end TraceAndShattering

section GrowthAndVCDim

variable {α : Type*}

/-- The growth function (shattering coefficient) $\Pi_{\mathcal{F}}(n) = \max \{|\mathcal{F}|_X|
: X \subseteq \alpha, |X| = n\}$ of a set family $\mathcal{F}$. -/
noncomputable def growthFunction (ℱ : Set (Set α)) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ X : Finset α, X.card = n ∧ (finsetTrace ℱ X).card = m}

/-- Definitional unfolding of `growthFunction`. -/
lemma growthFunction_def (ℱ : Set (Set α)) (n : ℕ) :
    growthFunction ℱ n =
      sSup {m : ℕ | ∃ X : Finset α, X.card = n ∧ (finsetTrace ℱ X).card = m} := by rfl

private lemma bddAbove_growthSet (ℱ : Set (Set α)) (n : ℕ) :
    BddAbove {m : ℕ | ∃ X : Finset α, X.card = n ∧ (finsetTrace ℱ X).card = m} := by
  refine ⟨2 ^ n, ?_⟩
  rintro m ⟨X, rfl, rfl⟩
  exact card_finsetTrace_le_two_pow ℱ X

/-- Every finite trace on an $n$-element set has cardinality at most `growthFunction ℱ n`. -/
theorem card_finsetTrace_le_growthFunction (ℱ : Set (Set α)) {X : Finset α} {n : ℕ}
    (hX : X.card = n) :
    (finsetTrace ℱ X).card ≤ growthFunction ℱ n :=
  le_csSup (bddAbove_growthSet ℱ n) ⟨X, hX, rfl⟩

/-- Upper-bound characterization of `growthFunction`. -/
theorem growthFunction_le_iff {ℱ : Set (Set α)} {n M : ℕ} :
    growthFunction ℱ n ≤ M ↔ ∀ X : Finset α, X.card = n → (finsetTrace ℱ X).card ≤ M := by
  constructor
  · intro h X hX
    exact (card_finsetTrace_le_growthFunction ℱ hX).trans h
  · intro h
    rw [growthFunction_def]
    by_cases hne : {m : ℕ | ∃ X : Finset α, X.card = n ∧ (finsetTrace ℱ X).card = m}.Nonempty
    · refine csSup_le hne ?_
      rintro m ⟨X, hX, rfl⟩
      exact h X hX
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
      exact Nat.zero_le M

/-- Trivial exponential upper bound $\Pi_{\mathcal{F}}(n) \le 2^n$. -/
theorem growthFunction_le_two_pow (ℱ : Set (Set α)) (n : ℕ) :
    growthFunction ℱ n ≤ 2 ^ n :=
  growthFunction_le_iff.mpr fun X hX ↦ hX ▸ card_finsetTrace_le_two_pow ℱ X

/-- Growth function of the empty family vanishes identically. -/
@[simp] theorem growthFunction_empty (n : ℕ) :
    growthFunction (∅ : Set (Set α)) n = 0 :=
  Nat.eq_zero_of_le_zero (growthFunction_le_iff.mpr fun X _ ↦ by simp)

/-- Monotonicity of `growthFunction` in the set family. -/
theorem growthFunction_mono {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) (n : ℕ) :
    growthFunction ℱ n ≤ growthFunction 𝒢 n :=
  growthFunction_le_iff.mpr fun X hX ↦
    (Finset.card_le_card (finsetTrace_mono h X)).trans
      (card_finsetTrace_le_growthFunction 𝒢 hX)

/-- The Vapnik–Chervonenkis dimension $\mathrm{vc}(\mathcal{F}) \in \mathbb{N} \cup \{\infty\}$,
defined as the supremum of cardinalities of finite subsets shattered by $\mathcal{F}$. -/
noncomputable def vcDim (ℱ : Set (Set α)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ X : Finset α, X.card = m ∧ Shatters ℱ (X : Set α)})

/-- Definitional unfolding of `vcDim`. -/
lemma vcDim_def (ℱ : Set (Set α)) :
    vcDim ℱ =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ X : Finset α, X.card = m ∧ Shatters ℱ (X : Set α)})
    := by rfl

/-- If $\mathcal{F}$ shatters a finset $X$, then $|X| \le \mathrm{vc}(\mathcal{F})$. -/
theorem le_vcDim_of_shatters {ℱ : Set (Set α)} {X : Finset α} (h : Shatters ℱ (X : Set α)) :
    (X.card : ℕ∞) ≤ vcDim ℱ :=
  le_sSup ⟨X.card, ⟨X, rfl, h⟩, rfl⟩

/-- Characterization of $\mathrm{vc}(\mathcal{F}) \le d$ via shattered finset cardinalities. -/
theorem vcDim_le_iff {ℱ : Set (Set α)} {d : ℕ} :
    vcDim ℱ ≤ (d : ℕ∞) ↔ ∀ X : Finset α, Shatters ℱ (X : Set α) → X.card ≤ d := by
  constructor
  · intro h X hX
    exact Nat.cast_le.mp ((le_vcDim_of_shatters hX).trans h)
  · intro h
    rw [vcDim_def]
    refine sSup_le ?_
    rintro _ ⟨m, ⟨X, rfl, hX⟩, rfl⟩
    exact Nat.cast_le.mpr (h X hX)

/-- Equivalent characterization: $\mathrm{vc}(\mathcal{F}) \le d$ iff no $(d+1)$-element
finset is shattered by $\mathcal{F}$. -/
theorem vcDim_le_iff_forall_card_succ {ℱ : Set (Set α)} {d : ℕ} :
    vcDim ℱ ≤ (d : ℕ∞) ↔ ∀ X : Finset α, X.card = d + 1 → ¬ Shatters ℱ (X : Set α) := by
  rw [vcDim_le_iff]
  constructor
  · intro h X hX hshat
    have := h X hshat
    omega
  · intro h X hshat
    by_contra hgt
    push Not at hgt
    obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    exact h Y hYcard (hshat.mono_right (by exact_mod_cast hYX))

/-- Characterization of infinite VC dimension. -/
theorem vcDim_eq_top_iff {ℱ : Set (Set α)} :
    vcDim ℱ = ⊤ ↔ ∀ d : ℕ, ∃ X : Finset α, X.card = d ∧ Shatters ℱ (X : Set α) := by
  constructor
  · intro h d
    by_contra hall
    push Not at hall
    have hle : vcDim ℱ ≤ (d : ℕ∞) := by
      refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
      have hd_le : d ≤ X.card := by omega
      obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hd_le
      exact hall Y hYcard (hshat.mono_right (by exact_mod_cast hYX))
    rw [h] at hle
    exact (ENat.natCast_ne_top d) (top_unique hle)
  · intro h
    refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
    lift c to ℕ using hc.ne
    obtain ⟨X, hX, hshat⟩ := h (c + 1)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self c)
      (hX ▸ le_vcDim_of_shatters hshat)

/-- Monotonicity of `vcDim` in the set family. -/
theorem vcDim_mono {ℱ 𝒢 : Set (Set α)} (h : ℱ ⊆ 𝒢) : vcDim ℱ ≤ vcDim 𝒢 := by
  rw [vcDim_def, vcDim_def]
  refine sSup_le_sSup (Set.image_mono ?_)
  rintro m ⟨X, rfl, hX⟩
  exact ⟨X, rfl, hX.mono_left h⟩

/-- The empty family has VC dimension $0$. -/
@[simp] theorem vcDim_empty : vcDim (∅ : Set (Set α)) = 0 := by
  refine le_antisymm ?_ bot_le
  exact vcDim_le_iff.mpr fun X hX ↦ (Set.not_nonempty_empty hX.nonempty).elim

/-- Any singleton family has VC dimension $0$. -/
@[simp] theorem vcDim_singleton (F : Set α) : vcDim ({F} : Set (Set α)) = 0 := by
  refine le_antisymm ?_ bot_le
  refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
  have hcard : (finsetTrace ({F} : Set (Set α)) X).card ≤ 1 := by
    classical
    have hsub : finsetTrace ({F} : Set (Set α)) X ⊆ {X.filter (· ∈ F)} := by
      intro T hT
      rcases (mem_finsetTrace_iff.mp hT).2 with ⟨G, hG, hEq⟩
      rw [Set.mem_singleton_iff.mp hG] at hEq
      refine Finset.mem_singleton.mpr ?_
      ext a
      have h1 := Set.ext_iff.mp hEq a
      simp only [Set.mem_inter_iff, Finset.mem_coe] at h1
      rw [Finset.mem_filter, ← h1, and_comm]
    exact (Finset.card_le_card hsub).trans (by simp)
  have h2 := shatters_finset_iff_card_finsetTrace_eq.mp hshat
  rw [hX] at h2
  omega

/-- VC dimension is invariant under taking complements of every set in the family. -/
@[simp] theorem vcDim_compl (ℱ : Set (Set α)) : vcDim (compl '' ℱ) = vcDim ℱ := by
  simp only [vcDim_def, shatters_compl_iff]

end GrowthAndVCDim

section PajorAndSauerShelah

variable {α : Type*}

/-- **Pajor's Lemma** (1985): for any set family $\mathcal{F}$ and any finite set $X \subseteq
\alpha$, the number of distinct traces $|\mathcal{F}|_X|$ is bounded above by the number of
subsets $S \subseteq X$ shattered by $\mathcal{F}$. -/
theorem pajor_shattered_card_ge (ℱ : Set (Set α)) (X : Finset α)
    [DecidablePred fun S : Finset α ↦ Shatters ℱ (S : Set α)] :
    (finsetTrace ℱ X).card ≤
      (X.powerset.filter fun (S : Finset α) ↦ Shatters ℱ (S : Set α)).card := by
  classical
  have h := Finset.card_le_card_shatterer (finsetTrace ℱ X)
  rw [shatterer_finsetTrace_eq ℱ X] at h
  convert h using 2

/-- **Sauer–Shelah–Perles Lemma**: if $\mathrm{vc}(\mathcal{F}) \le d$, then for every finite
set $X \subseteq \alpha$,
$|\mathcal{F}|_X| \le \sum_{k=0}^{d} \binom{|X|}{k}$. -/
theorem sauer_shelah_perles_le {ℱ : Set (Set α)} {d : ℕ} (hvc : vcDim ℱ ≤ (d : ℕ∞))
    (X : Finset α) :
    (finsetTrace ℱ X).card ≤ ∑ k ∈ Finset.range (d + 1), X.card.choose k := by
  classical
  have hpajor := pajor_shattered_card_ge ℱ X
  have hsub : (X.powerset.filter fun (S : Finset α) ↦ Shatters ℱ (S : Set α)) ⊆
      (Finset.range (d + 1)).biUnion (fun k ↦ X.powersetCard k) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hshat⟩
    have hcard : S.card ≤ d := vcDim_le_iff.mp hvc S hshat
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hSpow, rfl⟩⟩
  refine hpajor.trans ((Finset.card_le_card hsub).trans ?_)
  calc
    ((Finset.range (d + 1)).biUnion fun k ↦ X.powersetCard k).card
      ≤ ∑ k ∈ Finset.range (d + 1), (X.powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (d + 1), X.card.choose k := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.card_powersetCard k X

/-- Growth-function form of the Sauer–Shelah–Perles lemma:
$\Pi_{\mathcal{F}}(n) \le \sum_{k=0}^{d} \binom{n}{k}$. -/
theorem growthFunction_le_sum_choose {ℱ : Set (Set α)} {d : ℕ} (hvc : vcDim ℱ ≤ (d : ℕ∞))
    (n : ℕ) :
    growthFunction ℱ n ≤ ∑ k ∈ Finset.range (d + 1), n.choose k :=
  growthFunction_le_iff.mpr fun X hX ↦ hX ▸ sauer_shelah_perles_le hvc X

/-- Elementary binomial tail inequality: for $1 \le d \le n$,
$\sum_{k=0}^{d} \binom{n}{k} \le (e n / d)^d$. -/
theorem sum_choose_le_exp_mul_div_pow {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hd hdn
  let x : ℝ := (d : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hn_pos
  have hx_le_one : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have h1 : x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * x ^ k := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm (x ^ d)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one hkd)
      (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * x ^ k ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hdn 1))
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le _)
  have h3 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k = (1 + x) ^ n := by
    rw [add_comm (1 : ℝ) x, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have h4 : (1 + x) ^ n ≤ Real.exp (d : ℝ) := by
    have hstep : 1 + x ≤ Real.exp x := by
      simpa [add_comm] using Real.add_one_le_exp x
    calc
      (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp ((n : ℝ) * x) := (Real.exp_natCast_mul n x).symm
      _ = Real.exp (d : ℝ) := by
        congr 1
        dsimp [x]
        field_simp [hn_pos.ne']
  have hprod : x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ Real.exp (d : ℝ) :=
    h1.trans (h2.trans (h3.le.trans h4))
  have hxd_pos : 0 < x ^ d := pow_pos hx_pos d
  have hdiv : ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ Real.exp (d : ℝ) / x ^ d :=
    (le_div_iff₀' hxd_pos).mpr hprod
  refine hdiv.trans_eq ?_
  rw [show Real.exp (d : ℝ) = (Real.exp 1) ^ d by rw [← Real.exp_natCast_mul, mul_one], ← div_pow]
  congr 1
  dsimp [x]
  field_simp [hd_pos.ne', hn_pos.ne']

/-- **Polynomial Sauer–Shelah–Perles Bound**: if $\mathrm{vc}(\mathcal{F}) \le d$ with
$1 \le d \le |X|$, then $|\mathcal{F}|_X| \le (e |X| / d)^d$. -/
theorem sauer_shelah_rpow_le {ℱ : Set (Set α)} {d : ℕ} (hvc : vcDim ℱ ≤ (d : ℕ∞))
    (hd : 1 ≤ d) {X : Finset α} (hX : d ≤ X.card) :
    ((finsetTrace ℱ X).card : ℝ) ≤ (Real.exp 1 * (X.card : ℝ) / (d : ℝ)) ^ d :=
  (Nat.cast_le.mpr (sauer_shelah_perles_le hvc X)).trans (sum_choose_le_exp_mul_div_pow hd hX)

/-- Growth-function polynomial bound: for $\mathrm{vc}(\mathcal{F}) \le d$ and $1 \le d \le n$,
$\Pi_{\mathcal{F}}(n) \le (e n / d)^d$. -/
theorem growthFunction_rpow_le {ℱ : Set (Set α)} {d n : ℕ} (hvc : vcDim ℱ ≤ (d : ℕ∞))
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    (growthFunction ℱ n : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
  (Nat.cast_le.mpr (growthFunction_le_sum_choose hvc n)).trans
    (sum_choose_le_exp_mul_div_pow hd hdn)

/-- Every finite set shattered by a finite family $\mathcal{F}$ satisfies
$2^{|X|} \le |\mathcal{F}|$. -/
theorem two_pow_card_le_card_of_shatters {ℱ : Finset (Set α)} {X : Finset α}
    (h : Shatters (ℱ : Set (Set α)) (X : Set α)) :
    2 ^ X.card ≤ ℱ.card := by
  classical
  have htrace : (finsetTrace (ℱ : Set (Set α)) X).card = 2 ^ X.card :=
    shatters_finset_iff_card_finsetTrace_eq.mp h
  rw [← htrace]
  have hsub : finsetTrace (ℱ : Set (Set α)) X ⊆ ℱ.image (fun F ↦ X.filter (· ∈ F)) := by
    intro T hT
    rcases (mem_finsetTrace_iff.mp hT).2 with ⟨F, hF, hEq⟩
    refine Finset.mem_image.mpr ⟨F, Finset.mem_coe.mp hF, ?_⟩
    ext a
    have h1 := Set.ext_iff.mp hEq a
    simp only [Set.mem_inter_iff, Finset.mem_coe] at h1
    rw [Finset.mem_filter, and_comm, h1]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Logarithmic Cardinality Bound**: for any finite nonempty set family $\mathcal{F}$,
$\mathrm{vc}(\mathcal{F}) < \infty$ and $\mathrm{vc}(\mathcal{F}) \le \log_2 |\mathcal{F}|$.
-/
theorem vcDim_le_logb_card {ℱ : Finset (Set α)} (hℱ : ℱ.Nonempty) :
    vcDim (ℱ : Set (Set α)) ≠ ⊤ ∧
      ((vcDim (ℱ : Set (Set α))).toNat : ℝ) ≤ Real.logb 2 (ℱ.card : ℝ) := by
  have hle_card : vcDim (ℱ : Set (Set α)) ≤ (ℱ.card : ℕ∞) := by
    refine vcDim_le_iff.mpr fun X hX ↦ ?_
    have hpow := two_pow_card_le_card_of_shatters hX
    exact (Nat.lt_two_pow_self (n := X.card)).le.trans hpow
  have hne_top : vcDim (ℱ : Set (Set α)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_card
  refine ⟨hne_top, ?_⟩
  set d : ℕ := (vcDim (ℱ : Set (Set α))).toNat
  have hd_eq : vcDim (ℱ : Set (Set α)) = (d : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hpow : 2 ^ d ≤ ℱ.card := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, pow_zero]
      exact Finset.one_le_card.mpr hℱ
    · by_contra hnot
      have hlt : vcDim (ℱ : Set (Set α)) ≤ ((d - 1 : ℕ) : ℕ∞) := by
        refine vcDim_le_iff.mpr fun X hX ↦ ?_
        have hXle : X.card ≤ d := vcDim_le_iff.mp hd_eq.le X hX
        by_contra hgt
        have hXeq : X.card = d := by omega
        exact hnot (hXeq ▸ two_pow_card_le_card_of_shatters hX)
      rw [hd_eq] at hlt
      have : d ≤ d - 1 := Nat.cast_le.mp hlt
      omega
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℱ
  have hpow_r : (2 : ℝ) ^ (d : ℝ) ≤ (ℱ.card : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_r
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

end PajorAndSauerShelah

section LinearAndRadonBounds

/-- The threshold sign class $\mathrm{sgn}(V) = \{\{x \in \alpha \mid 0 \le f(x)\} : f \in V\}$
associated with a real vector space $V \subseteq \mathbb{R}^\alpha$. -/
def linearSignClass {α : Type*} (V : Submodule ℝ (α → ℝ)) : Set (Set α) :=
  {S | ∃ f ∈ V, S = {x | 0 ≤ f x}}

/-- Definitional unfolding of `linearSignClass`. -/
lemma linearSignClass_def {α : Type*} (V : Submodule ℝ (α → ℝ)) :
    linearSignClass V = {S | ∃ f ∈ V, S = {x | 0 ≤ f x}} := by rfl

/-- Membership characterization for `linearSignClass`. -/
@[simp, grind =] lemma mem_linearSignClass_iff {α : Type*} {V : Submodule ℝ (α → ℝ)}
    {S : Set α} :
    S ∈ linearSignClass V ↔ ∃ f ∈ V, S = {x | 0 ≤ f x} := by exact Iff.rfl

/-- **Dudley–Steele Linear Threshold VC Bound**: for any finite-dimensional real subspace
$V \subseteq \mathbb{R}^\alpha$, the threshold sign class $\mathrm{sgn}(V)$ has
$\mathrm{vc}(\mathrm{sgn}(V)) \le \dim_{\mathbb{R}} V$. -/
theorem vcDim_linearSignClass_le {α : Type*} (V : Submodule ℝ (α → ℝ))
    [FiniteDimensional ℝ V] :
    vcDim (linearSignClass V) ≤ (Module.finrank ℝ V : ℕ∞) := by
  classical
  refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
  let evalDual : X → Module.Dual ℝ V := fun x ↦
    { toFun := fun f ↦ f.val x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdep : ¬ LinearIndependent ℝ evalDual := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_coe, hX, Subspace.dual_finrank_eq] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hsum_zero, ⟨x₀, hx₀_ne⟩⟩ := hdep
  let c' : X → ℝ := if 0 < c x₀ then c else fun x ↦ -c x
  have hsum' : ∑ x : X, c' x • evalDual x = 0 := by
    dsimp [c']
    split_ifs
    · exact hsum_zero
    · calc
        ∑ x : X, (-c x) • evalDual x = -(∑ x : X, c x • evalDual x) := by
          simp_rw [neg_smul]
          rw [Finset.sum_neg_distrib]
        _ = 0 := by rw [hsum_zero, neg_zero]
  have hx₀_pos : 0 < c' x₀ := by
    dsimp [c']
    split_ifs with hpos
    · exact hpos
    · have hlt : c x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx₀_ne
      linarith
  let T : Set α := {a | ∃ h : a ∈ X, c' ⟨a, h⟩ < 0}
  have hTX : T ⊆ (X : Set α) := fun _ ⟨h, _⟩ ↦ h
  rcases hshat T hTX with ⟨S, hS_mem, hSX⟩
  rcases mem_linearSignClass_iff.mp hS_mem with ⟨f, hfV, rfl⟩
  have heval_zero : ∑ x : X, c' x * f x.val = 0 := by
    have h0 := congrArg (fun φ : Module.Dual ℝ V ↦ φ ⟨f, hfV⟩) hsum'
    simpa [evalDual, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0
  have hterm_nonpos : ∀ x : X, c' x * f x.val ≤ 0 := fun x ↦ by
    by_cases hneg : c' x < 0
    · have hxT : x.val ∈ T := ⟨x.property, hneg⟩
      rw [← hSX] at hxT
      have hf_nonneg : 0 ≤ f x.val := hxT.1
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le hf_nonneg
    · have hcx_nonneg : 0 ≤ c' x := not_lt.mp hneg
      have hx_not_T : x.val ∉ T := fun ⟨_, hc⟩ ↦ hneg hc
      rw [← hSX] at hx_not_T
      have hf_neg : f x.val < 0 := by
        by_contra hf_nonneg
        exact hx_not_T ⟨not_lt.mp hf_nonneg, x.property⟩
      exact mul_nonpos_of_nonneg_of_nonpos hcx_nonneg hf_neg.le
  have hx₀_neg : c' x₀ * f x₀.val < 0 := by
    have hx₀_not_T : x₀.val ∉ T := fun ⟨_, hc⟩ ↦ not_lt.mpr hx₀_pos.le hc
    rw [← hSX] at hx₀_not_T
    have hf_neg : f x₀.val < 0 := by
      by_contra hf_nonneg
      exact hx₀_not_T ⟨not_lt.mp hf_nonneg, x₀.property⟩
    exact mul_neg_of_pos_of_neg hx₀_pos hf_neg
  have hsum_neg : ∑ x : X, c' x * f x.val < 0 := by
    calc
      ∑ x : X, c' x * f x.val < ∑ _x : X, (0 : ℝ) :=
        Finset.sum_lt_sum (fun x _ ↦ hterm_nonpos x) ⟨x₀, Finset.mem_univ x₀, hx₀_neg⟩
      _ = 0 := by simp
  linarith

/-- **Radon's Theorem VC Bound for Halfspace-Type Convex Classes**: if every set $H \in \mathcal{F}$
in a finite-dimensional real vector space $E$ is convex with convex complement $H^c$, then
$\mathrm{vc}(\mathcal{F}) \le \dim_{\mathbb{R}} E + 1$. -/
theorem vcDim_of_convex_compl_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ℱ : Set (Set E)}
    (hconv : ∀ H ∈ ℱ, Convex ℝ H ∧ Convex ℝ Hᶜ) :
    vcDim ℱ ≤ (Module.finrank ℝ E + 1 : ℕ) := by
  refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
  let e : Fin (Module.finrank ℝ E + 2) ≃ X :=
    (Fintype.equivFinOfCardEq (by simpa using hX)).symm
  let f : Fin (Module.finrank ℝ E + 2) → E := fun i ↦ (e i).val
  have hinj : Function.Injective f := fun _ _ hij ↦ e.injective (Subtype.ext hij)
  have hfin_le : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  have hnot_aff : ¬ AffineIndependent ℝ f :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (Fintype.card_fin _)).mp hfin_le
  obtain ⟨I, ⟨z, hzI, hzIc⟩⟩ := Convex.radon_partition hnot_aff
  let T : Set E := f '' I
  have hTX : T ⊆ (X : Set E) := by
    rintro _ ⟨i, _, rfl⟩
    exact (e i).property
  rcases hshat T hTX with ⟨H, hH, hHX⟩
  have hI_sub : f '' I ⊆ H := by
    intro y hy
    have hy' : y ∈ H ∩ (X : Set E) := hHX.symm ▸ hy
    exact hy'.1
  have hIc_sub : f '' Iᶜ ⊆ Hᶜ := by
    rintro y ⟨i, hiIc, rfl⟩ hiH
    have hiT : f i ∈ T := hHX ▸ ⟨hiH, (e i).property⟩
    rcases hiT with ⟨j, hjI, hEq⟩
    exact hiIc (hinj hEq ▸ hjI)
  have hzH : z ∈ H := convexHull_min hI_sub (hconv H hH).1 hzI
  have hzHc : z ∈ Hᶜ := convexHull_min hIc_sub (hconv H hH).2 hzIc
  exact hzHc hzH

end LinearAndRadonBounds

section BooleanOperations

variable {α : Type*}

/-- The $k$-fold union class $\{\bigcup_{i=1}^k F_i \mid F_1, \dots, F_k \in \mathcal{F}\}$. -/
def kFoldUnion (ℱ : Set (Set α)) (k : ℕ) : Set (Set α) :=
  {S | ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋃ i, f i}

/-- Definitional unfolding of `kFoldUnion`. -/
lemma kFoldUnion_def (ℱ : Set (Set α)) (k : ℕ) :
    kFoldUnion ℱ k = {S | ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋃ i, f i} := by rfl

/-- Membership characterization for `kFoldUnion`. -/
@[simp, grind =] lemma mem_kFoldUnion_iff {ℱ : Set (Set α)} {k : ℕ} {S : Set α} :
    S ∈ kFoldUnion ℱ k ↔ ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋃ i, f i := by exact Iff.rfl

/-- The $k$-fold intersection class $\{\bigcap_{i=1}^k F_i \mid F_1, \dots, F_k \in \mathcal{F}\}$.
-/
def kFoldInter (ℱ : Set (Set α)) (k : ℕ) : Set (Set α) :=
  {S | ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋂ i, f i}

/-- Definitional unfolding of `kFoldInter`. -/
lemma kFoldInter_def (ℱ : Set (Set α)) (k : ℕ) :
    kFoldInter ℱ k = {S | ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋂ i, f i} := by rfl

/-- Membership characterization for `kFoldInter`. -/
@[simp, grind =] lemma mem_kFoldInter_iff {ℱ : Set (Set α)} {k : ℕ} {S : Set α} :
    S ∈ kFoldInter ℱ k ↔ ∃ f : Fin k → Set α, (∀ i, f i ∈ ℱ) ∧ S = ⋂ i, f i := by exact Iff.rfl

/-- De Morgan duality between $k$-fold intersections and $k$-fold unions of complements. -/
theorem kFoldInter_eq_compl_kFoldUnion_compl (ℱ : Set (Set α)) (k : ℕ) :
    kFoldInter ℱ k = compl '' kFoldUnion (compl '' ℱ) k := by
  ext S
  simp only [mem_kFoldInter_iff, Set.mem_image, mem_kFoldUnion_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⋃ i, (f i)ᶜ, ⟨fun i ↦ (f i)ᶜ, fun i ↦ ⟨f i, hf i, rfl⟩, rfl⟩, ?_⟩
    simp [Set.compl_iUnion]
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    choose f hf hfg using hg
    refine ⟨f, hf, ?_⟩
    rw [Set.compl_iUnion]
    congr 1
    ext i
    rw [← hfg i, compl_compl]

/-- Trace cardinality bound for $k$-fold unions:
$|(\mathcal{F}^{\cup k})|_X| \le (|\mathcal{F}|_X|)^k$. -/
theorem card_finsetTrace_kFoldUnion_le (ℱ : Set (Set α)) (k : ℕ) (X : Finset α) :
    (finsetTrace (kFoldUnion ℱ k) X).card ≤ (finsetTrace ℱ X).card ^ k := by
  classical
  let φ : (Fin k → Finset α) → Finset α := fun g ↦ Finset.univ.biUnion g
  have hsub : finsetTrace (kFoldUnion ℱ k) X ⊆
      (Fintype.piFinset fun _ : Fin k ↦ finsetTrace ℱ X).image φ := by
    intro T hT
    rcases (mem_finsetTrace_iff.mp hT).2 with ⟨S, hS, hEq⟩
    rcases mem_kFoldUnion_iff.mp hS with ⟨f, hf, rfl⟩
    let g : Fin k → Finset α := fun i ↦ X.filter (· ∈ f i)
    refine Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · refine mem_finsetTrace_iff.mpr ⟨Finset.filter_subset _ _, f i, hf i, ?_⟩
      ext a
      simp [g, and_comm]
    · ext a
      have h1 := Set.ext_iff.mp hEq a
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe] at h1
      simp only [φ, Finset.mem_biUnion, Finset.mem_univ, true_and, g, Finset.mem_filter]
      rw [← h1]
      tauto
  calc
    (finsetTrace (kFoldUnion ℱ k) X).card
      ≤ ((Fintype.piFinset fun _ : Fin k ↦ finsetTrace ℱ X).image φ).card :=
        Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : Fin k ↦ finsetTrace ℱ X).card := Finset.card_image_le
    _ = (finsetTrace ℱ X).card ^ k := by simp [Fintype.card_piFinset]

private lemma two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at hlog
  simpa using hlog

private lemma vcDim_kFoldUnion_le_aux {ℱ : Set (Set α)} {d k : ℕ}
    (hvc : vcDim ℱ ≤ (d : ℕ∞)) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    vcDim (kFoldUnion ℱ k) ≤
      (Nat.floor (2 * (k : ℝ) * (d : ℝ) * Real.logb 2 (3 * (k : ℝ))) : ℕ∞) := by
  refine vcDim_le_iff.mpr fun X hshat ↦ ?_
  set B : ℝ := 2 * (k : ℝ) * (d : ℝ) * Real.logb 2 (3 * (k : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3k_gt_one : 1 < Real.logb 2 (3 * (k : ℝ)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hX_le_B : (X.card : ℝ) ≤ B := by
    by_contra hgt
    push Not at hgt
    have hd_lt_X : (d : ℝ) < (X.card : ℝ) := by
      have hk_log : 1 ≤ 2 * (k : ℝ) * Real.logb 2 (3 * (k : ℝ)) := by nlinarith
      have hd_le_B : (d : ℝ) ≤ B := by
        dsimp [B]
        nlinarith
      linarith
    have hd_le_X : d ≤ X.card := by exact_mod_cast hd_lt_X.le
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_trans hd_pos hd_lt_X
    have hpow_nat : 2 ^ X.card ≤ (finsetTrace ℱ X).card ^ k := by
      rw [← shatters_finset_iff_card_finsetTrace_eq.mp hshat]
      exact card_finsetTrace_kFoldUnion_le ℱ k X
    have hpow_real : (2 : ℝ) ^ X.card ≤
        (Real.exp 1 * (X.card : ℝ) / (d : ℝ)) ^ (d * k) := by
      have h1 : ((2 ^ X.card : ℕ) : ℝ) ≤ ((finsetTrace ℱ X).card : ℝ) ^ k := by
        exact_mod_cast hpow_nat
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (sauer_shelah_rpow_le hvc hd hd_le_X) k
      rw [← pow_mul] at h2
      simpa using h1.trans h2
    have hlog_ineq := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) hd_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hX_pos.ne', Real.log_exp] at hlog_ineq
    have hdecomp : 1 + Real.log (X.card : ℝ) - Real.log (d : ℝ) =
        1 + Real.log (3 * (k : ℝ)) +
          Real.log ((X.card : ℝ) / (3 * (k : ℝ) * (d : ℝ))) := by
      rw [Real.log_div hX_pos.ne' (by positivity),
        Real.log_mul (by positivity) hd_pos.ne']
      ring
    have hlog_sub : Real.log ((X.card : ℝ) / (3 * (k : ℝ) * (d : ℝ))) ≤
        (X.card : ℝ) / (3 * (k : ℝ) * (d : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hkd_nonneg : 0 ≤ ((d * k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : (X.card : ℝ) * Real.log 2 ≤
        (k : ℝ) * (d : ℝ) * Real.log (3 * (k : ℝ)) + (X.card : ℝ) / 3 := by
      have hmul : ((d * k : ℕ) : ℝ) * (1 + Real.log (X.card : ℝ) - Real.log (d : ℝ)) ≤
          ((d * k : ℕ) : ℝ) *
            (Real.log (3 * (k : ℝ)) + (X.card : ℝ) / (3 * (k : ℝ) * (d : ℝ))) := by
        rw [hdecomp]
        exact mul_le_mul_of_nonneg_left (by linarith) hkd_nonneg
      have hsimp : ((d * k : ℕ) : ℝ) *
          (Real.log (3 * (k : ℝ)) + (X.card : ℝ) / (3 * (k : ℝ) * (d : ℝ))) =
          (k : ℝ) * (d : ℝ) * Real.log (3 * (k : ℝ)) + (X.card : ℝ) / 3 := by
        rw [Nat.cast_mul]
        field_simp [hd_pos.ne', hk_pos.ne']
      linarith
    have hthird : (1 : ℝ) / 3 < Real.log 2 / 2 := by
      linarith [two_lt_three_mul_log_two]
    have hcoef : (Real.log 2 / 2) * (X.card : ℝ) <
        (Real.log 2 - 1 / 3) * (X.card : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hX_pos
    have hfinal : (Real.log 2 / 2) * (X.card : ℝ) <
        (k : ℝ) * (d : ℝ) * Real.log (3 * (k : ℝ)) := by
      linarith
    have hlt_B : (X.card : ℝ) < B := by
      dsimp [B]
      rw [Real.logb]
      have hdiv := (lt_div_iff₀' (half_pos hlog2_pos)).mpr hfinal
      refine hdiv.trans_eq ?_
      field_simp [hlog2_pos.ne']
    linarith
  exact Nat.le_floor hX_le_B

/-- **VC Dimension Bound for $k$-Fold Boolean Unions and Intersections**
(Blumer–Ehrenfeucht–Haussler–Warmuth): if $\mathrm{vc}(\mathcal{F}) \le d$ with $d \ge 1$ and
$k \ge 1$, then both the $k$-fold union class and the $k$-fold intersection class satisfy
$\mathrm{vc} \le \lfloor 2 k d \log_2(3 k) \rfloor$. -/
theorem vcDim_union_inter_bound {ℱ : Set (Set α)} {d k : ℕ}
    (hvc : vcDim ℱ ≤ (d : ℕ∞)) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    vcDim (kFoldUnion ℱ k) ≤
        (Nat.floor (2 * (k : ℝ) * (d : ℝ) * Real.logb 2 (3 * (k : ℝ))) : ℕ∞) ∧
      vcDim (kFoldInter ℱ k) ≤
        (Nat.floor (2 * (k : ℝ) * (d : ℝ) * Real.logb 2 (3 * (k : ℝ))) : ℕ∞) := by
  refine ⟨vcDim_kFoldUnion_le_aux hvc hd hk, ?_⟩
  rw [kFoldInter_eq_compl_kFoldUnion_compl, vcDim_compl]
  exact vcDim_kFoldUnion_le_aux (by rwa [vcDim_compl]) hd hk

end BooleanOperations

section CanonicalWitnesses

/-- One-dimensional closed half-rays $\{(-\infty, a] : a \in \mathbb{R}\}$. -/
def leftHalfRays : Set (Set ℝ) :=
  {S | ∃ a : ℝ, S = Set.Iic a}

/-- Definitional unfolding of `leftHalfRays`. -/
lemma leftHalfRays_def : leftHalfRays = {S | ∃ a : ℝ, S = Set.Iic a} := by rfl

/-- Membership characterization for `leftHalfRays`. -/
@[simp, grind =] lemma mem_leftHalfRays_iff {S : Set ℝ} :
    S ∈ leftHalfRays ↔ ∃ a : ℝ, S = Set.Iic a := by exact Iff.rfl

/-- One-dimensional closed intervals $\{[a, b] : a, b \in \mathbb{R}\}$. -/
def closedIntervals : Set (Set ℝ) :=
  {S | ∃ a b : ℝ, S = Set.Icc a b}

/-- Definitional unfolding of `closedIntervals`. -/
lemma closedIntervals_def : closedIntervals = {S | ∃ a b : ℝ, S = Set.Icc a b} := by rfl

/-- Membership characterization for `closedIntervals`. -/
@[simp, grind =] lemma mem_closedIntervals_iff {S : Set ℝ} :
    S ∈ closedIntervals ↔ ∃ a b : ℝ, S = Set.Icc a b := by exact Iff.rfl

/-- **Exact VC Dimension of One-Dimensional Halfspaces (Half-Rays)**:
$\mathrm{vc}(\{(-\infty, a] : a \in \mathbb{R}\}) = 1$. -/
theorem vcDim_halfspaces_oneDim : vcDim leftHalfRays = 1 := by
  refine le_antisymm ?_ ?_
  · refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hX
    have hordered : ∃ p q : ℝ, p < q ∧ ({x, y} : Finset ℝ) = {p, q} := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, y, hlt, rfl⟩
      · exact ⟨y, x, hgt, Finset.pair_comm x y⟩
    obtain ⟨p, q, hpq, hset⟩ := hordered
    rw [hset] at hshat
    rcases hshat ({q} : Set ℝ) (by simp) with ⟨S, hS, hEq⟩
    rcases mem_leftHalfRays_iff.mp hS with ⟨a, rfl⟩
    have hq : q ∈ Set.Iic a ∩ (({p, q} : Finset ℝ) : Set ℝ) := by
      rw [hEq]
      exact Set.mem_singleton q
    have hp_in : p ∈ Set.Iic a ∩ (({p, q} : Finset ℝ) : Set ℝ) :=
      ⟨le_trans hpq.le hq.1, by simp⟩
    rw [hEq] at hp_in
    exact hpq.ne (Set.mem_singleton_iff.mp hp_in)
  · have hshat : Shatters leftHalfRays (({(0 : ℝ)} : Finset ℝ) : Set ℝ) := by
      intro T hT
      simp only [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hT
      rcases hT with rfl | rfl
      · refine ⟨Set.Iic (-1 : ℝ), ⟨-1, rfl⟩, ?_⟩
        ext t
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hle rfl
        linarith
      · refine ⟨Set.Iic (0 : ℝ), ⟨0, rfl⟩, ?_⟩
        ext t
        simp
    simpa using le_vcDim_of_shatters hshat

/-- **Exact VC Dimension of Closed Intervals on $\mathbb{R}$**:
$\mathrm{vc}(\{[a, b] : a, b \in \mathbb{R}\}) = 2$. -/
theorem vcDim_closedIntervals : vcDim closedIntervals = 2 := by
  refine le_antisymm ?_ ?_
  · refine vcDim_le_iff_forall_card_succ.mpr fun X hX hshat ↦ ?_
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hX
    have hordered : ∃ p q r : ℝ, p < q ∧ q < r ∧
        ({x, y, z} : Finset ℝ) = {p, q, r} := by
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact ⟨x, y, z, h1, h3, rfl⟩
      · exact ⟨x, z, y, h2, h3, by ext t; simp; tauto⟩
      · linarith
      · exact ⟨z, x, y, h2, h1, by ext t; simp; tauto⟩
      · exact ⟨y, x, z, h1, h2, by ext t; simp; tauto⟩
      · linarith
      · exact ⟨y, z, x, h3, h2, by ext t; simp; tauto⟩
      · exact ⟨z, y, x, h3, h1, by ext t; simp; tauto⟩
    obtain ⟨p, q, r, hpq, hqr, hset⟩ := hordered
    rw [hset] at hshat
    rcases hshat ({p, r} : Set ℝ) (by intro t ht; simp at ht ⊢; tauto) with ⟨S, hS, hEq⟩
    rcases mem_closedIntervals_iff.mp hS with ⟨a, b, rfl⟩
    have hp : p ∈ Set.Icc a b ∩ (({p, q, r} : Finset ℝ) : Set ℝ) := by
      rw [hEq]; exact Set.mem_insert p {r}
    have hr : r ∈ Set.Icc a b ∩ (({p, q, r} : Finset ℝ) : Set ℝ) := by
      rw [hEq]; exact Set.mem_insert_of_mem p (Set.mem_singleton r)
    have hq_mem : q ∈ Set.Icc a b ∩ (({p, q, r} : Finset ℝ) : Set ℝ) :=
      ⟨⟨le_trans hp.1.1 hpq.le, le_trans hqr.le hr.1.2⟩, by simp⟩
    rw [hEq] at hq_mem
    rcases hq_mem with rfl | rfl <;> linarith
  · let X : Finset ℝ := {0, 1}
    have hcard : X.card = 2 := Finset.card_pair (by norm_num)
    have hshat : Shatters closedIntervals (X : Set ℝ) := by
      intro T hT
      by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T
      · refine ⟨Set.Icc 0 1, ⟨0, 1, rfl⟩, ?_⟩
        ext t
        constructor
        · rintro ⟨_, htX⟩
          simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htX
          rcases htX with rfl | rfl <;> assumption
        · intro htT
          have htX := hT htT
          simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htX
          rcases htX with rfl | rfl <;> simp [X]
      · refine ⟨Set.Icc 0 0, ⟨0, 0, rfl⟩, ?_⟩
        ext t
        constructor
        · rintro ⟨ht0, _⟩
          have : t = 0 := le_antisymm ht0.2 ht0.1
          rwa [this]
        · intro htT
          have htX := hT htT
          simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htX
          rcases htX with rfl | rfl
          · simp [X]
          · exact (h1 htT).elim
      · refine ⟨Set.Icc 1 1, ⟨1, 1, rfl⟩, ?_⟩
        ext t
        constructor
        · rintro ⟨ht1, _⟩
          have : t = 1 := le_antisymm ht1.2 ht1.1
          rwa [this]
        · intro htT
          have htX := hT htT
          simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htX
          rcases htX with rfl | rfl
          · exact (h0 htT).elim
          · simp [X]
      · refine ⟨Set.Icc 2 1, ⟨2, 1, rfl⟩, ?_⟩
        ext t
        constructor
        · rintro ⟨⟨h2, h1'⟩, _⟩
          linarith
        · intro htT
          have htX := hT htT
          simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htX
          rcases htX with rfl | rfl <;> contradiction
    simpa [hcard] using le_vcDim_of_shatters hshat

/-- Non-vacuity and separation witness suite on $\mathbb{R}$ and $\mathbb{N}$:
half-rays have VC dimension $1$, closed intervals have VC dimension $2$, and the full powerset
$\mathcal{P}(\mathbb{N})$ has infinite VC dimension $\top$. -/
theorem exists_nontrivial_vcDim_witnesses :
    Nontrivial ℝ ∧
      vcDim leftHalfRays = 1 ∧
      vcDim closedIntervals = 2 ∧
      vcDim (Set.univ : Set (Set ℕ)) = ⊤ := by
  refine ⟨inferInstance, vcDim_halfspaces_oneDim, vcDim_closedIntervals, ?_⟩
  exact vcDim_eq_top_iff.mpr fun d ↦ ⟨Finset.range d, Finset.card_range d, shatters_univ _⟩

end CanonicalWitnesses

end Statistics.VapnikChervonenkis
