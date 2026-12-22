module

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import PaperLib.Combinatorics.SetFamily.Trace
import Mathlib.Probability.BorelCantelli

/-!
# Vapnik–Chervonenkis Set Classes, Polynomial Growth, and Uniform Tail Bounds

Combinatorial shattering theory and distribution-free empirical process bounds for indicator
classes $\mathcal{I}_{\mathcal{C}} = \{\mathbf{1}_C : C \in \mathcal{C}\}$ of set families
$\mathcal{C} \subseteq \mathcal{P}(\alpha)$: sample tuple traces, set shattering, bounded
Vapnik–Chervonenkis dimension, growth functions, the Sauer–Shelah–Perles polynomial growth bounds,
canonical half-ray and integer powerset shattering witnesses, and non-asymptotic Rademacher,
expectation, Gaussian-tail, and almost-sure Glivenko–Cantelli theorems.

## Main declarations

- `ProbabilityTheory.tupleTrace`, `ProbabilityTheory.ShattersSet`,
  `ProbabilityTheory.HasVCDimLe`, `ProbabilityTheory.growthFunction`,
  `ProbabilityTheory.indicatorClass`: sample tuple traces, set-family shattering, bounded
  Vapnik–Chervonenkis dimension, growth functions, and indicator function classes.
- `ProbabilityTheory.HasVCDimLe.card_tupleTrace_le_sum_choose`,
  `ProbabilityTheory.HasVCDimLe.growthFunction_le_sum_choose`,
  `ProbabilityTheory.sum_choose_le_add_one_pow`,
  `ProbabilityTheory.sum_choose_le_exp_mul_div_pow`,
  `ProbabilityTheory.closedLeftHalfRays`,
  `ProbabilityTheory.not_shattersSet_closedLeftHalfRays_pair`,
  `ProbabilityTheory.hasVCDimLe_closedLeftHalfRays_one`,
  `ProbabilityTheory.card_tupleTrace_closedLeftHalfRays_eq_of_strictMono`,
  `ProbabilityTheory.growthFunction_closedLeftHalfRays`,
  `ProbabilityTheory.growthFunction_univ_int`,
  `ProbabilityTheory.exists_nontrivial_shattersSet_separation`,
  `ProbabilityTheory.exists_nontrivial_hasVCDimLe_separation`: Sauer–Shelah–Perles binomial and
  polynomial growth bounds, closed half-rays on `ℝ`, and full powerset witnesses on `ℤ`.
- `ProbabilityTheory.absEmpiricalRademacherComplexity_indicatorClass_le_of_trace`,
  `ProbabilityTheory.HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le`,
  `ProbabilityTheory.HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le`,
  `ProbabilityTheory.HasVCDimLe.isGlivenkoCantelli_indicatorClass`: Vapnik–Chervonenkis empirical
  Rademacher, expected uniform discrepancy, non-asymptotic Gaussian tail, and almost-sure
  Glivenko–Cantelli bounds.

## References

* Alirio Gómez Gómez, Pedro L. Kaufmann, *On the Vapnik-Chervonenkis dimension of products of
  intervals in $\mathbb{R}^d$*, arXiv:2104.07136 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Tuple Traces, Set Shattering, Growth Functions, and Indicator Classes -/

section TupleTrace
variable {α κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Sample tuple trace $\mathcal{C}|_x := \{\{i \in \kappa \mid x_i \in C\} : C \in \mathcal{C}\}$
of a set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ on $x : \kappa \to \alpha$. -/
def tupleTrace (𝒞 : Set (Set α)) (x : κ → α) : Finset (Finset κ) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun s : Finset κ ↦ ∃ C ∈ 𝒞, ∀ i : κ, i ∈ s ↔ x i ∈ C

/-- Definitional expansion of `tupleTrace`. -/
lemma tupleTrace_def (𝒞 : Set (Set α)) (x : κ → α) :
    let _ := Classical.propDecidable
    tupleTrace 𝒞 x = Finset.univ.filter fun s : Finset κ ↦ ∃ C ∈ 𝒞, ∀ i : κ, i ∈ s ↔ x i ∈ C :=
  rfl

/-- Membership characterization for `tupleTrace`. -/
@[simp, grind =] theorem mem_tupleTrace_iff {𝒞 : Set (Set α)} {x : κ → α} {s : Finset κ} :
    s ∈ tupleTrace 𝒞 x ↔ ∃ C ∈ 𝒞, ∀ i : κ, i ∈ s ↔ x i ∈ C := by
  let _ := Classical.propDecidable
  rw [tupleTrace_def]
  simp

/-- Every set $C \in \mathcal{C}$ induces its coordinate preimage in `tupleTrace 𝒞 x`. -/
theorem filter_mem_tupleTrace {𝒞 : Set (Set α)} {C : Set α} (hC : C ∈ 𝒞) (x : κ → α) :
    (let _ := Classical.propDecidable; Finset.univ.filter fun i : κ ↦ x i ∈ C) ∈ tupleTrace 𝒞 x :=
  mem_tupleTrace_iff.mpr ⟨C, hC, fun i ↦ by let _ := Classical.propDecidable; simp⟩

/-- The tuple trace of the empty set family is empty. -/
@[simp, grind =] theorem tupleTrace_empty (x : κ → α) :
    tupleTrace (∅ : Set (Set α)) x = ∅ := by
  ext s; simp

/-- On a singleton set family $\{C\}$, `tupleTrace` has cardinality $1$. -/
theorem card_tupleTrace_singleton (C : Set α) (x : κ → α) :
    (tupleTrace {C} x).card = 1 := by
  classical
  have heq : tupleTrace {C} x = {Finset.univ.filter fun i : κ ↦ x i ∈ C} := by
    ext s; simp [Finset.ext_iff]
  rw [heq, Finset.card_singleton]

/-- `tupleTrace` of a singleton family equals the single coordinate preimage. -/
theorem tupleTrace_singleton (C : Set α) (x : κ → α) :
    let _ := Classical.propDecidable
    tupleTrace {C} x = {Finset.univ.filter fun i : κ ↦ x i ∈ C} := by
  intro _
  ext s; simp [Finset.ext_iff]

/-- Covariant monotonicity of `tupleTrace` in the set family $\mathcal{C}$. -/
theorem tupleTrace_mono {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) (x : κ → α) :
    tupleTrace 𝒞 x ⊆ tupleTrace 𝒟 x := fun _ hs ↦
  let ⟨C, hC, hEq⟩ := mem_tupleTrace_iff.mp hs
  mem_tupleTrace_iff.mpr ⟨C, hsub hC, hEq⟩

/-- `tupleTrace 𝒞 x` is nonempty if and only if $\mathcal{C}$ is nonempty. -/
@[simp] theorem tupleTrace_nonempty_iff {𝒞 : Set (Set α)} {x : κ → α} :
    (tupleTrace 𝒞 x).Nonempty ↔ 𝒞.Nonempty :=
  ⟨fun ⟨_, hs⟩ ↦ let ⟨_, hC, _⟩ := mem_tupleTrace_iff.mp hs; ⟨_, hC⟩,
   fun ⟨_, hC⟩ ↦ ⟨_, filter_mem_tupleTrace hC x⟩⟩

/-- Every nonempty set family produces at least one trace pattern on any sample $x$. -/
theorem card_tupleTrace_pos {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) (x : κ → α) :
    0 < (tupleTrace 𝒞 x).card :=
  (tupleTrace_nonempty_iff.mpr h𝒞).card_pos

/-- Exponential ceiling $|\mathcal{C}|_x| \le 2^{|\kappa|}$ for every set family $\mathcal{C}$. -/
theorem card_tupleTrace_le_two_pow (𝒞 : Set (Set α)) (x : κ → α) :
    (tupleTrace 𝒞 x).card ≤ 2 ^ Fintype.card κ :=
  (Finset.card_le_univ (tupleTrace 𝒞 x)).trans_eq (by simp)

/-- Reindexing invariance of `(tupleTrace 𝒞 x).card` along an equivalence
$e : \kappa' \simeq \kappa$. -/
@[simp, grind =] theorem card_tupleTrace_comp_equiv (𝒞 : Set (Set α)) (e : κ' ≃ κ) (x : κ → α) :
    (tupleTrace 𝒞 (x ∘ e)).card = (tupleTrace 𝒞 x).card := by
  refine Finset.card_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_
  · intro s hs
    obtain ⟨C, hC, hEq⟩ := mem_tupleTrace_iff.mp hs
    refine mem_tupleTrace_iff.mpr ⟨C, hC, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [hEq j]
  · intro s₁ _ s₂ _ hmap
    ext j; simpa using Finset.ext_iff.mp hmap (e j)
  · intro t ht
    obtain ⟨C, hC, hEq⟩ := mem_tupleTrace_iff.mp ht
    refine ⟨t.map e.symm.toEmbedding, mem_tupleTrace_iff.mpr ⟨C, hC, fun j ↦ ?_⟩, ?_⟩
    · simp [← hEq (e j)]
    · ext i; obtain ⟨j, rfl⟩ := e.surjective i; simp
end TupleTrace

section ShatteringAndGrowth
variable {α : Type*}

/-- Set-family shattering: $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ shatters $S \subseteq \alpha$
if every subset $T \subseteq S$ is realized as $S \cap C$ for some $C \in \mathcal{C}$. -/
def ShattersSet (𝒞 : Set (Set α)) (S : Set α) : Prop :=
  ∀ ⦃T : Set α⦄, T ⊆ S → ∃ C ∈ 𝒞, S ∩ C = T

/-- Definitional expansion of `ShattersSet`. -/
lemma shattersSet_def (𝒞 : Set (Set α)) (S : Set α) :
    ShattersSet 𝒞 S = (∀ ⦃T : Set α⦄, T ⊆ S → ∃ C ∈ 𝒞, S ∩ C = T) := rfl

/-- Explicit subset-realization characterization of `ShattersSet`. -/
@[simp, grind =] theorem shattersSet_iff {𝒞 : Set (Set α)} {S : Set α} :
    ShattersSet 𝒞 S ↔ ∀ ⦃T : Set α⦄, T ⊆ S → ∃ C ∈ 𝒞, S ∩ C = T := Iff.rfl

/-- Powerset characterization $\{S \cap C : C \in \mathcal{C}\} = \mathcal{P}(S)$ of
`ShattersSet`. -/
theorem shattersSet_iff_image_inter_eq_powerset {𝒞 : Set (Set α)} {S : Set α} :
    ShattersSet 𝒞 S ↔ (fun C : Set α ↦ S ∩ C) '' 𝒞 = 𝒫 S := by
  refine ⟨fun h ↦ Subset.antisymm ?_ fun T hT ↦ h hT, fun h T hT ↦ ?_⟩
  · rintro _ ⟨C, _, rfl⟩; exact inter_subset_left
  · have hmem : T ∈ (fun C : Set α ↦ S ∩ C) '' 𝒞 := h.symm ▸ hT
    exact hmem

/-- Enlarging the set family $\mathcal{C} \subseteq \mathcal{D}$ preserves `ShattersSet`. -/
theorem ShattersSet.mono_left {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) {S : Set α}
    (h : ShattersSet 𝒞 S) : ShattersSet 𝒟 S :=
  fun _ hT ↦ let ⟨C, hC, hEq⟩ := h hT; ⟨C, hsub hC, hEq⟩

/-- Passing to a subset $S' \subseteq S$ preserves `ShattersSet`. -/
theorem ShattersSet.mono_right {𝒞 : Set (Set α)} {S' S : Set α} (hsub : S' ⊆ S)
    (h : ShattersSet 𝒞 S) : ShattersSet 𝒞 S' := fun U hU ↦ by
  obtain ⟨C, hC, hEq⟩ := h (hU.trans hsub)
  refine ⟨C, hC, ?_⟩
  rw [show S' ∩ C = S' ∩ (S ∩ C) by rw [← inter_assoc, inter_eq_self_of_subset_left hsub], hEq,
    inter_eq_self_of_subset_right hU]

/-- A set family shatters $\emptyset$ if and only if it is nonempty. -/
theorem shattersSet_empty_iff {𝒞 : Set (Set α)} :
    ShattersSet 𝒞 (∅ : Set α) ↔ 𝒞.Nonempty :=
  ⟨fun h ↦ let ⟨C, hC, _⟩ := h Subset.rfl; ⟨C, hC⟩,
   fun ⟨C, hC⟩ _ hT ↦ ⟨C, hC, by rw [empty_inter, subset_empty_iff.mp hT]⟩⟩

/-- Bounded Vapnik–Chervonenkis dimension: $\mathcal{C} \subseteq \mathcal{P}(\alpha)$ has VC
dimension at most $d \in \mathbb{N}$ if it shatters no finite subset $S \subseteq \alpha$ of
cardinality $|S| = d + 1$. -/
def HasVCDimLe (𝒞 : Set (Set α)) (d : ℕ) : Prop :=
  ∀ S : Finset α, S.card = d + 1 → ¬ ShattersSet 𝒞 (S : Set α)

/-- Definitional expansion of `HasVCDimLe`. -/
lemma hasVCDimLe_def (𝒞 : Set (Set α)) (d : ℕ) :
    HasVCDimLe 𝒞 d = (∀ S : Finset α, S.card = d + 1 → ¬ ShattersSet 𝒞 (S : Set α)) := rfl

/-- Explicit characterization of `HasVCDimLe`. -/
@[simp, grind =] theorem hasVCDimLe_iff {𝒞 : Set (Set α)} {d : ℕ} :
    HasVCDimLe 𝒞 d ↔ ∀ S : Finset α, S.card = d + 1 → ¬ ShattersSet 𝒞 (S : Set α) := Iff.rfl

/-- `HasVCDimLe 𝒞 d` holds iff $\mathcal{C}$ shatters no finite subset of size $> d$. -/
theorem hasVCDimLe_iff_forall_card_gt {𝒞 : Set (Set α)} {d : ℕ} :
    HasVCDimLe 𝒞 d ↔ ∀ S : Finset α, d < S.card → ¬ ShattersSet 𝒞 (S : Set α) := by
  refine ⟨fun h S hgt hshat ↦ ?_, fun h S hcard ↦ h S (by omega)⟩
  obtain ⟨S', hS'S, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h S' hcard (hshat.mono_right (Finset.coe_subset.mpr hS'S))

/-- Restricting to a subfamily $\mathcal{C} \subseteq \mathcal{D}$ preserves `HasVCDimLe`. -/
theorem HasVCDimLe.mono_left {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) {d : ℕ} (h : HasVCDimLe 𝒟 d) :
    HasVCDimLe 𝒞 d :=
  fun S hS hshat ↦ h S hS (hshat.mono_left hsub)

/-- Increasing the dimension bound $d_1 \le d_2$ preserves `HasVCDimLe`. -/
theorem HasVCDimLe.mono_dim {𝒞 : Set (Set α)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : HasVCDimLe 𝒞 d₁) :
    HasVCDimLe 𝒞 d₂ :=
  hasVCDimLe_iff_forall_card_gt.mpr fun S hgt ↦
    hasVCDimLe_iff_forall_card_gt.mp h S (lt_of_le_of_lt hd hgt)

/-- The empty set family has VC dimension at most $d$ for every $d \in \mathbb{N}$. -/
theorem hasVCDimLe_empty (d : ℕ) : HasVCDimLe (∅ : Set (Set α)) d :=
  fun _ _ h ↦ by obtain ⟨_, hC, _⟩ := h (empty_subset _); exact notMem_empty _ hC

/-- Every singleton set family $\{C\}$ has VC dimension at most $0$ (hence at most any $d$). -/
theorem hasVCDimLe_singleton (C : Set α) (d : ℕ) : HasVCDimLe ({C} : Set (Set α)) d := by
  refine HasVCDimLe.mono_dim (Nat.zero_le d) fun S hS hshat ↦ ?_
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  rw [Finset.coe_singleton] at hshat
  obtain ⟨C₁, hC₁, h0⟩ := hshat (empty_subset ({a} : Set α))
  obtain ⟨C₂, hC₂, h1⟩ := hshat (Subset.rfl : ({a} : Set α) ⊆ {a})
  rw [mem_singleton_iff.mp hC₁] at h0
  rw [mem_singleton_iff.mp hC₂, h0] at h1
  exact (singleton_nonempty a).ne_empty h1.symm

/-- Growth function $\Pi_{\mathcal{C}}(n) := \sup_{x : [n] \to \alpha} |\mathcal{C}|_x|$ of
$\mathcal{C} \subseteq \mathcal{P}(\alpha)$ at sample size $n \in \mathbb{N}$ ($0$ when $\alpha$
is empty and $n \ge 1$). -/
def growthFunction (𝒞 : Set (Set α)) (n : ℕ) : ℕ :=
  sSup ((fun x : Fin n → α ↦ (tupleTrace 𝒞 x).card) '' Set.univ)

/-- Definitional expansion of `growthFunction`. -/
lemma growthFunction_def (𝒞 : Set (Set α)) (n : ℕ) :
    growthFunction 𝒞 n = sSup ((fun x : Fin n → α ↦ (tupleTrace 𝒞 x).card) '' Set.univ) := rfl

private lemma bddAbove_card_tupleTrace (𝒞 : Set (Set α)) (n : ℕ) :
    BddAbove ((fun x : Fin n → α ↦ (tupleTrace 𝒞 x).card) '' Set.univ) :=
  ⟨2 ^ n, fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ (card_tupleTrace_le_two_pow 𝒞 x).trans_eq (by simp)⟩

/-- Every $n$-tuple $x : \mathrm{Fin}\,n \to \alpha$ has trace cardinality at most
`growthFunction 𝒞 n`. -/
theorem card_tupleTrace_le_growthFunction (𝒞 : Set (Set α)) {n : ℕ} (x : Fin n → α) :
    (tupleTrace 𝒞 x).card ≤ growthFunction 𝒞 n :=
  le_csSup (bddAbove_card_tupleTrace 𝒞 n) ⟨x, mem_univ x, rfl⟩

/-- Least-upper-bound characterization of `growthFunction 𝒞 n ≤ m`. -/
theorem growthFunction_le_iff {𝒞 : Set (Set α)} {n m : ℕ} :
    growthFunction 𝒞 n ≤ m ↔ ∀ x : Fin n → α, (tupleTrace 𝒞 x).card ≤ m := by
  refine ⟨fun h x ↦ (card_tupleTrace_le_growthFunction 𝒞 x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin n → α) with hemp | hne
  · rw [growthFunction_def, show ((fun x : Fin n → α ↦ (tupleTrace 𝒞 x).card) '' Set.univ) = ∅
      from eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _, _⟩ ↦ hemp.false x]
    simp
  · exact csSup_le (univ_nonempty.image _) fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ h x

/-- The growth function of the empty set family vanishes at every sample size $n$. -/
@[simp, grind =] theorem growthFunction_empty (n : ℕ) :
    growthFunction (∅ : Set (Set α)) n = 0 :=
  Nat.eq_zero_of_le_zero (growthFunction_le_iff.mpr fun _ ↦ by simp)

/-- At sample size $n = 0$, every nonempty set family has growth function $1$. -/
theorem growthFunction_zero_of_nonempty {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) :
    growthFunction 𝒞 0 = 1 :=
  le_antisymm (growthFunction_le_iff.mpr fun x ↦ card_tupleTrace_le_two_pow 𝒞 x)
    (card_tupleTrace_pos h𝒞 Fin.elim0 |>.trans_le (card_tupleTrace_le_growthFunction 𝒞 Fin.elim0))

/-- Exponential ceiling $\Pi_{\mathcal{C}}(n) \le 2^n$ for every set family $\mathcal{C}$. -/
theorem growthFunction_le_two_pow (𝒞 : Set (Set α)) (n : ℕ) :
    growthFunction 𝒞 n ≤ 2 ^ n :=
  growthFunction_le_iff.mpr fun x ↦ (card_tupleTrace_le_two_pow 𝒞 x).trans_eq (by simp)

/-- Monotonicity of `growthFunction` under $\mathcal{C} \subseteq \mathcal{D}$. -/
theorem growthFunction_mono {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) (n : ℕ) :
    growthFunction 𝒞 n ≤ growthFunction 𝒟 n :=
  growthFunction_le_iff.mpr fun x ↦
    (Finset.card_le_card (tupleTrace_mono hsub x)).trans (card_tupleTrace_le_growthFunction 𝒟 x)

/-- Indicator function class $\mathcal{I}_{\mathcal{C}} := \{\mathbf{1}_C : C \in \mathcal{C}\}
\subseteq (\alpha \to \mathbb{R})$ associated with $\mathcal{C} \subseteq \mathcal{P}(\alpha)$. -/
def indicatorClass (𝒞 : Set (Set α)) : Set (α → ℝ) :=
  (fun C : Set α ↦ C.indicator (1 : α → ℝ)) '' 𝒞

/-- Definitional expansion of `indicatorClass`. -/
lemma indicatorClass_def (𝒞 : Set (Set α)) :
    indicatorClass 𝒞 = (fun C : Set α ↦ C.indicator (1 : α → ℝ)) '' 𝒞 := rfl

/-- Membership characterization for `indicatorClass`. -/
@[simp, grind =] theorem mem_indicatorClass_iff {𝒞 : Set (Set α)} {f : α → ℝ} :
    f ∈ indicatorClass 𝒞 ↔ ∃ C ∈ 𝒞, C.indicator (1 : α → ℝ) = f := Iff.rfl

/-- Every set $C \in \mathcal{C}$ contributes $\mathbf{1}_C$ to `indicatorClass 𝒞`. -/
theorem indicator_mem_indicatorClass {𝒞 : Set (Set α)} {C : Set α} (hC : C ∈ 𝒞) :
    C.indicator (1 : α → ℝ) ∈ indicatorClass 𝒞 := ⟨C, hC, rfl⟩

/-- `indicatorClass` of the empty set family is empty. -/
@[simp, grind =] theorem indicatorClass_empty :
    indicatorClass (∅ : Set (Set α)) = ∅ := by simp [indicatorClass_def]

/-- `indicatorClass` of a singleton family $\{C\}$ is $\{\mathbf{1}_C\}$. -/
@[simp, grind =] theorem indicatorClass_singleton (C : Set α) :
    indicatorClass ({C} : Set (Set α)) = {C.indicator (1 : α → ℝ)} := by simp [indicatorClass_def]

/-- `indicatorClass 𝒞` is nonempty if and only if $\mathcal{C}$ is nonempty. -/
@[simp] theorem indicatorClass_nonempty_iff {𝒞 : Set (Set α)} :
    (indicatorClass 𝒞).Nonempty ↔ 𝒞.Nonempty := image_nonempty

/-- Monotonicity of `indicatorClass` under $\mathcal{C} \subseteq \mathcal{D}$. -/
theorem indicatorClass_mono {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) :
    indicatorClass 𝒞 ⊆ indicatorClass 𝒟 := image_mono hsub

/-- Countability transfers from $\mathcal{C}$ to `indicatorClass 𝒞`. -/
theorem _root_.Set.Countable.indicatorClass {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) :
    (indicatorClass 𝒞).Countable := hcount.image _

/-- Every function in `indicatorClass 𝒞` is measurable when all sets in $\mathcal{C}$ are
measurable. -/
theorem measurable_of_mem_indicatorClass [MeasurableSpace α] {𝒞 : Set (Set α)}
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {f : α → ℝ} (hf : f ∈ indicatorClass 𝒞) : Measurable f := by
  obtain ⟨C, hC, rfl⟩ := mem_indicatorClass_iff.mp hf
  exact measurable_one.indicator (hmeas C hC)

/-- Every function in `indicatorClass 𝒞` takes values in $[0, 1]$. -/
theorem mem_Icc_of_mem_indicatorClass {𝒞 : Set (Set α)} {f : α → ℝ} (hf : f ∈ indicatorClass 𝒞)
    (a : α) : 0 ≤ f a ∧ f a ≤ 1 := by
  obtain ⟨C, _, rfl⟩ := mem_indicatorClass_iff.mp hf
  by_cases ha : a ∈ C <;> simp [ha]

/-- Uniform envelope $|f(a)| \le 1$ for $f \in \mathcal{I}_{\mathcal{C}}$. -/
theorem abs_le_one_of_mem_indicatorClass {𝒞 : Set (Set α)} {f : α → ℝ} (hf : f ∈ indicatorClass 𝒞)
    (a : α) : |f a| ≤ 1 := by
  obtain ⟨h0, h1⟩ := mem_Icc_of_mem_indicatorClass hf a
  exact (abs_of_nonneg h0).trans_le h1

/-- Pairwise oscillation $|f(a) - f(b)| \le 1$ for $f \in \mathcal{I}_{\mathcal{C}}$. -/
theorem abs_sub_le_one_of_mem_indicatorClass {𝒞 : Set (Set α)} {f : α → ℝ}
    (hf : f ∈ indicatorClass 𝒞) (a b : α) : |f a - f b| ≤ 1 := by
  obtain ⟨ha0, ha1⟩ := mem_Icc_of_mem_indicatorClass hf a
  obtain ⟨hb0, hb1⟩ := mem_Icc_of_mem_indicatorClass hf b
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end ShatteringAndGrowth

/-! ### 2. Sauer–Shelah–Perles Polynomial Growth Bound and Canonical Shattering Witnesses -/

section SauerShelahGrowth
variable {α κ : Type*} [Fintype κ]

private lemma shatters_tupleTrace_imp [DecidableEq κ] [DecidableEq α] {𝒞 : Set (Set α)}
    {x : κ → α} {I : Finset κ} (hshat : (tupleTrace 𝒞 x).Shatters I) :
    Set.InjOn x (I : Set κ) ∧ ShattersSet 𝒞 ((I.image x : Finset α) : Set α) := by
  have hinj : Set.InjOn x (I : Set κ) := fun i hi j hj hxeq ↦ by
    by_contra hij
    obtain ⟨A, hA, hIA⟩ := hshat (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    obtain ⟨C, _, hC⟩ := mem_tupleTrace_iff.mp hA
    have hiA : i ∈ A := (Finset.mem_inter.mp (hIA.symm ▸ Finset.mem_singleton_self i)).2
    have hjI : j ∈ I ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_coe.mp hj, (hC j).mpr (hxeq ▸ (hC i).mp hiA)⟩
    rw [hIA, Finset.mem_singleton] at hjI
    exact hij hjI.symm
  refine ⟨hinj, fun T hT ↦ ?_⟩
  let S : Finset α := I.image x
  let J : Finset κ := let _ := Classical.propDecidable; I.filter fun k ↦ x k ∈ T
  obtain ⟨A, hA, hIA⟩ := hshat (by
    let _ := Classical.propDecidable; exact Finset.filter_subset (fun k ↦ x k ∈ T) I : J ⊆ I)
  obtain ⟨C, hC, hCiff⟩ := mem_tupleTrace_iff.mp hA
  refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyS, hyC⟩
    have hyI : y ∈ S := Finset.mem_coe.mp hyS
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hyI
    have hkIA : k ∈ I ∩ A := Finset.mem_inter.mpr ⟨hkI, (hCiff k).mpr hyC⟩
    rw [hIA] at hkIA
    let _ := Classical.propDecidable
    exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mp hkIA |>.2
  · intro y hyT
    have hyS : y ∈ S := Finset.mem_coe.mp (hT hyT)
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hyS
    have hkJ : k ∈ J := by
      let _ := Classical.propDecidable
      exact (@Finset.mem_filter _ (fun k ↦ x k ∈ T) _ I k).mpr ⟨hkI, hyT⟩
    rw [← hIA] at hkJ
    exact ⟨hT hyT, (hCiff k).mp (Finset.mem_inter.mp hkJ).2⟩

private lemma vcDim_tupleTrace_le [DecidableEq κ] {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (x : κ → α) : (tupleTrace 𝒞 x).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun I hI ↦ ?_
  by_contra! hgt
  obtain ⟨hinj, hshat⟩ := shatters_tupleTrace_imp (Finset.mem_shatterer.mp hI)
  have hcard : (I.image x).card = I.card := Finset.card_image_of_injOn hinj
  exact hasVCDimLe_iff_forall_card_gt.mp hvc (I.image x) (hcard.symm ▸ hgt) hshat

/-- **Sauer–Shelah–Perles exact binomial trace bound** over any finite index type $\kappa$: if
`HasVCDimLe 𝒞 d`, then $|\mathcal{C}|_x| \le \sum_{k=0}^d \binom{|\kappa|}{k}$. -/
theorem HasVCDimLe.card_tupleTrace_le_sum_choose {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (x : κ → α) :
    (tupleTrace 𝒞 x).card ≤ ∑ k ∈ Finset.range (d + 1), (Fintype.card κ).choose k := by
  classical
  have h1 := Finset.card_trace_le_sum_of_vcDim_le (vcDim_tupleTrace_le hvc x)
    (Finset.univ : Finset κ)
  simpa only [Finset.trace_univ, Finset.card_univ, Nat.range_succ_eq_Iic] using h1

/-- `Fin n` specialization of `HasVCDimLe.card_tupleTrace_le_sum_choose`:
$|\mathcal{C}|_x| \le \sum_{k=0}^d \binom{n}{k}$ for every $x : \mathrm{Fin}\,n \to \alpha$. -/
theorem HasVCDimLe.card_tupleTrace_fin_le_sum_choose {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (n : ℕ) (x : Fin n → α) :
    (tupleTrace 𝒞 x).card ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  simpa using hvc.card_tupleTrace_le_sum_choose x

/-- **Sauer–Shelah–Perles growth function bound**: if `HasVCDimLe 𝒞 d`, then
$\Pi_{\mathcal{C}}(n) \le \sum_{k=0}^d \binom{n}{k}$ for every $n \in \mathbb{N}$. -/
theorem HasVCDimLe.growthFunction_le_sum_choose {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (n : ℕ) :
    growthFunction 𝒞 n ≤ ∑ k ∈ Finset.range (d + 1), n.choose k :=
  growthFunction_le_iff.mpr (hvc.card_tupleTrace_fin_le_sum_choose n)

/-- Polynomial binomial-sum bound $\sum_{k=0}^d \binom{n}{k} \le (n + 1)^d$ for all
$n, d \in \mathbb{N}$. -/
theorem sum_choose_le_add_one_pow (n d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), n.choose k) ≤ (n + 1) ^ d := by
  have hterm : ∀ k ∈ Finset.range (d + 1), n.choose k ≤ n ^ k * d.choose k := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp
    · have h1 : n.choose k ≤ n ^ k := Nat.choose_le_pow n k
      have h2 : 1 ≤ d.choose k := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact h1.trans (by simpa using Nat.mul_le_mul_left (n ^ k) h2)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [add_pow]
  simp

/-- Exponential-ratio binomial-sum bound $\sum_{k=0}^d \binom{n}{k} \le (e n / d)^d$ for integers
$1 \le d \le n$. -/
theorem sum_choose_le_exp_mul_div_pow {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) ≤ (Real.exp 1 * n / d) ^ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hd.trans hdn)
  let r : ℝ := (d : ℝ) / (n : ℝ)
  have hr_pos : 0 < r := div_pos hd_pos hn_pos
  have hr_le_one : r ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have hstep1 : r ^ d * ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_comm (r ^ d)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr_pos.le hr_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (Nat.cast_nonneg _)
  have hstep2 : ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * r ^ k ≤ (1 + r) ^ n := by
    have hsub : ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * r ^ k ≤
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hdn 1))
        fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le k)
    refine hsub.trans_eq ?_
    rw [add_comm 1 r, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep3 : (1 + r) ^ n ≤ Real.exp d := by
    calc (1 + r) ^ n = (r + 1) ^ n := by ring_nf
      _ ≤ (Real.exp r) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) n
      _ = Real.exp (n * r) := (exp_natCast_mul n r).symm
      _ = Real.exp d := by congr 1; dsimp [r]; field_simp [hn_pos.ne']
  have hcomb := (le_div_iff₀' (pow_pos hr_pos d)).mpr (hstep1.trans (hstep2.trans hstep3))
  refine hcomb.trans_eq ?_
  rw [show Real.exp (d : ℝ) = (Real.exp 1) ^ d by rw [← exp_natCast_mul, mul_one], ← div_pow]
  congr 1; dsimp [r]; field_simp [hd_pos.ne', hn_pos.ne']

/-- Polynomial trace bound $|\mathcal{C}|_x| \le (|\kappa| + 1)^d$ under `HasVCDimLe 𝒞 d`. -/
theorem HasVCDimLe.card_tupleTrace_le_add_one_pow {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (x : κ → α) :
    (tupleTrace 𝒞 x).card ≤ (Fintype.card κ + 1) ^ d :=
  (hvc.card_tupleTrace_le_sum_choose x).trans (sum_choose_le_add_one_pow (Fintype.card κ) d)

/-- Polynomial growth bound $\Pi_{\mathcal{C}}(n) \le (n + 1)^d$ under `HasVCDimLe 𝒞 d`. -/
theorem HasVCDimLe.growthFunction_le_add_one_pow {𝒞 : Set (Set α)} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (n : ℕ) :
    growthFunction 𝒞 n ≤ (n + 1) ^ d :=
  (hvc.growthFunction_le_sum_choose n).trans (sum_choose_le_add_one_pow n d)

/-- Exponential-ratio growth bound $\Pi_{\mathcal{C}}(n) \le (e n / d)^d$ for $1 \le d \le n$
under `HasVCDimLe 𝒞 d`. -/
theorem HasVCDimLe.growthFunction_le_exp_mul_div_pow {𝒞 : Set (Set α)} {d n : ℕ}
    (hvc : HasVCDimLe 𝒞 d) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (growthFunction 𝒞 n : ℝ) ≤ (Real.exp 1 * n / d) ^ d := by
  have h1 : (growthFunction 𝒞 n : ℝ) ≤ ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) := by
    exact_mod_cast hvc.growthFunction_le_sum_choose n
  exact h1.trans (sum_choose_le_exp_mul_div_pow hd hdn)
end SauerShelahGrowth

section CanonicalWitnesses
/-- Closed left half-ray family $\mathcal{H} := \{(-\infty, t] : t \in \mathbb{R}\}$ on
$\mathbb{R}$. -/
def closedLeftHalfRays : Set (Set ℝ) := Set.range Set.Iic

/-- Definitional expansion of `closedLeftHalfRays`. -/
lemma closedLeftHalfRays_def : closedLeftHalfRays = Set.range Set.Iic := rfl

/-- Membership characterization for `closedLeftHalfRays`. -/
@[simp, grind =] theorem mem_closedLeftHalfRays_iff {C : Set ℝ} :
    C ∈ closedLeftHalfRays ↔ ∃ t : ℝ, Set.Iic t = C := Iff.rfl

/-- `closedLeftHalfRays` shatters every singleton $\{a\} \subseteq \mathbb{R}$. -/
theorem shattersSet_closedLeftHalfRays_singleton (a : ℝ) :
    ShattersSet closedLeftHalfRays {a} := by
  intro T hT
  rcases subset_singleton_iff_eq.mp hT with rfl | rfl
  · refine ⟨Set.Iic (a - 1), ⟨a - 1, rfl⟩, eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_⟩
    rw [mem_singleton_iff.mp hx1] at hx2
    linarith [mem_Iic.mp hx2]
  · exact ⟨Set.Iic a, ⟨a, rfl⟩, inter_eq_self_of_subset_left (singleton_subset_iff.mpr le_rfl)⟩

/-- `closedLeftHalfRays` does not have VC dimension at most $0$. -/
theorem not_hasVCDimLe_closedLeftHalfRays_zero : ¬ HasVCDimLe closedLeftHalfRays 0 :=
  fun h ↦ h {0} (Finset.card_singleton 0)
    (by simpa using shattersSet_closedLeftHalfRays_singleton 0)

/-- `closedLeftHalfRays` does not shatter any two-point subset $\{a, b\} \subseteq \mathbb{R}$ with
$a < b$. -/
theorem not_shattersSet_closedLeftHalfRays_pair {a b : ℝ} (hlt : a < b) :
    ¬ ShattersSet closedLeftHalfRays ({a, b} : Set ℝ) := by
  intro hshat
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hshat (show ({b} : Set ℝ) ⊆ {a, b} by simp)
  have hb_in : b ∈ ({a, b} : Set ℝ) ∩ Set.Iic t := ht.symm ▸ mem_singleton b
  have ha_in : a ∈ ({a, b} : Set ℝ) ∩ Set.Iic t := ⟨by simp, hlt.le.trans hb_in.2⟩
  rw [ht, mem_singleton_iff] at ha_in
  exact hlt.ne ha_in

/-- `closedLeftHalfRays` shatters no $2$-element subset of $\mathbb{R}$ (`HasVCDimLe _ 1`). -/
theorem hasVCDimLe_closedLeftHalfRays_one : HasVCDimLe closedLeftHalfRays 1 := by
  intro S hS hshat
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have hpair : ShattersSet closedLeftHalfRays ({a, b} : Set ℝ) := by simpa using hshat
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_shattersSet_closedLeftHalfRays_pair hlt hpair
  · rw [pair_comm] at hpair
    exact not_shattersSet_closedLeftHalfRays_pair hgt hpair

/-- For every $n \in \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$,
$|\mathcal{H}|_x| \le n + 1$. -/
theorem card_tupleTrace_closedLeftHalfRays_le (n : ℕ) (x : Fin n → ℝ) :
    (tupleTrace closedLeftHalfRays x).card ≤ n + 1 := by
  have h := hasVCDimLe_closedLeftHalfRays_one.card_tupleTrace_fin_le_sum_choose n x
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

/-- Whenever $x : \mathrm{Fin}\,n \to \mathbb{R}$ is strictly increasing ($x_0 < \dots < x_{n-1}$),
`tupleTrace closedLeftHalfRays x` has exact cardinality $n + 1$. -/
theorem card_tupleTrace_closedLeftHalfRays_eq_of_strictMono {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) :
    (tupleTrace closedLeftHalfRays x).card = n + 1 := by
  refine le_antisymm (card_tupleTrace_closedLeftHalfRays_le n x) ?_
  let seg : Fin (n + 1) → Finset (Fin n) := fun m ↦ Finset.univ.filter fun i : Fin n ↦ i.val < m.val
  have hmem : ∀ m : Fin (n + 1), seg m ∈ tupleTrace closedLeftHalfRays x := fun m ↦ by
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact mem_tupleTrace_iff.mpr ⟨Set.Iic 0, ⟨0, rfl⟩, fun i ↦ Fin.elim0 i⟩
      · refine mem_tupleTrace_iff.mpr ⟨Set.Iic (x ⟨0, hn_pos⟩ - 1), ⟨_, rfl⟩, fun i ↦ ?_⟩
        simp only [seg, hm0, Nat.not_lt_zero, Finset.filter_false, Finset.notMem_empty, mem_Iic,
          false_iff]
        have hle : x ⟨0, hn_pos⟩ ≤ x i := hx.monotone (Nat.zero_le i.val)
        linarith
    · have hpred_lt : m.val - 1 < n := by omega
      let k : Fin n := ⟨m.val - 1, hpred_lt⟩
      refine mem_tupleTrace_iff.mpr ⟨Set.Iic (x k), ⟨x k, rfl⟩, fun i ↦ ?_⟩
      simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, mem_Iic, hx.le_iff_le]
      change i.val < m.val ↔ i.val ≤ m.val - 1
      omega
  have hinj : Function.Injective seg := fun m₁ m₂ heq ↦ by
    have hcard : ∀ m : Fin (n + 1), (seg m).card = m.val := fun m ↦ by
      have heq_map : seg m = (Finset.range m.val).attach.map
          ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le (Finset.mem_range.mp j.property)
              (Nat.lt_succ_iff.mp m.isLt)⟩,
           fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ Finset.mem_range.mp j.property⟩
      rw [heq_map, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact Fin.ext (by rw [← hcard m₁, ← hcard m₂, heq])
  have hsub : Finset.univ.map ⟨seg, hinj⟩ ⊆ tupleTrace closedLeftHalfRays x := fun s hs ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hs; exact hmem m
  simpa using Finset.card_le_card hsub

/-- Exact growth function $\Pi_{\mathcal{H}}(n) = n + 1$ for `closedLeftHalfRays` on `ℝ`. -/
@[simp] theorem growthFunction_closedLeftHalfRays (n : ℕ) :
    growthFunction closedLeftHalfRays n = n + 1 :=
  le_antisymm (growthFunction_le_iff.mpr (card_tupleTrace_closedLeftHalfRays_le n))
    ((card_tupleTrace_closedLeftHalfRays_eq_of_strictMono
      (x := fun i : Fin n ↦ (i.val : ℝ)) (fun _ _ h ↦ Nat.cast_lt.mpr h)).symm.trans_le
      (card_tupleTrace_le_growthFunction closedLeftHalfRays _))

/-- The full powerset `Set.univ : Set (Set α)` shatters every subset $S \subseteq \alpha$. -/
theorem shattersSet_univ {α : Type*} (S : Set α) :
    ShattersSet (Set.univ : Set (Set α)) S :=
  fun T hT ↦ ⟨T, mem_univ T, inter_eq_self_of_subset_right hT⟩

/-- On $\mathbb{Z}$, `Set.univ : Set (Set ℤ)` shatters a $(d + 1)$-element finite subset for every
$d \in \mathbb{N}$. -/
theorem exists_shattersSet_univ_int (d : ℕ) :
    ∃ S : Finset ℤ, S.card = d + 1 ∧ ShattersSet (Set.univ : Set (Set ℤ)) (S : Set ℤ) :=
  ⟨(Finset.range (d + 1)).map ⟨Nat.cast, Nat.cast_injective⟩, by simp, shattersSet_univ _⟩

/-- `Set.univ : Set (Set ℤ)` fails `HasVCDimLe` at every dimension $d \in \mathbb{N}$. -/
theorem not_hasVCDimLe_univ_int (d : ℕ) : ¬ HasVCDimLe (Set.univ : Set (Set ℤ)) d :=
  let ⟨S, hcard, hshat⟩ := exists_shattersSet_univ_int d; fun h ↦ h S hcard hshat

/-- On $\mathbb{Z}$, the full powerset has exact exponential growth
$\Pi_{\mathcal{P}(\mathbb{Z})}(n) = 2^n$ for all $n \in \mathbb{N}$. -/
@[simp] theorem growthFunction_univ_int (n : ℕ) :
    growthFunction (Set.univ : Set (Set ℤ)) n = 2 ^ n := by
  refine le_antisymm (growthFunction_le_two_pow _ n) ?_
  let x : Fin n → ℤ := fun i ↦ (i.val : ℤ)
  have hall : tupleTrace (Set.univ : Set (Set ℤ)) x = Finset.univ := by
    ext s; simp only [mem_tupleTrace_iff, mem_univ, true_and, Finset.mem_univ, iff_true]
    refine ⟨x '' (s : Set (Fin n)), fun i ↦ ⟨fun hi ↦ ⟨i, hi, rfl⟩, ?_⟩⟩
    rintro ⟨j, hj, heq⟩
    have hij : j = i := Fin.ext (Int.ofNat.inj heq)
    exact hij ▸ hj
  exact (by simp [hall] : 2 ^ n = (tupleTrace (Set.univ : Set (Set ℤ)) x).card).trans_le
    (card_tupleTrace_le_growthFunction _ x)

/-- `[Nontrivial]` separation witness for `ShattersSet`: on $\mathbb{R}$, `closedLeftHalfRays`
shatters the singleton $\{0\}$ and does not shatter the two-point subset $\{0, 1\}$. -/
theorem exists_nontrivial_shattersSet_separation :
    Nontrivial ℝ ∧
      ShattersSet closedLeftHalfRays {(0 : ℝ)} ∧
      ¬ ShattersSet closedLeftHalfRays ({(0 : ℝ), 1} : Set ℝ) :=
  ⟨inferInstance, shattersSet_closedLeftHalfRays_singleton 0,
   not_shattersSet_closedLeftHalfRays_pair zero_lt_one⟩

/-- `[Nontrivial]` separation witness for `HasVCDimLe` and `ShattersSet`: on $\mathbb{R}$ and
$\mathbb{Z}$, `closedLeftHalfRays` satisfies `HasVCDimLe _ 1` with linear growth $n + 1$, whereas
`Set.univ : Set (Set ℤ)` fails `HasVCDimLe _ d` for every $d$ with exponential growth $2^n$. -/
theorem exists_nontrivial_hasVCDimLe_separation :
    Nontrivial ℝ ∧ Nontrivial ℤ ∧
      (∃ 𝒞 : Set (Set ℝ), ShattersSet 𝒞 {(0 : ℝ)} ∧ ¬ HasVCDimLe 𝒞 0 ∧ HasVCDimLe 𝒞 1 ∧
        ∀ n, growthFunction 𝒞 n = n + 1) ∧
      (∃ 𝒟 : Set (Set ℤ), (∀ d, ¬ HasVCDimLe 𝒟 d) ∧ ∀ n, growthFunction 𝒟 n = 2 ^ n) :=
  ⟨inferInstance, inferInstance,
   ⟨closedLeftHalfRays, shattersSet_closedLeftHalfRays_singleton 0,
    not_hasVCDimLe_closedLeftHalfRays_zero, hasVCDimLe_closedLeftHalfRays_one,
    growthFunction_closedLeftHalfRays⟩,
   ⟨Set.univ, not_hasVCDimLe_univ_int, growthFunction_univ_int⟩⟩
end CanonicalWitnesses

/-! ### 3. VC Rademacher, Expectation, Uniform Tail, and Glivenko–Cantelli Bounds -/

section VCRademacherAndTail

/-- Trace-cardinality empirical Rademacher bound for `indicatorClass 𝒞` over any nonempty finite
index type $\kappa$:
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
\sqrt{2 \log(2 |\mathcal{C}|_x|) / |\kappa|}$. -/
theorem absEmpiricalRademacherComplexity_indicatorClass_le_of_trace {α κ : Type*} [Fintype κ]
    [Nonempty κ] {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      √(2 * Real.log (2 * (tupleTrace 𝒞 x).card) / Fintype.card κ) := by
  classical
  let vecOf : Finset κ → (κ → ℝ) := fun s i ↦ if i ∈ s then 1 else 0
  have hinj : Function.Injective vecOf := fun s₁ s₂ h ↦ by
    ext i
    have hi := congrFun h i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [vecOf]
  let S : Finset (κ → ℝ) := (tupleTrace 𝒞 x).map ⟨vecOf, hinj⟩
  have hS : S.Nonempty := (tupleTrace_nonempty_iff.mpr h𝒞).map
  have hsub : (fun f : α → ℝ ↦ fun i : κ ↦ f (x i)) '' indicatorClass 𝒞 ⊆ (S : Set (κ → ℝ)) := by
    rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨Finset.univ.filter fun i ↦ x i ∈ C,
      filter_mem_tupleTrace hC x, ?_⟩)
    ext i; by_cases hi : x i ∈ C <;> simp [vecOf, hi]
  have hbdd : ∀ v ∈ S, ∀ i : κ, |v i| ≤ (1 : ℝ) := by
    intro v hv i
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hv
    by_cases hi : i ∈ s <;> simp [vecOf, hi]
  simpa [S] using absEmpiricalRademacherComplexity_le_of_eval_finset hS hsub zero_le_one hbdd

/-- `Fin n` ($n \ge 1$) specialization of
`absEmpiricalRademacherComplexity_indicatorClass_le_of_trace`. -/
theorem absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace {α : Type*} {n : ℕ}
    (hn : 1 ≤ n) {𝒞 : Set (Set α)} (h𝒞 : 𝒞.Nonempty) (x : Fin n → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      √(2 * Real.log (2 * (tupleTrace 𝒞 x).card) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using absEmpiricalRademacherComplexity_indicatorClass_le_of_trace h𝒞 x

private lemma sqrt_log_two_mul_card_le_vc {n d m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ (n + 1) ^ d) :
    √(2 * Real.log (2 * (m : ℝ)) / (n : ℝ)) ≤
      √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) := by
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (Nat.cast_nonneg n))
  have hm_cast : (m : ℝ) ≤ ((n : ℝ) + 1) ^ d := by exact_mod_cast hm_le
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * m)
    (mul_le_mul_of_nonneg_left hm_cast zero_le_two)
  refine hlog.trans_eq ?_
  rw [Real.log_mul two_ne_zero (pow_ne_zero d (by positivity)), Real.log_pow, add_comm]

/-- **Vapnik–Chervonenkis empirical Rademacher bound** over any nonempty finite index type $\kappa$:
if `HasVCDimLe 𝒞 d` and $\mathcal{C} \ne \emptyset$, then
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
\sqrt{2 (d \log(|\kappa| + 1) + \log 2) / |\kappa|}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_le {α κ : Type*} [Fintype κ]
    [Nonempty κ] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) (h𝒞 : 𝒞.Nonempty)
    (x : κ → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
      √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) / Fintype.card κ) :=
  (absEmpiricalRademacherComplexity_indicatorClass_le_of_trace h𝒞 x).trans
    (sqrt_log_two_mul_card_le_vc (card_tupleTrace_pos h𝒞 x) (hvc.card_tupleTrace_le_add_one_pow x))

/-- `Fin n` ($n \ge 1$) **Vapnik–Chervonenkis empirical Rademacher bound**:
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
\sqrt{2 \log(2 |\mathcal{C}|_x|) / n} \le \sqrt{2 (d \log(n + 1) + \log 2) / n}$. -/
theorem HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_fin_le {α : Type*} {n d : ℕ}
    (hn : 1 ≤ n) {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 d) (h𝒞 : 𝒞.Nonempty) (x : Fin n → α) :
    absEmpiricalRademacherComplexity (indicatorClass 𝒞) x ≤
        √(2 * Real.log (2 * (tupleTrace 𝒞 x).card) / n) ∧
      √(2 * Real.log (2 * (tupleTrace 𝒞 x).card) / n) ≤
        √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) :=
  ⟨absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace hn h𝒞 x,
   sqrt_log_two_mul_card_le_vc (card_tupleTrace_pos h𝒞 x) (by
     simpa using hvc.card_tupleTrace_le_add_one_pow x)⟩

section ProbabilityBounds
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- Population Rademacher complexity bound for countable measurable VC classes:
$\mathfrak{R}_{\kappa, P}^{\mathrm{abs}}(\mathcal{I}_{\mathcal{C}}) \le
\sqrt{2 (d \log(|\kappa| + 1) + \log 2) / |\kappa|}$. -/
theorem HasVCDimLe.absPopulationRademacherComplexity_indicatorClass_le (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    absPopulationRademacherComplexity κ P (indicatorClass 𝒞) ≤
      √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) / Fintype.card κ) := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · rw [indicatorClass_empty, absPopulationRademacherComplexity_empty]; exact Real.sqrt_nonneg _
  · rw [absPopulationRademacherComplexity_def]
    refine (integral_mono
      (integrable_absEmpiricalRademacherComplexity_of_bdd P hcount.indicatorClass
        (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
        (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
      (integrable_const _) fun x ↦
        hvc.absEmpiricalRademacherComplexity_indicatorClass_le h𝒞 x).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]

/-- **Vapnik–Chervonenkis expected uniform discrepancy bound** over $\kappa$:
$\mathbb{E}_{P^{\otimes \kappa}}\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \le
2 \sqrt{2 (d \log(|\kappa| + 1) + \log 2) / |\kappa|}$. -/
theorem HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_le (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : κ → α, empiricalSupDiscrepancy P (indicatorClass 𝒞) x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) / Fintype.card κ) :=
  (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) zero_le_one
    (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans
    (mul_le_mul_of_nonneg_left
      (hvc.absPopulationRademacherComplexity_indicatorClass_le P hcount hmeas) zero_le_two)

/-- **Vapnik–Chervonenkis non-asymptotic Gaussian tail bound** over $\kappa$: for every $t \ge 0$,
$P^{\otimes \kappa}(\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \ge
2 \sqrt{2 (d \log(|\kappa| + 1) + \log 2) / |\kappa|} + t) \le \exp(-2 |\kappa| t^2)$. -/
theorem HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le (P : Measure α)
    [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real {x : κ → α |
      2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) / Fintype.card κ) +
        t ≤ empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have hmean := hvc.integral_empiricalSupDiscrepancy_indicatorClass_le (κ := κ) P hcount hmeas
  have hint : ∀ f ∈ indicatorClass 𝒞, Integrable f P := fun f hf ↦
    (integrable_const (1 : ℝ)).mono'
      (measurable_of_mem_indicatorClass hmeas hf).aestronglyMeasurable
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf a))
  have hsub : {x : κ → α |
      2 * √(2 * ((d : ℝ) * Real.log ((Fintype.card κ : ℝ) + 1) + Real.log 2) / Fintype.card κ) +
        t ≤ empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ⊆
      {x : κ → α | t ≤ empiricalSupDiscrepancy P (indicatorClass 𝒞) x -
        ∫ y, empiricalSupDiscrepancy P (indicatorClass 𝒞) y ∂Measure.pi (fun _ : κ ↦ P)} :=
    fun _ hx ↦ by dsimp at hx ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  simpa using measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := κ) P hcount.indicatorClass
    (fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf) hint zero_lt_one
    (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) ht
end ProbabilityBounds

/-- `Fin n` ($n \ge 1$) **Vapnik–Chervonenkis expected uniform discrepancy bound**:
$\mathbb{E}_{P^{\otimes n}}\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \le
2 \sqrt{2 (d \log(n + 1) + \log 2) / n}$. -/
theorem HasVCDimLe.integral_empiricalSupDiscrepancy_indicatorClass_fin_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P (indicatorClass 𝒞) x ∂Measure.pi (fun _ : Fin n ↦ P)
      ≤ 2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hvc.integral_empiricalSupDiscrepancy_indicatorClass_le (κ := Fin n) P hcount hmeas

/-- `Fin n` ($n \ge 1$) **Vapnik–Chervonenkis non-asymptotic Gaussian tail bound**:
$P^{\otimes n}(\|\hat{P}_X - P\|_{\mathcal{I}_{\mathcal{C}}} \ge
2 \sqrt{2 (d \log(n + 1) + \log 2) / n} + t) \le \exp(-2 n t^2)$. -/
theorem HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → α |
      2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) + t ≤
        empiricalSupDiscrepancy P (indicatorClass 𝒞) x} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hvc.measureReal_empiricalSupDiscrepancy_indicatorClass_ge_le (κ := Fin n) P hcount
    hmeas ht

private lemma map_infinitePi_prefix_eq_pi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ P)).map (fun ω (k : Fin m) ↦ ω k) =
      Measure.pi (fun _ : Fin m ↦ P) := by
  have hind : iIndepFun (fun (k : Fin m) (ω : ℕ → α) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ a ↦ a)
      fun _ ↦ measurable_id).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun (k : Fin m) ↦
    ((measurable_pi_apply (k : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → α ↦ ω k) _)]
  simp [Measure.infinitePi_map_eval]

private lemma tendsto_vc_prefix_bound (d : ℕ) :
    Tendsto (fun n : ℕ ↦ 2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 2) + Real.log 2) /
      ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (((n : ℝ) + 2) - 1)) atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    simp only [pow_one, one_mul] at hlog
    exact hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.congr fun n ↦ by ring_nf
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hinside : Tendsto (fun n : ℕ ↦ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 2) + Real.log 2) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hcomb := (h2.const_mul (2 * (d : ℝ))).add (h3.const_mul (2 * Real.log 2))
    rw [mul_zero, mul_zero, add_zero] at hcomb
    exact hcomb.congr fun n ↦ by ring
  simpa using (continuous_sqrt.continuousAt.tendsto.comp hinside).const_mul 2

private lemma tsum_ofReal_exp_neg_mul_ne_top {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * c))) ≠ ⊤ := by
  have hr_pos : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hsum : Summable (fun n : ℕ ↦ Real.exp (-c) * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one hr_pos hr_lt).mul_left (Real.exp (-c))
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * c))) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-c) * (Real.exp (-c)) ^ n) := by
    ext n; congr 1; rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- **Vapnik–Chervonenkis Glivenko–Cantelli Theorem**: every countable family $\mathcal{C}$ of
measurable subsets with `HasVCDimLe 𝒞 d` has $P$-Glivenko–Cantelli indicator class
$\mathcal{I}_{\mathcal{C}}$ on $(\alpha^{\mathbb{N}}, P^{\otimes \mathbb{N}})$. -/
theorem HasVCDimLe.isGlivenkoCantelli_indicatorClass {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {d : ℕ} {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    IsGlivenkoCantelli P (indicatorClass 𝒞) := by
  let μ : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ P
  let Z : ℕ → (ℕ → α) → ℝ :=
    fun n ω ↦ empiricalSupDiscrepancy P (indicatorClass 𝒞) (fun k : Fin (n + 1) ↦ ω k)
  let U : ℕ → ℝ := fun n ↦
    2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 2) + Real.log 2) / ((n : ℝ) + 1))
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Z n ω < (((m : ℝ) + 1))⁻¹ := by
    intro m
    let ε : ℝ := (((m : ℝ) + 1))⁻¹
    have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_vc_prefix_bound d) (ε / 2) (half_pos hε)
    have htail : ∀ k : ℕ, μ {ω | ε ≤ Z (k + N) ω} ≤
        ENNReal.ofReal (Real.exp (-((k : ℝ) + 1) * (ε ^ 2 / 2))) := by
      intro k
      let n : ℕ := k + N
      have hU_lt : U n < ε / 2 := by
        have hd := hN n (Nat.le_add_left N k)
        have hUn_nn : 0 ≤ U n := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hUn_nn] at hd
        exact hd
      let proj : (ℕ → α) → (Fin (n + 1) → α) := fun ω j ↦ ω j
      have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
      let Ev : Set (Fin (n + 1) → α) := {x | U n + ε / 2 ≤
        empiricalSupDiscrepancy P (indicatorClass 𝒞) x}
      have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
        (measurable_empiricalSupDiscrepancy P hcount.indicatorClass
          fun _ hf ↦ measurable_of_mem_indicatorClass hmeas hf)
      have hsub : {ω | ε ≤ Z n ω} ⊆ proj ⁻¹' Ev := fun ω (hω : ε ≤ Z n ω) ↦ by
        change U n + ε / 2 ≤ Z n ω; linarith
      have hmap_apply : μ (proj ⁻¹' Ev) = (Measure.pi fun _ : Fin (n + 1) ↦ P) Ev := by
        rw [← Measure.map_apply hproj_meas hEv_meas, map_infinitePi_prefix_eq_pi P (n + 1)]
      have hfin_tail := hvc.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le P
        (Nat.le_add_left 1 n) hcount hmeas (half_pos hε).le
      have hU_eq : 2 * √(2 * ((d : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + 1) + Real.log 2) /
          ((n + 1 : ℕ) : ℝ)) = U n := by
        dsimp [U]; push_cast; ring_nf
      rw [hU_eq] at hfin_tail
      have hprob_le : (Measure.pi fun _ : Fin (n + 1) ↦ P) Ev ≤
          ENNReal.ofReal (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ Ev)]
        exact ENNReal.ofReal_le_ofReal hfin_tail
      have hexp_le : Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * (ε / 2) ^ 2) ≤
          Real.exp (-((k : ℝ) + 1) * (ε ^ 2 / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_right k N
        push_cast
        nlinarith [sq_pos_of_pos hε]
      exact (measure_mono hsub).trans
        (hmap_apply.trans_le (hprob_le.trans (ENNReal.ofReal_le_ofReal hexp_le)))
    have hsum_ne_top : (∑' k : ℕ, μ {ω | ε ≤ Z (k + N) ω}) ≠ ⊤ :=
      ne_top_of_le_ne_top (tsum_ofReal_exp_neg_mul_ne_top (by positivity : 0 < ε ^ 2 / 2))
        (tsum_le_tsum htail)
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    rw [Filter.eventually_atTop] at hω ⊢
    obtain ⟨K, hK⟩ := hω
    refine ⟨K + N, fun n hn ↦ not_le.mp ?_⟩
    have hsub_eq : (n - N) + N = n := Nat.sub_add_cancel (by omega)
    exact hsub_eq ▸ hK (n - N) (by omega)
  rw [isGlivenkoCantelli_iff]
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦
    hc.trans_le (empiricalSupDiscrepancy_nonneg P _ _), fun η hη ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt η⁻¹
  have hinv_lt : (((m : ℝ) + 1))⁻¹ < η :=
    (inv_lt_comm₀ hη (by positivity)).mp (hm.trans (by linarith))
  filter_upwards [hω m] with _ hn using hn.trans hinv_lt
end VCRademacherAndTail

end ProbabilityTheory
