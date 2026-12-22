module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Basic
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases

/-!
# Bijection Bottleneck Distance and Diagonal-Padded Matching Predicates

This module develops parameterized finite bijection matching costs and bottleneck distances over
`Equiv.Perm ι`, specializes them to pseudometric spaces, and establishes fixed-index and
diagonal-padded partial bottleneck matching predicates (`IsBijectionMatched`, `IsLifespanMatched`,
`IsDiagBottleneckMatched`) via `PEquiv` ($\iota_1 \simeq. \iota_2$).

## Main declarations

- `AlgebraicTopology.bijectionMatchingCost`, `AlgebraicTopology.bijectionBottleneckDist`:
  parameterized finite bijection matching cost and minimum bottleneck cost over `Equiv.Perm ι`.
- `AlgebraicTopology.IsBijectionMatched`, `AlgebraicTopology.IsLifespanMatched`,
  `AlgebraicTopology.IsDiagBottleneckMatched`: fixed-index planar and $1$-dimensional bottleneck
  matchings, and diagonal-padded partial bottleneck matchings across arbitrary index types.
- `AlgebraicTopology.isBijectionMatched_iff_bijectionBottleneckDist_le`,
  `AlgebraicTopology.IsDiagBottleneckMatched.trans`,
  `AlgebraicTopology.IsBijectionMatched.lifespanMatched_two_mul`: equivalence, transitivity, and
  lifespan-matching transfer theorems.

## References

* Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld, *Manifold learning and
  optimization using tangent space proxies*, arXiv:2501.12678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Parameterized bijection bottleneck distance and diagonal-padded matchings -/

section BijectionCost

variable {ι α β : Type*} [Fintype ι]

/-- Parameterized bijection matching cost $\max_{i \in \iota} c(P(i), Q(\sigma(i)))$ of a
permutation $\sigma \in \mathrm{Perm}(\iota)$, taking value $0$ when $\iota$ is empty. -/
noncomputable def bijectionMatchingCost (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (σ : Equiv.Perm ι) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h fun i ↦ c (P i) (Q (σ i)) else 0

/-- Definitional formula for `bijectionMatchingCost`. -/
lemma bijectionMatchingCost_def (c : α → β → ℝ) (P : ι → α) (Q : ι → β) (σ : Equiv.Perm ι) :
    bijectionMatchingCost c P Q σ =
      if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h fun i ↦ c (P i) (Q (σ i))
      else 0 := rfl

/-- On an empty finite index type, `bijectionMatchingCost` evaluates to $0$. -/
@[simp, grind =]
lemma bijectionMatchingCost_of_isEmpty [IsEmpty ι] (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (σ : Equiv.Perm ι) : bijectionMatchingCost c P Q σ = 0 := by simp [bijectionMatchingCost_def]

/-- On a nonempty finite index type, `bijectionMatchingCost` is the `Finset.sup'` of matched
pairwise costs. -/
@[simp, grind =]
lemma bijectionMatchingCost_of_nonempty [Nonempty ι] (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (σ : Equiv.Perm ι) :
    bijectionMatchingCost c P Q σ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ c (P i) (Q (σ i)) := by
  simp [bijectionMatchingCost_def, Finset.univ_nonempty]

/-- Every matched pair $(P(i), Q(\sigma(i)))$ has cost at most `bijectionMatchingCost c P Q σ`. -/
lemma apply_le_bijectionMatchingCost (c : α → β → ℝ) (P : ι → α) (Q : ι → β) (σ : Equiv.Perm ι)
    (i : ι) : c (P i) (Q (σ i)) ≤ bijectionMatchingCost c P Q σ := by
  have : Nonempty ι := ⟨i⟩
  rw [bijectionMatchingCost_of_nonempty]
  exact Finset.le_sup' (fun j ↦ c (P j) (Q (σ j))) (Finset.mem_univ i)

/-- On a finite nonempty index type $\iota$, `bijectionMatchingCost c P Q σ ≤ δ` holds iff every
matched pair has cost at most $\delta$. -/
@[grind =]
lemma bijectionMatchingCost_le_iff [Nonempty ι] (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (σ : Equiv.Perm ι) (δ : ℝ) :
    bijectionMatchingCost c P Q σ ≤ δ ↔ ∀ i : ι, c (P i) (Q (σ i)) ≤ δ := by
  rw [bijectionMatchingCost_of_nonempty, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Upper bound for `bijectionMatchingCost` across arbitrary finite index types when $\delta \ge
0$. -/
lemma bijectionMatchingCost_le {c : α → β → ℝ} {P : ι → α} {Q : ι → β} {σ : Equiv.Perm ι} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i : ι, c (P i) (Q (σ i)) ≤ δ) : bijectionMatchingCost c P Q σ ≤ δ := by
  by_cases hne : Nonempty ι
  · exact (bijectionMatchingCost_le_iff c P Q σ δ).mpr h
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simpa using hδ

private lemma bijectionMatchingCost_le_of_forall_exists {κ α₂ β₂ : Type*} [Fintype κ]
    (hempty : IsEmpty ι ↔ IsEmpty κ) {c₁ : α → β → ℝ} {c₂ : α₂ → β₂ → ℝ}
    {P₁ : ι → α} {Q₁ : ι → β} {P₂ : κ → α₂} {Q₂ : κ → β₂} {σ₁ : Equiv.Perm ι} {σ₂ : Equiv.Perm κ}
    (hle : ∀ i : ι, ∃ k : κ, c₁ (P₁ i) (Q₁ (σ₁ i)) ≤ c₂ (P₂ k) (Q₂ (σ₂ k))) :
    bijectionMatchingCost c₁ P₁ Q₁ σ₁ ≤ bijectionMatchingCost c₂ P₂ Q₂ σ₂ := by
  by_cases hne : Nonempty ι
  · have : Nonempty κ := not_isEmpty_iff.mp (hempty.not.mp (not_isEmpty_iff.mpr hne))
    rw [bijectionMatchingCost_le_iff]
    intro i; obtain ⟨k, hk⟩ := hle i
    exact hk.trans (apply_le_bijectionMatchingCost c₂ P₂ Q₂ σ₂ k)
  · have : IsEmpty ι := not_nonempty_iff.mp hne; have : IsEmpty κ := hempty.mp this; simp

/-- Nonnegativity of `bijectionMatchingCost` under nonnegative pairwise costs. -/
lemma bijectionMatchingCost_nonneg {c : α → β → ℝ} {P : ι → α} {Q : ι → β}
    (hc : ∀ i j, 0 ≤ c (P i) (Q j)) (σ : Equiv.Perm ι) : 0 ≤ bijectionMatchingCost c P Q σ := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne; exact (hc i₀ (σ i₀)).trans (apply_le_bijectionMatchingCost c P Q σ i₀)
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Cost-function monotonicity of `bijectionMatchingCost`. -/
lemma bijectionMatchingCost_mono {c₁ c₂ : α → β → ℝ} {P : ι → α} {Q : ι → β}
    (hc : ∀ i j, c₁ (P i) (Q j) ≤ c₂ (P i) (Q j)) (σ : Equiv.Perm ι) :
    bijectionMatchingCost c₁ P Q σ ≤ bijectionMatchingCost c₂ P Q σ :=
  bijectionMatchingCost_le_of_forall_exists Iff.rfl fun i ↦ ⟨i, hc i (σ i)⟩

/-- Reindexing invariance of `bijectionMatchingCost` under conjugation by $e : \iota \simeq
\kappa$. -/
lemma bijectionMatchingCost_comp_equiv {κ : Type*} [Fintype κ] (c : α → β → ℝ) (P : κ → α)
    (Q : κ → β) (e : ι ≃ κ) (σ : Equiv.Perm κ) :
    bijectionMatchingCost c (P ∘ e) (Q ∘ e) ((e.trans σ).trans e.symm) =
      bijectionMatchingCost c P Q σ :=
  le_antisymm
    (bijectionMatchingCost_le_of_forall_exists e.isEmpty_congr fun i ↦ ⟨e i, by simp⟩)
    (bijectionMatchingCost_le_of_forall_exists e.symm.isEmpty_congr fun k ↦ ⟨e.symm k, by simp⟩)

/-- Parameterized bijection bottleneck distance
$\min_{\sigma \in \mathrm{Perm}(\iota)} \mathrm{bijectionMatchingCost}(c, P, Q, \sigma)$. -/
noncomputable def bijectionBottleneckDist (c : α → β → ℝ) (P : ι → α) (Q : ι → β) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (bijectionMatchingCost c P Q)

/-- Definitional formula for `bijectionBottleneckDist` as a finite infimum over `Equiv.Perm ι`. -/
lemma bijectionBottleneckDist_def [DecidableEq ι] (c : α → β → ℝ) (P : ι → α) (Q : ι → β) :
    bijectionBottleneckDist c P Q =
      Finset.univ.inf' Finset.univ_nonempty (bijectionMatchingCost c P Q) :=
  congrArg (fun inst : Fintype (Equiv.Perm ι) ↦
    Finset.inf' (@Finset.univ _ inst) (@Finset.univ_nonempty _ inst _)
      (bijectionMatchingCost c P Q)) (Subsingleton.elim _ _)

/-- Infimum characterization of `bijectionBottleneckDist` over `Set.univ`. -/
lemma bijectionBottleneckDist_eq_sInf (c : α → β → ℝ) (P : ι → α) (Q : ι → β) :
    bijectionBottleneckDist c P Q = sInf ((bijectionMatchingCost c P Q) '' Set.univ) := by
  classical
  rw [bijectionBottleneckDist_def, Finset.inf'_eq_csInf_image]; simp

/-- Attainment of `bijectionBottleneckDist` by an optimal permutation $\sigma \in
\mathrm{Perm}(\iota)$. -/
theorem exists_perm_bijectionMatchingCost_eq (c : α → β → ℝ) (P : ι → α) (Q : ι → β) :
    ∃ σ : Equiv.Perm ι, bijectionMatchingCost c P Q σ = bijectionBottleneckDist c P Q := by
  classical
  rw [bijectionBottleneckDist_def]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (bijectionMatchingCost c P Q)
  exact ⟨σ, hσ.symm⟩

/-- Every permutation has matching cost at least `bijectionBottleneckDist c P Q`. -/
lemma bijectionBottleneckDist_le_bijectionMatchingCost (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (σ : Equiv.Perm ι) : bijectionBottleneckDist c P Q ≤ bijectionMatchingCost c P Q σ := by
  classical
  rw [bijectionBottleneckDist_def]
  exact Finset.inf'_le (bijectionMatchingCost c P Q) (Finset.mem_univ σ)

/-- Existential upper-bound characterization of `bijectionBottleneckDist`. -/
lemma bijectionBottleneckDist_le_iff (c : α → β → ℝ) (P : ι → α) (Q : ι → β) (δ : ℝ) :
    bijectionBottleneckDist c P Q ≤ δ ↔ ∃ σ : Equiv.Perm ι, bijectionMatchingCost c P Q σ ≤ δ := by
  classical
  rw [bijectionBottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_univ σ, hσ⟩⟩

/-- Universal lower-bound characterization of `bijectionBottleneckDist`. -/
lemma le_bijectionBottleneckDist_iff (c : α → β → ℝ) (P : ι → α) (Q : ι → β) (δ : ℝ) :
    δ ≤ bijectionBottleneckDist c P Q ↔ ∀ σ : Equiv.Perm ι, δ ≤ bijectionMatchingCost c P Q σ := by
  classical
  rw [bijectionBottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h σ ↦ h σ (Finset.mem_univ σ), fun h σ _ ↦ h σ⟩

/-- On an empty finite index type, `bijectionBottleneckDist` evaluates to $0$. -/
@[simp, grind =]
lemma bijectionBottleneckDist_of_isEmpty [IsEmpty ι] (c : α → β → ℝ) (P : ι → α) (Q : ι → β) :
    bijectionBottleneckDist c P Q = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c P Q
  rw [← hσ, bijectionMatchingCost_of_isEmpty]

/-- Nonnegativity of `bijectionBottleneckDist` under nonnegative pairwise costs. -/
lemma bijectionBottleneckDist_nonneg {c : α → β → ℝ} {P : ι → α} {Q : ι → β}
    (hc : ∀ i j, 0 ≤ c (P i) (Q j)) : 0 ≤ bijectionBottleneckDist c P Q :=
  (le_bijectionBottleneckDist_iff c P Q 0).mpr (bijectionMatchingCost_nonneg hc)

private lemma bijectionBottleneckDist_comp_perm_left_le (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (e : Equiv.Perm ι) : bijectionBottleneckDist c (P ∘ e) Q ≤ bijectionBottleneckDist c P Q := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c P Q
  rw [← hσ]
  exact (bijectionBottleneckDist_le_bijectionMatchingCost c (P ∘ e) Q (e.trans σ)).trans
    (bijectionMatchingCost_le_of_forall_exists Iff.rfl fun i ↦ ⟨e i, by simp⟩)

/-- Left permutation invariance of `bijectionBottleneckDist`. -/
theorem bijectionBottleneckDist_comp_perm_left (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (e : Equiv.Perm ι) : bijectionBottleneckDist c (P ∘ e) Q = bijectionBottleneckDist c P Q := by
  refine le_antisymm (bijectionBottleneckDist_comp_perm_left_le c P Q e) ?_
  have heq : (P ∘ e) ∘ e.symm = P := funext fun i ↦ by simp
  simpa [heq] using bijectionBottleneckDist_comp_perm_left_le c (P ∘ e) Q e.symm

private lemma bijectionBottleneckDist_comp_perm_right_le (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (e : Equiv.Perm ι) : bijectionBottleneckDist c P (Q ∘ e) ≤ bijectionBottleneckDist c P Q := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c P Q
  rw [← hσ]
  exact (bijectionBottleneckDist_le_bijectionMatchingCost c P (Q ∘ e) (σ.trans e.symm)).trans
    (bijectionMatchingCost_le_of_forall_exists Iff.rfl fun i ↦ ⟨i, by simp⟩)

/-- Right permutation invariance of `bijectionBottleneckDist`. -/
theorem bijectionBottleneckDist_comp_perm_right (c : α → β → ℝ) (P : ι → α) (Q : ι → β)
    (e : Equiv.Perm ι) : bijectionBottleneckDist c P (Q ∘ e) = bijectionBottleneckDist c P Q := by
  refine le_antisymm (bijectionBottleneckDist_comp_perm_right_le c P Q e) ?_
  have heq : (Q ∘ e) ∘ e.symm = Q := funext fun i ↦ by simp
  simpa [heq] using bijectionBottleneckDist_comp_perm_right_le c P (Q ∘ e) e.symm

/-- Simultaneous reindexing invariance of `bijectionBottleneckDist` along $e : \iota \simeq
\kappa$. -/
theorem bijectionBottleneckDist_comp_equiv {κ : Type*} [Fintype κ] (c : α → β → ℝ) (P : κ → α)
    (Q : κ → β) (e : ι ≃ κ) :
    bijectionBottleneckDist c (P ∘ e) (Q ∘ e) = bijectionBottleneckDist c P Q := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c P Q
    rw [← hσ, ← bijectionMatchingCost_comp_equiv c P Q e σ]
    exact bijectionBottleneckDist_le_bijectionMatchingCost c (P ∘ e) (Q ∘ e)
      ((e.trans σ).trans e.symm)
  · obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c (P ∘ e) (Q ∘ e)
    rw [← hσ]
    have heq := bijectionMatchingCost_comp_equiv c P Q e ((e.symm.trans σ).trans e)
    have hperm : (e.trans ((e.symm.trans σ).trans e)).trans e.symm = σ := by ext i; simp
    rw [hperm] at heq; rw [heq]
    exact bijectionBottleneckDist_le_bijectionMatchingCost c P Q ((e.symm.trans σ).trans e)

/-- Pointwise-cost monotonicity of `bijectionBottleneckDist`. -/
theorem bijectionBottleneckDist_mono {c₁ c₂ : α → β → ℝ} {P : ι → α} {Q : ι → β}
    (hc : ∀ i j, c₁ (P i) (Q j) ≤ c₂ (P i) (Q j)) :
    bijectionBottleneckDist c₁ P Q ≤ bijectionBottleneckDist c₂ P Q := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq c₂ P Q
  rw [← hσ]
  exact (bijectionBottleneckDist_le_bijectionMatchingCost c₁ P Q σ).trans
    (bijectionMatchingCost_mono hc σ)

end BijectionCost

section MetricSpecialization

variable {ι α : Type*} [Fintype ι] [PseudoMetricSpace α]

/-- Nonnegativity of `bijectionMatchingCost dist` on any pseudometric space. -/
lemma bijectionMatchingCost_dist_nonneg (P Q : ι → α) (σ : Equiv.Perm ι) :
    0 ≤ bijectionMatchingCost dist P Q σ :=
  bijectionMatchingCost_nonneg (fun _ _ ↦ dist_nonneg) σ

/-- Identity matching cost for `dist` is $0$. -/
lemma bijectionMatchingCost_dist_refl (P : ι → α) :
    bijectionMatchingCost dist P P (Equiv.refl ι) = 0 :=
  le_antisymm (bijectionMatchingCost_le le_rfl fun _ ↦ by simp)
    (bijectionMatchingCost_dist_nonneg P P (Equiv.refl ι))

/-- Symmetry of `bijectionMatchingCost dist` under permutation inversion. -/
lemma bijectionMatchingCost_dist_symm (P Q : ι → α) (σ : Equiv.Perm ι) :
    bijectionMatchingCost dist Q P σ.symm = bijectionMatchingCost dist P Q σ :=
  le_antisymm
    (bijectionMatchingCost_le_of_forall_exists Iff.rfl fun j ↦ ⟨σ.symm j, by simp [dist_comm]⟩)
    (bijectionMatchingCost_le_of_forall_exists Iff.rfl fun i ↦ ⟨σ i, by simp [dist_comm]⟩)

/-- Triangle inequality for `bijectionMatchingCost dist` under composition of permutations. -/
lemma bijectionMatchingCost_dist_triangle (P Q R : ι → α) (σ₁ σ₂ : Equiv.Perm ι) :
    bijectionMatchingCost dist P R (σ₁.trans σ₂) ≤
      bijectionMatchingCost dist P Q σ₁ + bijectionMatchingCost dist Q R σ₂ :=
  bijectionMatchingCost_le
    (add_nonneg (bijectionMatchingCost_dist_nonneg P Q σ₁)
      (bijectionMatchingCost_dist_nonneg Q R σ₂))
    fun i ↦ (dist_triangle (P i) (Q (σ₁ i)) (R (σ₂ (σ₁ i)))).trans
      (add_le_add (apply_le_bijectionMatchingCost dist P Q σ₁ i)
        (apply_le_bijectionMatchingCost dist Q R σ₂ (σ₁ i)))

/-- Nonnegativity of `bijectionBottleneckDist dist` on any pseudometric space. -/
theorem bijectionBottleneckDist_dist_nonneg (P Q : ι → α) : 0 ≤ bijectionBottleneckDist dist P Q :=
  bijectionBottleneckDist_nonneg fun _ _ ↦ dist_nonneg

/-- Reflexivity of `bijectionBottleneckDist dist`. -/
@[simp]
theorem bijectionBottleneckDist_dist_self (P : ι → α) : bijectionBottleneckDist dist P P = 0 :=
  le_antisymm
    ((bijectionBottleneckDist_le_bijectionMatchingCost dist P P (Equiv.refl ι)).trans_eq
      (bijectionMatchingCost_dist_refl P))
    (bijectionBottleneckDist_dist_nonneg P P)

private lemma bijectionBottleneckDist_dist_comm_le (P Q : ι → α) :
    bijectionBottleneckDist dist P Q ≤ bijectionBottleneckDist dist Q P := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq dist Q P
  rw [← hσ, ← bijectionMatchingCost_dist_symm Q P σ]
  exact bijectionBottleneckDist_le_bijectionMatchingCost dist P Q σ.symm

/-- Symmetry of `bijectionBottleneckDist dist` on any pseudometric space. -/
theorem bijectionBottleneckDist_dist_comm (P Q : ι → α) :
    bijectionBottleneckDist dist P Q = bijectionBottleneckDist dist Q P :=
  le_antisymm (bijectionBottleneckDist_dist_comm_le P Q) (bijectionBottleneckDist_dist_comm_le Q P)

/-- Triangle inequality for `bijectionBottleneckDist dist` on any pseudometric space. -/
theorem bijectionBottleneckDist_dist_triangle (P Q R : ι → α) :
    bijectionBottleneckDist dist P R ≤
      bijectionBottleneckDist dist P Q + bijectionBottleneckDist dist Q R := by
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_bijectionMatchingCost_eq dist P Q
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_bijectionMatchingCost_eq dist Q R
  rw [← hσ₁, ← hσ₂]
  exact (bijectionBottleneckDist_le_bijectionMatchingCost dist P R (σ₁.trans σ₂)).trans
    (bijectionMatchingCost_dist_triangle P Q R σ₁ σ₂)

end MetricSpecialization

section MatchingPredicates

variable {ι ι₁ ι₂ ι₃ : Type*}

/-- Fixed-index planar bottleneck $\delta$-matching between $D_1, D_2 : \iota \to \mathbb{R} \times
\mathbb{R}$. -/
def IsBijectionMatched (D₁ D₂ : ι → ℝ × ℝ) (δ : ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ i : ι, dist (D₁ i) (D₂ (σ i)) ≤ δ

/-- Unfolding characterization of `IsBijectionMatched`. -/
@[grind =]
lemma isBijectionMatched_iff (D₁ D₂ : ι → ℝ × ℝ) (δ : ℝ) :
    IsBijectionMatched D₁ D₂ δ ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, dist (D₁ i) (D₂ (σ i)) ≤ δ := Iff.rfl

/-- On a finite nonempty index type $\iota$, `IsBijectionMatched D₁ D₂ δ` is equivalent to
`bijectionBottleneckDist dist D₁ D₂ ≤ δ`. -/
theorem isBijectionMatched_iff_bijectionBottleneckDist_le [Fintype ι] [Nonempty ι]
    (D₁ D₂ : ι → ℝ × ℝ) (δ : ℝ) :
    IsBijectionMatched D₁ D₂ δ ↔ bijectionBottleneckDist dist D₁ D₂ ≤ δ := by
  rw [bijectionBottleneckDist_le_iff, isBijectionMatched_iff]
  exact exists_congr fun σ ↦ (bijectionMatchingCost_le_iff dist D₁ D₂ σ δ).symm

/-- Reflexivity of `IsBijectionMatched` at threshold $0$. -/
lemma IsBijectionMatched.refl (D : ι → ℝ × ℝ) : IsBijectionMatched D D 0 :=
  ⟨Equiv.refl ι, fun _ ↦ by simp⟩

/-- Symmetry of `IsBijectionMatched`. -/
lemma IsBijectionMatched.symm {D₁ D₂ : ι → ℝ × ℝ} {δ : ℝ} (h : IsBijectionMatched D₁ D₂ δ) :
    IsBijectionMatched D₂ D₁ δ :=
  let ⟨σ, hσ⟩ := h; ⟨σ.symm, fun j ↦ by simpa [dist_comm] using hσ (σ.symm j)⟩

/-- Triangle inequality for `IsBijectionMatched` under composition of permutations. -/
lemma IsBijectionMatched.trans {D₁ D₂ D₃ : ι → ℝ × ℝ} {δ₁ δ₂ : ℝ}
    (h₁₂ : IsBijectionMatched D₁ D₂ δ₁) (h₂₃ : IsBijectionMatched D₂ D₃ δ₂) :
    IsBijectionMatched D₁ D₃ (δ₁ + δ₂) :=
  let ⟨σ₁, hσ₁⟩ := h₁₂
  let ⟨σ₂, hσ₂⟩ := h₂₃
  ⟨σ₁.trans σ₂, fun i ↦ (dist_triangle (D₁ i) (D₂ (σ₁ i)) (D₃ (σ₂ (σ₁ i)))).trans
    (add_le_add (hσ₁ i) (hσ₂ (σ₁ i)))⟩

/-- Threshold monotonicity of `IsBijectionMatched`. -/
lemma IsBijectionMatched.mono {D₁ D₂ : ι → ℝ × ℝ} {δ₁ δ₂ : ℝ}
    (h : IsBijectionMatched D₁ D₂ δ₁) (hδ : δ₁ ≤ δ₂) : IsBijectionMatched D₁ D₂ δ₂ :=
  let ⟨σ, hσ⟩ := h; ⟨σ, fun i ↦ (hσ i).trans hδ⟩

/-- Any `IsBijectionMatched` threshold on a nonempty index type is nonnegative. -/
lemma IsBijectionMatched.nonneg [Nonempty ι] {D₁ D₂ : ι → ℝ × ℝ} {δ : ℝ}
    (h : IsBijectionMatched D₁ D₂ δ) : 0 ≤ δ :=
  let ⟨_, hσ⟩ := h; let ⟨i₀⟩ := ‹Nonempty ι›; dist_nonneg.trans (hσ i₀)

/-- Fixed-index $1$-dimensional bottleneck $\varepsilon$-matching between $P_1, P_2 : \iota \to
\mathbb{R}$. -/
def IsLifespanMatched (P₁ P₂ : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ i : ι, |P₁ i - P₂ (σ i)| ≤ ε

/-- Unfolding characterization of `IsLifespanMatched`. -/
@[grind =]
lemma isLifespanMatched_iff (P₁ P₂ : ι → ℝ) (ε : ℝ) :
    IsLifespanMatched P₁ P₂ ε ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, |P₁ i - P₂ (σ i)| ≤ ε := Iff.rfl

/-- Reflexivity of `IsLifespanMatched` at threshold $0$. -/
lemma IsLifespanMatched.refl (P : ι → ℝ) : IsLifespanMatched P P 0 :=
  ⟨Equiv.refl ι, fun _ ↦ by simp⟩

/-- Symmetry of `IsLifespanMatched`. -/
lemma IsLifespanMatched.symm {P₁ P₂ : ι → ℝ} {ε : ℝ} (h : IsLifespanMatched P₁ P₂ ε) :
    IsLifespanMatched P₂ P₁ ε :=
  let ⟨σ, hσ⟩ := h; ⟨σ.symm, fun j ↦ by simpa [abs_sub_comm] using hσ (σ.symm j)⟩

/-- Triangle inequality for `IsLifespanMatched`. -/
lemma IsLifespanMatched.trans {P₁ P₂ P₃ : ι → ℝ} {ε₁ ε₂ : ℝ}
    (h₁₂ : IsLifespanMatched P₁ P₂ ε₁) (h₂₃ : IsLifespanMatched P₂ P₃ ε₂) :
    IsLifespanMatched P₁ P₃ (ε₁ + ε₂) :=
  let ⟨σ₁, hσ₁⟩ := h₁₂
  let ⟨σ₂, hσ₂⟩ := h₂₃
  ⟨σ₁.trans σ₂, fun i ↦ (abs_sub_le (P₁ i) (P₂ (σ₁ i)) (P₃ (σ₂ (σ₁ i)))).trans
    (add_le_add (hσ₁ i) (hσ₂ (σ₁ i)))⟩

/-- Threshold monotonicity of `IsLifespanMatched`. -/
lemma IsLifespanMatched.mono {P₁ P₂ : ι → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsLifespanMatched P₁ P₂ ε₁) (hε : ε₁ ≤ ε₂) : IsLifespanMatched P₁ P₂ ε₂ :=
  let ⟨σ, hσ⟩ := h; ⟨σ, fun i ↦ (hσ i).trans hε⟩

/-- Any `IsLifespanMatched` threshold on a nonempty index type is nonnegative. -/
lemma IsLifespanMatched.nonneg [Nonempty ι] {P₁ P₂ : ι → ℝ} {ε : ℝ}
    (h : IsLifespanMatched P₁ P₂ ε) : 0 ≤ ε :=
  let ⟨σ, hσ⟩ := h; let ⟨i₀⟩ := ‹Nonempty ι›; (abs_nonneg (P₁ i₀ - P₂ (σ i₀))).trans (hσ i₀)

/-- Planar $\delta$-matching induces $2\delta$-matching of `persistenceLifespan` families. -/
theorem IsBijectionMatched.lifespanMatched_two_mul {D₁ D₂ : ι → ℝ × ℝ} {δ : ℝ}
    (h : IsBijectionMatched D₁ D₂ δ) :
    IsLifespanMatched (persistenceLifespan ∘ D₁) (persistenceLifespan ∘ D₂) (2 * δ) :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, fun i ↦ (abs_persistenceLifespan_sub_le (D₁ i) (D₂ (σ i))).trans
    (mul_le_mul_of_nonneg_left (hσ i) zero_le_two)⟩

/-- Planar $\delta$-matching induces $\delta$-matching of `diagSignedDist` families. -/
theorem IsBijectionMatched.lifespanMatched_diagSignedDist {D₁ D₂ : ι → ℝ × ℝ} {δ : ℝ}
    (h : IsBijectionMatched D₁ D₂ δ) :
    IsLifespanMatched (diagSignedDist ∘ D₁) (diagSignedDist ∘ D₂) δ :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, fun i ↦ (abs_diagSignedDist_sub_le (D₁ i) (D₂ (σ i))).trans (hσ i)⟩

/-- Diagonal-padded bottleneck $\delta$-matching between planar persistence diagrams
$D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and $D_2 : \iota_2 \to \mathbb{R} \times
\mathbb{R}$ via a partial equivalence $m : \iota_1 \simeq. \iota_2$. -/
def IsDiagBottleneckMatched (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ m : ι₁ ≃. ι₂,
    (∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ) ∧
    (∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ) ∧
    (∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ)

/-- Unfolding characterization of `IsDiagBottleneckMatched`. -/
@[grind =]
lemma isDiagBottleneckMatched_iff (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    IsDiagBottleneckMatched D₁ D₂ δ ↔
      0 ≤ δ ∧ ∃ m : ι₁ ≃. ι₂,
        (∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ) ∧
        (∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ) ∧
        (∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) := Iff.rfl

/-- Nonnegativity of any diagonal-padded bottleneck matching threshold. -/
lemma IsDiagBottleneckMatched.nonneg {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ}
    (h : IsDiagBottleneckMatched D₁ D₂ δ) : 0 ≤ δ := h.1

/-- Reflexivity of `IsDiagBottleneckMatched` with threshold $0$. -/
lemma IsDiagBottleneckMatched.refl (D : ι → ℝ × ℝ) : IsDiagBottleneckMatched D D 0 :=
  ⟨le_rfl, PEquiv.refl ι, by rintro i _ ⟨rfl⟩; simp, by simp, by simp⟩

/-- Symmetry of `IsDiagBottleneckMatched` across arbitrary index types $\iota_1$ and $\iota_2$. -/
lemma IsDiagBottleneckMatched.symm {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ}
    (h : IsDiagBottleneckMatched D₁ D₂ δ) : IsDiagBottleneckMatched D₂ D₁ δ := by
  rcases h with ⟨hδ, m, hpair, hleft, hright⟩
  exact ⟨hδ, m.symm,
    fun j i hji ↦ dist_comm (D₂ j) (D₁ i) ▸ hpair i j ((PEquiv.eq_some_iff m).mp hji),
    hright, by simpa using hleft⟩

/-- Triangle inequality for `IsDiagBottleneckMatched` across arbitrary index types
$\iota_1, \iota_2, \iota_3$ via `PEquiv.trans` and `dist_diagonalProj_le_of_mem_diagonal`. -/
theorem IsDiagBottleneckMatched.trans {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {D₃ : ι₃ → ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (h₁₂ : IsDiagBottleneckMatched D₁ D₂ δ₁) (h₂₃ : IsDiagBottleneckMatched D₂ D₃ δ₂) :
    IsDiagBottleneckMatched D₁ D₃ (δ₁ + δ₂) := by
  rcases h₁₂ with ⟨hδ₁, m₁₂, hpair₁₂, hleft₁₂, hright₁₂⟩
  rcases h₂₃ with ⟨hδ₂, m₂₃, hpair₂₃, hleft₂₃, hright₂₃⟩
  refine ⟨add_nonneg hδ₁ hδ₂, m₁₂.trans m₂₃, ?_, ?_, ?_⟩
  · intro i k hik
    rcases (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp hik with ⟨j, hij, hjk⟩
    exact (dist_triangle (D₁ i) (D₂ j) (D₃ k)).trans
      (add_le_add (hpair₁₂ i j hij) (hpair₂₃ j k hjk))
  · intro i hi
    rcases hopt : m₁₂ i with _ | j
    · linarith [hleft₁₂ i hopt]
    · have hjnone : m₂₃ j = none := by
        rcases h₂₃opt : m₂₃ j with _ | k
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, hopt, h₂₃opt⟩) (by simp [hi])
      linarith [dist_diagonalProj_le_of_mem_diagonal (D₁ i) (diagonalProj_mem_diagonal (D₂ j)),
        dist_triangle (D₁ i) (D₂ j) (diagonalProj (D₂ j)), hpair₁₂ i j hopt, hleft₂₃ j hjnone]
  · intro k hk
    rw [PEquiv.symm_trans_rev] at hk
    rcases hopt : m₂₃.symm k with _ | j
    · linarith [hright₂₃ k hopt]
    · have hjnone : m₁₂.symm j = none := by
        rcases h₁₂opt : m₁₂.symm j with _ | i
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, hopt, h₁₂opt⟩)
            (by simp [hk])
      have hkj : dist (D₃ k) (D₂ j) ≤ δ₂ :=
        dist_comm (D₃ k) (D₂ j) ▸ hpair₂₃ j k ((PEquiv.eq_some_iff m₂₃).mp hopt)
      linarith [dist_diagonalProj_le_of_mem_diagonal (D₃ k) (diagonalProj_mem_diagonal (D₂ j)),
        dist_triangle (D₃ k) (D₂ j) (diagonalProj (D₂ j)), hkj, hright₁₂ j hjnone]

/-- Threshold monotonicity of `IsDiagBottleneckMatched`. -/
lemma IsDiagBottleneckMatched.mono {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ₁ δ₂ : ℝ}
    (h : IsDiagBottleneckMatched D₁ D₂ δ₁) (hδ : δ₁ ≤ δ₂) : IsDiagBottleneckMatched D₁ D₂ δ₂ :=
  let ⟨hδ₁, m, hpair, hleft, hright⟩ := h
  ⟨hδ₁.trans hδ, m, fun i j hij ↦ (hpair i j hij).trans hδ,
    fun i hi ↦ (hleft i hi).trans hδ, fun j hj ↦ (hright j hj).trans hδ⟩

/-- Every fixed-index bijection $\delta$-matching with $\delta \ge 0$ induces a diagonal-padded
bottleneck $\delta$-matching via `Equiv.toPEquiv`. -/
theorem IsBijectionMatched.isDiagBottleneckMatched {D₁ D₂ : ι → ℝ × ℝ} {δ : ℝ}
    (h : IsBijectionMatched D₁ D₂ δ) (hδ : 0 ≤ δ) : IsDiagBottleneckMatched D₁ D₂ δ :=
  let ⟨σ, hσ⟩ := h
  ⟨hδ, σ.toPEquiv, by rintro i _ ⟨rfl⟩; exact hσ i, by simp, fun j hj ↦ by
    rw [← Equiv.toPEquiv_symm] at hj; simp at hj⟩

/-- Diagrams whose bars all lie within planar $L^\infty$ distance $\delta \ge 0$ of the diagonal are
diagonal-padded bottleneck $\delta$-matched via `⊥`. -/
theorem isDiagBottleneckMatched_of_forall_dist_diagonalProj_le
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ∀ i : ι₁, dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ)
    (h₂ : ∀ j : ι₂, dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) :
    IsDiagBottleneckMatched D₁ D₂ δ :=
  ⟨hδ, ⊥, by simp, fun i _ ↦ h₁ i, fun j _ ↦ h₂ j⟩

end MatchingPredicates

/-- Single-point diagrams `(0, 4)` and `(0, 0)` on `Fin 1` are diagonal-padded `2`-matched via the
empty partial equivalence `⊥`. -/
theorem isDiagBottleneckMatched_zero_four_zero_zero_two :
    IsDiagBottleneckMatched (fun _ : Fin 1 ↦ ((0 : ℝ), 4)) (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) 2 :=
  isDiagBottleneckMatched_of_forall_dist_diagonalProj_le zero_le_two
    (fun _ ↦ by rw [dist_diagonalProj]; norm_num)
    (fun _ ↦ by rw [dist_diagonalProj]; norm_num)

/-- Single-point diagrams `(0, 4)` and `(0, 0)` on `Fin 1` are not diagonal-padded `1`-matched. -/
theorem not_isDiagBottleneckMatched_zero_four_zero_zero_one :
    ¬ IsDiagBottleneckMatched (fun _ : Fin 1 ↦ ((0 : ℝ), 4)) (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) 1 := by
  rintro ⟨_, m, hpair, hleft, _⟩
  rcases hopt : m 0 with _ | j
  · have h := hleft 0 hopt
    rw [dist_diagonalProj] at h
    norm_num at h
  · have h := hpair 0 j hopt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
    norm_num at h

example : IsBijectionMatched (![(0, 2), (5, 8)] : Fin 2 → ℝ × ℝ)
    (![(5, 8), (0, 2)] : Fin 2 → ℝ × ℝ) 0 :=
  ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> simp⟩

example : ¬ IsBijectionMatched (![(0, 2), (5, 8)] : Fin 2 → ℝ × ℝ)
    (![(0, 1), (5, 7)] : Fin 2 → ℝ × ℝ) 0 := by
  rintro ⟨σ, hσ⟩; have h := hσ 0; generalize σ 0 = j at h
  fin_cases j <;> (rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h; norm_num at h)

example : IsLifespanMatched (persistenceLifespan ∘ (![(0, 2), (5, 8)] : Fin 2 → ℝ × ℝ))
    (persistenceLifespan ∘ (![(5, 8), (0, 2)] : Fin 2 → ℝ × ℝ)) 0 := by
  simpa using IsBijectionMatched.lifespanMatched_two_mul
    (D₁ := (![(0, 2), (5, 8)] : Fin 2 → ℝ × ℝ)) (D₂ := (![(5, 8), (0, 2)] : Fin 2 → ℝ × ℝ))
    (δ := 0) ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> simp⟩

example : ¬ IsLifespanMatched (![(2 : ℝ), 5] : Fin 2 → ℝ) (![(1 : ℝ), 3] : Fin 2 → ℝ) 0 := by
  rintro ⟨σ, hσ⟩; have h := hσ 0; generalize σ 0 = j at h; fin_cases j <;> norm_num at h

example : IsDiagBottleneckMatched (![(0, 4), (5, 9)] : Fin 2 → ℝ × ℝ)
    (![(0, 4), (5, 9), (1, 2)] : Fin 3 → ℝ × ℝ) (1 / 2) := by
  let m : Fin 2 ≃. Fin 3 :=
    { toFun := fun i ↦ if i = 0 then some 0 else some 1
      invFun := fun j ↦ if j = 0 then some 0 else if j = 1 then some 1 else none
      inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }
  refine ⟨by norm_num, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢
  · fin_cases i <;> simp [m] at hi
  · fin_cases j
    · simp [m, PEquiv.symm] at hj
    · simp [m, PEquiv.symm] at hj
    · rw [dist_diagonalProj]; norm_num

example : ¬ IsDiagBottleneckMatched (![(0, 4), (5, 9)] : Fin 2 → ℝ × ℝ)
    (![(0, 1), (2, 3)] : Fin 2 → ℝ × ℝ) 1 := by
  rintro ⟨_, m, hpair, hleft, _⟩
  rcases hopt : m 0 with _ | j
  · have h := hleft 0 hopt; rw [dist_diagonalProj] at h; norm_num at h
  · have h := hpair 0 j hopt
    fin_cases j <;> (rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h; norm_num at h)

end AlgebraicTopology
