module

public import PaperLib.Combinatorics.Discrepancy.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Combinatorial Set-System, Subset, and Hereditary Discrepancy

This module develops partial sign vectors, subset-supported sign vectors, combinatorial set-system
discrepancy, subset discrepancy, hereditary discrepancy, and iterated partial-to-full coloring
combinators over general index types.

1. **Partial and subset-supported sign vectors (`Discrepancy.IsPartialSignVector`,
   `Discrepancy.IsSignVectorOn`, `Discrepancy.extendFromSet`)**: coordinatewise characterizations in
   $\{-1, 0, 1\}$, $\ell_1$-mass as support cardinality, disjoint-support addition, half-differences
   $\frac{1}{2}(\varepsilon_1 - \varepsilon_2)$ of two sign vectors, finite pairwise-disjoint sums
   of subset sign vectors, and default-value extension from a subset $X \subseteq \alpha$.
2. **Set-system, subset, and hereditary discrepancy (`Discrepancy.HasSetDiscrepancyAtMost`,
   `Discrepancy.setDiscrepancy`, `Discrepancy.HasSubsetDiscrepancyAtMost`,
   `Discrepancy.subsetDiscrepancy`, `Discrepancy.hereditaryDiscrepancy`)**: equivalent formulations
   via restricted global sign vectors and subset-supported sign vectors, `Finset` intersection
   bridges, unconditional infimum attainment on `[Finite α]`, monotonicity under family inclusion,
   full-universe specialization $\mathrm{disc}(X = \alpha, \mathcal{A}) = \mathrm{disc}(\mathcal{A})
   \le \mathrm{herdisc}(\mathcal{A})$, and concrete witnesses on $\mathrm{Fin}\,2$.
3. **Iterated partial-to-full coloring combinators
   (`Discrepancy.hasSubsetDiscrepancyAtMost_of_partial_coloring`,
   `Discrepancy.hasSubsetDiscrepancyAtMost_of_partial_coloring_threshold`)**: strong induction on
   $|X|$ converting constant-fraction partial colorings on arbitrary nonempty subsets $Y \subseteq
   X$ into full $\pm 1$ colorings on $X$ with geometrically decaying uncolored sizes (with or
   without a small-subset base threshold $M$).

## Main declarations

- `Discrepancy.IsPartialSignVector`, `Discrepancy.IsSignVectorOn`, `Discrepancy.extendFromSet`:
  partial sign vectors in $\{-1, 0, 1\}^\alpha$, subset-supported sign vectors on $X \subseteq
  \alpha$, and extension outside $X$.
- `Discrepancy.IsSignVector.isPartialSignVector_half_sub`,
  `Discrepancy.IsSignVector.abs_half_sub_eq_one_iff_ne`,
  `Discrepancy.IsSignVectorOn.sum_of_pairwiseDisjoint`: half-difference partial colorings and
  disjoint-partition gluing of subset sign vectors.
- `Discrepancy.HasSetDiscrepancyAtMost`, `Discrepancy.setDiscrepancy`,
  `Discrepancy.HasSubsetDiscrepancyAtMost`, `Discrepancy.subsetDiscrepancy`,
  `Discrepancy.hereditaryDiscrepancy`: combinatorial discrepancy, subset discrepancy, and
  hereditary discrepancy of a set family $\mathcal{A} \subseteq \mathrm{Finset}\,\alpha$.
- `Discrepancy.hasSetDiscrepancyAtMost_setDiscrepancy`,
  `Discrepancy.hasSubsetDiscrepancyAtMost_subsetDiscrepancy`, `Discrepancy.subsetDiscrepancy_univ`,
  `Discrepancy.setDiscrepancy_le_hereditaryDiscrepancy`, `Discrepancy.hereditaryDiscrepancy_le_iff`:
  finite-choice attainment, full-set reduction, and supremum characterization.
- `Discrepancy.hasSubsetDiscrepancyAtMost_of_partial_coloring`,
  `Discrepancy.hasSubsetDiscrepancyAtMost_of_partial_coloring_threshold`: iterated partial-coloring
  upgrading theorems.

## References

* Jacob Fox, Max Wenqiang Xu, Yunkun Zhou, *Discrepancy in modular arithmetic progressions*,
  arXiv:2104.03929 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Partial Sign Vectors, Subset Sign Vectors, and Set Extensions -/

section PartialSignVectors

variable {α β : Type*}

/-- A real vector $\chi : \alpha \to \mathbb{R}$ is a partial sign vector (or partial coloring) if
every coordinate belongs to $\{1, 0, -1\}$. -/
def IsPartialSignVector (χ : α → ℝ) : Prop :=
  ∀ j, χ j = 1 ∨ χ j = 0 ∨ χ j = -1

/-- Explicit definitional formula for `Discrepancy.IsPartialSignVector`. -/
lemma isPartialSignVector_def (χ : α → ℝ) :
    IsPartialSignVector χ = (∀ j, χ j = 1 ∨ χ j = 0 ∨ χ j = -1) := rfl

/-- Pointwise characterization of `Discrepancy.IsPartialSignVector`. -/
@[simp, grind =] lemma isPartialSignVector_iff {χ : α → ℝ} :
    IsPartialSignVector χ ↔ ∀ j, χ j = 1 ∨ χ j = 0 ∨ χ j = -1 := Iff.rfl

/-- Every full sign vector in $\{-1, 1\}^\alpha$ is a partial sign vector. -/
lemma IsSignVector.isPartialSignVector {ε : α → ℝ} (hε : IsSignVector ε) :
    IsPartialSignVector ε := fun j ↦ by
  rcases hε j with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

variable (α) in
/-- The identically zero vector on $\alpha$ is a partial sign vector. -/
lemma isPartialSignVector_zero : IsPartialSignVector (0 : α → ℝ) :=
  fun _ ↦ Or.inr (Or.inl rfl)

/-- Negating a partial sign vector produces a partial sign vector. -/
lemma IsPartialSignVector.neg {χ : α → ℝ} (hχ : IsPartialSignVector χ) :
    IsPartialSignVector (-χ) := fun j ↦ by
  rcases hχ j with h | h | h <;> simp [h]

/-- Negating a vector preserves `Discrepancy.IsPartialSignVector`. -/
lemma isPartialSignVector_neg_iff {χ : α → ℝ} :
    IsPartialSignVector (-χ) ↔ IsPartialSignVector χ :=
  ⟨fun h ↦ neg_neg χ ▸ h.neg, IsPartialSignVector.neg⟩

/-- Precomposing a partial sign vector with any map preserves `Discrepancy.IsPartialSignVector`. -/
lemma IsPartialSignVector.comp {χ : β → ℝ} (hχ : IsPartialSignVector χ) (f : α → β) :
    IsPartialSignVector (χ ∘ f) := fun a ↦ hχ (f a)

/-- Every coordinate of a partial sign vector has absolute value $1$ or $0$. -/
lemma IsPartialSignVector.abs_eq_one_or_zero {χ : α → ℝ} (hχ : IsPartialSignVector χ) (j : α) :
    |χ j| = 1 ∨ |χ j| = 0 := by
  rcases hχ j with h | h | h <;> simp [h]

/-- A real vector is a partial sign vector if and only if every coordinate has absolute value $1$
or $0$. -/
lemma isPartialSignVector_iff_abs_eq_one_or_zero {χ : α → ℝ} :
    IsPartialSignVector χ ↔ ∀ j, |χ j| = 1 ∨ |χ j| = 0 := by
  refine ⟨fun h j ↦ h.abs_eq_one_or_zero j, fun h j ↦ ?_⟩
  rcases h j with hj | hj
  · rcases (abs_eq zero_le_one).mp hj with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr (Or.inr hm1)
  · exact Or.inr (Or.inl (abs_eq_zero.mp hj))

/-- Every coordinate of a partial sign vector squares to $1$ or $0$. -/
lemma IsPartialSignVector.sq_eq_one_or_zero {χ : α → ℝ} (hχ : IsPartialSignVector χ) (j : α) :
    (χ j) ^ 2 = 1 ∨ (χ j) ^ 2 = 0 := by
  rcases hχ j with h | h | h <;> simp [h]

/-- Every coordinate of a partial sign vector has absolute value at most $1$. -/
lemma IsPartialSignVector.abs_le_one {χ : α → ℝ} (hχ : IsPartialSignVector χ) (j : α) :
    |χ j| ≤ 1 := by
  rcases hχ.abs_eq_one_or_zero j with h | h <;> linarith

/-- Every partial sign vector lies in the hypercube $[-1, 1]^\alpha$. -/
lemma IsPartialSignVector.mem_Icc_neg_one_one {χ : α → ℝ} (hχ : IsPartialSignVector χ) :
    χ ∈ Set.Icc (-1 : α → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun j ↦ (abs_le.mp (hχ.abs_le_one j)).1,
    fun j ↦ (abs_le.mp (hχ.abs_le_one j)).2⟩

/-- Over any finite set $S$ and decidable predicate for $\chi_x \ne 0$, the $\ell_1$-mass
$\sum_{x \in S} |\chi_x|$ of a partial sign vector equals the cardinality of $\{x \in S \mid
\chi_x \ne 0\}$. -/
lemma IsPartialSignVector.sum_abs_eq_card_filter {χ : α → ℝ} (hχ : IsPartialSignVector χ)
    (S : Finset α) [DecidablePred fun x ↦ χ x ≠ 0] :
    ∑ x ∈ S, |χ x| = ((S.filter fun x ↦ χ x ≠ 0).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases hχ x with h | h | h <;> simp [h]

/-- Adding two partial sign vectors with disjoint supports ($x \mapsto \chi_1(x) = 0 \vee
\chi_2(x) = 0$) yields a partial sign vector. -/
lemma IsPartialSignVector.add_of_disjoint_support {χ₁ χ₂ : α → ℝ}
    (h₁ : IsPartialSignVector χ₁) (h₂ : IsPartialSignVector χ₂)
    (hdisj : ∀ j, χ₁ j = 0 ∨ χ₂ j = 0) : IsPartialSignVector (χ₁ + χ₂) := fun j ↦ by
  rcases hdisj j with hj1 | hj2
  · simpa [Pi.add_apply, hj1] using h₂ j
  · simpa [Pi.add_apply, hj2] using h₁ j

/-- Half the difference $\frac{1}{2}(\varepsilon_1 - \varepsilon_2)$ of two sign vectors is a
partial sign vector. -/
lemma IsSignVector.isPartialSignVector_half_sub {ε₁ ε₂ : α → ℝ}
    (h₁ : IsSignVector ε₁) (h₂ : IsSignVector ε₂) :
    IsPartialSignVector (fun j ↦ (ε₁ j - ε₂ j) / 2) := fun j ↦ by
  rcases h₁ j with h1 | h1 <;> rcases h₂ j with h2 | h2 <;> norm_num [h1, h2]

/-- For two sign vectors $\varepsilon_1, \varepsilon_2$, $|\frac{1}{2}(\varepsilon_1(j) -
\varepsilon_2(j))| = 1$ if and only if $\varepsilon_1(j) \ne \varepsilon_2(j)$. -/
lemma IsSignVector.abs_half_sub_eq_one_iff_ne {ε₁ ε₂ : α → ℝ}
    (h₁ : IsSignVector ε₁) (h₂ : IsSignVector ε₂) (j : α) :
    |(ε₁ j - ε₂ j) / 2| = 1 ↔ ε₁ j ≠ ε₂ j := by
  rcases h₁ j with h1 | h1 <;> rcases h₂ j with h2 | h2 <;> norm_num [h1, h2]

/-- For two sign vectors $\varepsilon_1, \varepsilon_2$, $\frac{1}{2}(\varepsilon_1(j) -
\varepsilon_2(j)) \ne 0$ if and only if $\varepsilon_1(j) \ne \varepsilon_2(j)$. -/
lemma IsSignVector.half_sub_ne_zero_iff_ne {ε₁ ε₂ : α → ℝ}
    (j : α) : (ε₁ j - ε₂ j) / 2 ≠ 0 ↔ ε₁ j ≠ ε₂ j := by
  rw [div_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, two_ne_zero⟩⟩

/-- A real vector $\chi : \alpha \to \mathbb{R}$ is a sign vector supported on $X \subseteq \alpha$
if $\chi(x) \in \{1, -1\}$ for all $x \in X$ and $\chi(x) = 0$ for all $x \notin X$. -/
def IsSignVectorOn (X : Set α) (χ : α → ℝ) : Prop :=
  (∀ x ∈ X, χ x = 1 ∨ χ x = -1) ∧ ∀ x ∉ X, χ x = 0

/-- Explicit definitional formula for `Discrepancy.IsSignVectorOn`. -/
lemma isSignVectorOn_def (X : Set α) (χ : α → ℝ) :
    IsSignVectorOn X χ = ((∀ x ∈ X, χ x = 1 ∨ χ x = -1) ∧ ∀ x ∉ X, χ x = 0) := rfl

/-- Pointwise characterization of `Discrepancy.IsSignVectorOn`. -/
@[simp, grind =] lemma isSignVectorOn_iff {X : Set α} {χ : α → ℝ} :
    IsSignVectorOn X χ ↔ (∀ x ∈ X, χ x = 1 ∨ χ x = -1) ∧ ∀ x ∉ X, χ x = 0 := Iff.rfl

/-- Being a sign vector supported on `Set.univ` is equivalent to `Discrepancy.IsSignVector`. -/
lemma isSignVectorOn_univ_iff {χ : α → ℝ} :
    IsSignVectorOn Set.univ χ ↔ IsSignVector χ := by
  simp [IsSignVectorOn]

/-- Being a sign vector supported on `∅` is equivalent to vanishing identically. -/
lemma isSignVectorOn_empty_iff {χ : α → ℝ} :
    IsSignVectorOn (∅ : Set α) χ ↔ χ = 0 := by
  simp [IsSignVectorOn, funext_iff]

/-- Every sign vector supported on $X \subseteq \alpha$ is a partial sign vector. -/
lemma IsSignVectorOn.isPartialSignVector {X : Set α} {χ : α → ℝ} (hχ : IsSignVectorOn X χ) :
    IsPartialSignVector χ := fun x ↦ by
  by_cases hx : x ∈ X
  · rcases hχ.1 x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (hχ.2 x hx))

/-- Every coordinate of `IsSignVectorOn X χ` inside $X$ has absolute value $1$. -/
lemma IsSignVectorOn.abs_eq_one_of_mem {X : Set α} {χ : α → ℝ} (hχ : IsSignVectorOn X χ)
    {x : α} (hx : x ∈ X) : |χ x| = 1 := by
  rcases hχ.1 x hx with h | h <;> simp [h]

/-- Negating a subset sign vector preserves `Discrepancy.IsSignVectorOn`. -/
lemma IsSignVectorOn.neg {X : Set α} {χ : α → ℝ} (hχ : IsSignVectorOn X χ) :
    IsSignVectorOn X (-χ) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ by simp [hχ.2 x hx]⟩
  rcases hχ.1 x hx with h | h <;> simp [h]

/-- Summing subset sign vectors across a finite pairwise-disjoint family of sets produces a sign
vector supported on their union. -/
lemma IsSignVectorOn.sum_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {X : ι → Set α}
    {χ : ι → α → ℝ} (hdisj : (s : Set ι).PairwiseDisjoint X)
    (hχ : ∀ i ∈ s, IsSignVectorOn (X i) (χ i)) :
    IsSignVectorOn (⋃ i ∈ s, X i) (fun x ↦ ∑ i ∈ s, χ i x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp hx
    have hsum : ∑ i ∈ s, χ i x = χ i₀ x :=
      Finset.sum_eq_single i₀
        (fun i his hne ↦ (hχ i his).2 x fun hxi ↦
          Set.disjoint_left.mp (hdisj his hi₀ hne) hxi hxi₀)
        (fun hnot ↦ absurd hi₀ hnot)
    rw [hsum]
    exact (hχ i₀ hi₀).1 x hxi₀
  · dsimp only
    refine Finset.sum_eq_zero fun i hi ↦ (hχ i hi).2 x fun hxi ↦ hx ?_
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩

/-- Extends a function $\chi_0 : X \to \mathbb{R}$ defined on a subset $X \subseteq \alpha$ to all
of $\alpha$ by assigning the default value $v$ outside $X$. -/
noncomputable def extendFromSet (X : Set α) (χ₀ : X → ℝ) (v : ℝ) (x : α) : ℝ :=
  have := Classical.propDecidable (x ∈ X)
  if hx : x ∈ X then χ₀ ⟨x, hx⟩ else v

/-- Pointwise characterization of `Discrepancy.extendFromSet` under `[Decidable (x ∈ X)]`. -/
lemma extendFromSet_def (X : Set α) (χ₀ : X → ℝ) (v : ℝ) (x : α) [Decidable (x ∈ X)] :
    extendFromSet X χ₀ v x = if hx : x ∈ X then χ₀ ⟨x, hx⟩ else v := by
  dsimp [extendFromSet]; congr!

/-- Evaluation of `Discrepancy.extendFromSet` at a point $x \in X$. -/
@[simp, grind =] lemma extendFromSet_of_mem {X : Set α} (χ₀ : X → ℝ) (v : ℝ) {x : α} (hx : x ∈ X) :
    extendFromSet X χ₀ v x = χ₀ ⟨x, hx⟩ := by
  classical
  simp [extendFromSet_def, hx]

/-- Evaluation of `Discrepancy.extendFromSet` at a point $x \notin X$. -/
@[simp, grind =] lemma extendFromSet_of_notMem {X : Set α} (χ₀ : X → ℝ) (v : ℝ) {x : α}
    (hx : x ∉ X) : extendFromSet X χ₀ v x = v := by
  classical
  simp [extendFromSet_def, hx]

/-- Extending a sign vector on the subtype $X$ by $0$ outside $X$ yields `IsSignVectorOn X`. -/
lemma isSignVectorOn_extendFromSet_zero {X : Set α} {χ₀ : X → ℝ} (hχ₀ : IsSignVector χ₀) :
    IsSignVectorOn X (extendFromSet X χ₀ 0) :=
  ⟨fun x hx ↦ by simpa [hx] using hχ₀ ⟨x, hx⟩, fun x hx ↦ by simp [hx]⟩

/-- Extending a partial sign vector on the subtype $X$ by $0$ outside $X$ yields
`IsPartialSignVector`. -/
lemma isPartialSignVector_extendFromSet_zero {X : Set α} {χ₀ : X → ℝ}
    (hχ₀ : IsPartialSignVector χ₀) : IsPartialSignVector (extendFromSet X χ₀ 0) := fun x ↦ by
  by_cases hx : x ∈ X
  · simpa [hx] using hχ₀ ⟨x, hx⟩
  · simp [hx]

/-- Extending a sign vector on the subtype $X$ by $1$ outside $X$ yields a global sign vector on
$\alpha$. -/
lemma isSignVector_extendFromSet_one {X : Set α} {χ₀ : X → ℝ} (hχ₀ : IsSignVector χ₀) :
    IsSignVector (extendFromSet X χ₀ 1) := fun x ↦ by
  by_cases hx : x ∈ X
  · simpa [hx] using hχ₀ ⟨x, hx⟩
  · simp [hx]

/-- Every nontrivial index type admits a nonzero partial sign vector that is not a full sign
vector. -/
lemma exists_isPartialSignVector_not_isSignVector_ne_zero [Nontrivial α] :
    ∃ χ : α → ℝ, IsPartialSignVector χ ∧ ¬ IsSignVector χ ∧ χ ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  refine ⟨fun x ↦ if x = i then 1 else 0, fun x ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x = i <;> simp [hx]
  · have hj := h.abs_eq_one j
    simp [hij.symm] at hj
  · exact one_ne_zero (α := ℝ) (by simpa using congr_fun h i)

/-- On any nonempty index type, the constant vector $2$ is not a partial sign vector. -/
lemma not_isPartialSignVector_const_two [Nonempty α] :
    ¬ IsPartialSignVector (fun _ : α ↦ (2 : ℝ)) := by
  intro h
  have h1 := h.abs_le_one (Classical.arbitrary α)
  norm_num at h1

end PartialSignVectors

/-! ### Section 2: Set-System, Subset, and Hereditary Discrepancy -/

section SetDiscrepancy

variable {α : Type*}

/-- A family $\mathcal{A} \subseteq \mathrm{Finset}\,\alpha$ has combinatorial set discrepancy at
most $C$ if some global sign vector $\chi \in \{-1, 1\}^\alpha$ satisfies
$\bigl|\sum_{x \in A} \chi(x)\bigr| \le C$ for every $A \in \mathcal{A}$. -/
def HasSetDiscrepancyAtMost (𝒜 : Set (Finset α)) (C : ℝ) : Prop :=
  ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ C

/-- Explicit definitional formula for `Discrepancy.HasSetDiscrepancyAtMost`. -/
lemma hasSetDiscrepancyAtMost_def (𝒜 : Set (Finset α)) (C : ℝ) :
    HasSetDiscrepancyAtMost 𝒜 C = (∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ C) :=
  rfl

/-- Characterization of `Discrepancy.HasSetDiscrepancyAtMost`. -/
@[simp, grind =] lemma hasSetDiscrepancyAtMost_iff {𝒜 : Set (Finset α)} {C : ℝ} :
    HasSetDiscrepancyAtMost 𝒜 C ↔ ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ C :=
  Iff.rfl

/-- Optimal combinatorial discrepancy $\mathrm{disc}(\mathcal{A})$ of a family of finite subsets
$\mathcal{A} \subseteq \mathrm{Finset}\,\alpha$. -/
noncomputable def setDiscrepancy (𝒜 : Set (Finset α)) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ HasSetDiscrepancyAtMost 𝒜 C}

/-- Explicit definitional formula for `Discrepancy.setDiscrepancy`. -/
lemma setDiscrepancy_def (𝒜 : Set (Finset α)) :
    setDiscrepancy 𝒜 = sInf {C : ℝ | 0 ≤ C ∧ HasSetDiscrepancyAtMost 𝒜 C} := rfl

/-- A family $\mathcal{A} \subseteq \mathrm{Finset}\,\alpha$ has subset discrepancy at most $C$ on
$X \subseteq \alpha$ if some global sign vector $\chi \in \{-1, 1\}^\alpha$ has $X$-restricted sum
bounded by $C$ on every $A \in \mathcal{A}$. -/
def HasSubsetDiscrepancyAtMost (X : Set α) (𝒜 : Set (Finset α)) (C : ℝ) : Prop :=
  have := Classical.decPred (· ∈ X)
  ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, (if x ∈ X then χ x else 0)| ≤ C

/-- Explicit definitional formula for `Discrepancy.HasSubsetDiscrepancyAtMost`. -/
lemma hasSubsetDiscrepancyAtMost_def (X : Set α) (𝒜 : Set (Finset α)) (C : ℝ)
    [DecidablePred (· ∈ X)] :
    HasSubsetDiscrepancyAtMost X 𝒜 C ↔
      ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, (if x ∈ X then χ x else 0)| ≤ C := by
  dsimp [HasSubsetDiscrepancyAtMost]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  have hsum : (∑ x ∈ A, @ite ℝ (x ∈ X) (Classical.decPred (· ∈ X) x) (χ x) 0) =
      ∑ x ∈ A, (if x ∈ X then χ x else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by congr!
  rw [hsum]

/-- Classical characterization of `Discrepancy.HasSubsetDiscrepancyAtMost`. -/
@[simp, grind =] lemma hasSubsetDiscrepancyAtMost_iff {X : Set α} {𝒜 : Set (Finset α)} {C : ℝ}
    [DecidablePred (· ∈ X)] :
    HasSubsetDiscrepancyAtMost X 𝒜 C ↔
      ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, (if x ∈ X then χ x else 0)| ≤ C :=
  hasSubsetDiscrepancyAtMost_def X 𝒜 C

/-- Equivalence of `HasSubsetDiscrepancyAtMost X 𝒜 C` with the existence of a sign vector $\chi$
supported on $X$ (`IsSignVectorOn X χ`) satisfying $|\sum_{x \in A} \chi(x)| \le C$ for all
$A \in \mathcal{A}$. -/
lemma hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn {X : Set α} {𝒜 : Set (Finset α)}
    {C : ℝ} :
    HasSubsetDiscrepancyAtMost X 𝒜 C ↔
      ∃ χ : α → ℝ, IsSignVectorOn X χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ C := by
  classical
  rw [hasSubsetDiscrepancyAtMost_iff]
  constructor
  · rintro ⟨χ, hχ, hbound⟩
    refine ⟨fun x ↦ if x ∈ X then χ x else 0,
      ⟨fun x hx ↦ by simpa [hx] using hχ x, fun x hx ↦ by simp [hx]⟩, hbound⟩
  · rintro ⟨χ, hχ, hbound⟩
    refine ⟨extendFromSet X (fun x : X ↦ χ x) 1,
      isSignVector_extendFromSet_one fun x ↦ hχ.1 x.val x.property, fun A hA ↦ ?_⟩
    have hsum : ∑ x ∈ A, (if x ∈ X then extendFromSet X (fun y : X ↦ χ y) 1 x else 0) =
        ∑ x ∈ A, χ x := Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ X
      · simp [hx]
      · simp [hx, hχ.2 x hx]
    rw [hsum]
    exact hbound A hA

/-- For a finite subset $X : \mathrm{Finset}\,\alpha$ under `[DecidableEq α]`,
`HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 C` is equivalent to bounding $|\sum_{x \in A \cap X}
\chi(x)| \le C$ over global sign vectors $\chi$. -/
lemma hasSubsetDiscrepancyAtMost_finset_iff [DecidableEq α] {X : Finset α} {𝒜 : Set (Finset α)}
    {C : ℝ} :
    HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 C ↔
      ∃ χ : α → ℝ, IsSignVector χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A ∩ X, χ x| ≤ C := by
  rw [hasSubsetDiscrepancyAtMost_iff]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  have hsum : ∑ x ∈ A, (if x ∈ (X : Set α) then χ x else 0) = ∑ x ∈ A ∩ X, χ x := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp
  rw [hsum]

/-- For a finite subset $X : \mathrm{Finset}\,\alpha$ under `[DecidableEq α]`,
`HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 C` is equivalent to bounding $|\sum_{x \in A \cap X}
\chi(x)| \le C$ for a sign vector $\chi$ supported on $X$. -/
lemma hasSubsetDiscrepancyAtMost_finset_iff_exists_isSignVectorOn [DecidableEq α] {X : Finset α}
    {𝒜 : Set (Finset α)} {C : ℝ} :
    HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 C ↔
      ∃ χ : α → ℝ, IsSignVectorOn (X : Set α) χ ∧ ∀ A ∈ 𝒜, |∑ x ∈ A ∩ X, χ x| ≤ C := by
  rw [hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn]
  refine exists_congr fun χ ↦ and_congr_right fun hχ ↦ forall₂_congr fun A _ ↦ ?_
  have hsum : ∑ x ∈ A ∩ X, χ x = ∑ x ∈ A, χ x := by
    refine Finset.sum_subset Finset.inter_subset_left fun x hxA hxAX ↦ ?_
    have hxX : x ∉ (X : Set α) := fun hxX ↦ hxAX (Finset.mem_inter.mpr ⟨hxA, Finset.mem_coe.mp hxX⟩)
    exact hχ.2 x hxX
  rw [hsum]

/-- Subset discrepancy on `Set.univ` coincides with global set discrepancy. -/
lemma hasSubsetDiscrepancyAtMost_univ_iff {𝒜 : Set (Finset α)} {C : ℝ} :
    HasSubsetDiscrepancyAtMost (Set.univ : Set α) 𝒜 C ↔ HasSetDiscrepancyAtMost 𝒜 C := by
  rw [hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn]
  simp

/-- Optimal subset discrepancy $\mathrm{disc}(X, \mathcal{A})$ of $\mathcal{A}$ restricted to
$X \subseteq \alpha$. -/
noncomputable def subsetDiscrepancy (X : Set α) (𝒜 : Set (Finset α)) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ HasSubsetDiscrepancyAtMost X 𝒜 C}

/-- Explicit definitional formula for `Discrepancy.subsetDiscrepancy`. -/
lemma subsetDiscrepancy_def (X : Set α) (𝒜 : Set (Finset α)) :
    subsetDiscrepancy X 𝒜 = sInf {C : ℝ | 0 ≤ C ∧ HasSubsetDiscrepancyAtMost X 𝒜 C} := rfl

/-- Hereditary discrepancy $\mathrm{herdisc}(\mathcal{A}) = \sup_{X \subseteq \alpha}
\mathrm{disc}(X, \mathcal{A})$ of a set family $\mathcal{A} \subseteq \mathrm{Finset}\,\alpha$. -/
noncomputable def hereditaryDiscrepancy (𝒜 : Set (Finset α)) : ℝ :=
  sSup {D : ℝ | ∃ X : Set α, D = subsetDiscrepancy X 𝒜}

/-- Explicit definitional formula for `Discrepancy.hereditaryDiscrepancy`. -/
lemma hereditaryDiscrepancy_def (𝒜 : Set (Finset α)) :
    hereditaryDiscrepancy 𝒜 = sSup {D : ℝ | ∃ X : Set α, D = subsetDiscrepancy X 𝒜} := rfl

/-- Monotonicity of `HasSetDiscrepancyAtMost` in the bound and contravariance in the family. -/
lemma HasSetDiscrepancyAtMost.mono {𝒜₁ 𝒜₂ : Set (Finset α)} {C₁ C₂ : ℝ}
    (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hC : C₁ ≤ C₂) (h : HasSetDiscrepancyAtMost 𝒜₂ C₁) :
    HasSetDiscrepancyAtMost 𝒜₁ C₂ := by
  obtain ⟨χ, hχ, hbound⟩ := h
  exact ⟨χ, hχ, fun A hA ↦ (hbound A (h𝒜 hA)).trans hC⟩

/-- Monotonicity of `HasSubsetDiscrepancyAtMost` in the bound and contravariance in the family. -/
lemma HasSubsetDiscrepancyAtMost.mono {X : Set α} {𝒜₁ 𝒜₂ : Set (Finset α)} {C₁ C₂ : ℝ}
    (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hC : C₁ ≤ C₂) (h : HasSubsetDiscrepancyAtMost X 𝒜₂ C₁) :
    HasSubsetDiscrepancyAtMost X 𝒜₁ C₂ := by
  rw [hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn] at h ⊢
  obtain ⟨χ, hχ, hbound⟩ := h
  exact ⟨χ, hχ, fun A hA ↦ (hbound A (h𝒜 hA)).trans hC⟩

/-- Over a finite ground type `[Finite α]`, every family $\mathcal{A}$ trivially has subset
discrepancy at most $|\alpha|$ on every $X \subseteq \alpha$. -/
lemma hasSubsetDiscrepancyAtMost_nat_card [Finite α] (X : Set α) (𝒜 : Set (Finset α)) :
    HasSubsetDiscrepancyAtMost X 𝒜 (Nat.card α : ℝ) := by
  cases nonempty_fintype α
  classical
  rw [hasSubsetDiscrepancyAtMost_iff]
  refine ⟨fun _ ↦ 1, isSignVector_const_one α, fun A _ ↦ ?_⟩
  calc
    |∑ x ∈ A, (if x ∈ X then (1 : ℝ) else 0)|
      ≤ ∑ x ∈ A, |if x ∈ X then (1 : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    _ = (A.card : ℝ) := by simp
    _ ≤ (Fintype.card α : ℝ) := by exact_mod_cast A.card_le_univ
    _ = (Nat.card α : ℝ) := by simp [Nat.card_eq_fintype_card]

/-- Over a finite ground type `[Finite α]`, every family $\mathcal{A}$ trivially has set
discrepancy at most $|\alpha|$. -/
lemma hasSetDiscrepancyAtMost_nat_card [Finite α] (𝒜 : Set (Finset α)) :
    HasSetDiscrepancyAtMost 𝒜 (Nat.card α : ℝ) :=
  hasSubsetDiscrepancyAtMost_univ_iff.mp (hasSubsetDiscrepancyAtMost_nat_card Set.univ 𝒜)

/-- Nonnegativity of `setDiscrepancy 𝒜` (unconditionally for every ground type). -/
lemma setDiscrepancy_nonneg (𝒜 : Set (Finset α)) : 0 ≤ setDiscrepancy 𝒜 :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Nonnegativity of `subsetDiscrepancy X 𝒜` (unconditionally for every ground type). -/
lemma subsetDiscrepancy_nonneg (X : Set α) (𝒜 : Set (Finset α)) : 0 ≤ subsetDiscrepancy X 𝒜 :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Subset discrepancy on `Set.univ` equals `setDiscrepancy 𝒜`. -/
@[simp] lemma subsetDiscrepancy_univ (𝒜 : Set (Finset α)) :
    subsetDiscrepancy Set.univ 𝒜 = setDiscrepancy 𝒜 := by
  simp [subsetDiscrepancy_def, setDiscrepancy_def]

/-- Subset discrepancy on `∅` is identically $0$. -/
@[simp] lemma subsetDiscrepancy_empty (𝒜 : Set (Finset α)) :
    subsetDiscrepancy (∅ : Set α) 𝒜 = 0 := by
  refine le_antisymm ?_ (subsetDiscrepancy_nonneg ∅ 𝒜)
  refine csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨le_rfl, ?_⟩
  rw [hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn]
  exact ⟨0, isSignVectorOn_empty_iff.mpr rfl, fun _ _ ↦ by simp⟩

/-- Over `[Finite α]`, the infimum `subsetDiscrepancy X 𝒜` is attained. -/
theorem hasSubsetDiscrepancyAtMost_subsetDiscrepancy [Finite α] (X : Set α)
    (𝒜 : Set (Finset α)) : HasSubsetDiscrepancyAtMost X 𝒜 (subsetDiscrepancy X 𝒜) := by
  classical
  rw [hasSubsetDiscrepancyAtMost_iff]
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧ HasSubsetDiscrepancyAtMost X 𝒜 C}
  have hBdd : BddBelow S := ⟨0, fun _ hC ↦ hC.1⟩
  have hS : S.Nonempty := ⟨Nat.card α, Nat.cast_nonneg _, hasSubsetDiscrepancyAtMost_nat_card X 𝒜⟩
  obtain ⟨b, hb⟩ := exists_forall_le_sInf_of_finite
    (fun (b : α → Bool) (A : 𝒜) ↦ |∑ x ∈ A.val, (if x ∈ X then signVecOfBool b x else 0)|) hBdd hS
    fun C hC ↦ by
      obtain ⟨χ, hχ, hbound⟩ := (hasSubsetDiscrepancyAtMost_iff.mp hC.2)
      obtain ⟨b, rfl⟩ := exists_bool_eq_signVecOfBool hχ
      exact ⟨b, fun A ↦ hbound A.val A.property⟩
  exact ⟨signVecOfBool b, isSignVector_signVecOfBool b, fun A hA ↦ hb ⟨A, hA⟩⟩

/-- Over `[Finite α]`, the infimum `setDiscrepancy 𝒜` is attained. -/
theorem hasSetDiscrepancyAtMost_setDiscrepancy [Finite α] (𝒜 : Set (Finset α)) :
    HasSetDiscrepancyAtMost 𝒜 (setDiscrepancy 𝒜) := by
  rw [← subsetDiscrepancy_univ, ← hasSubsetDiscrepancyAtMost_univ_iff]
  exact hasSubsetDiscrepancyAtMost_subsetDiscrepancy Set.univ 𝒜

/-- Upper bound on `subsetDiscrepancy X 𝒜` from any nonnegative discrepancy witness. -/
lemma subsetDiscrepancy_le_of_hasSubsetDiscrepancyAtMost {X : Set α} {𝒜 : Set (Finset α)} {C : ℝ}
    (hC : 0 ≤ C) (h : HasSubsetDiscrepancyAtMost X 𝒜 C) : subsetDiscrepancy X 𝒜 ≤ C :=
  csInf_le ⟨0, fun _ hD ↦ hD.1⟩ ⟨hC, h⟩

/-- Upper bound on `setDiscrepancy 𝒜` from any nonnegative discrepancy witness. -/
lemma setDiscrepancy_le_of_hasSetDiscrepancyAtMost {𝒜 : Set (Finset α)} {C : ℝ}
    (hC : 0 ≤ C) (h : HasSetDiscrepancyAtMost 𝒜 C) : setDiscrepancy 𝒜 ≤ C :=
  csInf_le ⟨0, fun _ hD ↦ hD.1⟩ ⟨hC, h⟩

/-- Over `[Finite α]`, for $C \ge 0$, `subsetDiscrepancy X 𝒜 ≤ C` if and only if
`HasSubsetDiscrepancyAtMost X 𝒜 C`. -/
lemma subsetDiscrepancy_le_iff [Finite α] {X : Set α} {𝒜 : Set (Finset α)} {C : ℝ} (hC : 0 ≤ C) :
    subsetDiscrepancy X 𝒜 ≤ C ↔ HasSubsetDiscrepancyAtMost X 𝒜 C :=
  ⟨fun hle ↦ (hasSubsetDiscrepancyAtMost_subsetDiscrepancy X 𝒜).mono Set.Subset.rfl hle,
    subsetDiscrepancy_le_of_hasSubsetDiscrepancyAtMost hC⟩

/-- Over `[Finite α]`, for $C \ge 0$, `setDiscrepancy 𝒜 ≤ C` if and only if
`HasSetDiscrepancyAtMost 𝒜 C`. -/
lemma setDiscrepancy_le_iff [Finite α] {𝒜 : Set (Finset α)} {C : ℝ} (hC : 0 ≤ C) :
    setDiscrepancy 𝒜 ≤ C ↔ HasSetDiscrepancyAtMost 𝒜 C :=
  ⟨fun hle ↦ (hasSetDiscrepancyAtMost_setDiscrepancy 𝒜).mono Set.Subset.rfl hle,
    setDiscrepancy_le_of_hasSetDiscrepancyAtMost hC⟩

/-- Over `[Finite α]`, `subsetDiscrepancy X` is monotone under set-family inclusion. -/
lemma subsetDiscrepancy_mono [Finite α] (X : Set α) {𝒜₁ 𝒜₂ : Set (Finset α)} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) :
    subsetDiscrepancy X 𝒜₁ ≤ subsetDiscrepancy X 𝒜₂ :=
  subsetDiscrepancy_le_of_hasSubsetDiscrepancyAtMost (subsetDiscrepancy_nonneg X 𝒜₂)
    ((hasSubsetDiscrepancyAtMost_subsetDiscrepancy X 𝒜₂).mono h𝒜 le_rfl)

/-- Over `[Finite α]`, `setDiscrepancy` is monotone under set-family inclusion. -/
lemma setDiscrepancy_mono [Finite α] {𝒜₁ 𝒜₂ : Set (Finset α)} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) :
    setDiscrepancy 𝒜₁ ≤ setDiscrepancy 𝒜₂ := by
  simpa only [← subsetDiscrepancy_univ] using subsetDiscrepancy_mono Set.univ h𝒜

private lemma bddAbove_range_subsetDiscrepancy [Finite α] (𝒜 : Set (Finset α)) :
    BddAbove {D : ℝ | ∃ X : Set α, D = subsetDiscrepancy X 𝒜} := by
  refine ⟨Nat.card α, ?_⟩
  rintro D ⟨X, rfl⟩
  exact subsetDiscrepancy_le_of_hasSubsetDiscrepancyAtMost (Nat.cast_nonneg _)
    (hasSubsetDiscrepancyAtMost_nat_card X 𝒜)

/-- Over `[Finite α]`, every subset discrepancy `subsetDiscrepancy X 𝒜` is bounded above by
`hereditaryDiscrepancy 𝒜`. -/
lemma subsetDiscrepancy_le_hereditaryDiscrepancy [Finite α] (X : Set α) (𝒜 : Set (Finset α)) :
    subsetDiscrepancy X 𝒜 ≤ hereditaryDiscrepancy 𝒜 :=
  le_csSup (bddAbove_range_subsetDiscrepancy 𝒜) ⟨X, rfl⟩

/-- Over `[Finite α]`, global set discrepancy is bounded above by hereditary discrepancy:
$\mathrm{disc}(\mathcal{A}) \le \mathrm{herdisc}(\mathcal{A})$. -/
lemma setDiscrepancy_le_hereditaryDiscrepancy [Finite α] (𝒜 : Set (Finset α)) :
    setDiscrepancy 𝒜 ≤ hereditaryDiscrepancy 𝒜 := by
  rw [← subsetDiscrepancy_univ]
  exact subsetDiscrepancy_le_hereditaryDiscrepancy Set.univ 𝒜

/-- Nonnegativity of `hereditaryDiscrepancy 𝒜` over `[Finite α]`. -/
lemma hereditaryDiscrepancy_nonneg [Finite α] (𝒜 : Set (Finset α)) :
    0 ≤ hereditaryDiscrepancy 𝒜 :=
  (setDiscrepancy_nonneg 𝒜).trans (setDiscrepancy_le_hereditaryDiscrepancy 𝒜)

/-- Over `[Finite α]`, `hereditaryDiscrepancy 𝒜 ≤ C` if and only if `subsetDiscrepancy X 𝒜 ≤ C`
for every subset $X \subseteq \alpha$. -/
lemma hereditaryDiscrepancy_le_iff [Finite α] {𝒜 : Set (Finset α)} {C : ℝ} :
    hereditaryDiscrepancy 𝒜 ≤ C ↔ ∀ X : Set α, subsetDiscrepancy X 𝒜 ≤ C := by
  rw [hereditaryDiscrepancy_def, csSup_le_iff (bddAbove_range_subsetDiscrepancy 𝒜) ⟨0, ∅, by simp⟩]
  exact ⟨fun h X ↦ h _ ⟨X, rfl⟩, fun h D ⟨X, hX⟩ ↦ hX ▸ h X⟩

/-- Over `[Finite α]`, `hereditaryDiscrepancy` is monotone under set-family inclusion. -/
lemma hereditaryDiscrepancy_mono [Finite α] {𝒜₁ 𝒜₂ : Set (Finset α)} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) :
    hereditaryDiscrepancy 𝒜₁ ≤ hereditaryDiscrepancy 𝒜₂ :=
  hereditaryDiscrepancy_le_iff.mpr fun X ↦
    (subsetDiscrepancy_mono X h𝒜).trans (subsetDiscrepancy_le_hereditaryDiscrepancy X 𝒜₂)

/-- Non-tautology witness on $\mathrm{Fin}\,2$: the family of all subsets of $\mathrm{Fin}\,2$ does
not have set discrepancy at most $1/2$. -/
lemma not_hasSetDiscrepancyAtMost_half_univ_fin_two :
    ¬ HasSetDiscrepancyAtMost (Set.univ : Set (Finset (Fin 2))) (1 / 2) := by
  rintro ⟨χ, hχ, hbound⟩
  have h0 := hbound {0} (Set.mem_univ _)
  rw [Finset.sum_singleton, hχ.abs_eq_one 0] at h0
  norm_num at h0

/-- Exact computation witness on $\mathrm{Fin}\,2$: the family of all subsets of $\mathrm{Fin}\,2$
has combinatorial discrepancy $1$. -/
lemma setDiscrepancy_univ_fin_two :
    setDiscrepancy (Set.univ : Set (Finset (Fin 2))) = 1 := by
  refine le_antisymm ?_ ?_
  · refine setDiscrepancy_le_of_hasSetDiscrepancyAtMost zero_le_one ?_
    refine ⟨fun i ↦ if i = 0 then 1 else -1, fun i ↦ by fin_cases i <;> simp, fun A _ ↦ ?_⟩
    fin_cases A <;> norm_num
  · by_contra! hlt
    obtain ⟨χ, hχ, hbound⟩ := hasSetDiscrepancyAtMost_setDiscrepancy
      (Set.univ : Set (Finset (Fin 2)))
    have h0 := hbound {0} (Set.mem_univ _)
    rw [Finset.sum_singleton, hχ.abs_eq_one 0] at h0
    linarith

end SetDiscrepancy

/-! ### Section 3: Iterated Partial-to-Full Coloring Combinators -/

section IteratedPartialColoring

variable {α : Type*}

/-- Strong-induction partial-to-full coloring upgrade: if $0 < \gamma$, $\delta : \mathbb{N} \to
\mathbb{R}$, and every nonempty finite subset $Y \subseteq X$ admits a partial sign
vector $\chi$ supported on $Y$ coloring at least $\gamma |Y|$ elements of $Y$ with discrepancy at
most $\delta(|Y|)$ over $\mathcal{A}$, then $X$ admits a full subset sign vector `IsSignVectorOn
(X : Set α) χ` decomposed across $k$ geometric stages of sizes $m_0, \dots, m_{k-1} \ge 1$ with
$m_0 \le |X|$, $m_{j+1} \le (1 - \gamma) m_j$, and discrepancy at most $\sum_{j < k} \delta(m_j)$.
-/
theorem exists_isSignVectorOn_of_partial_coloring {X : Finset α} {𝒜 : Set (Finset α)}
    {γ : ℝ} (hγ : 0 < γ) {δ : ℕ → ℝ}
    (hstep : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ x ∉ Y, χ x = 0) ∧
        γ * (Y.card : ℝ) ≤ ∑ x ∈ Y, |χ x| ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ δ Y.card) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ X.card) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ = X.card) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      IsSignVectorOn (X : Set α) χ ∧
      ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ ∑ j : Fin k, δ (m j) := by
  classical
  have hmain : ∀ n : ℕ, ∀ Y : Finset α, Y.card = n → Y ⊆ X →
      ∃ (k : ℕ) (m : Fin k → ℕ) (χ : α → ℝ),
        (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ Y.card) ∧
        (∀ h0 : 0 < k, m ⟨0, h0⟩ = Y.card) ∧
        (∀ j : ℕ, ∀ hj : j + 1 < k,
          (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
        IsSignVectorOn (Y : Set α) χ ∧
        ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ ∑ j : Fin k, δ (m j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hcard hYX
      by_cases hY : Y.Nonempty
      · obtain ⟨χ₀, hχ₀, hsupp₀, hmass₀, hdisc₀⟩ := hstep Y hYX hY
        let Z : Finset α := Y.filter fun x ↦ χ₀ x = 0
        have hZY : Z ⊆ Y := Finset.filter_subset _ _
        let S : Finset α := Y.filter fun x ↦ χ₀ x ≠ 0
        have hcard_part : Z.card + S.card = Y.card :=
          Finset.card_filter_add_card_filter_not _
        have hS_mass : γ * (Y.card : ℝ) ≤ (S.card : ℝ) := by
          simpa only [S, hχ₀.sum_abs_eq_card_filter Y] using hmass₀
        have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
        have hSpos_real : 0 < (S.card : ℝ) := (mul_pos hγ hYpos).trans_le hS_mass
        have hSpos : 0 < S.card := Nat.cast_pos.mp hSpos_real
        have hZlt : Z.card < n := by omega
        have hZ_geom : (Z.card : ℝ) ≤ (1 - γ) * (Y.card : ℝ) := by
          have hsum_real : (Z.card : ℝ) + (S.card : ℝ) = (Y.card : ℝ) := by
            exact_mod_cast hcard_part
          linarith
        obtain ⟨k', m', χ', hm'_bounds, hm'0, hm'_geom, hχ', hdisc'⟩ :=
          ih Z.card hZlt Z rfl (hZY.trans hYX)
        refine ⟨k' + 1, Fin.cons Y.card m', χ₀ + χ', ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact ⟨hY.card_pos, le_rfl⟩
          · exact ⟨(hm'_bounds i).1, (hm'_bounds i).2.trans (Finset.card_le_card hZY)⟩
        · intro _
          simp
        · intro j hj
          cases j with
          | zero =>
            have hk' : 0 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨1, hj⟩ = m' ⟨0, hk'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨0, hk'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨0, Nat.lt_of_succ_lt hj⟩ =
                Y.card := rfl
            rw [hcons1, hcons0, hm'0 hk']
            exact hZ_geom
          | succ j' =>
            have hj' : j' + 1 < k' := by omega
            have hcons1 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1 + 1, hj⟩ =
                m' ⟨j' + 1, hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, hj'⟩
            have hcons0 : @Fin.cons k' (fun _ ↦ ℕ) Y.card m' ⟨j' + 1, Nat.lt_of_succ_lt hj⟩ =
                m' ⟨j', Nat.lt_of_succ_lt hj'⟩ :=
              @Fin.cons_succ k' (fun _ ↦ ℕ) Y.card m' ⟨j', Nat.lt_of_succ_lt hj'⟩
            rw [hcons1, hcons0]
            exact hm'_geom j' hj'
        · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hxY : x ∈ Y := Finset.mem_coe.mp hx
            by_cases hx0 : χ₀ x = 0
            · have hxZ : x ∈ (Z : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxY, hx0⟩)
              simpa [Pi.add_apply, hx0] using hχ'.1 x hxZ
            · have hxnotZ : x ∉ (Z : Set α) := by
                simp [Z, hx0]
              have hχ'0 : χ' x = 0 := hχ'.2 x hxnotZ
              rcases hχ₀ x with h1 | h0 | hm1
              · exact Or.inl (by simp [Pi.add_apply, h1, hχ'0])
              · exact absurd h0 hx0
              · exact Or.inr (by simp [Pi.add_apply, hm1, hχ'0])
          · have hxY : x ∉ Y := fun h ↦ hx (Finset.mem_coe.mpr h)
            have hxZ : x ∉ (Z : Set α) := fun h ↦ hxY (hZY (Finset.mem_coe.mp h))
            simp [Pi.add_apply, hsupp₀ x hxY, hχ'.2 x hxZ]
        · intro A hA
          rw [Fin.sum_univ_succ]
          calc
            |∑ x ∈ A, (χ₀ + χ') x|
              = |(∑ x ∈ A, χ₀ x) + ∑ x ∈ A, χ' x| := by
                simp [Pi.add_apply, Finset.sum_add_distrib]
            _ ≤ |∑ x ∈ A, χ₀ x| + |∑ x ∈ A, χ' x| := abs_add_le _ _
            _ ≤ δ Y.card + ∑ i : Fin k', δ (m' i) := add_le_add (hdisc₀ A hA) (hdisc' A hA)
      · rw [Finset.not_nonempty_iff_eq_empty] at hY
        subst hY
        refine ⟨0, Fin.elim0, 0, fun j ↦ j.elim0, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0),
          fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_, fun A _ ↦ by simp⟩
        simp
  exact hmain X.card X rfl Finset.Subset.rfl

/-- Iterated partial-to-full coloring combinator for `HasSubsetDiscrepancyAtMost`: if $0 < \gamma$
and every nonempty $Y \subseteq X$ admits a partial sign vector supported on $Y$ with $\ell_1$-mass
at least $\gamma |Y|$ and discrepancy at most $\delta(|Y|)$ over $\mathcal{A}$, then there exist
$k \in \mathbb{N}$ and geometric stage sizes $m : \mathrm{Fin}\,k \to \mathbb{N}$ ($1 \le m_j \le
|X|$, $m_0 \le |X|$, $m_{j+1} \le (1 - \gamma) m_j$) such that $X$ has subset discrepancy at most
$\sum_{j < k} \delta(m_j)$. -/
theorem hasSubsetDiscrepancyAtMost_of_partial_coloring {X : Finset α} {𝒜 : Set (Finset α)}
    {γ : ℝ} (hγ : 0 < γ) {δ : ℕ → ℝ}
    (hstep : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ x ∉ Y, χ x = 0) ∧
        γ * (Y.card : ℝ) ≤ ∑ x ∈ Y, |χ x| ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ δ Y.card) :
    ∃ (k : ℕ) (m : Fin k → ℕ),
      (∀ j : Fin k, 1 ≤ m j ∧ m j ≤ X.card) ∧
      (∀ h0 : 0 < k, m ⟨0, h0⟩ ≤ X.card) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < k,
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (1 - γ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) ∧
      HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 (∑ j : Fin k, δ (m j)) := by
  obtain ⟨k, m, χ, hm_bounds, hm0, hm_geom, hχ, hdisc⟩ :=
    exists_isSignVectorOn_of_partial_coloring hγ hstep
  exact ⟨k, m, hm_bounds, fun h0 ↦ (hm0 h0).le, hm_geom,
    hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn.mpr ⟨χ, hχ, hdisc⟩⟩

/-- Thresholded partial-to-full coloring combinator: given threshold $M \ge 0$, contraction ratio
$0 \le \rho < 1$, base discrepancy $C_{\mathrm{base}}$, and step discrepancy $C_{\mathrm{step}}$,
if every $Y \subseteq X$ with $|Y| \le M$ satisfies `HasSubsetDiscrepancyAtMost (Y : Set α) 𝒜
C_base` and every $Y \subseteq X$ with $M < |Y|$ admits a partial sign vector supported on $Y$ with
$\ell_1$-mass at least $(1 - \rho)|Y|$ and discrepancy at most $C_{\mathrm{step}}$, then there
exists $k \in \mathbb{N}$ with $(k = 0 \vee M < \rho^{k - 1} |X|)$ such that $X$ has subset
discrepancy at most $C_{\mathrm{base}} + k \cdot C_{\mathrm{step}}$. -/
theorem hasSubsetDiscrepancyAtMost_of_partial_coloring_threshold {X : Finset α}
    {𝒜 : Set (Finset α)} {M ρ C_base C_step : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbase : ∀ Y : Finset α, Y ⊆ X → (Y.card : ℝ) ≤ M →
      HasSubsetDiscrepancyAtMost (Y : Set α) 𝒜 C_base)
    (hstep : ∀ Y : Finset α, Y ⊆ X → M < (Y.card : ℝ) →
      ∃ χ : α → ℝ, IsPartialSignVector χ ∧ (∀ x ∉ Y, χ x = 0) ∧
        (1 - ρ) * (Y.card : ℝ) ≤ ∑ x ∈ Y, |χ x| ∧ ∀ A ∈ 𝒜, |∑ x ∈ A, χ x| ≤ C_step) :
    ∃ k : ℕ, (k = 0 ∨ M < ρ ^ (k - 1) * (X.card : ℝ)) ∧
      HasSubsetDiscrepancyAtMost (X : Set α) 𝒜 (C_base + (k : ℝ) * C_step) := by
  classical
  have hmain : ∀ n : ℕ, ∀ Y : Finset α, Y.card = n → Y ⊆ X →
      ∃ k : ℕ, (k = 0 ∨ M < ρ ^ (k - 1) * (Y.card : ℝ)) ∧
        HasSubsetDiscrepancyAtMost (Y : Set α) 𝒜 (C_base + (k : ℝ) * C_step) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hcard hYX
      by_cases hYM : (Y.card : ℝ) ≤ M
      · exact ⟨0, Or.inl rfl, by simpa using hbase Y hYX hYM⟩
      · push Not at hYM
        obtain ⟨χ₀, hχ₀, hsupp₀, hmass₀, hdisc₀⟩ := hstep Y hYX hYM
        let Z : Finset α := Y.filter fun x ↦ χ₀ x = 0
        have hZY : Z ⊆ Y := Finset.filter_subset _ _
        let S : Finset α := Y.filter fun x ↦ χ₀ x ≠ 0
        have hcard_part : Z.card + S.card = Y.card :=
          Finset.card_filter_add_card_filter_not _
        have hS_mass : (1 - ρ) * (Y.card : ℝ) ≤ (S.card : ℝ) := by
          simpa only [S, hχ₀.sum_abs_eq_card_filter Y] using hmass₀
        have hYpos : (0 : ℝ) < (Y.card : ℝ) := hM.trans_lt hYM
        have hSpos_real : 0 < (S.card : ℝ) := (mul_pos (sub_pos.mpr hρ1) hYpos).trans_le hS_mass
        have hSpos : 0 < S.card := Nat.cast_pos.mp hSpos_real
        have hZlt : Z.card < n := by omega
        have hZ_geom : (Z.card : ℝ) ≤ ρ * (Y.card : ℝ) := by
          have hsum_real : (Z.card : ℝ) + (S.card : ℝ) = (Y.card : ℝ) := by
            exact_mod_cast hcard_part
          linarith
        obtain ⟨k', hk'_pow, hZ_disc⟩ := ih Z.card hZlt Z rfl (hZY.trans hYX)
        obtain ⟨χ', hχ', hdisc'⟩ := hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn.mp hZ_disc
        refine ⟨k' + 1, Or.inr ?_, ?_⟩
        · rcases hk'_pow with rfl | hk'_gt
          · simpa using hYM
          · by_cases hk'0 : k' = 0
            · subst hk'0
              calc
                M < ρ ^ (0 - 1) * (Z.card : ℝ) := hk'_gt
                _ = (Z.card : ℝ) := by simp
                _ ≤ (Y.card : ℝ) := by exact_mod_cast Finset.card_le_card hZY
                _ = ρ ^ ((0 + 1) - 1) * (Y.card : ℝ) := by simp
            · have hk'_pos : 1 ≤ k' := Nat.pos_of_ne_zero hk'0
              calc
                M < ρ ^ (k' - 1) * (Z.card : ℝ) := hk'_gt
                _ ≤ ρ ^ (k' - 1) * (ρ * (Y.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hZ_geom (pow_nonneg hρ0 _)
                _ = ρ ^ ((k' + 1) - 1) * (Y.card : ℝ) := by
                  have hexp : k' - 1 + 1 = k' := Nat.sub_add_cancel hk'_pos
                  rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ, hexp]
        · rw [hasSubsetDiscrepancyAtMost_iff_exists_isSignVectorOn]
          refine ⟨χ₀ + χ', ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun A hA ↦ ?_⟩
          · have hxY : x ∈ Y := Finset.mem_coe.mp hx
            by_cases hx0 : χ₀ x = 0
            · have hxZ : x ∈ (Z : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxY, hx0⟩)
              simpa [Pi.add_apply, hx0] using hχ'.1 x hxZ
            · have hxnotZ : x ∉ (Z : Set α) := by simp [Z, hx0]
              have hχ'0 : χ' x = 0 := hχ'.2 x hxnotZ
              rcases hχ₀ x with h1 | h0 | hm1
              · exact Or.inl (by simp [Pi.add_apply, h1, hχ'0])
              · exact absurd h0 hx0
              · exact Or.inr (by simp [Pi.add_apply, hm1, hχ'0])
          · have hxY : x ∉ Y := fun h ↦ hx (Finset.mem_coe.mpr h)
            have hxZ : x ∉ (Z : Set α) := fun h ↦ hxY (hZY (Finset.mem_coe.mp h))
            simp [Pi.add_apply, hsupp₀ x hxY, hχ'.2 x hxZ]
          · calc
              |∑ x ∈ A, (χ₀ + χ') x|
                = |(∑ x ∈ A, χ₀ x) + ∑ x ∈ A, χ' x| := by
                  simp [Pi.add_apply, Finset.sum_add_distrib]
              _ ≤ |∑ x ∈ A, χ₀ x| + |∑ x ∈ A, χ' x| := abs_add_le _ _
              _ ≤ C_step + (C_base + (k' : ℝ) * C_step) :=
                add_le_add (hdisc₀ A hA) (hdisc' A hA)
              _ = C_base + ((k' + 1 : ℕ) : ℝ) * C_step := by push_cast; ring
  exact hmain X.card X rfl Finset.Subset.rfl

end IteratedPartialColoring

end Discrepancy
