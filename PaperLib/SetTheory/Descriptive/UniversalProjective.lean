module

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy

import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Universal Projective Sets, Hierarchy Non-Collapse, and $\boldsymbol{\Pi}^1_n$-Completeness

This module formalizes universal sets for open, closed, and projective pointclasses, Cantor
diagonalization proving the strictness of Lusin's projective hierarchy on Baire space and on
arbitrary uncountable Polish spaces, and $\boldsymbol{\Pi}^1_n$-hard and
$\boldsymbol{\Pi}^1_n$-complete sets.

## Main declarations

- `Descriptive.countableBasisEnum`, `Descriptive.universalOpenSet`,
  `Descriptive.universalClosedSet`, `Descriptive.universalProjectiveSigma`,
  `Descriptive.universalProjectivePi`: countable basis enumeration and universal open, closed,
  $\boldsymbol{\Sigma}^1_n$, and $\boldsymbol{\Pi}^1_n$ sets on second-countable spaces.
- `Descriptive.diagonalProjectivePi`, `Descriptive.isProjectivePi_diagonalProjectivePi`,
  `Descriptive.not_isProjectiveSigma_diagonalProjectivePi`,
  `Descriptive.exists_isProjectivePi_not_isProjectiveSigma`,
  `Descriptive.exists_isProjectivePi_not_isProjectiveSigma_of_polish`,
  `Descriptive.setOf_isProjectiveSigma_ne_setOf_isProjectivePi_of_polish`: Cantor diagonalization
  and non-collapse $\boldsymbol{\Sigma}^1_n(X) \ne \boldsymbol{\Pi}^1_n(X)$ on Baire space and on
  every uncountable Polish space $X$.
- `Descriptive.IsProjectivePiHard`, `Descriptive.IsProjectivePi2Hard`,
  `Descriptive.IsProjectivePiComplete`, `Descriptive.IsProjectivePi2Complete`,
  `Descriptive.universalProjectivePiBaire`,
  `Descriptive.isProjectivePiComplete_universalProjectivePiBaire`,
  `Descriptive.IsProjectivePiComplete.not_isProjectiveSigma`,
  `Descriptive.IsProjectivePi2Complete.not_isProjectiveSigma_two`: $\boldsymbol{\Pi}^1_n$-hardness,
  $\boldsymbol{\Pi}^1_n$-completeness, and true $\boldsymbol{\Pi}^1_n$ complexity.
-/

@[expose] public section

namespace Descriptive

section UniversalOpenAndProjectiveDefs

open Set TopologicalSpace

/- Universal projective sets live on `(ℕ → ℕ) × Z` in universe `u` so that iterating
`Z ↦ Z × (ℕ → ℕ)` remains in universe `u`. -/
universe u

/-- An enumeration of a countable open basis of a second-countable space $Z$ with index $0$
assigned to $\emptyset$. -/
noncomputable def countableBasisEnum (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] : ℕ → Set Z
  | 0 => ∅
  | k + 1 => by
    classical
    have : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
    exact if _ : Nonempty (countableBasis Z) then
      ((exists_surjective_nat (countableBasis Z)).choose k : Set Z)
    else ∅

/-- Definitional equation for `countableBasisEnum Z (k + 1)`. -/
lemma countableBasisEnum_succ_def (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z]
    (k : ℕ) :
    countableBasisEnum Z (k + 1) = by
      classical
      have : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
      exact if _ : Nonempty (countableBasis Z) then
        ((exists_surjective_nat (countableBasis Z)).choose k : Set Z)
      else ∅ := rfl

/-- The universal open set
$\mathcal{U}_{\mathrm{open}} \subseteq (\mathbb{N} \to \mathbb{N}) \times Z$
for a second-countable space $Z$. -/
def universalOpenSet (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] :
    Set ((ℕ → ℕ) × Z) :=
  {p : (ℕ → ℕ) × Z | ∃ i : ℕ, p.2 ∈ countableBasisEnum Z (p.1 i)}

/-- Definitional equality unfolding `universalOpenSet`. -/
lemma universalOpenSet_def (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] :
    universalOpenSet Z = {p : (ℕ → ℕ) × Z | ∃ i : ℕ, p.2 ∈ countableBasisEnum Z (p.1 i)} := rfl

/-- The universal closed set $\mathcal{U}_{\mathrm{closed}} \subseteq
(\mathbb{N} \to \mathbb{N}) \times Z$ for a second-countable space $Z$, defined as the complement
of `universalOpenSet Z`. -/
def universalClosedSet (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] :
    Set ((ℕ → ℕ) × Z) :=
  (universalOpenSet Z)ᶜ

/-- Definitional equality unfolding `universalClosedSet`. -/
lemma universalClosedSet_def (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] :
    universalClosedSet Z = (universalOpenSet Z)ᶜ := rfl

/-- The universal $\boldsymbol{\Sigma}^1_n$ set
$\mathcal{U}^{\boldsymbol{\Sigma}}_n \subseteq (\mathbb{N} \to \mathbb{N}) \times Z$ for a
second-countable space $Z$, constructed recursively by projecting the universal closed set (at
$n \in \{0, 1\}$) and the complement of the universal $\boldsymbol{\Sigma}^1_{m+1}$ set on
$Z \times (\mathbb{N} \to \mathbb{N})$ (at $n = m + 2$). -/
def universalProjectiveSigma : ∀ (_ : ℕ) (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z], Set ((ℕ → ℕ) × Z)
  | 0, Z, _, _ =>
    Prod.fst ''
      ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
        universalClosedSet (Z × (ℕ → ℕ)))
  | 1, Z, _, _ =>
    Prod.fst ''
      ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
        universalClosedSet (Z × (ℕ → ℕ)))
  | n + 2, Z, _, _ =>
    Prod.fst ''
      ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
        (universalProjectiveSigma (n + 1) (Z × (ℕ → ℕ)))ᶜ)

/-- Definitional equation for `universalProjectiveSigma 0 Z`. -/
lemma universalProjectiveSigma_zero_def (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] :
    universalProjectiveSigma 0 Z =
      Prod.fst ''
        ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
          universalClosedSet (Z × (ℕ → ℕ))) := rfl

/-- Definitional equation for `universalProjectiveSigma 1 Z`. -/
lemma universalProjectiveSigma_one_def (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] :
    universalProjectiveSigma 1 Z =
      Prod.fst ''
        ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
          universalClosedSet (Z × (ℕ → ℕ))) := rfl

/-- Definitional equation for `universalProjectiveSigma (n + 2) Z`. -/
lemma universalProjectiveSigma_add_two_def (n : ℕ) (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] :
    universalProjectiveSigma (n + 2) Z =
      Prod.fst ''
        ((fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) ⁻¹'
          (universalProjectiveSigma (n + 1) (Z × (ℕ → ℕ)))ᶜ) := rfl

/-- The universal $\boldsymbol{\Pi}^1_n$ set
$\mathcal{U}^{\boldsymbol{\Pi}}_n \subseteq (\mathbb{N} \to \mathbb{N}) \times Z$ for a
second-countable space $Z$, defined as the complement of `universalProjectiveSigma n Z`. -/
def universalProjectivePi (n : ℕ) (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] : Set ((ℕ → ℕ) × Z) :=
  (universalProjectiveSigma n Z)ᶜ

/-- Definitional equality unfolding `universalProjectivePi`. -/
lemma universalProjectivePi_def (n : ℕ) (Z : Type u) [TopologicalSpace Z]
    [SecondCountableTopology Z] :
    universalProjectivePi n Z = (universalProjectiveSigma n Z)ᶜ := rfl

end UniversalOpenAndProjectiveDefs

section UniversalOpenAndProjectiveProperties

open Set TopologicalSpace

universe u

private lemma continuous_reassoc (Z : Type*) [TopologicalSpace Z] :
    Continuous (fun q : ((ℕ → ℕ) × Z) × (ℕ → ℕ) ↦ (q.1.1, (q.1.2, q.2))) :=
  (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

variable {Z : Type u} [TopologicalSpace Z] [SecondCountableTopology Z]

/-- Index $0$ of `countableBasisEnum Z` is the empty set. -/
@[simp, grind =] lemma countableBasisEnum_zero : countableBasisEnum Z 0 = ∅ := rfl

/-- Every set in `countableBasisEnum Z` is open. -/
lemma isOpen_countableBasisEnum (k : ℕ) : IsOpen (countableBasisEnum Z k) := by
  cases k with
  | zero => exact isOpen_empty
  | succ m =>
    rw [countableBasisEnum_succ_def]
    classical
    split_ifs with h
    · exact isOpen_of_mem_countableBasis ((exists_surjective_nat
        (countableBasis Z)).choose m).property
    · exact isOpen_empty

/-- Every basis element in `countableBasis Z` appears in `countableBasisEnum Z`. -/
lemma exists_countableBasisEnum_eq_of_mem {V : Set Z} (hV : V ∈ countableBasis Z) :
    ∃ k : ℕ, countableBasisEnum Z k = V := by
  have : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
  have hne : Nonempty (countableBasis Z) := ⟨⟨V, hV⟩⟩
  obtain ⟨m, hm⟩ := (exists_surjective_nat (countableBasis Z)).choose_spec ⟨V, hV⟩
  refine ⟨m + 1, ?_⟩
  rw [countableBasisEnum_succ_def]
  simp [hne, hm]

/-- Every open subset of a second-countable space $Z$ is a countable union of basic open sets
indexed by a sequence $\alpha : \mathbb{N} \to \mathbb{N}$. -/
lemma exists_iUnion_countableBasisEnum_eq_of_isOpen {U : Set Z} (hU : IsOpen U) :
    ∃ α : ℕ → ℕ, (⋃ i : ℕ, countableBasisEnum Z (α i)) = U := by
  classical
  refine ⟨fun i ↦ if countableBasisEnum Z i ⊆ U then i else 0, Subset.antisymm ?_ ?_⟩
  · refine iUnion_subset fun i ↦ ?_
    dsimp only
    split_ifs with h
    · exact h
    · simp
  · intro z hz
    obtain ⟨V, hV_mem, hzV, hVU⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz hU
    obtain ⟨k, rfl⟩ := exists_countableBasisEnum_eq_of_mem hV_mem
    exact mem_iUnion.mpr ⟨k, by simpa [hVU] using hzV⟩

/-- Membership in the universal open set `universalOpenSet Z`. -/
@[simp, grind =] lemma mem_universalOpenSet {p : (ℕ → ℕ) × Z} :
    p ∈ universalOpenSet Z ↔ ∃ i : ℕ, p.2 ∈ countableBasisEnum Z (p.1 i) := Iff.rfl

/-- The universal open set
$\mathcal{U}_{\mathrm{open}} \subseteq (\mathbb{N} \to \mathbb{N}) \times Z$ is open. -/
theorem isOpen_universalOpenSet : IsOpen (universalOpenSet Z) := by
  have heq : universalOpenSet Z =
      ⋃ (i : ℕ) (k : ℕ), ({α : ℕ → ℕ | α i = k} ×ˢ countableBasisEnum Z k) := by
    ext ⟨α, z⟩
    simp
  rw [heq]
  refine isOpen_iUnion fun i ↦ isOpen_iUnion fun k ↦ IsOpen.prod ?_ (isOpen_countableBasisEnum k)
  exact (isOpen_discrete ({k} : Set ℕ)).preimage
    (continuous_apply i : Continuous fun α : ℕ → ℕ ↦ α i)

/-- The universal open set $\mathcal{U}_{\mathrm{open}}$ parameterizes all open subsets of $Z$. -/
theorem exists_section_universalOpenSet_eq {U : Set Z} (hU : IsOpen U) :
    ∃ α : ℕ → ℕ, {z : Z | (α, z) ∈ universalOpenSet Z} = U := by
  obtain ⟨α, hα⟩ := exists_iUnion_countableBasisEnum_eq_of_isOpen hU
  refine ⟨α, ?_⟩
  rw [← hα]
  ext z
  simp

/-- Membership in the universal closed set `universalClosedSet Z`. -/
@[simp, grind =] lemma mem_universalClosedSet {p : (ℕ → ℕ) × Z} :
    p ∈ universalClosedSet Z ↔ p ∉ universalOpenSet Z := Iff.rfl

/-- The universal closed set $\mathcal{U}_{\mathrm{closed}}$ is closed. -/
theorem isClosed_universalClosedSet : IsClosed (universalClosedSet Z) :=
  isOpen_universalOpenSet.isClosed_compl

/-- The universal closed set $\mathcal{U}_{\mathrm{closed}}$ parameterizes all closed subsets of
$Z$. -/
theorem exists_section_universalClosedSet_eq {F : Set Z} (hF : IsClosed F) :
    ∃ α : ℕ → ℕ, {z : Z | (α, z) ∈ universalClosedSet Z} = F := by
  obtain ⟨α, hα⟩ := exists_section_universalOpenSet_eq hF.isOpen_compl
  refine ⟨α, ?_⟩
  have hcompl : {z : Z | (α, z) ∈ universalClosedSet Z} =
      {z : Z | (α, z) ∈ universalOpenSet Z}ᶜ := by ext z; simp
  rw [hcompl, hα, compl_compl]

/-- Membership in the universal $\boldsymbol{\Pi}^1_n$ set `universalProjectivePi n Z`. -/
@[simp, grind =] lemma mem_universalProjectivePi {n : ℕ} {p : (ℕ → ℕ) × Z} :
    p ∈ universalProjectivePi n Z ↔ p ∉ universalProjectiveSigma n Z := Iff.rfl

variable (Z) in
/-- The universal set $\mathcal{U}^{\boldsymbol{\Sigma}}_n(Z)$ belongs to
$\boldsymbol{\Sigma}^1_n((\mathbb{N} \to \mathbb{N}) \times Z)$. -/
theorem isProjectiveSigma_universalProjectiveSigma (n : ℕ) :
    IsProjectiveSigma n (universalProjectiveSigma n Z) := by
  induction n generalizing Z with
  | zero => exact ⟨_, isClosed_universalClosedSet.preimage (continuous_reassoc Z), rfl⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨_, isClosed_universalClosedSet.preimage (continuous_reassoc Z), rfl⟩
    | succ k =>
      refine ⟨_, ?_, rfl⟩
      rw [← preimage_compl, compl_compl]
      exact (ih (Z × (ℕ → ℕ))).preimage (continuous_reassoc Z)

/-- The universal set $\mathcal{U}^{\boldsymbol{\Sigma}}_n(Z)$ parameterizes all sets in
$\boldsymbol{\Sigma}^1_n(Z)$. -/
theorem exists_section_universalProjectiveSigma_eq {n : ℕ} {A : Set Z}
    (hA : IsProjectiveSigma n A) :
    ∃ α : ℕ → ℕ, {z : Z | (α, z) ∈ universalProjectiveSigma n Z} = A := by
  induction n generalizing Z A with
  | zero =>
    rcases hA with ⟨F, hF, rfl⟩
    obtain ⟨α, hα⟩ := exists_section_universalClosedSet_eq hF
    refine ⟨α, ?_⟩
    ext z
    simp only [mem_ofPred_eq]
    rw [universalProjectiveSigma_zero_def]
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage]
    exact exists_congr fun β ↦ Set.ext_iff.mp hα (z, β)
  | succ m ih =>
    cases m with
    | zero =>
      rcases hA with ⟨F, hF, rfl⟩
      obtain ⟨α, hα⟩ := exists_section_universalClosedSet_eq hF
      refine ⟨α, ?_⟩
      ext z
      simp only [mem_ofPred_eq]
      rw [universalProjectiveSigma_one_def]
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage]
      exact exists_congr fun β ↦ Set.ext_iff.mp hα (z, β)
    | succ k =>
      rcases hA with ⟨B, hB, rfl⟩
      obtain ⟨α, hα⟩ := ih hB
      refine ⟨α, ?_⟩
      ext z
      simp only [mem_ofPred_eq]
      rw [universalProjectiveSigma_add_two_def]
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
        mem_compl_iff]
      refine exists_congr fun β ↦ ?_
      have hβ := Set.ext_iff.mp hα (z, β)
      simp only [mem_ofPred_eq, mem_compl_iff] at hβ
      exact not_iff_comm.mp hβ.symm

variable (Z) in
/-- The universal set $\mathcal{U}^{\boldsymbol{\Pi}}_n(Z)$ belongs to
$\boldsymbol{\Pi}^1_n((\mathbb{N} \to \mathbb{N}) \times Z)$. -/
theorem isProjectivePi_universalProjectivePi (n : ℕ) :
    IsProjectivePi n (universalProjectivePi n Z) := by
  rw [isProjectivePi_iff, universalProjectivePi_def, compl_compl]
  exact isProjectiveSigma_universalProjectiveSigma Z n

/-- The universal set $\mathcal{U}^{\boldsymbol{\Pi}}_n(Z)$ parameterizes all sets in
$\boldsymbol{\Pi}^1_n(Z)$. -/
theorem exists_section_universalProjectivePi_eq {n : ℕ} {A : Set Z}
    (hA : IsProjectivePi n A) :
    ∃ α : ℕ → ℕ, {z : Z | (α, z) ∈ universalProjectivePi n Z} = A := by
  obtain ⟨α, hα⟩ := exists_section_universalProjectiveSigma_eq hA
  refine ⟨α, ?_⟩
  have hcompl : {z : Z | (α, z) ∈ universalProjectivePi n Z} =
      {z : Z | (α, z) ∈ universalProjectiveSigma n Z}ᶜ := by ext z; simp
  rw [hcompl, hα, compl_compl]

end UniversalOpenAndProjectiveProperties

section DiagonalAndPolishNonCollapse

open Function MeasureTheory Set TopologicalSpace

universe u

/-- The Cantor diagonal $\boldsymbol{\Pi}^1_n$ set
$D_n = \{\alpha \in \mathbb{N} \to \mathbb{N} \mid (\alpha, \alpha) \in
\mathcal{U}^{\boldsymbol{\Pi}}_n(\mathbb{N} \to \mathbb{N})\}$. -/
def diagonalProjectivePi (n : ℕ) : Set (ℕ → ℕ) :=
  {α : ℕ → ℕ | (α, α) ∈ universalProjectivePi n (ℕ → ℕ)}

/-- Definitional equality unfolding `diagonalProjectivePi`. -/
lemma diagonalProjectivePi_def (n : ℕ) :
    diagonalProjectivePi n = {α : ℕ → ℕ | (α, α) ∈ universalProjectivePi n (ℕ → ℕ)} := rfl

/-- Membership in the diagonal $\boldsymbol{\Pi}^1_n$ set `diagonalProjectivePi n`. -/
@[simp, grind =] lemma mem_diagonalProjectivePi {n : ℕ} {α : ℕ → ℕ} :
    α ∈ diagonalProjectivePi n ↔ (α, α) ∈ universalProjectivePi n (ℕ → ℕ) := Iff.rfl

/-- The diagonal set `diagonalProjectivePi n` belongs to
$\boldsymbol{\Pi}^1_n(\mathbb{N} \to \mathbb{N})$. -/
theorem isProjectivePi_diagonalProjectivePi (n : ℕ) :
    IsProjectivePi n (diagonalProjectivePi n) :=
  (isProjectivePi_universalProjectivePi (ℕ → ℕ) n).preimage (continuous_id.prodMk continuous_id)

/-- Hierarchy non-collapse (Cantor diagonalization): the diagonal $\boldsymbol{\Pi}^1_n$ set
`diagonalProjectivePi n` does not belong to $\boldsymbol{\Sigma}^1_n(\mathbb{N} \to \mathbb{N})$.
-/
theorem not_isProjectiveSigma_diagonalProjectivePi (n : ℕ) :
    ¬ IsProjectiveSigma n (diagonalProjectivePi n) := by
  intro h
  obtain ⟨α₀, hα₀⟩ := exists_section_universalProjectiveSigma_eq h
  have hiff := Set.ext_iff.mp hα₀ α₀
  simp only [mem_diagonalProjectivePi, mem_universalProjectivePi, mem_ofPred_eq] at hiff
  exact not_iff_self hiff.symm

/-- The diagonal set `diagonalProjectivePi n` does not belong to
$\boldsymbol{\Delta}^1_n(\mathbb{N} \to \mathbb{N})$. -/
lemma not_isProjectiveDelta_diagonalProjectivePi (n : ℕ) :
    ¬ IsProjectiveDelta n (diagonalProjectivePi n) :=
  fun h ↦ not_isProjectiveSigma_diagonalProjectivePi n h.isProjectiveSigma

/-- The complement `(diagonalProjectivePi n)ᶜ` of the diagonal set belongs to
$\boldsymbol{\Sigma}^1_n(\mathbb{N} \to \mathbb{N})$. -/
theorem isProjectiveSigma_compl_diagonalProjectivePi (n : ℕ) :
    IsProjectiveSigma n (diagonalProjectivePi n)ᶜ :=
  (isProjectivePi_diagonalProjectivePi n).isProjectiveSigma_compl

/-- Hierarchy non-collapse for complements: `(diagonalProjectivePi n)ᶜ` does not belong to
$\boldsymbol{\Pi}^1_n(\mathbb{N} \to \mathbb{N})$. -/
theorem not_isProjectivePi_compl_diagonalProjectivePi (n : ℕ) :
    ¬ IsProjectivePi n (diagonalProjectivePi n)ᶜ := by
  rw [isProjectivePi_compl_iff]
  exact not_isProjectiveSigma_diagonalProjectivePi n

/-- For every $n \in \mathbb{N}$, there exists a subset of Baire space in
$\boldsymbol{\Pi}^1_n(\mathbb{N} \to \mathbb{N}) \setminus
\boldsymbol{\Sigma}^1_n(\mathbb{N} \to \mathbb{N})$. -/
theorem exists_isProjectivePi_not_isProjectiveSigma (n : ℕ) :
    ∃ A : Set (ℕ → ℕ), IsProjectivePi n A ∧ ¬ IsProjectiveSigma n A :=
  ⟨diagonalProjectivePi n, isProjectivePi_diagonalProjectivePi n,
    not_isProjectiveSigma_diagonalProjectivePi n⟩

/-- There exists a $\boldsymbol{\Pi}^1_2$ subset of Baire space that is not
$\boldsymbol{\Sigma}^1_2$. -/
theorem exists_isProjectivePi_two_not_isProjectiveSigma_two :
    ∃ A : Set (ℕ → ℕ), IsProjectivePi 2 A ∧ ¬ IsProjectiveSigma 2 A :=
  exists_isProjectivePi_not_isProjectiveSigma 2

/-- On Baire space $\mathbb{N} \to \mathbb{N}$, $\boldsymbol{\Sigma}^1_n \ne \boldsymbol{\Pi}^1_n$
for every $n \in \mathbb{N}$. -/
theorem setOf_isProjectiveSigma_ne_setOf_isProjectivePi_baire (n : ℕ) :
    {A : Set (ℕ → ℕ) | IsProjectiveSigma n A} ≠ {A : Set (ℕ → ℕ) | IsProjectivePi n A} := by
  intro h
  have hmem := Set.ext_iff.mp h (diagonalProjectivePi n)
  exact not_isProjectiveSigma_diagonalProjectivePi n
    (hmem.mpr (isProjectivePi_diagonalProjectivePi n))

/-- Every uncountable Polish space admits a continuous injection from Baire space
$\mathbb{N} \to \mathbb{N}$. -/
theorem exists_nat_nat_continuous_injective_of_polish {X : Type u} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (univ : Set X).Countable) :
    ∃ h : (ℕ → ℕ) → X, Continuous h ∧ Injective h := by
  obtain ⟨f, -, hf_cont, hf_inj⟩ :=
    isClosed_univ.analyticSet.exists_nat_bool_injection_of_not_countable hunc
  let ι : (ℕ → ℕ) → (ℕ → Bool) :=
    fun α k ↦ decide ((Nat.unpair k).2 = α (Nat.unpair k).1)
  have hι_cont : Continuous ι := by
    refine continuous_pi fun k ↦ ?_
    have hd : Continuous (fun m : ℕ ↦ decide ((Nat.unpair k).2 = m)) :=
      continuous_of_discreteTopology
    exact hd.comp (continuous_apply (Nat.unpair k).1)
  have hι_inj : Injective ι := by
    intro α β hαβ
    funext i
    have hi := congrFun hαβ (Nat.pair i (α i))
    simpa [ι, Nat.unpair_pair] using hi
  exact ⟨f ∘ ι, hf_cont.comp hι_cont, hf_inj.comp hι_inj⟩

/-- Along any continuous injection $h : (\mathbb{N} \to \mathbb{N}) \to X$ into a Hausdorff
pseudometrizable space $X$, Lusin's projective hierarchy satisfies
$\boldsymbol{\Pi}^1_n(X) \not\subseteq \boldsymbol{\Sigma}^1_n(X)$ for every $n \in \mathbb{N}$. -/
theorem exists_isProjectivePi_not_isProjectiveSigma_of_continuous_injective {X : Type u}
    [TopologicalSpace X] [T2Space X] [PseudoMetrizableSpace X] {h : (ℕ → ℕ) → X}
    (hc : Continuous h) (hinj : Injective h) (n : ℕ) :
    ∃ A : Set X, IsProjectivePi n A ∧ ¬ IsProjectiveSigma n A := by
  let C : Set (ℕ → ℕ) := (diagonalProjectivePi n)ᶜ
  have hC : IsProjectiveSigma n C := isProjectiveSigma_compl_diagonalProjectivePi n
  let G : Set (X × (ℕ → ℕ)) := {p | h p.2 = p.1}
  have hG_closed : IsClosed G := isClosed_eq (hc.comp continuous_snd) continuous_fst
  have hG0 : IsProjectiveSigma 0 G :=
    isProjectiveSigma_zero_iff.mpr (isProjectiveSigma_one_iff.mp hG_closed.isProjectiveSigma_one)
  have hGn : IsProjectiveSigma n G := hG0.mono (Nat.zero_le n)
  have himg_eq : h '' C = Prod.fst '' (G ∩ (Prod.snd ⁻¹' C)) := by
    ext x
    simp only [G, mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_inter_iff,
      mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨α, hαC, hαx⟩ ↦ ⟨α, hαx, hαC⟩, fun ⟨α, hαx, hαC⟩ ↦ ⟨α, hαC, hαx⟩⟩
  have himg_sigma : IsProjectiveSigma n (h '' C) := by
    rw [himg_eq]
    exact (hGn.inter (hC.preimage continuous_snd)).fst_image
  refine ⟨(h '' C)ᶜ, himg_sigma.isProjectivePi_compl, fun hAsig ↦ ?_⟩
  have hpre : h ⁻¹' (h '' C)ᶜ = diagonalProjectivePi n := by
    rw [preimage_compl, preimage_image_eq C hinj, compl_compl]
  exact not_isProjectiveSigma_diagonalProjectivePi n (hpre ▸ hAsig.preimage hc)

/-- **Non-collapse of the projective hierarchy on uncountable Polish spaces**: for every
uncountable Polish space $X$ and every $n \in \mathbb{N}$, there exists $A \subseteq X$ in
$\boldsymbol{\Pi}^1_n(X) \setminus \boldsymbol{\Sigma}^1_n(X)$. -/
theorem exists_isProjectivePi_not_isProjectiveSigma_of_polish {X : Type u} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (univ : Set X).Countable) (n : ℕ) :
    ∃ A : Set X, IsProjectivePi n A ∧ ¬ IsProjectiveSigma n A := by
  obtain ⟨h, hc, hinj⟩ := exists_nat_nat_continuous_injective_of_polish hunc
  exact exists_isProjectivePi_not_isProjectiveSigma_of_continuous_injective hc hinj n

/-- Dual non-collapse on uncountable Polish spaces: for every uncountable Polish space $X$ and
every $n \in \mathbb{N}$, there exists $A \subseteq X$ in
$\boldsymbol{\Sigma}^1_n(X) \setminus \boldsymbol{\Pi}^1_n(X)$. -/
theorem exists_isProjectiveSigma_not_isProjectivePi_of_polish {X : Type u} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (univ : Set X).Countable) (n : ℕ) :
    ∃ A : Set X, IsProjectiveSigma n A ∧ ¬ IsProjectivePi n A := by
  obtain ⟨B, hBpi, hBnot⟩ := exists_isProjectivePi_not_isProjectiveSigma_of_polish hunc n
  exact ⟨Bᶜ, hBpi.isProjectiveSigma_compl, by rwa [isProjectivePi_compl_iff]⟩

/-- On any uncountable Polish space $X$, the pointclasses $\boldsymbol{\Sigma}^1_n(X)$ and
$\boldsymbol{\Pi}^1_n(X)$ are distinct for every $n \in \mathbb{N}$. -/
theorem setOf_isProjectiveSigma_ne_setOf_isProjectivePi_of_polish {X : Type u}
    [TopologicalSpace X] [PolishSpace X] (hunc : ¬ (univ : Set X).Countable) (n : ℕ) :
    {A : Set X | IsProjectiveSigma n A} ≠ {A : Set X | IsProjectivePi n A} := by
  obtain ⟨A, hApi, hAsig⟩ := exists_isProjectivePi_not_isProjectiveSigma_of_polish hunc n
  intro h
  exact hAsig ((Set.ext_iff.mp h A).mpr hApi)

end DiagonalAndPolishNonCollapse

section CompletenessAndWitnesses

open Set

universe v

variable {Y : Type v} [TopologicalSpace Y]

/-- A subset $B \subseteq Y$ of a topological space $Y$ is $\boldsymbol{\Pi}^1_n$-hard if every
$A \in \boldsymbol{\Pi}^1_n(\mathbb{N} \to \mathbb{N})$ is the continuous preimage $g^{-1}(B)$ of
$B$ along some continuous map $g : (\mathbb{N} \to \mathbb{N}) \to Y$. -/
def IsProjectivePiHard (n : ℕ) (B : Set Y) : Prop :=
  ∀ A : Set (ℕ → ℕ), IsProjectivePi n A →
    ∃ g : (ℕ → ℕ) → Y, Continuous g ∧ g ⁻¹' B = A

/-- Definitional equality unfolding `IsProjectivePiHard`. -/
lemma isProjectivePiHard_def (n : ℕ) (B : Set Y) :
    IsProjectivePiHard n B =
      (∀ A : Set (ℕ → ℕ), IsProjectivePi n A →
        ∃ g : (ℕ → ℕ) → Y, Continuous g ∧ g ⁻¹' B = A) := rfl

/-- Unfolding characterization for `IsProjectivePiHard`. -/
@[simp, grind =] lemma isProjectivePiHard_iff {n : ℕ} {B : Set Y} :
    IsProjectivePiHard n B ↔
      ∀ A : Set (ℕ → ℕ), IsProjectivePi n A →
        ∃ g : (ℕ → ℕ) → Y, Continuous g ∧ g ⁻¹' B = A := Iff.rfl

/-- A subset $B \subseteq Y$ is $\boldsymbol{\Pi}^1_2$-hard if every
$A \in \boldsymbol{\Pi}^1_2(\mathbb{N} \to \mathbb{N})$ is a continuous preimage of $B$. -/
def IsProjectivePi2Hard (B : Set Y) : Prop := IsProjectivePiHard 2 B

/-- Definitional equality unfolding `IsProjectivePi2Hard`. -/
lemma isProjectivePi2Hard_def (B : Set Y) : IsProjectivePi2Hard B = IsProjectivePiHard 2 B := rfl

/-- Unfolding characterization for `IsProjectivePi2Hard`. -/
@[simp, grind =] lemma isProjectivePi2Hard_iff {B : Set Y} :
    IsProjectivePi2Hard B ↔
      ∀ A : Set (ℕ → ℕ), IsProjectivePi 2 A →
        ∃ g : (ℕ → ℕ) → Y, Continuous g ∧ g ⁻¹' B = A := Iff.rfl

/-- A subset $B \subseteq Y$ is $\boldsymbol{\Pi}^1_n$-complete if $B \in \boldsymbol{\Pi}^1_n(Y)$
and $B$ is $\boldsymbol{\Pi}^1_n$-hard. -/
def IsProjectivePiComplete (n : ℕ) (B : Set Y) : Prop :=
  IsProjectivePi n B ∧ IsProjectivePiHard n B

/-- Definitional equality unfolding `IsProjectivePiComplete`. -/
lemma isProjectivePiComplete_def (n : ℕ) (B : Set Y) :
    IsProjectivePiComplete n B = (IsProjectivePi n B ∧ IsProjectivePiHard n B) := rfl

/-- Unfolding characterization for `IsProjectivePiComplete`. -/
@[simp, grind =] lemma isProjectivePiComplete_iff {n : ℕ} {B : Set Y} :
    IsProjectivePiComplete n B ↔ IsProjectivePi n B ∧ IsProjectivePiHard n B := Iff.rfl

/-- A subset $B \subseteq Y$ is $\boldsymbol{\Pi}^1_2$-complete if $B \in \boldsymbol{\Pi}^1_2(Y)$
and $B$ is $\boldsymbol{\Pi}^1_2$-hard. -/
def IsProjectivePi2Complete (B : Set Y) : Prop := IsProjectivePiComplete 2 B

/-- Definitional equality unfolding `IsProjectivePi2Complete`. -/
lemma isProjectivePi2Complete_def (B : Set Y) :
    IsProjectivePi2Complete B = IsProjectivePiComplete 2 B := rfl

/-- Unfolding characterization for `IsProjectivePi2Complete`. -/
@[simp, grind =] lemma isProjectivePi2Complete_iff {B : Set Y} :
    IsProjectivePi2Complete B ↔ IsProjectivePi 2 B ∧ IsProjectivePi2Hard B := Iff.rfl

/-- The canonical universal $\boldsymbol{\Pi}^1_n$ subset of Baire space
$\mathbb{N} \to \mathbb{N}$, obtained by transporting
$\mathcal{U}^{\boldsymbol{\Pi}}_n(\mathbb{N} \to \mathbb{N})$ along `baireProdHomeomorph`. -/
def universalProjectivePiBaire (n : ℕ) : Set (ℕ → ℕ) :=
  baireProdHomeomorph.symm ⁻¹' universalProjectivePi n (ℕ → ℕ)

/-- Definitional equality unfolding `universalProjectivePiBaire`. -/
lemma universalProjectivePiBaire_def (n : ℕ) :
    universalProjectivePiBaire n =
      baireProdHomeomorph.symm ⁻¹' universalProjectivePi n (ℕ → ℕ) := rfl

/-- Membership in the canonical universal $\boldsymbol{\Pi}^1_n$ set on Baire space. -/
@[simp, grind =] lemma mem_universalProjectivePiBaire {n : ℕ} {α : ℕ → ℕ} :
    α ∈ universalProjectivePiBaire n ↔
      baireProdHomeomorph.symm α ∈ universalProjectivePi n (ℕ → ℕ) := Iff.rfl

/-- The canonical universal set `universalProjectivePiBaire n` on Baire space is
$\boldsymbol{\Pi}^1_n$-complete. -/
theorem isProjectivePiComplete_universalProjectivePiBaire (n : ℕ) :
    IsProjectivePiComplete n (universalProjectivePiBaire n) := by
  refine ⟨(isProjectivePi_universalProjectivePi (ℕ → ℕ) n).preimage
    baireProdHomeomorph.symm.continuous, fun A hA ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := exists_section_universalProjectivePi_eq hA
  refine ⟨fun z ↦ baireProdHomeomorph (α₀, z),
    baireProdHomeomorph.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  rw [← hα₀]
  ext z
  simp

/-- The canonical universal set `universalProjectivePiBaire 2` on Baire space is
$\boldsymbol{\Pi}^1_2$-complete. -/
lemma isProjectivePi2Complete_universalProjectivePiBaire :
    IsProjectivePi2Complete (universalProjectivePiBaire 2) :=
  isProjectivePiComplete_universalProjectivePiBaire 2

/-- No $\boldsymbol{\Pi}^1_n$-hard subset $B \subseteq Y$ belongs to $\boldsymbol{\Sigma}^1_n(Y)$.
-/
theorem IsProjectivePiHard.not_isProjectiveSigma {n : ℕ} {B : Set Y}
    (hB : IsProjectivePiHard n B) : ¬ IsProjectiveSigma n B := by
  intro hSigma
  obtain ⟨g, hg_cont, hg_pre⟩ :=
    hB (diagonalProjectivePi n) (isProjectivePi_diagonalProjectivePi n)
  exact not_isProjectiveSigma_diagonalProjectivePi n (hg_pre ▸ hSigma.preimage hg_cont)

/-- No $\boldsymbol{\Pi}^1_n$-hard subset $B \subseteq Y$ belongs to $\boldsymbol{\Delta}^1_n(Y)$.
-/
lemma IsProjectivePiHard.not_isProjectiveDelta {n : ℕ} {B : Set Y}
    (hB : IsProjectivePiHard n B) : ¬ IsProjectiveDelta n B :=
  fun h ↦ hB.not_isProjectiveSigma h.isProjectiveSigma

/-- No $\boldsymbol{\Pi}^1_n$-complete subset $B \subseteq Y$ belongs to
$\boldsymbol{\Sigma}^1_n(Y)$. -/
theorem IsProjectivePiComplete.not_isProjectiveSigma {n : ℕ} {B : Set Y}
    (hB : IsProjectivePiComplete n B) : ¬ IsProjectiveSigma n B :=
  hB.2.not_isProjectiveSigma

/-- No $\boldsymbol{\Pi}^1_n$-complete subset $B \subseteq Y$ belongs to
$\boldsymbol{\Delta}^1_n(Y)$. -/
lemma IsProjectivePiComplete.not_isProjectiveDelta {n : ℕ} {B : Set Y}
    (hB : IsProjectivePiComplete n B) : ¬ IsProjectiveDelta n B :=
  hB.2.not_isProjectiveDelta

/-- No $\boldsymbol{\Pi}^1_2$-hard subset $B \subseteq Y$ belongs to $\boldsymbol{\Sigma}^1_2(Y)$.
-/
lemma IsProjectivePi2Hard.not_isProjectiveSigma_two {B : Set Y}
    (hB : IsProjectivePi2Hard B) : ¬ IsProjectiveSigma 2 B :=
  IsProjectivePiHard.not_isProjectiveSigma hB

/-- No $\boldsymbol{\Pi}^1_2$-complete subset $B \subseteq Y$ belongs to
$\boldsymbol{\Sigma}^1_2(Y)$. -/
theorem IsProjectivePi2Complete.not_isProjectiveSigma_two {B : Set Y}
    (hB : IsProjectivePi2Complete B) : ¬ IsProjectiveSigma 2 B :=
  IsProjectivePiComplete.not_isProjectiveSigma hB

/-- Concrete satisfiability witness for `IsProjectivePiHard` on the nontrivial carrier
$\mathbb{N} \to \mathbb{N}$. -/
lemma isProjectivePiHard_universalProjectivePiBaire (n : ℕ) :
    IsProjectivePiHard n (universalProjectivePiBaire n) :=
  (isProjectivePiComplete_universalProjectivePiBaire n).2

/-- Concrete satisfiability witness for `IsProjectivePi2Hard` on the nontrivial carrier
$\mathbb{N} \to \mathbb{N}$. -/
lemma isProjectivePi2Hard_universalProjectivePiBaire :
    IsProjectivePi2Hard (universalProjectivePiBaire 2) :=
  isProjectivePiHard_universalProjectivePiBaire 2

/-- Concrete non-tautology witness for `IsProjectivePiHard`: the empty set in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_n$-hard for any $n \in \mathbb{N}$. -/
lemma not_isProjectivePiHard_empty (n : ℕ) : ¬ IsProjectivePiHard n (∅ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isProjectiveSigma (IsProjectiveSigma.empty n)

/-- Concrete non-tautology witness for `IsProjectivePi2Hard`: the empty set in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_2$-hard. -/
lemma not_isProjectivePi2Hard_empty : ¬ IsProjectivePi2Hard (∅ : Set (ℕ → ℕ)) :=
  not_isProjectivePiHard_empty 2

/-- Concrete non-tautology witness for `IsProjectivePiHard` on a nonempty set: `Set.univ` in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_n$-hard for any $n \in \mathbb{N}$. -/
lemma not_isProjectivePiHard_univ (n : ℕ) : ¬ IsProjectivePiHard n (univ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isProjectiveSigma (IsProjectiveSigma.univ n)

/-- Concrete non-tautology witness for `IsProjectivePi2Hard` on a nonempty set: `Set.univ` in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_2$-hard. -/
lemma not_isProjectivePi2Hard_univ : ¬ IsProjectivePi2Hard (univ : Set (ℕ → ℕ)) :=
  not_isProjectivePiHard_univ 2

/-- Concrete non-tautology witness for `IsProjectivePiComplete`: the empty set in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_n$-complete for any $n \in \mathbb{N}$. -/
lemma not_isProjectivePiComplete_empty (n : ℕ) : ¬ IsProjectivePiComplete n (∅ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isProjectiveSigma (IsProjectiveSigma.empty n)

/-- Concrete non-tautology witness for `IsProjectivePi2Complete`: the empty set in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_2$-complete. -/
lemma not_isProjectivePi2Complete_empty : ¬ IsProjectivePi2Complete (∅ : Set (ℕ → ℕ)) :=
  not_isProjectivePiComplete_empty 2

/-- Concrete non-tautology witness for `IsProjectivePiComplete` on a nonempty set: `Set.univ` in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_n$-complete for any $n \in \mathbb{N}$. -/
lemma not_isProjectivePiComplete_univ (n : ℕ) : ¬ IsProjectivePiComplete n (univ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isProjectiveSigma (IsProjectiveSigma.univ n)

/-- Concrete non-tautology witness for `IsProjectivePi2Complete` on a nonempty set: `Set.univ` in
$\mathbb{N} \to \mathbb{N}$ is not $\boldsymbol{\Pi}^1_2$-complete. -/
lemma not_isProjectivePi2Complete_univ : ¬ IsProjectivePi2Complete (univ : Set (ℕ → ℕ)) :=
  not_isProjectivePiComplete_univ 2

end CompletenessAndWitnesses

end Descriptive
