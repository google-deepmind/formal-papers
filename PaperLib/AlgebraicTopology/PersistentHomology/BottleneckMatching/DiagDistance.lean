module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance
public import Mathlib.Data.Fintype.Option

import Mathlib.Tactic.FinCases

/-!
# Diagonal-Padded $L^\infty$ Bottleneck Distance

This module defines the diagonal-padded $L^\infty$ bottleneck matching costs
(`diagMatchingLeftCost`, `diagMatchingRightCost`, `diagMatchingCost`) and the diagonal-padded
$L^\infty$ bottleneck distance `diagBottleneckDist` between finite planar persistence diagrams
$D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and $D_2 : \iota_2 \to \mathbb{R} \times
\mathbb{R}$ over partial equivalences $m : \iota_1 \simeq. \iota_2$.

## Main declarations

- `AlgebraicTopology.diagMatchingLeftCost`, `AlgebraicTopology.diagMatchingRightCost`,
  `AlgebraicTopology.diagMatchingCost`: left, right, and total $L^\infty$ diagonal-padded matching
  costs of a partial equivalence $m : \iota_1 \simeq. \iota_2$.
- `AlgebraicTopology.diagBottleneckDist`, `AlgebraicTopology.exists_pequiv_diagMatchingCost_eq`:
  diagonal-padded $L^\infty$ bottleneck distance and attainment by an optimal partial equivalence.
- `AlgebraicTopology.diagBottleneckDist_le_iff_isDiagBottleneckMatched`: exact equivalence
  between `diagBottleneckDist D₁ D₂ ≤ δ` and `IsDiagBottleneckMatched D₁ D₂ δ`.
- `AlgebraicTopology.diagBottleneckDist_nonneg`, `AlgebraicTopology.diagBottleneckDist_self`,
  `AlgebraicTopology.diagBottleneckDist_comm`, `AlgebraicTopology.diagBottleneckDist_triangle`,
  `AlgebraicTopology.diagBottleneckDist_comp_equiv`: pseudometric and reindexing invariance laws.
- `AlgebraicTopology.diagBottleneckDist_le_bijectionBottleneckDist`: upper bound by
  `bijectionBottleneckDist dist`, together with strict-separation witnesses on `Fin 1` and `Fin 2`.

## References

* Primoz Skraba, Katharine Turner, *Notes on an Elementary Proof for the Stability of
  Persistence Diagrams*, arXiv:2103.10723 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Diagonal-padded $L^\infty$ matching costs -/

section DiagMatchingCosts

variable {ι ι₁ ι₂ ι₃ κ₁ κ₂ : Type*}

/-- Left index $L^\infty$ cost of $i \in \iota_1$ under $m : \iota_1 \simeq. \iota_2$, equal to
$\mathrm{dist}(D_1(i), D_2(j))$ when $m(i) = \mathrm{some}\,j$ and
$\mathrm{dist}(D_1(i), \pi_\Delta(D_1(i)))$ when $m(i) = \mathrm{none}$. -/
noncomputable def diagMatchingLeftCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (i : ι₁) : ℝ :=
  match m i with
  | some j => dist (D₁ i) (D₂ j)
  | none => dist (D₁ i) (diagonalProj (D₁ i))

/-- Definitional unfolding of `diagMatchingLeftCost`. -/
lemma diagMatchingLeftCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagMatchingLeftCost D₁ D₂ m i =
      match m i with
      | some j => dist (D₁ i) (D₂ j)
      | none => dist (D₁ i) (diagonalProj (D₁ i)) := rfl

/-- Evaluation of `diagMatchingLeftCost` when `m i = some j`. -/
lemma diagMatchingLeftCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    diagMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (D₂ j) := by
  simp [diagMatchingLeftCost_def, h]

/-- Evaluation of `diagMatchingLeftCost` when `m i = none`. -/
@[simp, grind =]
lemma diagMatchingLeftCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} (h : m i = none) :
    diagMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (diagonalProj (D₁ i)) := by
  simp [diagMatchingLeftCost_def, h]

/-- Nonnegativity of `diagMatchingLeftCost`. -/
lemma diagMatchingLeftCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    0 ≤ diagMatchingLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · rw [diagMatchingLeftCost_of_eq_none _ _ _ h]; exact dist_nonneg
  · rw [diagMatchingLeftCost_of_eq_some _ _ _ h]; exact dist_nonneg

/-- Right index $L^\infty$ cost of $j \in \iota_2$ under $m : \iota_1 \simeq. \iota_2$, equal to
$\mathrm{dist}(D_1(i), D_2(j))$ when $m^{-1}(j) = \mathrm{some}\,i$ and
$\mathrm{dist}(D_2(j), \pi_\Delta(D_2(j)))$ when $m^{-1}(j) = \mathrm{none}$. -/
noncomputable def diagMatchingRightCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : ℝ :=
  match m.symm j with
  | some i => dist (D₁ i) (D₂ j)
  | none => dist (D₂ j) (diagonalProj (D₂ j))

/-- Definitional unfolding of `diagMatchingRightCost`. -/
lemma diagMatchingRightCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j =
      match m.symm j with
      | some i => dist (D₁ i) (D₂ j)
      | none => dist (D₂ j) (diagonalProj (D₂ j)) := rfl

/-- Evaluation of `diagMatchingRightCost` when `m.symm j = some i`. -/
lemma diagMatchingRightCost_of_symm_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} {i : ι₁} (h : m.symm j = some i) :
    diagMatchingRightCost D₁ D₂ m j = dist (D₁ i) (D₂ j) := by
  simp [diagMatchingRightCost_def, h]

/-- Evaluation of `diagMatchingRightCost` when `m i = some j`. -/
lemma diagMatchingRightCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    diagMatchingRightCost D₁ D₂ m j = dist (D₁ i) (D₂ j) :=
  diagMatchingRightCost_of_symm_eq_some D₁ D₂ m ((m.eq_some_iff).mpr h)

/-- Evaluation of `diagMatchingRightCost` when `m.symm j = none`. -/
@[simp, grind =]
lemma diagMatchingRightCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} (h : m.symm j = none) :
    diagMatchingRightCost D₁ D₂ m j = dist (D₂ j) (diagonalProj (D₂ j)) := by
  simp [diagMatchingRightCost_def, h]

/-- Duality between `diagMatchingRightCost` on `m` and `diagMatchingLeftCost` on `m.symm`. -/
lemma diagMatchingRightCost_eq_leftCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j = diagMatchingLeftCost D₂ D₁ m.symm j := by
  rcases h : m.symm j with _ | i
  · rw [diagMatchingRightCost_of_eq_none _ _ _ h, diagMatchingLeftCost_of_eq_none _ _ _ h]
  · rw [diagMatchingRightCost_of_symm_eq_some _ _ _ h, diagMatchingLeftCost_of_eq_some _ _ _ h,
      dist_comm]

/-- Nonnegativity of `diagMatchingRightCost`. -/
lemma diagMatchingRightCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : 0 ≤ diagMatchingRightCost D₁ D₂ m j := by
  rw [diagMatchingRightCost_eq_leftCost_symm]
  exact diagMatchingLeftCost_nonneg D₂ D₁ m.symm j

/-- Total diagonal-padded $L^\infty$ matching cost of $m : \iota_1 \simeq. \iota_2$, defined as
the maximum of the left and right index suprema and taking value $0$ on empty index factors. -/
noncomputable def diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ℝ :=
  max
    (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' h₁ (diagMatchingLeftCost D₁ D₂ m) else 0)
    (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
      Finset.univ.sup' h₂ (diagMatchingRightCost D₁ D₂ m) else 0)

/-- Definitional unfolding of `diagMatchingCost`. -/
lemma diagMatchingCost_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₁ D₂ m =
      max
        (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
          Finset.univ.sup' h₁ (diagMatchingLeftCost D₁ D₂ m) else 0)
        (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
          Finset.univ.sup' h₂ (diagMatchingRightCost D₁ D₂ m) else 0) := rfl

/-- On empty left and right index types, `diagMatchingCost` evaluates to $0$. -/
@[simp, grind =]
lemma diagMatchingCost_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₁ D₂ m = 0 := by
  simp [diagMatchingCost_def]

/-- Every left index cost is bounded above by `diagMatchingCost`. -/
lemma diagMatchingLeftCost_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagMatchingLeftCost D₁ D₂ m i ≤ diagMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [diagMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagMatchingLeftCost D₁ D₂ m) (Finset.mem_univ i)).trans (le_max_left _ _)

/-- Every right index cost is bounded above by `diagMatchingCost`. -/
lemma diagMatchingRightCost_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j ≤ diagMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [diagMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagMatchingRightCost D₁ D₂ m) (Finset.mem_univ j)).trans
    (le_max_right _ _)

/-- Nonnegativity of `diagMatchingCost`. -/
lemma diagMatchingCost_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ diagMatchingCost D₁ D₂ m := by
  rw [diagMatchingCost_def]
  by_cases h₁ : (Finset.univ : Finset ι₁).Nonempty
  · obtain ⟨i, hi⟩ := h₁
    rw [dite_eq_left ⟨i, hi⟩]
    exact ((diagMatchingLeftCost_nonneg D₁ D₂ m i).trans
      (Finset.le_sup' (diagMatchingLeftCost D₁ D₂ m) hi)).trans (le_max_left _ _)
  · rw [dite_eq_right h₁]; exact le_max_left _ _

/-- Exact upper-bound characterization of `diagMatchingCost` across all finite index types. -/
@[grind =]
theorem diagMatchingCost_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (δ : ℝ) :
    diagMatchingCost D₁ D₂ m ≤ δ ↔
      0 ≤ δ ∧ (∀ i : ι₁, diagMatchingLeftCost D₁ D₂ m i ≤ δ) ∧
        (∀ j : ι₂, diagMatchingRightCost D₁ D₂ m j ≤ δ) := by
  constructor
  · intro h
    exact ⟨(diagMatchingCost_nonneg D₁ D₂ m).trans h,
      fun i ↦ (diagMatchingLeftCost_le_diagMatchingCost D₁ D₂ m i).trans h,
      fun j ↦ (diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m j).trans h⟩
  · rintro ⟨hδ, hL, hR⟩
    rw [diagMatchingCost_def, max_le_iff]
    constructor
    · split_ifs with h₁
      · exact (Finset.sup'_le_iff h₁ _).mpr fun i _ ↦ hL i
      · exact hδ
    · split_ifs with h₂
      · exact (Finset.sup'_le_iff h₂ _).mpr fun j _ ↦ hR j
      · exact hδ

/-- Upper bound criterion for `diagMatchingCost` from matched and unmatched bounds. -/
lemma diagMatchingCost_le_of_bounds [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ)
    (hleft : ∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ)
    (hright : ∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) :
    diagMatchingCost D₁ D₂ m ≤ δ := by
  rw [diagMatchingCost_le_iff]
  refine ⟨hδ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : m i with _ | j
    · rw [diagMatchingLeftCost_of_eq_none _ _ _ h]; exact hleft i h
    · rw [diagMatchingLeftCost_of_eq_some _ _ _ h]; exact hpair i j h
  · rcases h : m.symm j with _ | i
    · rw [diagMatchingRightCost_of_eq_none _ _ _ h]; exact hright j h
    · rw [diagMatchingRightCost_of_symm_eq_some _ _ _ h]
      exact hpair i j ((m.eq_some_iff).mp h)

/-- Symmetry of `diagMatchingCost` under `PEquiv.symm`. -/
lemma diagMatchingCost_symm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₂ D₁ m.symm = diagMatchingCost D₁ D₂ m := by
  apply le_antisymm <;> rw [diagMatchingCost_le_iff]
  · refine ⟨diagMatchingCost_nonneg D₁ D₂ m, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [← diagMatchingRightCost_eq_leftCost_symm]
      exact diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m j
    · rw [diagMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm]
      exact diagMatchingLeftCost_le_diagMatchingCost D₁ D₂ m i
  · refine ⟨diagMatchingCost_nonneg D₂ D₁ m.symm, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := diagMatchingRightCost_le_diagMatchingCost D₂ D₁ m.symm i
      rwa [diagMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm] at h
    · rw [diagMatchingRightCost_eq_leftCost_symm]
      exact diagMatchingLeftCost_le_diagMatchingCost D₂ D₁ m.symm j

end DiagMatchingCosts

/-! ### Diagonal-padded $L^\infty$ bottleneck distance and properties -/

section DiagBottleneckDist

variable {ι ι₁ ι₂ ι₃ κ₁ κ₂ : Type*}

/-- Diagonal-padded $L^\infty$ bottleneck distance
$\min_{m : \iota_1 \simeq. \iota_2} \mathrm{diagMatchingCost}(D_1, D_2, m)$ between finite planar
persistence diagrams. -/
noncomputable def diagBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ := by
  classical
  let _ : Fintype (ι₁ ≃. ι₂) :=
    Fintype.ofInjective (fun m : ι₁ ≃. ι₂ ↦ (m : ι₁ → Option ι₂)) DFunLike.coe_injective
  exact Finset.univ.inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂)

/-- Infimum characterization of `diagBottleneckDist` over `Set.univ`. -/
lemma diagBottleneckDist_eq_sInf [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = sInf ((diagMatchingCost D₁ D₂) '' Set.univ) := by
  rw [diagBottleneckDist, Finset.inf'_eq_csInf_image]
  simp

/-- Attainment of `diagBottleneckDist` by an optimal partial equivalence
$m : \iota_1 \simeq. \iota_2$. -/
theorem exists_pequiv_diagMatchingCost_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, diagMatchingCost D₁ D₂ m = diagBottleneckDist D₁ D₂ := by
  classical
  let _ : Fintype (ι₁ ≃. ι₂) :=
    Fintype.ofInjective (fun m : ι₁ ≃. ι₂ ↦ (m : ι₁ → Option ι₂)) DFunLike.coe_injective
  have heq : diagBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂) := by
    rw [diagBottleneckDist_eq_sInf, Finset.inf'_eq_csInf_image]; simp
  rw [heq]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂)
  exact ⟨m, hm.symm⟩

/-- Every partial equivalence has matching cost at least `diagBottleneckDist`. -/
lemma diagBottleneckDist_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagBottleneckDist D₁ D₂ ≤ diagMatchingCost D₁ D₂ m := by
  classical
  let _ : Fintype (ι₁ ≃. ι₂) :=
    Fintype.ofInjective (fun m : ι₁ ≃. ι₂ ↦ (m : ι₁ → Option ι₂)) DFunLike.coe_injective
  have heq : diagBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂) := by
    rw [diagBottleneckDist_eq_sInf, Finset.inf'_eq_csInf_image]; simp
  rw [heq]
  exact Finset.inf'_le (diagMatchingCost D₁ D₂) (Finset.mem_univ m)

/-- Existential upper-bound characterization of `diagBottleneckDist D₁ D₂ ≤ δ`. -/
@[simp, grind =]
lemma diagBottleneckDist_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    diagBottleneckDist D₁ D₂ ≤ δ ↔ ∃ m : ι₁ ≃. ι₂, diagMatchingCost D₁ D₂ m ≤ δ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_pequiv_diagMatchingCost_eq D₁ D₂
    exact ⟨m, hm.trans_le h⟩
  · rintro ⟨m, hm⟩
    exact (diagBottleneckDist_le_diagMatchingCost D₁ D₂ m).trans hm

/-- Universal lower-bound characterization of `δ ≤ diagBottleneckDist D₁ D₂`. -/
@[simp, grind =]
lemma le_diagBottleneckDist_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ diagBottleneckDist D₁ D₂ ↔ ∀ m : ι₁ ≃. ι₂, δ ≤ diagMatchingCost D₁ D₂ m := by
  constructor
  · intro h m
    exact h.trans (diagBottleneckDist_le_diagMatchingCost D₁ D₂ m)
  · intro h
    obtain ⟨m, hm⟩ := exists_pequiv_diagMatchingCost_eq D₁ D₂
    exact (h m).trans_eq hm

/-- On empty left and right index types, `diagBottleneckDist` evaluates to $0$. -/
@[simp, grind =]
lemma diagBottleneckDist_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagMatchingCost_eq D₁ D₂
  rw [← hm, diagMatchingCost_of_isEmpty]

/-- Nonnegativity of `diagBottleneckDist`. -/
theorem diagBottleneckDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : 0 ≤ diagBottleneckDist D₁ D₂ :=
  (le_diagBottleneckDist_iff D₁ D₂ 0).mpr (diagMatchingCost_nonneg D₁ D₂)

/-- Exact equivalence between `diagBottleneckDist D₁ D₂ ≤ δ` and
`IsDiagBottleneckMatched D₁ D₂ δ` (automatically forcing $0 \le \delta$). -/
theorem diagBottleneckDist_le_iff_isDiagBottleneckMatched [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    diagBottleneckDist D₁ D₂ ≤ δ ↔ IsDiagBottleneckMatched D₁ D₂ δ := by
  rw [diagBottleneckDist_le_iff, isDiagBottleneckMatched_iff]
  constructor
  · rintro ⟨m, hm⟩
    rcases (diagMatchingCost_le_iff D₁ D₂ m δ).mp hm with ⟨hδ, hL, hR⟩
    refine ⟨hδ, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · simpa [diagMatchingLeftCost_of_eq_some _ _ _ hij] using hL i
    · simpa [diagMatchingLeftCost_of_eq_none _ _ _ hi] using hL i
    · simpa [diagMatchingRightCost_of_eq_none _ _ _ hj] using hR j
  · rintro ⟨hδ, m, hpair, hleft, hright⟩
    exact ⟨m, diagMatchingCost_le_of_bounds hδ hpair hleft hright⟩

/-- Reflexivity of `diagBottleneckDist`: `diagBottleneckDist D D = 0`. -/
@[simp, grind =]
theorem diagBottleneckDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    diagBottleneckDist D D = 0 :=
  le_antisymm
    ((diagBottleneckDist_le_iff_isDiagBottleneckMatched D D 0).mpr (IsDiagBottleneckMatched.refl D))
    (diagBottleneckDist_nonneg D D)

/-- Symmetry of `diagBottleneckDist` across arbitrary finite index types. -/
theorem diagBottleneckDist_comm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = diagBottleneckDist D₂ D₁ := by
  apply le_antisymm
  · exact (diagBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mpr
      ((diagBottleneckDist_le_iff_isDiagBottleneckMatched D₂ D₁ _).mp le_rfl).symm
  · exact (diagBottleneckDist_le_iff_isDiagBottleneckMatched D₂ D₁ _).mpr
      ((diagBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mp le_rfl).symm

/-- Triangle inequality for `diagBottleneckDist` across finite index types
$\iota_1, \iota_2, \iota_3$. -/
theorem diagBottleneckDist_triangle [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₃ ≤ diagBottleneckDist D₁ D₂ + diagBottleneckDist D₂ D₃ :=
  (diagBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₃ _).mpr
    (((diagBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mp le_rfl).trans
      ((diagBottleneckDist_le_iff_isDiagBottleneckMatched D₂ D₃ _).mp le_rfl))

private lemma diagBottleneckDist_comp_equiv_le [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) ≤ diagBottleneckDist D₁ D₂ := by
  obtain ⟨hδ, m, hpair, hleft, hright⟩ :=
    (diagBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mp le_rfl
  rw [diagBottleneckDist_le_iff_isDiagBottleneckMatched]
  refine ⟨hδ, e₁.toPEquiv.trans (m.trans e₂.symm.toPEquiv),
    fun k₁ k₂ hk ↦ ?_, fun k₁ hk ↦ ?_, fun k₂ hk ↦ ?_⟩
  · rcases (PEquiv.trans_eq_some _ _ k₁ k₂).mp hk with ⟨i₁, hi₁, hm₂⟩
    simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi₁; subst hi₁
    rcases (PEquiv.trans_eq_some _ _ (e₁ k₁) k₂).mp hm₂ with ⟨i₂, hmi, hi₂⟩
    simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi₂; subst hi₂
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using hpair (e₁ k₁) i₂ hmi
  · have hnone : m (e₁ k₁) = none := by
      rcases hopt : m (e₁ k₁) with _ | i₂
      · rfl
      · have hsome :
            (e₁.toPEquiv.trans (m.trans e₂.symm.toPEquiv)) k₁ = some (e₂.symm i₂) :=
          (PEquiv.trans_eq_some _ _ _ _).mpr
            ⟨e₁ k₁, rfl, (PEquiv.trans_eq_some _ _ _ _).mpr ⟨i₂, hopt, rfl⟩⟩
        exact absurd hsome (by simp [hk])
    simpa [Function.comp_apply] using hleft (e₁ k₁) hnone
  · have hnone : m.symm (e₂ k₂) = none := by
      rcases hopt : m.symm (e₂ k₂) with _ | i₁
      · rfl
      · have hsome :
            (e₁.toPEquiv.trans (m.trans e₂.symm.toPEquiv)).symm k₂ = some (e₁.symm i₁) := by
          rw [PEquiv.eq_some_iff]
          exact (PEquiv.trans_eq_some _ _ _ _).mpr
            ⟨i₁, by simp,
              (PEquiv.trans_eq_some _ _ _ _).mpr ⟨e₂ k₂, (m.eq_some_iff).mp hopt, by simp⟩⟩
        exact absurd hsome (by simp [hk])
    simpa [Function.comp_apply] using hright (e₂ k₂) hnone

/-- Bijective reindexing invariance of `diagBottleneckDist` along $e_1 : \kappa_1 \simeq \iota_1$
and $e_2 : \kappa_2 \simeq \iota_2$. -/
theorem diagBottleneckDist_comp_equiv [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) = diagBottleneckDist D₁ D₂ := by
  refine le_antisymm (diagBottleneckDist_comp_equiv_le D₁ D₂ e₁ e₂) ?_
  have heq₁ : (D₁ ∘ e₁) ∘ e₁.symm = D₁ := funext fun _ ↦ by simp
  have heq₂ : (D₂ ∘ e₂) ∘ e₂.symm = D₂ := funext fun _ ↦ by simp
  simpa [heq₁, heq₂] using diagBottleneckDist_comp_equiv_le (D₁ ∘ e₁) (D₂ ∘ e₂) e₁.symm e₂.symm

/-- Left reindexing invariance of `diagBottleneckDist`. -/
theorem diagBottleneckDist_comp_equiv_left [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) :
    diagBottleneckDist (D₁ ∘ e₁) D₂ = diagBottleneckDist D₁ D₂ :=
  diagBottleneckDist_comp_equiv D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `diagBottleneckDist`. -/
theorem diagBottleneckDist_comp_equiv_right [Fintype ι₁] [Fintype ι₂] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₂ : κ₂ ≃ ι₂) :
    diagBottleneckDist D₁ (D₂ ∘ e₂) = diagBottleneckDist D₁ D₂ :=
  diagBottleneckDist_comp_equiv D₁ D₂ (Equiv.refl ι₁) e₂

/-- Diagonal-padded $L^\infty$ bottleneck distance is bounded above by the fixed-index bijection
$L^\infty$ bottleneck distance on any common finite index type. -/
theorem diagBottleneckDist_le_bijectionBottleneckDist [Fintype ι] (D₁ D₂ : ι → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ ≤ bijectionBottleneckDist dist D₁ D₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq dist D₁ D₂
  rw [← hσ, diagBottleneckDist_le_iff_isDiagBottleneckMatched]
  exact ⟨bijectionMatchingCost_dist_nonneg D₁ D₂ σ, σ.toPEquiv,
    by rintro i _ ⟨rfl⟩; exact apply_le_bijectionMatchingCost dist D₁ D₂ σ i,
    by simp, fun j hj ↦ by rw [← Equiv.toPEquiv_symm] at hj; simp at hj⟩

end DiagBottleneckDist

/-! ### Concrete strict-separation witnesses on `Fin 1` and `Fin 2` -/

/-- On `Fin 1`, the single-point diagrams `![(0, 1)]` and `![(5, 6)]` have diagonal-padded
$L^\infty$ bottleneck distance $1 / 2$. -/
theorem diagBottleneckDist_finOne_zero_one_five_six :
    diagBottleneckDist (![(0, 1)] : Fin 1 → ℝ × ℝ) (![(5, 6)] : Fin 1 → ℝ × ℝ) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [diagBottleneckDist_le_iff_isDiagBottleneckMatched]
    exact isDiagBottleneckMatched_of_forall_dist_diagonalProj_le (by norm_num)
      (fun i ↦ by fin_cases i; rw [dist_diagonalProj]; norm_num)
      (fun j ↦ by fin_cases j; rw [dist_diagonalProj]; norm_num)
  · rw [le_diagBottleneckDist_iff]
    intro m
    refine le_trans ?_ (diagMatchingLeftCost_le_diagMatchingCost _ _ m 0)
    rcases h : m 0 with _ | j
    · rw [diagMatchingLeftCost_of_eq_none _ _ _ h, dist_diagonalProj]; norm_num
    · fin_cases j
      rw [diagMatchingLeftCost_of_eq_some _ _ _ h, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num

/-- On `Fin 1`, the single-point diagrams `![(0, 1)]` and `![(5, 6)]` have bijection $L^\infty$
bottleneck distance $5$. -/
theorem bijectionBottleneckDist_finOne_zero_one_five_six :
    bijectionBottleneckDist dist (![(0, 1)] : Fin 1 → ℝ × ℝ) (![(5, 6)] : Fin 1 → ℝ × ℝ) = 5 := by
  refine le_antisymm ?_ ?_
  · refine (bijectionBottleneckDist_le_bijectionMatchingCost dist _ _ (Equiv.refl (Fin 1))).trans ?_
    refine bijectionMatchingCost_le (by norm_num) fun i ↦ ?_
    fin_cases i
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  · rw [le_bijectionBottleneckDist_iff]
    intro σ
    refine le_trans ?_ (apply_le_bijectionMatchingCost dist _ _ σ 0)
    have hσ0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0
    rw [hσ0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num

/-- Strict separation on `Fin 1`: `diagBottleneckDist = 1 / 2 < 5 = bijectionBottleneckDist dist`
for `![(0, 1)]` vs `![(5, 6)]`. -/
theorem diagBottleneckDist_lt_bijectionBottleneckDist_finOne :
    diagBottleneckDist (![(0, 1)] : Fin 1 → ℝ × ℝ) (![(5, 6)] : Fin 1 → ℝ × ℝ) <
      bijectionBottleneckDist dist (![(0, 1)] : Fin 1 → ℝ × ℝ) (![(5, 6)] : Fin 1 → ℝ × ℝ) := by
  rw [diagBottleneckDist_finOne_zero_one_five_six, bijectionBottleneckDist_finOne_zero_one_five_six]
  norm_num

/-- Strict separation on `Fin 2`: matching `(0, 10)` to `(0, 10)` and projecting `(0, 1)` and
`(5, 6)` to the diagonal gives `diagBottleneckDist ≤ 1 / 2 < 5 ≤ bijectionBottleneckDist dist`. -/
theorem diagBottleneckDist_lt_bijectionBottleneckDist_finTwo :
    diagBottleneckDist (![(0, 10), (0, 1)] : Fin 2 → ℝ × ℝ)
        (![(0, 10), (5, 6)] : Fin 2 → ℝ × ℝ) <
      bijectionBottleneckDist dist (![(0, 10), (0, 1)] : Fin 2 → ℝ × ℝ)
        (![(0, 10), (5, 6)] : Fin 2 → ℝ × ℝ) := by
  have hle : diagBottleneckDist (![(0, 10), (0, 1)] : Fin 2 → ℝ × ℝ)
      (![(0, 10), (5, 6)] : Fin 2 → ℝ × ℝ) ≤ 1 / 2 := by
    rw [diagBottleneckDist_le_iff_isDiagBottleneckMatched]
    let m : Fin 2 ≃. Fin 2 :=
      { toFun := fun i ↦ if i = 0 then some 0 else none
        invFun := fun j ↦ if j = 0 then some 0 else none
        inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }
    refine ⟨by norm_num, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢
    · fin_cases i
      · simp [m] at hi
      · dsimp; rw [dist_diagonalProj]; norm_num
    · fin_cases j
      · simp [m, PEquiv.symm] at hj
      · dsimp; rw [dist_diagonalProj]; norm_num
  have hge : (5 : ℝ) ≤ bijectionBottleneckDist dist (![(0, 10), (0, 1)] : Fin 2 → ℝ × ℝ)
      (![(0, 10), (5, 6)] : Fin 2 → ℝ × ℝ) := by
    rw [le_bijectionBottleneckDist_iff]
    intro σ
    refine le_trans ?_ (apply_le_bijectionMatchingCost dist _ _ σ 1)
    generalize σ 1 = j
    fin_cases j <;> (rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num)
  linarith

end AlgebraicTopology
