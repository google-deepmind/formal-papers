module

public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Solutions of Linear Diophantine Equations and Circuit Convex Hulls

This module develops the combinatorial and polyhedral geometry of minimal nonnegative integer
solutions of homogeneous linear Diophantine equations `∑ k, w k * y k = 0`, proved unconditionally
under standard Lean axioms:

- **Minimal positive partition product bound**: `Optimization.mul_le_sum_of_no_proper_subsum_eq`
  and its universe-polymorphic `Fintype` counterpart
  `Optimization.card_mul_card_le_sum_of_no_proper_subsum_eq`, proving by modular prefix-sum
  pigeonhole that two sequences of positive integers with equal total sum `S` and no nonempty
  proper equal subsums satisfy `U * V ≤ S`.
- **Homogeneous Diophantine solutions and minimal solutions**: `Optimization.IsDiophantineSol`,
  `Optimization.IsMinimalDiophantineSol`, additive/order characterizations
  `Optimization.isMinimalDiophantineSol_iff_forall_le`, zero-weight unit-coordinate classification
  `Optimization.eq_single_of_isMinimalDiophantineSol_of_weight_eq_zero`, and the positive-negative
  coordinate-sum product inequality `Optimization.posSum_mul_negSum_le_of_isMinimalDiophantineSol`.
- **Sissokho circuit convex-hull theorem and Lambert coordinate bounds**:
  `Optimization.diophantineCircuit`, `Optimization.diophantineCircuitSet`, Sissokho's theorem
  `Optimization.mem_convexHull_insert_zero_diophantineCircuitSet` placing every minimal solution in
  the convex hull of the origin together with the elementary circuits and zero-weight unit vectors,
  Lambert's coordinate upper bounds `Optimization.apply_le_of_isMinimalDiophantineSol_of_pos`,
  `Optimization.apply_le_of_isMinimalDiophantineSol_of_neg`, and
  `Optimization.apply_le_max_one_of_isMinimalDiophantineSol`, and explicit sharpness and tightness
  witnesses on `Fin 3` and `Fin 2`.

## Main declarations

- `Optimization.mul_le_sum_of_no_proper_subsum_eq`,
  `Optimization.card_mul_card_le_sum_of_no_proper_subsum_eq`: modular pigeonhole product bound for
  minimal positive integer equations without nonempty proper equal subsums.
- `Optimization.IsDiophantineSol`, `Optimization.IsMinimalDiophantineSol`,
  `Optimization.isMinimalDiophantineSol_iff_forall_le`: homogeneous linear Diophantine solutions
  and Hilbert-minimal nonzero solutions in `α → ℕ`.
- `Optimization.eq_single_of_isMinimalDiophantineSol_of_weight_eq_zero`,
  `Optimization.posSum_mul_negSum_le_of_isMinimalDiophantineSol`: zero-weight support structure and
  the bipartite coordinate-sum product bound.
- `Optimization.diophantineCircuit`, `Optimization.diophantineCircuitSet`,
  `Optimization.mem_convexHull_insert_zero_diophantineCircuitSet`: elementary Diophantine circuits
  and Sissokho's convex-hull containment theorem.
- `Optimization.apply_le_of_isMinimalDiophantineSol_of_pos`,
  `Optimization.apply_le_of_isMinimalDiophantineSol_of_neg`,
  `Optimization.apply_le_max_one_of_isMinimalDiophantineSol`: Lambert's sharp coordinate height
  bounds for minimal solutions.
- `Optimization.isMinimalDiophantineSol_benchmark_fin_three`,
  `Optimization.notMem_convexHull_diophantineCircuitSet_benchmark_fin_three`,
  `Optimization.isMinimalDiophantineSol_tight_fin_two`: concrete benchmark, origin-necessity
  sharpness, and equality-tightness witnesses.

## References

* Martin Henk, Stefan Kuhlmann, Robert Weismantel, *On Lattice Width of Lattice-Free Polyhedra
  and Height of Hilbert Bases*, arXiv:2110.02893 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Disjoint-proper-subsum product bound -/

section SubsumProductBound

private def finSeg {n : ℕ} (i₁ i₂ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ i₁ ≤ k ∧ k < i₂

private lemma prefixSum_lt_sum {n : ℕ} (hn : 1 ≤ n) {γ : Fin n → ℕ} (hγ : ∀ k, 1 ≤ γ k)
    (i : Fin n) :
    ∑ k ∈ Finset.univ.filter (· < i), γ k < ∑ k, γ k := by
  let top : Fin n := ⟨n - 1, by omega⟩
  have htop : top ∈ Finset.univ.filter (fun k ↦ ¬ k < i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_iff_val_le_val, top]
    omega
  have hle : γ top ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < i), γ k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) htop
  have h1 : 1 ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k < i), γ k := le_trans (hγ top) hle
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· < i) γ
  omega

private lemma prefixSum_add_finSeg {n : ℕ} (γ : Fin n → ℕ) {i₁ i₂ : Fin n} (h : i₁ ≤ i₂) :
    (∑ k ∈ Finset.univ.filter (· < i₁), γ k) + ∑ k ∈ finSeg i₁ i₂, γ k =
      ∑ k ∈ Finset.univ.filter (· < i₂), γ k := by
  have hdisj : Disjoint (Finset.univ.filter (· < i₁)) (finSeg i₁ i₂) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finSeg] at hk₁ hk₂
    exact not_lt_of_ge hk₂.1 hk₁
  rw [← Finset.sum_union hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, finSeg]
  exact ⟨fun hk ↦ hk.elim (fun hlt ↦ lt_of_lt_of_le hlt h) And.right,
    fun hk ↦ if hlt : k < i₁ then Or.inl hlt else Or.inr ⟨le_of_not_gt hlt, hk⟩⟩

private lemma finSeg_nonempty {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    (finSeg i₁ i₂).Nonempty :=
  ⟨i₁, by simp [finSeg, h]⟩

private lemma finSeg_ne_univ {n : ℕ} {i₁ i₂ : Fin n} :
    finSeg i₁ i₂ ≠ Finset.univ := by
  intro heq
  have hi₂ : i₂ ∈ finSeg i₁ i₂ := heq ▸ Finset.mem_univ i₂
  simp [finSeg] at hi₂

private lemma finSeg_sum_pos {n : ℕ} {γ : Fin n → ℕ} (hγ : ∀ k, 1 ≤ γ k) {i₁ i₂ : Fin n}
    (h : i₁ < i₂) :
    1 ≤ ∑ k ∈ finSeg i₁ i₂, γ k := by
  have hi₁ : i₁ ∈ finSeg i₁ i₂ := by simp [finSeg, h]
  have hle : γ i₁ ≤ ∑ k ∈ finSeg i₁ i₂, γ k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁
  exact le_trans (hγ i₁) hle

private lemma eq_of_prefix_diff_dvd_of_le {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {α : Fin U → ℕ} {β : Fin V → ℕ} (hα : ∀ i, 1 ≤ α i) (hβ : ∀ j, 1 ≤ β j)
    (hsum : ∑ i, α i = ∑ j, β j)
    (hmin : ∀ (I : Finset (Fin U)) (J : Finset (Fin V)),
      (I.Nonempty ∨ J.Nonempty) → (I ≠ Finset.univ ∨ J ≠ Finset.univ) →
      ∑ i ∈ I, α i ≠ ∑ j ∈ J, β j)
    {i₁ i₂ : Fin U} {j₁ j₂ : Fin V} (hi : i₁ ≤ i₂)
    (hdvd : ((∑ i, α i : ℕ) : ℤ) ∣
      (((∑ k ∈ Finset.univ.filter (· < i₂), α k : ℕ) : ℤ) -
        (∑ l ∈ Finset.univ.filter (· < j₂), β l : ℕ)) -
      (((∑ k ∈ Finset.univ.filter (· < i₁), α k : ℕ) : ℤ) -
        (∑ l ∈ Finset.univ.filter (· < j₁), β l : ℕ))) :
    (i₁, j₁) = (i₂, j₂) := by
  set S : ℕ := ∑ i, α i
  let A : Fin U → ℕ := fun i ↦ ∑ k ∈ Finset.univ.filter (· < i), α k
  let B : Fin V → ℕ := fun j ↦ ∑ l ∈ Finset.univ.filter (· < j), β l
  have hAi₂_lt : A i₂ < S := prefixSum_lt_sum hU hα i₂
  have hBj₁_lt : B j₁ < S := hsum.symm ▸ prefixSum_lt_sum hV hβ j₁
  have hBj₂_lt : B j₂ < S := hsum.symm ▸ prefixSum_lt_sum hV hβ j₂
  have hA_seg := prefixSum_add_finSeg α hi
  have hAi_le : A i₁ ≤ A i₂ := by
    change ∑ k ∈ Finset.univ.filter (· < i₁), α k ≤ ∑ k ∈ Finset.univ.filter (· < i₂), α k
    omega
  rcases hdvd with ⟨q, hdiff_eq⟩
  change ((A i₂ : ℤ) - (B j₂ : ℤ)) - ((A i₁ : ℤ) - (B j₁ : ℤ)) = (S : ℤ) * q at hdiff_eq
  have hlow : -(S : ℤ) < (S : ℤ) * q := by omega
  have hhigh : (S : ℤ) * q < 2 * (S : ℤ) := by omega
  have hq_gt : -1 < q := by nlinarith
  have hq_lt : q < 2 := by nlinarith
  rcases (by omega : q = 0 ∨ q = 1) with hq0 | hq1
  · have hAB : (A i₂ : ℤ) - (A i₁ : ℤ) = (B j₂ : ℤ) - (B j₁ : ℤ) := by
      rw [hq0, mul_zero] at hdiff_eq
      linarith
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · have hBeq : B j₁ = B j₂ := by omega
      have hjeq : j₁ = j₂ := by
        rcases lt_trichotomy j₁ j₂ with hj_lt | rfl | hj_gt
        · have h1 := prefixSum_add_finSeg β (le_of_lt hj_lt)
          have h2 := finSeg_sum_pos hβ hj_lt
          change ∑ l ∈ Finset.univ.filter (· < j₁), β l =
            ∑ l ∈ Finset.univ.filter (· < j₂), β l at hBeq
          omega
        · rfl
        · have h1 := prefixSum_add_finSeg β (le_of_lt hj_gt)
          have h2 := finSeg_sum_pos hβ hj_gt
          change ∑ l ∈ Finset.univ.filter (· < j₁), β l =
            ∑ l ∈ Finset.univ.filter (· < j₂), β l at hBeq
          omega
      exact Prod.ext rfl hjeq
    · have hApos := finSeg_sum_pos hα hi_lt
      have hB_lt : B j₁ < B j₂ := by
        change A i₁ + ∑ k ∈ finSeg i₁ i₂, α k = A i₂ at hA_seg
        omega
      have hj_lt : j₁ < j₂ := by
        by_contra hnot
        have hB_seg := prefixSum_add_finSeg β (le_of_not_gt hnot)
        change B j₂ + ∑ l ∈ finSeg j₂ j₁, β l = B j₁ at hB_seg
        omega
      have hB_seg := prefixSum_add_finSeg β (le_of_lt hj_lt)
      have hsum_eq : ∑ k ∈ finSeg i₁ i₂, α k = ∑ l ∈ finSeg j₁ j₂, β l := by
        change A i₁ + ∑ k ∈ finSeg i₁ i₂, α k = A i₂ at hA_seg
        change B j₁ + ∑ l ∈ finSeg j₁ j₂, β l = B j₂ at hB_seg
        omega
      exact False.elim (hmin (finSeg i₁ i₂) (finSeg j₁ j₂)
        (Or.inl (finSeg_nonempty hi_lt)) (Or.inl finSeg_ne_univ) hsum_eq)
  · have hAB : (S : ℤ) - ((A i₂ : ℤ) - (A i₁ : ℤ)) = (B j₁ : ℤ) - (B j₂ : ℤ) := by
      rw [hq1, mul_one] at hdiff_eq
      linarith
    have hi_lt : i₁ < i₂ := by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · omega
      · exact hlt
    have hj_gt : j₂ < j₁ := by
      by_contra hnot
      have hB_seg := prefixSum_add_finSeg β (le_of_not_gt hnot)
      change B j₁ + ∑ l ∈ finSeg j₁ j₂, β l = B j₂ at hB_seg
      omega
    have hB_seg := prefixSum_add_finSeg β (le_of_lt hj_gt)
    let I : Finset (Fin U) := Finset.univ \ finSeg i₁ i₂
    have hI_nonempty : I.Nonempty :=
      ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, by simp [finSeg]⟩⟩
    have hI_ne_univ : I ≠ Finset.univ := by
      intro heq
      have hi₁_mem : i₁ ∈ I := heq ▸ Finset.mem_univ i₁
      simp [I, finSeg, hi_lt] at hi₁_mem
    have hI_sdiff := Finset.sum_sdiff (Finset.subset_univ (finSeg i₁ i₂)) (f := α)
    have hsum_eq : ∑ k ∈ I, α k = ∑ l ∈ finSeg j₂ j₁, β l := by
      change A i₁ + ∑ k ∈ finSeg i₁ i₂, α k = A i₂ at hA_seg
      change B j₂ + ∑ l ∈ finSeg j₂ j₁, β l = B j₁ at hB_seg
      change ∑ k ∈ I, α k + ∑ k ∈ finSeg i₁ i₂, α k = S at hI_sdiff
      omega
    exact False.elim (hmin I (finSeg j₂ j₁)
      (Or.inl hI_nonempty) (Or.inl hI_ne_univ) hsum_eq)

/-- **Minimal positive partition product bound**: if `α : Fin U → ℕ` and `β : Fin V → ℕ` (`1 ≤ U`,
`1 ≤ V`) have strictly positive entries, equal total sum `S = ∑ i, α i = ∑ j, β j`, and no nonempty
proper pair of subsets `(I, J)` with equal subsums, then `U * V ≤ ∑ i, α i`. -/
theorem mul_le_sum_of_no_proper_subsum_eq {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {α : Fin U → ℕ} {β : Fin V → ℕ} (hα : ∀ i, 1 ≤ α i) (hβ : ∀ j, 1 ≤ β j)
    (hsum : ∑ i, α i = ∑ j, β j)
    (hmin : ∀ (I : Finset (Fin U)) (J : Finset (Fin V)),
      (I.Nonempty ∨ J.Nonempty) → (I ≠ Finset.univ ∨ J ≠ Finset.univ) →
      ∑ i ∈ I, α i ≠ ∑ j ∈ J, β j) :
    U * V ≤ ∑ i, α i := by
  set S : ℕ := ∑ i, α i
  have hS_pos : 1 ≤ S := by
    let i₀ : Fin U := ⟨0, by omega⟩
    have hle : α i₀ ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    exact le_trans (hα i₀) hle
  obtain ⟨m, hm⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  let A : Fin U → ℕ := fun i ↦ ∑ k ∈ Finset.univ.filter (· < i), α k
  let B : Fin V → ℕ := fun j ↦ ∑ l ∈ Finset.univ.filter (· < j), β l
  let φ : Fin U × Fin V → ZMod (m + 1) := fun p ↦
    (((A p.1 : ℤ) - (B p.2 : ℤ) : ℤ) : ZMod (m + 1))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hφ
    rcases le_total i₁ i₂ with hi | hi
    · have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (m + 1)).mp hφ
      rw [← hm] at hdvd
      exact eq_of_prefix_diff_dvd_of_le hU hV hα hβ hsum hmin hi hdvd
    · have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (m + 1)).mp hφ.symm
      rw [← hm] at hdvd
      exact (eq_of_prefix_diff_dvd_of_le hU hV hα hβ hsum hmin hi hdvd).symm
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simpa [Fintype.card_prod, ZMod.card, ← hm] using hcard

/-- Universe-polymorphic `Fintype` form of `Optimization.mul_le_sum_of_no_proper_subsum_eq`: for
nonempty finite index types `ι` and `κ` and positive integer families `α : ι → ℕ`, `β : κ → ℕ`
with equal total sums and no nonempty proper equal subsums, `card ι * card κ ≤ ∑ i, α i`. -/
theorem card_mul_card_le_sum_of_no_proper_subsum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hι : 1 ≤ Fintype.card ι) (hκ : 1 ≤ Fintype.card κ) {α : ι → ℕ} {β : κ → ℕ}
    (hα : ∀ i, 1 ≤ α i) (hβ : ∀ j, 1 ≤ β j) (hsum : ∑ i, α i = ∑ j, β j)
    (hmin : ∀ (I : Finset ι) (J : Finset κ),
      (I.Nonempty ∨ J.Nonempty) → (I ≠ Finset.univ ∨ J ≠ Finset.univ) →
      ∑ i ∈ I, α i ≠ ∑ j ∈ J, β j) :
    Fintype.card ι * Fintype.card κ ≤ ∑ i, α i := by
  classical
  let e₁ := Fintype.equivFin ι
  let e₂ := Fintype.equivFin κ
  have hsum' : ∑ i : Fin (Fintype.card ι), α (e₁.symm i) =
      ∑ j : Fin (Fintype.card κ), β (e₂.symm j) := by
    rw [Equiv.sum_comp e₁.symm α, Equiv.sum_comp e₂.symm β, hsum]
  have hle := mul_le_sum_of_no_proper_subsum_eq hι hκ
    (fun i ↦ hα (e₁.symm i)) (fun j ↦ hβ (e₂.symm j)) hsum'
    (fun I J hne hproper ↦ by
      let I' : Finset ι := I.map e₁.symm.toEmbedding
      let J' : Finset κ := J.map e₂.symm.toEmbedding
      have hne' : I'.Nonempty ∨ J'.Nonempty :=
        hne.imp (fun h ↦ h.map) (fun h ↦ h.map)
      have hproper' : I' ≠ Finset.univ ∨ J' ≠ Finset.univ := by
        refine hproper.imp (fun hI heq ↦ hI ?_) (fun hJ heq ↦ hJ ?_)
        · ext x
          simpa [I'] using (Finset.eq_univ_iff_forall.mp heq (e₁.symm x))
        · ext y
          simpa [J'] using (Finset.eq_univ_iff_forall.mp heq (e₂.symm y))
      have hne_sum := hmin I' J' hne' hproper'
      simpa [I', J'] using hne_sum)
  rwa [Equiv.sum_comp e₁.symm α] at hle

end SubsumProductBound

/-! ### Homogeneous linear Diophantine equations and minimal solutions -/

section MinimalDiophantineSolutions

/-- A nonnegative integer vector `y : α → ℕ` solves the homogeneous linear Diophantine equation
with weight vector `w : α → ℤ` when `∑ k, w k * (y k : ℤ) = 0`. -/
def IsDiophantineSol {α : Type*} [Fintype α] (w : α → ℤ) (y : α → ℕ) : Prop :=
  ∑ k, w k * (y k : ℤ) = 0

lemma isDiophantineSol_def {α : Type*} [Fintype α] (w : α → ℤ) (y : α → ℕ) :
    IsDiophantineSol w y = (∑ k, w k * (y k : ℤ) = 0) := by
  rfl

@[simp, grind =]
lemma isDiophantineSol_iff {α : Type*} [Fintype α] {w : α → ℤ} {y : α → ℕ} :
    IsDiophantineSol w y ↔ ∑ k, w k * (y k : ℤ) = 0 := by
  rfl

/-- The zero vector solves every homogeneous linear Diophantine equation. -/
theorem isDiophantineSol_zero {α : Type*} [Fintype α] (w : α → ℤ) :
    IsDiophantineSol w 0 := by
  simp [IsDiophantineSol]

/-- Nonnegative integer solutions of a homogeneous linear Diophantine equation are closed under
coordinatewise addition. -/
theorem IsDiophantineSol.add {α : Type*} [Fintype α] {w : α → ℤ} {y₁ y₂ : α → ℕ}
    (h₁ : IsDiophantineSol w y₁) (h₂ : IsDiophantineSol w y₂) :
    IsDiophantineSol w (y₁ + y₂) := by
  rw [isDiophantineSol_iff] at h₁ h₂ ⊢
  calc
    ∑ k, w k * (((y₁ + y₂) k : ℕ) : ℤ)
      = ∑ k, (w k * (y₁ k : ℤ) + w k * (y₂ k : ℤ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pi.add_apply, Nat.cast_add]
          ring
    _ = (∑ k, w k * (y₁ k : ℤ)) + ∑ k, w k * (y₂ k : ℤ) := Finset.sum_add_distrib
    _ = 0 := by omega

/-- Nonnegative integer solutions of a homogeneous linear Diophantine equation are closed under
natural-number scalar multiplication. -/
theorem IsDiophantineSol.nsmul {α : Type*} [Fintype α] {w : α → ℤ} {y : α → ℕ}
    (hy : IsDiophantineSol w y) (c : ℕ) :
    IsDiophantineSol w (c • y) := by
  rw [isDiophantineSol_iff] at hy ⊢
  calc
    ∑ k, w k * (((c • y) k : ℕ) : ℤ)
      = (c : ℤ) * ∑ k, w k * (y k : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
          ring
    _ = 0 := by rw [hy, mul_zero]

/-- If `z ≤ y` are both nonnegative solutions of `w · x = 0`, then `y - z` is also a solution. -/
theorem IsDiophantineSol.sub_of_le {α : Type*} [Fintype α] {w : α → ℤ} {y z : α → ℕ}
    (hy : IsDiophantineSol w y) (hz : IsDiophantineSol w z) (hzy : z ≤ y) :
    IsDiophantineSol w (y - z) := by
  rw [isDiophantineSol_iff] at hy hz ⊢
  have hsub : ∑ k, (w k * (((y - z) k : ℕ) : ℤ) + w k * (z k : ℤ)) = ∑ k, w k * (y k : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (y - z) k + z k = y k := Nat.sub_add_cancel (hzy k)
    have hkZ : (((y - z) k : ℕ) : ℤ) + (z k : ℤ) = (y k : ℤ) := by exact_mod_cast hk
    calc
      w k * (((y - z) k : ℕ) : ℤ) + w k * (z k : ℤ)
        = w k * ((((y - z) k : ℕ) : ℤ) + (z k : ℤ)) := by ring
      _ = w k * (y k : ℤ) := by rw [hkZ]
  rw [Finset.sum_add_distrib] at hsub
  omega

/-- Bipartite positive-weight reformulation of `IsDiophantineSol`: `∑ k, w k * y k = 0` holds if
and only if the weighted coordinate sums over `{k | 0 < w k}` and `{k | w k < 0}` are equal. -/
theorem isDiophantineSol_iff_pos_sum_eq_neg_sum {α : Type*} [Fintype α] {w : α → ℤ}
    {y : α → ℕ} :
    IsDiophantineSol w y ↔
      ∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), (w i).natAbs * y i =
        ∑ j ∈ Finset.univ.filter (fun k ↦ w k < 0), (w j).natAbs * y j := by
  rw [isDiophantineSol_iff]
  have hsplit₁ :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun k ↦ 0 < w k) (fun k ↦ w k * (y k : ℤ))).symm
  have hsplit₂ :=
    (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k ↦ ¬ 0 < w k))
      (fun k ↦ w k < 0) (fun k ↦ w k * (y k : ℤ))).symm
  have hpos : ∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), w i * (y i : ℤ) =
      ((∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), (w i).natAbs * y i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hi]
  have hneg_set : (Finset.univ.filter (fun k ↦ ¬ 0 < w k)).filter (fun k ↦ w k < 0) =
      Finset.univ.filter (fun k ↦ w k < 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hneg : ∑ j ∈ Finset.univ.filter (fun k ↦ w k < 0), w j * (y j : ℤ) =
      -((∑ j ∈ Finset.univ.filter (fun k ↦ w k < 0), (w j).natAbs * y j : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hwj : ((w j).natAbs : ℤ) = -w j := by
      rw [Int.natCast_natAbs, abs_of_neg hj]
    rw [Nat.cast_mul, hwj]
    ring
  have hzero : ∑ k ∈ (Finset.univ.filter (fun k ↦ ¬ 0 < w k)).filter (fun k ↦ ¬ w k < 0),
      w k * (y k : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hwk : w k = 0 := by omega
    simp [hwk]
  rw [hsplit₁, hsplit₂, hneg_set, hpos, hneg, hzero]
  omega

/-- A nonnegative integer vector `y : α → ℕ` is a minimal solution of `w · x = 0` (that is, an
element of the Hilbert basis of the nonnegative kernel cone `{y : α → ℕ | w · y = 0}`) if `y` is
nonzero, solves `w · y = 0`, and admits no nontrivial decomposition `y = z₁ + z₂` into two nonzero
solutions. -/
def IsMinimalDiophantineSol {α : Type*} [Fintype α] (w : α → ℤ) (y : α → ℕ) : Prop :=
  y ≠ 0 ∧ IsDiophantineSol w y ∧
    ∀ z₁ z₂ : α → ℕ, IsDiophantineSol w z₁ → IsDiophantineSol w z₂ →
      y = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0

lemma isMinimalDiophantineSol_def {α : Type*} [Fintype α] (w : α → ℤ) (y : α → ℕ) :
    IsMinimalDiophantineSol w y =
      (y ≠ 0 ∧ IsDiophantineSol w y ∧
        ∀ z₁ z₂ : α → ℕ, IsDiophantineSol w z₁ → IsDiophantineSol w z₂ →
          y = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0) := by
  rfl

lemma isMinimalDiophantineSol_iff {α : Type*} [Fintype α] {w : α → ℤ} {y : α → ℕ} :
    IsMinimalDiophantineSol w y ↔
      y ≠ 0 ∧ IsDiophantineSol w y ∧
        ∀ z₁ z₂ : α → ℕ, IsDiophantineSol w z₁ → IsDiophantineSol w z₂ →
          y = z₁ + z₂ → z₁ = 0 ∨ z₂ = 0 := by
  rfl

/-- Order-ideal characterization of `IsMinimalDiophantineSol`: `y` is minimal if and only if `y`
is a nonzero solution and every coordinatewise smaller solution `z ≤ y` equals `0` or `y`. -/
theorem isMinimalDiophantineSol_iff_forall_le {α : Type*} [Fintype α] {w : α → ℤ}
    {y : α → ℕ} :
    IsMinimalDiophantineSol w y ↔
      y ≠ 0 ∧ IsDiophantineSol w y ∧
        ∀ z : α → ℕ, z ≤ y → IsDiophantineSol w z → z = 0 ∨ z = y := by
  refine ⟨fun ⟨hy0, hysol, hmin⟩ ↦ ⟨hy0, hysol, fun z hzy hz ↦ ?_⟩,
    fun ⟨hy0, hysol, hle⟩ ↦ ⟨hy0, hysol, fun z₁ z₂ hz₁ hz₂ hsum ↦ ?_⟩⟩
  · have hsub_sol : IsDiophantineSol w (y - z) := hysol.sub_of_le hz hzy
    have hadd : y = z + (y - z) := by
      ext k
      exact (Nat.add_sub_of_le (hzy k)).symm
    rcases hmin z (y - z) hz hsub_sol hadd with rfl | hzero
    · exact Or.inl rfl
    · right
      ext k
      have hk : y k - z k = 0 := congrFun hzero k
      have hzk : z k ≤ y k := hzy k
      omega
  · have hz₁_le : z₁ ≤ y := fun k ↦ by
      have hk : y k = z₁ k + z₂ k := by simpa using congrFun hsum k
      change z₁ k ≤ y k
      omega
    rcases hle z₁ hz₁_le hz₁ with rfl | rfl
    · exact Or.inl rfl
    · right
      ext k
      have hk : z₁ k = z₁ k + z₂ k := by simpa using congrFun hsum k
      change z₂ k = 0
      omega

/-- If `y` is a minimal Diophantine solution and `y z > 0` at a zero-weight coordinate `w z = 0`,
then `y` is the standard basis vector `Pi.single z 1`. -/
theorem eq_single_of_isMinimalDiophantineSol_of_weight_eq_zero {α : Type*} [Fintype α]
    [DecidableEq α] {w : α → ℤ} {y : α → ℕ} (hy : IsMinimalDiophantineSol w y) {z : α}
    (hwz : w z = 0) (hyz : 0 < y z) :
    y = Pi.single z 1 := by
  have hsingle_sol : IsDiophantineSol w (Pi.single z 1) := by
    rw [isDiophantineSol_iff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k z with rfl | hne
    · simp [hwz]
    · simp [Pi.single_eq_of_ne hne]
  have hsingle_le : Pi.single z 1 ≤ y := fun k ↦ by
    rcases eq_or_ne k z with rfl | hne
    · simp only [Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hne]
  have hsingle_ne : (Pi.single z 1 : α → ℕ) ≠ 0 := by
    intro h0
    have hz1 := congrFun h0 z
    simp at hz1
  rcases (isMinimalDiophantineSol_iff_forall_le.mp hy).2.2 (Pi.single z 1) hsingle_le hsingle_sol
    with h0 | heq
  · exact False.elim (hsingle_ne h0)
  · exact heq.symm

/-- For every zero-weight coordinate `w z = 0`, the unit vector `Pi.single z 1` is a minimal
Diophantine solution. -/
theorem isMinimalDiophantineSol_single_of_weight_eq_zero {α : Type*} [Fintype α]
    [DecidableEq α] {w : α → ℤ} {z : α} (hwz : w z = 0) :
    IsMinimalDiophantineSol w (Pi.single z 1) := by
  rw [isMinimalDiophantineSol_iff_forall_le]
  refine ⟨?_, ?_, fun u hu _ ↦ ?_⟩
  · intro h0
    have hz1 := congrFun h0 z
    simp at hz1
  · rw [isDiophantineSol_iff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k z with rfl | hne
    · simp [hwz]
    · simp [Pi.single_eq_of_ne hne]
  · have huz : u z ≤ 1 := by simpa [Pi.single_eq_same] using hu z
    have hu_off : ∀ k, k ≠ z → u k = 0 := fun k hne ↦ by
      have hk : u k ≤ (Pi.single z (1 : ℕ) : α → ℕ) k := hu k
      rw [Pi.single_eq_of_ne hne] at hk
      omega
    rcases (by omega : u z = 0 ∨ u z = 1) with huz0 | huz1
    · left
      ext k
      rcases eq_or_ne k z with rfl | hne
      · simp [huz0]
      · simp [hu_off k hne]
    · right
      ext k
      rcases eq_or_ne k z with rfl | hne
      · simp [huz1]
      · simp [hu_off k hne, Pi.single_eq_of_ne hne]

/-- Every minimal Diophantine solution `y` vanishing on zero-weight coordinates has strictly
positive total positive-weight sum `∑_{w_i > 0} |w_i| y_i > 0`. -/
theorem pos_weight_sum_pos_of_isMinimalDiophantineSol {α : Type*} [Fintype α]
    {w : α → ℤ} {y : α → ℕ} (hy : IsMinimalDiophantineSol w y)
    (hzero : ∀ k, w k = 0 → y k = 0) :
    0 < ∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), (w i).natAbs * y i := by
  have hex : ∃ k, 0 < y k := by
    by_contra! hall
    apply hy.1
    ext k
    exact Nat.eq_zero_of_le_zero (hall k)
  rcases hex with ⟨k₀, hk₀⟩
  have hwk₀ : w k₀ ≠ 0 := fun hw0 ↦ by
    have := hzero k₀ hw0
    omega
  have hbal := isDiophantineSol_iff_pos_sum_eq_neg_sum.mp hy.2.1
  rcases lt_or_gt_of_ne hwk₀ with hneg | hpos
  · have hk_mem : k₀ ∈ Finset.univ.filter (fun k ↦ w k < 0) := by simp [hneg]
    have h1 : 1 ≤ (w k₀).natAbs * y k₀ := Nat.mul_pos (Int.natAbs_pos.mpr hwk₀) hk₀
    have hle := Finset.single_le_sum (f := fun j ↦ (w j).natAbs * y j)
      (fun _ _ ↦ Nat.zero_le _) hk_mem
    omega
  · have hk_mem : k₀ ∈ Finset.univ.filter (fun k ↦ 0 < w k) := by simp [hpos]
    have h1 : 1 ≤ (w k₀).natAbs * y k₀ := Nat.mul_pos (Int.natAbs_pos.mpr hwk₀) hk₀
    have hle := Finset.single_le_sum (f := fun i ↦ (w i).natAbs * y i)
      (fun _ _ ↦ Nat.zero_le _) hk_mem
    omega

/-- **Product-of-coordinate-sums bound** (Lambert–Sissokho): for any minimal Diophantine solution
`y` of `w · x = 0` vanishing on zero-weight coordinates, the product of the positive-weight and
negative-weight coordinate sums is at most the common weighted sum
`∑_{w_i > 0} |w_i| y_i`. -/
theorem posSum_mul_negSum_le_of_isMinimalDiophantineSol {α : Type*} [Fintype α]
    {w : α → ℤ} {y : α → ℕ} (hy : IsMinimalDiophantineSol w y)
    (hzero : ∀ k, w k = 0 → y k = 0) :
    (∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), y i) *
      (∑ j ∈ Finset.univ.filter (fun k ↦ w k < 0), y j) ≤
      (∑ i ∈ Finset.univ.filter (fun k ↦ 0 < w k), (w i).natAbs * y i) := by
  classical
  set P : Finset α := Finset.univ.filter (fun k ↦ 0 < w k)
  set Q : Finset α := Finset.univ.filter (fun k ↦ w k < 0)
  have hS_pos : 0 < ∑ i ∈ P, (w i).natAbs * y i :=
    pos_weight_sum_pos_of_isMinimalDiophantineSol hy hzero
  have hbal : ∑ i ∈ P, (w i).natAbs * y i = ∑ j ∈ Q, (w j).natAbs * y j :=
    isDiophantineSol_iff_pos_sum_eq_neg_sum.mp hy.2.1
  have hU_pos : 1 ≤ ∑ i ∈ P, y i := by
    by_contra h0
    have hall : ∀ i ∈ P, y i = 0 := Finset.sum_eq_zero_iff.mp (by omega)
    have hS0 : ∑ i ∈ P, (w i).natAbs * y i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
    omega
  have hV_pos : 1 ≤ ∑ j ∈ Q, y j := by
    by_contra h0
    have hall : ∀ j ∈ Q, y j = 0 := Finset.sum_eq_zero_iff.mp (by omega)
    have hQ0 : ∑ j ∈ Q, (w j).natAbs * y j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hall j hj]
    omega
  let ι := Σ i : P, Fin (y i.val)
  let κ := Σ j : Q, Fin (y j.val)
  have hcard_ι : Fintype.card ι = ∑ i ∈ P, y i := by
    simp [ι, Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach]
  have hcard_κ : Fintype.card κ = ∑ j ∈ Q, y j := by
    simp [κ, Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach]
  let α' : ι → ℕ := fun p ↦ (w p.1.val).natAbs
  let β' : κ → ℕ := fun q ↦ (w q.1.val).natAbs
  have hsum_ι : ∑ p : ι, α' p = ∑ i ∈ P, (w i).natAbs * y i := by
    calc
      ∑ p : ι, α' p = ∑ i : P, ∑ _ : Fin (y i.val), (w i.val).natAbs := Fintype.sum_sigma α'
      _ = ∑ i : P, y i.val * (w i.val).natAbs := by simp
      _ = ∑ i ∈ P.attach, (w i.val).natAbs * y i.val := by
            rw [Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i ∈ P, (w i).natAbs * y i := Finset.sum_attach P (fun i ↦ (w i).natAbs * y i)
  have hsum_κ : ∑ q : κ, β' q = ∑ j ∈ Q, (w j).natAbs * y j := by
    calc
      ∑ q : κ, β' q = ∑ j : Q, ∑ _ : Fin (y j.val), (w j.val).natAbs := Fintype.sum_sigma β'
      _ = ∑ j : Q, y j.val * (w j.val).natAbs := by simp
      _ = ∑ j ∈ Q.attach, (w j.val).natAbs * y j.val := by
            rw [Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j ∈ Q, (w j).natAbs * y j := Finset.sum_attach Q (fun j ↦ (w j).natAbs * y j)
  have hα' : ∀ p : ι, 1 ≤ α' p := fun p ↦
    Int.natAbs_pos.mpr (ne_of_gt (Finset.mem_filter.mp p.1.property).2)
  have hβ' : ∀ q : κ, 1 ≤ β' q := fun q ↦
    Int.natAbs_pos.mpr (ne_of_lt (Finset.mem_filter.mp q.1.property).2)
  have hmin : ∀ (I : Finset ι) (J : Finset κ),
      (I.Nonempty ∨ J.Nonempty) → (I ≠ Finset.univ ∨ J ≠ Finset.univ) →
      ∑ p ∈ I, α' p ≠ ∑ q ∈ J, β' q := by
    intro I J hne hproper heq
    let z : α → ℕ := fun k ↦
      if hk : 0 < w k then
        (Finset.univ.filter fun r : Fin (y k) ↦
          (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩, r⟩ : ι) ∈ I).card
      else if hk' : w k < 0 then
        (Finset.univ.filter fun r : Fin (y k) ↦
          (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk'⟩⟩, r⟩ : κ) ∈ J).card
      else 0
    have hzy : z ≤ y := fun k ↦ by
      dsimp only [z]
      split_ifs
      · exact le_trans (Finset.card_filter_le _ _) (by simp)
      · exact le_trans (Finset.card_filter_le _ _) (by simp)
      · exact Nat.zero_le _
    have hzP : ∑ i ∈ P, (w i).natAbs * z i = ∑ p ∈ I, α' p := by
      rw [← Finset.sum_attach P]
      calc
        ∑ i ∈ P.attach, (w i.val).natAbs * z i.val
          = ∑ i : P, ∑ r : Fin (y i.val), if (⟨i, r⟩ : ι) ∈ I then (w i.val).natAbs else 0 := by
              rw [← Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi_pos : 0 < w i.val := (Finset.mem_filter.mp i.property).2
              have hzi : z i.val =
                  (Finset.univ.filter fun r : Fin (y i.val) ↦ (⟨i, r⟩ : ι) ∈ I).card := by
                simp only [z, hi_pos, ↓reduceDIte]
              rw [hzi, Finset.card_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
        _ = ∑ p : ι, if p ∈ I then α' p else 0 :=
              (Fintype.sum_sigma (fun p : ι ↦ if p ∈ I then α' p else 0)).symm
        _ = ∑ p ∈ I, α' p := by simp [Finset.sum_ite_mem]
    have hzQ : ∑ j ∈ Q, (w j).natAbs * z j = ∑ q ∈ J, β' q := by
      rw [← Finset.sum_attach Q]
      calc
        ∑ j ∈ Q.attach, (w j.val).natAbs * z j.val
          = ∑ j : Q, ∑ r : Fin (y j.val), if (⟨j, r⟩ : κ) ∈ J then (w j.val).natAbs else 0 := by
              rw [← Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj_neg : w j.val < 0 := (Finset.mem_filter.mp j.property).2
              have hj_not_pos : ¬ 0 < w j.val := not_lt_of_gt hj_neg
              have hzj : z j.val =
                  (Finset.univ.filter fun r : Fin (y j.val) ↦ (⟨j, r⟩ : κ) ∈ J).card := by
                simp only [z, hj_not_pos, hj_neg, ↓reduceDIte]
              rw [hzj, Finset.card_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
        _ = ∑ q : κ, if q ∈ J then β' q else 0 :=
              (Fintype.sum_sigma (fun q : κ ↦ if q ∈ J then β' q else 0)).symm
        _ = ∑ q ∈ J, β' q := by simp [Finset.sum_ite_mem]
    have hz_sol : IsDiophantineSol w z :=
      isDiophantineSol_iff_pos_sum_eq_neg_sum.mpr (hzP.trans (heq.trans hzQ.symm))
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      rcases hne with ⟨⟨⟨k, hk⟩, r⟩, hp⟩ | ⟨⟨⟨k, hk⟩, r⟩, hq⟩
      · have hk_pos : 0 < w k := (Finset.mem_filter.mp hk).2
        have hzk : z k = 0 := congrFun hz0 k
        have hmem : r ∈ Finset.univ.filter fun r' : Fin (y k) ↦
            (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩⟩, r'⟩ : ι) ∈ I :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩
        have hpos : 0 < z k := by simpa [z, hk_pos] using Finset.card_pos.mpr ⟨r, hmem⟩
        omega
      · have hk_neg : w k < 0 := (Finset.mem_filter.mp hk).2
        have hk_not_pos : ¬ 0 < w k := not_lt_of_gt hk_neg
        have hzk : z k = 0 := congrFun hz0 k
        have hmem : r ∈ Finset.univ.filter fun r' : Fin (y k) ↦
            (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩⟩, r'⟩ : κ) ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hq⟩
        have hpos : 0 < z k := by
          simpa [z, hk_not_pos, hk_neg] using Finset.card_pos.mpr ⟨r, hmem⟩
        omega
    have hz_ney : z ≠ y := by
      intro hzy_eq
      rcases hproper with hI | hJ
      · have hex : ∃ p : ι, p ∉ I := by
          by_contra! hall
          exact hI (Finset.eq_univ_iff_forall.mpr hall)
        rcases hex with ⟨⟨⟨k, hk⟩, r⟩, hp⟩
        have hk_pos : 0 < w k := (Finset.mem_filter.mp hk).2
        let F := Finset.univ.filter fun r' : Fin (y k) ↦
          (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩⟩, r'⟩ : ι) ∈ I
        have hneF : F ≠ Finset.univ := fun heqF ↦ by
          have hr : r ∈ F := heqF.symm ▸ Finset.mem_univ r
          exact hp (Finset.mem_filter.mp hr).2
        have hssub : F ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hneF⟩
        have hlt : z k < y k := by simpa [z, hk_pos, F] using Finset.card_lt_card hssub
        exact (ne_of_lt hlt) (congrFun hzy_eq k)
      · have hex : ∃ q : κ, q ∉ J := by
          by_contra! hall
          exact hJ (Finset.eq_univ_iff_forall.mpr hall)
        rcases hex with ⟨⟨⟨k, hk⟩, r⟩, hq⟩
        have hk_neg : w k < 0 := (Finset.mem_filter.mp hk).2
        have hk_not_pos : ¬ 0 < w k := not_lt_of_gt hk_neg
        let F := Finset.univ.filter fun r' : Fin (y k) ↦
          (⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩⟩, r'⟩ : κ) ∈ J
        have hneF : F ≠ Finset.univ := fun heqF ↦ by
          have hr : r ∈ F := heqF.symm ▸ Finset.mem_univ r
          exact hq (Finset.mem_filter.mp hr).2
        have hssub : F ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hneF⟩
        have hlt : z k < y k := by
          simpa [z, hk_not_pos, hk_neg, F] using Finset.card_lt_card hssub
        exact (ne_of_lt hlt) (congrFun hzy_eq k)
    rcases (isMinimalDiophantineSol_iff_forall_le.mp hy).2.2 z hzy hz_sol with hz0 | hzy'
    · exact hz_ne0 hz0
    · exact hz_ney hzy'
  have hbound := card_mul_card_le_sum_of_no_proper_subsum_eq
    (hcard_ι.symm ▸ hU_pos) (hcard_κ.symm ▸ hV_pos) hα' hβ'
    (hsum_ι.trans (hbal.trans hsum_κ.symm)) hmin
  rwa [hcard_ι, hcard_κ, hsum_ι] at hbound

end MinimalDiophantineSolutions

/-! ### Diophantine circuits, Sissokho's convex-hull theorem, and Lambert's coordinate bounds -/

section CircuitsAndSissokho

/-- Unscaled elementary Diophantine circuit associated with coordinates `i, j : α` of a weight
vector `w : α → ℤ`, given by `(-w j : ℝ) • Pi.single i 1 + (w i : ℝ) • Pi.single j 1`. -/
def diophantineCircuit {α : Type*} [DecidableEq α] (w : α → ℤ) (i j : α) : α → ℝ :=
  (-w j : ℝ) • Pi.single i (1 : ℝ) + (w i : ℝ) • Pi.single j (1 : ℝ)

lemma diophantineCircuit_def {α : Type*} [DecidableEq α] (w : α → ℤ) (i j : α) :
    diophantineCircuit w i j =
      (-w j : ℝ) • Pi.single i (1 : ℝ) + (w i : ℝ) • Pi.single j (1 : ℝ) := by
  rfl

@[simp, grind =]
lemma diophantineCircuit_apply {α : Type*} [DecidableEq α] (w : α → ℤ) (i j k : α) :
    diophantineCircuit w i j k =
      (-w j : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k +
        (w i : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k := by
  simp [diophantineCircuit]

/-- Every elementary Diophantine circuit lies in the real homogeneous kernel of `w`. -/
theorem sum_weight_mul_diophantineCircuit_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℤ) (i j : α) :
    ∑ k, (w k : ℝ) * diophantineCircuit w i j k = 0 := by
  simp only [diophantineCircuit_apply, mul_add, Finset.sum_add_distrib]
  have hi : ∑ k : α, (w k : ℝ) * ((-w j : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k) =
      (w i : ℝ) * (-w j : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hi_abs
      exact False.elim (hi_abs (Finset.mem_univ i))
  have hj : ∑ k : α, (w k : ℝ) * ((w i : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k) =
      (w j : ℝ) * (w i : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hj_abs
      exact False.elim (hj_abs (Finset.mem_univ j))
  rw [hi, hj]
  ring

/-- When `0 < w i` and `w j < 0`, the elementary circuit `diophantineCircuit w i j` is
coordinatewise nonnegative. -/
theorem diophantineCircuit_nonneg {α : Type*} [DecidableEq α] {w : α → ℤ} {i j : α}
    (hi : 0 < w i) (hj : w j < 0) :
    0 ≤ diophantineCircuit w i j := by
  intro k
  change 0 ≤ diophantineCircuit w i j k
  rw [diophantineCircuit_apply]
  have h1 : 0 ≤ (-w j : ℝ) := by exact_mod_cast le_of_lt (neg_pos.mpr hj)
  have h2 : 0 ≤ (w i : ℝ) := by exact_mod_cast le_of_lt hi
  have hs1 : 0 ≤ (Pi.single i (1 : ℝ) : α → ℝ) k := by
    rcases eq_or_ne k i with rfl | hne <;> simp [*]
  have hs2 : 0 ≤ (Pi.single j (1 : ℝ) : α → ℝ) k := by
    rcases eq_or_ne k j with rfl | hne <;> simp [*]
  exact add_nonneg (mul_nonneg h1 hs1) (mul_nonneg h2 hs2)

/-- Every elementary Diophantine circuit has integer coordinates (`intPoints α`). -/
theorem diophantineCircuit_mem_intPoints {α : Type*} [DecidableEq α] (w : α → ℤ) (i j : α) :
    diophantineCircuit w i j ∈ intPoints α := by
  rw [mem_intPoints_iff]
  intro k
  refine ⟨(-w j) * (Pi.single i (1 : ℤ) : α → ℤ) k +
    w i * (Pi.single j (1 : ℤ) : α → ℤ) k, ?_⟩
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with hkj | hkj
  · subst hkj
    simp
  · simp [Pi.single_eq_of_ne hkj]
  · subst hkj
    simp [Pi.single_eq_of_ne hki]
  · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- The Sissokho generator set of `w : α → ℤ`, consisting of unit basis vectors at zero-weight
coordinates together with all positive-negative elementary circuits `diophantineCircuit w i j`
(`0 < w i`, `w j < 0`). -/
def diophantineCircuitSet {α : Type*} [DecidableEq α] (w : α → ℤ) : Set (α → ℝ) :=
  {c | (∃ z, w z = 0 ∧ c = Pi.single z 1) ∨
    ∃ i j, 0 < w i ∧ w j < 0 ∧ c = diophantineCircuit w i j}

lemma diophantineCircuitSet_def {α : Type*} [DecidableEq α] (w : α → ℤ) :
    diophantineCircuitSet w =
      {c | (∃ z, w z = 0 ∧ c = Pi.single z 1) ∨
        ∃ i j, 0 < w i ∧ w j < 0 ∧ c = diophantineCircuit w i j} := by
  rfl

@[simp, grind =]
lemma mem_diophantineCircuitSet_iff {α : Type*} [DecidableEq α] {w : α → ℤ} {c : α → ℝ} :
    c ∈ diophantineCircuitSet w ↔
      (∃ z, w z = 0 ∧ c = Pi.single z 1) ∨
        ∃ i j, 0 < w i ∧ w j < 0 ∧ c = diophantineCircuit w i j := by
  rfl

/-- On any finite coordinate type, `diophantineCircuitSet w` is finite. -/
theorem diophantineCircuitSet_finite {α : Type*} [Finite α] [DecidableEq α] (w : α → ℤ) :
    (diophantineCircuitSet w).Finite := by
  refine ((Set.finite_range fun z : α ↦ (Pi.single z (1 : ℝ) : α → ℝ)).union
    (Set.finite_range fun p : α × α ↦ diophantineCircuit w p.1 p.2)).subset ?_
  rintro c (⟨z, _, rfl⟩ | ⟨i, j, _, _, rfl⟩)
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨(i, j), rfl⟩

/-- Every generator in `diophantineCircuitSet w` is an integral lattice point in `intPoints α`. -/
theorem diophantineCircuitSet_subset_intPoints {α : Type*} [DecidableEq α] (w : α → ℤ) :
    diophantineCircuitSet w ⊆ intPoints α := by
  rintro c (⟨z, _, rfl⟩ | ⟨i, j, _, _, rfl⟩)
  · rw [mem_intPoints_iff]
    intro k
    refine ⟨(Pi.single z (1 : ℤ) : α → ℤ) k, ?_⟩
    rcases eq_or_ne k z with rfl | hne <;> simp [*]
  · exact diophantineCircuit_mem_intPoints w i j

private lemma sum_prod_attach_mul {α : Type*} (P Q : Finset α) (f g : α → ℝ) :
    ∑ pq : P × Q, f pq.1.val * g pq.2.val = (∑ i ∈ P, f i) * (∑ j ∈ Q, g j) := by
  calc
    ∑ pq : P × Q, f pq.1.val * g pq.2.val
      = ∑ i : P, ∑ j : Q, f i.val * g j.val :=
          Fintype.sum_prod_type fun pq : P × Q ↦ f pq.1.val * g pq.2.val
    _ = ∑ i : P, f i.val * ∑ j : Q, g j.val :=
          Finset.sum_congr rfl fun i _ ↦
            (Finset.mul_sum Finset.univ (fun j : Q ↦ g j.val) (f i.val)).symm
    _ = (∑ i : P, f i.val) * (∑ j : Q, g j.val) :=
          (Finset.sum_mul Finset.univ (fun i : P ↦ f i.val) _).symm
    _ = (∑ i ∈ P, f i) * (∑ j ∈ Q, g j) := by
          simp [Finset.univ_eq_attach, Finset.sum_attach]

/-- **Sissokho's circuit convex-hull theorem** (2021): every minimal nonnegative integer solution
`y` of `∑ k, w k * y k = 0` belongs, after real coordinate cast, to the convex hull of the origin
together with `diophantineCircuitSet w`. -/
theorem mem_convexHull_insert_zero_diophantineCircuitSet {α : Type*} [Fintype α]
    [DecidableEq α] {w : α → ℤ} {y : α → ℕ} (hy : IsMinimalDiophantineSol w y) :
    (fun k ↦ (y k : ℝ)) ∈ convexHull ℝ (insert 0 (diophantineCircuitSet w)) := by
  by_cases hex : ∃ z, w z = 0 ∧ 0 < y z
  · rcases hex with ⟨z, hwz, hyz⟩
    have hy_eq := eq_single_of_isMinimalDiophantineSol_of_weight_eq_zero hy hwz hyz
    have hcast : (fun k ↦ (y k : ℝ)) = Pi.single z (1 : ℝ) := by
      ext k
      rw [hy_eq]
      rcases eq_or_ne k z with rfl | hne <;> simp [*]
    rw [hcast]
    exact subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 (Or.inl ⟨z, hwz, rfl⟩))
  · have hzero : ∀ k, w k = 0 → y k = 0 := fun k hwk ↦ by
      by_contra hne
      exact hex ⟨k, hwk, Nat.pos_of_ne_zero hne⟩
    set P : Finset α := Finset.univ.filter (fun k ↦ 0 < w k)
    set Q : Finset α := Finset.univ.filter (fun k ↦ w k < 0)
    set S : ℕ := ∑ i ∈ P, (w i).natAbs * y i
    have hS_pos_nat : 0 < S := pos_weight_sum_pos_of_isMinimalDiophantineSol hy hzero
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos_nat
    have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
    have hbal : S = ∑ j ∈ Q, (w j).natAbs * y j :=
      isDiophantineSol_iff_pos_sum_eq_neg_sum.mp hy.2.1
    have hUV_le : (∑ i ∈ P, (y i : ℝ)) * (∑ j ∈ Q, (y j : ℝ)) ≤ (S : ℝ) := by
      exact_mod_cast posSum_mul_negSum_le_of_isMinimalDiophantineSol hy hzero
    have hSP : ∑ i ∈ P, (w i : ℝ) * (y i : ℝ) = (S : ℝ) := by
      dsimp only [S]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
      have hwi : ((w i).natAbs : ℤ) = w i := by rw [Int.natCast_natAbs, abs_of_pos hi_pos]
      have hwiR : ((w i).natAbs : ℝ) = (w i : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) hwi
      rw [Nat.cast_mul, hwiR]
    have hSQ : ∑ j ∈ Q, (-w j : ℝ) * (y j : ℝ) = (S : ℝ) := by
      rw [hbal, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_neg : w j < 0 := (Finset.mem_filter.mp hj).2
      have hwj : ((w j).natAbs : ℤ) = -w j := by rw [Int.natCast_natAbs, abs_of_neg hj_neg]
      have hwjR : ((w j).natAbs : ℝ) = (-w j : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) hwj
      rw [Nat.cast_mul, hwjR]
    let μ : Option (P × Q) → ℝ
      | none => 1 - ((∑ i ∈ P, (y i : ℝ)) * (∑ j ∈ Q, (y j : ℝ))) / (S : ℝ)
      | some pq => ((y pq.1.val : ℝ) * (y pq.2.val : ℝ)) / (S : ℝ)
    let z : Option (P × Q) → (α → ℝ)
      | none => 0
      | some pq => diophantineCircuit w pq.1.val pq.2.val
    have hprod_sum : ∑ pq : P × Q, μ (some pq) =
        ((∑ i ∈ P, (y i : ℝ)) * (∑ j ∈ Q, (y j : ℝ))) / (S : ℝ) := by
      dsimp only [μ]
      rw [← Finset.sum_div, sum_prod_attach_mul P Q (fun i ↦ (y i : ℝ)) (fun j ↦ (y j : ℝ))]
    refine mem_convexHull_of_exists_fintype μ z ?_ ?_ ?_ ?_
    · rintro (_ | pq)
      · have hdiv : ((∑ i ∈ P, (y i : ℝ)) * (∑ j ∈ Q, (y j : ℝ))) / (S : ℝ) ≤ 1 :=
          (div_le_one hS_pos).mpr hUV_le
        linarith
      · positivity
    · rw [Fintype.sum_option, hprod_sum]
      dsimp only [μ]
      ring
    · rintro (_ | pq)
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0
          (Or.inr ⟨pq.1.val, pq.2.val, (Finset.mem_filter.mp pq.1.property).2,
            (Finset.mem_filter.mp pq.2.property).2, rfl⟩)
    · ext k
      rw [Finset.sum_apply, Fintype.sum_option]
      simp only [Pi.smul_apply, smul_eq_mul, z, Pi.zero_apply, mul_zero, zero_add,
        diophantineCircuit_apply]
      have hterm : ∑ pq : P × Q, μ (some pq) *
          ((-w pq.2.val : ℝ) * (Pi.single pq.1.val (1 : ℝ) : α → ℝ) k +
            (w pq.1.val : ℝ) * (Pi.single pq.2.val (1 : ℝ) : α → ℝ) k) =
          (∑ i ∈ P, (y i : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k) *
              (∑ j ∈ Q, (-w j : ℝ) * (y j : ℝ)) / (S : ℝ) +
            (∑ i ∈ P, (w i : ℝ) * (y i : ℝ)) *
              (∑ j ∈ Q, (y j : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k) / (S : ℝ) := by
        simp only [μ, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← sum_prod_attach_mul P Q
              (fun i ↦ (y i : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k)
              (fun j ↦ (-w j : ℝ) * (y j : ℝ)),
            Finset.sum_div]
          exact Finset.sum_congr rfl fun pq _ ↦ by ring
        · rw [← sum_prod_attach_mul P Q
              (fun i ↦ (w i : ℝ) * (y i : ℝ))
              (fun j ↦ (y j : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k),
            Finset.sum_div]
          exact Finset.sum_congr rfl fun pq _ ↦ by ring
      rw [hterm, hSQ, hSP, mul_div_cancel_right₀ _ hS_ne, mul_div_cancel_left₀ _ hS_ne]
      rcases lt_trichotomy 0 (w k) with hk_pos | hk_zero | hk_neg
      · have hkP : k ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩
        have hP_eval : ∑ i ∈ P, (y i : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k = (y k : ℝ) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            simp [Pi.single_eq_of_ne hik.symm]
          · intro habs
            exact False.elim (habs hkP)
        have hQ_eval : ∑ j ∈ Q, (y j : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_neg : w j < 0 := (Finset.mem_filter.mp hj).2
          have hjk : k ≠ j := fun h ↦ by subst h; omega
          simp [Pi.single_eq_of_ne hjk]
        rw [hP_eval, hQ_eval, add_zero]
      · have hwk0 : w k = 0 := hk_zero.symm
        have hP_eval : ∑ i ∈ P, (y i : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
          have hik : k ≠ i := fun h ↦ by subst h; omega
          simp [Pi.single_eq_of_ne hik]
        have hQ_eval : ∑ j ∈ Q, (y j : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_neg : w j < 0 := (Finset.mem_filter.mp hj).2
          have hjk : k ≠ j := fun h ↦ by subst h; omega
          simp [Pi.single_eq_of_ne hjk]
        simp [hP_eval, hQ_eval, hzero k hwk0]
      · have hkQ : k ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩
        have hP_eval : ∑ i ∈ P, (y i : ℝ) * (Pi.single i (1 : ℝ) : α → ℝ) k = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
          have hik : k ≠ i := fun h ↦ by subst h; omega
          simp [Pi.single_eq_of_ne hik]
        have hQ_eval : ∑ j ∈ Q, (y j : ℝ) * (Pi.single j (1 : ℝ) : α → ℝ) k = (y k : ℝ) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [Pi.single_eq_of_ne hjk.symm]
          · intro habs
            exact False.elim (habs hkQ)
        rw [hP_eval, hQ_eval, zero_add]

private lemma convex_eval_le {α : Type*} (k : α) (B : ℝ) :
    Convex ℝ {x : α → ℝ | x k ≤ B} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  change x₁ k ≤ B at hx₁
  change x₂ k ≤ B at hx₂
  change a * x₁ k + b * x₂ k ≤ B
  calc
    a * x₁ k + b * x₂ k ≤ a * B + b * B :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
    _ = (a + b) * B := by ring
    _ = B := by rw [hab, one_mul]

/-- **Lambert's positive-weight coordinate bound** (1987): if `y` is a minimal Diophantine solution
of `w · x = 0`, `0 < w k`, and every negative weight satisfies `|w j| ≤ B`, then `y k ≤ B`. -/
theorem apply_le_of_isMinimalDiophantineSol_of_pos {α : Type*} [Fintype α] {w : α → ℤ}
    {y : α → ℕ} (hy : IsMinimalDiophantineSol w y) {k : α} (hk : 0 < w k) {B : ℕ}
    (hB : ∀ j, w j < 0 → (w j).natAbs ≤ B) :
    y k ≤ B := by
  classical
  have hmem := mem_convexHull_insert_zero_diophantineCircuitSet hy
  have hsub : insert (0 : α → ℝ) (diophantineCircuitSet w) ⊆ {x : α → ℝ | x k ≤ (B : ℝ)} := by
    rintro x (rfl | ⟨z, hwz, rfl⟩ | ⟨i, j, _, hj, rfl⟩)
    · change (0 : ℝ) ≤ (B : ℝ)
      positivity
    · have hkz : k ≠ z := fun h ↦ by subst h; omega
      change (Pi.single z (1 : ℝ) : α → ℝ) k ≤ (B : ℝ)
      rw [Pi.single_eq_of_ne hkz]
      positivity
    · have hkj : k ≠ j := fun h ↦ by subst h; omega
      change diophantineCircuit w i j k ≤ (B : ℝ)
      rw [diophantineCircuit_apply, Pi.single_eq_of_ne hkj, mul_zero, add_zero]
      rcases eq_or_ne k i with rfl | hki
      · rw [Pi.single_eq_same, mul_one]
        have hwj : ((w j).natAbs : ℤ) = -w j := by rw [Int.natCast_natAbs, abs_of_neg hj]
        exact_mod_cast (hwj ▸ Int.ofNat_le.mpr (hB j hj))
      · rw [Pi.single_eq_of_ne hki, mul_zero]
        positivity
  have hyR : (y k : ℝ) ≤ (B : ℝ) := convexHull_min hsub (convex_eval_le k (B : ℝ)) hmem
  exact_mod_cast hyR

/-- **Lambert's negative-weight coordinate bound** (1987): if `y` is a minimal Diophantine solution
of `w · x = 0`, `w k < 0`, and every positive weight satisfies `|w i| ≤ A`, then `y k ≤ A`. -/
theorem apply_le_of_isMinimalDiophantineSol_of_neg {α : Type*} [Fintype α] {w : α → ℤ}
    {y : α → ℕ} (hy : IsMinimalDiophantineSol w y) {k : α} (hk : w k < 0) {A : ℕ}
    (hA : ∀ i, 0 < w i → (w i).natAbs ≤ A) :
    y k ≤ A := by
  classical
  have hmem := mem_convexHull_insert_zero_diophantineCircuitSet hy
  have hsub : insert (0 : α → ℝ) (diophantineCircuitSet w) ⊆ {x : α → ℝ | x k ≤ (A : ℝ)} := by
    rintro x (rfl | ⟨z, hwz, rfl⟩ | ⟨i, j, hi, _, rfl⟩)
    · change (0 : ℝ) ≤ (A : ℝ)
      positivity
    · have hkz : k ≠ z := fun h ↦ by subst h; omega
      change (Pi.single z (1 : ℝ) : α → ℝ) k ≤ (A : ℝ)
      rw [Pi.single_eq_of_ne hkz]
      positivity
    · have hki : k ≠ i := fun h ↦ by subst h; omega
      change diophantineCircuit w i j k ≤ (A : ℝ)
      rw [diophantineCircuit_apply, Pi.single_eq_of_ne hki, mul_zero, zero_add]
      rcases eq_or_ne k j with rfl | hkj
      · rw [Pi.single_eq_same, mul_one]
        have hwi : ((w i).natAbs : ℤ) = w i := by rw [Int.natCast_natAbs, abs_of_pos hi]
        exact_mod_cast (hwi ▸ Int.ofNat_le.mpr (hA i hi))
      · rw [Pi.single_eq_of_ne hkj, mul_zero]
        positivity
  have hyR : (y k : ℝ) ≤ (A : ℝ) := convexHull_min hsub (convex_eval_le k (A : ℝ)) hmem
  exact_mod_cast hyR

/-- Uniform coordinate height bound for minimal Diophantine solutions: if `|w j| ≤ M` for all `j`,
then every coordinate of a minimal solution `y` satisfies `y k ≤ max 1 M`. -/
theorem apply_le_max_one_of_isMinimalDiophantineSol {α : Type*} [Fintype α] {w : α → ℤ}
    {y : α → ℕ} (hy : IsMinimalDiophantineSol w y) {M : ℕ}
    (hM : ∀ j, (w j).natAbs ≤ M) (k : α) :
    y k ≤ max 1 M := by
  classical
  rcases lt_trichotomy 0 (w k) with hk_pos | hk_zero | hk_neg
  · exact apply_le_of_isMinimalDiophantineSol_of_pos hy hk_pos
      (fun j _ ↦ le_trans (hM j) (le_max_right 1 M))
  · rcases Nat.eq_zero_or_pos (y k) with hyk0 | hyk_pos
    · omega
    · have hy_eq := eq_single_of_isMinimalDiophantineSol_of_weight_eq_zero hy hk_zero.symm hyk_pos
      have hyk1 : y k = 1 := by simp [hy_eq]
      omega
  · exact apply_le_of_isMinimalDiophantineSol_of_neg hy hk_neg
      (fun i _ ↦ le_trans (hM i) (le_max_right 1 M))

end CircuitsAndSissokho

/-! ### Concrete benchmark, origin-sharpness, and tightness witnesses -/

section BenchmarkWitnesses

/-- Benchmark minimal Diophantine solution on `Fin 3`: for `w = ![2, 3, -5]`, the vector
`y = ![1, 1, 1]` is a minimal solution with `U * V = 2 * 1 < 5 = S`. -/
theorem isMinimalDiophantineSol_benchmark_fin_three :
    IsMinimalDiophantineSol ![2, 3, -5] ![1, 1, 1] ∧
      (∑ i ∈ Finset.univ.filter (fun k : Fin 3 ↦ 0 < (![2, 3, -5] : Fin 3 → ℤ) k),
          (![1, 1, 1] : Fin 3 → ℕ) i) *
        (∑ j ∈ Finset.univ.filter (fun k : Fin 3 ↦ (![2, 3, -5] : Fin 3 → ℤ) k < 0),
          (![1, 1, 1] : Fin 3 → ℕ) j) <
        ∑ i ∈ Finset.univ.filter (fun k : Fin 3 ↦ 0 < (![2, 3, -5] : Fin 3 → ℤ) k),
          ((![2, 3, -5] : Fin 3 → ℤ) i).natAbs * (![1, 1, 1] : Fin 3 → ℕ) i := by
  refine ⟨?_, by simp [Finset.sum_filter, Fin.sum_univ_three]⟩
  rw [isMinimalDiophantineSol_iff_forall_le]
  refine ⟨?_, ?_, fun z hzy hz ↦ ?_⟩
  · intro h0
    have := congrFun h0 0
    simp at this
  · simp [IsDiophantineSol, Fin.sum_univ_three]
  · rw [isDiophantineSol_iff, Fin.sum_univ_three] at hz
    have h0 : z 0 ≤ 1 := by simpa using hzy 0
    have h1 : z 1 ≤ 1 := by simpa using hzy 1
    have h2 : z 2 ≤ 1 := by simpa using hzy 2
    simp at hz
    rcases (by omega : (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) ∨ (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 1)) with
      ⟨hz0, hz1, hz2⟩ | ⟨hz0, hz1, hz2⟩
    · left
      ext k
      fin_cases k <;> simp [hz0, hz1, hz2]
    · right
      ext k
      fin_cases k <;> simp [hz0, hz1, hz2]

/-- Sharpness of `insert 0` in `Optimization.mem_convexHull_insert_zero_diophantineCircuitSet`:
for `w = ![2, 3, -5]`, the minimal solution `![1, 1, 1]` does NOT lie in
`convexHull ℝ (diophantineCircuitSet ![2, 3, -5])` without the origin. -/
theorem notMem_convexHull_diophantineCircuitSet_benchmark_fin_three :
    (fun k : Fin 3 ↦ ((![1, 1, 1] : Fin 3 → ℕ) k : ℝ)) ∉
      convexHull ℝ (diophantineCircuitSet (![2, 3, -5] : Fin 3 → ℤ)) := by
  intro hmem
  have hconv : Convex ℝ {x : Fin 3 → ℝ | 2 ≤ x 2} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change (2 : ℝ) ≤ x₁ 2 at hx₁
    change (2 : ℝ) ≤ x₂ 2 at hx₂
    change (2 : ℝ) ≤ a * x₁ 2 + b * x₂ 2
    calc
      (2 : ℝ) = (a + b) * 2 := by rw [hab, one_mul]
      _ = a * 2 + b * 2 := by ring
      _ ≤ a * x₁ 2 + b * x₂ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
  have hsub : diophantineCircuitSet (![2, 3, -5] : Fin 3 → ℤ) ⊆ {x : Fin 3 → ℝ | 2 ≤ x 2} := by
    rintro c (⟨z, hwz, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
    · fin_cases z <;> simp at hwz
    · change (2 : ℝ) ≤ diophantineCircuit (![2, 3, -5] : Fin 3 → ℤ) i j 2
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢; norm_num
  have hge : (2 : ℝ) ≤ ((![1, 1, 1] : Fin 3 → ℕ) 2 : ℝ) := convexHull_min hsub hconv hmem
  norm_num at hge

/-- Tightness witness on `Fin 2`: for `w = ![2, -3]`, the minimal Diophantine solution
`y = ![3, 2]` achieves exact equality `U * V = 3 * 2 = 6 = S` in
`Optimization.posSum_mul_negSum_le_of_isMinimalDiophantineSol`. -/
theorem isMinimalDiophantineSol_tight_fin_two :
    IsMinimalDiophantineSol ![2, -3] ![3, 2] ∧
      (∑ i ∈ Finset.univ.filter (fun k : Fin 2 ↦ 0 < (![2, -3] : Fin 2 → ℤ) k),
          (![3, 2] : Fin 2 → ℕ) i) *
        (∑ j ∈ Finset.univ.filter (fun k : Fin 2 ↦ (![2, -3] : Fin 2 → ℤ) k < 0),
          (![3, 2] : Fin 2 → ℕ) j) =
        ∑ i ∈ Finset.univ.filter (fun k : Fin 2 ↦ 0 < (![2, -3] : Fin 2 → ℤ) k),
          ((![2, -3] : Fin 2 → ℤ) i).natAbs * (![3, 2] : Fin 2 → ℕ) i := by
  refine ⟨?_, by simp [Finset.sum_filter, Fin.sum_univ_two]⟩
  rw [isMinimalDiophantineSol_iff_forall_le]
  refine ⟨?_, ?_, fun z hzy hz ↦ ?_⟩
  · intro h0
    have := congrFun h0 0
    simp at this
  · simp [IsDiophantineSol, Fin.sum_univ_two]
  · rw [isDiophantineSol_iff, Fin.sum_univ_two] at hz
    have h0 : z 0 ≤ 3 := by simpa using hzy 0
    have h1 : z 1 ≤ 2 := by simpa using hzy 1
    simp at hz
    rcases (by omega : (z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 3 ∧ z 1 = 2)) with ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩
    · left
      ext k
      fin_cases k <;> simp [hz0, hz1]
    · right
      ext k
      fin_cases k <;> simp [hz0, hz1]

end BenchmarkWitnesses

end Optimization
