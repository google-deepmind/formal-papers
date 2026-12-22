module

public import PaperLib.Probability.Control.AbsorbingGame.Defs
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Perturbed Shapley--Snow Kernel Theorem and Absorbing Game Auxiliary Determinant Corollaries

This module establishes the perturbed Shapley--Snow square-kernel theorem for finite two-player
zero-sum matrix games with strictly positive perturbation weights, specializes it to full-support
equilibria, derives the non-vanishing determinant polynomial corollaries for the
Attia--Oliu-Barton auxiliary matrix $W_\lambda(z)$ of finite absorbing games, and exhibits two
sharpness counterexamples showing why rectangular support cardinalities can differ and why
minimal support submatrices alone may have identically vanishing perturbed determinants.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_shapleySnow_submatrix_and_det_poly_deg_pos`: for any finite
  nonempty matrix $M \in \mathbb{R}^{I \times J}$ with $\mathrm{val}(M) = 0$ and strictly positive
  entrywise weights $B_{ij} > 0$, there exist a mixed saddle point
  $(x^*, y^*) \in \Delta_I \times \Delta_J$ and a square $r \times r$ submatrix ($r \ge 1$)
  containing $\mathrm{supp}(x^*) \times \mathrm{supp}(y^*)$ such that
  $\det M_{\tilde{I}, \tilde{J}} = 0$ and
  $P(z) = \det(M_{\tilde{I}, \tilde{J}} - z B_{\tilde{I}, \tilde{J}})$ satisfies $P(0) = 0$,
  $P'(0) \ne 0$, $\deg P \ge 1$, and $P \ne 0$.
* `PaperLib.ProbabilityTheory.shapleySnow_fullSupport_det_poly_deg_pos`: square specialization
  ($I = J$) when every optimal row strategy or every optimal column strategy has full support
  on $I$.
* `PaperLib.ProbabilityTheory.AbsorbingGame.exists_shapleySnow_auxMatrix_submatrix`: for any
  finite nonempty absorbing game $G$ and $\lambda \in (0, 1]$, existence of an optimal stationary
  pair $(x^*, y^*)$ and an $r \times r$ submatrix ($1 \le r \le \min(|I|, |J|)$) containing their
  supports whose auxiliary determinant polynomial $P(z) = \det(W_\lambda(z)_{\tilde{I}, \tilde{J}})$
  vanishes at $z = v_\lambda(G)$ and is non-constant ($\deg P \ge 1$, $P \ne 0$).
* `PaperLib.ProbabilityTheory.AbsorbingGame.shapleySnow_auxMatrix_fullSupport`: square
  specialization for $W_\lambda(z)$ under full-support stationary optimality.
* `PaperLib.ProbabilityTheory.exists_unequal_support_zero_val_matrix` and
  `PaperLib.ProbabilityTheory.exists_vanishing_support_submatrix_zero_val_matrix`: sharpness
  witnesses on `Fin 3 × Fin 2` and `Fin 4 × Fin 4`.

## References

* L. S. Shapley, *Stochastic Games*, Proc. Natl. Acad. Sci. (1953),
  doi:10.1073/pnas.39.10.1953.
* E. Kohlberg, *Repeated Games with Absorbing States*, Ann. Statist. (1974),
  doi:10.1214/aos/1176342760.
* J. Filar and K. Vrieze, *Competitive Markov Decision Processes*, Springer (1996),
  doi:10.1007/978-1-4612-4054-9.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge Univ. Press (2012),
  doi:10.1017/cbo9781139020411.
* L. Attia and M. Oliu-Barton, *A formula for the value of a stochastic game*,
  Proc. Natl. Acad. Sci. (2019), doi:10.1073/pnas.1908643116.
* Miquel Oliu-Barton, *Absorbing games with irrational values*, arXiv:2307.03570 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open Convex Convexity Finset Matrix Polynomial

/-! ### 1. Extreme-point perturbation characterization for zero-value matrix games -/

section ExtremeOptimal

private noncomputable def simplexOfFun {I : Type*} [Fintype I] (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg i := by simpa using hp0 i
  total := by simpa [Finsupp.sum_fintype] using hp1

private lemma simplexOfFun_weights {I : Type*} [Fintype I] (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i : I) : (simplexOfFun p hp0 hp1).weights i = p i := by
  simp [simplexOfFun]

private def rowOptimalSet {I J : Type*} [Fintype I] (M : Matrix I J ℝ) : Set (I → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ j, 0 ≤ ∑ i, p i * M i j }

private def colOptimalSet {I J : Type*} [Fintype J] (M : Matrix I J ℝ) : Set (J → ℝ) :=
  { q | (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ ∀ i, ∑ j, M i j * q j ≤ 0 }

private lemma rowOptimalSet_nonempty {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {M : Matrix I J ℝ} (hM : matrixRowMaxVal M = 0) : (rowOptimalSet M).Nonempty := by
  obtain ⟨x, y, hs⟩ := exists_isMatrixGameSaddle M
  have hp := ((isMatrixGameSaddle_and_val_eq_iff_pure (v := 0)).mp ⟨hs, hM⟩).1
  exact ⟨fun i ↦ x.weights i, x.weights_nonneg, x.total_of_fintype, hp⟩

private lemma colOptimalSet_nonempty {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {M : Matrix I J ℝ} (hM : matrixRowMaxVal M = 0) : (colOptimalSet M).Nonempty := by
  obtain ⟨x, y, hs⟩ := exists_isMatrixGameSaddle M
  have hp := ((isMatrixGameSaddle_and_val_eq_iff_pure (v := 0)).mp ⟨hs, hM⟩).2
  exact ⟨fun j ↦ y.weights j, y.weights_nonneg, y.total_of_fintype, hp⟩

private lemma isCompact_rowOptimalSet {I J : Type*} [Fintype I] (M : Matrix I J ℝ) :
    IsCompact (rowOptimalSet M) := by
  have hsub : rowOptimalSet M ⊆ Set.pi Set.univ fun _ : I ↦ Set.Icc (0 : ℝ) 1 := by
    rintro p ⟨hp0, hp1, _⟩ i _
    exact ⟨hp0 i, hp1 ▸ Finset.single_le_sum (fun i' _ ↦ hp0 i') (Finset.mem_univ i)⟩
  have hclosed : IsClosed (rowOptimalSet M) := by
    have heq : rowOptimalSet M =
        ((⋂ i : I, { p : I → ℝ | 0 ≤ p i }) ∩ { p : I → ℝ | ∑ i, p i = 1 }) ∩
          (⋂ j : J, { p : I → ℝ | 0 ≤ ∑ i, p i * M i j }) := by
      ext p; simp [rowOptimalSet, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (by fun_prop)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma isCompact_colOptimalSet {I J : Type*} [Fintype J] (M : Matrix I J ℝ) :
    IsCompact (colOptimalSet M) := by
  have hsub : colOptimalSet M ⊆ Set.pi Set.univ fun _ : J ↦ Set.Icc (0 : ℝ) 1 := by
    rintro q ⟨hq0, hq1, _⟩ j _
    exact ⟨hq0 j, hq1 ▸ Finset.single_le_sum (fun j' _ ↦ hq0 j') (Finset.mem_univ j)⟩
  have hclosed : IsClosed (colOptimalSet M) := by
    have heq : colOptimalSet M =
        ((⋂ j : J, { q : J → ℝ | 0 ≤ q j }) ∩ { q : J → ℝ | ∑ j, q j = 1 }) ∩
          (⋂ i : I, { q : J → ℝ | ∑ j, M i j * q j ≤ 0 }) := by
      ext q; simp [colOptimalSet, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma eq_zero_of_mem_extremePoints_rowOptimalSet {I J : Type*} [Fintype I] [Finite J]
    [Nonempty I] {M : Matrix I J ℝ}
    {p : I → ℝ} (hp : p ∈ (rowOptimalSet M).extremePoints ℝ) {u : I → ℝ}
    (hsupp : ∀ i, p i = 0 → u i = 0) (hsum : ∑ i, u i = 0)
    (horth : ∀ j, (∑ i, p i * M i j = 0) → ∑ i, u i * M i j = 0) : u = 0 := by
  let _ := Fintype.ofFinite J
  have hp_mem : p ∈ rowOptimalSet M := hp.1
  let b : I ⊕ J → ℝ := fun s ↦ match s with
    | Sum.inl i => if 0 < p i then p i / (|u i| + 1) else 1
    | Sum.inr j =>
      if 0 < ∑ i, p i * M i j then (∑ i, p i * M i j) / (|∑ i, u i * M i j| + 1) else 1
  have hb_pos : ∀ s, 0 < b s := by
    rintro (i | j)
    · dsimp only [b]; split_ifs with h
      · exact div_pos h (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      · exact zero_lt_one
    · dsimp only [b]; split_ifs with h
      · exact div_pos h (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      · exact zero_lt_one
  let eps : ℝ := Finset.univ.inf' Finset.univ_nonempty b
  have heps_pos : 0 < eps := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hb_pos s
  have hmem_pm : ∀ (sgn : ℝ), |sgn| ≤ eps → p + sgn • u ∈ rowOptimalSet M := by
    intro sgn hsgn
    refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le (hp_mem.1 i) with hpi0 | hpi_pos
      · rw [← hpi0, hsupp i hpi0.symm]; simp
      · have hle : eps ≤ p i / (|u i| + 1) := by
          simpa [b, hpi_pos] using Finset.inf'_le b (Finset.mem_univ (Sum.inl i))
        have hden : 0 < |u i| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        have h1 : eps * |u i| ≤ p i := by
          have := (le_div_iff₀ hden).mp hle
          nlinarith [heps_pos]
        have h2 : |sgn * u i| ≤ p i := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans h1
        linarith [(abs_le.mp h2).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp_mem.2.1, hsum, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have hrew : (∑ i, sgn * u i * M i j) = sgn * ∑ i, u i * M i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [hrew]
      rcases eq_or_lt_of_le (hp_mem.2.2 j) with hcj0 | hcj_pos
      · rw [← hcj0, horth j hcj0.symm]; simp
      · have hle : eps ≤ (∑ i, p i * M i j) / (|∑ i, u i * M i j| + 1) := by
          simpa [b, hcj_pos] using Finset.inf'_le b (Finset.mem_univ (Sum.inr j))
        have hden : 0 < |∑ i, u i * M i j| + 1 :=
          add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        have h1 : eps * |∑ i, u i * M i j| ≤ ∑ i, p i * M i j := by
          have := (le_div_iff₀ hden).mp hle
          nlinarith [heps_pos]
        have h2 : |sgn * ∑ i, u i * M i j| ≤ ∑ i, p i * M i j := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans h1
        linarith [(abs_le.mp h2).1]
  have hp1 : p + eps • u ∈ rowOptimalSet M := hmem_pm eps (abs_of_pos heps_pos).le
  have hp2 : p - eps • u ∈ rowOptimalSet M := by
    have hneg : p + (-eps) • u = p - eps • u := by rw [neg_smul, ← sub_eq_add_neg]
    rw [← hneg]
    exact hmem_pm (-eps) (by rw [abs_neg]; exact (abs_of_pos heps_pos).le)
  have hseg : p ∈ openSegment ℝ (p + eps • u) (p - eps • u) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq := ((mem_extremePoints.mp hp).2 (p + eps • u) hp1 (p - eps • u) hp2 hseg).1
  ext i
  have hi := congr_fun heq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp (by linarith)).resolve_left heps_pos.ne'

private lemma eq_zero_of_mem_extremePoints_colOptimalSet {I J : Type*} [Finite I] [Fintype J]
    [Nonempty J] {M : Matrix I J ℝ}
    {q : J → ℝ} (hq : q ∈ (colOptimalSet M).extremePoints ℝ) {v : J → ℝ}
    (hsupp : ∀ j, q j = 0 → v j = 0) (hsum : ∑ j, v j = 0)
    (horth : ∀ i, (∑ j, M i j * q j = 0) → ∑ j, M i j * v j = 0) : v = 0 := by
  let _ := Fintype.ofFinite I
  have hq_mem : q ∈ colOptimalSet M := hq.1
  let b : J ⊕ I → ℝ := fun s ↦ match s with
    | Sum.inl j => if 0 < q j then q j / (|v j| + 1) else 1
    | Sum.inr i =>
      if ∑ j, M i j * q j < 0 then (-∑ j, M i j * q j) / (|∑ j, M i j * v j| + 1) else 1
  have hb_pos : ∀ s, 0 < b s := by
    rintro (j | i)
    · dsimp only [b]; split_ifs with h
      · exact div_pos h (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      · exact zero_lt_one
    · dsimp only [b]; split_ifs with h
      · exact div_pos (neg_pos.mpr h) (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      · exact zero_lt_one
  let eps : ℝ := Finset.univ.inf' Finset.univ_nonempty b
  have heps_pos : 0 < eps := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hb_pos s
  have hmem_pm : ∀ (sgn : ℝ), |sgn| ≤ eps → q + sgn • v ∈ colOptimalSet M := by
    intro sgn hsgn
    refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le (hq_mem.1 j) with hqj0 | hqj_pos
      · rw [← hqj0, hsupp j hqj0.symm]; simp
      · have hle : eps ≤ q j / (|v j| + 1) := by
          simpa [b, hqj_pos] using Finset.inf'_le b (Finset.mem_univ (Sum.inl j))
        have hden : 0 < |v j| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        have h1 : eps * |v j| ≤ q j := by
          have := (le_div_iff₀ hden).mp hle
          nlinarith [heps_pos]
        have h2 : |sgn * v j| ≤ q j := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans h1
        linarith [(abs_le.mp h2).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq_mem.2.1, hsum, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hrew : (∑ j, M i j * (sgn * v j)) = sgn * ∑ j, M i j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      rcases lt_or_eq_of_le (hq_mem.2.2 i) with hci_neg | hci0
      · have hle : eps ≤ (-∑ j, M i j * q j) / (|∑ j, M i j * v j| + 1) := by
          simpa [b, hci_neg] using Finset.inf'_le b (Finset.mem_univ (Sum.inr i))
        have hden : 0 < |∑ j, M i j * v j| + 1 :=
          add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
        have h1 : eps * |∑ j, M i j * v j| ≤ -∑ j, M i j * q j := by
          have := (le_div_iff₀ hden).mp hle
          nlinarith [heps_pos]
        have h2 : |sgn * ∑ j, M i j * v j| ≤ -∑ j, M i j * q j := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans h1
        linarith [(abs_le.mp h2).2]
      · rw [hci0, horth i hci0]; simp
  have hq1 : q + eps • v ∈ colOptimalSet M := hmem_pm eps (abs_of_pos heps_pos).le
  have hq2 : q - eps • v ∈ colOptimalSet M := by
    have hneg : q + (-eps) • v = q - eps • v := by rw [neg_smul, ← sub_eq_add_neg]
    rw [← hneg]
    exact hmem_pm (-eps) (by rw [abs_neg]; exact (abs_of_pos heps_pos).le)
  have hseg : q ∈ openSegment ℝ (q + eps • v) (q - eps • v) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq := ((mem_extremePoints.mp hq).2 (q + eps • v) hq1 (q - eps • v) hq2 hseg).1
  ext j
  have hj := congr_fun heq j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  exact (mul_eq_zero.mp (by linarith)).resolve_left heps_pos.ne'

end ExtremeOptimal

/-! ### 2. Basis extension and corank-one square submatrix construction -/

section BasisExtension

private lemma fin_snoc_injective {n : ℕ} {α : Type*} {f : Fin n → α} (hf : Function.Injective f)
    {x : α} (hx : x ∉ Set.range f) : Function.Injective (Fin.snoc f x) := by
  intro a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => intro _; rfl
    | cast b' =>
      intro hab
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact False.elim (hx ⟨b', hab.symm⟩)
  | cast a' =>
    induction b using Fin.lastCases with
    | last =>
      intro hab
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact False.elim (hx ⟨a', hab⟩)
    | cast b' =>
      intro hab
      simp only [Fin.snoc_castSucc] at hab
      exact congr_arg Fin.castSucc (hf hab)

private lemma exists_row_basis_submatrix_supset {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m n ℝ) (S₀ : Finset m)
    (hli₀ : LinearIndependent ℝ (A.submatrix (fun i : S₀ ↦ i.val) id).row) :
    ∃ ρ : Fin A.rank ↪ m, (∀ i ∈ S₀, i ∈ Set.range ρ) ∧ (A.submatrix ρ id).rank = A.rank ∧
      LinearIndependent ℝ (A.submatrix ρ id).row := by
  let _ := Fintype.ofFinite m
  classical
  let P : Finset m → Prop := fun S ↦ LinearIndependent ℝ (A.submatrix (fun i : S ↦ i.val) id).row
  let cand : Finset (Finset m) := Finset.univ.filter fun S ↦ S₀ ⊆ S ∧ P S
  have hcand0 : S₀ ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hli₀⟩
  obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := Finset.exists_max_image cand Finset.card ⟨S₀, hcand0⟩
  have hSmax_prop := Finset.mem_filter.mp hSmax_mem
  have hSmax_li : LinearIndependent ℝ (A.submatrix (fun i : Smax ↦ i.val) id).row := hSmax_prop.2.2
  have hSmax_rank : (A.submatrix (fun i : Smax ↦ i.val) id).rank = Smax.card := by
    rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hSmax_li, Fintype.card_coe]
  have hle_rank : Smax.card ≤ A.rank := hSmax_rank ▸ Matrix.rank_submatrix_le A _ id
  have hcard_eq : Smax.card = A.rank := by
    refine le_antisymm hle_rank ?_
    by_contra! hlt
    let VS : Submodule ℝ (n → ℝ) :=
      Submodule.span ℝ (Set.range (A.submatrix (fun i : Smax ↦ i.val) id).row)
    let VA : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range A.row)
    have hVS_le : VS ≤ VA := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, _⟩, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    have hfin_VS : Module.finrank ℝ VS ≤ Smax.card := by
      have h1 := finrank_span_le_card (R := ℝ)
        (Set.range (A.submatrix (fun i : Smax ↦ i.val) id).row)
      have h2 :
          (Set.range (A.submatrix (fun i : Smax ↦ i.val) id).row).toFinset.card ≤ Smax.card := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact h1.trans h2
    have hfin_VA : Module.finrank ℝ VA = A.rank := Matrix.finrank_span_range_row A
    have hne : VS ≠ VA := fun heq ↦ by
      have h1 : Module.finrank ℝ VA ≤ Smax.card := heq ▸ hfin_VS
      omega
    have hnot_sub : ¬ (Set.range A.row ⊆ (VS : Set (n → ℝ))) := fun hsub ↦
      hne (le_antisymm hVS_le (Submodule.span_le.mpr hsub))
    obtain ⟨_, ⟨i₁, rfl⟩, hi₁_not⟩ := Set.not_subset.mp hnot_sub
    have hi₁_not_S : i₁ ∉ Smax := fun hi₁S ↦ hi₁_not (Submodule.subset_span ⟨⟨i₁, hi₁S⟩, rfl⟩)
    let S' : Finset m := insert i₁ Smax
    have hli' : P S' := by
      dsimp only [P]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let emb : Smax ↪ S' :=
        ⟨fun x ↦ ⟨x.val, Finset.mem_insert_of_mem x.property⟩,
          fun x₁ x₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have herase : (Finset.univ : Finset S').erase ⟨i₁, Finset.mem_insert_self i₁ Smax⟩ =
          Finset.univ.map emb := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
        refine ⟨fun hy ↦ ?_,
          fun ⟨x, _, hx⟩ ↦ fun h ↦ hi₁_not_S (Subtype.mk.inj (hx.trans h) ▸ x.property)⟩
        have hy_ne : y.val ≠ i₁ := fun h ↦ hy (Subtype.ext h)
        have hy_mem : y.val ∈ insert i₁ Smax := y.property
        have hy_S : y.val ∈ Smax := (Finset.mem_insert.mp hy_mem).resolve_left hy_ne
        exact ⟨⟨y.val, hy_S⟩, trivial, Subtype.ext rfl⟩
      have hsum_split : (∑ x : S', g x • (A.submatrix (fun i : S' ↦ i.val) id).row x) =
          g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩ • A.row i₁ +
          ∑ x : Smax, g ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • A.row x.val := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun x : S' ↦ g x • (A.submatrix (fun i : S' ↦ i.val) id).row x)
          (Finset.mem_univ ⟨i₁, Finset.mem_insert_self i₁ Smax⟩), herase, Finset.sum_map]
        rfl
      have hg' : g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩ • A.row i₁ +
          ∑ x : Smax, g ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • A.row x.val = 0 :=
        hsum_split.symm.trans hg
      have hgi₁ : g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩ = 0 := by
        by_contra hne0
        have hmem : A.row i₁ ∈ VS := by
          have heq1 : A.row i₁ = -(g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩)⁻¹ •
              ∑ x : Smax, g ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • A.row x.val := by
            calc A.row i₁
              _ = (g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩)⁻¹ •
                  (g ⟨i₁, Finset.mem_insert_self i₁ Smax⟩ • A.row i₁) := by
                    rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
              _ = _ := by
                    rw [eq_neg_of_add_eq_zero_left hg', neg_smul, smul_neg]
          rw [heq1]
          exact Submodule.smul_mem VS _ (Submodule.sum_mem VS fun x _ ↦
            Submodule.smul_mem VS _ (Submodule.subset_span (Set.mem_range_self x)))
        exact hi₁_not hmem
      have hg_rest : ∑ x : Smax, g ⟨x.val, Finset.mem_insert_of_mem x.property⟩ •
          (A.submatrix (fun i : Smax ↦ i.val) id).row x = 0 := by
        change ∑ x : Smax, g ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • A.row x.val = 0
        simpa [hgi₁] using hg'
      have hrest0 := Fintype.linearIndependent_iff.mp hSmax_li
        (fun x : Smax ↦ g ⟨x.val, Finset.mem_insert_of_mem x.property⟩) hg_rest
      rintro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hgi₁
      · exact hrest0 ⟨x, hxS⟩
    have hS'_mem : S' ∈ cand := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hSmax_prop.2.1.trans (Finset.subset_insert i₁ Smax), hli'⟩
    have hle' := hSmax_max S' hS'_mem
    rw [Finset.card_insert_of_notMem hi₁_not_S] at hle'
    omega
  let e : Fin A.rank ≃ Smax :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe Smax).trans hcard_eq)).symm
  let ρ : Fin A.rank ↪ m := ⟨fun t ↦ (e t).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨ρ, fun i hi ↦ ?_, ?_, ?_⟩
  · have hiS : i ∈ Smax := hSmax_prop.2.1 hi
    exact ⟨e.symm ⟨i, hiS⟩, by simp [ρ]⟩
  · have hsub : A.submatrix ρ id = (A.submatrix (fun i : Smax ↦ i.val) id).submatrix e id := rfl
    rw [hsub]
    exact (Matrix.rank_submatrix _ e (Equiv.refl n)).trans (hSmax_rank.trans hcard_eq)
  · have hrow : (A.submatrix ρ id).row = (A.submatrix (fun i : Smax ↦ i.val) id).row ∘ e := rfl
    rw [hrow]
    exact hSmax_li.comp e e.injective

private lemma exists_col_basis_submatrix_supset {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m n ℝ) (T₀ : Finset n)
    (hli₀ : LinearIndependent ℝ (A.submatrix id (fun j : T₀ ↦ j.val)).col) :
    ∃ γ : Fin A.rank ↪ n, (∀ j ∈ T₀, j ∈ Set.range γ) ∧ (A.submatrix id γ).rank = A.rank ∧
      LinearIndependent ℝ (A.submatrix id γ).col := by
  have hli₀' : LinearIndependent ℝ (Aᵀ.submatrix (fun j : T₀ ↦ j.val) id).row := hli₀
  obtain ⟨γ₀, hrange₀, hrank₀, hli_row⟩ := exists_row_basis_submatrix_supset Aᵀ T₀ hli₀'
  let fc : Fin A.rank ≃ Fin Aᵀ.rank := finCongr A.rank_transpose.symm
  let γ : Fin A.rank ↪ n := fc.toEmbedding.trans γ₀
  refine ⟨γ, fun j hj ↦ ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hrange₀ j hj
    exact ⟨fc.symm t, by simp [γ, ht]⟩
  · have hsub : (A.submatrix id γ)ᵀ = (Aᵀ.submatrix γ₀ id).submatrix fc id := by ext a b; rfl
    rw [← (A.submatrix id γ).rank_transpose, hsub]
    exact (Matrix.rank_submatrix _ fc (Equiv.refl m)).trans (hrank₀.trans A.rank_transpose)
  · have hcol : (A.submatrix id γ).col = (Aᵀ.submatrix γ₀ id).row ∘ fc := by ext a b; rfl
    rw [hcol]
    exact hli_row.comp fc fc.injective

private lemma exists_corank_one_support_submatrix {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (M : Matrix I J ℝ) (hM : matrixRowMaxVal M = 0) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J),
      IsMatrixGameSaddle M x y ∧
      1 ≤ r ∧
      (∀ i, 0 < x.weights i → i ∈ Set.range eI) ∧
      (∀ j, 0 < y.weights j → j ∈ Set.range eJ) ∧
      (M.submatrix eI eJ).rank + 1 = r ∧
      (M.submatrix eI eJ) *ᵥ (fun b ↦ y.weights (eJ b)) = 0 ∧
      (M.submatrix eI eJ)ᵀ *ᵥ (fun a ↦ x.weights (eI a)) = 0 := by
  classical
  obtain ⟨p, hp_ext⟩ :=
    (isCompact_rowOptimalSet M).extremePoints_nonempty (rowOptimalSet_nonempty hM)
  obtain ⟨q, hq_ext⟩ :=
    (isCompact_colOptimalSet M).extremePoints_nonempty (colOptimalSet_nonempty hM)
  let x : StdSimplex ℝ I := simplexOfFun p hp_ext.1.1 hp_ext.1.2.1
  let y : StdSimplex ℝ J := simplexOfFun q hq_ext.1.1 hq_ext.1.2.1
  have hx_w : ∀ i, x.weights i = p i := simplexOfFun_weights p hp_ext.1.1 hp_ext.1.2.1
  have hy_w : ∀ j, y.weights j = q j := simplexOfFun_weights q hq_ext.1.1 hq_ext.1.2.1
  have hsaddle : IsMatrixGameSaddle M x y := by
    refine ((isMatrixGameSaddle_and_val_eq_iff_pure (v := 0)).mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩).1
    · simpa only [hx_w] using hp_ext.1.2.2 j
    · simpa only [hy_w] using hq_ext.1.2.2 i
  have hbilin0 : ∑ i, ∑ j, p i * M i j * q j = 0 := by
    have hv := (matrixRowMaxVal_eq_of_isMatrixGameSaddle hsaddle).1
    rw [hM] at hv
    simpa only [hx_w, hy_w] using hv.symm
  have hcomp_row : ∀ i, 0 < p i → ∑ j, M i j * q j = 0 := by
    intro i hpi
    have hsum0 : ∑ i', p i' * ∑ j, M i' j * q j = 0 := by
      calc ∑ i', p i' * ∑ j, M i' j * q j
        _ = ∑ i', ∑ j, p i' * M i' j * q j := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
        _ = 0 := hbilin0
    have hnonpos : ∀ i' ∈ Finset.univ, p i' * ∑ j, M i' j * q j ≤ 0 := fun i' _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hp_ext.1.1 i') (hq_ext.1.2.2 i')
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm0).resolve_left hpi.ne'
  have hcomp_col : ∀ j, 0 < q j → ∑ i, p i * M i j = 0 := by
    intro j hqj
    have hsum0 : ∑ j', (∑ i, p i * M i j') * q j' = 0 := by
      calc ∑ j', (∑ i, p i * M i j') * q j'
        _ = ∑ j', ∑ i, p i * M i j' * q j' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        _ = ∑ i, ∑ j', p i * M i j' * q j' := Finset.sum_comm
        _ = 0 := hbilin0
    have hnonneg : ∀ j' ∈ Finset.univ, 0 ≤ (∑ i, p i * M i j') * q j' := fun j' _ ↦
      mul_nonneg (hp_ext.1.2.2 j') (hq_ext.1.1 j')
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm0).resolve_right hqj.ne'
  let Istar : Type _ := { i : I // ∑ j, M i j * q j = 0 }
  let Jstar : Type _ := { j : J // ∑ i, p i * M i j = 0 }
  let Mstar : Matrix Istar Jstar ℝ := M.submatrix Subtype.val Subtype.val
  let k : ℕ := Mstar.rank
  obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : I, 0 < p i₀ := by
    by_contra! hall
    have : ∑ i : I, p i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith [hp_ext.1.2.1]
  obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀ : J, 0 < q j₀ := by
    by_contra! hall
    have : ∑ j : J, q j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
    linarith [hq_ext.1.2.1]
  let i₀s : Istar := ⟨i₀, hcomp_row i₀ hi₀_pos⟩
  let j₀s : Jstar := ⟨j₀, hcomp_col j₀ hj₀_pos⟩
  let S₀ : Finset Istar := Finset.univ.filter fun i : Istar ↦ 0 < p i.val ∧ i ≠ i₀s
  have hli_S₀ : LinearIndependent ℝ (Mstar.submatrix (fun a : S₀ ↦ a.val) id).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let s : ℝ := ∑ a : S₀, c a
    let u : I → ℝ := fun i ↦
      (if h : ∃ hi : ∑ j, M i j * q j = 0, (⟨i, hi⟩ : Istar) ∈ S₀ then
        ∑ a : S₀, if a.val.val = i then c a else 0 else 0) - s * p i
    have hu_supp : ∀ i, p i = 0 → u i = 0 := by
      intro i hpi0
      dsimp only [u]; rw [hpi0, mul_zero, sub_zero]
      split_ifs with h
      · obtain ⟨hi, ha⟩ := h
        have hpos : 0 < p i := (Finset.mem_filter.mp ha).2.1
        linarith
      · rfl
    have hu_sum : ∑ i : I, u i = 0 := by
      have hfirst : (∑ i : I, if h : ∃ hi : ∑ j, M i j * q j = 0, (⟨i, hi⟩ : Istar) ∈ S₀ then
          ∑ a : S₀, if a.val.val = i then c a else 0 else 0) = s := by
        calc _ = ∑ i : I, ∑ a : S₀, if a.val.val = i then c a else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs with h
              · rfl
              · symm; refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
                have hmem : (⟨i, heq ▸ a.val.property⟩ : Istar) ∈ S₀ := by
                  have hsub : (⟨i, heq ▸ a.val.property⟩ : Istar) = a.val := Subtype.ext heq.symm
                  rw [hsub]
                  exact a.property
                exact False.elim (h ⟨heq ▸ a.val.property, hmem⟩)
          _ = ∑ a : S₀, ∑ i : I, if a.val.val = i then c a else 0 := Finset.sum_comm
          _ = s := Finset.sum_congr rfl fun a _ ↦ by simp
      simp only [u, Finset.sum_sub_distrib, hfirst, ← Finset.mul_sum, hp_ext.1.2.1, mul_one,
        sub_self]
    have hu_orth : ∀ j, (∑ i, p i * M i j = 0) → ∑ i, u i * M i j = 0 := by
      intro j hj
      let js : Jstar := ⟨j, hj⟩
      have hrow_comb : ∑ a : S₀, c a * M a.val.val j = 0 := by
        have hcj := congr_fun hc js
        simpa [Mstar, Matrix.submatrix_apply, Matrix.row_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, js] using hcj
      have hfirst : (∑ i : I, (if h : ∃ hi : ∑ j, M i j * q j = 0, (⟨i, hi⟩ : Istar) ∈ S₀ then
          ∑ a : S₀, if a.val.val = i then c a else 0 else 0) * M i j) = 0 := by
        calc _ = ∑ i : I, (∑ a : S₀, if a.val.val = i then c a else 0) * M i j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs with h
              · rfl
              · rw [zero_mul]; symm; rw [Finset.sum_mul]
                refine Finset.sum_eq_zero fun a _ ↦ ?_
                have hzero : (if a.val.val = i then c a else 0) = 0 := by
                  refine ite_eq_right_iff.mpr fun heq ↦ False.elim (h ⟨heq ▸ a.val.property, ?_⟩)
                  have hsub : (⟨i, heq ▸ a.val.property⟩ : Istar) = a.val := Subtype.ext heq.symm
                  rw [hsub]
                  exact a.property
                rw [hzero, zero_mul]
          _ = ∑ i : I, ∑ a : S₀, (if a.val.val = i then c a else 0) * M i j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
          _ = ∑ a : S₀, ∑ i : I, (if a.val.val = i then c a else 0) * M i j := Finset.sum_comm
          _ = ∑ a : S₀, c a * M a.val.val j := Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_eq_single a.val.val]
              · simp
              · intro i _ hne; simp [hne.symm]
              · intro hi; exact False.elim (hi (Finset.mem_univ _))
          _ = 0 := hrow_comb
      simp only [u, sub_mul, Finset.sum_sub_distrib, hfirst, zero_sub, neg_eq_zero]
      have hmul : (∑ i : I, s * p i * M i j) = s * ∑ i : I, p i * M i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [hmul, hj, mul_zero]
    have hu0 : u = 0 := eq_zero_of_mem_extremePoints_rowOptimalSet hp_ext hu_supp hu_sum hu_orth
    have hs0 : s = 0 := by
      have hi₀_eq : u i₀ = 0 := congr_fun hu0 i₀
      have hnot_S₀ : ¬ (∃ hi : ∑ j, M i₀ j * q j = 0, (⟨i₀, hi⟩ : Istar) ∈ S₀) := by
        rintro ⟨hi, hmem⟩
        exact (Finset.mem_filter.mp hmem).2.2 (Subtype.ext rfl)
      dsimp only [u] at hi₀_eq
      rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_S₀ h)), zero_sub, neg_eq_zero,
        mul_eq_zero] at hi₀_eq
      exact hi₀_eq.resolve_right hi₀_pos.ne'
    intro a
    have ha_eq : u a.val.val = 0 := congr_fun hu0 a.val.val
    have ha_in : ∃ hi : ∑ j, M a.val.val j * q j = 0, (⟨a.val.val, hi⟩ : Istar) ∈ S₀ :=
        ⟨a.val.property, a.property⟩
    dsimp only [u] at ha_eq
    rw [dite_eq_left ha_in, hs0, zero_mul, sub_zero, Finset.sum_eq_single a] at ha_eq
    · simpa using ha_eq
    · intro b _ hba
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hba (Subtype.ext (Subtype.ext heq)))
    · intro ha_mem; exact False.elim (ha_mem (Finset.mem_univ a))
  obtain ⟨ρ, hρ_range, hρ_rank, hlin_ρ⟩ := exists_row_basis_submatrix_supset Mstar S₀ hli_S₀
  have hi₀_not_range : i₀s ∉ Set.range ρ := by
    rintro ⟨t₀, ht₀⟩
    have hall_I₀ : ∀ i : Istar, 0 < p i.val → i ∈ Set.range ρ := by
      intro i hpi
      by_cases heq : i = i₀s
      · exact ⟨t₀, ht₀.trans heq.symm⟩
      · exact hρ_range i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, heq⟩)
    let coeff : Fin k → ℝ := fun t ↦ p (ρ t).val
    have hsum_zero : ∑ t : Fin k, coeff t • (Mstar.submatrix ρ id).row t = 0 := by
      ext js
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Mstar, Matrix.submatrix_apply,
        Matrix.row_apply, id_eq, Pi.zero_apply]
      have hpart : (∑ t : Fin k, p (ρ t).val * M (ρ t).val js.val) = ∑ i : I, p i * M i js.val := by
        have hsum_img : (∑ t : Fin k, p (ρ t).val * M (ρ t).val js.val) =
            ∑ i ∈ Finset.univ.image (fun t : Fin k ↦ (ρ t).val), p i * M i js.val :=
          (Finset.sum_image (s := Finset.univ) (f := fun i ↦ p i * M i js.val)
            (fun t₁ _ t₂ _ (heq : (ρ t₁).val = (ρ t₂).val) ↦ ρ.injective (Subtype.ext heq))).symm
        rw [hsum_img]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
        have hpi0 : p i = 0 := by
          by_contra hne0
          have hpos : 0 < p i := lt_of_le_of_ne (hp_ext.1.1 i) (Ne.symm hne0)
          obtain ⟨t, ht⟩ := hall_I₀ ⟨i, hcomp_row i hpos⟩ hpos
          exact hi_not (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, congr_arg Subtype.val ht⟩)
        rw [hpi0, zero_mul]
      rw [hpart, js.property]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hlin_ρ coeff hsum_zero t₀
    dsimp only [coeff] at hcoeff0
    rw [ht₀] at hcoeff0
    linarith [hi₀_pos]
  let T₀ : Finset Jstar := Finset.univ.filter fun j : Jstar ↦ 0 < q j.val ∧ j ≠ j₀s
  have hli_T₀ : LinearIndependent ℝ (Mstar.submatrix id (fun b : T₀ ↦ b.val)).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let s : ℝ := ∑ b : T₀, c b
    let v : J → ℝ := fun j ↦
      (if h : ∃ hj : ∑ i, p i * M i j = 0, (⟨j, hj⟩ : Jstar) ∈ T₀ then
        ∑ b : T₀, if b.val.val = j then c b else 0 else 0) - s * q j
    have hv_supp : ∀ j, q j = 0 → v j = 0 := by
      intro j hqj0
      dsimp only [v]; rw [hqj0, mul_zero, sub_zero]
      split_ifs with h
      · obtain ⟨hj, hb⟩ := h
        have hpos : 0 < q j := (Finset.mem_filter.mp hb).2.1
        linarith
      · rfl
    have hv_sum : ∑ j : J, v j = 0 := by
      have hfirst : (∑ j : J, if h : ∃ hj : ∑ i, p i * M i j = 0, (⟨j, hj⟩ : Jstar) ∈ T₀ then
          ∑ b : T₀, if b.val.val = j then c b else 0 else 0) = s := by
        calc _ = ∑ j : J, ∑ b : T₀, if b.val.val = j then c b else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with h
              · rfl
              · symm; refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
                have hmem : (⟨j, heq ▸ b.val.property⟩ : Jstar) ∈ T₀ := by
                  have hsub : (⟨j, heq ▸ b.val.property⟩ : Jstar) = b.val := Subtype.ext heq.symm
                  rw [hsub]
                  exact b.property
                exact False.elim (h ⟨heq ▸ b.val.property, hmem⟩)
          _ = ∑ b : T₀, ∑ j : J, if b.val.val = j then c b else 0 := Finset.sum_comm
          _ = s := Finset.sum_congr rfl fun b _ ↦ by simp
      simp only [v, Finset.sum_sub_distrib, hfirst, ← Finset.mul_sum, hq_ext.1.2.1, mul_one,
        sub_self]
    have hv_orth : ∀ i, (∑ j, M i j * q j = 0) → ∑ j, M i j * v j = 0 := by
      intro i hi
      let is : Istar := ⟨i, hi⟩
      have hcol_comb : ∑ b : T₀, c b * M i b.val.val = 0 := by
        have hci := congr_fun hc is
        simpa [Mstar, Matrix.submatrix_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, is] using hci
      have hfirst : (∑ j : J, M i j * (if h : ∃ hj : ∑ i, p i * M i j = 0,
          (⟨j, hj⟩ : Jstar) ∈ T₀ then ∑ b : T₀, if b.val.val = j then c b else 0 else 0)) = 0 := by
        calc _ = ∑ j : J, M i j * ∑ b : T₀, if b.val.val = j then c b else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with h
              · rfl
              · rw [mul_zero]; symm; rw [Finset.mul_sum]
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                have hzero : (if b.val.val = j then c b else 0) = 0 := by
                  refine ite_eq_right_iff.mpr fun heq ↦ False.elim (h ⟨heq ▸ b.val.property, ?_⟩)
                  have hsub : (⟨j, heq ▸ b.val.property⟩ : Jstar) = b.val := Subtype.ext heq.symm
                  rw [hsub]
                  exact b.property
                rw [hzero, mul_zero]
          _ = ∑ j : J, ∑ b : T₀, M i j * (if b.val.val = j then c b else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ b : T₀, ∑ j : J, M i j * (if b.val.val = j then c b else 0) := Finset.sum_comm
          _ = ∑ b : T₀, c b * M i b.val.val := Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.sum_eq_single b.val.val]
              · simp [mul_comm]
              · intro j _ hne; simp [hne.symm]
              · intro hj; exact False.elim (hj (Finset.mem_univ _))
          _ = 0 := hcol_comb
      simp only [v, mul_sub, Finset.sum_sub_distrib, hfirst, zero_sub, neg_eq_zero]
      have hmul : (∑ j : J, M i j * (s * q j)) = s * ∑ j : J, M i j * q j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hi, mul_zero]
    have hv0 : v = 0 := eq_zero_of_mem_extremePoints_colOptimalSet hq_ext hv_supp hv_sum hv_orth
    have hs0 : s = 0 := by
      have hj₀_eq : v j₀ = 0 := congr_fun hv0 j₀
      have hnot_T₀ : ¬ (∃ hj : ∑ i, p i * M i j₀ = 0, (⟨j₀, hj⟩ : Jstar) ∈ T₀) := by
        rintro ⟨hj, hmem⟩
        exact (Finset.mem_filter.mp hmem).2.2 (Subtype.ext rfl)
      dsimp only [v] at hj₀_eq
      rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_T₀ h)), zero_sub, neg_eq_zero,
        mul_eq_zero] at hj₀_eq
      exact hj₀_eq.resolve_right hj₀_pos.ne'
    intro b
    have hb_eq : v b.val.val = 0 := congr_fun hv0 b.val.val
    have hb_in : ∃ hj : ∑ i, p i * M i b.val.val = 0, (⟨b.val.val, hj⟩ : Jstar) ∈ T₀ :=
        ⟨b.val.property, b.property⟩
    dsimp only [v] at hb_eq
    rw [dite_eq_left hb_in, hs0, zero_mul, sub_zero, Finset.sum_eq_single b] at hb_eq
    · simpa using hb_eq
    · intro d _ hdb
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hdb (Subtype.ext (Subtype.ext heq)))
    · intro hb_mem; exact False.elim (hb_mem (Finset.mem_univ b))
  obtain ⟨γ, hγ_range, hγ_rank, hlin_γ⟩ := exists_col_basis_submatrix_supset Mstar T₀ hli_T₀
  have hj₀_not_range : j₀s ∉ Set.range γ := by
    rintro ⟨t₀, ht₀⟩
    have hall_J₀ : ∀ j : Jstar, 0 < q j.val → j ∈ Set.range γ := by
      intro j hqj
      by_cases heq : j = j₀s
      · exact ⟨t₀, ht₀.trans heq.symm⟩
      · exact hγ_range j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj, heq⟩)
    let coeff : Fin k → ℝ := fun t ↦ q (γ t).val
    have hsum_zero : ∑ t : Fin k, coeff t • (Mstar.submatrix id γ).col t = 0 := by
      ext is
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Mstar, Matrix.submatrix_apply,
        Matrix.col_apply, id_eq, Pi.zero_apply]
      have hpart : (∑ t : Fin k, q (γ t).val * M is.val (γ t).val) = ∑ j : J, M is.val j * q j := by
        have hsum_img : (∑ t : Fin k, q (γ t).val * M is.val (γ t).val) =
            ∑ j ∈ Finset.univ.image (fun t : Fin k ↦ (γ t).val), q j * M is.val j :=
          (Finset.sum_image (s := Finset.univ) (f := fun j ↦ q j * M is.val j)
            (fun t₁ _ t₂ _ (heq : (γ t₁).val = (γ t₂).val) ↦ γ.injective (Subtype.ext heq))).symm
        rw [hsum_img]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).trans
          (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
        have hqj0 : q j = 0 := by
          by_contra hne0
          have hpos : 0 < q j := lt_of_le_of_ne (hq_ext.1.1 j) (Ne.symm hne0)
          obtain ⟨t, ht⟩ := hall_J₀ ⟨j, hcomp_col j hpos⟩ hpos
          exact hj_not (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, congr_arg Subtype.val ht⟩)
        rw [hqj0, zero_mul]
      rw [hpart, is.property]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hlin_γ coeff hsum_zero t₀
    dsimp only [coeff] at hcoeff0
    rw [ht₀] at hcoeff0
    linarith [hj₀_pos]
  let ρ' : Fin (k + 1) ↪ Istar :=
    ⟨Fin.snoc ρ i₀s, fin_snoc_injective ρ.injective hi₀_not_range⟩
  let γ' : Fin (k + 1) ↪ Jstar :=
    ⟨Fin.snoc γ j₀s, fin_snoc_injective γ.injective hj₀_not_range⟩
  let eI : Fin (k + 1) ↪ I := ρ'.trans ⟨Subtype.val, Subtype.val_injective⟩
  let eJ : Fin (k + 1) ↪ J := γ'.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hunit_k : IsUnit (Mstar.submatrix ρ γ).det :=
    Matrix.isUnit_det_submatrix_of_rank_eq (Fintype.card_fin k) hρ_rank hγ_rank
  have hrank_k_le : k ≤ (M.submatrix eI eJ).rank := by
    have hsub : Mstar.submatrix ρ γ = (M.submatrix eI eJ).submatrix Fin.castSucc Fin.castSucc := by
      ext a b; simp [Mstar, eI, eJ, ρ', γ']
    have hrank_eq : (Mstar.submatrix ρ γ).rank = k :=
      (Matrix.isUnit_det_submatrix_iff_rank_eq (Fintype.card_fin k)).mp hunit_k
    have hle : (Mstar.submatrix ρ γ).rank ≤ (M.submatrix eI eJ).rank :=
      hsub ▸ Matrix.rank_submatrix_le _ _ _
    omega
  have hrank_le_k : (M.submatrix eI eJ).rank ≤ k := by
    have hsub : M.submatrix eI eJ = Mstar.submatrix ρ' γ' := rfl
    rw [hsub]
    exact Matrix.rank_submatrix_le Mstar ρ' γ'
  have hr_suppI : ∀ i, 0 < x.weights i → i ∈ Set.range eI := by
    intro i hxi
    rw [hx_w] at hxi
    by_cases heq : i = i₀
    · exact ⟨Fin.last k, by simp [eI, ρ', i₀s, heq]⟩
    · have hne_s : (⟨i, hcomp_row i hxi⟩ : Istar) ≠ i₀s := fun h ↦ heq (congr_arg Subtype.val h)
      obtain ⟨t, ht⟩ := hρ_range ⟨i, hcomp_row i hxi⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hne_s⟩)
      exact ⟨Fin.castSucc t, by simp [eI, ρ', ht]⟩
  have hr_suppJ : ∀ j, 0 < y.weights j → j ∈ Set.range eJ := by
    intro j hyj
    rw [hy_w] at hyj
    by_cases heq : j = j₀
    · exact ⟨Fin.last k, by simp [eJ, γ', j₀s, heq]⟩
    · have hne_s : (⟨j, hcomp_col j hyj⟩ : Jstar) ≠ j₀s := fun h ↦ heq (congr_arg Subtype.val h)
      obtain ⟨t, ht⟩ := hγ_range ⟨j, hcomp_col j hyj⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj, hne_s⟩)
      exact ⟨Fin.castSucc t, by simp [eJ, γ', ht]⟩
  refine ⟨x, y, k + 1, eI, eJ, hsaddle, Nat.le_add_left 1 k, hr_suppI, hr_suppJ,
    by omega, ?_, ?_⟩
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
    have hpart : (∑ b : Fin (k + 1), M (eI a) (eJ b) * y.weights (eJ b)) =
        ∑ j : J, M (eI a) j * y.weights j := by
      have hsum_img : (∑ b : Fin (k + 1), M (eI a) (eJ b) * y.weights (eJ b)) =
          ∑ j ∈ Finset.univ.image (fun b : Fin (k + 1) ↦ eJ b), M (eI a) j * y.weights j :=
        (Finset.sum_image (s := Finset.univ) (f := fun j ↦ M (eI a) j * y.weights j)
          (fun _ _ _ _ h ↦ eJ.injective h)).symm
      rw [hsum_img]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hyj0 : y.weights j = 0 := by
        by_contra hne0
        have hpos : 0 < y.weights j := lt_of_le_of_ne (y.weights_nonneg j) (Ne.symm hne0)
        obtain ⟨b, hb⟩ := hr_suppJ j hpos
        exact hj_not (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
      rw [hyj0, mul_zero]
    rw [hpart]
    simp only [hy_w]
    exact (ρ' a).property
  · ext b
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Pi.zero_apply]
    have hpart : (∑ a : Fin (k + 1), M (eI a) (eJ b) * x.weights (eI a)) =
        ∑ i : I, p i * M i (eJ b) := by
      have hsum_img : (∑ a : Fin (k + 1), M (eI a) (eJ b) * x.weights (eI a)) =
          ∑ i ∈ Finset.univ.image (fun a : Fin (k + 1) ↦ eI a), M i (eJ b) * x.weights i :=
        (Finset.sum_image (s := Finset.univ) (f := fun i ↦ M i (eJ b) * x.weights i)
          (fun _ _ _ _ h ↦ eI.injective h)).symm
      rw [hsum_img]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_).trans
        (Finset.sum_congr rfl fun i _ ↦ by rw [hx_w, mul_comm])
      have hxi0 : x.weights i = 0 := by
        by_contra hne0
        have hpos : 0 < x.weights i := lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hne0)
        obtain ⟨a, ha⟩ := hr_suppI i hpos
        exact hi_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      rw [hxi0, mul_zero]
    rw [hpart]
    exact (γ' b).property

end BasisExtension

/-! ### 3. Adjugate rank-one factorization and determinant polynomial derivative at `0` -/

section AdjugateDerivative

private lemma adjugate_eq_smul_vecMulVec_of_corank_one {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.rank + 1 = r) {ξ η : Fin r → ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (hAη : A *ᵥ η = 0) (hAξ : Aᵀ *ᵥ ξ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ A.adjugate = c • Matrix.vecMulVec η ξ := by
  have hA' : A.rank + 1 = Fintype.card (Fin r) := by simpa using hA
  obtain ⟨u, v, hu, hv, hAu, hAv, hadj⟩ :=
    Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hA'
  have hker_right : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hrn
    omega
  have hker_left : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin,
      A.rank_transpose] at hrn
    omega
  let η' : LinearMap.ker A.mulVecLin := ⟨η, LinearMap.mem_ker.mpr hAη⟩
  let u' : LinearMap.ker A.mulVecLin := ⟨u, LinearMap.mem_ker.mpr hAu⟩
  obtain ⟨c₁, hc₁⟩ :=
    (finrank_eq_one_iff_of_ne_zero' η' (Subtype.coe_ne_coe.mp hη)).mp hker_right u'
  let ξ' : LinearMap.ker Aᵀ.mulVecLin := ⟨ξ, LinearMap.mem_ker.mpr hAξ⟩
  let v' : LinearMap.ker Aᵀ.mulVecLin := ⟨v, LinearMap.mem_ker.mpr hAv⟩
  obtain ⟨c₂, hc₂⟩ :=
    (finrank_eq_one_iff_of_ne_zero' ξ' (Subtype.coe_ne_coe.mp hξ)).mp hker_left v'
  have hu_eq : u = c₁ • η := (congr_arg Subtype.val hc₁).symm
  have hv_eq : v = c₂ • ξ := (congr_arg Subtype.val hc₂).symm
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hu (by simp [hu_eq, h0])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hv (by simp [hv_eq, h0])
  refine ⟨c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
  rw [hadj, hu_eq, hv_eq]
  ext a b
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

private lemma coeff_one_prod_C_add_C_mul_X {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) :
    (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).coeff 1 =
      ∑ j ∈ s, b j * ∏ l ∈ s.erase j, a l := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.erase_insert hj]
    set Q : Polynomial ℝ := ∏ l ∈ s, (Polynomial.C (a l) + Polynomial.C (b l) * Polynomial.X)
    have hcoeff0 : Q.coeff 0 = ∏ l ∈ s, a l := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_prod]
      exact Finset.prod_congr rfl fun l _ ↦ by simp
    have hsplit : (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) * Q =
        Polynomial.C (a j) * Q + Polynomial.C (b j) * (Polynomial.X * Q) := by ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, ih, hcoeff0, Finset.mul_sum, add_comm]
    refine congr_arg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkj : k ≠ j := ne_of_mem_of_not_mem hk hj
    rw [Finset.erase_insert_of_ne hkj.symm, Finset.prod_insert (by simp [hj]), mul_left_comm]

private lemma coeff_one_det_C_sub_C_mul_X {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ) :
    ((Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (A a b) - Polynomial.C (B a b) * Polynomial.X).det).coeff 1 =
      - ∑ a : Fin r, ∑ b : Fin r, A.adjugate b a * B a b := by
  let M : Matrix (Fin r) (Fin r) (Polynomial ℝ) :=
    Matrix.of fun a b ↦ Polynomial.C (A a b) - Polynomial.C (B a b) * Polynomial.X
  change M.det.coeff 1 = _
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (((Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ b : Fin r, M (σ b) b).coeff 1) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ b : Fin r, (-B (σ b) b) * ∏ l ∈ Finset.univ.erase b, A (σ l) l := by
    intro σ
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hprod : (∏ b : Fin r, M (σ b) b) =
        ∏ b : Fin r, (Polynomial.C (A (σ b) b) + Polynomial.C (-B (σ b) b) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      change Polynomial.C (A (σ b) b) - Polynomial.C (B (σ b) b) * Polynomial.X = _
      rw [map_neg]
      ring
    rw [hprod, coeff_one_prod_C_add_C_mul_X]
  simp only [← Polynomial.C_eq_intCast]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  simp only [Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hcol : ∀ b : Fin r,
      (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (B (σ b) b * ∏ l ∈ Finset.univ.erase b, A (σ l) l)) =
      (A.updateCol b fun a ↦ B a b).det := by
    intro b
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    congr 1
    simp only [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.sum_congr rfl fun b _ ↦ hcol b]
  rw [Matrix.sum_det_updateCol_eq_trace_adjugate_mul, Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag, Matrix.mul_apply]

/-- **Perturbed Shapley--Snow Square Kernel Theorem**: for any finite nonempty matrix
$M \in \mathbb{R}^{I \times J}$ with row-maximizing value $\mathrm{val}(M) = 0$ and any entrywise
strictly positive matrix $B \in (0, \infty)^{I \times J}$, there exist a mixed saddle point
$(x^*, y^*) \in \Delta_I \times \Delta_J$, a dimension $r \ge 1$, and embeddings
$e_I \colon \mathrm{Fin}\,r \hookrightarrow I$, $e_J \colon \mathrm{Fin}\,r \hookrightarrow J$
covering $\mathrm{supp}(x^*) \times \mathrm{supp}(y^*)$ such that $\det M_{e_I, e_J} = 0$ and the
determinant polynomial $P(X) = \det(M_{e_I, e_J} - X\,B_{e_I, e_J})$ satisfies $P(0) = 0$,
$P'(0) \ne 0$, $\deg P \ge 1$, and $P \ne 0$. -/
theorem exists_shapleySnow_submatrix_and_det_poly_deg_pos
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (M : Matrix I J ℝ) (hM : matrixRowMaxVal M = 0)
    (B : Matrix I J ℝ) (hB : ∀ i j, 0 < B i j) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J),
      IsMatrixGameSaddle M x y ∧
      1 ≤ r ∧
      (∀ i, 0 < x.weights i → i ∈ Set.range eI) ∧
      (∀ j, 0 < y.weights j → j ∈ Set.range eJ) ∧
      (M.submatrix eI eJ).det = 0 ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (a b : Fin r) ↦
          Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X).det
      P.eval 0 = 0 ∧ P.derivative.eval 0 ≠ 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 := by
  classical
  obtain ⟨x, y, r, eI, eJ, hsaddle, hr1, hsuppI, hsuppJ, hrank, hker_y, hker_x⟩ :=
    exists_corank_one_support_submatrix M hM
  let A : Matrix (Fin r) (Fin r) ℝ := M.submatrix eI eJ
  let Bsub : Matrix (Fin r) (Fin r) ℝ := B.submatrix eI eJ
  let ξ : Fin r → ℝ := fun a ↦ x.weights (eI a)
  let η : Fin r → ℝ := fun b ↦ y.weights (eJ b)
  have hsum_ξ : ∑ a : Fin r, ξ a = 1 := by
    have hpart : (∑ a : Fin r, x.weights (eI a)) = ∑ i : I, x.weights i := by
      have hsum_img : (∑ a : Fin r, x.weights (eI a)) =
          ∑ i ∈ Finset.univ.image (fun a : Fin r ↦ eI a), x.weights i :=
        (Finset.sum_image (fun _ _ _ _ h ↦ eI.injective h)).symm
      rw [hsum_img]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
      by_contra hne0
      have hpos : 0 < x.weights i := lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hne0)
      obtain ⟨a, ha⟩ := hsuppI i hpos
      exact hi_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    exact hpart.trans x.total_of_fintype
  have hsum_η : ∑ b : Fin r, η b = 1 := by
    have hpart : (∑ b : Fin r, y.weights (eJ b)) = ∑ j : J, y.weights j := by
      have hsum_img : (∑ b : Fin r, y.weights (eJ b)) =
          ∑ j ∈ Finset.univ.image (fun b : Fin r ↦ eJ b), y.weights j :=
        (Finset.sum_image (fun _ _ _ _ h ↦ eJ.injective h)).symm
      rw [hsum_img]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      by_contra hne0
      have hpos : 0 < y.weights j := lt_of_le_of_ne (y.weights_nonneg j) (Ne.symm hne0)
      obtain ⟨b, hb⟩ := hsuppJ j hpos
      exact hj_not (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
    exact hpart.trans y.total_of_fintype
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hsum_ξ
  have hη_ne : η ≠ 0 := fun h0 ↦ by simp [h0] at hsum_η
  obtain ⟨c, hc_ne, hadj⟩ :=
    adjugate_eq_smul_vecMulVec_of_corank_one A hrank hξ_ne hη_ne hker_y hker_x
  have hdetA : A.det = 0 := by
    dsimp only [A]
    rw [Matrix.det_eq_zero_iff_rank_lt_card, Fintype.card_fin]
    omega
  let P : Polynomial ℝ :=
    (Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X).det
  have hPeval0 : P.eval 0 = 0 := by
    have hm : (Polynomial.evalRingHom 0).mapMatrix
        (Matrix.of fun (a b : Fin r) ↦
          Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X) = A := by
      ext a b; simp [A]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hm, hdetA]
  have hPderiv0 : P.derivative.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one]
    have hcoeff : P.coeff 1 = - ∑ a : Fin r, ∑ b : Fin r, A.adjugate b a * Bsub a b :=
      coeff_one_det_C_sub_C_mul_X A Bsub
    rw [hcoeff, neg_ne_zero]
    have hsum_eq : (∑ a : Fin r, ∑ b : Fin r, A.adjugate b a * Bsub a b) =
        c * ∑ a : Fin r, ∑ b : Fin r, ξ a * Bsub a b * η b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hadj]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    rw [hsum_eq]
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
    let bmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin r × Fin r ↦ Bsub p.1 p.2
    have hbmin_pos : 0 < bmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hB (eI p.1) (eJ p.2)
    have hquad_pos : 0 < ∑ a : Fin r, ∑ b : Fin r, ξ a * Bsub a b * η b := by
      have hge : bmin ≤ ∑ a : Fin r, ∑ b : Fin r, ξ a * Bsub a b * η b := by
        calc bmin = bmin * ((∑ a : Fin r, ξ a) * (∑ b : Fin r, η b)) := by
              rw [hsum_ξ, hsum_η, mul_one, mul_one]
          _ = ∑ a : Fin r, ∑ b : Fin r, ξ a * bmin * η b := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ ∑ a : Fin r, ∑ b : Fin r, ξ a * Bsub a b * η b := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              have hle : bmin ≤ Bsub a b :=
                Finset.inf'_le (fun p : Fin r × Fin r ↦ Bsub p.1 p.2) (Finset.mem_univ (a, b))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle (x.weights_nonneg (eI a))) (y.weights_nonneg (eJ b))
      exact hbmin_pos.trans_le hge
    exact mul_ne_zero hc_ne hquad_pos.ne'
  have hPdeg : 1 ≤ P.natDegree := by
    by_contra! hlt
    have hdeg0 : P.natDegree = 0 := Nat.lt_one_iff.mp hlt
    have hderiv0 : P.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    exact hPderiv0 (by simp [hderiv0])
  have hPne0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hPderiv0
  exact ⟨x, y, r, eI, eJ, hsaddle, hr1, hsuppI, hsuppJ, hdetA, hPeval0, hPderiv0, hPdeg, hPne0⟩

private lemma det_submatrix_equiv_pair {R : Type*} [CommRing R] {r : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (σI σJ : Fin r ≃ I) (A : Matrix I I R) :
    (A.submatrix σI σJ).det =
      ((Equiv.Perm.sign (σJ.trans σI.symm) : ℤ) : R) * A.det := by
  have hdecomp : A.submatrix σI σJ = (A.submatrix σI σI).submatrix id (σJ.trans σI.symm) := by
    ext a b; simp
  rw [hdecomp, Matrix.det_permute', Matrix.det_submatrix_equiv_self]

/-- **Full-Support Square Shapley--Snow Specialization**: when $I = J$ is finite and nonempty and
every optimal row strategy (or every optimal column strategy) of a zero-value square matrix game
$M \in \mathbb{R}^{I \times I}$ has full support on $I$, then $\det M = 0$ and for every
entrywise strictly positive matrix $B \in (0, \infty)^{I \times I}$ the polynomial
$P(X) = \det(M - X\,B)$ satisfies $P(0) = 0$, $P'(0) \ne 0$, $\deg P \ge 1$, and $P \ne 0$. -/
theorem shapleySnow_fullSupport_det_poly_deg_pos
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℝ) (hM : matrixRowMaxVal M = 0)
    (B : Matrix I I ℝ) (hB : ∀ i j, 0 < B i j)
    (hsupp :
      (∀ (x y : StdSimplex ℝ I), IsMatrixGameSaddle M x y → ∀ i, 0 < x.weights i) ∨
      (∀ (x y : StdSimplex ℝ I), IsMatrixGameSaddle M x y → ∀ j, 0 < y.weights j)) :
    M.det = 0 ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (i j : I) ↦
          Polynomial.C (M i j) - Polynomial.C (B i j) * Polynomial.X).det
      P.eval 0 = 0 ∧ P.derivative.eval 0 ≠ 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 := by
  obtain ⟨x, y, r, eI, eJ, hsaddle, _, hsuppI, hsuppJ, hdet_sub, hPeval0, hPderiv0, _, _⟩ :=
    exists_shapleySnow_submatrix_and_det_poly_deg_pos M hM B hB
  have hbijI : Function.Bijective eI := by
    rcases hsupp with hrow | hcol
    · exact ⟨eI.injective, fun i ↦ hsuppI i (hrow x y hsaddle i)⟩
    · have hbijJ : Function.Bijective eJ := ⟨eJ.injective, fun j ↦ hsuppJ j (hcol x y hsaddle j)⟩
      have hcard : Fintype.card (Fin r) = Fintype.card I :=
        Fintype.card_congr (Equiv.ofBijective eJ hbijJ)
      exact (Fintype.bijective_iff_injective_and_card eI).mpr ⟨eI.injective, hcard⟩
  have hbijJ : Function.Bijective eJ := by
    have hcard : Fintype.card (Fin r) = Fintype.card I :=
      Fintype.card_congr (Equiv.ofBijective eI hbijI)
    exact (Fintype.bijective_iff_injective_and_card eJ).mpr ⟨eJ.injective, hcard⟩
  let σI : Fin r ≃ I := Equiv.ofBijective eI hbijI
  let σJ : Fin r ≃ I := Equiv.ofBijective eJ hbijJ
  let eps : ℝ := ((Equiv.Perm.sign (σJ.trans σI.symm) : ℤ) : ℝ)
  have heps_ne : eps ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hdetM : M.det = 0 := by
    have h1 : (M.submatrix eI eJ).det = eps * M.det := det_submatrix_equiv_pair σI σJ M
    rw [hdet_sub] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left heps_ne
  let P : Polynomial ℝ :=
    (Matrix.of fun (i j : I) ↦
      Polynomial.C (M i j) - Polynomial.C (B i j) * Polynomial.X).det
  let Psub : Polynomial ℝ :=
    (Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X).det
  have hPsub_eq : Psub = Polynomial.C eps * P := by
    have hmat : (Matrix.of fun (a b : Fin r) ↦
        Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X) =
        (Matrix.of fun (i j : I) ↦
          Polynomial.C (M i j) - Polynomial.C (B i j) * Polynomial.X).submatrix σI σJ := by
      ext a b; rfl
    change (Matrix.of fun (a b : Fin r) ↦ _).det = _
    rw [hmat, det_submatrix_equiv_pair σI σJ]
    simp [eps, P]
  have hPeval0' : P.eval 0 = 0 := by
    have h1 : Psub.eval 0 = eps * P.eval 0 := by simp [hPsub_eq]
    rw [hPeval0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left heps_ne
  have hPderiv0' : P.derivative.eval 0 ≠ 0 := by
    have h1 : Psub.derivative.eval 0 = eps * P.derivative.eval 0 := by
      simp [hPsub_eq]
    intro h0
    apply hPderiv0
    rw [h1, h0, mul_zero]
  have hPdeg' : 1 ≤ P.natDegree := by
    by_contra! hlt
    have hdeg0 : P.natDegree = 0 := Nat.lt_one_iff.mp hlt
    have hderiv0 : P.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    exact hPderiv0' (by simp [hderiv0])
  have hPne0' : P ≠ 0 := fun h0 ↦ by simp [h0] at hPderiv0'
  exact ⟨hdetM, hPeval0', hPderiv0', hPdeg', hPne0'⟩

end AdjugateDerivative

/-! ### 4. Absorbing game auxiliary-matrix Shapley--Snow corollaries -/

namespace AbsorbingGame

section AuxShapleySnow

open Finset Matrix Polynomial

private lemma auxMatrix_det_poly_comp {I J : Type*}
    (G : AbsorbingGame I J) (lam v : ℝ) {r : ℕ} (eI : Fin r ↪ I) (eJ : Fin r ↪ J) :
    ((Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (lam * G.g (eI a) (eJ b) + (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
        Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det).comp
      (Polynomial.C v + Polynomial.X) =
    (Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (G.auxMatrix lam v (eI a) (eJ b)) -
        Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det := by
  change (Polynomial.compRingHom (Polynomial.C v + Polynomial.X)) _ = _
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_compRingHom,
    Polynomial.sub_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
  rw [mul_add, ← map_mul, ← sub_sub, ← map_sub]
  simp only [auxMatrix_apply]
  rw [mul_comm _ v]

/-- **Shapley--Snow Submatrix Theorem for Absorbing Games**: for any finite nonempty absorbing
game $G$ and discount factor $\lambda \in (0, 1]$, there exist an optimal stationary strategy pair
$(x^*, y^*) \in \Delta_I \times \Delta_J$, an integer $1 \le r \le \min(|I|, |J|)$, and
embeddings $e_I \colon \mathrm{Fin}\,r \hookrightarrow I$, $e_J \colon \mathrm{Fin}\,r
\hookrightarrow J$ containing $\mathrm{supp}(x^*)$ and $\mathrm{supp}(y^*)$ such that the
auxiliary determinant polynomial $P(z) = \det(W_\lambda(z)_{e_I, e_J})$ vanishes at
$z = v_\lambda(G)$ and satisfies $\deg P \ge 1$ and $P \ne 0$. -/
theorem exists_shapleySnow_auxMatrix_submatrix
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J),
      G.IsOptimalStationary lam x y ∧
      1 ≤ r ∧ r ≤ min (Fintype.card I) (Fintype.card J) ∧
      (∀ i, 0 < x.weights i → i ∈ Set.range eI) ∧
      (∀ j, 0 < y.weights j → j ∈ Set.range eJ) ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (a b : Fin r) ↦
          Polynomial.C
            (lam * G.g (eI a) (eJ b) + (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
          Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det
      P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 := by
  let v : ℝ := G.discountedValue lam
  let M : Matrix I J ℝ := G.auxMatrix lam v
  let B : Matrix I J ℝ := Matrix.of fun i j ↦ lam + (1 - lam) * G.q i j
  have hM : matrixRowMaxVal M = 0 := (G.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mpr rfl
  have hB : ∀ i j, 0 < B i j := fun i j ↦
    add_pos_of_pos_of_nonneg hlam.1 (mul_nonneg (sub_nonneg.mpr hlam.2) (G.q_nonneg i j))
  obtain ⟨x, y, r, eI, eJ, hsaddle, hr1, hsuppI, hsuppJ, _, hP₀eval0, _, hP₀deg, _⟩ :=
    exists_shapleySnow_submatrix_and_det_poly_deg_pos M hM B hB
  have hopt : G.IsOptimalStationary lam x y :=
    (G.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix hlam).mpr hsaddle
  have hr_le : r ≤ min (Fintype.card I) (Fintype.card J) :=
    le_min (by simpa using Fintype.card_le_of_injective eI eI.injective)
      (by simpa using Fintype.card_le_of_injective eJ eJ.injective)
  let P : Polynomial ℝ :=
    (Matrix.of fun (a b : Fin r) ↦
      Polynomial.C
        (lam * G.g (eI a) (eJ b) + (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
      Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det
  let P₀ : Polynomial ℝ :=
    (Matrix.of fun (a b : Fin r) ↦
      Polynomial.C (M (eI a) (eJ b)) - Polynomial.C (B (eI a) (eJ b)) * Polynomial.X).det
  have hcomp : P.comp (Polynomial.C v + Polynomial.X) = P₀ := G.auxMatrix_det_poly_comp lam v eI eJ
  have hPeval : P.eval v = 0 := by
    have hev := congr_arg (Polynomial.eval 0) hcomp
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      add_zero, hP₀eval0] at hev
    exact hev
  have hPdeg : 1 ≤ P.natDegree := by
    have hdeg := congr_arg Polynomial.natDegree hcomp
    rw [Polynomial.natDegree_comp, add_comm (Polynomial.C v), Polynomial.natDegree_add_C,
      Polynomial.natDegree_X, mul_one] at hdeg
    change 1 ≤ P₀.natDegree at hP₀deg
    omega
  have hPne0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hPdeg
  exact ⟨x, y, r, eI, eJ, hopt, hr1, hr_le, hsuppI, hsuppJ, hPeval, hPdeg, hPne0⟩

/-- **Full-Support Auxiliary Determinant Theorem for Square Absorbing Games**: when $I = J$ is
finite and nonempty and every optimal stationary row strategy (or every optimal stationary column
strategy) of $G$ at $\lambda \in (0, 1]$ has full support on $I$, then
$\det W_\lambda(v_\lambda(G)) = 0$ and the full auxiliary determinant polynomial
$P(z) = \det W_\lambda(z)$ satisfies $P(v_\lambda(G)) = 0$, $\deg P \ge 1$, and $P \ne 0$. -/
theorem shapleySnow_auxMatrix_fullSupport
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : AbsorbingGame I I) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    (hsupp :
      (∀ (x y : StdSimplex ℝ I), G.IsOptimalStationary lam x y → ∀ i, 0 < x.weights i) ∨
      (∀ (x y : StdSimplex ℝ I), G.IsOptimalStationary lam x y → ∀ j, 0 < y.weights j)) :
    (G.auxMatrix lam (G.discountedValue lam)).det = 0 ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (i j : I) ↦
          Polynomial.C (lam * G.g i j + (1 - lam) * G.q i j * G.w i j) -
            Polynomial.C (lam + (1 - lam) * G.q i j) * Polynomial.X).det
      P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 := by
  let v : ℝ := G.discountedValue lam
  let M : Matrix I I ℝ := G.auxMatrix lam v
  let B : Matrix I I ℝ := Matrix.of fun i j ↦ lam + (1 - lam) * G.q i j
  have hM : matrixRowMaxVal M = 0 := (G.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mpr rfl
  have hB : ∀ i j, 0 < B i j := fun i j ↦
    add_pos_of_pos_of_nonneg hlam.1 (mul_nonneg (sub_nonneg.mpr hlam.2) (G.q_nonneg i j))
  have hsupp' :
      (∀ (x y : StdSimplex ℝ I), IsMatrixGameSaddle M x y → ∀ i, 0 < x.weights i) ∨
      (∀ (x y : StdSimplex ℝ I), IsMatrixGameSaddle M x y → ∀ j, 0 < y.weights j) := by
    rcases hsupp with hrow | hcol
    · exact Or.inl fun x y hs ↦
        hrow x y ((G.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix hlam).mpr hs)
    · exact Or.inr fun x y hs ↦
        hcol x y ((G.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix hlam).mpr hs)
  obtain ⟨hdetM, hP₀eval0, _, hP₀deg, _⟩ :=
    shapleySnow_fullSupport_det_poly_deg_pos M hM B hB hsupp'
  let P : Polynomial ℝ :=
    (Matrix.of fun (i j : I) ↦
      Polynomial.C (lam * G.g i j + (1 - lam) * G.q i j * G.w i j) -
        Polynomial.C (lam + (1 - lam) * G.q i j) * Polynomial.X).det
  let P₀ : Polynomial ℝ :=
    (Matrix.of fun (i j : I) ↦
      Polynomial.C (M i j) - Polynomial.C (B i j) * Polynomial.X).det
  have hcomp : P.comp (Polynomial.C v + Polynomial.X) = P₀ := by
    change (Polynomial.compRingHom (Polynomial.C v + Polynomial.X)) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp]
    rw [mul_add, ← map_mul, ← sub_sub, ← map_sub]
    simp only [M, B, Matrix.of_apply, auxMatrix_apply]
    rw [mul_comm _ v]
  have hPeval : P.eval v = 0 := by
    have hev := congr_arg (Polynomial.eval 0) hcomp
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      add_zero, hP₀eval0] at hev
    exact hev
  have hPdeg : 1 ≤ P.natDegree := by
    have hdeg := congr_arg Polynomial.natDegree hcomp
    rw [Polynomial.natDegree_comp, add_comm (Polynomial.C v), Polynomial.natDegree_add_C,
      Polynomial.natDegree_X, mul_one] at hdeg
    change 1 ≤ P₀.natDegree at hP₀deg
    omega
  have hPne0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hPdeg
  exact ⟨hdetM, hPeval, hPdeg, hPne0⟩

end AuxShapleySnow

end AbsorbingGame

/-! ### 5. Sharpness counterexamples -/

section Sharpness

private def unequalSupportMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, _ => 0
    | 1, 0 => 1
    | 1, 1 => -2
    | 2, 0 => -2
    | _, _ => 1

/-- **Sharpness Counterexample I (Unequal Optimal Support Cardinalities)**: there exists a
$3 \times 2$ zero-value matrix game $M$ admitting a mixed saddle point $(x_0, y_0)$ such that for
every mixed saddle point $(x, y)$ of $M$, $\mathrm{supp}(x) = \{0\}$ has cardinality $1$ while
$\mathrm{supp}(y) = \{0, 1\}$ has cardinality $2$. -/
theorem exists_unequal_support_zero_val_matrix :
    ∃ (M : Matrix (Fin 3) (Fin 2) ℝ) (x₀ : StdSimplex ℝ (Fin 3)) (y₀ : StdSimplex ℝ (Fin 2)),
      matrixRowMaxVal M = 0 ∧
      IsMatrixGameSaddle M x₀ y₀ ∧
      ∀ (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 2)),
        IsMatrixGameSaddle M x y →
        x.weights.support = {0} ∧ y.weights.support = Finset.univ ∧
          x.weights.support.card ≠ y.weights.support.card := by
  let x₀ : StdSimplex ℝ (Fin 3) := StdSimplex.single 0
  let y₀ : StdSimplex ℝ (Fin 2) := StdSimplex.barycenter
  have hs₀ : IsMatrixGameSaddle unequalSupportMatrix x₀ y₀ ∧
      matrixRowMaxVal unequalSupportMatrix = 0 := by
    rw [isMatrixGameSaddle_and_val_eq_iff_pure]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> (rw [Fin.sum_univ_three]; simp [x₀, unequalSupportMatrix])
    · fin_cases i
      · rw [Fin.sum_univ_two]; simp [y₀, unequalSupportMatrix, StdSimplex.weights_barycenter_apply]
      · rw [Fin.sum_univ_two]; simp [y₀, unequalSupportMatrix, StdSimplex.weights_barycenter_apply]
        norm_num
      · rw [Fin.sum_univ_two]; simp [y₀, unequalSupportMatrix, StdSimplex.weights_barycenter_apply]
        norm_num
  refine ⟨unequalSupportMatrix, x₀, y₀, hs₀.2, hs₀.1, fun x y hs ↦ ?_⟩
  have hp := ((isMatrixGameSaddle_and_val_eq_iff_pure (v := 0)).mp ⟨hs, hs₀.2⟩)
  have hx0_col0 : 0 ≤ x.weights 1 - 2 * x.weights 2 := by
    have h := hp.1 0
    rw [Fin.sum_univ_three] at h
    dsimp only [unequalSupportMatrix, Matrix.of_apply] at h; norm_num at h
    linarith
  have hx0_col1 : 0 ≤ -2 * x.weights 1 + x.weights 2 := by
    have h := hp.1 1
    rw [Fin.sum_univ_three] at h
    dsimp only [unequalSupportMatrix, Matrix.of_apply] at h; norm_num at h
    linarith
  have hx1_zero : x.weights 1 = 0 := by linarith [x.weights_nonneg 1, x.weights_nonneg 2]
  have hx2_zero : x.weights 2 = 0 := by linarith [x.weights_nonneg 1, x.weights_nonneg 2]
  have hx0_one : x.weights 0 = 1 := by
    have htot := x.total_of_fintype
    rw [Fin.sum_univ_three] at htot
    linarith
  have hsuppx : x.weights.support = {0} := by
    ext i; fin_cases i <;> simp [hx0_one, hx1_zero, hx2_zero]
  have hy0_row1 : y.weights 0 - 2 * y.weights 1 ≤ 0 := by
    have h := hp.2 1
    rw [Fin.sum_univ_two] at h
    dsimp only [unequalSupportMatrix, Matrix.of_apply] at h; norm_num at h
    linarith
  have hy0_row2 : -2 * y.weights 0 + y.weights 1 ≤ 0 := by
    have h := hp.2 2
    rw [Fin.sum_univ_two] at h
    dsimp only [unequalSupportMatrix, Matrix.of_apply] at h; norm_num at h
    linarith
  have hytot : y.weights 0 + y.weights 1 = 1 := y.total_fin_two
  have hy0_pos : 0 < y.weights 0 := by linarith
  have hy1_pos : 0 < y.weights 1 := by linarith
  have hsuppy : y.weights.support = Finset.univ := by
    ext j; fin_cases j <;> simp [hy0_pos.ne', hy1_pos.ne']
  refine ⟨hsuppx, hsuppy, ?_⟩
  rw [hsuppx, hsuppy]
  simp

private def blockCycleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 => -1
    | 0, 3 => 2
    | 1, 2 => 2
    | 1, 3 => -1
    | 2, 0 => 1
    | 2, 1 => -2
    | 3, 0 => -2
    | 3, 1 => 1
    | _, _ => 0

private noncomputable def halfFirstTwoSimplex : StdSimplex ℝ (Fin 4) :=
  simplexOfFun (fun i : Fin 4 ↦ if i.val < 2 then (1 / 2 : ℝ) else 0)
    (fun i ↦ by split_ifs <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)

/-- **Sharpness Counterexample II (Support Submatrix May Have Identically Vanishing Determinant)**:
there exists a $4 \times 4$ zero-value matrix game $M$ and a strictly positive matrix $B$ such that
every mixed saddle point $(x, y)$ satisfies $\mathrm{supp}(x) = \mathrm{supp}(y) = \{0, 1\}$, yet
the $2 \times 2$ support submatrix $(M - X\,B)_{\{0, 1\}, \{0, 1\}}$ has identically zero
determinant polynomial, showing why Theorem `exists_shapleySnow_submatrix_and_det_poly_deg_pos`
must in general enlarge the support to a larger square submatrix. -/
theorem exists_vanishing_support_submatrix_zero_val_matrix :
    ∃ (M B : Matrix (Fin 4) (Fin 4) ℝ) (x₀ y₀ : StdSimplex ℝ (Fin 4)) (e : Fin 2 ↪ Fin 4),
      (∀ i j, 0 < B i j) ∧
      matrixRowMaxVal M = 0 ∧
      IsMatrixGameSaddle M x₀ y₀ ∧
      Set.range e = ({0, 1} : Set (Fin 4)) ∧
      (∀ (x y : StdSimplex ℝ (Fin 4)),
        IsMatrixGameSaddle M x y →
        x.weights.support = {0, 1} ∧ y.weights.support = {0, 1}) ∧
      (Matrix.of fun (a b : Fin 2) ↦
        Polynomial.C (M (e a) (e b)) - Polynomial.C (B (e a) (e b)) * Polynomial.X).det = 0 := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  let e : Fin 2 ↪ Fin 4 := ⟨Fin.castAdd 2, Fin.castAdd_injective 2 2⟩
  have hw : ∀ i : Fin 4, halfFirstTwoSimplex.weights i = if i.val < 2 then (1 / 2 : ℝ) else 0 :=
    simplexOfFun_weights _ _ _
  have hs₀ : IsMatrixGameSaddle blockCycleMatrix halfFirstTwoSimplex halfFirstTwoSimplex ∧
      matrixRowMaxVal blockCycleMatrix = 0 := by
    rw [isMatrixGameSaddle_and_val_eq_iff_pure]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]; norm_num
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]; norm_num
    · fin_cases i
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]; norm_num
      · rw [Fin.sum_univ_four]; simp [hw, blockCycleMatrix]; norm_num
  have hrange : Set.range e = ({0, 1} : Set (Fin 4)) := by
    ext i
    simp only [Set.mem_range, e, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, rfl⟩⟩
    · constructor
      · rintro ⟨a, ha⟩; fin_cases a <;> simp at ha
      · rintro (h | h) <;> simp at h
    · constructor
      · rintro ⟨a, ha⟩; fin_cases a <;> simp at ha
      · rintro (h | h) <;> simp at h
  refine ⟨blockCycleMatrix, B, halfFirstTwoSimplex, halfFirstTwoSimplex, e,
    fun _ _ ↦ zero_lt_one, hs₀.2, hs₀.1, hrange, fun x y hs ↦ ?_, ?_⟩
  · have hp := ((isMatrixGameSaddle_and_val_eq_iff_pure (v := 0)).mp ⟨hs, hs₀.2⟩)
    have hc0 : 0 ≤ x.weights 2 - 2 * x.weights 3 := by
      have h := hp.1 0; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hc1 : 0 ≤ -2 * x.weights 2 + x.weights 3 := by
      have h := hp.1 1; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hc2 : 0 ≤ -x.weights 0 + 2 * x.weights 1 := by
      have h := hp.1 2; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hc3 : 0 ≤ 2 * x.weights 0 - x.weights 1 := by
      have h := hp.1 3; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hx2 : x.weights 2 = 0 := by linarith [x.weights_nonneg 2, x.weights_nonneg 3]
    have hx3 : x.weights 3 = 0 := by linarith [x.weights_nonneg 2, x.weights_nonneg 3]
    have hxtot : x.weights 0 + x.weights 1 = 1 := by
      have htot := x.total_of_fintype; rw [Fin.sum_univ_four] at htot; linarith
    have hx0_pos : 0 < x.weights 0 := by linarith
    have hx1_pos : 0 < x.weights 1 := by linarith
    have hr0 : -y.weights 2 + 2 * y.weights 3 ≤ 0 := by
      have h := hp.2 0; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hr1 : 2 * y.weights 2 - y.weights 3 ≤ 0 := by
      have h := hp.2 1; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hr2 : y.weights 0 - 2 * y.weights 1 ≤ 0 := by
      have h := hp.2 2; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hr3 : -2 * y.weights 0 + y.weights 1 ≤ 0 := by
      have h := hp.2 3; rw [Fin.sum_univ_four] at h
      dsimp only [blockCycleMatrix, Matrix.of_apply] at h; norm_num at h; linarith
    have hy2 : y.weights 2 = 0 := by linarith [y.weights_nonneg 2, y.weights_nonneg 3]
    have hy3 : y.weights 3 = 0 := by linarith [y.weights_nonneg 2, y.weights_nonneg 3]
    have hytot : y.weights 0 + y.weights 1 = 1 := by
      have htot := y.total_of_fintype; rw [Fin.sum_univ_four] at htot; linarith
    have hy0_pos : 0 < y.weights 0 := by linarith
    have hy1_pos : 0 < y.weights 1 := by linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [hx0_pos.ne', hx1_pos.ne', hx2, hx3]
    · ext j; fin_cases j <;> simp [hy0_pos.ne', hy1_pos.ne', hy2, hy3]
  · rw [Matrix.det_fin_two]
    simp [blockCycleMatrix, B, e]

end Sharpness

end PaperLib.ProbabilityTheory

end
