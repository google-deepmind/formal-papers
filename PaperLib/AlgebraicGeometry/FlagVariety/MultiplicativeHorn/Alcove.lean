module

public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The Special Unitary Weyl Alcove and Conjugacy Classification

This module defines the fundamental Weyl alcove $\Delta(n) \subseteq \mathbb{R}^n$ of the special
unitary group $\mathrm{SU}(n) = \mathrm{Matrix.specialUnitaryGroup}\ (\mathrm{Fin}\ n)\ \mathbb{C}$,
proves its sharp coordinate bounds, convexity, and compactness, constructs the associated diagonal
alcove matrices and conjugacy classes, establishes the bijective classification
$\Delta(n) \simeq \mathrm{ConjClasses}(\mathrm{SU}(n))$, constructs the rank-$2$ homeomorphism
$[0, \pi] \simeq_{\mathrm{top}} \Delta(2)$, and proves the contragredient inverse-conjugacy
involution together with the $1$-factor and $2$-factor multiplicative product characterizations in
$\mathrm{SU}(n)$.

## Main declarations

* `PaperLib.Matrix.specialUnitaryAlcove`, `PaperLib.Matrix.specialUnitaryAlcove_def`,
  `PaperLib.Matrix.mem_specialUnitaryAlcove_iff`,
  `PaperLib.Matrix.mem_specialUnitaryAlcove_succ_iff`:
  the Weyl alcove $\Delta(n) = \{\alpha \in \mathbb{R}^n \mid \alpha_0 \ge \dots \ge \alpha_{n-1},
  \ \forall i\, j,\, \alpha_i - \alpha_j \le 1,\ \sum_i \alpha_i = 0\}$ and its $(n+1)$-variable
  characterization via $\alpha_0 - 1 \le \alpha_n$.
* `PaperLib.Matrix.zero_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.eq_zero_of_mem_specialUnitaryAlcove_subsingleton`,
  `PaperLib.Matrix.specialUnitaryAlcove_zero`, `PaperLib.Matrix.specialUnitaryAlcove_one`,
  `PaperLib.Matrix.abs_apply_le_sub_one_div_of_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.abs_apply_lt_one_of_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.abs_apply_le_one_of_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.sum_finset_le_of_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.convex_specialUnitaryAlcove`, `PaperLib.Matrix.isClosed_specialUnitaryAlcove`,
  `PaperLib.Matrix.isCompact_specialUnitaryAlcove`: low-rank singletons $\Delta(0) = \{0\}$ and
  $\Delta(1) = \{0\}$, sharp coordinate bound $|\alpha_i| \le (n - 1) / n$, subset-sum
  inequalities, convexity, closedness, and compactness of $\Delta(n)$.
* `PaperLib.Matrix.specialUnitaryAlcoveDiag`, `PaperLib.Matrix.coe_specialUnitaryAlcoveDiag`,
  `PaperLib.Matrix.specialUnitaryAlcoveDiag_zero`,
  `PaperLib.Matrix.specialUnitaryAlcoveDiag_eq_one_iff_of_mem`,
  `PaperLib.Matrix.specialUnitaryAlcoveConjClass`,
  `PaperLib.Matrix.specialUnitaryAlcoveConjClass_def`,
  `PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff`: diagonal alcove matrices
  $\mathrm{diag}(\exp(2\pi i \alpha_0), \dots, \exp(2\pi i \alpha_{n-1})) \in \mathrm{SU}(n)$ and
  their conjugacy classes.
* `PaperLib.Matrix.exists_mem_specialUnitaryAlcove_isConj`,
  `PaperLib.Matrix.eq_of_mem_specialUnitaryAlcove_of_isConj`,
  `PaperLib.Matrix.existsUnique_mem_specialUnitaryAlcove_isConj`,
  `PaperLib.Matrix.specialUnitaryAlcoveEquivConjClasses`,
  `PaperLib.Matrix.specialUnitaryAlcoveEquivConjClasses_apply`,
  `PaperLib.Matrix.specialUnitaryAlcoveEquivConjClasses_symm_mk_eq_iff`: existence and uniqueness
  of the alcove representative in each $\mathrm{SU}(n)$-conjugacy class and the canonical bijection
  $\Delta(n) \simeq \mathrm{ConjClasses}(\mathrm{SU}(n))$.
* `PaperLib.Matrix.su2AlcoveVec`, `PaperLib.Matrix.su2AlcoveVec_def`,
  `PaperLib.Matrix.su2AlcoveVec_apply_zero`, `PaperLib.Matrix.su2AlcoveVec_apply_one`,
  `PaperLib.Matrix.sum_su2AlcoveVec`,
  `PaperLib.Matrix.su2AlcoveVec_mem_specialUnitaryAlcove_iff`,
  `PaperLib.Matrix.specialUnitaryAlcoveDiag_su2AlcoveVec`,
  `PaperLib.Matrix.two_mul_pi_mul_su2AlcoveVec_zero`,
  `PaperLib.Matrix.su2AlcoveVec_two_mul_pi_mul_apply_zero`,
  `PaperLib.Matrix.two_mul_pi_mul_apply_zero_mem_Icc_of_mem_specialUnitaryAlcove_two`,
  `PaperLib.Matrix.continuous_su2AlcoveVec`, `PaperLib.Matrix.su2AlcoveHomeomorphIcc`,
  `PaperLib.Matrix.su2AlcoveHomeomorphIcc_apply`,
  `PaperLib.Matrix.su2AlcoveHomeomorphIcc_symm_apply`: rank-$2$ specialization identifying
  $\theta \in [0, \pi]$ with $(\theta / (2\pi), -\theta / (2\pi)) \in \Delta(2)$ via a topological
  homeomorphism and matching `TauCeti.SU2.torusExp`.
* `PaperLib.Matrix.dualAlcoveVec`, `PaperLib.Matrix.dualAlcoveVec_def`,
  `PaperLib.Matrix.dualAlcoveVec_apply`, `PaperLib.Matrix.dualAlcoveVec_dualAlcoveVec`,
  `PaperLib.Matrix.dualAlcoveVec_su2AlcoveVec`, `PaperLib.Matrix.sum_dualAlcoveVec`,
  `PaperLib.Matrix.sum_dualAlcoveVec_eq_zero`,
  `PaperLib.Matrix.dualAlcoveVec_mem_specialUnitaryAlcove`,
  `PaperLib.Matrix.isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec`,
  `PaperLib.Matrix.inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec_iff`,
  `PaperLib.Matrix.specialUnitary_exists_prod_fin_one_iff`,
  `PaperLib.Matrix.specialUnitary_exists_prod_fin_two_iff`: the contragredient involution
  $\alpha^\vee_i = -\alpha_{n - 1 - i}$ on $\Delta(n)$, conjugacy equivalence for inverses, and
  characterizations of $1$-tuples and $2$-tuples in prescribed $\mathrm{SU}(n)$-conjugacy classes
  with product $1$.

## References

* Nathan Grieve, *About the Bohr-Sommerfeld polytope and the multiplicative
  $\operatorname{SU}(2)$-eigenvalue problem for the trinion*, arXiv:2506.16681 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

/-! ### Unitary Weyl Alcove $\Delta(n) \subseteq \mathbb{R}^n$ -/

/-- The fundamental **Weyl alcove** $\Delta(n) \subseteq \mathbb{R}^n$ of $\mathrm{SU}(n)$,
consisting of antitone real $n$-tuples $\alpha$ of trace zero whose pairwise differences satisfy
$\alpha_i - \alpha_j \le 1$. -/
@[expose]
def specialUnitaryAlcove (n : ℕ) : Set (Fin n → ℝ) :=
  {α | Antitone α ∧ (∀ i j : Fin n, α i - α j ≤ 1) ∧ ∑ i : Fin n, α i = 0}

/-- Definitional characterization of `PaperLib.Matrix.specialUnitaryAlcove`. -/
theorem specialUnitaryAlcove_def (n : ℕ) :
    specialUnitaryAlcove n =
      {α | Antitone α ∧ (∀ i j : Fin n, α i - α j ≤ 1) ∧ ∑ i : Fin n, α i = 0} :=
  rfl

@[grind =]
theorem mem_specialUnitaryAlcove_iff {n : ℕ} {α : Fin n → ℝ} :
    α ∈ specialUnitaryAlcove n ↔
      Antitone α ∧ (∀ i j : Fin n, α i - α j ≤ 1) ∧ ∑ i : Fin n, α i = 0 :=
  Iff.rfl

/-- For nonempty index sets $\mathrm{Fin}(n + 1)$, an antitone trace-zero tuple $\alpha$ satisfies
all pairwise bounds $\alpha_i - \alpha_j \le 1$ if and only if $\alpha_0 - 1 \le \alpha_n$. -/
theorem mem_specialUnitaryAlcove_succ_iff {n : ℕ} {α : Fin (n + 1) → ℝ} :
    α ∈ specialUnitaryAlcove (n + 1) ↔
      Antitone α ∧ α 0 - 1 ≤ α (Fin.last n) ∧ ∑ i : Fin (n + 1), α i = 0 := by
  rw [mem_specialUnitaryAlcove_iff]
  refine ⟨fun ⟨hant, hdiff, hsum⟩ ↦ ⟨hant, by linarith [hdiff 0 (Fin.last n)], hsum⟩,
    fun ⟨hant, hlast, hsum⟩ ↦ ⟨hant, fun i j ↦ ?_, hsum⟩⟩
  have hi : α i ≤ α 0 := hant (Fin.zero_le i)
  have hj : α (Fin.last n) ≤ α j := hant (Fin.le_last j)
  linarith

/-- The zero vector belongs to the Weyl alcove $\Delta(n)$ for every $n$. -/
theorem zero_mem_specialUnitaryAlcove (n : ℕ) : (0 : Fin n → ℝ) ∈ specialUnitaryAlcove n :=
  ⟨antitone_const, fun _ _ ↦ by norm_num, Finset.sum_const_zero⟩

/-- For $n \le 1$, the zero vector is the sole element of $\Delta(n)$. -/
theorem eq_zero_of_mem_specialUnitaryAlcove_subsingleton {n : ℕ} (hn : n ≤ 1) {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) : α = 0 := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · obtain rfl : n = 0 := by omega
    ext i
    fin_cases i
    simpa using hα.2.2

/-- In rank $0$, the Weyl alcove $\Delta(0)$ consists solely of the zero vector. -/
theorem specialUnitaryAlcove_zero : specialUnitaryAlcove 0 = {0} :=
  Set.Subset.antisymm (fun _ hα ↦ eq_zero_of_mem_specialUnitaryAlcove_subsingleton (by omega) hα)
    (Set.singleton_subset_iff.mpr (zero_mem_specialUnitaryAlcove 0))

/-- In rank $1$, the Weyl alcove $\Delta(1)$ consists solely of the zero vector. -/
theorem specialUnitaryAlcove_one : specialUnitaryAlcove 1 = {0} :=
  Set.Subset.antisymm (fun _ hα ↦ eq_zero_of_mem_specialUnitaryAlcove_subsingleton le_rfl hα)
    (Set.singleton_subset_iff.mpr (zero_mem_specialUnitaryAlcove 1))

/-- Every coordinate of $\alpha \in \Delta(n)$ satisfies $|\alpha_i| \le (n - 1) / n$. -/
theorem abs_apply_le_sub_one_div_of_mem_specialUnitaryAlcove {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) (i : Fin n) : |α i| ≤ ((n : ℝ) - 1) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one]
  have hupper : α i * (n : ℝ) ≤ (n : ℝ) - 1 := by
    have hsum_eq : α i * (n : ℝ) = ∑ j ∈ Finset.univ.erase i, (α i - α j) := by
      have hfull : ∑ j : Fin n, (α i - α j) = α i * (n : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hα.2.2,
          sub_zero, mul_comm]
      rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
    calc
      α i * (n : ℝ) = ∑ j ∈ Finset.univ.erase i, (α i - α j) := hsum_eq
      _ ≤ ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hα.2.1 i j
      _ = (n : ℝ) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hlower : -((n : ℝ) - 1) ≤ α i * (n : ℝ) := by
    have hsum_eq : -(α i * (n : ℝ)) = ∑ j ∈ Finset.univ.erase i, (α j - α i) := by
      have hfull : ∑ j : Fin n, (α j - α i) = -(α i * (n : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hα.2.2]
        ring
      rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
    have hneg : -(α i * (n : ℝ)) ≤ (n : ℝ) - 1 :=
      calc
        -(α i * (n : ℝ)) = ∑ j ∈ Finset.univ.erase i, (α j - α i) := hsum_eq
        _ ≤ ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hα.2.1 j i
        _ = (n : ℝ) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith
  rw [abs_le, ← neg_div]
  exact ⟨(div_le_iff₀ hn).mpr hlower, (le_div_iff₀ hn).mpr hupper⟩

/-- Every coordinate of $\alpha \in \Delta(n)$ has strict absolute value less than $1$. -/
theorem abs_apply_lt_one_of_mem_specialUnitaryAlcove {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) (i : Fin n) : |α i| < 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  refine (abs_apply_le_sub_one_div_of_mem_specialUnitaryAlcove hα i).trans_lt ?_
  rw [div_lt_one hn]
  linarith

/-- Every coordinate of $\alpha \in \Delta(n)$ is bounded in absolute value by $1$. -/
theorem abs_apply_le_one_of_mem_specialUnitaryAlcove {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) (i : Fin n) : |α i| ≤ 1 :=
  (abs_apply_lt_one_of_mem_specialUnitaryAlcove hα i).le

/-- For any $\alpha \in \Delta(n)$ and subset $I \subseteq \mathrm{Fin}\ n$,
$n \sum_{k \in I} \alpha_k \le |I| (n - |I|)$. -/
theorem sum_finset_le_of_mem_specialUnitaryAlcove {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) (I : Finset (Fin n)) :
    (n : ℝ) * ∑ k ∈ I, α k ≤ (I.card * (n - I.card) : ℝ) := by
  have hcompl : ∑ k ∈ I, α k + ∑ j ∈ Iᶜ, α j = 0 := by
    rw [Finset.sum_add_sum_compl, hα.2.2]
  have hcard_compl : (Iᶜ.card : ℝ) = (n : ℝ) - I.card := by
    rw [Finset.card_compl, Fintype.card_fin n,
      Nat.cast_sub (I.card_le_univ.trans_eq (Fintype.card_fin n))]
  have hident : (n : ℝ) * ∑ k ∈ I, α k = ∑ k ∈ I, ∑ j ∈ Iᶜ, (α k - α j) := by
    have h1 : (n : ℝ) * ∑ k ∈ I, α k =
        (Iᶜ.card : ℝ) * ∑ k ∈ I, α k - (I.card : ℝ) * ∑ j ∈ Iᶜ, α j := by
      rw [hcard_compl]
      linear_combination (I.card : ℝ) * hcompl
    have h2 : ∑ k ∈ I, ∑ j ∈ Iᶜ, (α k - α j) =
        (Iᶜ.card : ℝ) * ∑ k ∈ I, α k - (I.card : ℝ) * ∑ j ∈ Iᶜ, α j := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    exact h1.trans h2.symm
  calc
    (n : ℝ) * ∑ k ∈ I, α k = ∑ k ∈ I, ∑ j ∈ Iᶜ, (α k - α j) := hident
    _ ≤ ∑ _ ∈ I, ∑ _ ∈ Iᶜ, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hα.2.1 k j
    _ = (I.card * (n - I.card) : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_compl]

/-- The Weyl alcove $\Delta(n) \subseteq \mathbb{R}^n$ is convex. -/
theorem convex_specialUnitaryAlcove (n : ℕ) : Convex ℝ (specialUnitaryAlcove n) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hα.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hβ.1 hij) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * α i + b * β i - (a * α j + b * β j) = a * (α i - α j) + b * (β i - β j) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hα.2.1 i j) ha)
            (mul_le_mul_of_nonneg_left (hβ.2.1 i j) hb)
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hα.2.2, hβ.2.2, mul_zero, add_zero]

/-- The Weyl alcove $\Delta(n) \subseteq \mathbb{R}^n$ is closed. -/
theorem isClosed_specialUnitaryAlcove (n : ℕ) : IsClosed (specialUnitaryAlcove n) := by
  have heq : specialUnitaryAlcove n =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {α : Fin n → ℝ | α j ≤ α i}) ∩
        ((⋂ (i : Fin n) (j : Fin n), {α : Fin n → ℝ | α i - α j ≤ 1}) ∩
          {α : Fin n → ℝ | ∑ i : Fin n, α i = 0}) := by
    ext α
    simp [specialUnitaryAlcove_def, Antitone]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

/-- The Weyl alcove $\Delta(n) \subseteq \mathbb{R}^n$ is compact. -/
theorem isCompact_specialUnitaryAlcove (n : ℕ) : IsCompact (specialUnitaryAlcove n) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := -1)
    (b := 1)) (isClosed_specialUnitaryAlcove n) fun α hα i _ ↦ ?_
  exact abs_le.mp (abs_apply_le_one_of_mem_specialUnitaryAlcove hα i)

/-! ### Diagonal Alcove Matrices and $\mathrm{SU}(n)$-Conjugacy Classification -/

private theorem diagonal_exp_mem_specialUnitaryGroup {n : ℕ} (α : Fin n → ℝ)
    (hsum : ∑ i : Fin n, α i = 0) :
    Matrix.diagonal (fun i : Fin n ↦ Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ))) ∈
      Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.diagonal_mem_unitary.mpr <| Pi.mem_unitary_iff.mpr fun i ↦ ?_, ?_⟩
  · have hcircle : Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ)) =
        (Circle.exp (2 * Real.pi * α i) : ℂ) := by
      rw [Circle.coe_exp]
      push_cast
      ring_nf
    rw [hcircle]
    exact (Circle.exp _).coe_mem_unitary
  · rw [Matrix.det_diagonal, ← Complex.exp_sum]
    have hzero : (∑ i : Fin n, 2 * Real.pi * Complex.I * (α i : ℂ)) = 0 := by
      rw [← Finset.mul_sum]
      have hcast : (∑ i : Fin n, (α i : ℂ)) = ((∑ i : Fin n, α i : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hsum, Complex.ofReal_zero, mul_zero]
    rw [hzero, Complex.exp_zero]

/-- The diagonal special unitary matrix
$\mathrm{diag}(\exp(2\pi i \alpha_0), \dots, \exp(2\pi i \alpha_{n-1})) \in \mathrm{SU}(n)$
associated to a trace-zero real tuple $\alpha \in \mathbb{R}^n$. -/
noncomputable def specialUnitaryAlcoveDiag {n : ℕ} (α : Fin n → ℝ)
    (hsum : ∑ i : Fin n, α i = 0) : Matrix.specialUnitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal fun i : Fin n ↦ Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ)),
    diagonal_exp_mem_specialUnitaryGroup α hsum⟩

@[simp, grind =]
theorem coe_specialUnitaryAlcoveDiag {n : ℕ} (α : Fin n → ℝ) (hsum : ∑ i : Fin n, α i = 0) :
    (specialUnitaryAlcoveDiag α hsum : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal fun i : Fin n ↦ Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ)) :=
  (rfl)

/-- At the zero vector, `PaperLib.Matrix.specialUnitaryAlcoveDiag` is the identity element of
$\mathrm{SU}(n)$. -/
@[simp]
theorem specialUnitaryAlcoveDiag_zero {n : ℕ}
    (hsum : ∑ i : Fin n, (0 : Fin n → ℝ) i = 0 := by simp) :
    specialUnitaryAlcoveDiag (0 : Fin n → ℝ) hsum = 1 := by
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- For $\alpha \in \Delta(n)$, the diagonal matrix `PaperLib.Matrix.specialUnitaryAlcoveDiag`
equals $1$ if and only if $\alpha = 0$. -/
theorem specialUnitaryAlcoveDiag_eq_one_iff_of_mem {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) :
    specialUnitaryAlcoveDiag α hα.2.2 = 1 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i
    have hi : Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ)) = 1 := by
      have hentry := congr_fun₂ (congrArg Subtype.val h) i i
      simpa using hentry
    rw [Complex.exp_eq_one_iff] at hi
    obtain ⟨m, hm⟩ := hi
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hαm : (α i : ℂ) = (m : ℂ) := mul_left_cancel₀ hne (by linear_combination hm)
    have hreal : α i = (m : ℝ) := Complex.ofReal_injective hαm
    have hlt : |α i| < 1 := abs_apply_lt_one_of_mem_specialUnitaryAlcove hα i
    rw [hreal, ← Int.cast_abs] at hlt
    have hm0 : |m| < 1 := by exact_mod_cast hlt
    have hm1 := abs_lt.mp hm0
    have : m = 0 := by omega
    simp [hreal, this]
  · rintro rfl
    simp

/-- The $\mathrm{SU}(n)$-conjugacy class of `PaperLib.Matrix.specialUnitaryAlcoveDiag α hsum`. -/
@[expose]
def specialUnitaryAlcoveConjClass {n : ℕ} (α : Fin n → ℝ) (hsum : ∑ i : Fin n, α i = 0) :
    Set (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  {A | IsConj A (specialUnitaryAlcoveDiag α hsum)}

/-- Definitional characterization of `PaperLib.Matrix.specialUnitaryAlcoveConjClass`. -/
theorem specialUnitaryAlcoveConjClass_def {n : ℕ} (α : Fin n → ℝ)
    (hsum : ∑ i : Fin n, α i = 0) :
    specialUnitaryAlcoveConjClass α hsum = {A | IsConj A (specialUnitaryAlcoveDiag α hsum)} :=
  rfl

@[simp, grind =]
theorem mem_specialUnitaryAlcoveConjClass_iff {n : ℕ} {α : Fin n → ℝ}
    {hsum : ∑ i : Fin n, α i = 0} {A : Matrix.specialUnitaryGroup (Fin n) ℂ} :
    A ∈ specialUnitaryAlcoveConjClass α hsum ↔ IsConj A (specialUnitaryAlcoveDiag α hsum) :=
  Iff.rfl

private theorem isConj_specialUnitaryGroup_of_isConj_unitaryGroup {n : ℕ}
    {A B : Matrix.specialUnitaryGroup (Fin n) ℂ}
    (h : IsConj
      (⟨A.val, Matrix.specialUnitaryGroup_le_unitaryGroup A.property⟩
        : Matrix.unitaryGroup (Fin n) ℂ)
      ⟨B.val, Matrix.specialUnitaryGroup_le_unitaryGroup B.property⟩) :
    IsConj A B := by
  obtain ⟨U, hU⟩ := isConj_iff.mp h
  obtain ⟨c, hc⟩ := Matrix.exists_circle_smul_mem_specialUnitaryGroup U
  let S : Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨(c : ℂ) • (U : Matrix (Fin n) (Fin n) ℂ), hc⟩
  refine isConj_iff.mpr ⟨S, Subtype.ext ?_⟩
  have hcmul : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hUval := congrArg Subtype.val hU
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] at hUval
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.star_eq_inv,
    Matrix.specialUnitaryGroup.coe_star]
  change ((c : ℂ) • (U : Matrix (Fin n) (Fin n) ℂ)) * (A : Matrix (Fin n) (Fin n) ℂ) *
      star ((c : ℂ) • (U : Matrix (Fin n) (Fin n) ℂ)) = (B : Matrix (Fin n) (Fin n) ℂ)
  simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcmul, one_smul]
  exact hUval

private theorem isConj_unitaryTorusHom_perm {n : ℕ} (z : Fin n → Circle) (σ : Equiv.Perm (Fin n)) :
    IsConj (TauCeti.unitaryTorusHom (Fin n) z)
      (TauCeti.unitaryTorusHom (Fin n) fun i ↦ z (σ i)) := by
  let g : Subgroup.normalizer
      (TauCeti.unitaryTorus (Fin n) : Set (Matrix.unitaryGroup (Fin n) ℂ)) :=
    ⟨Matrix.permutationUnitary σ⁻¹, TauCeti.permutationUnitary_mem_normalizer σ⁻¹⟩
  refine isConj_iff.mpr ⟨g.val, ?_⟩
  have hconj := TauCeti.unitaryTorusNormalizer_mul_unitaryTorusHom_mul_inv g z
  rw [TauCeti.unitaryTorusNormalizerPerm_permutationUnitary] at hconj
  exact hconj.trans rfl

private theorem circle_exp_two_pi_fract (θ : ℝ) :
    Circle.exp (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) = Circle.exp θ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hrew : θ = 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) +
      (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    rw [Int.fract]
    field_simp [hpi]
    ring
  conv_rhs => rw [hrew]
  rw [Circle.exp_add, (Circle.exp_eq_one.mpr ⟨⌊θ / (2 * Real.pi)⌋, rfl⟩), mul_one]

private def alcoveShiftVec {n : ℕ} (y : Fin (n + 1) → ℝ) (k : ℕ) (hk : k ≤ n)
    (i : Fin (n + 1)) : ℝ :=
  if i.val + k < n + 1 then y (Equiv.addRight ⟨k, Nat.lt_succ_of_le hk⟩ i)
  else y (Equiv.addRight ⟨k, Nat.lt_succ_of_le hk⟩ i) - 1

private theorem addRight_val_eq_ite {n k : ℕ} (hk : k ≤ n) (i : Fin (n + 1)) :
    (Equiv.addRight (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) i).val =
      if i.val + k < n + 1 then i.val + k else i.val + k - (n + 1) := by
  change (i.val + k) % (n + 1) = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : i.val + k - (n + 1) < n + 1 := by omega
    conv_lhs => rw [show i.val + k = (i.val + k - (n + 1)) + (n + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem antitone_alcoveShiftVec {n : ℕ} {y : Fin (n + 1) → ℝ} (hy_anti : Antitone y)
    (hy_nonneg : ∀ i, 0 ≤ y i) (hy_lt_one : ∀ i, y i < 1) {k : ℕ} (hk : k ≤ n) :
    Antitone (alcoveShiftVec y k hk) := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight ⟨k, Nat.lt_succ_of_le hk⟩
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  by_cases hi : i.val + k < n + 1 <;> by_cases hj : j.val + k < n + 1 <;>
    simp only [alcoveShiftVec, hi, hj, ↓reduceIte]
  · refine hy_anti ?_
    rw [Fin.le_def, addRight_val_eq_ite hk i, addRight_val_eq_ite hk j]
    simp only [hi, hj, ↓reduceIte]
    omega
  · linarith [hy_nonneg (τ i), hy_lt_one (τ j)]
  · omega
  · have hle : y (τ j) ≤ y (τ i) := by
      refine hy_anti ?_
      rw [Fin.le_def, addRight_val_eq_ite hk i, addRight_val_eq_ite hk j]
      simp only [hi, hj, ↓reduceIte]
      omega
    linarith

private theorem alcoveShiftVec_zero_sub_one_le_last {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy_anti : Antitone y) (hy_nonneg : ∀ i, 0 ≤ y i) (hy_lt_one : ∀ i, y i < 1)
    {k : ℕ} (hk : k ≤ n) :
    alcoveShiftVec y k hk 0 - 1 ≤ alcoveShiftVec y k hk (Fin.last n) := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight ⟨k, Nat.lt_succ_of_le hk⟩
  have h0 : (0 : Fin (n + 1)).val + k < n + 1 := by change 0 + k < n + 1; omega
  have hα0 : alcoveShiftVec y k hk 0 = y ⟨k, Nat.lt_succ_of_le hk⟩ := by
    simp only [alcoveShiftVec, h0, ↓reduceIte]
    congr 1
    ext
    rw [addRight_val_eq_ite hk 0]
    simp only [Fin.val_zero, zero_add]
    split_ifs <;> omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hn : (Fin.last n).val + k < n + 1 := by change n + k < n + 1; omega
    have hαn : alcoveShiftVec y k hk (Fin.last n) = y (τ (Fin.last n)) := by
      simp only [alcoveShiftVec, τ, hn, ↓reduceIte]
    rw [hα0, hαn]
    linarith [hy_lt_one ⟨k, Nat.lt_succ_of_le hk⟩, hy_nonneg (τ (Fin.last n))]
  · have hn : ¬((Fin.last n).val + k < n + 1) := by change ¬(n + k < n + 1); omega
    have hαn : alcoveShiftVec y k hk (Fin.last n) = y ⟨k - 1, by omega⟩ - 1 := by
      simp only [alcoveShiftVec, hn, ↓reduceIte]
      congr 2
      ext
      rw [addRight_val_eq_ite hk (Fin.last n)]
      simp only [hn, ↓reduceIte]
      rw [Fin.val_last]
      omega
    rw [hα0, hαn]
    have hle : y ⟨k, Nat.lt_succ_of_le hk⟩ ≤ y ⟨k - 1, by omega⟩ :=
      hy_anti (Fin.mk_le_mk.mpr (by omega))
    linarith

private theorem sum_alcoveShiftVec {n : ℕ} {y : Fin (n + 1) → ℝ} {k : ℕ} (hk : k ≤ n)
    (hsum_y : ∑ i : Fin (n + 1), y i = (k : ℝ)) :
    ∑ i : Fin (n + 1), alcoveShiftVec y k hk i = 0 := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight ⟨k, Nat.lt_succ_of_le hk⟩
  have hrew : ∀ i : Fin (n + 1),
      alcoveShiftVec y k hk i = y (τ i) - (if n + 1 ≤ i.val + k then (1 : ℝ) else 0) := fun i ↦ by
    by_cases h : i.val + k < n + 1
    · have h' : ¬(n + 1 ≤ i.val + k) := by omega
      simp only [alcoveShiftVec, τ, h, h', ↓reduceIte, sub_zero]
    · have h' : n + 1 ≤ i.val + k := by omega
      simp only [alcoveShiftVec, τ, h, h', ↓reduceIte]
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp τ, hsum_y]
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ n + 1 ≤ i.val + k
  have hS_sum :
      (∑ i : Fin (n + 1), if n + 1 ≤ i.val + k then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS_card : S.card = k := by
    symm
    rw [← Finset.card_fin k]
    refine Finset.card_bij (fun (j : Fin k) _ ↦ (⟨n + 1 - k + j.val, by omega⟩ : Fin (n + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun j₁ _ j₂ _ h ↦ by
        have hv := congrArg Fin.val h
        ext
        dsimp at hv
        omega)
      (fun i hi ↦ ?_)
    have hi' : n + 1 ≤ i.val + k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val - (n + 1 - k), by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp
    omega
  rw [hS_sum, hS_card, sub_self]

/-- **Alcove Conjugacy Existence**: every matrix $A \in \mathrm{SU}(n)$ is conjugate in
$\mathrm{SU}(n)$ to `PaperLib.Matrix.specialUnitaryAlcoveDiag α hα.2.2` for some
$\alpha \in \Delta(n)$. -/
theorem exists_mem_specialUnitaryAlcove_isConj {n : ℕ}
    (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃ α : Fin n → ℝ, ∃ hα : α ∈ specialUnitaryAlcove n,
      IsConj A (specialUnitaryAlcoveDiag α hα.2.2) := by
  rcases n with _ | n
  · refine ⟨0, zero_mem_specialUnitaryAlcove 0, ?_⟩
    rw [Subsingleton.elim A (specialUnitaryAlcoveDiag 0 (zero_mem_specialUnitaryAlcove 0).2.2)]
  · let AU : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      ⟨A.val, Matrix.specialUnitaryGroup_le_unitaryGroup A.property⟩
    obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom AU
    have hdet_z : ∏ i : Fin (n + 1), (z i : ℂ) = 1 := by
      obtain ⟨U, hU⟩ := isConj_iff.mp hz
      have hdet := congrArg Matrix.UnitaryGroup.detCircle hU
      rw [map_mul, map_mul, map_inv, mul_comm (Matrix.UnitaryGroup.detCircle U), mul_assoc,
        mul_inv_cancel, mul_one] at hdet
      have hdet_coe := congrArg (fun w : Circle ↦ (w : ℂ)) hdet.symm
      rw [Matrix.UnitaryGroup.coe_detCircle, Matrix.UnitaryGroup.coe_detCircle,
        TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal] at hdet_coe
      exact hdet_coe.trans (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
    choose θ hθ using fun i : Fin (n + 1) ↦ Circle.exp_surjective (z i)
    let x : Fin (n + 1) → ℝ := fun i ↦ Int.fract (θ i / (2 * Real.pi))
    have hx_exp (i : Fin (n + 1)) : Circle.exp (2 * Real.pi * x i) = z i :=
      (circle_exp_two_pi_fract (θ i)).trans (hθ i)
    let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sortDesc x
    let y : Fin (n + 1) → ℝ := x ∘ σ
    have hy_anti : Antitone y := Tuple.antitone_sortDesc x
    have hy_nonneg (i : Fin (n + 1)) : 0 ≤ y i := Int.fract_nonneg _
    have hy_lt_one (i : Fin (n + 1)) : y i < 1 := Int.fract_lt_one _
    have hy_exp_sum : Circle.exp (2 * Real.pi * ∑ i : Fin (n + 1), y i) = 1 := by
      apply Circle.ext
      rw [Circle.coe_one, Circle.coe_exp]
      have hsum_cast : ((2 * Real.pi * ∑ i : Fin (n + 1), y i : ℝ) : ℂ) * Complex.I =
          ∑ i : Fin (n + 1), ((2 * Real.pi * y i : ℝ) : ℂ) * Complex.I := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum_cast, Complex.exp_sum]
      have hprod_eq : (∏ i : Fin (n + 1), Complex.exp (((2 * Real.pi * y i : ℝ) : ℂ) * Complex.I)) =
          ∏ i : Fin (n + 1), (z (σ i) : ℂ) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hi := congrArg (fun w : Circle ↦ (w : ℂ)) (hx_exp (σ i))
          rwa [Circle.coe_exp] at hi
      rw [hprod_eq, Equiv.prod_comp σ fun j : Fin (n + 1) ↦ (z j : ℂ), hdet_z]
    obtain ⟨k_int, hk_int⟩ := Circle.exp_eq_one.mp hy_exp_sum
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsum_y_int : ∑ i : Fin (n + 1), y i = (k_int : ℝ) :=
      mul_right_cancel₀ hpi (by linarith)
    have hk_nonneg : 0 ≤ k_int := by
      have : (0 : ℝ) ≤ (k_int : ℝ) := hsum_y_int ▸ Finset.sum_nonneg fun i _ ↦ hy_nonneg i
      exact_mod_cast this
    have hk_lt : k_int < (n + 1 : ℤ) := by
      have : (k_int : ℝ) < (n + 1 : ℝ) := by
        rw [← hsum_y_int]
        calc
          ∑ i : Fin (n + 1), y i < ∑ _ : Fin (n + 1), (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hy_lt_one i
          _ = (n + 1 : ℝ) := by simp
      exact_mod_cast this
    let k : ℕ := k_int.toNat
    have hk_le : k ≤ n := by omega
    have hsum_y : ∑ i : Fin (n + 1), y i = (k : ℝ) := by
      rw [hsum_y_int]
      exact_mod_cast (Int.toNat_of_nonneg hk_nonneg).symm
    let α : Fin (n + 1) → ℝ := alcoveShiftVec y k hk_le
    have hα_mem : α ∈ specialUnitaryAlcove (n + 1) :=
      mem_specialUnitaryAlcove_succ_iff.mpr
        ⟨antitone_alcoveShiftVec hy_anti hy_nonneg hy_lt_one hk_le,
          alcoveShiftVec_zero_sub_one_le_last hy_anti hy_nonneg hy_lt_one hk_le,
          sum_alcoveShiftVec hk_le hsum_y⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight ⟨k, Nat.lt_succ_of_le hk_le⟩
    refine ⟨α, hα_mem, isConj_specialUnitaryGroup_of_isConj_unitaryGroup ?_⟩
    have hdiag_eq :
        (⟨(specialUnitaryAlcoveDiag α hα_mem.2.2).val,
            Matrix.specialUnitaryGroup_le_unitaryGroup
              (specialUnitaryAlcoveDiag α hα_mem.2.2).property⟩ :
          Matrix.unitaryGroup (Fin (n + 1)) ℂ) =
        TauCeti.unitaryTorusHom (Fin (n + 1)) (fun i ↦ z ((σ * τ) i)) := by
      ext i j
      simp only [coe_specialUnitaryAlcoveDiag, TauCeti.coe_unitaryTorusHom]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Equiv.Perm.coe_mul, Function.comp_apply]
        have hexp_eq : Circle.exp (2 * Real.pi * α i) = z (σ (τ i)) := by
          dsimp only [α, alcoveShiftVec]
          split_ifs with hi
          · exact hx_exp (σ (τ i))
          · have : 2 * Real.pi * (y (τ i) - 1) = 2 * Real.pi * y (τ i) + (-1 : ℤ) * (2 * Real.pi) :=
              by push_cast; ring
            rw [this, Circle.exp_add, Circle.exp_eq_one.mpr ⟨-1, rfl⟩, mul_one]
            exact hx_exp (σ (τ i))
        have hcoe := congrArg (fun w : Circle ↦ (w : ℂ)) hexp_eq
        rw [Circle.coe_exp] at hcoe
        rw [← hcoe]
        congr 1
        push_cast
        ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag_eq]
    exact hz.trans (isConj_unitaryTorusHom_perm z (σ * τ))

private theorem exists_perm_of_multiset_map_eq {ι β : Type*} [Fintype ι] {f g : ι → β}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm ι, ∀ i, f i = g (σ i) := by
  classical
  have hcard (b : β) : Fintype.card {x : ι // f x = b} = Fintype.card {x : ι // g x = b} := by
    have hb := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at hb
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm (a := b)] using hb
  refine ⟨Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hcard b), fun i ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

private theorem eq_of_antitone_of_card_ge_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hcard : ∀ c : ℝ,
      (Finset.univ.filter fun i : Fin m ↦ c ≤ f i).card =
        (Finset.univ.filter fun i : Fin m ↦ c ≤ g i).card) :
    f = g := by
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub₁ : Finset.Iic i ⊆ Finset.univ.filter fun x : Fin m ↦ g i ≤ g x := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hg (Finset.mem_Iic.mp hx)⟩
    have hsub₂ : (Finset.univ.filter fun x : Fin m ↦ g i ≤ f x) ⊆ Finset.Iio i := fun x hx ↦ by
      rw [Finset.mem_Iio]
      by_contra hle
      have hfx : f x ≤ f i := hf (not_lt.mp hle)
      linarith [(Finset.mem_filter.mp hx).2]
    have hc₁ := Finset.card_le_card hsub₁
    have hc₂ := Finset.card_le_card hsub₂
    rw [Fin.card_Iic] at hc₁
    rw [Fin.card_Iio, hcard (g i)] at hc₂
    omega
  · have hsub₁ : Finset.Iic i ⊆ Finset.univ.filter fun x : Fin m ↦ f i ≤ f x := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf (Finset.mem_Iic.mp hx)⟩
    have hsub₂ : (Finset.univ.filter fun x : Fin m ↦ f i ≤ g x) ⊆ Finset.Iio i := fun x hx ↦ by
      rw [Finset.mem_Iio]
      by_contra hle
      have hgx : g x ≤ g i := hg (not_lt.mp hle)
      linarith [(Finset.mem_filter.mp hx).2]
    have hc₁ := Finset.card_le_card hsub₁
    have hc₂ := Finset.card_le_card hsub₂
    rw [Fin.card_Iic] at hc₁
    rw [Fin.card_Iio, ← hcard (f i)] at hc₂
    omega

private theorem exists_perm_and_int_sub_of_isConj_specialUnitaryAlcoveDiag {n : ℕ}
    {α β : Fin n → ℝ} (hsumα : ∑ i : Fin n, α i = 0) (hsumβ : ∑ i : Fin n, β i = 0)
    (hconj : IsConj (specialUnitaryAlcoveDiag α hsumα) (specialUnitaryAlcoveDiag β hsumβ)) :
    ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∀ i : Fin n, α i - β (σ i) = (m i : ℝ) := by
  let dα : Fin n → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ))
  let dβ : Fin n → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (β i : ℂ))
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hchar : (Matrix.diagonal dα).charpoly = (Matrix.diagonal dβ).charpoly := by
    have hval := congrArg Subtype.val hu
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.star_eq_inv,
      Matrix.specialUnitaryGroup.coe_star, coe_specialUnitaryAlcoveDiag,
      coe_specialUnitaryAlcoveDiag] at hval
    have hustar : star (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup u.property)
    calc
      (Matrix.diagonal dα).charpoly
        = (Matrix.diagonal dα * (star (u : Matrix (Fin n) (Fin n) ℂ) *
            (u : Matrix (Fin n) (Fin n) ℂ))).charpoly := by rw [hustar, Matrix.mul_one]
      _ = ((Matrix.diagonal dα * star (u : Matrix (Fin n) (Fin n) ℂ)) *
            (u : Matrix (Fin n) (Fin n) ℂ)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((u : Matrix (Fin n) (Fin n) ℂ) *
            (Matrix.diagonal dα * star (u : Matrix (Fin n) (Fin n) ℂ))).charpoly := by
            rw [Matrix.charpoly_mul_comm]
      _ = (Matrix.diagonal dβ).charpoly := by
            rw [← Matrix.mul_assoc]
            exact congrArg Matrix.charpoly hval
  have hroots : Multiset.map dα Finset.univ.val = Multiset.map dβ Finset.univ.val := by
    have hr := congrArg Polynomial.roots hchar
    rwa [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Polynomial.roots_prod_X_sub_C_map,
      Polynomial.roots_prod_X_sub_C_map] at hr
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq hroots
  have hex_int (i : Fin n) : ∃ m : ℤ, α i - β (σ i) = (m : ℝ) := by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (β (σ i) : ℂ)) := hσ i
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiff : (α i : ℂ) - (β (σ i) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ hne (by linear_combination hm)
    refine ⟨m, Complex.ofReal_injective ?_⟩
    push_cast
    exact hdiff
  choose m hm using hex_int
  exact ⟨σ, m, hm⟩

private theorem card_filter_ge_eq_of_int_tripartition {k : ℕ} {f g : Fin k → ℝ} {m : Fin k → ℤ}
    (hm_bound : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1)
    (hPN_card : (Finset.univ.filter fun i ↦ m i = 1).card =
      (Finset.univ.filter fun i ↦ m i = -1).card)
    {a b : ℝ}
    (hP : ∀ i, m i = 1 → f i = a ∧ g i = b)
    (hN : ∀ i, m i = -1 → f i = b ∧ g i = a)
    (hZ : ∀ i, m i = 0 → f i = g i) (c : ℝ) :
    (Finset.univ.filter fun i : Fin k ↦ c ≤ f i).card =
      (Finset.univ.filter fun i : Fin k ↦ c ≤ g i).card := by
  let P : Finset (Fin k) := Finset.univ.filter fun i ↦ m i = 1
  let N : Finset (Fin k) := Finset.univ.filter fun i ↦ m i = -1
  let Z : Finset (Fin k) := Finset.univ.filter fun i ↦ m i = 0
  have hPN : P.card = N.card := hPN_card
  have hdisjPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisjPNZ : Disjoint (P ∪ N) Z := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have huniv : (Finset.univ : Finset (Fin k)) = (P ∪ N) ∪ Z := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, P, N, Z]
    rcases hm_bound i with hi | hi | hi <;> omega
  have hsplit (w : Fin k → ℝ) :
      (Finset.univ.filter fun i ↦ c ≤ w i).card =
        (P.filter fun i ↦ c ≤ w i).card + (N.filter fun i ↦ c ≤ w i).card +
          (Z.filter fun i ↦ c ≤ w i).card := by
    rw [huniv, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisjPNZ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisjPN.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hconst {S : Finset (Fin k)} {w : Fin k → ℝ} {v : ℝ} (hw : ∀ i ∈ S, w i = v) :
      (S.filter fun i ↦ c ≤ w i).card = if c ≤ v then S.card else 0 := by
    have heq : (S.filter fun i ↦ c ≤ w i) = S.filter fun _ ↦ c ≤ v :=
      Finset.filter_congr fun i hi ↦ by rw [hw i hi]
    rw [heq, Finset.filter_const]
    split_ifs <;> simp
  have hZ_eq : (Z.filter fun i ↦ c ≤ f i) = (Z.filter fun i ↦ c ≤ g i) :=
    Finset.filter_congr fun i hi ↦ by rw [hZ i (Finset.mem_filter.mp hi).2]
  rw [hsplit f, hsplit g, hZ_eq,
    hconst (S := P) (fun i hi ↦ (hP i (Finset.mem_filter.mp hi).2).1),
    hconst (S := N) (fun i hi ↦ (hN i (Finset.mem_filter.mp hi).2).1),
    hconst (S := P) (fun i hi ↦ (hP i (Finset.mem_filter.mp hi).2).2),
    hconst (S := N) (fun i hi ↦ (hN i (Finset.mem_filter.mp hi).2).2), hPN]
  omega

/-- **Alcove Conjugacy Uniqueness**: if $\alpha, \beta \in \Delta(n)$ have conjugate diagonal
matrices in $\mathrm{SU}(n)$, then $\alpha = \beta$. -/
theorem eq_of_mem_specialUnitaryAlcove_of_isConj {n : ℕ} {α β : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) (hβ : β ∈ specialUnitaryAlcove n)
    (hconj : IsConj (specialUnitaryAlcoveDiag α hα.2.2) (specialUnitaryAlcoveDiag β hβ.2.2)) :
    α = β := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · obtain ⟨σ, m, hm⟩ :=
      exists_perm_and_int_sub_of_isConj_specialUnitaryAlcoveDiag hα.2.2 hβ.2.2 hconj
    have hmsum : ∑ i : Fin (n + 1), m i = 0 := by
      have hcast : ((∑ i : Fin (n + 1), m i : ℤ) : ℝ) = 0 := by
        rw [Int.cast_sum]
        simp_rw [← hm]
        rw [Finset.sum_sub_distrib, Equiv.sum_comp σ, hα.2.2, hβ.2.2, sub_zero]
      exact_mod_cast hcast
    have hm_bound (i : Fin (n + 1)) : m i = -1 ∨ m i = 0 ∨ m i = 1 := by
      have h1 := abs_lt.mp (abs_apply_lt_one_of_mem_specialUnitaryAlcove hα i)
      have h2 := abs_lt.mp (abs_apply_lt_one_of_mem_specialUnitaryAlcove hβ (σ i))
      have hlt : (-2 : ℝ) < (m i : ℝ) ∧ (m i : ℝ) < 2 := by
        rw [← hm i]
        constructor <;> linarith
      have hl : (-2 : ℤ) < m i := by exact_mod_cast hlt.1
      have hu' : m i < 2 := by exact_mod_cast hlt.2
      omega
    let P : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ m i = 1
    let N : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ m i = -1
    have hPN_card : P.card = N.card := by
      have hsum_split : (∑ i : Fin (n + 1), m i) = (P.card : ℤ) - (N.card : ℤ) := by
        have hterm (i : Fin (n + 1)) :
            m i = (if m i = 1 then (1 : ℤ) else 0) - (if m i = -1 then 1 else 0) := by
          rcases hm_bound i with hi | hi | hi <;> simp [hi]
        conv_lhs => arg 2; ext i; rw [hterm i]
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp [P, N]
      omega
    have hpair (i j : Fin (n + 1)) (hi : m i = 1) (hj : m j = -1) :
        α i = α 0 ∧ α j = α 0 - 1 ∧ β (σ j) = α 0 ∧ β (σ i) = α 0 - 1 := by
      have hmi : α i - β (σ i) = 1 := by simpa [hi] using hm i
      have hmj : α j - β (σ j) = -1 := by simpa [hj] using hm j
      have hαi : α i ≤ α 0 := hα.1 (Fin.zero_le i)
      have hαj : α (Fin.last n) ≤ α j := hα.1 (Fin.le_last j)
      have hα0n : α 0 - α (Fin.last n) ≤ 1 := hα.2.1 0 (Fin.last n)
      have hβj : β (σ j) ≤ β 0 := hβ.1 (Fin.zero_le (σ j))
      have hβi : β (Fin.last n) ≤ β (σ i) := hβ.1 (Fin.le_last (σ i))
      have hβ0n : β 0 - β (Fin.last n) ≤ 1 := hβ.2.1 0 (Fin.last n)
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine eq_of_antitone_of_card_ge_eq hα.1 hβ.1 fun c ↦ ?_
    have hβ_perm : (Finset.univ.filter fun i : Fin (n + 1) ↦ c ≤ β (σ i)).card =
        (Finset.univ.filter fun j : Fin (n + 1) ↦ c ≤ β j).card :=
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.apply_symm_apply j⟩)
    rw [← hβ_perm]
    exact card_filter_ge_eq_of_int_tripartition (g := fun i ↦ β (σ i)) hm_bound hPN_card
      (fun i hi ↦ by
        have hN_ne : N.Nonempty :=
          Finset.card_pos.mp (hPN_card ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi⟩⟩)
        obtain ⟨j, hj⟩ := hN_ne
        have h := hpair i j hi (Finset.mem_filter.mp hj).2
        exact ⟨h.1, h.2.2.2⟩)
      (fun j hj ↦ by
        have hP_ne : P.Nonempty :=
          Finset.card_pos.mp (hPN_card.symm ▸ Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hj⟩⟩)
        obtain ⟨i, hi⟩ := hP_ne
        have h := hpair i j (Finset.mem_filter.mp hi).2 hj
        exact ⟨h.2.1, h.2.2.1⟩)
      (fun i hi ↦ sub_eq_zero.mp (by simpa [hi] using hm i)) c

/-- **Bijective Alcove Conjugacy Classification**: every matrix $A \in \mathrm{SU}(n)$ is conjugate
in $\mathrm{SU}(n)$ to `PaperLib.Matrix.specialUnitaryAlcoveDiag α hα.2.2` for a unique
$\alpha \in \Delta(n)$. -/
theorem existsUnique_mem_specialUnitaryAlcove_isConj {n : ℕ}
    (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃! α : Fin n → ℝ, ∃ hα : α ∈ specialUnitaryAlcove n,
      IsConj A (specialUnitaryAlcoveDiag α hα.2.2) := by
  obtain ⟨α, hα, hconj⟩ := exists_mem_specialUnitaryAlcove_isConj A
  refine ⟨α, ⟨hα, hconj⟩, fun β ⟨hβ, hconj'⟩ ↦ ?_⟩
  exact eq_of_mem_specialUnitaryAlcove_of_isConj hβ hα (hconj'.symm.trans hconj)

/-- **Alcove Conjugacy-Class Bijection**: canonical bijection $\Delta(n) \simeq
\mathrm{ConjClasses}(\mathrm{SU}(n))$ sending each $\alpha \in \Delta(n)$ to the conjugacy class of
`PaperLib.Matrix.specialUnitaryAlcoveDiag α.1 α.2.2.2`. -/
noncomputable def specialUnitaryAlcoveEquivConjClasses (n : ℕ) :
    specialUnitaryAlcove n ≃ ConjClasses (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  Equiv.ofBijective (fun α ↦ ConjClasses.mk (specialUnitaryAlcoveDiag α.val α.property.2.2))
    ⟨fun α β h ↦ Subtype.ext <|
        eq_of_mem_specialUnitaryAlcove_of_isConj α.property β.property
          (ConjClasses.mk_eq_mk_iff_isConj.mp h),
      fun c ↦ by
        obtain ⟨A, rfl⟩ := ConjClasses.mk_surjective c
        obtain ⟨α, hα, hconj⟩ := exists_mem_specialUnitaryAlcove_isConj A
        exact ⟨⟨α, hα⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm⟩⟩

@[simp, grind =]
theorem specialUnitaryAlcoveEquivConjClasses_apply {n : ℕ} (α : specialUnitaryAlcove n) :
    specialUnitaryAlcoveEquivConjClasses n α =
      ConjClasses.mk (specialUnitaryAlcoveDiag α.val α.property.2.2) :=
  (rfl)

/-- The inverse of `PaperLib.Matrix.specialUnitaryAlcoveEquivConjClasses` maps the conjugacy class
of $A \in \mathrm{SU}(n)$ to $\alpha \in \Delta(n)$ if and only if $A$ is conjugate in
$\mathrm{SU}(n)$ to `PaperLib.Matrix.specialUnitaryAlcoveDiag α.1 α.2.2.2`. -/
theorem specialUnitaryAlcoveEquivConjClasses_symm_mk_eq_iff {n : ℕ}
    {A : Matrix.specialUnitaryGroup (Fin n) ℂ} {α : specialUnitaryAlcove n} :
    (specialUnitaryAlcoveEquivConjClasses n).symm (ConjClasses.mk A) = α ↔
      IsConj A (specialUnitaryAlcoveDiag α.val α.property.2.2) := by
  rw [Equiv.symm_apply_eq, specialUnitaryAlcoveEquivConjClasses_apply,
    ConjClasses.mk_eq_mk_iff_isConj]

/-! ### Rank-2 Specialization and Base Cases ($s = 1$, $s = 2$) -/

/-- The rank-2 alcove vector $(\theta / (2\pi), -\theta / (2\pi)) \in \mathbb{R}^2$ associated to
an angle $\theta \in \mathbb{R}$. -/
@[expose]
noncomputable def su2AlcoveVec (θ : ℝ) : Fin 2 → ℝ :=
  ![θ / (2 * Real.pi), -(θ / (2 * Real.pi))]

/-- Definitional characterization of `PaperLib.Matrix.su2AlcoveVec`. -/
theorem su2AlcoveVec_def (θ : ℝ) :
    su2AlcoveVec θ = ![θ / (2 * Real.pi), -(θ / (2 * Real.pi))] :=
  rfl

@[simp, grind =]
theorem su2AlcoveVec_apply_zero (θ : ℝ) : su2AlcoveVec θ 0 = θ / (2 * Real.pi) :=
  rfl

@[simp, grind =]
theorem su2AlcoveVec_apply_one (θ : ℝ) : su2AlcoveVec θ 1 = -(θ / (2 * Real.pi)) :=
  rfl

/-- The coordinates of `PaperLib.Matrix.su2AlcoveVec θ` sum to $0$. -/
theorem sum_su2AlcoveVec (θ : ℝ) : ∑ i : Fin 2, su2AlcoveVec θ i = 0 := by
  simp [Fin.sum_univ_two]

/-- The vector `PaperLib.Matrix.su2AlcoveVec θ` belongs to $\Delta(2)$ if and only if
$\theta \in [0, \pi]$. -/
theorem su2AlcoveVec_mem_specialUnitaryAlcove_iff {θ : ℝ} :
    su2AlcoveVec θ ∈ specialUnitaryAlcove 2 ↔ θ ∈ Set.Icc 0 Real.pi := by
  rw [mem_specialUnitaryAlcove_succ_iff]
  have hlast_eq : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [hlast_eq]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun ⟨hant, hlast, _⟩ ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · have hle01 : su2AlcoveVec θ 1 ≤ su2AlcoveVec θ 0 := hant (by decide)
    simp only [su2AlcoveVec_apply_zero, su2AlcoveVec_apply_one] at hle01 hlast
    have hnonneg : 0 ≤ θ / (2 * Real.pi) := by linarith
    have hhalf : θ / (2 * Real.pi) ≤ 1 / 2 := by linarith
    have hθ0 : 0 ≤ θ := by
      have := mul_nonneg hnonneg hpi.le
      rwa [div_mul_cancel₀ _ hpi.ne'] at this
    have hθpi : θ ≤ Real.pi := by
      have := (div_le_iff₀ hpi).mp hhalf
      linarith
    exact ⟨hθ0, hθpi⟩
  · refine ⟨fun i j hij ↦ ?_, ?_, sum_su2AlcoveVec θ⟩
    · fin_cases i <;> fin_cases j
      · exact le_rfl
      · simp only [Fin.zero_eta, Fin.mk_one, su2AlcoveVec_apply_zero, su2AlcoveVec_apply_one]
        have : 0 ≤ θ / (2 * Real.pi) := div_nonneg h0 hpi.le
        linarith
      · exact absurd hij (by decide)
      · exact le_rfl
    · simp only [su2AlcoveVec_apply_zero, su2AlcoveVec_apply_one]
      have : θ / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hpi]
        linarith
      linarith

/-- Under `PaperLib.Matrix.specialUnitaryAlcoveDiag`, `PaperLib.Matrix.su2AlcoveVec θ` equals the
$\mathrm{SU}(2)$ maximal torus element `TauCeti.SU2.torusExp θ`. -/
theorem specialUnitaryAlcoveDiag_su2AlcoveVec (θ : ℝ) :
    specialUnitaryAlcoveDiag (su2AlcoveVec θ) (sum_su2AlcoveVec θ) =
      TauCeti.SU2.torusExp θ := by
  apply Subtype.ext
  rw [coe_specialUnitaryAlcoveDiag, TauCeti.SU2.coe_torusExp]
  congr 1
  ext i
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  fin_cases i
  · simp only [Fin.zero_eta, su2AlcoveVec_apply_zero, Matrix.cons_val_zero]
    congr 1
    push_cast
    field_simp [hpi]
  · simp only [Fin.mk_one, su2AlcoveVec_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    push_cast
    field_simp [hpi]

/-- Scaling the zeroth coordinate of `PaperLib.Matrix.su2AlcoveVec θ` by $2\pi$ recovers
$\theta$. -/
theorem two_mul_pi_mul_su2AlcoveVec_zero (θ : ℝ) :
    2 * Real.pi * su2AlcoveVec θ 0 = θ := by
  rw [su2AlcoveVec_apply_zero]
  exact mul_div_cancel₀ θ (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Every trace-zero $2$-tuple $\alpha : \mathrm{Fin}\ 2 \to \mathbb{R}$ equals
`PaperLib.Matrix.su2AlcoveVec (2 * Real.pi * α 0)`. -/
theorem su2AlcoveVec_two_mul_pi_mul_apply_zero {α : Fin 2 → ℝ}
    (hsum : ∑ i : Fin 2, α i = 0) :
    su2AlcoveVec (2 * Real.pi * α 0) = α := by
  have h01 : α 0 + α 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, su2AlcoveVec_apply_zero]
    exact mul_div_cancel_left₀ (α 0) hpi
  · simp only [Fin.mk_one, su2AlcoveVec_apply_one, mul_div_cancel_left₀ (α 0) hpi]
    linarith

/-- For every $\alpha \in \Delta(2)$, the rescaled first coordinate $2\pi \alpha_0$ lies in
$[0, \pi]$. -/
theorem two_mul_pi_mul_apply_zero_mem_Icc_of_mem_specialUnitaryAlcove_two {α : Fin 2 → ℝ}
    (hα : α ∈ specialUnitaryAlcove 2) :
    2 * Real.pi * α 0 ∈ Set.Icc (0 : ℝ) Real.pi := by
  rw [← su2AlcoveVec_mem_specialUnitaryAlcove_iff,
    su2AlcoveVec_two_mul_pi_mul_apply_zero hα.2.2]
  exact hα

/-- The linear embedding `PaperLib.Matrix.su2AlcoveVec : ℝ → (Fin 2 → ℝ)` is continuous. -/
theorem continuous_su2AlcoveVec : Continuous su2AlcoveVec := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, su2AlcoveVec_apply_zero]
    exact continuous_id.div_const (2 * Real.pi)
  · simp only [Fin.mk_one, su2AlcoveVec_apply_one]
    exact (continuous_id.div_const (2 * Real.pi)).neg

/-- Explicit topological homeomorphism $\varpi : [0, \pi] \simeq_{\mathrm{top}} \Delta(2)$ sending
$\theta \in [0, \pi]$ to $(\theta / (2\pi), -\theta / (2\pi)) \in \Delta(2)$, with inverse
$\alpha \mapsto 2\pi \alpha_0$. -/
noncomputable def su2AlcoveHomeomorphIcc :
    Set.Icc (0 : ℝ) Real.pi ≃ₜ specialUnitaryAlcove 2 where
  toFun θ := ⟨su2AlcoveVec θ.val, su2AlcoveVec_mem_specialUnitaryAlcove_iff.mpr θ.property⟩
  invFun α :=
    ⟨2 * Real.pi * α.val 0,
      two_mul_pi_mul_apply_zero_mem_Icc_of_mem_specialUnitaryAlcove_two α.property⟩
  left_inv θ := Subtype.ext (two_mul_pi_mul_su2AlcoveVec_zero θ.val)
  right_inv α := Subtype.ext (su2AlcoveVec_two_mul_pi_mul_apply_zero α.property.2.2)
  continuous_toFun := (continuous_su2AlcoveVec.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_const.mul ((continuous_apply (0 : Fin 2)).comp continuous_subtypeVal)).subtype_mk _

@[simp, grind =]
theorem su2AlcoveHomeomorphIcc_apply (θ : Set.Icc (0 : ℝ) Real.pi) :
    (su2AlcoveHomeomorphIcc θ : Fin 2 → ℝ) = su2AlcoveVec θ.val :=
  (rfl)

@[simp, grind =]
theorem su2AlcoveHomeomorphIcc_symm_apply (α : specialUnitaryAlcove 2) :
    (su2AlcoveHomeomorphIcc.symm α : ℝ) = 2 * Real.pi * α.val 0 :=
  (rfl)

/-- The **contragredient (dual) alcove vector** $\alpha^* \in \mathbb{R}^n$ defined by
$\alpha^*_i = -\alpha_{n - 1 - i}$. -/
@[expose]
def dualAlcoveVec {n : ℕ} (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -α (Fin.rev i)

/-- Definitional characterization of `PaperLib.Matrix.dualAlcoveVec`. -/
theorem dualAlcoveVec_def {n : ℕ} (α : Fin n → ℝ) :
    dualAlcoveVec α = fun i ↦ -α (Fin.rev i) :=
  rfl

@[simp, grind =]
theorem dualAlcoveVec_apply {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    dualAlcoveVec α i = -α (Fin.rev i) :=
  rfl

/-- Taking the dual alcove vector twice returns the original vector. -/
@[simp]
theorem dualAlcoveVec_dualAlcoveVec {n : ℕ} (α : Fin n → ℝ) :
    dualAlcoveVec (dualAlcoveVec α) = α := by
  ext i
  simp

/-- Every rank-2 vector `PaperLib.Matrix.su2AlcoveVec θ` is fixed by
`PaperLib.Matrix.dualAlcoveVec`. -/
@[simp]
theorem dualAlcoveVec_su2AlcoveVec (θ : ℝ) :
    dualAlcoveVec (su2AlcoveVec θ) = su2AlcoveVec θ := by
  ext i
  fin_cases i <;> simp

/-- The sum of the coordinates of `PaperLib.Matrix.dualAlcoveVec α` negates the sum of `α`. -/
theorem sum_dualAlcoveVec {n : ℕ} (α : Fin n → ℝ) :
    ∑ i : Fin n, dualAlcoveVec α i = -∑ i : Fin n, α i := by
  simp only [dualAlcoveVec_apply, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm α

/-- If $\sum_i \alpha_i = 0$, then $\sum_i (\mathrm{dualAlcoveVec}\ \alpha)_i = 0$. -/
theorem sum_dualAlcoveVec_eq_zero {n : ℕ} {α : Fin n → ℝ} (hsum : ∑ i : Fin n, α i = 0) :
    ∑ i : Fin n, dualAlcoveVec α i = 0 := by
  rw [sum_dualAlcoveVec, hsum, neg_zero]

/-- The contragredient map `PaperLib.Matrix.dualAlcoveVec` preserves the Weyl alcove
$\Delta(n)$. -/
theorem dualAlcoveVec_mem_specialUnitaryAlcove {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ specialUnitaryAlcove n) :
    dualAlcoveVec α ∈ specialUnitaryAlcove n := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_, sum_dualAlcoveVec_eq_zero hα.2.2⟩
  · simp only [dualAlcoveVec_apply, neg_le_neg_iff]
    exact hα.1 (Fin.rev_anti hij)
  · simp only [dualAlcoveVec_apply, neg_sub_neg]
    exact hα.2.1 (Fin.rev j) (Fin.rev i)

/-- The inverse of `PaperLib.Matrix.specialUnitaryAlcoveDiag α hsum` is conjugate in
$\mathrm{SU}(n)$ to
`PaperLib.Matrix.specialUnitaryAlcoveDiag (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum)`. -/
theorem isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec {n : ℕ} {α : Fin n → ℝ}
    (hsum : ∑ i : Fin n, α i = 0) :
    IsConj (specialUnitaryAlcoveDiag α hsum)⁻¹
      (specialUnitaryAlcoveDiag (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum)) := by
  apply isConj_specialUnitaryGroup_of_isConj_unitaryGroup
  let z : Fin n → Circle := fun i ↦ Circle.exp (-(2 * Real.pi * α i))
  have hinv_eq :
      (⟨((specialUnitaryAlcoveDiag α hsum)⁻¹).val,
          Matrix.specialUnitaryGroup_le_unitaryGroup ((specialUnitaryAlcoveDiag α hsum)⁻¹).property⟩
            :
        Matrix.unitaryGroup (Fin n) ℂ) =
      TauCeti.unitaryTorusHom (Fin n) z := by
    ext i j
    rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, coe_specialUnitaryAlcoveDiag,
      Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, TauCeti.coe_unitaryTorusHom]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.star_apply, Matrix.diagonal_apply_eq, z, Circle.coe_exp]
      have hconj_exp :
          (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (α i : ℂ))) =
            Complex.exp ((-(2 * Real.pi * α i) : ℝ) * Complex.I) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      exact hconj_exp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hdual_eq :
      (⟨(specialUnitaryAlcoveDiag (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum)).val,
          Matrix.specialUnitaryGroup_le_unitaryGroup
            (specialUnitaryAlcoveDiag (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum)).property⟩
              :
        Matrix.unitaryGroup (Fin n) ℂ) =
      TauCeti.unitaryTorusHom (Fin n) (fun i ↦ z (Fin.revPerm i)) := by
    ext i j
    simp only [coe_specialUnitaryAlcoveDiag, dualAlcoveVec_apply, TauCeti.coe_unitaryTorusHom,
      Fin.revPerm_apply, z, Circle.coe_exp]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      congr 1
      push_cast
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hinv_eq, hdual_eq]
  exact isConj_unitaryTorusHom_perm z Fin.revPerm

private theorem inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec {n : ℕ} {α : Fin n → ℝ}
    (hsum : ∑ i : Fin n, α i = 0) {A : Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hA : A ∈ specialUnitaryAlcoveConjClass α hsum) :
    A⁻¹ ∈ specialUnitaryAlcoveConjClass (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum) := by
  rw [mem_specialUnitaryAlcoveConjClass_iff] at hA ⊢
  obtain ⟨u, hu⟩ := isConj_iff.mp hA
  have hinv : IsConj A⁻¹ (specialUnitaryAlcoveDiag α hsum)⁻¹ := by
    refine isConj_iff.mpr ⟨u, ?_⟩
    calc
      u * A⁻¹ * u⁻¹ = (u * A * u⁻¹)⁻¹ := by group
      _ = (specialUnitaryAlcoveDiag α hsum)⁻¹ := by rw [hu]
  exact hinv.trans (isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec hsum)

/-- For every trace-zero tuple $\alpha \in \mathbb{R}^n$ and matrix $A \in \mathrm{SU}(n)$, the
inverse $A^{-1}$ belongs to the $\mathrm{SU}(n)$-conjugacy class of
`PaperLib.Matrix.dualAlcoveVec α` if and only if $A$ belongs to the $\mathrm{SU}(n)$-conjugacy
class of $\alpha$. -/
theorem inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec_iff {n : ℕ} {α : Fin n → ℝ}
    (hsum : ∑ i : Fin n, α i = 0) {A : Matrix.specialUnitaryGroup (Fin n) ℂ} :
    A⁻¹ ∈ specialUnitaryAlcoveConjClass (dualAlcoveVec α) (sum_dualAlcoveVec_eq_zero hsum) ↔
      A ∈ specialUnitaryAlcoveConjClass α hsum := by
  refine ⟨fun h ↦ ?_, inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec hsum⟩
  have h' := inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec (sum_dualAlcoveVec_eq_zero hsum) h
  rw [inv_inv, mem_specialUnitaryAlcoveConjClass_iff] at h'
  rw [mem_specialUnitaryAlcoveConjClass_iff]
  have hdiag :
      specialUnitaryAlcoveDiag (dualAlcoveVec (dualAlcoveVec α))
          (sum_dualAlcoveVec_eq_zero (sum_dualAlcoveVec_eq_zero hsum)) =
        specialUnitaryAlcoveDiag α hsum := by
    congr 1
    exact dualAlcoveVec_dualAlcoveVec α
  rwa [hdiag] at h'

/-- **Multiplicative Eigenvalue Problem ($s = 1$)**: for $\alpha : \mathrm{Fin}\ 1 \to \Delta(n)$,
there exists $A_0 \in \mathrm{SU}(n)$ in the conjugacy class of $\alpha_0$ with ordered product $1$
if and only if $\alpha_0 = 0$. -/
theorem specialUnitary_exists_prod_fin_one_iff {n : ℕ} {α : Fin 1 → Fin n → ℝ}
    (hα : ∀ j : Fin 1, α j ∈ specialUnitaryAlcove n) :
    (∃ A : Fin 1 → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin 1, A j ∈ specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      α 0 = 0 := by
  refine ⟨fun ⟨A, hA, hprod⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hconj : IsConj (1 : Matrix.specialUnitaryGroup (Fin n) ℂ)
        (specialUnitaryAlcoveDiag (α 0) (hα 0).2.2) :=
      hprod ▸ mem_specialUnitaryAlcoveConjClass_iff.mp (hA 0)
    exact (specialUnitaryAlcoveDiag_eq_one_iff_of_mem (hα 0)).mp (isConj_one_right.mp hconj)
  · refine ⟨fun _ ↦ 1, fun j ↦ ?_, by simp⟩
    obtain rfl := Subsingleton.elim j 0
    rw [mem_specialUnitaryAlcoveConjClass_iff]
    have hdiag : specialUnitaryAlcoveDiag (α 0) (hα 0).2.2 = 1 :=
      (specialUnitaryAlcoveDiag_eq_one_iff_of_mem (hα 0)).mpr h0
    exact isConj_one_right.mpr hdiag

/-- **Multiplicative Eigenvalue Problem ($s = 2$)**: for $\alpha : \mathrm{Fin}\ 2 \to \Delta(n)$,
there exist $A_0, A_1 \in \mathrm{SU}(n)$ in the conjugacy classes of $\alpha_0, \alpha_1$ with
ordered product $A_0 A_1 = 1$ if and only if $\alpha_1 = \mathrm{dualAlcoveVec}\ (\alpha_0)$. -/
theorem specialUnitary_exists_prod_fin_two_iff {n : ℕ} {α : Fin 2 → Fin n → ℝ}
    (hα : ∀ j : Fin 2, α j ∈ specialUnitaryAlcove n) :
    (∃ A : Fin 2 → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin 2, A j ∈ specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      α 1 = dualAlcoveVec (α 0) := by
  refine ⟨fun ⟨A, hA, hprod⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one] at hprod
    have hA1 : A 1 = (A 0)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hdual : A 1 ∈ specialUnitaryAlcoveConjClass (dualAlcoveVec (α 0))
        (sum_dualAlcoveVec_eq_zero (hα 0).2.2) := by
      rw [hA1, inv_mem_specialUnitaryAlcoveConjClass_dualAlcoveVec_iff]
      exact hA 0
    exact eq_of_mem_specialUnitaryAlcove_of_isConj (hα 1)
      (dualAlcoveVec_mem_specialUnitaryAlcove (hα 0)) ((hA 1).symm.trans hdual)
  · let D₀ := specialUnitaryAlcoveDiag (α 0) (hα 0).2.2
    refine ⟨![D₀, D₀⁻¹], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · simpa [mem_specialUnitaryAlcoveConjClass_iff, D₀] using IsConj.refl D₀
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_specialUnitaryAlcoveConjClass_iff]
        have hconj := isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec (hα 0).2.2
        have hdiag_eq : specialUnitaryAlcoveDiag (dualAlcoveVec (α 0))
            (sum_dualAlcoveVec_eq_zero (hα 0).2.2) =
            specialUnitaryAlcoveDiag (α 1) (hα 1).2.2 := by
          congr 1
          exact h1.symm
        rwa [hdiag_eq] at hconj
    · simp [List.ofFn_succ, D₀]

end PaperLib.Matrix
