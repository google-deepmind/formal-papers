module

public import PaperLib.GroupTheory.Perm.LehmerCode
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.GroupTheory.Perm.LehmerSpectrum
import PaperLib.GroupTheory.Perm.Bruhat
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Kendall's $\tau$-Metric, Inversion Vectors, and Chadwick–Reed Binary Isometry

This module develops Kendall's $\tau$-metric on `Equiv.Perm (Fin n)`, its equivalence with the
Coxeter adjacent-transposition word metric and discordant-pair count, the Lehmer inversion-vector
bijection $\mathfrak{S}_n \simeq \mathcal{G}_n$ with its $\ell_1$ contraction inequality, and the
Chadwick–Reed isometric embedding into binary Hamming space.

## Main definitions

* `PaperLib.Equiv.Perm.kendallDist`: Kendall's $\tau$-distance $d_\tau(\sigma, \pi)$ on
  `Equiv.Perm (Fin n)`.
* `PaperLib.Equiv.Perm.inversionVec`, `PaperLib.Equiv.Perm.inversionVecEquiv`: the left-inversion
  vector and the Lehmer bijection $\mathfrak{S}_n \simeq \prod_{i=0}^{n-2} \mathrm{Fin}(i + 2)$.
* `PaperLib.Equiv.Perm.inversionVecDist`, `PaperLib.Equiv.Perm.inversionVecWeight`: the $\ell_1$
  distance and weight on inversion vectors.
* `PaperLib.Equiv.Perm.chadwickReedVec`: the Chadwick–Reed binary indicator vector in
  $(\mathbb{Z}/2\mathbb{Z})^{\binom{n}{2}}$.

## Main results

* `PaperLib.Equiv.Perm.kendallDist_mul_right`,
  `PaperLib.Equiv.Perm.isLeast_kendallDist_adjacentSwapWord`,
  `PaperLib.Equiv.Perm.kendallDist_eq_card_discordantPairs`,
  `PaperLib.Equiv.Perm.isGreatest_range_kendallDist`: metric structure, right-invariance,
  adjacent-transposition word metric, discordant-pair characterization, and diameter $\binom{n}{2}$.
* `PaperLib.Equiv.Perm.inversionVecDist_le_kendallDist`,
  `PaperLib.Equiv.Perm.exists_perm_code_of_inversionVec_code`: the $\ell_1$ contraction inequality
  and code transfer from inversion-vector codes to Kendall-metric permutation codes.
* `PaperLib.Equiv.Perm.hammingDist_chadwickReedVec`,
  `PaperLib.Equiv.Perm.chadwickReedVec_injective`: the Chadwick–Reed isometric embedding into
  binary Hamming space.

## References

* P. Diaconis, *Group Representations in Probability and Statistics*, Institute of Mathematical
  Statistics Lecture Notes — Monograph Series, Vol. 11, 1988, DOI: `10.1214/lnms/1215467407`.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics,
  Vol. 231, Springer, 2005.
* A. Jiang, M. Schwartz, and J. Bruck, *Correcting Charge-Constrained Errors in the
  Rank-Modulation Scheme*, IEEE Trans. Inform. Theory **56** (2010), 2112–2120,
  DOI: `10.1109/tit.2010.2043764`.
* Y. Yehezkeally and M. Schwartz, *Snake-in-the-Box Codes for Rank Modulation*, IEEE Trans.
  Inform. Theory **58** (2012), 5471–5483, DOI: `10.1109/tit.2012.2196755`.
* S. Buzaglo and T. Etzion, *Bounds on the Size of Permutation Codes With the Kendall
  $\tau$-Metric*, IEEE Trans. Inform. Theory **61** (2015), 3241–3250,
  DOI: `10.1109/tit.2015.2424701`.
-/

public section

namespace PaperLib.Equiv.Perm

open TauCeti TauCeti.BraidGroup
open _root_.Equiv _root_.Equiv.Perm

section KendallDistance

variable {n : ℕ}

/-- Taking the inverse of a permutation preserves its total number of inversions. -/
theorem card_inversions_inv (σ : Perm (Fin n)) :
    (Finset.univ.inversions ⇑(σ⁻¹)).card = (Finset.univ.inversions ⇑σ).card := by
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_inversions.mp hp with ⟨-, -, hlt, hinv⟩
    refine Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hinv, ?_⟩
    simpa using hlt
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ⁻¹.injective (Prod.ext_iff.mp h).2) (σ⁻¹.injective (Prod.ext_iff.mp h).1)
  · intro q hq
    rcases Finset.mem_inversions.mp hq with ⟨-, -, hlt, hσ⟩
    refine ⟨(σ q.2, σ q.1),
      Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hσ, ?_⟩, by simp⟩
    simpa using hlt

/-- The Kendall tau distance $d_\tau(\sigma, \pi)$ on `Equiv.Perm (Fin n)`, defined as the number
of inversions of $\pi \sigma^{-1}$. -/
@[expose]
def kendallDist (σ π : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (π * σ⁻¹) p.2 < (π * σ⁻¹) p.1).card

/-- Unfolding equation for `kendallDist`. -/
theorem kendallDist_def (σ π : Perm (Fin n)) :
    kendallDist σ π = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (π * σ⁻¹) p.2 < (π * σ⁻¹) p.1).card := rfl

/-- `kendallDist σ π` equals the cardinality of `Finset.univ.inversions ⇑(π * σ⁻¹)`. -/
theorem kendallDist_eq_inversions (σ π : Perm (Fin n)) :
    kendallDist σ π = (Finset.univ.inversions ⇑(π * σ⁻¹)).card := by
  rw [kendallDist_def, Finset.inversions_univ]

/-- The Kendall distance from any permutation to itself is zero. -/
@[simp, grind =]
theorem kendallDist_self (σ : Perm (Fin n)) : kendallDist σ σ = 0 := by
  rw [kendallDist_def, mul_inv_cancel, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

/-- The Kendall distance coincides with the Coxeter word length of $\pi \sigma^{-1}$ in
`TauCeti.permCoxeterSystem n`. -/
theorem kendallDist_eq_coxeterLength (σ π : Perm (Fin n)) :
    kendallDist σ π = (permCoxeterSystem n).length (π * σ⁻¹) := by
  rw [kendallDist_def, permCoxeterSystem_length_eq_card_inversion]

/-- The Kendall distance is symmetric: $d_\tau(\sigma, \pi) = d_\tau(\pi, \sigma)$. -/
theorem kendallDist_comm (σ π : Perm (Fin n)) : kendallDist σ π = kendallDist π σ := by
  rw [kendallDist_eq_inversions, kendallDist_eq_inversions, ← card_inversions_inv (π * σ⁻¹),
    mul_inv_rev, inv_inv]

/-- Both quotient inversion counts $I(\sigma_2 \sigma_1^{-1})$ and $I(\sigma_1 \sigma_2^{-1})$
equal $d_\tau(\sigma_1, \sigma_2)$. -/
theorem kendallDist_eq_card_inversions_inv_mul_symm (σ₁ σ₂ : Perm (Fin n)) :
    kendallDist σ₁ σ₂ = (Finset.univ.inversions ⇑(σ₁ * σ₂⁻¹)).card := by
  rw [kendallDist_comm, kendallDist_eq_inversions]

/-- The Kendall distance to the identity permutation equals the total number of inversions. -/
@[simp, grind =]
theorem kendallDist_one_right (σ : Perm (Fin n)) :
    kendallDist σ 1 = (Finset.univ.inversions ⇑σ).card := by
  rw [kendallDist_eq_card_inversions_inv_mul_symm, inv_one, mul_one]

/-- The Kendall distance from the identity permutation equals the total number of inversions. -/
@[simp, grind =]
theorem kendallDist_one_left (σ : Perm (Fin n)) :
    kendallDist (1 : Perm (Fin n)) σ = (Finset.univ.inversions ⇑σ).card := by
  rw [kendallDist_eq_inversions, inv_one, mul_one]

/-- Right-invariance of the Kendall tau metric:
$d_\tau(\sigma_1 \sigma, \sigma_2 \sigma) = d_\tau(\sigma_1, \sigma_2)$. -/
@[simp, grind =]
theorem kendallDist_mul_right (σ₁ σ₂ σ : Perm (Fin n)) :
    kendallDist (σ₁ * σ) (σ₂ * σ) = kendallDist σ₁ σ₂ := by
  rw [kendallDist_def, kendallDist_def, mul_inv_rev, mul_assoc, ← mul_assoc σ σ⁻¹ σ₁⁻¹,
    mul_inv_cancel, one_mul]

/-- Two permutations have Kendall distance zero if and only if they are equal. -/
@[simp, grind =]
theorem kendallDist_eq_zero_iff {σ π : Perm (Fin n)} : kendallDist σ π = 0 ↔ σ = π := by
  rw [kendallDist_eq_coxeterLength, (permCoxeterSystem n).length_eq_zero_iff, mul_inv_eq_one,
    eq_comm]

/-- Triangle inequality for the Kendall tau distance. -/
theorem kendallDist_triangle (σ ρ π : Perm (Fin n)) :
    kendallDist σ π ≤ kendallDist σ ρ + kendallDist ρ π := by
  rw [kendallDist_eq_coxeterLength, kendallDist_eq_coxeterLength, kendallDist_eq_coxeterLength]
  have hmul : π * σ⁻¹ = (π * ρ⁻¹) * (ρ * σ⁻¹) := by group
  rw [hmul, add_comm]
  exact (permCoxeterSystem n).length_mul_le (π * ρ⁻¹) (ρ * σ⁻¹)

/-- **Adjacent-transposition word-metric characterization**: $d_\tau(\sigma, \pi)$ is the minimum
number of adjacent transpositions required to transform $\sigma$ into $\pi$. -/
theorem isLeast_kendallDist_adjacentSwapWord (σ π : Perm (Fin n)) :
    IsLeast
      {k : ℕ | ∃ ω : List (Fin (n - 1)), (permCoxeterSystem n).wordProd ω * σ = π ∧ ω.length = k}
      (kendallDist σ π) := by
  rw [kendallDist_eq_coxeterLength]
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hred, hprod⟩ := (permCoxeterSystem n).exists_isReduced (π * σ⁻¹)
    refine ⟨ω, ?_, ?_⟩
    · rw [← hprod, inv_mul_cancel_right]
    · rw [hprod, hred.eq.symm]
  · rintro k ⟨ω, hω, rfl⟩
    have hprod : (permCoxeterSystem n).wordProd ω = π * σ⁻¹ := eq_mul_inv_of_mul_eq hω
    rw [← hprod]
    exact (permCoxeterSystem n).length_wordProd_le ω

/-- **Discordant-pair characterization**: $d_\tau(\sigma, \pi)$ equals the number of ordered index
pairs $(i, j)$ with $i \ne j$, $\pi(j) < \pi(i)$, and $\sigma(i) < \sigma(j)$. -/
theorem kendallDist_eq_card_discordantPairs (σ π : Perm (Fin n)) :
    kendallDist σ π =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≠ p.2 ∧ π p.2 < π p.1 ∧ σ p.1 < σ p.2).card := by
  rw [kendallDist_def]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.1, σ⁻¹ p.2)) ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, hπ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ⁻¹.injective.ne hlt.ne, ?_, ?_⟩
    · simpa [Perm.mul_apply] using hπ
    · simpa using hlt
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ⁻¹.injective (Prod.ext_iff.mp h).1) (σ⁻¹.injective (Prod.ext_iff.mp h).2)
  · intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hπ, hσ⟩
    refine ⟨(σ q.1, σ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, ?_⟩, by simp⟩
    simpa [Perm.mul_apply] using hπ

/-- Every vertex in the Kendall graph on `Equiv.Perm (Fin n)` has degree $n - 1$. -/
theorem card_kendallSphere_one (σ : Perm (Fin n)) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ kendallDist σ π = 1).card = n - 1 := by
  have heq : (Finset.univ.filter fun π : Perm (Fin n) ↦ kendallDist σ π = 1) =
      Finset.univ.image (fun i : Fin (n - 1) ↦ (permCoxeterSystem n).simple i * σ) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kendallDist_eq_coxeterLength,
      permCoxeterSystem_length_eq_one_iff, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, inv_mul_cancel_right]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, mul_inv_cancel_right]⟩⟩
  rw [heq, Finset.card_image_of_injective]
  · exact Fintype.card_fin (n - 1)
  · intro i j hij
    have hsimple : (permCoxeterSystem n).simple i = (permCoxeterSystem n).simple j :=
      mul_right_cancel hij
    rw [permCoxeterSystem_simple, permCoxeterSystem_simple] at hsimple
    exact transposition_injective hsimple

/-- For $n \ge 4$, the Kendall graph on `Equiv.Perm (Fin n)` is not distance-regular: there exist
two pairs at Kendall distance $2$ having different numbers of common step-$1$ neighbors. -/
theorem exists_kendallDist_two_commonNeighbors_ne {n : ℕ} (hn : 4 ≤ n) :
    ∃ σ₁ π₁ σ₂ π₂ : Perm (Fin n),
      kendallDist σ₁ π₁ = 2 ∧ kendallDist σ₂ π₂ = 2 ∧
        (Finset.univ.filter fun ρ : Perm (Fin n) ↦
          kendallDist σ₁ ρ = 1 ∧ kendallDist ρ π₁ = 1).card ≠
        (Finset.univ.filter fun ρ : Perm (Fin n) ↦
          kendallDist σ₂ ρ = 1 ∧ kendallDist ρ π₂ = 1).card := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let i₂ : Fin (n - 1) := ⟨2, by omega⟩
  let s := (permCoxeterSystem n).simple
  have hs_self : ∀ k : Fin (n - 1), s k * s k = 1 :=
    fun k ↦ CoxeterSystem.simple_mul_simple_self (permCoxeterSystem n) k
  have hs_inv : ∀ k : Fin (n - 1), (s k)⁻¹ = s k :=
    fun k ↦ inv_eq_of_mul_eq_one_right (hs_self k)
  have hl_adj : (permCoxeterSystem n).length (s i₀ * s i₁) = 2 :=
    permCoxeterSystem_length_eq_two_iff.mpr
      (.inl ⟨i₀, i₁, Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega), rfl⟩)
  refine ⟨1, s i₀ * s i₂, 1, s i₀ * s i₁, ?_, ?_, ?_⟩
  · rw [kendallDist_eq_coxeterLength, inv_one, mul_one]
    exact permCoxeterSystem_length_eq_two_iff.mpr
      (.inl ⟨i₀, i₂, Fin.lt_def.mpr (by dsimp [i₀, i₂]; omega), rfl⟩)
  · rw [kendallDist_eq_coxeterLength, inv_one, mul_one]
    exact hl_adj
  · intro hcard
    have hsub₁ : {s i₀, s i₂} ⊆ Finset.univ.filter (fun ρ : Perm (Fin n) ↦
        kendallDist (1 : Perm (Fin n)) ρ = 1 ∧ kendallDist ρ (s i₀ * s i₂) = 1) := by
      intro ρ hρ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hρ with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [kendallDist_eq_coxeterLength, inv_one, mul_one]
          exact CoxeterSystem.length_simple _ i₀
        · have hcomm : s i₀ * s i₂ = s i₂ * s i₀ := by
            dsimp only [s]; rw [permCoxeterSystem_simple, permCoxeterSystem_simple]
            exact transposition_mul_transposition_comm (by left; rfl)
          rw [kendallDist_eq_coxeterLength, hs_inv, hcomm, mul_assoc, hs_self, mul_one]
          exact CoxeterSystem.length_simple _ i₂
      · refine ⟨?_, ?_⟩
        · rw [kendallDist_eq_coxeterLength, inv_one, mul_one]
          exact CoxeterSystem.length_simple _ i₂
        · rw [kendallDist_eq_coxeterLength, hs_inv, mul_assoc, hs_self, mul_one]
          exact CoxeterSystem.length_simple _ i₀
    have hsub₂ : Finset.univ.filter (fun ρ : Perm (Fin n) ↦
        kendallDist (1 : Perm (Fin n)) ρ = 1 ∧ kendallDist ρ (s i₀ * s i₁) = 1) ⊆ {s i₁} := by
      intro ρ hρ
      rcases (Finset.mem_filter.mp hρ).2 with ⟨h₁, h₂⟩
      rw [kendallDist_eq_coxeterLength, inv_one, mul_one, permCoxeterSystem_length_eq_one_iff] at h₁
      obtain ⟨a, rfl⟩ := h₁
      have hdesc : (permCoxeterSystem n).IsRightDescent (s i₀ * s i₁) a := by
        rw [CoxeterSystem.IsRightDescent]
        rw [kendallDist_eq_coxeterLength, hs_inv] at h₂
        dsimp only [s] at h₂ hl_adj ⊢
        omega
      rw [isRightDescent_permCoxeterSystem_iff] at hdesc
      dsimp only [s] at hdesc ⊢
      rw [permCoxeterSystem_simple, permCoxeterSystem_simple] at hdesc
      have hval : a = i₁ := by
        apply Fin.ext
        have hi₀_v : (i₀ : ℕ) = 0 := rfl
        have hi₁_v : (i₁ : ℕ) = 1 := rfl
        have hw : ∀ x : Fin n, (transposition i₀ (transposition i₁ x) : ℕ) =
            if (x : ℕ) = 0 then 1 else if (x : ℕ) = 1 then 2 else
              if (x : ℕ) = 2 then 0 else (x : ℕ) := fun x ↦ by
          have h1 := val_transposition_apply i₀ (transposition i₁ x)
          have h2 := val_transposition_apply i₁ x
          simp only [hi₀_v, hi₁_v] at h1 h2
          split_ifs at h1 h2 ⊢ <;> omega
        rw [Perm.mul_apply, Perm.mul_apply, Fin.lt_def, hw (strandSucc a), hw (strand a),
          val_strand, val_strandSucc] at hdesc
        simp only [hi₁_v]
        rcases eq_or_ne (a : ℕ) 1 with ha1 | ha1
        · exact ha1
        rcases eq_or_ne (a : ℕ) 0 with ha0 | ha0
        · simp [ha0] at hdesc
        rcases eq_or_ne (a : ℕ) 2 with ha2 | ha2
        · simp [ha2] at hdesc
        · have hs2 : (a : ℕ) + 1 ≠ 2 := by omega
          simp [ha0, ha1, ha2, hs2] at hdesc
      exact Finset.mem_singleton.mpr (congrArg _ hval)
    have hle₁ := Finset.card_le_card hsub₁
    have hle₂ := Finset.card_le_card hsub₂
    have hne : s i₀ ≠ s i₂ := fun h ↦ by
      dsimp only [s] at h
      rw [permCoxeterSystem_simple, permCoxeterSystem_simple] at h
      have hv := congrArg Fin.val (transposition_injective h)
      dsimp [i₀, i₂] at hv
      omega
    rw [Finset.card_pair hne] at hle₁
    rw [Finset.card_singleton] at hle₂
    omega

/-- Every Kendall tau distance on `Equiv.Perm (Fin n)` is at most $\binom{n}{2}$. -/
theorem kendallDist_le_choose_two (σ π : Perm (Fin n)) : kendallDist σ π ≤ n.choose 2 := by
  rw [kendallDist_eq_coxeterLength, ← length_revPerm n]
  exact (isLongest_revPerm n).length_le (π * σ⁻¹)

/-- The identity permutation and the reversal `Fin.revPerm` lie at the maximum Kendall distance
$\binom{n}{2}$. -/
theorem kendallDist_one_revPerm (n : ℕ) :
    kendallDist (1 : Perm (Fin n)) Fin.revPerm = n.choose 2 := by
  rw [kendallDist_eq_coxeterLength, inv_one, mul_one, length_revPerm]

/-- The diameter of the Kendall metric space $(\mathfrak{S}_n, d_\tau)$ equals $\binom{n}{2}$. -/
theorem isGreatest_range_kendallDist (n : ℕ) :
    IsGreatest (Set.range fun p : Perm (Fin n) × Perm (Fin n) ↦ kendallDist p.1 p.2)
      (n.choose 2) :=
  ⟨⟨(1, Fin.revPerm), kendallDist_one_revPerm n⟩,
    by rintro _ ⟨⟨σ, π⟩, rfl⟩; exact kendallDist_le_choose_two σ π⟩

end KendallDistance
/-! ### Inversion vectors and $\ell_1$ contraction -/
section InversionVector

variable {n : ℕ}

/-- The inversion vector $\mathbf{x}_\sigma \in \prod_{i=0}^{n-2} \mathrm{Fin}(i + 2)$ of a
permutation $\sigma \in \mathfrak{S}_n$, whose $i$-th coordinate counts indices $j < i + 1$ with
$\sigma(j) > \sigma(i + 1)$. -/
@[expose]
def inversionVec (σ : Perm (Fin n)) (i : Fin (n - 1)) : Fin (i.val + 2) :=
  ⟨(Finset.univ.filter fun j : Fin n ↦ j.val < i.val + 1 ∧ σ ⟨i.val + 1, by omega⟩ < σ j).card, by
    have hsub :
        (Finset.univ.filter fun j : Fin n ↦ j.val < i.val + 1 ∧ σ ⟨i.val + 1, by omega⟩ < σ j) ⊆
          Finset.univ.filter fun j : Fin n ↦ j.val < i.val + 1 :=
      fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)] at hle
    omega⟩

/-- Unfolding equation for the coordinates of `inversionVec`. -/
theorem inversionVec_def (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    (inversionVec σ i).val =
      (Finset.univ.filter fun j : Fin n ↦
        j.val < i.val + 1 ∧ σ ⟨i.val + 1, by omega⟩ < σ j).card := rfl

@[simp, grind =]
theorem val_inversionVec_apply (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    (inversionVec σ i : ℕ) =
      (Finset.univ.filter fun j : Fin n ↦
        j.val < i.val + 1 ∧ σ ⟨i.val + 1, by omega⟩ < σ j).card := rfl

/-- The inversion vector of the identity permutation is identically zero. -/
@[simp, grind =]
theorem inversionVec_one (i : Fin (n - 1)) : inversionVec (1 : Perm (Fin n)) i = 0 := by
  ext
  rw [val_inversionVec_apply, Fin.val_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hj, hgt⟩
  simp only [Perm.coe_one, id_eq, Fin.lt_def] at hgt
  omega

/-- The sum of the entries of the inversion vector $\mathbf{x}_\sigma$ equals the total number
of inversions $I(\sigma)$. -/
theorem sum_inversionVec_eq_card_inversions (σ : Perm (Fin n)) :
    (∑ i : Fin (n - 1), (inversionVec σ i : ℕ)) = (Finset.univ.inversions ⇑σ).card := by
  rw [Finset.inversions_univ, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hzero : ∀ k : Fin n, k.val = 0 →
      (∑ j : Fin n, if j < k ∧ σ k < σ j then 1 else 0) = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact absurd (Fin.lt_def.mp h.1) (by omega)
    · rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n ↦ k.val = 0)]
    have hleft : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val = 0),
        ∑ j : Fin n, if j < k ∧ σ k < σ j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_filter.mp hk).2
    rw [hleft, zero_add]
    refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin n))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ ⟨⟨k.val - 1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
      (fun i _ ↦ ?_)
    rw [val_inversionVec_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ rfl

/-- Left-inversion coordinates correspond to Lehmer code entries under conjugation by
`Fin.revPerm`. -/
theorem val_inversionVec_eq_lehmerCode_conj_revPerm (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    (inversionVec σ i : ℕ) =
      (Fin.revPerm * σ * Fin.revPerm).lehmerCode ⟨n - 2 - i.val, by omega⟩ := by
  rw [val_inversionVec_apply, lehmerCode_def]
  refine Finset.card_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hjlt, hσ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Fin.lt_def, Fin.val_rev]; dsimp; omega
    · simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
      have hidx : Fin.rev (⟨n - 2 - i.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
      rw [hidx, Fin.rev_lt_rev]
      exact hσ
  · intro j₁ _ j₂ _ h
    exact Fin.rev_injective h
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hklt, hσ⟩
    refine ⟨Fin.rev k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.rev_rev k⟩
    · have := Fin.lt_def.mp hklt; rw [Fin.val_rev]; dsimp at this; omega
    · simp only [Perm.mul_apply, Fin.revPerm_apply] at hσ
      have hidx : Fin.rev (⟨n - 2 - i.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
      rw [hidx, Fin.rev_lt_rev] at hσ
      exact hσ

/-- A permutation of `Fin n` is uniquely determined by its inversion vector. -/
theorem inversionVec_injective : Function.Injective (inversionVec (n := n)) := by
  intro σ τ h
  suffices Fin.revPerm * σ * Fin.revPerm = Fin.revPerm * τ * Fin.revPerm by
    have h₁ := congrArg (fun ρ ↦ Fin.revPerm * ρ * Fin.revPerm) this
    simpa [← mul_assoc] using h₁
  refine lehmerCode_injective (funext fun k ↦ ?_)
  by_cases hk : k.val = n - 1
  · rw [lehmerCode_eq_zero_of_eq_sub_one _ hk, lehmerCode_eq_zero_of_eq_sub_one _ hk]
  · have hi_lt : n - 2 - k.val < n - 1 := by omega
    let i : Fin (n - 1) := ⟨n - 2 - k.val, hi_lt⟩
    have hk_eq : k = ⟨n - 2 - i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hk_eq, ← val_inversionVec_eq_lehmerCode_conj_revPerm,
      ← val_inversionVec_eq_lehmerCode_conj_revPerm, h]

private lemma prod_add_two_fin (m : ℕ) : (∏ i : Fin m, (i.val + 2)) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ (k + 1)]
    ring

/-- Explicit weight-preserving bijection between `Equiv.Perm (Fin n)` and the space of inversion
vectors $G_n = \prod_{i=0}^{n-2} \mathrm{Fin}(i + 2)$. -/
noncomputable def inversionVecEquiv (n : ℕ) :
    Perm (Fin n) ≃ ∀ i : Fin (n - 1), Fin (i.val + 2) :=
  Equiv.ofBijective inversionVec <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inversionVec_injective, ?_⟩
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rcases n with _ | m
    · simp
    · simpa using (prod_add_two_fin m).symm

@[simp, grind =]
theorem inversionVecEquiv_apply (σ : Perm (Fin n)) :
    inversionVecEquiv n σ = inversionVec σ := by
  unfold inversionVecEquiv
  rfl

@[simp, grind =]
theorem inversionVec_inversionVecEquiv_symm (x : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVec ((inversionVecEquiv n).symm x) = x :=
  (inversionVecEquiv n).apply_symm_apply x

/-- The $\ell_1$ distance on $G_n$ computed over the integers,
$d(\mathbf{x}, \mathbf{y}) = \sum_{i=1}^{n-1} |x(i) - y(i)|$. -/
@[expose]
def inversionVecDist (x y : ∀ i : Fin (n - 1), Fin (i.val + 2)) : ℕ :=
  ∑ i : Fin (n - 1), ((x i : ℤ) - (y i : ℤ)).natAbs

/-- Unfolding equation for `inversionVecDist`. -/
theorem inversionVecDist_def (x y : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecDist x y = ∑ i : Fin (n - 1), ((x i : ℤ) - (y i : ℤ)).natAbs := rfl

/-- The weight $\|\mathbf{x}\| = \sum_{i=1}^{n-1} x(i)$ of an inversion vector
$\mathbf{x} \in G_n$. -/
@[expose]
def inversionVecWeight (x : ∀ i : Fin (n - 1), Fin (i.val + 2)) : ℕ :=
  ∑ i : Fin (n - 1), (x i : ℕ)

/-- Unfolding equation for `inversionVecWeight`. -/
theorem inversionVecWeight_def (x : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecWeight x = ∑ i : Fin (n - 1), (x i : ℕ) := rfl

@[simp, grind =]
theorem inversionVecDist_self (x : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecDist x x = 0 := by
  simp [inversionVecDist_def]

/-- Symmetry of `inversionVecDist`. -/
theorem inversionVecDist_comm (x y : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecDist x y = inversionVecDist y x := by
  rw [inversionVecDist_def, inversionVecDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `inversionVecDist`. -/
theorem inversionVecDist_triangle (x y z : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecDist x z ≤ inversionVecDist x y + inversionVecDist y z := by
  rw [inversionVecDist_def, inversionVecDist_def, inversionVecDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : (x i : ℤ) - (z i : ℤ) = ((x i : ℤ) - (y i : ℤ)) + ((y i : ℤ) - (z i : ℤ)) := by ring
  rw [hsub]
  exact Int.natAbs_add_le _ _

@[simp, grind =]
theorem inversionVecDist_zero_right (x : ∀ i : Fin (n - 1), Fin (i.val + 2)) :
    inversionVecDist x 0 = inversionVecWeight x := by
  simp [inversionVecDist_def, inversionVecWeight_def]

/-- `inversionVecEquiv` preserves weights: $\|\mathbf{x}_\sigma\| = d_\tau(\sigma, e)$. -/
theorem inversionVecWeight_inversionVec (σ : Perm (Fin n)) :
    inversionVecWeight (inversionVec σ) = kendallDist σ 1 := by
  rw [inversionVecWeight_def, sum_inversionVec_eq_card_inversions, kendallDist_one_right]

/-- For $n \ge 3$, the symmetric group $\mathfrak{S}_n$ and the additive group
$G_n = \prod_{i=0}^{n-2} \mathbb{Z}_{i+2}$ are not isomorphic because one is commutative and the
other is not. -/
theorem isEmpty_mulEquiv_perm_zmodProd {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (Perm (Fin n) ≃* Multiplicative (∀ i : Fin (n - 1), ZMod (i.val + 2))) := by
  refine ⟨fun e ↦ ?_⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab_ne : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have hbc_ne : b ≠ c := Fin.ne_of_val_ne (by dsimp [b, c]; omega)
  have hac_ne : a ≠ c := Fin.ne_of_val_ne (by dsimp [a, c]; omega)
  have hcomm : e (Equiv.swap a b * Equiv.swap b c) = e (Equiv.swap b c * Equiv.swap a b) := by
    rw [map_mul, map_mul, mul_comm]
  have heq := congrFun (congrArg DFunLike.coe (e.injective hcomm)) a
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab_ne hac_ne, Equiv.swap_apply_left,
    Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left] at heq
  exact hbc_ne heq

/-- Swapping two adjacent values (`kendallDist = 1`) changes the inversion vector at a single
coordinate by $\pm 1$, so the $\ell_1$ distance between the two inversion vectors is $1$. -/
theorem inversionVecDist_eq_one_of_kendallDist_eq_one {σ₁ σ₂ : Perm (Fin n)}
    (h : kendallDist σ₁ σ₂ = 1) :
    inversionVecDist (inversionVec σ₁) (inversionVec σ₂) = 1 := by
  rw [kendallDist_eq_coxeterLength, permCoxeterSystem_length_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hσ₂ : σ₂ = transposition k * σ₁ := by
    have hmul : σ₂ = (permCoxeterSystem n).simple k * σ₁ := by rw [← hk, inv_mul_cancel_right]
    rwa [permCoxeterSystem_simple] at hmul
  wlog hpq : σ₁.symm (strand k) < σ₁.symm (strandSucc k) generalizing σ₁ σ₂
  · have hne : σ₁.symm (strand k) ≠ σ₁.symm (strandSucc k) :=
      σ₁.symm.injective.ne (strand_ne_strandSucc k)
    have hgt : σ₁.symm (strandSucc k) < σ₁.symm (strand k) :=
      lt_of_le_of_ne (not_lt.mp hpq) hne.symm
    have hσ₁ : σ₁ = transposition k * σ₂ := by
      rw [hσ₂, ← mul_assoc, transposition_mul_self, one_mul]
    have hs₁ : σ₂.symm (strand k) = σ₁.symm (strandSucc k) := by
      apply σ₂.injective; rw [Equiv.apply_symm_apply]
      rw [hσ₂, Perm.mul_apply, Equiv.apply_symm_apply, transposition_apply_strandSucc]
    have hs₂ : σ₂.symm (strandSucc k) = σ₁.symm (strand k) := by
      apply σ₂.injective; rw [Equiv.apply_symm_apply]
      rw [hσ₂, Perm.mul_apply, Equiv.apply_symm_apply, transposition_apply_strand]
    rw [inversionVecDist_comm]
    refine this (by rw [hσ₁, mul_inv_cancel_right, ← permCoxeterSystem_simple]) hσ₁ ?_
    rwa [hs₁, hs₂]
  set p : Fin n := σ₁.symm (strand k)
  set q : Fin n := σ₁.symm (strandSucc k)
  have hq_pos : 1 ≤ q.val := by have := Fin.lt_def.mp hpq; omega
  let iq : Fin (n - 1) := ⟨q.val - 1, by omega⟩
  have hσ₁p : σ₁ p = strand k := σ₁.apply_symm_apply (strand k)
  have hσ₁q : σ₁ q = strandSucc k := σ₁.apply_symm_apply (strandSucc k)
  have hσ₂_apply : ∀ x : Fin n,
      σ₂ x = if x = p then strandSucc k else if x = q then strand k else σ₁ x := by
    intro x
    rw [hσ₂, Perm.mul_apply]
    split_ifs with hxp hxq
    · subst hxp; rw [hσ₁p, transposition_apply_strand]
    · subst hxq; rw [hσ₁q, transposition_apply_strandSucc]
    · have h₁ : σ₁ x ≠ strand k := fun hc ↦ hxp (σ₁.injective (hc.trans hσ₁p.symm))
      have h₂ : σ₁ x ≠ strandSucc k := fun hc ↦ hxq (σ₁.injective (hc.trans hσ₁q.symm))
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hcoord_other : ∀ i : Fin (n - 1), i ≠ iq → inversionVec σ₂ i = inversionVec σ₁ i := by
    intro i hi
    ext
    rw [val_inversionVec_apply, val_inversionVec_apply]
    let r : Fin n := ⟨i.val + 1, by omega⟩
    have hrq : r ≠ q := fun hc ↦ hi (Fin.ext (by
      have := congrArg Fin.val hc; dsimp [iq, r] at this ⊢; omega))
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hjr ↦ ?_
    change σ₂ r < σ₂ j ↔ σ₁ r < σ₁ j
    by_cases hrp : r = p
    · have hjr_p : j.val < p.val := by
        have hrv : r.val = p.val := congrArg Fin.val hrp
        dsimp [r] at hrv
        omega
      rw [hrp]
      have hjp : j ≠ p := Fin.ne_of_val_ne hjr_p.ne
      have hjq : j ≠ q := Fin.ne_of_val_ne (lt_trans hjr_p (Fin.lt_def.mp hpq)).ne
      have h₁ : σ₁ j ≠ strand k := fun hc ↦ hjp (σ₁.injective (hc.trans hσ₁p.symm))
      have h₂ : σ₁ j ≠ strandSucc k := fun hc ↦ hjq (σ₁.injective (hc.trans hσ₁q.symm))
      have : (σ₁ j).val ≠ k.val := fun hv ↦ h₁ (Fin.ext (by simpa using hv))
      have hv2 : (σ₁ j).val ≠ k.val + 1 := fun hv ↦ h₂ (Fin.ext (by simpa using hv))
      rw [hσ₂_apply p, hσ₂_apply j]
      simp only [↓reduceIte, hjp, hjq, hσ₁p, Fin.lt_def, val_strand, val_strandSucc]
      omega
    · have hnr1 : σ₁ r ≠ strand k := fun hc ↦ hrp (σ₁.injective (hc.trans hσ₁p.symm))
      have hnr2 : σ₁ r ≠ strandSucc k := fun hc ↦ hrq (σ₁.injective (hc.trans hσ₁q.symm))
      have hvr1 : (σ₁ r).val ≠ k.val := fun hv ↦ hnr1 (Fin.ext (by simpa using hv))
      have hvr2 : (σ₁ r).val ≠ k.val + 1 := fun hv ↦ hnr2 (Fin.ext (by simpa using hv))
      have hσ₂r : σ₂ r = σ₁ r := by rw [hσ₂_apply r]; simp [hrp, hrq]
      rw [hσ₂r, hσ₂_apply j]
      split_ifs with hjp hjq
      · subst hjp; rw [hσ₁p]; simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
      · subst hjq; rw [hσ₁q]; simp only [Fin.lt_def, val_strand, val_strandSucc]; omega
      · rfl
  have hcoord_iq : (inversionVec σ₂ iq : ℕ) = (inversionVec σ₁ iq : ℕ) + 1 := by
    rw [val_inversionVec_apply, val_inversionVec_apply]
    have hq_eq : (⟨iq.val + 1, by omega⟩ : Fin n) = q := Fin.ext (by dsimp [iq]; omega)
    have hq_val : iq.val + 1 = q.val := by dsimp [iq]; omega
    simp_rw [hq_eq, hq_val]
    have hσ₂q : σ₂ q = strand k := by rw [hσ₂_apply q]; simp [hpq.ne']
    have hset :
        (Finset.univ.filter fun j : Fin n ↦ j.val < q.val ∧ σ₂ q < σ₂ j) =
          insert p (Finset.univ.filter fun j : Fin n ↦ j.val < q.val ∧ σ₁ q < σ₁ j) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hσ₂q, hσ₁q]
      by_cases hjp : j = p
      · subst hjp
        rw [hσ₂_apply p]
        simp only [↓reduceIte, true_or, iff_true]
        exact ⟨Fin.lt_def.mp hpq, Fin.lt_def.mpr (by simp)⟩
      · simp only [hjp, false_or]
        refine and_congr_right fun hjq_lt ↦ ?_
        have hjq : j ≠ q := Fin.ne_of_val_ne hjq_lt.ne
        have h₁ : σ₁ j ≠ strand k := fun hc ↦ hjp (σ₁.injective (hc.trans hσ₁p.symm))
        have h₂ : σ₁ j ≠ strandSucc k := fun hc ↦ hjq (σ₁.injective (hc.trans hσ₁q.symm))
        have : (σ₁ j).val ≠ k.val := fun hv ↦ h₁ (Fin.ext (by simpa using hv))
        have hv2 : (σ₁ j).val ≠ k.val + 1 := fun hv ↦ h₂ (Fin.ext (by simpa using hv))
        rw [hσ₂_apply j]
        simp only [hjp, hjq, ↓reduceIte, Fin.lt_def, val_strand, val_strandSucc]
        omega
    have hnotMem : p ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < q.val ∧ σ₁ q < σ₁ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ₁p, hσ₁q, not_and, not_lt]
      exact fun _ ↦ Fin.le_def.mpr (by simp)
    rw [hset, Finset.card_insert_of_notMem hnotMem]
  rw [inversionVecDist_def, Finset.sum_eq_single iq]
  · omega
  · intro i _ hi
    rw [hcoord_other i hi, sub_self, Int.natAbs_zero]
  · intro hmem; exact (hmem (Finset.mem_univ iq)).elim

private lemma inversionVecDist_le_length_wordProd (ω : List (Fin (n - 1))) (σ₁ : Perm (Fin n)) :
    inversionVecDist (inversionVec σ₁) (inversionVec ((permCoxeterSystem n).wordProd ω * σ₁)) ≤
      ω.length := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_assoc]
    set ρ := (permCoxeterSystem n).wordProd ω * σ₁
    have hstep : kendallDist ρ ((permCoxeterSystem n).simple a * ρ) = 1 := by
      rw [kendallDist_eq_coxeterLength, mul_inv_cancel_right]
      exact CoxeterSystem.length_simple (permCoxeterSystem n) a
    calc inversionVecDist (inversionVec σ₁)
            (inversionVec ((permCoxeterSystem n).simple a * ρ))
        ≤ inversionVecDist (inversionVec σ₁) (inversionVec ρ) +
            inversionVecDist (inversionVec ρ)
              (inversionVec ((permCoxeterSystem n).simple a * ρ)) :=
          inversionVecDist_triangle _ _ _
      _ ≤ ω.length + 1 :=
          Nat.add_le_add ih (le_of_eq (inversionVecDist_eq_one_of_kendallDist_eq_one hstep))
      _ = (a :: ω).length := by simp [Nat.add_comm]

/-- The $\ell_1$ distance between inversion vectors never exceeds the Kendall tau distance:
$d(\mathbf{x}_{\sigma_1}, \mathbf{x}_{\sigma_2}) \le d_\tau(\sigma_1, \sigma_2)$. -/
theorem inversionVecDist_le_kendallDist (σ₁ σ₂ : Perm (Fin n)) :
    inversionVecDist (inversionVec σ₁) (inversionVec σ₂) ≤ kendallDist σ₁ σ₂ := by
  obtain ⟨⟨ω, hprod, hlen⟩, -⟩ := isLeast_kendallDist_adjacentSwapWord σ₁ σ₂
  rw [← hlen, ← hprod]
  exact inversionVecDist_le_length_wordProd ω σ₁

private noncomputable def liftPermPrefix {m n : ℕ} (hm : m ≤ n) (σ : Perm (Fin m)) : Perm (Fin n) :=
  σ.viaEmbedding ⟨Fin.castLE hm, Fin.castLE_injective hm⟩

private lemma liftPermPrefix_apply_lt {m n : ℕ} (hm : m ≤ n) (σ : Perm (Fin m))
    (i : Fin n) (hi : i.val < m) :
    liftPermPrefix hm σ i = Fin.castLE hm (σ ⟨i.val, hi⟩) := by
  have heq : i = Fin.castLE hm ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  exact Perm.viaEmbedding_apply σ ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ ⟨i.val, hi⟩

private lemma liftPermPrefix_apply_ge {m n : ℕ} (hm : m ≤ n) (σ : Perm (Fin m))
    (i : Fin n) (hi : m ≤ i.val) :
    liftPermPrefix hm σ i = i := by
  apply Perm.viaEmbedding_apply_of_notMem
  rintro ⟨j, hj⟩
  have hv : j.val = i.val := congrArg Fin.val hj
  omega

private lemma val_inversionVec_liftPermPrefix {m n : ℕ} (hm : m ≤ n) (σ : Perm (Fin m))
    (i : Fin (n - 1)) :
    (inversionVec (liftPermPrefix hm σ) i : ℕ) =
      if hi : i.val + 1 < m then (inversionVec σ ⟨i.val, by omega⟩ : ℕ) else 0 := by
  split_ifs with hi
  · rw [val_inversionVec_apply, val_inversionVec_apply]
    refine Finset.card_bij (fun (j : Fin n) hj ↦ (⟨j.val, by
        have := (Finset.mem_filter.mp hj).2.1; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hjlt, hgt⟩
      rw [liftPermPrefix_apply_lt hm σ ⟨i.val + 1, by omega⟩ hi,
        liftPermPrefix_apply_lt hm σ j (by omega), Fin.castLE_lt_castLE_iff] at hgt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hgt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hklt, hgt⟩
      refine ⟨Fin.castLE hm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt, ?_⟩, Fin.ext rfl⟩
      rw [liftPermPrefix_apply_lt hm σ ⟨i.val + 1, by omega⟩ hi,
        liftPermPrefix_apply_lt hm σ (Fin.castLE hm k) k.isLt, Fin.castLE_lt_castLE_iff]
      exact hgt
  · rw [val_inversionVec_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hjlt, hgt⟩
    have hge : m ≤ (⟨i.val + 1, by omega⟩ : Fin n).val := by dsimp; omega
    rw [liftPermPrefix_apply_ge hm σ ⟨i.val + 1, by omega⟩ hge] at hgt
    by_cases hjm : j.val < m
    · rw [liftPermPrefix_apply_lt hm σ j hjm, Fin.lt_def] at hgt
      have := (σ ⟨j.val, hjm⟩).isLt
      simp only [Fin.val_castLE] at hgt
      omega
    · rw [liftPermPrefix_apply_ge hm σ j (by omega), Fin.lt_def] at hgt
      dsimp at hgt
      omega

/-- The converse to `inversionVecDist_eq_one_of_kendallDist_eq_one` fails for every $n \ge 3$:
there exist permutations whose inversion vectors lie at $\ell_1$ distance $1$ while their Kendall
distance is strictly larger. -/
theorem exists_inversionVecDist_eq_one_and_lt_kendallDist {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ₁ σ₂ : Perm (Fin n),
      inversionVecDist (inversionVec σ₁) (inversionVec σ₂) = 1 ∧ 1 < kendallDist σ₁ σ₂ := by
  let p₁ : Perm (Fin 3) := Equiv.swap 1 2
  let p₂ : Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hp_vec : inversionVecDist (inversionVec p₁) (inversionVec p₂) = 1 := by decide
  have hp_ken : kendallDist p₁ p₂ = 3 := by decide
  refine ⟨liftPermPrefix hn p₁, liftPermPrefix hn p₂, ?_, ?_⟩
  · have hsum : inversionVecDist (inversionVec (liftPermPrefix hn p₁))
        (inversionVec (liftPermPrefix hn p₂)) =
        inversionVecDist (inversionVec p₁) (inversionVec p₂) := by
      rw [inversionVecDist_def, inversionVecDist_def]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n - 1)))
        (fun i : Fin (n - 1) ↦ i.val + 1 < 3)]
      have hright : (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ ¬i.val + 1 < 3),
          ((inversionVec (liftPermPrefix hn p₁) i : ℤ) -
            (inversionVec (liftPermPrefix hn p₂) i : ℤ)).natAbs) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hni := (Finset.mem_filter.mp hi).2
        have h₁ := val_inversionVec_liftPermPrefix hn p₁ i
        have h₂ := val_inversionVec_liftPermPrefix hn p₂ i
        simp only [hni, ↓reduceDIte] at h₁ h₂
        omega
      rw [hright, add_zero]
      refine Finset.sum_bij (fun i hi ↦ (⟨i.val, by
          have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin 2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext rfl⟩)
        (fun i hi ↦ ?_)
      have hi_lt := (Finset.mem_filter.mp hi).2
      have h₁ := val_inversionVec_liftPermPrefix hn p₁ i
      have h₂ := val_inversionVec_liftPermPrefix hn p₂ i
      simp only [hi_lt, ↓reduceDIte] at h₁ h₂
      omega
    rw [hsum, hp_vec]
  · rw [kendallDist_eq_card_discordantPairs]
    have hken' : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        p.1 ≠ p.2 ∧ p₂ p.2 < p₂ p.1 ∧ p₁ p.1 < p₁ p.2).card = 3 := by
      rwa [← kendallDist_eq_card_discordantPairs]
    have hle : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        p.1 ≠ p.2 ∧ p₂ p.2 < p₂ p.1 ∧ p₁ p.1 < p₁ p.2).card ≤
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 ≠ p.2 ∧ (liftPermPrefix hn p₂) p.2 < (liftPermPrefix hn p₂) p.1 ∧
            (liftPermPrefix hn p₁) p.1 < (liftPermPrefix hn p₁) p.2).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (Fin.castLE hn p.1, Fin.castLE hn p.2)) ?_ ?_
      · intro ⟨u, v⟩ huv
        rcases (Finset.mem_filter.mp huv).2 with ⟨hne, h₂, h₁⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hc ↦ hne ((Fin.castLE_injective hn) hc), ?_, ?_⟩
        · rw [liftPermPrefix_apply_lt hn p₂ _ v.isLt, liftPermPrefix_apply_lt hn p₂ _ u.isLt,
            Fin.castLE_lt_castLE_iff]
          exact h₂
        · rw [liftPermPrefix_apply_lt hn p₁ _ u.isLt, liftPermPrefix_apply_lt hn p₁ _ v.isLt,
            Fin.castLE_lt_castLE_iff]
          exact h₁
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        exact Prod.ext ((Fin.castLE_injective hn) (Prod.ext_iff.mp h).1)
          ((Fin.castLE_injective hn) (Prod.ext_iff.mp h).2)
    omega

/-- Any pair with unit $\ell_1$ distance and Kendall distance $> 1$ witnesses strict inequality in
`inversionVecDist_le_kendallDist`. -/
theorem exists_inversionVecDist_lt_kendallDist {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ₁ σ₂ : Perm (Fin n),
      inversionVecDist (inversionVec σ₁) (inversionVec σ₂) < kendallDist σ₁ σ₂ := by
  obtain ⟨σ₁, σ₂, h₁, h₂⟩ := exists_inversionVecDist_eq_one_and_lt_kendallDist hn
  exact ⟨σ₁, σ₂, h₁ ▸ h₂⟩

/-- Code transfer from $G_n$ to $X_n$: any code in $G_n$ with pairwise
$\ell_1$ distance at least $d$ lifts via `inversionVecEquiv.symm` to a subset of `Perm (Fin n)` of
the same cardinality with pairwise Kendall distance at least $d$. -/
theorem exists_perm_code_of_inversionVec_code {n d : ℕ}
    (C : Finset (∀ i : Fin (n - 1), Fin (i.val + 2)))
    (hC : (C : Set (∀ i : Fin (n - 1), Fin (i.val + 2))).Pairwise fun x y ↦
      d ≤ inversionVecDist x y) :
    ∃ D : Finset (Perm (Fin n)),
      D.card = C.card ∧
        (D : Set (Perm (Fin n))).Pairwise fun σ₁ σ₂ ↦ d ≤ kendallDist σ₁ σ₂ := by
  refine ⟨C.map (inversionVecEquiv n).symm.toEmbedding, Finset.card_map _, ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ hne
  rcases Finset.mem_map.mp hσ₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp hσ₂ with ⟨x₂, hx₂, rfl⟩
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg _ h)
  calc d ≤ inversionVecDist x₁ x₂ := hC hx₁ hx₂ hxne
    _ = inversionVecDist (inversionVec ((inversionVecEquiv n).symm x₁))
          (inversionVec ((inversionVecEquiv n).symm x₂)) := by simp
    _ ≤ kendallDist ((inversionVecEquiv n).symm x₁) ((inversionVecEquiv n).symm x₂) :=
        inversionVecDist_le_kendallDist _ _

end InversionVector
/-! ### Chadwick–Reed binary Hamming isometry -/
section ChadwickReed

variable {n : ℕ}

/-- The Chadwick–Reed binary vector $\mathbf{a}_\sigma \in \{0, 1\}^{\binom{n}{2}}$ indexed by
ordered pairs $i < j$ in `Fin n`, equal to $1$ when $(i, j)$ is an inversion of $\sigma$ and $0$
otherwise. -/
@[expose]
def chadwickReedVec (σ : Perm (Fin n))
    (p : {p : Fin n × Fin n // p.1 < p.2}) : ZMod 2 :=
  if σ p.val.2 < σ p.val.1 then 1 else 0

/-- Unfolding equation for `chadwickReedVec`. -/
theorem chadwickReedVec_def (σ : Perm (Fin n))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    chadwickReedVec σ p = if σ p.val.2 < σ p.val.1 then 1 else 0 := rfl

@[simp, grind =]
theorem chadwickReedVec_apply (σ : Perm (Fin n))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    chadwickReedVec σ p = if σ p.val.2 < σ p.val.1 then 1 else 0 := rfl

@[simp, grind =]
theorem chadwickReedVec_one :
    chadwickReedVec (1 : Perm (Fin n)) = 0 := by
  ext ⟨⟨i, j⟩, hij⟩
  have hnot : ¬ j < i := lt_asymm hij
  simp [chadwickReedVec_apply, hnot]

/-- The Hamming weight of $\mathbf{a}_\sigma$ equals the total number of inversions $I(\sigma)$. -/
theorem hammingNorm_chadwickReedVec (σ : Perm (Fin n)) :
    hammingNorm (chadwickReedVec σ) = (Finset.univ.inversions ⇑σ).card := by
  rw [hammingNorm, Finset.inversions_univ]
  refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
  · intro ⟨⟨i, j⟩, hij⟩ hp
    have hne := (Finset.mem_filter.mp hp).2
    simp only [chadwickReedVec_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hne⟩
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro ⟨i, j⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hσ⟩
    refine ⟨⟨(i, j), hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [chadwickReedVec_apply, hσ]

/-- Chadwick–Reed Hamming isometry: `chadwickReedVec` is an isometry from the
Kendall metric space $(\mathfrak{S}_n, d_\tau)$ into the binary Hamming space
$\mathcal{H}_{\binom{n}{2}}$. -/
theorem hammingDist_chadwickReedVec (σ π : Perm (Fin n)) :
    hammingDist (chadwickReedVec σ) (chadwickReedVec π) = kendallDist σ π := by
  rw [hammingDist, kendallDist_eq_card_discordantPairs]
  refine Finset.card_bij
    (fun p _ ↦ if σ p.val.1 < σ p.val.2 then (p.val.1, p.val.2) else (p.val.2, p.val.1)) ?_ ?_ ?_
  · intro ⟨⟨i, j⟩, hij⟩ hp
    have hne := (Finset.mem_filter.mp hp).2
    simp only [chadwickReedVec_apply, ne_eq] at hne
    by_cases hσ : σ i < σ j
    · simp only [hσ, ↓reduceIte]
      have hnot : ¬ σ j < σ i := lt_asymm hσ
      have hπ : π j < π i := by
        by_contra hπ'
        exact hne (by simp [hnot, hπ'])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne, hπ, hσ⟩
    · simp only [hσ, ↓reduceIte]
      have hσ' : σ j < σ i := lt_of_le_of_ne (not_lt.mp hσ) (σ.injective.ne hij.ne.symm)
      have hπ : ¬ π j < π i := fun hπ' ↦ hne (by simp [hσ', hπ'])
      have hπ' : π i < π j := lt_of_le_of_ne (not_lt.mp hπ) (π.injective.ne hij.ne)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne.symm, hπ', hσ'⟩
  · intro ⟨⟨i₁, j₁⟩, hij₁⟩ _ ⟨⟨i₂, j₂⟩, hij₂⟩ _ heq
    by_cases h₁ : σ i₁ < σ j₁ <;> by_cases h₂ : σ i₂ < σ j₂ <;>
      simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq] at heq
    · exact Subtype.ext (Prod.ext heq.1 heq.2)
    · exfalso; rw [heq.1, heq.2] at hij₁; exact lt_asymm hij₁ hij₂
    · exfalso; rw [heq.1, heq.2] at hij₁; exact lt_asymm hij₁ hij₂
    · exact Subtype.ext (Prod.ext heq.2 heq.1)
  · intro ⟨u, v⟩ huv
    rcases (Finset.mem_filter.mp huv).2 with ⟨hne, hπ, hσ⟩
    rcases lt_or_gt_of_ne hne with huv_lt | hvu_lt
    · refine ⟨⟨(u, v), huv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hσ]⟩
      have hnot : ¬ σ v < σ u := lt_asymm hσ
      simp [chadwickReedVec_apply, hnot, hπ]
    · refine ⟨⟨(v, u), hvu_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hnot : ¬ π u < π v := lt_asymm hπ
        simp [chadwickReedVec_apply, hσ, hnot]
      · have hnot : ¬ σ v < σ u := lt_asymm hσ
        simp [hnot]

/-- Injectivity of the Chadwick–Reed binary embedding `chadwickReedVec`. -/
theorem chadwickReedVec_injective : Function.Injective (chadwickReedVec (n := n)) := by
  intro σ π h
  have hd : hammingDist (chadwickReedVec σ) (chadwickReedVec π) = 0 := by simp [h]
  rwa [hammingDist_chadwickReedVec, kendallDist_eq_zero_iff] at hd

end ChadwickReed
/-! ### Concrete `[Nontrivial]` witnesses -/
section Witnesses

/-- Concrete `[Nontrivial]` witness on $\mathfrak{S}_4$: $\sigma_1 = (2, 1, 4, 3)$
(`0`-indexed `(1, 0, 3, 2)`) and
$\sigma_2 = (2, 3, 4, 1)$ (`0`-indexed `(1, 2, 3, 0)`) have inversion vectors $(1, 0, 1)$ and
$(0, 0, 3)$ and Kendall distance $d_\tau(\sigma_1, \sigma_2) = 3$. -/
private theorem kendallDist_example_fin_four :
    let σ₁ : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let σ₂ : Perm (Fin 4) := finRotate 4
    (inversionVec σ₁ 0 = 1 ∧ inversionVec σ₁ 1 = 0 ∧ inversionVec σ₁ 2 = 1) ∧
      (inversionVec σ₂ 0 = 0 ∧ inversionVec σ₂ 1 = 0 ∧ inversionVec σ₂ 2 = 3) ∧
      kendallDist σ₁ σ₂ = 3 := by
  decide

end Witnesses

end PaperLib.Equiv.Perm
