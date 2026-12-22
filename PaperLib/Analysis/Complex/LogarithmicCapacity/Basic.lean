module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.CountableChebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Subadditive

/-!
# Chebyshev Numbers and Logarithmic Capacity of Planar Sets

This module develops Chebyshev numbers `Complex.chebyshevNumber` and logarithmic capacity
`Complex.logCapacity` of subsets of `ℂ`, establishing extremal polynomial attainment, Fekete's
submultiplicative limit theorem, Lipschitz contraction and affine scaling, segment capacity formulas
and the Faber–Fekete–Szegő continuum diameter bound, maximum modulus at infinity off any nonempty
compact set, and the Baker–Graves-Morris polynomial lemniscate capacity formula.

## Main declarations

* `Complex.chebyshevNumber`, `Complex.chebyshevNumber_def`, `Complex.chebyshevNumber_nonneg`,
  `Complex.chebyshevNumber_empty`, `Complex.chebyshevNumber_of_not_isBounded`,
  `Complex.chebyshevNumber_zero`, `Complex.chebyshevNumber_le_of_monic`,
  `Complex.chebyshevNumber_mono`, `Complex.chebyshevNumber_add_le_mul`,
  `Complex.exists_monic_chebyshevPolynomial`.
* `Complex.logCapacity`, `Complex.logCapacity_def`, `Complex.logCapacity_nonneg`,
  `Complex.logCapacity_empty`, `Complex.logCapacity_of_not_isBounded`,
  `Complex.logCapacity_le_chebyshevNumber_rpow`, `Complex.logCapacity_le_of_monic`,
  `Complex.logCapacity_mono`, `Complex.tendsto_chebyshevNumber_rpow_inv`.
* `Complex.logCapacity_of_finite`, `Complex.logCapacity_singleton`,
  `Complex.logCapacity_closedBall`, `Complex.logCapacity_sphere`.
* `Complex.chebyshevNumber_image_le_of_lipschitz`, `Complex.logCapacity_image_le_of_lipschitz`,
  `Complex.logCapacity_image_affine`, `Complex.logCapacity_image_add_left`,
  `Complex.logCapacity_image_mul_left`.
* `Complex.logCapacity_ofReal_Icc_neg_one_one`, `Complex.logCapacity_ofReal_Icc`,
  `Complex.logCapacity_ofReal_Icc_zero_four`, `Complex.logCapacity_segment`,
  `Complex.div_four_diam_le_logCapacity`, `Complex.logCapacity_image_curve_pos`.
* `Complex.norm_lim_cobounded_le_of_continuous_of_differentiableOn_compl`,
  `Complex.isCompact_lemniscate`, `Complex.nonempty_lemniscate`, `Complex.logCapacity_lemniscate`.
* `Complex.not_logCapacity_mono_of_not_isBounded`, `Complex.not_norm_lim_cobounded_le_empty`.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Polynomial Set
open scoped ComplexConjugate Real Topology

namespace Complex

/-! ### Part 1: Chebyshev numbers and extremal polynomial attainment -/

section ChebyshevNumber

private def chebyshevAdmissible (n : ℕ) (A : Set ℂ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r}

private lemma bddBelow_chebyshevAdmissible (n : ℕ) (A : Set ℂ) :
    BddBelow (chebyshevAdmissible n A) := ⟨0, fun _ hr ↦ hr.1⟩

private lemma nonempty_chebyshevAdmissible (n : ℕ) {A : Set ℂ} (hA : IsBounded A) :
    (chebyshevAdmissible n A).Nonempty := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : ℂ)
  refine ⟨(max R 0) ^ n, by positivity, X ^ n, monic_X_pow n, natDegree_X_pow n, fun z hz ↦ ?_⟩
  rw [eval_pow, eval_X, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg z)
    ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)) n

/-- The `n`-th Chebyshev number of a planar set `A : Set ℂ`: when `A` is nonempty and bounded, the
infimum of uniform bounds `r ≥ 0` on `A` achieved by monic complex polynomials of degree `n`, and
`0` otherwise. -/
noncomputable def chebyshevNumber (n : ℕ) (A : Set ℂ) : ℝ := by
  classical
  exact if A.Nonempty ∧ IsBounded A then
    sInf {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r}
  else 0

/-- Definitional formula for `Complex.chebyshevNumber`. -/
theorem chebyshevNumber_def (n : ℕ) (A : Set ℂ) [Decidable (A.Nonempty ∧ IsBounded A)] :
    chebyshevNumber n A = if A.Nonempty ∧ IsBounded A then
      sInf {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r}
    else 0 := by unfold chebyshevNumber; congr

private lemma chebyshevNumber_eq_sInf (n : ℕ) {A : Set ℂ} (hne : A.Nonempty) (hbdd : IsBounded A) :
    chebyshevNumber n A = sInf (chebyshevAdmissible n A) := by
  classical rw [chebyshevNumber_def]; simp [hne, hbdd, chebyshevAdmissible]

/-- Every Chebyshev number is nonnegative. -/
theorem chebyshevNumber_nonneg (n : ℕ) (A : Set ℂ) : 0 ≤ chebyshevNumber n A := by
  classical rw [chebyshevNumber_def]; split_ifs with h
  · exact le_csInf (nonempty_chebyshevAdmissible n h.2) fun _ hr ↦ hr.1
  · exact le_rfl

/-- Every Chebyshev number of the empty set is `0`. -/
@[simp, grind =]
theorem chebyshevNumber_empty (n : ℕ) : chebyshevNumber n (∅ : Set ℂ) = 0 := by
  classical simp [chebyshevNumber_def]

/-- On any unbounded subset of `ℂ`, `Complex.chebyshevNumber` takes the junk value `0`. -/
theorem chebyshevNumber_of_not_isBounded (n : ℕ) {A : Set ℂ} (hA : ¬ IsBounded A) :
    chebyshevNumber n A = 0 := by classical simp [chebyshevNumber_def, hA]

/-- The `0`-th Chebyshev number of any nonempty bounded planar set equals `1`. -/
@[simp, grind =]
theorem chebyshevNumber_zero {A : Set ℂ} (hne : A.Nonempty) (hbdd : IsBounded A) :
    chebyshevNumber 0 A = 1 := by
  rw [chebyshevNumber_eq_sInf 0 hne hbdd]
  refine le_antisymm (csInf_le (bddBelow_chebyshevAdmissible 0 A)
    ⟨zero_le_one, 1, monic_one, natDegree_one, fun _ _ ↦ by simp⟩) ?_
  refine le_csInf (nonempty_chebyshevAdmissible 0 hbdd) fun r ⟨_, P, hPm, hPd, hP⟩ ↦ ?_
  obtain ⟨z₀, hz₀⟩ := hne; simpa [eq_one_of_monic_natDegree_zero hPm hPd] using hP z₀ hz₀

/-- Any monic complex polynomial `P` of degree `n` bounded in modulus by `r ≥ 0` on a bounded set
`A` bounds `chebyshevNumber n A` above by `r`. -/
theorem chebyshevNumber_le_of_monic {n : ℕ} {A : Set ℂ} {P : ℂ[X]} {r : ℝ} (hbdd : IsBounded A)
    (hP : P.Monic) (hdeg : P.natDegree = n) (hr : 0 ≤ r) (hbound : ∀ z ∈ A, ‖P.eval z‖ ≤ r) :
    chebyshevNumber n A ≤ r := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using hr
  · rw [chebyshevNumber_eq_sInf n hne hbdd]
    exact csInf_le (bddBelow_chebyshevAdmissible n A) ⟨hr, P, hP, hdeg, hbound⟩

/-- Monotonicity of `Complex.chebyshevNumber` among subsets of a bounded set. -/
theorem chebyshevNumber_mono {n : ℕ} {A B : Set ℂ} (hAB : A ⊆ B) (hB : IsBounded B) :
    chebyshevNumber n A ≤ chebyshevNumber n B := by
  rcases A.eq_empty_or_nonempty with rfl | hneA
  · simpa using chebyshevNumber_nonneg n B
  · rw [chebyshevNumber_eq_sInf n hneA (hB.subset hAB),
      chebyshevNumber_eq_sInf n (hneA.mono hAB) hB]
    exact csInf_le_csInf (bddBelow_chebyshevAdmissible n A) (nonempty_chebyshevAdmissible n hB)
      fun _ ⟨hr, P, hP, hdeg, hbound⟩ ↦ ⟨hr, P, hP, hdeg, fun z hz ↦ hbound z (hAB hz)⟩

private lemma exists_prod_X_sub_C_of_monic :
    ∀ {n : ℕ} {P : ℂ[X]}, P.Monic → P.natDegree = n →
      ∃ ξ : Fin n → ℂ, P = ∏ i : Fin n, (X - C (ξ i))
  | 0, _, hP, hdeg => ⟨Fin.elim0, by simpa using eq_one_of_monic_natDegree_zero hP hdeg⟩
  | n + 1, P, hP, hdeg => by
    have hdeg_pos : 0 < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero, hdeg]; exact Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hw
    have hmon_w : (X - C w : ℂ[X]).Monic := monic_X_sub_C w
    have hQ_mon : Q.Monic := hmon_w.of_mul_monic_left (hPQ ▸ hP)
    have hQ_deg : Q.natDegree = n := by
      have h1 : P.natDegree = (X - C w).natDegree + Q.natDegree := by
        rw [hPQ, hmon_w.natDegree_mul hQ_mon]
      rw [hdeg, natDegree_X_sub_C] at h1; omega
    obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic hQ_mon hQ_deg
    exact ⟨Fin.snoc ξ w, by rw [Fin.prod_univ_castSucc]; simp [hPQ, mul_comm]⟩

private lemma exists_monic_chebyshevPolynomial_of_isBounded {A : Set ℂ} (hbdd : IsBounded A)
    (hne : A.Nonempty) (n : ℕ) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ chebyshevNumber n A := by
  classical
  have ⟨z₀, _⟩ := hne
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall z₀
  set D : ℝ := max R₀ 0
  have hD_nn : 0 ≤ D := le_max_right R₀ 0
  have hAD : ∀ z ∈ A, ‖z - z₀‖ ≤ D := fun z hz ↦
    (mem_closedBall_iff_norm.mp (hR₀ hz)).trans (le_max_left R₀ 0)
  let τ : ℂ → ℂ := fun w ↦ if ‖w - z₀‖ ≤ 2 * D then w else z₀
  have hτ_mem : ∀ w : ℂ, τ w ∈ closedBall z₀ (2 * D) := fun w ↦ by
    dsimp [τ]; split_ifs with hw
    · exact mem_closedBall_iff_norm.mpr hw
    · simp [hD_nn]
  have hτ_le : ∀ z ∈ A, ∀ w : ℂ, ‖z - τ w‖ ≤ ‖z - w‖ := fun z hz w ↦ by
    dsimp [τ]; split_ifs with hw
    · exact le_rfl
    · push Not at hw
      have hzD := hAD z hz
      have htri : ‖w - z₀‖ ≤ ‖z - w‖ + ‖z - z₀‖ := by
        simpa [norm_sub_rev] using norm_add_le (w - z) (z - z₀)
      linarith
  have hex : ∀ m : ℕ, ∃ ξ : Fin n → ℂ, (∀ i, ξ i ∈ closedBall z₀ (2 * D)) ∧
      ∀ z ∈ A, ‖(∏ i : Fin n, (X - C (ξ i))).eval z‖ ≤ chebyshevNumber n A + 1 / (m + 1 : ℝ) := by
    intro m
    have hlt : sInf (chebyshevAdmissible n A) < chebyshevNumber n A + 1 / (m + 1 : ℝ) := by
      rw [← chebyshevNumber_eq_sInf n hne hbdd]
      linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity]
    obtain ⟨r, ⟨-, P, hPm, hPdeg, hPb⟩, hr_lt⟩ :=
      exists_lt_of_csInf_lt (nonempty_chebyshevAdmissible n hbdd) hlt
    obtain ⟨ζ, rfl⟩ := exists_prod_X_sub_C_of_monic hPm hPdeg
    refine ⟨fun i ↦ τ (ζ i), fun i ↦ hτ_mem (ζ i), fun z hz ↦ ?_⟩
    calc
      ‖(∏ i : Fin n, (X - C (τ (ζ i)))).eval z‖ = ∏ i : Fin n, ‖z - τ (ζ i)‖ := by
        simp [eval_prod, norm_prod]
      _ ≤ ∏ i : Fin n, ‖z - ζ i‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hτ_le z hz (ζ i)
      _ = ‖(∏ i : Fin n, (X - C (ζ i))).eval z‖ := by simp [eval_prod, norm_prod]
      _ ≤ chebyshevNumber n A + 1 / (m + 1 : ℝ) := (hPb z hz).trans hr_lt.le
  choose ξ hξ_mem hξ_bound using hex
  have hcomp_pi : IsCompact (Set.univ.pi fun _ : Fin n ↦ closedBall z₀ (2 * D)) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall z₀ (2 * D)
  obtain ⟨ξ₀, -, φ, hφ_mono, hφ_lim⟩ := hcomp_pi.tendsto_subseq fun m i _ ↦ hξ_mem m i
  refine ⟨∏ i : Fin n, (X - C (ξ₀ i)),
    monic_prod_of_monic Finset.univ (fun i : Fin n ↦ X - C (ξ₀ i)) fun i _ ↦ monic_X_sub_C (ξ₀ i),
    ?_, fun z hz ↦ ?_⟩
  · rw [natDegree_prod_of_monic Finset.univ (fun i : Fin n ↦ X - C (ξ₀ i))
      fun i _ ↦ monic_X_sub_C (ξ₀ i)]; simp
  · have hcont : Continuous (fun ζ : Fin n → ℂ ↦ ‖∏ i : Fin n, (z - ζ i)‖) := by fun_prop
    have hlhs : Tendsto (fun m ↦ ‖(∏ i : Fin n, (X - C (ξ (φ m) i))).eval z‖) atTop
        (𝓝 ‖(∏ i : Fin n, (X - C (ξ₀ i))).eval z‖) := by
      simp_rw [eval_prod, eval_sub, eval_X, eval_C]; exact (hcont.tendsto ξ₀).comp hφ_lim
    have hrhs : Tendsto (fun m : ℕ ↦ chebyshevNumber n A + 1 / ((φ m : ℝ) + 1)) atTop
        (𝓝 (chebyshevNumber n A)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun m ↦ hξ_bound (φ m) z hz)

/-- **Compact attainment of extremal Chebyshev polynomials**: for every nonempty compact set
`K ⊆ ℂ` and every `n : ℕ`, there exists a monic complex polynomial `P` of degree `n` satisfying
`‖P.eval z‖ ≤ chebyshevNumber n K` for all `z ∈ K`. -/
theorem exists_monic_chebyshevPolynomial {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ K, ‖P.eval z‖ ≤ chebyshevNumber n K :=
  exists_monic_chebyshevPolynomial_of_isBounded hK.isBounded hne n

/-- Submultiplicativity of `Complex.chebyshevNumber`: on any bounded set `A ⊆ ℂ`,
`chebyshevNumber (m + n) A ≤ chebyshevNumber m A * chebyshevNumber n A`. -/
theorem chebyshevNumber_add_le_mul (m n : ℕ) {A : Set ℂ} (hA : IsBounded A) :
    chebyshevNumber (m + n) A ≤ chebyshevNumber m A * chebyshevNumber n A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨P, hPm, hPd, hPb⟩ := exists_monic_chebyshevPolynomial_of_isBounded hA hne m
    obtain ⟨Q, hQm, hQd, hQb⟩ := exists_monic_chebyshevPolynomial_of_isBounded hA hne n
    refine chebyshevNumber_le_of_monic hA (hPm.mul hQm) (by rw [hPm.natDegree_mul hQm, hPd, hQd])
      (mul_nonneg (chebyshevNumber_nonneg m A) (chebyshevNumber_nonneg n A)) fun z hz ↦ ?_
    rw [eval_mul, norm_mul]
    exact mul_le_mul (hPb z hz) (hQb z hz) (norm_nonneg _) (chebyshevNumber_nonneg m A)

end ChebyshevNumber

/-! ### Part 2: Logarithmic capacity and Fekete's limit theorem -/

section LogCapacity

/-- The logarithmic capacity (Chebyshev constant) of a planar set `A : Set ℂ`, defined on bounded
sets as `⨅ n : ℕ, (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹)` and `0` on unbounded
sets. -/
noncomputable def logCapacity (A : Set ℂ) : ℝ := by
  classical
  exact if IsBounded A then ⨅ n : ℕ, (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹) else 0

/-- Definitional formula for `Complex.logCapacity`. -/
theorem logCapacity_def (A : Set ℂ) [Decidable (IsBounded A)] :
    logCapacity A =
      if IsBounded A then ⨅ n : ℕ, (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹) else 0 := by
  unfold logCapacity; congr

private lemma logCapacity_of_isBounded {A : Set ℂ} (hA : IsBounded A) :
    logCapacity A = ⨅ n : ℕ, (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
  classical rw [logCapacity_def]; simp [hA]

private lemma bddBelow_range_chebyshevNumber_rpow (A : Set ℂ) :
    BddBelow (range fun n : ℕ ↦ (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (chebyshevNumber_nonneg _ _) _⟩

/-- Logarithmic capacity is always nonnegative. -/
theorem logCapacity_nonneg (A : Set ℂ) : 0 ≤ logCapacity A := by
  classical rw [logCapacity_def]; split_ifs
  · exact le_ciInf fun n ↦ Real.rpow_nonneg (chebyshevNumber_nonneg _ _) _
  · exact le_rfl

/-- The logarithmic capacity of the empty set is `0`. -/
@[simp, grind =]
theorem logCapacity_empty : logCapacity (∅ : Set ℂ) = 0 := by
  rw [logCapacity_of_isBounded isBounded_empty]
  have h0 : ∀ n : ℕ, (chebyshevNumber (n + 1) (∅ : Set ℂ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) = 0 :=
    fun n ↦ by rw [chebyshevNumber_empty, Real.zero_rpow (by positivity)]
  simp_rw [h0, ciInf_const]

/-- On any unbounded subset of `ℂ`, `Complex.logCapacity` takes the junk value `0`. -/
theorem logCapacity_of_not_isBounded {A : Set ℂ} (hA : ¬ IsBounded A) : logCapacity A = 0 := by
  classical simp [logCapacity_def, hA]

/-- For every bounded set `A ⊆ ℂ` and every `n ≥ 1`,
`logCapacity A ≤ (chebyshevNumber n A) ^ ((n : ℝ)⁻¹)`. -/
theorem logCapacity_le_chebyshevNumber_rpow {A : Set ℂ} (hbdd : IsBounded A) {n : ℕ}
    (hn : 1 ≤ n) : logCapacity A ≤ (chebyshevNumber n A) ^ ((n : ℝ)⁻¹) := by
  rw [logCapacity_of_isBounded hbdd]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ciInf_le (bddBelow_range_chebyshevNumber_rpow A) k

/-- Any monic complex polynomial `P` of positive degree bounded in modulus by `r ≥ 0` on a bounded
set `A` yields the capacity upper bound `logCapacity A ≤ r ^ ((P.natDegree : ℝ)⁻¹)`. -/
theorem logCapacity_le_of_monic {A : Set ℂ} {P : ℂ[X]} {r : ℝ} (hbdd : IsBounded A)
    (hP : P.Monic) (hdeg : 1 ≤ P.natDegree) (hr : 0 ≤ r) (hbound : ∀ z ∈ A, ‖P.eval z‖ ≤ r) :
    logCapacity A ≤ r ^ ((P.natDegree : ℝ)⁻¹) :=
  (logCapacity_le_chebyshevNumber_rpow hbdd hdeg).trans
    (Real.rpow_le_rpow (chebyshevNumber_nonneg _ _)
      (chebyshevNumber_le_of_monic hbdd hP rfl hr hbound) (by positivity))

/-- Monotonicity of `Complex.logCapacity` among subsets of a bounded set. -/
theorem logCapacity_mono {A B : Set ℂ} (hAB : A ⊆ B) (hB : IsBounded B) :
    logCapacity A ≤ logCapacity B := by
  rw [logCapacity_of_isBounded (hB.subset hAB), logCapacity_of_isBounded hB]
  exact ciInf_mono (bddBelow_range_chebyshevNumber_rpow A) fun n ↦
    Real.rpow_le_rpow (chebyshevNumber_nonneg _ _) (chebyshevNumber_mono hAB hB) (by positivity)

/-- **Fekete's limit theorem for Chebyshev numbers**: for every bounded set `A ⊆ ℂ`, the sequence
`(chebyshevNumber (n + 1) A) ^ ((n + 1)⁻¹)` converges as `n → ∞` to `logCapacity A`. -/
theorem tendsto_chebyshevNumber_rpow_inv {A : Set ℂ} (hA : IsBounded A) :
    Tendsto (fun n : ℕ ↦ (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (logCapacity A)) := by
  have hsub : Submultiplicative (fun n : ℕ ↦ chebyshevNumber n A) :=
    fun m n ↦ chebyshevNumber_add_le_mul m n hA
  have hlim := (hsub.tendsto_lim fun n ↦ chebyshevNumber_nonneg n A).comp (tendsto_add_atTop_nat 1)
  have heq : hsub.lim = logCapacity A := by
    rw [Submultiplicative.lim, logCapacity_of_isBounded hA, ← sInf_range]
    congr 1; ext x; constructor
    · rintro ⟨k, hk, rfl⟩; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨n + 1, Nat.le_add_left 1 n, rfl⟩
  rwa [heq] at hlim

end LogCapacity

/-! ### Part 3: Finite sets, closed discs, and circles -/

section FiniteDiscSphere

/-- Every finite subset of `ℂ` has logarithmic capacity `0`. -/
theorem logCapacity_of_finite {A : Set ℂ} (hA : A.Finite) : logCapacity A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact logCapacity_empty
  · classical
    let S : Finset ℂ := hA.toFinset
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne)
    let P : ℂ[X] := ∏ w ∈ S, (X - C w)
    have hPmon : P.Monic := monic_prod_of_monic S (fun w ↦ X - C w) fun w _ ↦ monic_X_sub_C w
    have hPdeg : P.natDegree = S.card := by
      rw [natDegree_prod_of_monic S (fun w ↦ X - C w) fun w _ ↦ monic_X_sub_C w]; simp
    have hle : logCapacity A ≤ 0 ^ ((P.natDegree : ℝ)⁻¹) :=
      logCapacity_le_of_monic hA.isBounded hPmon (hPdeg ▸ hS_pos) le_rfl fun z hz ↦ by
        rw [eval_prod, Finset.prod_eq_zero (hA.mem_toFinset.mpr hz) (by simp), norm_zero]
    have hdeg_pos : (0 : ℝ) < (P.natDegree : ℝ)⁻¹ := by rw [hPdeg]; positivity
    rw [Real.zero_rpow hdeg_pos.ne'] at hle
    exact le_antisymm hle (logCapacity_nonneg A)

/-- Every singleton in `ℂ` has logarithmic capacity `0`. -/
@[simp, grind =]
theorem logCapacity_singleton (z : ℂ) : logCapacity ({z} : Set ℂ) = 0 :=
  logCapacity_of_finite (finite_singleton z)

/-- The logarithmic capacity of a circle `Metric.sphere z₀ r` (`0 < r`) equals `r`. -/
theorem logCapacity_sphere (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    logCapacity (Metric.sphere z₀ r) = r := by
  have hne : (Metric.sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  refine le_antisymm ?_ ?_
  · simpa using logCapacity_le_of_monic isBounded_sphere (monic_X_sub_C z₀) (by simp) hr.le
      fun z hz ↦ by simpa using (mem_sphere_iff_norm.mp hz).le
  · rw [logCapacity_of_isBounded isBounded_sphere]
    refine le_ciInf fun m ↦ ?_
    obtain ⟨P, hPmon, hPdeg, hPs⟩ :=
      exists_monic_chebyshevPolynomial (isCompact_sphere z₀ r) hne (m + 1)
    obtain ⟨w, hw, hle⟩ := exists_mem_sphere_pow_le_norm_eval_of_monic hPmon z₀ hr
    have hcheb : r ^ (m + 1) ≤ chebyshevNumber (m + 1) (Metric.sphere z₀ r) :=
      (hPdeg ▸ hle).trans (hPs w hw)
    exact (Real.pow_rpow_inv_natCast hr.le (Nat.succ_ne_zero m)).symm.trans_le
      (Real.rpow_le_rpow (by positivity) hcheb (by positivity))

/-- The logarithmic capacity of a closed disc `Metric.closedBall z₀ r` (`0 ≤ r`) equals `r`. -/
theorem logCapacity_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    logCapacity (Metric.closedBall z₀ r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · refine le_antisymm ?_ ((logCapacity_sphere z₀ hr_pos).symm.trans_le
      (logCapacity_mono sphere_subset_closedBall isBounded_closedBall))
    simpa using logCapacity_le_of_monic isBounded_closedBall (monic_X_sub_C z₀) (by simp) hr
      fun z hz ↦ by simpa using mem_closedBall_iff_norm.mp hz

end FiniteDiscSphere

/-! ### Part 4: Lipschitz contraction and affine scaling -/

section LipschitzAffine

/-- **Lipschitz contraction of Chebyshev numbers**: if `f : ℂ → ℂ` is `L`-Lipschitz (`0 ≤ L`) and
`A ⊆ ℂ` is bounded, then `chebyshevNumber n (f '' A) ≤ L ^ n * chebyshevNumber n A`. -/
theorem chebyshevNumber_image_le_of_lipschitz {f : ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z w : ℂ, ‖f z - f w‖ ≤ L * ‖z - w‖) (n : ℕ) {A : Set ℂ} (hA : IsBounded A) :
    chebyshevNumber n (f '' A) ≤ L ^ n * chebyshevNumber n A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hfA : IsBounded (f '' A) :=
      ((lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩)).mpr hf).isBounded_image hA
    obtain ⟨P, hPmon, hPdeg, hPb⟩ := exists_monic_chebyshevPolynomial_of_isBounded hA hne n
    obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic hPmon hPdeg
    refine chebyshevNumber_le_of_monic hfA
      (monic_prod_of_monic Finset.univ (fun i : Fin n ↦ X - C (f (ξ i)))
        fun i _ ↦ monic_X_sub_C (f (ξ i))) ?_
      (mul_nonneg (pow_nonneg hL n) (chebyshevNumber_nonneg n A)) ?_
    · rw [natDegree_prod_of_monic Finset.univ (fun i : Fin n ↦ X - C (f (ξ i)))
        fun i _ ↦ monic_X_sub_C (f (ξ i))]; simp
    · rintro _ ⟨z, hz, rfl⟩
      calc
        ‖(∏ i : Fin n, (X - C (f (ξ i)))).eval (f z)‖
            = ∏ i : Fin n, ‖f z - f (ξ i)‖ := by simp [eval_prod, norm_prod]
        _ ≤ ∏ i : Fin n, (L * ‖z - ξ i‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hf z (ξ i)
        _ = L ^ n * ∏ i : Fin n, ‖z - ξ i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = L ^ n * ‖(∏ i : Fin n, (X - C (ξ i))).eval z‖ := by simp [eval_prod, norm_prod]
        _ ≤ L ^ n * chebyshevNumber n A := mul_le_mul_of_nonneg_left (hPb z hz) (pow_nonneg hL n)

/-- **Lipschitz contraction of logarithmic capacity**: if `f : ℂ → ℂ` is `L`-Lipschitz (`0 ≤ L`)
and `A ⊆ ℂ` is bounded, then `logCapacity (f '' A) ≤ L * logCapacity A`. -/
theorem logCapacity_image_le_of_lipschitz {f : ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z w : ℂ, ‖f z - f w‖ ≤ L * ‖z - w‖) {A : Set ℂ} (hA : IsBounded A) :
    logCapacity (f '' A) ≤ L * logCapacity A := by
  have hfA : IsBounded (f '' A) :=
    ((lipschitzWith_iff_norm_sub_le (C := ⟨L, hL⟩)).mpr hf).isBounded_image hA
  refine le_of_tendsto_of_tendsto (tendsto_chebyshevNumber_rpow_inv hfA)
    ((tendsto_chebyshevNumber_rpow_inv hA).const_mul L) (Eventually.of_forall fun n ↦ ?_)
  calc
    (chebyshevNumber (n + 1) (f '' A)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
        ≤ (L ^ (n + 1) * chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (chebyshevNumber_nonneg _ _)
        (chebyshevNumber_image_le_of_lipschitz hL hf (n + 1) hA) (by positivity)
    _ = L * (chebyshevNumber (n + 1) A) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Real.mul_rpow (pow_nonneg hL _) (chebyshevNumber_nonneg _ _),
        Real.pow_rpow_inv_natCast hL (Nat.succ_ne_zero n)]

/-- **Affine scaling of logarithmic capacity**: for any `a b : ℂ` and bounded `A ⊆ ℂ`,
`logCapacity ((fun z ↦ a * z + b) '' A) = ‖a‖ * logCapacity A`. -/
theorem logCapacity_image_affine (a b : ℂ) {A : Set ℂ} (hA : IsBounded A) :
    logCapacity ((fun z ↦ a * z + b) '' A) = ‖a‖ * logCapacity A := by
  have hLip_fwd : ∀ z w : ℂ, ‖(a * z + b) - (a * w + b)‖ ≤ ‖a‖ * ‖z - w‖ := fun z w ↦
    le_of_eq (by rw [show (a * z + b) - (a * w + b) = a * (z - w) by ring, norm_mul])
  have hle : logCapacity ((fun z ↦ a * z + b) '' A) ≤ ‖a‖ * logCapacity A :=
    logCapacity_image_le_of_lipschitz (norm_nonneg a) hLip_fwd hA
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, zero_add, norm_zero]
    exact le_antisymm (by simpa using hle) (logCapacity_nonneg _)
  · refine le_antisymm hle ?_
    have hfA : IsBounded ((fun z ↦ a * z + b) '' A) :=
      ((lipschitzWith_iff_norm_sub_le (C := ⟨‖a‖, norm_nonneg a⟩)).mpr hLip_fwd).isBounded_image hA
    have hLip_inv : ∀ z w : ℂ, ‖a⁻¹ * (z - b) - a⁻¹ * (w - b)‖ ≤ ‖a‖⁻¹ * ‖z - w‖ := fun z w ↦
      le_of_eq (by rw [show a⁻¹ * (z - b) - a⁻¹ * (w - b) = a⁻¹ * (z - w) by ring,
        norm_mul, norm_inv])
    have himg : (fun y ↦ a⁻¹ * (y - b)) '' ((fun z ↦ a * z + b) '' A) = A := by
      ext z; simp only [mem_image]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; convert hw using 1; field_simp [ha]; ring
      · exact fun hz ↦ ⟨a * z + b, ⟨z, hz, rfl⟩, by field_simp [ha]; ring⟩
    have hinv := logCapacity_image_le_of_lipschitz (inv_nonneg.mpr (norm_nonneg a)) hLip_inv hfA
    rw [himg] at hinv; exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mp hinv

/-- Translation invariance of logarithmic capacity on bounded sets. -/
theorem logCapacity_image_add_left (b : ℂ) {A : Set ℂ} (hA : IsBounded A) :
    logCapacity ((b + ·) '' A) = logCapacity A := by
  have heq : (b + ·) '' A = (fun z ↦ 1 * z + b) '' A := by ext w; simp [add_comm]
  rw [heq, logCapacity_image_affine 1 b hA, norm_one, one_mul]

/-- Multiplicative scaling of logarithmic capacity on bounded sets. -/
theorem logCapacity_image_mul_left (a : ℂ) {A : Set ℂ} (hA : IsBounded A) :
    logCapacity ((a * ·) '' A) = ‖a‖ * logCapacity A := by
  simpa using logCapacity_image_affine a 0 hA

end LipschitzAffine

/-! ### Part 5: Segment capacity and the Faber–Fekete–Szegő continuum lower bound -/

section SegmentContinuum

/-- The logarithmic capacity of the unit real interval `[-1, 1] ⊆ ℂ` equals `1 / 2`. -/
theorem logCapacity_ofReal_Icc_neg_one_one :
    logCapacity (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) = 1 / 2 := by
  set I : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  have hI_comp : IsCompact I := isCompact_Icc.image continuous_ofReal
  have hI_bdd : IsBounded I := hI_comp.isBounded
  have hI_ne : I.Nonempty := ⟨0, 0, by norm_num, ofReal_zero⟩
  refine le_antisymm ?_ ?_
  · have hbound_m : ∀ m : ℕ, logCapacity I ≤ ((1 / 2 : ℝ) ^ m) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      intro m
      let P : ℂ[X] := Polynomial.C ((2⁻¹ : ℂ) ^ m) * Polynomial.Chebyshev.T ℂ (m + 1 : ℕ)
      have hc_ne : ((2⁻¹ : ℂ) ^ m) ≠ 0 := pow_ne_zero m (inv_ne_zero two_ne_zero)
      have hT_deg : (Polynomial.Chebyshev.T ℂ (m + 1 : ℕ)).natDegree = m + 1 := by
        rw [Polynomial.Chebyshev.natDegree_T]; omega
      have hT_lc : (Polynomial.Chebyshev.T ℂ (m + 1 : ℕ)).leadingCoeff = 2 ^ m := by
        rw [Polynomial.Chebyshev.leadingCoeff_T]
        have hsub : ((m + 1 : ℕ) : ℤ).natAbs - 1 = m := by omega
        rw [hsub]
      have hP_deg : P.natDegree = m + 1 := by rw [natDegree_C_mul hc_ne, hT_deg]
      have hP_mon : P.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, hT_lc, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow]
      have hle := logCapacity_le_of_monic hI_bdd hP_mon (by omega)
        (show 0 ≤ (1 / 2 : ℝ) ^ m by positivity) ?_
      · rwa [hP_deg] at hle
      · rintro _ ⟨x, hx, rfl⟩
        have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
        have heval : (Polynomial.Chebyshev.T ℂ (m + 1 : ℕ)).eval (x : ℂ) =
            ((Real.cos ((m + 1 : ℕ) * Real.arccos x) : ℝ) : ℂ) := by
          conv_lhs => rw [← hcos]
          rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.T_real_cos]
          push_cast; rfl
        rw [eval_mul, eval_C, norm_mul, norm_pow, norm_inv, norm_ofNat, heval, norm_real,
          Real.norm_eq_abs, one_div]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hexp : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1; exact h1.congr fun m ↦ by push_cast; field_simp; ring
    have hrhs : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) ^ (((m + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (1 / 2)) := by
      have h0 := (Real.continuousAt_const_rpow (a := (1 / 2 : ℝ)) (by norm_num)).tendsto.comp hexp
      rw [Real.rpow_one] at h0
      exact h0.congr fun m ↦ by dsimp; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact ge_of_tendsto hrhs (Eventually.of_forall hbound_m)
  · rw [logCapacity_of_isBounded hI_bdd]
    refine le_ciInf fun m ↦ ?_
    set n := m + 1
    obtain ⟨P, hPmon, hPdeg, hPr⟩ := exists_monic_chebyshevPolynomial hI_comp hI_ne n
    let term : ℕ → ℂ[X] := fun k ↦ C (P.coeff k * (2⁻¹ : ℂ) ^ k) * X ^ (n - k) * (X ^ 2 + 1) ^ k
    let Q : ℂ[X] := ∑ k ∈ Finset.range (n + 1), term k
    have hX2_mon : (X ^ 2 + 1 : ℂ[X]).Monic := (monic_X_pow 2).add_of_left (by simp)
    have hX2_deg : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    have htop : term n = C ((2⁻¹ : ℂ) ^ n) * (X ^ 2 + 1) ^ n := by
      have hPn : P.coeff n = 1 := by rw [← hPdeg, coeff_natDegree, hPmon.leadingCoeff]
      simp [term, hPn]
    have hc_ne : ((2⁻¹ : ℂ) ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero two_ne_zero)
    have htop_deg : (term n).natDegree = 2 * n := by
      rw [htop, natDegree_C_mul hc_ne, natDegree_pow, hX2_deg]; ring
    have hlow_lt : (∑ k ∈ Finset.range n, term k).degree < (term n).degree := by
      refine degree_lt_degree ?_
      rw [htop_deg]
      refine (natDegree_sum_le_of_forall_le (Finset.range n) term fun k hk ↦ ?_).trans_lt
        (by omega : 2 * n - 1 < 2 * n)
      have hkn : k < n := Finset.mem_range.mp hk
      have h1 : (term k).natDegree ≤ (C (P.coeff k * (2⁻¹ : ℂ) ^ k) * X ^ (n - k)).natDegree +
          ((X ^ 2 + 1 : ℂ[X]) ^ k).natDegree := natDegree_mul_le
      have h2 : (C (P.coeff k * (2⁻¹ : ℂ) ^ k) * X ^ (n - k)).natDegree ≤ n - k :=
        natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
      have h3 : ((X ^ 2 + 1 : ℂ[X]) ^ k).natDegree = 2 * k := by rw [natDegree_pow, hX2_deg]; ring
      omega
    have hQ_lc : Q.leadingCoeff = (2⁻¹ : ℂ) ^ n := by
      rw [show Q = (∑ k ∈ Finset.range n, term k) + term n from Finset.sum_range_succ term n,
        leadingCoeff_add_of_degree_lt hlow_lt, htop, leadingCoeff_mul, leadingCoeff_C,
        (hX2_mon.pow n).leadingCoeff, mul_one]
    obtain ⟨w, hw, hmax⟩ := exists_mem_sphere_norm_leadingCoeff_mul_pow_le_norm_eval Q 0 zero_lt_one
    have hw_norm : ‖w‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw
    have hw_ident : w ^ 2 + 1 = 2 * w * (w.re : ℂ) := by
      have hconj : w * conj w = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, hw_norm, one_pow, ofReal_one]
      rw [show w ^ 2 + 1 = w * (w + conj w) by rw [mul_add, sq, hconj], add_conj]; push_cast; ring
    have hQ_eval : Q.eval w = w ^ n * P.eval (w.re : ℂ) := by
      rw [← coe_evalRingHom, map_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg.le),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [coe_evalRingHom, term, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one,
        hw_ident]
      have hcancel : (2⁻¹ : ℂ) ^ k * (2 * w * (w.re : ℂ)) ^ k = w ^ k * (w.re : ℂ) ^ k := by
        rw [← mul_pow, ← mul_pow, show (2⁻¹ : ℂ) * (2 * w * (w.re : ℂ)) =
          ((2⁻¹ : ℂ) * 2) * (w * (w.re : ℂ)) by ring, inv_mul_cancel₀ two_ne_zero, one_mul]
      calc
        P.coeff k * (2⁻¹ : ℂ) ^ k * w ^ (n - k) * (2 * w * (w.re : ℂ)) ^ k
            = P.coeff k * w ^ (n - k) * ((2⁻¹ : ℂ) ^ k * (2 * w * (w.re : ℂ)) ^ k) := by ring
        _ = P.coeff k * (w ^ (n - k) * w ^ k) * (w.re : ℂ) ^ k := by rw [hcancel]; ring
        _ = w ^ n * (P.coeff k * (w.re : ℂ) ^ k) := by
          rw [← pow_add, Nat.sub_add_cancel hkle]; ring
    have hcheb : (1 / 2 : ℝ) ^ n ≤ chebyshevNumber n I := by
      calc
        (1 / 2 : ℝ) ^ n = ‖Q.leadingCoeff‖ * 1 ^ Q.natDegree := by
          rw [hQ_lc, norm_pow, norm_inv, norm_ofNat, one_pow, mul_one, one_div]
        _ ≤ ‖Q.eval w‖ := hmax
        _ = ‖P.eval (w.re : ℂ)‖ := by rw [hQ_eval, norm_mul, norm_pow, hw_norm, one_pow, one_mul]
        _ ≤ chebyshevNumber n I :=
          hPr (w.re : ℂ) ⟨w.re, abs_le.mp ((abs_re_le_norm w).trans_eq hw_norm), rfl⟩
    exact (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm.trans_le
      (Real.rpow_le_rpow (by positivity) hcheb (by positivity))

/-- The logarithmic capacity of any real compact interval `[a, b] ⊆ ℂ` (`a ≤ b`) equals
`(b - a) / 4`. -/
theorem logCapacity_ofReal_Icc {a b : ℝ} (hab : a ≤ b) :
    logCapacity (Complex.ofReal '' Set.Icc a b) = (b - a) / 4 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have himg : Complex.ofReal '' Set.Icc a b =
        (fun z : ℂ ↦ (((b - a) / 2 : ℝ) : ℂ) * z + (((a + b) / 2 : ℝ) : ℂ)) ''
          (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := by
      ext z; simp only [mem_image]; constructor
      · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
        have hba : 0 < b - a := sub_pos.mpr hlt
        refine ⟨(((2 * x - (a + b)) / (b - a) : ℝ) : ℂ),
          ⟨(2 * x - (a + b)) / (b - a), ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · rw [le_div_iff₀ hba]; linarith
        · rw [div_le_iff₀ hba]; linarith
        · norm_cast; field_simp [hba.ne']; ring
      · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
        exact ⟨(b - a) / 2 * t + (a + b) / 2, ⟨by nlinarith, by nlinarith⟩, by norm_cast⟩
    have hbdd : IsBounded (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
      (isCompact_Icc.image continuous_ofReal).isBounded
    rw [himg, logCapacity_image_affine _ _ hbdd, logCapacity_ofReal_Icc_neg_one_one,
      norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ (b - a) / 2)]; ring

/-- The logarithmic capacity of the real interval `[0, 4] ⊆ ℂ` equals `1`. -/
@[simp, grind =]
theorem logCapacity_ofReal_Icc_zero_four :
    logCapacity (Complex.ofReal '' Set.Icc (0 : ℝ) 4) = 1 := by
  rw [logCapacity_ofReal_Icc (by norm_num)]; norm_num

/-- The logarithmic capacity of any Euclidean segment `segment ℝ z₁ z₂` in `ℂ` equals
`‖z₂ - z₁‖ / 4`. -/
theorem logCapacity_segment (z₁ z₂ : ℂ) :
    logCapacity (segment ℝ z₁ z₂) = ‖z₂ - z₁‖ / 4 := by
  have hseg : segment ℝ z₁ z₂ =
      (fun w : ℂ ↦ (z₂ - z₁) * w + z₁) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1) := by
    rw [segment_eq_image]; ext z; simp only [mem_image]; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : ℂ), ⟨t, ht, rfl⟩, by rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
  have hbdd : IsBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image continuous_ofReal).isBounded
  rw [hseg, logCapacity_image_affine (z₂ - z₁) z₁ hbdd, logCapacity_ofReal_Icc zero_le_one]; ring

/-- **Faber–Fekete–Szegő continuum capacity lower bound**: for every bounded connected set
`C ⊆ ℂ`, `Metric.diam C / 4 ≤ logCapacity C`. -/
theorem div_four_diam_le_logCapacity {C : Set ℂ} (hC : IsConnected C) (hbdd : IsBounded C) :
    Metric.diam C / 4 ≤ logCapacity C := by
  have hcap_nn : 0 ≤ 4 * logCapacity C := mul_nonneg (by positivity) (logCapacity_nonneg C)
  suffices hdiam : Metric.diam C ≤ 4 * logCapacity C by linarith
  refine Metric.diam_le_of_forall_dist_le hcap_nn fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [dist_comm, dist_eq_norm]
  rcases eq_or_ne z₂ z₁ with rfl | hne
  · simpa using hcap_nn
  · set d : ℝ := ‖z₂ - z₁‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let φ : ℂ → ℝ := fun z ↦ ((z - z₁) * conj (z₂ - z₁)).re / d
    have hφ_cont : Continuous φ := by fun_prop
    have hLip : ∀ z w : ℂ, ‖(φ z : ℂ) - (φ w : ℂ)‖ ≤ 1 * ‖z - w‖ := fun z w ↦ by
      have hsub : φ z - φ w = ((z - w) * conj (z₂ - z₁)).re / d := by
        dsimp [φ]; rw [← sub_div, ← sub_re, ← sub_mul]; congr 3; ring
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, hsub, abs_div, abs_of_pos hd_pos, one_mul]
      exact (div_le_div_of_nonneg_right (abs_re_le_norm _) hd_pos.le).trans_eq
        (by rw [norm_mul, RCLike.norm_conj]; exact mul_div_cancel_right₀ _ hd_pos.ne')
    have h0_mem : (0 : ℝ) ∈ φ '' C := ⟨z₁, hz₁, by simp [φ]⟩
    have hd_mem : d ∈ φ '' C := ⟨z₂, hz₂, by
      dsimp [φ]; rw [mul_conj, normSq_eq_norm_sq, ofReal_re]
      change d ^ 2 / d = d; field_simp [hd_pos.ne']⟩
    have hIcc : Set.Icc 0 d ⊆ φ '' C :=
      (hC.isPreconnected.image φ hφ_cont.continuousOn).Icc_subset h0_mem hd_mem
    have himg_sub : Complex.ofReal '' Set.Icc 0 d ⊆ (fun z ↦ (φ z : ℂ)) '' C := by
      rintro _ ⟨t, ht, rfl⟩; obtain ⟨z, hz, rfl⟩ := hIcc ht; exact ⟨z, hz, rfl⟩
    have hfC_bdd : IsBounded ((fun z ↦ (φ z : ℂ)) '' C) :=
      ((lipschitzWith_iff_norm_sub_le (C := 1)).mpr hLip).isBounded_image hbdd
    have hcap : d / 4 ≤ logCapacity C := by
      calc
        d / 4 = logCapacity (Complex.ofReal '' Set.Icc 0 d) := by
          rw [logCapacity_ofReal_Icc hd_pos.le, sub_zero]
        _ ≤ logCapacity ((fun z ↦ (φ z : ℂ)) '' C) := logCapacity_mono himg_sub hfC_bdd
        _ ≤ 1 * logCapacity C := logCapacity_image_le_of_lipschitz zero_le_one hLip hbdd
        _ = logCapacity C := one_mul _
    linarith

/-- Any continuous curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) with distinct endpoints `γ a ≠ γ b` has
strictly positive logarithmic capacity. -/
theorem logCapacity_image_curve_pos {a b : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hne : γ a ≠ γ b) :
    0 < logCapacity (γ '' Set.Icc a b) := by
  have hC_comp : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hγ
  have hpos : 0 < dist (γ a) (γ b) := dist_pos.mpr hne
  have hle_diam : dist (γ a) (γ b) ≤ Metric.diam (γ '' Set.Icc a b) :=
    Metric.dist_le_diam_of_mem hC_comp.isBounded
      ⟨a, left_mem_Icc.mpr hab, rfl⟩ ⟨b, right_mem_Icc.mpr hab, rfl⟩
  have hcap := div_four_diam_le_logCapacity ((isConnected_Icc hab).image γ hγ) hC_comp.isBounded
  linarith

end SegmentContinuum

/-! ### Part 6: Maximum modulus at infinity and Baker–Graves-Morris lemniscate capacity -/

section Lemniscate

private lemma norm_lim_cobounded_le_of_frontier_le {W : Set ℂ} {h : ℂ → ℂ} {z₀ c : ℂ}
    {δ B : ℝ} (hW_open : IsOpen W) (hWc_bdd : IsBounded Wᶜ) (hδ : 0 < δ)
    (hdisj : Disjoint (Metric.ball z₀ δ) W) (hh : DiffContOnCl ℂ h W)
    (hlim : Tendsto h (cobounded ℂ) (𝓝 c)) (hfront : ∀ w ∈ frontier W, ‖h w‖ ≤ B) :
    ‖c‖ ≤ B := by
  classical
  let V : Set ℂ := insert 0 {u : ℂ | u ≠ 0 ∧ z₀ + u⁻¹ ∈ W}
  let F : ℂ → ℂ := fun u ↦ if u = 0 then c else h (z₀ + u⁻¹)
  have h0V : (0 : ℂ) ∈ V := mem_insert 0 _
  have hV_bdd : IsBounded V := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹)).subset fun u hu ↦ ?_
    rw [mem_closedBall_zero_iff]
    rcases hu with rfl | ⟨hu_ne, huW⟩
    · simp [inv_nonneg.mpr hδ.le]
    · exact (le_inv_comm₀ hδ (norm_pos_iff.mpr hu_ne)).mp
        (by simpa [mem_ball, dist_eq_norm] using disjoint_right.mp hdisj huW)
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]; intro u hu
    rcases hu with rfl | ⟨hu_ne, huW⟩
    · obtain ⟨R₀, hR₀⟩ := hWc_bdd.subset_closedBall z₀
      set R := max R₀ 1
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.mpr hR_pos)) fun v hv ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv_ne
      · exact h0V
      · refine Or.inr ⟨hv_ne, by_contra fun hnotW ↦ ?_⟩
        have hv_lt : ‖v‖ < R⁻¹ := by simpa [mem_ball_zero_iff] using hv
        have hgt : R < ‖(z₀ + v⁻¹) - z₀‖ := by
          simpa using (lt_inv_comm₀ (norm_pos_iff.mpr hv_ne) hR_pos).mp hv_lt
        exact not_lt_of_ge ((mem_closedBall_iff_norm.mp (hR₀ hnotW)).trans (le_max_left R₀ 1)) hgt
    · have hopen_sub : IsOpen ({v : ℂ | v ≠ 0} ∩ (fun v : ℂ ↦ z₀ + v⁻¹) ⁻¹' W) :=
        (continuousOn_const.add (continuousOn_inv₀.mono fun _ hv ↦ hv)).isOpen_inter_preimage
          isOpen_ne hW_open
      exact Filter.mem_of_superset (hopen_sub.mem_nhds ⟨hu_ne, huW⟩) fun v hv ↦ Or.inr ⟨hv.1, hv.2⟩
  have hinv_cob : Tendsto (fun u : ℂ ↦ z₀ + u⁻¹) (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm_inv : Tendsto (fun u : ℂ ↦ ‖u⁻¹‖) (𝓝[≠] (0 : ℂ)) atTop :=
      tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
    have hsub : Tendsto (fun u : ℂ ↦ ‖u⁻¹‖ - ‖z₀‖) (𝓝[≠] (0 : ℂ)) atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-‖z₀‖) hnorm_inv
    refine tendsto_atTop_mono (fun u ↦ ?_) hsub
    have htri : ‖u⁻¹‖ ≤ ‖z₀ + u⁻¹‖ + ‖z₀‖ := by simpa using norm_sub_le (z₀ + u⁻¹) z₀
    linarith
  have hF_cont0 : ContinuousAt F 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show F 0 = c by simp [F]]
    refine (hlim.comp hinv_cob).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_compl_singleton_iff] at hu; simp [F, hu]
  have hF_diff : DifferentiableOn ℂ F V := by
    rw [← differentiableOn_compl_singleton_and_continuousAt_iff (hV_open.mem_nhds h0V)]
    refine ⟨fun u hu ↦ ?_, hF_cont0⟩
    have hu_ne : u ≠ 0 := hu.2
    have hda : DifferentiableAt ℂ (fun v : ℂ ↦ h (z₀ + v⁻¹)) u :=
      (hh.differentiableOn.differentiableAt
        (hW_open.mem_nhds (hu.1.resolve_left hu_ne).2)).comp u
        ((differentiableAt_id.inv hu_ne).const_add z₀)
    have heq : F =ᶠ[𝓝 u] fun v : ℂ ↦ h (z₀ + v⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hu_ne] with v hv; simp [F, hv]
    exact (heq.differentiableAt_iff.mpr hda).differentiableWithinAt
  have hcl_map : ∀ u ∈ closure V, u ≠ 0 → z₀ + u⁻¹ ∈ closure W := by
    intro u hu hu_ne; rw [_root_.mem_closure_iff]; intro O hO huO
    have hO' : IsOpen ({v : ℂ | v ≠ 0} ∩ (fun v : ℂ ↦ z₀ + v⁻¹) ⁻¹' O) :=
      (continuousOn_const.add (continuousOn_inv₀.mono fun _ hv ↦ hv)).isOpen_inter_preimage
        isOpen_ne hO
    obtain ⟨v, ⟨hv_ne, hvO⟩, hvV⟩ := _root_.mem_closure_iff.mp hu _ hO' ⟨hu_ne, huO⟩
    exact ⟨z₀ + v⁻¹, hvO, (hvV.resolve_left hv_ne).2⟩
  have hF_contCl : ContinuousOn F (closure V) := by
    intro u hu; rcases eq_or_ne u 0 with rfl | hu_ne
    · exact hF_cont0.continuousWithinAt
    · have hcomp : ContinuousWithinAt (fun v : ℂ ↦ h (z₀ + v⁻¹)) (closure V \ {0}) u :=
        ContinuousWithinAt.comp (g := h) (f := fun v : ℂ ↦ z₀ + v⁻¹)
          (hh.continuousOn _ (hcl_map u hu hu_ne))
          (continuousAt_const.add (continuousAt_id.inv₀ hu_ne)).continuousWithinAt
          (fun v hv ↦ hcl_map v hv.1 hv.2)
      rw [ContinuousWithinAt, ← hu_ne.nhdsWithin_sdiff_singleton,
        show F u = h (z₀ + u⁻¹) by simp [F, hu_ne]]
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ ?_)
      have hv_ne : v ≠ 0 := hv.2; simp [F, hv_ne]
  have hF_front : ∀ u ∈ frontier V, ‖F u‖ ≤ B := by
    intro u hu; rw [hV_open.frontier_eq] at hu
    have hu_ne : u ≠ 0 := fun h0 ↦ hu.2 (h0 ▸ h0V)
    have hfrW : z₀ + u⁻¹ ∈ frontier W := by
      rw [hW_open.frontier_eq]
      exact ⟨hcl_map u hu.1 hu_ne, fun hw ↦ hu.2 (Or.inr ⟨hu_ne, hw⟩)⟩
    simpa [F, hu_ne] using hfront (z₀ + u⁻¹) hfrW
  simpa [F] using norm_le_of_forall_mem_frontier_norm_le hV_bdd ⟨hF_diff, hF_contCl⟩ hF_front
    (subset_closure h0V)

/-- **Maximum modulus at infinity off an arbitrary nonempty compact set**: if `K ⊆ ℂ` is compact
and nonempty, `g : ℂ → ℂ` is continuous on `ℂ`, complex differentiable on `Kᶜ`, tends to `c`
along `Bornology.cobounded ℂ`, and satisfies `‖g z‖ ≤ M` for all `z ∈ K`, then `‖c‖ ≤ M`. -/
theorem norm_lim_cobounded_le_of_continuous_of_differentiableOn_compl {K : Set ℂ}
    {g : ℂ → ℂ} {c : ℂ} {M : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hg_cont : Continuous g)
    (hg_diff : DifferentiableOn ℂ g Kᶜ) (hg_lim : Tendsto g (cobounded ℂ) (𝓝 c))
    (hM : ∀ z ∈ K, ‖g z‖ ≤ M) : ‖c‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hcthick⟩ := hK.exists_cthickening_subset_open
    (isOpen_lt hg_cont.norm continuous_const)
    (fun z hz ↦ (hM z hz).trans_lt (lt_add_of_pos_right M hε))
  let W : Set ℂ := (cthickening δ K)ᶜ
  have hW_open : IsOpen W := isClosed_cthickening.isOpen_compl
  have hWc_bdd : IsBounded Wᶜ := by rw [compl_compl]; exact hK.isBounded.cthickening
  obtain ⟨z₀, hz₀⟩ := hne
  have hdisj : Disjoint (Metric.ball z₀ δ) W := disjoint_compl_right_iff_subset.mpr
    ((ball_subset_thickening hz₀ δ).trans (thickening_subset_cthickening δ K))
  have hfront : ∀ w ∈ frontier W, ‖g w‖ ≤ M + ε := fun w hw ↦ by
    rw [hW_open.frontier_eq] at hw; exact le_of_lt (hcthick (Classical.not_not.mp hw.2))
  exact norm_lim_cobounded_le_of_frontier_le hW_open hWc_bdd hδ_pos hdisj
    ⟨hg_diff.mono (compl_subset_compl.mpr (self_subset_cthickening _)), hg_cont.continuousOn⟩
    hg_lim hfront

private lemma tendsto_eval_div_pow_cobounded {P : ℂ[X]} (hP : P.Monic) :
    Tendsto (fun z : ℂ ↦ P.eval z / z ^ P.natDegree) (cobounded ℂ) (𝓝 1) := by
  set d := P.natDegree
  have hterm : ∀ k ∈ Finset.range d,
      Tendsto (fun z : ℂ ↦ P.coeff k / z ^ (d - k)) (cobounded ℂ) (𝓝 0) := by
    intro k hk
    have hdk : d - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    have hpow : Tendsto (fun z : ℂ ↦ z ^ (d - k)) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact ((tendsto_pow_atTop hdk).comp tendsto_norm_cobounded_atTop).congr
        fun z ↦ (norm_pow z (d - k)).symm
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (Filter.tendsto_inv₀_cobounded.comp hpow)
  have hstep : ∀ m ≤ d, Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range m, P.coeff k / z ^ (d - k))
      (cobounded ℂ) (𝓝 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      simpa using (ihm (Nat.le_of_succ_le hm)).add (hterm m (Finset.mem_range.mpr hm))
  have hsum : Tendsto (fun z : ℂ ↦ (∑ k ∈ Finset.range d, P.coeff k / z ^ (d - k)) + 1)
      (cobounded ℂ) (𝓝 1) := by simpa using (hstep d le_rfl).add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop (0 : ℂ)]
    with z hz
  rw [eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, add_div, Finset.sum_div,
    coeff_natDegree, hP.leadingCoeff, one_mul, div_self (pow_ne_zero d hz)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show z ^ d = z ^ k * z ^ (d - k) by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt (Finset.mem_range.mp hk))]]
  field_simp [pow_ne_zero k hz, pow_ne_zero (d - k) hz]

/-- Every polynomial lemniscate `{z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree}` of a monic complex
polynomial `P` with `1 ≤ P.natDegree` is compact. -/
theorem isCompact_lemniscate {P : ℂ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) (δ : ℝ) :
    IsCompact {z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree} := by
  have hdeg_pos : 0 < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]; exact Nat.cast_pos.mpr hd
  have hcob : IsCobounded {z : ℂ | δ ^ P.natDegree < ‖P.eval z‖} := by
    rw [isCobounded_def]
    exact (P.tendsto_norm_atTop hdeg_pos tendsto_norm_cobounded_atTop).eventually
      (eventually_gt_atTop _)
  have hbdd : IsBounded {z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree} := by
    convert isBounded_compl_iff.mpr hcob using 1; ext z; simp
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le P.continuous.norm continuous_const) hbdd

/-- Every polynomial lemniscate `{z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree}` of a monic complex
polynomial `P` with `1 ≤ P.natDegree` and `0 ≤ δ` is nonempty. -/
theorem nonempty_lemniscate {P : ℂ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) {δ : ℝ}
    (hδ : 0 ≤ δ) : {z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree}.Nonempty := by
  have hdeg_pos : 0 < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]; exact Nat.cast_pos.mpr hd
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_pos
  exact ⟨z₀, by simp [IsRoot.def.mp hz₀, pow_nonneg hδ]⟩

/-- **Baker–Graves-Morris lemniscate capacity theorem**: for every monic complex polynomial `P`
with `1 ≤ P.natDegree` and every `δ ≥ 0`, the polynomial lemniscate
`{z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree}` has logarithmic capacity `δ`. -/
theorem logCapacity_lemniscate {P : ℂ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) {δ : ℝ}
    (hδ : 0 ≤ δ) : logCapacity {z : ℂ | ‖P.eval z‖ ≤ δ ^ P.natDegree} = δ := by
  set d := P.natDegree
  set L : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ δ ^ d}
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine logCapacity_of_finite ((finite_setOfPred_isRoot hP.ne_zero).subset fun z hz ↦ ?_)
    exact norm_le_zero_iff.mp (by simpa [L, zero_pow (by omega : d ≠ 0)] using hz)
  · have hL_comp : IsCompact L := isCompact_lemniscate hP hd δ
    have hL_bdd : IsBounded L := hL_comp.isBounded
    refine le_antisymm ((logCapacity_le_of_monic hL_bdd hP hd (pow_nonneg hδ d) fun _ hz ↦ hz
      ).trans_eq (Real.pow_rpow_inv_natCast hδ (by omega))) ?_
    rw [logCapacity_of_isBounded hL_bdd]
    refine le_ciInf fun m ↦ ?_
    set n := m + 1
    obtain ⟨Q, hQmon, hQdeg, hQr⟩ :=
      exists_monic_chebyshevPolynomial hL_comp (nonempty_lemniscate hP hd hδ) n
    set r := chebyshevNumber n L
    let W : Set ℂ := {w : ℂ | δ ^ d < ‖P.eval w‖}
    have hW_open : IsOpen W := isOpen_lt continuous_const P.continuous.norm
    have hWc_bdd : IsBounded Wᶜ := by
      have hWc_eq : Wᶜ = L := by ext w; simp [W, L]
      rwa [hWc_eq]
    have hdeg_pos : 0 < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero]; exact Nat.cast_pos.mpr hd
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg_pos
    have hz₀_lt : ‖P.eval z₀‖ < δ ^ d := by
      rw [IsRoot.def.mp hz₀, norm_zero]; exact pow_pos hδ_pos d
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt P.continuous.norm continuous_const) z₀ hz₀_lt
    have hdisj : Disjoint (Metric.ball z₀ ε) W :=
      disjoint_left.mpr fun w hw hW ↦ not_lt_of_ge (le_of_lt (hball hw)) hW
    let h : ℂ → ℂ := fun w ↦ (Q.eval w) ^ d / (P.eval w) ^ n
    have hclosed : IsClosed {z : ℂ | δ ^ d ≤ ‖P.eval z‖} :=
      isClosed_le continuous_const P.continuous.norm
    have hsub_cl : W ⊆ {z : ℂ | δ ^ d ≤ ‖P.eval z‖} :=
      fun _ (hz : δ ^ d < ‖P.eval _‖) ↦ le_of_lt hz
    have hh_diff_cl : ∀ w ∈ closure W, DifferentiableAt ℂ h w := fun w hw ↦
      (Q.differentiableAt.pow d).div (P.differentiableAt.pow n) <| pow_ne_zero n <|
        norm_pos_iff.mp <| (pow_pos hδ_pos d).trans_le (closure_minimal hsub_cl hclosed hw)
    have hh : DiffContOnCl ℂ h W :=
      ⟨fun w hw ↦ (hh_diff_cl w (subset_closure hw)).differentiableWithinAt,
        fun w hw ↦ (hh_diff_cl w hw).continuousAt.continuousWithinAt⟩
    have hlim : Tendsto h (cobounded ℂ) (𝓝 1) := by
      have h1 := tendsto_eval_div_pow_cobounded (hQmon.pow d)
      have h2 := tendsto_eval_div_pow_cobounded (hP.pow n)
      rw [natDegree_pow, hQdeg] at h1
      rw [natDegree_pow, show n * P.natDegree = d * n from mul_comm n d] at h2
      have hquot : Tendsto
          (fun w : ℂ ↦ ((Q ^ d).eval w / w ^ (d * n)) / ((P ^ n).eval w / w ^ (d * n)))
          (cobounded ℂ) (𝓝 (1 / 1)) := h1.div h2 one_ne_zero
      rw [div_one] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop (0 : ℂ)]
        with w hw
      simp only [h, eval_pow]; exact div_div_div_cancel_right₀ (pow_ne_zero (d * n) hw) _ _
    have hfront : ∀ w ∈ frontier W, ‖h w‖ ≤ r ^ d / (δ ^ n) ^ d := fun w hw ↦ by
      have hge : δ ^ d ≤ ‖P.eval w‖ := closure_minimal hsub_cl hclosed hw.1
      rw [hW_open.frontier_eq] at hw
      have hle : ‖P.eval w‖ ≤ δ ^ d := le_of_not_gt hw.2
      rw [norm_div, norm_pow, norm_pow, le_antisymm hle hge, ← pow_mul, mul_comm d n, pow_mul]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQr w hle) d)
        (by positivity)
    have h1_le := norm_lim_cobounded_le_of_frontier_le hW_open hWc_bdd hε_pos hdisj hh hlim hfront
    rw [norm_one] at h1_le
    have hcheb : δ ^ n ≤ r := le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hd)
      (chebyshevNumber_nonneg n L) ((one_le_div (by positivity)).mp h1_le)
    exact (Real.pow_rpow_inv_natCast hδ (Nat.succ_ne_zero m)).symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg hδ n) hcheb (by positivity))

end Lemniscate

/-! ### Part 7: Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Sharpness of `Bornology.IsBounded B` in `Complex.logCapacity_mono`: the closed unit disc is
contained in `Set.univ`, yet `logCapacity (Metric.closedBall 0 1) = 1` whereas
`logCapacity Set.univ = 0`. -/
theorem not_logCapacity_mono_of_not_isBounded :
    Metric.closedBall (0 : ℂ) 1 ⊆ Set.univ ∧
      ¬ logCapacity (Metric.closedBall (0 : ℂ) 1) ≤ logCapacity (Set.univ : Set ℂ) := by
  refine ⟨subset_univ _, ?_⟩
  have huniv : ¬ IsBounded (Set.univ : Set ℂ) := by
    intro hb; obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    have hmem := mem_closedBall_zero_iff.mp (hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ)))
    rw [norm_real, Real.norm_of_nonneg (by positivity)] at hmem; linarith [le_max_left R 0]
  rw [logCapacity_closedBall 0 zero_le_one, logCapacity_of_not_isBounded huniv]; norm_num

/-- Sharpness of `K.Nonempty` in
`Complex.norm_lim_cobounded_le_of_continuous_of_differentiableOn_compl`: for `K = ∅`, the constant
entire function `1` satisfies all remaining hypotheses with `M = 0` and `c = 1`, yet `‖(1 : ℂ)‖` is
not bounded by `0`. -/
theorem not_norm_lim_cobounded_le_empty :
    IsCompact (∅ : Set ℂ) ∧ Continuous (fun _ : ℂ ↦ (1 : ℂ)) ∧
      DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (∅ : Set ℂ)ᶜ ∧
      Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (cobounded ℂ) (𝓝 (1 : ℂ)) ∧
      (∀ z ∈ (∅ : Set ℂ), ‖(1 : ℂ)‖ ≤ (0 : ℝ)) ∧ ¬ ‖(1 : ℂ)‖ ≤ (0 : ℝ) :=
  ⟨isCompact_empty, continuous_const, differentiableOn_const 1, tendsto_const_nhds,
    fun _ hz ↦ False.elim hz, by norm_num⟩

end Witnesses

end Complex
