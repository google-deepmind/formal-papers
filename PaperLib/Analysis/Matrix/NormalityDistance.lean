module

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# Frobenius Distance to Normal Matrices, Henrici–László Sandwich, and Commutator Departure

This module develops quantitative measures of non-normality for finite complex matrices under
standard Lean axioms: Henrici's Frobenius departure from normality $\Delta_{\mathrm{F}}(A)$, the
Frobenius metric distance $\mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n)$ to the set of normal
matrices with compactness attainment, the sharp two-sided sandwich
$\Delta_{\mathrm{F}}(A) / \sqrt{|n|} \le \mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n) \le
\Delta_{\mathrm{F}}(A)$, and the scale-invariant Euclidean operator-norm self-commutator departure
$\|[A^*, A]\|_{2 \to 2} / \|A\|_{2 \to 2}^2 \le 1$, together with exact $2 \times 2$ sharpness
evaluations on the nilpotent Jordan block $E_{0, 1}$.

## Main declarations

- `Matrix.henriciDeparture`: $\Delta_{\mathrm{F}}(A) = \sqrt{\Delta_{\mathrm{F}}^2(A)}$, with
  unitary/reindexing invariance, vanishing iff `IsStarNormal A`, and Schur upper-triangular norm.
- `Matrix.frobeniusDistToNormal`: $\mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n)$, with compactness
  attainment (`Matrix.exists_isStarNormal_frobenius_norm_sub_eq`) and normal zero-locus
  (`Matrix.frobeniusDistToNormal_eq_zero_iff_isStarNormal`).
- `Matrix.frobeniusDistToNormal_le_henriciDeparture`,
  `Matrix.normalityDepartureSq_le_card_mul_frobenius_norm_sub_sq`,
  `Matrix.henriciDeparture_le_sqrt_card_mul_frobeniusDistToNormal`,
  `Matrix.div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal`: two-sided Frobenius sandwich.
- `Matrix.commutatorDeparture`, `Matrix.l2_opNorm_selfCommutator_le_sq`,
  `Matrix.commutatorDeparture_le_one`: scale-invariant operator-norm commutator departure and
  sharp bound $\|[A^*, A]\|_{2 \to 2} \le \|A\|_{2 \to 2}^2$.
- `Matrix.henriciDeparture_single_zero_one_fin_two`,
  `Matrix.frobeniusDistToNormal_single_zero_one_fin_two`,
  `Matrix.commutatorDeparture_single_zero_one_fin_two`: $2 \times 2$ sharpness witnesses.

## References

* Michele Benzi, Daniele La Pegna, Paolo Maria Mariano, *Spectra and pseudospectra in the
  evaluation of material stability in phase field schemes*, arXiv:2410.20570 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Matrix

/-! ### 1. Henrici's Frobenius Departure from Normality -/

section HenriciDeparture

open scoped Matrix.Norms.Frobenius

section DecidableEq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Henrici's Frobenius departure from normality $\Delta_{\mathrm{F}}(A) =
\sqrt{\Delta_{\mathrm{F}}^2(A)}$ of a complex square matrix $A$. -/
def henriciDeparture (A : Matrix n n ℂ) : ℝ := Real.sqrt A.normalityDepartureSq

/-- Definitional expansion of `Matrix.henriciDeparture`. -/
theorem henriciDeparture_def (A : Matrix n n ℂ) :
    A.henriciDeparture = Real.sqrt A.normalityDepartureSq := by rfl

/-- Henrici's departure from normality is nonnegative. -/
theorem henriciDeparture_nonneg (A : Matrix n n ℂ) : 0 ≤ A.henriciDeparture := Real.sqrt_nonneg _

/-- Squaring `Matrix.henriciDeparture` recovers Schur's squared departure from normality. -/
@[simp]
theorem sq_henriciDeparture (A : Matrix n n ℂ) :
    A.henriciDeparture ^ 2 = A.normalityDepartureSq :=
  Real.sq_sqrt (normalityDepartureSq_nonneg A)

/-- The zero matrix has zero Henrici departure from normality. -/
@[simp]
theorem henriciDeparture_zero : (0 : Matrix n n ℂ).henriciDeparture = 0 := by
  rw [henriciDeparture, normalityDepartureSq_zero, Real.sqrt_zero]

/-- Henrici's departure from normality vanishes if and only if $A$ is normal. -/
@[simp]
theorem henriciDeparture_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    A.henriciDeparture = 0 ↔ IsStarNormal A := by
  rw [henriciDeparture, Real.sqrt_eq_zero (normalityDepartureSq_nonneg A),
    normalityDepartureSq_eq_zero_iff_isStarNormal]

/-- The identity matrix has zero Henrici departure from normality. -/
@[simp]
theorem henriciDeparture_one : (1 : Matrix n n ℂ).henriciDeparture = 0 :=
  (henriciDeparture_eq_zero_iff_isStarNormal 1).mpr inferInstance

/-- Henrici's departure from normality is invariant under unitary conjugation. -/
theorem henriciDeparture_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : (star U * A * U).henriciDeparture = A.henriciDeparture := by
  rw [henriciDeparture, henriciDeparture, normalityDepartureSq_conj_unitary hU]

/-- Reindexing rows and columns along an equivalence preserves `Matrix.henriciDeparture`. -/
theorem henriciDeparture_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n ℂ) : (reindex e e A).henriciDeparture = A.henriciDeparture := by
  rw [henriciDeparture, henriciDeparture, normalityDepartureSq_reindex]

/-- Under `Matrix.Norms.Frobenius`, Henrici's departure from normality equals
$\sqrt{\|A\|_{\mathrm{F}}^2 - \sum_{\lambda \in \mathrm{roots}(\chi_A)} |\lambda|^2}$. -/
theorem henriciDeparture_eq_sqrt_frobenius_sub_roots (A : Matrix n n ℂ) :
    A.henriciDeparture =
      Real.sqrt (‖A‖ ^ 2 - (A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum) := by
  rw [henriciDeparture, normalityDepartureSq_eq_frobenius_norm_sq_sub]

end DecidableEq

/-- For any unitary matrix $U$ putting $T = U^* A U$ into upper-triangular form over a finite
linearly ordered index set, $\Delta_{\mathrm{F}}(A)$ equals the Frobenius norm of the strictly
upper-triangular part of $T$, independently of the choice of Schur decomposition. -/
theorem henriciDeparture_eq_strictUpper_of_schur {n : Type*} [Fintype n] [LinearOrder n]
    {A U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hT : (star U * A * U).IsUpperTriangular) :
    A.henriciDeparture =
      Real.sqrt (∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2),
        ‖(star U * A * U) p.1 p.2‖ ^ 2) := by
  rw [henriciDeparture, normalityDepartureSq_eq_sum_strictUpper hU hT]

end HenriciDeparture

/-! ### 2. Frobenius Distance to Normal Matrices and Compactness Attainment -/

section FrobeniusDistToNormal

open scoped Matrix.Norms.Frobenius

section FintypeOnly

variable {n : Type*} [Fintype n]

/-- The Frobenius distance $\mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n) =
\inf\{\|A - N\|_{\mathrm{F}} : N^* N = N N^*\}$ from $A \in M_n(\mathbb{C})$ to the set of normal
matrices. -/
def frobeniusDistToNormal (A : Matrix n n ℂ) : ℝ :=
  sInf ((fun N : Matrix n n ℂ ↦ ‖A - N‖) '' {N | IsStarNormal N})

/-- Definitional expansion of `Matrix.frobeniusDistToNormal`. -/
theorem frobeniusDistToNormal_def (A : Matrix n n ℂ) :
    A.frobeniusDistToNormal =
      sInf ((fun N : Matrix n n ℂ ↦ ‖A - N‖) '' {N | IsStarNormal N}) := by rfl

private lemma bddBelow_image_frobenius_norm_sub_normal (A : Matrix n n ℂ) :
    BddBelow ((fun N : Matrix n n ℂ ↦ ‖A - N‖) '' {N | IsStarNormal N}) :=
  ⟨0, by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _⟩

/-- The Frobenius distance to the set of normal matrices is nonnegative. -/
theorem frobeniusDistToNormal_nonneg (A : Matrix n n ℂ) : 0 ≤ A.frobeniusDistToNormal :=
  Real.sInf_nonneg (by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _)

/-- Every normal matrix $N$ gives an upper bound $\|A - N\|_{\mathrm{F}}$ on
`Matrix.frobeniusDistToNormal`. -/
theorem frobeniusDistToNormal_le_of_isStarNormal (A : Matrix n n ℂ) {N : Matrix n n ℂ}
    (hN : IsStarNormal N) : A.frobeniusDistToNormal ≤ ‖A - N‖ :=
  csInf_le (bddBelow_image_frobenius_norm_sub_normal A) ⟨N, hN, rfl⟩

/-- Comparing with the normal matrix $0$ bounds `Matrix.frobeniusDistToNormal` by
$\|A\|_{\mathrm{F}}$. -/
theorem frobeniusDistToNormal_le_frobenius_norm (A : Matrix n n ℂ) :
    A.frobeniusDistToNormal ≤ ‖A‖ := by
  simpa using frobeniusDistToNormal_le_of_isStarNormal A
    (inferInstance : IsStarNormal (0 : Matrix n n ℂ))

/-- The zero matrix has zero Frobenius distance to the set of normal matrices. -/
@[simp]
theorem frobeniusDistToNormal_zero : (0 : Matrix n n ℂ).frobeniusDistToNormal = 0 :=
  le_antisymm (by simpa using frobeniusDistToNormal_le_frobenius_norm (0 : Matrix n n ℂ))
    (frobeniusDistToNormal_nonneg 0)

private lemma isClosed_setOf_isStarNormal : IsClosed {N : Matrix n n ℂ | IsStarNormal N} := by
  have heq : {N : Matrix n n ℂ | IsStarNormal N} =
      ⋂ i : n, ⋂ j : n,
        {N : Matrix n n ℂ | ∑ k : n, star (N k i) * N k j = ∑ k : n, N i k * star (N j k)} := by
    ext N; simp only [Set.mem_ofPred_eq, isStarNormal_iff, commute_iff_eq, ← Matrix.ext_iff,
      Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- **Compactness attainment of Frobenius distance to normal matrices**: for every
$A \in M_n(\mathbb{C})$, there exists a normal matrix $N \in M_n(\mathbb{C})$ attaining
$\|A - N\|_{\mathrm{F}} = \mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n)$. -/
theorem exists_isStarNormal_frobenius_norm_sub_eq (A : Matrix n n ℂ) :
    ∃ N : Matrix n n ℂ, IsStarNormal N ∧ ‖A - N‖ = A.frobeniusDistToNormal := by
  let S : Set (Matrix n n ℂ) := Metric.closedBall 0 (2 * ‖A‖) ∩ {N | IsStarNormal N}
  have h0S : (0 : Matrix n n ℂ) ∈ S :=
    ⟨Metric.mem_closedBall_self (mul_nonneg zero_le_two (norm_nonneg A)), inferInstance⟩
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Matrix n n ℂ) (2 * ‖A‖)).inter_right isClosed_setOf_isStarNormal
  obtain ⟨N₀, hN₀S, hminS⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0S⟩ ((continuous_const.sub continuous_id).norm.continuousOn)
  have hmin_all : ∀ N : Matrix n n ℂ, IsStarNormal N → ‖A - N₀‖ ≤ ‖A - N‖ := fun N hN ↦ by
    by_cases hball : N ∈ Metric.closedBall (0 : Matrix n n ℂ) (2 * ‖A‖)
    · exact hminS ⟨hball, hN⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      have h0_le : ‖A - N₀‖ ≤ ‖A‖ := by simpa using (hminS h0S : ‖A - N₀‖ ≤ ‖A - 0‖)
      have htri : ‖N‖ ≤ ‖A - N‖ + ‖A‖ := by
        simpa only [norm_sub_rev A N, sub_add_cancel] using norm_add_le (N - A) A
      linarith
  refine ⟨N₀, hN₀S.2, le_antisymm ?_ (frobeniusDistToNormal_le_of_isStarNormal A hN₀S.2)⟩
  exact le_csInf ⟨‖A - 0‖, ⟨0, inferInstance, rfl⟩⟩
    (by rintro _ ⟨N, hN, rfl⟩; exact hmin_all N hN)

/-- The Frobenius distance from $A$ to the set of normal matrices vanishes if and only if $A$ is
normal. -/
@[simp]
theorem frobeniusDistToNormal_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    A.frobeniusDistToNormal = 0 ↔ IsStarNormal A := by
  refine ⟨fun h0 ↦ ?_, fun hA ↦ le_antisymm
    (by simpa using frobeniusDistToNormal_le_of_isStarNormal A hA)
    (frobeniusDistToNormal_nonneg A)⟩
  obtain ⟨N, hN, hAN⟩ := exists_isStarNormal_frobenius_norm_sub_eq A
  rw [h0, norm_eq_zero, sub_eq_zero] at hAN; rwa [hAN]

omit [Fintype n] in
private lemma star_reindex {m : Type*} (e : n ≃ m) (A : Matrix n n ℂ) :
    star (reindex e e A) = reindex e e (star A) := by ext; rfl

omit [Fintype n] in
private lemma sub_reindex {m : Type*} (e : n ≃ m) (A B : Matrix n n ℂ) :
    reindex e e (A - B) = reindex e e A - reindex e e B := by ext; rfl

private lemma mul_reindex {m : Type*} [Fintype m] (e : n ≃ m) (A B : Matrix n n ℂ) :
    reindex e e A * reindex e e B = reindex e e (A * B) := by
  ext i j
  change (∑ k : m, A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j)) =
    ∑ k : n, A (e.symm i) k * B k (e.symm j)
  exact e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)

private lemma isStarNormal_reindex_iff {m : Type*} [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    IsStarNormal (reindex e e A) ↔ IsStarNormal A := by
  rw [isStarNormal_iff, isStarNormal_iff, commute_iff_eq, commute_iff_eq, star_reindex,
    mul_reindex, mul_reindex]
  exact (reindex e e).injective.eq_iff

private lemma frobenius_norm_reindex {m : Type*} [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    ‖reindex e e A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_normSq]
  simp only [reindex_apply, submatrix_apply]; rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.symm.sum_comp]

private lemma frobeniusDistToNormal_reindex_le {m : Type*} [Fintype m] (e : n ≃ m)
    (A : Matrix n n ℂ) : (reindex e e A).frobeniusDistToNormal ≤ A.frobeniusDistToNormal := by
  obtain ⟨N, hN, hAN⟩ := exists_isStarNormal_frobenius_norm_sub_eq A
  rw [← hAN]
  exact (frobeniusDistToNormal_le_of_isStarNormal _
    ((isStarNormal_reindex_iff e N).mpr hN)).trans_eq
      (by rw [← sub_reindex e A N, frobenius_norm_reindex])

/-- Reindexing rows and columns along an equivalence preserves `Matrix.frobeniusDistToNormal`. -/
theorem frobeniusDistToNormal_reindex {m : Type*} [Fintype m] (e : n ≃ m) (A : Matrix n n ℂ) :
    (reindex e e A).frobeniusDistToNormal = A.frobeniusDistToNormal := by
  refine le_antisymm (frobeniusDistToNormal_reindex_le e A) ?_
  have hinv : reindex e.symm e.symm (reindex e e A) = A := by ext; simp
  simpa only [hinv] using frobeniusDistToNormal_reindex_le e.symm (reindex e e A)

end FintypeOnly

section DecidableEq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The identity matrix has zero Frobenius distance to the set of normal matrices. -/
@[simp]
theorem frobeniusDistToNormal_one : (1 : Matrix n n ℂ).frobeniusDistToNormal = 0 :=
  (frobeniusDistToNormal_eq_zero_iff_isStarNormal 1).mpr inferInstance

private lemma frobenius_norm_star_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : ‖star U * X * U‖ = ‖X‖ := by
  let u : unitaryGroup n ℂ := ⟨U, hU⟩
  change ‖((star u : unitaryGroup n ℂ) : Matrix n n ℂ) * X * (u : Matrix n n ℂ)‖ = ‖X‖
  rw [frobenius_norm_mul_unitary, frobenius_norm_unitary_mul]

/-- Unitary conjugation preserves `Matrix.frobeniusDistToNormal`. -/
theorem frobeniusDistToNormal_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : (star U * A * U).frobeniusDistToNormal = A.frobeniusDistToNormal := by
  have hle : ∀ {V : Matrix n n ℂ} (_ : V ∈ unitaryGroup n ℂ) (B : Matrix n n ℂ),
      (star V * B * V).frobeniusDistToNormal ≤ B.frobeniusDistToNormal := by
    intro V hV B
    obtain ⟨N, hN, hBN⟩ := exists_isStarNormal_frobenius_norm_sub_eq B
    rw [← hBN]
    have hVN : IsStarNormal (star V * N * V) := by
      rw [← selfCommutator_eq_zero_iff_isStarNormal, selfCommutator_conj_unitary hV,
        (selfCommutator_eq_zero_iff_isStarNormal N).mpr hN, Matrix.mul_zero, Matrix.zero_mul]
    exact (frobeniusDistToNormal_le_of_isStarNormal _ hVN).trans_eq
      (by rw [← Matrix.sub_mul, ← Matrix.mul_sub, frobenius_norm_star_unitary_conj hV])
  refine le_antisymm (hle hU A) ?_
  have hinv : star (star U) * (star U * A * U) * star U = A := by
    simp only [star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
  simpa only [hinv] using hle (Unitary.star_mem hU) (star U * A * U)

end DecidableEq

end FrobeniusDistToNormal

/-! ### 3. Two-Sided Henrici–László Normality-Distance Sandwich -/

section NormalityDistanceSandwich

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Henrici's upper bound on distance to normal matrices**: projecting any Schur
upper-triangular form of $A$ onto its diagonal shows
$\mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n) \le \Delta_{\mathrm{F}}(A)$. -/
theorem frobeniusDistToNormal_le_henriciDeparture (A : Matrix n n ℂ) :
    A.frobeniusDistToNormal ≤ A.henriciDeparture := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  set A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
  rw [← frobeniusDistToNormal_reindex e A, ← henriciDeparture_reindex e A]
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  set T := star U * A' * U
  let D : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := diagonal fun i ↦ T i i
  let N := U * D * star U
  have hN : IsStarNormal N :=
    (isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star N).mpr
      ⟨U, hU, fun i ↦ T i i, rfl⟩
  have hconj : star U * (A' - N) * U = T - D := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1; simp only [N, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU,
      Matrix.one_mul, Matrix.mul_one]
  have hTD_sq : ‖T - D‖ ^ 2 =
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin (Fintype.card n) × Fin (Fintype.card n) ↦ p.1 < p.2),
        ‖T p.1 p.2‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq,
      (Fintype.sum_prod_type fun p : _ × _ ↦ Complex.normSq ((T - D) p.1 p.2)).symm,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Complex.normSq_eq_norm_sq, Matrix.sub_apply]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [D, hlt, diagonal_apply_ne _ hlt.ne]
    · simp [D, heq]
    · simp [D, diagonal_apply_ne _ hgt.ne', not_lt_of_gt hgt, hT hgt]
  calc
    A'.frobeniusDistToNormal ≤ ‖A' - N‖ := frobeniusDistToNormal_le_of_isStarNormal A' hN
    _ = Real.sqrt (‖T - D‖ ^ 2) := by
          rw [← frobenius_norm_star_unitary_conj hU (A' - N), hconj, Real.sqrt_sq (norm_nonneg _)]
    _ = A'.henriciDeparture := by rw [hTD_sq, henriciDeparture_eq_strictUpper_of_schur hU hT]

private lemma sum_strictUpper_le_card_sub_one_mul_strictLower_of_isStarNormal {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsStarNormal M) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), ‖M p.1 p.2‖ ^ 2 ≤
      ((d : ℝ) - 1) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1), ‖M p.1 p.2‖ ^ 2 := by
  have hdiag : ∀ r : Fin d, ∑ k : Fin d, ‖M k r‖ ^ 2 = ∑ j : Fin d, ‖M r j‖ ^ 2 := fun r ↦ by
    have hre := congr_arg Complex.re (show M.selfCommutator r r = 0 by
      rw [(selfCommutator_eq_zero_iff_isStarNormal M).mpr hM, Matrix.zero_apply])
    simp only [selfCommutator_def, Matrix.sub_apply, Matrix.mul_apply, Complex.sub_re,
      Complex.re_sum, Complex.zero_re] at hre
    have h1 : ∀ k : Fin d, (Mᴴ r k * M k r).re = ‖M k r‖ ^ 2 := fun k ↦ by
      rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have h2 : ∀ j : Fin d, (M r j * Mᴴ j r).re = ‖M r j‖ ^ 2 := fun j ↦ by
      rw [conjTranspose_apply, mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp_rw [h1, h2] at hre; linarith
  have hweighted : ∑ p : Fin d × Fin d, (((p.2 : ℕ) : ℝ) - (p.1 : ℕ)) * ‖M p.1 p.2‖ ^ 2 = 0 := by
    have h0 : ∑ r : Fin d, (r : ℝ) *
        ((∑ k : Fin d, ‖M k r‖ ^ 2) - ∑ j : Fin d, ‖M r j‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hdiag r, sub_self, mul_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at h0
    rw [Fintype.sum_prod_type]
    rw [show ∑ r : Fin d, ∑ k : Fin d, (r : ℝ) * ‖M k r‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (j : ℝ) * ‖M i j‖ ^ 2 from Finset.sum_comm,
      ← Finset.sum_sub_distrib] at h0
    convert h0 using 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_filter, ← sub_nonneg,
    ← Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ ∑ p : Fin d × Fin d,
      ((((p.2 : ℕ) : ℝ) - (p.1 : ℕ)) * ‖M p.1 p.2‖ ^ 2 +
        ((if p.2 < p.1 then ((d : ℝ) - 1) * ‖M p.1 p.2‖ ^ 2 else 0) -
          if p.1 < p.2 then ‖M p.1 p.2‖ ^ 2 else 0)) := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp only [hlt, not_lt_of_gt hlt, ↓reduceIte, zero_sub]
      have hcast : ((p.1 : ℕ) : ℝ) + 1 ≤ (p.2 : ℕ) := by exact_mod_cast hlt
      nlinarith [sq_nonneg ‖M p.1 p.2‖]
    · simp [heq]
    · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, sub_zero]
      have hcast1 : ((p.1 : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast p.1.isLt
      have hcast2 : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg ‖M p.1 p.2‖]
  rwa [Finset.sum_add_distrib, hweighted, zero_add] at hnonneg

private lemma strictUpper_sq_le_card_mul_frobenius_sub_sq_fin {d : ℕ}
    {S M : Matrix (Fin d) (Fin d) ℂ} (hS : S.IsUpperTriangular) (hM : IsStarNormal M) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), ‖S p.1 p.2‖ ^ 2 ≤
      (d : ℝ) * ‖S - M‖ ^ 2 := by
  by_cases hd : d ≤ 1
  · have hempty : Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; omega
    rw [hempty, Finset.sum_empty]; positivity
  · have hd2 : 2 ≤ d := by omega
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    set Uset := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
    set Lset := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1)
    have hdisj : Disjoint Uset Lset := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hSM : (∑ p ∈ Uset, ‖S p.1 p.2 - M p.1 p.2‖ ^ 2) +
        (∑ p ∈ Lset, ‖M p.1 p.2‖ ^ 2) ≤ ‖S - M‖ ^ 2 := by
      have hL_eq : ∑ p ∈ Lset, ‖M p.1 p.2‖ ^ 2 = ∑ p ∈ Lset, ‖(S - M) p.1 p.2‖ ^ 2 :=
        Finset.sum_congr rfl fun p hp ↦ by simp [Matrix.sub_apply, hS (Finset.mem_filter.mp hp).2]
      rw [hL_eq, frobenius_norm_sq_eq_sum_normSq,
        (Fintype.sum_prod_type fun p : _ × _ ↦ Complex.normSq ((S - M) p.1 p.2)).symm]
      simp_rw [Complex.normSq_eq_norm_sq]
      exact (Finset.sum_union hdisj).symm.trans_le
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
    have hpt : ∀ p ∈ Uset, ((d : ℝ) - 1) * ‖S p.1 p.2‖ ^ 2 ≤
        ((d : ℝ) - 1) * (d : ℝ) * ‖S p.1 p.2 - M p.1 p.2‖ ^ 2 +
          (d : ℝ) * ‖M p.1 p.2‖ ^ 2 := fun p _ ↦ by
      have htri : ‖S p.1 p.2‖ ≤ ‖S p.1 p.2 - M p.1 p.2‖ + ‖M p.1 p.2‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S p.1 p.2 - M p.1 p.2) (M p.1 p.2)
      have hsq : ‖S p.1 p.2‖ ^ 2 ≤ (‖S p.1 p.2 - M p.1 p.2‖ + ‖M p.1 p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (((d : ℝ) - 1) * ‖S p.1 p.2 - M p.1 p.2‖ - ‖M p.1 p.2‖)]
    have hsum_pt : ((d : ℝ) - 1) * ∑ p ∈ Uset, ‖S p.1 p.2‖ ^ 2 ≤
        ((d : ℝ) - 1) * (d : ℝ) * (∑ p ∈ Uset, ‖S p.1 p.2 - M p.1 p.2‖ ^ 2) +
          (d : ℝ) * ∑ p ∈ Uset, ‖M p.1 p.2‖ ^ 2 := by
      simpa only [Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum hpt
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hM_mul : (d : ℝ) * ∑ p ∈ Uset, ‖M p.1 p.2‖ ^ 2 ≤
        (d : ℝ) * (((d : ℝ) - 1) * ∑ p ∈ Lset, ‖M p.1 p.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (sum_strictUpper_le_card_sub_one_mul_strictLower_of_isStarNormal hM) hd_nn
    have hSM_mul : ((d : ℝ) - 1) * (d : ℝ) *
        ((∑ p ∈ Uset, ‖S p.1 p.2 - M p.1 p.2‖ ^ 2) + ∑ p ∈ Lset, ‖M p.1 p.2‖ ^ 2) ≤
        ((d : ℝ) - 1) * (d : ℝ) * ‖S - M‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hSM (mul_nonneg hd1_pos.le hd_nn)
    exact le_of_mul_le_mul_left (by linarith) hd1_pos

/-- For every complex matrix $A \in M_n(\mathbb{C})$ and normal matrix $N \in M_n(\mathbb{C})$,
Schur's squared departure from normality satisfies
$\Delta_{\mathrm{F}}^2(A) \le |n|\, \|A - N\|_{\mathrm{F}}^2$. -/
theorem normalityDepartureSq_le_card_mul_frobenius_norm_sub_sq (A : Matrix n n ℂ)
    {N : Matrix n n ℂ} (hN : IsStarNormal N) :
    A.normalityDepartureSq ≤ (Fintype.card n : ℝ) * ‖A - N‖ ^ 2 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  set A' := reindex e e A; set N' := reindex e e N
  have hsub : ‖A' - N'‖ = ‖A - N‖ := by rw [← sub_reindex e A N, frobenius_norm_reindex]
  rw [← normalityDepartureSq_reindex e A, ← hsub]
  obtain ⟨U, hU, hS⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  have hM : IsStarNormal (star U * N' * U) := by
    rw [← selfCommutator_eq_zero_iff_isStarNormal, selfCommutator_conj_unitary hU,
      (selfCommutator_eq_zero_iff_isStarNormal N').mpr ((isStarNormal_reindex_iff e N).mpr hN),
      Matrix.mul_zero, Matrix.zero_mul]
  have hnorm : ‖star U * A' * U - star U * N' * U‖ = ‖A' - N'‖ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, frobenius_norm_star_unitary_conj hU]
  rw [normalityDepartureSq_eq_sum_strictUpper hU hS, ← hnorm]
  exact strictUpper_sq_le_card_mul_frobenius_sub_sq_fin hS hM

/-- **Dimension-scaled lower bound on Frobenius distance to normal matrices**:
$\Delta_{\mathrm{F}}(A) \le \sqrt{|n|}\, \mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n)$ for every
$A \in M_n(\mathbb{C})$. -/
theorem henriciDeparture_le_sqrt_card_mul_frobeniusDistToNormal (A : Matrix n n ℂ) :
    A.henriciDeparture ≤ Real.sqrt (Fintype.card n : ℝ) * A.frobeniusDistToNormal := by
  obtain ⟨N, hN, hAN⟩ := exists_isStarNormal_frobenius_norm_sub_eq A
  rw [← hAN, henriciDeparture,
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (A - N))),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (normalityDepartureSq_le_card_mul_frobenius_norm_sub_sq A hN)

/-- Division form of the normality-distance lower bound on a nonempty index set:
$\Delta_{\mathrm{F}}(A) / \sqrt{|n|} \le \mathrm{dist}_{\mathrm{F}}(A, \mathcal{N}_n)$. -/
theorem div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal [Nonempty n]
    (A : Matrix n n ℂ) :
    A.henriciDeparture / Real.sqrt (Fintype.card n : ℝ) ≤ A.frobeniusDistToNormal := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), mul_comm]
  exact henriciDeparture_le_sqrt_card_mul_frobeniusDistToNormal A

end NormalityDistanceSandwich

/-! ### 4. Scale-Invariant Operator-Norm Self-Commutator Departure -/

section CommutatorDeparture

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Scale-invariant Euclidean operator-norm self-commutator departure from normality
$\|[A^*, A]\|_{2 \to 2} / \|A\|_{2 \to 2}^2$ (taking value $0$ at $A = 0$). -/
def commutatorDeparture (A : Matrix n n ℂ) : ℝ := ‖A.selfCommutator‖ / ‖A‖ ^ 2

/-- Definitional expansion of `Matrix.commutatorDeparture`. -/
theorem commutatorDeparture_def (A : Matrix n n ℂ) :
    A.commutatorDeparture = ‖A.selfCommutator‖ / ‖A‖ ^ 2 := by rfl

/-- `Matrix.commutatorDeparture` is nonnegative. -/
theorem commutatorDeparture_nonneg (A : Matrix n n ℂ) : 0 ≤ A.commutatorDeparture :=
  div_nonneg (norm_nonneg _) (sq_nonneg _)

/-- The zero matrix has zero commutator departure from normality. -/
@[simp]
theorem commutatorDeparture_zero : (0 : Matrix n n ℂ).commutatorDeparture = 0 := by
  simp [commutatorDeparture]

/-- The identity matrix has zero commutator departure from normality. -/
@[simp]
theorem commutatorDeparture_one : (1 : Matrix n n ℂ).commutatorDeparture = 0 := by
  simp [commutatorDeparture]

private lemma l2_opNorm_star_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : ‖star U * X * U‖ = ‖X‖ := by
  let u : unitaryGroup n ℂ := ⟨U, hU⟩
  change ‖((star u : unitaryGroup n ℂ) : Matrix n n ℂ) * X * (u : Matrix n n ℂ)‖ = ‖X‖
  rw [l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

/-- Unitary conjugation preserves `Matrix.commutatorDeparture`. -/
theorem commutatorDeparture_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : (star U * A * U).commutatorDeparture = A.commutatorDeparture := by
  rw [commutatorDeparture, commutatorDeparture, selfCommutator_conj_unitary hU,
    l2_opNorm_star_unitary_conj hU A, l2_opNorm_star_unitary_conj hU A.selfCommutator]

/-- Nonzero complex scalar multiplication preserves `Matrix.commutatorDeparture`. -/
theorem commutatorDeparture_smul {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    (c • A).commutatorDeparture = A.commutatorDeparture := by
  have hsc : (c • A).selfCommutator = (star c * c) • A.selfCommutator := by
    rw [selfCommutator_def, selfCommutator_def, conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c (star c),
      ← smul_sub]
  rw [commutatorDeparture, commutatorDeparture, hsc, norm_smul, norm_mul, norm_star, ← sq,
    norm_smul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- `Matrix.commutatorDeparture` vanishes if and only if $A$ is normal. -/
@[simp]
theorem commutatorDeparture_eq_zero_iff_isStarNormal (A : Matrix n n ℂ) :
    A.commutatorDeparture = 0 ↔ IsStarNormal A := by
  by_cases hA : A = 0
  · subst hA; exact iff_of_true commutatorDeparture_zero inferInstance
  · rw [commutatorDeparture, div_eq_zero_iff,
      or_iff_left (sq_pos_of_pos (norm_pos_iff.mpr hA)).ne',
      norm_eq_zero, selfCommutator_eq_zero_iff_isStarNormal]

private lemma sum_col_norm_sq_le_l2_opNorm_sq (B : Matrix n n ℂ) (i : n) :
    ∑ k : n, ‖B k i‖ ^ 2 ≤ ‖B‖ ^ 2 := by
  have heq : ∑ k : n, ‖B k i‖ ^ 2 =
      ‖WithLp.toLp 2 (B *ᵥ (PiLp.single 2 i (1 : ℂ)).ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec_single]
  rw [heq]
  simpa only [WithLp.toLp_ofLp, PiLp.norm_single, norm_one, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec (PiLp.single 2 i (1 : ℂ)).ofLp) 2

/-- **Sharp Euclidean operator-norm self-commutator bound**: for every $A \in M_n(\mathbb{C})$,
$\|A^{\mathrm{H}} A - A A^{\mathrm{H}}\|_{2 \to 2} \le \|A\|_{2 \to 2}^2$ (improving the naive
triangle-inequality bound $2 \|A\|_{2 \to 2}^2$ by a factor of $2$). -/
theorem l2_opNorm_selfCommutator_le_sq (A : Matrix n n ℂ) :
    ‖A.selfCommutator‖ ≤ ‖A‖ ^ 2 := by
  have hNormal : IsStarNormal A.selfCommutator :=
    ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, (isHermitian_selfCommutator A).eq]⟩
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A.selfCommutator
  rw [← l2_opNorm_star_unitary_conj hU A.selfCommutator, hd, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (sq_nonneg ‖A‖)]
  intro i
  have hdi : d i = (((∑ k : n, ‖(A * U) k i‖ ^ 2) - ∑ k : n, ‖(Aᴴ * U) k i‖ ^ 2 : ℝ) : ℂ) := by
    have hdiag_i := congr_fun (congr_fun hd i) i
    rw [diagonal_apply_eq] at hdiag_i; rw [← hdiag_i]
    have hsplit : star U * A.selfCommutator * U =
        (A * U)ᴴ * (A * U) - (Aᴴ * U)ᴴ * (Aᴴ * U) := by
      simp only [selfCommutator_def, star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hgram : ∀ B : Matrix n n ℂ, ((Bᴴ * B) i i) = ((∑ k : n, ‖B k i‖ ^ 2 : ℝ) : ℂ) :=
      fun B ↦ by
        rw [Matrix.mul_apply, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsplit, Matrix.sub_apply, hgram (A * U), hgram (Aᴴ * U), Complex.ofReal_sub]
  rw [hdi, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 ≤ ∑ k : n, ‖(A * U) k i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ k : n, ‖(Aᴴ * U) k i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAU : ∑ k : n, ‖(A * U) k i‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    (sum_col_norm_sq_le_l2_opNorm_sq (A * U) i).trans_eq (by rw [l2_opNorm_mul_unitary A ⟨U, hU⟩])
  have hAhU : ∑ k : n, ‖(Aᴴ * U) k i‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    (sum_col_norm_sq_le_l2_opNorm_sq (Aᴴ * U) i).trans_eq
      (by rw [l2_opNorm_mul_unitary Aᴴ ⟨U, hU⟩, ← star_eq_conjTranspose, norm_star])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The scale-invariant operator-norm commutator departure is bounded above by $1$. -/
theorem commutatorDeparture_le_one (A : Matrix n n ℂ) : A.commutatorDeparture ≤ 1 :=
  div_le_one_of_le₀ (l2_opNorm_selfCommutator_le_sq A) (sq_nonneg ‖A‖)

/-- Consequence of `Matrix.commutatorDeparture_le_one`: `A.commutatorDeparture ≤ √2`. -/
theorem commutatorDeparture_le_sqrt_two (A : Matrix n n ℂ) :
    A.commutatorDeparture ≤ Real.sqrt 2 :=
  (commutatorDeparture_le_one A).trans
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))

end CommutatorDeparture

/-! ### 5. Non-Degenerate Two-Dimensional Sharpness Witness -/

section FinTwoSharpness

/-- On `Fin 2`, the nilpotent Jordan block $E_{0, 1}$ has Henrici departure from normality $1$. -/
theorem henriciDeparture_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) 1 (1 : ℂ)).henriciDeparture = 1 := by
  rw [henriciDeparture, normalityDepartureSq_single_zero_one_fin_two, Real.sqrt_one]

/-- On `Fin 2`, the nilpotent Jordan block $E_{0, 1}$ has exact Frobenius distance
$1 / \sqrt{2}$ to the set of normal matrices, attaining equality in
`Matrix.div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal`. -/
theorem frobeniusDistToNormal_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) 1 (1 : ℂ)).frobeniusDistToNormal = 1 / Real.sqrt 2 := by
  open scoped Matrix.Norms.Frobenius in
  refine le_antisymm ?_ ?_
  · let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let M : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (Matrix.single 0 1 1 + Matrix.single 1 0 1)
    have hM_herm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    have hM_norm : IsStarNormal M :=
      ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, hM_herm.eq]⟩
    have hsq : ‖A - M‖ ^ 2 = 1 / 2 := by
      rw [frobenius_norm_sq_eq_sum_normSq]
      simp only [Fin.sum_univ_two, A, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply]
      norm_num [Matrix.single]
    have hnorm : ‖A - M‖ = 1 / Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (A - M)), hsq, one_div, Real.sqrt_inv, ← one_div]
    exact (frobeniusDistToNormal_le_of_isStarNormal A hM_norm).trans_eq hnorm
  · simpa only [henriciDeparture_single_zero_one_fin_two, Fintype.card_fin, Nat.cast_ofNat] using
      div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal
        (Matrix.single (0 : Fin 2) 1 (1 : ℂ))

/-- On `Fin 2`, the nilpotent Jordan block $E_{0, 1}$ has operator-norm commutator departure $1$,
attaining equality in `Matrix.commutatorDeparture_le_one`. -/
theorem commutatorDeparture_single_zero_one_fin_two :
    (Matrix.single (0 : Fin 2) 1 (1 : ℂ)).commutatorDeparture = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hA_ge : 1 ≤ ‖A‖ := by simp [A]
  have hAhA : Aᴴ * A = diagonal (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_sq_le : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self A, hAhA, l2_opNorm_diagonal]
    exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by fin_cases i <;> simp
  have hA_norm : ‖A‖ = 1 := le_antisymm (by nlinarith [norm_nonneg A]) hA_ge
  have hsc11 : A.selfCommutator 1 1 = 1 := by
    rw [selfCommutator_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [A]
  have hsc_ge : 1 ≤ ‖A.selfCommutator‖ := by
    simpa only [hsc11, norm_one] using norm_apply_le_l2_opNorm A.selfCommutator 1 1
  have hsc_le : ‖A.selfCommutator‖ ≤ 1 := by
    simpa only [hA_norm, one_pow] using l2_opNorm_selfCommutator_le_sq A
  have hsc_norm : ‖A.selfCommutator‖ = 1 := le_antisymm hsc_le hsc_ge
  change A.commutatorDeparture = 1
  rw [commutatorDeparture, hsc_norm, hA_norm, one_pow, div_one]

end FinTwoSharpness

end Matrix
