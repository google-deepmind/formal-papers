module

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Golub–Welsch Spectral Characterization and Gaussian Quadrature Nodes

This module develops the Golub–Welsch spectral theory linking the symmetric tridiagonal Jacobi
matrix $J_n$ (`Polynomial.jacobiMatrix`) of a three-term orthonormal polynomial system on $[a, b]$
(`Polynomial.IsThreeTermOrthonormalSystem`) to the roots of $p_n$ and the strictly ordered Gaussian
quadrature nodes in $(a, b)$.

## Main declarations

* `Polynomial.orthonormalMomentVec_ne_zero` and
  `Polynomial.jacobiMatrix_mulVec_orthonormalMomentVec`: nonvanishing of $\Phi_n(x)$ for $1 \le n$
  and the three-term recurrence in matrix-vector form
  $J_n \Phi_n(x) = x \Phi_n(x) - \beta_n p_n(x) e_{n-1}$.
* `Polynomial.mulVec_jacobiMatrix_eq_smul_iff`, `Polynomial.ker_jacobiMatrix_sub_smul_one`, and
  `Polynomial.exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero`: Golub–Welsch eigenvector,
  eigenspace, and eigenvalue characterizations of $J_n$.
* `Polynomial.span_poly_Iio_eq_degreeLT` and
  `Polynomial.integral_eval_mul_eq_zero_of_mem_degreeLT`: degree-$m$ polynomial span identity and
  orthogonality of $p_n$ against $\mathcal{P}_{n-1}$.
* `Polynomial.existsUnique_gaussNodes`, `Polynomial.gaussNode`, `Polynomial.strictMono_gaussNode`,
  `Polynomial.gaussNode_mem_Ioo`, `Polynomial.gaussNode_mem_Icc`, `Polynomial.eval_gaussNode`,
  `Polynomial.eq_gaussNode_of_strictMono_of_eval_eq_zero`,
  `Polynomial.exists_ne_zero_mulVec_jacobiMatrix_iff`, and
  `Polynomial.eval_eq_zero_iff_exists_gaussNode`: existence, uniqueness, strict ordering in
  $(a, b)$, and spectral/root characterizations of the $n$ Gaussian quadrature nodes.
-/

public section

open MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Golub–Welsch spectral characterization -/

section GolubWelsch

open scoped Matrix

variable {a b : ℝ} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- For `1 ≤ n`, the moment vector `orthonormalMomentVec p n x` is nowhere zero. -/
theorem orthonormalMomentVec_ne_zero (hs : IsThreeTermOrthonormalSystem a b μ p α β)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    orthonormalMomentVec p n x ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, hn⟩
  simp only [orthonormalMomentVec_apply, Pi.zero_apply, hs.eval_zero_poly] at hval
  exact (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _).ne' hval

private lemma jacobiMatrix_mulVec_row (α β : ℕ → ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (jacobiMatrix α β n *ᵥ u) i =
      (if hi0 : 1 ≤ (i : ℕ) then β i * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        α i * u i +
        (if hi1 : (i : ℕ) + 1 < n then β ((i : ℕ) + 1) * u ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ k : Fin n, jacobiMatrix α β n i k * u k =
      (if (k : ℕ) + 1 = (i : ℕ) then β i * u k else 0) +
        (if k = i then α i * u k else 0) +
        (if (i : ℕ) + 1 = (k : ℕ) then β k * u k else 0) := by
    intro k
    by_cases hk0 : (k : ℕ) = (i : ℕ)
    · have hki : k = i := Fin.ext hk0
      subst hki
      simp [jacobiMatrix_apply_diag]
    · have hki : k ≠ i := fun h ↦ hk0 (congrArg Fin.val h)
      have hik : (i : ℕ) ≠ (k : ℕ) := Ne.symm hk0
      by_cases hk1 : (i : ℕ) + 1 = (k : ℕ)
      · rw [jacobiMatrix_apply_succ_right α β hk1, ite_eq_right (by omega),
          ite_eq_right hki, ite_eq_left hk1]
        ring
      · by_cases hk2 : (k : ℕ) + 1 = (i : ℕ)
        · rw [jacobiMatrix_apply_succ_left α β hk2, ite_eq_left hk2,
            ite_eq_right hki, ite_eq_right hk1]
          ring
        · rw [jacobiMatrix_apply_eq_zero α β hik hk1 hk2, ite_eq_right hk2,
            ite_eq_right hki, ite_eq_right hk1]
          ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 2
  · by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [dite_eq_left hi0, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hi0]
      · intro k _ hne
        rw [ite_eq_right]
        intro hk
        exact hne (Fin.ext (by dsimp; omega))
      · simp
    · rw [dite_eq_right hi0, Finset.sum_eq_zero]
      intro k _
      rw [ite_eq_right (by omega)]
  · simp
  · by_cases hi1 : (i : ℕ) + 1 < n
    · rw [dite_eq_left hi1, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
      · simp
      · intro k _ hne
        rw [ite_eq_right]
        intro hk
        exact hne (Fin.ext hk.symm)
      · simp
    · rw [dite_eq_right hi1, Finset.sum_eq_zero]
      intro k _
      rw [ite_eq_right]
      have hk := k.isLt
      omega

/-- **Three-term recurrence in matrix-vector form**: for `1 ≤ n` and every `x : ℝ`,
`J_n Φ_n(x) = x Φ_n(x) - β_n p_n(x) e_{n-1}`. -/
theorem jacobiMatrix_mulVec_orthonormalMomentVec
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    jacobiMatrix α β n *ᵥ orthonormalMomentVec p n x =
      x • orthonormalMomentVec p n x -
        (β n * (p n).eval x) • Pi.single (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) (1 : ℝ) := by
  ext i
  rw [jacobiMatrix_mulVec_row]
  simp only [orthonormalMomentVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  have hrec : x * (p i).eval x =
      (if (1 ≤ (i : ℕ)) then β i * (p ((i : ℕ) - 1)).eval x else 0) +
        α i * (p i).eval x +
        β ((i : ℕ) + 1) * (p ((i : ℕ) + 1)).eval x := by
    by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [ite_eq_left hi0]
      have h := congrArg (Polynomial.eval x) (hs.mul_X_of_one_le hi0)
      simpa [eval_add, eval_mul, eval_X, eval_C] using h
    · have hi_eq : (i : ℕ) = 0 := by omega
      rw [ite_eq_right hi0, hi_eq]
      have h := congrArg (Polynomial.eval x) hs.mul_X_zero
      simpa [eval_add, eval_mul, eval_X, eval_C] using h
  by_cases hi1 : (i : ℕ) + 1 < n
  · have hne : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [dite_eq_left hi1, ite_eq_right hne]
    by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [dite_eq_left hi0]
      rw [ite_eq_left hi0] at hrec
      linarith
    · rw [dite_eq_right hi0]
      rw [ite_eq_right hi0] at hrec
      linarith
  · have hi_eq : (i : ℕ) = n - 1 := by
      have := i.isLt
      omega
    have hieq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hi_eq
    have hn_eq : (i : ℕ) + 1 = n := by omega
    rw [dite_eq_right hi1, ite_eq_left hieq, mul_one]
    rw [hn_eq] at hrec
    by_cases hi0 : 1 ≤ (i : ℕ)
    · rw [dite_eq_left hi0]
      rw [ite_eq_left hi0] at hrec
      linarith
    · rw [dite_eq_right hi0]
      rw [ite_eq_right hi0] at hrec
      linarith

/-- Every eigenvector `u` of `jacobiMatrix α β n` with eigenvalue `x` is proportional to
`orthonormalMomentVec p n x` with proportionality constant `(μ.real (Set.Icc a b)) ^ (1 / 2) * u 0`,
and forces `(p n).eval x = 0` whenever `u ≠ 0`. -/
private lemma eq_smul_orthonormalMomentVec_of_mulVec_eq
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} {u : Fin n → ℝ} (hu : jacobiMatrix α β n *ᵥ u = x • u) :
    ∃ c : ℝ, u = c • orthonormalMomentVec p n x ∧ c * (p n).eval x = 0 := by
  set m₀ := μ.real (Set.Icc a b)
  have hm₀ : 0 < m₀ := hs.measureReal_Icc_pos
  let c : ℝ := m₀ ^ (1 / 2 : ℝ) * u ⟨0, hn⟩
  have hc0 : c * (p 0).eval x = u ⟨0, hn⟩ := by
    rw [hs.eval_zero_poly]
    dsimp [c]
    rw [mul_right_comm, ← Real.rpow_add hm₀]
    norm_num
  have hk_all : ∀ k : ℕ, (hk : k < n) → u ⟨k, hk⟩ = c * (p k).eval x := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact hc0.symm
      | succ m =>
        have hm_lt : m < n := Nat.lt_of_succ_lt hk
        have hm_eq : u ⟨m, hm_lt⟩ = c * (p m).eval x := ih m (Nat.lt_succ_self m) hm_lt
        have hrow := congrFun hu ⟨m, hm_lt⟩
        rw [jacobiMatrix_mulVec_row, Pi.smul_apply, smul_eq_mul, dite_eq_left hk] at hrow
        have hβ : β (m + 1) ≠ 0 := (hs.beta_pos (Nat.succ_le_succ (Nat.zero_le m))).ne'
        by_cases hm0 : 1 ≤ m
        · have hm1_lt : m - 1 < n := by omega
          have hm1_eq : u ⟨m - 1, hm1_lt⟩ = c * (p (m - 1)).eval x := ih (m - 1) (by omega) hm1_lt
          rw [dite_eq_left hm0] at hrow
          dsimp at hrow
          rw [hm_eq, hm1_eq] at hrow
          have hrec := congrArg (Polynomial.eval x) (hs.mul_X_of_one_le hm0)
          simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
          have hlin : β (m + 1) * u ⟨m + 1, hk⟩ = β (m + 1) * (c * (p (m + 1)).eval x) := by
            linear_combination hrow + c * hrec
          exact mul_left_cancel₀ hβ hlin
        · have hm_z : m = 0 := by omega
          subst hm_z
          rw [dite_eq_right hm0] at hrow
          dsimp at hrow
          rw [hm_eq] at hrow
          have hrec := congrArg (Polynomial.eval x) hs.mul_X_zero
          simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
          have hlin : β 1 * u ⟨1, hk⟩ = β 1 * (c * (p 1).eval x) := by
            linear_combination hrow + c * hrec
          exact mul_left_cancel₀ hβ hlin
  refine ⟨c, ?_, ?_⟩
  · ext ⟨k, hk⟩
    simp [orthonormalMomentVec_apply, hk_all k hk]
  · have hlast_lt : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hrow := congrFun hu ⟨n - 1, hlast_lt⟩
    have hmom := congrFun (jacobiMatrix_mulVec_orthonormalMomentVec hs hn x) ⟨n - 1, hlast_lt⟩
    have hu_eq : u = c • orthonormalMomentVec p n x := by
      ext ⟨k, hk⟩
      simp [orthonormalMomentVec_apply, hk_all k hk]
    rw [hu_eq, Matrix.mulVec_smul] at hrow
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    rw [hmom] at hrow
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hrow
    have hlin : β n * (c * (p n).eval x) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (hs.beta_pos hn).ne'

/-- **Golub–Welsch eigenvector characterization**: for `1 ≤ n`, `x : ℝ`, and `u : Fin n → ℝ`,
`J_n u = x u` holds if and only if `u = 0` or `(p n).eval x = 0` and `u` is a scalar multiple of
`orthonormalMomentVec p n x`. -/
theorem mulVec_jacobiMatrix_eq_smul_iff
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) (u : Fin n → ℝ) :
    jacobiMatrix α β n *ᵥ u = x • u ↔
      u = 0 ∨ ((p n).eval x = 0 ∧ ∃ c : ℝ, u = c • orthonormalMomentVec p n x) := by
  constructor
  · intro hu
    obtain ⟨c, rfl, hcp⟩ := eq_smul_orthonormalMomentVec_of_mulVec_eq hs hn hu
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    · exact Or.inr ⟨(mul_eq_zero.mp hcp).resolve_left hc, c, rfl⟩
  · rintro (rfl | ⟨hpn, c, rfl⟩)
    · simp
    · rw [Matrix.mulVec_smul, jacobiMatrix_mulVec_orthonormalMomentVec hs hn x, hpn,
        mul_zero, zero_smul, sub_zero, smul_comm]

/-- **Golub–Welsch eigenspace formula**: for `1 ≤ n` and every `x : ℝ`, `ker(J_n - x I_n)` equals
`Submodule.span ℝ {Φ_n(x)}` if `(p n).eval x = 0`, and `⊥` otherwise. -/
theorem ker_jacobiMatrix_sub_smul_one
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    LinearMap.ker (Matrix.mulVecLin (jacobiMatrix α β n - x • 1)) =
      if (p n).eval x = 0 then Submodule.span ℝ {orthonormalMomentVec p n x} else ⊥ := by
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, mulVec_jacobiMatrix_eq_smul_iff hs hn]
  split_ifs with hpn
  · simp only [hpn, true_and, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | ⟨c, rfl⟩)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨c, eq_comm.mp rfl⟩
    · rintro ⟨c, rfl⟩
      exact Or.inr ⟨c, rfl⟩
  · simp [hpn]

/-- **Golub–Welsch eigenvalue characterization**: for `1 ≤ n`, a real number `x` is an eigenvalue
of `jacobiMatrix α β n` if and only if `(p n).eval x = 0`. -/
theorem exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∃ v : Fin n → ℝ, v ≠ 0 ∧ jacobiMatrix α β n *ᵥ v = x • v) ↔ (p n).eval x = 0 := by
  constructor
  · rintro ⟨v, hv, heig⟩
    rcases (mulVec_jacobiMatrix_eq_smul_iff hs hn x v).mp heig with rfl | ⟨hpn, -⟩
    · exact (hv rfl).elim
    · exact hpn
  · intro hpn
    refine ⟨orthonormalMomentVec p n x, orthonormalMomentVec_ne_zero hs hn x, ?_⟩
    exact (mulVec_jacobiMatrix_eq_smul_iff hs hn x _).mpr (Or.inr ⟨hpn, 1, (one_smul _ _).symm⟩)

/-- The `ℝ`-linear span of `{p 0, …, p (m - 1)}` equals `Polynomial.degreeLT ℝ m`. -/
theorem span_poly_Iio_eq_degreeLT
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) (m : ℕ) :
    Submodule.span ℝ (p '' Set.Iio m) = Polynomial.degreeLT ℝ m := by
  let S : Polynomial.Sequence ℝ := ⟨p, hs.degree_eq⟩
  exact S.span_degreeLT fun i _ ↦ isUnit_iff_ne_zero.mpr (hs.leadingCoeff_pos i).ne'

private lemma eigenvalues_jacobiMatrix_injective
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (jacobiMatrix_isHermitian α β n).eigenvalues := by
  set hJ := jacobiMatrix_isHermitian α β n
  intro i j hij
  by_contra hne
  let b := hJ.eigenvectorBasis
  have hvi : jacobiMatrix α β n *ᵥ ⇑(b i) = hJ.eigenvalues i • ⇑(b i) :=
    hJ.mulVec_eigenvectorBasis i
  have hvj : jacobiMatrix α β n *ᵥ ⇑(b j) = hJ.eigenvalues i • ⇑(b j) := by
    rw [hij]
    exact hJ.mulVec_eigenvectorBasis j
  obtain ⟨ci, hci, -⟩ := eq_smul_orthonormalMomentVec_of_mulVec_eq hs hn hvi
  obtain ⟨cj, hcj, -⟩ := eq_smul_orthonormalMomentVec_of_mulVec_eq hs hn hvj
  have horth : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hci, hcj,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at horth
  have hci_ne : ci ≠ 0 := by
    intro h0
    have hbi0 : ⇑(b i) = 0 := by simp [hci, h0]
    exact b.orthonormal.ne_zero i (PiLp.ext fun k ↦ congrFun hbi0 k)
  have hcj_ne : cj ≠ 0 := by
    intro h0
    have hbj0 : ⇑(b j) = 0 := by simp [hcj, h0]
    exact b.orthonormal.ne_zero j (PiLp.ext fun k ↦ congrFun hbj0 k)
  have hdot_pos : 0 < dotProduct (orthonormalMomentVec p n (hJ.eigenvalues i))
      (orthonormalMomentVec p n (hJ.eigenvalues i)) := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    simp only [orthonormalMomentVec_apply, hs.eval_zero_poly]
    exact mul_pos (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _)
      (Real.rpow_pos_of_pos hs.measureReal_Icc_pos _)
  have hzero : ci * (cj * dotProduct (orthonormalMomentVec p n (hJ.eigenvalues i))
      (orthonormalMomentVec p n (hJ.eigenvalues i))) = 0 := horth
  rcases mul_eq_zero.mp hzero with hci0 | hrest
  · exact hci_ne hci0
  · rcases mul_eq_zero.mp hrest with hcj0 | hdot0
    · exact hcj_ne hcj0
    · exact hdot_pos.ne' hdot0

private lemma poly_eq_leadingCoeff_mul_prod_roots
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ}
    {x : Fin n → ℝ} (hinj : Function.Injective x) (hroots : ∀ j, (p n).eval (x j) = 0) :
    p n = C (p n).leadingCoeff * ∏ j : Fin n, (X - C (x j)) := by
  classical
  let Z : Finset ℝ := Finset.univ.image x
  have hZ_card : Z.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hval_le : Z.val ≤ (p n).roots := by
    refine Finset.val_le_iff_val_subset.mpr fun r hr ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hr)
    exact (mem_roots (hs.ne_zero n)).mpr (hroots j)
  have hcard_le : (p n).roots.card ≤ Z.val.card := by
    rw [Finset.card_val, hZ_card]
    exact (Polynomial.card_roots' (p n)).trans (hs.natDegree_eq n).le
  have hroots_eq : (p n).roots = Z.val :=
    (Multiset.eq_of_le_of_card_le hval_le hcard_le).symm
  have hsplits : (p n).Splits :=
    Polynomial.splits_iff_card_roots.mpr (by
      rw [hroots_eq, Finset.card_val, hZ_card, hs.natDegree_eq])
  conv_lhs => rw [hsplits.eq_prod_roots]
  rw [hroots_eq]
  congr 1
  have hprod : (Z.val.map fun r ↦ X - C r).prod = ∏ r ∈ Z, (X - C r) := rfl
  rw [hprod, Finset.prod_image fun i _ j _ hij ↦ hinj hij]

end GolubWelsch

/-! ### Interior root theorem and strictly ordered Gaussian quadrature nodes -/

section GaussNodes

open scoped Matrix

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- Orthogonality of `p n` to every polynomial of degree strictly less than `n`. -/
theorem integral_eval_mul_eq_zero_of_mem_degreeLT
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} {r : ℝ[X]}
    (hr : r ∈ Polynomial.degreeLT ℝ n) :
    ∫ x, r.eval x * (p n).eval x ∂μ = 0 := by
  rw [← span_poly_Iio_eq_degreeLT hs n] at hr
  induction hr using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, hk, rfl⟩ := hq
    rw [hs.integral_eval_mul k n, ite_eq_right (Nat.ne_of_lt hk)]
  | zero => simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    have h1 : Integrable (fun x ↦ q₁.eval x * (p n).eval x) μ :=
      hs.integrable_of_continuous (by fun_prop)
    have h2 : Integrable (fun x ↦ q₂.eval x * (p n).eval x) μ :=
      hs.integrable_of_continuous (by fun_prop)
    simp_rw [eval_add, add_mul]
    rw [integral_add h1 h2, ih₁, ih₂, add_zero]
  | smul c q _ ih =>
    simp_rw [eval_smul, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ih, mul_zero]

private lemma root_mem_Ioo_of_prod_eq
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hfac : p n = C (p n).leadingCoeff * ∏ k : Fin n, (X - C (x k)))
    (j : Fin n) : x j ∈ Set.Ioo a b := by
  let s : ℝ[X] := ∏ k ∈ Finset.univ.erase j, (X - C (x k))
  have hs_deg : s ∈ Polynomial.degreeLT ℝ n := by
    rw [Polynomial.mem_degreeLT]
    have hmonic : s.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [degree_eq_natDegree hmonic.ne_zero, Polynomial.natDegree_prod _ _ fun _ _ ↦
      (Polynomial.monic_X_sub_C _).ne_zero]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.cast_lt]
    exact Nat.sub_lt hn zero_lt_one
  have horth : ∫ t, s.eval t * (p n).eval t ∂μ = 0 :=
    integral_eval_mul_eq_zero_of_mem_degreeLT hs hs_deg
  have hpns_fac : ∀ t : ℝ, (p n).eval t = (p n).leadingCoeff * (t - x j) * s.eval t := fun t ↦ by
    have h1 := congrArg (Polynomial.eval t) hfac
    rw [eval_mul, eval_C, eval_prod] at h1
    have hs_ev : s.eval t = ∏ k ∈ Finset.univ.erase j, (t - x k) := by simp [s, eval_prod]
    have hpr : (∏ k : Fin n, (X - C (x k)).eval t) =
        (t - x j) * ∏ k ∈ Finset.univ.erase j, (t - x k) := by
      simp_rw [eval_sub, eval_X, eval_C]
      exact (Finset.mul_prod_erase Finset.univ (fun k ↦ t - x k) (Finset.mem_univ j)).symm
    rw [h1, hpr, ← hs_ev]; ring
  have hκ : 0 < (p n).leadingCoeff := hs.leadingCoeff_pos n
  have hpn_one : ∫ t, (p n).eval t ^ 2 ∂μ = 1 := by simpa [sq] using hs.integral_eval_mul n n
  have hzero_contradiction : ∀ σ : ℝ, σ ≠ 0 →
      (∀ t ∈ Set.Icc a b, 0 ≤ σ * (t - x j)) → False := by
    intro σ hσ hsign
    have hae_nn : 0 ≤ᵐ[μ] fun t ↦ σ * (s.eval t * (p n).eval t) := by
      filter_upwards [hs.ae_mem_Icc] with t ht
      have heq : σ * (s.eval t * (p n).eval t) =
          (p n).leadingCoeff * (σ * (t - x j)) * s.eval t ^ 2 := by rw [hpns_fac t]; ring
      rw [heq]
      exact mul_nonneg (mul_nonneg hκ.le (hsign t ht)) (sq_nonneg _)
    have hint : Integrable (fun t ↦ σ * (s.eval t * (p n).eval t)) μ :=
      hs.integrable_of_continuous (by fun_prop)
    have hint0 : ∫ t, σ * (s.eval t * (p n).eval t) ∂μ = 0 := by
      rw [integral_const_mul, horth, mul_zero]
    have hae_z := (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hint0
    have hae_sq : (fun t ↦ (p n).eval t ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hae_z] with t ht
      dsimp at ht ⊢
      rw [hpns_fac t] at ht ⊢
      have h0 : σ * (s.eval t * ((p n).leadingCoeff * (t - x j) * s.eval t)) = 0 := ht
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact (hσ h1).elim
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · simp [h2]
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · rcases mul_eq_zero.mp h3 with h4 | h4
            · exact (hκ.ne' h4).elim
            · simp [h4]
          · simp [h3]
    linarith [integral_eq_zero_of_ae hae_sq]
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    exact hzero_contradiction 1 one_ne_zero fun t ht ↦ by linarith [ht.1]
  · by_contra hge; push Not at hge
    exact hzero_contradiction (-1) (by norm_num) fun t ht ↦ by linarith [ht.2]

/-- **Existence and uniqueness of strictly ordered Gaussian quadrature nodes in `(a, b)`**: for
`1 ≤ n`, there exists a unique strictly increasing tuple `x : Fin n → ℝ` such that every `x j`
lies in `Set.Ioo a b`, `(p n).eval (x j) = 0`, and the set of eigenvalues of `jacobiMatrix α β n`
equals `Set.range x`. -/
theorem existsUnique_gaussNodes
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) :
    ∃! x : Fin n → ℝ,
      StrictMono x ∧
        (∀ j, x j ∈ Set.Ioo a b) ∧
        (∀ j, (p n).eval (x j) = 0) ∧
        {t : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ jacobiMatrix α β n *ᵥ v = t • v} = Set.range x := by
  classical
  set hJ := jacobiMatrix_isHermitian α β n
  have hinj_eig : Function.Injective hJ.eigenvalues := eigenvalues_jacobiMatrix_injective hs hn
  let S : Finset ℝ := Finset.univ.image hJ.eigenvalues
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj_eig, Finset.card_fin]
  let x : Fin n → ℝ := S.orderEmbOfFin hS_card
  have hx_mono : StrictMono x := (S.orderEmbOfFin hS_card).strictMono
  have hx_range : Set.range x = Set.range hJ.eigenvalues := by
    rw [Finset.range_orderEmbOfFin S hS_card]
    simp [S]
  have hx_root : ∀ j, (p n).eval (x j) = 0 := by
    intro j
    have hmem : x j ∈ Set.range hJ.eigenvalues := hx_range ▸ Set.mem_range_self j
    obtain ⟨i, hi⟩ := hmem
    rw [← hi, ← exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero hs hn]
    refine ⟨⇑(hJ.eigenvectorBasis i), ?_, hJ.mulVec_eigenvectorBasis i⟩
    intro h0
    exact hJ.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k ↦ congrFun h0 k)
  have hfac := poly_eq_leadingCoeff_mul_prod_roots hs hx_mono.injective hx_root
  have hx_Ioo : ∀ j, x j ∈ Set.Ioo a b := root_mem_Ioo_of_prod_eq hs hn hfac
  have heig_set :
      {t : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ jacobiMatrix α β n *ᵥ v = t • v} = Set.range x := by
    ext t
    rw [Set.mem_ofPred, exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero hs hn]
    constructor
    · intro ht
      rw [hfac, eval_mul, eval_C, eval_prod, mul_eq_zero] at ht
      have hprod0 := ht.resolve_left (hs.leadingCoeff_pos n).ne'
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact hx_root j
  refine ⟨x, ⟨hx_mono, hx_Ioo, hx_root, heig_set⟩, ?_⟩
  rintro y ⟨hy_mono, -, -, hy_eig⟩
  have hy_mem : ∀ j, y j ∈ S := by
    intro j
    have hr : Set.range y = Set.range hJ.eigenvalues :=
      (hy_eig.symm.trans heig_set).trans hx_range
    have hj : y j ∈ Set.range hJ.eigenvalues := hr ▸ Set.mem_range_self j
    simpa [S] using hj
  exact Finset.orderEmbOfFin_unique hS_card hy_mem hy_mono

/-- The `n` strictly increasing Gaussian quadrature nodes `x_0 < x_1 < … < x_{n-1}` in `(a, b)`
associated with a three-term orthonormal polynomial system `hs` (`1 ≤ n`). -/
noncomputable def gaussNode
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) : Fin n → ℝ :=
  (existsUnique_gaussNodes hs hn).choose

private lemma gaussNode_spec (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (gaussNode hs hn) ∧
      (∀ j, gaussNode hs hn j ∈ Set.Ioo a b) ∧
      (∀ j, (p n).eval (gaussNode hs hn j) = 0) ∧
      {t : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ jacobiMatrix α β n *ᵥ v = t • v} =
        Set.range (gaussNode hs hn) :=
  (existsUnique_gaussNodes hs hn).choose_spec.1

/-- The Gaussian quadrature nodes `gaussNode hs hn` are strictly increasing
(`x_0 < … < x_{n-1}`). -/
theorem strictMono_gaussNode
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (gaussNode hs hn) :=
  (gaussNode_spec hs hn).1

/-- Every Gaussian quadrature node lies strictly inside `(a, b)`. -/
theorem gaussNode_mem_Ioo
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    gaussNode hs hn j ∈ Set.Ioo a b :=
  (gaussNode_spec hs hn).2.1 j

/-- Every Gaussian quadrature node lies in the compact interval `[a, b]`. -/
theorem gaussNode_mem_Icc
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    gaussNode hs hn j ∈ Set.Icc a b :=
  Set.Ioo_subset_Icc_self (gaussNode_mem_Ioo hs hn j)

/-- Every Gaussian quadrature node is a root of `p n`. -/
@[simp, grind =]
theorem eval_gaussNode
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (p n).eval (gaussNode hs hn j) = 0 :=
  (gaussNode_spec hs hn).2.2.1 j

/-- Uniqueness of the strictly ordered Gaussian nodes: any strictly increasing family of `n`
roots of `p n` coincides with `gaussNode hs hn`. -/
theorem eq_gaussNode_of_strictMono_of_eval_eq_zero
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → ℝ} (hy_mono : StrictMono y) (hy_root : ∀ j, (p n).eval (y j) = 0) :
    y = gaussNode hs hn := by
  have hy_fac := poly_eq_leadingCoeff_mul_prod_roots hs hy_mono.injective hy_root
  have hrange : Set.range y = Set.range (gaussNode hs hn) := by
    ext t
    have hmem_gn : t ∈ Set.range (gaussNode hs hn) ↔ (p n).eval t = 0 := by
      rw [← (gaussNode_spec hs hn).2.2.2, Set.mem_ofPred,
        exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero hs hn]
    rw [hmem_gn]
    constructor
    · rintro ⟨j, rfl⟩
      exact hy_root j
    · intro ht
      rw [hy_fac, eval_mul, eval_C, eval_prod, mul_eq_zero] at ht
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp (ht.resolve_left (hs.leadingCoeff_pos n).ne')
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      exact ⟨j, hj.symm⟩
  exact (existsUnique_gaussNodes hs hn).choose_spec.2 y ⟨hy_mono, fun j ↦ by
    have hmem : y j ∈ Set.range (gaussNode hs hn) := hrange ▸ Set.mem_range_self j
    obtain ⟨k, hk⟩ := hmem
    exact hk ▸ gaussNode_mem_Ioo hs hn k,
    hy_root, (gaussNode_spec hs hn).2.2.2.trans hrange.symm⟩

/-- A real number `t` is an eigenvalue of `jacobiMatrix α β n` if and only if `t` is one of the
Gaussian nodes `gaussNode hs hn j`. -/
theorem exists_ne_zero_mulVec_jacobiMatrix_iff
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (∃ v : Fin n → ℝ, v ≠ 0 ∧ jacobiMatrix α β n *ᵥ v = t • v) ↔
      ∃ j : Fin n, gaussNode hs hn j = t := by
  have hset := Set.ext_iff.mp (gaussNode_spec hs hn).2.2.2 t
  simpa using hset

/-- Roots of `p n` in `ℝ` are precisely the `n` Gaussian quadrature nodes `gaussNode hs hn j`. -/
theorem eval_eq_zero_iff_exists_gaussNode
    (hs : IsThreeTermOrthonormalSystem a b μ p α β) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (p n).eval t = 0 ↔ ∃ j : Fin n, gaussNode hs hn j = t :=
  (exists_ne_zero_mulVec_jacobiMatrix_iff_eval_eq_zero hs hn t).symm.trans
    (exists_ne_zero_mulVec_jacobiMatrix_iff hs hn t)

end GaussNodes

end Polynomial

end
