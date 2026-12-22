module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Kaniel–Paige–Saad Chebyshev Convergence Theory for Hermitian Lanczos

Paper-independent numerical linear algebra infrastructure establishing the Kaniel–Paige–Saad
convergence theorem for Ritz values of the real Hermitian three-term Lanczos iteration
(`Matrix.lanczosT`) under standard Lean axioms, building on Mathlib's Chebyshev estimates
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema`):

1. **Lanczos Ritz-value interlacing (`Matrix.IsHermitian.eigenvalues₀_lanczosT_le`)**:
   for a real Hermitian matrix $A$ and non-breakdown Krylov subspace of dimension $k$, every
   sorted Ritz value satisfies $\nu_i \le \mu_i$.
2. **Kaniel–Paige–Saad Chebyshev convergence theorem**:
   sharp rational bound `sub_eigenvalues₀_lanczosT_le_chebyshev_frac`, squared bound
   `sub_eigenvalues₀_lanczosT_le_chebyshev`, and linear corollary
   `sub_eigenvalues₀_lanczosT_le_chebyshev_linear`.
3. **Non-vacuity and sharpness witnesses**:
   explicit `Fin 2` and `Fin 3` real symmetric witnesses (`Matrix.exists_kanielPaigeSaad_fin_two`
   and `Matrix.exists_kanielPaigeSaad_fin_three`).

## Main declarations

- `Matrix.IsHermitian.eigenvalues₀_lanczosT_le`,
  `Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev_frac`,
  `Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev`,
  `Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev_linear`.
- `Matrix.exists_kanielPaigeSaad_fin_two`, `Matrix.exists_kanielPaigeSaad_fin_three`.

## References

* Haibo Li, *Characterizing GSVD by singular value expansion of linear operators and its
  computation*, arXiv:2404.00655 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Lanczos Ritz-Value Interlacing and Kaniel–Paige–Saad Chebyshev Convergence -/

namespace Matrix

open Polynomial

section Interlacing

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma card_krylov_le {A : Matrix I I ℝ} {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k) :
    k ≤ Fintype.card I := by
  calc k = Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) := hdim.symm
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ I) := Submodule.finrank_le _
    _ = Fintype.card I := finrank_euclideanSpace

/-- **Upper Ritz-value interlacing for Hermitian Lanczos**: under `A.IsHermitian` and
non-breakdown `finrank ℝ (krylovSubspace A.toEuclideanLin v k) = k`, every sorted Ritz value
`νᵢ` of `A.lanczosT v k` is at most the `i`-th largest eigenvalue `μᵢ` of `A`. -/
theorem IsHermitian.eigenvalues₀_lanczosT_le {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k) (i : Fin k) :
    (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) ≤
      hA.eigenvalues₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by
        calc k = Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) := hdim.symm
          _ ≤ Module.finrank ℝ (EuclideanSpace ℝ I) := Submodule.finrank_le _
          _ = Fintype.card I := finrank_euclideanSpace)⟩ := by
  have hkI : k ≤ Fintype.card I := card_krylov_le hdim
  have hinter := Interlaces.conjTranspose_mul_mul hA (conjTranspose_lanczosQ_mul_self hA hdim)
  let hT_comp := isHermitian_conjTranspose_mul_mul (lanczosQ A v k) hA
  let hT := isHermitian_lanczosT hA v k
  let i0 : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm i
  have hrev_le := hinter.eigenvaluesInc_le i0.rev
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (conjTranspose_lanczosQ_mul_mul hA hdim) hT_comp hT
  have hlhs : hT_comp.eigenvaluesInc i0.rev = hT.eigenvalues₀ i0 := by
    rw [congrFun hcongr i0.rev, hT.eigenvaluesInc_rev_eq_eigenvalues₀]
  have hrhs : hA.eigenvaluesInc
      ⟨i0.rev.val + (Fintype.card I - Fintype.card (Fin k)), by
        have := i0.rev.isLt; have := hinter.card_le; omega⟩ =
      hA.eigenvalues₀ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkI⟩ := by
    rw [IsHermitian.eigenvaluesInc_def]
    refine congrArg hA.eigenvalues₀ (Fin.ext ?_)
    simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin, i0]
    have hi : i.val < k := i.isLt
    omega
  rwa [hlhs, hrhs] at hrev_le

end Interlacing

private lemma norm_sq_eq_sum_inner_sq {I ι : Type*} [Fintype I] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ I)) (w : EuclideanSpace ℝ I) :
    ‖w‖ ^ 2 = ∑ m : ι, (inner ℝ (b m) w) ^ 2 := by
  rw [← b.sum_sq_norm_inner_right w]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

section KanielPaigeSaad

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_eigenvectorBasis_apply {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (m : Fin (Fintype.card I)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
    A.toEuclideanLin (hA.eigenvectorBasis (e m)) =
      hA.eigenvalues₀ m • hA.eigenvectorBasis (e m) := by
  intro e
  apply WithLp.ofLp_injective 2
  have hmul := hA.mulVec_eigenvectorBasis (e m)
  have heig : hA.eigenvalues (e m) = hA.eigenvalues₀ m := by simp [IsHermitian.eigenvalues, e]
  simpa [toEuclideanLin, toLpLin_apply, heig] using hmul

private lemma aeval_toEuclideanLin_eigenvector (A : Matrix I I ℝ)
    (p : ℝ[X]) (u : EuclideanSpace ℝ I) (μ : ℝ) (hu : A.toEuclideanLin u = μ • u) :
    aeval A.toEuclideanLin p u = p.eval μ • u := by
  have hpow : ∀ m : ℕ, (A.toEuclideanLin ^ m) u = μ ^ m • u := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hu, smul_smul,
        pow_succ', mul_comm μ]
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add, add_smul, map_add, LinearMap.add_apply, hf, hg]
  | monomial m c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, eval_monomial, hpow m, smul_smul]

private lemma inner_eigenvector_aeval (A : Matrix I I ℝ)
    (b : OrthonormalBasis (Fin (Fintype.card I)) ℝ (EuclideanSpace ℝ I))
    {μ : Fin (Fintype.card I) → ℝ} (hb : ∀ m, A.toEuclideanLin (b m) = μ m • b m)
    (p : ℝ[X]) (v : EuclideanSpace ℝ I) (m : Fin (Fintype.card I)) :
    inner ℝ (b m) (aeval A.toEuclideanLin p v) = p.eval (μ m) * inner ℝ (b m) v := by
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum, inner_sum, Finset.sum_eq_single m]
  · rw [map_smul, aeval_toEuclideanLin_eigenvector A p (b m) (μ m) (hb m),
      smul_comm, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 m, one_pow, mul_one, mul_comm]
  · intro l _ hlm
    rw [map_smul, aeval_toEuclideanLin_eigenvector A p (b l) (μ l) (hb l),
      inner_smul_right, inner_smul_right, b.orthonormal.inner_eq_zero hlm.symm,
      mul_zero, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma inner_self_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] (A : Matrix I I ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ I))
    {μ : ι → ℝ} (hb : ∀ m, A.toEuclideanLin (b m) = μ m • b m) (w : EuclideanSpace ℝ I) :
    inner ℝ w (A.toEuclideanLin w) = ∑ m, μ m * (inner ℝ (b m) w) ^ 2 := by
  conv_lhs => rw [← b.sum_repr' w]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [map_smul, hb m, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 m, one_pow, mul_one, starRingEnd_apply,
      star_trivial]
    ring
  · intro l _ hlm
    rw [map_smul, hb l, inner_smul_left, inner_smul_right, inner_smul_right,
      b.orthonormal.inner_eq_zero hlm.symm, mul_zero, mul_zero, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma lanczos_ritz_orthog_and_rayleigh {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    (i : Fin k) {r : ℝ[X]} (hr_deg : r.natDegree < k)
    (hroots : ∀ j : Fin k, j.val < i.val →
      r.eval ((isHermitian_lanczosT hA v k).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm j)) = 0) :
    let w := aeval A.toEuclideanLin r v
    let νi := (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i)
    inner ℝ w (A.toEuclideanLin w) ≤ νi * ‖w‖ ^ 2 := by
  intro w νi
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have : NeZero k := ⟨hk_pos.ne'⟩
  let hT := isHermitian_lanczosT hA v k
  let eT := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  let bT0 : OrthonormalBasis (Fin (Fintype.card (Fin k))) ℝ (EuclideanSpace ℝ (Fin k)) :=
    hT.eigenvectorBasis.reindex eT.symm
  let bT : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    bT0.reindex (finCongr (Fintype.card_fin k))
  let ν : Fin k → ℝ := fun j ↦ hT.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)
  have hbT0_eig : ∀ j : Fin (Fintype.card (Fin k)),
      (lanczosT A v k).toEuclideanLin (bT0 j) = hT.eigenvalues₀ j • bT0 j := fun j ↦ by
    simpa [bT0, OrthonormalBasis.reindex_apply] using toEuclideanLin_eigenvectorBasis_apply hT j
  have hbT_eig : ∀ j : Fin k, (lanczosT A v k).toEuclideanLin (bT j) = ν j • bT j := fun j ↦ by
    simpa [bT, ν, OrthonormalBasis.reindex_apply] using
      hbT0_eig (Fin.cast (Fintype.card_fin k).symm j)
  let z : Fin k → EuclideanSpace ℝ I := fun j ↦ (lanczosQ A v k).toEuclideanLin (bT j)
  have hQ : (lanczosQ A v k)ᴴ * lanczosQ A v k = 1 := conjTranspose_lanczosQ_mul_self hA hdim
  have hQ_inner : ∀ x y : EuclideanSpace ℝ (Fin k),
      inner ℝ ((lanczosQ A v k).toEuclideanLin x) ((lanczosQ A v k).toEuclideanLin y) =
        inner ℝ x y := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : ((lanczosQ A v k)ᴴ).toEuclideanLin ((lanczosQ A v k).toEuclideanLin y) = y := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hQ, toLpLin_one,
        LinearMap.id_apply]
    rw [hcomp]
  have hz_orth : Orthonormal ℝ z := by
    refine ⟨fun j ↦ ?_, fun j l hjl ↦ (hQ_inner (bT j) (bT l)).trans
      (bT.orthonormal.inner_eq_zero hjl)⟩
    have hself : inner ℝ (bT j) (bT j) = 1 := by
      rw [real_inner_self_eq_norm_sq, bT.orthonormal.1 j, one_pow]
    rw [norm_eq_sqrt_real_inner, hQ_inner, hself, Real.sqrt_one]
  let u : EuclideanSpace ℝ (Fin k) :=
    ‖v‖ • WithLp.toLp 2 ((aeval (lanczosT A v k) r) *ᵥ Pi.single 0 1)
  have hw_eq_Qu : w = (lanczosQ A v k).toEuclideanLin u := by
    apply WithLp.ofLp_injective 2
    have hlin : (aeval A.toEuclideanLin r v).ofLp = (aeval A r) *ᵥ v.ofLp := by
      rw [aeval_toEuclideanLin_eq]; rfl
    have heq := lanczos_aeval_mulVec_eq_of_natDegree_lt A v hr_deg
    simpa [w, u, hlin, toEuclideanLin, toLpLin_apply, mulVec_smul] using heq
  have hw_expand : w = ∑ j : Fin k, inner ℝ (z j) w • z j := by
    have hw_in_span : w ∈ Submodule.span ℝ (Set.range z) := by
      rw [hw_eq_Qu, ← bT.sum_repr' u, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_in_span
    have hc_eq : ∀ j : Fin k, c j = inner ℝ (z j) w := fun j ↦ by
      rw [← hc, inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hz_orth.1 j, one_pow, mul_one]
      · intro l _ hlj; rw [inner_smul_right, hz_orth.inner_eq_zero hlj.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc w = ∑ j : Fin k, c j • z j := hc.symm
      _ = ∑ j : Fin k, inner ℝ (z j) w • z j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j]
  have hz_inner_Aw : ∀ j l : Fin k, inner ℝ (z j) (A.toEuclideanLin (z l)) =
      inner ℝ (bT j) ((lanczosT A v k).toEuclideanLin (bT l)) := fun j l ↦ by
    have hQTQ : (lanczosQ A v k)ᴴ * A * lanczosQ A v k = lanczosT A v k :=
      conjTranspose_lanczosQ_mul_mul hA hdim
    have hcomp : ((lanczosQ A v k)ᴴ).toEuclideanLin
        (A.toEuclideanLin ((lanczosQ A v k).toEuclideanLin (bT l))) =
        (lanczosT A v k).toEuclideanLin (bT l) := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← Matrix.mul_assoc, hQTQ]
    dsimp only [z]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hcomp]
  have hz_orth_w : ∀ j : Fin k, j.val < i.val → inner ℝ (z j) w = 0 := fun j hj ↦ by
    rw [hw_eq_Qu, hQ_inner]
    have hu_eq : u = ‖v‖ • aeval (lanczosT A v k).toEuclideanLin r
        (WithLp.toLp 2 (Pi.single 0 1)) := by
      apply WithLp.ofLp_injective 2
      simp only [u, WithLp.ofLp_smul, aeval_toEuclideanLin_eq]
      rfl
    let j0 : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm j
    have hbT_eq : bT j = bT0 j0 := by simp [bT, bT0, j0, OrthonormalBasis.reindex_apply]
    rw [hu_eq, inner_smul_right, hbT_eq, inner_eigenvector_aeval _ bT0 hbT0_eig r _ j0,
      hroots j hj, zero_mul, mul_zero]
  have hnorm_w : ‖w‖ ^ 2 = ∑ j : Fin k, (inner ℝ (z j) w) ^ 2 := by
    rw [hw_eq_Qu]
    have hnorm_Qu : ‖(lanczosQ A v k).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hQ_inner, real_inner_self_eq_norm_sq]
    rw [hnorm_Qu]
    simp only [z, hQ_inner]
    exact norm_sq_eq_sum_inner_sq bT u
  have hray_w : inner ℝ w (A.toEuclideanLin w) = ∑ j : Fin k, ν j * (inner ℝ (z j) w) ^ 2 := by
    conv_lhs => rw [hw_expand]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [map_smul, inner_smul_left, inner_smul_right, hz_inner_Aw j j, hbT_eig j,
        inner_smul_right, real_inner_self_eq_norm_sq, bT.orthonormal.1 j, one_pow, mul_one,
        starRingEnd_apply, star_trivial]
      ring
    · intro l _ hlj
      rw [map_smul, inner_smul_left, inner_smul_right, hz_inner_Aw j l, hbT_eig l,
        inner_smul_right, bT.orthonormal.inner_eq_zero hlj.symm, mul_zero, mul_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hray_w, hnorm_w, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j.val < i.val
  · simp [hz_orth_w j hj]
  · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
    have hν_le : ν j ≤ νi := hT.eigenvalues₀_antitone (by
      simpa only [Fin.le_def, Fin.val_cast] using hij)
    exact mul_le_mul_of_nonneg_right hν_le (sq_nonneg _)

private lemma kps_sq_div_le (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 :=
  div_le_self (sq_nonneg x) (by linarith [sq_nonneg x])

private lemma kps_sq_div_le_self {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / (1 + x ^ 2) ≤ x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg (x - 1))]

/-- **Kaniel–Paige–Saad Chebyshev Convergence Bound (Rational Form)**:
for a real Hermitian matrix `A : Matrix I I ℝ` of size `n = Fintype.card I > 0` with decreasing
eigenvalues `μ₀ ≥ μ₁ ≥ ... ≥ μ_{n-1}` and orthonormal eigenvectors `φ_m`, under $k$-step
Lanczos non-breakdown, gap separation `μ_{i+1} < μ_i` and `μ_{n-1} < μ_{i+1}`, preceding Ritz
separation `μ_i < ν_j` (`j < i`), and `⟪φ_i, v⟫ ≠ 0`, we have
`0 ≤ μ_i - ν_i ≤ (μ_0 - μ_{n-1}) * x^2 / (1 + x^2)` where
`x = κ_i * √tanSq_i / T_{k - (i + 1)}(1 + 2 γ_i)`. -/
theorem IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev_frac {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {n : ℕ} (hn : Fintype.card I = n) (hn_pos : 0 < n) (i : Fin k) (hi1 : i.val + 1 < n)
    (hsep : hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))
    (hbot : hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩))
    (hritz : ∀ j : Fin k, j.val < i.val →
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) <
        (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j))
    (hproj : inner ℝ
      (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
        (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) v ≠ 0) :
    let μ : Fin n → ℝ := fun j ↦ hA.eigenvalues₀ (Fin.cast hn.symm j)
    let ν : Fin k → ℝ := fun j ↦
      (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)
    let i0 : Fin n := ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩
    let ip1 : Fin n := ⟨i.val + 1, hi1⟩
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    let φ_i : EuclideanSpace ℝ I :=
      hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
        (Fin.cast hn.symm i0))
    let γ_i := (μ i0 - μ ip1) / (μ ip1 - μ last)
    let κ_i := ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val),
      (ν j - μ last) / (ν j - μ i0)
    let tanSq_i := (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2) / (inner ℝ φ_i v) ^ 2
    let chebVal := (Polynomial.Chebyshev.T ℝ ((k - (i.val + 1) : ℕ) : ℤ)).eval (1 + 2 * γ_i)
    let x := κ_i * Real.sqrt tanSq_i / chebVal
    0 ≤ μ i0 - ν i ∧ μ i0 - ν i ≤ (μ ⟨0, hn_pos⟩ - μ last) * (x ^ 2 / (1 + x ^ 2)) := by
  intro μ ν i0 ip1 last φ_i γ_i κ_i tanSq_i chebVal x
  have hν_le_μ : ν i ≤ μ i0 := (hA.eigenvalues₀_lanczosT_le hdim i).trans_eq
    (congrArg hA.eigenvalues₀ (Fin.ext (by simp [i0])))
  refine ⟨sub_nonneg.mpr hν_le_μ, ?_⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  let b : OrthonormalBasis (Fin (Fintype.card I)) ℝ (EuclideanSpace ℝ I) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_eig : ∀ m : Fin (Fintype.card I),
      A.toEuclideanLin (b m) = hA.eigenvalues₀ m • b m := fun m ↦ by
    simpa [b, OrthonormalBasis.reindex_apply] using toEuclideanLin_eigenvectorBasis_apply hA m
  let m_i : Fin (Fintype.card I) := Fin.cast hn.symm i0
  have hφ_eq : b m_i = φ_i := by simp [b, m_i, φ_i, e]
  let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < i.val)
  let q : ℝ[X] := ∏ j ∈ S, (X - C (ν j))
  let degP : ℕ := k - (i.val + 1)
  have hden_pos : 0 < μ ip1 - μ last := sub_pos.mpr hbot
  have hγ_pos : 0 < γ_i := div_pos (sub_pos.mpr hsep) hden_pos
  have hcheb_ge_one : 1 ≤ chebVal :=
    Polynomial.Chebyshev.one_le_eval_T_real (degP : ℤ) (by linarith)
  have hcheb_pos : 0 < chebVal := zero_lt_one.trans_le hcheb_ge_one
  let ψ : ℝ[X] := C (2 / (μ ip1 - μ last)) * X - C ((μ ip1 + μ last) / (μ ip1 - μ last))
  let p : ℝ[X] := (Polynomial.Chebyshev.T ℝ (degP : ℤ)).comp ψ
  let r : ℝ[X] := q * p
  have hψ_deg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hp_deg : p.natDegree ≤ degP := by
    rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ degP, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left degP hψ_deg).trans (Nat.mul_one degP).le
  have hq_deg : q.natDegree ≤ S.card := by
    calc q.natDegree ≤ ∑ j ∈ S, (X - C (ν j)).natDegree := natDegree_prod_le S _
      _ = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _
      _ = S.card := by simp
  have hS_card : S.card = i.val := by
    have him : S = Finset.map ⟨fun t : Fin i.val ↦ ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩
    rw [him, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hr_deg : r.natDegree < k := by
    have hi_lt : i.val < k := i.isLt
    have hsum : r.natDegree ≤ q.natDegree + p.natDegree := natDegree_mul_le
    omega
  have hr_roots : ∀ j : Fin k, j.val < i.val → r.eval (ν j) = 0 := fun j hj ↦ by
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [eval_mul, show q.eval (ν j) = 0 by
      rw [eval_prod]; exact Finset.prod_eq_zero hjS (by simp), zero_mul]
  let w := aeval A.toEuclideanLin r v
  have hray := lanczos_ritz_orthog_and_rayleigh hA hdim i hr_deg hr_roots
  have hray_sum := inner_self_toEuclideanLin_eq_sum A b hb_eig w
  have hnorm_sum := norm_sq_eq_sum_inner_sq b w
  have hbal : ∑ m : Fin (Fintype.card I),
      (hA.eigenvalues₀ m - ν i) * (inner ℝ (b m) w) ^ 2 ≤ 0 := by
    have hsub : inner ℝ w (A.toEuclideanLin w) - ν i * ‖w‖ ^ 2 ≤ 0 := sub_nonpos.mpr hray
    rw [hray_sum, hnorm_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ by ring)) hsub
  let above : Finset (Fin (Fintype.card I)) :=
    Finset.univ.filter (fun m : Fin (Fintype.card I) ↦ m.val < i.val)
  let below : Finset (Fin (Fintype.card I)) :=
    Finset.univ.filter (fun m : Fin (Fintype.card I) ↦ i.val < m.val)
  have hsplit_all :
      (μ i0 - ν i) * (inner ℝ (b m_i) w) ^ 2 ≤
        ∑ m ∈ above, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 +
        ∑ m ∈ below, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 := by
    have hdisj : Disjoint above below := Finset.disjoint_filter.mpr fun m _ hm1 hm2 ↦ by omega
    have hnot_i_ab : m_i ∉ above := by simp [above, m_i, i0]
    have hnot_i_be : m_i ∉ below := by simp [below, m_i, i0]
    have hunion : insert m_i (above ∪ below) = Finset.univ := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases lt_trichotomy m.val i.val with hlt | heq | hgt
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩))
      · exact Or.inl (Fin.ext (by simp [m_i, i0, heq]))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩))
    have hbal' :
        ∑ m ∈ Finset.univ, (hA.eigenvalues₀ m - ν i) * (inner ℝ (b m) w) ^ 2 ≤ 0 := hbal
    rw [← hunion, Finset.sum_insert fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hnot_i_ab h1
        · exact hnot_i_be h2,
      Finset.sum_union hdisj, show hA.eigenvalues₀ m_i = μ i0 by simp [μ, m_i]] at hbal'
    have hneg_ab : ∑ m ∈ above, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 =
        - ∑ m ∈ above, (hA.eigenvalues₀ m - ν i) * (inner ℝ (b m) w) ^ 2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hneg_be : ∑ m ∈ below, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 =
        - ∑ m ∈ below, (hA.eigenvalues₀ m - ν i) * (inner ℝ (b m) w) ^ 2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have habove_le : ∑ m ∈ above, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ ?_
    have hle_i : m ≤ m_i := Fin.le_def.mpr (by
      simpa [m_i, i0] using (Finset.mem_filter.mp hm).2.le)
    have hμ_ge : μ i0 ≤ hA.eigenvalues₀ m := by simpa [μ, m_i] using hA.eigenvalues₀_antitone hle_i
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  let F := (inner ℝ (b m_i) w) ^ 2
  let B := ∑ m ∈ below, (inner ℝ (b m) w) ^ 2
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbelow_le :
      ∑ m ∈ below, (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 ≤ (ν i - μ last) * B := by
    have hterm : ∀ m ∈ below,
        (ν i - hA.eigenvalues₀ m) * (inner ℝ (b m) w) ^ 2 ≤
          (ν i - μ last) * (inner ℝ (b m) w) ^ 2 := fun m _ ↦ by
      have hlast_le : μ last ≤ hA.eigenvalues₀ m := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by
        have := m.isLt; simp only [Fin.val_cast, last]; omega))
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum])
  have hFB_ineq : (μ i0 - ν i) * (F + B) ≤ (μ ⟨0, hn_pos⟩ - μ last) * B := by
    have h1 : (μ i0 - ν i) * F ≤ (ν i - μ last) * B := by linarith
    have h2 : (μ i0 - ν i) * (F + B) ≤ (μ i0 - μ last) * B := by linarith
    have h0_le : μ i0 ≤ μ ⟨0, hn_pos⟩ := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simp))
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hB_nonneg)
  have hψ_i0 : ψ.eval (μ i0) = 1 + 2 * γ_i := by
    simp only [ψ, eval_sub, eval_mul, eval_C, eval_X, γ_i]
    field_simp [hden_pos.ne']
    ring
  have hp_i0 : p.eval (μ i0) = chebVal := by rw [eval_comp, hψ_i0]
  have hq_i0_pos : 0 < |q.eval (μ i0)| := by
    rw [eval_prod, Finset.abs_prod]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hlt := hritz j (Finset.mem_filter.mp hj).2
    simp only [eval_sub, eval_X, eval_C]
    exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt (by simpa [μ, i0, ν] using hlt)))
  have hinner_w : ∀ m : Fin (Fintype.card I),
      inner ℝ (b m) w = q.eval (hA.eigenvalues₀ m) * p.eval (hA.eigenvalues₀ m) *
        inner ℝ (b m) v := fun m ↦ by
    simpa [w, r, eval_mul, mul_assoc] using inner_eigenvector_aeval A b hb_eig r v m
  have hF_eq : F = q.eval (μ i0) ^ 2 * chebVal ^ 2 * (inner ℝ φ_i v) ^ 2 := by
    have hmi := hinner_w m_i
    rw [hφ_eq, show hA.eigenvalues₀ m_i = μ i0 from rfl, hp_i0] at hmi
    dsimp only [F]
    rw [hφ_eq, hmi]
    ring
  have hF_pos : 0 < F := by
    rw [hF_eq]
    exact mul_pos (mul_pos (sq_pos_iff.mpr (abs_pos.mp hq_i0_pos))
      (sq_pos_iff.mpr hcheb_pos.ne')) (sq_pos_iff.mpr hproj)
  let M_num : ℝ := ∏ j ∈ S, (ν j - μ last)
  let M_den : ℝ := ∏ j ∈ S, (ν j - μ i0)
  have hM_den_pos : 0 < M_den := Finset.prod_pos fun j hj ↦
    sub_pos.mpr (by simpa [μ, i0, ν] using hritz j (Finset.mem_filter.mp hj).2)
  have hM_num_nonneg : 0 ≤ M_num := Finset.prod_nonneg fun j hj ↦ by
    have hlast_le_i0 : μ last ≤ μ i0 := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by
      simp only [Fin.val_cast, i0, last]; omega))
    have hlt' : μ i0 < ν j := by simpa [μ, i0, ν] using hritz j (Finset.mem_filter.mp hj).2
    linarith
  have hκ_eq : κ_i = M_num / M_den := by
    dsimp only [κ_i, M_num, M_den, S]
    rw [Finset.prod_div_distrib]
  have hq_i0_eq : |q.eval (μ i0)| = M_den := by
    rw [eval_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hlt : μ i0 < ν j := by simpa [μ, i0, ν] using hritz j (Finset.mem_filter.mp hj).2
    simp only [eval_sub, eval_X, eval_C]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  have hB_bound : B ≤ M_num ^ 2 * (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2) := by
    have hterm : ∀ m ∈ below,
        (inner ℝ (b m) w) ^ 2 ≤ M_num ^ 2 * (inner ℝ (b m) v) ^ 2 := fun m hm ↦ by
      have hm_gt : i.val < m.val := (Finset.mem_filter.mp hm).2
      have hμ_le_ip1 : hA.eigenvalues₀ m ≤ μ ip1 := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by
        simp only [Fin.val_cast, ip1]; omega))
      have hlast_le_μ : μ last ≤ hA.eigenvalues₀ m := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by
        have := m.isLt; simp only [Fin.val_cast, last]; omega))
      have hψ_mem : ψ.eval (hA.eigenvalues₀ m) ∈ Set.Icc (-1 : ℝ) 1 := by
        have hev : ψ.eval (hA.eigenvalues₀ m) =
            (2 * hA.eigenvalues₀ m - (μ ip1 + μ last)) / (μ ip1 - μ last) := by
          simp only [ψ, eval_sub, eval_mul, eval_C, eval_X]; ring
        rw [hev]
        exact ⟨by rw [le_div_iff₀ hden_pos]; linarith, by rw [div_le_iff₀ hden_pos]; linarith⟩
      have hp_le : |p.eval (hA.eigenvalues₀ m)| ≤ 1 := by
        rw [eval_comp]
        exact Polynomial.Chebyshev.abs_eval_T_real_le_one (degP : ℤ) (abs_le.mpr hψ_mem)
      have hq_le : |q.eval (hA.eigenvalues₀ m)| ≤ M_num := by
        rw [eval_prod, Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
        have hlt : μ i0 < ν j := by simpa [μ, i0, ν] using hritz j (Finset.mem_filter.mp hj).2
        have hμm_lt_ν : hA.eigenvalues₀ m < ν j := lt_of_le_of_lt (hμ_le_ip1.trans hsep.le) hlt
        simp only [eval_sub, eval_X, eval_C]
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hμm_lt_ν)]
        linarith
      rw [hinner_w m]
      have hqp_sq : (q.eval (hA.eigenvalues₀ m) * p.eval (hA.eigenvalues₀ m)) ^ 2 ≤ M_num ^ 2 := by
        have hqp_abs : |q.eval (hA.eigenvalues₀ m) * p.eval (hA.eigenvalues₀ m)| ≤ M_num := by
          rw [abs_mul]
          calc |q.eval (hA.eigenvalues₀ m)| * |p.eval (hA.eigenvalues₀ m)|
              ≤ M_num * 1 := mul_le_mul hq_le hp_le (abs_nonneg _) hM_num_nonneg
            _ = M_num := mul_one _
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM_num_nonneg])
      calc (q.eval (hA.eigenvalues₀ m) * p.eval (hA.eigenvalues₀ m) * inner ℝ (b m) v) ^ 2
          = (q.eval (hA.eigenvalues₀ m) * p.eval (hA.eigenvalues₀ m)) ^ 2 *
              (inner ℝ (b m) v) ^ 2 := by ring
        _ ≤ M_num ^ 2 * (inner ℝ (b m) v) ^ 2 := mul_le_mul_of_nonneg_right hqp_sq (sq_nonneg _)
    have hnorm_v := norm_sq_eq_sum_inner_sq b v
    have hsub_sum : ∑ m ∈ below, (inner ℝ (b m) v) ^ 2 ≤ ‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2 := by
      rw [hnorm_v, ← hφ_eq]
      have hnot_be : m_i ∉ below := by simp [below, m_i, i0]
      have hsum_le : ∑ m ∈ insert m_i below, (inner ℝ (b m) v) ^ 2 ≤
          ∑ m : Fin (Fintype.card I), (inner ℝ (b m) v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_insert hnot_be] at hsum_le
      linarith
    calc B ≤ ∑ m ∈ below, M_num ^ 2 * (inner ℝ (b m) v) ^ 2 := Finset.sum_le_sum hterm
      _ = M_num ^ 2 * ∑ m ∈ below, (inner ℝ (b m) v) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ M_num ^ 2 * (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg _)
  have htan_nonneg : 0 ≤ tanSq_i := by
    have hle_norm : (inner ℝ φ_i v) ^ 2 ≤ ‖v‖ ^ 2 := by
      have hφ_norm : ‖φ_i‖ = 1 := hφ_eq ▸ b.orthonormal.1 m_i
      calc (inner ℝ φ_i v) ^ 2 = |inner ℝ φ_i v| ^ 2 := (sq_abs _).symm
        _ ≤ (‖φ_i‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm φ_i v) 2
        _ = ‖v‖ ^ 2 := by rw [hφ_norm, one_mul]
    exact div_nonneg (sub_nonneg.mpr hle_norm) (sq_nonneg _)
  have hratio : B / F ≤ x ^ 2 := by
    have hsqrt_sq : (Real.sqrt tanSq_i) ^ 2 = tanSq_i := Real.sq_sqrt htan_nonneg
    have hq_sq : q.eval (μ i0) ^ 2 = M_den ^ 2 := by
      rw [← sq_abs (q.eval (μ i0)), hq_i0_eq]
    have hx_sq : x ^ 2 = (M_num ^ 2 * tanSq_i) / (M_den ^ 2 * chebVal ^ 2) := by
      dsimp only [x]
      rw [hκ_eq]
      field_simp [hM_den_pos.ne', hcheb_pos.ne']
      rw [hsqrt_sq]
    rw [hx_sq, hF_eq, hq_sq]
    have hden1 : 0 < M_den ^ 2 * chebVal ^ 2 :=
      mul_pos (sq_pos_iff.mpr hM_den_pos.ne') (sq_pos_iff.mpr hcheb_pos.ne')
    have hden2 : 0 < (inner ℝ φ_i v) ^ 2 := sq_pos_iff.mpr hproj
    rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden1]
    have hnum_eq : M_num ^ 2 * (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2) =
        M_num ^ 2 * tanSq_i * (inner ℝ φ_i v) ^ 2 := by
      have hproj_sq : (inner ℝ φ_i v) ^ 2 ≠ 0 := pow_ne_zero 2 hproj
      dsimp only [tanSq_i]
      rw [mul_assoc, div_mul_cancel₀ _ hproj_sq]
    calc B * (M_den ^ 2 * chebVal ^ 2)
        ≤ (M_num ^ 2 * (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2)) * (M_den ^ 2 * chebVal ^ 2) :=
          mul_le_mul_of_nonneg_right hB_bound hden1.le
      _ = M_num ^ 2 * tanSq_i * (M_den ^ 2 * chebVal ^ 2 * (inner ℝ φ_i v) ^ 2) := by
          rw [hnum_eq]; ring
  have hfrac_mono : B / (F + B) ≤ x ^ 2 / (1 + x ^ 2) := by
    have h1 : B / (F + B) = (B / F) / (1 + B / F) := by
      field_simp [hF_pos.ne', (add_pos_of_pos_of_nonneg hF_pos hB_nonneg).ne']
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hratio]
  have hspread_nonneg : 0 ≤ μ ⟨0, hn_pos⟩ - μ last := by
    have h0_le : μ last ≤ μ ⟨0, hn_pos⟩ := hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simp))
    linarith
  have hFB_pos : 0 < F + B := add_pos_of_pos_of_nonneg hF_pos hB_nonneg
  calc μ i0 - ν i
      ≤ (μ ⟨0, hn_pos⟩ - μ last) * (B / (F + B)) := by
        rw [← le_div_iff₀ hFB_pos] at hFB_ineq
        exact hFB_ineq.trans_eq (by ring)
    _ ≤ (μ ⟨0, hn_pos⟩ - μ last) * (x ^ 2 / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrac_mono hspread_nonneg

/-- **Kaniel–Paige–Saad Chebyshev Convergence Theorem (Squared Bound)**:
under the hypotheses of `sub_eigenvalues₀_lanczosT_le_chebyshev_frac`,
`0 ≤ μ_i - ν_i ≤ (μ_0 - μ_{n-1}) * (κ_i * √tanSq_i / T_{k - (i + 1)}(1 + 2 γ_i)) ^ 2`. -/
theorem IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {n : ℕ} (hn : Fintype.card I = n) (hn_pos : 0 < n) (i : Fin k) (hi1 : i.val + 1 < n)
    (hsep : hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))
    (hbot : hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩))
    (hritz : ∀ j : Fin k, j.val < i.val →
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) <
        (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j))
    (hproj : inner ℝ
      (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
        (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) v ≠ 0) :
    0 ≤ hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) -
        (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) ∧
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) -
        (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) ≤
        (hA.eigenvalues₀ (Fin.cast hn.symm ⟨0, hn_pos⟩) -
          hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩)) *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val),
              ((isHermitian_lanczosT hA v k).eigenvalues₀
                  (Fin.cast (Fintype.card_fin k).symm j) -
                hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩)) /
              ((isHermitian_lanczosT hA v k).eigenvalues₀
                  (Fin.cast (Fintype.card_fin k).symm j) -
                hA.eigenvalues₀
                  (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) *
            Real.sqrt ((‖v‖ ^ 2 - (inner ℝ (hA.eigenvectorBasis
                (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
                  (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) v) ^ 2) /
              (inner ℝ (hA.eigenvectorBasis
                (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
                  (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) v) ^ 2) /
            (Polynomial.Chebyshev.T ℝ ((k - (i.val + 1) : ℕ) : ℤ)).eval
              (1 + 2 * ((hA.eigenvalues₀
                  (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) -
                  hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩)) /
                (hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩) -
                  hA.eigenvalues₀
                    (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩))))) ^ 2 := by
  have hbase := hA.sub_eigenvalues₀_lanczosT_le_chebyshev_frac hdim hn hn_pos i hi1 hsep hbot hritz
    hproj
  exact ⟨hbase.1, hbase.2.trans (mul_le_mul_of_nonneg_left (kps_sq_div_le _)
    (sub_nonneg.mpr (hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simp)))))⟩

/-- **Kaniel–Paige–Saad Chebyshev Convergence Corollary (Linear Form)**:
deduces `μ_i - ν_i ≤ (μ_0 - μ_{n-1}) * (κ_i * √tanSq_i / T_{k - (i + 1)}(1 + 2 γ_i))`
directly from `x^2 / (1 + x^2) ≤ x` for `x ≥ 0`. -/
theorem IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev_linear {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ I} {k : ℕ}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k)
    {n : ℕ} (hn : Fintype.card I = n) (hn_pos : 0 < n) (i : Fin k) (hi1 : i.val + 1 < n)
    (hsep : hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))
    (hbot : hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) <
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩))
    (hritz : ∀ j : Fin k, j.val < i.val →
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) <
        (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j))
    (hproj : inner ℝ
      (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
        (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))) v ≠ 0) :
    let μ := fun j : Fin n ↦ hA.eigenvalues₀ (Fin.cast hn.symm j)
    let ν := fun j : Fin k ↦
      (isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)
    let φ_i := hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
      (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩))
    let γ_i := (μ ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩ - μ ⟨i.val + 1, hi1⟩) /
      (μ ⟨i.val + 1, hi1⟩ - μ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩)
    let κ_i := ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val),
      (ν j - μ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) /
        (ν j - μ ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩)
    let tanSq_i := (‖v‖ ^ 2 - (inner ℝ φ_i v) ^ 2) / (inner ℝ φ_i v) ^ 2
    let chebVal := (Polynomial.Chebyshev.T ℝ ((k - (i.val + 1) : ℕ) : ℤ)).eval (1 + 2 * γ_i)
    0 ≤ μ ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩ - ν i ∧
      μ ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩ - ν i ≤
        (μ ⟨0, hn_pos⟩ - μ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) *
          (κ_i * Real.sqrt tanSq_i / chebVal) := by
  have hbase := hA.sub_eigenvalues₀_lanczosT_le_chebyshev_frac hdim hn hn_pos i hi1 hsep hbot hritz
    hproj
  have hspread : 0 ≤ hA.eigenvalues₀ (Fin.cast hn.symm ⟨0, hn_pos⟩) -
      hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) :=
    sub_nonneg.mpr (hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simp)))
  have hγ_pos : 0 < (hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val,
      Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) - hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val +
          1, hi1⟩)) /
      (hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val + 1, hi1⟩) -
        hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩)) :=
    div_pos (sub_pos.mpr hsep) (sub_pos.mpr hbot)
  have hcheb : 0 < (Polynomial.Chebyshev.T ℝ ((k - (i.val + 1) : ℕ) : ℤ)).eval (1 + 2 * _) :=
    zero_lt_one.trans_le (Polynomial.Chebyshev.one_le_eval_T_real _ (by linarith))
  have hκ : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < i.val),
      ((isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) -
        hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩)) /
      ((isHermitian_lanczosT hA v k).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) -
        hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩)) :=
    Finset.prod_nonneg fun j hj ↦ by
      have hlast_le : hA.eigenvalues₀ (Fin.cast hn.symm ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) ≤
          hA.eigenvalues₀ (Fin.cast hn.symm ⟨i.val, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩) :=
        hA.eigenvalues₀_antitone (Fin.le_def.mpr (by simp only [Fin.val_cast]; omega))
      have hlt' := hritz j (Finset.mem_filter.mp hj).2
      exact div_nonneg (by linarith) (by linarith)
  exact ⟨hbase.1, hbase.2.trans (mul_le_mul_of_nonneg_left
    (kps_sq_div_le_self (div_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) hcheb.le)) hspread)⟩

end KanielPaigeSaad

/-! ### 2. Non-Vacuity and Sharpness Witnesses on `Fin 2` and `Fin 3` -/

section Witness

private lemma eigenvalues₀_diagonal_antitone {n : ℕ} (d : Fin n → ℝ) (hd : Antitone d)
    (hD : (diagonal d).IsHermitian) (j : Fin (Fintype.card (Fin n))) :
    hD.eigenvalues₀ j = d (Fin.cast (Fintype.card_fin n) j) := by
  let d_rev : Fin n → ℝ := fun r ↦ d r.rev
  have hd_mono : Monotone d_rev := fun a b hab ↦ hd (Fin.rev_le_rev.mpr hab)
  have hD_rev : (diagonal d_rev).IsHermitian := isHermitian_diagonal d_rev
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ if a = b.rev then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext a b
    simp only [P, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply, star_trivial,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a.rev]
    · simp [Fin.rev_inj]
    · intro x _ hx; simp [hx]
    · intro hx; exact absurd (Finset.mem_univ a.rev) hx
  have hconj : Pᴴ * diagonal d_rev * P = diagonal d := by
    ext a b
    simp only [P, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply, star_trivial,
      diagonal_apply, d_rev]
    rw [Finset.sum_eq_single b.rev]
    · rw [Finset.sum_eq_single a.rev]
      · simp only [↓reduceIte, mul_one, one_mul, Fin.rev_rev, Fin.rev_inj]
      · intro x _ hx; simp [hx]
      · intro hx; exact absurd (Finset.mem_univ a.rev) hx
    · intro x _ hx; simp [hx]
    · intro hx; exact absurd (Finset.mem_univ b.rev) hx
  have hinter := IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hD_rev hP j.rev
  have hcongr := IsHermitian.eigenvaluesInc_congr hconj
    (isHermitian_conjTranspose_mul_mul P hD_rev) hD
  have h1 : hD.eigenvaluesInc j.rev = hD.eigenvalues₀ j := hD.eigenvaluesInc_rev_eq_eigenvalues₀ j
  have h2 : (isHermitian_conjTranspose_mul_mul P hD_rev).eigenvaluesInc j.rev =
      hD.eigenvaluesInc j.rev := congrFun hcongr j.rev
  have h3 := hD_rev.eigenvaluesInc_diagonal hd_mono j.rev
  rw [← h1, ← h2, hinter, h3]
  refine congrArg d (Fin.ext ?_)
  simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
  have hj : j.val < n := by simpa only [Fintype.card_fin] using j.isLt
  omega

/-- Non-vacuity and sharpness witness on `Fin 2`:
for `A = diag(2, 0)` and `v = (1, 1)` at `k = 1`, `ν_0 = 1 < 2 = μ_0`, showing strict
Ritz interlacing. -/
theorem exists_kanielPaigeSaad_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ∃ hA : A.IsHermitian,
        Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 1) = 1 ∧
        (isHermitian_lanczosT hA v 1).eigenvalues₀ ⟨0, by simp⟩ = 1 ∧
        hA.eigenvalues₀ ⟨0, by simp⟩ = 2 ∧
        (isHermitian_lanczosT hA v 1).eigenvalues₀ ⟨0, by simp⟩ <
          hA.eigenvalues₀ ⟨0, by simp⟩ := by
  let d : Fin 2 → ℝ := ![2, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA : A.IsHermitian := isHermitian_diagonal d
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [v] at h0
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 1) = 1 := by
    rw [Module.End.krylovSubspace_one, finrank_span_singleton hv_ne]
  have hd_anti : Antitone d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d]
  have hμ0 : hA.eigenvalues₀ ⟨0, by simp⟩ = 2 := by
    rw [eigenvalues₀_diagonal_antitone d hd_anti hA]; rfl
  have hT_eq : lanczosT A v 1 = diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    rw [lanczosT_apply_diag, lanczosDiag_zero, lanczosVec_zero, diagonal_apply]
    simp only [↓reduceIte]
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two]
      norm_num
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hinner : inner ℝ v (A.toEuclideanLin v) = 2 := by
      simp [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec_diagonal, Fin.sum_univ_two,
        A, d, v]
    rw [inner_smul_left, map_smul, inner_smul_right, hinner, hv_norm, starRingEnd_apply,
      star_trivial]
    calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2)
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 2 := by ring
      _ = 2⁻¹ * 2 := by rw [hsq]
      _ = 1 := by norm_num
  have hν0 : (isHermitian_lanczosT hA v 1).eigenvalues₀ ⟨0, by simp⟩ = 1 := by
    let D1 : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ : Fin 1 ↦ (1 : ℝ))
    have hD1 : D1.IsHermitian := isHermitian_diagonal _
    have hcongr := IsHermitian.eigenvaluesInc_congr hT_eq (isHermitian_lanczosT hA v 1) hD1
    have h1 : (isHermitian_lanczosT hA v 1).eigenvalues₀ ⟨0, by simp⟩ =
        (isHermitian_lanczosT hA v 1).eigenvaluesInc (⟨0, by simp⟩ : Fin _).rev := by
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
    rw [h1, congrFun hcongr _, IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ hD1]
    exact eigenvalues₀_diagonal_antitone (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ _ _ ↦ le_rfl) hD1 _
  exact ⟨A, v, hA, hdim, hν0, hμ0, by linarith⟩

/-- Non-vacuity witness on `Fin 3` satisfying all hypotheses of
`Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev` at `i = 0`, `k = 2`:
for `A = diag(3, 1, 0)` and `v = (1, 1, 1)`, all spectral-separation, Krylov-dimension, and
non-orthogonal projection assumptions hold jointly and yield an explicit strict bound. -/
theorem exists_kanielPaigeSaad_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      ∃ hA : A.IsHermitian,
        Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 ∧
        hA.eigenvalues₀ ⟨1, by simp⟩ < hA.eigenvalues₀ ⟨0, by simp⟩ ∧
        hA.eigenvalues₀ ⟨2, by simp⟩ < hA.eigenvalues₀ ⟨1, by simp⟩ ∧
        inner ℝ (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin 3) ⟨0, by simp⟩))
          v ≠ 0 ∧
        (isHermitian_lanczosT hA v 2).eigenvalues₀ ⟨0, by simp⟩ <
          hA.eigenvalues₀ ⟨0, by simp⟩ := by
  let d : Fin 3 → ℝ := ![3, 1, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hA : A.IsHermitian := isHermitian_diagonal d
  have hd_anti : Antitone d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d]
  have hμ : ∀ idx : Fin (Fintype.card (Fin 3)),
      hA.eigenvalues₀ idx = d (Fin.cast (Fintype.card_fin 3) idx) := fun idx ↦
    eigenvalues₀_diagonal_antitone d hd_anti hA idx
  have hAv_coord : ∀ idx : Fin 3, (A.toEuclideanLin v).ofLp idx = d idx := fun idx ↦ by
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, A, v]
    fin_cases idx <;> simp [d]
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 := by
    have hli : LinearIndependent ℝ (fun j : Fin 2 ↦ (A.toEuclideanLin ^ j.val) v) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrFun (congrArg WithLp.ofLp hc) 0
      have h1 := congrFun (congrArg WithLp.ofLp hc) 1
      rw [Fin.sum_univ_two] at h0 h1
      simp only [Fin.val_zero, pow_zero, one_apply_eq_self, Fin.val_one, pow_one,
        WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, hAv_coord] at h0 h1
      have hv0 : v.ofLp 0 = 1 := rfl
      have hv1 : v.ofLp 1 = 1 := rfl
      have hd0 : d 0 = 3 := rfl
      have hd1 : d 1 = 1 := rfl
      rw [hv0, hd0] at h0
      rw [hv1, hd1] at h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      fin_cases j
      · exact hc0
      · exact hc1
    have hspan : Module.End.krylovSubspace A.toEuclideanLin v 2 =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ (A.toEuclideanLin ^ j.val) v) := by
      rw [Module.End.krylovSubspace_def]
      congr 1; ext x
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
      exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hm⟩, hx⟩, fun ⟨m, hx⟩ ↦ ⟨m.val, m.isLt, hx⟩⟩
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hsep : hA.eigenvalues₀ ⟨1, by simp⟩ < hA.eigenvalues₀ ⟨0, by simp⟩ := by
    rw [hμ, hμ]; norm_num [d]
  have hbot : hA.eigenvalues₀ ⟨2, by simp⟩ < hA.eigenvalues₀ ⟨1, by simp⟩ := by
    rw [hμ, hμ]; norm_num [d]
  let e3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let φ0 := hA.eigenvectorBasis (e3 ⟨0, by simp⟩)
  have hφ0_eig : A.toEuclideanLin φ0 = (3 : ℝ) • φ0 := by
    have heq := toEuclideanLin_eigenvectorBasis_apply hA ⟨0, by simp⟩
    have hμ0 : hA.eigenvalues₀ ⟨0, by simp⟩ = 3 := by rw [hμ]; rfl
    simpa only [hμ0] using heq
  have hφ0_coord : φ0 1 = 0 ∧ φ0 2 = 0 := by
    have h1 := congrFun (congrArg WithLp.ofLp hφ0_eig) 1
    have h2 := congrFun (congrArg WithLp.ofLp hφ0_eig) 2
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, A, d] at h1 h2
    change 1 * φ0 1 = 3 * φ0 1 at h1
    change 0 * φ0 2 = 3 * φ0 2 at h2
    exact ⟨by linarith, by linarith⟩
  have hφ0_0 : |φ0 0| = 1 := by
    have hsq : ‖φ0‖ ^ 2 = (φ0 0) ^ 2 + (φ0 1) ^ 2 + (φ0 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
    rw [hA.eigenvectorBasis.orthonormal.1 _, hφ0_coord.1, hφ0_coord.2] at hsq
    simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt (show (φ0 0) ^ 2 = 1 by linarith)
  have hproj : inner ℝ φ0 v ≠ 0 := by
    have hin : inner ℝ φ0 v = φ0 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, hφ0_coord.1, hφ0_coord.2, v]
    rw [hin]
    intro h0
    rw [h0, abs_zero] at hφ0_0
    norm_num at hφ0_0
  have hν0_lt : (isHermitian_lanczosT hA v 2).eigenvalues₀ ⟨0, by simp⟩ <
      hA.eigenvalues₀ ⟨0, by simp⟩ := by
    have hle := hA.eigenvalues₀_lanczosT_le hdim ⟨0, by omega⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    let hT := isHermitian_lanczosT hA v 2
    let eT := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let bT0 := hT.eigenvectorBasis.reindex eT.symm
    let u0 := bT0 ⟨0, by simp⟩
    let z0 := (lanczosQ A v 2).toEuclideanLin u0
    have hQ : (lanczosQ A v 2)ᴴ * lanczosQ A v 2 = 1 := conjTranspose_lanczosQ_mul_self hA hdim
    have hQTQ : (lanczosQ A v 2)ᴴ * A * lanczosQ A v 2 = lanczosT A v 2 :=
      conjTranspose_lanczosQ_mul_mul hA hdim
    have hz0_norm : ‖z0‖ = 1 := by
      have hu0 : ‖u0‖ = 1 := bT0.orthonormal.1 _
      have hz0_sq : inner ℝ z0 z0 = 1 := by
        dsimp only [z0]
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : ((lanczosQ A v 2)ᴴ).toEuclideanLin
            ((lanczosQ A v 2).toEuclideanLin u0) = u0 := by
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hQ, toLpLin_one,
            LinearMap.id_apply]
        rw [hcomp, real_inner_self_eq_norm_sq, hu0, one_pow]
      rw [norm_eq_sqrt_real_inner, hz0_sq, Real.sqrt_one]
    have hz0_ray : inner ℝ z0 (A.toEuclideanLin z0) = 3 := by
      have hcomp : ((lanczosQ A v 2)ᴴ).toEuclideanLin
          (A.toEuclideanLin ((lanczosQ A v 2).toEuclideanLin u0)) =
          (lanczosT A v 2).toEuclideanLin u0 := by
        simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          ← Matrix.mul_assoc, hQTQ]
      have hz0_inner : inner ℝ z0 (A.toEuclideanLin z0) =
          inner ℝ u0 ((lanczosT A v 2).toEuclideanLin u0) := by
        dsimp only [z0]
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hcomp]
      have hu0_eig : (lanczosT A v 2).toEuclideanLin u0 = (3 : ℝ) • u0 := by
        have hμ0 : hA.eigenvalues₀ ⟨0, by simp⟩ = 3 := by rw [hμ]; rfl
        have h00 : (lanczosT A v 2).toEuclideanLin u0 = hT.eigenvalues₀ ⟨0, by simp⟩ • u0 := by
          simpa [bT0, u0, OrthonormalBasis.reindex_apply] using
            toEuclideanLin_eigenvectorBasis_apply hT ⟨0, by simp⟩
        have heig0 : hT.eigenvalues₀ ⟨0, by simp⟩ = 3 := heq.trans hμ0
        rwa [heig0] at h00
      rw [hz0_inner, hu0_eig, inner_smul_right, real_inner_self_eq_norm_sq,
        bT0.orthonormal.1 _, one_pow, mul_one]
    have hz0_in_span : z0 ∈ Module.End.krylovSubspace A.toEuclideanLin v 2 := by
      rw [← span_lanczosVec_eq_krylovSubspace hA hdim]
      have hz0_sum : z0 = ∑ j : Fin 2, u0.ofLp j • lanczosVec A v j := by
        apply WithLp.ofLp_injective 2
        ext idx
        simp only [z0, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_sum, lanczosQ_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hz0_sum]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hz0_coord12 : z0 1 = 0 ∧ z0 2 = 0 := by
      have hray_std : inner ℝ z0 (A.toEuclideanLin z0) =
          3 * (z0 0) ^ 2 + 1 * (z0 1) ^ 2 + 0 * (z0 2) ^ 2 := by
        simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec_diagonal, A,
          Fin.sum_univ_three, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        have hd0 : d 0 = 3 := rfl
        have hd1 : d 1 = 1 := rfl
        have hd2 : d 2 = 0 := rfl
        rw [hd0, hd1, hd2]
        ring
      have hnorm_std : (z0 0) ^ 2 + (z0 1) ^ 2 + (z0 2) ^ 2 = 1 := by
        have := congrArg (· ^ 2) hz0_norm
        rw [EuclideanSpace.norm_sq_eq] at this
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] at this
        exact this
      have hbal_std : 2 * (z0 1) ^ 2 + 3 * (z0 2) ^ 2 = 0 := by linarith
      exact ⟨by nlinarith [sq_nonneg (z0 1), sq_nonneg (z0 2)],
        by nlinarith [sq_nonneg (z0 1), sq_nonneg (z0 2)]⟩
    rw [Module.End.krylovSubspace_def] at hz0_in_span
    have hspan2 : Submodule.span ℝ ((fun j ↦ (A.toEuclideanLin ^ j) v) '' Set.Iio 2) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ (A.toEuclideanLin ^ j.val) v) := by
      congr 1; ext x
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
      exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hm⟩, hx⟩, fun ⟨m, hx⟩ ↦ ⟨m.val, m.isLt, hx⟩⟩
    rw [hspan2, Submodule.mem_span_range_iff_exists_fun] at hz0_in_span
    obtain ⟨c, hc⟩ := hz0_in_span
    have hc0_coord := congrFun (congrArg WithLp.ofLp hc) 0
    have hc1 := congrFun (congrArg WithLp.ofLp hc) 1
    have hc2 := congrFun (congrArg WithLp.ofLp hc) 2
    rw [Fin.sum_univ_two] at hc0_coord hc1 hc2
    simp only [Fin.val_zero, pow_zero, one_apply_eq_self, Fin.val_one, pow_one,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hAv_coord] at hc0_coord hc1 hc2
    have hv0 : v.ofLp 0 = 1 := rfl
    have hv1 : v.ofLp 1 = 1 := rfl
    have hv2 : v.ofLp 2 = 1 := rfl
    have hd0 : d 0 = 3 := rfl
    have hd1 : d 1 = 1 := rfl
    have hd2 : d 2 = 0 := rfl
    rw [hv0, hd0] at hc0_coord
    rw [hv1, hd1] at hc1
    rw [hv2, hd2] at hc2
    have hz0_0 : z0 0 = 0 := by linarith [hz0_coord12.1, hz0_coord12.2]
    have hnorm_zero : ‖z0‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [hz0_0, hz0_coord12.1, hz0_coord12.2]
    rw [hz0_norm, one_pow] at hnorm_zero
    norm_num at hnorm_zero
  exact ⟨A, v, hA, hdim, hsep, hbot, hproj, hν0_lt⟩

end Witness

end Matrix
