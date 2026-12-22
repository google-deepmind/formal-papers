/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Basic
import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic
import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.HermitianIsotropicPartition

/-!
# Subisotropic Rank-1 Selection and Iterated Complex Gram Selectors

Subisotropic and uniform-block selector consequences under standard Lean axioms of the complex
Hermitian Marcus–Spielman–Srivastava Theorem 1.4
(`PaperLib.Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq_complex`), culminating in the iterated
complex Gram selector theorem underlying the Bownik–Londner syndetic Riesz selector theorem:

1. **Subisotropic complex rank-1 selection
   (`PaperLib.Matrix.exists_sumVecMulVec_le_of_subisotropic_complex`)**:
   extends `PaperLib.Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq_complex` from exact isotropy
   `∑_i 𝔼[v_i v_i^*] = 1` to subisotropy `∑_i 𝔼[v_i v_i^*] ≤ 1` for all `0 ≤ ε`, handling
   `ε = 0` directly and splitting each positive-semidefinite defect outer product `g_k g_k^*` into
   `⌈1 / ε⌉` equally scaled copies when `0 < ε`.
2. **Hermitian block-selector quadratic-form bound
   (`PaperLib.Matrix.exists_blockSelector_quadForm_le_of_posSemidef_le`)**: for any
   positive-semidefinite `T : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ` (`1 ≤ r`) satisfying
   `T ≤ M • 1` and `(T p p).re ≤ α` (`0 < M`, `0 ≤ α`), selects `sel : Fin m → Fin r` whose
   `m × m` principal submatrix satisfies `(star z ⬝ᵥ T_sel *ᵥ z).re ≤ (√(M / r) + √α) ^ 2 * ∑_i
   ‖z_i‖ ^ 2`.
3. **Iterated complex Gram selector
   (`PaperLib.Matrix.exists_iteratedBlockSelector_quadForm_bounds`)**: combines an initial block
   thinning pass (reducing the Bessel upper bound `B > 0` to `1 + ε / 4` across blocks of size
   `r₁ ≥ 144 B / ε ^ 2`) with a contraction-complement pass on `1 - (1 + ε / 4)⁻¹ • G₁` across
   blocks of size `m₁ ≥ 4 / ε` to obtain a `(1 - ε, 1 + ε)`-bounded `K × K` principal submatrix.
4. **Explicit-constant `RCLike` Bessel Riesz selector
   (`PaperLib.InnerProductSpace.exists_riesz_selector_of_card_ge`)**: bridges unit-norm `B`-Bessel
   families over `[RCLike 𝕜]` to `PaperLib.Matrix.exists_iteratedBlockSelector_quadForm_bounds`
   with block-cardinality threshold `725 * B / ε ^ 3 ≤ (J j).card`.

## Main results

- `PaperLib.Matrix.exists_sumVecMulVec_le_of_subisotropic_complex`
- `PaperLib.Matrix.exists_blockSelector_quadForm_le_of_posSemidef_le`
- `PaperLib.Matrix.exists_iteratedBlockSelector_quadForm_bounds`
- `PaperLib.InnerProductSpace.exists_riesz_selector_of_card_ge`

## References

- A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) **182** (2015), no. 1, 327–350,
  doi:10.4007/annals.2015.182.1.8.
- M. Bownik, P. Casazza, A. W. Marcus, and D. Speegle, *Improved bounds in Weaver and Feichtinger
  conjectures*, J. Reine Angew. Math. **749** (2019), 267–293, doi:10.1515/crelle-2016-0032.
- M. Bownik and I. Londner, *On syndetic Riesz sequences*, Israel J. Math. **233** (2019), no. 1,
  113–131, doi:10.1007/s11856-019-1903-5.
* James Tian, *Normalized Orbit Frames and Essential Spectrum, II*, arXiv:2610.19545 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Hermitian Quadratic-Form Helpers -/

section Helpers

private theorem im_star_dotProduct_mulVec_eq_zero {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) (x : d → ℂ) :
    (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    calc star (star x ⬝ᵥ M *ᵥ x)
        = star (M *ᵥ x) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = star x ⬝ᵥ Mᴴ *ᵥ x := by rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ M *ᵥ x := by rw [hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private theorem posSemidef_iff_re_quadForm {d : Type*} [Fintype d] {M : Matrix d d ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : d → ℂ, 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ (Complex.nonneg_iff.mp (h x)).1⟩,
    fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ Complex.nonneg_iff.mpr ⟨h x, ?_⟩⟩⟩
  exact (im_star_dotProduct_mulVec_eq_zero hM x).symm

private theorem le_iff_re_quadForm {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : d → ℂ, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.le_iff, posSemidef_iff_re_quadForm]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x

private theorem isHermitian_real_smul_one {d : Type*} [DecidableEq d] (r : ℝ) :
    (r • (1 : Matrix d d ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one.eq]

private theorem re_star_dotProduct_vecMulVec_star {d : Type*} [Fintype d] (u y : d → ℂ) :
    (star y ⬝ᵥ (Matrix.vecMulVec u (star u)) *ᵥ y).re = ‖star u ⬝ᵥ y‖ ^ 2 := by
  have hmul : (Matrix.vecMulVec u (star u)) *ᵥ y = (star u ⬝ᵥ y) • u := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot : star y ⬝ᵥ u = star (star u ⬝ᵥ y) := by
    simp [dotProduct, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hdot, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, ← Complex.sq_norm]

private theorem posSemidef_vecMulVec_star {d : Type*} [Finite d] (u : d → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  let _ := Fintype.ofFinite d
  rw [posSemidef_iff_re_quadForm]
  refine ⟨?_, fun y ↦ ?_⟩
  · ext a b
    simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [re_star_dotProduct_vecMulVec_star]
    exact sq_nonneg _

private theorem posSemidef_eq_conjTranspose_mul_self {d : Type*} [Fintype d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ∃ K : Matrix d d ℂ, A = Kᴴ * K := by
  classical
  let U : Matrix d d ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix d d ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  refine ⟨D * star U, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (hA.eigenvalues_nonneg i))
    · simp [D, hij]
  calc A
      = ((Unitary.conjStarAlgAut ℂ (Matrix d d ℂ)) hA.isHermitian.eigenvectorUnitary)
          (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) :=
        hA.isHermitian.spectral_theorem
    _ = U * (D * D) * star U := by
        simp [U, Unitary.conjStarAlgAut_apply, hD_sq]
    _ = (U * D) * (D * star U) := by simp only [Matrix.mul_assoc]
    _ = ((star U)ᴴ * Dᴴ) * (D * star U) := by
        rw [hD_herm, show (star U)ᴴ = U from star_star U]
    _ = (D * star U)ᴴ * (D * star U) := by rw [Matrix.conjTranspose_mul]

private theorem re_star_dotProduct_self_eq_sum_sq {S : Type*} [Fintype S] (z : S → ℂ) :
    (star z ⬝ᵥ z).re = ∑ s : S, ‖z s‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]

private theorem im_star_dotProduct_self_eq_zero {S : Type*} [Fintype S] (z : S → ℂ) :
    (star z ⬝ᵥ z).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]

private theorem re_dotProduct_self_le_one_of_vecMulVec_le_one {d : Type*} [Fintype d]
    [DecidableEq d] {u : d → ℂ} (hle : Matrix.vecMulVec u (star u) ≤ (1 : Matrix d d ℂ)) :
    (star u ⬝ᵥ u).re ≤ 1 := by
  have hq := (le_iff_re_quadForm (posSemidef_vecMulVec_star u).isHermitian
    Matrix.isHermitian_one).mp hle u
  rw [re_star_dotProduct_vecMulVec_star, Matrix.one_mulVec] at hq
  have hnorm : ‖star u ⬝ᵥ u‖ ^ 2 = ((star u ⬝ᵥ u).re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, im_star_dotProduct_self_eq_zero u]
    ring
  have hnn : 0 ≤ (star u ⬝ᵥ u).re := by
    rw [re_star_dotProduct_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hnorm] at hq
  nlinarith

private theorem mul_conjTranspose_le_smul_one_of_conjTranspose_mul_le {S : Type*} [Fintype S]
    [DecidableEq S] {B : Matrix S S ℂ} {M : ℝ} (hM : 0 < M)
    (hle : Bᴴ * B ≤ M • (1 : Matrix S S ℂ)) :
    B * Bᴴ ≤ M • (1 : Matrix S S ℂ) := by
  rw [le_iff_re_quadForm (Matrix.isHermitian_mul_conjTranspose_self B)
    (isHermitian_real_smul_one M)]
  intro x
  let y : S → ℂ := Bᴴ *ᵥ x
  have hlhs : (star x ⬝ᵥ (B * Bᴴ) *ᵥ x).re = ∑ s : S, ‖y s‖ ^ 2 := by
    have heq : star x ⬝ᵥ (B * Bᴴ) *ᵥ x = star y ⬝ᵥ y := by
      dsimp [y]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [heq, re_star_dotProduct_self_eq_sum_sq]
  have hrhs : (star x ⬝ᵥ (M • (1 : Matrix S S ℂ)) *ᵥ x).re = M * ∑ s : S, ‖x s‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.re_ofReal_mul, re_star_dotProduct_self_eq_sum_sq]
  rw [hlhs, hrhs]
  set Y := ∑ s : S, ‖y s‖ ^ 2
  by_cases hY0 : Y = 0
  · rw [hY0]
    exact mul_nonneg hM.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_pos : 0 < Y := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hY0)
  have hy_dot : star y ⬝ᵥ y = star x ⬝ᵥ (B *ᵥ y) := by
    have hsy : star y = star x ᵥ* B := by
      dsimp [y]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hsy, ← Matrix.dotProduct_mulVec]
  have hBy_le : ∑ s : S, ‖(B *ᵥ y) s‖ ^ 2 ≤ M * Y := by
    have hq := (le_iff_re_quadForm (Matrix.isHermitian_conjTranspose_mul_self B)
      (isHermitian_real_smul_one M)).mp hle y
    have hBB : star y ⬝ᵥ (Bᴴ * B) *ᵥ y = star (B *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
      symm
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rwa [hBB, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.re_ofReal_mul, re_star_dotProduct_self_eq_sum_sq,
      re_star_dotProduct_self_eq_sum_sq] at hq
  have hcs1 : Y ≤ ∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖ := by
    calc Y = (star y ⬝ᵥ y).re := (re_star_dotProduct_self_eq_sum_sq y).symm
      _ ≤ ‖star x ⬝ᵥ (B *ᵥ y)‖ := by
          rw [← hy_dot]
          exact Complex.re_le_norm _
      _ ≤ ∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖ := by
          simpa [dotProduct, norm_mul] using
            norm_sum_le Finset.univ fun s ↦ star (x s) * (B *ᵥ y) s
  have hcs2 : Y * Y ≤ Y * (M * ∑ s : S, ‖x s‖ ^ 2) := by
    calc Y * Y = Y ^ 2 := (sq Y).symm
      _ ≤ (∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖) ^ 2 := pow_le_pow_left₀ hY_pos.le hcs1 2
      _ ≤ (∑ s : S, ‖x s‖ ^ 2) * (∑ s : S, ‖(B *ᵥ y) s‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ s : S, ‖x s‖ ^ 2) * (M * Y) :=
          mul_le_mul_of_nonneg_left hBy_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = Y * (M * ∑ s : S, ‖x s‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcs2 hY_pos

private theorem sum_fin_dite_lt {n K₀ : ℕ} (hle : n ≤ K₀) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    (∑ b : Fin K₀, if hb : b.val < n then f ⟨b.val, hb⟩ else 0) = ∑ a : Fin n, f a := by
  let emb : Fin n ↪ Fin K₀ := Fin.castLEEmb hle
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [emb]
  · intro b _ hb_not
    by_cases hb : b.val < n
    · exfalso
      exact hb_not (Finset.mem_map.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · simp [hb]

private theorem sum_equiv_univ_of_fintype {α β M : Type*} [Fintype α] [AddCommMonoid M]
    (hβ : Fintype β) (e : α ≃ β) (f : β → M) :
    ∑ a : α, f (e a) = ∑ b ∈ @Finset.univ β hβ, f b := by
  have huniv : @Finset.univ β hβ = Finset.univ.map e.toEmbedding := by
    ext b
    simp only [@Finset.mem_univ β hβ, Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding,
      true_and, true_iff]
    exact ⟨e.symm b, e.apply_symm_apply b⟩
  rw [huniv, Finset.sum_map]
  rfl

end Helpers

/-! ### 2. Subisotropic Rank-1 Sum Bound and Block-Selector Quadratic-Form Theorem -/

section SubisotropicAndBlockSelector

/-- **Subisotropic Complex Rank-1 Sum Bound**: if independent complex random vectors `v i` have
expected rank-1 outer-product sum `≤ 1` in Loewner order and expected squared Euclidean norm `≤ ε`
with `0 ≤ ε`, then some positive-probability realization satisfies
`∑ i, vecMulVec (v i (x i)) (star (v i (x i))) ≤ (1 + √ε) ^ 2 • 1`. -/
theorem exists_sumVecMulVec_le_of_subisotropic_complex
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℂ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a • Matrix.vecMulVec (v i a) (star (v i a)) ≤ (1 : Matrix d d ℂ))
    (htr : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a * (star (v i a) ⬝ᵥ v i a).re ≤ ε) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℂ) := by
  classical
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hex (i : Fin m) : ∃ a : κ i, 0 < p i a := by
      let _ := hκ i
      by_contra! hle
      have h0 : ∑ a : κ i, p i a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hle a
      linarith [hp_sum i]
    choose x hx_pos using hex
    have hv_zero (i : Fin m) : v i (x i) = 0 := by
      have hterm_nn (a : κ i) : 0 ≤ p i a * (star (v i a) ⬝ᵥ v i a).re := by
        refine mul_nonneg (hp_nn i a) ?_
        rw [re_star_dotProduct_self_eq_sum_sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle0 : p i (x i) * (star (v i (x i)) ⬝ᵥ v i (x i)).re ≤ 0 := by
        have hmem : x i ∈ @Finset.univ (κ i) (hκ i) := @Finset.mem_univ (κ i) (hκ i) (x i)
        exact (Finset.single_le_sum (fun a _ ↦ hterm_nn a) hmem).trans (htr i)
      have heq0 : p i (x i) * (star (v i (x i)) ⬝ᵥ v i (x i)).re = 0 :=
        le_antisymm hle0 (hterm_nn (x i))
      have hdot0 : (star (v i (x i)) ⬝ᵥ v i (x i)).re = 0 :=
        (mul_eq_zero.mp heq0).resolve_left (hx_pos i).ne'
      rw [re_star_dotProduct_self_eq_sum_sq] at hdot0
      ext s
      have hs0 : ‖v i (x i) s‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun t _ ↦ sq_nonneg (‖v i (x i) t‖)) (Finset.mem_univ s)).trans
          hdot0.le
      have hnorm0 : ‖v i (x i) s‖ = 0 := by nlinarith [norm_nonneg (v i (x i) s)]
      exact norm_eq_zero.mp hnorm0
    refine ⟨x, hx_pos, ?_⟩
    have hsum0 : ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hv_zero i]
    rw [hsum0, Real.sqrt_zero, add_zero, one_pow, one_smul, Matrix.le_iff, sub_zero]
    exact Matrix.PosSemidef.one
  · let S_exp : Matrix d d ℂ :=
      ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
        p i a • Matrix.vecMulVec (v i a) (star (v i a))
    have hS_psd : S_exp.PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
        fun i _ ↦ Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          Matrix.PosSemidef.zero fun a _ ↦ (posSemidef_vecMulVec_star (v i a)).smul (hp_nn i a)
    let C_mat : Matrix d d ℂ := 1 - S_exp
    have hC_psd : C_mat.PosSemidef := Matrix.le_iff.mp hsub
    obtain ⟨K_mat, hCK⟩ := posSemidef_eq_conjTranspose_mul_self hC_psd
    let N : ℕ := Fintype.card d
    let ed : Fin N ≃ d := (Fintype.equivFin d).symm
    let g₀ : Fin N → d → ℂ := fun k s ↦ star (K_mat (ed k) s)
    have hg₀_sum : ∑ k : Fin N, Matrix.vecMulVec (g₀ k) (star (g₀ k)) = C_mat := by
      ext s₁ s₂
      rw [hCK, Matrix.sum_apply, Matrix.mul_apply]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, g₀, star_star, Matrix.conjTranspose_apply]
      exact ed.sum_comp (fun t ↦ star (K_mat t s₁) * K_mat t s₂)
    have hg₀_norm (k : Fin N) : (star (g₀ k) ⬝ᵥ g₀ k).re ≤ 1 := by
      have hk_le_C : Matrix.vecMulVec (g₀ k) (star (g₀ k)) ≤ C_mat := by
        rw [Matrix.le_iff, ← hg₀_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          add_sub_cancel_left]
        exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          Matrix.PosSemidef.zero fun j _ ↦ posSemidef_vecMulVec_star (g₀ j)
      have hC_le_one : C_mat ≤ (1 : Matrix d d ℂ) := by
        rw [Matrix.le_iff]
        simpa [C_mat] using hS_psd
      exact re_dotProduct_self_le_one_of_vecMulVec_le_one (hk_le_C.trans hC_le_one)
    let L : ℕ := Nat.ceil (1 / ε)
    have hL_pos : 0 < L := Nat.ceil_pos.mpr (div_pos one_pos hε_pos)
    have hL_cast_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hL_inv_le : (L : ℝ)⁻¹ ≤ ε := by
      rw [inv_eq_one_div, div_le_iff₀ hL_cast_pos]
      have hceil : 1 / ε ≤ (L : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hε_pos] at hceil
      linarith
    let sL : ℝ := (Real.sqrt L)⁻¹
    have hsL_sq : sL * sL = (L : ℝ)⁻¹ := by
      dsimp [sL]
      rw [← mul_inv, Real.mul_self_sqrt hL_cast_pos.le]
    have hsL_sqC : (sL : ℂ) * (sL : ℂ) = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsL_sq
    let M_d : ℕ := N * L
    let eNL : Fin M_d ≃ Fin N × Fin L := finProdFinEquiv.symm
    let g : Fin M_d → d → ℂ := fun q s ↦ (sL : ℂ) * g₀ (eNL q).1 s
    have hg_sum : ∑ q : Fin M_d, Matrix.vecMulVec (g q) (star (g q)) = C_mat := by
      have hvec (k : Fin N) :
          Matrix.vecMulVec (fun s ↦ (sL : ℂ) * g₀ k s) (star (fun s ↦ (sL : ℂ) * g₀ k s)) =
            (L : ℝ)⁻¹ • Matrix.vecMulVec (g₀ k) (star (g₀ k)) := by
        ext s₁ s₂
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal, Matrix.smul_apply, Complex.real_smul]
        calc (sL : ℂ) * g₀ k s₁ * ((sL : ℂ) * (starRingEnd ℂ) (g₀ k s₂))
            = ((sL : ℂ) * (sL : ℂ)) * (g₀ k s₁ * (starRingEnd ℂ) (g₀ k s₂)) := by ring
          _ = (((L : ℝ)⁻¹ : ℝ) : ℂ) * (g₀ k s₁ * (starRingEnd ℂ) (g₀ k s₂)) := by rw [hsL_sqC]
      rw [← hg₀_sum]
      calc ∑ q : Fin M_d, Matrix.vecMulVec (g q) (star (g q))
          = ∑ p : Fin N × Fin L,
              Matrix.vecMulVec (fun s ↦ (sL : ℂ) * g₀ p.1 s)
                (star (fun s ↦ (sL : ℂ) * g₀ p.1 s)) :=
            eNL.sum_comp fun p ↦
              Matrix.vecMulVec (fun s ↦ (sL : ℂ) * g₀ p.1 s)
                (star (fun s ↦ (sL : ℂ) * g₀ p.1 s))
        _ = ∑ k : Fin N, ∑ _l : Fin L, (L : ℝ)⁻¹ • Matrix.vecMulVec (g₀ k) (star (g₀ k)) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ hvec k
        _ = ∑ k : Fin N, Matrix.vecMulVec (g₀ k) (star (g₀ k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
              mul_inv_cancel₀ hL_cast_pos.ne', one_smul]
    have hg_norm (q : Fin M_d) : (star (g q) ⬝ᵥ g q).re ≤ ε := by
      have hdot : star (g q) ⬝ᵥ g q =
          (((L : ℝ)⁻¹ : ℝ) : ℂ) * (star (g₀ (eNL q).1) ⬝ᵥ g₀ (eNL q).1) := by
        simp only [dotProduct, Pi.star_apply, g, star_mul', Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum, ← hsL_sqC]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, Complex.re_ofReal_mul]
      calc (L : ℝ)⁻¹ * (star (g₀ (eNL q).1) ⬝ᵥ g₀ (eNL q).1).re
          ≤ (L : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hg₀_norm _) (inv_nonneg.mpr hL_cast_pos.le)
        _ = (L : ℝ)⁻¹ := mul_one _
        _ ≤ ε := hL_inv_le
    let c : Fin m → ℕ := fun i ↦ @Fintype.card (κ i) (hκ i)
    let ek : ∀ i : Fin m, Fin (c i) ≃ κ i := fun i ↦ (@Fintype.equivFin (κ i) (hκ i)).symm
    let K₀ : ℕ := (Finset.univ.sup c) + 1
    have hc_le (i : Fin m) : c i ≤ K₀ :=
      (Finset.le_sup (f := c) (Finset.mem_univ i)).trans (Nat.le_succ _)
    let z₀ : Fin K₀ := ⟨0, Nat.succ_pos _⟩
    let κ' : Fin (m + M_d) → Type := fun _ ↦ Fin K₀
    let hκ' : ∀ idx, Fintype (κ' idx) := fun _ ↦ inferInstance
    let p' : ∀ idx : Fin (m + M_d), κ' idx → ℝ := fun idx b ↦
      if h : idx.val < m then
        if hb : b.val < c ⟨idx.val, h⟩ then p ⟨idx.val, h⟩ (ek ⟨idx.val, h⟩ ⟨b.val, hb⟩) else 0
      else
        if b = z₀ then 1 else 0
    let v' : ∀ idx : Fin (m + M_d), κ' idx → d → ℂ := fun idx b ↦
      if h : idx.val < m then
        if hb : b.val < c ⟨idx.val, h⟩ then v ⟨idx.val, h⟩ (ek ⟨idx.val, h⟩ ⟨b.val, hb⟩) else 0
      else
        if b = z₀ then g ⟨idx.val - m, by omega⟩ else 0
    have hp'_nn (idx : Fin (m + M_d)) (b : Fin K₀) : 0 ≤ p' idx b := by
      dsimp only [p']
      split_ifs with h hb heq
      · exact hp_nn _ _
      · exact le_rfl
      · exact zero_le_one
      · exact le_rfl
    have hp'_sum (idx : Fin (m + M_d)) : ∑ b : Fin K₀, p' idx b = 1 := by
      by_cases h : idx.val < m
      · let i : Fin m := ⟨idx.val, h⟩
        have hterm (b : Fin K₀) :
            p' idx b = if hb : b.val < c i then p i (ek i ⟨b.val, hb⟩) else 0 := by
          dsimp only [p', i]
          simp only [h, ↓reduceDIte]
        simp_rw [hterm]
        rw [sum_fin_dite_lt (hc_le i) (fun a ↦ p i (ek i a)),
          sum_equiv_univ_of_fintype (hκ i) (ek i) (p i)]
        exact hp_sum i
      · have hterm (b : Fin K₀) : p' idx b = if b = z₀ then 1 else 0 := by
          dsimp only [p']
          simp only [h, ↓reduceDIte]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ z₀]
        simp
    have hiso : ∑ idx : Fin (m + M_d), ∑ b : Fin K₀,
        p' idx b • Matrix.vecMulVec (v' idx b) (star (v' idx b)) = (1 : Matrix d d ℂ) := by
      rw [Fin.sum_univ_add]
      have hleft : (∑ i : Fin m, ∑ b : Fin K₀,
          p' (Fin.castAdd M_d i) b • Matrix.vecMulVec (v' (Fin.castAdd M_d i) b)
            (star (v' (Fin.castAdd M_d i) b))) = S_exp := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (Fin.castAdd M_d i).val < m := i.isLt
        have hterm (b : Fin K₀) :
            p' (Fin.castAdd M_d i) b • Matrix.vecMulVec (v' (Fin.castAdd M_d i) b)
                (star (v' (Fin.castAdd M_d i) b)) =
              if hb : b.val < c i then
                p i (ek i ⟨b.val, hb⟩) •
                  Matrix.vecMulVec (v i (ek i ⟨b.val, hb⟩)) (star (v i (ek i ⟨b.val, hb⟩)))
              else 0 := by
          dsimp only [p', v']
          simp only [hi, ↓reduceDIte]
          have hi_eq : (⟨(Fin.castAdd M_d i).val, hi⟩ : Fin m) = i := Fin.ext rfl
          by_cases hb : b.val < c i
          · have hb' : b.val < c ⟨(Fin.castAdd M_d i).val, hi⟩ := hi_eq.symm ▸ hb
            simp only [hb, hb', ↓reduceDIte]
            rfl
          · have hb' : ¬ b.val < c ⟨(Fin.castAdd M_d i).val, hi⟩ := hi_eq.symm ▸ hb
            simp only [hb, hb', ↓reduceDIte, zero_smul]
        simp_rw [hterm]
        rw [sum_fin_dite_lt (hc_le i)
          (fun a ↦ p i (ek i a) • Matrix.vecMulVec (v i (ek i a)) (star (v i (ek i a))))]
        exact sum_equiv_univ_of_fintype (hκ i) (ek i)
          (fun a ↦ p i a • Matrix.vecMulVec (v i a) (star (v i a)))
      have hright : (∑ q : Fin M_d, ∑ b : Fin K₀,
          p' (Fin.natAdd m q) b • Matrix.vecMulVec (v' (Fin.natAdd m q) b)
            (star (v' (Fin.natAdd m q) b))) = C_mat := by
        rw [← hg_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq : ¬ (Fin.natAdd m q).val < m := by simp
        rw [Finset.sum_eq_single z₀]
        · have hsub_q : (⟨(Fin.natAdd m q).val - m, by omega⟩ : Fin M_d) = q := by
            ext
            simp
          dsimp only [p', v']
          simp only [hq, ↓reduceDIte, ↓reduceIte, one_smul, hsub_q]
        · intro b _ hb
          dsimp only [p']
          simp only [hq, ↓reduceDIte, hb, ↓reduceIte, zero_smul]
        · intro hz
          exact (hz (Finset.mem_univ z₀)).elim
      rw [hleft, hright]
      exact add_sub_cancel S_exp 1
    have htr' (idx : Fin (m + M_d)) :
        ∑ b : Fin K₀, p' idx b * (star (v' idx b) ⬝ᵥ v' idx b).re ≤ ε := by
      by_cases h : idx.val < m
      · let i : Fin m := ⟨idx.val, h⟩
        have hterm (b : Fin K₀) :
            p' idx b * (star (v' idx b) ⬝ᵥ v' idx b).re =
              if hb : b.val < c i then
                p i (ek i ⟨b.val, hb⟩) * (star (v i (ek i ⟨b.val, hb⟩)) ⬝ᵥ v i
                    (ek i ⟨b.val, hb⟩)).re
              else 0 := by
          dsimp only [p', v', i]
          simp only [h, ↓reduceDIte]
          by_cases hb : b.val < c ⟨idx.val, h⟩
          · simp only [hb, ↓reduceDIte]
          · simp only [hb, ↓reduceDIte, zero_mul]
        simp_rw [hterm]
        rw [sum_fin_dite_lt (hc_le i)
            (fun a ↦ p i (ek i a) * (star (v i (ek i a)) ⬝ᵥ v i (ek i a)).re),
          sum_equiv_univ_of_fintype (hκ i) (ek i)
            (fun a ↦ p i a * (star (v i a) ⬝ᵥ v i a).re)]
        exact htr i
      · rw [Finset.sum_eq_single z₀]
        · dsimp only [p', v']
          simp only [h, ↓reduceDIte, ↓reduceIte, one_mul]
          exact hg_norm _
        · intro b _ hb
          dsimp only [p']
          simp only [h, ↓reduceDIte, hb, ↓reduceIte, zero_mul]
        · intro hz
          exact (hz (Finset.mem_univ z₀)).elim
    obtain ⟨x', hx'_pos, hx'_le⟩ := exists_sumVecMulVec_le_one_add_sqrt_sq_complex
      κ' hκ' v' p' hp'_nn hp'_sum hε_pos.le hiso htr'
    have hx'_lt (i : Fin m) : (x' (Fin.castAdd M_d i)).val < c i := by
      have hpos := hx'_pos (Fin.castAdd M_d i)
      have hi : (Fin.castAdd M_d i).val < m := i.isLt
      have hi_eq : (⟨(Fin.castAdd M_d i).val, hi⟩ : Fin m) = i := Fin.ext rfl
      dsimp only [p'] at hpos
      simp only [hi, ↓reduceDIte, hi_eq] at hpos
      by_contra hnot
      simp only [hnot, ↓reduceDIte] at hpos
      exact lt_irrefl 0 hpos
    let x : ∀ i : Fin m, κ i := fun i ↦ ek i ⟨(x' (Fin.castAdd M_d i)).val, hx'_lt i⟩
    have hx_pos (i : Fin m) : 0 < p i (x i) := by
      have hpos := hx'_pos (Fin.castAdd M_d i)
      have hi : (Fin.castAdd M_d i).val < m := i.isLt
      have hi_eq : (⟨(Fin.castAdd M_d i).val, hi⟩ : Fin m) = i := Fin.ext rfl
      have hb : (x' (Fin.castAdd M_d i)).val < c i := hx'_lt i
      dsimp only [p'] at hpos
      simp only [hi, ↓reduceDIte, hi_eq, hb] at hpos
      exact hpos
    have hv_eq (i : Fin m) : v' (Fin.castAdd M_d i) (x' (Fin.castAdd M_d i)) = v i (x i) := by
      have hi : (Fin.castAdd M_d i).val < m := i.isLt
      have hi_eq : (⟨(Fin.castAdd M_d i).val, hi⟩ : Fin m) = i := Fin.ext rfl
      have hb : (x' (Fin.castAdd M_d i)).val < c i := hx'_lt i
      dsimp only [v']
      simp only [hi, ↓reduceDIte, hi_eq, hb]
      rfl
    refine ⟨x, hx_pos, ?_⟩
    have hle_sum :
        ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) ≤
          ∑ idx : Fin (m + M_d), Matrix.vecMulVec (v' idx (x' idx)) (star (v' idx (x' idx))) := by
      rw [Fin.sum_univ_add]
      have hl : (∑ i : Fin m, Matrix.vecMulVec (v' (Fin.castAdd M_d i) (x' (Fin.castAdd M_d i)))
          (star (v' (Fin.castAdd M_d i) (x' (Fin.castAdd M_d i))))) =
          ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hv_eq i]
      rw [hl, Matrix.le_iff, add_sub_cancel_left]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun q _ ↦ posSemidef_vecMulVec_star _
    exact hle_sum.trans hx'_le

/-- **Hermitian Block-Selector Quadratic-Form Bound**: for any positive-semidefinite matrix
`T : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ` (`1 ≤ r`) satisfying `T ≤ M • 1` and
`(T p p).re ≤ α` (`0 < M`, `0 ≤ α`), there exists a selector `sel : Fin m → Fin r` such that for
every `z : Fin m → ℂ`,
`(star z ⬝ᵥ T_sel *ᵥ z).re ≤ (√(M / r) + √α) ^ 2 * ∑ i, ‖z i‖ ^ 2`. -/
theorem exists_blockSelector_quadForm_le_of_posSemidef_le
    {m r : ℕ} (hr : 1 ≤ r)
    {T : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ} (hT_psd : T.PosSemidef)
    {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α)
    (hT_le : T ≤ M • (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ))
    (hdiag : ∀ p : Fin m × Fin r, (T p p).re ≤ α) :
    ∃ sel : Fin m → Fin r, ∀ z : Fin m → ℂ,
      (star z ⬝ᵥ (Matrix.of fun i j ↦ T (i, sel i) (j, sel j)) *ᵥ z).re ≤
        (Real.sqrt (M / (r : ℝ)) + Real.sqrt α) ^ 2 * ∑ i : Fin m, ‖z i‖ ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  obtain ⟨B, hTB⟩ := posSemidef_eq_conjTranspose_mul_self hT_psd
  let b : (Fin m × Fin r) → (Fin m × Fin r) → ℂ := fun p s ↦ B s p
  have hb_sum : ∑ p : Fin m × Fin r, Matrix.vecMulVec (b p) (star (b p)) = B * Bᴴ := by
    ext s₁ s₂
    simp [b, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hb_norm (p : Fin m × Fin r) : (star (b p) ⬝ᵥ b p).re ≤ α := by
    have hdot : star (b p) ⬝ᵥ b p = T p p := by
      rw [hTB]
      simp [b, dotProduct, Matrix.mul_apply]
    rw [hdot]
    exact hdiag p
  have hBBH_le : B * Bᴴ ≤ M • (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ) :=
    mul_conjTranspose_le_smul_one_of_conjTranspose_mul_le hM (hTB ▸ hT_le)
  let s_scale : ℝ := Real.sqrt ((r : ℝ) / M)
  have hs_sq : s_scale * s_scale = (r : ℝ) / M := Real.mul_self_sqrt (by positivity)
  have hs_sqC : (s_scale : ℂ) * (s_scale : ℂ) = (((r : ℝ) / M : ℝ) : ℂ) := by
    exact_mod_cast hs_sq
  let κ : Fin m → Type := fun _ ↦ Fin r
  let hκ : ∀ i, Fintype (κ i) := fun _ ↦ inferInstance
  let v : ∀ i : Fin m, κ i → (Fin m × Fin r) → ℂ := fun i a s ↦ (s_scale : ℂ) * b (i, a) s
  let p : ∀ i : Fin m, κ i → ℝ := fun _ _ ↦ (r : ℝ)⁻¹
  have hp_nn (i : Fin m) (a : Fin r) : 0 ≤ p i a := inv_nonneg.mpr hr_pos.le
  have hp_sum (i : Fin m) : ∑ a : Fin r, p i a = 1 := by
    dsimp [p]
    simp [hr_pos.ne']
  let η : ℝ := (r : ℝ) * α / M
  have hη_nn : 0 ≤ η := by positivity
  have hv_vec (i : Fin m) (a : Fin r) :
      (r : ℝ)⁻¹ • Matrix.vecMulVec (v i a) (star (v i a)) =
        M⁻¹ • Matrix.vecMulVec (b (i, a)) (star (b (i, a))) := by
    ext s₁ s₂
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.vecMulVec_apply, Pi.star_apply, v,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul : (((r : ℝ)⁻¹ : ℝ) : ℂ) * ((s_scale : ℂ) * (s_scale : ℂ)) = ((M⁻¹ : ℝ) : ℂ) := by
      rw [hs_sqC]
      push_cast
      field_simp [hr_pos.ne', hM.ne']
    calc (((r : ℝ)⁻¹ : ℝ) : ℂ) *
            ((s_scale : ℂ) * b (i, a) s₁ * ((s_scale : ℂ) * (starRingEnd ℂ) (b (i, a) s₂)))
        = ((((r : ℝ)⁻¹ : ℝ) : ℂ) * ((s_scale : ℂ) * (s_scale : ℂ))) *
            (b (i, a) s₁ * (starRingEnd ℂ) (b (i, a) s₂)) := by ring
      _ = ((M⁻¹ : ℝ) : ℂ) * (b (i, a) s₁ * (starRingEnd ℂ) (b (i, a) s₂)) := by rw [hmul]
  have hsub : ∑ i : Fin m, ∑ a : Fin r,
      p i a • Matrix.vecMulVec (v i a) (star (v i a)) ≤
        (1 : Matrix (Fin m × Fin r) (Fin m × Fin r) ℂ) := by
    have heq : (∑ i : Fin m, ∑ a : Fin r, p i a • Matrix.vecMulVec (v i a) (star (v i a))) =
        M⁻¹ • (B * Bᴴ) := by
      dsimp only [p]
      simp_rw [hv_vec]
      rw [← Fintype.sum_prod_type
          (f := fun q : Fin m × Fin r ↦ M⁻¹ • Matrix.vecMulVec (b q) (star (b q))),
        ← Finset.smul_sum, hb_sum]
    rw [heq, le_iff_re_quadForm
      (IsSelfAdjoint.smul (.of_nonneg (inv_nonneg.mpr hM.le))
        (Matrix.isHermitian_mul_conjTranspose_self B))
      Matrix.isHermitian_one]
    intro x
    have hq := (le_iff_re_quadForm (Matrix.isHermitian_mul_conjTranspose_self B)
      (isHermitian_real_smul_one M)).mp hBBH_le x
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.re_ofReal_mul] at hq ⊢
    exact (inv_mul_le_iff₀ hM).mpr hq
  have htr (i : Fin m) : ∑ a : Fin r, p i a * (star (v i a) ⬝ᵥ v i a).re ≤ η := by
    have hdot (a : Fin r) : (star (v i a) ⬝ᵥ v i a).re =
        ((r : ℝ) / M) * (star (b (i, a)) ⬝ᵥ b (i, a)).re := by
      have hc : star (v i a) ⬝ᵥ v i a =
          (((r : ℝ) / M : ℝ) : ℂ) * (star (b (i, a)) ⬝ᵥ b (i, a)) := by
        simp only [dotProduct, Pi.star_apply, v, star_mul', Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum, ← hs_sqC]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hc, Complex.re_ofReal_mul]
    dsimp only [p]
    simp_rw [hdot]
    have hle_a (a : Fin r) :
        (r : ℝ)⁻¹ * (((r : ℝ) / M) * (star (b (i, a)) ⬝ᵥ b (i, a)).re) ≤ (r : ℝ)⁻¹ * η := by
      dsimp [η]
      have h1 : ((r : ℝ) / M) * (star (b (i, a)) ⬝ᵥ b (i, a)).re ≤ (r : ℝ) * α / M := by
        calc ((r : ℝ) / M) * (star (b (i, a)) ⬝ᵥ b (i, a)).re
            ≤ ((r : ℝ) / M) * α := mul_le_mul_of_nonneg_left (hb_norm (i, a)) (by positivity)
          _ = (r : ℝ) * α / M := by ring
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
    calc ∑ a : Fin r, (r : ℝ)⁻¹ * (((r : ℝ) / M) * (star (b (i, a)) ⬝ᵥ b (i, a)).re)
        ≤ ∑ _a : Fin r, (r : ℝ)⁻¹ * η := Finset.sum_le_sum fun a _ ↦ hle_a a
      _ = (r : ℝ) * ((r : ℝ)⁻¹ * η) := by simp
      _ = η := by field_simp [hr_pos.ne']
  obtain ⟨sel, _, hsel_le⟩ :=
    exists_sumVecMulVec_le_of_subisotropic_complex κ hκ v p hp_nn hp_sum hη_nn hsub htr
  set γ : ℝ := (Real.sqrt (M / (r : ℝ)) + Real.sqrt α) ^ 2
  have hconst : (M / (r : ℝ)) * (1 + Real.sqrt η) ^ 2 = γ := by
    set sr : ℝ := Real.sqrt (M / (r : ℝ))
    set sα : ℝ := Real.sqrt α
    have hsr_pos : 0 < sr := Real.sqrt_pos.mpr (div_pos hM hr_pos)
    have hsr_sq : sr ^ 2 = M / (r : ℝ) := Real.sq_sqrt (div_nonneg hM.le hr_pos.le)
    have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα
    have hη_eq : η = (sα / sr) ^ 2 := by
      rw [div_pow, hsα_sq, hsr_sq]
      dsimp [η]
      field_simp [hM.ne', hr_pos.ne']
    have hsqrt_η : Real.sqrt η = sα / sr := by
      rw [hη_eq, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg α) hsr_pos.le)]
    change (M / (r : ℝ)) * (1 + Real.sqrt η) ^ 2 = (sr + sα) ^ 2
    rw [← hsr_sq, hsqrt_η, ← mul_pow]
    refine congrArg (· ^ 2) ?_
    field_simp [hsr_pos.ne']
  refine ⟨sel, fun z ↦ ?_⟩
  let T_sel : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ T (i, sel i) (j, sel j)
  let y : (Fin m × Fin r) → ℂ := fun s ↦ ∑ i : Fin m, z i * b (i, sel i) s
  have hquad_eq : star z ⬝ᵥ T_sel *ᵥ z = star y ⬝ᵥ y := by
    have hTij (i j : Fin m) : T_sel i j = ∑ s : Fin m × Fin r,
        star (b (i, sel i) s) * b (j, sel j) s := by
      change T (i, sel i) (j, sel j) = _
      rw [hTB, Matrix.mul_apply]
      rfl
    symm
    simp only [dotProduct, Matrix.mulVec, T_sel, Pi.star_apply, y]
    calc ∑ s : Fin m × Fin r,
            star (∑ i : Fin m, z i * b (i, sel i) s) *
              (∑ j : Fin m, z j * b (j, sel j) s)
        = ∑ s : Fin m × Fin r, ∑ i : Fin m, ∑ j : Fin m,
            star (z i) * z j * (star (b (i, sel i) s) * b (j, sel j) s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul']
            ring
      _ = ∑ i : Fin m, ∑ s : Fin m × Fin r, ∑ j : Fin m,
            star (z i) * z j * (star (b (i, sel i) s) * b (j, sel j) s) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin m × Fin r,
            star (z i) * z j * (star (b (i, sel i) s) * b (j, sel j) s) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, star (z i) * ∑ j : Fin m, T (i, sel i) (j, sel j) * z j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show T (i, sel i) (j, sel j) = T_sel i j from rfl, hTij i j, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : (star z ⬝ᵥ T_sel *ᵥ z).re = ∑ s : Fin m × Fin r, ‖y s‖ ^ 2 := by
    rw [hquad_eq, re_star_dotProduct_self_eq_sum_sq]
  rw [hlhs]
  set Y := ∑ s : Fin m × Fin r, ‖y s‖ ^ 2
  by_cases hY0 : Y = 0
  · rw [hY0]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_pos : 0 < Y := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hY0)
  have hy_decomp : star y ⬝ᵥ y = ∑ i : Fin m, star (z i) * (star (b (i, sel i)) ⬝ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, y]
    calc ∑ s : Fin m × Fin r,
            star (∑ i : Fin m, z i * b (i, sel i) s) * (∑ j : Fin m, z j * b (j, sel j) s)
        = ∑ s : Fin m × Fin r, ∑ i : Fin m,
            star (z i) * (star (b (i, sel i) s) * ∑ j : Fin m, z j * b (j, sel j) s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul']
            ring
      _ = ∑ i : Fin m, star (z i) *
            ∑ s : Fin m × Fin r, star (b (i, sel i) s) * ∑ j : Fin m, z j * b (j, sel j) s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hb_sel_quad : ∑ i : Fin m, ‖star (b (i, sel i)) ⬝ᵥ y‖ ^ 2 ≤ γ * Y := by
    have hM_herm :
        (∑ i : Fin m, Matrix.vecMulVec (v i (sel i)) (star (v i (sel i)))).IsHermitian :=
      Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero
        fun i _ ↦ (posSemidef_vecMulVec_star _).isHermitian
    have hq := (le_iff_re_quadForm hM_herm
      (isHermitian_real_smul_one ((1 + Real.sqrt η) ^ 2))).mp hsel_le y
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
      re_star_dotProduct_vecMulVec_star, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      Complex.real_smul, Complex.re_ofReal_mul, re_star_dotProduct_self_eq_sum_sq] at hq
    have hv_dot (i : Fin m) : ‖star (v i (sel i)) ⬝ᵥ y‖ ^ 2 =
        ((r : ℝ) / M) * ‖star (b (i, sel i)) ⬝ᵥ y‖ ^ 2 := by
      have hd : star (v i (sel i)) ⬝ᵥ y = (s_scale : ℂ) * (star (b (i, sel i)) ⬝ᵥ y) := by
        simp only [dotProduct, Pi.star_apply, v, star_mul', Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg hr_pos.le hM.le)]
    simp_rw [hv_dot, ← Finset.mul_sum] at hq
    have hmul := mul_le_mul_of_nonneg_left hq (div_nonneg hM.le hr_pos.le)
    have hcancel : (M / (r : ℝ)) * (((r : ℝ) / M) * ∑ i : Fin m, ‖star (b (i, sel i)) ⬝ᵥ y‖ ^ 2) =
        ∑ i : Fin m, ‖star (b (i, sel i)) ⬝ᵥ y‖ ^ 2 := by
      field_simp [hM.ne', hr_pos.ne']
    have hrhs_eq : (M / (r : ℝ)) * ((1 + Real.sqrt η) ^ 2 * Y) = γ * Y := by
      rw [← mul_assoc, hconst]
    rwa [hcancel, hrhs_eq] at hmul
  have hcs1 : Y ≤ ∑ i : Fin m, ‖z i‖ * ‖star (b (i, sel i)) ⬝ᵥ y‖ := by
    calc Y = (star y ⬝ᵥ y).re := (re_star_dotProduct_self_eq_sum_sq y).symm
      _ ≤ ‖∑ i : Fin m, star (z i) * (star (b (i, sel i)) ⬝ᵥ y)‖ := by
          rw [← hy_decomp]
          exact Complex.re_le_norm _
      _ ≤ ∑ i : Fin m, ‖z i‖ * ‖star (b (i, sel i)) ⬝ᵥ y‖ := by
          simpa [norm_mul] using
            norm_sum_le Finset.univ fun i ↦ star (z i) * (star (b (i, sel i)) ⬝ᵥ y)
  have hcs2 : Y * Y ≤ Y * (γ * ∑ i : Fin m, ‖z i‖ ^ 2) := by
    calc Y * Y = Y ^ 2 := (sq Y).symm
      _ ≤ (∑ i : Fin m, ‖z i‖ * ‖star (b (i, sel i)) ⬝ᵥ y‖) ^ 2 :=
          pow_le_pow_left₀ hY_pos.le hcs1 2
      _ ≤ (∑ i : Fin m, ‖z i‖ ^ 2) * (∑ i : Fin m, ‖star (b (i, sel i)) ⬝ᵥ y‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ i : Fin m, ‖z i‖ ^ 2) * (γ * Y) :=
          mul_le_mul_of_nonneg_left hb_sel_quad (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = Y * (γ * ∑ i : Fin m, ‖z i‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcs2 hY_pos

end SubisotropicAndBlockSelector

/-! ### 3. Iterated Complex Gram Selector -/

section IteratedGramSelector

private theorem submatrix_quadForm_eq_extend {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix (ι × Fin r) (ι × Fin r) ℂ) (sel : ι → Fin r) (z : ι → ℂ) :
    let w : ι × Fin r → ℂ := fun p ↦ if p.2 = sel p.1 then z p.1 else 0
    star w ⬝ᵥ A *ᵥ w = star z ⬝ᵥ (Matrix.of fun i j ↦ A (i, sel i) (j, sel j)) *ᵥ z ∧
      ∑ p : ι × Fin r, ‖w p‖ ^ 2 = ∑ i : ι, ‖z i‖ ^ 2 := by
  intro w
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type, Pi.star_apply, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (sel i) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (sel j) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · simp only [Fintype.sum_prod_type, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (sel i) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp

/-- **Iterated Complex Gram Selector**: for `0 < B`, `0 < ε < 1`, `δ = ε / 4`,
`4 / ε ≤ m₁`, and `144 * B / ε ^ 2 ≤ r₁`, any unit-diagonal positive-semidefinite matrix
`G₀ ≤ B • 1` indexed by `(Fin K × Fin m₁) × Fin r₁` admits selectors
`sel₁ : Fin K × Fin m₁ → Fin r₁` and `sel₂ : Fin K → Fin m₁` whose `K × K` principal submatrix has
quadratic form bounded between `(1 - ε) ∑_j ‖z_j‖ ^ 2` and `(1 + ε) ∑_j ‖z_j‖ ^ 2`. -/
theorem exists_iteratedBlockSelector_quadForm_bounds
    {K m₁ r₁ : ℕ} {B ε : ℝ} (hB : 0 < B) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {G₀ : Matrix ((Fin K × Fin m₁) × Fin r₁) ((Fin K × Fin m₁) × Fin r₁) ℂ}
    (hm₁ : 4 / ε ≤ (m₁ : ℝ)) (hr₁ : 144 * B / ε ^ 2 ≤ (r₁ : ℝ))
    (hG₀_psd : G₀.PosSemidef)
    (hG₀_le : G₀ ≤ B • (1 : Matrix ((Fin K × Fin m₁) × Fin r₁) ((Fin K × Fin m₁) × Fin r₁) ℂ))
    (hG₀_diag : ∀ p : (Fin K × Fin m₁) × Fin r₁, G₀ p p = 1) :
    ∃ (sel₁ : Fin K × Fin m₁ → Fin r₁) (sel₂ : Fin K → Fin m₁),
      ∀ z : Fin K → ℂ,
        let f : Fin K → (Fin K × Fin m₁) × Fin r₁ := fun j ↦ ((j, sel₂ j), sel₁ (j, sel₂ j))
        let G_sel : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun j₁ j₂ ↦ G₀ (f j₁) (f j₂)
        (1 - ε) * ∑ j : Fin K, ‖z j‖ ^ 2 ≤ (star z ⬝ᵥ G_sel *ᵥ z).re ∧
          (star z ⬝ᵥ G_sel *ᵥ z).re ≤ (1 + ε) * ∑ j : Fin K, ‖z j‖ ^ 2 := by
  set δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hδ_lt : δ < 1 / 4 := by
    dsimp [δ]
    linarith
  have hr₁_one : 1 ≤ r₁ := by
    have hpos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le (by positivity) hr₁
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  let e₀ : ((Fin K × Fin m₁) × Fin r₁) ≃ (Fin (K * m₁) × Fin r₁) :=
    Equiv.prodCongrLeft fun _ ↦ finProdFinEquiv
  let G₀_flat : Matrix (Fin (K * m₁) × Fin r₁) (Fin (K * m₁) × Fin r₁) ℂ :=
    Matrix.reindex e₀ e₀ G₀
  have hG₀_flat_herm : G₀_flat.IsHermitian := by
    ext p q
    simpa [G₀_flat, Matrix.conjTranspose_apply] using
      congrFun (congrFun hG₀_psd.isHermitian.eq (e₀.symm p)) (e₀.symm q)
  have heq_reindex (x : Fin (K * m₁) × Fin r₁ → ℂ) :
      star (x ∘ e₀) ⬝ᵥ G₀ *ᵥ (x ∘ e₀) = star x ⬝ᵥ G₀_flat *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, G₀_flat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, Pi.star_apply]
    have hstep : (∑ p, star (x (e₀ p)) * ∑ q, G₀ p q * x (e₀ q)) =
        ∑ p, star (x (e₀ p)) * ∑ q, G₀ (e₀.symm (e₀ p)) (e₀.symm (e₀ q)) * x (e₀ q) :=
      Finset.sum_congr rfl fun p _ ↦ congrArg (star (x (e₀ p)) * ·)
        (Finset.sum_congr rfl fun q _ ↦ by rw [e₀.symm_apply_apply, e₀.symm_apply_apply])
    rw [hstep]
    refine (e₀.sum_comp
      (fun p ↦ star (x p) * ∑ q, G₀ (e₀.symm p) (e₀.symm (e₀ q)) * x (e₀ q))).trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (star (x p) * ·) ?_
    exact e₀.sum_comp (fun q ↦ G₀ (e₀.symm p) (e₀.symm q) * x q)
  have hG₀_flat_psd : G₀_flat.PosSemidef := by
    rw [posSemidef_iff_re_quadForm]
    refine ⟨hG₀_flat_herm, fun x ↦ ?_⟩
    have hq := (posSemidef_iff_re_quadForm.mp hG₀_psd).2 (x ∘ e₀)
    rwa [heq_reindex x] at hq
  have hG₀_flat_le : G₀_flat ≤
      B • (1 : Matrix (Fin (K * m₁) × Fin r₁) (Fin (K * m₁) × Fin r₁) ℂ) := by
    rw [le_iff_re_quadForm hG₀_flat_herm (isHermitian_real_smul_one B)]
    intro x
    have hq := (le_iff_re_quadForm hG₀_psd.isHermitian (isHermitian_real_smul_one B)).mp
      hG₀_le (x ∘ e₀)
    have heq2 : (star (x ∘ e₀) ⬝ᵥ (B • (1 : Matrix _ _ ℂ)) *ᵥ (x ∘ e₀)).re =
        (star x ⬝ᵥ (B • (1 : Matrix _ _ ℂ)) *ᵥ x).re := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
        Complex.re_ofReal_mul, re_star_dotProduct_self_eq_sum_sq, Function.comp_apply]
      rw [e₀.sum_comp (fun p ↦ ‖x p‖ ^ 2)]
    rwa [heq_reindex x, heq2] at hq
  have hG₀_flat_diag (p : Fin (K * m₁) × Fin r₁) : (G₀_flat p p).re ≤ 1 := by
    change (G₀ (e₀.symm p) (e₀.symm p)).re ≤ 1
    rw [hG₀_diag, Complex.one_re]
  obtain ⟨sel₁_flat, hsel₁_flat⟩ := exists_blockSelector_quadForm_le_of_posSemidef_le
    hr₁_one hG₀_flat_psd hB zero_le_one hG₀_flat_le hG₀_flat_diag
  let sel₁ : Fin K × Fin m₁ → Fin r₁ := fun q ↦ sel₁_flat (finProdFinEquiv q)
  let G₁ : Matrix (Fin K × Fin m₁) (Fin K × Fin m₁) ℂ :=
    Matrix.of fun q₁ q₂ ↦ G₀ (q₁, sel₁ q₁) (q₂, sel₁ q₂)
  have hγ₁_le : (Real.sqrt (B / (r₁ : ℝ)) + Real.sqrt 1) ^ 2 ≤ 1 + δ := by
    have hdiv_le : B / (r₁ : ℝ) ≤ (δ / 3) ^ 2 := by
      have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁_one
      rw [div_le_iff₀ hr₁_pos]
      have h1 : B = (δ / 3) ^ 2 * (144 * B / ε ^ 2) := by
        dsimp [δ]
        field_simp [hε₀.ne']
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hr₁ (sq_nonneg _)
    have hsqrt_le : Real.sqrt (B / (r₁ : ℝ)) ≤ δ / 3 := by
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hdiv_le⟩
    rw [Real.sqrt_one]
    have hsum_le : Real.sqrt (B / (r₁ : ℝ)) + 1 ≤ δ / 3 + 1 := by linarith
    have hsq_le : (Real.sqrt (B / (r₁ : ℝ)) + 1) ^ 2 ≤ (δ / 3 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    nlinarith
  have hG₁_herm : G₁.IsHermitian := by
    ext q₁ q₂
    simpa [G₁, Matrix.conjTranspose_apply] using
      congrFun (congrFun hG₀_psd.isHermitian.eq (q₁, sel₁ q₁)) (q₂, sel₁ q₂)
  have hG₁_psd : G₁.PosSemidef := by
    rw [posSemidef_iff_re_quadForm]
    refine ⟨hG₁_herm, fun w ↦ ?_⟩
    obtain ⟨heq_q, _⟩ := submatrix_quadForm_eq_extend G₀ sel₁ w
    rw [← heq_q]
    exact (posSemidef_iff_re_quadForm.mp hG₀_psd).2 _
  have hG₁_quad (w : Fin K × Fin m₁ → ℂ) :
      (star w ⬝ᵥ G₁ *ᵥ w).re ≤ (1 + δ) * ∑ q : Fin K × Fin m₁, ‖w q‖ ^ 2 := by
    let w_flat : Fin (K * m₁) → ℂ := w ∘ finProdFinEquiv.symm
    have hbound := hsel₁_flat w_flat
    have hnorm_eq : ∑ idx : Fin (K * m₁), ‖w_flat idx‖ ^ 2 = ∑ q : Fin K × Fin m₁, ‖w q‖ ^ 2 := by
      dsimp [w_flat]
      exact finProdFinEquiv.symm.sum_comp (fun q ↦ ‖w q‖ ^ 2)
    have hmat_eq : star w_flat ⬝ᵥ
          (Matrix.of fun i j ↦ G₀_flat (i, sel₁_flat i) (j, sel₁_flat j)) *ᵥ w_flat =
        star w ⬝ᵥ G₁ *ᵥ w := by
      have he₀_sel (j : Fin (K * m₁)) :
          e₀.symm (j, sel₁_flat j) =
            (finProdFinEquiv.symm j, sel₁ (finProdFinEquiv.symm j)) := by
        have hs : sel₁ (finProdFinEquiv.symm j) = sel₁_flat j := by
          dsimp only [sel₁]
          rw [finProdFinEquiv.apply_symm_apply]
        rw [hs]
        rfl
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, w_flat, G₀_flat,
        Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply, he₀_sel]
      refine (finProdFinEquiv.symm.sum_comp
        (fun q₁ ↦ star (w q₁) * ∑ j, G₀ (q₁, sel₁ q₁)
          (finProdFinEquiv.symm j, sel₁ (finProdFinEquiv.symm j)) *
          w (finProdFinEquiv.symm j))).trans ?_
      refine Finset.sum_congr rfl fun q₁ _ ↦ congrArg (star (w q₁) * ·) ?_
      exact finProdFinEquiv.symm.sum_comp
        (fun q₂ ↦ G₀ (q₁, sel₁ q₁) (q₂, sel₁ q₂) * w q₂)
    rw [hmat_eq, hnorm_eq] at hbound
    exact hbound.trans
      (mul_le_mul_of_nonneg_right hγ₁_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let T₁ : Matrix (Fin K × Fin m₁) (Fin K × Fin m₁) ℂ := 1 - (1 + δ)⁻¹ • G₁
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hT₁_herm : T₁.IsHermitian :=
    Matrix.isHermitian_one.sub
      (IsSelfAdjoint.smul (.of_nonneg (inv_nonneg.mpr h1δ_pos.le)) hG₁_herm)
  have hT₁_psd : T₁.PosSemidef := by
    rw [posSemidef_iff_re_quadForm]
    refine ⟨hT₁_herm, fun w ↦ ?_⟩
    simp only [T₁, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul,
      re_star_dotProduct_self_eq_sum_sq, sub_nonneg]
    exact (inv_mul_le_iff₀ h1δ_pos).mpr (hG₁_quad w)
  have hT₁_le : T₁ ≤ (1 : ℝ) • (1 : Matrix (Fin K × Fin m₁) (Fin K × Fin m₁) ℂ) := by
    rw [one_smul, le_iff_re_quadForm hT₁_herm Matrix.isHermitian_one]
    intro w
    have hlo := (posSemidef_iff_re_quadForm.mp hG₁_psd).2 w
    simp only [T₁, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul]
    linarith [mul_nonneg (inv_nonneg.mpr h1δ_pos.le) hlo]
  have hT₁_diag (q : Fin K × Fin m₁) : (T₁ q q).re ≤ δ := by
    have hG₁_qq : G₁ q q = 1 := hG₀_diag (q, sel₁ q)
    have hT₁_qq : (T₁ q q).re = 1 - (1 + δ)⁻¹ := by
      simp only [T₁, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
        hG₁_qq, Complex.real_smul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    rw [hT₁_qq]
    have hle : 1 - δ ≤ (1 + δ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1δ_pos]
      nlinarith
    linarith
  have hm₁_ge : 1 / δ ≤ (m₁ : ℝ) := by
    have h4 : 1 / δ = 4 / ε := by
      dsimp [δ]
      ring
    exact h4 ▸ hm₁
  have hm₁_one : 1 ≤ m₁ := by
    have hpos : (0 : ℝ) < (m₁ : ℝ) := lt_of_lt_of_le (by positivity) hm₁_ge
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  obtain ⟨sel₂, hsel₂⟩ := exists_blockSelector_quadForm_le_of_posSemidef_le
    hm₁_one hT₁_psd zero_lt_one hδ_pos.le hT₁_le hT₁_diag
  have hγ₂_le : (Real.sqrt (1 / (m₁ : ℝ)) + Real.sqrt δ) ^ 2 ≤ ε := by
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁_one
    have hinv_le : 1 / (m₁ : ℝ) ≤ δ :=
      (div_le_iff₀ hm₁_pos).mpr (by linarith [(div_le_iff₀ hδ_pos).mp hm₁_ge])
    have hsqrt_le : Real.sqrt (1 / (m₁ : ℝ)) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hinv_le
    calc (Real.sqrt (1 / (m₁ : ℝ)) + Real.sqrt δ) ^ 2
        ≤ (Real.sqrt δ + Real.sqrt δ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * Real.sqrt δ ^ 2 := by ring
      _ = 4 * δ := by rw [Real.sq_sqrt hδ_pos.le]
      _ = ε := by
          dsimp [δ]
          ring
  refine ⟨sel₁, sel₂, fun z ↦ ?_⟩
  intro f G_sel
  have hG_sel_eq : G_sel = Matrix.of fun j₁ j₂ ↦ G₁ (j₁, sel₂ j₁) (j₂, sel₂ j₂) := rfl
  obtain ⟨heq_G₁, hnorm_w⟩ := submatrix_quadForm_eq_extend G₁ sel₂ z
  set w : Fin K × Fin m₁ → ℂ := fun p ↦ if p.2 = sel₂ p.1 then z p.1 else 0
  have h1δ_le : 1 + δ ≤ 1 + ε := by
    dsimp [δ]
    linarith
  have hhi : (star z ⬝ᵥ G_sel *ᵥ z).re ≤ (1 + ε) * ∑ j : Fin K, ‖z j‖ ^ 2 := by
    rw [hG_sel_eq, ← heq_G₁]
    calc (star w ⬝ᵥ G₁ *ᵥ w).re
        ≤ (1 + δ) * ∑ p : Fin K × Fin m₁, ‖w p‖ ^ 2 := hG₁_quad w
      _ = (1 + δ) * ∑ j : Fin K, ‖z j‖ ^ 2 := by rw [hnorm_w]
      _ ≤ (1 + ε) * ∑ j : Fin K, ‖z j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1δ_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hT₂_bound : ∑ j : Fin K, ‖z j‖ ^ 2 - (1 + δ)⁻¹ * (star z ⬝ᵥ G_sel *ᵥ z).re ≤
      ε * ∑ j : Fin K, ‖z j‖ ^ 2 := by
    have hT₂_eq : (star z ⬝ᵥ (Matrix.of fun j₁ j₂ ↦ T₁ (j₁, sel₂ j₁) (j₂, sel₂ j₂)) *ᵥ z).re =
        ∑ j : Fin K, ‖z j‖ ^ 2 - (1 + δ)⁻¹ * (star z ⬝ᵥ G_sel *ᵥ z).re := by
      have hmat : (Matrix.of fun j₁ j₂ ↦ T₁ (j₁, sel₂ j₁) (j₂, sel₂ j₂)) =
          1 - (1 + δ)⁻¹ • G_sel := by
        ext j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          simp [T₁, G_sel, G₁, f]
        · have hne : (j₁, sel₂ j₁) ≠ (j₂, sel₂ j₂) := fun h ↦ hj (Prod.mk.inj h).1
          simp [T₁, G_sel, G₁, f, hj, hne]
      rw [hmat]
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul,
        re_star_dotProduct_self_eq_sum_sq]
    rw [← hT₂_eq]
    exact (hsel₂ z).trans
      (mul_le_mul_of_nonneg_right hγ₂_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hlo : (1 - ε) * ∑ j : Fin K, ‖z j‖ ^ 2 ≤ (star z ⬝ᵥ G_sel *ᵥ z).re := by
    have h1 : (1 - ε) * ∑ j : Fin K, ‖z j‖ ^ 2 ≤
        (1 + δ)⁻¹ * (star z ⬝ᵥ G_sel *ᵥ z).re := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h1δ_pos.le
    have hrhs_c : (1 + δ) * ((1 + δ)⁻¹ * (star z ⬝ᵥ G_sel *ᵥ z).re) =
        (star z ⬝ᵥ G_sel *ᵥ z).re := by
      rw [← mul_assoc, mul_inv_cancel₀ h1δ_pos.ne', one_mul]
    rw [hrhs_c, ← mul_assoc] at h2
    have hle_fac : 1 - ε ≤ (1 + δ) * (1 - ε) := by
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle_fac (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h2
  exact ⟨hlo, hhi⟩

example :
    ∃ sel : Fin 2 → Fin 2, ∀ z : Fin 2 → ℂ,
      (star z ⬝ᵥ (Matrix.of fun i j ↦
          ((1 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
            (i, sel i) (j, sel j)) *ᵥ z).re ≤
        (Real.sqrt (1 / 2) + Real.sqrt (1 / 4)) ^ 2 * ∑ i : Fin 2, ‖z i‖ ^ 2 := by
  let T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 4 : ℝ) • 1
  have hT_psd : T.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hle : T ≤ (1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [one_smul, Matrix.le_iff]
    have heq : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - T = (3 / 4 : ℝ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [T, hij]
      norm_num
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hdiag (p : Fin 2 × Fin 2) : (T p p).re ≤ 1 / 4 := by
    simp [T]
  simpa [T] using exists_blockSelector_quadForm_le_of_posSemidef_le (m := 2) (r := 2)
    (by omega) hT_psd zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) hle hdiag

example :
    ∃ x : Fin 1 → Fin 1, (∀ i, 0 < (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) i (x i)) ∧
      ∑ _i : Fin 1, Matrix.vecMulVec (0 : Fin 1 → ℂ) (star (0 : Fin 1 → ℂ)) ≤
        (1 + Real.sqrt 0) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hsub : ∑ _i : Fin 1, ∑ _a : Fin 1,
      (1 : ℝ) • Matrix.vecMulVec (0 : Fin 1 → ℂ) (star (0 : Fin 1 → ℂ)) ≤
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp
  exact exists_sumVecMulVec_le_of_subisotropic_complex (d := Fin 1) (m := 1)
    (fun _ ↦ Fin 1) (fun _ ↦ inferInstance) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ zero_le_one) (fun _ ↦ by simp) le_rfl hsub (fun _ ↦ by simp)

end IteratedGramSelector

end PaperLib.Matrix

open _root_.InnerProductSpace
open scoped _root_.InnerProductSpace Function

namespace PaperLib.InnerProductSpace

/-! ### 4. Explicit-Constant `RCLike` Bessel Riesz Selector -/

private theorem gram_complex_quad_bounds_of_ringHom {𝕜 H S : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype S] (φC : 𝕜 →+* ℂ)
    (hre : ∀ z : 𝕜, (φC z).re = RCLike.re z) (him : ∀ z : 𝕜, (φC z).im = RCLike.im z)
    (u₀ : S → H) {M : ℝ} (hM : 0 ≤ M)
    (hbessel : ∀ x : H, ∑ s : S, ‖⟪u₀ s, x⟫_𝕜‖ ^ 2 ≤ M * ‖x‖ ^ 2) (z : S → ℂ) :
    let G_C : Matrix S S ℂ := Matrix.of fun s t ↦ φC ⟪u₀ s, u₀ t⟫_𝕜
    0 ≤ (star z ⬝ᵥ G_C *ᵥ z).re ∧ (star z ⬝ᵥ G_C *ᵥ z).re ≤ M * ∑ s : S, ‖z s‖ ^ 2 := by
  intro G_C
  have hφ_star (w : 𝕜) : φC (star w) = star (φC w) :=
    Complex.ext (by simp [hre, RCLike.conj_re]) (by simp [him, RCLike.conj_im])
  have hφ_ofReal (r : ℝ) : φC (r : 𝕜) = (r : ℂ) :=
    Complex.ext (by simp [hre]) (by simp [him])
  have hφ_norm_sq (w : 𝕜) : ‖φC w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, RCLike.norm_sq_eq_def]
  have hgram_K (c : S → 𝕜) :
      RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u₀ s, u₀ t⟫_𝕜) =
        ‖∑ s : S, c s • u₀ s‖ ^ 2 ∧
      ‖∑ s : S, c s • u₀ s‖ ^ 2 ≤ M * ∑ s : S, ‖c s‖ ^ 2 := by
    have hexp : ‖∑ s : S, c s • u₀ s‖ ^ 2 =
        RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u₀ s, u₀ t⟫_𝕜) := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [mul_assoc]
    refine ⟨hexp.symm, ?_⟩
    set w : H := ∑ s : S, c s • u₀ s
    by_cases hw0 : ‖w‖ ^ 2 = 0
    · rw [hw0]
      exact mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
    have hww : ⟪w, w⟫_𝕜 = ∑ s : S, star (c s) * ⟪u₀ s, w⟫_𝕜 := by
      calc ⟪w, w⟫_𝕜 = ⟪∑ s : S, c s • u₀ s, w⟫_𝕜 := rfl
        _ = ∑ s : S, ⟪c s • u₀ s, w⟫_𝕜 := sum_inner Finset.univ (fun s ↦ c s • u₀ s) w
        _ = ∑ s : S, star (c s) * ⟪u₀ s, w⟫_𝕜 :=
            Finset.sum_congr rfl fun s _ ↦ inner_smul_left _ _ _
    have hcs1 : ‖w‖ ^ 2 ≤ ∑ s : S, ‖c s‖ * ‖⟪u₀ s, w⟫_𝕜‖ := by
      calc ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) w).symm
        _ ≤ ‖⟪w, w⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖∑ s : S, star (c s) * ⟪u₀ s, w⟫_𝕜‖ := by rw [hww]
        _ ≤ ∑ s : S, ‖c s‖ * ‖⟪u₀ s, w⟫_𝕜‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ fun s ↦ star (c s) * ⟪u₀ s, w⟫_𝕜
    have hcs2 : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (‖w‖ ^ 2) * (M * ∑ s : S, ‖c s‖ ^ 2) := by
      calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∑ s : S, ‖c s‖ * ‖⟪u₀ s, w⟫_𝕜‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ ≤ (∑ s : S, ‖c s‖ ^ 2) * (∑ s : S, ‖⟪u₀ s, w⟫_𝕜‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (∑ s : S, ‖c s‖ ^ 2) * (M * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbessel w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (‖w‖ ^ 2) * (M * ∑ s : S, ‖c s‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hcs2 hw_pos
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · let x : S → 𝕜 := fun s ↦ ((z s).re : 𝕜)
    let y : S → 𝕜 := fun s ↦ ((z s).im : 𝕜)
    have him0 (w : 𝕜) : RCLike.im w = 0 := by
      have h := RCLike.I_im w
      rw [hI0, RCLike.zero_im, mul_zero] at h
      exact h.symm
    have hsplit : (star z ⬝ᵥ G_C *ᵥ z).re =
        RCLike.re (∑ s : S, ∑ t : S, star (x s) * x t * ⟪u₀ s, u₀ t⟫_𝕜) +
          RCLike.re (∑ s : S, ∑ t : S, star (y s) * y t * ⟪u₀ s, u₀ t⟫_𝕜) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, map_sum, G_C,
        Matrix.of_apply, Pi.star_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hl : (star (z s) * (φC ⟪u₀ s, u₀ t⟫_𝕜 * z t)).re =
          ((z s).re * (z t).re + (z s).im * (z t).im) * RCLike.re ⟪u₀ s, u₀ t⟫_𝕜 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, hre, him, him0 ⟪u₀ s, u₀ t⟫_𝕜]
        ring
      have hr : RCLike.re (star (x s) * x t * ⟪u₀ s, u₀ t⟫_𝕜) +
          RCLike.re (star (y s) * y t * ⟪u₀ s, u₀ t⟫_𝕜) =
          ((z s).re * (z t).re + (z s).im * (z t).im) * RCLike.re ⟪u₀ s, u₀ t⟫_𝕜 := by
        dsimp [x, y]
        rw [RCLike.conj_ofReal, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
        ring
      exact hl.trans hr.symm
    have hnorm_xy : (∑ s : S, ‖x s‖ ^ 2) + (∑ s : S, ‖y s‖ ^ 2) = ∑ s : S, ‖z s‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [x, y]
      rw [RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have hM_xy : M * (∑ s : S, ‖x s‖ ^ 2) + M * (∑ s : S, ‖y s‖ ^ 2) =
        M * ∑ s : S, ‖z s‖ ^ 2 := by
      rw [← mul_add, hnorm_xy]
    obtain ⟨hx_eq, hx_le⟩ := hgram_K x
    obtain ⟨hy_eq, hy_le⟩ := hgram_K y
    rw [hsplit, hx_eq, hy_eq]
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by linarith⟩
  · let c : S → 𝕜 := fun s ↦ ((z s).re : 𝕜) + ((z s).im : 𝕜) * RCLike.I
    have hI_map : φC (RCLike.I : 𝕜) = Complex.I :=
      Complex.ext (by simp [hre, RCLike.I_re]) (by simp [him, hI1])
    have hc_map (s : S) : φC (c s) = z s := by
      simp [c, map_add, map_mul, hφ_ofReal, hI_map, Complex.re_add_im]
    have hc_norm (s : S) : ‖c s‖ ^ 2 = ‖z s‖ ^ 2 := by
      rw [← hφ_norm_sq, hc_map]
    have hquad_eq : (star z ⬝ᵥ G_C *ᵥ z).re =
        RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u₀ s, u₀ t⟫_𝕜) := by
      rw [← hre]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, G_C, Matrix.of_apply,
        Pi.star_apply, map_sum, map_mul, hφ_star, hc_map]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    obtain ⟨hc_eq, hc_le⟩ := hgram_K c
    simp_rw [hc_norm] at hc_le
    rw [hquad_eq, hc_eq]
    exact ⟨sq_nonneg _, hc_le⟩

/-- **Explicit-Constant Syndetic Riesz Selector**: for any unit-norm `B`-Bessel family `u : ι → H`
(`0 < B`) over `𝕜` (`[RCLike 𝕜]`), any `ε ∈ (0, 1)`, and any pairwise disjoint finite subsets
`J : Fin K → Finset ι` satisfying `725 * B / ε ^ 3 ≤ (J j).card`, there exists `sel : Fin K → ι`
with `sel j ∈ J j` such that `fun j ↦ u (sel j)` is a `(1 - ε, 1 + ε)`-Riesz sequence. -/
theorem exists_riesz_selector_of_card_ge {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ι → H} {B ε : ℝ} (hB : 0 < B) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hu : ∀ i : ι, ‖u i‖ = 1) (hBessel : IsBesselFamily 𝕜 u B) {K : ℕ} (J : Fin K → Finset ι)
    (hdisj : Pairwise (Disjoint on J))
    (hcard : ∀ j : Fin K, 725 * B / ε ^ 3 ≤ ((J j).card : ℝ)) :
    ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
      IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j,
      isRieszSequence_iff_finset.mpr ⟨by linarith, by linarith, fun s c ↦ ?_⟩⟩
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp [hs]
  · let φC : 𝕜 →+* ℂ :=
      { toFun := fun z ↦ ⟨RCLike.re z, RCLike.im z⟩
        map_zero' := Complex.ext (by simp) (by simp)
        map_one' := Complex.ext (by simp) (by simp)
        map_add' := fun z w ↦ Complex.ext (by simp) (by simp)
        map_mul' := fun z w ↦
          Complex.ext
            (by simp [Complex.mul_re, RCLike.mul_re])
            (by simp [Complex.mul_im, RCLike.mul_im]) }
    have hφ_re (w : 𝕜) : (φC w).re = RCLike.re w := rfl
    have hφ_im (w : 𝕜) : (φC w).im = RCLike.im w := rfl
    have hφ_star (w : 𝕜) : φC (star w) = star (φC w) :=
      Complex.ext (by simp [hφ_re, RCLike.conj_re]) (by simp [hφ_im, RCLike.conj_im])
    have hφ_norm_sq (w : 𝕜) : ‖φC w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hφ_re, hφ_im, RCLike.norm_sq_eq_def]
    let j₀ : Fin K := ⟨0, hK_pos⟩
    have hj₀_ne : (J j₀).Nonempty := by
      have hpos : (0 : ℝ) < ((J j₀).card : ℝ) :=
        (div_pos (by positivity) (pow_pos hε₀ 3)).trans_le (hcard j₀)
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨i₀, -⟩ := hj₀_ne
    have hB1 : 1 ≤ B := by
      have hsq := IsBesselFamily.norm_sq_le hBessel i₀
      rwa [hu i₀, one_pow] at hsq
    let m₁ : ℕ := Nat.ceil (4 / ε)
    let r₁ : ℕ := Nat.ceil (144 * B / ε ^ 2)
    have hm₁_le : (m₁ : ℝ) ≤ 5 / ε := by
      have hlt : (m₁ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have hone_lt : 1 < 1 / ε := (one_lt_div hε₀).mpr hε₁
      have h41 : 4 / ε + 1 / ε = 5 / ε := by ring
      have hsum : 4 / ε + 1 < 5 / ε := by linarith
      exact (hlt.trans hsum).le
    have hr₁_le : (r₁ : ℝ) ≤ 145 * B / ε ^ 2 := by
      have hlt : (r₁ : ℝ) < 144 * B / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hε2 : ε ^ 2 < 1 := by nlinarith
      have hone_lt : 1 < B / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε₀)).mpr (by linarith)
      have h144 : 144 * B / ε ^ 2 + B / ε ^ 2 = 145 * B / ε ^ 2 := by ring
      have hsum : 144 * B / ε ^ 2 + 1 < 145 * B / ε ^ 2 := by linarith
      exact (hlt.trans hsum).le
    have hcard_nat (j : Fin K) : m₁ * r₁ ≤ (J j).card := by
      have hprod : ((m₁ * r₁ : ℕ) : ℝ) ≤ 725 * B / ε ^ 3 := by
        rw [Nat.cast_mul]
        calc (m₁ : ℝ) * (r₁ : ℝ)
            ≤ (5 / ε) * (145 * B / ε ^ 2) :=
              mul_le_mul hm₁_le hr₁_le (Nat.cast_nonneg _) (by positivity)
          _ = 725 * B / ε ^ 3 := by ring
      exact Nat.cast_le.mp (hprod.trans (hcard j))
    let ej : ∀ j : Fin K, Fin (Fintype.card (J j)) ≃ J j := fun j ↦ (Fintype.equivFin (J j)).symm
    have hlt_card (j : Fin K) (q : Fin m₁ × Fin r₁) :
        (finProdFinEquiv q).val < Fintype.card (J j) := by
      rw [Fintype.card_coe]
      exact lt_of_lt_of_le (finProdFinEquiv q).isLt (hcard_nat j)
    let emb : ∀ j : Fin K, Fin m₁ × Fin r₁ → J j :=
      fun j q ↦ ej j ⟨(finProdFinEquiv q).val, hlt_card j q⟩
    let φ : (Fin K × Fin m₁) × Fin r₁ → ι := fun p ↦ (emb p.1.1 (p.1.2, p.2)).val
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨j₁, l₁⟩, a₁⟩ ⟨⟨j₂, l₂⟩, a₂⟩ heq
      dsimp only [φ] at heq
      have hj : j₁ = j₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne)
          (emb j₁ (l₁, a₁)).property (heq ▸ (emb j₂ (l₂, a₂)).property)
      subst hj
      have hemb_eq : emb j₁ (l₁, a₁) = emb j₁ (l₂, a₂) := Subtype.ext heq
      have hfin_eq := (ej j₁).injective hemb_eq
      have hval_eq : (finProdFinEquiv (l₁, a₁)).val = (finProdFinEquiv (l₂, a₂)).val :=
        congrArg (fun x : Fin (Fintype.card (J j₁)) ↦ x.val) hfin_eq
      have hpair_eq : (l₁, a₁) = (l₂, a₂) := finProdFinEquiv.injective (Fin.ext hval_eq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair_eq
      rfl
    let S₀ : Type := (Fin K × Fin m₁) × Fin r₁
    let φEmb : S₀ ↪ ι := ⟨φ, hφ_inj⟩
    have hS₀_bessel (x : H) : ∑ p : S₀, ‖⟪u (φ p), x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
      have hmap : (∑ p : S₀, ‖⟪u (φ p), x⟫_𝕜‖ ^ 2) =
          ∑ i ∈ Finset.univ.map φEmb, ‖⟪u i, x⟫_𝕜‖ ^ 2 :=
        (Finset.sum_map Finset.univ φEmb (fun i ↦ ‖⟪u i, x⟫_𝕜‖ ^ 2)).symm
      rw [hmap]
      exact ((hBessel.summable x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans (hBessel.tsum_le x)
    let G₀ : Matrix S₀ S₀ ℂ := Matrix.of fun p q ↦ φC ⟪u (φ p), u (φ q)⟫_𝕜
    have hG₀_herm : G₀.IsHermitian := by
      ext p q
      simp only [G₀, Matrix.conjTranspose_apply, Matrix.of_apply, ← hφ_star,
        RCLike.star_def, inner_conj_symm]
    have hG₀_psd : G₀.PosSemidef := by
      rw [PaperLib.Matrix.posSemidef_iff_re_quadForm]
      exact ⟨hG₀_herm,
        fun z ↦ (gram_complex_quad_bounds_of_ringHom φC hφ_re hφ_im (u ∘ φ) hB.le hS₀_bessel z).1⟩
    have hG₀_le : G₀ ≤ B • (1 : Matrix S₀ S₀ ℂ) := by
      rw [PaperLib.Matrix.le_iff_re_quadForm hG₀_herm (PaperLib.Matrix.isHermitian_real_smul_one B)]
      intro z
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
        Complex.re_ofReal_mul, PaperLib.Matrix.re_star_dotProduct_self_eq_sum_sq]
      exact (gram_complex_quad_bounds_of_ringHom φC hφ_re hφ_im (u ∘ φ) hB.le hS₀_bessel z).2
    have hG₀_diag (p : S₀) : G₀ p p = 1 := by
      have hpp : ⟪u (φ p), u (φ p)⟫_𝕜 = 1 := by
        simp [inner_self_eq_norm_sq_to_K, hu (φ p)]
      change φC ⟪u (φ p), u (φ p)⟫_𝕜 = 1
      rw [hpp, map_one]
    obtain ⟨sel₁, sel₂, hquad⟩ :=
      PaperLib.Matrix.exists_iteratedBlockSelector_quadForm_bounds
        hB hε₀ hε₁ (Nat.le_ceil _) (Nat.le_ceil _) hG₀_psd hG₀_le hG₀_diag
    let f : Fin K → S₀ := fun j ↦ ((j, sel₂ j), sel₁ (j, sel₂ j))
    let sel : Fin K → ι := fun j ↦ φ (f j)
    have hsel_mem (j : Fin K) : sel j ∈ J j :=
      (emb j (sel₂ j, sel₁ (j, sel₂ j))).property
    refine ⟨sel, hsel_mem,
      isRieszSequence_iff_finset.mpr ⟨by linarith, by linarith, fun s c ↦ ?_⟩⟩
    let z : Fin K → ℂ := fun j ↦ if j ∈ s then φC (c j) else 0
    have hz_norm : ∑ j : Fin K, ‖z j‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by
      have h1 : (∑ j : Fin K, ‖z j‖ ^ 2) =
          ∑ j : Fin K, if j ∈ s then ‖c j‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjs : j ∈ s
        · simp [z, hjs, hφ_norm_sq]
        · simp [z, hjs]
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    let G_sel : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun j₁ j₂ ↦ G₀ (f j₁) (f j₂)
    have hz_gram : (star z ⬝ᵥ G_sel *ᵥ z).re = ‖∑ j ∈ s, c j • u (sel j)‖ ^ 2 := by
      have hexp : ‖∑ j ∈ s, c j • u (sel j)‖ ^ 2 =
          RCLike.re (∑ j ∈ s, ∑ k ∈ s, star (c j) * c k * ⟪u (sel j), u (sel k)⟫_𝕜) := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
      have hmap_re : RCLike.re (∑ j ∈ s, ∑ k ∈ s, star (c j) * c k * ⟪u (sel j), u (sel k)⟫_𝕜) =
          (∑ j ∈ s, ∑ k ∈ s, star (φC (c j)) * φC (c k) * φC ⟪u (sel j), u (sel k)⟫_𝕜).re := by
        rw [← hφ_re]
        simp only [map_sum, map_mul, hφ_star]
      rw [hexp, hmap_re]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, G_sel, G₀, Matrix.of_apply,
        Pi.star_apply]
      have hrow (j : Fin K) :
          (∑ k : Fin K, star (z j) * (φC ⟪u (sel j), u (sel k)⟫_𝕜 * z k)) =
            if j ∈ s then
              ∑ k ∈ s, star (φC (c j)) * φC (c k) * φC ⟪u (sel j), u (sel k)⟫_𝕜
            else 0 := by
        by_cases hjs : j ∈ s
        · simp only [z, hjs, ↓reduceIte]
          have h1 : (∑ k : Fin K, star (φC (c j)) *
              (φC ⟪u (sel j), u (sel k)⟫_𝕜 * if k ∈ s then φC (c k) else 0)) =
              ∑ k : Fin K, if k ∈ s then star (φC (c j)) * φC (c k) *
                φC ⟪u (sel j), u (sel k)⟫_𝕜 else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hks : k ∈ s
            · simp only [hks, ↓reduceIte]
              ring
            · simp only [hks, ↓reduceIte, mul_zero]
          rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp only [z, hjs, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
      refine (Finset.sum_congr rfl fun j _ ↦ hrow j).trans ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hbounds := hquad z
    dsimp only at hbounds
    rwa [hz_norm, hz_gram] at hbounds

end PaperLib.InnerProductSpace

end
