module

public import PaperLib.Analysis.Matrix.TakagiFactorization.Basic
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complex-Symmetric Procrustes Alignment of Symmetrized Outer Products

This module develops closed-form complex symmetric unitary alignment and contractive
signal-subspace partial-isometry properties for symmetrized outer products
`T = PaperLib.Matrix.colOuterProduct f g + (PaperLib.Matrix.colOuterProduct f g)ᵀ`:

1. **Symmetrized outer product & trace pairing**: `Matrix.symmOuterProduct` (`Tᵀ = T`), trace
   pairing `Matrix.trace_conjTranspose_symmOuterProduct_mul`
   (`(Tᴴ * Θ).trace = 2 * (star f ⬝ᵥ (Θ *ᵥ g))` whenever `Θᵀ = Θ`), and the unitary Cauchy–Schwarz
   bound `Matrix.norm_dotProduct_mulVec_le_of_mem_unitaryGroup`.
2. **Closed-form alignment & singular-value sum**:
   `Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq` constructs an explicit
   `Θ₀ ∈ complexSymmetricUnitarySet ι` attaining `star f ⬝ᵥ (Θ₀ *ᵥ g) = ‖f‖₂ * ‖g‖₂` for
   arbitrary `f, g : ι → ℂ`, and `Matrix.sum_singularValues_symmOuterProduct` proves
   `∑ i, (toEuclideanLin T).singularValues i = 2 * ‖f‖₂ * ‖g‖₂`.
3. **Signal-subspace partial isometry & rank-two SVD alignment**: for any rank-`r` complex
   symmetric matrix `T`, `Matrix.svd_signal_projection_isSymm_and_contractive` proves that
   `P = U₁ * V₁ᴴ` is complex symmetric, contractive (`(1 - Pᴴ * P).PosSemidef`), and preserves the
   full singular-value trace pairing; when `(symmOuterProduct f g).rank = 2` (`2 ≤ M`),
   `Matrix.svd_nullspace_extension_dotProduct_mulVec_eq` proves that every SVD nullspace extension
   `U₁ * V₁ᴴ + V₂.map star * Q.map star * Qᴴ * V₂ᴴ` belongs to
   `complexSymmetricUnitarySet (Fin M)` and attains `‖f‖₂ * ‖g‖₂`.

## Main declarations

- `Matrix.symmOuterProduct`, `Matrix.symmOuterProduct_def`, `Matrix.symmOuterProduct_apply`,
  `Matrix.symmOuterProduct_transpose`.
- `Matrix.trace_conjTranspose_symmOuterProduct_mul`,
  `Matrix.norm_dotProduct_mulVec_le_of_mem_unitaryGroup`,
  `Matrix.re_dotProduct_mulVec_le_of_mem_unitaryGroup`.
- `Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq`,
  `Matrix.sum_singularValues_symmOuterProduct`.
- `Matrix.exists_ordered_svd`, `Matrix.svd_signal_projection_isSymm_and_contractive`,
  `Matrix.svd_nullspace_extension_dotProduct_mulVec_eq`.
- `Matrix.symmOuterProduct_fin_three_witness`.

## References

* Ignacio Santamaria, Jesus Gutierrez, Mohammad Soleymani, Eduard Jorswieck, *Rate Analysis and
  Optimization of LoS Beyond Diagonal RIS-assisted MIMO Systems*, arXiv:2504.07647 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

section SymmOuterProduct

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

/-- Symmetrized rank-two outer product `T = f * gᴴ + (f * gᴴ)ᵀ`. -/
def symmOuterProduct {ι : Type*} (f g : ι → ℂ) : Matrix ι ι ℂ :=
  PaperLib.Matrix.colOuterProduct f g + (PaperLib.Matrix.colOuterProduct f g)ᵀ

/-- Definitional expansion of `Matrix.symmOuterProduct`. -/
theorem symmOuterProduct_def {ι : Type*} (f g : ι → ℂ) :
    symmOuterProduct f g =
      PaperLib.Matrix.colOuterProduct f g + (PaperLib.Matrix.colOuterProduct f g)ᵀ := rfl

/-- Entrywise evaluation of `Matrix.symmOuterProduct`. -/
@[simp, grind =]
theorem symmOuterProduct_apply {ι : Type*} (f g : ι → ℂ) (i j : ι) :
    symmOuterProduct f g i j = f i * star (g j) + f j * star (g i) := rfl

/-- `Matrix.symmOuterProduct f g` is complex symmetric (`Tᵀ = T`). -/
@[simp]
theorem symmOuterProduct_transpose {ι : Type*} (f g : ι → ℂ) :
    (symmOuterProduct f g)ᵀ = symmOuterProduct f g := by
  ext i j
  simp [add_comm]

/-- Trace pairing `(Tᴴ * Θ).trace = 2 * (star f ⬝ᵥ (Θ *ᵥ g))` for any complex symmetric matrix
`Θ` (`Θᵀ = Θ`). -/
theorem trace_conjTranspose_symmOuterProduct_mul {ι : Type*} [Fintype ι]
    (f g : ι → ℂ) {Θ : Matrix ι ι ℂ} (hΘ : Θᵀ = Θ) :
    ((symmOuterProduct f g)ᴴ * Θ).trace = 2 * (star f ⬝ᵥ (Θ *ᵥ g)) := by
  classical
  have h1 : (∑ i : ι, ∑ j : ι, star (f j) * g i * Θ j i) = star f ⬝ᵥ (Θ *ᵥ g) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : (∑ i : ι, ∑ j : ι, star (f i) * g j * Θ j i) = star f ⬝ᵥ (Θ *ᵥ g) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hΘji : Θ j i = Θ i j := congrFun (congrFun hΘ i) j
    rw [hΘji]
    ring
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, symmOuterProduct_apply,
    star_add, star_mul', star_star, add_mul, Finset.sum_add_distrib]
  rw [h1, h2, two_mul]

private lemma norm_toLp_unitary_mulVec_align {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hdot : star ((U : Matrix ι ι ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have hre := congrArg RCLike.re hdot
  simpa only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re] using hre

/-- Unitary Cauchy–Schwarz bound: `‖star f ⬝ᵥ (Θ *ᵥ g)‖ ≤ ‖f‖₂ * ‖g‖₂` for every
`Θ : unitaryGroup ι ℂ`. -/
theorem norm_dotProduct_mulVec_le_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℂ) (Θ : unitaryGroup ι ℂ) :
    ‖star f ⬝ᵥ ((Θ : Matrix ι ι ℂ) *ᵥ g)‖ ≤ ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ := by
  have hinner : star f ⬝ᵥ ((Θ : Matrix ι ι ℂ) *ᵥ g) =
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 ((Θ : Matrix ι ι ℂ) *ᵥ g)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  rw [hinner, ← norm_toLp_unitary_mulVec_align Θ g]
  exact norm_inner_le_norm (WithLp.toLp 2 f) (WithLp.toLp 2 ((Θ : Matrix ι ι ℂ) *ᵥ g))

/-- Real-part unitary Cauchy–Schwarz bound: `RCLike.re (star f ⬝ᵥ (Θ *ᵥ g)) ≤ ‖f‖₂ * ‖g‖₂` for
every `Θ : unitaryGroup ι ℂ`. -/
theorem re_dotProduct_mulVec_le_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℂ) (Θ : unitaryGroup ι ℂ) :
    RCLike.re (star f ⬝ᵥ ((Θ : Matrix ι ι ℂ) *ᵥ g)) ≤ ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ :=
  (RCLike.re_le_norm _).trans (norm_dotProduct_mulVec_le_of_mem_unitaryGroup f g Θ)

end SymmOuterProduct

section AlignmentAttainment

private lemma conj_transpose_mul_self_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) :
    ((Q : Matrix ι ι ℂ)ᴴ)ᵀ * (Q : Matrix ι ι ℂ)ᵀ = 1 := by
  have hQr : (Q : Matrix ι ι ℂ) * (Q : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.property
  ext i j
  have hij := congrArg star (congrFun (congrFun hQr i) j)
  simpa [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.one_apply,
    apply_ite star, mul_comm] using hij

private lemma conj_mul_transpose_mem_complexSymmetricUnitarySet {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Q : unitaryGroup ι ℂ) {D : Matrix ι ι ℂ}
    (hD_symm : Dᵀ = D) (hD_unit : Dᴴ * D = 1) :
    (Q : Matrix ι ι ℂ) * D * (Q : Matrix ι ι ℂ)ᵀ ∈ complexSymmetricUnitarySet ι := by
  have hQl : (Q : Matrix ι ι ℂ)ᴴ * (Q : Matrix ι ι ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
  have hQT : ((Q : Matrix ι ι ℂ)ᵀ)ᴴ * (Q : Matrix ι ι ℂ)ᵀ = 1 := by
    have h1 : ((Q : Matrix ι ι ℂ)ᵀ)ᴴ = ((Q : Matrix ι ι ℂ)ᴴ)ᵀ := by
      ext i j; simp [conjTranspose_apply]
    rw [h1]
    exact conj_transpose_mul_self_of_unitary Q
  rw [mem_complexSymmetricUnitarySet_iff]
  refine ⟨?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hD_symm, Matrix.mul_assoc]
  · calc ((Q : Matrix ι ι ℂ) * D * (Q : Matrix ι ι ℂ)ᵀ)ᴴ *
            ((Q : Matrix ι ι ℂ) * D * (Q : Matrix ι ι ℂ)ᵀ)
        = ((Q : Matrix ι ι ℂ)ᵀ)ᴴ * (Dᴴ * ((Q : Matrix ι ι ℂ)ᴴ * (Q : Matrix ι ι ℂ)) * D) *
            (Q : Matrix ι ι ℂ)ᵀ := by
          rw [conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ((Q : Matrix ι ι ℂ)ᵀ)ᴴ * (Dᴴ * D) * (Q : Matrix ι ι ℂ)ᵀ := by
          rw [hQl, Matrix.mul_one]
      _ = 1 := by rw [hD_unit, Matrix.mul_one, hQT]

private lemma unitary_transpose_mulVec_star_col {M : ℕ} (Q : unitaryGroup (Fin M) ℂ) (a : Fin M) :
    (Q : Matrix (Fin M) (Fin M) ℂ)ᵀ *ᵥ
      star ((Q : Matrix (Fin M) (Fin M) ℂ).col a) = Pi.single a 1 := by
  have hQl : (Q : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Q : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
  have hq : (Q : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ
      ((Q : Matrix (Fin M) (Fin M) ℂ).col a) = Pi.single a 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, hQl, one_mulVec]
  ext x
  have hx := congrArg star (congrFun hq x)
  simpa [mulVec, dotProduct, conjTranspose_apply, transpose_apply, Pi.single_apply,
    apply_ite star, mul_comm] using hx

private lemma dotProduct_twoBlock (k : ℕ) (a₀ a₁ b₀ b₁ : ℂ) :
    star (fun i : Fin (k + 2) ↦ if i = 0 then a₀ else if i = 1 then a₁ else 0) ⬝ᵥ
      (fun i : Fin (k + 2) ↦ if i = 0 then b₀ else if i = 1 then b₁ else 0) =
      star a₀ * b₀ + star a₁ * b₁ := by
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : (∑ x : Fin k,
      star ((fun i : Fin (k + 2) ↦ if i = 0 then a₀ else if i = 1 then a₁ else 0) x.succ.succ) *
      (if x.succ.succ = (0 : Fin (k + 2)) then b₀
        else if x.succ.succ = 1 then b₁ else 0)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hx0 : x.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
      have hx1 : x.succ.succ ≠ (1 : Fin (k + 2)) :=
        fun h ↦ Fin.succ_ne_zero x (Fin.succ_inj.mp h)
      simp [hx0, hx1]
  have h10 : (1 : Fin (k + 2)) ≠ 0 := by simp
  have h11 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)) = 1 := rfl
  simp only [Pi.star_apply, h11, ↓reduceIte, h10]
  rw [htail, add_zero]

private lemma exists_mem_complexSymmetricUnitarySet_fin :
    ∀ (M : ℕ) (f g : Fin M → ℂ),
      ∃ Θ₀ ∈ complexSymmetricUnitarySet (Fin M),
        star f ⬝ᵥ (Θ₀ *ᵥ g) = ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ)
  | 0, f, g => by
    have hf0 : f = 0 := Subsingleton.elim f 0
    refine ⟨1, ?_, by simp [hf0]⟩
    rw [mem_complexSymmetricUnitarySet_iff]
    exact ⟨transpose_one, by simp⟩
  | 1, f, g => by
    by_cases hf : f 0 = 0
    · refine ⟨1, ?_, ?_⟩
      · rw [mem_complexSymmetricUnitarySet_iff]; exact ⟨transpose_one, by simp⟩
      · have hf0 : f = 0 := funext fun i ↦ by fin_cases i; exact hf
        simp [hf0]
    · by_cases hg : g 0 = 0
      · refine ⟨1, ?_, ?_⟩
        · rw [mem_complexSymmetricUnitarySet_iff]; exact ⟨transpose_one, by simp⟩
        · have hg0 : g = 0 := funext fun i ↦ by fin_cases i; exact hg
          simp [hg0]
      · let r₁ : ℝ := ‖f 0‖
        let r₂ : ℝ := ‖g 0‖
        have hr₁ : 0 < r₁ := norm_pos_iff.mpr hf
        have hr₂ : 0 < r₂ := norm_pos_iff.mpr hg
        let u : ℂ := (f 0 / (r₁ : ℂ)) * (star (g 0) / (r₂ : ℂ))
        let Θ₀ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ u
        have hΘ_symm : Θ₀ᵀ = Θ₀ := by ext i j; fin_cases i; fin_cases j; rfl
        have hff : star (f 0) * f 0 = ((r₁ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq (f 0)
        have hgg : star (g 0) * g 0 = ((r₂ ^ 2 : ℝ) : ℂ) := star_mul_self_eq_norm_sq (g 0)
        have hΘ_unit : Θ₀ᴴ * Θ₀ = 1 := by
          ext i j
          fin_cases i; fin_cases j
          simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_one, Θ₀, Matrix.of_apply,
            Matrix.one_apply_eq]
          have hu_star : star u = (star (f 0) / (r₁ : ℂ)) * (g 0 / (r₂ : ℂ)) := by
            simp only [u, star_mul', star_div₀, RCLike.star_def, Complex.conj_ofReal,
              Complex.conj_conj]
          rw [hu_star]
          calc (star (f 0) / (r₁ : ℂ)) * (g 0 / (r₂ : ℂ)) *
                  ((f 0 / (r₁ : ℂ)) * (star (g 0) / (r₂ : ℂ)))
              = ((star (f 0) * f 0) / ((r₁ : ℂ) * (r₁ : ℂ))) *
                  ((star (g 0) * g 0) / ((r₂ : ℂ) * (r₂ : ℂ))) := by ring
            _ = (((r₁ ^ 2 : ℝ) : ℂ) / ((r₁ ^ 2 : ℝ) : ℂ)) *
                  (((r₂ ^ 2 : ℝ) : ℂ) / ((r₂ ^ 2 : ℝ) : ℂ)) := by
                rw [hff, hgg]; push_cast; ring
            _ = 1 := by
                rw [div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr₁.ne')),
                  div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr₂.ne')), mul_one]
        refine ⟨Θ₀, (mem_complexSymmetricUnitarySet_iff Θ₀).mpr ⟨hΘ_symm, hΘ_unit⟩, ?_⟩
        have hnf : ‖WithLp.toLp 2 f‖ = r₁ := by
          refine (sq_eq_sq₀ (norm_nonneg _) hr₁.le).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        have hng : ‖WithLp.toLp 2 g‖ = r₂ := by
          refine (sq_eq_sq₀ (norm_nonneg _) hr₂.le).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        rw [hnf, hng]
        simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, Θ₀, Matrix.of_apply]
        calc star (f 0) * (u * g 0)
            = ((star (f 0) * f 0) / (r₁ : ℂ)) * ((star (g 0) * g 0) / (r₂ : ℂ)) := by
              dsimp only [u]; ring
          _ = (((r₁ ^ 2 : ℝ) : ℂ) / (r₁ : ℂ)) * (((r₂ ^ 2 : ℝ) : ℂ) / (r₂ : ℂ)) := by
              rw [hff, hgg]
          _ = ((r₁ * r₂ : ℝ) : ℂ) := by
              have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
              have hr2c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
              push_cast
              field_simp [hr1c, hr2c]
  | k + 2, f, g => by
    by_cases hf : f = 0
    · refine ⟨1, ?_, ?_⟩
      · rw [mem_complexSymmetricUnitarySet_iff]; exact ⟨transpose_one, by simp⟩
      · simp [hf]
    · by_cases hg : g = 0
      · refine ⟨1, ?_, ?_⟩
        · rw [mem_complexSymmetricUnitarySet_iff]; exact ⟨transpose_one, by simp⟩
        · simp [hg]
      · let nf : ℝ := ‖WithLp.toLp 2 f‖
        let ng : ℝ := ‖WithLp.toLp 2 g‖
        have hnf : 0 < nf := norm_pos_iff.mpr fun h0 ↦ hf <| by
          ext i; exact congrFun (congrArg WithLp.ofLp h0) i
        have hng : 0 < ng := norm_pos_iff.mpr fun h0 ↦ hg <| by
          ext i; exact congrFun (congrArg WithLp.ofLp h0) i
        let q₀ : Fin (k + 2) → ℂ := ((nf⁻¹ : ℝ) : ℂ) • f
        have hq₀_norm : ‖WithLp.toLp 2 q₀‖ = 1 := by
          have hsmul : WithLp.toLp 2 q₀ = ((nf⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 f := rfl
          rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnf.le),
            inv_mul_cancel₀ hnf.ne']
        have hq₀_dot : star q₀ ⬝ᵥ q₀ = 1 := by
          have h1 : ⟪WithLp.toLp 2 q₀, WithLp.toLp 2 q₀⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hq₀_norm]; simp
          rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        let b : ℂ := star q₀ ⬝ᵥ star g
        let w : Fin (k + 2) → ℂ := star g - b • q₀
        have hqw : star q₀ ⬝ᵥ w = 0 := by
          simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hq₀_dot, mul_one, b, sub_self]
        by_cases hw : w = 0
        · have hsg_eq : star g = b • q₀ := sub_eq_zero.mp hw
          have hg_eq : g = star b • star q₀ := by
            simpa only [star_star, star_smul] using congrArg star hsg_eq
          have hbnorm : ‖b‖ = ng := by
            have h1 : ‖WithLp.toLp 2 (star g)‖ = ng := by
              refine (sq_eq_sq₀ (norm_nonneg _) hng.le).mp ?_
              simp [ng, EuclideanSpace.norm_sq_eq]
            have h2 : WithLp.toLp 2 (star g) = b • WithLp.toLp 2 q₀ := by
              ext i; exact congrFun hsg_eq i
            rw [h2, norm_smul, hq₀_norm, mul_one] at h1
            exact h1
          have hbb : star b * b = ((ng ^ 2 : ℝ) : ℂ) := by
            rw [star_mul_self_eq_norm_sq, hbnorm]
          let f_ext : Fin (k + 2) → EuclideanSpace ℂ (Fin (k + 2)) :=
            fun i ↦ if i = 0 then WithLp.toLp 2 q₀ else 0
          have hf_ortho : Orthonormal ℂ (({0} : Set (Fin (k + 2))).domRestrict f_ext) := by
            refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
            · simp only [Set.mem_singleton_iff] at hi; subst hi
              simpa [f_ext] using hq₀_norm
            · simp only [Set.mem_singleton_iff] at hi hj
              exact absurd (Subtype.ext (hi.trans hj.symm)) hij
          obtain ⟨basisQ, hbasisQ⟩ := hf_ortho.exists_orthonormalBasis_extension_of_card_eq
            (ι := Fin (k + 2)) (by simp)
          have hQ0 : basisQ 0 = WithLp.toLp 2 q₀ := by
            simpa [f_ext] using hbasisQ 0 (Set.mem_singleton 0)
          let Q : unitaryGroup (Fin (k + 2)) ℂ :=
            ⟨(EuclideanSpace.basisFun (Fin (k + 2)) ℂ).toBasis.toMatrix basisQ.toBasis,
              (EuclideanSpace.basisFun (Fin (k + 2)) ℂ).toMatrix_orthonormalBasis_mem_unitary
                basisQ⟩
          have hQ_col0 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).col 0 = q₀ := by
            ext i
            simp only [Q, col_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
              EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, hQ0]
          let phase : ℂ := b / (ng : ℂ)
          let D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
            diagonal (Function.update (fun _ : Fin (k + 2) ↦ (1 : ℂ)) 0 phase)
          have hD_symm : Dᵀ = D := diagonal_transpose _
          have hD_unit : Dᴴ * D = 1 := by
            rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
            congr 1; ext i
            rcases eq_or_ne i 0 with rfl | hi
            · simp only [Function.update_self, Pi.star_apply]
              dsimp only [phase]
              rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
              calc (starRingEnd ℂ b / (ng : ℂ)) * (b / (ng : ℂ))
                  = (star b * b) / ((ng : ℂ) * (ng : ℂ)) := by
                    rw [Complex.star_def]; ring
                _ = ((ng ^ 2 : ℝ) : ℂ) / ((ng ^ 2 : ℝ) : ℂ) := by rw [hbb]; push_cast; ring
                _ = 1 := div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hng.ne'))
            · simp [Function.update_of_ne hi]
          let Θ₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
            (Q : Matrix _ _ ℂ) * D * (Q : Matrix _ _ ℂ)ᵀ
          refine ⟨Θ₀, conj_mul_transpose_mem_complexSymmetricUnitarySet Q hD_symm hD_unit, ?_⟩
          have hQT_sq0 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)ᵀ *ᵥ star q₀ =
              Pi.single 0 1 := by
            simpa only [hQ_col0] using unitary_transpose_mulVec_star_col Q 0
          have hΘg : Θ₀ *ᵥ g = (ng : ℂ) • q₀ := by
            calc Θ₀ *ᵥ g
                = (Q : Matrix _ _ ℂ) *ᵥ (D *ᵥ ((Q : Matrix _ _ ℂ)ᵀ *ᵥ (star b • star q₀))) := by
                  simp only [Θ₀, hg_eq, ← mulVec_mulVec]
              _ = star b • ((Q : Matrix _ _ ℂ) *ᵥ (D *ᵥ Pi.single 0 (1 : ℂ))) := by
                  rw [mulVec_smul, hQT_sq0, mulVec_smul, mulVec_smul]
              _ = (star b * phase) • q₀ := by
                  have hD0 : D *ᵥ Pi.single 0 (1 : ℂ) = phase • Pi.single 0 1 := by
                    ext i
                    rcases eq_or_ne i 0 with rfl | hi
                    · simp [D, mulVec_diagonal]
                    · simp [D, mulVec_diagonal, hi]
                  rw [hD0, mulVec_smul, ← hQ_col0, mulVec_single_one, smul_smul]
              _ = (ng : ℂ) • q₀ := by
                  have hbp : star b * phase = (ng : ℂ) := by
                    calc star b * (b / (ng : ℂ))
                        = (star b * b) / (ng : ℂ) := by ring
                      _ = ((ng ^ 2 : ℝ) : ℂ) / (ng : ℂ) := by rw [hbb]
                      _ = (ng : ℂ) := by
                          have hngc : (ng : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hng.ne'
                          push_cast; field_simp [hngc]
                  rw [hbp]
          have hf_eq : f = (nf : ℂ) • q₀ := by
            ext i
            have hnf_c : (nf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnf.ne'
            simp [q₀, hnf_c]
          nth_rw 1 [hf_eq]
          rw [hΘg, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
            dotProduct_smul, hq₀_dot, smul_eq_mul, smul_eq_mul, mul_one]
          push_cast; rfl
        · let nw : ℝ := ‖WithLp.toLp 2 w‖
          have hnw : 0 < nw := norm_pos_iff.mpr fun h0 ↦ hw <| by
            ext i; exact congrFun (congrArg WithLp.ofLp h0) i
          let q₁ : Fin (k + 2) → ℂ := ((nw⁻¹ : ℝ) : ℂ) • w
          have hq₁_norm : ‖WithLp.toLp 2 q₁‖ = 1 := by
            have hsmul : WithLp.toLp 2 q₁ = ((nw⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 w := rfl
            rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
              inv_mul_cancel₀ hnw.ne']
          have hq₀₁ : star q₀ ⬝ᵥ q₁ = 0 := by
            simp only [q₁, dotProduct_smul, smul_eq_mul, hqw, mul_zero]
          have hq₁₀ : star q₁ ⬝ᵥ q₀ = 0 := by
            have h1 := congrArg star hq₀₁
            rw [star_dotProduct, star_star, star_zero] at h1
            exact dotProduct_comm (star q₁) q₀ ▸ h1
          have hq₁_dot : star q₁ ⬝ᵥ q₁ = 1 := by
            have h1 : ⟪WithLp.toLp 2 q₁, WithLp.toLp 2 q₁⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, hq₁_norm]; simp
            rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
          have hsg_eq : star g = b • q₀ + (nw : ℂ) • q₁ := by
            ext i
            have hnw_c : (nw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
            simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q₁]
            push_cast
            field_simp [hnw_c]
            ring
          have hg_eq : g = star b • star q₀ + (nw : ℂ) • star q₁ := by
            have h1 := congrArg star hsg_eq
            simpa only [star_add, star_smul, star_star, Complex.star_def,
              Complex.conj_ofReal] using h1
          have hpyth : star b * b + ((nw ^ 2 : ℝ) : ℂ) = ((ng ^ 2 : ℝ) : ℂ) := by
            have hgg_dot : star (b • q₀ + (nw : ℂ) • q₁) ⬝ᵥ (b • q₀ + (nw : ℂ) • q₁) =
                ((ng ^ 2 : ℝ) : ℂ) := by
              rw [← hsg_eq, star_star, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_comm]
              exact star_mul_self_eq_norm_sq (g i)
            have hexp : star (b • q₀ + (nw : ℂ) • q₁) ⬝ᵥ (b • q₀ + (nw : ℂ) • q₁) =
                star b * b + ((nw ^ 2 : ℝ) : ℂ) := by
              simp only [star_add, add_dotProduct, dotProduct_add, star_smul, smul_dotProduct,
                dotProduct_smul, hq₀_dot, hq₀₁, hq₁₀, hq₁_dot, Complex.star_def,
                Complex.conj_ofReal, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
              push_cast
              ring
            exact hexp.symm.trans hgg_dot
          let s : Set (Fin (k + 2)) := {0, 1}
          let f_ext : Fin (k + 2) → EuclideanSpace ℂ (Fin (k + 2)) := fun i ↦
            if i = 0 then WithLp.toLp 2 q₀ else if i = 1 then WithLp.toLp 2 q₁ else 0
          have hf_ortho : Orthonormal ℂ (s.domRestrict f_ext) := by
            refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
            · rcases hi with rfl | rfl
              · simp only [Set.domRestrict_apply, f_ext, ↓reduceIte]
                exact hq₀_norm
              · simp only [Set.domRestrict_apply, f_ext, one_ne_zero, ↓reduceIte]
                exact hq₁_norm
            · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact absurd rfl hij
              · simp only [Set.domRestrict_apply, f_ext, ↓reduceIte, one_ne_zero]
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
                exact hq₀₁
              · simp only [Set.domRestrict_apply, f_ext, one_ne_zero, ↓reduceIte]
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
                exact hq₁₀
              · exact absurd rfl hij
          obtain ⟨basisQ, hbasisQ⟩ := hf_ortho.exists_orthonormalBasis_extension_of_card_eq
            (ι := Fin (k + 2)) (by simp)
          have hQ0 : basisQ 0 = WithLp.toLp 2 q₀ := by
            simpa [f_ext] using hbasisQ 0 (by simp [s])
          have hQ1 : basisQ 1 = WithLp.toLp 2 q₁ := by
            have h01 : (1 : Fin (k + 2)) ≠ 0 := by simp
            simpa [f_ext, h01] using hbasisQ 1 (by simp [s])
          let Q : unitaryGroup (Fin (k + 2)) ℂ :=
            ⟨(EuclideanSpace.basisFun (Fin (k + 2)) ℂ).toBasis.toMatrix basisQ.toBasis,
              (EuclideanSpace.basisFun (Fin (k + 2)) ℂ).toMatrix_orthonormalBasis_mem_unitary
                basisQ⟩
          have hQ_col : ∀ j : Fin (k + 2),
              (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).col j = (basisQ j).ofLp := fun j ↦ by
            ext i
            simp only [Q, col_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
              EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
          have hQ_col0 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).col 0 = q₀ := by
            rw [hQ_col 0, hQ0]
          have hQ_col1 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).col 1 = q₁ := by
            rw [hQ_col 1, hQ1]
          let u₀₀ : ℂ := b / (ng : ℂ)
          let u₀₁ : ℂ := (nw : ℂ) / (ng : ℂ)
          let u₁₁ : ℂ := -star b / (ng : ℂ)
          let D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := Matrix.of fun i j ↦
            if i = 0 ∧ j = 0 then u₀₀
            else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then u₀₁
            else if i = 1 ∧ j = 1 then u₁₁
            else if i = j then 1 else 0
          have h01_ne : (0 : Fin (k + 2)) ≠ 1 := by simp
          have hD_symm : Dᵀ = D := by
            ext i j
            simp only [transpose_apply, D, Matrix.of_apply]
            by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
              by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1 <;>
              simp [hi0, hj0, hi1, hj1, h01_ne, h01_ne.symm, eq_comm]
          have hD_unit : Dᴴ * D = 1 := by
            have hngc : (ng : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hng.ne'
            have hDcol0 : D.col 0 = fun i : Fin (k + 2) ↦
                if i = 0 then u₀₀ else if i = 1 then u₀₁ else 0 := by
              ext i
              by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
                simp [D, hi0, hi1, h01_ne, h01_ne.symm]
            have hDcol1 : D.col 1 = fun i : Fin (k + 2) ↦
                if i = 0 then u₀₁ else if i = 1 then u₁₁ else 0 := by
              ext i
              by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;>
                simp [D, hi0, hi1, h01_ne, h01_ne.symm]
            have hDcol_gt : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ 1 →
                D.col j = Pi.single j 1 := fun j hj0 hj1 ↦ by
              ext i
              by_cases hij : i = j
              · subst hij; simp [D, hj0, hj1]
              · simp [D, hj0, hj1, hij]
            ext i j
            rw [Matrix.mul_apply]
            have hterm : (∑ x : Fin (k + 2), Dᴴ i x * D x j) =
                star (D.col i) ⬝ᵥ D.col j := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [conjTranspose_apply, col_apply]
            rw [hterm]
            rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
            · rw [hDcol0, dotProduct_twoBlock, Matrix.one_apply_eq]
              have hsu00 : star u₀₀ = star b / (ng : ℂ) := by simp [u₀₀]
              have hsu01 : star u₀₁ = (nw : ℂ) / (ng : ℂ) := by simp [u₀₁]
              rw [hsu00, hsu01]
              calc (star b / (ng : ℂ)) * (b / (ng : ℂ)) +
                      ((nw : ℂ) / (ng : ℂ)) * ((nw : ℂ) / (ng : ℂ))
                  = (star b * b + ((nw ^ 2 : ℝ) : ℂ)) / ((ng ^ 2 : ℝ) : ℂ) := by
                    push_cast; ring
                _ = ((ng ^ 2 : ℝ) : ℂ) / ((ng ^ 2 : ℝ) : ℂ) := by rw [hpyth]
                _ = 1 := div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hng.ne'))
            · rcases eq_or_ne j 1 with rfl | hj1
              · rw [hDcol0, hDcol1, dotProduct_twoBlock, Matrix.one_apply_ne h01_ne]
                have hsu00 : star u₀₀ = star b / (ng : ℂ) := by simp [u₀₀]
                have hsu01 : star u₀₁ = (nw : ℂ) / (ng : ℂ) := by simp [u₀₁]
                rw [hsu00, hsu01]
                dsimp only [u₀₁, u₁₁]
                ring
              · rw [hDcol0, hDcol_gt j hj0 hj1, dotProduct_single, mul_one,
                  Matrix.one_apply_ne hj0.symm]
                simp [hj0, hj1]
            · rcases eq_or_ne i 1 with rfl | hi1
              · rw [hDcol1, hDcol0, dotProduct_twoBlock, Matrix.one_apply_ne h01_ne.symm]
                have hsu01 : star u₀₁ = (nw : ℂ) / (ng : ℂ) := by simp [u₀₁]
                have hsu11 : star u₁₁ = -b / (ng : ℂ) := by simp [u₁₁]
                rw [hsu01, hsu11]
                dsimp only [u₀₀, u₀₁]
                ring
              · rw [hDcol_gt i hi0 hi1, hDcol0, Pi.star_single, star_one, single_dotProduct,
                  one_mul, Matrix.one_apply_ne hi0]
                simp [hi0, hi1]
            · rcases eq_or_ne i 1 with rfl | hi1 <;> rcases eq_or_ne j 1 with rfl | hj1
              · rw [hDcol1, dotProduct_twoBlock, Matrix.one_apply_eq]
                have hsu01 : star u₀₁ = (nw : ℂ) / (ng : ℂ) := by simp [u₀₁]
                have hsu11 : star u₁₁ = -b / (ng : ℂ) := by simp [u₁₁]
                rw [hsu01, hsu11]
                calc ((nw : ℂ) / (ng : ℂ)) * ((nw : ℂ) / (ng : ℂ)) +
                        (-b / (ng : ℂ)) * (-star b / (ng : ℂ))
                    = (star b * b + ((nw ^ 2 : ℝ) : ℂ)) / ((ng ^ 2 : ℝ) : ℂ) := by
                      push_cast; ring
                  _ = ((ng ^ 2 : ℝ) : ℂ) / ((ng ^ 2 : ℝ) : ℂ) := by rw [hpyth]
                  _ = 1 := div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hng.ne'))
              · rw [hDcol1, hDcol_gt j hj0 hj1, dotProduct_single, mul_one,
                  Matrix.one_apply_ne hj1.symm]
                simp [hj0, hj1]
              · rw [hDcol_gt i hi0 hi1, hDcol1, Pi.star_single, star_one, single_dotProduct,
                  one_mul, Matrix.one_apply_ne hi1]
                simp [hi0, hi1]
              · rw [hDcol_gt i hi0 hi1, hDcol_gt j hj0 hj1, Pi.star_single, star_one,
                  single_dotProduct, Pi.single_apply, one_mul, Matrix.one_apply]
          let Θ₀ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
            (Q : Matrix _ _ ℂ) * D * (Q : Matrix _ _ ℂ)ᵀ
          refine ⟨Θ₀, conj_mul_transpose_mem_complexSymmetricUnitarySet Q hD_symm hD_unit, ?_⟩
          have hQT_sq0 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)ᵀ *ᵥ star q₀ =
              Pi.single 0 1 := by
            simpa only [hQ_col0] using unitary_transpose_mulVec_star_col Q 0
          have hQT_sq1 : (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)ᵀ *ᵥ star q₁ =
              Pi.single 1 1 := by
            simpa only [hQ_col1] using unitary_transpose_mulVec_star_col Q 1
          have hD_act : D *ᵥ (star b • Pi.single 0 (1 : ℂ) + (nw : ℂ) • Pi.single 1 (1 : ℂ)) =
              (ng : ℂ) • Pi.single 0 1 := by
            have hngc : (ng : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hng.ne'
            ext i
            simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              mulVec_single_one, col_apply, Pi.single_apply]
            rcases eq_or_ne i 0 with rfl | hi0
            · have hD00 : D 0 0 = u₀₀ := by simp [D]
              have hD01 : D 0 1 = u₀₁ := by simp [D, h01_ne]
              rw [hD00, hD01]
              simp only [↓reduceIte, mul_one]
              calc star b * (b / (ng : ℂ)) + (nw : ℂ) * ((nw : ℂ) / (ng : ℂ))
                  = (star b * b + ((nw ^ 2 : ℝ) : ℂ)) / (ng : ℂ) := by push_cast; ring
                _ = ((ng ^ 2 : ℝ) : ℂ) / (ng : ℂ) := by rw [hpyth]
                _ = (ng : ℂ) := by push_cast; field_simp [hngc]
            · rcases eq_or_ne i 1 with rfl | hi1
              · have hD10 : D 1 0 = u₀₁ := by simp [D, h01_ne.symm]
                have hD11 : D 1 1 = u₁₁ := by simp [D, h01_ne.symm]
                rw [hD10, hD11]
                simp only [hi0, ↓reduceIte, mul_zero]
                dsimp only [u₀₁, u₁₁]
                ring
              · have hDi0 : D i 0 = 0 := by simp [D, hi0, hi1]
                have hDi1 : D i 1 = 0 := by simp [D, hi0, hi1]
                rw [hDi0, hDi1]
                simp [hi0]
          have hΘg : Θ₀ *ᵥ g = (ng : ℂ) • q₀ := by
            let Qm : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := Q
            calc Θ₀ *ᵥ g
                = Qm *ᵥ (D *ᵥ (Qmᵀ *ᵥ (star b • star q₀ + (nw : ℂ) • star q₁))) := by
                  simp only [Θ₀, Qm, hg_eq, ← mulVec_mulVec]
              _ = Qm *ᵥ (D *ᵥ
                    (star b • Pi.single 0 (1 : ℂ) + (nw : ℂ) • Pi.single 1 (1 : ℂ))) := by
                  rw [mulVec_add, mulVec_smul, mulVec_smul, hQT_sq0, hQT_sq1]
              _ = (ng : ℂ) • (Qm *ᵥ (Pi.single 0 (1 : ℂ) : Fin (k + 2) → ℂ)) := by
                  rw [hD_act, mulVec_smul]
              _ = (ng : ℂ) • q₀ := by rw [← hQ_col0, mulVec_single_one]
          have hf_eq : f = (nf : ℂ) • q₀ := by
            ext i
            have hnf_c : (nf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnf.ne'
            simp [q₀, hnf_c]
          nth_rw 1 [hf_eq]
          rw [hΘg, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
            dotProduct_smul, hq₀_dot, smul_eq_mul, smul_eq_mul, mul_one]
          push_cast; rfl

/-- **Closed-form attainment for rank-two symmetrized outer products**: for every finite index type
`ι` and every `f, g : ι → ℂ`, there exists `Θ₀ ∈ complexSymmetricUnitarySet ι` such that
`star f ⬝ᵥ (Θ₀ *ᵥ g) = ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ)`. -/
theorem exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f g : ι → ℂ) :
    ∃ Θ₀ ∈ complexSymmetricUnitarySet ι,
      star f ⬝ᵥ (Θ₀ *ᵥ g) = ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f' : Fin (Fintype.card ι) → ℂ := f ∘ e.symm
  let g' : Fin (Fintype.card ι) → ℂ := g ∘ e.symm
  obtain ⟨Θ', hΘ'_mem, hΘ'_dot⟩ := exists_mem_complexSymmetricUnitarySet_fin (Fintype.card ι) f' g'
  rw [mem_complexSymmetricUnitarySet_iff] at hΘ'_mem
  let Θ : Matrix ι ι ℂ := Θ'.submatrix e e
  have hΘ_symm : Θᵀ = Θ := by
    ext i j
    exact congrFun (congrFun hΘ'_mem.1 (e i)) (e j)
  have hΘ_unit : Θᴴ * Θ = 1 := by
    have h1 : Θᴴ = (Θ'ᴴ).submatrix e e := by ext i j; rfl
    rw [h1, submatrix_mul_equiv Θ'ᴴ Θ' e e e, hΘ'_mem.2, submatrix_one_equiv]
  have hdot : star f ⬝ᵥ (Θ *ᵥ g) = star f' ⬝ᵥ (Θ' *ᵥ g') := by
    simp only [dotProduct, mulVec, Θ, submatrix_apply, f', g', Function.comp_apply]
    refine Fintype.sum_equiv e
      (fun i ↦ star (f i) * ∑ x : ι, Θ' (e i) (e x) * g x)
      (fun a ↦ star (f (e.symm a)) * ∑ b : Fin (Fintype.card ι), Θ' a b * g (e.symm b))
      fun i ↦ ?_
    refine congr_arg₂ (· * ·) (by simp) ?_
    exact Fintype.sum_equiv e (fun j ↦ Θ' (e i) (e j) * g j)
      (fun b ↦ Θ' (e i) b * g (e.symm b)) fun j ↦ by simp
  have hnf : ‖WithLp.toLp 2 f'‖ = ‖WithLp.toLp 2 f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, f', Function.comp_apply]
    exact Fintype.sum_equiv e.symm (fun a ↦ ‖f (e.symm a)‖ ^ 2) (fun i ↦ ‖f i‖ ^ 2)
      (fun a ↦ rfl)
  have hng : ‖WithLp.toLp 2 g'‖ = ‖WithLp.toLp 2 g‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, g', Function.comp_apply]
    exact Fintype.sum_equiv e.symm (fun a ↦ ‖g (e.symm a)‖ ^ 2) (fun i ↦ ‖g i‖ ^ 2)
      (fun a ↦ rfl)
  refine ⟨Θ, (mem_complexSymmetricUnitarySet_iff Θ).mpr ⟨hΘ_symm, hΘ_unit⟩, ?_⟩
  rw [hdot, hΘ'_dot, hnf, hng]

/-- **Nuclear norm / singular-value sum of `symmOuterProduct f g`**:
`∑ i, (toEuclideanLin (symmOuterProduct f g)).singularValues i = 2 * ‖f‖₂ * ‖g‖₂`. -/
theorem sum_singularValues_symmOuterProduct {M : ℕ} (f g : Fin M → ℂ) :
    ∑ i : Fin M, (toEuclideanLin (symmOuterProduct f g)).singularValues i =
      2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ := by
  let T : Matrix (Fin M) (Fin M) ℂ := symmOuterProduct f g
  obtain ⟨W, d, hd_nn, hd_anti, hTak⟩ :=
    exists_takagi_factorization T (symmOuterProduct_transpose f g)
  have hsv : ∀ i : Fin M, (toEuclideanLin T).singularValues i = d i :=
    singularValues_toEuclideanLin_of_takagi T W d hd_nn hd_anti hTak
  rw [Finset.sum_congr rfl fun i _ ↦ hsv i]
  let Wm : Matrix (Fin M) (Fin M) ℂ := W
  have hWl : Wmᴴ * Wm = 1 := by
    simpa only [Wm, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp W.property
  have hWtWs : Wmᵀ * Wm.map star = 1 := by
    have h1 : Wm.map star = (Wmᴴ)ᵀ := by ext i j; simp [conjTranspose_apply]
    rw [h1, ← transpose_mul, hWl, transpose_one]
  have hTh : Tᴴ = Wm.map star * diagonal (fun i ↦ (d i : ℂ)) * Wmᴴ := by
    have h1 : (Wmᵀ)ᴴ = Wm.map star := by ext i j; simp [conjTranspose_apply]
    have h2 : (diagonal fun i : Fin M ↦ (d i : ℂ))ᴴ = diagonal fun i ↦ (d i : ℂ) := by
      rw [diagonal_conjTranspose]; congr 1; ext i; simp
    rw [hTak, conjTranspose_mul, conjTranspose_mul, h1, h2, Matrix.mul_assoc]
  have hle : ∑ i : Fin M, d i ≤ 2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ := by
    let Θw : Matrix (Fin M) (Fin M) ℂ := Wm * Wmᵀ
    have hΘw_mem : Θw ∈ complexSymmetricUnitarySet (Fin M) :=
      mul_transpose_mem_complexSymmetricUnitarySet W
    have htr_d : (Tᴴ * Θw).trace = ∑ i : Fin M, (d i : ℂ) := by
      calc (Tᴴ * Θw).trace
          = ((Wm.map star * diagonal (fun i ↦ (d i : ℂ)) * Wmᴴ) * (Wm * Wmᵀ)).trace := by
            rw [hTh]
        _ = (Wm.map star * (diagonal (fun i ↦ (d i : ℂ)) * (Wmᴴ * Wm) * Wmᵀ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Wm.map star * (diagonal (fun i ↦ (d i : ℂ)) * Wmᵀ)).trace := by
            rw [hWl, Matrix.mul_one]
        _ = ((diagonal (fun i ↦ (d i : ℂ)) * Wmᵀ) * Wm.map star).trace :=
            trace_mul_comm _ _
        _ = (diagonal (fun i ↦ (d i : ℂ)) * (Wmᵀ * Wm.map star)).trace := by
            rw [Matrix.mul_assoc]
        _ = (diagonal (fun i ↦ (d i : ℂ))).trace := by
            rw [hWtWs, Matrix.mul_one]
        _ = ∑ i : Fin M, (d i : ℂ) := trace_diagonal _
    have htr_fg : (Tᴴ * Θw).trace = 2 * (star f ⬝ᵥ (Θw *ᵥ g)) :=
      trace_conjTranspose_symmOuterProduct_mul f g hΘw_mem.1
    have hre := congrArg RCLike.re (htr_d.symm.trans htr_fg)
    rw [map_sum, RCLike.re_eq_complex_re] at hre
    simp only [Complex.ofReal_re] at hre
    have hcs := re_dotProduct_mulVec_le_of_mem_unitaryGroup f g
      ⟨Θw, (mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup Θw).mp hΘw_mem |>.2⟩
    have hre2 : (2 * (star f ⬝ᵥ (Θw *ᵥ g))).re = 2 * RCLike.re (star f ⬝ᵥ (Θw *ᵥ g)) := by
      change (((2 : ℝ) : ℂ) * (star f ⬝ᵥ (Θw *ᵥ g))).re = _
      rw [Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]
    rw [hre2] at hre
    linarith
  have hge : 2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ ≤ ∑ i : Fin M, d i := by
    obtain ⟨Θ₀, hΘ₀_mem, hΘ₀_dot⟩ :=
      exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq f g
    let V : Matrix (Fin M) (Fin M) ℂ := Wmᴴ * Θ₀ * Wm.map star
    have hV_mem : V ∈ unitaryGroup (Fin M) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      have h1 : (Wm.map star)ᴴ = Wmᵀ := by ext i j; simp [conjTranspose_apply]
      calc Vᴴ * V
          = ((Wm.map star)ᴴ * Θ₀ᴴ * (Wmᴴ)ᴴ) * (Wmᴴ * Θ₀ * Wm.map star) := by
            simp only [V, conjTranspose_mul, Matrix.mul_assoc]
        _ = Wmᵀ * Θ₀ᴴ * (Wm * Wmᴴ) * Θ₀ * Wm.map star := by
            rw [h1, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = Wmᵀ * (Θ₀ᴴ * Θ₀) * Wm.map star := by
            have hWr : Wm * Wmᴴ = 1 := by
              simpa only [Wm, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.property
            rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hΘ₀_mem.2, Matrix.mul_one, hWtWs]
    have htr1 : (Tᴴ * Θ₀).trace =
        ((2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by
      rw [trace_conjTranspose_symmOuterProduct_mul f g hΘ₀_mem.1, hΘ₀_dot]
      push_cast; ring
    have htr2 : (Tᴴ * Θ₀).trace = ∑ i : Fin M, (d i : ℂ) * V i i := by
      calc (Tᴴ * Θ₀).trace
          = (Wm.map star * (diagonal (fun i ↦ (d i : ℂ)) * Wmᴴ * Θ₀)).trace := by
            rw [hTh]; simp only [Matrix.mul_assoc]
        _ = ((diagonal (fun i ↦ (d i : ℂ)) * Wmᴴ * Θ₀) * Wm.map star).trace :=
            trace_mul_comm _ _
        _ = (diagonal (fun i ↦ (d i : ℂ)) * V).trace := by
            simp only [V, Matrix.mul_assoc]
        _ = ∑ i : Fin M, (d i : ℂ) * V i i := by
            simp [trace, diag_apply, Matrix.mul_apply, diagonal_apply]
    have hre := congrArg RCLike.re (htr1.symm.trans htr2)
    rw [map_sum, RCLike.re_eq_complex_re] at hre
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hre_mul : ((d i : ℂ) * V i i).re = d i * RCLike.re (V i i) := by
      rw [Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]
    rw [hre_mul]
    exact (mul_le_mul_of_nonneg_left
      (PaperLib.Matrix.re_diag_le_one_of_mem_unitaryGroup hV_mem i)
      (hd_nn i)).trans_eq (mul_one _)
  exact le_antisymm hle hge

end AlignmentAttainment

section RankTwoSVDAndSignalProjection

private lemma sum_fin_add_sub {M r : ℕ} (hr : r ≤ M) (d : Fin M → ℝ)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0) :
    ∑ i : Fin M, d i = ∑ i : Fin r, d (Fin.castLE hr i) := by
  let e : Fin r ⊕ Fin (M - r) ≃ Fin M :=
    { toFun := Sum.elim (Fin.castLE hr) (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩)
      invFun := fun a ↦ if ha : a.val < r then Sum.inl ⟨a.val, ha⟩ else Sum.inr ⟨a.val -
          r, by omega⟩
      left_inv := by
        rintro (k | k)
        · simp
        · have hnot : ¬ (r + k.val < r) := by omega
          simp [hnot]
      right_inv := by
        intro a
        by_cases ha : a.val < r
        · simp [ha]
        · have hplus : r + (a.val - r) = a.val := by omega
          simp [ha, hplus] }
  have h1 : (∑ x : Fin r ⊕ Fin (M - r), d (e x)) = ∑ i : Fin M, d i :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hright : (∑ k : Fin (M - r), d ⟨r + k.val, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hzero ⟨r + k.val, by omega⟩ (by simp)
  rw [← h1, Fintype.sum_sum_type]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  rw [hright, add_zero]

private lemma subColsLeft_mul_conjTranspose_eq_symm_of_takagi {M r : ℕ} (hr : r ≤ M)
    (T : Matrix (Fin M) (Fin M) ℂ)
    {U V W : unitaryGroup (Fin M) ℂ} {σ d : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hd : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hTak : T = (W : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (W : Matrix (Fin M) (Fin M) ℂ)ᵀ)
    (hpos : ∀ i : Fin M, i.val < r → 0 < d i)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0) :
    (subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
      (subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ)ᵀ =
      subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
        (subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ := by
  obtain ⟨_, hU₁V₁h, _, _⟩ :=
    subColsLeft_mul_conjTranspose_eq_of_svd_takagi hr T hσ hσ_anti hSVD hd hd_anti hTak hpos hzero
  rw [hU₁V₁h, transpose_mul, transpose_transpose]

/-- **Contractive signal-subspace partial isometry**: under the hypotheses of
`subColsLeft_mul_conjTranspose_eq_of_svd_takagi`, the rank-`r` partial isometry
`P = U₁ * V₁ᴴ` is complex symmetric (`Pᵀ = P`), contractive (`(1 - Pᴴ * P).PosSemidef`),
and preserves the full singular-value trace pairing
`(Tᴴ * P).trace = ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ)`. -/
theorem svd_signal_projection_isSymm_and_contractive {M r : ℕ} (hr : r ≤ M)
    (T : Matrix (Fin M) (Fin M) ℂ)
    {U V W : unitaryGroup (Fin M) ℂ} {σ d : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hd : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hTak : T = (W : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (W : Matrix (Fin M) (Fin M) ℂ)ᵀ)
    (hpos : ∀ i : Fin M, i.val < r → 0 < d i)
    (hzero : ∀ i : Fin M, r ≤ i.val → d i = 0) :
    let U₁ := subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
    let V₁ := subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
    let P : Matrix (Fin M) (Fin M) ℂ := U₁ * V₁ᴴ
    Pᵀ = P ∧
      ((1 : Matrix (Fin M) (Fin M) ℂ) - Pᴴ * P).PosSemidef ∧
      (Tᴴ * P).trace = ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ) := by
  intro U₁ V₁ P
  have hsymm : Pᵀ = P :=
    subColsLeft_mul_conjTranspose_eq_symm_of_takagi hr T hσ hσ_anti hSVD hd hd_anti hTak hpos hzero
  have hU₁U₁ : U₁ᴴ * U₁ = 1 := subColsLeft_conjTranspose_mul_self hr U
  have hcomp : V₁ * V₁ᴴ +
      subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ) *
        (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ = 1 :=
    subColsLeft_mul_conjTranspose_add_subColsRight hr V
  have hgram : Pᴴ * P = V₁ * V₁ᴴ := by
    calc Pᴴ * P
        = (V₁ * U₁ᴴ) * (U₁ * V₁ᴴ) := by
          simp only [P, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = V₁ * (U₁ᴴ * U₁) * V₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = V₁ * V₁ᴴ := by rw [hU₁U₁, Matrix.mul_one]
  have hdiff : (1 : Matrix (Fin M) (Fin M) ℂ) - Pᴴ * P =
      subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ) *
        (subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ := by
    rw [hgram, ← hcomp, add_sub_cancel_left]
  have hpsd : ((1 : Matrix (Fin M) (Fin M) ℂ) - Pᴴ * P).PosSemidef := by
    rw [hdiff]
    exact posSemidef_self_mul_conjTranspose _
  have htr_ext := trace_conjTranspose_mul_svd_takagi_extension hr T hσ hσ_anti hSVD hd hd_anti
    hTak hpos hzero (1 : unitaryGroup (Fin (M - r)) ℂ)
  obtain ⟨hσd, _, hU₁V₂s, _⟩ :=
    subColsLeft_mul_conjTranspose_eq_of_svd_takagi hr T hσ hσ_anti hSVD hd hd_anti hTak hpos hzero
  let V₂ := subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)
  let Q : Matrix (Fin (M - r)) (Fin (M - r)) ℂ := (1 : unitaryGroup (Fin (M - r)) ℂ)
  have htr : (Tᴴ * P).trace = ∑ i : Fin r, (d (Fin.castLE hr i) : ℂ) := by
    have hsplit : Tᴴ * (P + V₂.map star * Q.map star * Qᴴ * V₂ᴴ) =
        Tᴴ * P + Tᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ) := Matrix.mul_add _ _ _
    have hzero_term : (Tᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ)).trace = 0 := by
      have h2 : T = U₁ * diagonal (fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ)) * V₁ᴴ := by
        ext i j
        simp only [hSVD, hσd, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, conjTranspose_apply, U₁, V₁,
          subColsLeft_apply]
        let e : Fin r ⊕ Fin (M - r) ≃ Fin M :=
          { toFun := Sum.elim (Fin.castLE hr) (fun k : Fin (M - r) ↦ ⟨r + k.val, by omega⟩)
            invFun := fun a ↦
              if ha : a.val < r then Sum.inl ⟨a.val, ha⟩ else Sum.inr ⟨a.val - r, by omega⟩
            left_inv := by
              rintro (k | k)
              · simp
              · have hnot : ¬ (r + k.val < r) := by omega
                simp [hnot]
            right_inv := by
              intro a
              by_cases ha : a.val < r
              · simp [ha]
              · have hplus : r + (a.val - r) = a.val := by omega
                simp [ha, hplus] }
        have hsum_eq : (∑ x : Fin r ⊕ Fin (M - r),
            (U : Matrix _ _ ℂ) i (e x) * (d (e x) : ℂ) * star ((V : Matrix _ _ ℂ) j (e x))) =
            ∑ a : Fin M, (U : Matrix _ _ ℂ) i a * (d a : ℂ) * star ((V : Matrix _ _ ℂ) j a) :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        rw [← hsum_eq, Fintype.sum_sum_type]
        simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
        have hright : (∑ k : Fin (M - r),
            (U : Matrix (Fin M) (Fin M) ℂ) i ⟨r + k.val, by omega⟩ *
              (d ⟨r + k.val, by omega⟩ : ℂ) *
              star ((V : Matrix (Fin M) (Fin M) ℂ) j ⟨r + k.val, by omega⟩)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            let idx : Fin M := ⟨r + k.val, by omega⟩
            have hle : r ≤ idx.val := by simp [idx]
            change (U : Matrix (Fin M) (Fin M) ℂ) i idx * (d idx : ℂ) *
              star ((V : Matrix (Fin M) (Fin M) ℂ) j idx) = 0
            rw [hzero idx hle, Complex.ofReal_zero, mul_zero, zero_mul]
        rw [hright, add_zero]
      have hTh : Tᴴ = V₁ * diagonal (fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ)) * U₁ᴴ := by
        have hdiagh : (diagonal fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ))ᴴ =
            diagonal fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ) := by
          rw [diagonal_conjTranspose]; congr 1; ext i; simp
        rw [h2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hdiagh,
          Matrix.mul_assoc]
      have hmul0 : Tᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ) = 0 := by
        calc Tᴴ * (V₂.map star * Q.map star * Qᴴ * V₂ᴴ)
            = V₁ * diagonal (fun i : Fin r ↦ (d (Fin.castLE hr i) : ℂ)) *
                (U₁ᴴ * V₂.map star) * Q.map star * Qᴴ * V₂ᴴ := by
              rw [hTh]; simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [hU₁V₂s, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      rw [hmul0, trace_zero]
    rw [hsplit, trace_add, hzero_term, add_zero] at htr_ext
    exact htr_ext
  exact ⟨hsymm, hpsd, htr⟩

/-- Every complex square matrix `T : Matrix (Fin M) (Fin M) ℂ` admits an ordered singular value
decomposition `T = U * diagonal σ * Vᴴ` with `U, V : unitaryGroup (Fin M) ℂ`, `0 ≤ σ i`, and
`Antitone σ`. -/
theorem exists_ordered_svd {M : ℕ} (T : Matrix (Fin M) (Fin M) ℂ) :
    ∃ (U V : unitaryGroup (Fin M) ℂ) (σ : Fin M → ℝ),
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      T = (U : Matrix (Fin M) (Fin M) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  obtain ⟨U, V₀, hSVD₀⟩ := exists_unitary_mul_diagonal_mul_unitary T
  refine ⟨U, star V₀, fun i ↦ (toEuclideanLin T).singularValues i,
    fun i ↦ (toEuclideanLin T).singularValues_nonneg i,
    fun a b hab ↦ (toEuclideanLin T).singularValues_antitone hab, ?_⟩
  have hV : ((star V₀ : unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ)ᴴ = V₀ := by
    change ((V₀ : Matrix (Fin M) (Fin M) ℂ)ᴴ)ᴴ = V₀
    rw [conjTranspose_conjTranspose]
  rw [hV]
  exact hSVD₀

/-- **Rank-two SVD alignment for symmetrized outer products**: when `hr : 2 ≤ M` and
`(symmOuterProduct f g).rank = 2`, for every ordered SVD `T = U * diagonal σ * Vᴴ` (`σ ≥ 0`
antitone) and every `(M - 2) × (M - 2)` unitary matrix `Q`, the matrix
`Θ = U₁ * V₁ᴴ + V₂.map star * Q.map star * Qᴴ * V₂ᴴ` belongs to
`complexSymmetricUnitarySet (Fin M)` and attains
`star f ⬝ᵥ (Θ *ᵥ g) = ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ)`. -/
theorem svd_nullspace_extension_dotProduct_mulVec_eq {M : ℕ} (hr : 2 ≤ M)
    (f g : Fin M → ℂ) {U V : unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hSVD : symmOuterProduct f g = (U : Matrix (Fin M) (Fin M) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hrank : (symmOuterProduct f g).rank = 2)
    (Q : unitaryGroup (Fin (M - 2)) ℂ) :
    let U₁ := subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ)
    let V₁ := subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ)
    let V₂ := subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)
    let Θ := U₁ * V₁ᴴ +
      V₂.map star * (Q : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ).map star *
        (Q : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ)ᴴ * V₂ᴴ
    Θ ∈ complexSymmetricUnitarySet (Fin M) ∧
      star f ⬝ᵥ (Θ *ᵥ g) = ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by
  intro U₁ V₁ V₂ Θ
  let T := symmOuterProduct f g
  obtain ⟨W, d, hd_nn, hd_anti, hTak⟩ :=
    exists_takagi_factorization T (symmOuterProduct_transpose f g)
  have hsv : ∀ i : Fin M, (toEuclideanLin T).singularValues i = d i :=
    singularValues_toEuclideanLin_of_takagi T W d hd_nn hd_anti hTak
  obtain ⟨_, hpos, hzero⟩ :=
    singularValues_pos_and_zero_of_rank_eq T hd_nn hsv hrank
  have hmem : Θ ∈ complexSymmetricUnitarySet (Fin M) :=
    svd_takagi_nullspace_extension_mem_complexSymmetricUnitarySet hr T hσ hσ_anti hSVD
      hd_nn hd_anti hTak hpos hzero Q
  have htr_ext : (Tᴴ * Θ).trace = ∑ i : Fin 2, (d (Fin.castLE hr i) : ℂ) :=
    trace_conjTranspose_mul_svd_takagi_extension hr T hσ hσ_anti hSVD hd_nn hd_anti hTak
      hpos hzero Q
  have hsum_d : (∑ i : Fin 2, (d (Fin.castLE hr i) : ℂ)) =
      ((2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by
    have hsplit : ∑ i : Fin M, d i = ∑ i : Fin 2, d (Fin.castLE hr i) :=
      sum_fin_add_sub hr d hzero
    have hsv_sum : ∑ i : Fin M, d i = 2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ := by
      rw [← Finset.sum_congr rfl fun i _ ↦ hsv i]
      exact sum_singularValues_symmOuterProduct f g
    rw [← Complex.ofReal_sum, ← hsplit, hsv_sum]
  have htr_fg : (Tᴴ * Θ).trace = 2 * (star f ⬝ᵥ (Θ *ᵥ g)) :=
    trace_conjTranspose_symmOuterProduct_mul f g hmem.1
  have h2eq : (2 : ℂ) * (star f ⬝ᵥ (Θ *ᵥ g)) =
      (2 : ℂ) * ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by
    calc (2 : ℂ) * (star f ⬝ᵥ (Θ *ᵥ g))
        = (Tᴴ * Θ).trace := htr_fg.symm
      _ = ∑ i : Fin 2, (d (Fin.castLE hr i) : ℂ) := htr_ext
      _ = ((2 * ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := hsum_d
      _ = (2 : ℂ) * ((‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ : ℝ) : ℂ) := by push_cast; ring
  exact ⟨hmem, mul_left_cancel₀ (by norm_num) h2eq⟩

end RankTwoSVDAndSignalProjection

section FinThreeWitness

/-- Nontrivial `Fin 3` witness verifying closed-form complex symmetric unitary alignment,
singular-value sum `∑ σᵢ(T) = 2 ‖f‖₂ ‖g‖₂`, and rank-two SVD nullspace extension attainment. -/
theorem symmOuterProduct_fin_three_witness :
    let f : Fin 3 → ℂ := ![1, Complex.I, 0]
    let g : Fin 3 → ℂ := ![0, 1, 2]
    let T := symmOuterProduct f g
    let hr : 2 ≤ 3 := by decide
    Tᵀ = T ∧
      (∑ i : Fin 3, (toEuclideanLin T).singularValues i = 2 * Real.sqrt 2 * Real.sqrt 5) ∧
      (∃ Θ₀ ∈ complexSymmetricUnitarySet (Fin 3),
        star f ⬝ᵥ (Θ₀ *ᵥ g) = ((Real.sqrt 2 * Real.sqrt 5 : ℝ) : ℂ)) ∧
      T.rank = 2 ∧
      ∃ (U V : unitaryGroup (Fin 3) ℂ) (σ : Fin 3 → ℝ),
        (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        T = (U : Matrix (Fin 3) (Fin 3) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
          (V : Matrix (Fin 3) (Fin 3) ℂ)ᴴ ∧
        let U₁ := subColsLeft hr (U : Matrix (Fin 3) (Fin 3) ℂ)
        let V₁ := subColsLeft hr (V : Matrix (Fin 3) (Fin 3) ℂ)
        let V₂ := subColsRight hr (V : Matrix (Fin 3) (Fin 3) ℂ)
        let Θ := U₁ * V₁ᴴ + V₂.map star * V₂ᴴ
        Θ ∈ complexSymmetricUnitarySet (Fin 3) ∧
          star f ⬝ᵥ (Θ *ᵥ g) = ((Real.sqrt 2 * Real.sqrt 5 : ℝ) : ℂ) := by
  intro f g T hr
  have hnf : ‖WithLp.toLp 2 f‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [f]
    norm_num
  have hng : ‖WithLp.toLp 2 g‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [g]
    norm_num
  have hsum : ∑ i : Fin 3, (toEuclideanLin T).singularValues i =
      2 * Real.sqrt 2 * Real.sqrt 5 := by
    rw [sum_singularValues_symmOuterProduct, hnf, hng]
  obtain ⟨Θ₀, hΘ₀_mem, hΘ₀_dot⟩ :=
    exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq f g
  have hΘ₀_dot' : star f ⬝ᵥ (Θ₀ *ᵥ g) = ((Real.sqrt 2 * Real.sqrt 5 : ℝ) : ℂ) := by
    rw [hΘ₀_dot, hnf, hng]
  have hrange_le : LinearMap.range (toEuclideanLin T) ≤
      Submodule.span ℂ {WithLp.toLp 2 f, WithLp.toLp 2 (star g)} := by
    rintro _ ⟨x, rfl⟩
    have hvec : (toEuclideanLin T) x =
        (star g ⬝ᵥ x.ofLp) • WithLp.toLp 2 f + (f ⬝ᵥ x.ofLp) • WithLp.toLp 2 (star g) := by
      ext i
      change (∑ j : Fin 3, (f i * star (g j) + f j * star (g i)) * x j) =
        (star g ⬝ᵥ x.ofLp) * f i + (f ⬝ᵥ x.ofLp) * star (g i)
      simp only [dotProduct, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
        ((try simp only [Pi.star_apply]); ring)
    rw [hvec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hrank_le : T.rank ≤ 2 := by
    rw [rank_eq_finrank_range_toEuclideanLin]
    have hcard : ({WithLp.toLp 2 f, WithLp.toLp 2 (star g)} :
        Set (EuclideanSpace ℂ (Fin 3))).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
    exact (Submodule.finrank_mono hrange_le).trans ((finrank_span_le_card _).trans hcard)
  have hrank_ge : 2 ≤ T.rank := by
    rw [rank_eq_finrank_range_toEuclideanLin]
    have hli : LinearIndependent ℂ ![(toEuclideanLin T) (WithLp.toLp 2 ![0, 0, 1]),
        (toEuclideanLin T) (WithLp.toLp 2 ![1, 0, 0])] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hc
      have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) hc
      simp only [toEuclideanLin, toLpLin_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Fin.sum_univ_three, T, symmOuterProduct_apply, f, g] at h0 h2
      norm_num at h0 h2
      fin_cases i
      · exact h0
      · exact h2
    have hsub : Submodule.span ℂ (Set.range ![(toEuclideanLin T) (WithLp.toLp 2 ![0, 0, 1]),
        (toEuclideanLin T) (WithLp.toLp 2 ![1, 0, 0])]) ≤ LinearMap.range (toEuclideanLin T) :=
      Submodule.span_le.mpr fun y hy ↦ by
        rcases hy with ⟨j, rfl⟩
        fin_cases j <;> exact ⟨_, rfl⟩
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ
        (Set.range ![(toEuclideanLin T) (WithLp.toLp 2 ![0, 0, 1]),
          (toEuclideanLin T) (WithLp.toLp 2 ![1, 0, 0])])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact hfin_span ▸ Submodule.finrank_mono hsub
  have hrank : T.rank = 2 := le_antisymm hrank_le hrank_ge
  obtain ⟨U, V, σ, hσ, hσ_anti, hSVD⟩ := exists_ordered_svd T
  dsimp only [T] at hSVD
  obtain ⟨hmem_ext, hdot_ext⟩ :=
    svd_nullspace_extension_dotProduct_mulVec_eq hr f g hσ hσ_anti hSVD hrank 1
  have h1 : (1 : Matrix (Fin (3 - 2)) (Fin (3 - 2)) ℂ).map star = 1 :=
    Matrix.map_one star (star_zero ℂ) (star_one ℂ)
  simp only [OneMemClass.coe_one, h1, conjTranspose_one, Matrix.mul_one] at hmem_ext hdot_ext
  rw [hnf, hng] at hdot_ext
  exact ⟨symmOuterProduct_transpose f g, hsum, ⟨Θ₀, hΘ₀_mem, hΘ₀_dot'⟩, hrank, U, V, σ,
    hσ, hσ_anti, hSVD, hmem_ext, hdot_ext⟩

end FinThreeWitness

end Matrix
