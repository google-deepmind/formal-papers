module

public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.JordanBanach.LieTrotter
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Araki–Lieb–Thirring Log-Majorization, Matrix Lie–Trotter Formulas, and Golden–Thompson

For finite-dimensional matrices over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module
establishes:
1. **Araki–Lieb–Thirring and Cohen spectral log-majorization**:
   `(P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p) ≺_log P ^ (1 / 2) * Q * P ^ (1 / 2)` for
   positive definite `P, Q` and `p ∈ (0, 1]`, the dual `r ≥ 1` Araki–Lieb–Thirring log-majorization
   and trace inequality
   `RCLike.re ((A ^ (1 / 2) * B * A ^ (1 / 2)) ^ r).trace ≤ RCLike.re (A ^ r * B ^ r).trace`
   for positive semidefinite `A, B`, and Cohen monotonicity of
   `t ↦ RCLike.re ((exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A)) ^ (1 / t)).trace`.
2. **Matrix curve, Lie–Trotter, and Strang Lie–Trotter formulas**: for any matrix curve
   `f : ℝ → Matrix n n 𝕜` with `f 0 = 1` and `HasDerivAt f C 0`,
   `f (1 / m) ^ m → NormedSpace.exp C`, yielding both the classical Lie–Trotter product formula
   `(exp ((1 / m) • A) * exp ((1 / m) • B)) ^ m → exp (A + B)` and the symmetric Strang
   Lie–Trotter formula
   `(exp ((1 / (2 * m)) • A) * exp ((1 / m) • B) * exp ((1 / (2 * m)) • A)) ^ m → exp (A + B)`.
3. **Golden–Thompson inequality and strict equality characterization**: for Hermitian `A, B`,
   `RCLike.re (NormedSpace.exp (A + B)).trace ≤`
   `RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace`, with equality if and only if
   `A * B = B * A`.
4. **Concrete `Fin 2` witness**: active non-commuting witness for the strict Golden–Thompson
   inequality.

## Main declarations

- `Matrix.PosDef.rpow_half_mul_rpow_isLogMajorizedBy`,
  `Matrix.PosDef.re_trace_rpow_half_mul_rpow_le`,
  `Matrix.PosDef.mul_rpow_isLogMajorizedBy`,
  `Matrix.PosDef.re_trace_mul_rpow_le`,
  `Matrix.PosSemidef.re_trace_mul_rpow_le`,
  `Matrix.IsHermitian.re_trace_lieTrotter_mono`.
- `Matrix.tendsto_pow_div_exp_of_hasDerivAt_zero`,
  `Matrix.tendsto_lieTrotter_exp_add`,
  `Matrix.tendsto_strang_lieTrotter_exp_add`.
- `Matrix.IsHermitian.re_trace_exp_add_le`,
  `Matrix.IsHermitian.re_trace_exp_add_eq_iff`,
  `Matrix.IsHermitian.re_trace_exp_add_lt_of_not_commute`.
- `Matrix.exists_goldenThompson_strict_fin_two`.

## References

* Atirat Meunson, Tanapat Deesuwan, *Cumulant-based quantum relative Rényi functional*,
  arXiv:2606.31205 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset NormedSpace Topology
open PaperLib (NormSymAlg)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Araki–Lieb–Thirring Log-Majorization and Trace Inequalities -/

section ArakiLiebThirring

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma conjugate_le_conjugate_alt {A B : Matrix n n 𝕜} (C : Matrix n n 𝕜) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

omit [DecidableEq n] in
private lemma posDef_herm_conj_alt {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : C.PosDef) :
    (C * A * C).PosDef := by
  classical
  have hCstar : IsUnit Cᴴ := by rw [← star_eq_conjTranspose]; exact hC.isUnit.star
  have heq : C * A * C = (Cᴴ)ᴴ * A * Cᴴ := by rw [conjTranspose_conjTranspose, hC.isHermitian.eq]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)

private lemma rpow_conj_cancel_alt {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) (M : Matrix n n 𝕜) :
    A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s = M := by
  have h1 : A ^ s * A ^ (-s) = 1 := by
    rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have h2 : A ^ (-s) * A ^ s = 1 := by
    rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  calc _ = (A ^ s * A ^ (-s)) * M * (A ^ (-s) * A ^ s) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

private lemma det_eq_ofReal_re_alt {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.det = ((RCLike.re A.det : ℝ) : 𝕜) := by
  have hconj : star A.det = A.det := by rw [← det_conjTranspose, hA.eq]
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm

private lemma alt_opNorm_le_one_of_le_one {P Q : Matrix n n 𝕜} (hP : P.PosDef) (hQ : Q.PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hle : P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2) ≤ 1) :
    (P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p) ≤ 1 := by
  have hQp := hQ.rpow_posDef p
  have hPp2 := hP.rpow_posDef (p / 2)
  have hPQ : Q ≤ P⁻¹ := by
    have hc := conjugate_le_conjugate_alt (P ^ (-(1 : ℝ) / 2)) hle
    rw [(hP.rpow_posDef (-(1 : ℝ) / 2)).isHermitian.eq, Matrix.mul_one] at hc
    have hlhs : P ^ (-(1 : ℝ) / 2) * (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)) *
        P ^ (-(1 : ℝ) / 2) = Q := by
      simpa only [neg_neg, neg_div] using rpow_conj_cancel_alt hP (-(1 : ℝ) / 2) Q
    have hrhs : P ^ (-(1 : ℝ) / 2) * P ^ (-(1 : ℝ) / 2) = P⁻¹ := by
      rw [← CFC.rpow_add hP.isUnit, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring]
      symm
      calc P⁻¹ = Ring.inverse (P ^ (1 : ℝ)) := by
            rw [Matrix.nonsing_inv_eq_ringInverse, CFC.rpow_one P hP.posSemidef.nonneg]
        _ = P ^ (-1 : ℝ) := CFC.inverse_rpow P 1 hP.isStrictlyPositive
    rwa [hlhs, hrhs] at hc
  have hQpPp : Q ^ p ≤ P ^ (-p) := by
    have hlh := hQ.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one ⟨hp0.le, hp1⟩ hPQ
    rwa [← hP.rpow_neg p] at hlh
  have hmid_le : P ^ (p / 2) * Q ^ p * P ^ (p / 2) ≤ 1 := by
    have hc := conjugate_le_conjugate_alt (P ^ (p / 2)) hQpPp
    have hrhs : P ^ (p / 2) * P ^ (-p) * P ^ (p / 2) = 1 := by
      rw [← CFC.rpow_add hP.isUnit, ← CFC.rpow_add hP.isUnit,
        show p / 2 + -p + p / 2 = 0 by ring, CFC.rpow_zero P hP.posSemidef.nonneg]
    rwa [hPp2.isHermitian.eq, hrhs] at hc
  exact (posDef_herm_conj_alt hQp hPp2).posSemidef.rpow_le_one_of_le_one hmid_le
    (div_nonneg zero_le_one hp0.le)

private lemma l2_opNorm_le_of_inv_smul_le_one_alt {M : Matrix n n 𝕜} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) (hle : c⁻¹ • M ≤ 1) : ‖M‖ ≤ c := by
  have hnorm_smul : ‖c⁻¹ • M‖ = c⁻¹ * ‖M‖ := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hc.le)]
  rw [← (hM.smul (inv_pos.mpr hc)).posSemidef.l2_opNorm_le_one_iff, hnorm_smul] at hle
  exact (inv_mul_le_one₀ hc).mp hle

private lemma inv_l2_opNorm_smul_le_one_alt [Nonempty n] {M : Matrix n n 𝕜} (hM : M.PosDef) :
    ‖M‖⁻¹ • M ≤ 1 := by
  have hpos : 0 < ‖M‖ := by
    rw [hM.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    have h := hM.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩)
    rwa [hM.isHermitian.eigenvalues_apply_equivOfCardEq] at h
  have hnorm_smul : ‖‖M‖⁻¹ • M‖ = ‖M‖⁻¹ * ‖M‖ := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [← (hM.smul (inv_pos.mpr hpos)).posSemidef.l2_opNorm_le_one_iff, hnorm_smul,
    inv_mul_cancel₀ hpos.ne']

private def altCompoundMatrix {R : Type*} [CommRing R] {m : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) R :=
  Matrix.of fun I J ↦ (A.submatrix I J).det

@[simp]
private lemma altCompoundMatrix_apply {R : Type*} [CommRing R] {m : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (I J : Fin k ↪o Fin m) :
    altCompoundMatrix k A I J = (A.submatrix I J).det := by rfl

@[simp]
private lemma altCompoundMatrix_diagonal {R : Type*} [CommRing R] {m : ℕ} (k : ℕ)
    [DecidableEq (Fin k ↪o Fin m)] (d : Fin m → R) :
    altCompoundMatrix k (diagonal d) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, d (I i)) := by
  ext I J; rw [altCompoundMatrix_apply]
  by_cases hIJ : I = J
  · subst hIJ; rw [diagonal_apply_eq, submatrix_diagonal _ _ I.injective, det_diagonal]; rfl
  · rw [diagonal_apply_ne _ hIJ]
    have hne : ∃ i : Fin k, I i ∉ Set.range J := by
      by_contra h; push Not at h
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases h i with ⟨j, hj⟩; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact hIJ (OrderEmbedding.eq_of_range_eq (by ext x; simpa using congrArg (x ∈ ·) heq))
    rcases hne with ⟨i, hi⟩
    exact det_eq_zero_of_row_eq_zero i fun j ↦ diagonal_apply_ne d fun heq ↦ hi ⟨j, heq.symm⟩

@[simp]
private lemma altCompoundMatrix_one {R : Type*} [CommRing R] {m : ℕ} (k : ℕ)
    [DecidableEq (Fin k ↪o Fin m)] :
    altCompoundMatrix k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [← diagonal_one, altCompoundMatrix_diagonal]
  ext I J; by_cases h : I = J
  · subst h; simp
  · simp [h]

@[simp]
private lemma altCompoundMatrix_conjTranspose {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (altCompoundMatrix k A)ᴴ = altCompoundMatrix k Aᴴ := by
  ext I J
  rw [conjTranspose_apply, altCompoundMatrix_apply, altCompoundMatrix_apply,
    ← conjTranspose_submatrix, det_conjTranspose]

private lemma altCompoundMatrix_mul {R : Type*} [CommRing R] {m : ℕ} (k : ℕ)
    (A B : Matrix (Fin m) (Fin m) R) :
    altCompoundMatrix k (A * B) = altCompoundMatrix k A * altCompoundMatrix k B := by
  classical
  ext I J
  rw [altCompoundMatrix_apply, Matrix.mul_apply,
    submatrix_mul A B I id J Function.bijective_id, det_mul_eq_sum_prod_mul_det_submatrix]
  have hzero : ∀ f : Fin k → Fin m, ¬ Function.Injective f →
      (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det = 0 := by
    intro f hf; obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin m ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra h; exact hne (hzero f h))]
  have hbij : ∑ p : (Fin k ↪o Fin m) × Equiv.Perm (Fin k),
        (∏ i, (A.submatrix I id) i ((p.1 : Fin k → Fin m) (p.2 i))) *
          ((B.submatrix id J).submatrix ((p.1 : Fin k → Fin m) ∘ p.2) id).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 : Fin k → Fin m) ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨K₁, σ₁⟩ _ ⟨K₂, σ₂⟩ _ hfun
      have hrange : Set.range (K₁ : Fin k → Fin m) = Set.range (K₂ : Fin k → Fin m) := by
        have hr : ∀ (K : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)),
            Set.range ((K : Fin k → Fin m) ∘ σ) = Set.range (K : Fin k → Fin m) := fun K σ ↦ by
          rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
        rw [← hr K₁ σ₁, ← hr K₂ σ₂, hfun]
      have hK : K₁ = K₂ := OrderEmbedding.eq_of_range_eq hrange
      subst hK
      exact Prod.ext rfl (Equiv.ext fun i ↦ K₁.injective (congrFun hfun i))
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin m) := Finset.univ.image f
      have hs : s.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let e : Fin k ≃o s := s.orderIsoOfFin hs
      let g : Fin k → Fin k := fun i ↦ e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have h1 := congrArg (fun x ↦ (e x : Fin m)) hij
        simp only [g, OrderIso.apply_symm_apply] at h1; exact hfinj h1
      refine ⟨(s.orderEmbOfFin hs, Equiv.ofBijective g ⟨hg_inj,
        Finite.injective_iff_surjective.mp hg_inj⟩), Finset.mem_univ _, ?_⟩
      ext i
      have hi : s.orderEmbOfFin hs (g i) = f i := by
        rw [← Finset.coe_orderIsoOfFin_apply s hs (g i)]
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      exact congrArg Fin.val hi
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [altCompoundMatrix_apply, altCompoundMatrix_apply, ← det_transpose (A.submatrix I K),
    det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsubB : (B.submatrix id J).submatrix (K ∘ σ) id = (B.submatrix K J).submatrix σ id := by
    ext i j; rfl
  rw [hsubB, det_permute]; simp only [submatrix_apply, transpose_apply, id_eq]; ring

private lemma exists_unitary_diag_eigenvalues₀_alt {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕜, U ∈ unitaryGroup (Fin m) 𝕜 ∧
      A = U * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Uᴴ := by
  let e : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let P : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hP_unit : P ∈ unitaryGroup (Fin m) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U₀ : Matrix (Fin m) (Fin m) 𝕜 := hA.eigenvectorUnitary
  refine ⟨U₀ * P, mul_mem hA.eigenvectorUnitary.property hP_unit, ?_⟩
  have hP_diag : P * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Pᴴ =
      diagonal (fun i : Fin m ↦ (hA.eigenvalues i : 𝕜)) := by
    ext i j; simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one]
          simpa [e] using (hA.eigenvalues_apply_equivOfCardEq
            (Fin.cast (Fintype.card_fin m).symm (e.symm i))).symm
        · simp [hij, show e.symm i ≠ e.symm j from fun h ↦ hij (e.symm.injective h)]
      · intro a _ ha; simp [show i ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspec : A = U₀ * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * U₀ᴴ := by
    have h0 := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  conv_lhs => rw [hspec]
  rw [← hP_diag, conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma altCompoundMatrix_mem_unitaryGroup {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {U : Matrix (Fin m) (Fin m) 𝕜} (hU : U ∈ unitaryGroup (Fin m) 𝕜) :
    altCompoundMatrix k U ∈ unitaryGroup (Fin k ↪o Fin m) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, altCompoundMatrix_conjTranspose,
    ← altCompoundMatrix_mul,
    show U * Uᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
    altCompoundMatrix_one]

private lemma altCompoundMatrix_spectral_diag {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A U : Matrix (Fin m) (Fin m) 𝕜} (d : Fin m → ℝ)
    (hspec : A = U * diagonal (fun i : Fin m ↦ (d i : 𝕜)) * Uᴴ) :
    altCompoundMatrix k A = altCompoundMatrix k U *
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) *
      (altCompoundMatrix k U)ᴴ := by
  conv_lhs => rw [hspec]
  rw [altCompoundMatrix_mul, altCompoundMatrix_mul, ← altCompoundMatrix_conjTranspose,
    altCompoundMatrix_diagonal]
  have hdiag : diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, (d (I i) : 𝕜)) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) := by
    congr 1; ext I; exact (RCLike.ofReal_prod Finset.univ (fun i ↦ d (I i))).symm
  rw [hdiag]

private lemma altPosDef_compoundMatrix_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.PosDef) (k : ℕ) : (altCompoundMatrix k A).PosDef := by
  classical
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_alt hA.isHermitian
  rw [altCompoundMatrix_spectral_diag k _ hspec]
  let CU : unitaryGroup (Fin k ↪o Fin m) 𝕜 :=
    ⟨altCompoundMatrix k U, altCompoundMatrix_mem_unitaryGroup k hU⟩
  have hCU : IsUnit (CU : Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) 𝕜) :=
    Unitary.isUnit_coe (U := CU)
  have hCUstar : IsUnit (CU : Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) 𝕜)ᴴ := by
    rw [← star_eq_conjTranspose]; exact hCU.star
  have hdiag_pd : (diagonal (fun I : Fin k ↪o Fin m ↦
      ((∏ i : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm (I i)) : ℝ) : 𝕜))).PosDef := by
    refine PosDef.diagonal fun I ↦ RCLike.pos_iff.mpr ⟨by
      rw [RCLike.ofReal_re]
      refine Finset.prod_pos fun i _ ↦ ?_
      have h := hA.eigenvalues_pos (Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin m))) (Fin.cast (Fintype.card_fin m).symm (I i)))
      rwa [hA.isHermitian.eigenvalues_apply_equivOfCardEq] at h, RCLike.ofReal_im _⟩
  simpa [CU, conjTranspose_conjTranspose] using
    hdiag_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCUstar)

private lemma altPosDef_compoundMatrix_rpow {m : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin m)]
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef) (t : ℝ) :
    altCompoundMatrix k (A ^ t) = (altCompoundMatrix k A) ^ t := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_alt hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hA.posSemidef.eigenvalues₀_nonneg _
  have hD : (diagonal (fun i ↦ (d i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd_nonneg i, by simp⟩
  have hCD : (diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun I ↦ RCLike.nonneg_iff.mpr
      ⟨by rw [RCLike.ofReal_re]; exact Finset.prod_nonneg fun i _ ↦ hd_nonneg _, RCLike.ofReal_im _⟩
  have hAr : A ^ t = U * diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [hD.rpow_unitary_conj hU, rpow_diagonal_ofReal hd_nonneg]
  rw [altCompoundMatrix_spectral_diag k (fun i ↦ d i ^ t) hAr,
    altCompoundMatrix_spectral_diag k d hspec,
    hCD.rpow_unitary_conj (altCompoundMatrix_mem_unitaryGroup k hU),
    rpow_diagonal_ofReal (fun I ↦ Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
  have hfn : (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) ^ t : ℝ) : 𝕜)) =
      fun I : Fin k ↪o Fin m ↦ (((∏ i : Fin k, d (I i)) ^ t : ℝ) : 𝕜) := by
    ext I; rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hd_nonneg _)]
  rw [hfn]

private lemma altPosSemidef_l2_opNorm_compoundMatrix {m : ℕ} {k : ℕ}
    [DecidableEq (Fin k ↪o Fin m)] {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef)
    (hk : k ≤ m) :
    ‖altCompoundMatrix k A‖ =
      ∏ j : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.castLE (by simpa [Fintype.card_fin] using hk) j) := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀_alt hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hA.eigenvalues₀_nonneg _
  let CU : unitaryGroup (Fin k ↪o Fin m) 𝕜 :=
    ⟨altCompoundMatrix k U, altCompoundMatrix_mem_unitaryGroup k hU⟩
  rw [altCompoundMatrix_spectral_diag k d hspec,
    show altCompoundMatrix k U = (CU : Matrix _ _ 𝕜) from rfl,
    ← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  change _ = ∏ j : Fin k, d (Fin.castLE hk j)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)).mpr fun I ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hd_nonneg (I i)) fun i _ ↦
      hA.isHermitian.eigenvalues₀_antitone ?_
    change (i : ℕ) ≤ (I i : ℕ)
    have hle : ∀ n : ℕ, ∀ (h : n < k), n ≤ (I ⟨n, h⟩ : ℕ) := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
          intro hn
          have hlt : (I ⟨n, Nat.lt_of_succ_lt hn⟩ : ℕ) < (I ⟨n + 1, hn⟩ : ℕ) :=
            I.lt_iff_lt.mpr (by simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn)) hlt)
    exact hle i.val i.isLt
  · have hle := norm_le_pi_norm (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))
      (Fin.castLEOrderEmb hk)
    rwa [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)] at hle

private lemma tauCeti_isLogMajorizedBy_of_l2_opNorm_altCompoundMatrix_le {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdet : A.det = B.det)
    (hnorm : ∀ k, k ≤ m → ∀ [DecidableEq (Fin k ↪o Fin m)],
      ‖altCompoundMatrix k A‖ ≤ ‖altCompoundMatrix k B‖) :
    TauCeti.IsLogMajorizedBy hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀ := by
  classical
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hA.isHermitian.eigenvalues₀_antitone,
    hB.isHermitian.eigenvalues₀_antitone, hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg,
    fun k ↦ ?_⟩
  have hprod_eq : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef) {k : ℕ} (hk : k ≤ m),
      (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
        ∏ i : Fin k, hM.isHermitian.eigenvalues₀
          (Fin.castLE (by simpa [Fintype.card_fin] using hk) i) := fun {M} hM {k} hk ↦ by
    have hk' : k ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hk
    have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk') hM.isHermitian.eigenvalues₀
    simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  by_cases hk : k ≤ m
  · rw [hprod_eq hA hk, hprod_eq hB hk, ← altPosSemidef_l2_opNorm_compoundMatrix hA hk,
      ← altPosSemidef_l2_opNorm_compoundMatrix hB hk]; exact hnorm k hk
  · have hfilter : ∀ {M : Matrix (Fin m) (Fin m) 𝕜} (hM : M.PosSemidef),
        (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, hM.isHermitian.eigenvalues₀ j) =
          RCLike.re M.det := fun hM ↦ by
      rw [Finset.filter_true_of_mem fun j _ ↦ by
        have := j.isLt; simp [Fintype.card_fin] at this; omega]
      rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
      exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
        _ _ fun i ↦ (hM.isHermitian.eigenvalues_apply_equivOfCardEq i).symm)
    rw [hfilter hA, hfilter hB, hdet]

private lemma eigenvalues₀_eq_of_charpoly_prod_alt {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

private lemma posSemidef_eigenvalues₀_rpow_alt {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ}
    (hr : 0 < r) (hAr : (A ^ r).IsHermitian) :
    hAr.eigenvalues₀ = fun i ↦ (hA.isHermitian.eigenvalues₀ i) ^ r := by
  refine eigenvalues₀_eq_of_charpoly_prod_alt hAr
    (fun _ j hij ↦ Real.rpow_le_rpow (hA.eigenvalues₀_nonneg j)
      (hA.isHermitian.eigenvalues₀_antitone hij) hr.le) ?_
  have hspec : A ^ r = (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]; rfl
  rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc,
    show (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      hA.isHermitian.eigenvectorUnitary = 1 by
        simpa [star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary,
    Matrix.one_mul, charpoly_diagonal]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ by rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq]).symm

private lemma re_trace_le_of_tauCeti_isLogMajorizedBy {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hlog : TauCeti.IsLogMajorizedBy hA.eigenvalues₀ hB.eigenvalues₀) :
    RCLike.re A.trace ≤ RCLike.re B.trace := by
  have htr : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      RCLike.re M.trace = ∑ i : Fin (Fintype.card n), hM.eigenvalues₀ i := fun hM ↦ by
    rw [hM.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
      fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm
  rw [htr hA, htr hB]
  exact hlog.sum_map_le (ψ := id) (fun _ _ _ _ huv ↦ huv) convexOn_exp

private lemma posDef_re_trace_rpow_le_of_tauCeti_isLogMajorizedBy {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef)
    (hlog : TauCeti.IsLogMajorizedBy hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀)
    {r : ℝ} (hr : 0 < r) :
    RCLike.re (A ^ r).trace ≤ RCLike.re (B ^ r).trace := by
  have hAr := (hA.rpow_posDef r).isHermitian
  have hBr := (hB.rpow_posDef r).isHermitian
  refine re_trace_le_of_tauCeti_isLogMajorizedBy hAr hBr ?_
  rw [posSemidef_eigenvalues₀_rpow_alt hA.posSemidef hr hAr,
    posSemidef_eigenvalues₀_rpow_alt hB.posSemidef hr hBr]
  refine TauCeti.isLogMajorizedBy_iff.mpr
    ⟨fun _ _ hij ↦ Real.rpow_le_rpow (hA.posSemidef.eigenvalues₀_nonneg _)
        (hA.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun _ _ hij ↦ Real.rpow_le_rpow (hB.posSemidef.eigenvalues₀_nonneg _)
        (hB.isHermitian.eigenvalues₀_antitone hij) hr.le,
      fun i ↦ Real.rpow_nonneg (hA.posSemidef.eigenvalues₀_nonneg i) r,
      fun i ↦ Real.rpow_nonneg (hB.posSemidef.eigenvalues₀_nonneg i) r, fun k ↦ ?_⟩
  rw [Real.finsetProd_rpow _ _ (fun j _ ↦ hA.posSemidef.eigenvalues₀_nonneg j) r,
    Real.finsetProd_rpow _ _ (fun j _ ↦ hB.posSemidef.eigenvalues₀_nonneg j) r]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ hA.posSemidef.eigenvalues₀_nonneg j)
    (hlog.prod_le k) hr.le

private lemma rpow_half_mul_rpow_isLogMajorizedBy_fin {m : ℕ} {P Q : Matrix (Fin m) (Fin m) 𝕜}
    (hP : P.PosDef) (hQ : Q.PosDef) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {hL : ((P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)).IsHermitian}
    {hR : (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)).IsHermitian} :
    TauCeti.IsLogMajorizedBy hL.eigenvalues₀ hR.eigenvalues₀ := by
  have hPp2 := hP.rpow_posDef (p / 2); have hQp := hQ.rpow_posDef p
  have hP12 := hP.rpow_posDef ((1 : ℝ) / 2)
  have hL0 := posDef_herm_conj_alt hQp hPp2
  have hL_pd := hL0.rpow_posDef (1 / p)
  have hR_pd := posDef_herm_conj_alt hQ hP12
  have hPdet : 0 < RCLike.re P.det := (RCLike.pos_iff.mp hP.det_pos).1
  have hQdet : 0 < RCLike.re Q.det := (RCLike.pos_iff.mp hQ.det_pos).1
  have hdet : ((P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)).det =
      (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)).det := by
    have hL0_det : RCLike.re (P ^ (p / 2) * Q ^ p * P ^ (p / 2)).det =
        (RCLike.re P.det) ^ p * (RCLike.re Q.det) ^ p := by
      rw [det_mul, det_mul, hP.posSemidef.det_rpow, hQ.posSemidef.det_rpow,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_right_comm,
        ← Real.rpow_add hPdet, add_halves]
    have hR_det : RCLike.re (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)).det =
        RCLike.re P.det * RCLike.re Q.det := by
      rw [det_mul, det_mul, hP.posSemidef.det_rpow]
      conv_lhs => rw [det_eq_ofReal_re_alt hQ.isHermitian]
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_right_comm,
        ← Real.rpow_add hPdet, add_halves, Real.rpow_one]
    rw [det_eq_ofReal_re_alt hL_pd.isHermitian, det_eq_ofReal_re_alt hR_pd.isHermitian,
      hL0.posSemidef.det_rpow, hL0_det, hR_det, RCLike.ofReal_re,
      Real.mul_rpow (Real.rpow_nonneg hPdet.le p) (Real.rpow_nonneg hQdet.le p),
      ← Real.rpow_mul hPdet.le, ← Real.rpow_mul hQdet.le, mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one]
  refine tauCeti_isLogMajorizedBy_of_l2_opNorm_altCompoundMatrix_le hL_pd.posSemidef
    hR_pd.posSemidef hdet fun k hk _ ↦ ?_
  let Pk := altCompoundMatrix k P; let Qk := altCompoundMatrix k Q
  have hPk : Pk.PosDef := altPosDef_compoundMatrix_posDef hP k
  have hQk : Qk.PosDef := altPosDef_compoundMatrix_posDef hQ k
  rw [altPosDef_compoundMatrix_rpow k hL0, altCompoundMatrix_mul, altCompoundMatrix_mul,
    altPosDef_compoundMatrix_rpow k hP, altPosDef_compoundMatrix_rpow k hQ,
    altCompoundMatrix_mul, altCompoundMatrix_mul, altPosDef_compoundMatrix_rpow k hP]
  set Rk := Pk ^ ((1 : ℝ) / 2) * Qk * Pk ^ ((1 : ℝ) / 2)
  set Lk := (Pk ^ (p / 2) * Qk ^ p * Pk ^ (p / 2)) ^ (1 / p)
  have hRk_pd : Rk.PosDef := posDef_herm_conj_alt hQk (hPk.rpow_posDef ((1 : ℝ) / 2))
  have hLk_pd : Lk.PosDef :=
    (posDef_herm_conj_alt (hQk.rpow_posDef p) (hPk.rpow_posDef (p / 2))).rpow_posDef (1 / p)
  have hne : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
  let α : ℝ := ‖Rk‖
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [hRk_pd.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    have h := hRk_pd.eigenvalues_pos
      (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩)
    rwa [hRk_pd.isHermitian.eigenvalues_apply_equivOfCardEq] at h
  have hscaled : Pk ^ ((1 : ℝ) / 2) * (α⁻¹ • Qk) * Pk ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact inv_l2_opNorm_smul_le_one_alt hRk_pd
  have hstep := alt_opNorm_le_one_of_le_one hPk (hQk.smul (inv_pos.mpr hα_pos)) hp0 hp1 hscaled
  have hM0 := posDef_herm_conj_alt (hQk.rpow_posDef p) (hPk.rpow_posDef (p / 2))
  rw [hQk.smul_rpow (inv_pos.mpr hα_pos) p, Matrix.mul_smul, Matrix.smul_mul,
    hM0.smul_rpow (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) p) (1 / p),
    ← Real.rpow_mul (inv_pos.mpr hα_pos).le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hstep
  exact l2_opNorm_le_of_inv_smul_le_one_alt hLk_pd hα_pos hstep

private lemma submatrix_equiv_rpow_alt {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ n) {A : Matrix n n 𝕜} (hA : A.PosSemidef) (t : ℝ) :
    (A ^ t).submatrix e e = (A.submatrix e e) ^ t := by
  let P : Matrix m' n 𝕜 := (1 : Matrix n n 𝕜).submatrix e id
  have hPP' : Pᴴ * P = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, P]
    rw [Finset.sum_eq_single (e.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show j ≠ i from fun h ↦ hij h.symm]
    · intro k _ hk; simp [show e k ≠ j from fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hPP : P * Pᴴ = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, P]
    rw [Finset.sum_eq_single (e j)]
    · by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hPAP : ∀ M : Matrix n n 𝕜, M.submatrix e e = P * M * Pᴴ := fun M ↦ by
    ext i j; simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id_eq,
      Matrix.one_apply, P]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hAe : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hcfc := hAe.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian
    (by rw [hPAP A, Matrix.mul_assoc, Matrix.mul_assoc, hPP', Matrix.mul_one]) (fun x : ℝ ↦ x ^ t)
  rw [← CFC.rpow_eq_cfc_real hAe.nonneg, ← CFC.rpow_eq_cfc_real hA.nonneg] at hcfc
  rw [hPAP (A ^ t), ← hcfc, Matrix.mul_assoc, hPP, Matrix.mul_one]

private lemma tauCeti_isLogMajorizedBy_of_submatrix_equiv_alt {m' : Type*} [Fintype m']
    [DecidableEq m'] (e : m' ≃ n) {A B : Matrix n n 𝕜} {hA : A.IsHermitian}
    {hB : B.IsHermitian}
    (h : TauCeti.IsLogMajorizedBy (hA.submatrix e).eigenvalues₀ (hB.submatrix e).eigenvalues₀) :
    TauCeti.IsLogMajorizedBy hA.eigenvalues₀ hB.eigenvalues₀ := by
  have hcard : Fintype.card n = Fintype.card m' := (Fintype.card_congr e).symm
  have heig : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      hM.eigenvalues₀ = (hM.submatrix e).eigenvalues₀ ∘ Fin.cast hcard := fun {M} hM ↦ by
    have hchar : M.charpoly = (M.submatrix e e).charpoly := by
      simp only [Matrix.charpoly, Matrix.charmatrix]; rw [← det_submatrix_equiv_self e]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
    have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn (hM.submatrix e).eigenvalues₀ := by
      rw [← hM.sort_roots_charpoly_eq_eigenvalues₀,
        ← (hM.submatrix e).sort_roots_charpoly_eq_eigenvalues₀, hchar]
    ext i
    have hget := congrArg (fun l ↦ l[i.val]?) hsort
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      show i.val < Fintype.card m' from hcard ▸ i.isLt] at hget
    exact Option.some.inj hget
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hA.eigenvalues₀_antitone, hB.eigenvalues₀_antitone,
    fun i ↦ by rw [heig hA]; exact h.nonneg_left _, fun i ↦ by rw [heig hB]; exact h.nonneg_right _,
    fun k ↦ ?_⟩
  have hprod : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
      (∏ j : Fin (Fintype.card n) with j.val < k, hM.eigenvalues₀ j) =
        ∏ j : Fin (Fintype.card m') with j.val < k, (hM.submatrix e).eigenvalues₀ j := fun hM ↦ by
    rw [heig hM]
    refine Finset.prod_bij (fun j _ ↦ Fin.cast hcard j) (fun j hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ by simpa using h)
      (fun b hb ↦ ⟨Fin.cast hcard.symm b, by simpa using hb, by simp⟩)
      (fun j _ ↦ by simp [Function.comp_apply])
  rw [hprod hA, hprod hB]
  exact h.prod_le k

/-- **Araki–Lieb–Thirring log-majorization (`p ∈ (0, 1]`)**:
for positive definite `P, Q` and `0 < p ≤ 1`, the decreasing eigenvalue tuple of
`(P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)` is log-majorized by that of
`P ^ (1 / 2) * Q * P ^ (1 / 2)`. -/
theorem PosDef.rpow_half_mul_rpow_isLogMajorizedBy {P Q : Matrix n n 𝕜} (hP : P.PosDef)
    (hQ : Q.PosDef) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {hL : ((P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)).IsHermitian}
    {hR : (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)).IsHermitian} :
    TauCeti.IsLogMajorizedBy hL.eigenvalues₀ hR.eigenvalues₀ := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine tauCeti_isLogMajorizedBy_of_submatrix_equiv_alt e ?_
  have hL0 := posDef_herm_conj_alt (hQ.rpow_posDef p) (hP.rpow_posDef (p / 2))
  have hsub := rpow_half_mul_rpow_isLogMajorizedBy_fin (hP.submatrix e.injective)
    (hQ.submatrix e.injective) hp0 hp1
    (hL := by
      rw [← submatrix_equiv_rpow_alt e hP.posSemidef, ← submatrix_equiv_rpow_alt e hQ.posSemidef,
        ← submatrix_mul _ _ e e e e.bijective, ← submatrix_mul _ _ e e e e.bijective,
        ← submatrix_equiv_rpow_alt e hL0.posSemidef]
      exact hL.submatrix e)
    (hR := by
      rw [← submatrix_equiv_rpow_alt e hP.posSemidef, ← submatrix_mul _ _ e e e e.bijective,
        ← submatrix_mul _ _ e e e e.bijective]
      exact hR.submatrix e)
  convert hsub using 2
  · rw [← submatrix_equiv_rpow_alt e hP.posSemidef, ← submatrix_equiv_rpow_alt e hQ.posSemidef,
      ← submatrix_mul _ _ e e e e.bijective, ← submatrix_mul _ _ e e e e.bijective,
      ← submatrix_equiv_rpow_alt e hL0.posSemidef]
  · rw [← submatrix_equiv_rpow_alt e hP.posSemidef, ← submatrix_mul _ _ e e e e.bijective,
      ← submatrix_mul _ _ e e e e.bijective]

/-- **Araki–Lieb–Thirring trace inequality (`p ∈ (0, 1]`)**:
`RCLike.re ((P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)).trace` is at most
`RCLike.re (P ^ (1 / 2) * Q * P ^ (1 / 2)).trace`. -/
theorem PosDef.re_trace_rpow_half_mul_rpow_le {P Q : Matrix n n 𝕜} (hP : P.PosDef)
    (hQ : Q.PosDef) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    RCLike.re ((P ^ (p / 2) * Q ^ p * P ^ (p / 2)) ^ (1 / p)).trace ≤
      RCLike.re (P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)).trace := by
  have hL :=
    ((posDef_herm_conj_alt (hQ.rpow_posDef p) (hP.rpow_posDef (p / 2))).rpow_posDef
      (1 / p)).isHermitian
  have hR := (posDef_herm_conj_alt hQ (hP.rpow_posDef ((1 : ℝ) / 2))).isHermitian
  exact re_trace_le_of_tauCeti_isLogMajorizedBy hL hR
    (hP.rpow_half_mul_rpow_isLogMajorizedBy hQ hp0 hp1)

/-- **Araki–Lieb–Thirring log-majorization (`r ≥ 1`)**:
for positive definite `P, Q` and `1 ≤ r`, the decreasing eigenvalue tuple of
`(P ^ (1 / 2) * Q * P ^ (1 / 2)) ^ r` is log-majorized by that of
`P ^ (r / 2) * Q ^ r * P ^ (r / 2)`. -/
theorem PosDef.mul_rpow_isLogMajorizedBy {P Q : Matrix n n 𝕜} (hP : P.PosDef)
    (hQ : Q.PosDef) {r : ℝ} (hr : 1 ≤ r)
    {hL : ((P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)) ^ r).IsHermitian}
    {hR : (P ^ (r / 2) * Q ^ r * P ^ (r / 2)).IsHermitian} :
    TauCeti.IsLogMajorizedBy hL.eigenvalues₀ hR.eigenvalues₀ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 < 1 / r := one_div_pos.mpr hr_pos
  have hp1 : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
  have hPr := hP.rpow_posDef r
  have hQr := hQ.rpow_posDef r
  have hsub := hPr.rpow_half_mul_rpow_isLogMajorizedBy hQr hp0 hp1
    (hL := by
      rw [CFC.rpow_rpow P r (1 / r / 2) hP.isStrictlyPositive,
        CFC.rpow_rpow Q r (1 / r) hQ.isStrictlyPositive,
        show r * (1 / r / 2) = 1 / 2 by field_simp [hr_pos.ne'],
        show r * (1 / r) = 1 by field_simp [hr_pos.ne'],
        show 1 / (1 / r) = r by field_simp [hr_pos.ne'],
        CFC.rpow_one Q hQ.posSemidef.nonneg]
      exact hL)
    (hR := by
      rw [CFC.rpow_rpow P r ((1 : ℝ) / 2) hP.isStrictlyPositive,
        show r * ((1 : ℝ) / 2) = r / 2 by ring]
      exact hR)
  convert hsub using 2
  · rw [CFC.rpow_rpow P r (1 / r / 2) hP.isStrictlyPositive,
      CFC.rpow_rpow Q r (1 / r) hQ.isStrictlyPositive,
      show r * (1 / r / 2) = 1 / 2 by field_simp [hr_pos.ne'],
      show r * (1 / r) = 1 by field_simp [hr_pos.ne'],
      show 1 / (1 / r) = r by field_simp [hr_pos.ne'],
      CFC.rpow_one Q hQ.posSemidef.nonneg]
  · rw [CFC.rpow_rpow P r ((1 : ℝ) / 2) hP.isStrictlyPositive,
      show r * ((1 : ℝ) / 2) = r / 2 by ring]

/-- **Araki–Lieb–Thirring trace inequality for positive definite matrices (`r ≥ 1`)**:
`RCLike.re ((P ^ (1 / 2) * Q * P ^ (1 / 2)) ^ r).trace ≤ RCLike.re (P ^ r * Q ^ r).trace`. -/
theorem PosDef.re_trace_mul_rpow_le {P Q : Matrix n n 𝕜} (hP : P.PosDef)
    (hQ : Q.PosDef) {r : ℝ} (hr : 1 ≤ r) :
    RCLike.re ((P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)) ^ r).trace ≤
      RCLike.re (P ^ r * Q ^ r).trace := by
  have hL := ((posDef_herm_conj_alt hQ (hP.rpow_posDef ((1 : ℝ) / 2))).rpow_posDef r).isHermitian
  have hR := (posDef_herm_conj_alt (hQ.rpow_posDef r) (hP.rpow_posDef (r / 2))).isHermitian
  have htr_le := re_trace_le_of_tauCeti_isLogMajorizedBy hL hR (hP.mul_rpow_isLogMajorizedBy hQ hr)
  have hcomm : (P ^ (r / 2) * Q ^ r * P ^ (r / 2)).trace = (P ^ r * Q ^ r).trace := by
    rw [trace_mul_cycle, ← CFC.rpow_add hP.isUnit, add_halves]
  rwa [hcomm] at htr_le

private lemma tendsto_add_smul_rpow_nhdsWithin {M : Matrix n n 𝕜} (hM : M.PosSemidef) {s : ℝ}
    (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix n n 𝕜)) ^ s) (𝓝[>] 0) (𝓝 (M ^ s)) := by
  have hpath : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
    have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [CFC.rpow_eq_cfc_real hM.nonneg]
  refine (((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
    (Real.continuous_rpow_const hs)) M hM.isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
        (hM.isHermitian.add ((PosDef.one (n := n) (R := 𝕜)).smul hε).isHermitian)))).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpsd := (PosDef.posSemidef_add hM ((PosDef.one (n := n) (R := 𝕜)).smul hε)).posSemidef
  exact (CFC.rpow_eq_cfc_real hpsd.nonneg).symm

/-- **Araki–Lieb–Thirring trace inequality for positive semidefinite matrices (`r ≥ 1`)**:
`RCLike.re ((A ^ (1 / 2) * B * A ^ (1 / 2)) ^ r).trace ≤ RCLike.re (A ^ r * B ^ r).trace`. -/
theorem PosSemidef.re_trace_mul_rpow_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ r).trace ≤
      RCLike.re (A ^ r * B ^ r).trace := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcont_tr : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) := by
    rw [← RCLike.reCLM_apply]
    fun_prop
  let Aε : ℝ → Matrix n n 𝕜 := fun ε ↦ A + ε • (1 : Matrix n n 𝕜)
  let Bε : ℝ → Matrix n n 𝕜 := fun ε ↦ B + ε • (1 : Matrix n n 𝕜)
  have hA_lim : Tendsto (fun ε ↦ (Aε ε) ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (A ^ ((1 : ℝ) / 2))) :=
    tendsto_add_smul_rpow_nhdsWithin hA (by norm_num)
  have hB_lim : Tendsto Bε (𝓝[>] 0) (𝓝 B) := by
    have h0 : Continuous Bε := by fun_prop
    simpa [Bε] using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hA_psd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Aε ε).PosDef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact PosDef.posSemidef_add hA ((PosDef.one (n := n) (R := 𝕜)).smul hε)
  have hB_psd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Bε ε).PosDef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact PosDef.posSemidef_add hB ((PosDef.one (n := n) (R := 𝕜)).smul hε)
  have hL_lim : Tendsto (fun ε ↦
      RCLike.re (((Aε ε) ^ ((1 : ℝ) / 2) * Bε ε * (Aε ε) ^ ((1 : ℝ) / 2)) ^ r).trace)
      (𝓝[>] 0)
      (𝓝 (RCLike.re ((A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) ^ r).trace)) := by
    have hmid := (hA_lim.mul hB_lim).mul hA_lim
    have hM : (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).PosSemidef := by
      have hA12 :=
        (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := (1 : ℝ) / 2))).isHermitian
      simpa only [hA12.eq] using hB.mul_mul_conjTranspose_same (A ^ ((1 : ℝ) / 2))
    rw [CFC.rpow_eq_cfc_real hM.nonneg]
    have hcfc := (((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
      (Real.continuous_rpow_const hr_pos.le)) _ hM.isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmid
        (by
          filter_upwards [hA_psd, hB_psd] with ε hAε hBε
          exact (posDef_herm_conj_alt hBε (hAε.rpow_posDef ((1 : ℝ) / 2))).isHermitian))).congr'
      (by
        filter_upwards [hA_psd, hB_psd] with ε hAε hBε
        have hMε := (posDef_herm_conj_alt hBε (hAε.rpow_posDef ((1 : ℝ) / 2))).posSemidef
        exact (CFC.rpow_eq_cfc_real hMε.nonneg).symm)
    exact hcont_tr.continuousAt.tendsto.comp hcfc
  have hR_lim : Tendsto (fun ε ↦
      RCLike.re ((Aε ε) ^ r * (Bε ε) ^ r).trace) (𝓝[>] 0)
      (𝓝 (RCLike.re (A ^ r * B ^ r).trace)) :=
    hcont_tr.continuousAt.tendsto.comp
      ((tendsto_add_smul_rpow_nhdsWithin hA hr_pos.le).mul
        (tendsto_add_smul_rpow_nhdsWithin hB hr_pos.le))
  refine le_of_tendsto_of_tendsto hL_lim hR_lim ?_
  filter_upwards [hA_psd, hB_psd] with ε hAε hBε
  exact hAε.re_trace_mul_rpow_le hBε hr

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_real_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

/-- **Cohen's Lie–Trotter spectral trace monotonicity**: for Hermitian `A, B` and `0 < s ≤ t`,
`RCLike.re ((exp ((s / 2) • A) * exp (s • B) * exp ((s / 2) • A)) ^ (1 / s)).trace ≤
  RCLike.re ((exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A)) ^ (1 / t)).trace`. -/
theorem IsHermitian.re_trace_lieTrotter_mono {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    RCLike.re ((NormedSpace.exp ((s / 2) • A) * NormedSpace.exp (s • B) *
        NormedSpace.exp ((s / 2) • A)) ^ (1 / s)).trace ≤
      RCLike.re ((NormedSpace.exp ((t / 2) • A) * NormedSpace.exp (t • B) *
        NormedSpace.exp ((t / 2) • A)) ^ (1 / t)).trace := by
  have ht : 0 < t := hs.trans_le hst
  set P := NormedSpace.exp (t • A)
  set Q := NormedSpace.exp (t • B)
  have hP : P.PosDef := (isHermitian_real_smul hA t).posDef_exp
  have hQ : Q.PosDef := (isHermitian_real_smul hB t).posDef_exp
  set p : ℝ := s / t
  have hp0 : 0 < p := div_pos hs ht
  have hp1 : p ≤ 1 := (div_le_one ht).mpr hst
  have hM0_pd : (P ^ (p / 2) * Q ^ p * P ^ (p / 2)).PosDef :=
    posDef_herm_conj_alt (hQ.rpow_posDef p) (hP.rpow_posDef (p / 2))
  have hL_pd := hM0_pd.rpow_posDef (1 / p)
  have hR_pd := posDef_herm_conj_alt hQ (hP.rpow_posDef ((1 : ℝ) / 2))
  have hlog := hP.rpow_half_mul_rpow_isLogMajorizedBy hQ hp0 hp1
    (hL := hL_pd.isHermitian) (hR := hR_pd.isHermitian)
  have hrpow_le := posDef_re_trace_rpow_le_of_tauCeti_isLogMajorizedBy hL_pd hR_pd hlog
    (one_div_pos.mpr ht)
  have hP_rpow : ∀ u : ℝ, P ^ u = NormedSpace.exp ((u * t) • A) := fun u ↦ by
    rw [hP.rpow_eq_exp_smul_cfc_log, (isHermitian_real_smul hA t).cfc_log_exp, smul_smul]
  have hQ_rpow : ∀ u : ℝ, Q ^ u = NormedSpace.exp ((u * t) • B) := fun u ↦ by
    rw [hQ.rpow_eq_exp_smul_cfc_log, (isHermitian_real_smul hB t).cfc_log_exp, smul_smul]
  rw [CFC.rpow_rpow _ (1 / p) (1 / t) hM0_pd.isStrictlyPositive,
    show (1 / p) * (1 / t) = 1 / s by simp [p]; field_simp [hs.ne', ht.ne'],
    hP_rpow (p / 2), hQ_rpow p, hP_rpow ((1 : ℝ) / 2),
    show (p / 2) * t = s / 2 by simp [p]; field_simp [ht.ne'],
    show p * t = s by simp [p]; field_simp [ht.ne'],
    show ((1 : ℝ) / 2) * t = t / 2 by ring] at hrpow_le
  exact hrpow_le

end ArakiLiebThirring

/-! ### 2. Matrix Curve, Lie–Trotter, and Strang Lie–Trotter Formulas -/

section LieTrotter

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toNormSym_rightMulPow {R B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Algebra R B] (X : B) (k : ℕ) :
    rightMulPow (NormSymAlg.toNormSym R X) k = NormSymAlg.toNormSym R (X ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rightMulPow_succ, ih]
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
      NormSymAlg.ofNormSym_toNormSym, ← pow_succ', ← pow_succ, ← two_smul R, invOf_smul_smul]

private lemma toNormSym_pow {R B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Algebra R B] (X : B) (m : ℕ) :
    unitalMulPow (NormSymAlg.toNormSym R X) m = NormSymAlg.toNormSym R (X ^ m) := by
  cases m with
  | zero => simp
  | succ k => rw [unitalMulPow_succ, toNormSym_rightMulPow]

private lemma jordanBanach_exp_toNormSym (X : Matrix n n 𝕜) :
    let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    JordanBanach.exp ℝ (NormSymAlg.toNormSym ℝ X) =
      NormSymAlg.toNormSym ℝ (NormedSpace.exp X) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let toLin : Matrix n n 𝕜 →ₗ[ℝ] NormSymAlg ℝ (Matrix n n 𝕜) :=
    { toFun := NormSymAlg.toNormSym ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Matrix n n 𝕜 →L[ℝ] NormSymAlg ℝ (Matrix n n 𝕜) :=
    toLin.mkContinuous 1 fun M ↦ by rw [one_mul]; exact (NormSymAlg.norm_toNormSym (R := ℝ) M).le
  have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) X).map
    L.toLinearMap.toAddMonoidHom L.continuous
  have hsum2 := JordanBanach.hasSum_exp ℝ (NormSymAlg.toNormSym ℝ X)
  refine hsum2.unique (hsum1.congr_fun fun k ↦ ?_)
  change JordanBanach.expTerm ℝ (NormSymAlg.toNormSym ℝ X) k =
    NormSymAlg.toNormSym ℝ (((k.factorial : 𝕜)⁻¹) • X ^ k)
  simp only [JordanBanach.expTerm_def, toNormSym_pow]
  rw [← RCLike.ofReal_natCast (K := 𝕜), ← RCLike.ofReal_inv,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rfl

/-- **Matrix curve Lie–Trotter formula**: for any matrix curve `f : ℝ → Matrix n n 𝕜` with
`f 0 = 1` and `HasDerivAt f C 0`, `(f (1 / m)) ^ m → NormedSpace.exp C` as `m → ∞`. -/
theorem tendsto_pow_div_exp_of_hasDerivAt_zero {f : ℝ → Matrix n n 𝕜} {C : Matrix n n 𝕜}
    (hf0 : f 0 = 1) (hf : HasDerivAt f C 0) :
    Tendsto (fun m : ℕ ↦ f (1 / (m : ℝ)) ^ m) atTop (𝓝 (NormedSpace.exp C)) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let toLin : Matrix n n 𝕜 →ₗ[ℝ] NormSymAlg ℝ (Matrix n n 𝕜) :=
    { toFun := NormSymAlg.toNormSym ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ofLin : NormSymAlg ℝ (Matrix n n 𝕜) →ₗ[ℝ] Matrix n n 𝕜 :=
    { toFun := NormSymAlg.ofNormSym
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toL : Matrix n n 𝕜 →L[ℝ] NormSymAlg ℝ (Matrix n n 𝕜) :=
    toLin.mkContinuous 1 fun M ↦ by rw [one_mul]; exact (NormSymAlg.norm_toNormSym (R := ℝ) M).le
  let ofL : NormSymAlg ℝ (Matrix n n 𝕜) →L[ℝ] Matrix n n 𝕜 :=
    ofLin.mkContinuous 1 fun x ↦ by rw [one_mul]; exact (NormSymAlg.norm_ofNormSym x).le
  have hderiv : HasDerivAt (fun t : ℝ ↦ NormSymAlg.toNormSym ℝ (f t))
      (NormSymAlg.toNormSym ℝ C) 0 :=
    toL.hasFDerivAt.comp_hasDerivAt 0 hf
  have h0 : NormSymAlg.toNormSym ℝ (f 0) = 1 := by rw [hf0]; rfl
  have ht := JordanBanach.tendsto_unitalMulPow_inv_exp (𝕜 := ℝ) (𝔽 := ℝ)
    (fun t : ℝ ↦ NormSymAlg.toNormSym ℝ (f t)) (NormSymAlg.toNormSym ℝ C) h0 hderiv
  have ht2 := (ofL.continuous.tendsto _).comp ht
  have hexp : ofL (JordanBanach.exp ℝ (NormSymAlg.toNormSym ℝ C)) = NormedSpace.exp C := by
    change NormSymAlg.ofNormSym (JordanBanach.exp ℝ (NormSymAlg.toNormSym ℝ C)) = _
    rw [jordanBanach_exp_toNormSym C, NormSymAlg.ofNormSym_toNormSym]
  rw [hexp] at ht2
  refine ht2.congr fun m ↦ ?_
  change NormSymAlg.ofNormSym (unitalMulPow (NormSymAlg.toNormSym ℝ (f (m : ℝ)⁻¹)) m) =
    f (1 / (m : ℝ)) ^ m
  rw [toNormSym_pow, NormSymAlg.ofNormSym_toNormSym, one_div]

private lemma hasDerivAt_matrix_exp_smul_zero (A : Matrix n n 𝕜) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)

/-- **Classical matrix Lie–Trotter product formula**: for all `A, B : Matrix n n 𝕜`,
`(exp ((1 / m) • A) * exp ((1 / m) • B)) ^ m → exp (A + B)` as `m → ∞`. -/
theorem tendsto_lieTrotter_exp_add (A B : Matrix n n 𝕜) :
    Tendsto (fun m : ℕ ↦
      (NormedSpace.exp ((1 / (m : ℝ)) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) * NormedSpace.exp (t • B))
      (A + B) 0 := by
    have hmul := (hasDerivAt_matrix_exp_smul_zero A).mul (hasDerivAt_matrix_exp_smul_zero B)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
  exact tendsto_pow_div_exp_of_hasDerivAt_zero (by simp) hd

/-- **Symmetric (Strang) matrix Lie–Trotter product formula**: for all `A, B : Matrix n n 𝕜`,
`(exp ((1 / (2 * m)) • A) * exp ((1 / m) • B) * exp ((1 / (2 * m)) • A)) ^ m → exp (A + B)`
as `m → ∞`. -/
theorem tendsto_strang_lieTrotter_exp_add (A B : Matrix n n 𝕜) :
    Tendsto (fun m : ℕ ↦
      (NormedSpace.exp ((1 / (2 * (m : ℝ))) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B) *
        NormedSpace.exp ((1 / (2 * (m : ℝ))) • A)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • ((1 / 2 : ℝ) • A)))
      ((1 / 2 : ℝ) • A) 0 :=
    hasDerivAt_matrix_exp_smul_zero ((1 / 2 : ℝ) • A)
  have hB : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • B)) B 0 :=
    hasDerivAt_matrix_exp_smul_zero B
  have hd : HasDerivAt (fun t : ℝ ↦
      NormedSpace.exp (t • ((1 / 2 : ℝ) • A)) * NormedSpace.exp (t • B) *
        NormedSpace.exp (t • ((1 / 2 : ℝ) • A)))
      (A + B) 0 := by
    have hmul := ((hA2.mul hB).mul hA2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hmul.congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
    rw [add_right_comm, ← add_smul, add_halves, one_smul]
  have ht := tendsto_pow_div_exp_of_hasDerivAt_zero (by simp) hd
  refine ht.congr fun m ↦ ?_
  rw [smul_smul, show 1 / (m : ℝ) * (1 / 2 : ℝ) = 1 / (2 * (m : ℝ)) by ring]

end LieTrotter

/-! ### 3. Golden–Thompson Inequality and Strict Equality Characterization -/

section GoldenThompson

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma exp_half_mul_exp_mul_exp_half_pow {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (m : ℕ) (hm : 0 < m) :
    ((NormedSpace.exp ((1 / (2 * (m : ℝ))) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B) *
        NormedSpace.exp ((1 / (2 * (m : ℝ))) • A)) ^ (1 / (1 / (m : ℝ)))) =
      (NormedSpace.exp ((1 / (2 * (m : ℝ))) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B) *
        NormedSpace.exp ((1 / (2 * (m : ℝ))) • A)) ^ m := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpos : (NormedSpace.exp ((1 / (2 * (m : ℝ))) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B) *
      NormedSpace.exp ((1 / (2 * (m : ℝ))) • A)).PosSemidef := by
    have hE := (isHermitian_real_smul hA (1 / (2 * (m : ℝ)))).posDef_exp
    exact (posDef_herm_conj_alt
      (isHermitian_real_smul hB (1 / (m : ℝ))).posDef_exp hE).posSemidef
  rw [show (1 : ℝ) / (1 / (m : ℝ)) = (m : ℝ) by field_simp [hmR],
    CFC.rpow_natCast _ m hpos.nonneg]

private lemma strang_le_midpoint_le_prod {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace ≤
        RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
          NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace ∧
      RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
          NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace ≤
        RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  have hmid_lt : ∀ m : ℕ, 2 ≤ m →
      RCLike.re ((NormedSpace.exp ((1 / (2 * (m : ℝ))) • A) * NormedSpace.exp ((1 / (m : ℝ)) • B) *
        NormedSpace.exp ((1 / (2 * (m : ℝ))) • A)) ^ m).trace ≤
      RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
        NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hle := hA.re_trace_lieTrotter_mono hB (s := 1 / (m : ℝ)) (t := 1 / 2)
      (one_div_pos.mpr hm_pos) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm))
    rw [show (1 / (m : ℝ)) / 2 = 1 / (2 * (m : ℝ)) by ring,
      show ((1 : ℝ) / 2) / 2 = 1 / (2 * ((2 : ℕ) : ℝ)) by norm_num,
      show (1 : ℝ) / 2 = 1 / ((2 : ℕ) : ℝ) by norm_num,
      exp_half_mul_exp_mul_exp_half_pow hA hB m (by omega),
      exp_half_mul_exp_mul_exp_half_pow hA hB 2 (by omega)] at hle
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hle
  have hlim_le : RCLike.re (NormedSpace.exp (A + B)).trace ≤
      RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
        NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace := by
    have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) := by
      rw [← RCLike.reCLM_apply]
      fun_prop
    refine le_of_tendsto ((hcont.tendsto _).comp (tendsto_strang_lieTrotter_exp_add A B)) ?_
    filter_upwards [eventually_ge_atTop 2] with m hm using hmid_lt m hm
  have hmid_rhs :
      RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
        NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
    have hle := hA.re_trace_lieTrotter_mono hB (s := 1 / 2) (t := 1) (by positivity) (by norm_num)
    have hpos1 : (NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp B *
        NormedSpace.exp ((1 / 2 : ℝ) • A)).PosSemidef :=
      (posDef_herm_conj_alt hB.posDef_exp
        (isHermitian_real_smul hA (1 / 2 : ℝ)).posDef_exp).posSemidef
    have hL2 : (NormedSpace.exp (((1 / 2 : ℝ) / 2) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
        NormedSpace.exp (((1 / 2 : ℝ) / 2) • A)) ^ (1 / (1 / 2 : ℝ)) =
        (NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
          NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2 := by
      have h2 := exp_half_mul_exp_mul_exp_half_pow hA hB 2 (by omega)
      simpa only [Nat.cast_ofNat, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
        show (2 : ℝ) * 2 = 4 by norm_num] using h2
    have hR1 : RCLike.re ((NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 : ℝ) • B) *
        NormedSpace.exp ((1 / 2 : ℝ) • A)) ^ (1 / (1 : ℝ))).trace =
        RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
      rw [one_smul, div_one, CFC.rpow_one _ hpos1.nonneg, trace_mul_cycle,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
    rw [hL2, hR1] at hle
    exact hle
  exact ⟨hlim_le, hmid_rhs⟩

/-- **Golden–Thompson inequality**: for any Hermitian matrices `A, B : Matrix n n 𝕜`,
`RCLike.re (NormedSpace.exp (A + B)).trace` is at most
`RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace`. -/
theorem IsHermitian.re_trace_exp_add_le {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace :=
  (strang_le_midpoint_le_prod hA hB).1.trans (strang_le_midpoint_le_prod hA hB).2

private lemma schattenNorm_two_sq_commutator_eq {U V : Matrix n n 𝕜} (hU : U.IsHermitian)
    (hV : V.IsHermitian) :
    schattenNorm 2 (U * V - V * U) ^ 2 =
      2 * (RCLike.re ((U * U) * (V * V)).trace - RCLike.re ((U * V) * (U * V)).trace) := by
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have hadj : (U * V - V * U)ᴴ = V * U - U * V := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hU.eq, hV.eq]
  have hexp : (U * V - V * U)ᴴ * (U * V - V * U) =
      V * (U * U) * V - V * (U * V) * U - U * (V * U) * V + U * (V * V) * U := by
    rw [hadj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have ht1 : (V * (U * U) * V).trace = ((U * U) * (V * V)).trace := by
    rw [trace_mul_cycle, trace_mul_comm]
  have ht2 : (V * (U * V) * U).trace = ((U * V) * (U * V)).trace := by
    rw [trace_mul_cycle]
  have ht3 : (U * (V * U) * V).trace = ((U * V) * (U * V)).trace := by
    simp only [Matrix.mul_assoc]
  have ht4 : (U * (V * V) * U).trace = ((U * U) * (V * V)).trace := by
    rw [trace_mul_cycle, Matrix.mul_assoc]
  rw [hexp, trace_add, trace_sub, trace_sub, map_add, map_sub, map_sub, ht1, ht2, ht3, ht4]
  ring

private lemma commute_of_commute_exp_half {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (hcomm : NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) =
      NormedSpace.exp ((1 / 2 : ℝ) • B) * NormedSpace.exp ((1 / 2 : ℝ) • A)) :
    A * B = B * A := by
  have hA2 := isHermitian_real_smul hA (1 / 2 : ℝ)
  have hB2 := isHermitian_real_smul hB (1 / 2 : ℝ)
  have hstep1 : ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) =
      NormedSpace.exp ((1 / 2 : ℝ) • B) * ((1 / 2 : ℝ) • A) := by
    have hcfc := hA2.posDef_exp.isHermitian.cfc_mul_eq_mul_cfc hA2.posDef_exp.isHermitian
      hcomm Real.log
    rwa [hA2.cfc_log_exp] at hcfc
  have hstep2 : ((1 / 2 : ℝ) • B) * ((1 / 2 : ℝ) • A) =
      ((1 / 2 : ℝ) • A) * ((1 / 2 : ℝ) • B) := by
    have hcfc := hB2.posDef_exp.isHermitian.cfc_mul_eq_mul_cfc hB2.posDef_exp.isHermitian
      hstep1.symm Real.log
    rwa [hB2.cfc_log_exp] at hcfc
  calc A * B = (4 : ℝ) • (((1 / 2 : ℝ) • A) * ((1 / 2 : ℝ) • B)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    _ = (4 : ℝ) • (((1 / 2 : ℝ) • B) * ((1 / 2 : ℝ) • A)) := by rw [← hstep2]
    _ = B * A := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num

/-- **Golden–Thompson equality characterization**: for Hermitian matrices `A, B : Matrix n n 𝕜`,
`RCLike.re (NormedSpace.exp (A + B)).trace` equals
`RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace` if and only if `A * B = B * A`. -/
theorem IsHermitian.re_trace_exp_add_eq_iff {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace =
        RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace ↔
      A * B = B * A := by
  refine ⟨fun heq ↦ ?_, fun hcomm ↦ by rw [Matrix.exp_add_of_commute A B hcomm]⟩
  obtain ⟨h1, h2⟩ := strang_le_midpoint_le_prod hA hB
  have hmid_eq : RCLike.re ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
      NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace =
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by linarith
  set U := NormedSpace.exp ((1 / 2 : ℝ) • A)
  set V := NormedSpace.exp ((1 / 2 : ℝ) • B)
  have hU_herm : U.IsHermitian := (isHermitian_real_smul hA (1 / 2 : ℝ)).posDef_exp.isHermitian
  have hV_herm : V.IsHermitian := (isHermitian_real_smul hB (1 / 2 : ℝ)).posDef_exp.isHermitian
  have hUU : U * U = NormedSpace.exp A := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
  have hVV : V * V = NormedSpace.exp B := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
  have hU4 : NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 4 : ℝ) • A) = U := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num [U]
  have hcyc : ((NormedSpace.exp ((1 / 4 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • B) *
      NormedSpace.exp ((1 / 4 : ℝ) • A)) ^ 2).trace = ((U * V) * (U * V)).trace := by
    set E4 := NormedSpace.exp ((1 / 4 : ℝ) • A)
    calc ((E4 * V * E4) ^ 2).trace
        = (E4 * (V * (E4 * E4) * V) * E4).trace := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = ((E4 * E4) * (V * (E4 * E4) * V)).trace := by
          rw [trace_mul_cycle]
      _ = ((U * V) * (U * V)).trace := by
          rw [hU4]; simp only [Matrix.mul_assoc]
  have hnorm_zero : schattenNorm 2 (U * V - V * U) = 0 := by
    have hsq := schattenNorm_two_sq_commutator_eq hU_herm hV_herm
    rw [hUU, hVV, ← hcyc, hmid_eq, sub_self, mul_zero] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hUV : U * V = V * U :=
    sub_eq_zero.mp ((schattenNorm_eq_zero_iff (by norm_num : (0 : ℝ) < 2)).mp hnorm_zero)
  exact commute_of_commute_exp_half hA hB hUV

/-- Strict Golden–Thompson inequality for non-commuting Hermitian matrices. -/
theorem IsHermitian.re_trace_exp_add_lt_of_not_commute {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hne : A * B ≠ B * A) :
    RCLike.re (NormedSpace.exp (A + B)).trace <
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace :=
  lt_of_le_of_ne (hA.re_trace_exp_add_le hB) ((hA.re_trace_exp_add_eq_iff hB).not.mpr hne)

end GoldenThompson

/-! ### 4. Concrete `Fin 2` Active Witness -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Active non-commuting `Fin 2` witness for the strict Golden–Thompson inequality. -/
theorem exists_goldenThompson_strict_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.IsHermitian ∧ B.IsHermitian ∧ A * B ≠ B * A ∧
        RCLike.re (NormedSpace.exp (A + B)).trace <
          RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, -1]]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, conjTranspose_apply]
  have hne : A * B ≠ B * A := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨A, B, hA, hB, hne, hA.re_trace_exp_add_lt_of_not_commute hB hne⟩

end Witnesses

end Matrix
