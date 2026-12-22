module

public import PaperLib.Analysis.Matrix.LogMajorization
public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.SchattenDuhamel
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow

/-!
# Product Log-Majorization, Schatten–Hölder Trace Bounds, and Cordes' Inequality

For finite-dimensional positive semidefinite and positive definite matrices over an `RCLike` scalar
field `𝕜`, this module develops:

1. **Product operator-norm bound for weighted geometric means**
   (`PosDef.l2_opNorm_weightedGeometricMean_le`):
   `‖weightedGeometricMean t X Y‖ ≤ ‖X ^ ((1 : ℝ) - t) * Y ^ t‖` for `t ∈ [0, 1]`, proved via
   Furuta's inequality and Loewner–Heinz monotonicity without calculus limits.
2. **Product log-majorization and Schatten trace bounds**
   (`PosDef.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul`,
   `PosDef.eigenvalues₀_weightedGeometricMean_isLogMajorizedBy_singularValues`,
   `PosDef.re_trace_weightedGeometricMean_rpow_le`,
   `PosDef.trace_weightedGeometricMean_rpow_le`): `X #_t Y ≺_log |X ^ (1 - t) * Y ^ t|` and
   `re Tr((X #_t Y) ^ r) ≤ schattenNorm r (X ^ (1 - t) * Y ^ t) ^ r` for `r > 0`, `t ∈ [0, 1]`.
3. **Schatten–Hölder power trace inequality** (`PosSemidef.schattenNorm_rpow_mul_rpow_le`,
   `PosDef.schattenNorm_rpow_mul_rpow_le`):
   `schattenNorm r (X ^ (1 - t) * Y ^ t) ^ r ≤ (re Tr(X ^ r)) ^ (1 - t) * (re Tr(Y ^ r)) ^ t`
   for `r > 0` and `t ∈ (0, 1)`.
4. **Cordes' norm inequality and Araki–Lieb–Thirring log-majorization**
   (`PosSemidef.l2_opNorm_rpow_mul_rpow_le`, `PosDef.isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt`,
   `PosDef.rpow_sqrt_mul_mul_sqrt_isLogMajorizedBy`): `‖A ^ s * B ^ s‖ ≤ ‖A * B‖ ^ s` for
   `s ∈ [0, 1]` and `A, B ≥ 0`, together with the `q ∈ (0, 1]` and `q ≥ 1` Araki–Lieb–Thirring
   log-majorization inequalities.
5. **Concrete non-commuting `Fin 2` witnesses**
   (`exists_weightedGeometricMean_product_logMaj_fin_two`, `exists_cordes_witness_fin_two`).

## Main declarations

- `Matrix.PosDef.l2_opNorm_weightedGeometricMean_le`
- `Matrix.PosDef.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul`,
  `Matrix.PosDef.eigenvalues₀_weightedGeometricMean_isLogMajorizedBy_singularValues`,
  `Matrix.PosDef.re_trace_weightedGeometricMean_rpow_le`,
  `Matrix.PosDef.trace_weightedGeometricMean_rpow_le`
- `Matrix.PosSemidef.schattenNorm_rpow_mul_rpow_le`,
  `Matrix.PosDef.schattenNorm_rpow_mul_rpow_le`
- `Matrix.PosSemidef.l2_opNorm_rpow_mul_rpow_le`,
  `Matrix.PosDef.isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt`,
  `Matrix.PosDef.rpow_sqrt_mul_mul_sqrt_isLogMajorizedBy`
- `Matrix.exists_weightedGeometricMean_product_logMaj_fin_two`,
  `Matrix.exists_cordes_witness_fin_two`

## References

* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Helpers -/

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_conj_of_isUnit {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : IsUnit C) :
    (C * A * Cᴴ).PosDef := by
  have hCstar : IsUnit Cᴴ := by rw [← star_eq_conjTranspose]; exact hC.star
  have heq : C * A * Cᴴ = (Cᴴ)ᴴ * A * Cᴴ := by rw [conjTranspose_conjTranspose]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)

omit [DecidableEq n] in
private lemma posDef_herm_conj {A C : Matrix n n 𝕜} (hA : A.PosDef) (hC : C.PosDef) :
    (C * A * C).PosDef := by
  classical simpa only [hC.isHermitian.eq] using posDef_conj_of_isUnit hA hC.isUnit

omit [DecidableEq n] in
private lemma conjugate_le_conjugate {A B : Matrix n n 𝕜} (C : Matrix n n 𝕜) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma PosDef.rpow_add {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    A ^ (s + t) = A ^ s * A ^ t := CFC.rpow_add hA.isUnit

private lemma PosDef.rpow_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) (s t : ℝ) :
    (A ^ s) ^ t = A ^ (s * t) := CFC.rpow_rpow A s t hA.isStrictlyPositive

private lemma rpow_conj_cancel {A : Matrix n n 𝕜} (hA : A.PosDef) (s : ℝ) (M : Matrix n n 𝕜) :
    A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s = M := by
  have h1 : A ^ s * A ^ (-s) = 1 := by
    rw [← hA.rpow_add, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have h2 : A ^ (-s) * A ^ s = 1 := by
    rw [← hA.rpow_add, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  calc
    _ = (A ^ s * A ^ (-s)) * M * (A ^ (-s) * A ^ s) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

private lemma l2_opNorm_pos_of_isUnit [Nonempty n] {M : Matrix n n 𝕜} (hM : IsUnit M) :
    0 < ‖M‖ := by
  have hne : M ≠ 0 := fun h ↦ by
    have hdet : IsUnit (0 : 𝕜) := by simpa [h] using (isUnit_iff_isUnit_det M).mp hM
    exact not_isUnit_zero hdet
  exact norm_pos_iff.mpr hne

private lemma l2_opNorm_real_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (M : Matrix n n 𝕜) :
    ‖c • M‖ = c * ‖M‖ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]

private lemma l2_opNorm_le_of_inv_smul_le_one {M : Matrix n n 𝕜} (hM : M.PosDef) {c : ℝ}
    (hc : 0 < c) (hle : c⁻¹ • M ≤ 1) : ‖M‖ ≤ c := by
  rw [← (hM.smul (inv_pos.mpr hc)).posSemidef.l2_opNorm_le_one_iff,
    l2_opNorm_real_smul_of_nonneg (inv_nonneg.mpr hc.le)] at hle
  exact (inv_mul_le_one₀ hc).mp hle

private lemma tendsto_rpow_add_smul_one {M : Matrix n n 𝕜} (hM : M.PosSemidef) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix n n 𝕜)) ^ s) (𝓝[>] 0) (𝓝 (M ^ s)) := by
  have hpath : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
    have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hshift : ∀ {ε : ℝ}, 0 < ε → (M + ε • (1 : Matrix n n 𝕜)).PosDef := fun hε ↦
    PosDef.posSemidef_add hM ((PosDef.one (n := n) (R := 𝕜)).smul hε)
  rw [CFC.rpow_eq_cfc_real hM.nonneg]
  refine (((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
    (Real.continuous_rpow_const hs.le)) M hM.isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
        (hshift hε).isHermitian))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (CFC.rpow_eq_cfc_real (hshift hε).posSemidef.nonneg).symm

omit [DecidableEq n] in
private lemma submatrix_equiv_mul {m' : Type*} [Fintype m'] (e : m' ≃ n)
    (A B : Matrix n n 𝕜) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  submatrix_mul A B e e e e.bijective

private lemma submatrix_equiv_rpow {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (t : ℝ) :
    (A ^ t).submatrix e e = (A.submatrix e e) ^ t := by
  let P : Matrix m' n 𝕜 := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hPAP : ∀ M : Matrix n n 𝕜, M.submatrix e e = P * M * Pᴴ := fun M ↦ by
    ext i j; simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · rw [Finset.sum_eq_single (e i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPP' : Pᴴ * P = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro a _ ha; simp [show e a ≠ i from fun h ↦ ha (e.symm_apply_eq.mpr h.symm).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAe : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hcfc := hAe.isHermitian.cfc_mul_eq_mul_cfc hA.isHermitian
    (by rw [hPAP A, Matrix.mul_assoc, Matrix.mul_assoc, hPP', Matrix.mul_one]) (fun x : ℝ ↦ x ^ t)
  rw [← CFC.rpow_eq_cfc_real hAe.nonneg, ← CFC.rpow_eq_cfc_real hA.nonneg] at hcfc
  have hPP : P * Pᴴ = 1 := by
    simpa only [Matrix.mul_one, submatrix_one_equiv] using (hPAP 1).symm
  rw [hPAP (A ^ t), ← hcfc, Matrix.mul_assoc, hPP, Matrix.mul_one]

private lemma submatrix_equiv_weightedGeometricMean {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ n) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (weightedGeometricMean t A B).submatrix e e =
      weightedGeometricMean t (A.submatrix e e) (B.submatrix e e) := by
  have hmid := posDef_herm_conj hB (hA.rpow_posDef (-(1 : ℝ) / 2))
  rw [weightedGeometricMean_def, weightedGeometricMean_def, submatrix_equiv_mul e,
    submatrix_equiv_mul e, submatrix_equiv_rpow e hA.posSemidef,
    submatrix_equiv_rpow e hmid.posSemidef, submatrix_equiv_mul e, submatrix_equiv_mul e,
    submatrix_equiv_rpow e hA.posSemidef]

private lemma isLogMajorizedBy_of_submatrix_equiv {m' : Type*} [Fintype m'] [DecidableEq m']
    (e : m' ≃ n) {A B : Matrix n n 𝕜} (h : IsLogMajorizedBy (A.submatrix e e) (B.submatrix e e)) :
    IsLogMajorizedBy A B := by
  have hA : A.PosSemidef := by
    simpa [submatrix_submatrix] using h.posSemidef_left.submatrix e.symm
  have hB : B.PosSemidef := by
    simpa [submatrix_submatrix] using h.posSemidef_right.submatrix e.symm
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
  refine isLogMajorizedBy_iff.mpr ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg, fun k ↦ ?_⟩, ?_⟩
  · have hprod : ∀ {M : Matrix n n 𝕜} (hM : M.IsHermitian),
        (∏ j : Fin (Fintype.card n) with j.val < k, hM.eigenvalues₀ j) =
          ∏ j : Fin (Fintype.card m') with j.val < k, (hM.submatrix e).eigenvalues₀ j :=
        fun hM ↦ by
      rw [heig hM]
      refine Finset.prod_bij (fun j _ ↦ Fin.cast hcard j) (fun j hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ by simpa using h)
        (fun b hb ↦ ⟨Fin.cast hcard.symm b, by simpa using hb, by simp⟩)
        (fun j _ ↦ by simp [Function.comp_apply])
    rw [hprod hA.isHermitian, hprod hB.isHermitian]
    exact h.eigenvalues₀_isLogMajorizedBy.prod_le k
  · have hd := h.det_eq; rwa [det_submatrix_equiv_self e A, det_submatrix_equiv_self e B] at hd

end Helpers

section SubmatrixAbs

variable {𝕜 m' n : Type*} [RCLike 𝕜] [Fintype m'] [Fintype n]

attribute [local instance] Classical.decEq

private lemma submatrix_equiv_abs (e : m' ≃ n) (A : Matrix n n 𝕜) :
    (CFC.abs A).submatrix e e = CFC.abs (A.submatrix e e) := by
  have hC : ((CFC.abs A).submatrix e e).PosSemidef := (posSemidef_abs A).submatrix e
  have hsq : (CFC.abs A).submatrix e e * (CFC.abs A).submatrix e e =
      star (A.submatrix e e) * A.submatrix e e := by
    rw [← submatrix_equiv_mul e, abs_mul_self, submatrix_equiv_mul e, ← conjTranspose_submatrix,
      star_eq_conjTranspose]
  rw [CFC.abs]
  exact (CFC.sqrt_unique hsq hC.nonneg).symm

end SubmatrixAbs

/-! ### Product Operator-Norm Bound for Weighted Geometric Means -/

section ProductOpNormMean

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma weightedGeometricMean_le_one_of_Ioc {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2))
    (hnorm : ‖X ^ ((1 : ℝ) - t) * Y ^ t‖ ≤ 1) :
    weightedGeometricMean t X Y ≤ 1 := by
  have ht0 : 0 < t := ht.1
  have ht12 : t ≤ 1 / 2 := ht.2
  have h1t : 0 < 1 - t := by linarith
  have hX1t := hX.rpow_posDef ((1 : ℝ) - t)
  have hYt := hY.rpow_posDef t
  set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) - t) * Y ^ t
  have hMM : M * Mᴴ = X ^ ((1 : ℝ) - t) * Y ^ (2 * t) * X ^ ((1 : ℝ) - t) := by
    simp only [M, conjTranspose_mul, hX1t.isHermitian.eq, hYt.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (Y ^ t), ← hY.rpow_add, two_mul]
  have hMM_psd : (M * Mᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (PosSemidef.one (n := n) (R := 𝕜)).mul_mul_conjTranspose_same M
  have hMM_norm : ‖M * Mᴴ‖ ≤ 1 := by
    rw [l2_opNorm_mul_conjTranspose_self]
    nlinarith [norm_nonneg M]
  have hMM_le : M * Mᴴ ≤ 1 := hMM_psd.l2_opNorm_le_one_iff.mp hMM_norm
  have hYX : Y ^ (2 * t) ≤ X ^ (-2 * (1 - t)) := by
    have hc := conjugate_le_conjugate (X ^ (-(1 - t))) hMM_le
    rw [hMM, (hX.rpow_posDef (-(1 - t))).isHermitian.eq, Matrix.mul_one] at hc
    have hlhs : X ^ (-(1 - t)) * (X ^ ((1 : ℝ) - t) * Y ^ (2 * t) * X ^ ((1 : ℝ) - t)) *
        X ^ (-(1 - t)) = Y ^ (2 * t) := by
      simpa only [neg_neg] using rpow_conj_cancel hX (-(1 - t)) (Y ^ (2 * t))
    have hrhs : X ^ (-(1 - t)) * X ^ (-(1 - t)) = X ^ (-2 * (1 - t)) := by
      rw [← hX.rpow_add]; congr 1; ring
    rwa [hlhs, hrhs] at hc
  have hfur := (hX.rpow_posDef (-2 * (1 - t))).furuta_inequality (hY.rpow_posDef (2 * t)) hYX
    (show (1 : ℝ) ≤ (2 * t)⁻¹ from (one_le_inv₀ (by linarith)).mpr (by linarith))
    (show (0 : ℝ) ≤ (2 * (1 - t))⁻¹ from inv_nonneg.mpr (by linarith))
  have hinner : (X ^ (-2 * (1 - t))) ^ ((2 * (1 - t))⁻¹ / 2) * (Y ^ (2 * t)) ^ (2 * t)⁻¹ *
      (X ^ (-2 * (1 - t))) ^ ((2 * (1 - t))⁻¹ / 2) =
      X ^ (-(1 : ℝ) / 2) * Y * X ^ (-(1 : ℝ) / 2) := by
    rw [hX.rpow_rpow, hY.rpow_rpow,
      show (-2 * (1 - t)) * ((2 * (1 - t))⁻¹ / 2) = -(1 : ℝ) / 2 by
        field_simp [h1t.ne'],
      mul_inv_cancel₀ (by linarith), CFC.rpow_one Y hY.posSemidef.nonneg]
  have hexp1 : (1 + (2 * (1 - t))⁻¹) / ((2 * t)⁻¹ + (2 * (1 - t))⁻¹) = t * (3 - 2 * t) := by
    field_simp [ht0.ne', h1t.ne']; ring
  have hexp2 : (-2 * (1 - t)) * (1 + (2 * (1 - t))⁻¹) = -(3 - 2 * t) := by
    field_simp [h1t.ne']; ring
  rw [hinner, hexp1, hX.rpow_rpow, hexp2] at hfur
  have hmid := posDef_herm_conj hY (hX.rpow_posDef (-(1 : ℝ) / 2))
  have hlh := (hmid.rpow_posDef (t * (3 - 2 * t))).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
    (⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩ :
      (3 - 2 * t)⁻¹ ∈ Icc (0 : ℝ) 1) hfur
  have h32t_ne : 3 - 2 * t ≠ 0 := by linarith
  rw [hmid.rpow_rpow, hX.rpow_rpow,
    show t * (3 - 2 * t) * (3 - 2 * t)⁻¹ = t by
      rw [mul_assoc, mul_inv_cancel₀ h32t_ne, mul_one],
    show -(3 - 2 * t) * (3 - 2 * t)⁻¹ = -1 by
      rw [neg_mul, mul_inv_cancel₀ h32t_ne]] at hlh
  have hc := conjugate_le_conjugate (X ^ ((1 : ℝ) / 2)) hlh
  rwa [(hX.rpow_posDef ((1 : ℝ) / 2)).isHermitian.eq, ← weightedGeometricMean_def,
    ← hX.rpow_add, ← hX.rpow_add, show (1 : ℝ) / 2 + -1 + 1 / 2 = 0 by ring,
    CFC.rpow_zero X hX.posSemidef.nonneg] at hc

private lemma l2_opNorm_weightedGeometricMean_le_of_Ioc [Nonempty n] {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖weightedGeometricMean t X Y‖ ≤ ‖X ^ ((1 : ℝ) - t) * Y ^ t‖ := by
  set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) - t) * Y ^ t
  set α : ℝ := ‖M‖
  have hα_pos : 0 < α :=
    l2_opNorm_pos_of_isUnit ((hX.rpow_posDef ((1 : ℝ) - t)).isUnit.mul (hY.rpow_posDef t).isUnit)
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hscaled_norm : ‖(α⁻¹ • X) ^ ((1 : ℝ) - t) * (α⁻¹ • Y) ^ t‖ ≤ 1 := by
    rw [hX.smul_rpow hα_inv_pos, hY.smul_rpow hα_inv_pos, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Real.rpow_add hα_inv_pos, sub_add_cancel, Real.rpow_one,
      l2_opNorm_real_smul_of_nonneg hα_inv_pos.le]
    exact (inv_mul_cancel₀ hα_pos.ne').le
  have hle := weightedGeometricMean_le_one_of_Ioc (hX.smul hα_inv_pos) (hY.smul hα_inv_pos) ht
    hscaled_norm
  rw [hX.weightedGeometricMean_smul hY hα_inv_pos hα_inv_pos t,
    ← Real.rpow_add hα_inv_pos, sub_add_cancel, Real.rpow_one] at hle
  exact l2_opNorm_le_of_inv_smul_le_one (hX.weightedGeometricMean_posDef hY t) hα_pos hle

/-- **Product operator-norm bound for weighted geometric means**: for positive definite matrices
`X, Y` and `t ∈ [0, 1]`, `‖weightedGeometricMean t X Y‖ ≤ ‖X ^ ((1 : ℝ) - t) * Y ^ t‖`. -/
theorem PosDef.l2_opNorm_weightedGeometricMean_le {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖weightedGeometricMean t X Y‖ ≤ ‖X ^ ((1 : ℝ) - t) * Y ^ t‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · rw [Subsingleton.elim (weightedGeometricMean t X Y) 0,
      Subsingleton.elim (X ^ ((1 : ℝ) - t) * Y ^ t) 0]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [hX.posSemidef.weightedGeometricMean_zero hY.posSemidef, sub_zero,
      CFC.rpow_one X hX.posSemidef.nonneg, CFC.rpow_zero Y hY.posSemidef.nonneg, Matrix.mul_one]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [hX.weightedGeometricMean_one hY.posSemidef, sub_self,
      CFC.rpow_zero X hX.posSemidef.nonneg, CFC.rpow_one Y hY.posSemidef.nonneg, Matrix.one_mul]
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · exact l2_opNorm_weightedGeometricMean_le_of_Ioc hX hY ⟨ht0, ht12⟩
  · have h1t : 1 - t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr ht1, by linarith⟩
    have hstep := l2_opNorm_weightedGeometricMean_le_of_Ioc hY hX h1t
    rw [← hX.weightedGeometricMean_comm hY t, sub_sub_cancel] at hstep
    have hadj : (X ^ ((1 : ℝ) - t) * Y ^ t)ᴴ = Y ^ t * X ^ ((1 : ℝ) - t) := by
      rw [conjTranspose_mul, (hX.rpow_posDef _).isHermitian.eq,
        (hY.rpow_posDef _).isHermitian.eq]
    rwa [← hadj, l2_opNorm_conjTranspose] at hstep

end ProductOpNormMean

/-! ### Ando–Hiai Weighted Geometric Mean vs. Product Log-Majorization -/

section ProductLogMajorization

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul_fin {m : ℕ}
    {X Y : Matrix (Fin m) (Fin m) 𝕜} (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLogMajorizedBy (weightedGeometricMean t X Y) (CFC.abs (X ^ ((1 : ℝ) - t) * Y ^ t)) := by
  set W : Matrix (Fin m) (Fin m) 𝕜 := weightedGeometricMean t X Y
  set M : Matrix (Fin m) (Fin m) 𝕜 := X ^ ((1 : ℝ) - t) * Y ^ t
  have hW : W.PosDef := hX.weightedGeometricMean_posDef hY t
  have hAbs : (CFC.abs M).PosSemidef := posSemidef_abs M
  have hXdet : 0 < RCLike.re X.det := (RCLike.pos_iff.mp hX.det_pos).1
  have hYdet : 0 < RCLike.re Y.det := (RCLike.pos_iff.mp hY.det_pos).1
  set d : ℝ := RCLike.re X.det ^ (1 - t) * RCLike.re Y.det ^ t
  have hd_nonneg : 0 ≤ d := mul_nonneg (Real.rpow_nonneg hXdet.le _) (Real.rpow_nonneg hYdet.le _)
  have hW_det : W.det = (d : 𝕜) := hX.det_weightedGeometricMean hY t
  have hM_det : M.det = (d : 𝕜) := by
    rw [det_mul, hX.posSemidef.det_rpow, hY.posSemidef.det_rpow, RCLike.ofReal_mul]
  have hAbs_det_eq : (CFC.abs M).det = ((RCLike.re (CFC.abs M).det : ℝ) : 𝕜) := by
    have hconj : star (CFC.abs M).det = (CFC.abs M).det := by
      rw [← det_conjTranspose, (isHermitian_abs M).eq]
    exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm
  have hAbs_det_nonneg : 0 ≤ RCLike.re (CFC.abs M).det := by
    rw [hAbs.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    exact Finset.prod_nonneg fun i _ ↦ hAbs.eigenvalues_nonneg i
  have hAbs_sq : ((RCLike.re (CFC.abs M).det : ℝ) : 𝕜) ^ 2 = ((d : ℝ) : 𝕜) ^ 2 := by
    calc
      ((RCLike.re (CFC.abs M).det : ℝ) : 𝕜) ^ 2 = (CFC.abs M).det * (CFC.abs M).det := by
        rw [← hAbs_det_eq, sq]
      _ = (Mᴴ * M).det := by rw [← det_mul, abs_mul_self]
      _ = star M.det * M.det := by rw [det_mul, det_conjTranspose]
      _ = ((d : ℝ) : 𝕜) ^ 2 := by
        rw [hM_det, RCLike.star_def, RCLike.conj_ofReal, sq]
  have hdet : W.det = (CFC.abs M).det := by
    have hsq_real : RCLike.re (CFC.abs M).det ^ 2 = d ^ 2 :=
      RCLike.ofReal_inj.mp (by simpa only [← RCLike.ofReal_pow] using hAbs_sq)
    rw [hW_det, hAbs_det_eq, (sq_eq_sq₀ hAbs_det_nonneg hd_nonneg).mp hsq_real]
  refine hW.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le hAbs hdet fun k _ _ ↦ ?_
  have hnorm_abs : ‖compoundMatrix k (CFC.abs M)‖ = ‖compoundMatrix k M‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    calc
      ‖compoundMatrix k (CFC.abs M)‖ ^ 2 =
          ‖(compoundMatrix k (CFC.abs M))ᴴ * compoundMatrix k (CFC.abs M)‖ := by
        rw [sq, l2_opNorm_conjTranspose_mul_self]
      _ = ‖compoundMatrix k (CFC.abs M * CFC.abs M)‖ := by
        rw [compoundMatrix_conjTranspose, (isHermitian_abs M).eq, ← compoundMatrix_mul]
      _ = ‖compoundMatrix k (Mᴴ * M)‖ := by rw [abs_mul_self]
      _ = ‖(compoundMatrix k M)ᴴ * compoundMatrix k M‖ := by
        rw [compoundMatrix_mul, compoundMatrix_conjTranspose]
      _ = ‖compoundMatrix k M‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, sq]
  rw [hnorm_abs, show W = weightedGeometricMean t X Y from rfl,
    hX.compoundMatrix_weightedGeometricMean k hY t,
    show M = X ^ ((1 : ℝ) - t) * Y ^ t from rfl, compoundMatrix_mul,
    hX.compoundMatrix_rpow k, hY.compoundMatrix_rpow k]
  exact (hX.compoundMatrix_posDef k).l2_opNorm_weightedGeometricMean_le
    (hY.compoundMatrix_posDef k) ht

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Product log-majorization for weighted geometric means**: for positive definite matrices
`X, Y` and `t ∈ [0, 1]`, `weightedGeometricMean t X Y` is log-majorized by
`CFC.abs (X ^ ((1 : ℝ) - t) * Y ^ t)`. -/
theorem PosDef.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLogMajorizedBy (weightedGeometricMean t X Y) (CFC.abs (X ^ ((1 : ℝ) - t) * Y ^ t)) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine isLogMajorizedBy_of_submatrix_equiv e ?_
  rw [submatrix_equiv_weightedGeometricMean e hX hY t, submatrix_equiv_abs e,
    submatrix_equiv_mul e, submatrix_equiv_rpow e hX.posSemidef,
    submatrix_equiv_rpow e hY.posSemidef]
  exact weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul_fin
    (hX.submatrix e.injective) (hY.submatrix e.injective) ht

/-- **Singular-value log-majorization for weighted geometric means**: for positive definite
`X, Y` and `t ∈ [0, 1]`, the decreasing eigenvalues of `weightedGeometricMean t X Y` are
log-majorized by the decreasing singular values of `X ^ ((1 : ℝ) - t) * Y ^ t`. -/
theorem PosDef.eigenvalues₀_weightedGeometricMean_isLogMajorizedBy_singularValues
    {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsLogMajorizedBy
      (hX.weightedGeometricMean_posDef hY t).posSemidef.isHermitian.eigenvalues₀
      (fun i ↦ (X ^ ((1 : ℝ) - t) * Y ^ t).toEuclideanLin.singularValues i) := by
  have h :=
    (hX.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul hY ht).eigenvalues₀_isLogMajorizedBy
  rw [show (fun i : Fin (Fintype.card n) ↦
        (X ^ ((1 : ℝ) - t) * Y ^ t).toEuclideanLin.singularValues i) =
      (isHermitian_abs (X ^ ((1 : ℝ) - t) * Y ^ t)).eigenvalues₀ from
    funext fun (i : Fin (Fintype.card n)) ↦ singularValues_toEuclideanLin_eq_eigenvalues₀_abs _ i]
  exact h

/-- **Schatten power-trace bound for weighted geometric means (real part)**: for positive definite
`X, Y`, `r > 0`, and `t ∈ [0, 1]`,
`re ((weightedGeometricMean t X Y) ^ r).trace ≤ schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r`.
-/
theorem PosDef.re_trace_weightedGeometricMean_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    RCLike.re ((weightedGeometricMean t X Y) ^ r).trace ≤
      schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r := by
  set M : Matrix n n 𝕜 := X ^ ((1 : ℝ) - t) * Y ^ t
  have hle := (hX.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul hY ht).re_trace_rpow_le hr.le
  have hnonneg : 0 ≤ RCLike.re (((CFC.abs M) ^ r).trace) := by
    simpa only [map_zero] using
      (RCLike.le_iff_re_im.mp (posSemidef_rpow (CFC.abs M) r).trace_nonneg).1
  have hsch : schattenNorm r M ^ r = RCLike.re (((CFC.abs M) ^ r).trace) := by
    rw [schattenNorm_eq_re_trace_rpow, ← Real.rpow_mul hnonneg, one_div_mul_cancel hr.ne',
      Real.rpow_one]
  exact hsch ▸ hle

/-- **Schatten power-trace bound for weighted geometric means (scalar order)**: for positive
definite `X, Y`, `r > 0`, and `t ∈ [0, 1]`,
`((weightedGeometricMean t X Y) ^ r).trace ≤`
`((schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r : ℝ) : 𝕜)`. -/
theorem PosDef.trace_weightedGeometricMean_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((weightedGeometricMean t X Y) ^ r).trace ≤
      ((schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r : ℝ) : 𝕜) := by
  have him : RCLike.im ((weightedGeometricMean t X Y) ^ r).trace = 0 := by
    rw [(posSemidef_rpow _ _).isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp
  rw [RCLike.le_iff_re_im]
  exact ⟨by simpa only [RCLike.ofReal_re] using hX.re_trace_weightedGeometricMean_rpow_le hY hr ht,
    by rw [him, RCLike.ofReal_im]⟩

end ProductLogMajorization

/-! ### Schatten–Hölder Power Trace Inequality -/

section SchattenHolderPowerTrace

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Schatten–Hölder power trace inequality**: for positive semidefinite matrices `X, Y`,
`r > 0`, and `t ∈ (0, 1)`,
`schattenNorm r (X ^ (1 - t) * Y ^ t) ^ r ≤ (re (X ^ r).trace) ^ (1 - t) * (re (Y ^ r).trace) ^ t`.
-/
theorem PosSemidef.schattenNorm_rpow_mul_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
      (RCLike.re (X ^ r).trace) ^ (1 - t) * (RCLike.re (Y ^ r).trace) ^ t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set p : ℝ := r / (1 - t)
  set q : ℝ := r / t
  have hp : 0 < p := div_pos hr h1t
  have hq : 0 < q := div_pos hr ht.1
  have hpqr : 1 / r = 1 / p + 1 / q := by
    simp only [p, q]
    field_simp [hr.ne', ht.1.ne', h1t.ne']
    ring
  have hmul := schattenNorm_mul_le hp hq hr hpqr (X ^ ((1 : ℝ) - t)) (Y ^ t)
  have hpow : schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
      schattenNorm p (X ^ ((1 : ℝ) - t)) ^ r * schattenNorm q (Y ^ t) ^ r := by
    calc
      schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
          (schattenNorm p (X ^ ((1 : ℝ) - t)) * schattenNorm q (Y ^ t)) ^ r :=
        Real.rpow_le_rpow (schattenNorm_nonneg r _) hmul hr.le
      _ = schattenNorm p (X ^ ((1 : ℝ) - t)) ^ r * schattenNorm q (Y ^ t) ^ r :=
        Real.mul_rpow (schattenNorm_nonneg p _) (schattenNorm_nonneg q _)
  have hleft : schattenNorm p (X ^ ((1 : ℝ) - t)) ^ r =
      (RCLike.re (X ^ r).trace) ^ (1 - t) := by
    have hXr_nonneg : 0 ≤ RCLike.re (X ^ r).trace := by
      simpa only [map_zero] using (RCLike.le_iff_re_im.mp (posSemidef_rpow X r).trace_nonneg).1
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef (posSemidef_rpow X _),
      CFC.rpow_rpow_of_exponent_nonneg X (1 - t) p h1t.le hp.le hX.nonneg,
      show (1 - t) * p = r by simp only [p]; field_simp [h1t.ne'],
      ← Real.rpow_mul hXr_nonneg,
      show (1 / p) * r = 1 - t by simp only [p]; field_simp [hr.ne', h1t.ne']]
  have hright : schattenNorm q (Y ^ t) ^ r = (RCLike.re (Y ^ r).trace) ^ t := by
    have hYr_nonneg : 0 ≤ RCLike.re (Y ^ r).trace := by
      simpa only [map_zero] using (RCLike.le_iff_re_im.mp (posSemidef_rpow Y r).trace_nonneg).1
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef (posSemidef_rpow Y _),
      CFC.rpow_rpow_of_exponent_nonneg Y t q ht.1.le hq.le hY.nonneg,
      show t * q = r by simp only [q]; field_simp [ht.1.ne'],
      ← Real.rpow_mul hYr_nonneg,
      show (1 / q) * r = t by simp only [q]; field_simp [hr.ne', ht.1.ne']]
  rwa [hleft, hright] at hpow

/-- **Schatten–Hölder power trace inequality** for positive definite matrices `X, Y`, `r > 0`, and
`t ∈ (0, 1)`. -/
theorem PosDef.schattenNorm_rpow_mul_rpow_le {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0 : ℝ) 1) :
    schattenNorm r (X ^ ((1 : ℝ) - t) * Y ^ t) ^ r ≤
      (RCLike.re (X ^ r).trace) ^ (1 - t) * (RCLike.re (Y ^ r).trace) ^ t :=
  hX.posSemidef.schattenNorm_rpow_mul_rpow_le hY.posSemidef hr ht

end SchattenHolderPowerTrace

/-! ### Cordes' Inequality and Araki–Lieb–Thirring Log-Majorization -/

section CordesAndALT

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_l2_opNorm_rpow_mul_rpow_le_one {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hnorm : ‖A * B‖ ≤ 1) :
    ‖A ^ s * B ^ s‖ ≤ 1 := by
  have hAB : (A * B) * (A * B)ᴴ = A * B ^ (2 : ℝ) * A := by
    have hBB : B * B = B ^ (2 : ℝ) := by
      conv_lhs => rw [← CFC.rpow_one B hB.posSemidef.nonneg]
      rw [← hB.rpow_add, one_add_one_eq_two]
    simp only [conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc B, hBB]
  have hAB_psd : ((A * B) * (A * B)ᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (PosSemidef.one (n := n) (R := 𝕜)).mul_mul_conjTranspose_same (A * B)
  have hAB_norm : ‖(A * B) * (A * B)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_mul_conjTranspose_self]
    nlinarith [norm_nonneg (A * B)]
  have hAB_le : (A * B) * (A * B)ᴴ ≤ 1 := hAB_psd.l2_opNorm_le_one_iff.mp hAB_norm
  have hB2_le : B ^ (2 : ℝ) ≤ A ^ (-2 : ℝ) := by
    have hc := conjugate_le_conjugate A⁻¹ hAB_le
    rw [hAB, hA.inv.isHermitian.eq, Matrix.mul_one] at hc
    have hAinv : A⁻¹ = A ^ (-1 : ℝ) := by
      calc
        A⁻¹ = (A ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one A hA.posSemidef.nonneg]
        _ = A ^ (-1 : ℝ) := by
          rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A 1 hA.isStrictlyPositive]
    have hlhs : A⁻¹ * (A * B ^ (2 : ℝ) * A) * A⁻¹ = B ^ (2 : ℝ) := by
      have hAiA : A⁻¹ * A = 1 :=
        Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
      have hAAi : A * A⁻¹ = 1 :=
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
      calc
        _ = (A⁻¹ * A) * B ^ (2 : ℝ) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B ^ (2 : ℝ) := by rw [hAiA, hAAi, Matrix.one_mul, Matrix.mul_one]
    have hrhs : A⁻¹ * A⁻¹ = A ^ (-2 : ℝ) := by
      rw [hAinv, ← hA.rpow_add]; congr 1; norm_num
    rwa [hlhs, hrhs] at hc
  have hlh := (hB.rpow_posDef 2).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one hs hB2_le
  rw [hB.rpow_rpow, hA.rpow_rpow] at hlh
  have hc := conjugate_le_conjugate (A ^ s) hlh
  rw [(hA.rpow_posDef s).isHermitian.eq, ← hA.rpow_add, ← hA.rpow_add,
    show s + -2 * s + s = 0 by ring, CFC.rpow_zero A hA.posSemidef.nonneg] at hc
  have hprod : (A ^ s * B ^ s) * (A ^ s * B ^ s)ᴴ = A ^ s * B ^ (2 * s) * A ^ s := by
    simp only [conjTranspose_mul, (hA.rpow_posDef s).isHermitian.eq,
      (hB.rpow_posDef s).isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (B ^ s), ← hB.rpow_add, two_mul]
  have hprod_psd : ((A ^ s * B ^ s) * (A ^ s * B ^ s)ᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (PosSemidef.one (n := n) (R := 𝕜)).mul_mul_conjTranspose_same (A ^ s * B ^ s)
  have hnorm_sq : ‖A ^ s * B ^ s‖ * ‖A ^ s * B ^ s‖ ≤ 1 := by
    rw [← l2_opNorm_mul_conjTranspose_self, hprod_psd.l2_opNorm_le_one_iff, hprod]
    exact hc
  by_contra hgt
  push Not at hgt
  nlinarith [norm_nonneg (A ^ s * B ^ s)]

private lemma posDef_l2_opNorm_rpow_mul_rpow_le [Nonempty n] {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖A ^ s * B ^ s‖ ≤ ‖A * B‖ ^ s := by
  set α : ℝ := ‖A * B‖
  have hα_pos : 0 < α := l2_opNorm_pos_of_isUnit (hA.isUnit.mul hB.isUnit)
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hscaled_norm : ‖(α⁻¹ • A) * B‖ ≤ 1 := by
    rw [Matrix.smul_mul, l2_opNorm_real_smul_of_nonneg hα_inv_pos.le]
    exact (inv_mul_cancel₀ hα_pos.ne').le
  have hstep := posDef_l2_opNorm_rpow_mul_rpow_le_one (hA.smul hα_inv_pos) hB hs hscaled_norm
  rw [hA.smul_rpow hα_inv_pos, Matrix.smul_mul, l2_opNorm_real_smul_of_nonneg
    (Real.rpow_nonneg hα_inv_pos.le s), Real.inv_rpow hα_pos.le] at hstep
  exact (inv_mul_le_one₀ (Real.rpow_pos_of_pos hα_pos s)).mp hstep

/-- **Cordes' norm inequality**: for positive semidefinite matrices `A, B` and `s ∈ [0, 1]`,
`‖A ^ s * B ^ s‖ ≤ ‖A * B‖ ^ s`. -/
theorem PosSemidef.l2_opNorm_rpow_mul_rpow_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖A ^ s * B ^ s‖ ≤ ‖A * B‖ ^ s := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · rw [Subsingleton.elim (A ^ s * B ^ s) 0, norm_zero]
    exact Real.rpow_nonneg (norm_nonneg _) s
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [CFC.rpow_zero A hA.nonneg, CFC.rpow_zero B hB.nonneg, Matrix.one_mul, Real.rpow_zero]
    exact l2_opNorm_one_le
  have hshift : ∀ {M : Matrix n n 𝕜}, M.PosSemidef → ∀ {ε : ℝ}, 0 < ε →
      (M + ε • (1 : Matrix n n 𝕜)).PosDef := fun {M} hM {ε} hε ↦
    PosDef.posSemidef_add hM ((PosDef.one (n := n) (R := 𝕜)).smul hε)
  have htend_l : Tendsto (fun ε : ℝ ↦ ‖(A + ε • (1 : Matrix n n 𝕜)) ^ s *
      (B + ε • (1 : Matrix n n 𝕜)) ^ s‖) (𝓝[>] 0) (𝓝 ‖A ^ s * B ^ s‖) :=
    ((tendsto_rpow_add_smul_one hA hs0).mul (tendsto_rpow_add_smul_one hB hs0)).norm
  have htend_r : Tendsto (fun ε : ℝ ↦ ‖(A + ε • (1 : Matrix n n 𝕜)) *
      (B + ε • (1 : Matrix n n 𝕜))‖ ^ s) (𝓝[>] 0) (𝓝 (‖A * B‖ ^ s)) := by
    have h0 : Continuous (fun ε : ℝ ↦ ‖(A + ε • (1 : Matrix n n 𝕜)) *
        (B + ε • (1 : Matrix n n 𝕜))‖ ^ s) := by
      refine (Real.continuous_rpow_const hs0.le).comp (continuous_norm.comp ?_)
      fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto htend_l htend_r ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact posDef_l2_opNorm_rpow_mul_rpow_le (hshift hA hε) (hshift hB hε) hs

private lemma isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt_fin {m : ℕ}
    {X Y : Matrix (Fin m) (Fin m) 𝕜} (hX : X.PosDef) (hY : Y.PosDef) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) :
    IsLogMajorizedBy (X ^ (q / 2) * Y ^ q * X ^ (q / 2))
      ((X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q) := by
  have hq0 : 0 < q := hq.1
  have hmid := posDef_herm_conj hY (hX.rpow_posDef ((1 : ℝ) / 2))
  have hL := posDef_herm_conj (hY.rpow_posDef q) (hX.rpow_posDef (q / 2))
  have hR := hmid.rpow_posDef q
  have hXdet : 0 < RCLike.re X.det := (RCLike.pos_iff.mp hX.det_pos).1
  have hYdet : 0 < RCLike.re Y.det := (RCLike.pos_iff.mp hY.det_pos).1
  have hYdet_eq : Y.det = ((RCLike.re Y.det : ℝ) : 𝕜) := by
    have hconj : star Y.det = Y.det := by rw [← det_conjTranspose, hY.isHermitian.eq]
    exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm
  have hdet : (X ^ (q / 2) * Y ^ q * X ^ (q / 2)).det =
      ((X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q).det := by
    have hmid_det : RCLike.re (X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)).det =
        RCLike.re X.det * RCLike.re Y.det := by
      rw [det_mul, det_mul, hX.posSemidef.det_rpow]
      conv_lhs => rw [hYdet_eq]
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_right_comm,
        ← Real.rpow_add hXdet, add_halves, Real.rpow_one]
    rw [det_mul, det_mul, hX.posSemidef.det_rpow, hY.posSemidef.det_rpow, hmid.posSemidef.det_rpow,
      hmid_det, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, Real.mul_rpow hXdet.le hYdet.le]
    congr 1
    calc
      RCLike.re X.det ^ (q / 2) * RCLike.re Y.det ^ q * RCLike.re X.det ^ (q / 2) =
          (RCLike.re X.det ^ (q / 2) * RCLike.re X.det ^ (q / 2)) * RCLike.re Y.det ^ q := by
        ring
      _ = RCLike.re X.det ^ q * RCLike.re Y.det ^ q := by
        rw [← Real.rpow_add hXdet, add_halves]
  refine hL.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le hR.posSemidef hdet
    fun k _ _ ↦ ?_
  set P := compoundMatrix k X
  set Q := compoundMatrix k Y
  have hP : P.PosDef := hX.compoundMatrix_posDef k
  have hQ : Q.PosDef := hY.compoundMatrix_posDef k
  have hP12 := hP.rpow_posDef ((1 : ℝ) / 2)
  have hQ12 := hQ.rpow_posDef ((1 : ℝ) / 2)
  have hmidP := posDef_herm_conj hQ hP12
  rw [compoundMatrix_mul, compoundMatrix_mul, hX.compoundMatrix_rpow k,
    hY.compoundMatrix_rpow k, hmid.compoundMatrix_rpow k, compoundMatrix_mul, compoundMatrix_mul,
    hX.compoundMatrix_rpow k, hmidP.posSemidef.l2_opNorm_rpow hq0]
  have hL_eq : P ^ (q / 2) * Q ^ q * P ^ (q / 2) =
      (P ^ (q / 2) * Q ^ (q / 2)) * (P ^ (q / 2) * Q ^ (q / 2))ᴴ := by
    simp only [conjTranspose_mul, (hP.rpow_posDef (q / 2)).isHermitian.eq,
      (hQ.rpow_posDef (q / 2)).isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (Q ^ (q / 2)), ← hQ.rpow_add, add_halves]
  have hM_eq : P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2) =
      (P ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2)) * (P ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2))ᴴ := by
    simp only [conjTranspose_mul, hP12.isHermitian.eq, hQ12.isHermitian.eq, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (Q ^ ((1 : ℝ) / 2)), ← hQ.rpow_add, add_halves,
      CFC.rpow_one Q hQ.posSemidef.nonneg]
  have hcordes : ‖P ^ (q / 2) * Q ^ (q / 2)‖ ≤ ‖P ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2)‖ ^ q := by
    have h := hP12.posSemidef.l2_opNorm_rpow_mul_rpow_le hQ12.posSemidef ⟨hq0.le, hq.2⟩
    rwa [hP.rpow_rpow, hQ.rpow_rpow, show (1 : ℝ) / 2 * q = q / 2 by ring] at h
  rw [hL_eq, hM_eq, l2_opNorm_mul_conjTranspose_self, l2_opNorm_mul_conjTranspose_self,
    ← sq, ← sq]
  calc
    ‖P ^ (q / 2) * Q ^ (q / 2)‖ ^ 2 ≤ (‖P ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2)‖ ^ q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcordes 2
    _ = (‖P ^ ((1 : ℝ) / 2) * Q ^ ((1 : ℝ) / 2)‖ ^ 2) ^ q := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        mul_comm q ((2 : ℕ) : ℝ)]

/-- **Araki–Lieb–Thirring log-majorization for `q ∈ (0, 1]`**: for positive definite matrices
`X, Y` and `q ∈ (0, 1]`,
`X ^ (q / 2) * Y ^ q * X ^ (q / 2)` is log-majorized by
`(X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q`. -/
theorem PosDef.isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    IsLogMajorizedBy (X ^ (q / 2) * Y ^ q * X ^ (q / 2))
      ((X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  refine isLogMajorizedBy_of_submatrix_equiv e ?_
  have hmid := posDef_herm_conj hY (hX.rpow_posDef ((1 : ℝ) / 2))
  rw [submatrix_equiv_mul e, submatrix_equiv_mul e, submatrix_equiv_rpow e hX.posSemidef,
    submatrix_equiv_rpow e hY.posSemidef, submatrix_equiv_rpow e hmid.posSemidef,
    submatrix_equiv_mul e, submatrix_equiv_mul e, submatrix_equiv_rpow e hX.posSemidef]
  exact isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt_fin
    (hX.submatrix e.injective) (hY.submatrix e.injective) hq

/-- **Araki–Lieb–Thirring log-majorization for `q ≥ 1`**: for positive definite matrices `X, Y`
and `q ≥ 1`,
`(X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q` is log-majorized by
`X ^ (q / 2) * Y ^ q * X ^ (q / 2)`. -/
theorem PosDef.rpow_sqrt_mul_mul_sqrt_isLogMajorizedBy {X Y : Matrix n n 𝕜} (hX : X.PosDef)
    (hY : Y.PosDef) {q : ℝ} (hq : 1 ≤ q) :
    IsLogMajorizedBy ((X ^ ((1 : ℝ) / 2) * Y * X ^ ((1 : ℝ) / 2)) ^ q)
      (X ^ (q / 2) * Y ^ q * X ^ (q / 2)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp : q⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hq_pos, inv_le_one_of_one_le₀ hq⟩
  have hXq := hX.rpow_posDef q
  have hYq := hY.rpow_posDef q
  have hstep := hXq.isLogMajorizedBy_rpow_sqrt_mul_mul_sqrt hYq hp
  rw [hX.rpow_rpow, hY.rpow_rpow, hX.rpow_rpow,
    show q * (q⁻¹ / 2) = 1 / 2 by field_simp [hq_pos.ne'],
    mul_inv_cancel₀ hq_pos.ne', CFC.rpow_one Y hY.posSemidef.nonneg,
    show q * ((1 : ℝ) / 2) = q / 2 by ring] at hstep
  have hpow := hstep.rpow hq_pos
  have hR := posDef_herm_conj hYq (hX.rpow_posDef (q / 2))
  rwa [hR.rpow_rpow, inv_mul_cancel₀ hq_pos.ne', CFC.rpow_one _ hR.posSemidef.nonneg] at hpow

end CordesAndALT

/-! ### Concrete Non-Commuting `Fin 2` Witnesses -/

section WitnessesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma noncomm_witness_fin_two :
    (Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]) * (Matrix.of ![![(1 : 𝕜), 1], ![1, 2]]) ≠
      (Matrix.of ![![(1 : 𝕜), 1], ![1, 2]]) * (Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]) := fun h ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting `Fin 2` witness for the weighted geometric mean product
log-majorization inequality at `t = 1 / 3`. -/
theorem exists_weightedGeometricMean_product_logMaj_fin_two :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    X.PosDef ∧ Y.PosDef ∧ X * Y ≠ Y * X ∧
      IsLogMajorizedBy (weightedGeometricMean ((1 : ℝ) / 3) X Y)
        (CFC.abs (X ^ ((2 : ℝ) / 3) * Y ^ ((1 : ℝ) / 3))) := by
  intro X Y
  obtain ⟨hY, hX, _, _, _⟩ := not_sq_le_sq_fin_two (𝕜 := 𝕜)
  have hlog := hX.weightedGeometricMean_isLogMajorizedBy_abs_rpow_mul hY (t := (1 : ℝ) / 3)
    (by norm_num)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hlog
  exact ⟨hX, hY, noncomm_witness_fin_two, hlog⟩

/-- Concrete non-commuting `Fin 2` witness for Cordes' operator-norm inequality at `s = 1 / 2`. -/
theorem exists_cordes_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧
      ‖A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)‖ ≤ ‖A * B‖ ^ ((1 : ℝ) / 2) := by
  intro A B
  obtain ⟨hB, hA, _, _, _⟩ := not_sq_le_sq_fin_two (𝕜 := 𝕜)
  exact ⟨hA, hB, noncomm_witness_fin_two,
    hA.posSemidef.l2_opNorm_rpow_mul_rpow_le hB.posSemidef (by norm_num)⟩

end WitnessesFinTwo

end Matrix
