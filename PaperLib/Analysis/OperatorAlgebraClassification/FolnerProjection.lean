/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Analysis.OperatorAlgebraClassification.TraceClass

/-!
# Følner Orthonormal Families from a Hypertrace

This file implements Connes's Day trick and Connes–Namioka spectral slicing argument
(Connes 1976, Theorem 5.1; Popa 1986) in pure Hilbert-space form: given finitely many unitaries
$U_1, \dots, U_m \in \mathcal{B}(K)$, a positive operator $H_0 \in \mathcal{B}(K)$, and a state
$\Phi : \mathcal{B}(K) \to_{\mathrm{p}} \mathbb{C}$ satisfying $\Phi(U_j S) = \Phi(S U_j)$,
for every $\delta, \eta > 0$ there exists a nonempty finite orthonormal family
$(\xi_1, \dots, \xi_k)$ in $K$ that is $\eta$-almost invariant under each $U_j$ in
Hilbert–Schmidt norm and satisfies
$\frac{1}{k} \sum_{s=1}^k \mathrm{Re}\,\langle \xi_s, H_0 \xi_s \rangle
  \le \mathrm{Re}\,\Phi(H_0) + \delta$.

## Main results

- `VonNeumannAlgebra.exists_folner_orthonormal_family`: existence of an almost invariant finite
  orthonormal family with bounded expectation of a positive operator `H₀`.
-/

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

namespace FolnerDetail

open TraceClassDetail

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Day's trick (Hahn–Banach separation) -/

/-- From a `U_j`-invariant state `Φ` on `B(K)`, obtain a finite-rank positive density operator `F`
with `Tr(F) = 1`, `Re(Tr(H₀ F)) < Re(Φ(H₀)) + δ₁`, and `‖U_j F U_j* - F‖₁ < ε`. -/
lemma exists_almost_invariant_finRank_state
    {m : ℕ} (U : Fin m → K →L[ℂ] K)
    (hU : ∀ j, star (U j) * U j = 1 ∧ U j * star (U j) = 1)
    (H₀ : K →L[ℂ] K) (hH₀ : 0 ≤ H₀)
    (Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ) (hΦ1 : Φ 1 = 1)
    (hΦ_comm : ∀ (j : Fin m) (S : K →L[ℂ] K), Φ (U j * S) = Φ (S * U j))
    {δ₁ ε : ℝ} (hδ₁ : 0 < δ₁) (hε : 0 < ε) :
    ∃ F : FinRankSA K, 0 ≤ F.op ∧ (trOp 1 F).re = 1 ∧
      (trOp H₀ F).re < (Φ H₀).re + δ₁ ∧
      ∀ j : Fin m, trNorm (conjU (U j) F - F) < ε := by
  by_contra hnone
  push Not at hnone
  let E := (Fin m → FinRankSA K) × ℝ
  let State : Set (FinRankSA K) := { F | 0 ≤ F.op ∧ (trOp 1 F).re = 1 }
  let Λ : FinRankSA K →ₗ[ℝ] E :=
    { toFun := fun F ↦ (fun j ↦ conjU (U j) F - F, (trOp H₀ F).re)
      map_add' := fun F G ↦
        Prod.ext
          (funext fun j ↦ by
            change conjU (U j) (F + G) - (F + G) =
              (conjU (U j) F - F) + (conjU (U j) G - G)
            rw [conjU_add]; abel)
          (by
            change (trOp H₀ (F + G)).re = (trOp H₀ F).re + (trOp H₀ G).re
            rw [trOp_add_right, Complex.add_re])
      map_smul' := fun c F ↦
        Prod.ext
          (funext fun j ↦ by
            change conjU (U j) (c • F) - c • F = c • (conjU (U j) F - F)
            rw [conjU_smul, smul_sub])
          (by
            change (trOp H₀ (c • F)).re = c * (trOp H₀ F).re
            rw [trOp_smul_right, Complex.re_ofReal_mul]) }
  let s : Set E := { p | (∀ j : Fin m, trNorm (p.1 j) < ε) ∧ p.2 < (Φ H₀).re + δ₁ }
  let C : Set E := Λ '' State
  have hState_conv : Convex ℝ State := by
    intro F hF G hG a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [add_op, smul_op, smul_op, ContinuousLinearMap.nonneg_iff_isPositive]
      have hFpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hF.1
      have hGpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hG.1
      exact (hFpos.smul_of_nonneg (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
        (hGpos.smul_of_nonneg (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))
    · rw [trOp_add_right, trOp_smul_right, trOp_smul_right, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, hF.2, hG.2]
      linarith
  have hC_conv : Convex ℝ C := hState_conv.linear_image Λ
  have hs_conv : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun j ↦ ?_, ?_⟩
    · calc trNorm (a • p.1 j + b • q.1 j)
          ≤ trNorm (a • p.1 j) + trNorm (b • q.1 j) := trNorm_add_le _ _
        _ = |a| * trNorm (p.1 j) + |b| * trNorm (q.1 j) := by rw [trNorm_smul, trNorm_smul]
        _ = a * trNorm (p.1 j) + b * trNorm (q.1 j) := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * ε + b * ε := by
            rcases ha.eq_or_lt with rfl | ha'
            · have hb1 : b = 1 := by linarith
              rw [hb1]; linarith [hq.1 j]
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hp.1 j) ha')
                (mul_le_mul_of_nonneg_left (hq.1 j).le hb)
        _ = ε := by rw [← add_mul, hab, one_mul]
    · change a * p.2 + b * q.2 < (Φ H₀).re + δ₁
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [hq.2]
      · have h1 := mul_lt_mul_of_pos_left hp.2 ha'
        have h2 := mul_le_mul_of_nonneg_left hq.2.le hb
        have h3 : a * ((Φ H₀).re + δ₁) + b * ((Φ H₀).re + δ₁) = (Φ H₀).re + δ₁ := by
          rw [← add_mul, hab, one_mul]
        linarith
  have hs_open : IsOpen s := by
    have h1 : IsOpen { p : E | ∀ j : Fin m, trNorm (p.1 j) < ε } := by
      have : { p : E | ∀ j : Fin m, trNorm (p.1 j) < ε } =
          ⋂ j : Fin m, { p : E | trNorm (p.1 j) < ε } := by
        ext p; simp
      rw [this]
      refine isOpen_iInter_of_finite fun j ↦ ?_
      change IsOpen { p : E | ‖p.1 j‖ < ε }
      exact isOpen_lt (continuous_norm.comp ((continuous_apply j).comp continuous_fst))
        continuous_const
    have h2 : IsOpen { p : E | p.2 < (Φ H₀).re + δ₁ } :=
      isOpen_lt continuous_snd continuous_const
    exact h1.inter h2
  have hdisj : Disjoint s C := by
    rw [Set.disjoint_left]
    rintro p hp ⟨F, hF, rfl⟩
    obtain ⟨j, hj⟩ := hnone F hF.1 hF.2 hp.2
    exact not_lt.mpr hj (hp.1 j)
  obtain ⟨f, u, hfs, hfC⟩ := geometric_hahn_banach_open hs_conv hs_open hC_conv hdisj
  let ψ : Fin m → StrongDual ℝ (FinRankSA K) := fun j ↦
    f.comp ((ContinuousLinearMap.inl ℝ (Fin m → FinRankSA K) ℝ).comp
      (LinearMap.mkContinuous
        ({ toFun := fun F ↦ Pi.single j F
           map_add' := fun F G ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h]
           map_smul' := fun c F ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h] } :
          FinRankSA K →ₗ[ℝ] (Fin m → FinRankSA K))
        1
        (fun F ↦ by
          change ‖(Pi.single j F : Fin m → FinRankSA K)‖ ≤ 1 * ‖F‖
          rw [one_mul]
          exact (pi_norm_le_iff_of_nonneg (norm_nonneg F)).mpr fun i ↦ by
            by_cases h : i = j
            · subst h; simp
            · simp [h, norm_nonneg])))
  let α : ℝ := f (0, 1)
  have hf_decomp : ∀ p : E, f p = (∑ j : Fin m, ψ j (p.1 j)) + α * p.2 := by
    intro ⟨g, t⟩
    have hvec : (g, t) =
        (∑ j : Fin m, ((Pi.single j (g j) : Fin m → FinRankSA K), (0 : ℝ))) +
          t • ((0, 1) : E) := by
      apply Prod.ext
      · funext i
        rw [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Pi.add_apply, Pi.zero_apply,
          add_zero, Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one,
          Finset.sum_const_zero, zero_add]
    conv_lhs => rw [hvec]
    rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hstrict : α * (Φ H₀).re < u := by
    have hmem : ((0 : Fin m → FinRankSA K), (Φ H₀).re) ∈ s := by
      refine ⟨fun j ↦ ?_, by linarith⟩
      change trNorm (0 : FinRankSA K) < ε
      rwa [(trNorm_eq_zero_iff 0).mpr rfl]
    have hlt := hfs _ hmem
    rw [hf_decomp] at hlt
    simpa using hlt
  have hT_ex : ∀ j : Fin m, ∃ T : K →L[ℂ] K, IsSelfAdjoint T ∧
      ∀ F : FinRankSA K, ψ j F = (trOp T F).re := fun j ↦ riesz_finRankSA (ψ j)
  choose T hT_sa hT_eq using hT_ex
  let A : K →L[ℂ] K :=
    (∑ j : Fin m, (star (U j) * T j * U j - T j)) + (α : ℂ) • H₀
  have hH₀_sa : IsSelfAdjoint H₀ :=
    ((ContinuousLinearMap.isPositive_iff' H₀).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hH₀)).1
  have hA_sa : IsSelfAdjoint A := by
    refine IsSelfAdjoint.add ?_ ?_
    · rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_sub, star_mul, star_mul, star_star, (hT_sa j).star_eq, mul_assoc]
    · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hH₀_sa.star_eq]
  have hA_ge : 0 ≤ A - (u : ℂ) • 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    have hsub_sa : IsSelfAdjoint (A - (u : ℂ) • 1) := by
      refine hA_sa.sub ?_
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    refine ⟨hsub_sa, fun x ↦ ?_⟩
    have hre_nonneg : 0 ≤ (⟪x, (A - (u : ℂ) • 1) x⟫_ℂ).re := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : K := ((‖x‖⁻¹ : ℝ) : ℂ) • x
        have hy_norm : ‖y‖ = 1 := by
          simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hF_mem : rankOneSelf y ∈ State := by
          refine ⟨?_, ?_⟩
          · rw [ContinuousLinearMap.nonneg_iff_isPositive]
            exact InnerProductSpace.isPositive_rankOne_self y
          · rw [trOp_rankOneSelf]
            change (⟪y, y⟫_ℂ).re = 1
            rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hy_norm]
            norm_num
        have hge : u ≤ f (Λ (rankOneSelf y)) := hfC _ ⟨rankOneSelf y, hF_mem, rfl⟩
        rw [hf_decomp] at hge
        have hval : (∑ j : Fin m, ψ j (conjU (U j) (rankOneSelf y) - rankOneSelf y)) +
            α * (trOp H₀ (rankOneSelf y)).re = (⟪y, A y⟫_ℂ).re := by
          have hsum : ∑ j : Fin m, ψ j (conjU (U j) (rankOneSelf y) - rankOneSelf y) =
              (∑ j : Fin m, ⟪y, (star (U j) * T j * U j - T j) y⟫_ℂ).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hT_eq j, trOp_sub_right, trOp_conjU (T j) (U j) (hU j), ← trOp_sub_left,
              trOp_rankOneSelf]
          rw [hsum, trOp_rankOneSelf]
          simp only [A, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            inner_add_right, inner_sum, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
        have hy_ge : 0 ≤ (⟪y, (A - (u : ℂ) • 1) y⟫_ℂ).re := by
          have h1 : (⟪y, (A - (u : ℂ) • 1) y⟫_ℂ).re = (⟪y, A y⟫_ℂ).re - u := by
            have hyy : (⟪y, y⟫_ℂ).re = 1 := by
              rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hy_norm]; norm_num
            change (⟪y, A y - (u : ℂ) • y⟫_ℂ).re = (⟪y, A y⟫_ℂ).re - u
            rw [inner_sub_right, inner_smul_right, Complex.sub_re,
              Complex.re_ofReal_mul, hyy, mul_one]
          change u ≤ (∑ j : Fin m, ψ j (conjU (U j) (rankOneSelf y) - rankOneSelf y)) +
              α * (trOp H₀ (rankOneSelf y)).re at hge
          linarith
        have hscale : ⟪x, (A - (u : ℂ) • 1) x⟫_ℂ =
            ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪y, (A - (u : ℂ) • 1) y⟫_ℂ := by
          have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • y := by
            simp [y, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
          conv_lhs => rw [hx_eq]
          rw [map_smul, inner_smul_left, inner_smul_right]
          simp only [Complex.conj_ofReal]
          push_cast; ring
        rw [hscale, Complex.re_ofReal_mul]
        exact mul_nonneg (sq_nonneg _) hy_ge
    have him : (⟪(A - (u : ℂ) • 1) x, x⟫_ℂ).im = 0 := by
      have h1 : ⟪(A - (u : ℂ) • 1) x, x⟫_ℂ = ⟪x, (A - (u : ℂ) • 1) x⟫_ℂ := by
        have h := ContinuousLinearMap.adjoint_inner_right (A - (u : ℂ) • 1) x x
        rw [← ContinuousLinearMap.star_eq_adjoint, hsub_sa.star_eq] at h
        exact h.symm
      have h2 := congrArg Complex.im (inner_conj_symm x ((A - (u : ℂ) • 1) x))
      rw [← h1] at h2
      simp only [Complex.conj_im] at h2
      linarith
    have hre_eq :
        (⟪(A - (u : ℂ) • 1) x, x⟫_ℂ).re = (⟪x, (A - (u : ℂ) • 1) x⟫_ℂ).re := by
      have h := congrArg Complex.re (inner_conj_symm ((A - (u : ℂ) • 1) x) x)
      rw [Complex.conj_re] at h
      exact h.symm
    rw [Complex.nonneg_iff]
    exact ⟨hre_eq ▸ hre_nonneg, him.symm⟩
  have hΦ_nonneg : 0 ≤ (Φ (A - (u : ℂ) • 1)).re :=
    (Complex.nonneg_iff.mp (map_nonneg Φ hA_ge)).1
  have hΦ_A : Φ A = (α : ℂ) * Φ H₀ := by
    simp only [A, map_add, map_sum, map_sub, map_smul, smul_eq_mul]
    have hzero : ∀ j : Fin m, Φ (star (U j) * T j * U j) - Φ (T j) = 0 := by
      intro j
      have h1 : Φ (star (U j) * T j * U j) = Φ (U j * (star (U j) * T j)) :=
        (hΦ_comm j (star (U j) * T j)).symm
      rw [h1, ← mul_assoc, (hU j).2, one_mul, sub_self]
    simp [hzero]
  have hΦ_sub : (Φ (A - (u : ℂ) • 1)).re = α * (Φ H₀).re - u := by
    rw [map_sub, map_smul, hΦ_A, hΦ1, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  linarith

/-! ### Connes–Namioka spectral slicing -/

lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

lemma sum_filter_ge_weight {n : ℕ} (lam : Fin n → ℝ) (r : Fin n) :
    let w : Fin n → ℝ := fun k ↦ lam k - if h : k.val + 1 < n then lam ⟨k.val + 1, h⟩ else 0
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ k), w k = lam r := by
  intro w
  let g : ℕ → ℝ := fun i ↦ if h : i < n then lam ⟨i, h⟩ else 0
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ k), w k =
      ∑ i ∈ Finset.Ico r.val n, (g i - g (i + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro i hi
      obtain ⟨hri, hin⟩ := Finset.mem_Ico.mp hi
      exact ⟨⟨i, hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩, rfl⟩
    · intro k _
      simp [w, g, k.isLt]
  rw [hbij, sum_Ico_sub_succ g (Nat.le_of_lt r.isLt)]
  simp [g, r.isLt]

/-- Finite-sum Connes–Namioka inequality: for a positive finite-rank density operator `F` with
`Tr(F) = 1` and antitone spectral weights `w_k = λ_k - λ_{k+1}`, the weighted Hilbert–Schmidt
defect of the spectral projections under a unitary `U` is bounded by `√‖U F U* - F‖₁`. -/
lemma connes_namioka_sum_le (F : FinRankSA K) (hFpos : 0 ≤ F.op) (hFtr : (trOp 1 F).re = 1)
    (U : K →L[ℂ] K) (hU : star U * U = 1 ∧ U * star U = 1) :
    let h := restrictOp_isSymmetric F
    let n := Module.finrank ℂ (LinearMap.range F.op.toLinearMap)
    let e : Fin n → K := fun i ↦ (h.eigenvectorBasis rfl i : K)
    let lam : Fin n → ℝ := fun i ↦ h.eigenvalues rfl i
    let w : Fin n → ℝ := fun k ↦ lam k - if h' : k.val + 1 < n then lam ⟨k.val + 1, h'⟩ else 0
    ∑ k : Fin n, w k *
      (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
        ‖U (e s) - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
          ⟪e r, U (e s)⟫_ℂ • e r‖ ^ 2)
      ≤ Real.sqrt (trNorm (conjU U F - F)) := by
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  let n := Module.finrank ℂ V
  let e : Fin n → K := fun i ↦ (h.eigenvectorBasis rfl i : K)
  let lam : Fin n → ℝ := fun i ↦ h.eigenvalues rfl i
  let w : Fin n → ℝ := fun k ↦ lam k - if h' : k.val + 1 < n then lam ⟨k.val + 1, h'⟩ else 0
  have he : ∀ r s : Fin n, ⟪e r, e s⟫_ℂ = if r = s then 1 else 0 := fun r s ↦ by
    change ⟪h.eigenvectorBasis rfl r, h.eigenvectorBasis rfl s⟫_ℂ = _
    exact orthonormal_iff_ite.mp (h.eigenvectorBasis rfl).orthonormal r s
  have hU_inner : ∀ x y : K, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    have := congrArg (fun T : K →L[ℂ] K ↦ T x) hU.1
    simpa using congrArg (fun z ↦ ⟪z, y⟫_ℂ) this
  let f : Fin n → K := fun s ↦ U (e s)
  have hf : ∀ r s : Fin n, ⟪f r, f s⟫_ℂ = if r = s then 1 else 0 := fun r s ↦ by
    rw [hU_inner, he r s]
  have hnorm_e : ∀ r : Fin n, ‖e r‖ ^ 2 = 1 := fun r ↦ by
    have := congrArg Complex.re (he r r)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at this
    simpa using this
  have hnorm_f : ∀ s : Fin n, ‖f s‖ ^ 2 = 1 := fun s ↦ by
    have := congrArg Complex.re (hf s s)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at this
    simpa using this
  have hlam_nonneg : ∀ r : Fin n, 0 ≤ lam r := fun r ↦ by
    have h1 : ⟪e r, F.op (e r)⟫_ℂ = (lam r : ℂ) := by
      rw [apply_eigenvector_eq F r, inner_smul_right, he r r]
      simp; rfl
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hFpos).inner_nonneg_right (e r)
    rw [h1, Complex.nonneg_iff] at hpos
    simpa using hpos.1
  have hlam_anti : Antitone lam := h.eigenvalues_antitone rfl
  have hw_nonneg : ∀ k : Fin n, 0 ≤ w k := fun k ↦ by
    dsimp only [w]
    split_ifs with hk
    · have : lam ⟨k.val + 1, hk⟩ ≤ lam k := hlam_anti (Nat.le_succ k.val)
      linarith
    · linarith [hlam_nonneg k]
  have hsum_lam : ∑ r : Fin n, lam r = 1 := by
    have h1 := trOp_eq_sum_eigenvalues (1 : K →L[ℂ] K) F
    have h2 := congrArg Complex.re h1
    rw [hFtr, Complex.re_sum] at h2
    have h3 : ∀ i : Fin n, ((lam i : ℂ) * ⟪e i, e i⟫_ℂ).re = lam i := fun i ↦ by
      rw [he i i]; simp
    change 1 = ∑ i : Fin n, ((lam i : ℂ) * ⟪e i, e i⟫_ℂ).re at h2
    simp_rw [h3] at h2
    exact h2.symm
  let a : Fin n → Fin n → ℝ := fun r s ↦ ‖⟪e r, f s⟫_ℂ‖ ^ 2
  have ha_nonneg : ∀ r s, 0 ≤ a r s := fun _ _ ↦ sq_nonneg _
  let c : Fin n → ℝ := fun r ↦ 1 - ∑ s : Fin n, a r s
  let d : Fin n → ℝ := fun s ↦ 1 - ∑ r : Fin n, a r s
  have hc_nonneg : ∀ r : Fin n, 0 ≤ c r := fun r ↦ by
    have hproj := proj_orth_norm_sq f hf Finset.univ (e r)
    rw [hnorm_e r] at hproj
    have hsum_eq : ∑ s : Fin n, ‖⟪f s, e r⟫_ℂ‖ ^ 2 = ∑ s : Fin n, a r s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← inner_conj_symm (f s) (e r), Complex.norm_conj]
    linarith [sq_nonneg ‖e r - ∑ s ∈ Finset.univ, ⟪f s, e r⟫_ℂ • f s‖]
  have hd_nonneg : ∀ s : Fin n, 0 ≤ d s := fun s ↦ by
    have hproj := proj_orth_norm_sq e he Finset.univ (f s)
    rw [hnorm_f s] at hproj
    linarith [sq_nonneg ‖f s - ∑ r ∈ Finset.univ, ⟪e r, f s⟫_ℂ • e r‖]
  let LHS : ℝ := ∑ k : Fin n, w k *
    (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
      ‖f s - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
        ⟪e r, f s⟫_ℂ • e r‖ ^ 2)
  have hLHS_nonneg : 0 ≤ LHS :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg k)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hLHS_eq : 2 * LHS =
      (∑ r : Fin n, lam r * c r) + (∑ s : Fin n, lam s * d s) +
        ∑ p : Fin n × Fin n, |lam p.1 - lam p.2| * a p.1 p.2 := by
    have hstep1 : LHS = (∑ s : Fin n, lam s) -
        ∑ r : Fin n, ∑ s : Fin n, min (lam r) (lam s) * a r s := by
      have hterm : ∀ k : Fin n,
          ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
            ‖f s - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
              ⟪e r, f s⟫_ℂ • e r‖ ^ 2 =
          (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k), (1 : ℝ)) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
            ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k), a r s := by
        intro k
        calc ∑ s ∈ Finset.univ.filter (· ≤ k),
              ‖f s - ∑ r ∈ Finset.univ.filter (· ≤ k), ⟪e r, f s⟫_ℂ • e r‖ ^ 2
            = ∑ s ∈ Finset.univ.filter (· ≤ k),
                (1 - ∑ r ∈ Finset.univ.filter (· ≤ k), a r s) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [proj_orth_norm_sq e he, hnorm_f s]
          _ = (∑ s ∈ Finset.univ.filter (· ≤ k), (1 : ℝ)) -
              ∑ s ∈ Finset.univ.filter (· ≤ k),
                ∑ r ∈ Finset.univ.filter (· ≤ k), a r s :=
              Finset.sum_sub_distrib _ _
          _ = _ := by rw [Finset.sum_comm]
      have hsum1 : ∑ k : Fin n, w k * (∑ s ∈ Finset.univ.filter (· ≤ k), (1 : ℝ)) =
          ∑ s : Fin n, lam s := by
        calc ∑ k : Fin n, w k * (∑ s ∈ Finset.univ.filter (· ≤ k), (1 : ℝ))
            = ∑ k : Fin n, ∑ s : Fin n, (if s ≤ k then w k else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
          _ = ∑ s : Fin n, ∑ k : Fin n, (if s ≤ k then w k else 0) := Finset.sum_comm
          _ = ∑ s : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ k), w k := by
              refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_filter]
          _ = ∑ s : Fin n, lam s :=
              Finset.sum_congr rfl fun s _ ↦ sum_filter_ge_weight lam s
      have hsum2 : ∑ k : Fin n, w k *
          (∑ r ∈ Finset.univ.filter (· ≤ k),
            ∑ s ∈ Finset.univ.filter (· ≤ k), a r s) =
          ∑ r : Fin n, ∑ s : Fin n, min (lam r) (lam s) * a r s := by
        calc ∑ k : Fin n, w k *
              (∑ r ∈ Finset.univ.filter (· ≤ k),
                ∑ s ∈ Finset.univ.filter (· ≤ k), a r s)
            = ∑ k : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                (if max r s ≤ k then w k * a r s else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hr : r ≤ k
              · simp only [hr, ↓reduceIte]
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                by_cases hs : s ≤ k
                · simp [hs, max_le hr hs]
                · have hnot : ¬ max r s ≤ k :=
                    fun hmax ↦ hs (le_trans (le_max_right r s) hmax)
                  simp [hs, hnot]
              · have hnot : ∀ s : Fin n, ¬ max r s ≤ k :=
                  fun s hmax ↦ hr (le_trans (le_max_left r s) hmax)
                simp [hr, hnot]
          _ = ∑ r : Fin n, ∑ k : Fin n, ∑ s : Fin n,
                (if max r s ≤ k then w k * a r s else 0) := Finset.sum_comm
          _ = ∑ r : Fin n, ∑ s : Fin n, ∑ k : Fin n,
                (if max r s ≤ k then w k * a r s else 0) :=
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          _ = ∑ r : Fin n, ∑ s : Fin n, min (lam r) (lam s) * a r s := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              have hmin : min (lam r) (lam s) = lam (max r s) := by
                rcases le_total r s with hrs | hsr
                · rw [max_eq_right hrs, min_eq_right (hlam_anti hrs)]
                · rw [max_eq_left hsr, min_eq_left (hlam_anti hsr)]
              rw [hmin, ← sum_filter_ge_weight lam (max r s), Finset.sum_mul, Finset.sum_filter]
      calc LHS = ∑ k : Fin n, (w k * (∑ s ∈ Finset.univ.filter (· ≤ k), (1 : ℝ)) -
              w k * (∑ r ∈ Finset.univ.filter (· ≤ k),
                ∑ s ∈ Finset.univ.filter (· ≤ k), a r s)) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hterm k, mul_sub]
        _ = _ := by rw [Finset.sum_sub_distrib, hsum1, hsum2]
    rw [hstep1, Fintype.sum_prod_type]
    have h2min : ∀ r s : Fin n,
        2 * (min (lam r) (lam s) * a r s) =
          (lam r + lam s - |lam r - lam s|) * a r s := fun r s ↦ by
      have : 2 * min (lam r) (lam s) = lam r + lam s - |lam r - lam s| := by
        rcases le_total (lam r) (lam s) with hle | hle
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      rw [← mul_assoc, this]
    have hc_exp : ∑ r : Fin n, lam r * c r =
        (∑ r : Fin n, lam r) - ∑ r : Fin n, ∑ s : Fin n, lam r * a r s := by
      simp only [c, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    have hd_exp : ∑ s : Fin n, lam s * d s =
        (∑ s : Fin n, lam s) - ∑ r : Fin n, ∑ s : Fin n, lam s * a r s := by
      simp only [d, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hc_exp, hd_exp]
    have hcomb : ∑ r : Fin n, ∑ s : Fin n, (lam r * a r s + lam s * a r s -
        |lam r - lam s| * a r s) =
        2 * ∑ r : Fin n, ∑ s : Fin n, min (lam r) (lam s) * a r s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      linarith [h2min r s]
    have hsplit : ∑ r : Fin n, ∑ s : Fin n, (lam r * a r s + lam s * a r s -
        |lam r - lam s| * a r s) =
        (∑ r : Fin n, ∑ s : Fin n, lam r * a r s) +
        (∑ r : Fin n, ∑ s : Fin n, lam s * a r s) -
        ∑ r : Fin n, ∑ s : Fin n, |lam r - lam s| * a r s := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  let ι := (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)
  let u : ι → ℝ := Sum.elim
    (Sum.elim (fun r ↦ Real.sqrt (lam r * c r)) (fun s ↦ Real.sqrt (lam s * d s)))
    (fun p ↦ |Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| * Real.sqrt (a p.1 p.2))
  let v : ι → ℝ := Sum.elim
    (Sum.elim (fun r ↦ Real.sqrt (lam r * c r)) (fun s ↦ Real.sqrt (lam s * d s)))
    (fun p ↦ (Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) * Real.sqrt (a p.1 p.2))
  have hsum_uv : ∑ i : ι, u i * v i = 2 * LHS := by
    rw [hLHS_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact Real.mul_self_sqrt (mul_nonneg (hlam_nonneg r) (hc_nonneg r))
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact Real.mul_self_sqrt (mul_nonneg (hlam_nonneg s) (hd_nonneg s))
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsq : Real.sqrt (a p.1 p.2) * Real.sqrt (a p.1 p.2) = a p.1 p.2 :=
        Real.mul_self_sqrt (ha_nonneg p.1 p.2)
      have hdiff : |Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| *
          (Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) = |lam p.1 - lam p.2| := by
        have hpos : 0 ≤ Real.sqrt (lam p.1) + Real.sqrt (lam p.2) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← abs_of_nonneg hpos, ← abs_mul]
        have hmul : (Real.sqrt (lam p.1) - Real.sqrt (lam p.2)) *
            (Real.sqrt (lam p.1) + Real.sqrt (lam p.2)) = lam p.1 - lam p.2 := by
          have h1 := Real.mul_self_sqrt (hlam_nonneg p.1)
          have h2 := Real.mul_self_sqrt (hlam_nonneg p.2)
          nlinarith
        rw [hmul]
      calc u (Sum.inr p) * v (Sum.inr p)
          = (|Real.sqrt (lam p.1) - Real.sqrt (lam p.2)| *
              (Real.sqrt (lam p.1) + Real.sqrt (lam p.2))) *
              (Real.sqrt (a p.1 p.2) * Real.sqrt (a p.1 p.2)) := by simp [u, v]; ring
        _ = |lam p.1 - lam p.2| * a p.1 p.2 := by rw [hdiff, hsq]
  have hsum_u2 : ∑ i : ι, u i ^ 2 =
      2 * (∑ r : Fin n, lam r) -
        2 * ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ r : Fin n, u (Sum.inl (Sum.inl r)) ^ 2 =
        (∑ r : Fin n, lam r) - ∑ r : Fin n, ∑ s : Fin n, lam r * a r s := by
      have : ∀ r : Fin n, u (Sum.inl (Sum.inl r)) ^ 2 = lam r * c r := fun r ↦
        Real.sq_sqrt (mul_nonneg (hlam_nonneg r) (hc_nonneg r))
      simp only [this, c, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ s : Fin n, u (Sum.inl (Sum.inr s)) ^ 2 =
        (∑ s : Fin n, lam s) - ∑ r : Fin n, ∑ s : Fin n, lam s * a r s := by
      have : ∀ s : Fin n, u (Sum.inl (Sum.inr s)) ^ 2 = lam s * d s := fun s ↦
        Real.sq_sqrt (mul_nonneg (hlam_nonneg s) (hd_nonneg s))
      simp only [this, d, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h3 : ∑ r : Fin n, ∑ s : Fin n, u (Sum.inr (r, s)) ^ 2 =
        (∑ r : Fin n, ∑ s : Fin n, lam r * a r s) +
        (∑ r : Fin n, ∑ s : Fin n, lam s * a r s) -
        2 * ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s := by
      have hterm : ∀ r s : Fin n, u (Sum.inr (r, s)) ^ 2 =
          lam r * a r s + lam s * a r s -
            2 * (Real.sqrt (lam r) * Real.sqrt (lam s) * a r s) := by
        intro r s
        simp only [u, Sum.elim_inr, mul_pow, sq_abs, Real.sq_sqrt (ha_nonneg r s)]
        have hr := Real.sq_sqrt (hlam_nonneg r)
        have hs := Real.sq_sqrt (hlam_nonneg s)
        linear_combination a r s * hr + a r s * hs
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  have hsum_v2 : ∑ i : ι, v i ^ 2 ≤ 4 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ r : Fin n, v (Sum.inl (Sum.inl r)) ^ 2 =
        (∑ r : Fin n, lam r) - ∑ r : Fin n, ∑ s : Fin n, lam r * a r s := by
      have : ∀ r : Fin n, v (Sum.inl (Sum.inl r)) ^ 2 = lam r * c r := fun r ↦
        Real.sq_sqrt (mul_nonneg (hlam_nonneg r) (hc_nonneg r))
      simp only [this, c, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ s : Fin n, v (Sum.inl (Sum.inr s)) ^ 2 =
        (∑ s : Fin n, lam s) - ∑ r : Fin n, ∑ s : Fin n, lam s * a r s := by
      have : ∀ s : Fin n, v (Sum.inl (Sum.inr s)) ^ 2 = lam s * d s := fun s ↦
        Real.sq_sqrt (mul_nonneg (hlam_nonneg s) (hd_nonneg s))
      simp only [this, d, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h3 : ∑ r : Fin n, ∑ s : Fin n, v (Sum.inr (r, s)) ^ 2 =
        (∑ r : Fin n, ∑ s : Fin n, lam r * a r s) +
        (∑ r : Fin n, ∑ s : Fin n, lam s * a r s) +
        2 * ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s := by
      have hterm : ∀ r s : Fin n, v (Sum.inr (r, s)) ^ 2 =
          lam r * a r s + lam s * a r s +
            2 * (Real.sqrt (lam r) * Real.sqrt (lam s) * a r s) := by
        intro r s
        simp only [v, Sum.elim_inr, mul_pow, Real.sq_sqrt (ha_nonneg r s)]
        have hr := Real.sq_sqrt (hlam_nonneg r)
        have hs := Real.sq_sqrt (hlam_nonneg s)
        linear_combination a r s * hr + a r s * hs
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross :
        2 * ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s ≤ 2 := by
      have hle1 :
          2 * ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s ≤
          (∑ r : Fin n, ∑ s : Fin n, lam r * a r s) +
          (∑ r : Fin n, ∑ s : Fin n, lam s * a r s) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hsq := sq_nonneg (Real.sqrt (lam r) - Real.sqrt (lam s))
        have hr := Real.sq_sqrt (hlam_nonneg r)
        have hs := Real.sq_sqrt (hlam_nonneg s)
        nlinarith [ha_nonneg r s]
      have hle2 : ∑ r : Fin n, ∑ s : Fin n, lam r * a r s ≤ ∑ r : Fin n, lam r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [← Finset.mul_sum]
        have : ∑ s : Fin n, a r s ≤ 1 := by linarith [hc_nonneg r]
        nlinarith [hlam_nonneg r]
      have hle3 : ∑ r : Fin n, ∑ s : Fin n, lam s * a r s ≤ ∑ s : Fin n, lam s := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← Finset.mul_sum]
        have : ∑ r : Fin n, a r s ≤ 1 := by linarith [hd_nonneg s]
        nlinarith [hlam_nonneg s]
      linarith [hsum_lam]
    rw [h1, h2, h3]
    linarith [hsum_lam]
  let X : FinRankSA K := ∑ r : Fin n, Real.sqrt (lam r) • rankOneSelf (e r)
  let Y : FinRankSA K := conjU U X
  have hX_pos : 0 ≤ X.op := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, finset_sum_op]
    refine ContinuousLinearMap.isPositive_sum Finset.univ fun r _ ↦ ?_
    rw [smul_op]
    exact (InnerProductSpace.isPositive_rankOne_self (e r)).smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩)
  have hY_pos : 0 ≤ Y.op := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    change (U ∘L X.op ∘L U.adjoint).IsPositive
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hX_pos).conj_adjoint U
  have hX_sq : F.op = X.op * X.op := by
    rw [op_eq_sum_rankOne_eigenvalues F, finset_sum_op, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single r]
    · simp only [smul_op, rankOneSelf, smul_mul_smul_comm]
      have hrr : InnerProductSpace.rankOne ℂ (e r) (e r) *
          InnerProductSpace.rankOne ℂ (e r) (e r) =
          InnerProductSpace.rankOne ℂ (e r) (e r) := by
        change InnerProductSpace.rankOne ℂ (e r) (e r) ∘L _ = _
        rw [InnerProductSpace.rankOne_comp_rankOne, he r r]
        simp
      rw [hrr, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nonneg r)]
    · intro s _ hsr
      simp only [smul_op, rankOneSelf, smul_mul_smul_comm]
      have hrs : InnerProductSpace.rankOne ℂ (e r) (e r) *
          InnerProductSpace.rankOne ℂ (e s) (e s) = 0 := by
        change InnerProductSpace.rankOne ℂ (e r) (e r) ∘L _ = 0
        rw [InnerProductSpace.rankOne_comp_rankOne, he r s]
        simp [hsr.symm]
      rw [hrs, smul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hY_sq : (conjU U F).op = Y.op * Y.op := by
    simp only [Y, conjU_op]
    calc U * F.op * star U = U * (X.op * X.op) * star U := by rw [hX_sq]
      _ = U * X.op * (star U * U) * X.op * star U := by rw [hU.1]; simp [mul_assoc]
      _ = (U * X.op * star U) * (U * X.op * star U) := by simp [mul_assoc]
  have hPS := powers_stormer hX_pos hY_pos hX_sq hY_sq
  have htr_YX : (trOp (Y - X).op (Y - X)).re = ∑ i : ι, u i ^ 2 := by
    rw [hsum_u2]
    have htr_XX : (trOp X.op X).re = ∑ r : Fin n, lam r := by
      have h1 : trOp X.op X = trOp 1 F := by
        rw [trOp_sum_right]
        have htr_one : trOp 1 F = ∑ r : Fin n, (lam r : ℂ) := by
          rw [trOp_eq_sum_eigenvalues 1 F]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change (lam r : ℂ) * ⟪e r, e r⟫_ℂ = (lam r : ℂ)
          rw [he r r]; simp
        rw [htr_one]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [trOp_smul_right, trOp_rankOneSelf]
        have hXe : X.op (e r) = (Real.sqrt (lam r) : ℂ) • e r := by
          rw [finset_sum_op]
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_op, smul_apply, rankOneSelf,
            InnerProductSpace.rankOne_apply]
          rw [Finset.sum_eq_single r]
          · rw [he r r]; simp
          · intro s _ hsr; rw [he s r]; simp [hsr]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [hXe, inner_smul_right, he r r]
        simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hlam_nonneg r)]
      rw [h1, hFtr, hsum_lam]
    have htr_YY : (trOp Y.op Y).re = ∑ r : Fin n, lam r := by
      have h1 : trOp Y.op Y = trOp X.op X := by
        rw [trOp_conjU Y.op U hU X]
        have h2 : star U * Y.op * U = X.op := by
          simp only [Y, conjU_op]
          calc star U * (U * X.op * star U) * U
              = (star U * U) * X.op * (star U * U) := by simp [mul_assoc]
            _ = X.op := by rw [hU.1, one_mul, mul_one]
        rw [h2]
      rw [h1, htr_XX]
    have htr_YX_cross : (trOp Y.op X).re =
        ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a r s := by
      have hY_sum : Y.op = ∑ s : Fin n, (Real.sqrt (lam s) : ℂ) •
          InnerProductSpace.rankOne ℂ (f s) (f s) := by
        simp only [Y, conjU_op, X, finset_sum_op, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ext z
        change U ((Real.sqrt (lam s) : ℂ) • (⟪e s, star U z⟫_ℂ • e s)) =
          (Real.sqrt (lam s) : ℂ) • (⟪f s, z⟫_ℂ • f s)
        rw [map_smul, map_smul]
        have hstar : ⟪e s, star U z⟫_ℂ = ⟪f s, z⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [hstar]
      rw [trOp_sum_right, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [trOp_smul_right, trOp_rankOneSelf, hY_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
        inner_sum, inner_smul_right, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm ⟪f s, e r⟫_ℂ, ← inner_conj_symm (f s) (e r),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      dsimp only [a]; ring
    have htr_XY_cross : (trOp X.op Y).re = (trOp Y.op X).re := by
      have h1 : trOp X.op Y = trOp (star U * X.op * U) X := trOp_conjU X.op U hU X
      rw [h1, trOp_sum_right, trOp_sum_right, Complex.re_sum, Complex.re_sum]
      have hX_e : ∀ r : Fin n,
          (trOp (star U * X.op * U) (Real.sqrt (lam r) • rankOneSelf (e r))).re =
          ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a s r := by
        intro r
        rw [trOp_smul_right, trOp_rankOneSelf, Complex.re_ofReal_mul]
        have hinner : ⟪e r, (star U * X.op * U) (e r)⟫_ℂ = ⟪f r, X.op (f r)⟫_ℂ := by
          change ⟪e r, star U (X.op (f r))⟫_ℂ = _
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [hinner, finset_sum_op]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_op, smul_apply, rankOneSelf,
          InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, Complex.re_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Complex.re_ofReal_mul, ← inner_conj_symm (f r) (e s),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        dsimp only [a]; ring
      have h2 : ∑ r : Fin n,
            (trOp (star U * X.op * U) (Real.sqrt (lam r) • rankOneSelf (e r))).re =
          ∑ r : Fin n, ∑ s : Fin n, Real.sqrt (lam r) * Real.sqrt (lam s) * a s r :=
        Finset.sum_congr rfl fun r _ ↦ hX_e r
      rw [h2, Finset.sum_comm]
      have h3 : (trOp Y.op X).re = ∑ r : Fin n,
          (trOp Y.op (Real.sqrt (lam r) • rankOneSelf (e r))).re := by
        rw [trOp_sum_right, Complex.re_sum]
      rw [← h3, htr_YX_cross]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [sub_op, trOp_sub_left, trOp_sub_right, trOp_sub_right, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, htr_YY, htr_XX, htr_XY_cross, htr_YX_cross]
    ring
  have hCS : (∑ i : ι, u i * v i) ^ 2 ≤ (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hsum_uv, ← htr_YX] at hCS
  have hsq_le : (2 * LHS) ^ 2 ≤ 4 * trNorm (conjU U F - F) := by
    have hnonneg : 0 ≤ (trOp (Y - X).op (Y - X)).re := by
      rw [htr_YX]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [hCS, hsum_v2, hPS, trNorm_nonneg (conjU U F - F)]
  have hLHS_sq : LHS ^ 2 ≤ trNorm (conjU U F - F) := by linarith
  exact (Real.le_sqrt hLHS_nonneg (trNorm_nonneg _)).mpr hLHS_sq

end FolnerDetail

/-! ### Public theorem -/

public section

open TraceClassDetail FolnerDetail in
/-- **Existence of a Følner orthonormal family from a hypertrace**: given finitely many unitaries
$U_1, \dots, U_m \in \mathcal{B}(K)$, a positive operator $H_0 \in \mathcal{B}(K)$, and a state
$\Phi : \mathcal{B}(K) \to_{\mathrm{p}} \mathbb{C}$ satisfying $\Phi(U_j S) = \Phi(S U_j)$,
for every $\delta, \eta > 0$ there exists a nonempty finite orthonormal family
$\xi_1, \dots, \xi_k \in K$ with average $H_0$-expectation at most
$\mathrm{Re}\,\Phi(H_0) + \delta$ and total Hilbert–Schmidt defect at most $\eta k$. -/
theorem exists_folner_orthonormal_family {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {m : ℕ} (U : Fin m → K →L[ℂ] K)
    (hU : ∀ j, star (U j) * U j = 1 ∧ U j * star (U j) = 1)
    (H₀ : K →L[ℂ] K) (hH₀ : 0 ≤ H₀)
    (Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ) (hΦ1 : Φ 1 = 1)
    (hΦ_comm : ∀ (j : Fin m) (S : K →L[ℂ] K), Φ (U j * S) = Φ (S * U j))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (k : ℕ) (ξ : Fin k → K),
      0 < k ∧
      (∀ r s : Fin k, ⟪ξ r, ξ s⟫_ℂ = if r = s then 1 else 0) ∧
      (∑ s : Fin k, (⟪ξ s, H₀ (ξ s)⟫_ℂ).re ≤ ((Φ H₀).re + δ) * (k : ℝ)) ∧
      (∑ j : Fin m, ∑ s : Fin k,
        ‖U j (ξ s) -
          ∑ r : Fin k, ⟪ξ r, U j (ξ s)⟫_ℂ • ξ r‖ ^ 2 ≤ η * (k : ℝ)) := by
  let M₀ : ℝ := (Φ H₀).re
  have hM₀ : 0 ≤ M₀ := (Complex.nonneg_iff.mp (map_nonneg Φ hH₀)).1
  have hMδ : 0 < M₀ + δ := by linarith
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  let r₀ : ℝ := η * δ / (2 * ((m : ℝ) + 1) * (M₀ + δ))
  have hr₀ : 0 < r₀ := by positivity
  let ε : ℝ := r₀ ^ 2
  have hε : 0 < ε := sq_pos_of_pos hr₀
  obtain ⟨F, hFpos, hFtr, hFH₀, hFU⟩ :=
    exists_almost_invariant_finRank_state U hU H₀ hH₀ Φ hΦ1 hΦ_comm (half_pos hδ) hε
  let V := LinearMap.range F.op.toLinearMap
  let h := restrictOp_isSymmetric F
  let n := Module.finrank ℂ V
  let e : Fin n → K := fun i ↦ (h.eigenvectorBasis rfl i : K)
  let lam : Fin n → ℝ := fun i ↦ h.eigenvalues rfl i
  let w : Fin n → ℝ := fun k ↦ lam k - if h' : k.val + 1 < n then lam ⟨k.val + 1, h'⟩ else 0
  let p : Fin n → ℝ := fun k ↦ w k * ((k.val : ℝ) + 1)
  have he : ∀ r s : Fin n, ⟪e r, e s⟫_ℂ = if r = s then 1 else 0 := fun r s ↦ by
    change ⟪h.eigenvectorBasis rfl r, h.eigenvectorBasis rfl s⟫_ℂ = _
    exact orthonormal_iff_ite.mp (h.eigenvectorBasis rfl).orthonormal r s
  have hlam_nonneg : ∀ r : Fin n, 0 ≤ lam r := fun r ↦ by
    have h1 : ⟪e r, F.op (e r)⟫_ℂ = (lam r : ℂ) := by
      rw [apply_eigenvector_eq F r, inner_smul_right, he r r]; simp; rfl
    have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hFpos).inner_nonneg_right (e r)
    rw [h1, Complex.nonneg_iff] at hpos
    simpa using hpos.1
  have hw_nonneg : ∀ k : Fin n, 0 ≤ w k := fun k ↦ by
    dsimp only [w]
    split_ifs with hk
    · have : lam ⟨k.val + 1, hk⟩ ≤ lam k := h.eigenvalues_antitone rfl (Nat.le_succ k.val)
      linarith
    · linarith [hlam_nonneg k]
  have hp_nonneg : ∀ k : Fin n, 0 ≤ p k := fun k ↦ mul_nonneg (hw_nonneg k) (by positivity)
  have hsum_lam : ∑ r : Fin n, lam r = 1 := by
    have h1 := trOp_eq_sum_eigenvalues (1 : K →L[ℂ] K) F
    have h2 := congrArg Complex.re h1
    rw [hFtr, Complex.re_sum] at h2
    have h3 : ∀ i : Fin n, ((lam i : ℂ) * ⟪e i, e i⟫_ℂ).re = lam i := fun i ↦ by
      rw [he i i]; simp
    change 1 = ∑ i : Fin n, ((lam i : ℂ) * ⟪e i, e i⟫_ℂ).re at h2
    simp_rw [h3] at h2
    exact h2.symm
  have hcard : ∀ k : Fin n,
      (∑ _s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k), (1 : ℝ)) = (k.val : ℝ) + 1 := by
    intro k
    have hbij : (Finset.univ.filter (fun s : Fin n ↦ s ≤ k)).card = k.val + 1 := by
      have hset : Finset.univ.filter (fun s : Fin n ↦ s ≤ k) =
          Finset.map ⟨fun i : Fin (k.val + 1) ↦ ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩,
            fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩ Finset.univ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hs
          exact ⟨⟨s.val, Nat.lt_succ_of_le hs⟩, rfl⟩
        · rintro ⟨i, hi⟩
          have : s.val = i.val := congrArg Fin.val hi.symm
          exact Nat.le_of_lt_succ (this ▸ i.isLt)
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [hbij]
  have hsum_p : ∑ k : Fin n, p k = 1 := by
    calc ∑ k : Fin n, p k
        = ∑ k : Fin n, w k * (∑ _s ∈ Finset.univ.filter (· ≤ k), (1 : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcard k]
      _ = ∑ k : Fin n, ∑ s : Fin n, (if s ≤ k then w k else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      _ = ∑ s : Fin n, ∑ k : Fin n, (if s ≤ k then w k else 0) := Finset.sum_comm
      _ = ∑ s : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ k), w k :=
          Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_filter]
      _ = ∑ s : Fin n, lam s := Finset.sum_congr rfl fun s _ ↦ sum_filter_ge_weight lam s
      _ = 1 := hsum_lam
  let a : Fin n → ℝ := fun k ↦
    (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k), (⟪e s, H₀ (e s)⟫_ℂ).re) /
      ((k.val : ℝ) + 1)
  let b : Fin n → ℝ := fun k ↦
    (∑ j : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
      ‖U j (e s) - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
        ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2) / ((k.val : ℝ) + 1)
  have ha_nonneg : ∀ k : Fin n, 0 ≤ a k := fun k ↦
    div_nonneg (Finset.sum_nonneg fun s _ ↦
      (Complex.nonneg_iff.mp
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hH₀).inner_nonneg_right (e s))).1)
      (by positivity)
  have hb_nonneg : ∀ k : Fin n, 0 ≤ b k := fun k ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)
  have hsum_pa : ∑ k : Fin n, p k * a k < M₀ + δ / 2 := by
    have heq : ∑ k : Fin n, p k * a k = (trOp H₀ F).re := by
      calc ∑ k : Fin n, p k * a k
          = ∑ k : Fin n, w k *
              (∑ s ∈ Finset.univ.filter (· ≤ k), (⟪e s, H₀ (e s)⟫_ℂ).re) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hkpos : ((k.val : ℝ) + 1) ≠ 0 := by positivity
            dsimp only [p, a]; field_simp [hkpos]
        _ = ∑ k : Fin n, ∑ s : Fin n,
              (if s ≤ k then w k * (⟪e s, H₀ (e s)⟫_ℂ).re else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = ∑ s : Fin n, ∑ k : Fin n,
              (if s ≤ k then w k * (⟪e s, H₀ (e s)⟫_ℂ).re else 0) :=
            Finset.sum_comm
        _ = ∑ s : Fin n, lam s * (⟪e s, H₀ (e s)⟫_ℂ).re := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← sum_filter_ge_weight lam s, Finset.sum_mul, Finset.sum_filter]
        _ = (trOp H₀ F).re := by
            rw [trOp_eq_sum_eigenvalues H₀ F, Complex.re_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by rw [Complex.re_ofReal_mul]
    rw [heq]; exact hFH₀
  have hsum_pb : ∑ k : Fin n, p k * b k ≤ (m : ℝ) * r₀ := by
    have heq : ∑ k : Fin n, p k * b k = ∑ j : Fin m, ∑ k : Fin n, w k *
        (∑ s ∈ Finset.univ.filter (· ≤ k),
          ‖U j (e s) - ∑ r ∈ Finset.univ.filter (· ≤ k),
            ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2) := by
      calc ∑ k : Fin n, p k * b k
          = ∑ k : Fin n, w k * (∑ j : Fin m, ∑ s ∈ Finset.univ.filter (· ≤ k),
              ‖U j (e s) - ∑ r ∈ Finset.univ.filter (· ≤ k),
                ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hkpos : ((k.val : ℝ) + 1) ≠ 0 := by positivity
            dsimp only [p, b]; field_simp [hkpos]
        _ = ∑ k : Fin n, ∑ j : Fin m, w k * (∑ s ∈ Finset.univ.filter (· ≤ k),
              ‖U j (e s) - ∑ r ∈ Finset.univ.filter (· ≤ k),
                ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
        _ = _ := Finset.sum_comm
    rw [heq]
    calc ∑ j : Fin m, ∑ k : Fin n, w k * (∑ s ∈ Finset.univ.filter (· ≤ k),
            ‖U j (e s) - ∑ r ∈ Finset.univ.filter (· ≤ k),
              ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2)
        ≤ ∑ j : Fin m, Real.sqrt (trNorm (conjU (U j) F - F)) :=
          Finset.sum_le_sum fun j _ ↦ connes_namioka_sum_le F hFpos hFtr (U j) (hU j)
      _ ≤ ∑ _j : Fin m, r₀ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : Real.sqrt (trNorm (conjU (U j) F - F)) ≤ Real.sqrt ε :=
            Real.sqrt_le_sqrt (hFU j).le
          rwa [Real.sqrt_sq hr₀.le] at h1
      _ = (m : ℝ) * r₀ := by simp
  have hweighted : ∑ k : Fin n, p k * (a k / (M₀ + δ) + b k / η) < 1 := by
    have hsplit : ∑ k : Fin n, p k * (a k / (M₀ + δ) + b k / η) =
        (∑ k : Fin n, p k * a k) / (M₀ + δ) + (∑ k : Fin n, p k * b k) / η := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    rw [hsplit]
    have h1 : (∑ k : Fin n, p k * a k) / (M₀ + δ) < (M₀ + δ / 2) / (M₀ + δ) :=
      div_lt_div_of_pos_right hsum_pa hMδ
    have h2 : (∑ k : Fin n, p k * b k) / η ≤ ((m : ℝ) * r₀) / η :=
      div_le_div_of_nonneg_right hsum_pb hη.le
    have h3 : ((m : ℝ) * r₀) / η < (δ / 2) / (M₀ + δ) := by
      have hcalc :
          ((m : ℝ) * r₀) / η = ((m : ℝ) / ((m : ℝ) + 1)) * ((δ / 2) / (M₀ + δ)) := by
        dsimp only [r₀]
        field_simp [hη.ne', hm1.ne', hMδ.ne']
      rw [hcalc]
      have hfrac : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by linarith)
      have hpos : 0 < (δ / 2) / (M₀ + δ) := by positivity
      nlinarith
    have hsum1 : (M₀ + δ / 2) / (M₀ + δ) + (δ / 2) / (M₀ + δ) = 1 := by
      rw [← add_div]
      have : M₀ + δ / 2 + δ / 2 = M₀ + δ := by ring
      rw [this, div_self hMδ.ne']
    linarith
  have hex : ∃ k : Fin n, a k / (M₀ + δ) + b k / η < 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ k : Fin n, p k ≤ ∑ k : Fin n, p k * (a k / (M₀ + δ) + b k / η) :=
      Finset.sum_le_sum fun k _ ↦ by nlinarith [hp_nonneg k, hall k]
    linarith [hsum_p]
  obtain ⟨k, hk⟩ := hex
  have ha_le : a k ≤ M₀ + δ := by
    have : a k / (M₀ + δ) ≤ 1 := by linarith [div_nonneg (hb_nonneg k) hη.le]
    exact (div_le_one hMδ).mp this
  have hb_le : b k ≤ η := by
    have : b k / η ≤ 1 := by linarith [div_nonneg (ha_nonneg k) hMδ.le]
    exact (div_le_one hη).mp this
  let emb : Fin (k.val + 1) ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  have hfilter_eq :
      Finset.univ.filter (fun s : Fin n ↦ s ≤ k) = Finset.map emb Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hs; exact ⟨⟨s.val, Nat.lt_succ_of_le hs⟩, rfl⟩
    · rintro ⟨i, hi⟩
      have : s.val = i.val := congrArg Fin.val hi.symm
      exact Nat.le_of_lt_succ (this ▸ i.isLt)
  refine ⟨k.val + 1, fun s ↦ e (emb s), Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro r s
    rw [he (emb r) (emb s)]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, emb.injective.ne hrs]
  · have hsum_eq : ∑ s : Fin (k.val + 1), (⟪e (emb s), H₀ (e (emb s))⟫_ℂ).re =
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
          (⟪e s, H₀ (e s)⟫_ℂ).re := by
      rw [hfilter_eq, Finset.sum_map]
    rw [hsum_eq, Nat.cast_add, Nat.cast_one]
    have hkpos : 0 < (k.val : ℝ) + 1 := by positivity
    exact (div_le_iff₀ hkpos).mp ha_le
  · have hsum_eq : ∑ j : Fin m, ∑ s : Fin (k.val + 1),
        ‖U j (e (emb s)) -
          ∑ r : Fin (k.val + 1), ⟪e (emb r), U j (e (emb s))⟫_ℂ • e (emb r)‖ ^ 2 =
        ∑ j : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s ≤ k),
          ‖U j (e s) - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ k),
            ⟪e r, U j (e s)⟫_ℂ • e r‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfilter_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_map]
    rw [hsum_eq, Nat.cast_add, Nat.cast_one]
    have hkpos : 0 < (k.val : ℝ) + 1 := by positivity
    exact (div_le_iff₀ hkpos).mp hb_le

end

end VonNeumannAlgebra
