module

public import PaperLib.Analysis.Elasticity.HyperelasticPotential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Isotropic Tensor Strong Monotonicity and Hyperelastic Potential Bridges

Dimension-generic equivalence between strong Hilbert-space matrix monotonicity of
`symmTensorMap f` on `{U : selfAdjoint _ | U.val.PosDef}` and strong vector monotonicity of `f` on
`PosOrthant n` (the strong-monotonicity part of Theorem 3.9), together with the hyperelastic
gradient corollaries connecting weak and strong Hilbert-space matrix monotonicity to positive
semidefiniteness and positive definiteness of `fderivMatrix f v`.

## Main declarations

- `Elasticity.isStrongHilbertMonotone_symmTensorMap_iff`:
  strong Hilbert–vector monotonicity equivalence for `symmTensorMap f`.
- `Elasticity.isHilbertMonotone_of_hasFDerivAt_dot`:
  hyperelastic potential characterization of weak Hilbert monotonicity.
- `Elasticity.isStrongHilbertMonotone_of_hasFDerivAt_dot`:
  hyperelastic potential characterization of strong Hilbert monotonicity.

## References

* Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
  *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat
  model and Rivlin's cube problem*, arXiv:2408.03821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity
noncomputable section

open Filter Function Matrix Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] Matrix.frobenius_normedStarGroup

local instance instContinuousSMulSelfAdjointStrongMono {n : ℕ} :
    ContinuousSMul ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  continuous_smul := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

/-! ### Strong Hilbert-Monotonicity Equivalence (Theorem 3.9, Strong Case) -/

section StrongEquivalence

private lemma single_one_apply_zero {n : ℕ} {a b r s : Fin n} (h : ¬(a = r ∧ b = s)) :
    Matrix.single a b (1 : ℝ) r s = 0 := by
  rw [Matrix.single_apply, ite_eq_right fun h' ↦ absurd h' h]

private lemma frobenius_inner_single_left {n : ℕ} (a b : Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ⟪Matrix.single a b (1 : ℝ), A⟫_ℝ = A a b := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_eq_single a
      (fun r _ hra ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [single_one_apply_zero (fun ⟨h, _⟩ ↦ hra h.symm), zero_mul])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b
      (fun s _ hsb ↦ by rw [single_one_apply_zero (fun ⟨_, h⟩ ↦ hsb h.symm), zero_mul])
      (fun hb ↦ absurd (Finset.mem_univ b) hb),
    Matrix.single_apply_same, one_mul]

private lemma frobenius_inner_diag_offDiag {n : ℕ} (a : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    ⟪(symmDiagCLM n a).val, (offDiagSymm i j).val⟫_ℝ = 0 := by
  rw [real_inner_comm, coe_offDiagSymm, coe_symmDiagCLM, inner_add_left,
    frobenius_inner_single_left, frobenius_inner_single_left,
    Matrix.diagonal_apply_ne _ hij.ne, Matrix.diagonal_apply_ne _ hij.ne', add_zero]

private lemma frobenius_inner_offDiag_offDiag {n : ℕ}
    {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    ⟪(offDiagSymm i j).val, (offDiagSymm k l).val⟫_ℝ =
      if (i, j) = (k, l) then 2 else 0 := by
  rw [coe_offDiagSymm, coe_offDiagSymm, inner_add_left,
    frobenius_inner_single_left, frobenius_inner_single_left,
    Matrix.add_apply, Matrix.add_apply]
  by_cases heq : (i, j) = (k, l)
  · cases heq
    rw [ite_eq_left rfl, Matrix.single_apply_same, Matrix.single_apply_same,
      single_one_apply_zero (fun ⟨h1, _⟩ ↦ hij.ne h1.symm),
      single_one_apply_zero (fun ⟨h1, _⟩ ↦ hij.ne h1)]
    norm_num
  · rw [ite_eq_right heq,
      single_one_apply_zero (fun ⟨h1, h2⟩ ↦ heq (Prod.ext h1.symm h2.symm)),
      single_one_apply_zero (fun ⟨h1, h2⟩ ↦ lt_asymm hij (h1 ▸ h2 ▸ hkl)),
      single_one_apply_zero (fun ⟨h1, h2⟩ ↦ lt_asymm hkl (h1 ▸ h2 ▸ hij)),
      single_one_apply_zero (fun ⟨h1, h2⟩ ↦ heq (Prod.ext h2.symm h1.symm))]
    norm_num

/-- **Theorem 3.9 (Strong Hilbert-monotonicity equivalence)**: if `f` is permutation-symmetric
on `PosOrthant n` and `symmTensorMap f` is of class $C^1$ on `{U : selfAdjoint _ | U.val.PosDef}`,
then `symmTensorMap f` is strongly Hilbert-monotone if and only if `f` is strongly
vector-monotone on `PosOrthant n`. -/
theorem isStrongHilbertMonotone_symmTensorMap_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hcont : ContDiffOn ℝ 1 (symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef}) :
    IsStrongHilbertMonotone (symmTensorMap f) ↔ IsStrongVectorMonotone f := by
  have hf_cd : ContDiffOn ℝ 1 f (PosOrthant n) := contDiffOn_of_contDiffOn_symmTensorMap hf_symm
    (fun _ _ hv _ ↦ hv _) (fun _ hv ↦ Matrix.posDef_diagonal_iff.mpr hv) hcont
  rw [isStrongHilbertMonotone_iff, isStrongVectorMonotone_iff, and_iff_right hcont,
    and_iff_right hf_cd]
  constructor
  · intro hS v hv h hh
    have hdiag_pd : (symmDiagCLM n v).val.PosDef := Matrix.posDef_diagonal_iff.mpr hv
    have hH_ne : symmDiagCLM n h ≠ 0 := fun h0 ↦ hh <| by
      ext i; simpa using congrFun (congrFun (congrArg Subtype.val h0) i) i
    have hf_diff : DifferentiableAt ℝ f v :=
      (hf_cd.differentiableOn one_ne_zero).differentiableAt ((isOpen_posOrthant n).mem_nhds hv)
    have hS_diff : DifferentiableAt ℝ (symmTensorMap f) (symmDiagCLM n v) :=
      (hcont.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_selfAdjoint_posDef n).mem_nhds hdiag_pd)
    have hpos := hS hdiag_pd hH_ne
    rwa [fderiv_symmTensorMap_diag_of_mem_nhds hf_symm (fun _ _ hw _ ↦ hw _)
        ((isOpen_posOrthant n).mem_nhds hv) hf_diff hS_diff h,
      coe_symmDiagCLM, coe_symmDiagCLM, frobenius_inner_diagonal] at hpos
  · intro hf_deriv U hU H hH
    have hf_strong : IsStrongVectorMonotone f :=
      isStrongVectorMonotone_iff.mpr ⟨hf_cd, hf_deriv⟩
    have hf_strict : IsStrictVectorMonotone f := hf_strong.isStrictVectorMonotone
    set hUH : U.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr U.property
    let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
    have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
    let x₀ : Fin n → ℝ := hUH.eigenvalues
    have hx₀_pos : x₀ ∈ PosOrthant n := fun i ↦ hU.eigenvalues_pos i
    have hU_eq : symmConjCLE Q₀ hQ₀ (symmDiagCLM n x₀) = U :=
      Subtype.ext <| by simpa [Q₀, x₀] using (spectral_decomp_real hUH).symm
    have hev_Q : (symmTensorMap f) ∘ (symmConjCLE Q₀ hQ₀) =ᶠ[𝓝 (symmDiagCLM n x₀)]
        (symmConjCLE Q₀ hQ₀) ∘ (symmTensorMap f) := by
      filter_upwards [(isOpen_selfAdjoint_posDef n).mem_nhds
        (Matrix.posDef_diagonal_iff.mpr hx₀_pos)] with S hS
      apply Subtype.ext
      simp only [Function.comp_apply, coe_symmTensorMap, coe_symmConjCLE]
      exact isotropicTensorFun_conj_orthogonal hf_symm (fun _ _ hw _ ↦ hw _)
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property) (fun k ↦ hS.eigenvalues_pos k) hQ₀
    have hf_diff : DifferentiableAt ℝ f x₀ :=
      (hf_cd.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_posOrthant n).mem_nhds hx₀_pos)
    have hS_diff_D : DifferentiableAt ℝ (symmTensorMap f) (symmDiagCLM n x₀) :=
      (hcont.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_selfAdjoint_posDef n).mem_nhds (Matrix.posDef_diagonal_iff.mpr hx₀_pos))
    have hS_diff_U : DifferentiableAt ℝ (symmTensorMap f) U :=
      (hcont.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_selfAdjoint_posDef n).mem_nhds hU)
    have hF_at : HasFDerivAt (symmTensorMap f) (fderiv ℝ (symmTensorMap f) U)
        (symmConjCLE Q₀ hQ₀ (symmDiagCLM n x₀)) := by
      rw [hU_eq]; exact hS_diff_U.hasFDerivAt
    have hfderiv_U :
        (fderiv ℝ (symmTensorMap f) U).comp (symmConjCLE Q₀ hQ₀).toContinuousLinearMap =
          (symmConjCLE Q₀ hQ₀).toContinuousLinearMap.comp
            (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x₀)) :=
      (hF_at.comp (symmDiagCLM n x₀) (symmConjCLE Q₀ hQ₀).hasFDerivAt).unique
        (((symmConjCLE Q₀ hQ₀).hasFDerivAt.comp (symmDiagCLM n x₀)
          hS_diff_D.hasFDerivAt).congr_of_eventuallyEq hev_Q)
    let H₀ := (symmConjCLE Q₀ hQ₀).symm H
    have hH₀_ne : H₀ ≠ 0 := fun h0 ↦ hH <| by
      have := congrArg (symmConjCLE Q₀ hQ₀) h0; simpa [H₀] using this
    have hH_eq : symmConjCLE Q₀ hQ₀ H₀ = H := (symmConjCLE Q₀ hQ₀).apply_symm_apply H
    have hfderiv_H : fderiv ℝ (symmTensorMap f) U H =
        symmConjCLE Q₀ hQ₀ (fderiv ℝ (symmTensorMap f) (symmDiagCLM n x₀) H₀) := by
      have h1 := DFunLike.congr_fun hfderiv_U H₀
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hH_eq] at h1
      exact h1
    have hinner_red : ⟪(fderiv ℝ (symmTensorMap f) U H).val, H.val⟫_ℝ =
        ⟪(fderiv ℝ (symmTensorMap f) (symmDiagCLM n x₀) H₀).val, H₀.val⟫_ℝ := by
      rw [hfderiv_H, ← hH_eq]
      exact frobenius_inner_conj_orthogonal hQ₀ _ _
    rw [hinner_red]
    let L := fderiv ℝ (symmTensorMap f) (symmDiagCLM n x₀)
    let s := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hoff_pos : ∀ p ∈ s, ∃ c : ℝ, 0 < c ∧
        L (offDiagSymm p.1 p.2) = c • offDiagSymm p.1 p.2 := fun p hp ↦ by
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rcases eq_or_ne (x₀ p.1) (x₀ p.2) with hxeq | hxne
      · have hHeig : ∀ᶠ S : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) in 𝓝 (symmDiagCLM n x₀),
            (Matrix.isHermitian_iff_isSelfAdjoint.mpr S.property).eigenvalues ∈ PosOrthant n := by
          filter_upwards [(isOpen_selfAdjoint_posDef n).mem_nhds
            (Matrix.posDef_diagonal_iff.mpr hx₀_pos)] with S hS k
          exact hS.eigenvalues_pos k
        obtain ⟨hw, hL⟩ := fderiv_symmTensorMap_offDiag_of_eq_of_mem_nhds hf_symm
          (fun _ _ hw _ ↦ hw _) ((isOpen_posOrthant n).mem_nhds hx₀_pos)
          hf_diff hS_diff_D hHeig hp_lt.ne hxeq
        let δ : Fin n → ℝ := Pi.single p.1 1 - Pi.single p.2 1
        have hδ_ne : δ ≠ 0 := fun h0 ↦ by simpa [δ, hp_lt.ne.symm] using congrFun h0 p.1
        have hδ_dot : δ ⬝ᵥ δ = 2 := by
          simp [δ, dotProduct_sub, hp_lt.ne, hp_lt.ne.symm]; norm_num
        have hpos := hf_deriv hx₀_pos hδ_ne
        rw [hw, smul_dotProduct, hδ_dot, smul_eq_mul] at hpos
        exact ⟨_, by linarith, hL⟩
      · refine ⟨(f x₀ p.1 - f x₀ p.2) / (x₀ p.1 - x₀ p.2), ?_,
          fderiv_symmTensorMap_offDiag_of_ne_of_mem_nhds hf_symm (fun _ _ hw _ ↦ hw _)
            hx₀_pos hS_diff_D hp_lt.ne hxne⟩
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hflt := hf_symm.apply_lt_of_isStrictVectorMonotone hf_strict hx₀_pos hlt
          exact div_pos_of_neg_of_neg (sub_neg.mpr hflt) (sub_neg.mpr hlt)
        · have hfgt := hf_symm.apply_lt_of_isStrictVectorMonotone hf_strict hx₀_pos hgt
          exact div_pos (sub_pos.mpr hfgt) (sub_pos.mpr hgt)
    choose c hc_pos hc_eq using hoff_pos
    let d : Fin n → ℝ := fun i ↦ H₀.val i i
    let coeff : Fin n × Fin n → ℝ := fun p ↦ H₀.val p.1 p.2
    let cVal : Fin n × Fin n → ℝ := fun p ↦ if hp : p ∈ s then c p hp else 0
    have hcVal_pos : ∀ p ∈ s, 0 < cVal p := fun p hp ↦ by
      rw [show cVal p = c p hp from dite_eq_left hp]; exact hc_pos p hp
    have hLH₀ : L H₀ = symmDiagCLM n (fderiv ℝ f x₀ d) +
        ∑ p ∈ s, (coeff p * cVal p) • offDiagSymm p.1 p.2 := by
      conv_lhs => rw [symm_decomp_diag_offDiag H₀]
      rw [map_add, fderiv_symmTensorMap_diag_of_mem_nhds hf_symm (fun _ _ hw _ ↦ hw _)
          ((isOpen_posOrthant n).mem_nhds hx₀_pos) hf_diff hS_diff_D d, map_sum]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [show cVal p = c p hp from dite_eq_left hp, map_smul, hc_eq p hp, smul_smul]
    have hcoe_sum : ∀ (g : Fin n × Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℝ)),
        (∑ p ∈ s, g p).val = ∑ p ∈ s, (g p).val := fun g ↦ map_sum (AddSubgroup.subtype _) g s
    have hH₀_val : H₀.val =
        (symmDiagCLM n d).val + ∑ p ∈ s, coeff p • (offDiagSymm p.1 p.2).val := by
      have h1 := congrArg Subtype.val (symm_decomp_diag_offDiag H₀)
      change H₀.val =
          (symmDiagCLM n d + ∑ p ∈ s, coeff p • offDiagSymm p.1 p.2).val at h1
      rw [AddSubgroup.coe_add, hcoe_sum] at h1
      refine h1.trans (congrArg _ (Finset.sum_congr rfl fun p _ ↦ rfl))
    have hLH₀_val : (L H₀).val =
        (symmDiagCLM n (fderiv ℝ f x₀ d)).val +
          ∑ p ∈ s, (coeff p * cVal p) • (offDiagSymm p.1 p.2).val := by
      have h1 := congrArg Subtype.val hLH₀
      rw [AddSubgroup.coe_add, hcoe_sum] at h1
      refine h1.trans (congrArg _ (Finset.sum_congr rfl fun p _ ↦ rfl))
    have hL_inner : ⟪(L H₀).val, H₀.val⟫_ℝ =
        (fderiv ℝ f x₀ d) ⬝ᵥ d + ∑ p ∈ s, 2 * cVal p * (coeff p) ^ 2 := by
      have h12 : ⟪(symmDiagCLM n (fderiv ℝ f x₀ d)).val,
          ∑ p ∈ s, coeff p • (offDiagSymm p.1 p.2).val⟫_ℝ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun p hp ↦ by
          rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
            real_inner_comm,
            frobenius_inner_diag_offDiag _ (Finset.mem_filter.mp hp).2, mul_zero]
      have h21 : ⟪∑ p ∈ s, (coeff p * cVal p) • (offDiagSymm p.1 p.2).val,
          (symmDiagCLM n d).val⟫_ℝ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun p hp ↦ by
          rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
            frobenius_inner_diag_offDiag _ (Finset.mem_filter.mp hp).2, mul_zero]
      have h22 : ⟪∑ p ∈ s, (coeff p * cVal p) • (offDiagSymm p.1 p.2).val,
          ∑ q ∈ s, coeff q • (offDiagSymm q.1 q.2).val⟫_ℝ =
          ∑ p ∈ s, 2 * cVal p * (coeff p) ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [inner_sum, Finset.sum_eq_single p]
        · rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
            Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
            frobenius_inner_offDiag_offDiag (Finset.mem_filter.mp hp).2
              (Finset.mem_filter.mp hp).2]
          simp only [↓reduceIte]; ring
        · intro q hq hqp
          rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
            Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
            frobenius_inner_offDiag_offDiag (Finset.mem_filter.mp hp).2
              (Finset.mem_filter.mp hq).2]
          simp only [Ne.symm hqp, ↓reduceIte, mul_zero]
        · intro hp'; exact absurd hp hp'
      rw [hLH₀_val, hH₀_val, inner_add_left, inner_add_right, inner_add_right,
        h12, h21, h22, coe_symmDiagCLM, coe_symmDiagCLM, frobenius_inner_diagonal,
        add_zero, zero_add]
    rw [hL_inner]
    have hd_nonneg : 0 ≤ (fderiv ℝ f x₀ d) ⬝ᵥ d := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · exact (hf_deriv hx₀_pos hd0).le
    have hoff_nonneg : ∀ p ∈ s, 0 ≤ 2 * cVal p * (coeff p) ^ 2 := fun p hp ↦
      mul_nonneg (mul_nonneg (by norm_num) (hcVal_pos p hp).le) (sq_nonneg _)
    by_cases hd0 : d = 0
    · have hd_val : (fun i ↦ H₀.val i i) = 0 := hd0
      have hex_off : ∃ p ∈ s, coeff p ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hH₀_ne
        rw [symm_decomp_diag_offDiag H₀, hd_val, map_zero, zero_add]
        exact Finset.sum_eq_zero fun p hp ↦ by
          change coeff p • offDiagSymm p.1 p.2 = 0
          rw [hall p hp, zero_smul]
      obtain ⟨p₀, hp₀, hHp₀⟩ := hex_off
      have hterm_pos : 0 < 2 * cVal p₀ * (coeff p₀) ^ 2 :=
        mul_pos (mul_pos (by norm_num) (hcVal_pos p₀ hp₀)) (sq_pos_of_ne_zero hHp₀)
      have hsum_pos : 0 < ∑ p ∈ s, 2 * cVal p * (coeff p) ^ 2 :=
        Finset.sum_pos' hoff_nonneg ⟨p₀, hp₀, hterm_pos⟩
      linarith
    · have hd_pos : 0 < (fderiv ℝ f x₀ d) ⬝ᵥ d := hf_deriv hx₀_pos hd0
      have hsum_nn : 0 ≤ ∑ p ∈ s, 2 * cVal p * (coeff p) ^ 2 :=
        Finset.sum_nonneg hoff_nonneg
      linarith

/-- Hyperelastic potential equivalence for weak Hilbert-monotonicity: when `f` is the
permutation-symmetric gradient of a $C^2$ potential `g` on `PosOrthant n`, `isotropicTensorFun f`
is Hilbert-monotone on `PosDefMatrix n` if and only if `fderivMatrix f v` is positive semidefinite
for all `v ∈ PosOrthant n`. -/
theorem isHilbertMonotone_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    IsHilbertMonotone (isotropicTensorFun f) ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosSemidef :=
  (isHilbertMonotone_isotropicTensorFun_iff hf_symm).trans
    (isVectorMonotone_iff_posSemidef_of_hasFDerivAt_dot hg hf_grad)

/-- Hyperelastic potential equivalence for strong Hilbert-monotonicity: when `f` is the
permutation-symmetric gradient of a $C^2$ potential `g` on `PosOrthant n` and `symmTensorMap f`
is $C^1$ on `{U : selfAdjoint _ | U.val.PosDef}`, `symmTensorMap f` is strongly Hilbert-monotone
if and only if `fderivMatrix f v` is positive definite for all `v ∈ PosOrthant n`. -/
theorem isStrongHilbertMonotone_of_hasFDerivAt_dot {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hcont : ContDiffOn ℝ 1 (symmTensorMap f)
      {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef})
    (hg : ContDiffOn ℝ 2 g (PosOrthant n))
    (hf_grad : ∀ v ∈ PosOrthant n, ∀ h : Fin n → ℝ, fderiv ℝ g v h = f v ⬝ᵥ h) :
    IsStrongHilbertMonotone (symmTensorMap f) ↔ ∀ v ∈ PosOrthant n, (fderivMatrix f v).PosDef :=
  (isStrongHilbertMonotone_symmTensorMap_iff hf_symm hcont).trans
    (isStrongVectorMonotone_iff_posDef_of_hasFDerivAt_dot hg hf_grad)

end StrongEquivalence

end
end Elasticity
