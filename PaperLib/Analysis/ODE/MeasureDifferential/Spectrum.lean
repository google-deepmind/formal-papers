/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MeasureDifferential.VariationalForm

import PaperLib.Analysis.Spectral.FormPerturbation

/-!
# Spectral Theory of Second-Order Linear MDEs on `[a, b]`

Dirichlet spectral theory for the measure differential eigenvalue problem
`d y• + λ y dt + y dμ = 0` on `[a, b]` (`y(a) = y(b) = 0`, `μ : RadonSignedMeasure (Icc a b)`):

1. **Courant–Fischer eigenvalues & eigenbasis**: `ODE.mdeEigenvalue`,
   `ODE.mdeEigenvalue_def`, `ODE.mdeEigenvalue_courantFischerSet_nonempty`,
   `ODE.mdeEigenvalue_bddBelow`, `ODE.exists_mdeEigenbasis`, `ODE.mdeEigenvalue_monotone`,
   `ODE.tendsto_mdeEigenvalue_atTop`.
2. **Simplicity, Rayleigh minimum, and Ky Fan 2-sum**: `ODE.mde_eigenspace_le_span`,
   `ODE.finrank_genEigenspace_mde_le_one`, `ODE.mdeEigenvalue_strictMono`,
   `ODE.mdeEigenvalue_zero_mul_le_sturmForm`, `ODE.mdeEigenvalue_zero_le_sturmForm`,
   `ODE.sturmForm_eq_mdeEigenvalue_zero_iff`, `ODE.mdeEigenvalue_zero_add_one_le`,
   `ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq`.

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ODE

section CourantFischerSpectrum

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The `m`-th (0-indexed) Dirichlet eigenvalue of `d y• + λ y dt + y dμ = 0` on `[a, b]`,
defined via Courant–Fischer min-max on `H₀¹(a, b)`. -/
def mdeEigenvalue (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (m : ℕ) : ℝ :=
  (sturmFormL hab μ).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m

/-- Definitional unfolding of `ODE.mdeEigenvalue`. -/
theorem mdeEigenvalue_def (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (m : ℕ) :
    mdeEigenvalue hab μ m =
      (sturmFormL hab μ).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m :=
  (rfl)

private lemma bilinForm_add_smul_eq (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (C : ℝ) :
    (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))).toBilinForm =
      (sturmFormL hab μ).toBilinForm + C • (l2FormL (a := a) (b := b)).toBilinForm := by
  ext u v; simp

private lemma sturmFormL_add_smul_apply (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (C : ℝ)
    (x y : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) x y =
      sturmFormL hab μ x y + C * ⟪TauCeti.W1p0.valueL x, TauCeti.W1p0.valueL y⟫_ℝ := by
  simp only [add_apply, smul_apply, smul_eq_mul, l2FormL_apply]

private lemma orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private lemma linearIndependent_of_orthonormal_image {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) {u v : V} (hu : ‖J u‖ = 1) (hv : ‖J v‖ = 1) (huv : ⟪J u, J v⟫_ℝ = 0) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ ![u, v] i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
  have hJc : c 0 • J u + c 1 • J v = 0 := by
    simpa only [map_add, map_smul, map_zero] using congrArg J hc
  have h0 : c 0 = 0 := by
    have h := congrArg (fun z ↦ ⟪J u, z⟫_ℝ) hJc
    simp only [inner_add_right, real_inner_smul_right, huv, mul_zero, add_zero, inner_zero_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h
    exact h
  have h1 : c 1 = 0 := by
    have h := congrArg (fun z ↦ ⟪J v, z⟫_ℝ) hJc
    rw [real_inner_comm] at huv
    simp only [inner_add_right, real_inner_smul_right, huv, mul_zero, zero_add, inner_zero_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at h
    exact h
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Nonemptiness of the `m`-th Courant–Fischer test-subspace set on `H₀¹(a, b)`. -/
theorem mdeEigenvalue_courantFischerSet_nonempty (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (m : ℕ) :
    ((sturmFormL hab μ).toBilinForm.courantFischerSet
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m).Nonempty := by
  obtain ⟨basis, _, eigvec, _, _, _, hval, _⟩ :=
    exists_shifted_hilbertBasis_nat_mde hab μ (C := (‖μ‖ + 1) * ‖μ‖ / 2 + 1) le_rfl
  let e : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun i ↦ eigvec i.val
  have hortho : ∀ i j : Fin (m + 1),
      (l2FormL (a := a) (b := b)).toBilinForm (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    rw [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply]
    dsimp only [e]
    rw [hval i.val, hval j.val, orthonormal_inner_eq_ite basis.orthonormal i.val j.val]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  have hli := LinearMap.BilinForm.linearIndependent_of_b_orthonormal
    (l2FormL (a := a) (b := b)).toBilinForm hortho
  let W : Submodule ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    Submodule.span ℝ (Set.range e)
  exact ⟨_, W, ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range e),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩

/-- Lower boundedness of the `m`-th Courant–Fischer set on `H₀¹(a, b)`. -/
theorem mdeEigenvalue_bddBelow (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (m : ℕ) :
    BddBelow ((sturmFormL hab μ).toBilinForm.courantFischerSet
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m) := by
  let C : ℝ := (‖μ‖ + 1) * ‖μ‖ / 2 + 1
  let BC := sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hBC_nn : BC.toBilinForm.IsNonnegOn ⊤ := fun u _ ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl u)
  refine ⟨-C, ?_⟩
  rintro _ ⟨W, ⟨_, _, hDim⟩, rfl⟩
  have hpos_dim : 0 < Module.finrank ℝ W := by
    rw [hDim]
    exact Nat.succ_pos m
  have hsup := LinearMap.BilinForm.subspaceRayleighSup_add_smul
    (a := (sturmFormL hab μ).toBilinForm) (b := (l2FormL (a := a) (b := b)).toBilinForm)
    (W := W) (isPosDefOn_l2FormL a b |>.mono le_top) hpos_dim C
  rw [← bilinForm_add_smul_eq] at hsup
  obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos hpos_dim
  have hmem_nn :
      0 ≤ BC.toBilinForm.subspaceRayleighSup (l2FormL (a := a) (b := b)).toBilinForm W :=
    le_trans (div_nonneg (hBC_nn u trivial) ((isPosDefOn_l2FormL a b) u trivial hune).le)
      (LinearMap.BilinForm.le_subspaceRayleighSup_of_mem (isPosDefOn_l2FormL a b |>.mono le_top)
        huW hune)
  linarith

private lemma gram_partial_sum_le {ι V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J_M : V →L[ℝ] M}
    {g : ι → M} (hg : Orthonormal ℝ g) {κ : ι → ℝ} {w : ι → V}
    (hJw : ∀ r, J_M (w r) = g r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ)
    (S : Finset ι) (v : V) :
    ∑ r ∈ S, κ r * (⟪g r, J_M v⟫_ℝ) ^ 2 ≤ B v v := by
  classical
  let c : ι → ℝ := fun r ↦ ⟪g r, J_M v⟫_ℝ
  let s : V := ∑ r ∈ S, c r • w r
  have hBww (r₁ r₂ : ι) : B (w r₁) (w r₂) = if r₁ = r₂ then κ r₁ else 0 := by
    rw [heig r₁ (w r₂), hJw r₁, hJw r₂, orthonormal_inner_eq_ite hg r₁ r₂]
    split_ifs <;> ring
  have hBsv : B s v = ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm s v = _
    simp only [s, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, heig r v, hJw r]; ring
  have hBvs : B v s = ∑ r ∈ S, κ r * (c r) ^ 2 := by rw [hsymm v s, hBsv]
  have hBss : B s s = ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm s s = _
    simp only [s, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hinner : (∑ x ∈ S, c x * B.toBilinForm (w x) (w r)) = c r * κ r := by
      simp only [ContinuousLinearMap.toBilinForm_apply, hBww]
      rw [Finset.sum_eq_single r (fun x _ hxr ↦ by simp [hxr]) (fun h ↦ (h hr).elim)]
      simp
    rw [hinner]; ring
  have hexp : B (v - s) (v - s) = B v v - ∑ r ∈ S, κ r * (c r) ^ 2 := by
    change B.toBilinForm (v - s) (v - s) = _
    simp only [map_sub, LinearMap.sub_apply]
    change B v v - B s v - (B v s - B s s) = _
    rw [hBsv, hBvs, hBss]; ring
  linarith [hB_nonneg (v - s)]

private lemma bessel_lower_bound_nat {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J_M : V →L[ℝ] M}
    (basis : HilbertBasis ℕ ℝ M) {κ : ℕ → ℝ} {w : ℕ → V}
    (hmono : Monotone κ) (hJw : ∀ r, J_M (w r) = basis r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J_M (w r), J_M v⟫_ℝ)
    {m : ℕ} {v : V} (hortho : ∀ r < m, ⟪J_M (w r), J_M v⟫_ℝ = 0) :
    κ m * ‖J_M v‖ ^ 2 ≤ B v v := by
  have hpartial (N : ℕ) : κ m * ∑ r ∈ Finset.range N, (basis.repr (J_M v) r) ^ 2 ≤ B v v := by
    have hgram := gram_partial_sum_le hB_nonneg hsymm basis.orthonormal hJw heig (Finset.range N) v
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hgram
    rw [basis.repr_apply_apply (J_M v) r]
    by_cases hrm : r < m
    · have hcr : ⟪basis r, J_M v⟫_ℝ = 0 := by rw [← hJw r, hortho r hrm]
      simp [hcr]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hrm)) (sq_nonneg _)
  have hparseval : HasSum (fun r : ℕ ↦ (basis.repr (J_M v) r) ^ 2) (‖J_M v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr (J_M v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun r ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (κ m)) (Eventually.of_forall hpartial)

private lemma abstract_shifted_eigenbasis_to_courantFischer {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A I B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] M) (C : ℝ)
    (hI_apply : ∀ u v : V, I u v = ⟪J u, J v⟫_ℝ)
    (hI_pos : ∀ u : V, u ≠ 0 → 0 < I u u)
    (hB_apply : ∀ u v : V, B u v = A u v + C * ⟪J u, J v⟫_ℝ)
    (hB_nn : ∀ u : V, 0 ≤ B u u) (hB_symm : ∀ u v : V, B u v = B v u)
    (basis : HilbertBasis ℕ ℝ M) (eigval : ℕ → ℝ) (eigvec : ℕ → V)
    (hmono : Monotone eigval) (htop : Tendsto eigval atTop atTop)
    (hval : ∀ n, J (eigvec n) = basis n)
    (heig_B : ∀ r v, B (eigvec r) v = eigval r * ⟪J (eigvec r), J v⟫_ℝ)
    (hshift : ∀ m : ℕ,
      A.toBilinForm.courantFischer I.toBilinForm ⊤ m + C =
        B.toBilinForm.courantFischer I.toBilinForm ⊤ m) :
    (∀ (n : ℕ) (v : V), A (eigvec n) v =
      A.toBilinForm.courantFischer I.toBilinForm ⊤ n * ⟪J (eigvec n), J v⟫_ℝ) ∧
    Monotone (fun n ↦ A.toBilinForm.courantFischer I.toBilinForm ⊤ n) ∧
    Tendsto (fun n ↦ A.toBilinForm.courantFischer I.toBilinForm ⊤ n) atTop atTop := by
  have hI_posDef : I.toBilinForm.IsPosDefOn ⊤ := fun u _ hu ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply]
    exact hI_pos u hu
  have hmatch : ∀ m : ℕ, A.toBilinForm.courantFischer I.toBilinForm ⊤ m + C = eigval m := by
    intro m
    rw [hshift m]
    refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
      hI_posDef (e := fun i : Fin (m + 1) ↦ eigvec i.val)
      (μ := fun i : Fin (m + 1) ↦ eigval i.val) (fun i j hij ↦ hmono hij)
      (fun i ↦ ⟨trivial, fun v _ ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          hI_apply]
        exact heig_B i.val v⟩)
      (fun i j ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, hI_apply, hval i.val, hval j.val,
          orthonormal_inner_eq_ite basis.orthonormal i.val j.val]
        by_cases h : i = j
        · subst h; simp
        · have hne : i.val ≠ j.val := fun heq ↦ h (Fin.ext heq)
          simp [h, hne])
      fun v _ hortho ↦ ?_
    have hlow := bessel_lower_bound_nat hB_nn hB_symm basis hmono hval heig_B
      (m := m) (v := v) fun r hr ↦ by
        have h := hortho ⟨r, hr⟩
        rw [ContinuousLinearMap.toBilinForm_apply, hI_apply] at h
        exact h
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      hI_apply, real_inner_self_eq_norm_sq]
    exact hlow
  have hmeq : ∀ m : ℕ, A.toBilinForm.courantFischer I.toBilinForm ⊤ m = eigval m - C :=
    fun m ↦ eq_sub_of_add_eq (hmatch m)
  refine ⟨fun n v ↦ ?_,
    fun m n hmn ↦ by dsimp only; rw [hmeq m, hmeq n]; exact sub_le_sub_right (hmono hmn) C, ?_⟩
  · have h := heig_B n v
    rw [hB_apply, ← hmatch n, add_mul] at h
    exact add_right_cancel h
  · have hsub : Tendsto (fun m ↦ eigval m - C) atTop atTop := htop.atTop_add tendsto_const_nhds
    exact hsub.congr fun m ↦ (hmeq m).symm

private lemma sturmFormL_courantFischer_add_smul (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (C : ℝ) (m : ℕ) :
    ((sturmFormL hab μ + C • (l2FormL (a := a) (b := b))).toBilinForm).courantFischer
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m =
      (sturmFormL hab μ).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m + C := by
  have hs := LinearMap.BilinForm.courantFischer_add_smul
    (a := (sturmFormL hab μ).toBilinForm) (k := m) C (isPosDefOn_l2FormL a b)
    (mdeEigenvalue_courantFischerSet_nonempty hab μ m) (mdeEigenvalue_bddBelow hab μ m)
  rw [bilinForm_add_smul_eq]
  exact hs

private lemma sturmFormL_add_smul_symm (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (C : ℝ)
    (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u v =
      (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) v u := by
  calc (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u v
      = sturmFormL hab μ u v + C * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ :=
        sturmFormL_add_smul_apply hab μ C u v
    _ = sturmForm hab μ u v + C * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := by
        rw [sturmFormL_apply hab μ u v]
    _ = sturmForm hab μ v u + C * ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL u⟫_ℝ := by
        rw [sturmForm_symm hab μ u v, real_inner_comm]
    _ = sturmFormL hab μ v u + C * ⟪TauCeti.W1p0.valueL v, TauCeti.W1p0.valueL u⟫_ℝ := by
        rw [sturmFormL_apply hab μ v u]
    _ = (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) v u :=
        (sturmFormL_add_smul_apply hab μ C v u).symm

private lemma sturmFormL_add_smul_eig (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (C lam : ℝ)
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (heq : ∀ v, sturmForm hab μ u v +
      C * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ =
      lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ)
    (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u v =
      lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := by
  rw [sturmFormL_add_smul_apply hab μ C u v, sturmFormL_apply hab μ u v]
  exact heq v

/-- Existence of a complete `L²`-orthonormal Hilbert eigenbasis of `H₀¹(a, b)` realizing the
Courant–Fischer eigenvalues `ODE.mdeEigenvalue hab μ m → +∞`. -/
theorem exists_mdeEigenbasis (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
      (eigvec : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (∀ n, TauCeti.W1p0.valueL (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
        sturmForm hab μ (eigvec n) v =
          mdeEigenvalue hab μ n * ⟪TauCeti.W1p0.valueL (eigvec n), TauCeti.W1p0.valueL v⟫_ℝ) ∧
      Monotone (mdeEigenvalue hab μ) ∧ Tendsto (mdeEigenvalue hab μ) atTop atTop := by
  let C : ℝ := (‖μ‖ + 1) * ‖μ‖ / 2 + 1
  obtain ⟨basis, eigval, eigvec, _, hmono, htop, hval, heq⟩ :=
    exists_shifted_hilbertBasis_nat_mde hab μ (C := C) le_rfl
  have hBC_nn : ∀ u, 0 ≤ (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))) u u := fun u ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl u)
  have hshift : ∀ m : ℕ,
      (sturmFormL hab μ).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m +
        C = ((sturmFormL hab μ + C • (l2FormL (a := a) (b := b))).toBilinForm).courantFischer
          (l2FormL (a := a) (b := b)).toBilinForm ⊤ m :=
    fun m ↦ (sturmFormL_courantFischer_add_smul hab μ C m).symm
  have hI_pos : ∀ u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      u ≠ 0 → 0 < (l2FormL (a := a) (b := b)) u u := fun u hu ↦ by
    rw [l2FormL_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero fun h0 ↦
      hu (valueL_h10_injective ((norm_eq_zero.1 h0).trans (map_zero _).symm))
  obtain ⟨heig_abs, hmono_abs, htop_abs⟩ :=
    abstract_shifted_eigenbasis_to_courantFischer
      (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
      (sturmFormL hab μ) (l2FormL (a := a) (b := b))
      (sturmFormL hab μ + C • (l2FormL (a := a) (b := b)))
      TauCeti.W1p0.valueL C (fun _ _ ↦ l2FormL_apply _ _) hI_pos
      (sturmFormL_add_smul_apply hab μ C)
      hBC_nn (sturmFormL_add_smul_symm hab μ C) basis eigval eigvec hmono htop hval
      (fun r v ↦ sturmFormL_add_smul_eig hab μ C (eigval r) (heq r) v) hshift
  refine ⟨basis, eigvec, hval, fun n v ↦ ?_, hmono_abs, htop_abs⟩
  rw [← sturmFormL_apply, mdeEigenvalue_def]
  exact heig_abs n v

/-- Nondecreasing monotonicity of the MDE Dirichlet eigenvalues `m ↦ mdeEigenvalue hab μ m`. -/
theorem mdeEigenvalue_monotone (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    Monotone (mdeEigenvalue hab μ) :=
  (exists_mdeEigenbasis hab μ).choose_spec.choose_spec.2.2.1

/-- Divergence of the MDE Dirichlet eigenvalues: `mdeEigenvalue hab μ m → +∞` as `m → ∞`. -/
theorem tendsto_mdeEigenvalue_atTop (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    Tendsto (mdeEigenvalue hab μ) atTop atTop :=
  (exists_mdeEigenbasis hab μ).choose_spec.choose_spec.2.2.2

end CourantFischerSpectrum

section SimplicityAndKyFan

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Any two weak solutions of `sturmForm hab μ u v = lam * ⟪valueL u, valueL v⟫` are linearly
dependent: every eigenspace is contained in the span of any nonzero member. -/
theorem mde_eigenspace_le_span (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (lam : ℝ)
    {u₀ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu₀ : u₀ ≠ 0)
    (hu₀_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u₀ v = lam * ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ)
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v = lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    u ∈ Submodule.span ℝ {u₀} := by
  obtain ⟨z₀, dy₀, hsol₀, _, hnz₀⟩ := (sturmForm_eigenvalue_iff_isMeasureDiffEqSol hab μ lam u₀).1
    hu₀_eq
  obtain ⟨z, dy, hsol, _, _⟩ := (sturmForm_eigenvalue_iff_isMeasureDiffEqSol hab μ lam u).1 hu_eq
  have hz₀_ne : z₀ ≠ 0 := hnz₀.1 hu₀
  let hcomb := (hsol.smul z₀).sub (hsol₀.smul z)
  have hzero := eqOn_zero_of_isMeasureDiffEqSol_zero_at hab.le
    (hcomb.congr (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hab.le)
    (left_mem_Icc.2 hab.le)
    (by
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
      have h1 : h10RepL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := h10RepL_left hab u
      have h2 : h10RepL hab u₀ ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := h10RepL_left hab u₀
      change z₀ * h10RepL hab u ⟨a, left_mem_Icc.2 hab.le⟩ -
        z * h10RepL hab u₀ ⟨a, left_mem_Icc.2 hab.le⟩ = 0
      rw [h1, h2]; ring)
    (by simp [hsol.dy_left, hsol₀.dy_left]; ring)
  have hdep : z₀ • u - z • u₀ = 0 := h10RepL_injective hab (ContinuousMap.ext fun t ↦ by
    have hpt := hzero.1 t.property
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    rw [Set.projIcc_of_mem hab.le t.property] at hpt
    simp only [map_sub, map_smul, map_zero, sub_apply, smul_apply, zero_apply, smul_eq_mul]
    exact hpt)
  rw [Submodule.mem_span_singleton]
  refine ⟨z / z₀, ?_⟩
  have heq : z₀ • u = z • u₀ := sub_eq_zero.1 hdep
  calc (z / z₀) • u₀ = z₀⁻¹ • (z • u₀) := by rw [smul_smul]; ring_nf
    _ = z₀⁻¹ • (z₀ • u) := by rw [heq]
    _ = u := by rw [smul_smul, inv_mul_cancel₀ hz₀_ne, one_smul]

/-- Every generalized eigenspace of `ODE.sturmFormL hab μ` has dimension at most `1`. -/
theorem finrank_genEigenspace_mde_le_one (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (lam : ℝ) :
    Module.finrank ℝ ((sturmFormL hab μ).toBilinForm.genEigenspace
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ lam) ≤ 1 := by
  let E := (sturmFormL hab μ).toBilinForm.genEigenspace
    (l2FormL (a := a) (b := b)).toBilinForm ⊤ lam
  change Module.finrank ℝ E ≤ 1
  by_cases hbot : E = ⊥
  · rw [hbot, finrank_bot]; norm_num
  · obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := (Submodule.ne_bot_iff E).1 hbot
    have hle : E ≤ Submodule.span ℝ {u₀} := fun u hu ↦
      mde_eigenspace_le_span hab μ lam hu₀_ne
        (fun v ↦ by
          have h := hu₀_mem.2 v trivial
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
            sturmFormL_apply, l2FormL_apply] at h
          exact h)
        (fun v ↦ by
          have h := hu.2 v trivial
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
            sturmFormL_apply, l2FormL_apply] at h
          exact h)
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({u₀} : Set _)).trans (by simp))

/-- Strict monotonicity (simplicity) of MDE Dirichlet eigenvalues:
`mdeEigenvalue hab μ 0 < mdeEigenvalue hab μ 1 < ⋯`. -/
theorem mdeEigenvalue_strictMono (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    StrictMono (mdeEigenvalue hab μ) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  refine lt_of_le_of_ne (mdeEigenvalue_monotone hab μ (Nat.le_succ m)) ?_
  intro heq
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_mdeEigenbasis hab μ
  have heig_m : eigvec m ≠ 0 := fun h0 ↦ by
    have hn := basis.orthonormal.1 m
    rw [← hval m, h0, map_zero, norm_zero] at hn; norm_num at hn
  have hmem := mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ m) heig_m (heig m)
    (fun v ↦ by rw [heq]; exact heig (m + 1) v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h0 : ⟪TauCeti.W1p0.valueL (eigvec m), TauCeti.W1p0.valueL (eigvec (m + 1))⟫_ℝ = 0 := by
    rw [hval, hval]; exact basis.orthonormal.2 (Nat.ne_of_lt (Nat.lt_succ_self m))
  have h1 : ⟪TauCeti.W1p0.valueL (eigvec (m + 1)), TauCeti.W1p0.valueL (eigvec (m + 1))⟫_ℝ = 1 := by
    rw [hval, real_inner_self_eq_norm_sq, basis.orthonormal.1 (m + 1), one_pow]
  rw [← hc] at h0 h1
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h0 h1
  rw [h0, mul_zero] at h1
  norm_num at h1

/-- Rayleigh lower bound for the ground-state eigenvalue `mdeEigenvalue hab μ 0`. -/
theorem mdeEigenvalue_zero_mul_le_sturmForm (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    mdeEigenvalue hab μ 0 * ‖TauCeti.W1p0.valueL u‖ ^ 2 ≤ sturmForm hab μ u u := by
  by_cases hu : u = 0
  · subst hu
    rw [map_zero, norm_zero, sq, mul_zero, mul_zero, ← sturmFormL_apply hab μ 0 0, map_zero]
  have hpos := isPosDefOn_l2FormL a b u trivial hu
  rw [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply, real_inner_self_eq_norm_sq] at hpos
  have hray := LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient
    (a := (sturmFormL hab μ).toBilinForm) (b := (l2FormL (a := a) (b := b)).toBilinForm)
    trivial hu (mdeEigenvalue_bddBelow hab μ 0)
  rw [LinearMap.BilinForm.rayleighQuotient_def, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply, l2FormL_apply,
    real_inner_self_eq_norm_sq, le_div_iff₀ hpos] at hray
  exact hray

/-- Normalized Rayleigh lower bound `mdeEigenvalue hab μ 0 ≤ sturmForm hab μ u u` when
`‖valueL u‖ = 1`. -/
theorem mdeEigenvalue_zero_le_sturmForm (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : ‖TauCeti.W1p0.valueL u‖ = 1) :
    mdeEigenvalue hab μ 0 ≤ sturmForm hab μ u u := by
  simpa [hu] using mdeEigenvalue_zero_mul_le_sturmForm hab μ u

private lemma abstract_rayleigh_min_implies_eigenvector {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA_symm : ∀ x y : V, A x y = A y x)
    (J : V →L[ℝ] M) (lam₀ : ℝ) (hmin : ∀ w : V, lam₀ * ‖J w‖ ^ 2 ≤ A w w)
    {u : V} (hu : ‖J u‖ = 1) (heq : A u u = lam₀) (v : V) :
    A u v = lam₀ * ⟪J u, J v⟫_ℝ := by
  have hexp (t : ℝ) : A (u + t • v) (u + t • v) - lam₀ * ‖J (u + t • v)‖ ^ 2 =
      t ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) + 2 * t * (A u v - lam₀ * ⟪J u, J v⟫_ℝ) := by
    have hb1 : A (u + t • v) (u + t • v) =
        A u u + 2 * t * A u v + t ^ 2 * A v v := by
      have h2 : A.toBilinForm (u + t • v) (u + t • v) =
          A.toBilinForm u u + t * A.toBilinForm u v +
            t * (A.toBilinForm v u + t * A.toBilinForm v v) := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      simp only [ContinuousLinearMap.toBilinForm_apply] at h2
      rw [h2, hA_symm v u]; ring
    have hb2 : ‖J (u + t • v)‖ ^ 2 =
        ‖J u‖ ^ 2 + 2 * t * ⟪J u, J v⟫_ℝ + t ^ 2 * ‖J v‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        real_inner_smul_right, mul_pow, sq_abs]
      ring
    rw [hb1, hb2, heq, hu, one_pow]; ring
  let d := A u v - lam₀ * ⟪J u, J v⟫_ℝ
  let K := |A v v - lam₀ * ‖J v‖ ^ 2| + 1
  have hK : 0 < K := by positivity
  have hq0 : 0 ≤ (-d / K) ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) + 2 * (-d / K) * d := by
    have hq := sub_nonneg.2 (hmin (u + (-d / K) • v))
    rwa [hexp (-d / K)] at hq
  have hle : A v v - lam₀ * ‖J v‖ ^ 2 ≤ K :=
    le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
  have h1 : (-d / K) ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) + 2 * (-d / K) * d ≤ -(d ^ 2 / K) := by
    have hsq : (-d / K) ^ 2 = d ^ 2 / K ^ 2 := by rw [div_pow, neg_sq]
    have hmul : 2 * (-d / K) * d = -(2 * (d ^ 2 / K)) := by ring
    have hterm : d ^ 2 / K ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) ≤ d ^ 2 / K := by
      calc d ^ 2 / K ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2)
          ≤ d ^ 2 / K ^ 2 * K := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = d ^ 2 / K := by field_simp [hK.ne']
    calc (-d / K) ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) + 2 * (-d / K) * d
        = d ^ 2 / K ^ 2 * (A v v - lam₀ * ‖J v‖ ^ 2) + -(2 * (d ^ 2 / K)) := by rw [hsq, hmul]
      _ ≤ d ^ 2 / K + -(2 * (d ^ 2 / K)) := add_le_add hterm le_rfl
      _ = -(d ^ 2 / K) := by ring
  have hd2_div : d ^ 2 / K ≤ 0 := neg_nonneg.1 (hq0.trans h1)
  have hd2 : d ^ 2 ≤ 0 := by
    have hm := mul_nonpos_of_nonpos_of_nonneg hd2_div hK.le
    rwa [div_mul_cancel₀ _ hK.ne'] at hm
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hd2 (sq_nonneg d)))

/-- Attainment of the ground-state Rayleigh minimum characterizes the `0`-th eigenspace. -/
theorem sturmForm_eq_mdeEigenvalue_zero_iff (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : ‖TauCeti.W1p0.valueL u‖ = 1) :
    sturmForm hab μ u u = mdeEigenvalue hab μ 0 ↔
      ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        sturmForm hab μ u v =
          mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ := by
  constructor
  · intro heq v
    rw [← sturmFormL_apply] at heq ⊢
    exact abstract_rayleigh_min_implies_eigenvector
      (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
      (sturmFormL hab μ)
      (fun x y ↦ by rw [sturmFormL_apply, sturmFormL_apply]; exact sturmForm_symm hab μ x y)
      TauCeti.W1p0.valueL (mdeEigenvalue hab μ 0)
      (fun w ↦ by
        rw [sturmFormL_apply]
        exact mdeEigenvalue_zero_mul_le_sturmForm hab μ w)
      hu heq v
  · intro hv
    simpa [hu, real_inner_self_eq_norm_sq] using hv u

private lemma abstract_orthonormal_two_hasSum_proj {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] (basis : HilbertBasis ℕ ℝ M)
    {f g : M} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℝ = 0) :
    let w : ℕ → ℝ := fun r ↦ ⟪basis r, f⟫_ℝ ^ 2 + ⟪basis r, g⟫_ℝ ^ 2
    (∀ r, 0 ≤ w r ∧ w r ≤ 1) ∧ HasSum w 2 ∧ ∀ N : ℕ, ∑ r ∈ Finset.range N, w r ≤ 2 := by
  intro w
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw_le_one : ∀ r, w r ≤ 1 := fun r ↦ by
    let v : M := ⟪basis r, f⟫_ℝ • f + ⟪basis r, g⟫_ℝ • g
    have hv_norm : ‖v‖ ^ 2 = w r := by
      dsimp only [v, w]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, hfg, mul_zero, mul_zero, hf, hg,
        mul_one, mul_one, sq_abs, sq_abs]
      ring
    have hv_inner : ⟪v, basis r⟫_ℝ = w r := by
      dsimp only [v, w]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm f (basis r), real_inner_comm g (basis r)]
      ring
    have hcs : w r ≤ ‖v‖ := by
      calc w r = ⟪v, basis r⟫_ℝ := hv_inner.symm
        _ ≤ ‖v‖ * ‖basis r‖ := real_inner_le_norm v (basis r)
        _ = ‖v‖ := by rw [basis.orthonormal.1 r, mul_one]
    have hsq : w r ^ 2 ≤ w r := by
      calc w r ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (hw_nn r) hcs 2
        _ = w r := hv_norm
    nlinarith [hw_nn r]
  have hsum_f : HasSum (fun r : ℕ ↦ ⟪basis r, f⟫_ℝ ^ 2) 1 := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr f)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map, hf, one_pow] at h
    exact h.congr_fun fun r ↦ by simp [basis.repr_apply_apply f r, Real.norm_eq_abs, sq_abs]
  have hsum_g : HasSum (fun r : ℕ ↦ ⟪basis r, g⟫_ℝ ^ 2) 1 := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr g)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map, hg, one_pow] at h
    exact h.congr_fun fun r ↦ by simp [basis.repr_apply_apply g r, Real.norm_eq_abs, sq_abs]
  have hw_sum : HasSum w 2 := by
    simpa only [w, one_add_one_eq_two] using hsum_f.add hsum_g
  exact ⟨fun r ↦ ⟨hw_nn r, hw_le_one r⟩, hw_sum,
    fun N ↦ (hw_sum.summable.sum_le_tsum (Finset.range N) fun r _ ↦ hw_nn r).trans_eq
      hw_sum.tsum_eq⟩

private lemma kyFan_two_identity {C : ℝ} {lam w : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) :
    ((lam 0 + C) + (lam 1 + C)) + (lam 1 - lam 0) * (1 - w 0) +
        ∑ r ∈ Finset.Ico 2 N, (lam r - lam 1) * w r =
      ∑ r ∈ Finset.range N, (lam r + C) * w r +
        (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r) := by
  have hsplit : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 N) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Ico 2 N := by simp
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not,
    Finset.sum_insert h0_not, Finset.sum_insert h1_not]
  have hIco : ∑ r ∈ Finset.Ico 2 N, (lam r - lam 1) * w r =
      ∑ r ∈ Finset.Ico 2 N, (lam r + C) * w r -
        (lam 1 + C) * ∑ r ∈ Finset.Ico 2 N, w r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hIco]; ring

private lemma abstract_kyFan_two_le {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] M) (C : ℝ)
    (hA_symm : ∀ x y : V, A x y = A y x)
    (hB_apply : ∀ x y : V, B x y = A x y + C * ⟪J x, J y⟫_ℝ)
    (hB_nn : ∀ x : V, 0 ≤ B x x)
    (basis : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (eigvec : ℕ → V)
    (hmono : Monotone lam) (hval : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ r x, A (eigvec r) x = lam r * ⟪J (eigvec r), J x⟫_ℝ)
    {u v : V} (hu : ‖J u‖ = 1) (hv : ‖J v‖ = 1) (huv : ⟪J u, J v⟫_ℝ = 0) :
    lam 0 + lam 1 ≤ A u u + A v v := by
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    rw [hB_apply, hB_apply, hA_symm x y, real_inner_comm]
  have heig_B : ∀ r x, B (eigvec r) x = (lam r + C) * ⟪J (eigvec r), J x⟫_ℝ := fun r x ↦ by
    rw [hB_apply, heig r x]; ring
  let w : ℕ → ℝ := fun r ↦ ⟪basis r, J u⟫_ℝ ^ 2 + ⟪basis r, J v⟫_ℝ ^ 2
  obtain ⟨hw_bd, hw_sum, _⟩ := abstract_orthonormal_two_hasSum_proj basis hu hv huv
  have hpartial (N : ℕ) (hN : 2 ≤ N) :
      ((lam 0 + C) + (lam 1 + C)) ≤
        B u u + B v v + (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r) := by
    have hgu := gram_partial_sum_le hB_nn hB_symm basis.orthonormal hval heig_B (Finset.range N) u
    have hgv := gram_partial_sum_le hB_nn hB_symm basis.orthonormal hval heig_B (Finset.range N) v
    have hsum_le : ∑ r ∈ Finset.range N, (lam r + C) * w r ≤ B u u + B v v := by
      calc ∑ r ∈ Finset.range N, (lam r + C) * w r
          = ∑ r ∈ Finset.range N, (lam r + C) * ⟪basis r, J u⟫_ℝ ^ 2 +
            ∑ r ∈ Finset.range N, (lam r + C) * ⟪basis r, J v⟫_ℝ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [w]; ring
        _ ≤ B u u + B v v := add_le_add hgu hgv
    have hid := kyFan_two_identity (C := C) (lam := lam) (w := w) hN
    have h01 : 0 ≤ (lam 1 - lam 0) * (1 - w 0) :=
      mul_nonneg (sub_nonneg.2 (hmono zero_le_one)) (sub_nonneg.2 (hw_bd 0).2)
    have h2N : 0 ≤ ∑ r ∈ Finset.Ico 2 N, (lam r - lam 1) * w r :=
      Finset.sum_nonneg fun r hr ↦ mul_nonneg
        (sub_nonneg.2 (hmono (le_trans (by omega : 1 ≤ 2) (Finset.mem_Ico.1 hr).1))) (hw_bd r).1
    calc (lam 0 + C) + (lam 1 + C)
        ≤ ((lam 0 + C) + (lam 1 + C)) + (lam 1 - lam 0) * (1 - w 0) +
            ∑ r ∈ Finset.Ico 2 N, (lam r - lam 1) * w r :=
          le_add_of_le_of_nonneg (le_add_of_nonneg_right h01) h2N
      _ = ∑ r ∈ Finset.range N, (lam r + C) * w r +
            (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r) := hid
      _ ≤ B u u + B v v + (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r) :=
          add_le_add hsum_le le_rfl
  have htail : Tendsto (fun N ↦ B u u + B v v + (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r))
      atTop (𝓝 (B u u + B v v)) := by
    have hsub : Tendsto (fun N ↦ 2 - ∑ r ∈ Finset.range N, w r) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (2 : ℝ))).sub hw_sum.tendsto_sum_nat
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsub)
  have hle_B : (lam 0 + C) + (lam 1 + C) ≤ B u u + B v v :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htail fun N ↦ by
      by_cases hN : 2 ≤ N
      · exact hpartial N hN
      · have h2 := hpartial 2 le_rfl
        have hm : ∑ r ∈ Finset.range N, w r ≤ ∑ r ∈ Finset.range 2, w r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun r _ _ ↦ (hw_bd r).1
        have hlam1_nn : 0 ≤ lam 1 + C := by
          have hv1 := heig_B 1 (eigvec 1)
          rw [hval 1, real_inner_self_eq_norm_sq, basis.orthonormal.1 1, one_pow, mul_one] at hv1
          rw [← hv1]; exact hB_nn (eigvec 1)
        exact h2.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 2) hlam1_nn))
  have hB_uv : B u u + B v v = A u u + A v v + 2 * C := by
    rw [hB_apply u u, hB_apply v v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    ring
  linarith only [hle_B, hB_uv]

/-- **Ky Fan 2-sum inequality** for MDE Dirichlet eigenvalues: for any `L²`-orthonormal pair
`(u, v)` in `H₀¹(a, b)`, `λ₀(μ) + λ₁(μ) ≤ B_μ(u, u) + B_μ(v, v)`. -/
theorem mdeEigenvalue_zero_add_one_le (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : ‖TauCeti.W1p0.valueL u‖ = 1) (hv : ‖TauCeti.W1p0.valueL v‖ = 1)
    (huv : ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ = 0) :
    mdeEigenvalue hab μ 0 + mdeEigenvalue hab μ 1 ≤ sturmForm hab μ u u + sturmForm hab μ v v := by
  let C : ℝ := (‖μ‖ + 1) * ‖μ‖ / 2 + 1
  obtain ⟨basis, eigvec, hval, heig, hmono, _⟩ := exists_mdeEigenbasis hab μ
  let BC : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
    sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hB_apply : ∀ x y : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      BC x y = sturmFormL hab μ x y +
        C * ⟪TauCeti.W1p0.valueL x, TauCeti.W1p0.valueL y⟫_ℝ :=
    sturmFormL_add_smul_apply hab μ C
  have hBC_nn : ∀ x, 0 ≤ BC x x := fun x ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl x)
  rw [← sturmFormL_apply hab μ u u, ← sturmFormL_apply hab μ v v]
  exact abstract_kyFan_two_le
    (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
    (sturmFormL hab μ) BC TauCeti.W1p0.valueL C
    (fun x y ↦ by rw [sturmFormL_apply, sturmFormL_apply]; exact sturmForm_symm hab μ x y)
    hB_apply hBC_nn basis (mdeEigenvalue hab μ) eigvec hmono hval
    (fun r x ↦ by rw [sturmFormL_apply]; exact heig r x) hu hv huv

private lemma mem_span_pair_orthonormal_expansion {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) {x y w : V} (hx : ‖J x‖ = 1) (hy : ‖J y‖ = 1)
    (hxy : ⟪J x, J y⟫_ℝ = 0) (hw : w ∈ Submodule.span ℝ ({x, y} : Set V)) :
    w = ⟪J x, J w⟫_ℝ • x + ⟪J y, J w⟫_ℝ • y := by
  rw [Submodule.mem_span_insert] at hw
  obtain ⟨a, z, hz, rfl⟩ := hw
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨b, rfl⟩ := hz
  have hJx : ⟪J x, J (a • x + b • y)⟫_ℝ = a := by
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one, hxy, mul_zero,
      add_zero]
  have hJy : ⟪J y, J (a • x + b • y)⟫_ℝ = b := by
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hy, one_pow, mul_one, real_inner_comm,
      hxy]
    ring
  rw [hJx, hJy]

private lemma finrank_span_pair_eq_two {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) (u v : V) (hu : ‖J u‖ = 1) (hv : ‖J v‖ = 1) (huv : ⟪J u, J v⟫_ℝ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set V)) = 2 := by
  have hli := linearIndependent_of_orthonormal_image J hu hv huv
  have hrange : Set.range (fun i : Fin 2 ↦ ![u, v] i) = {u, v} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma abstract_kyFan_two_eq_implies_span_eq {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] M) (C : ℝ)
    (hJ_inj : Function.Injective J)
    (hA_symm : ∀ x y : V, A x y = A y x)
    (hB_apply : ∀ x y : V, B x y = A x y + C * ⟪J x, J y⟫_ℝ)
    (hB_nn : ∀ x : V, 0 ≤ B x x)
    (basis : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (eigvec : ℕ → V)
    (hstrict : StrictMono lam) (hval : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ r x, A (eigvec r) x = lam r * ⟪J (eigvec r), J x⟫_ℝ)
    (u v : V) (hu : ‖J u‖ = 1) (hv : ‖J v‖ = 1) (huv : ⟪J u, J v⟫_ℝ = 0)
    (heq : A u u + A v v = lam 0 + lam 1) :
    Submodule.span ℝ ({u, v} : Set V) = Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V) := by
  have hmono : Monotone lam := hstrict.monotone
  have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
    rw [hB_apply, hB_apply, hA_symm x y, real_inner_comm]
  have heig_B : ∀ r x, B (eigvec r) x = (lam r + C) * ⟪J (eigvec r), J x⟫_ℝ := fun r x ↦ by
    rw [hB_apply, heig r x]; ring
  let w : ℕ → ℝ := fun r ↦ ⟪basis r, J u⟫_ℝ ^ 2 + ⟪basis r, J v⟫_ℝ ^ 2
  obtain ⟨hw_bd, hw_sum, _⟩ := abstract_orthonormal_two_hasSum_proj basis hu hv huv
  have hB_eq : B u u + B v v = (lam 0 + C) + (lam 1 + C) := by
    rw [hB_apply u u, hB_apply v v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    linarith only [heq]
  have hbound (N : ℕ) (hN : 2 ≤ N) :
      (lam 1 - lam 0) * (1 - w 0) + ∑ r ∈ Finset.Ico 2 N, (lam r - lam 1) * w r ≤
        (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r) := by
    have hgu := gram_partial_sum_le hB_nn hB_symm basis.orthonormal hval heig_B (Finset.range N) u
    have hgv := gram_partial_sum_le hB_nn hB_symm basis.orthonormal hval heig_B (Finset.range N) v
    have hsum_le : ∑ r ∈ Finset.range N, (lam r + C) * w r ≤ B u u + B v v := by
      calc ∑ r ∈ Finset.range N, (lam r + C) * w r
          = ∑ r ∈ Finset.range N, (lam r + C) * ⟪basis r, J u⟫_ℝ ^ 2 +
            ∑ r ∈ Finset.range N, (lam r + C) * ⟪basis r, J v⟫_ℝ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [w]; exact mul_add _ _ _
        _ ≤ B u u + B v v := add_le_add hgu hgv
    have hid := kyFan_two_identity (C := C) (lam := lam) (w := w) hN
    have htot := hsum_le.trans_eq hB_eq
    linarith only [hid, htot]
  have htail_zero : Tendsto (fun N ↦ (lam 1 + C) * (2 - ∑ r ∈ Finset.range N, w r))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub
      hw_sum.tendsto_sum_nat))
  have hge2_zero : ∀ r : ℕ, 2 ≤ r → w r = 0 := fun r hr ↦ by
    have hterm (N : ℕ) (hN : r + 1 ≤ N) :
        (lam r - lam 1) * w r ≤ (lam 1 + C) * (2 - ∑ s ∈ Finset.range N, w s) := by
      have h1 : 0 ≤ (lam 1 - lam 0) * (1 - w 0) :=
        mul_nonneg (sub_nonneg.2 (hmono zero_le_one)) (sub_nonneg.2 (hw_bd 0).2)
      have h2 : (lam r - lam 1) * w r ≤ ∑ s ∈ Finset.Ico 2 N, (lam s - lam 1) * w s :=
        Finset.single_le_sum (fun s hs ↦ mul_nonneg
          (sub_nonneg.2 (hmono (le_trans (by omega : 1 ≤ 2) (Finset.mem_Ico.1 hs).1)))
          (hw_bd s).1) (Finset.mem_Ico.2 ⟨hr, by omega⟩)
      exact (le_add_of_nonneg_of_le h1 h2).trans (hbound N (by omega))
    have hle0 : (lam r - lam 1) * w r ≤ 0 :=
      ge_of_tendsto htail_zero ((eventually_ge_atTop (r + 1)).mono fun N hN ↦ hterm N hN)
    have hpos_gap : 0 < lam r - lam 1 := sub_pos.2 (hstrict (by omega))
    exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hpos_gap) (hw_bd r).1
  have hproj_zero (x : V) (hx : x = u ∨ x = v) :
      x ∈ Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V) := by
    let c₀ := ⟪basis 0, J x⟫_ℝ
    let c₁ := ⟪basis 1, J x⟫_ℝ
    have hcoeff : ∀ r : ℕ, 2 ≤ r → ⟪basis r, J x⟫_ℝ = 0 := fun r hr ↦ by
      have hwr0 := hge2_zero r hr
      rcases hx with rfl | rfl
      · exact sq_eq_zero_iff.1
          (le_antisymm (by linarith only [hwr0, sq_nonneg ⟪basis r, J v⟫_ℝ]) (sq_nonneg _))
      · exact sq_eq_zero_iff.1
          (le_antisymm (by linarith only [hwr0, sq_nonneg ⟪basis r, J u⟫_ℝ]) (sq_nonneg _))
    have hval_eq : J x = J (c₀ • eigvec 0 + c₁ • eigvec 1) := by
      have hhas := basis.hasSum_repr (J x)
      have hfin : (∑ r ∈ Finset.range 2, basis.repr (J x) r • basis r) = J x :=
        (hhas.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun r hr ↦ by
          have hr2 : 2 ≤ r := by simp only [Finset.mem_range, not_lt] at hr; exact hr
          rw [basis.repr_apply_apply, hcoeff r hr2, zero_smul])).symm
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hfin
      rw [← hfin, map_add, map_smul, map_smul, hval 0, hval 1]
      simp only [c₀, c₁, basis.repr_apply_apply]
    rw [hJ_inj hval_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
  have hsub_uv : Submodule.span ℝ ({u, v} : Set V) ≤
      Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V) := by
    rw [Submodule.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact hproj_zero u (Or.inl rfl)
    · rw [hx]; exact hproj_zero v (Or.inr rfl)
  have hdim_uv := finrank_span_pair_eq_two J u v hu hv huv
  have hfin_e : Module.Finite ℝ (Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V)) :=
    Module.Finite.span_of_finite ℝ (by simp)
  have h0_le : Module.finrank ℝ (Submodule.span ℝ ({eigvec 0} : Set V)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({eigvec 0} : Set V)
  have h1_le : Module.finrank ℝ (Submodule.span ℝ ({eigvec 1} : Set V)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({eigvec 1} : Set V)
  have hdim_e : Module.finrank ℝ (Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V)) ≤ 2 := by
    rw [Submodule.span_insert]
    exact (Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℝ ({eigvec 0} : Set V)) (Submodule.span ℝ ({eigvec 1} : Set V))).trans
      (add_le_add h0_le h1_le)
  exact Submodule.eq_of_le_of_finrank_le hsub_uv (by omega)

private lemma abstract_span_eq_implies_kyFan_two_eq {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] M)
    (hA_symm : ∀ x y : V, A x y = A y x)
    (basis : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (eigvec : ℕ → V)
    (hval : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ r x, A (eigvec r) x = lam r * ⟪J (eigvec r), J x⟫_ℝ)
    (u v : V) (hu : ‖J u‖ = 1) (hv : ‖J v‖ = 1) (huv : ⟪J u, J v⟫_ℝ = 0)
    (he0_comb : ∃ c₁ c₂ : ℝ, c₁ • u + c₂ • v = eigvec 0)
    (he1_comb : ∃ c₁ c₂ : ℝ, c₁ • u + c₂ • v = eigvec 1)
    (hu_comb : ∃ c₁ c₂ : ℝ, c₁ • eigvec 0 + c₂ • eigvec 1 = u)
    (hv_comb : ∃ c₁ c₂ : ℝ, c₁ • eigvec 0 + c₂ • eigvec 1 = v) :
    A u u + A v v = lam 0 + lam 1 := by
  have hortho_e : ⟪J (eigvec 0), J (eigvec 1)⟫_ℝ = 0 := by
    rw [hval, hval]; exact basis.orthonormal.2 (by norm_num)
  have hnorm_e0 : ‖J (eigvec 0)‖ = 1 := by rw [hval]; exact basis.orthonormal.1 0
  have hnorm_e1 : ‖J (eigvec 1)‖ = 1 := by rw [hval]; exact basis.orthonormal.1 1
  have he0 : eigvec 0 ∈ Submodule.span ℝ ({u, v} : Set V) := Submodule.mem_span_pair.2 he0_comb
  have he1 : eigvec 1 ∈ Submodule.span ℝ ({u, v} : Set V) := Submodule.mem_span_pair.2 he1_comb
  have hu_e : u ∈ Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V) :=
    Submodule.mem_span_pair.2 hu_comb
  have hv_e : v ∈ Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V) :=
    Submodule.mem_span_pair.2 hv_comb
  have h00 : A (eigvec 0) (eigvec 0) = lam 0 := by
    simpa [hnorm_e0, real_inner_self_eq_norm_sq] using heig 0 (eigvec 0)
  have h11 : A (eigvec 1) (eigvec 1) = lam 1 := by
    simpa [hnorm_e1, real_inner_self_eq_norm_sq] using heig 1 (eigvec 1)
  have h01 : A (eigvec 0) (eigvec 1) = 0 := by
    rw [heig 0 (eigvec 1), hortho_e, mul_zero]
  have h10 : A (eigvec 1) (eigvec 0) = 0 := (hA_symm _ _).trans h01
  have hm_e (x : V) (hx : x ∈ Submodule.span ℝ ({eigvec 0, eigvec 1} : Set V)) :
      A x x = lam 0 * ⟪J (eigvec 0), J x⟫_ℝ ^ 2 + lam 1 * ⟪J (eigvec 1), J x⟫_ℝ ^ 2 := by
    conv_lhs => rw [mem_span_pair_orthonormal_expansion J hnorm_e0 hnorm_e1 hortho_e hx]
    change A.toBilinForm _ _ = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, h00, h11, h01, h10]
    ring
  have he_in_uv (k : ℕ) (hk : eigvec k ∈ Submodule.span ℝ ({u, v} : Set V))
      (hnorm_k : ‖J (eigvec k)‖ = 1) :
      ⟪J u, J (eigvec k)⟫_ℝ ^ 2 + ⟪J v, J (eigvec k)⟫_ℝ ^ 2 = 1 := by
    have hmem_uv := mem_span_pair_orthonormal_expansion J hu hv huv hk
    have hnorm : ‖J (eigvec k)‖ ^ 2 =
        ‖J (⟪J u, J (eigvec k)⟫_ℝ • u + ⟪J v, J (eigvec k)⟫_ℝ • v)‖ ^ 2 := by
      rw [← hmem_uv]
    rw [hnorm_k, one_pow, map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, huv,
      mul_zero, hu, hv, mul_one, mul_one, sq_abs, sq_abs] at hnorm
    linarith only [hnorm]
  have he0_in_uv := he_in_uv 0 he0 hnorm_e0
  have he1_in_uv := he_in_uv 1 he1 hnorm_e1
  rw [real_inner_comm (J (eigvec 0)) (J u), real_inner_comm (J (eigvec 0)) (J v)] at he0_in_uv
  rw [real_inner_comm (J (eigvec 1)) (J u), real_inner_comm (J (eigvec 1)) (J v)] at he1_in_uv
  rw [hm_e u hu_e, hm_e v hv_e]
  linear_combination lam 0 * he0_in_uv + lam 1 * he1_in_uv

private lemma smul_pair_of_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a c₁ c₂ : ℝ} {u v φ e : V} (hc : c₁ • u + c₂ • v = φ) (ha : a • φ = e) :
    (a * c₁) • u + (a * c₂) • v = e := by
  rw [mul_smul, mul_smul, ← smul_add, hc, ha]

private lemma pair_smul_of_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d₁ d₂ b₀ b₁ : ℝ} {e₀ e₁ φ₀ φ₁ u : V}
    (hb₀ : b₀ • e₀ = φ₀) (hb₁ : b₁ • e₁ = φ₁) (hd : d₁ • φ₀ + d₂ • φ₁ = u) :
    (d₁ * b₀) • e₀ + (d₂ * b₁) • e₁ = u := by
  rw [mul_smul, mul_smul, hb₀, hb₁, hd]

private lemma mdeEigenvalue_zero_add_one_eq_of_span_eq (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b))
    {φ₀ φ₁ u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hφ₀_norm : ‖TauCeti.W1p0.valueL φ₀‖ = 1) (hφ₁_norm : ‖TauCeti.W1p0.valueL φ₁‖ = 1)
    (hφ₀ : ∀ w, sturmForm hab μ φ₀ w =
      mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL w⟫_ℝ)
    (hφ₁ : ∀ w, sturmForm hab μ φ₁ w =
      mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL φ₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hu : ‖TauCeti.W1p0.valueL u‖ = 1) (hv : ‖TauCeti.W1p0.valueL v‖ = 1)
    (huv : ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ = 0)
    (hspan : Submodule.span ℝ ({u, v} : Set (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
      Submodule.span ℝ ({φ₀, φ₁} : Set (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2))) :
    sturmForm hab μ u u + sturmForm hab μ v v = mdeEigenvalue hab μ 0 + mdeEigenvalue hab μ 1 := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_mdeEigenbasis hab μ
  have heig_ne : ∀ r, eigvec r ≠ 0 := fun r h0 ↦ by
    have hn := basis.orthonormal.1 r; rw [← hval r, h0, map_zero, norm_zero] at hn; norm_num at hn
  have h0_mem : eigvec 0 ∈ Submodule.span ℝ ({φ₀} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 0)
      (fun h ↦ by simp [h] at hφ₀_norm) hφ₀ (heig 0)
  have h1_mem : eigvec 1 ∈ Submodule.span ℝ ({φ₁} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 1)
      (fun h ↦ by simp [h] at hφ₁_norm) hφ₁ (heig 1)
  have hφ₀_mem : φ₀ ∈ Submodule.span ℝ ({eigvec 0} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 0) (heig_ne 0) (heig 0) hφ₀
  have hφ₁_mem : φ₁ ∈ Submodule.span ℝ ({eigvec 1} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 1) (heig_ne 1) (heig 1) hφ₁
  have hφ₀_uv : φ₀ ∈ Submodule.span ℝ ({u, v} : Set _) :=
    (Submodule.ext_iff.1 hspan φ₀).2 (Submodule.subset_span (by simp))
  have hφ₁_uv : φ₁ ∈ Submodule.span ℝ ({u, v} : Set _) :=
    (Submodule.ext_iff.1 hspan φ₁).2 (Submodule.subset_span (by simp))
  have hu_φ : u ∈ Submodule.span ℝ ({φ₀, φ₁} : Set _) :=
    (Submodule.ext_iff.1 hspan u).1 (Submodule.subset_span (by simp))
  have hv_φ : v ∈ Submodule.span ℝ ({φ₀, φ₁} : Set _) :=
    (Submodule.ext_iff.1 hspan v).1 (Submodule.subset_span (by simp))
  obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.1 h0_mem
  obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.1 h1_mem
  obtain ⟨b₀, hb₀⟩ := Submodule.mem_span_singleton.1 hφ₀_mem
  obtain ⟨b₁, hb₁⟩ := Submodule.mem_span_singleton.1 hφ₁_mem
  obtain ⟨c₀₁, c₀₂, hc₀⟩ := Submodule.mem_span_pair.1 hφ₀_uv
  obtain ⟨c₁₁, c₁₂, hc₁⟩ := Submodule.mem_span_pair.1 hφ₁_uv
  obtain ⟨d₀₁, d₀₂, hd₀⟩ := Submodule.mem_span_pair.1 hu_φ
  obtain ⟨d₁₁, d₁₂, hd₁⟩ := Submodule.mem_span_pair.1 hv_φ
  have hsymm : ∀ x y : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmFormL hab μ x y = sturmFormL hab μ y x := fun x y ↦ by
    rw [sturmFormL_apply, sturmFormL_apply]
    exact sturmForm_symm hab μ x y
  rw [← sturmFormL_apply hab μ u u, ← sturmFormL_apply hab μ v v]
  exact abstract_span_eq_implies_kyFan_two_eq
    (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
    (sturmFormL hab μ) TauCeti.W1p0.valueL
    hsymm basis (mdeEigenvalue hab μ) eigvec hval
    (fun r x ↦ by rw [sturmFormL_apply]; exact heig r x)
    u v hu hv huv
    ⟨a₀ * c₀₁, a₀ * c₀₂, smul_pair_of_smul_eq hc₀ ha₀⟩
    ⟨a₁ * c₁₁, a₁ * c₁₂, smul_pair_of_smul_eq hc₁ ha₁⟩
    ⟨d₀₁ * b₀, d₀₂ * b₁, pair_smul_of_smul_eq hb₀ hb₁ hd₀⟩
    ⟨d₁₁ * b₀, d₁₂ * b₁, pair_smul_of_smul_eq hb₀ hb₁ hd₁⟩

/-- **Ky Fan 2-sum rigidity**: an `L²`-orthonormal pair `(u, v)` in `H₀¹(a, b)` attains
`B_μ(u, u) + B_μ(v, v) = λ₀(μ) + λ₁(μ)` if and only if `span{u, v} = span{φ₀, φ₁}`. -/
theorem mdeEigenvalue_zero_add_one_eq_iff_span_eq (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {φ₀ φ₁ u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hφ₀_norm : ‖TauCeti.W1p0.valueL φ₀‖ = 1) (hφ₁_norm : ‖TauCeti.W1p0.valueL φ₁‖ = 1)
    (hφ₀ : ∀ w, sturmForm hab μ φ₀ w =
      mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL w⟫_ℝ)
    (hφ₁ : ∀ w, sturmForm hab μ φ₁ w =
      mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL φ₁, TauCeti.W1p0.valueL w⟫_ℝ)
    (hu : ‖TauCeti.W1p0.valueL u‖ = 1) (hv : ‖TauCeti.W1p0.valueL v‖ = 1)
    (huv : ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ = 0) :
    sturmForm hab μ u u + sturmForm hab μ v v = mdeEigenvalue hab μ 0 + mdeEigenvalue hab μ 1 ↔
      Submodule.span ℝ ({u, v} : Set (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
        Submodule.span ℝ ({φ₀, φ₁} : Set (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
  refine ⟨fun heq ↦ ?_, mdeEigenvalue_zero_add_one_eq_of_span_eq hab μ
    hφ₀_norm hφ₁_norm hφ₀ hφ₁ hu hv huv⟩
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_mdeEigenbasis hab μ
  have heig_ne : ∀ r, eigvec r ≠ 0 := fun r h0 ↦ by
    have hn := basis.orthonormal.1 r; rw [← hval r, h0, map_zero, norm_zero] at hn; norm_num at hn
  have h0_mem : eigvec 0 ∈ Submodule.span ℝ ({φ₀} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 0)
      (fun h ↦ by simp [h] at hφ₀_norm) hφ₀ (heig 0)
  have h1_mem : eigvec 1 ∈ Submodule.span ℝ ({φ₁} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 1)
      (fun h ↦ by simp [h] at hφ₁_norm) hφ₁ (heig 1)
  have hφ₀_mem : φ₀ ∈ Submodule.span ℝ ({eigvec 0} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 0) (heig_ne 0) (heig 0) hφ₀
  have hφ₁_mem : φ₁ ∈ Submodule.span ℝ ({eigvec 1} : Set _) :=
    mde_eigenspace_le_span hab μ (mdeEigenvalue hab μ 1) (heig_ne 1) (heig 1) hφ₁
  have hspan_base : Submodule.span ℝ ({φ₀, φ₁} : Set _) =
      Submodule.span ℝ ({eigvec 0, eigvec 1} : Set _) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro x (rfl | rfl)
      · exact Submodule.span_mono (by simp) hφ₀_mem
      · exact Submodule.span_mono (by simp) hφ₁_mem
    · rw [Submodule.span_le]; rintro x (rfl | rfl)
      · exact Submodule.span_mono (by simp) h0_mem
      · exact Submodule.span_mono (by simp) h1_mem
  let C : ℝ := (‖μ‖ + 1) * ‖μ‖ / 2 + 1
  let BC : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
    sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hB_apply : ∀ x y : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      BC x y = sturmFormL hab μ x y +
        C * ⟪TauCeti.W1p0.valueL x, TauCeti.W1p0.valueL y⟫_ℝ :=
    sturmFormL_add_smul_apply hab μ C
  have hBC_nn : ∀ x, 0 ≤ BC x x := fun x ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl x)
  have hsymm : ∀ x y : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmFormL hab μ x y = sturmFormL hab μ y x := fun x y ↦ by
    rw [sturmFormL_apply, sturmFormL_apply]
    exact sturmForm_symm hab μ x y
  rw [← sturmFormL_apply hab μ u u, ← sturmFormL_apply hab μ v v] at heq
  exact (abstract_kyFan_two_eq_implies_span_eq
    (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
    (sturmFormL hab μ) BC TauCeti.W1p0.valueL C
    valueL_h10_injective hsymm hB_apply hBC_nn basis (mdeEigenvalue hab μ)
    eigvec (mdeEigenvalue_strictMono hab μ) hval
    (fun r x ↦ by rw [sturmFormL_apply]; exact heig r x) u v hu hv huv heq).trans
    hspan_base.symm

end SimplicityAndKyFan

end ODE

end
