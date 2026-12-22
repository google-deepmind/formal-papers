/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MeasureDifferential.VariationalForm

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Spectral.FormPerturbation
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Measure-Order Monotonicity and Weak* Spectral Continuity for Linear MDEs

Monotonicity and weak* continuity of the Courant–Fischer Dirichlet eigenvalues
`(sturmFormL hab μ).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m`
for the second-order linear measure differential eigenvalue problem
`d y• + λ y dt + y dμ = 0` on `[a, b]` (`y(a) = y(b) = 0`, `μ : RadonSignedMeasure (Icc a b)`):

1. **Measure-order monotonicity**:
   - `ODE.sturmForm_le_of_mdeIntegral_le`, `ODE.sturmForm_le_of_le`: antitone dependence of
     `ODE.sturmForm` on `μ`.
   - `ODE.courantFischer_sturmForm_le_of_mdeIntegral_le`, `ODE.courantFischer_sturmForm_le_of_le`,
     `ODE.courantFischer_sturmForm_le_of_density_ae_le`,
     `ODE.courantFischer_sturmForm_zero_le_of_nonpos`: antitone dependence of Dirichlet
     eigenvalues on `μ`, specialization to `L¹([a, b])` densities `q₁ ≤ᵐ q₂`, and comparison
     with the free Laplacian (`μ ≤ 0`).
2. **Weak* lower semicontinuity of the Sturm–Liouville form**:
   - `ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc`: joint convergence of
     `mdeIntegral (μ n) g_n (Icc a b)` under `μ_n → μ₀` weak* and `g_n → g₀` uniformly.
   - `ODE.sturmForm_le_liminf_of_weakTendsto`: weak* lower semicontinuity
     `sturmForm hab μ₀ w w ≤ liminf (fun n ↦ sturmForm hab (μ n) (u n) (u n)) atTop` under
     `u_n ⇀ w` in `H₀¹(a, b)`, `h10RepL hab (u_n) → h10RepL hab w` in `C(Icc a b, ℝ)`, and
     `μ_n → μ₀` weak*.
3. **Weak* continuity of Dirichlet eigenvalues**:
   - `ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc`: if
     `toWeakDualIcc (μ n) → toWeakDualIcc μ₀` in `WeakDual ℝ C(Icc a b, ℝ)`, then for every
     `m : ℕ`, the `m`-th Dirichlet eigenvalue converges to that of `μ₀`.
4. **Non-vacuity witness on `[0, 1]`**:
   - `ODE.tendsto_courantFischer_sturmForm_zero_mul_witness`: monotone convergence of Dirichlet
     eigenvalues for `μ_n = (1 / (n + 1 : ℝ)) • lebesgueIcc 0 1 → 0`.

## Main declarations

- `ODE.sturmForm_le_of_mdeIntegral_le`, `ODE.sturmForm_le_of_le`
- `ODE.courantFischer_sturmForm_le_of_mdeIntegral_le`, `ODE.courantFischer_sturmForm_le_of_le`,
  `ODE.courantFischer_sturmForm_le_of_density_ae_le`,
  `ODE.courantFischer_sturmForm_zero_le_of_nonpos`
- `ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc`, `ODE.sturmForm_le_liminf_of_weakTendsto`
- `ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc`
- `ODE.tendsto_courantFischer_sturmForm_zero_mul_witness`

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace ODE

section Helpers

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma courantFischer_le_of_form_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a₁ a₂ b : LinearMap.BilinForm ℝ V} {U : Submodule ℝ V} {m : ℕ}
    (hne₁ : (a₁.courantFischerSet b U m).Nonempty)
    (hbdd₂ : BddBelow (a₂.courantFischerSet b U m))
    (hb : b.IsPosDefOn U)
    (hle : ∀ u ∈ U, a₂ u u ≤ a₁ u u) :
    a₂.courantFischer b U m ≤ a₁.courantFischer b U m := by
  refine le_csInf hne₁ ?_
  rintro _ ⟨W, ⟨hWU, hFin, hDim⟩, rfl⟩
  have hpos : 0 < Module.finrank ℝ W := by rw [hDim]; exact Nat.succ_pos m
  refine le_trans (csInf_le hbdd₂ ⟨W, ⟨hWU, hFin, hDim⟩, rfl⟩) ?_
  refine LinearMap.BilinForm.subspaceRayleighSup_le_of_forall_le hpos fun u huW hune ↦ ?_
  have hbpos : 0 < b u u := hb u (hWU huW) hune
  have hquot : a₂.rayleighQuotient b u ≤ a₁.rayleighQuotient b u := by
    rw [LinearMap.BilinForm.rayleighQuotient_def, LinearMap.BilinForm.rayleighQuotient_def]
    exact div_le_div_of_nonneg_right (hle u (hWU huW)) hbpos.le
  exact hquot.trans (LinearMap.BilinForm.le_subspaceRayleighSup_of_mem (hb.mono hWU) huW hune)

private lemma bilinForm_add_smul_eq (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) (C : ℝ) :
    (sturmFormL hab μ + C • (l2FormL (a := a) (b := b))).toBilinForm =
      (sturmFormL hab μ).toBilinForm + C • (l2FormL (a := a) (b := b)).toBilinForm := by
  ext u v; simp

private lemma orthonormal_fin_inner_eq_ite {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {g : ℕ → M} (hg : Orthonormal ℝ g) {d : ℕ} (i j : Fin d) :
    ⟪g i.val, g j.val⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim), real_inner_self_eq_norm_sq,
      hg.1 i.val, one_pow]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]
    exact hg.2 (fun heq ↦ h (Fin.ext heq))

private lemma sturm_courantFischerSet_nonempty (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (m : ℕ) :
    ((sturmFormL hab μ).toBilinForm.courantFischerSet
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m).Nonempty := by
  obtain ⟨basis, _, eigvec, _, _, _, hval, _⟩ :=
    exists_shifted_hilbertBasis_nat_mde hab μ (C := (‖μ‖ + 1) * ‖μ‖ / 2 + 1) le_rfl
  let e : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun i ↦ eigvec i.val
  have hortho : ∀ i j : Fin (m + 1),
      (l2FormL (a := a) (b := b)).toBilinForm (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simp only [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply, e, hval]
    exact orthonormal_fin_inner_eq_ite basis.orthonormal i j
  have hli := LinearMap.BilinForm.linearIndependent_of_b_orthonormal
    (l2FormL (a := a) (b := b)).toBilinForm hortho
  let W : Submodule ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    Submodule.span ℝ (Set.range e)
  exact ⟨_, W, ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range e),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩

private lemma sturm_courantFischerSet_bddBelow (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (m : ℕ) :
    BddBelow ((sturmFormL hab μ).toBilinForm.courantFischerSet
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m) := by
  let C : ℝ := (‖μ‖ + 1) * ‖μ‖ / 2 + 1
  let BC := sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hBC_nn : BC.toBilinForm.IsNonnegOn ⊤ := fun u _ ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl u)
  refine ⟨-C, ?_⟩
  rintro _ ⟨W, ⟨_, hFin, hDim⟩, rfl⟩
  have hpos : 0 < Module.finrank ℝ W := by rw [hDim]; exact Nat.succ_pos m
  have hsup := LinearMap.BilinForm.subspaceRayleighSup_add_smul
    (a := (sturmFormL hab μ).toBilinForm) (b := (l2FormL (a := a) (b := b)).toBilinForm)
    (W := W) (isPosDefOn_l2FormL a b |>.mono le_top) hpos C
  rw [← bilinForm_add_smul_eq] at hsup
  obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos hpos
  have hmem_nn :
      0 ≤ BC.toBilinForm.subspaceRayleighSup (l2FormL (a := a) (b := b)).toBilinForm W :=
    le_trans (div_nonneg (hBC_nn u trivial) ((isPosDefOn_l2FormL a b) u trivial hune).le)
      (LinearMap.BilinForm.le_subspaceRayleighSup_of_mem (isPosDefOn_l2FormL a b |>.mono le_top)
        huW hune)
  linarith

private lemma negative_shift_le_courantFischer (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {C : ℝ} (hC : (‖μ‖ + 1) * ‖μ‖ / 2 + 1 ≤ C) (m : ℕ) :
    -C ≤ (sturmFormL hab μ).toBilinForm.courantFischer
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m := by
  let BC := sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hBC_nn : BC.toBilinForm.IsNonnegOn ⊤ := fun u _ ↦
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ hC u)
  refine le_csInf (sturm_courantFischerSet_nonempty hab μ m) ?_
  rintro _ ⟨W, ⟨_, hFin, hDim⟩, rfl⟩
  have hpos : 0 < Module.finrank ℝ W := by rw [hDim]; exact Nat.succ_pos m
  have hsup := LinearMap.BilinForm.subspaceRayleighSup_add_smul
    (a := (sturmFormL hab μ).toBilinForm) (b := (l2FormL (a := a) (b := b)).toBilinForm)
    (W := W) (isPosDefOn_l2FormL a b |>.mono le_top) hpos C
  rw [← bilinForm_add_smul_eq] at hsup
  obtain ⟨u, huW, hune⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos hpos
  have hmem_nn :
      0 ≤ BC.toBilinForm.subspaceRayleighSup (l2FormL (a := a) (b := b)).toBilinForm W :=
    le_trans (div_nonneg (hBC_nn u trivial) ((isPosDefOn_l2FormL a b) u trivial hune).le)
      (LinearMap.BilinForm.le_subspaceRayleighSup_of_mem (isPosDefOn_l2FormL a b |>.mono le_top)
        huW hune)
  linarith

private lemma mdeIntegral_le_of_le (hab : a < b) {μ₁ μ₂ : RadonSignedMeasure (Icc a b)}
    (hle : μ₁ ≤ μ₂) (f : C(Icc a b, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    mdeIntegral μ₁ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) ≤
      mdeIntegral μ₂ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) := by
  have hcont : ContinuousOn (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hpair : mdeIntegral (μ₂ - μ₁) (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) =
      signedRieszMarkovEquiv.symm (μ₂ - μ₁) f :=
    mdeIntegral_toContinuousMapDual (μ₂ - μ₁) f fun x ↦ by rw [Set.projIcc_of_mem hab.le x.property]
  have hnonneg : 0 ≤ signedRieszMarkovEquiv.symm (μ₂ - μ₁) f :=
    (signedRieszMarkovEquiv_symm_nonneg_iff (μ₂ - μ₁)).mp (sub_nonneg.mpr hle) f hf
  rw [mdeIntegral_sub μ₂ μ₁ hcont measurableSet_Icc] at hpair
  linarith

end Helpers

/-! ### 1. Measure-order monotonicity of Dirichlet eigenvalues -/

section MeasureOrderMonotonicity

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Antitone dependence of `ODE.sturmForm` with respect to positive continuous test-function
measure order: if `∫_{[a, b]} f dμ₁ ≤ ∫_{[a, b]} f dμ₂` for every nonnegative `f : C(Icc a b, ℝ)`,
then `sturmForm hab μ₂ u u ≤ sturmForm hab μ₁ u u` for every `u ∈ H₀¹(a, b)`. -/
theorem sturmForm_le_of_mdeIntegral_le (hab : a < b)
    {μ₁ μ₂ : RadonSignedMeasure (Icc a b)}
    (hle : ∀ f : C(Icc a b, ℝ), (∀ x, 0 ≤ f x) →
      mdeIntegral μ₁ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) ≤
        mdeIntegral μ₂ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b))
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ₂ u u ≤ sturmForm hab μ₁ u u := by
  have hint := hle ((h10RepL hab u) ^ 2) fun x ↦ sq_nonneg _
  have hsq (μ : RadonSignedMeasure (Icc a b)) :
      mdeIntegral μ (fun t ↦ ((h10RepL hab u) ^ 2) (Set.projIcc a b hab.le t)) (Icc a b) =
        mdeIntegral μ (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t) *
          h10RepL hab u (Set.projIcc a b hab.le t)) (Icc a b) :=
    mdeIntegral_congr_Icc μ (fun t _ ↦ by simp [sq]) (Icc a b)
  rw [hsq μ₁, hsq μ₂] at hint
  rw [sturmForm_def, sturmForm_def]
  linarith

/-- Antitone dependence of `ODE.sturmForm` with respect to the signed-measure partial order
`μ₁ ≤ μ₂` on `RadonSignedMeasure (Icc a b)`. -/
theorem sturmForm_le_of_le (hab : a < b) {μ₁ μ₂ : RadonSignedMeasure (Icc a b)} (hle : μ₁ ≤ μ₂)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ₂ u u ≤ sturmForm hab μ₁ u u :=
  sturmForm_le_of_mdeIntegral_le hab (mdeIntegral_le_of_le hab hle) u

/-- Antitone dependence of the `m`-th Dirichlet eigenvalue with respect to positive continuous
test-function measure order: if `∫_{[a, b]} f dμ₁ ≤ ∫_{[a, b]} f dμ₂` for every nonnegative
`f : C(Icc a b, ℝ)`, then `λ_m(μ₂) ≤ λ_m(μ₁)` for every `m : ℕ`. -/
theorem courantFischer_sturmForm_le_of_mdeIntegral_le (hab : a < b)
    {μ₁ μ₂ : RadonSignedMeasure (Icc a b)}
    (hle : ∀ f : C(Icc a b, ℝ), (∀ x, 0 ≤ f x) →
      mdeIntegral μ₁ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) ≤
        mdeIntegral μ₂ (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b))
    (m : ℕ) :
    (sturmFormL hab μ₂).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      (sturmFormL hab μ₁).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m :=
  courantFischer_le_of_form_le
    (sturm_courantFischerSet_nonempty hab μ₁ m)
    (sturm_courantFischerSet_bddBelow hab μ₂ m)
    (isPosDefOn_l2FormL a b)
    fun u _ ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply] using
        sturmForm_le_of_mdeIntegral_le hab hle u

/-- Antitone dependence of the `m`-th Dirichlet eigenvalue with respect to the signed-measure
partial order `μ₁ ≤ μ₂` on `RadonSignedMeasure (Icc a b)`. -/
theorem courantFischer_sturmForm_le_of_le (hab : a < b)
    {μ₁ μ₂ : RadonSignedMeasure (Icc a b)} (hle : μ₁ ≤ μ₂) (m : ℕ) :
    (sturmFormL hab μ₂).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      (sturmFormL hab μ₁).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m :=
  courantFischer_sturmForm_le_of_mdeIntegral_le hab (mdeIntegral_le_of_le hab hle) m

/-- Monotonicity of Dirichlet eigenvalues with respect to Lebesgue-a.e. ordered `L¹([a, b])`
potentials: if `q₁ ≤ᵐ q₂` on `[a, b]`, then `λ_m(q₂) ≤ λ_m(q₁)` for every `m : ℕ`. -/
theorem courantFischer_sturmForm_le_of_density_ae_le (hab : a < b) {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), q₁ t ≤ q₂ t) (m : ℕ) :
    (sturmFormL hab (radonSignedMeasureOfIntegrable hq₂)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      (sturmFormL hab (radonSignedMeasureOfIntegrable hq₁)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m := by
  have hmeas_le : radonSignedMeasureOfIntegrable hq₁ ≤ radonSignedMeasureOfIntegrable hq₂ := by
    rw [← sub_nonpos, sub_eq_add_neg, ← radonSignedMeasureOfIntegrable_neg hq₂,
      ← radonSignedMeasureOfIntegrable_add hq₁ hq₂.neg]
    refine radonSignedMeasureOfIntegrable_nonpos_of_ae (hq₁.add hq₂.neg) ?_
    filter_upwards [hle] with t ht
    simpa [Pi.add_apply, Pi.neg_apply, sub_nonpos] using ht
  exact courantFischer_sturmForm_le_of_le hab hmeas_le m

/-- Comparison with the free Dirichlet Laplacian: for any nonpositive measure `μ ≤ 0`, every
Dirichlet eigenvalue satisfies `λ_m(0) ≤ λ_m(μ)`. -/
theorem courantFischer_sturmForm_zero_le_of_nonpos (hab : a < b)
    {μ : RadonSignedMeasure (Icc a b)} (hμ : μ ≤ 0) (m : ℕ) :
    (sturmFormL hab (0 : RadonSignedMeasure (Icc a b))).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      (sturmFormL hab μ).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m :=
  courantFischer_sturmForm_le_of_le hab hμ m

end MeasureOrderMonotonicity

/-! ### 2. Weak* lower semicontinuity of `ODE.sturmForm` -/

section WeakStarLowerSemicontinuity

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Joint convergence of `mdeIntegral (μ n) g_n (Icc a b)` under weak* convergence
`μ_n → μ₀` in `RadonSignedMeasure (Icc a b)` and uniform convergence `g_n → g₀` in
`C(Icc a b, ℝ)`. -/
theorem tendsto_mdeIntegral_of_tendsto_weakDualIcc (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    {g : ℕ → C(Icc a b, ℝ)} {g₀ : C(Icc a b, ℝ)}
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n ↦ mdeIntegral (μ n) (fun t ↦ g n (Set.projIcc a b hab.le t)) (Icc a b))
      atTop (𝓝 (mdeIntegral μ₀ (fun t ↦ g₀ (Set.projIcc a b hab.le t)) (Icc a b))) := by
  obtain ⟨M, hM⟩ := norm_le_of_tendsto_weakDualIcc hμ
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have heq (ν : RadonSignedMeasure (Icc a b)) (f : C(Icc a b, ℝ)) :
      mdeIntegral ν (fun t ↦ f (Set.projIcc a b hab.le t)) (Icc a b) =
        signedRieszMarkovEquiv.symm ν f :=
    mdeIntegral_toContinuousMapDual ν f fun x ↦ by rw [Set.projIcc_of_mem hab.le x.property]
  simp_rw [heq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_eval := Metric.tendsto_nhds.mp (tendsto_toWeakDualIcc_iff.mp hμ g₀) (ε / 2) (half_pos hε)
  have h_unif := Metric.tendsto_nhds.mp hg (ε / (2 * (M₀ + 1))) (by positivity)
  filter_upwards [h_eval, h_unif] with n hn₁ hn₂
  rw [Real.dist_eq] at hn₁ ⊢
  rw [dist_eq_norm] at hn₂
  have hlin : signedRieszMarkovEquiv.symm (μ n) (g n) - signedRieszMarkovEquiv.symm μ₀ g₀ =
      signedRieszMarkovEquiv.symm (μ n) (g n - g₀) +
        (signedRieszMarkovEquiv.symm (μ n) g₀ - signedRieszMarkovEquiv.symm μ₀ g₀) := by
    rw [map_sub]; ring
  have hnorm_op : ‖signedRieszMarkovEquiv.symm (μ n)‖ ≤ M₀ := by
    rw [LinearIsometryEquiv.norm_map]; exact (hM n).trans (le_max_left M 0)
  have hterm₁ : |signedRieszMarkovEquiv.symm (μ n) (g n - g₀)| < ε / 2 := by
    calc |signedRieszMarkovEquiv.symm (μ n) (g n - g₀)|
        = ‖signedRieszMarkovEquiv.symm (μ n) (g n - g₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖signedRieszMarkovEquiv.symm (μ n)‖ * ‖g n - g₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * ‖g n - g₀‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
      _ ≤ M₀ * (ε / (2 * (M₀ + 1))) := mul_le_mul_of_nonneg_left hn₂.le hM₀_nn
      _ < (M₀ + 1) * (ε / (2 * (M₀ + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp [show M₀ + 1 ≠ 0 by positivity]
  calc |signedRieszMarkovEquiv.symm (μ n) (g n) - signedRieszMarkovEquiv.symm μ₀ g₀|
      ≤ |signedRieszMarkovEquiv.symm (μ n) (g n - g₀)| +
          |signedRieszMarkovEquiv.symm (μ n) g₀ - signedRieszMarkovEquiv.symm μ₀ g₀| := by
        rw [hlin]; exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm₁ hn₁
    _ = ε := add_halves ε

private lemma intervalIntegral_projIcc_sub_norm_le (hab : a < b)
    (f g : C(Icc a b, ℝ)) :
    ‖∫ t in a..b, (f (Set.projIcc a b hab.le t) - g (Set.projIcc a b hab.le t))‖ ≤
      ‖f - g‖ * (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖f (Set.projIcc a b hab.le t) - g (Set.projIcc a b hab.le t)‖ ≤ ‖f - g‖ := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    exact (f - g).norm_coe_le_norm (Set.projIcc a b hab.le t)
  calc ‖∫ t in a..b, (f (Set.projIcc a b hab.le t) - g (Set.projIcc a b hab.le t))‖
      ≤ ‖f - g‖ * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = ‖f - g‖ * (b - a) := by rw [abs_of_pos hba]

private lemma tendsto_inner_valueL_of_tendsto_h10RepL (hab : a < b)
    {u₁ u₂ : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {w₁ w₂ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu₁ : Tendsto (fun k ↦ h10RepL hab (u₁ k)) atTop (𝓝 (h10RepL hab w₁)))
    (hu₂ : Tendsto (fun k ↦ h10RepL hab (u₂ k)) atTop (𝓝 (h10RepL hab w₂))) :
    Tendsto (fun k ↦ ⟪TauCeti.W1p0.valueL (u₁ k), TauCeti.W1p0.valueL (u₂ k)⟫_ℝ) atTop
      (𝓝 ⟪TauCeti.W1p0.valueL w₁, TauCeti.W1p0.valueL w₂⟫_ℝ) := by
  have hprod : Tendsto (fun k ↦ h10RepL hab (u₁ k) * h10RepL hab (u₂ k)) atTop
      (𝓝 (h10RepL hab w₁ * h10RepL hab w₂)) := hu₁.mul hu₂
  have hint (v₁ v₂ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      ⟪TauCeti.W1p0.valueL v₁, TauCeti.W1p0.valueL v₂⟫_ℝ =
        ∫ t in a..b, (h10RepL hab v₁ * h10RepL hab v₂) (Set.projIcc a b hab.le t) :=
    inner_valueL_eq_intervalIntegral_h10RepL hab v₁ v₂
  simp_rw [hint]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprod (δ / (b - a)) (div_pos hδ hba)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hd := hN k hk
  rw [dist_eq_norm] at hd
  have hint₁ : IntervalIntegrable
      (fun t ↦ (h10RepL hab (u₁ k) * h10RepL hab (u₂ k))
        (Set.projIcc a b hab.le t)) volume a b :=
    ((h10RepL hab (u₁ k) * h10RepL hab (u₂ k)).continuous.comp
      continuous_projIcc).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun t ↦ (h10RepL hab w₁ * h10RepL hab w₂)
        (Set.projIcc a b hab.le t)) volume a b :=
    ((h10RepL hab w₁ * h10RepL hab w₂).continuous.comp
      continuous_projIcc).intervalIntegrable _ _
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hint₁ hint₂]
  calc ‖∫ t in a..b, ((h10RepL hab (u₁ k) * h10RepL hab (u₂ k))
          (Set.projIcc a b hab.le t) -
        (h10RepL hab w₁ * h10RepL hab w₂) (Set.projIcc a b hab.le t))‖
      ≤ ‖h10RepL hab (u₁ k) * h10RepL hab (u₂ k) -
          h10RepL hab w₁ * h10RepL hab w₂‖ * (b - a) :=
        intervalIntegral_projIcc_sub_norm_le hab _ _
    _ < (δ / (b - a)) * (b - a) := mul_lt_mul_of_pos_right hd hba
    _ = δ := div_mul_cancel₀ δ hba.ne'

private lemma tendsto_norm_valueL_sq_of_tendsto_h10RepL (hab : a < b)
    {u : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {w : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_rep : Tendsto (fun n ↦ h10RepL hab (u n)) atTop (𝓝 (h10RepL hab w))) :
    Tendsto (fun n ↦ ‖TauCeti.W1p0.valueL (u n)‖ ^ 2) atTop
      (𝓝 (‖TauCeti.W1p0.valueL w‖ ^ 2)) := by
  simpa only [real_inner_self_eq_norm_sq] using
    tendsto_inner_valueL_of_tendsto_h10RepL hab hu_rep hu_rep

private lemma norm_sq_le_liminf_of_tendsto_toWeakSpace
    {u : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {w : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (u n))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) w))) :
    ‖w‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖u n‖ ^ 2) atTop := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  let B₀ : ℝ := max B 0
  have hub : ∀ n : ℕ, ‖u n‖ ^ 2 ≤ B₀ ^ 2 := fun n ↦
    pow_le_pow_left₀ (norm_nonneg _) ((hB (u n) (mem_range_self n)).trans (le_max_left B 0)) 2
  have hinner : Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, w⟫_ℝ) := by
    simpa [innerSL_apply_apply] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ w)
  have hlim : Tendsto (fun n ↦ 2 * ⟪w, u n⟫_ℝ - ‖w‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) := by
    have h2 : Tendsto (fun n ↦ 2 * ⟪w, u n⟫_ℝ - ‖w‖ ^ 2) atTop (𝓝 (2 * ⟪w, w⟫_ℝ - ‖w‖ ^ 2)) :=
      (tendsto_const_nhds.mul hinner).sub tendsto_const_nhds
    rwa [real_inner_self_eq_norm_sq, show 2 * ‖w‖ ^ 2 - ‖w‖ ^ 2 = ‖w‖ ^ 2 by ring] at h2
  have hle : ∀ n, 2 * ⟪w, u n⟫_ℝ - ‖w‖ ^ 2 ≤ ‖u n‖ ^ 2 := fun n ↦ by
    have hsq : 0 ≤ ‖u n - w‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hsq
    linarith
  have hbdd_low : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ 2 * ⟪w, u n⟫_ℝ - ‖w‖ ^ 2) :=
    hlim.isBoundedUnder_ge
  rw [← hlim.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall hle) hbdd_low
    (Filter.isCoboundedUnder_ge_of_le atTop hub)

/-- **Weak* lower semicontinuity of `ODE.sturmForm`**: if `μ_n → μ₀` weak* in
`RadonSignedMeasure (Icc a b)`, `u_n ⇀ w` weakly in `H₀¹(a, b)`, and
`h10RepL hab (u_n) → h10RepL hab w` uniformly on `[a, b]`, then
`sturmForm hab μ₀ w w ≤ liminf (fun n ↦ sturmForm hab (μ n) (u n) (u n)) atTop`. -/
theorem sturmForm_le_liminf_of_weakTendsto (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    {u : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {w : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (u n))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) w)))
    (hu_rep : Tendsto (fun n ↦ h10RepL hab (u n)) atTop (𝓝 (h10RepL hab w))) :
    sturmForm hab μ₀ w w ≤ Filter.liminf (fun n ↦ sturmForm hab (μ n) (u n) (u n)) atTop := by
  have hmde := tendsto_mdeIntegral_of_tendsto_weakDualIcc hab hμ (hu_rep.pow 2)
  have hval := tendsto_norm_valueL_sq_of_tendsto_h10RepL hab hu_rep
  have hnorm_liminf := norm_sq_le_liminf_of_tendsto_toWeakSpace hu_weak
  let R : ℕ → ℝ := fun n ↦ ‖TauCeti.W1p0.valueL (u n)‖ ^ 2 +
    mdeIntegral (μ n) (fun t ↦ ((h10RepL hab (u n)) ^ 2) (Set.projIcc a b hab.le t)) (Icc a b)
  let R₀ : ℝ := ‖TauCeti.W1p0.valueL w‖ ^ 2 +
    mdeIntegral μ₀ (fun t ↦ ((h10RepL hab w) ^ 2) (Set.projIcc a b hab.le t)) (Icc a b)
  have hR : Tendsto R atTop (𝓝 R₀) := hval.add hmde
  have hform_eq (ν : RadonSignedMeasure (Icc a b))
      (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      sturmForm hab ν v v = ‖v‖ ^ 2 - (‖TauCeti.W1p0.valueL v‖ ^ 2 +
        mdeIntegral ν (fun t ↦ ((h10RepL hab v) ^ 2) (Set.projIcc a b hab.le t)) (Icc a b)) := by
    have hdecomp : ‖v‖ ^ 2 = ‖TauCeti.W1p0.valueL v‖ ^ 2 + ‖TauCeti.W1p.gradient v.val‖ ^ 2 := by
      rw [TauCeti.W1p0.valueL_apply]
      exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v.val
    have hsq :
        mdeIntegral ν (fun t ↦ ((h10RepL hab v) ^ 2) (Set.projIcc a b hab.le t)) (Icc a b) =
          mdeIntegral ν (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
            h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) :=
      mdeIntegral_congr_Icc ν (fun t _ ↦ by simp [sq]) (Icc a b)
    rw [sturmForm_def, real_inner_self_eq_norm_sq, hdecomp, hsq]; ring
  obtain ⟨M, hM⟩ := norm_le_of_tendsto_weakDualIcc hμ
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  let B₀ : ℝ := max B 0
  have hub_u : ∀ n : ℕ, ‖u n‖ ^ 2 ≤ B₀ ^ 2 := fun n ↦
    pow_le_pow_left₀ (norm_nonneg _) ((hB (u n) (mem_range_self n)).trans (le_max_left B 0)) 2
  have hsturm_ub : ∀ n : ℕ, sturmForm hab (μ n) (u n) (u n) ≤ (1 + (1 / 2 : ℝ) * M₀) * B₀ ^ 2 := by
    intro n
    have hmde_bd : |mdeIntegral (μ n) (fun t ↦ ((h10RepL hab (u n)) ^ 2) (Set.projIcc a b hab.le t))
        (Icc a b)| ≤ (1 / 2 : ℝ) * M₀ * B₀ ^ 2 := by
      have h1 : |mdeIntegral (μ n) (fun t ↦ ((h10RepL hab (u n)) ^ 2) (Set.projIcc a b hab.le t))
          (Icc a b)| ≤ ‖h10RepL hab (u n)‖ ^ 2 * ‖μ n‖ := by
        refine abs_mdeIntegral_le_of_bound (μ n) measurableSet_Icc (sq_nonneg _) fun t ht ↦ ?_
        rw [Set.projIcc_of_mem hab.le ht.1]
        simp only [FunLike.coe_pow, Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using (h10RepL hab (u n)).norm_coe_le_norm ⟨t, ht.1⟩) 2
      have h2 : ‖h10RepL hab (u n)‖ ^ 2 ≤ (1 / 2 : ℝ) * B₀ ^ 2 :=
        (norm_h10RepL_sq_le_half_norm_sq hab (u n)).trans
          (mul_le_mul_of_nonneg_left (hub_u n) (by positivity))
      have h3 : ‖μ n‖ ≤ M₀ := (hM n).trans (le_max_left M 0)
      calc |mdeIntegral (μ n) _ (Icc a b)|
          ≤ ‖h10RepL hab (u n)‖ ^ 2 * ‖μ n‖ := h1
        _ ≤ ((1 / 2 : ℝ) * B₀ ^ 2) * M₀ :=
            mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * M₀ * B₀ ^ 2 := by ring
    have hR_lb : -((1 / 2 : ℝ) * M₀ * B₀ ^ 2) ≤ R n := by
      dsimp only [R]
      linarith [sq_nonneg ‖TauCeti.W1p0.valueL (u n)‖, (abs_le.mp hmde_bd).1]
    rw [hform_eq (μ n) (u n)]
    dsimp only [R] at hR_lb
    linarith [hub_u n]
  have hcob_sturm : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ sturmForm hab (μ n) (u n) (u n)) :=
    Filter.isCoboundedUnder_ge_of_le atTop hsturm_ub
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rw [hform_eq μ₀ w] at hr
  let δ : ℝ := (‖w‖ ^ 2 - R₀ - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hbdd_u : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖ ^ 2) :=
    ⟨(0 : ℝ), Filter.Eventually.of_forall (p := fun n : ℕ ↦ ‖u n‖ ^ 2 ≥ 0)
      fun n ↦ ge_iff_le.mpr (sq_nonneg ‖u n‖)⟩
  have h_norm_ev : ∀ᶠ n in atTop, r + R₀ + δ < ‖u n‖ ^ 2 :=
    Filter.eventually_lt_of_lt_liminf (by dsimp only [δ]; linarith [hnorm_liminf]) hbdd_u
  have h_R_ev : ∀ᶠ n in atTop, R n < R₀ + δ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR δ hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.2]
  refine Filter.le_liminf_of_le hcob_sturm ?_
  filter_upwards [h_norm_ev, h_R_ev] with n hn₁ hn₂
  rw [hform_eq (μ n) (u n)]
  dsimp only [R] at hn₂
  linarith

end WeakStarLowerSemicontinuity

/-! ### 3. Weak* continuity of Dirichlet eigenvalues -/

section WeakStarContinuityOfEigenvalues

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma sturmForm_smul_self (hab : a < b) (ν : RadonSignedMeasure (Icc a b))
    (c : ℝ) (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab ν (c • u) (c • u) = c ^ 2 * sturmForm hab ν u u := by
  rw [← sturmFormL_apply, map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, sturmFormL_apply]
  ring

private lemma mdeIntegral_sum_finset {ι : Type*} (s : Finset ι)
    (μ : RadonSignedMeasure (Icc a b)) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc a b)) :
    mdeIntegral μ (fun t ↦ ∑ i ∈ s, f i t) (Icc a b) =
      ∑ i ∈ s, mdeIntegral μ (f i) (Icc a b) := by
  classical
  have hcont_sum : ∀ (t : Finset ι), (∀ i ∈ t, ContinuousOn (f i) (Icc a b)) →
      ContinuousOn (fun x ↦ ∑ j ∈ t, f j x) (Icc a b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuousOn_const
    | @insert i t hi ih =>
      intro ht
      simp only [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty =>
    change mdeIntegral μ (0 : ℝ → ℝ) (Icc a b) = 0
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : ContinuousOn (f i) (Icc a b) := hf i (Finset.mem_insert_self i s)
    have h2 : ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) (Icc a b) :=
      hcont_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    change mdeIntegral μ (f i + fun t ↦ ∑ j ∈ s, f j t) (Icc a b) = _
    rw [mdeIntegral_add_fun μ h1 h2 (Icc a b), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma mdeIntegral_sq_clm_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hab : a < b) (L : V →L[ℝ] C(Icc a b, ℝ)) (ν : RadonSignedMeasure (Icc a b))
    {k : ℕ} (c : Fin (k + 1) → ℝ) (w : Fin (k + 1) → V) :
    mdeIntegral ν (fun t ↦ L (∑ i : Fin (k + 1), c i • w i) (Set.projIcc a b hab.le t) *
        L (∑ i : Fin (k + 1), c i • w i) (Set.projIcc a b hab.le t)) (Icc a b) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * c j) * mdeIntegral ν
          (fun t ↦ (L (w i) * L (w j)) (Set.projIcc a b hab.le t)) (Icc a b) := by
  have hcont_ij (i j : Fin (k + 1)) : ContinuousOn
      (fun t ↦ (c i * c j) * (L (w i) * L (w j)) (Set.projIcc a b hab.le t)) (Icc a b) :=
    continuousOn_const.mul ((L (w i) * L (w j)).continuous.comp continuous_projIcc).continuousOn
  have hcont_i (i : Fin (k + 1)) : ContinuousOn
      (fun t ↦ ∑ j : Fin (k + 1),
        (c i * c j) * (L (w i) * L (w j)) (Set.projIcc a b hab.le t)) (Icc a b) := by
    classical
    induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hcont_ij i j).add ih
  have hfun : EqOn
      (fun t ↦ L (∑ i : Fin (k + 1), c i • w i) (Set.projIcc a b hab.le t) *
        L (∑ i : Fin (k + 1), c i • w i) (Set.projIcc a b hab.le t))
      (fun t ↦ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * c j) * (L (w i) * L (w j)) (Set.projIcc a b hab.le t)) (Icc a b) := by
    intro t _
    rw [map_sum]
    simp only [map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mdeIntegral_congr_Icc ν hfun (Icc a b),
    mdeIntegral_sum_finset Finset.univ ν _ fun i _ ↦ hcont_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mdeIntegral_sum_finset Finset.univ ν _ fun j _ ↦ hcont_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact mdeIntegral_smul_fun ν (c i * c j) _ (Icc a b)

private lemma exists_coord_bound_of_linearIndependent {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) (hJ : Function.Injective J)
    {k : ℕ} (w : Fin (k + 1) → V) (hli : LinearIndependent ℝ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Fin (k + 1) → ℝ),
      ‖J (∑ i : Fin (k + 1), c i • w i)‖ = 1 → ∀ i : Fin (k + 1), |c i| ≤ C := by
  let f : (Fin (k + 1) → ℝ) → ℝ := fun c ↦ ‖J (∑ i : Fin (k + 1), c i • w i)‖
  have hf_cont : Continuous f := by
    have hlin : Continuous fun c : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), c i • w i := by
      classical
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((continuous_apply i).smul continuous_const).add ih
    exact (J.continuous.comp hlin).norm
  have hS_ne : (Metric.sphere (0 : Fin (k + 1) → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
  have hS_cpt : IsCompact (Metric.sphere (0 : Fin (k + 1) → ℝ) 1) :=
    isCompact_sphere (0 : Fin (k + 1) → ℝ) 1
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, Metric.mem_sphere, dist_self] at hc₀_mem; norm_num at hc₀_mem
  have hδ_pos : 0 < f c₀ := by
    refine norm_pos_iff.mpr fun hJ0 ↦ hc₀_ne ?_
    have hsum0 : ∑ i : Fin (k + 1), c₀ i • w i = 0 := hJ (hJ0.trans (map_zero J).symm)
    exact funext ((Fintype.linearIndependent_iff.mp hli) c₀ hsum0)
  refine ⟨(f c₀)⁻¹, inv_nonneg.mpr hδ_pos.le, fun c hc1 i ↦ ?_⟩
  by_cases hc0 : c = 0
  · rw [hc0, Pi.zero_apply, abs_zero]; exact inv_nonneg.mpr hδ_pos.le
  · have hcnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    let u : Fin (k + 1) → ℝ := (‖c‖)⁻¹ • c
    have hu_mem : u ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hcnorm_pos), inv_mul_cancel₀ hcnorm_pos.ne']
    have hfu : f u = (‖c‖)⁻¹ * f c := by
      have hsum_u : ∑ j : Fin (k + 1), u j • w j = (‖c‖)⁻¹ • ∑ j : Fin (k + 1), c j • w j := by
        simp only [u, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      simp only [f, hsum_u, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hcnorm_pos)]
    have hmin_u : f c₀ ≤ (‖c‖)⁻¹ := by
      have h1 : f c₀ ≤ f u := hc₀_min hu_mem
      rw [hfu] at h1
      change f c₀ ≤ (‖c‖)⁻¹ * ‖J (∑ i : Fin (k + 1), c i • w i)‖ at h1
      rw [hc1, mul_one] at h1
      exact h1
    have hcnorm_le : ‖c‖ ≤ (f c₀)⁻¹ :=
      (le_inv_comm₀ hδ_pos hcnorm_pos).mp hmin_u
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm c i : |c i| ≤ ‖c‖).trans hcnorm_le

private lemma abs_double_sum_mul_sub_le {d : ℕ} (c : Fin d → ℝ) (A B : Fin d → Fin d → ℝ)
    {C_coord δ : ℝ} (hC : 0 ≤ C_coord) (_hδ : 0 ≤ δ)
    (hc : ∀ i, |c i| ≤ C_coord) (hAB : ∀ i j, |B i j - A i j| ≤ δ) :
    |(∑ i : Fin d, ∑ j : Fin d, (c i * c j) * A i j) -
      (∑ i : Fin d, ∑ j : Fin d, (c i * c j) * B i j)| ≤
      ((d : ℝ) * (d : ℝ)) * ((C_coord ^ 2 + 1) * δ) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin d, ((∑ j : Fin d, (c i * c j) * A i j) -
          (∑ j : Fin d, (c i * c j) * B i j))|
      ≤ ∑ i : Fin d, |(∑ j : Fin d, (c i * c j) * A i j) -
          (∑ j : Fin d, (c i * c j) * B i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |(c i * c j) * (A i j - B i j)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [mul_sub]
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (C_coord ^ 2 + 1) * δ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_sub_comm]
        have hcc : |c i| * |c j| ≤ C_coord ^ 2 + 1 := by
          calc |c i| * |c j| ≤ C_coord * C_coord :=
                mul_le_mul (hc i) (hc j) (abs_nonneg _) hC
            _ ≤ C_coord ^ 2 + 1 := by linarith [show C_coord * C_coord = C_coord ^ 2 by ring]
        exact mul_le_mul hcc (hAB i j) (abs_nonneg _) (by positivity)
    _ = ((d : ℝ) * (d : ℝ)) * ((C_coord ^ 2 + 1) * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma abs_sub_le_mul_sq_of_inv_sq_mul {r x y ε : ℝ} (hr : 0 < r)
    (h : |(r ^ 2)⁻¹ * x - (r ^ 2)⁻¹ * y| ≤ ε) :
    |x - y| ≤ ε * r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr2), inv_mul_le_iff₀ hr2] at h
  rwa [mul_comm] at h

private lemma le_mul_sq_of_inv_sq_mul_le {r x B : ℝ} (hr : 0 < r)
    (h : (r ^ 2)⁻¹ * x ≤ B) :
    x ≤ B * r ^ 2 := by
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hr)] at h
  rwa [mul_comm] at h

private lemma sturmForm_tendsto_uniformly_on_span (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    {k : ℕ} (w : Fin (k + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hli : LinearIndependent ℝ w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ Submodule.span ℝ (Set.range w),
      |sturmForm hab (μ n) u u - sturmForm hab μ₀ u u| ≤
        ε * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL u⟫_ℝ := by
  obtain ⟨C_coord, hC_coord_nn, hcoord_bd⟩ :=
    exists_coord_bound_of_linearIndependent TauCeti.W1p0.valueL valueL_h10_injective w hli
  let N_pairs : ℝ := ((k + 1 : ℝ) * (k + 1 : ℝ)) * (C_coord ^ 2 + 1)
  have hN_pairs_pos : 0 < N_pairs := by positivity
  let g_pair (i j : Fin (k + 1)) : C(Icc a b, ℝ) := h10RepL hab (w i) * h10RepL hab (w j)
  have h_pair_lim (i j : Fin (k + 1)) :
      ∀ᶠ n in atTop,
        |mdeIntegral (μ n) (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b) -
          mdeIntegral μ₀ (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b)| ≤
          ε / N_pairs := by
    have ht := tendsto_mdeIntegral_of_tendsto_weakDualIcc hab hμ
      (tendsto_const_nhds (x := g_pair i j))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / N_pairs) (div_pos hε hN_pairs_pos)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd := hN n hn
    rw [Real.dist_eq] at hd
    exact hd.le
  have h_all_pairs : ∀ᶠ n in atTop, ∀ i j : Fin (k + 1),
      |mdeIntegral (μ n) (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b) -
        mdeIntegral μ₀ (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b)| ≤
        ε / N_pairs :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ h_pair_lim i j
  filter_upwards [h_all_pairs] with n hn u huW
  by_cases hu0 : u = 0
  · subst hu0
    have hzero (ν : RadonSignedMeasure (Icc a b)) : sturmForm hab ν 0 0 = 0 := by
      rw [← sturmFormL_apply, map_zero]
    simp [hzero]
  · have hval_pos : 0 < ‖TauCeti.W1p0.valueL u‖ :=
      norm_pos_iff.mpr fun h0 ↦ hu0 (valueL_h10_injective (h0.trans (map_zero _).symm))
    let r : ℝ := ‖TauCeti.W1p0.valueL u‖
    let v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := r⁻¹ • u
    have hvW : v ∈ Submodule.span ℝ (Set.range w) := Submodule.smul_mem _ r⁻¹ huW
    obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvW
    have hv_val : ‖TauCeti.W1p0.valueL (∑ i : Fin (k + 1), c i • w i)‖ = 1 := by
      rw [hc_eq]
      change ‖TauCeti.W1p0.valueL (r⁻¹ • u)‖ = 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hval_pos),
        inv_mul_cancel₀ hval_pos.ne']
    have hc_bound (i : Fin (k + 1)) : |c i| ≤ C_coord := hcoord_bd c hv_val i
    have hdiff_v : |sturmForm hab (μ n) v v - sturmForm hab μ₀ v v| ≤ ε := by
      have hsub : sturmForm hab (μ n) v v - sturmForm hab μ₀ v v =
          mdeIntegral μ₀ (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
            h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) -
          mdeIntegral (μ n) (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
            h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) := by
        rw [sturmForm_def, sturmForm_def]; ring
      have hexpand (ν : RadonSignedMeasure (Icc a b)) :
          mdeIntegral ν (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
            h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b) =
            ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
              (c i * c j) * mdeIntegral ν (fun t ↦ g_pair i j (Set.projIcc a b hab.le t))
                (Icc a b) := by
        rw [← hc_eq]
        exact mdeIntegral_sq_clm_sum hab (h10RepL hab) ν c w
      rw [hsub, hexpand μ₀, hexpand (μ n)]
      refine (abs_double_sum_mul_sub_le c
        (fun i j ↦ mdeIntegral μ₀ (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b))
        (fun i j ↦ mdeIntegral (μ n) (fun t ↦ g_pair i j (Set.projIcc a b hab.le t)) (Icc a b))
        hC_coord_nn (by positivity) hc_bound hn).trans_eq ?_
      push_cast
      dsimp only [N_pairs]
      field_simp [show (k + 1 : ℝ) ≠ 0 by positivity,
        show C_coord ^ 2 + 1 ≠ 0 by positivity]
    have hscale (ν : RadonSignedMeasure (Icc a b)) :
        sturmForm hab ν v v = (r ^ 2)⁻¹ * sturmForm hab ν u u := by
      simpa [v, inv_pow] using sturmForm_smul_self hab ν r⁻¹ u
    rw [hscale (μ n), hscale μ₀] at hdiff_v
    rw [real_inner_self_eq_norm_sq]
    exact abs_sub_le_mul_sq_of_inv_sq_mul hval_pos hdiff_v

private lemma gram_partial_sum_le {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_nonneg : ∀ u : V, 0 ≤ B u u)
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] M}
    {g : ℕ → M} (hg : Orthonormal ℝ g) {κ : ℕ → ℝ} {w : ℕ → V}
    (hJw : ∀ r, J (w r) = g r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J (w r), J v⟫_ℝ)
    (S : Finset ℕ) (v : V) :
    ∑ r ∈ S, κ r * (⟪g r, J v⟫_ℝ) ^ 2 ≤ B v v := by
  classical
  let c : ℕ → ℝ := fun r ↦ ⟪g r, J v⟫_ℝ
  let s : V := ∑ r ∈ S, c r • w r
  have hBww (r₁ r₂ : ℕ) : B (w r₁) (w r₂) = if r₁ = r₂ then κ r₁ else 0 := by
    rw [heig r₁ (w r₂), hJw r₁, hJw r₂]
    by_cases h : r₁ = r₂
    · subst h; simp [hg.1 r₁]
    · simp [h, hg.2 h]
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
    (hsymm : ∀ u v : V, B u v = B v u) {J : V →L[ℝ] M}
    (basis : HilbertBasis ℕ ℝ M) {κ : ℕ → ℝ} {w : ℕ → V}
    (hmono : Monotone κ) (hJw : ∀ r, J (w r) = basis r)
    (heig : ∀ r (v : V), B (w r) v = κ r * ⟪J (w r), J v⟫_ℝ)
    {m : ℕ} {v : V} (hortho : ∀ r < m, ⟪J (w r), J v⟫_ℝ = 0) :
    κ m * ‖J v‖ ^ 2 ≤ B v v := by
  have hpartial (N : ℕ) : κ m * ∑ r ∈ Finset.range N, (basis.repr (J v) r) ^ 2 ≤ B v v := by
    have hgram := gram_partial_sum_le hB_nonneg hsymm basis.orthonormal hJw heig (Finset.range N) v
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans hgram
    rw [basis.repr_apply_apply (J v) r]
    by_cases hrm : r < m
    · have hcr : ⟪basis r, J v⟫_ℝ = 0 := by rw [← hJw r, hortho r hrm]
      simp [hcr]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hrm)) (sq_nonneg _)
  have hparseval : HasSum (fun r : ℕ ↦ (basis.repr (J v) r) ^ 2) (‖J v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr (J v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun r ↦ by simp [Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (κ m)) (Eventually.of_forall hpartial)

private lemma shifted_eigval_le_courantFischer (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {C : ℝ} (hC : (‖μ‖ + 1) * ‖μ‖ / 2 + 1 ≤ C)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))}
    {eigval : ℕ → ℝ} {eigvec : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hmono : Monotone eigval)
    (hval : ∀ n, TauCeti.W1p0.valueL (eigvec n) = basis n)
    (heq : ∀ (n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      sturmForm hab μ (eigvec n) v + C * ⟪TauCeti.W1p0.valueL (eigvec n),
        TauCeti.W1p0.valueL v⟫_ℝ = eigval n * ⟪TauCeti.W1p0.valueL (eigvec n),
          TauCeti.W1p0.valueL v⟫_ℝ)
    (m : ℕ) :
    eigval m - C ≤ (sturmFormL hab μ).toBilinForm.courantFischer
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m := by
  let BC := sturmFormL hab μ + C • (l2FormL (a := a) (b := b))
  have hBC_nn (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : 0 ≤ BC u u :=
    le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ hC u)
  have hBC_symm (u v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : BC u v = BC v u := by
    simp only [BC, add_apply, smul_apply, smul_eq_mul, sturmFormL_apply, l2FormL_apply,
      sturmForm_symm hab μ u v, real_inner_comm]
  have hBC_eig (n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      BC (eigvec n) v = eigval n * ⟪TauCeti.W1p0.valueL (eigvec n), TauCeti.W1p0.valueL v⟫_ℝ := by
    simp only [BC, add_apply, smul_apply, smul_eq_mul, sturmFormL_apply, l2FormL_apply]
    exact heq n v
  have hortho_lb : eigval m ≤ BC.toBilinForm.courantFischer
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m := by
    have hbPos : (l2FormL (a := a) (b := b)).toBilinForm.IsPosDefOn ⊤ := isPosDefOn_l2FormL a b
    have hne_BC : (BC.toBilinForm.courantFischerSet
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m).Nonempty := by
      obtain ⟨r, W, ⟨hWV, hFin, hDim⟩, hr⟩ := sturm_courantFischerSet_nonempty hab μ m
      have hpos : 0 < Module.finrank ℝ W := by rw [hDim]; exact Nat.succ_pos m
      have hbW : (l2FormL (a := a) (b := b)).toBilinForm.IsPosDefOn W :=
        fun u _ hune ↦ hbPos u trivial hune
      refine ⟨r + C, W, ⟨hWV, hFin, hDim⟩, ?_⟩
      rw [← hr, bilinForm_add_smul_eq]
      exact LinearMap.BilinForm.subspaceRayleighSup_add_smul hbW hpos C
    refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le hbPos hne_BC
      (fun i : Fin m ↦ eigvec i.val) fun v _ hortho ↦ ?_
    have hlow := bessel_lower_bound_nat hBC_nn hBC_symm basis hmono hval hBC_eig
      (m := m) (v := v) fun r hr ↦ by
        have h := hortho ⟨r, hr⟩
        simp only [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply] at h
        exact h
    simpa only [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply, real_inner_self_eq_norm_sq]
      using hlow
  have hshift := LinearMap.BilinForm.courantFischer_add_smul
    (a := (sturmFormL hab μ).toBilinForm) (b := (l2FormL (a := a) (b := b)).toBilinForm)
    (V := ⊤) (k := m) C (isPosDefOn_l2FormL a b)
    (sturm_courantFischerSet_nonempty hab μ m) (sturm_courantFischerSet_bddBelow hab μ m)
  rw [← bilinForm_add_smul_eq] at hshift
  linarith

private lemma exists_common_subseq_weak_and_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space (WeakSpace ℝ F)]
    (T : E →L[ℝ] F)
    (h_weak_cpt : ∀ (v : ℕ → E) {R : ℝ}, (∀ k, ‖v k‖ ≤ R) →
      ∃ w : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ E (v (φ k))) atTop (𝓝 (toWeakSpace ℝ E w)))
    (h_clm_cpt : ∀ (v : ℕ → E) {R : ℝ}, (∀ k, ‖v k‖ ≤ R) →
      ∃ g : F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ T (v (φ k))) atTop (𝓝 g)) :
    ∀ (d : ℕ) (u : ℕ → Fin d → E) {R : ℝ},
      (∀ k j, ‖u k j‖ ≤ R) →
      ∃ (w : Fin d → E) (ψ : ℕ → ℕ),
        StrictMono ψ ∧
        (∀ j : Fin d,
          Tendsto (fun k ↦ toWeakSpace ℝ E (u (ψ k) j)) atTop (𝓝 (toWeakSpace ℝ E (w j)))) ∧
        (∀ j : Fin d,
          Tendsto (fun k ↦ T (u (ψ k) j)) atTop (𝓝 (T (w j))))
  | 0, _, _, _ => ⟨Fin.elim0, id, strictMono_id, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | d + 1, u, R, hu => by
    obtain ⟨w_last, φ₁, hφ₁_mono, hφ₁_weak⟩ :=
      h_weak_cpt (fun k ↦ u k (Fin.last d)) (fun k ↦ hu k (Fin.last d))
    obtain ⟨g_last, φ₂, hφ₂_mono, hφ₂_rep⟩ :=
      h_clm_cpt (fun k ↦ u (φ₁ k) (Fin.last d)) (fun k ↦ hu (φ₁ k) (Fin.last d))
    have hg_eq : g_last = T w_last := by
      have h1 : Tendsto (fun k ↦ toWeakSpace ℝ F (T (u (φ₁ (φ₂ k)) (Fin.last d)))) atTop
          (𝓝 (toWeakSpace ℝ F (T w_last))) :=
        ((WeakSpace.map T).continuous.tendsto _).comp
          (hφ₁_weak.comp hφ₂_mono.tendsto_atTop)
      have h2 : Tendsto (fun k ↦ toWeakSpace ℝ F (T (u (φ₁ (φ₂ k)) (Fin.last d)))) atTop
          (𝓝 (toWeakSpace ℝ F g_last)) :=
        ((toWeakSpaceCLM ℝ F).continuous.tendsto _).comp hφ₂_rep
      exact (toWeakSpace ℝ F).injective (tendsto_nhds_unique h2 h1)
    rw [hg_eq] at hφ₂_rep
    obtain ⟨w_init, φ₃, hφ₃_mono, hφ₃_weak, hφ₃_rep⟩ :=
      exists_common_subseq_weak_and_clm T h_weak_cpt h_clm_cpt d
        (fun k (j : Fin d) ↦ u (φ₁ (φ₂ k)) j.castSucc)
        (fun k j ↦ hu (φ₁ (φ₂ k)) j.castSucc)
    refine ⟨Fin.snoc w_init w_last, φ₁ ∘ φ₂ ∘ φ₃,
      hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono), ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [Fin.snoc_last, Function.comp_def] using
          (hφ₁_weak.comp hφ₂_mono.tendsto_atTop).comp hφ₃_mono.tendsto_atTop
      · intro i
        simpa only [Fin.snoc_castSucc, Function.comp_def] using hφ₃_weak i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [Fin.snoc_last, Function.comp_def] using
          hφ₂_rep.comp hφ₃_mono.tendsto_atTop
      · intro i
        simpa only [Fin.snoc_castSucc, Function.comp_def] using hφ₃_rep i

private lemma finrank_span_range_fin {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (w : Fin d → V) (hli : LinearIndependent ℝ w) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = d := by
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_courantFischer_sturmForm_ub (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} (μ₀ : RadonSignedMeasure (Icc a b))
    {M₀ : ℝ} (hM₀ : ∀ n : ℕ, ‖μ n‖ ≤ M₀) (m : ℕ) :
    ∃ B_up : ℝ, ∀ n : ℕ,
      (sturmFormL hab (μ n)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤ B_up := by
  obtain ⟨_, W₀, ⟨hW₀V, hFin₀, hDim₀⟩, _⟩ := sturm_courantFischerSet_nonempty hab μ₀ m
  let bW₀ : Module.Basis (Fin (m + 1)) ℝ W₀ :=
    (Module.finBasis ℝ W₀).reindex (finCongr hDim₀)
  let w₀ : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun i ↦ (bW₀ i).val
  have hli₀ : LinearIndependent ℝ w₀ :=
    bW₀.linearIndependent.map' W₀.subtype (Submodule.ker_subtype W₀)
  have hw₀_range : Submodule.span ℝ (Set.range w₀) = W₀ := by
    have hmap : (⊤ : Submodule ℝ W₀).map W₀.subtype = W₀ := Submodule.map_subtype_top W₀
    rw [← hmap, ← bW₀.span_eq, Submodule.map_span, ← Set.range_comp]; rfl
  obtain ⟨C_c, hC_c_nn, hcoord₀⟩ :=
    exists_coord_bound_of_linearIndependent TauCeti.W1p0.valueL valueL_h10_injective w₀ hli₀
  let S_w : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ ‖w₀ i‖
  have hSw_nn : 0 ≤ S_w := le_trans (norm_nonneg (w₀ 0))
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ ‖w₀ i‖) (Finset.mem_univ 0))
  let K₀ : ℝ := (m + 1 : ℝ) * C_c * S_w
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mul_nonneg (by positivity) hC_c_nn) hSw_nn
  let B_up : ℝ := (1 + (1 / 2 : ℝ) * M₀) * K₀ ^ 2
  refine ⟨B_up, fun n ↦ LinearMap.BilinForm.courantFischer_le_of_subspace hW₀V hDim₀
    (isPosDefOn_l2FormL a b) (sturm_courantFischerSet_bddBelow hab (μ n) m) fun u huW₀ ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hval_pos : 0 < ‖TauCeti.W1p0.valueL u‖ :=
      norm_pos_iff.mpr fun h0 ↦ hu0 (valueL_h10_injective (h0.trans (map_zero _).symm))
    let r : ℝ := ‖TauCeti.W1p0.valueL u‖
    let v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := r⁻¹ • u
    obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (hw₀_range.symm ▸ Submodule.smul_mem W₀ r⁻¹ huW₀)
    have hv_val : ‖TauCeti.W1p0.valueL (∑ i : Fin (m + 1), c i • w₀ i)‖ = 1 := by
      rw [hc_eq]
      change ‖TauCeti.W1p0.valueL (r⁻¹ • u)‖ = 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hval_pos),
        inv_mul_cancel₀ hval_pos.ne']
    have hv_norm : ‖v‖ ≤ K₀ := by
      have hv_eq : ∑ i : Fin (m + 1), c i • w₀ i = v := hc_eq
      rw [← hv_eq]
      calc ‖∑ i : Fin (m + 1), c i • w₀ i‖
          ≤ ∑ i : Fin (m + 1), ‖c i • w₀ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (m + 1), C_c * S_w := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hcoord₀ c hv_val i)
              (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖w₀ j‖) (Finset.mem_univ i))
              (norm_nonneg _) hC_c_nn
        _ = K₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; dsimp only [K₀]; ring
    have hv_sturm : sturmForm hab (μ n) v v ≤ B_up := by
      have hmde_bd : |mdeIntegral (μ n) (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
          h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b)| ≤ (1 / 2 : ℝ) * M₀ * K₀ ^ 2 := by
        have h1 : |mdeIntegral (μ n) (fun t ↦ h10RepL hab v (Set.projIcc a b hab.le t) *
            h10RepL hab v (Set.projIcc a b hab.le t)) (Icc a b)| ≤ ‖h10RepL hab v‖ ^ 2 * ‖μ n‖ := by
          refine abs_mdeIntegral_le_of_bound (μ n) measurableSet_Icc (sq_nonneg _) fun t _ ↦ ?_
          rw [abs_mul, ← sq]
          have hpt : |h10RepL hab v (Set.projIcc a b hab.le t)| ≤ ‖h10RepL hab v‖ := by
            simpa [Real.norm_eq_abs] using
              (h10RepL hab v).norm_coe_le_norm (Set.projIcc a b hab.le t)
          exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
        have h2 : ‖h10RepL hab v‖ ^ 2 ≤ (1 / 2 : ℝ) * K₀ ^ 2 :=
          (norm_h10RepL_sq_le_half_norm_sq hab v).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) (by positivity))
        calc |mdeIntegral (μ n) _ (Icc a b)| ≤ ‖h10RepL hab v‖ ^ 2 * ‖μ n‖ := h1
          _ ≤ ((1 / 2 : ℝ) * K₀ ^ 2) * M₀ := mul_le_mul h2 (hM₀ n) (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * M₀ * K₀ ^ 2 := by ring
      have hgrad_bd : ⟪TauCeti.W1p.gradient v.val, TauCeti.W1p.gradient v.val⟫_ℝ ≤ K₀ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le v.val) 2).trans
          (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2)
      rw [sturmForm_def]; dsimp only [B_up]; linarith [(abs_le.mp hmde_bd).1]
    have hscale : sturmForm hab (μ n) v v = (r ^ 2)⁻¹ * sturmForm hab (μ n) u u := by
      simpa [v, inv_pow] using sturmForm_smul_self hab (μ n) r⁻¹ u
    rw [hscale] at hv_sturm
    simp only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply, l2FormL_apply,
      real_inner_self_eq_norm_sq]
    exact le_mul_sq_of_inv_sq_mul_le hval_pos hv_sturm

private lemma tendsto_finset_sum_ab {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → ℕ → E} {g : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_smul_linear {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    (T : E →ₗ[ℝ] F) {d : ℕ} (c : Fin d → ℝ) {u : ℕ → Fin d → E} {w : Fin d → E}
    (hu : ∀ i : Fin d, Tendsto (fun k ↦ T (u k i)) atTop (𝓝 (T (w i)))) :
    Tendsto (fun k ↦ T (∑ i : Fin d, c i • u k i)) atTop (𝓝 (T (∑ i : Fin d, c i • w i))) := by
  have h1 (k : ℕ) : T (∑ i : Fin d, c i • u k i) = ∑ i : Fin d, c i • T (u k i) := by
    rw [map_sum]; simp_rw [map_smul]
  have h2 : T (∑ i : Fin d, c i • w i) = ∑ i : Fin d, c i • T (w i) := by
    rw [map_sum]; simp_rw [map_smul]
  simp_rw [h1]; rw [h2]
  exact tendsto_finset_sum_ab Finset.univ fun i _ ↦ (hu i).const_smul (c i)

private lemma inner_clm_sum_smul_of_orthonormal {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) {d : ℕ} (c : Fin d → ℝ) (w : Fin d → V)
    (hortho : ∀ i j : Fin d, ⟪J (w i), J (w j)⟫_ℝ = if i = j then 1 else 0) :
    ⟪J (∑ i : Fin d, c i • w i), J (∑ i : Fin d, c i • w i)⟫_ℝ = ∑ i : Fin d, (c i) ^ 2 := by
  rw [map_sum]; simp_rw [map_smul]; rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, hortho i i,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, hortho i j,
      ite_eq_right_iff.mpr fun h ↦ (hji.symm h).elim]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma bilinForm_apply_sum_smul_of_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {d : ℕ} (e : Fin d → V) (c : Fin d → ℝ)
    (hortho : ∀ i j : Fin d, i ≠ j → B (e i) (e j) = 0) :
    B (∑ i : Fin d, c i • e i) (∑ i : Fin d, c i • e i) =
      ∑ i : Fin d, (c i) ^ 2 * B (e i) (e i) := by
  have h1 : B (∑ i : Fin d, c i • e i) (∑ i : Fin d, c i • e i) =
      ∑ i : Fin d, c i * (∑ j : Fin d, c j * B (e i) (e j)) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji; rw [hortho i j hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma courantFischer_le_of_span_range_fin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : LinearMap.BilinForm ℝ V) {m : ℕ} (w : Fin (m + 1) → V)
    (hortho : ∀ i j : Fin (m + 1), b (w i) (w j) = if i = j then 1 else 0)
    (hb : b.IsPosDefOn ⊤) (hbdd : BddBelow (a.courantFischerSet b ⊤ m))
    {γ : ℝ} (hle : ∀ u ∈ Submodule.span ℝ (Set.range w), a u u ≤ γ * b u u) :
    a.courantFischer b ⊤ m ≤ γ := by
  have hli : LinearIndependent ℝ w :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal b hortho
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range w)
  have _hFin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range w)
  have hDim : Module.finrank ℝ W = m + 1 := finrank_span_range_fin w hli
  exact LinearMap.BilinForm.courantFischer_le_of_subspace (le_top : W ≤ ⊤) hDim hb hbdd hle

private lemma eigen_combo_liminf_le {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (J : V →L[ℝ] M) (Bk : ℕ → LinearMap.BilinForm ℝ V)
    {d : ℕ} {C₀ γ : ℝ} (lam : ℕ → ℕ → ℝ) (e : ℕ → ℕ → V) (g : ℕ → ℕ → M)
    (hpos : ∀ k n, 0 < lam k n)
    (hg : ∀ k, Orthonormal ℝ (g k))
    (hJe : ∀ k n, J (e k n) = g k n)
    (heig : ∀ k n (v : V), Bk k (e k n) v + C₀ * ⟪J (e k n), J v⟫_ℝ = lam k n * ⟪J (e k n), J v⟫_ℝ)
    (hle : ∀ k (j : Fin d), lam k j.val - C₀ ≤ γ)
    (w : Fin d → V)
    (hw_ortho : ∀ i j : Fin d, ⟪J (w i), J (w j)⟫_ℝ = if i = j then 1 else 0)
    (c : Fin d → ℝ) :
    Filter.liminf (fun k ↦ Bk k (∑ i : Fin d, c i • e k i.val) (∑ i : Fin d, c i • e k i.val))
        atTop ≤
      γ * ⟪J (∑ i : Fin d, c i • w i), J (∑ i : Fin d, c i • w i)⟫_ℝ := by
  have hdiag_a (k : ℕ) (i j : Fin d) (hij : i ≠ j) : Bk k (e k i.val) (e k j.val) = 0 := by
    have he := heig k i.val (e k j.val)
    rw [hJe k i.val, hJe k j.val, (hg k).2 (fun heq ↦ hij (Fin.ext heq))] at he; linarith
  have hdiag_i (k : ℕ) (i : Fin d) : Bk k (e k i.val) (e k i.val) = lam k i.val - C₀ := by
    have he := heig k i.val (e k i.val)
    rw [hJe k i.val, real_inner_self_eq_norm_sq, (hg k).1 i.val, one_pow] at he; linarith
  have h_uk_eq (k : ℕ) : Bk k (∑ i : Fin d, c i • e k i.val) (∑ i : Fin d, c i • e k i.val) =
      ∑ i : Fin d, (c i) ^ 2 * (lam k i.val - C₀) := by
    have horth := bilinForm_apply_sum_smul_of_orthogonal
      (Bk k) (fun i : Fin d ↦ e k i.val) c (hdiag_a k)
    simp_rw [hdiag_i k] at horth; exact horth
  have h_u_eq : ⟪J (∑ i : Fin d, c i • w i), J (∑ i : Fin d, c i • w i)⟫_ℝ =
      ∑ i : Fin d, (c i) ^ 2 :=
    inner_clm_sum_smul_of_orthonormal J c w hw_ortho
  have hterm_le (k : ℕ) :
      Bk k (∑ i : Fin d, c i • e k i.val) (∑ i : Fin d, c i • e k i.val) ≤
        γ * ⟪J (∑ i : Fin d, c i • w i), J (∑ i : Fin d, c i • w i)⟫_ℝ := by
    rw [h_uk_eq k, h_u_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (c i) ^ 2 * (lam k i.val - C₀) ≤ (c i) ^ 2 * γ :=
          mul_le_mul_of_nonneg_left (hle k i) (sq_nonneg _)
      _ = γ * (c i) ^ 2 := by ring
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ Bk k (∑ i : Fin d, c i • e k i.val) (∑ i : Fin d, c i • e k i.val)) := by
    refine ⟨-C₀ * (∑ i : Fin d, (c i) ^ 2), Filter.Eventually.of_forall
      (p := fun k : ℕ ↦ Bk k (∑ i : Fin d, c i • e k i.val) (∑ i : Fin d, c i • e k i.val) ≥
        -C₀ * (∑ i : Fin d, (c i) ^ 2)) fun k ↦ ge_iff_le.mpr ?_⟩
    rw [h_uk_eq k, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -C₀ * (c i) ^ 2 = (c i) ^ 2 * (-C₀) := by ring
      _ ≤ (c i) ^ 2 * (lam k i.val - C₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hpos k i.val]) (sq_nonneg _)
  exact Filter.liminf_le_of_frequently_le (Eventually.of_forall hterm_le).frequently hbdd

private lemma weak_limit_combo_form_le (hab : a < b)
    {ν : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hν : Tendsto (fun k ↦ toWeakDualIcc (ν k)) atTop (𝓝 (toWeakDualIcc μ₀)))
    {m : ℕ} {C₀ γ : ℝ}
    {basis_k : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))}
    {eigval_k : ℕ → ℕ → ℝ}
    {eigvec_k : ℕ → ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hpos_k : ∀ k n, 0 < eigval_k k n)
    (hval_k : ∀ k n, TauCeti.W1p0.valueL (eigvec_k k n) = basis_k k n)
    (heq_k : ∀ (k n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      sturmForm hab (ν k) (eigvec_k k n) v +
        C₀ * ⟪TauCeti.W1p0.valueL (eigvec_k k n), TauCeti.W1p0.valueL v⟫_ℝ =
        eigval_k k n * ⟪TauCeti.W1p0.valueL (eigvec_k k n), TauCeti.W1p0.valueL v⟫_ℝ)
    (heig_k_le : ∀ (k : ℕ) (j : Fin (m + 1)), eigval_k k j.val - C₀ ≤ γ)
    {w : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hw_weak : ∀ i : Fin (m + 1),
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (eigvec_k k i.val)) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (w i))))
    (hw_rep : ∀ i : Fin (m + 1),
      Tendsto (fun k ↦ h10RepL hab (eigvec_k k i.val)) atTop (𝓝 (h10RepL hab (w i))))
    (hw_ortho : ∀ i j : Fin (m + 1),
      ⟪TauCeti.W1p0.valueL (w i), TauCeti.W1p0.valueL (w j)⟫_ℝ = if i = j then 1 else 0)
    (c : Fin (m + 1) → ℝ) :
    sturmForm hab μ₀ (∑ i : Fin (m + 1), c i • w i) (∑ i : Fin (m + 1), c i • w i) ≤
      γ * ⟪TauCeti.W1p0.valueL (∑ i : Fin (m + 1), c i • w i),
        TauCeti.W1p0.valueL (∑ i : Fin (m + 1), c i • w i)⟫_ℝ := by
  let u_k : ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    fun k ↦ ∑ i : Fin (m + 1), c i • eigvec_k k i.val
  have hu_k_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (u_k k)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (∑ i : Fin (m + 1), c i • w i))) :=
    tendsto_sum_smul_linear
      (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).toLinearMap c hw_weak
  have hu_k_rep : Tendsto (fun k ↦ h10RepL hab (u_k k)) atTop
      (𝓝 (h10RepL hab (∑ i : Fin (m + 1), c i • w i))) :=
    tendsto_sum_smul_linear (h10RepL hab).toLinearMap c hw_rep
  have hlsc := sturmForm_le_liminf_of_weakTendsto hab hν hu_k_weak hu_k_rep
  have hlim := eigen_combo_liminf_le TauCeti.W1p0.valueL
    (fun k ↦ (sturmFormL hab (ν k)).toBilinForm) eigval_k eigvec_k (fun k n ↦ basis_k k n)
    hpos_k (fun k ↦ (basis_k k).orthonormal) hval_k
    (fun k n v ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply]
      exact heq_k k n v)
    heig_k_le w hw_ortho c
  simp only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply] at hlim
  exact hlsc.trans hlim

private lemma weak_limit_span_form_le (hab : a < b)
    {ν : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hν : Tendsto (fun k ↦ toWeakDualIcc (ν k)) atTop (𝓝 (toWeakDualIcc μ₀)))
    {m : ℕ} {C₀ γ : ℝ}
    {basis_k : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))}
    {eigval_k : ℕ → ℕ → ℝ}
    {eigvec_k : ℕ → ℕ → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hpos_k : ∀ k n, 0 < eigval_k k n)
    (hval_k : ∀ k n, TauCeti.W1p0.valueL (eigvec_k k n) = basis_k k n)
    (heq_k : ∀ (k n : ℕ) (v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      sturmForm hab (ν k) (eigvec_k k n) v +
        C₀ * ⟪TauCeti.W1p0.valueL (eigvec_k k n), TauCeti.W1p0.valueL v⟫_ℝ =
        eigval_k k n * ⟪TauCeti.W1p0.valueL (eigvec_k k n), TauCeti.W1p0.valueL v⟫_ℝ)
    (heig_k_le : ∀ (k : ℕ) (j : Fin (m + 1)), eigval_k k j.val - C₀ ≤ γ)
    {w : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hw_weak : ∀ i : Fin (m + 1),
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (eigvec_k k i.val)) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (w i))))
    (hw_rep : ∀ i : Fin (m + 1),
      Tendsto (fun k ↦ h10RepL hab (eigvec_k k i.val)) atTop (𝓝 (h10RepL hab (w i))))
    (hw_ortho : ∀ i j : Fin (m + 1),
      ⟪TauCeti.W1p0.valueL (w i), TauCeti.W1p0.valueL (w j)⟫_ℝ = if i = j then 1 else 0)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huW : u ∈ Submodule.span ℝ (Set.range w)) :
    sturmForm hab μ₀ u u ≤ γ * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL u⟫_ℝ := by
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
  exact hc_eq ▸ weak_limit_combo_form_le hab hν hpos_k hval_k heq_k heig_k_le hw_weak hw_rep
    hw_ortho c

private lemma eventually_courantFischer_sturmForm_le_add (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (sturmFormL hab (μ n)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      (sturmFormL hab μ₀).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m + ε := by
  let eig₀ : ℝ := (sturmFormL hab μ₀).toBilinForm.courantFischer
    (l2FormL (a := a) (b := b)).toBilinForm ⊤ m
  obtain ⟨_, ⟨W, ⟨hWV, hFin, hDim⟩, rfl⟩, hW_lt⟩ :=
    exists_lt_of_csInf_lt (sturm_courantFischerSet_nonempty hab μ₀ m)
      (lt_add_of_pos_right eig₀ (half_pos hε))
  let bW : Module.Basis (Fin (m + 1)) ℝ W :=
    (Module.finBasis ℝ W).reindex (finCongr hDim)
  let w : Fin (m + 1) → TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun i ↦ (bW i).val
  have hli : LinearIndependent ℝ w :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hw_range : Submodule.span ℝ (Set.range w) = W := by
    have hmap : (⊤ : Submodule ℝ W).map W.subtype = W := Submodule.map_subtype_top W
    rw [← hmap, ← bW.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have hunif := sturmForm_tendsto_uniformly_on_span hab hμ w hli (half_pos hε)
  have hbW : (l2FormL (a := a) (b := b)).toBilinForm.IsPosDefOn W :=
    fun u _ hune ↦ isPosDefOn_l2FormL a b u trivial hune
  filter_upwards [hunif] with n hn
  refine LinearMap.BilinForm.courantFischer_le_of_subspace hWV hDim
    (isPosDefOn_l2FormL a b) (sturm_courantFischerSet_bddBelow hab (μ n) m) fun u huW ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_span : u ∈ Submodule.span ℝ (Set.range w) := by rwa [hw_range]
    have hbpos : 0 < (l2FormL (a := a) (b := b)).toBilinForm u u :=
      isPosDefOn_l2FormL a b u trivial hu0
    have h0_le : (sturmFormL hab μ₀).toBilinForm.rayleighQuotient
        (l2FormL (a := a) (b := b)).toBilinForm u ≤
        (sturmFormL hab μ₀).toBilinForm.subspaceRayleighSup
          (l2FormL (a := a) (b := b)).toBilinForm W :=
      LinearMap.BilinForm.le_subspaceRayleighSup_of_mem hbW huW hu0
    have h0_mul : sturmForm hab μ₀ u u ≤
        (eig₀ + ε / 2) * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL u⟫_ℝ := by
      have h1 := (LinearMap.BilinForm.rayleighQuotient_le_iff hbpos).mp (h0_le.trans hW_lt.le)
      simp only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply, l2FormL_apply] at h1
      exact h1
    have hdiff := (abs_le.mp (hn u hu_span)).2
    simp only [sturmFormL_apply, ContinuousLinearMap.toBilinForm_apply, l2FormL_apply]
    linarith

private lemma courantFischer_sturmForm_le_liminf (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (m : ℕ) {C₀ B_up : ℝ}
    (hC₀_le : ∀ n : ℕ, (‖μ n‖ + 1) * ‖μ n‖ / 2 + 1 ≤ C₀)
    (hB_up : ∀ n : ℕ,
      (sturmFormL hab (μ n)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤ B_up) :
    (sturmFormL hab μ₀).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m ≤
      Filter.liminf (fun n ↦ (sturmFormL hab (μ n)).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m) atTop := by
  let eig : RadonSignedMeasure (Icc a b) → ℝ := fun ν ↦
    (sturmFormL hab ν).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m
  by_contra hlt
  push Not at hlt
  set L : ℝ := Filter.liminf (fun n ↦ eig (μ n)) atTop
  let γ : ℝ := (L + eig μ₀) / 2
  have hL_lt_γ : L < γ := by dsimp only [γ]; linarith
  have hγ_lt_eig : γ < eig μ₀ := by dsimp only [γ]; linarith
  have hfreq : ∃ᶠ n in atTop, eig (μ n) < γ :=
    Filter.frequently_lt_of_liminf_lt
      (Filter.isCoboundedUnder_ge_of_le atTop hB_up) hL_lt_γ
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hex_spec (k : ℕ) :=
    exists_shifted_hilbertBasis_nat_mde hab (μ (φ₀ k)) (hC₀_le (φ₀ k))
  choose basis_k eigval_k eigvec_k hpos_k hmono_k _ hval_k heq_k using hex_spec
  have heig_k_le (k : ℕ) (j : Fin (m + 1)) : eigval_k k j.val - C₀ ≤ γ := by
    have h1 : eigval_k k j.val ≤ eigval_k k m := hmono_k k (Nat.le_of_lt_succ j.isLt)
    have h2 := shifted_eigval_le_courantFischer hab (μ (φ₀ k)) (hC₀_le (φ₀ k))
      (hmono_k k) (hval_k k) (heq_k k) m
    linarith [hφ₀_lt k]
  let R : ℝ := Real.sqrt (2 * max (γ + C₀) 0)
  have hu_bnd (k : ℕ) (j : Fin (m + 1)) : ‖eigvec_k k j.val‖ ≤ R := by
    have hcoerc := sturmFormL_add_smul_coercive_bound hab (μ (φ₀ k)) (hC₀_le (φ₀ k))
      (eigvec_k k j.val)
    simp only [add_apply, smul_apply, smul_eq_mul,
      sturmFormL_apply, l2FormL_apply] at hcoerc
    rw [heq_k k j.val (eigvec_k k j.val), hval_k k j.val, real_inner_self_eq_norm_sq,
      (basis_k k).orthonormal.1 j.val, one_pow, mul_one] at hcoerc
    have hsq : ‖eigvec_k k j.val‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have := le_max_left (γ + C₀) 0
      linarith [heig_k_le k j]
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨w, ψ, hψ_mono, hw_weak, hw_rep⟩ :=
    exists_common_subseq_weak_and_clm (h10RepL hab)
      (fun v {R'} hv ↦ TauCeti.W1p0.exists_subseq_tendsto_toWeakSpace (p := 2)
        (by norm_num) (by norm_num)
        (isBounded_iff_forall_norm_le.mpr ⟨R', Set.forall_mem_range.mpr hv⟩))
      (fun v {R'} hv ↦ exists_tendsto_h10RepL_of_bounded hab hv)
      (m + 1) (fun k (j : Fin (m + 1)) ↦ eigvec_k k j.val) hu_bnd
  have hw_ortho : ∀ i j : Fin (m + 1),
      (l2FormL (a := a) (b := b)).toBilinForm (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    have hlim_ij := tendsto_inner_valueL_of_tendsto_h10RepL hab (hw_rep i) (hw_rep j)
    have hconst_ij (k : ℕ) :
        ⟪TauCeti.W1p0.valueL (eigvec_k (ψ k) i.val),
          TauCeti.W1p0.valueL (eigvec_k (ψ k) j.val)⟫_ℝ = if i = j then 1 else 0 := by
      rw [hval_k (ψ k) i.val, hval_k (ψ k) j.val]
      exact orthonormal_fin_inner_eq_ite (basis_k (ψ k)).orthonormal i j
    simp_rw [hconst_ij] at hlim_ij
    simp only [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply]
    exact tendsto_nhds_unique hlim_ij tendsto_const_nhds
  have hμ_sub : Tendsto (fun k ↦ toWeakDualIcc (μ (φ₀ (ψ k)))) atTop (𝓝 (toWeakDualIcc μ₀)) :=
    hμ.comp (hφ₀_mono.comp hψ_mono).tendsto_atTop
  have heig_le : eig μ₀ ≤ γ :=
    courantFischer_le_of_span_range_fin
      (sturmFormL hab μ₀).toBilinForm (l2FormL (a := a) (b := b)).toBilinForm w hw_ortho
      (isPosDefOn_l2FormL a b) (sturm_courantFischerSet_bddBelow hab μ₀ m) fun u huW ↦ by
        have h := weak_limit_span_form_le hab hμ_sub
          (fun k n ↦ hpos_k (ψ k) n) (fun k n ↦ hval_k (ψ k) n) (fun k n v ↦ heq_k (ψ k) n v)
          (fun k j ↦ heig_k_le (ψ k) j) hw_weak hw_rep
          (fun i j ↦ by
            have ho := hw_ortho i j
            simp only [ContinuousLinearMap.toBilinForm_apply, l2FormL_apply] at ho
            exact ho)
          u huW
        simpa only [ContinuousLinearMap.toBilinForm_apply, sturmFormL_apply, l2FormL_apply] using h
  linarith

/-- **Weak* continuity of Dirichlet eigenvalues**: if `toWeakDualIcc (μ n) → toWeakDualIcc μ₀`
in `WeakDual ℝ C(Icc a b, ℝ)`, then for every `m : ℕ`, the `m`-th Courant–Fischer Dirichlet
eigenvalue of `μ n` converges to that of `μ₀`. -/
theorem tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc (hab : a < b)
    {μ : ℕ → RadonSignedMeasure (Icc a b)} {μ₀ : RadonSignedMeasure (Icc a b)}
    (hμ : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop (𝓝 (toWeakDualIcc μ₀)))
    (m : ℕ) :
    Tendsto (fun n ↦ (sturmFormL hab (μ n)).toBilinForm.courantFischer
      (l2FormL (a := a) (b := b)).toBilinForm ⊤ m) atTop
      (𝓝 ((sturmFormL hab μ₀).toBilinForm.courantFischer
        (l2FormL (a := a) (b := b)).toBilinForm ⊤ m)) := by
  let eig : RadonSignedMeasure (Icc a b) → ℝ := fun ν ↦
    (sturmFormL hab ν).toBilinForm.courantFischer (l2FormL (a := a) (b := b)).toBilinForm ⊤ m
  obtain ⟨M, hM⟩ := norm_le_of_tendsto_weakDualIcc hμ
  let M₀ : ℝ := max M ‖μ₀‖
  have hM₀ (n : ℕ) : ‖μ n‖ ≤ M₀ := (hM n).trans (le_max_left M ‖μ₀‖)
  let C₀ : ℝ := (M₀ + 1) * M₀ / 2 + 1
  have hC₀_le (n : ℕ) : (‖μ n‖ + 1) * ‖μ n‖ / 2 + 1 ≤ C₀ := by
    have hn : ‖μ n‖ ≤ M₀ := hM₀ n
    have hnn : 0 ≤ ‖μ n‖ := norm_nonneg _
    have hprod : (‖μ n‖ + 1) * ‖μ n‖ ≤ (M₀ + 1) * M₀ := by nlinarith
    dsimp only [C₀]; linarith
  have heig_lb (n : ℕ) : -C₀ ≤ eig (μ n) :=
    negative_shift_le_courantFischer hab (μ n) (hC₀_le n) m
  obtain ⟨B_up, hB_up⟩ := exists_courantFischer_sturmForm_ub hab μ₀ hM₀ m
  have hlower : eig μ₀ ≤ Filter.liminf (fun n ↦ eig (μ n)) atTop :=
    courantFischer_sturmForm_le_liminf hab hμ m hC₀_le hB_up
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (eventually_courantFischer_sturmForm_le_add hab hμ m (half_pos hε))
  have hbdd_eig : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ eig (μ n)) :=
    ⟨-C₀, Filter.Eventually.of_forall (p := fun n : ℕ ↦ eig (μ n) ≥ -C₀)
      fun n ↦ ge_iff_le.mpr (heig_lb n)⟩
  have h_gt_ev : ∀ᶠ n in atTop, eig μ₀ - ε / 2 < eig (μ n) :=
    Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (sub_lt_self (eig μ₀) (half_pos hε)) hlower) hbdd_eig
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h_gt_ev
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  exact ⟨by linarith, by linarith⟩

end WeakStarContinuityOfEigenvalues

/-! ### 4. Non-vacuity witness on `[0, 1]` -/

section Witness

/-- Non-vacuity witness on `[0, 1]`: for `μ_n = (1 / (n + 1 : ℝ)) • lebesgueIcc 0 1`,
`toWeakDualIcc (μ n) → toWeakDualIcc 0`, the Dirichlet eigenvalues `λ_m(μ_n)` are monotone
nondecreasing in `n`, and `λ_m(μ_n) → λ_m(0)` for every `m : ℕ`. -/
theorem tendsto_courantFischer_sturmForm_zero_mul_witness :
    let μ : ℕ → RadonSignedMeasure (Icc (0 : ℝ) 1) :=
      fun n ↦ (1 / ((n : ℝ) + 1)) • lebesgueIcc 0 1
    Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop
        (𝓝 (toWeakDualIcc (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)))) ∧
      (∀ (m : ℕ) {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
        (sturmFormL zero_lt_one (μ n₁)).toBilinForm.courantFischer
            (l2FormL (a := (0 : ℝ)) (b := 1)).toBilinForm ⊤ m ≤
          (sturmFormL zero_lt_one (μ n₂)).toBilinForm.courantFischer
            (l2FormL (a := (0 : ℝ)) (b := 1)).toBilinForm ⊤ m) ∧
      ∀ m : ℕ, Tendsto
        (fun n ↦ (sturmFormL zero_lt_one (μ n)).toBilinForm.courantFischer
          (l2FormL (a := (0 : ℝ)) (b := 1)).toBilinForm ⊤ m)
        atTop
        (𝓝 ((sturmFormL zero_lt_one
          (0 : RadonSignedMeasure (Icc (0 : ℝ) 1))).toBilinForm.courantFischer
            (l2FormL (a := (0 : ℝ)) (b := 1)).toBilinForm ⊤ m)) := by
  intro μ
  have h_weak : Tendsto (fun n ↦ toWeakDualIcc (μ n)) atTop
      (𝓝 (toWeakDualIcc (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)))) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsmul := hcoeff.smul_const (toWeakDualIcc (lebesgueIcc (0 : ℝ) 1))
    simpa only [μ, toWeakDualIcc_smul, toWeakDualIcc_zero, zero_smul] using hsmul
  have h_le : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → μ n₂ ≤ μ n₁ := by
    intro n₁ n₂ hn
    have hleb : (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) ≤ lebesgueIcc 0 1 :=
      lebesgueIcc_nonneg 0 1
    have hc : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      gcongr
    have hdiff : 0 ≤ (1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)) • lebesgueIcc (0 : ℝ) 1 :=
      smul_nonneg (sub_nonneg.mpr hc) hleb
    rwa [sub_smul, sub_nonneg] at hdiff
  exact ⟨h_weak, fun m {_ _} hn ↦ courantFischer_sturmForm_le_of_le zero_lt_one (h_le hn) m,
    fun m ↦ tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one h_weak m⟩

end Witness

end ODE
