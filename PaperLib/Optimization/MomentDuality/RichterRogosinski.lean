module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import PaperLib.Optimization.MomentDuality.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Richter–Rogosinski Theorem and Finite-Support Reduction for Moment Ambiguity Sets

Finite-dimensional convex-hull barycenter theory, the Richter–Rogosinski finite-support
representation for finitely many generalized moments, simplex equality-LP support reduction, and
worst-case expectation reduction over `Optimization.momentAmbiguitySet`:

1. **Convex-hull barycenter and Richter–Rogosinski representation (`MeasureTheory`)**:
   `MeasureTheory.integral_mem_convexHull_image`, `MeasureTheory.exists_finiteSupport_eq_integral`,
   `MeasureTheory.exists_weightVec_eq_integral`, and
   `MeasureTheory.exists_finiteProbMeasure_eq_integral`.
2. **Simplex equality-LP reduction and moment ambiguity reduction (`Optimization`)**:
   `Optimization.exists_sparse_eq_constraint_simplex`,
   `Optimization.exists_finiteSupport_momentAmbiguitySet_le`,
   `Optimization.finiteSupport_iSup_eq_momentAmbiguitySet`, and
   `Optimization.sSup_integral_momentAmbiguitySet_eq_finiteSupport`.
3. **Non-vacuity and sharpness witnesses**:
   `Optimization.richterRogosinski_unitInterval_witness` on `[0, 1]` and
   `Optimization.richterRogosinski_finThree_sharpness_witness` on `Fin 3` (`ι = Fin 2`).

## Main declarations

- `MeasureTheory.integral_mem_convexHull_image`,
  `MeasureTheory.exists_finiteSupport_eq_integral`,
  `MeasureTheory.exists_weightVec_eq_integral`,
  `MeasureTheory.finiteProbMeasure_compl_eq_zero`,
  `MeasureTheory.exists_finiteProbMeasure_eq_integral`.
- `Optimization.exists_sparse_eq_constraint_simplex`,
  `Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff`,
  `Optimization.exists_finiteSupport_momentAmbiguitySet_le`,
  `Optimization.finiteSupport_iSup_eq_momentAmbiguitySet`,
  `Optimization.sSup_integral_momentAmbiguitySet_eq_finiteSupport`.
- `Optimization.richterRogosinski_unitInterval_witness`,
  `Optimization.richterRogosinski_finThree_sharpness_witness`.

## References

* Yiqi Tian, Bo Zeng, *A Primal Perspective on Distributionally Robust Optimization: An
  Investigation on Modeling and Solution Strategies*, arXiv:2608.04123 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace MeasureTheory

/-! ### 1. Finite-Dimensional Barycenter and Richter–Rogosinski Representation -/

section Barycenter

private lemma nonempty_of_compl_measure_zero {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {S : Set Ξ} (hsupp : μ Sᶜ = 0) : S.Nonempty := by
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  simp [hS] at hsupp

private lemma integral_clm_sub_const {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {Φ : Ξ → E} (hΦ : Integrable Φ μ)
    (F : E →L[ℝ] ℝ) (p₀ : E) :
    ∫ ξ, F (Φ ξ - p₀) ∂μ = F ((∫ ξ, Φ ξ ∂μ) - p₀) := by
  have hsub : Integrable (fun ξ ↦ Φ ξ - p₀) μ := hΦ.sub (integrable_const p₀)
  rw [F.integral_comp_comm hsub, integral_sub hΦ (integrable_const p₀), integral_const]
  simp

private lemma integral_mem_affineSpan_of_support {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set Ξ} {Φ : Ξ → E} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (hsupp : μ Sᶜ = 0) (hΦ : Integrable Φ μ) {ξ₀ : Ξ} (hξ₀ : ξ₀ ∈ S) :
    ∫ ξ, Φ ξ ∂μ ∈ affineSpan ℝ (Φ '' S) := by
  let p₀ : E := Φ ξ₀
  have hp₀ : p₀ ∈ affineSpan ℝ (Φ '' S) := subset_affineSpan ℝ _ ⟨ξ₀, hξ₀, rfl⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, vsub_eq_sub]
  set x : E := ∫ ξ, Φ ξ ∂μ
  set V : Submodule ℝ E := (affineSpan ℝ (Φ '' S)).direction
  by_contra hxV
  obtain ⟨F, u, hFu_lt, hFu_gt⟩ :=
    geometric_hahn_banach_point_closed V.convex V.isClosed_of_finiteDimensional hxV
  have hu0 : u < 0 := by simpa using hFu_gt 0 V.zero_mem
  have hF_vanish : ∀ v ∈ V, F v = 0 := fun v hv ↦ by
    by_contra hFv
    have ht_lt : F (((u - 1) / F v) • v) < u := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hFv]; linarith
    exact absurd (hFu_gt (((u - 1) / F v) • v) (V.smul_mem _ hv)) (not_lt_of_ge ht_lt.le)
  have hae : ∀ᵐ ξ ∂μ, F (Φ ξ - p₀) = 0 := by
    filter_upwards [ae_iff.mpr hsupp] with ξ hξ
    refine hF_vanish (Φ ξ - p₀) ?_
    rw [← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem hp₀]
    exact subset_affineSpan ℝ _ ⟨ξ, hξ, rfl⟩
  have h_int_zero : ∫ ξ, F (Φ ξ - p₀) ∂μ = 0 := by rw [integral_congr_ae hae, integral_zero]
  have h_int_eq := integral_clm_sub_const hΦ F p₀
  linarith [h_int_zero, h_int_eq, hFu_lt, hu0]

private lemma affineSpan_shifted_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {p₀ : E} (hp₀ : p₀ ∈ T) :
    affineSpan ℝ {v : (affineSpan ℝ T).direction | (v : E) + p₀ ∈ T} = ⊤ := by
  let V : Submodule ℝ E := (affineSpan ℝ T).direction
  let S₀ : Set V := {v : V | (v : E) + p₀ ∈ T}
  have h0 : (0 : V) ∈ S₀ := by simpa [S₀] using hp₀
  have hsub_span : V ≤ Submodule.map V.subtype (Submodule.span ℝ S₀) := by
    change (affineSpan ℝ T).direction ≤ _
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hyV : y -ᵥ p₀ ∈ V :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hp₀) _).mpr
        (subset_affineSpan ℝ _ hy)
    exact ⟨⟨y -ᵥ p₀, hyV⟩, Submodule.subset_span (by simpa [S₀, vsub_eq_sub] using hy), rfl⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨w', hw', hww'⟩ := hsub_span w.property
  rw [← Subtype.ext hww']
  have hspan_dir : Submodule.span ℝ S₀ = (affineSpan ℝ S₀).direction := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0]
    congr 1; ext v; simp [vsub_eq_sub]
  rw [hspan_dir] at hw'
  rwa [← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ h0),
    vsub_eq_sub, sub_zero]

private lemma mem_convexHull_image_aux {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Ξ → E) (μ : Measure Ξ) [IsProbabilityMeasure μ] (hΦ : Integrable Φ μ) :
    ∀ d : ℕ, ∀ S : Set Ξ, μ Sᶜ = 0 →
      Module.finrank ℝ (affineSpan ℝ (Φ '' S)).direction ≤ d →
      ∫ ξ, Φ ξ ∂μ ∈ convexHull ℝ (Φ '' S) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hsupp hdim
    obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_compl_measure_zero hsupp
    let p₀ : E := Φ ξ₀
    have hp₀_im : p₀ ∈ Φ '' S := ⟨ξ₀, hξ₀, rfl⟩
    let V : Submodule ℝ E := (affineSpan ℝ (Φ '' S)).direction
    set x : E := ∫ ξ, Φ ξ ∂μ
    have hp₀A : p₀ ∈ affineSpan ℝ (Φ '' S) := subset_affineSpan ℝ _ hp₀_im
    have hxV : x - p₀ ∈ V := (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀A _).mpr
      (integral_mem_affineSpan_of_support hsupp hΦ hξ₀)
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | _
    · rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot, sub_eq_zero] at hxV
      exact hxV ▸ subset_convexHull ℝ _ hp₀_im
    · by_contra hx_not
      let S₀ : Set V := {v : V | (v : E) + p₀ ∈ Φ '' S}
      let K₀ : Set V := convexHull ℝ S₀
      have hK₀_conv : Convex ℝ K₀ := convex_convexHull ℝ S₀
      have hK₀_int : (interior K₀).Nonempty :=
        hK₀_conv.interior_nonempty_iff_affineSpan_eq_top.mpr
          ((affineSpan_convexHull S₀).trans (affineSpan_shifted_eq_top hp₀_im))
      let x₀ : V := ⟨x - p₀, hxV⟩
      have hx₀_not_K₀ : x₀ ∉ K₀ := fun hx₀K ↦ by
        let T : V →ᵃ[ℝ] E :=
          { toFun := fun v ↦ (v : E) + p₀
            linear := V.subtype
            map_vadd' := fun v w ↦ by simp [vadd_eq_add, add_assoc] }
        have hT_sub : T '' K₀ ⊆ convexHull ℝ (Φ '' S) := by
          rw [AffineMap.image_convexHull]
          exact convexHull_mono fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hv
        exact hx_not (hT_sub ⟨x₀, hx₀K, by change (x₀ : E) + p₀ = x; simp [x₀]⟩)
      obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point hK₀_conv.interior isOpen_interior
        fun h ↦ hx₀_not_K₀ (interior_subset h)
      have hcl := hK₀_conv.closure_interior_eq_closure_of_nonempty_interior hK₀_int
      have hK₀_le : ∀ v ∈ K₀, f v ≤ f x₀ := fun v hv ↦
        closure_minimal (fun b hb ↦ (hf_lt b hb).le) (isClosed_le f.continuous continuous_const)
          (hcl ▸ subset_closure hv)
      obtain ⟨W, hVW⟩ := V.exists_isCompl
      let F₀ : E →ₗ[ℝ] ℝ := f.toLinearMap.comp (V.projectionOnto W hVW)
      let F : E →L[ℝ] ℝ := ⟨F₀, F₀.continuous_of_finiteDimensional⟩
      have hFV : ∀ v : V, F (v : E) = f v := fun v ↦ by
        simp [F, F₀, Submodule.projectionOnto_apply_left]
      have hS_nonneg : ∀ ξ ∈ S, 0 ≤ F (x - p₀) - F (Φ ξ - p₀) := fun ξ hξ ↦ by
        have hξV : Φ ξ - p₀ ∈ V :=
          (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀A _).mpr
            (subset_affineSpan ℝ _ ⟨ξ, hξ, rfl⟩)
        let v : V := ⟨Φ ξ - p₀, hξV⟩
        have hle := hK₀_le v (subset_convexHull ℝ _ ⟨ξ, hξ, by simp [v]⟩)
        have h1 : F (Φ ξ - p₀) = f v := hFV v
        have h2 : F (x - p₀) = f x₀ := hFV x₀
        linarith
      have hF_int : Integrable (fun ξ ↦ F (Φ ξ - p₀)) μ :=
        F.integrable_comp (hΦ.sub (integrable_const p₀))
      have h_int_zero : ∫ ξ, (F (x - p₀) - F (Φ ξ - p₀)) ∂μ = 0 := by
        rw [integral_sub (integrable_const _) hF_int, integral_const,
          integral_clm_sub_const hΦ F p₀]
        simp [x]
      have hae_eq : ∀ᵐ ξ ∂μ, F (Φ ξ - p₀) = F (x - p₀) := by
        have hz := (integral_eq_zero_iff_of_nonneg_ae
          ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ hS_nonneg ξ hξ)
          ((integrable_const _).sub hF_int)).mp h_int_zero
        filter_upwards [hz] with ξ hξ
        have h0 : F (x - p₀) - F (Φ ξ - p₀) = 0 := hξ
        linarith
      let S' : Set Ξ := {ξ ∈ S | F (Φ ξ - p₀) = F (x - p₀)}
      have hS'_supp : μ (S')ᶜ = 0 := measure_mono_null
        (fun ξ hξ ↦ by by_cases h1 : ξ ∈ S; exacts [Or.inr fun h2 ↦ hξ ⟨h1, h2⟩, Or.inl h1])
        (measure_union_null hsupp (ae_iff.mp hae_eq))
      let V' : Submodule ℝ E := (affineSpan ℝ (Φ '' S')).direction
      have hV'_le_V : V' ≤ V :=
        AffineSubspace.direction_le (affineSpan_mono ℝ (Set.image_mono (Set.sep_subset S _)))
      have hV'_le_ker : V' ≤ LinearMap.ker F.toLinearMap := by
        change (affineSpan ℝ (Φ '' S')).direction ≤ _
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨y₁, ⟨ξ₁, hξ₁, rfl⟩, y₂, ⟨ξ₂, hξ₂, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change F (Φ ξ₁ -ᵥ Φ ξ₂) = 0
        rw [vsub_eq_sub, show Φ ξ₁ - Φ ξ₂ = (Φ ξ₁ - p₀) - (Φ ξ₂ - p₀) by abel, map_sub,
          hξ₁.2, hξ₂.2, sub_self]
      have hV'_lt_V : V' < V := lt_of_le_of_ne hV'_le_V fun heq ↦ by
        obtain ⟨b₀, hb₀⟩ := hK₀_int
        have hfb : f (x₀ - b₀) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr (hf_lt b₀ hb₀).ne'
        have hker : F ((x₀ - b₀ : V) : E) = 0 := hV'_le_ker (by rw [heq]; exact (x₀ - b₀).property)
        rw [hFV] at hker; exact hfb hker
      have hdim' : Module.finrank ℝ V' < d :=
        (Submodule.finrank_lt_finrank_of_lt hV'_lt_V).trans_le hdim
      exact hx_not (convexHull_mono (Set.image_mono (Set.sep_subset S _))
        (ih (Module.finrank ℝ V') hdim' S' hS'_supp le_rfl))

/-- **Finite-dimensional convex-hull barycenter theorem**: if `μ` is a probability measure
supported on `S` (`μ Sᶜ = 0`) and `Φ : Ξ → E` is `μ`-integrable into a finite-dimensional real
normed space `E`, then `∫ ξ, Φ ξ ∂μ` lies in `convexHull ℝ (Φ '' S)`. -/
theorem integral_mem_convexHull_image {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set Ξ} {Φ : Ξ → E} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (hsupp : μ Sᶜ = 0) (hΦ : Integrable Φ μ) :
    ∫ ξ, Φ ξ ∂μ ∈ convexHull ℝ (Φ '' S) :=
  mem_convexHull_image_aux Φ μ hΦ _ S hsupp le_rfl

end Barycenter

section RichterRogosinski

private lemma sum_fin_pad_zero {r n : ℕ} (h : r ≤ n) (u : Fin r → ℝ) :
    (∑ k : Fin n, if hk : k.val < r then u ⟨k.val, hk⟩ else 0) = ∑ j : Fin r, u j := by
  let e : Fin (r + (n - r)) ≃ Fin n := finCongr (Nat.add_sub_of_le h)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h1 : (∑ j : Fin r,
      (if hk : (e (Fin.castAdd (n - r) j)).val < r then
        u ⟨(e (Fin.castAdd (n - r) j)).val, hk⟩ else 0)) = ∑ j : Fin r, u j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [show (e (Fin.castAdd (n - r) j)).val = j.val from rfl]
  have h2 : (∑ j : Fin (n - r),
      (if hk : (e (Fin.natAdd r j)).val < r then
        u ⟨(e (Fin.natAdd r j)).val, hk⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [show ¬ (e (Fin.natAdd r j)).val < r by change ¬ (r + j.val < r); omega]
  rw [h1, h2, add_zero]

private lemma compress_simplex_support {r n : ℕ} {Ξ : Type*} {S : Set Ξ}
    {a₀ : Fin r → Ξ} (ha₀ : ∀ j, a₀ j ∈ S) {p : Fin r → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hcard : (Finset.univ.filter fun j ↦ 0 < p j).card ≤ n) :
    ∃ (a : Fin n → Ξ) (w : Fin n → ℝ), (∀ k, a k ∈ S) ∧ IsWeightVec w ∧
      ∀ φ : Ξ → ℝ, ∑ k, w k * φ (a k) = ∑ j, p j * φ (a₀ j) := by
  classical
  let P : Finset (Fin r) := Finset.univ.filter fun j ↦ 0 < p j
  have hP_ne : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hp_all0 : ∀ j, p j = 0 := fun j ↦ by
      have : ¬ 0 < p j := fun hpos ↦ by
        have hmem : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
        rw [hne] at hmem; simp at hmem
      linarith [hp0 j]
    simp [hp_all0] at hp1
  let m : ℕ := P.card
  let e : Fin m ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let a : Fin n → Ξ := fun k ↦
    if hk : k.val < m then a₀ (e ⟨k.val, hk⟩).val else a₀ (e ⟨0, Finset.card_pos.mpr hP_ne⟩).val
  let w : Fin n → ℝ := fun k ↦ if hk : k.val < m then p (e ⟨k.val, hk⟩).val else 0
  have hsum_eq : ∀ φ : Ξ → ℝ, ∑ k, w k * φ (a k) = ∑ j, p j * φ (a₀ j) := fun φ ↦ by
    have hp_sum_P : ∑ j ∈ P, p j * φ (a₀ j) = ∑ j, p j * φ (a₀ j) :=
      Finset.sum_subset (Finset.subset_univ P) fun j _ hj ↦ by
        have hpj0 : p j = 0 := by
          have hn : ¬ 0 < p j := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          linarith [hp0 j]
        simp [hpj0]
    calc ∑ k, w k * φ (a k)
        = ∑ k : Fin n, if hk : k.val < m then p (e ⟨k.val, hk⟩).val * φ (a₀
            (e ⟨k.val, hk⟩).val) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [a, w]; split_ifs <;> simp
      _ = ∑ j : Fin m, p (e j).val * φ (a₀ (e j).val) :=
          sum_fin_pad_zero hcard (fun j ↦ p (e j).val * φ (a₀ (e j).val))
      _ = ∑ j : P, p j.val * φ (a₀ j.val) := e.sum_comp (fun j : P ↦ p j.val * φ (a₀ j.val))
      _ = ∑ j ∈ P, p j * φ (a₀ j) := Finset.sum_coe_sort P (fun j ↦ p j * φ (a₀ j))
      _ = ∑ j, p j * φ (a₀ j) := hp_sum_P
  have hw_sum : ∑ k, w k = 1 := by simpa using (hsum_eq (fun _ ↦ 1)).trans (by simpa using hp1)
  refine ⟨a, w, fun k ↦ by dsimp [a]; split_ifs <;> exact ha₀ _,
    (isWeightVec_iff w).mpr ⟨fun k ↦ by dsimp [w]; split_ifs; exacts [hp0 _, le_rfl], hw_sum⟩,
    hsum_eq⟩

/-- **Richter–Rogosinski finite-support representation**: for any probability measure `μ` supported
on `S` (`μ Sᶜ = 0`) and any finite family `g : ι → Ξ → ℝ` of `μ`-integrable functions, there
exist at most `Fintype.card ι + 1` points `a : Fin r → Ξ` in `S` and strictly positive weights
`w : Fin r → ℝ` summing to `1` that reproduce all integrals `∫ ξ, g i ξ ∂μ` simultaneously. -/
theorem exists_finiteSupport_eq_integral {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (hsupp : μ Sᶜ = 0) (hg : ∀ i, Integrable (g i) μ) :
    ∃ (r : ℕ), r ≤ Fintype.card ι + 1 ∧
      ∃ (a : Fin r → Ξ) (w : Fin r → ℝ),
        (∀ j, a j ∈ S) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
          ∀ i, ∑ j, w j * g i (a j) = ∫ ξ, g i ξ ∂μ := by
  classical
  let Φ : Ξ → (ι → ℝ) := fun ξ i ↦ g i ξ
  obtain ⟨κ, _, z, w₀, hz_sub, hz_aff, hw₀_pos, hw₀_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull
      (integral_mem_convexHull_image hsupp (Integrable.of_eval hg))
  let r : ℕ := Fintype.card κ
  have hr_le : r ≤ Fintype.card ι + 1 := by
    calc r ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
          AffineIndependent.card_le_finrank_succ hz_aff
      _ ≤ Module.finrank ℝ (ι → ℝ) + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Fintype.card ι + 1 := by rw [Module.finrank_fintype_fun_eq_card]
  let e : Fin r ≃ κ := (Fintype.equivFin κ).symm
  choose a ha_mem ha_eq using fun j : Fin r ↦ hz_sub (Set.mem_range_self (e j))
  let w : Fin r → ℝ := fun j ↦ w₀ (e j)
  refine ⟨r, hr_le, a, w, ha_mem, fun j ↦ hw₀_pos (e j), ?_, fun i ↦ ?_⟩
  · dsimp [w]; exact (e.sum_comp w₀).trans hw₀_sum
  · calc ∑ j, w j * g i (a j) = ∑ j, w₀ (e j) * z (e j) i := by simp_rw [w, ← ha_eq]
      _ = ∑ k : κ, w₀ k * z k i := e.sum_comp (fun k ↦ w₀ k * z k i)
      _ = (∑ k : κ, w₀ k • z k) i := by simp [smul_eq_mul]
      _ = (∫ ξ, Φ ξ ∂μ) i := by rw [hcomb]
      _ = ∫ ξ, g i ξ ∂μ := eval_integral hg i

/-- Zero-padded `Fin (Fintype.card ι + 1)` weight-vector form of
`MeasureTheory.exists_finiteSupport_eq_integral`, not requiring measurable singletons. -/
theorem exists_weightVec_eq_integral {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (hsupp : μ Sᶜ = 0) (hg : ∀ i, Integrable (g i) μ) :
    ∃ (a : Fin (Fintype.card ι + 1) → Ξ) (w : Fin (Fintype.card ι + 1) → ℝ),
      (∀ j, a j ∈ S) ∧ IsWeightVec w ∧
        ∀ i, ∑ j, w j * g i (a j) = ∫ ξ, g i ξ ∂μ := by
  classical
  obtain ⟨r, hr_le, a₀, w₀, ha₀_mem, hw₀_pos, hw₀_sum, h_eq⟩ :=
    exists_finiteSupport_eq_integral hsupp hg
  have hcard : (Finset.univ.filter fun j ↦ 0 < w₀ j).card ≤ Fintype.card ι + 1 :=
    (Finset.card_filter_le _ _).trans (by simpa using hr_le)
  obtain ⟨a, w, ha, hw, hsum⟩ :=
    compress_simplex_support ha₀_mem (fun j ↦ (hw₀_pos j).le) hw₀_sum hcard
  exact ⟨a, w, ha, hw, fun i ↦ (hsum (g i)).trans (h_eq i)⟩

/-- Under measurable singletons, any `MeasureTheory.finiteProbMeasure a w` whose atoms all lie in
`S` assigns measure `0` to `Sᶜ`. -/
theorem finiteProbMeasure_compl_eq_zero {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {S : Set Ξ} {a : ι → Ξ} (ha : ∀ j, a j ∈ S) (w : ι → ℝ) :
    finiteProbMeasure a w Sᶜ = 0 := by
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Finset.sum_eq_zero fun j _ ↦ by
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (ha j))]

/-- **Richter–Rogosinski finite probability measure theorem**: over a measurable space with
measurable singletons, any probability measure `μ` supported on `S` and integrating a finite family
`g : ι → Ξ → ℝ` has the same `g`-moments as a `MeasureTheory.finiteProbMeasure a w` supported on
at most `Fintype.card ι + 1` points of `S`. -/
theorem exists_finiteProbMeasure_eq_integral {Ξ ι : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] {S : Set Ξ} {g : ι → Ξ → ℝ} {μ : Measure Ξ}
    [IsProbabilityMeasure μ] (hsupp : μ Sᶜ = 0) (hg : ∀ i, Integrable (g i) μ) :
    ∃ (a : Fin (Fintype.card ι + 1) → Ξ) (w : Fin (Fintype.card ι + 1) → ℝ),
      (∀ j, a j ∈ S) ∧ IsWeightVec w ∧
        (∀ i, ∑ j, w j * g i (a j) = ∫ ξ, g i ξ ∂μ) ∧
        ∀ i, ∫ ξ, g i ξ ∂finiteProbMeasure a w = ∫ ξ, g i ξ ∂μ := by
  obtain ⟨a, w, ha, hw, hsum⟩ := exists_weightVec_eq_integral hsupp hg
  refine ⟨a, w, ha, hw, hsum, fun i ↦ ?_⟩
  rw [integral_finiteProbMeasure a hw.nonneg (g i)]
  simpa [smul_eq_mul] using hsum i

end RichterRogosinski

end MeasureTheory

namespace Optimization

open MeasureTheory

/-! ### 2. Equality-LP Support Reduction and Moment Ambiguity Reduction -/

section SimplexReduction

private lemma exists_simplex_kernel_dir {r : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin r → ℝ) (E : ι → Fin r → ℝ) {I : Finset (Fin r)}
    (hlt : Fintype.card ι + 1 < I.card) :
    ∃ u : Fin r → ℝ, u ≠ 0 ∧ (∑ j, u j = 0) ∧ (∀ i, ∑ j, E i j * u j = 0) ∧
      (0 ≤ ∑ j, u j * c j) ∧ ∀ j, j ∉ I → u j = 0 := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (ℝ × (ι → ℝ)) :=
    { toFun := fun v ↦ (∑ j : I, v j, fun i ↦ ∑ j : I, E i j.val * v j)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext <;> simp [Finset.mul_sum, mul_left_comm] }
  have hfin_lt : Module.finrank ℝ (ℝ × (ι → ℝ)) < Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, add_comm]
    exact hlt
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot); omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv₀_eq : L v₀ = 0 := LinearMap.mem_ker.mp hv₀_mem
  let u₀ : Fin r → ℝ := fun j ↦ if hj : j ∈ I then v₀ ⟨j, hj⟩ else 0
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hv₀_ne (by
    ext ⟨j, hj⟩; simpa [u₀, hj] using congrFun h0 j)
  have hu₀_sum : ∑ j, u₀ j = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj ↦ by simp [u₀, hj]),
      ← Finset.sum_coe_sort I u₀]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [u₀, j.property]).trans (congrArg Prod.fst hv₀_eq)
  have hu₀_E : ∀ i, ∑ j, E i j * u₀ j = 0 := fun i ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj ↦ by simp [u₀, hj]),
      ← Finset.sum_coe_sort I (fun j ↦ E i j * u₀ j)]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [u₀, j.property]).trans
      (congrFun (congrArg Prod.snd hv₀_eq) i)
  let u : Fin r → ℝ := if 0 ≤ ∑ j, u₀ j * c j then u₀ else -u₀
  refine ⟨u, ?_, ?_, fun i ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · dsimp [u]; split_ifs; exacts [hu₀_ne, neg_ne_zero.mpr hu₀_ne]
  · dsimp [u]; split_ifs; exacts [hu₀_sum, by simp [hu₀_sum]]
  · dsimp [u]; split_ifs; exacts [hu₀_E i, by simp [mul_neg, hu₀_E i]]
  · dsimp [u]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg]; exact (not_le.mp h).le
  · dsimp [u]; split_ifs <;> simp [u₀, hj]

private lemma exists_sparse_eq_constraint_simplex_aux {r : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin r → ℝ) (E : ι → Fin r → ℝ) (d : ι → ℝ) :
    ∀ k : ℕ, ∀ q : Fin r → ℝ,
      q ∈ probSimplex r → (∀ i, ∑ j, E i j * q j = d i) →
      (Finset.univ.filter fun j ↦ 0 < q j).card ≤ k →
      ∃ p ∈ probSimplex r, (∀ i, ∑ j, E i j * p j = d i) ∧
        ∑ j, q j * c j ≤ ∑ j, p j * c j ∧
        (Finset.univ.filter fun j ↦ 0 < p j).card ≤ Fintype.card ι + 1 ∧
        ∀ j, p j ≠ 0 → q j ≠ 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hq hEq hk
    let I : Finset (Fin r) := Finset.univ.filter fun j ↦ 0 < q j
    by_cases hle : I.card ≤ Fintype.card ι + 1
    · exact ⟨q, hq, hEq, le_rfl, hle, fun _ h ↦ h⟩
    obtain ⟨u, hu_ne, hu_sum, hu_E, hu_obj, hu_zero⟩ :=
      exists_simplex_kernel_dir c E (lt_of_not_ge hle)
    let Jneg : Finset (Fin r) := I.filter fun j ↦ u j < 0
    have hJneg_ne : Jneg.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hu_nn : ∀ j ∈ Finset.univ, 0 ≤ u j := fun j _ ↦ by
        by_cases hjI : j ∈ I
        · by_contra hlt_u
          push Not at hlt_u
          have hmem : j ∈ Jneg := Finset.mem_filter.mpr ⟨hjI, hlt_u⟩
          rw [hne] at hmem; simp at hmem
        · rw [hu_zero j hjI]
      exact hu_ne (funext fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg hu_nn).mp hu_sum j
        (Finset.mem_univ j))
    obtain ⟨jStar, hjStar_mem, hjStar_min⟩ :=
      Finset.exists_min_image Jneg (fun j ↦ q j / (-u j)) hJneg_ne
    have hjStar_I : jStar ∈ I := (Finset.mem_filter.mp hjStar_mem).1
    have hjStar_neg : u jStar < 0 := (Finset.mem_filter.mp hjStar_mem).2
    let t : ℝ := q jStar / (-u jStar)
    have ht_pos : 0 < t := div_pos (Finset.mem_filter.mp hjStar_I).2 (neg_pos.mpr hjStar_neg)
    let q' : Fin r → ℝ := fun j ↦ q j + t * u j
    have hq_zero_notI : ∀ j, j ∉ I → q j = 0 := fun j hjI ↦ by
      have : ¬ 0 < q j := fun hpos ↦ hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      linarith [hq.1 j]
    have hq'_nonneg : ∀ j, 0 ≤ q' j := fun j ↦ by
      by_cases hjI : j ∈ I
      · by_cases hju : u j < 0
        · have ht_mul : t * (-u j) ≤ q j :=
            (le_div_iff₀ (neg_pos.mpr hju)).mp (hjStar_min j (Finset.mem_filter.mpr ⟨hjI, hju⟩))
          dsimp [q']; linarith
        · push Not at hju; exact add_nonneg (hq.1 j) (mul_nonneg ht_pos.le hju)
      · simp [q', hq_zero_notI j hjI, hu_zero j hjI]
    have hq'_sum : ∑ j, q' j = 1 := by
      simp [q', Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, hu_sum]
    have hq'_Eq : ∀ i, ∑ j, E i j * q' j = d i := fun i ↦ by
      have hexp : ∑ j, E i j * q' j = (∑ j, E i j * q j) + t * ∑ j, E i j * u j := by
        simp only [q', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, hEq i, hu_E i, mul_zero, add_zero]
    have hq'_obj : ∑ j, q j * c j ≤ ∑ j, q' j * c j := by
      have hexp : ∑ j, q' j * c j = (∑ j, q j * c j) + t * ∑ j, u j * c j := by
        simp only [q', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]; linarith [mul_nonneg ht_pos.le hu_obj]
    let I' : Finset (Fin r) := Finset.univ.filter fun j ↦ 0 < q' j
    have hI'_sub : I' ⊆ I := fun j hj ↦ by
      have hpos : 0 < q' j := (Finset.mem_filter.mp hj).2
      by_contra hjI
      have hq'0 : q' j = 0 := by simp [q', hq_zero_notI j hjI, hu_zero j hjI]
      linarith
    have hjStar_not_I' : jStar ∉ I' := fun hj' ↦ by
      have hpos : 0 < q' jStar := (Finset.mem_filter.mp hj').2
      have h0 : q' jStar = 0 := by
        dsimp [q', t]; have hne : u jStar ≠ 0 := hjStar_neg.ne; field_simp; ring
      linarith
    have hI'_lt : I'.card < k := (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨hI'_sub, fun h ↦ hjStar_not_I' (h ▸ hjStar_I)⟩)).trans_le hk
    obtain ⟨p, hp_mem, hp_Eq, hp_obj, hp_card, hp_supp⟩ :=
      ih I'.card hI'_lt q' ⟨hq'_nonneg, hq'_sum⟩ hq'_Eq le_rfl
    refine ⟨p, hp_mem, hp_Eq, hq'_obj.trans hp_obj, hp_card, fun j hpj ↦ ?_⟩
    have hjI' : j ∈ I' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (hq'_nonneg j).lt_of_ne (hp_supp j hpj).symm⟩
    exact ((Finset.mem_filter.mp (hI'_sub hjI')).2).ne'

/-- **Basic-feasible-solution support reduction for equality-constrained simplex LPs**: any
`q ∈ probSimplex r` satisfying `∀ i, ∑ j, E i j * q j = d i` can be replaced by a point
`p ∈ probSimplex r` with the same equality values, objective value at least `∑ j, q j * c j`,
positive support contained in that of `q`, and at most `Fintype.card ι + 1` strictly positive
coordinates. -/
theorem exists_sparse_eq_constraint_simplex {r : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin r → ℝ) (E : ι → Fin r → ℝ) (d : ι → ℝ) {q : Fin r → ℝ}
    (hq : q ∈ probSimplex r) (hEq : ∀ i, ∑ j, E i j * q j = d i) :
    ∃ p ∈ probSimplex r, (∀ i, ∑ j, E i j * p j = d i) ∧
      ∑ j, q j * c j ≤ ∑ j, p j * c j ∧
      (Finset.univ.filter fun j ↦ 0 < p j).card ≤ Fintype.card ι + 1 ∧
      ∀ j, p j ≠ 0 → q j ≠ 0 :=
  exists_sparse_eq_constraint_simplex_aux c E d _ q hq hEq le_rfl

end SimplexReduction

section MomentReduction

/-- Under measurable singletons, a `MeasureTheory.finiteProbMeasure a w` with atoms in `S` and
weight vector `w` belongs to `momentAmbiguitySet S g c` if and only if its finite-sum moments are
at most `c`. -/
theorem finiteProbMeasure_mem_momentAmbiguitySet_iff
    {Ξ ι : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {κ : Type*} [Fintype κ]
    {a : κ → Ξ} (ha : ∀ k, a k ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) :
    finiteProbMeasure a w ∈ momentAmbiguitySet S g c ↔ ∀ i, ∑ k, w k * g i (a k) ≤ c i := by
  rw [mem_momentAmbiguitySet_iff]
  constructor
  · intro ⟨_, _, _, hle⟩ i
    simpa [integral_finiteProbMeasure a hw.nonneg (g i), smul_eq_mul] using hle i
  · intro hle
    refine ⟨isProbabilityMeasure_finiteProbMeasure a hw, finiteProbMeasure_compl_eq_zero ha w,
      fun i ↦ integrable_finiteProbMeasure a w (g i), fun i ↦ ?_⟩
    simpa [integral_finiteProbMeasure a hw.nonneg (g i), smul_eq_mul] using hle i

/-- **Richter–Rogosinski optimization reduction**: any feasible measure
`μ ∈ momentAmbiguitySet S g c` integrating an objective `f : Ξ → ℝ` is dominated in expectation
by a finitely supported probability measure `finiteProbMeasure a w ∈ momentAmbiguitySet S g c`
with at most `Fintype.card ι + 1` atoms in `S`. -/
theorem exists_finiteSupport_momentAmbiguitySet_le {Ξ ι : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ}
    {f : Ξ → ℝ} {μ : Measure Ξ} (hμ : μ ∈ momentAmbiguitySet S g c) (hf : Integrable f μ) :
    ∃ (a : Fin (Fintype.card ι + 1) → Ξ) (w : Fin (Fintype.card ι + 1) → ℝ),
      (∀ k, a k ∈ S) ∧ IsWeightVec w ∧ finiteProbMeasure a w ∈ momentAmbiguitySet S g c ∧
        ∫ ξ, f ξ ∂μ ≤ ∑ k, w k * f (a k) := by
  classical
  obtain ⟨_, hsupp, hg_int, hle⟩ := (mem_momentAmbiguitySet_iff).mp hμ
  let G : Option ι → Ξ → ℝ := Option.elim' f g
  have hG_int : ∀ o, Integrable (G o) μ := fun o ↦ match o with | none => hf | some i => hg_int i
  obtain ⟨r, _, a₀, q, ha₀_mem, hq_pos, hq_sum, hG_eq⟩ :=
    exists_finiteSupport_eq_integral hsupp hG_int
  have hq_mem : q ∈ probSimplex r :=
    (mem_probSimplex_iff).mpr ⟨fun j ↦ (hq_pos j).le, hq_sum⟩
  obtain ⟨p, hp_mem, hp_Eq, hp_obj, hp_card, _⟩ :=
    exists_sparse_eq_constraint_simplex (fun j ↦ f (a₀ j)) (fun i j ↦ g i (a₀ j))
      (fun i ↦ ∫ ξ, g i ξ ∂μ) hq_mem fun i ↦ by simpa [G, mul_comm] using hG_eq (some i)
  obtain ⟨a, w, ha_mem, hw, hsum_eq⟩ :=
    compress_simplex_support ha₀_mem hp_mem.1 hp_mem.2 hp_card
  refine ⟨a, w, ha_mem, hw, ?_, ?_⟩
  · refine (finiteProbMeasure_mem_momentAmbiguitySet_iff ha_mem hw).mpr fun i ↦ ?_
    rw [hsum_eq (g i)]
    simpa [mul_comm] using (hp_Eq i).le.trans (hle i)
  · rw [hsum_eq f]
    have hfq : ∫ ξ, f ξ ∂μ = ∑ j, q j * f (a₀ j) := by simpa [G] using (hG_eq none).symm
    exact hfq.symm ▸ hp_obj

/-- **Richter–Rogosinski `EReal` supremum identity**: over a measurable space with measurable
singletons and finite moment constraint index `ι`, if `f` is integrable against every measure in
`momentAmbiguitySet S g c`, then the extended-real worst-case expectation over
`momentAmbiguitySet S g c` equals the supremum over finitely supported probability distributions on
at most `Fintype.card ι + 1` atoms in `S`. -/
theorem finiteSupport_iSup_eq_momentAmbiguitySet
    {Ξ ι : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {f : Ξ → ℝ}
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ) :
    (⨆ p : {p : (Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ) //
        (∀ k, p.1 k ∈ S) ∧ IsWeightVec p.2 ∧ ∀ i, ∑ k, p.2 k * g i (p.1 k) ≤ c i},
        ((∑ k, p.val.2 k * f (p.val.1 k) : ℝ) : EReal)) =
      ⨆ μ : momentAmbiguitySet S g c, ((∫ ξ, f ξ ∂μ.val : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨⟨a, w⟩, ha, hw, hle⟩ ↦ ?_
    have hmem := (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mpr hle
    have hint : ((∑ k, w k * f (a k) : ℝ) : EReal) =
        ((∫ ξ, f ξ ∂finiteProbMeasure a w : ℝ) : EReal) := by
      congr 1; rw [integral_finiteProbMeasure a hw.nonneg f]; simp [smul_eq_mul]
    exact hint ▸ le_iSup (fun μ : momentAmbiguitySet S g c ↦ ((∫ ξ, f ξ ∂μ.val : ℝ) : EReal))
      ⟨finiteProbMeasure a w, hmem⟩
  · refine iSup_le fun ⟨μ, hμ⟩ ↦ ?_
    obtain ⟨a, w, ha, hw, hmem, hle⟩ := exists_finiteSupport_momentAmbiguitySet_le hμ (hf μ hμ)
    have hmom := (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mp hmem
    exact (EReal.coe_le_coe_iff.mpr hle).trans
      (le_iSup (fun p : {p : (Fin (Fintype.card ι + 1) → Ξ) ×
          (Fin (Fintype.card ι + 1) → ℝ) //
          (∀ k, p.1 k ∈ S) ∧ IsWeightVec p.2 ∧ ∀ i, ∑ k, p.2 k * g i (p.1 k) ≤ c i} ↦
          ((∑ k, p.val.2 k * f (p.val.1 k) : ℝ) : EReal)) ⟨(a, w), ha, hw, hmom⟩)

/-- **Richter–Rogosinski real supremum identity**: when `f` is integrable and bounded in
expectation over `momentAmbiguitySet S g c`, the real primal supremum equals the supremum over
finitely supported distributions on at most `Fintype.card ι + 1` atoms in `S`. -/
theorem sSup_integral_momentAmbiguitySet_eq_finiteSupport
    {Ξ ι : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Fintype ι]
    {S : Set Ξ} {g : ι → Ξ → ℝ} {c : ι → ℝ} {f : Ξ → ℝ}
    (hf : ∀ μ ∈ momentAmbiguitySet S g c, Integrable f μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c)) :
    sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) =
      sSup ((fun p : (Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ) ↦
          ∑ k, p.2 k * f (p.1 k)) ''
        {p | (∀ k, p.1 k ∈ S) ∧ IsWeightVec p.2 ∧
          ∀ i, ∑ k, p.2 k * g i (p.1 k) ≤ c i}) := by
  let P : Set ((Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ)) :=
    {p | (∀ k, p.1 k ∈ S) ∧ IsWeightVec p.2 ∧ ∀ i, ∑ k, p.2 k * g i (p.1 k) ≤ c i}
  by_cases hne : (momentAmbiguitySet S g c).Nonempty
  · have hP_ne : P.Nonempty := by
      obtain ⟨μ₀, hμ₀⟩ := hne
      obtain ⟨a, w, ha, hw, hmem, _⟩ := exists_finiteSupport_momentAmbiguitySet_le hμ₀ (hf μ₀ hμ₀)
      exact ⟨(a, w), ha, hw, (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mp hmem⟩
    have hsub : ((fun p ↦ ∑ k, p.2 k * f (p.1 k)) '' P) ⊆
        ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) := by
      rintro _ ⟨⟨a, w⟩, ⟨ha, hw, hmom⟩, rfl⟩
      refine ⟨finiteProbMeasure a w,
        (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mpr hmom, ?_⟩
      dsimp only; rw [integral_finiteProbMeasure a hw.nonneg f]; simp [smul_eq_mul]
    have hP_bdd : BddAbove ((fun p ↦ ∑ k, p.2 k * f (p.1 k)) '' P) := hbdd.mono hsub
    refine le_antisymm (csSup_le (hne.image _) ?_) (csSup_le (hP_ne.image _) ?_)
    · rintro _ ⟨μ, hμ, rfl⟩
      obtain ⟨a, w, ha, hw, hmem, hle⟩ := exists_finiteSupport_momentAmbiguitySet_le hμ (hf μ hμ)
      exact hle.trans (le_csSup hP_bdd
        ⟨(a, w), ⟨ha, hw, (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mp hmem⟩, rfl⟩)
    · rintro y hy; exact le_csSup hbdd (hsub hy)
  · have hP_empty : P = ∅ := Set.eq_empty_of_forall_notMem fun ⟨a, w⟩ ⟨ha, hw, hmom⟩ ↦
      hne ⟨finiteProbMeasure a w, (finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mpr hmom⟩
    change sSup ((fun μ ↦ ∫ ξ, f ξ ∂μ) '' momentAmbiguitySet S g c) =
      sSup ((fun p ↦ ∑ k, p.2 k * f (p.1 k)) '' P)
    rw [Set.not_nonempty_iff_eq_empty.mp hne, hP_empty, Set.image_empty, Set.image_empty]

end MomentReduction

/-! ### 3. Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `[0, 1]`: for the Lebesgue probability measure restricted to `[0, 1]` and
`ι = Unit` with `g _ ξ = ξ`, `exists_finiteProbMeasure_eq_integral` yields a 2-point measure
matching `∫ ξ, ξ ∂μ = 1 / 2`, `exists_finiteSupport_momentAmbiguitySet_le` yields a 2-point
feasible measure dominating `∫ ξ, ξ ^ 2 ∂μ = 1 / 3`, and `exists_sparse_eq_constraint_simplex`
reduces a 3-point distribution on `{0, 1/2, 1}` to a 2-point distribution preserving the first
moment and strictly increasing the second moment. -/
theorem richterRogosinski_unitInterval_witness :
    let S : Set ℝ := Set.Icc 0 1
    let g : Unit → ℝ → ℝ := fun _ ξ ↦ ξ
    let c : Unit → ℝ := fun _ ↦ 1 / 2
    let f : ℝ → ℝ := fun ξ ↦ ξ ^ 2
    (∃ (a : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      (∀ k, a k ∈ S) ∧ IsWeightVec w ∧
        ∫ ξ, g () ξ ∂finiteProbMeasure a w = 1 / 2) ∧
    (∃ (a : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      (∀ k, a k ∈ S) ∧ IsWeightVec w ∧ finiteProbMeasure a w ∈ momentAmbiguitySet S g c ∧
        1 / 3 ≤ ∑ k, w k * f (a k)) ∧
    (∃ p ∈ probSimplex 3,
      (∑ j, ![0, 1 / 2, 1] j * p j = 1 / 2) ∧
      (3 / 8 : ℝ) ≤ ∑ j, p j * (![0, 1 / 4, 1] j) ∧
      (Finset.univ.filter fun j ↦ 0 < p j).card ≤ 2) := by
  intro S g c f
  let μ : Measure ℝ := volume.restrict S
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, S]⟩
  have hsupp : μ Sᶜ = 0 := by simp [μ, S, Measure.restrict_apply measurableSet_Icc.compl]
  have hg_int : ∀ i : Unit, Integrable (g i) μ := fun _ ↦
    integrable_of_boundedOn_support hsupp continuous_id.aestronglyMeasurable (C := 1)
      fun ξ hξ ↦ abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
  have hf_int : Integrable f μ :=
    integrable_of_boundedOn_support hsupp (continuous_pow 2).aestronglyMeasurable (C := 1)
      fun ξ hξ ↦ abs_le.mpr ⟨by linarith [sq_nonneg ξ], by nlinarith [hξ.1, hξ.2]⟩
  have hg_val : ∫ ξ, g () ξ ∂μ = 1 / 2 := by
    change ∫ ξ in Set.Icc (0 : ℝ) 1, ξ = 1 / 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hf_val : ∫ ξ, f ξ ∂μ = 1 / 3 := by
    change ∫ ξ in Set.Icc (0 : ℝ) 1, ξ ^ 2 = 1 / 3
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  obtain ⟨a₁, w₁, ha₁, hw₁, _, hmom₁⟩ := exists_finiteProbMeasure_eq_integral hsupp hg_int
  have hμ_mem : μ ∈ momentAmbiguitySet S g c :=
    (mem_momentAmbiguitySet_iff).mpr ⟨hprob, hsupp, hg_int, fun _ ↦ hg_val.le⟩
  obtain ⟨a₂, w₂, ha₂, hw₂, hmem₂, hle₂⟩ := exists_finiteSupport_momentAmbiguitySet_le hμ_mem hf_int
  let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hq_mem : q ∈ probSimplex 3 := (mem_probSimplex_iff).mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [q, Fin.sum_univ_three]; norm_num⟩
  have hq_Eq : ∀ i : Unit, ∑ j : Fin 3, ![0, 1 / 2, 1] j * q j = (1 / 2 : ℝ) := fun _ ↦ by
    simp [q, Fin.sum_univ_three]; norm_num
  obtain ⟨p, hp_mem, hp_Eq, hp_obj, hp_card, _⟩ :=
    exists_sparse_eq_constraint_simplex ![0, 1 / 4, 1] (fun (_ : Unit) j ↦ ![0, 1 / 2, 1] j)
      (fun _ ↦ 1 / 2) hq_mem hq_Eq
  have hq_obj : ∑ j : Fin 3, q j * ![0, 1 / 4, 1] j = 3 / 8 := by
    simp [q, Fin.sum_univ_three]; norm_num
  refine ⟨⟨a₁, w₁, ha₁, hw₁, (hmom₁ ()).trans hg_val⟩,
    ⟨a₂, w₂, ha₂, hw₂, hmem₂, hf_val.symm.trans_le hle₂⟩,
    ⟨p, hp_mem, hp_Eq (), hq_obj ▸ hp_obj, by simpa using hp_card⟩⟩

/-- Sharpness witness on `Fin 3`: for `ι = Fin 2` with moments `g 0 ξ = ξ` and `g 1 ξ = ξ^2`,
the uniform probability measure on `Fin 3` has moment pair `(1, 5 / 3)`, which is reproduced by
3 atoms (`Fintype.card (Fin 2) + 1 = 3`) but by no 2-point convex combination on `Fin 3`. -/
theorem richterRogosinski_finThree_sharpness_witness :
    let μ : Measure (Fin 3) := uniformProbMeasure (id : Fin 3 → Fin 3)
    let g : Fin 2 → Fin 3 → ℝ := fun i ξ ↦ if i = 0 then (ξ : ℝ) else ((ξ : ℝ)) ^ 2
    (∫ ξ, g 0 ξ ∂μ = 1 ∧ ∫ ξ, g 1 ξ ∂μ = 5 / 3) ∧
    (∃ (a : Fin 3 → Fin 3) (w : Fin 3 → ℝ),
      IsWeightVec w ∧ ∀ i, ∫ ξ, g i ξ ∂finiteProbMeasure a w = ∫ ξ, g i ξ ∂μ) ∧
    ¬ ∃ (a : Fin 2 → Fin 3) (w : Fin 2 → ℝ),
      IsWeightVec w ∧ ∀ i, ∑ j, w j * g i (a j) = ∫ ξ, g i ξ ∂μ := by
  intro μ g
  have hm0 : ∫ ξ, g 0 ξ ∂μ = 1 := by
    dsimp [μ]; rw [integral_uniformProbMeasure]; simp [g, Fin.sum_univ_three]; norm_num
  have hm1 : ∫ ξ, g 1 ξ ∂μ = 5 / 3 := by
    dsimp [μ]; rw [integral_uniformProbMeasure]; simp [g, Fin.sum_univ_three]; norm_num
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProbMeasure _
  obtain ⟨a, w, _, hw, _, hmom⟩ := exists_finiteProbMeasure_eq_integral (μ := μ) (S := Set.univ)
    (by simp) (fun (_ : Fin 2) ↦ integrable_finiteProbMeasure _ _ _)
  refine ⟨⟨hm0, hm1⟩, ⟨a, w, hw, hmom⟩, ?_⟩
  rintro ⟨a₂, w₂, hw₂, hmatch⟩
  have hsum : w₂ 0 + w₂ 1 = 1 := by simpa [Fin.sum_univ_two] using hw₂.sum_eq_one
  have h0 : w₂ 0 * (a₂ 0 : ℝ) + w₂ 1 * (a₂ 1 : ℝ) = 1 := by
    simpa [g, Fin.sum_univ_two] using (hmatch 0).trans hm0
  have h1 : w₂ 0 * ((a₂ 0 : ℝ) ^ 2) + w₂ 1 * ((a₂ 1 : ℝ) ^ 2) = 5 / 3 := by
    simpa [g, Fin.sum_univ_two] using (hmatch 1).trans hm1
  generalize hx₀ : a₂ 0 = x₀ at h0 h1; generalize hx₁ : a₂ 1 = x₁ at h0 h1
  fin_cases x₀ <;> fin_cases x₁ <;>
    simp only [Fin.isValue, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 <;> linarith

end Witnesses

end Optimization
