module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Helson–Amemiya–Ito Structure Theory for Integer-Fourier Measures

This module establishes the weak-* / Radon–Nikodym core used in the proof of Cohen's Idempotent
Measure Theorem on compact Hausdorff abelian groups `G`:

1. **Weak-*-to-norm rigidity on fixed total variation**: if `|τ| = |σ|` and `τ` lies in a
   sufficiently small weak-* neighborhood of `σ`, then `‖τ - σ‖ < ε`
   (`MeasureTheory.ComplexRadon.exists_weakDual_nhds_norm_sub_lt`).
2. **Integer-valued Fourier–Stieltjes transforms**: `MeasureTheory.IsIntFourierMeasure`, closed
   under linear integer combinations, character modulation, and weak-* limits, with the unit-norm
   threshold `‖μ‖ < 1 → μ = 0`.
3. **Minimal-norm modulation hull**: for `μ ≠ 0` with `IsIntFourierMeasure μ`, the weak-* closure
   `MeasureTheory.charMulHull μ` of `{charMul γ⁻¹ μ | fourierStieltjes μ γ ≠ 0}` is weak-* compact,
   nonempty, invariant under `charMul γ⁻¹` on `fourierStieltjes ν γ ≠ 0`, and attains its minimum
   norm at some `ν₀ ∈ charMulHull μ`.
4. **Amemiya–Ito subgroup Haar extraction**: for a minimal-norm `ν₀`, its Fourier support consists
   of finitely many cosets of its period subgroup `Λ = periodSubgroup ν₀`; setting `H = Λ^⊥`,
   `ComplexRadon.acPart μ (subgroupHaarMeasure hH)` is a finite `ℤ`-linear combination of distinct
   coset-modulated subgroup Haar measures `charMul γ (subgroupHaarFunctional hH)` with norm `≥ 1`.

## Main declarations

* `MeasureTheory.ComplexRadon.exists_weakDual_nhds_norm_sub_lt`
* `MeasureTheory.IsIntFourierMeasure`
* `MeasureTheory.charMulHull`, `MeasureTheory.exists_min_norm_mem_charMulHull`
* `MeasureTheory.exists_acPart_eq_finsetSum_subgroupHaar`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Total-Variation Sphere Rigidity in `WeakDual` -/

namespace MeasureTheory

namespace ComplexRadon

section MeasureAux

variable {X : Type*} [MeasurableSpace X]

private lemma eq_of_le_of_real_univ_eq {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hle : α ≤ β) (huniv : α.real Set.univ = β.real Set.univ) : α = β := by
  ext s hs
  have hu : α Set.univ = β Set.univ := by
    rw [← ofReal_measureReal (μ := α), ← ofReal_measureReal (μ := β), huniv]
  have h1 := measure_add_measure_compl hs (μ := α)
  have h2 := measure_add_measure_compl hs (μ := β)
  have hle1 : α s ≤ β s := hle s
  have hle2 : α sᶜ ≤ β sᶜ := hle sᶜ
  have hfin3 : α sᶜ ≠ ⊤ := measure_ne_top α sᶜ
  by_contra hne
  have hlt : α s < β s := lt_of_le_of_ne hle1 hne
  have hsum : α s + α sᶜ < β s + β sᶜ := ENNReal.add_lt_add_of_lt_of_le hfin3 hlt hle2
  rw [h1, h2, hu] at hsum
  exact lt_irrefl _ hsum

end MeasureAux

section WeakStarSphere

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- Subadditivity of the total-variation measure under difference: `|μ - ν| ≤ |μ| + |ν|`. -/
theorem totalVariationMeasure_sub_le (μ ν : StrongDual ℂ C(X, ℂ)) :
    totalVariationMeasure (μ - ν) ≤ totalVariationMeasure μ + totalVariationMeasure ν := by
  have hsub : (toDualLinearIsometryEquiv (X := X)).symm (μ - ν) =
      (toDualLinearIsometryEquiv (X := X)).symm μ -
        (toDualLinearIsometryEquiv (X := X)).symm ν :=
    map_sub _ _ _
  change (((toDualLinearIsometryEquiv (X := X)).symm (μ - ν) :
      VectorMeasure.regularSubmodule X ℂ) : ComplexMeasure X).variation ≤ _
  rw [hsub]
  exact VectorMeasure.variation_sub_le

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
private lemma sq_integral_le_real_univ_mul_integral_sq (ρ : Measure X) [IsFiniteMeasure ρ]
    {g : X → ℝ} (hg : Integrable g ρ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) ρ) :
    (∫ x, g x ∂ρ) ^ 2 ≤ ρ.real Set.univ * ∫ x, (g x) ^ 2 ∂ρ := by
  by_cases h0 : ρ.real Set.univ = 0
  · have hρ0 : ρ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← ofReal_measureReal, h0, ENNReal.ofReal_zero]
    simp [hρ0]
  have hpos : 0 < ρ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  let c : ℝ := (∫ x, g x ∂ρ) / ρ.real Set.univ
  have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ (g x) ^ 2 - 2 * c * g x) ρ := hg2.sub (hg.const_mul (2 * c))
  have hexp : ∫ x, (g x - c) ^ 2 ∂ρ =
      ∫ x, (g x) ^ 2 ∂ρ - 2 * c * ∫ x, g x ∂ρ + c ^ 2 * ρ.real Set.univ := by
    rw [show (fun x ↦ (g x - c) ^ 2) = fun x ↦ ((g x) ^ 2 - 2 * c * g x) + c ^ 2 from by
      ext x; ring]
    rw [integral_add h1 (integrable_const _), integral_sub hg2 (hg.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul, mul_comm (ρ.real Set.univ)]
  rw [hexp] at hnonneg
  have hc_mul : c * ρ.real Set.univ = ∫ x, g x ∂ρ := div_mul_cancel₀ _ h0
  nlinarith [sq_nonneg (c * ρ.real Set.univ)]

private lemma norm_sub_lt_of_phase_approx {σ τ : StrongDual ℂ C(X, ℂ)}
    (hτ_var : totalVariationMeasure τ = totalVariationMeasure σ)
    {f : C(X, ℂ)} {ε δ : ℝ} (hε : 0 < ε) (hσ_pos : 0 < (totalVariationMeasure σ).real Set.univ)
    (hδ : δ ≤ ε ^ 2 / (24 * (totalVariationMeasure σ).real Set.univ))
    (hf_int : ∫ x, ‖f x - star (rnPhase σ x)‖ ∂(totalVariationMeasure σ) < δ)
    (hτ_diff : ‖τ f - σ f‖ < δ) : ‖τ - σ‖ < ε := by
  set ρ := totalVariationMeasure σ
  set R : ℝ := ρ.real Set.univ
  let u := rnPhase σ
  let v := rnPhase τ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := ae_norm_rnPhase_eq_one σ
  have hv_ae : ∀ᵐ x ∂ρ, ‖v x‖ = 1 := hτ_var ▸ ae_norm_rnPhase_eq_one τ
  have hu_int : Integrable u ρ := integrable_rnPhase σ
  have hv_int : Integrable v ρ := hτ_var ▸ integrable_rnPhase τ
  have hstar_u_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun x hx ↦ by simp [hx])
  have hint_uv : Integrable (fun x ↦ star (u x) * v x) ρ :=
    Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable
      hu_int.aestronglyMeasurable).mul hv_int.aestronglyMeasurable) 1
      ((hu_ae.and hv_ae).mono fun x ⟨hx1, hx2⟩ ↦ by simp [hx1, hx2])
  have happrox (w : X → ℂ) (hw_ae : ∀ᵐ x ∂ρ, ‖w x‖ = 1) (hw_int : Integrable w ρ)
      (hint_uw : Integrable (fun x ↦ star (u x) * w x) ρ) :
      ‖∫ x, f x * w x ∂ρ - ∫ x, star (u x) * w x ∂ρ‖ < δ := by
    have hint_fw : Integrable (fun x ↦ f x * w x) ρ :=
      hw_int.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
    rw [← integral_sub hint_fw hint_uw]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono_ae (hint_fw.sub hint_uw).norm ((f.integrable ρ).sub hstar_u_int).norm
      (hw_ae.mono fun x hx ↦ ?_)).trans_lt hf_int
    dsimp only [Pi.sub_apply]; rw [← sub_mul, norm_mul, hx, mul_one]
  have h1 : ‖σ f - (R : ℂ)‖ < δ := by
    have hR : (R : ℂ) = ∫ x, star (u x) * u x ∂ρ := by
      have hae : (fun x ↦ star (u x) * u x) =ᵐ[ρ] fun _ ↦ (1 : ℂ) :=
        hu_ae.mono fun x hx ↦ by dsimp only; rw [Complex.star_def, Complex.conj_mul', hx]; norm_num
      rw [integral_congr_ae hae, integral_const, Complex.real_smul, mul_one]
    have hint_uu : Integrable (fun x ↦ star (u x) * u x) ρ :=
      Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable
        hu_int.aestronglyMeasurable).mul hu_int.aestronglyMeasurable) 1
        (hu_ae.mono fun x hx ↦ by simp [hx])
    rw [apply_eq_integral_rnPhase σ f, hR]
    exact happrox u hu_ae hu_int hint_uu
  have h2 : ‖τ f - ∫ x, star (u x) * v x ∂ρ‖ < δ := by
    rw [apply_eq_integral_rnPhase τ f, hτ_var]
    exact happrox v hv_ae hv_int hint_uv
  have h3 : ‖∫ x, star (u x) * v x ∂ρ - (R : ℂ)‖ < 3 * δ := by
    rw [show ∫ x, star (u x) * v x ∂ρ - (R : ℂ) =
      (∫ x, star (u x) * v x ∂ρ - τ f) + (τ f - σ f) + (σ f - (R : ℂ)) from by ring]
    have h2' : ‖∫ x, star (u x) * v x ∂ρ - τ f‖ < δ := by rwa [norm_sub_rev]
    calc ‖(∫ x, star (u x) * v x ∂ρ - τ f) + (τ f - σ f) + (σ f - (R : ℂ))‖
        ≤ ‖∫ x, star (u x) * v x ∂ρ - τ f‖ + ‖τ f - σ f‖ + ‖σ f - (R : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < δ + δ + δ := add_lt_add (add_lt_add h2' hτ_diff) h1
      _ = 3 * δ := by ring
  have hre : R - ∫ x, (star (u x) * v x).re ∂ρ < 3 * δ := by
    have hcomm : (∫ x, star (u x) * v x ∂ρ).re = ∫ x, (star (u x) * v x).re ∂ρ :=
      (Complex.reCLM.integral_comp_comm hint_uv).symm
    have hre_int : (∫ x, star (u x) * v x ∂ρ - (R : ℂ)).re =
        ∫ x, (star (u x) * v x).re ∂ρ - R := by rw [Complex.sub_re, Complex.ofReal_re, hcomm]
    have hle := Complex.abs_re_le_norm (∫ x, star (u x) * v x ∂ρ - (R : ℂ))
    rw [hre_int, abs_sub_comm] at hle
    exact (le_abs_self _).trans_lt (hle.trans_lt h3)
  have hsq : ∫ x, ‖v x - u x‖ ^ 2 ∂ρ < 6 * δ := by
    have hae_sq : (fun x ↦ ‖v x - u x‖ ^ 2) =ᵐ[ρ] fun x ↦ 2 * (1 - (star (u x) * v x).re) := by
      filter_upwards [hu_ae, hv_ae] with x hxu hxv
      have h1u : (u x).re ^ 2 + (u x).im ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq (u x)
        rwa [hxu, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      have h1v : (v x).re ^ 2 + (v x).im ^ 2 = 1 := by
        have h := Complex.normSq_eq_norm_sq (v x)
        rwa [hxv, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith
    have hint_re : Integrable (fun x ↦ (star (u x) * v x).re) ρ :=
      Complex.reCLM.integrable_comp hint_uv
    rw [integral_congr_ae hae_sq, integral_const_mul,
      integral_sub (integrable_const 1) hint_re, integral_const, smul_eq_mul, mul_one]
    linarith
  have hnorm_diff : ‖τ - σ‖ ≤ ∫ x, ‖v x - u x‖ ∂ρ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun g ↦ ?_
    have hsub_g : (τ - σ) g = ∫ x, g x * (v x - u x) ∂ρ := by
      rw [sub_apply, apply_eq_integral_rnPhase τ g, hτ_var, apply_eq_integral_rnPhase σ g,
        ← integral_sub (hv_int.bdd_mul g.continuous.aestronglyMeasurable
          (ae_of_all _ g.norm_coe_le_norm))
          (hu_int.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm))]
      congr 1; ext x; ring
    rw [hsub_g]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((hv_int.sub hu_int).bdd_mul g.continuous.aestronglyMeasurable
        (ae_of_all _ g.norm_coe_le_norm)).norm ((hv_int.sub hu_int).norm.mul_const ‖g‖)
      fun x ↦ ?_).trans_eq (integral_mul_const _ _))
    dsimp only; rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)
  have hint_vu2 : Integrable (fun x ↦ ‖v x - u x‖ ^ 2) ρ :=
    Integrable.of_bound ((hv_int.sub hu_int).norm.aestronglyMeasurable.pow 2) 4
      ((hu_ae.and hv_ae).mono fun x ⟨hxu, hxv⟩ ↦ by
        have hle : ‖v x - u x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hxv, hxu]; norm_num)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (v x - u x)])
  have hcs : (∫ x, ‖v x - u x‖ ∂ρ) ^ 2 ≤ R * ∫ x, ‖v x - u x‖ ^ 2 ∂ρ :=
    sq_integral_le_real_univ_mul_integral_sq ρ (hv_int.sub hu_int).norm hint_vu2
  have h6δ : R * (6 * δ) ≤ ε ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (by norm_num))
      hσ_pos.le).trans_eq ?_
    field_simp [hσ_pos.ne']; ring
  have hlt1 : R * ∫ x, ‖v x - u x‖ ^ 2 ∂ρ < R * (6 * δ) := mul_lt_mul_of_pos_left hsq hσ_pos
  have hlt_sq : (∫ x, ‖v x - u x‖ ∂ρ) ^ 2 < ε ^ 2 := by linarith [sq_pos_of_pos hε]
  have hnn : 0 ≤ ∫ x, ‖v x - u x‖ ∂ρ := integral_nonneg fun _ ↦ norm_nonneg _
  exact hnorm_diff.trans_lt (by nlinarith)

/-- If `σ : StrongDual ℂ C(X, ℂ)` and `ε > 0`, there is a weak-* open neighborhood `U` of
`StrongDual.toWeakDual σ` such that every `τ : StrongDual ℂ C(X, ℂ)` with
`totalVariationMeasure τ = totalVariationMeasure σ` and `StrongDual.toWeakDual τ ∈ U` satisfies
`‖τ - σ‖ < ε`. -/
theorem exists_weakDual_nhds_norm_sub_lt (σ : StrongDual ℂ C(X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (WeakDual ℂ C(X, ℂ)), IsOpen U ∧ StrongDual.toWeakDual σ ∈ U ∧
      ∀ τ : StrongDual ℂ C(X, ℂ),
        totalVariationMeasure τ = totalVariationMeasure σ →
        StrongDual.toWeakDual τ ∈ U → ‖τ - σ‖ < ε := by
  set ρ := totalVariationMeasure σ
  by_cases hσ0 : ‖σ‖ = 0
  · refine ⟨Set.univ, isOpen_univ, trivial, fun τ hτ _ ↦ ?_⟩
    have hτ0 : ‖τ‖ = 0 := by
      rw [← real_totalVariationMeasure_univ, hτ, real_totalVariationMeasure_univ, hσ0]
    rw [norm_eq_zero.mp hτ0, norm_eq_zero.mp hσ0, sub_zero, norm_zero]
    exact hε
  have hρ_pos : 0 < ρ.real Set.univ := by
    rw [real_totalVariationMeasure_univ]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hσ0)
  set R : ℝ := ρ.real Set.univ
  let δ : ℝ := ε ^ 2 / (24 * R)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  let u := rnPhase σ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := ae_norm_rnPhase_eq_one σ
  have hu_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable
      (measurable_rnPhase σ).aestronglyMeasurable) 1 (hu_ae.mono fun x hx ↦ by simp [hx])
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (α := X) (p := 1) (μ := ρ) (𝕜 := ℂ)
    ENNReal.one_ne_top
  obtain ⟨_, ⟨f, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ (hu_int.toL1 (fun x ↦ star (u x)))) δ hδ
  have hf_int : ∫ x, ‖f x - star (u x)‖ ∂ρ < δ := by
    have hnorm : ‖ContinuousMap.toLp 1 ρ ℂ f - hu_int.toL1 (fun x ↦ star (u x))‖ =
        ∫ x, ‖f x - star (u x)‖ ∂ρ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ ℂ f)
        (hu_int.toL1 (fun x ↦ star (u x))),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ρ f, hu_int.coeFn_toL1]
        with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [dist_comm, dist_eq_norm] at hy_dist
    exact hnorm ▸ hy_dist
  let U : Set (WeakDual ℂ C(X, ℂ)) := {ψ | ‖ψ f - σ f‖ < δ}
  have hU_open : IsOpen U :=
    isOpen_lt ((WeakDual.continuous_eval continuous_id f).sub continuous_const).norm
      continuous_const
  exact ⟨U, hU_open, by simp [U, hδ], fun τ hτ_var hτU ↦
    norm_sub_lt_of_phase_approx hτ_var hε hρ_pos le_rfl hf_int hτU⟩

end WeakStarSphere

end ComplexRadon

/-! ### 2. Integer-Valued Fourier–Stieltjes Transforms -/

section IntFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A finite complex Radon functional `μ` has **integer-valued Fourier–Stieltjes transform** if
`fourierStieltjes μ γ ∈ ℤ` for every `γ : PontryaginDual G`. -/
@[expose] def IsIntFourierMeasure (μ : StrongDual ℂ C(G, ℂ)) : Prop :=
  ∀ γ : PontryaginDual G, ∃ k : ℤ, fourierStieltjes μ γ = (k : ℂ)

@[simp, grind =]
theorem isIntFourierMeasure_iff (μ : StrongDual ℂ C(G, ℂ)) :
    IsIntFourierMeasure μ ↔ ∀ γ : PontryaginDual G, ∃ k : ℤ, fourierStieltjes μ γ = (k : ℂ) :=
  Iff.rfl

theorem IsIdempotentMeasure.isIntFourierMeasure {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIdempotentMeasure μ) : IsIntFourierMeasure μ := fun γ ↦ by
  rcases hμ γ with h | h
  · exact ⟨0, by rw [h, Int.cast_zero]⟩
  · exact ⟨1, by rw [h, Int.cast_one]⟩

theorem isIntFourierMeasure_zero : IsIntFourierMeasure (0 : StrongDual ℂ C(G, ℂ)) :=
  fun _ ↦ ⟨0, by simp only [fourierStieltjes_zero, Int.cast_zero]⟩

theorem IsIntFourierMeasure.add {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hν : IsIntFourierMeasure ν) : IsIntFourierMeasure (μ + ν) :=
  fun γ ↦ by
    obtain ⟨k, hk⟩ := hμ γ; obtain ⟨m, hm⟩ := hν γ
    exact ⟨k + m, by rw [fourierStieltjes_add, hk, hm, Int.cast_add]⟩

theorem IsIntFourierMeasure.neg {μ : StrongDual ℂ C(G, ℂ)} (hμ : IsIntFourierMeasure μ) :
    IsIntFourierMeasure (-μ) := fun γ ↦ by
  obtain ⟨k, hk⟩ := hμ γ; exact ⟨-k, by change -(fourierStieltjes μ γ) = _; rw [hk, Int.cast_neg]⟩

theorem IsIntFourierMeasure.sub {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hν : IsIntFourierMeasure ν) : IsIntFourierMeasure (μ - ν) :=
  fun γ ↦ by
    obtain ⟨k, hk⟩ := hμ γ; obtain ⟨m, hm⟩ := hν γ
    exact ⟨k - m, by rw [fourierStieltjes_sub, hk, hm, Int.cast_sub]⟩

theorem IsIntFourierMeasure.int_smul {μ : StrongDual ℂ C(G, ℂ)} (c : ℤ)
    (hμ : IsIntFourierMeasure μ) : IsIntFourierMeasure ((c : ℂ) • μ) := fun γ ↦ by
  obtain ⟨k, hk⟩ := hμ γ; exact ⟨c * k, by rw [fourierStieltjes_smul, hk, Int.cast_mul]⟩

theorem IsIntFourierMeasure.charMul [CompactSpace G] (γ : PontryaginDual G)
    {μ : StrongDual ℂ C(G, ℂ)} (hμ : IsIntFourierMeasure μ) :
    IsIntFourierMeasure (charMul γ μ) := fun χ ↦ by
  rw [fourierStieltjes_charMul]; exact hμ (γ⁻¹ * χ)

private lemma isClosed_range_intCast_complex : IsClosed (Set.range ((↑) : ℤ → ℂ)) := by
  rw [show Set.range ((↑) : ℤ → ℂ) = Complex.ofReal '' Set.range ((↑) : ℤ → ℝ) by
    ext z; simp [Complex.ofReal_intCast]]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
    Int.isClosedEmbedding_coe_real.isClosed_range

/-- The set of integer-Fourier functionals is weak-* closed in `WeakDual ℂ C(G, ℂ)`. -/
theorem isClosed_isIntFourierMeasure :
    IsClosed {ν : WeakDual ℂ C(G, ℂ) | IsIntFourierMeasure (WeakDual.toStrongDual ν)} := by
  have heq : {ν : WeakDual ℂ C(G, ℂ) | IsIntFourierMeasure (WeakDual.toStrongDual ν)} =
      ⋂ γ : PontryaginDual G,
        {ν : WeakDual ℂ C(G, ℂ) |
          ν (PontryaginDual.toContinuousMapℂ γ⁻¹) ∈ Set.range ((↑) : ℤ → ℂ)} := by
    ext ν
    simp only [Set.mem_ofPred_eq, IsIntFourierMeasure, fourierStieltjes_apply, Set.mem_iInter,
      Set.mem_range, eq_comm]
    rfl
  rw [heq]
  exact isClosed_iInter fun γ ↦
    isClosed_range_intCast_complex.preimage (WeakDual.continuous_eval continuous_id _)

section Compact

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- Any integer-Fourier measure with total variation norm strictly less than `1` vanishes. -/
theorem eq_zero_of_isIntFourierMeasure_of_norm_lt_one {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hnorm : ‖μ‖ < 1) : μ = 0 := by
  refine eq_of_fourierStieltjes_eq fun γ ↦ ?_
  obtain ⟨k, hk⟩ := hμ γ
  have hle : ‖fourierStieltjes μ γ‖ ≤ ‖μ‖ := norm_fourierStieltjes_le μ γ
  rw [hk, Complex.norm_intCast] at hle
  have hk0 : k = 0 := by
    have hlt : |(k : ℝ)| < 1 := hle.trans_lt hnorm
    have hlt_int : |k| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hlt_int
    omega
  rw [hk, hk0, Int.cast_zero, fourierStieltjes_zero]

/-- Two integer-Fourier measures whose difference has norm `< 1` must be equal. -/
theorem eq_of_isIntFourierMeasure_of_norm_sub_lt_one {μ ν : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hν : IsIntFourierMeasure ν) (hnorm : ‖μ - ν‖ < 1) :
    μ = ν :=
  sub_eq_zero.mp (eq_zero_of_isIntFourierMeasure_of_norm_lt_one (hμ.sub hν) hnorm)

end Compact

end IntFourier

/-! ### 3. Minimal-Norm Elements in the Modulation Hull -/

section ModulationHull

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]

/-- The weak-* closure of `{charMul γ⁻¹ μ | fourierStieltjes μ γ ≠ 0}` in `WeakDual ℂ C(G, ℂ)`. -/
@[expose] def charMulHull (μ : StrongDual ℂ C(G, ℂ)) : Set (WeakDual ℂ C(G, ℂ)) :=
  closure {ν : WeakDual ℂ C(G, ℂ) |
    ∃ γ : PontryaginDual G, fourierStieltjes μ γ ≠ 0 ∧ ν = StrongDual.toWeakDual (charMul γ⁻¹ μ)}

theorem isClosed_charMulHull (μ : StrongDual ℂ C(G, ℂ)) : IsClosed (charMulHull μ) :=
  isClosed_closure

theorem mem_charMulHull_self {μ : StrongDual ℂ C(G, ℂ)} (h1 : fourierStieltjes μ 1 ≠ 0) :
    StrongDual.toWeakDual μ ∈ charMulHull μ :=
  subset_closure ⟨1, h1, by simp⟩

theorem charMulHull_subset_closedBall (μ : StrongDual ℂ C(G, ℂ)) :
    charMulHull μ ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(G, ℂ)) ‖μ‖ :=
  closure_minimal (by
    rintro _ ⟨γ, _, rfl⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖charMul γ⁻¹ μ‖ ≤ ‖μ‖
    rw [norm_charMul])
    (WeakDual.isClosed_closedBall 0 ‖μ‖)

/-- The character-modulation hull `charMulHull μ` is weak-* compact. -/
theorem isCompact_charMulHull (μ : StrongDual ℂ C(G, ℂ)) : IsCompact (charMulHull μ) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(G, ℂ)) ‖μ‖).of_isClosed_subset
    (isClosed_charMulHull μ) (charMulHull_subset_closedBall μ)

theorem norm_le_of_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)} {ν : WeakDual ℂ C(G, ℂ)}
    (hν : ν ∈ charMulHull μ) : ‖WeakDual.toStrongDual ν‖ ≤ ‖μ‖ := by
  have hmem := charMulHull_subset_closedBall μ hν
  simpa using hmem

theorem isIntFourierMeasure_of_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) {ν : WeakDual ℂ C(G, ℂ)} (hν : ν ∈ charMulHull μ) :
    IsIntFourierMeasure (WeakDual.toStrongDual ν) := by
  refine closure_minimal ?_ isClosed_isIntFourierMeasure hν
  rintro _ ⟨γ, _, rfl⟩
  exact hμ.charMul γ⁻¹

theorem one_le_norm_fourierStieltjes_one_of_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) {ν : WeakDual ℂ C(G, ℂ)} (hν : ν ∈ charMulHull μ) :
    1 ≤ ‖fourierStieltjes (WeakDual.toStrongDual ν) 1‖ := by
  have hclosed : IsClosed {σ : WeakDual ℂ C(G, ℂ) |
      (1 : ℝ) ≤ ‖σ (PontryaginDual.toContinuousMapℂ (1 : PontryaginDual G)⁻¹)‖} :=
    isClosed_le continuous_const (WeakDual.continuous_eval continuous_id _).norm
  refine closure_minimal ?_ hclosed hν
  rintro _ ⟨γ, hγ, rfl⟩
  change (1 : ℝ) ≤ ‖fourierStieltjes (charMul γ⁻¹ μ) 1‖
  rw [fourierStieltjes_charMul, inv_inv, mul_one]
  obtain ⟨k, hk⟩ := hμ γ
  have hk0 : k ≠ 0 := fun h ↦ hγ (by rw [hk, h, Int.cast_zero])
  rw [hk, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hk0

theorem one_le_norm_of_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) {ν : WeakDual ℂ C(G, ℂ)} (hν : ν ∈ charMulHull μ) :
    1 ≤ ‖WeakDual.toStrongDual ν‖ :=
  (one_le_norm_fourierStieltjes_one_of_mem_charMulHull hμ hν).trans
    (norm_fourierStieltjes_le (WeakDual.toStrongDual ν) 1)

/-- Invariance of `charMulHull μ` under inverse-character modulation at nonzero Fourier modes of
an integer-Fourier limit point `ν`. -/
theorem charMul_inv_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)} (hμ : IsIntFourierMeasure μ)
    {ν : WeakDual ℂ C(G, ℂ)} (hν : ν ∈ charMulHull μ)
    {γ : PontryaginDual G} (hγ : fourierStieltjes (WeakDual.toStrongDual ν) γ ≠ 0) :
    StrongDual.toWeakDual (charMul γ⁻¹ (WeakDual.toStrongDual ν)) ∈ charMulHull μ := by
  have hν_int : IsIntFourierMeasure (WeakDual.toStrongDual ν) :=
    isIntFourierMeasure_of_mem_charMulHull hμ hν
  obtain ⟨k, hk⟩ := hν_int γ
  have hk0 : k ≠ 0 := fun h ↦ hγ (by rw [hk, h, Int.cast_zero])
  have h1 : (1 : ℝ) ≤ ‖fourierStieltjes (WeakDual.toStrongDual ν) γ‖ := by
    rw [hk, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hk0
  let W : Set (WeakDual ℂ C(G, ℂ)) :=
    {σ | ‖σ (PontryaginDual.toContinuousMapℂ γ⁻¹) -
      ν (PontryaginDual.toContinuousMapℂ γ⁻¹)‖ < 1 / 2}
  have hW_open : IsOpen W :=
    isOpen_lt ((WeakDual.continuous_eval continuous_id _).sub continuous_const).norm
      continuous_const
  have hνW : ν ∈ W := by simp [W]
  let S₀ : Set (WeakDual ℂ C(G, ℂ)) :=
    {σ | ∃ η : PontryaginDual G, fourierStieltjes μ η ≠ 0 ∧
      σ = StrongDual.toWeakDual (charMul η⁻¹ μ)}
  have hν_clos : ν ∈ closure (S₀ ∩ W) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨σ, hσ⟩ := mem_closure_iff_nhds.mp hν (U ∩ W)
      (Filter.inter_mem hU (hW_open.mem_nhds hνW))
    exact ⟨σ, hσ.1.1, hσ.2, hσ.1.2⟩
  have h_sub : (fun σ : WeakDual ℂ C(G, ℂ) ↦
      StrongDual.toWeakDual (charMul γ⁻¹ (WeakDual.toStrongDual σ))) '' (S₀ ∩ W) ⊆ S₀ := by
    rintro _ ⟨σ, ⟨⟨η, _, rfl⟩, hσW⟩, rfl⟩
    refine ⟨η * γ, ?_, ?_⟩
    · intro hzero
      have hdiff : ‖(0 : ℂ) - fourierStieltjes (WeakDual.toStrongDual ν) γ‖ < 1 / 2 := by
        have hlt : ‖fourierStieltjes (charMul η⁻¹ μ) γ -
            ν (PontryaginDual.toContinuousMapℂ γ⁻¹)‖ < 1 / 2 := hσW
        have hfs : fourierStieltjes (charMul η⁻¹ μ) γ = 0 := by
          rw [fourierStieltjes_charMul, inv_inv, hzero]
        rwa [hfs] at hlt
      rw [zero_sub, norm_neg] at hdiff
      linarith
    · exact DFunLike.ext _ _ fun f ↦ by
        change charMul γ⁻¹ (charMul η⁻¹ μ) f = charMul (η * γ)⁻¹ μ f
        rw [← charMul_mul, mul_inv_rev, mul_comm γ⁻¹ η⁻¹]
  have hcont : Continuous (fun σ : WeakDual ℂ C(G, ℂ) ↦
      StrongDual.toWeakDual (charMul γ⁻¹ (WeakDual.toStrongDual σ))) :=
    continuous_charMul γ⁻¹
  exact closure_mono h_sub (image_closure_subset_closure_image hcont ⟨ν, hν_clos, rfl⟩)

/-- **Amemiya–Ito minimal-norm lemma**: for every nonzero `μ`, the weak-* hull `charMulHull μ`
attains its minimum operator norm at some `ν₀ ∈ charMulHull μ`. -/
theorem exists_min_norm_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)}
    (hne : μ ≠ 0) [IsTopologicalGroup G] [T2Space G] :
    ∃ ν₀ : StrongDual ℂ C(G, ℂ), StrongDual.toWeakDual ν₀ ∈ charMulHull μ ∧
      ∀ ν : WeakDual ℂ C(G, ℂ), ν ∈ charMulHull μ → ‖ν₀‖ ≤ ‖WeakDual.toStrongDual ν‖ := by
  have hγ_ne : ∃ γ : PontryaginDual G, fourierStieltjes μ γ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (eq_of_fourierStieltjes_eq fun γ ↦ by simpa using hall γ)
  obtain ⟨γ₁, hγ₁⟩ := hγ_ne
  have hK_ne : (charMulHull μ).Nonempty := ⟨_, subset_closure ⟨γ₁, hγ₁, rfl⟩⟩
  let S : Set ℝ := (fun ν : WeakDual ℂ C(G, ℂ) ↦ ‖WeakDual.toStrongDual ν‖) '' charMulHull μ
  have hS_ne : S.Nonempty := hK_ne.image _
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩
  let r₀ : ℝ := sInf S
  let F : ℕ → Set (WeakDual ℂ C(G, ℂ)) :=
    fun n ↦ charMulHull μ ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (r₀ + 1 / (n + 1 : ℝ))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
    have hlt : r₀ < r₀ + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨ν, hνK, rfl⟩, hνlt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨ν, hνK, by simpa using hνlt.le⟩
  have hF_compact : ∀ n, IsCompact (F n) := fun n ↦
    (isCompact_charMulHull μ).inter_right (WeakDual.isClosed_closedBall 0 _)
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_charMulHull μ).inter (WeakDual.isClosed_closedBall 0 _)
  have hF_anti : ∀ n : ℕ, F (n + 1) ⊆ F n := fun n ν ⟨hνK, hνB⟩ ↦
    ⟨hνK, by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hνB ⊢
      have hle : r₀ + 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ r₀ + 1 / (n + 1 : ℝ) := by gcongr; norm_num
      exact hνB.trans hle⟩
  obtain ⟨ν₀, hν₀_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne (hF_compact 0) hF_closed
  have hν₀K : ν₀ ∈ charMulHull μ := (Set.mem_iInter.mp hν₀_inter 0).1
  refine ⟨WeakDual.toStrongDual ν₀, hν₀K, fun ν hνK ↦ ?_⟩
  have hle_all : ∀ n : ℕ, ‖WeakDual.toStrongDual ν₀‖ ≤ r₀ + 1 / (n + 1 : ℝ) := fun n ↦ by
    simpa using (Set.mem_iInter.mp hν₀_inter n).2
  have hle_r₀ : ‖WeakDual.toStrongDual ν₀‖ ≤ r₀ :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hle_all n).trans (add_le_add_right hn.le _)
  exact hle_r₀.trans (csInf_le hS_bdd ⟨ν, hνK, rfl⟩)

section CompactBorel

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- Every weak-* limit point `ν ∈ charMulHull μ` satisfies `|ν| ≤ |μ|` as Borel measures. -/
theorem totalVariationMeasure_le_of_mem_charMulHull {μ : StrongDual ℂ C(G, ℂ)}
    {ν : WeakDual ℂ C(G, ℂ)} (hν : ν ∈ charMulHull μ) :
    ComplexRadon.totalVariationMeasure (WeakDual.toStrongDual ν) ≤
      ComplexRadon.totalVariationMeasure μ :=
  ComplexRadon.totalVariationMeasure_le_of_mem_closure (ComplexRadon.totalVariationMeasure μ)
    (fun _ hσ ↦ by
      obtain ⟨γ, _, rfl⟩ := hσ
      exact (totalVariationMeasure_charMul γ⁻¹ μ).le)
    hν

end CompactBorel

end ModulationHull

/-! ### 4. Helson–Amemiya–Ito Subgroup Haar Extraction -/

section AmemiyaIto

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The character-modulation period subgroup of `ν : StrongDual ℂ C(G, ℂ)`. -/
@[expose] def periodSubgroup [CompactSpace G] (ν : StrongDual ℂ C(G, ℂ)) :
    Subgroup (PontryaginDual G) where
  carrier := {γ : PontryaginDual G | charMul γ⁻¹ ν = ν}
  mul_mem' {γ₁ γ₂} h1 h2 := by
    change charMul (γ₁ * γ₂)⁻¹ ν = ν
    change charMul γ₁⁻¹ ν = ν at h1
    change charMul γ₂⁻¹ ν = ν at h2
    rw [mul_inv_rev, charMul_mul, h1, h2]
  one_mem' := by change charMul (1 : PontryaginDual G)⁻¹ ν = ν; simp
  inv_mem' {γ} h := by
    change charMul (γ⁻¹)⁻¹ ν = ν
    change charMul γ⁻¹ ν = ν at h
    have h' : charMul γ (charMul γ⁻¹ ν) = charMul γ ν := congrArg (charMul γ) h
    rw [← charMul_mul, mul_inv_cancel, charMul_one] at h'
    simpa [inv_inv] using h'.symm

@[simp, grind =]
theorem mem_periodSubgroup_iff [CompactSpace G] {ν : StrongDual ℂ C(G, ℂ)}
    {γ : PontryaginDual G} : γ ∈ periodSubgroup ν ↔ charMul γ⁻¹ ν = ν :=
  Iff.rfl

private lemma fourierStieltjes_eq_of_quotient_eq [CompactSpace G] {ν : StrongDual ℂ C(G, ℂ)}
    {γ₁ γ₂ : PontryaginDual G}
    (h : (QuotientGroup.mk γ₁ : PontryaginDual G ⧸ periodSubgroup ν) = QuotientGroup.mk γ₂) :
    fourierStieltjes ν γ₁ = fourierStieltjes ν γ₂ := by
  rw [QuotientGroup.eq] at h
  have hchar : charMul (γ₁⁻¹ * γ₂)⁻¹ ν = ν := mem_periodSubgroup_iff.mp h
  have h1 := congrArg (fun σ ↦ fourierStieltjes σ γ₁) hchar
  rw [fourierStieltjes_charMul, inv_inv] at h1
  have hmul : γ₁⁻¹ * γ₂ * γ₁ = γ₂ := by rw [mul_comm γ₁⁻¹ γ₂, mul_assoc, inv_mul_cancel, mul_one]
  rw [hmul] at h1
  exact h1.symm

section CompactBorel

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private lemma finite_quotient_periodSubgroup_of_min_norm {μ ν₀ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hν₀K : StrongDual.toWeakDual ν₀ ∈ charMulHull μ)
    (hmin : ∀ ν : WeakDual ℂ C(G, ℂ), ν ∈ charMulHull μ → ‖ν₀‖ ≤ ‖WeakDual.toStrongDual ν‖) :
    Set.Finite (QuotientGroup.mk '' {γ : PontryaginDual G | fourierStieltjes ν₀ γ ≠ 0} :
      Set (PontryaginDual G ⧸ periodSubgroup ν₀)) := by
  classical
  set Λ := periodSubgroup ν₀
  set T : Set (PontryaginDual G ⧸ Λ) :=
    QuotientGroup.mk '' {γ : PontryaginDual G | fourierStieltjes ν₀ γ ≠ 0}
  by_contra hinf
  have hT_inf : T.Infinite := hinf
  let _ : Infinite T := hT_inf.to_subtype
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter T)
  let Φ : T → WeakDual ℂ C(G, ℂ) := fun q ↦ StrongDual.toWeakDual (charMul q.val.out⁻¹ ν₀)
  have hΦ_mem : ∀ q : T, Φ q ∈ charMulHull μ := fun q ↦ by
    obtain ⟨γ, hγ, hq⟩ := q.property
    have hq' : (QuotientGroup.mk q.val.out : PontryaginDual G ⧸ Λ) = QuotientGroup.mk γ := by
      rw [QuotientGroup.out_eq', hq]
    have hne : fourierStieltjes ν₀ q.val.out ≠ 0 := by
      rwa [fourierStieltjes_eq_of_quotient_eq hq']
    exact charMul_inv_mem_charMulHull hμ hν₀K hne
  have hΦ_inj : Function.Injective Φ := fun q₁ q₂ heq ↦ by
    have heq' : charMul q₁.val.out⁻¹ ν₀ = charMul q₂.val.out⁻¹ ν₀ :=
      DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun heq f
    have hmem : q₁.val.out⁻¹ * q₂.val.out ∈ Λ := by
      rw [mem_periodSubgroup_iff, mul_inv_rev, inv_inv]
      have h2 := congrArg (charMul q₁.val.out) heq'.symm
      rw [← charMul_mul, ← charMul_mul, mul_inv_cancel, charMul_one, mul_comm] at h2
      exact h2
    have hq_eq : (QuotientGroup.mk q₁.val.out : PontryaginDual G ⧸ Λ) =
        QuotientGroup.mk q₂.val.out := QuotientGroup.eq.mpr hmem
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq_eq
    exact Subtype.ext hq_eq
  have hle : (𝒰.map Φ : Filter (WeakDual ℂ C(G, ℂ))) ≤ 𝓟 (charMulHull μ) :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hΦ_mem))
  obtain ⟨σ, hσK, hσ_tend⟩ := (isCompact_charMulHull μ).ultrafilter_le_nhds (𝒰.map Φ) hle
  set σ₀ : StrongDual ℂ C(G, ℂ) := WeakDual.toStrongDual σ
  have hσ_mem_clos : σ ∈ closure (Set.range Φ) :=
    mem_closure_of_tendsto hσ_tend (Eventually.of_forall fun q ↦ ⟨q, rfl⟩)
  have hvar_le : ComplexRadon.totalVariationMeasure σ₀ ≤ ComplexRadon.totalVariationMeasure ν₀ :=
    ComplexRadon.totalVariationMeasure_le_of_mem_closure (ComplexRadon.totalVariationMeasure ν₀)
      (fun _ hσ ↦ by obtain ⟨q, rfl⟩ := hσ; exact (totalVariationMeasure_charMul q.val.out⁻¹ ν₀).le)
      hσ_mem_clos
  have hnorm_le : ‖σ₀‖ ≤ ‖ν₀‖ := by
    rw [← ComplexRadon.real_totalVariationMeasure_univ,
      ← ComplexRadon.real_totalVariationMeasure_univ, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hvar_le Set.univ)
  have hvar_eq : ComplexRadon.totalVariationMeasure σ₀ = ComplexRadon.totalVariationMeasure ν₀ :=
    ComplexRadon.eq_of_le_of_real_univ_eq hvar_le (by
      rw [ComplexRadon.real_totalVariationMeasure_univ,
        ComplexRadon.real_totalVariationMeasure_univ, le_antisymm hnorm_le (hmin σ hσK)])
  obtain ⟨U, hU_open, hσU, hU_norm⟩ :=
    ComplexRadon.exists_weakDual_nhds_norm_sub_lt σ₀ (by norm_num : (0 : ℝ) < 1 / 2)
  have hU_ev : {q : T | Φ q ∈ U} ∈ (𝒰 : Filter T) := hσ_tend (hU_open.mem_nhds hσU)
  have hU_inf : {q : T | Φ q ∈ U}.Infinite := fun hfin ↦ 𝒰.empty_notMem (by
    have hc : ({q : T | Φ q ∈ U}ᶜ) ∈ (𝒰 : Filter T) :=
      h𝒰 (Filter.mem_cofinite.mpr (by simpa using hfin))
    simpa using Filter.inter_mem hU_ev hc)
  obtain ⟨q₁, hq₁U, q₂, hq₂U, hq_ne⟩ := hU_inf.nontrivial
  have h12 : ‖charMul q₁.val.out⁻¹ ν₀ - charMul q₂.val.out⁻¹ ν₀‖ < 1 := by
    have h1 := hU_norm _ ((totalVariationMeasure_charMul _ _).trans hvar_eq.symm) hq₁U
    have h2 := hU_norm _ ((totalVariationMeasure_charMul _ _).trans hvar_eq.symm) hq₂U
    calc ‖charMul q₁.val.out⁻¹ ν₀ - charMul q₂.val.out⁻¹ ν₀‖
        = ‖(charMul q₁.val.out⁻¹ ν₀ - σ₀) - (charMul q₂.val.out⁻¹ ν₀ - σ₀)‖ := by abel_nf
      _ ≤ ‖charMul q₁.val.out⁻¹ ν₀ - σ₀‖ + ‖charMul q₂.val.out⁻¹ ν₀ - σ₀‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hν₀_int : IsIntFourierMeasure ν₀ := isIntFourierMeasure_of_mem_charMulHull hμ hν₀K
  exact hq_ne (hΦ_inj (DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun
    (eq_of_isIntFourierMeasure_of_norm_sub_lt_one (hν₀_int.charMul _) (hν₀_int.charMul _) h12) f))

private lemma exists_mem_charMulHull_eq_finsetSum_subgroupHaar {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hne : μ ≠ 0) :
    ∃ (ν₀ : StrongDual ℂ C(G, ℂ)) (H : Subgroup G) (hH : IsClosed (H : Set G))
      (s : Finset (PontryaginDual G)) (c : PontryaginDual G → ℤ),
      StrongDual.toWeakDual ν₀ ∈ charMulHull μ ∧
      (∀ γ ∈ s, c γ ≠ 0) ∧
      (∀ γ₁ ∈ s, ∀ γ₂ ∈ s, γ₁ ≠ γ₂ → γ₁⁻¹ * γ₂ ∉ PontryaginDual.dualAnnihilator H) ∧
      ν₀ = ∑ γ ∈ s, (c γ : ℂ) • charMul γ (subgroupHaarFunctional hH) := by
  classical
  obtain ⟨ν₀, hν₀K, hmin⟩ := exists_min_norm_mem_charMulHull hne
  have hfin := finite_quotient_periodSubgroup_of_min_norm hμ hν₀K hmin
  have hν₀_int : IsIntFourierMeasure ν₀ := isIntFourierMeasure_of_mem_charMulHull hμ hν₀K
  let Λ := periodSubgroup ν₀
  let H := PontryaginDual.annihilator Λ
  have hH : IsClosed (H : Set G) := PontryaginDual.isClosed_annihilator Λ
  have hH_dual : PontryaginDual.dualAnnihilator H = Λ :=
    PontryaginDual.dualAnnihilator_annihilator Λ
  let s₀ : Finset (PontryaginDual G ⧸ Λ) := hfin.toFinset
  let s : Finset (PontryaginDual G) := s₀.image Quotient.out
  let c : PontryaginDual G → ℤ := fun γ ↦ Classical.choose (hν₀_int γ)
  have hc_spec : ∀ γ : PontryaginDual G, fourierStieltjes ν₀ γ = (c γ : ℂ) :=
    fun γ ↦ Classical.choose_spec (hν₀_int γ)
  refine ⟨ν₀, H, hH, s, c, hν₀K, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨η, hη, hηq⟩ := hfin.mem_toFinset.mp hq
    have hq_eq : (QuotientGroup.mk q.out : PontryaginDual G ⧸ Λ) = QuotientGroup.mk η := by
      rw [QuotientGroup.out_eq', hηq]
    have hne0 : fourierStieltjes ν₀ q.out ≠ 0 := by rwa [fourierStieltjes_eq_of_quotient_eq hq_eq]
    intro hc0
    exact hne0 (by rw [hc_spec q.out, hc0, Int.cast_zero])
  · intro γ₁ hγ₁ γ₂ hγ₂ hne_γ hmem
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hγ₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hγ₂
    rw [hH_dual] at hmem
    have hq_eq : q₁ = q₂ := by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact hmem
    exact hne_γ (congrArg Quotient.out hq_eq)
  · refine eq_of_fourierStieltjes_eq fun χ ↦ ?_
    have hsum_fs : fourierStieltjes
        (∑ γ ∈ s, (c γ : ℂ) • charMul γ (subgroupHaarFunctional hH)) χ =
        ∑ γ ∈ s, (c γ : ℂ) *
          (if χ ∈ γ • (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G))
            then (1 : ℂ) else 0) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, fourierStieltjes_add, Finset.sum_insert ha, ih,
          fourierStieltjes_smul, fourierStieltjes_charMul_subgroupHaarFunctional]
    rw [hsum_fs]
    by_cases hχ0 : fourierStieltjes ν₀ χ = 0
    · rw [hχ0]
      symm
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hnot : χ ∉ γ • (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G)) := by
        rintro ⟨η, hη, hχ_eq⟩
        dsimp only at hχ_eq; rw [smul_eq_mul] at hχ_eq
        have hq_eq : (QuotientGroup.mk γ : PontryaginDual G ⧸ Λ) = QuotientGroup.mk χ := by
          rw [QuotientGroup.eq]
          change γ⁻¹ * χ ∈ Λ
          rw [← hχ_eq, inv_mul_cancel_left]
          exact hH_dual ▸ hη
        have hγ_eq := fourierStieltjes_eq_of_quotient_eq hq_eq
        rw [hχ0] at hγ_eq
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hγ
        obtain ⟨ζ, hζ, hζq⟩ := hfin.mem_toFinset.mp hq
        have hq_eq' : (QuotientGroup.mk q.out : PontryaginDual G ⧸ Λ) = QuotientGroup.mk ζ := by
          rw [QuotientGroup.out_eq', hζq]
        exact hζ ((fourierStieltjes_eq_of_quotient_eq hq_eq').symm.trans hγ_eq)
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]
    · have hqχ : QuotientGroup.mk χ ∈ s₀ := hfin.mem_toFinset.mpr ⟨χ, hχ0, rfl⟩
      let γ₀ : PontryaginDual G := (QuotientGroup.mk χ : PontryaginDual G ⧸ Λ).out
      have hγ₀_mem : γ₀ ∈ s := Finset.mem_image.mpr ⟨_, hqχ, rfl⟩
      have hχ_mem : χ ∈ γ₀ • (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G)) := by
        refine ⟨γ₀⁻¹ * χ, ?_, by simp⟩
        rw [hH_dual]
        change γ₀⁻¹ * χ ∈ Λ
        rw [← QuotientGroup.eq]
        exact QuotientGroup.out_eq' _
      have huniq : ∀ γ ∈ s, γ ≠ γ₀ →
          χ ∉ γ • (PontryaginDual.dualAnnihilator H : Set (PontryaginDual G)) := by
        intro γ hγ hne_γ ⟨η, hη, hχ_eq⟩
        dsimp only at hχ_eq; rw [smul_eq_mul] at hχ_eq
        have hq_eq : (QuotientGroup.mk γ : PontryaginDual G ⧸ Λ) = QuotientGroup.mk χ := by
          rw [QuotientGroup.eq]
          change γ⁻¹ * χ ∈ Λ
          rw [← hχ_eq, inv_mul_cancel_left]
          exact hH_dual ▸ hη
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hγ
        have hq_eq' : q = QuotientGroup.mk χ := by rw [← QuotientGroup.out_eq' q, hq_eq]
        exact hne_γ (congrArg Quotient.out hq_eq')
      rw [Finset.sum_eq_single γ₀
        (fun γ hγ hne_γ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ (huniq γ hγ hne_γ h).elim, mul_zero])
        (fun habs ↦ (habs hγ₀_mem).elim), ite_eq_left_iff.mpr fun h ↦ (h hχ_mem).elim, mul_one,
        ← hc_spec γ₀]
      exact fourierStieltjes_eq_of_quotient_eq ((QuotientGroup.out_eq' _).symm)

private lemma finsetSum_subgroupHaar_totalVariation_ac {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (s : Finset (PontryaginDual G)) (c : PontryaginDual G → ℤ) :
    ComplexRadon.totalVariationMeasure
        (∑ γ ∈ s, (c γ : ℂ) • charMul γ (subgroupHaarFunctional hH)) ≪
      subgroupHaarMeasure hH := by
  classical
  let g : G → ℂ := fun x ↦ ∑ γ ∈ s, (c γ : ℂ) * (γ x : ℂ)
  have hg_int : Integrable g (subgroupHaarMeasure hH) :=
    (ContinuousMap.mk g (continuous_finsetSum _ fun γ _ ↦ continuous_const.mul
      (continuous_subtypeVal.comp (ContinuousMapClass.map_continuous γ)))).integrable _
  have heq : (∑ γ ∈ s, (c γ : ℂ) • charMul γ (subgroupHaarFunctional hH)) =
      ComplexRadon.ofDensity (subgroupHaarMeasure hH) g hg_int := by
    ext f
    rw [ComplexRadon.ofDensity_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul, charMul_apply, subgroupHaarFunctional_apply]
    have hint : ∀ γ ∈ s, Integrable (fun x ↦ f x * ((c γ : ℂ) * (γ x : ℂ)))
        (subgroupHaarMeasure hH) := fun γ _ ↦ (ContinuousMap.mk _ (f.continuous.mul
      (continuous_const.mul (continuous_subtypeVal.comp
        (ContinuousMapClass.map_continuous γ))))).integrable _
    rw [show (fun x ↦ f x * g x) = fun x ↦ ∑ γ ∈ s, f x * ((c γ : ℂ) * (γ x : ℂ)) from by
      ext x; simp [g, Finset.mul_sum], integral_finsetSum s hint]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [show (fun x ↦ f x * ((c γ : ℂ) * (γ x : ℂ))) = fun x ↦ (c γ : ℂ) *
        (PontryaginDual.toContinuousMapℂ γ * f) x from by
      ext x
      change f x * ((c γ : ℂ) * (γ x : ℂ)) = (c γ : ℂ) * ((γ x : ℂ) * f x)
      ring, integral_const_mul]
  rw [heq, ComplexRadon.totalVariationMeasure_ofDensity_eq]
  exact withDensity_absolutelyContinuous _ _

private lemma charMul_acPart_eq_of_comp_eq {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μ : StrongDual ℂ C(G, ℂ)) {γ₁ γ₂ : PontryaginDual G}
    (hcomp : γ₁.comp ⟨H.subtype, continuous_subtypeVal⟩ =
      γ₂.comp ⟨H.subtype, continuous_subtypeVal⟩) :
    charMul γ₁⁻¹ (ComplexRadon.acPart μ (subgroupHaarMeasure hH)) =
      charMul γ₂⁻¹ (ComplexRadon.acPart μ (subgroupHaarMeasure hH)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  ext f
  rw [charMul_apply, charMul_apply,
    ComplexRadon.acPart_apply_eq_integral, ComplexRadon.acPart_apply_eq_integral]
  have hint (γ : PontryaginDual G) : Integrable (fun x : G ↦
      (PontryaginDual.toContinuousMapℂ γ⁻¹ * f) x *
        ComplexRadon.acDensity μ (subgroupHaarMeasure hH) x) (subgroupHaarMeasure hH) :=
    (ComplexRadon.integrable_acDensity μ (subgroupHaarMeasure hH)).bdd_mul
      (PontryaginDual.toContinuousMapℂ γ⁻¹ * f).continuous.aestronglyMeasurable
      (ae_of_all _ (PontryaginDual.toContinuousMapℂ γ⁻¹ * f).norm_coe_le_norm)
  have hint1 := hint γ₁; have hint2 := hint γ₂
  have hmH : subgroupHaarMeasure hH = (TauCeti.haarProb H).map Subtype.val := rfl
  rw [hmH] at hint1 hint2 ⊢
  rw [integral_map continuous_subtypeVal.aemeasurable hint1.aestronglyMeasurable,
    integral_map continuous_subtypeVal.aemeasurable hint2.aestronglyMeasurable]
  congr 1; ext x
  have hinv : ((γ₁⁻¹ x.val : Circle) : ℂ) = ((γ₂⁻¹ x.val : Circle) : ℂ) := by
    have hx : γ₁ x.val = γ₂ x.val := DFunLike.congr_fun hcomp x
    change (((γ₁ x.val)⁻¹ : Circle) : ℂ) = (((γ₂ x.val)⁻¹ : Circle) : ℂ)
    rw [hx]
  change ((γ₁⁻¹ x.val : Circle) : ℂ) * f x.val * ComplexRadon.acDensity μ _ x.val =
    ((γ₂⁻¹ x.val : Circle) : ℂ) * f x.val * ComplexRadon.acDensity μ _ x.val
  rw [hinv]

private lemma tendsto_acPart_of_tendsto_charMul {μ ν₀ : StrongDual ℂ C(G, ℂ)}
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hν₀_ac : ComplexRadon.totalVariationMeasure ν₀ ≪ subgroupHaarMeasure hH)
    {ι : Type*} (𝒰 : Ultrafilter ι) (γ : ι → PontryaginDual G)
    (hlim : Tendsto (fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ μ)) (𝒰 : Filter ι)
      (𝓝 (StrongDual.toWeakDual ν₀))) :
    Tendsto (fun i ↦ StrongDual.toWeakDual
        (charMul (γ i)⁻¹ (ComplexRadon.acPart μ (subgroupHaarMeasure hH))))
      (𝒰 : Filter ι) (𝓝 (StrongDual.toWeakDual ν₀)) := by
  let mH := subgroupHaarMeasure hH
  let μac := ComplexRadon.acPart μ mH
  let μs := ComplexRadon.singPart μ mH
  let Φac : ι → WeakDual ℂ C(G, ℂ) := fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ μac)
  let Φs : ι → WeakDual ℂ C(G, ℂ) := fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ μs)
  have hball (σ : StrongDual ℂ C(G, ℂ)) :
      (𝒰.map (fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ σ)) : Filter (WeakDual ℂ C(G, ℂ))) ≤
        𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖σ‖) :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun i ↦ by
      simp [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_charMul]))
  obtain ⟨σac, _, hσac_tend⟩ := (WeakDual.isCompact_closedBall 0 ‖μac‖).ultrafilter_le_nhds
    (𝒰.map Φac) (hball μac)
  obtain ⟨σs, _, hσs_tend⟩ := (WeakDual.isCompact_closedBall 0 ‖μs‖).ultrafilter_le_nhds
    (𝒰.map Φs) (hball μs)
  have hσac_tend' : Tendsto Φac (𝒰 : Filter ι) (𝓝 σac) := hσac_tend
  have hσs_tend' : Tendsto Φs (𝒰 : Filter ι) (𝓝 σs) := hσs_tend
  have hsum_eq : σac + σs = StrongDual.toWeakDual ν₀ := by
    have hadd : Tendsto (fun i ↦ Φac i + Φs i) (𝒰 : Filter ι) (𝓝 (σac + σs)) :=
      hσac_tend'.add hσs_tend'
    rw [show (fun i ↦ Φac i + Φs i) = fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ μ) from by
      funext i; exact DFunLike.ext _ _ fun f ↦ by
        change charMul (γ i)⁻¹ μac f + charMul (γ i)⁻¹ μs f = charMul (γ i)⁻¹ μ f
        rw [← add_apply, ← charMul_add, ComplexRadon.acPart_add_singPart]] at hadd
    exact tendsto_nhds_unique hadd hlim
  set σac₀ := WeakDual.toStrongDual σac
  set σs₀ := WeakDual.toStrongDual σs
  have hvar (σ : StrongDual ℂ C(G, ℂ)) (τ : WeakDual ℂ C(G, ℂ))
      (htend : Tendsto (fun i ↦ StrongDual.toWeakDual (charMul (γ i)⁻¹ σ)) (𝒰 : Filter ι) (𝓝 τ)) :
      ComplexRadon.totalVariationMeasure (WeakDual.toStrongDual τ) ≤
        ComplexRadon.totalVariationMeasure σ :=
    ComplexRadon.totalVariationMeasure_le_of_mem_closure (ComplexRadon.totalVariationMeasure σ)
      (fun _ hσ ↦ by obtain ⟨i, hi⟩ := hσ; rw [← hi]; exact (totalVariationMeasure_charMul _ _).le)
      (mem_closure_of_tendsto htend (Eventually.of_forall Set.mem_range_self))
  have hσs_eq_sub : σs₀ = ν₀ - σac₀ := eq_sub_of_add_eq' (DFunLike.ext _ _ fun f ↦
    DFunLike.congr_fun hsum_eq f)
  have hσac_ac : ComplexRadon.totalVariationMeasure σac₀ ≪ mH :=
    (Measure.absolutelyContinuous_of_le (hvar μac σac hσac_tend')).trans
      (ComplexRadon.totalVariationMeasure_acPart_absolutelyContinuous μ mH)
  have hσs_ac : ComplexRadon.totalVariationMeasure σs₀ ≪ mH := by
    rw [hσs_eq_sub]
    exact (Measure.absolutelyContinuous_of_le (ComplexRadon.totalVariationMeasure_sub_le _ _)).trans
      (hν₀_ac.add_left hσac_ac)
  have hσs_sing : ComplexRadon.totalVariationMeasure σs₀ ⟂ₘ mH :=
    (ComplexRadon.totalVariationMeasure_singPart_mutuallySingular μ mH).mono_ac
      (Measure.absolutelyContinuous_of_le (hvar μs σs hσs_tend')) Measure.AbsolutelyContinuous.rfl
  have hσs0 : σs₀ = 0 := by
    rw [← norm_eq_zero, ← ComplexRadon.real_totalVariationMeasure_univ,
      Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hσs_ac hσs_sing]
    simp
  have hσac_weak : σac = StrongDual.toWeakDual ν₀ := DFunLike.ext _ _ fun f ↦ by
    have h := hσs_eq_sub; rw [hσs0] at h; exact DFunLike.congr_fun (sub_eq_zero.mp h.symm).symm f
  rwa [← hσac_weak]

/-- **Helson–Amemiya–Ito AC-part extraction**: every nonzero `μ : StrongDual ℂ C(G, ℂ)` with
integer-valued Fourier–Stieltjes transform has a closed subgroup `H ≤ G` for which
`ComplexRadon.acPart μ (subgroupHaarMeasure hH)` is a nonempty finite `ℤ`-linear combination of
distinct coset-modulated subgroup Haar measures and has norm `≥ 1`. -/
theorem exists_acPart_eq_finsetSum_subgroupHaar {μ : StrongDual ℂ C(G, ℂ)}
    (hμ : IsIntFourierMeasure μ) (hne : μ ≠ 0) :
    ∃ (H : Subgroup G) (hH : IsClosed (H : Set G))
      (s : Finset (PontryaginDual G)) (c : PontryaginDual G → ℤ),
      (∀ γ ∈ s, c γ ≠ 0) ∧
      (∀ γ₁ ∈ s, ∀ γ₂ ∈ s, γ₁ ≠ γ₂ → γ₁⁻¹ * γ₂ ∉ PontryaginDual.dualAnnihilator H) ∧
      ComplexRadon.acPart μ (subgroupHaarMeasure hH) =
        ∑ γ ∈ s, (c γ : ℂ) • charMul γ (subgroupHaarFunctional hH) ∧
      1 ≤ ‖ComplexRadon.acPart μ (subgroupHaarMeasure hH)‖ := by
  classical
  obtain ⟨ν₀, H, hH, s₀, c₀, hν₀K, hc₀_ne, hdist₀, hν₀_eq⟩ :=
    exists_mem_charMulHull_eq_finsetSum_subgroupHaar hμ hne
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let mH := subgroupHaarMeasure hH
  let μac := ComplexRadon.acPart μ mH
  let Sμ := {γ : PontryaginDual G | fourierStieltjes μ γ ≠ 0}
  let Ψ : Sμ → WeakDual ℂ C(G, ℂ) := fun γ ↦ StrongDual.toWeakDual (charMul γ.val⁻¹ μ)
  have hmem_clos : StrongDual.toWeakDual ν₀ ∈ closure (Set.range Ψ) := by
    have hsub : {ν : WeakDual ℂ C(G, ℂ) | ∃ γ : PontryaginDual G, fourierStieltjes μ γ ≠ 0 ∧
        ν = StrongDual.toWeakDual (charMul γ⁻¹ μ)} = Set.range Ψ := by
      ext ν
      simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, Ψ, Sμ, exists_prop, eq_comm]
    simpa only [charMulHull, hsub] using hν₀K
  have hne_comap : (Filter.comap Ψ (𝓝 (StrongDual.toWeakDual ν₀))).NeBot :=
    Filter.comap_neBot fun s hs ↦ by
      obtain ⟨_, hmem, γ, rfl⟩ := mem_closure_iff_nhds.mp hmem_clos s hs; exact ⟨γ, hmem⟩
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (Filter.comap Ψ (𝓝 (StrongDual.toWeakDual ν₀)))
  have hσac_tend' := tendsto_acPart_of_tendsto_charMul hH
    (hν₀_eq ▸ finsetSum_subgroupHaar_totalVariation_ac hH s₀ c₀) 𝒰 (fun γ ↦ γ.val)
    (tendsto_comap.mono_left h𝒰)
  have hfs_tend : Tendsto (fun γ : Sμ ↦ fourierStieltjes μac γ.val) (𝒰 : Filter Sμ)
      (𝓝 (fourierStieltjes ν₀ 1)) := by
    have hev0 : Tendsto (fun γ : Sμ ↦ (charMul γ.val⁻¹ μac) 1) (𝒰 : Filter Sμ) (𝓝 (ν₀ 1)) :=
      (WeakDual.continuous_eval continuous_id (1 : C(G, ℂ))).continuousAt.tendsto.comp hσac_tend'
    have hev : Tendsto (fun γ : Sμ ↦ (charMul γ.val⁻¹ μac) 1)
        (𝒰 : Filter Sμ) (𝓝 (fourierStieltjes ν₀ 1)) := by
      simpa only [fourierStieltjes_apply, PontryaginDual.toContinuousMapℂ_one, inv_one] using hev0
    exact hev.congr fun γ ↦ by rw [fourierStieltjes_apply, charMul_apply, mul_one]
  have h1_le : 1 ≤ ‖fourierStieltjes ν₀ 1‖ :=
    one_le_norm_fourierStieltjes_one_of_mem_charMulHull hμ hν₀K
  have hhalf_ev : ∀ᶠ γ : Sμ in (𝒰 : Filter Sμ), (1 / 2 : ℝ) ≤ ‖fourierStieltjes μac γ.val‖ := by
    have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    exact Filter.Eventually.mono
      (hfs_tend (hopen.mem_nhds (by change (1 / 2 : ℝ) < _; linarith))) fun _ h ↦ h.le
  let ι : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let d : H → ℂ := fun x ↦ ComplexRadon.acDensity μ mH x.val
  have hmH_eq : mH = (TauCeti.haarProb H).map Subtype.val := rfl
  have hd_int : Integrable d (TauCeti.haarProb H) :=
    (integrable_map_measure (ComplexRadon.integrable_acDensity μ mH).1
      continuous_subtypeVal.aemeasurable).mp (ComplexRadon.integrable_acDensity μ mH)
  have hfin_H := PontryaginDual.finite_le_norm_l1FourierTransform (G := H) hd_int
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hfs_eq_H : ∀ γ : PontryaginDual G,
      fourierStieltjes μac γ = ∫ x : H, d x * star (γ.comp ι x : ℂ) ∂(TauCeti.haarProb H) := by
    intro γ
    rw [fourierStieltjes_apply, ComplexRadon.acPart_apply_eq_integral]
    have hint : Integrable (fun x : G ↦ (PontryaginDual.toContinuousMapℂ γ⁻¹ x) *
        ComplexRadon.acDensity μ mH x) mH := (ComplexRadon.integrable_acDensity μ mH).bdd_mul
      (PontryaginDual.toContinuousMapℂ γ⁻¹).continuous.aestronglyMeasurable
      (ae_of_all _ (PontryaginDual.toContinuousMapℂ γ⁻¹).norm_coe_le_norm)
    rw [hmH_eq] at hint ⊢
    rw [integral_map continuous_subtypeVal.aemeasurable hint.aestronglyMeasurable]
    congr 1; ext x
    change ((γ⁻¹ x.val : Circle) : ℂ) * d x = d x * star (γ.comp ι x : ℂ)
    rw [show ((γ⁻¹ x.val : Circle) : ℂ) = (((γ x.val)⁻¹ : Circle) : ℂ) from rfl,
      Circle.coe_inv_eq_conj, mul_comm]; rfl
  let F_H : Finset (PontryaginDual H) := hfin_H.toFinset
  have hmem_F_ev : ∀ᶠ γ : Sμ in (𝒰 : Filter Sμ), ∃ ψ ∈ (F_H : Set (PontryaginDual H)),
      γ.val.comp ι = ψ := Filter.Eventually.mono hhalf_ev fun γ hγ ↦ by
    refine ⟨γ.val.comp ι, hfin_H.mem_toFinset.mpr ?_, rfl⟩
    change 1 / 2 ≤ ‖∫ x : H, d x * star (γ.val.comp ι x : ℂ) ∂(TauCeti.haarProb H)‖
    rw [← hfs_eq_H γ.val]; exact hγ
  obtain ⟨ψ₀, _, hψ₀_ev⟩ := (𝒰.eventually_exists_mem_iff F_H.finite_toSet).mp hmem_F_ev
  obtain ⟨γ₀, hγ₀_eq⟩ := hψ₀_ev.exists
  have hν₀_ac_eq : ν₀ = charMul γ₀.val⁻¹ μac := by
    have hconst_tend : Tendsto (fun γ : Sμ ↦ StrongDual.toWeakDual (charMul γ.val⁻¹ μac))
        (𝒰 : Filter Sμ) (𝓝 (StrongDual.toWeakDual (charMul γ₀.val⁻¹ μac))) :=
      tendsto_const_nhds.congr' (Filter.Eventually.mono hψ₀_ev fun γ hγ ↦ by
        dsimp only [μac, mH]; rw [charMul_acPart_eq_of_comp_eq hH μ (hγ₀_eq.trans hγ.symm)])
    exact ContinuousLinearMap.ext fun f ↦
      DFunLike.congr_fun (tendsto_nhds_unique hσac_tend' hconst_tend) f
  have hμac_eq : μac = charMul γ₀.val ν₀ := by
    rw [hν₀_ac_eq, ← charMul_mul, mul_inv_cancel, charMul_one]
  refine ⟨H, hH, s₀.image (γ₀.val * ·), fun χ ↦ c₀ (γ₀.val⁻¹ * χ), ?_, ?_, ?_, ?_⟩
  · intro χ hχ; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hχ; simpa using hc₀_ne γ hγ
  · intro χ₁ hχ₁ χ₂ hχ₂ hne_χ hmem
    obtain ⟨γ₁, hγ₁, rfl⟩ := Finset.mem_image.mp hχ₁
    obtain ⟨γ₂, hγ₂, rfl⟩ := Finset.mem_image.mp hχ₂
    apply hdist₀ γ₁ hγ₁ γ₂ hγ₂ (fun h ↦ hne_χ (congrArg (γ₀.val * ·) h))
    rwa [show γ₁⁻¹ * γ₂ = (γ₀.val * γ₁)⁻¹ * (γ₀.val * γ₂) from by group]
  · change μac = _; rw [hμac_eq, hν₀_eq]
    have hmap : ∀ t : Finset (PontryaginDual G),
        charMul γ₀.val (∑ γ ∈ t, (c₀ γ : ℂ) • charMul γ (subgroupHaarFunctional hH)) =
          ∑ γ ∈ t, (c₀ γ : ℂ) • charMul (γ₀.val * γ) (subgroupHaarFunctional hH) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => ext f; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, charMul_add, charMul_smul, ← charMul_mul,
          Finset.sum_insert ha, ih]
    rw [hmap s₀, Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel h)]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp
  · change 1 ≤ ‖μac‖; rw [hμac_eq, norm_charMul]; exact one_le_norm_of_mem_charMulHull hμ hν₀K

end CompactBorel

end AmemiyaIto

end MeasureTheory
