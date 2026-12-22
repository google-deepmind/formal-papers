module

public import PaperLib.Analysis.CStarAlgebra.Weight
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive

import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.Commutative.PosPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean

/-!
# Combes' Theorem and Spectral Characterization of Lower Semicontinuous Weights

This module develops the extension and approximation theory for positive linear functionals and
norm lower semicontinuous weights on complex $C^*$-algebras:
* `CStarAlgebra.exists_positiveLinearMap_extension_norm_eq`: every positive linear functional on
  a norm-closed $*$-subalgebra $B \subseteq M$ of a unital $C^*$-algebra $M$ extends to a
  positive linear functional on $M$ with the same operator norm.
* `CStarAlgebra.positiveLinearMapOfWeightOfFinite`: every finite weight on a unital $C^*$-algebra
  is represented on the positive cone by a positive linear functional.
* `CStarAlgebra.exists_positiveLinearMap_le_weight_lt` and
  `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_positiveLinearMap` (**Combes' Theorem**):
  a weight $\varphi$ on a possibly non-unital $C^*$-algebra $A$ is norm lower semicontinuous on
  $A_+$ if and only if $\varphi(a) = \sup_{\omega \le \varphi} \omega(a)$ on $A_+$.
* `CStarAlgebra.posPart_sub_le_of_norm_sub_le_of_commute`, `CStarAlgebra.tendsto_posPart_sub`,
  `CStarAlgebra.IsNormLowerSemicontinuous.eq_iSup_posPart_sub`,
  `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub`, and
  `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub_of_tracial`: spectral
  recovery $\varphi(a) = \sup_{\varepsilon > 0} \varphi((a - \varepsilon)_+)$ for weights on
  $A_+$.

## Main declarations

* `CStarAlgebra.exists_positiveLinearMap_extension_norm_eq`
* `CStarAlgebra.positiveLinearMapOfWeightOfFinite`
* `CStarAlgebra.exists_positiveLinearMap_le_weight_lt`
* `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_positiveLinearMap`
* `CStarAlgebra.posPart_sub_le_of_norm_sub_le_of_commute`
* `CStarAlgebra.tendsto_posPart_sub`
* `CStarAlgebra.IsNormLowerSemicontinuous.eq_iSup_posPart_sub`
* `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub`
* `CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub_of_tracial`

## References

* David P. Blecher, Ikhan Choi, *A solution to Haagerup's problem: Normality of weights is
  commutatively determined*, arXiv:2610.35774 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal NNReal

namespace CStarAlgebra

/-! ### Norm-Preserving Positive Extension and Finite Weights -/

section PositiveExtension

/-- A positive linear functional `ω : B →ₚ[ℂ] ℂ` on a norm-closed non-unital $*$-subalgebra
`B` of a unital $C^*$-algebra `M` admits a positive linear extension `ψ : M →ₚ[ℂ] ℂ` with the
same operator norm. -/
theorem exists_positiveLinearMap_extension_norm_eq
    {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (B : NonUnitalStarSubalgebra ℂ M) [IsClosed (B : Set M)] (ω : B →ₚ[ℂ] ℂ) :
    ∃ ψ : M →ₚ[ℂ] ℂ, (∀ b : B, ψ b = ω b) ∧
      ‖(PositiveContinuousLinearMap.ofClass ψ : M →L[ℂ] ℂ)‖ =
        ‖(PositiveContinuousLinearMap.ofClass ω : B →L[ℂ] ℂ)‖ := by
  let ωP : B →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  let i : B →ₗᵢ[ℂ] M := B.toSubmodule.subtypeₗᵢ
  obtain ⟨g, hg_comp, hg_norm⟩ := LinearIsometry.exists_extension_norm_eq i (ωP : B →L[ℂ] ℂ)
  have hg_ext (b : B) : g b = ω b := by
    have h := DFunLike.congr_fun hg_comp b
    dsimp [ωP, i] at h
    exact h
  have hg_one : g 1 = (‖g‖ : ℂ) := by
    let l : Filter B := CStarAlgebra.approximateUnit B
    have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
    have hω_tend : Tendsto (fun e : B ↦ ω e) l (𝓝 (‖(ωP : B →L[ℂ] ℂ)‖ : ℂ)) := by
      simpa [ωP] using ωP.tendsto_nhds_opNorm hl
    have hnorm_eq : (‖(ωP : B →L[ℂ] ℂ)‖ : ℂ) = (‖g‖ : ℂ) := by rw [hg_norm]
    rw [hnorm_eq] at hω_tend
    have hω_re_tend : Tendsto (fun e : B ↦ (ω e).re) l (𝓝 ‖g‖) :=
      Complex.continuous_re.continuousAt.tendsto.comp hω_tend
    have hbound : ∀ᶠ e : B in l, ‖g 1 - ω e‖ ≤ ‖g‖ - (ω e).re := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he₀ he₁
      let diff : ℂ := g (1 - (e : M))
      have hdiff_eq : g 1 - ω e = diff := by rw [← hg_ext e, ← map_sub]
      let u : ℂ := if h : diff = 0 then 1 else (‖diff‖ : ℂ) / diff
      have hu_norm : ‖u‖ = 1 := by
        by_cases h : diff = 0
        · simp [u, h]
        · simp [u, h, norm_ne_zero_iff.mpr h]
      have hu_mul : u * diff = (‖diff‖ : ℂ) := by
        by_cases h : diff = 0
        · simp [u, h]
        · simp [u, h, div_mul_cancel₀ _ h]
      let eM : M := (e : M)
      have heM0 : 0 ≤ eM := Subtype.coe_le_coe.mpr he₀
      have heM1 : ‖eM‖ ≤ 1 := he₁
      have heM_le : eM ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg eM heM0).mp heM1
      have h1e_nn : 0 ≤ 1 - eM := sub_nonneg.mpr heM_le
      have hcomm : Commute eM (1 - eM) := (Commute.one_right eM).sub_right (Commute.refl eM)
      have hprod_nn : 0 ≤ eM * (1 - eM) := hcomm.mul_nonneg heM0 h1e_nn
      let x : M := eM + u • (1 - eM)
      have hstar_x : star x = eM + (star u) • (1 - eM) := by
        simp [x, heM0.isSelfAdjoint.star_eq, h1e_nn.isSelfAdjoint.star_eq]
      have hxx : star x * x =
          eM * eM + (u + star u) • (eM * (1 - eM)) +
            (star u * u) • ((1 - eM) * (1 - eM)) := by
        have hce : (1 - eM) * eM = eM * (1 - eM) := hcomm.symm.eq
        calc
          star x * x = (eM + (star u) • (1 - eM)) * (eM + u • (1 - eM)) := by rw [hstar_x]
          _ = eM * eM + u • (eM * (1 - eM)) + (star u) • ((1 - eM) * eM) +
              (star u * u) • ((1 - eM) * (1 - eM)) := by
            simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
              mul_comm u (star u)]
            abel
          _ = eM * eM + (u + star u) • (eM * (1 - eM)) +
              (star u * u) • ((1 - eM) * (1 - eM)) := by
            rw [hce, add_smul]; abel
      have hsu : star u * u = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hu_norm, one_pow,
          Complex.ofReal_one]
      have husu : u + star u = ((2 * u.re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1_sub : 1 - star x * x = ((2 - 2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) := by
        have h1_id : (1 : M) = eM * eM + (2 : ℂ) • (eM * (1 - eM)) + (1 - eM) * (1 - eM) := by
          have hce : (1 - eM) * eM = eM * (1 - eM) := hcomm.symm.eq
          calc
            (1 : M) = (eM + (1 - eM)) * (eM + (1 - eM)) := by simp
            _ = eM * eM + eM * (1 - eM) + (1 - eM) * eM + (1 - eM) * (1 - eM) := by
              noncomm_ring
            _ = eM * eM + (2 : ℂ) • (eM * (1 - eM)) + (1 - eM) * (1 - eM) := by
              rw [hce, two_smul ℂ]; abel
        rw [hxx, hsu, one_smul, husu]
        nth_rw 1 [h1_id]
        have h_diff_id : (2 : ℂ) • (eM * (1 - eM)) - ((2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) =
            ((2 - 2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) := by
          rw [← sub_smul]
          congr 1
          push_cast
          ring
        calc
          eM * eM + (2 : ℂ) • (eM * (1 - eM)) + (1 - eM) * (1 - eM) -
              (eM * eM + ((2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) + (1 - eM) * (1 - eM)) =
              (2 : ℂ) • (eM * (1 - eM)) - ((2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) := by abel
          _ = ((2 - 2 * u.re : ℝ) : ℂ) • (eM * (1 - eM)) := h_diff_id
      have hxx_le : star x * x ≤ 1 := by
        rw [← sub_nonneg, h1_sub, Complex.coe_smul]
        refine smul_nonneg ?_ hprod_nn
        have hre_le : u.re ≤ 1 := (Complex.re_le_norm u).trans_eq hu_norm
        linarith
      have hx_norm : ‖x‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial M with hsub | _
        · rw [Subsingleton.elim x 0, norm_zero]
          exact zero_le_one
        · rw [← sq_le_sq₀ (norm_nonneg x) zero_le_one, one_pow, sq,
            ← CStarRing.norm_star_mul_self]
          exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hxx_le
            (star_mul_self_nonneg x)).trans_eq norm_one
      have hgx_norm : ‖g x‖ ≤ ‖g‖ :=
        (g.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg g) hx_norm)
      have hgx_eq : g x = ((ω e).re + ‖diff‖ : ℝ) := by
        calc
          g x = g eM + u * g (1 - eM) := by simp [x, map_add, map_smul, smul_eq_mul]
          _ = ω e + (‖diff‖ : ℂ) := by rw [hg_ext e, hu_mul]
          _ = ((ω e).re + ‖diff‖ : ℝ) := by
            rw [Complex.ofReal_add]
            congr 1
            apply Complex.ext <;> simp [(Complex.nonneg_iff.mp (ω.map_nonneg he₀)).2]
      have hsum_le : (ω e).re + ‖diff‖ ≤ ‖g‖ := by
        have hre_pos : 0 ≤ (ω e).re + ‖diff‖ :=
          add_nonneg (Complex.nonneg_iff.mp (ω.map_nonneg he₀)).1 (norm_nonneg _)
        rw [hgx_eq, Complex.norm_real, Real.norm_of_nonneg hre_pos] at hgx_norm
        exact hgx_norm
      rw [hdiff_eq]
      linarith
    have hdiff_tend : Tendsto (fun e : B ↦ ‖g 1 - ω e‖) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [sub_self] using (tendsto_const_nhds (x := ‖g‖)).sub hω_re_tend)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    have hg1_tend : Tendsto (fun e : B ↦ ω e) l (𝓝 (g 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using hdiff_tend
    exact tendsto_nhds_unique hg1_tend hω_tend
  have hg_mono : Monotone g := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr hg_one.symm
  let ψ : M →ₚ[ℂ] ℂ :=
    { toLinearMap := g.toLinearMap
      monotone' := hg_mono }
  refine ⟨ψ, hg_ext, ?_⟩
  change ‖g‖ = ‖(ωP : B →L[ℂ] ℂ)‖
  exact hg_norm

/-- Every weight `φ` on a unital $C^*$-algebra `M` that is finite at `1` agrees on `M₊` with a
positive linear functional `ω : M →ₚ[ℂ] ℂ`. -/
theorem positiveLinearMapOfWeightOfFinite
    {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    {φ : M → ℝ≥0∞} (hφ : IsWeight M φ) (h1 : φ 1 < ⊤) :
    ∃ ω : M →ₚ[ℂ] ℂ, ∀ a : M, 0 ≤ a → φ a = ENNReal.ofReal (ω a).re := by
  have h1_ideal : (1 : M) ∈ weightLeftIdeal M φ hφ := by
    rw [mem_weightLeftIdeal_iff, star_one, one_mul]
    exact h1
  have hmem (a : M) : a ∈ weightDomain M φ hφ := by
    have ha_ideal : a ∈ weightLeftIdeal M φ hφ := by
      simpa using mul_mem_weightLeftIdeal hφ a h1_ideal
    simpa using star_mul_mem_weightDomain hφ ha_ideal h1_ideal
  let dom : M →ₗ[ℂ] weightDomain M φ hφ :=
    { toFun := fun a ↦ ⟨a, hmem a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ω : M →ₚ[ℂ] ℂ :=
    { toLinearMap := (weightLinearOnDomain M φ hφ).toLinearMap.comp dom
      monotone' := fun {x y} hxy ↦ (weightLinearOnDomain M φ hφ).monotone' hxy }
  refine ⟨ω, fun a ha ↦ ?_⟩
  have heq := ennreal_ofReal_weightLinearOnDomain_nonneg hφ (x := dom a) ha
  exact heq.symm

end PositiveExtension

/-! ### Combes' Theorem -/

section CombesTheorem

/-- **Combes' Separation Lemma**: if `φ` is a norm lower semicontinuous weight on a
possibly non-unital $C^*$-algebra `A`, `0 ≤ a`, and `t < φ a` (expressed as
`ENNReal.ofReal t < φ a`), then there exists a positive linear functional `ω : A →ₚ[ℂ] ℂ`
dominated by `φ` on `A₊` with `t < (ω a).re`. -/
theorem exists_positiveLinearMap_le_weight_lt
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (hlsc : IsNormLowerSemicontinuous A φ)
    {a : A} (ha : 0 ≤ a) {t : ℝ} (ht : ENNReal.ofReal t < φ a) :
    ∃ ω : A →ₚ[ℂ] ℂ,
      (∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x) ∧ t < (ω a).re := by
  by_cases ht_neg : t < 0
  · refine ⟨0, fun x _ ↦ by simp, by simpa using ht_neg⟩
  have ht_nonneg : 0 ≤ t := not_lt.mp ht_neg
  let K : Set (selfAdjoint A × ℝ) :=
    {p | ∃ x y : A, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p.2 ∧ φ x ≤ ENNReal.ofReal p.2 ∧ (p.1 : A) = x - y}
  have hK_zero : (0 : selfAdjoint A × ℝ) ∈ K :=
    ⟨0, 0, le_rfl, le_rfl, le_rfl, by simp [hφ.map_zero], by simp⟩
  have hK_smul : ∀ (c : ℝ), 0 ≤ c → ∀ p ∈ K, c • p ∈ K := by
    intro c hc p ⟨x, y, hx, hy, hs, hle, heq⟩
    refine ⟨c • x, c • y, smul_nonneg hc hx, smul_nonneg hc hy, mul_nonneg hc hs, ?_, ?_⟩
    · dsimp
      rw [hφ.smul_real hc hx, ENNReal.ofReal_mul hc]
      exact mul_le_mul_of_nonneg_left hle zero_le
    · change c • (p.1 : A) = c • x - c • y
      rw [heq, smul_sub]
  have hK_convex : Convex ℝ K := by
    rintro p₁ ⟨x₁, y₁, hx₁, hy₁, hs₁, hle₁, heq₁⟩ p₂ ⟨x₂, y₂, hx₂, hy₂, hs₂, hle₂, heq₂⟩
      c₁ c₂ hc₁ hc₂ _
    refine ⟨c₁ • x₁ + c₂ • x₂, c₁ • y₁ + c₂ • y₂,
      add_nonneg (smul_nonneg hc₁ hx₁) (smul_nonneg hc₂ hx₂),
      add_nonneg (smul_nonneg hc₁ hy₁) (smul_nonneg hc₂ hy₂),
      add_nonneg (mul_nonneg hc₁ hs₁) (mul_nonneg hc₂ hs₂), ?_, ?_⟩
    · dsimp
      rw [hφ.map_add (smul_nonneg hc₁ hx₁) (smul_nonneg hc₂ hx₂),
        hφ.smul_real hc₁ hx₁, hφ.smul_real hc₂ hx₂,
        ENNReal.ofReal_add (mul_nonneg hc₁ hs₁) (mul_nonneg hc₂ hs₂),
        ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]
      exact add_le_add (mul_le_mul_of_nonneg_left hle₁ zero_le)
        (mul_le_mul_of_nonneg_left hle₂ zero_le)
    · change c₁ • (p₁.1 : A) + c₂ • (p₂.1 : A) = (c₁ • x₁ + c₂ • x₂) - (c₁ • y₁ + c₂ • y₂)
      rw [heq₁, heq₂, smul_sub, smul_sub]
      abel
  let aSA : selfAdjoint A := ⟨a, ha.isSelfAdjoint⟩
  have hnot_mem : (aSA, t) ∉ closure K := by
    intro hmem
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨pSeq, hp_mem, hp_tend⟩ := hmem
    have hz_tend : Tendsto (fun n ↦ ((pSeq n).1 : A)) atTop (𝓝 a) :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp hp_tend
    have hs_tend : Tendsto (fun n ↦ (pSeq n).2) atTop (𝓝 t) :=
      continuous_snd.continuousAt.tendsto.comp hp_tend
    choose xSeq ySeq hx_nn hy_nn hs_nn hφx_le hdiff_eq using hp_mem
    let δ : ℕ → ℝ := fun n ↦ ‖(pSeq n).1.val - a‖ + ((n : ℝ) + 1)⁻¹
    have hδ_pos (n : ℕ) : 0 < δ n :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ‖((pSeq n).1 : A) - a‖) atTop (𝓝 0) := by
        simpa [tendsto_iff_norm_sub_tendsto_zero] using hz_tend
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [δ] using h1.add h2
    let rFn : ℕ → ℝ → ℝ := fun n u ↦ Real.sqrt (max u 0 / (max u 0 + δ n))
    have hrFn_cont (n : ℕ) : Continuous (rFn n) := by
      refine Continuous.sqrt ?_
      refine (continuous_id.max continuous_const).div
        ((continuous_id.max continuous_const).add continuous_const) fun u ↦ ?_
      have hden : 0 < max u 0 + δ n := add_pos_of_nonneg_of_pos (le_max_right _ _) (hδ_pos n)
      exact hden.ne'
    have hrFn_zero (n : ℕ) : rFn n 0 = 0 := by simp [rFn]
    let rSeq : ℕ → A := fun n ↦ cfcₙ (rFn n) (xSeq n)
    let uSeq : ℕ → A := fun n ↦ rSeq n * a * rSeq n
    have hr_nn (n : ℕ) : 0 ≤ rSeq n := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hr_sa (n : ℕ) : IsSelfAdjoint (rSeq n) := (hr_nn n).isSelfAdjoint
    have hu_nn (n : ℕ) : 0 ≤ uSeq n := by
      simpa [uSeq, (hr_sa n).star_eq] using star_left_conjugate_nonneg ha (rSeq n)
    have hr_norm (n : ℕ) : ‖rSeq n‖ ≤ 1 := by
      refine norm_cfcₙ_le fun u hu ↦ ?_
      have hu_nn' : 0 ≤ u := quasispectrum_nonneg_of_nonneg (𝕜 := ℝ) (xSeq n) (hx_nn n) u hu
      have hratio : 0 ≤ max u 0 / (max u 0 + δ n) ∧ max u 0 / (max u 0 + δ n) ≤ 1 := by
        have hden : 0 < max u 0 + δ n := add_pos_of_nonneg_of_pos (le_max_right _ _) (hδ_pos n)
        refine ⟨div_nonneg (le_max_right _ _) hden.le, (div_le_one hden).mpr ?_⟩
        linarith [hδ_pos n]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr hratio.2
    have ha_le_b (n : ℕ) :
        (a : A⁺¹) ≤ (xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n) := by
      have hdiff_sa : IsSelfAdjoint ((a : A⁺¹) - ((pSeq n).1.val : A⁺¹)) :=
        (Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint).sub
          (Unitization.isSelfAdjoint_inr.mpr (pSeq n).1.property)
      have hle_norm : (a : A⁺¹) - ((pSeq n).1.val : A⁺¹) ≤
          algebraMap ℝ A⁺¹ ‖(a : A⁺¹) - ((pSeq n).1.val : A⁺¹)‖ :=
        hdiff_sa.le_algebraMap_norm_self
      have hnorm_eq : ‖(a : A⁺¹) - ((pSeq n).1.val : A⁺¹)‖ = ‖(pSeq n).1.val - a‖ := by
        rw [← Unitization.inr_sub, Unitization.norm_inr, norm_sub_rev]
      have hnorm_le_δ : ‖(a : A⁺¹) - ((pSeq n).1.val : A⁺¹)‖ ≤ δ n := by
        rw [hnorm_eq]
        exact le_add_of_nonneg_right (by positivity)
      have hle_δ : (a : A⁺¹) - ((pSeq n).1.val : A⁺¹) ≤ algebraMap ℝ A⁺¹ (δ n) :=
        hle_norm.trans (algebraMap_mono A⁺¹ hnorm_le_δ)
      have hz_le_x : ((pSeq n).1.val : A⁺¹) ≤ (xSeq n : A⁺¹) := by
        rw [Unitization.inr_le_inr_iff ℂ, hdiff_eq n, sub_le_self_iff]
        exact hy_nn n
      calc
        (a : A⁺¹) = ((pSeq n).1.val : A⁺¹) + ((a : A⁺¹) - ((pSeq n).1.val : A⁺¹)) := by abel
        _ ≤ (xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n) := add_le_add hz_le_x hle_δ
    have hu_le_x (n : ℕ) : uSeq n ≤ xSeq n := by
      rw [← Unitization.inr_le_inr_iff ℂ]
      have hur_eq : (uSeq n : A⁺¹) = (rSeq n : A⁺¹) * (a : A⁺¹) * (rSeq n : A⁺¹) := by
        simp [uSeq, Unitization.inr_mul]
      have hr_sa_inr : IsSelfAdjoint (rSeq n : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr (hr_sa n)
      have hconj := hr_sa_inr.conjugate_le_conjugate (ha_le_b n)
      rw [← hur_eq] at hconj
      refine hconj.trans_eq ?_
      have hr_cfc : (rSeq n : A⁺¹) = cfc (rFn n) (xSeq n : A⁺¹) :=
        Unitization.real_cfcₙ_eq_cfc_inr (xSeq n) (rFn n) (hrFn_zero n)
      have hx_sa : IsSelfAdjoint (xSeq n : A⁺¹) :=
        Unitization.isSelfAdjoint_inr.mpr (hx_nn n).isSelfAdjoint
      have hb_cfc : cfc (fun u : ℝ ↦ u + δ n) (xSeq n : A⁺¹) =
          (xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n) := by
        have hid : cfc (fun u : ℝ ↦ u) (xSeq n : A⁺¹) = (xSeq n : A⁺¹) :=
          cfc_id ℝ (xSeq n : A⁺¹) hx_sa
        rw [cfc_add (xSeq n : A⁺¹) (fun u : ℝ ↦ u) (fun _ ↦ δ n)
          continuousOn_id continuousOn_const, hid, cfc_const (δ n) (xSeq n : A⁺¹) hx_sa]
      have hr_mul_cont : Continuous (fun u ↦ rFn n u * (u + δ n)) :=
        (hrFn_cont n).mul (continuous_id.add continuous_const)
      rw [hr_cfc, ← hb_cfc, ← cfc_mul (rFn n) (fun u : ℝ ↦ u + δ n) (xSeq n : A⁺¹)
        (hrFn_cont n).continuousOn (continuous_id.add continuous_const).continuousOn,
        ← cfc_mul (fun u ↦ rFn n u * (u + δ n)) (rFn n) (xSeq n : A⁺¹)
          hr_mul_cont.continuousOn (hrFn_cont n).continuousOn]
      have hcongr : cfc (fun u ↦ rFn n u * (u + δ n) * rFn n u) (xSeq n : A⁺¹) =
          cfc (id : ℝ → ℝ) (xSeq n : A⁺¹) := by
        refine cfc_congr fun u hu ↦ ?_
        have hu_nn' : 0 ≤ u :=
          spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ (xSeq n) (hx_nn n)) hu
        have hden : 0 < u + δ n := add_pos_of_nonneg_of_pos hu_nn' (hδ_pos n)
        dsimp [rFn]
        rw [max_eq_left hu_nn']
        calc
          Real.sqrt (u / (u + δ n)) * (u + δ n) * Real.sqrt (u / (u + δ n)) =
              (Real.sqrt (u / (u + δ n)) * Real.sqrt (u / (u + δ n))) * (u + δ n) := by ring
          _ = (u / (u + δ n)) * (u + δ n) := by
            rw [Real.mul_self_sqrt (div_nonneg hu_nn' hden.le)]
          _ = u := div_mul_cancel₀ _ hden.ne'
      rw [hcongr, cfc_id ℝ (xSeq n : A⁺¹) hx_sa]
    have hφu_le (n : ℕ) : φ (uSeq n) ≤ ENNReal.ofReal (pSeq n).2 :=
      (hφ.mono (hu_nn n) (hu_le_x n)).trans (hφx_le n)
    have hu_lim : Tendsto uSeq atTop (𝓝 a) := by
      let s : A⁺¹ := ((CFC.sqrt a : A) : A⁺¹)
      have hs_sa : IsSelfAdjoint s :=
        Unitization.isSelfAdjoint_inr.mpr (CFC.sqrt_nonneg a).isSelfAdjoint
      have hs_sq : s * s = (a : A⁺¹) := by
        dsimp [s]
        rw [← Unitization.inr_mul, CFC.sqrt_mul_sqrt_self a ha]
      have hbound_sq (n : ℕ) :
          ‖((1 : A⁺¹) - (rSeq n : A⁺¹)) * s‖ ^ 2 ≤ δ n := by
        let invHalfFn : ℝ → ℝ := fun u ↦ (Real.sqrt (max u 0 + δ n))⁻¹
        have hinvHalf_cont : Continuous invHalfFn := by
          refine Continuous.inv₀ (Continuous.sqrt ((continuous_id.max continuous_const).add
            continuous_const)) fun u ↦ ?_
          have hden : 0 < max u 0 + δ n :=
            add_pos_of_nonneg_of_pos (le_max_right _ _) (hδ_pos n)
          exact (Real.sqrt_pos.mpr hden).ne'
        let invBFn : ℝ → ℝ := fun u ↦ (max u 0 + δ n)⁻¹
        have hinvB_cont : Continuous invBFn := by
          refine Continuous.inv₀ ((continuous_id.max continuous_const).add continuous_const)
            fun u ↦ ?_
          exact (add_pos_of_nonneg_of_pos (le_max_right _ _) (hδ_pos n)).ne'
        let invHalf : A⁺¹ := cfc invHalfFn (xSeq n : A⁺¹)
        let invB : A⁺¹ := cfc invBFn (xSeq n : A⁺¹)
        have hx_sa : IsSelfAdjoint (xSeq n : A⁺¹) :=
          Unitization.isSelfAdjoint_inr.mpr (hx_nn n).isSelfAdjoint
        have hinvHalf_sa : IsSelfAdjoint invHalf :=
          (cfc_nonneg (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))).isSelfAdjoint
        have hinvHalf_sq : invHalf * invHalf = invB := by
          rw [← cfc_mul invHalfFn invHalfFn (xSeq n : A⁺¹)
            hinvHalf_cont.continuousOn hinvHalf_cont.continuousOn]
          refine cfc_congr fun u _ ↦ ?_
          have hden : 0 ≤ max u 0 + δ n :=
            (add_pos_of_nonneg_of_pos (le_max_right _ _) (hδ_pos n)).le
          dsimp [invHalfFn, invBFn]
          rw [← mul_inv, Real.mul_self_sqrt hden]
        have hinvHalf_b : invHalf * ((xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n)) * invHalf = 1 := by
          have hb_cfc : cfc (fun u : ℝ ↦ u + δ n) (xSeq n : A⁺¹) =
              (xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n) := by
            have hid : cfc (fun u : ℝ ↦ u) (xSeq n : A⁺¹) = (xSeq n : A⁺¹) :=
              cfc_id ℝ (xSeq n : A⁺¹) hx_sa
            rw [cfc_add (xSeq n : A⁺¹) (fun u : ℝ ↦ u) (fun _ ↦ δ n)
              continuousOn_id continuousOn_const, hid, cfc_const (δ n) (xSeq n : A⁺¹) hx_sa]
          have hmul_cont : Continuous (fun u ↦ invHalfFn u * (u + δ n)) :=
            hinvHalf_cont.mul (continuous_id.add continuous_const)
          rw [← hb_cfc, ← cfc_mul invHalfFn (fun u : ℝ ↦ u + δ n) (xSeq n : A⁺¹)
            hinvHalf_cont.continuousOn (continuous_id.add continuous_const).continuousOn,
            ← cfc_mul (fun u ↦ invHalfFn u * (u + δ n)) invHalfFn (xSeq n : A⁺¹)
              hmul_cont.continuousOn hinvHalf_cont.continuousOn]
          have hcongr : cfc (fun u ↦ invHalfFn u * (u + δ n) * invHalfFn u) (xSeq n : A⁺¹) =
              cfc (1 : ℝ → ℝ) (xSeq n : A⁺¹) := by
            refine cfc_congr fun u hu ↦ ?_
            have hu_nn' : 0 ≤ u :=
              spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ (xSeq n) (hx_nn n)) hu
            have hden : 0 < u + δ n := add_pos_of_nonneg_of_pos hu_nn' (hδ_pos n)
            dsimp [invHalfFn]
            rw [max_eq_left hu_nn']
            calc
              (Real.sqrt (u + δ n))⁻¹ * (u + δ n) * (Real.sqrt (u + δ n))⁻¹ =
                  ((Real.sqrt (u + δ n))⁻¹ * (Real.sqrt (u + δ n))⁻¹) * (u + δ n) := by ring
              _ = (u + δ n)⁻¹ * (u + δ n) := by rw [← mul_inv, Real.mul_self_sqrt hden.le]
              _ = 1 := inv_mul_cancel₀ hden.ne'
          rw [hcongr, cfc_one ℝ (xSeq n : A⁺¹) hx_sa]
        have hinvHalf_a_le : invHalf * (a : A⁺¹) * invHalf ≤ 1 := by
          calc
            invHalf * (a : A⁺¹) * invHalf ≤
                invHalf * ((xSeq n : A⁺¹) + algebraMap ℝ A⁺¹ (δ n)) * invHalf :=
              hinvHalf_sa.conjugate_le_conjugate (ha_le_b n)
            _ = 1 := hinvHalf_b
        have hs_invHalf_norm : ‖invHalf * s‖ ^ 2 ≤ 1 := by
          have hmul_eq : (invHalf * s) * star (invHalf * s) = invHalf * (a : A⁺¹) * invHalf := by
            rw [star_mul, hs_sa.star_eq, hinvHalf_sa.star_eq]
            calc
              invHalf * s * (s * invHalf) = invHalf * (s * s) * invHalf := by
                simp only [mul_assoc]
              _ = invHalf * (a : A⁺¹) * invHalf := by rw [hs_sq]
          have hnn : 0 ≤ (invHalf * s) * star (invHalf * s) := mul_star_self_nonneg _
          have hnorm1 : ‖(1 : A⁺¹)‖ ≤ 1 := by
            rcases subsingleton_or_nontrivial A⁺¹ with hsub | _
            · rw [Subsingleton.elim (1 : A⁺¹) 0, norm_zero]
              exact zero_le_one
            · exact norm_one.le
          have hnorm_le := (CStarAlgebra.norm_le_norm_of_le_of_nonneg
            (hmul_eq ▸ hinvHalf_a_le) hnn).trans hnorm1
          rw [CStarRing.norm_self_mul_star, ← sq] at hnorm_le
          exact hnorm_le
        have h_s_invB_s_norm : ‖s * invB * s‖ ≤ 1 := by
          have hmul_eq : (s * invHalf) * star (s * invHalf) = s * invB * s := by
            rw [star_mul, hinvHalf_sa.star_eq, hs_sa.star_eq]
            calc
              s * invHalf * (invHalf * s) = s * (invHalf * invHalf) * s := by
                simp only [mul_assoc]
              _ = s * invB * s := by rw [hinvHalf_sq]
          rw [← hmul_eq, CStarRing.norm_self_mul_star, ← sq]
          have hstar_eq : s * invHalf = star (invHalf * s) := by
            rw [star_mul, hs_sa.star_eq, hinvHalf_sa.star_eq]
          rw [hstar_eq, norm_star]
          exact hs_invHalf_norm
        let d_n : A⁺¹ := (1 : A⁺¹) - (rSeq n : A⁺¹)
        have hd_sa : IsSelfAdjoint d_n :=
          (IsSelfAdjoint.one A⁺¹).sub (Unitization.isSelfAdjoint_inr.mpr (hr_sa n))
        have hd_sq_le : d_n * d_n ≤ δ n • invB := by
          have hx_sa : IsSelfAdjoint (xSeq n : A⁺¹) :=
            Unitization.isSelfAdjoint_inr.mpr (hx_nn n).isSelfAdjoint
          have hr_cfc : (rSeq n : A⁺¹) = cfc (rFn n) (xSeq n : A⁺¹) :=
            Unitization.real_cfcₙ_eq_cfc_inr (xSeq n) (rFn n) (hrFn_zero n)
          have hd_cfc : cfc (fun u : ℝ ↦ 1 - rFn n u) (xSeq n : A⁺¹) = d_n := by
            have hone : cfc (fun _ : ℝ ↦ (1 : ℝ)) (xSeq n : A⁺¹) = 1 :=
              cfc_one ℝ (xSeq n : A⁺¹) hx_sa
            rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (rFn n) (xSeq n : A⁺¹)
              continuousOn_const (hrFn_cont n).continuousOn, hone, ← hr_cfc]
          have hsmul_cfc : cfc (fun u : ℝ ↦ δ n * invBFn u) (xSeq n : A⁺¹) = δ n • invB := by
            simpa only [smul_eq_mul] using
              (cfc_smul (δ n) invBFn (xSeq n : A⁺¹) hinvB_cont.continuousOn)
          have hd_cont : Continuous (fun u : ℝ ↦ 1 - rFn n u) :=
            continuous_const.sub (hrFn_cont n)
          rw [← hd_cfc, ← cfc_mul (fun u : ℝ ↦ 1 - rFn n u) (fun u : ℝ ↦ 1 - rFn n u)
            (xSeq n : A⁺¹) hd_cont.continuousOn hd_cont.continuousOn, ← hsmul_cfc]
          refine cfc_mono (fun u hu ↦ ?_) (hd_cont.mul hd_cont).continuousOn
            (continuous_const.mul hinvB_cont).continuousOn
          have hu_nn' : 0 ≤ u :=
            spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ (xSeq n) (hx_nn n)) hu
          have hden : 0 < u + δ n := add_pos_of_nonneg_of_pos hu_nn' (hδ_pos n)
          let p : ℝ := Real.sqrt (u / (u + δ n))
          have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
          have hp_le : p ≤ 1 :=
            Real.sqrt_le_one.mpr ((div_le_one hden).mpr (by linarith [hδ_pos n]))
          have hp_sq : p ^ 2 = u / (u + δ n) := by
            dsimp [p]
            exact Real.sq_sqrt (div_nonneg hu_nn' hden.le)
          dsimp [rFn, invBFn]
          rw [max_eq_left hu_nn']
          change (1 - p) * (1 - p) ≤ δ n * (u + δ n)⁻¹
          calc
            (1 - p) * (1 - p) ≤ (1 - p) * (1 + p) :=
              mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hp_le)
            _ = 1 - p ^ 2 := by ring
            _ = 1 - u / (u + δ n) := by rw [hp_sq]
            _ = δ n * (u + δ n)⁻¹ := by
              field_simp [hden.ne']
              ring
        have hds_le : s * (d_n * d_n) * s ≤ δ n • (s * invB * s) := by
          have h1 := hs_sa.conjugate_le_conjugate hd_sq_le
          simpa only [smul_mul_assoc, mul_smul_comm] using h1
        have hds_nn : 0 ≤ s * (d_n * d_n) * s := by
          have hmul_eq : star (d_n * s) * (d_n * s) = s * (d_n * d_n) * s := by
            rw [star_mul, hs_sa.star_eq, hd_sa.star_eq]
            simp only [mul_assoc]
          rw [← hmul_eq]
          exact star_mul_self_nonneg _
        have hnorm_ds : ‖d_n * s‖ ^ 2 ≤ δ n * ‖s * invB * s‖ := by
          have hmul_eq : star (d_n * s) * (d_n * s) = s * (d_n * d_n) * s := by
            rw [star_mul, hs_sa.star_eq, hd_sa.star_eq]
            simp only [mul_assoc]
          have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hds_le hds_nn
          rw [← hmul_eq, CStarRing.norm_star_mul_self, ← sq, norm_smul,
            Real.norm_of_nonneg (hδ_pos n).le] at h1
          exact h1
        exact hnorm_ds.trans (mul_le_of_le_one_right (hδ_pos n).le h_s_invB_s_norm)
      have hbound_norm (n : ℕ) : ‖a - uSeq n‖ ≤ 2 * ‖CFC.sqrt a‖ * Real.sqrt (δ n) := by
        rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub]
        have hu_inr : (uSeq n : A⁺¹) = (rSeq n : A⁺¹) * (a : A⁺¹) * (rSeq n : A⁺¹) := by
          simp [uSeq, Unitization.inr_mul]
        let d_n : A⁺¹ := (1 : A⁺¹) - (rSeq n : A⁺¹)
        have hd_sa : IsSelfAdjoint d_n :=
          (IsSelfAdjoint.one A⁺¹).sub (Unitization.isSelfAdjoint_inr.mpr (hr_sa n))
        have hdiff_id : (a : A⁺¹) - (uSeq n : A⁺¹) =
            (d_n * s) * s + (rSeq n : A⁺¹) * s * (s * d_n) := by
          have h1 : (1 : A⁺¹) - d_n = (rSeq n : A⁺¹) := by dsimp [d_n]; abel
          rw [hu_inr, ← hs_sq]
          calc
            s * s - (rSeq n : A⁺¹) * (s * s) * (rSeq n : A⁺¹) =
                ((1 : A⁺¹) - (rSeq n : A⁺¹)) * s * s +
                  (rSeq n : A⁺¹) * s * (s * ((1 : A⁺¹) - (rSeq n : A⁺¹))) := by
              noncomm_ring
            _ = (d_n * s) * s + (rSeq n : A⁺¹) * s * (s * d_n) := rfl
        have hds_norm : ‖d_n * s‖ ≤ Real.sqrt (δ n) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (hbound_sq n)
        have hsd_norm : ‖s * d_n‖ ≤ Real.sqrt (δ n) := by
          have hstar : s * d_n = star (d_n * s) := by
            rw [star_mul, hs_sa.star_eq, hd_sa.star_eq]
          rw [hstar, norm_star]
          exact hds_norm
        have hs_norm : ‖s‖ = ‖CFC.sqrt a‖ := Unitization.norm_inr _
        have hr_inr_norm : ‖(rSeq n : A⁺¹)‖ ≤ 1 := by
          rw [Unitization.norm_inr]
          exact hr_norm n
        rw [hdiff_id]
        calc
          ‖(d_n * s) * s + (rSeq n : A⁺¹) * s * (s * d_n)‖ ≤
              ‖(d_n * s) * s‖ + ‖(rSeq n : A⁺¹) * s * (s * d_n)‖ := norm_add_le _ _
          _ ≤ ‖d_n * s‖ * ‖s‖ + ‖(rSeq n : A⁺¹)‖ * ‖s‖ * ‖s * d_n‖ := by
            gcongr
            · exact norm_mul_le _ _
            · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ ≤ Real.sqrt (δ n) * ‖CFC.sqrt a‖ + 1 * ‖CFC.sqrt a‖ * Real.sqrt (δ n) := by
            gcongr
            · exact hs_norm.le
            · exact hs_norm.le
          _ = 2 * ‖CFC.sqrt a‖ * Real.sqrt (δ n) := by ring
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun n ↦ by simpa [norm_sub_rev] using hbound_norm n)
      have hsqrt_tend : Tendsto (fun n ↦ 2 * ‖CFC.sqrt a‖ * Real.sqrt (δ n)) atTop (𝓝 0) := by
        simpa using
          (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hδ_tend))
      exact hsqrt_tend
    have hlim_le := hlsc.le_liminf uSeq a hu_nn ha hu_lim
    have hliminf_le : liminf (fun n ↦ φ (uSeq n)) atTop ≤ ENNReal.ofReal t := by
      have hs_enn : Tendsto (fun n ↦ ENNReal.ofReal (pSeq n).2) atTop (𝓝 (ENNReal.ofReal t)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs_tend
      calc
        liminf (fun n ↦ φ (uSeq n)) atTop ≤
            liminf (fun n ↦ ENNReal.ofReal (pSeq n).2) atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hφu_le)
        _ = ENNReal.ofReal t := hs_enn.liminf_eq
    exact ht.not_ge (hlim_le.trans hliminf_le)
  obtain ⟨g, γ, hg_lt, hγ_lt⟩ :=
    geometric_hahn_banach_closed_point hK_convex.closure isClosed_closure hnot_mem
  let f : StrongDual ℝ (selfAdjoint A) := g.comp (ContinuousLinearMap.inl ℝ (selfAdjoint A) ℝ)
  let α : ℝ := -g (0, 1)
  have hg_split (z : selfAdjoint A) (s : ℝ) : g (z, s) = f z - α * s := by
    have hp : (z, s) = ContinuousLinearMap.inl ℝ (selfAdjoint A) ℝ z + s • (0, (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, smul_eq_mul]
    simp [f, α]
    ring
  have hγ_pos : 0 < γ := by
    have h0 : g 0 < γ := hg_lt 0 (subset_closure hK_zero)
    simpa using h0
  have hK_le (p : selfAdjoint A × ℝ) (hp : p ∈ K) : g p ≤ 0 := by
    by_contra! hpos
    have hbig : ∃ c : ℝ, 0 < c ∧ γ ≤ c * g p := by
      refine ⟨γ / g p + 1, add_pos (div_pos hγ_pos hpos) zero_lt_one, ?_⟩
      have hmul : (γ / g p + 1) * g p = γ + g p := by field_simp [hpos.ne']
      linarith
    obtain ⟨c, hc_pos, hc_le⟩ := hbig
    have hmem_c : c • p ∈ K := hK_smul c hc_pos.le p hp
    have hlt := hg_lt (c • p) (subset_closure hmem_c)
    rw [map_smul, smul_eq_mul] at hlt
    linarith
  have hα_nn : 0 ≤ α := by
    have h1 := hK_le (0, 1) ⟨0, 0, le_rfl, le_rfl, zero_le_one, by simp [hφ.map_zero], by simp⟩
    rw [hg_split, map_zero, zero_sub, mul_one, neg_nonpos] at h1
    exact h1
  have hf_nn : ∀ (x : A) (hx : 0 ≤ x), 0 ≤ f ⟨x, hx.isSelfAdjoint⟩ := by
    intro x hx
    have hmem_neg : (⟨-x, hx.isSelfAdjoint.neg⟩, (0 : ℝ)) ∈ K :=
      ⟨0, x, le_rfl, hx, le_rfl, by simp [hφ.map_zero], by simp⟩
    have h1 := hK_le _ hmem_neg
    rw [hg_split, mul_zero, sub_zero] at h1
    have hneg : (⟨-x, hx.isSelfAdjoint.neg⟩ : selfAdjoint A) = -⟨x, hx.isSelfAdjoint⟩ := rfl
    rw [hneg, map_neg, neg_nonpos] at h1
    exact h1
  have hf_le_weight : ∀ (x : A) (hx : 0 ≤ x), φ x < ⊤ →
      f ⟨x, hx.isSelfAdjoint⟩ ≤ α * (φ x).toReal := by
    intro x hx hfin
    have hmem_x : (⟨x, hx.isSelfAdjoint⟩, (φ x).toReal) ∈ K :=
      ⟨x, 0, hx, le_rfl, ENNReal.toReal_nonneg, by simp [ENNReal.ofReal_toReal hfin.ne], by simp⟩
    have h1 := hK_le _ hmem_x
    rw [hg_split] at h1
    linarith
  have hf_a_gt : α * t < f aSA := by
    have h1 : γ < f aSA - α * t := by simpa [hg_split] using hγ_lt
    linarith
  have exists_real_functional :
      ∃ f₁ : selfAdjoint A →ₗ[ℝ] ℝ,
        (∀ x : A, (hx : 0 ≤ x) → 0 ≤ f₁ ⟨x, hx.isSelfAdjoint⟩) ∧
        (∀ x : A, (hx : 0 ≤ x) → ENNReal.ofReal (f₁ ⟨x, hx.isSelfAdjoint⟩) ≤ φ x) ∧
        t < f₁ aSA := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · have hf_a_pos : 0 < f aSA := by
        have h1 : γ < f aSA - α * t := by simpa [hg_split] using hγ_lt
        rw [← hα0, zero_mul, sub_zero] at h1
        exact hγ_pos.trans h1
      let c : ℝ := (t + 1) / f aSA
      have hc_pos : 0 < c := div_pos (by linarith) hf_a_pos
      refine ⟨c • f.toLinearMap, ?_, ?_, ?_⟩
      · intro x hx
        exact mul_nonneg hc_pos.le (hf_nn x hx)
      · intro x hx
        by_cases hfin : φ x < ⊤
        · have hle := hf_le_weight x hx hfin
          rw [← hα0, zero_mul] at hle
          have h0 : f ⟨x, hx.isSelfAdjoint⟩ = 0 := le_antisymm hle (hf_nn x hx)
          simp [h0]
        · rw [not_lt, top_le_iff] at hfin
          simp [hfin]
      · dsimp
        rw [div_mul_cancel₀ _ hf_a_pos.ne']
        linarith
    · refine ⟨α⁻¹ • f.toLinearMap, ?_, ?_, ?_⟩
      · intro x hx
        exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (hf_nn x hx)
      · intro x hx
        by_cases hfin : φ x < ⊤
        · have hle := hf_le_weight x hx hfin
          have hle' : α⁻¹ * f ⟨x, hx.isSelfAdjoint⟩ ≤ (φ x).toReal := by
            rw [inv_mul_le_iff₀ hα_pos]
            exact hle
          calc
            ENNReal.ofReal (α⁻¹ * f ⟨x, hx.isSelfAdjoint⟩) ≤ ENNReal.ofReal (φ x).toReal :=
              ENNReal.ofReal_le_ofReal hle'
            _ = φ x := ENNReal.ofReal_toReal hfin.ne
        · rw [not_lt, top_le_iff] at hfin
          simp [hfin]
      · dsimp
        rw [lt_inv_mul_iff₀ hα_pos]
        linarith
  obtain ⟨f₁, hf₁_nn, hf₁_le, hf₁_gt⟩ := exists_real_functional
  let ωLin : A →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ((f₁ (ℜ x) : ℝ) : ℂ) + Complex.I * ((f₁ (ℑ x) : ℝ) : ℂ)
      map_add' := fun x y ↦ by
        simp only [map_add, Complex.ofReal_add]
        ring
      map_smul' := fun c x ↦ by
        rw [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul, map_smul, map_smul,
          map_smul]
        simp only [smul_eq_mul, RingHom.id_apply]
        apply Complex.ext <;> simp }
  have hωLin_nonneg (x : A) (hx : 0 ≤ x) : ωLin x = ((f₁ ⟨x, hx.isSelfAdjoint⟩ : ℝ) : ℂ) := by
    have him : ℑ x = 0 := by
      ext
      simp [imaginaryPart_apply_coe, hx.isSelfAdjoint.star_eq]
    have hre : ℜ x = ⟨x, hx.isSelfAdjoint⟩ := by
      ext
      exact hx.isSelfAdjoint.coe_realPart
    simp [ωLin, him, hre]
  let ω : A →ₚ[ℂ] ℂ :=
    { toLinearMap := ωLin
      monotone' := fun {x y} hxy ↦ by
        rw [← sub_nonneg]
        change 0 ≤ ωLin y - ωLin x
        rw [← map_sub, hωLin_nonneg (y - x) (sub_nonneg.mpr hxy), Complex.nonneg_iff]
        exact ⟨hf₁_nn (y - x) (sub_nonneg.mpr hxy), by simp⟩ }
  refine ⟨ω, fun x hx ↦ ?_, ?_⟩
  · change ENNReal.ofReal (ωLin x).re ≤ φ x
    rw [hωLin_nonneg x hx, Complex.ofReal_re]
    exact hf₁_le x hx
  · change t < (ωLin a).re
    rw [hωLin_nonneg a ha, Complex.ofReal_re]
    exact hf₁_gt

/-- **Combes' Theorem**: a weight `φ` on a possibly non-unital $C^*$-algebra `A` is norm lower
semicontinuous on `A₊` if and only if for every `a ≥ 0`, `φ a` equals the supremum of `(ω a).re`
over all positive linear functionals `ω : A →ₚ[ℂ] ℂ` dominated by `φ` on `A₊`. -/
theorem isNormLowerSemicontinuous_iff_eq_iSup_positiveLinearMap
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) :
    IsNormLowerSemicontinuous A φ ↔
      ∀ a : A, 0 ≤ a →
        φ a =
          ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}),
            ENNReal.ofReal (ω.val a).re := by
  constructor
  · intro hlsc a ha
    refine le_antisymm ?_ (iSup_le fun ω ↦ ω.property a ha)
    by_contra! hlt
    obtain ⟨t, _, ht₁, ht₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨ω, hω_le, hω_gt⟩ := exists_positiveLinearMap_le_weight_lt hφ hlsc ha ht₂
    have hω_le' : ENNReal.ofReal (ω a).re ≤
        ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}),
          ENNReal.ofReal (ω.val a).re :=
      le_iSup (fun (ω : {ω : A →ₚ[ℂ] ℂ //
          ∀ x : A, 0 ≤ x → ENNReal.ofReal (ω x).re ≤ φ x}) ↦ ENNReal.ofReal (ω.val a).re)
        ⟨ω, hω_le⟩
    exact ht₁.not_ge (hω_le'.trans' (ENNReal.ofReal_le_ofReal hω_gt.le))
  · intro heq
    rw [isNormLowerSemicontinuous_iff]
    have hfun : (fun x : {a : A // 0 ≤ a} ↦ φ x.val) =
        fun x : {a : A // 0 ≤ a} ↦
          ⨆ (ω : {ω : A →ₚ[ℂ] ℂ // ∀ y : A, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ φ y}),
            ENNReal.ofReal (ω.val x.val).re := by
      ext1 x
      exact heq x.val x.property
    rw [hfun]
    refine lowerSemicontinuous_iSup fun ω ↦ Continuous.lowerSemicontinuous ?_
    let ωC : A →L[ℂ] ℂ := (PositiveContinuousLinearMap.ofClass ω.val : A →L[ℂ] ℂ)
    exact ENNReal.continuous_ofReal.comp
      (Complex.continuous_re.comp (ωC.continuous.comp continuous_subtypeVal))

end CombesTheorem

/-! ### Spectral Recovery Characterization of Lower Semicontinuous Weights -/

section SpectralRecovery

/-- If `a` and `b` are commuting nonnegative elements of a non-unital $C^*$-algebra `A` with
`‖b - a‖ ≤ ε`, then `cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a ≤ b`. -/
theorem posPart_sub_le_of_norm_sub_le_of_commute
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Commute a b) {ε : ℝ} (hε : ‖b - a‖ ≤ ε) :
    cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a ≤ b := by
  have hε_nn : 0 ≤ ε := (norm_nonneg (b - a)).trans hε
  have hf0 : ((0 : ℝ) - ε)⁺ = 0 := by simp [hε_nn]
  rw [← Unitization.inr_le_inr_iff ℂ, Unitization.real_cfcₙ_eq_cfc_inr a (fun t : ℝ ↦ (t - ε)⁺) hf0]
  have hab_diff : (a : A⁺¹) - algebraMap ℝ A⁺¹ ε ≤ (b : A⁺¹) := by
    have hdiff_sa : IsSelfAdjoint ((a : A⁺¹) - (b : A⁺¹)) :=
      (Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint).sub
        (Unitization.isSelfAdjoint_inr.mpr hb.isSelfAdjoint)
    have hle := hdiff_sa.le_algebraMap_norm_self
    have hnorm_eq : ‖(a : A⁺¹) - (b : A⁺¹)‖ = ‖b - a‖ := by
      rw [← Unitization.inr_sub, Unitization.norm_inr, norm_sub_rev]
    rw [hnorm_eq] at hle
    exact sub_le_comm.mp (hle.trans (algebraMap_mono A⁺¹ hε))
  have hcomm_inr : Commute ((a : A⁺¹) - algebraMap ℝ A⁺¹ ε) (b : A⁺¹) := by
    have hab1 : Commute (a : A⁺¹) (b : A⁺¹) := by
      change (a : A⁺¹) * (b : A⁺¹) = (b : A⁺¹) * (a : A⁺¹)
      rw [← Unitization.inr_mul, ← Unitization.inr_mul, hab.eq]
    exact hab1.sub_left (Algebra.commute_algebraMap_left ε (b : A⁺¹))
  have hsa1 : IsSelfAdjoint ((a : A⁺¹) - algebraMap ℝ A⁺¹ ε) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint).sub
      (IsSelfAdjoint.smul (star_trivial ε) (IsSelfAdjoint.one A⁺¹))
  have hsa2 : IsSelfAdjoint (b : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr hb.isSelfAdjoint
  have hpos_mono := CStarAlgebra.Commute.posPart_mono hcomm_inr hab_diff hsa1 hsa2
  have hb_pos : (b : A⁺¹)⁺ = (b : A⁺¹) :=
    (CFC.posPart_eq_self (b : A⁺¹)).mpr (Unitization.inr_nonneg ℂ b hb)
  have ha_sub_pos : ((a : A⁺¹) - algebraMap ℝ A⁺¹ ε)⁺ =
      cfc (fun t : ℝ ↦ (t - ε)⁺) (a : A⁺¹) := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc]
    have ha_sa : IsSelfAdjoint (a : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint
    have ha_sub_cfc : cfc (fun t : ℝ ↦ t - ε) (a : A⁺¹) = (a : A⁺¹) - algebraMap ℝ A⁺¹ ε := by
      have hid : cfc (fun t : ℝ ↦ t) (a : A⁺¹) = (a : A⁺¹) := cfc_id ℝ (a : A⁺¹) ha_sa
      rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ ε) (a : A⁺¹) continuousOn_id continuousOn_const,
        hid, cfc_const ε (a : A⁺¹) ha_sa]
    rw [← ha_sub_cfc, ← cfc_comp (·⁺ : ℝ → ℝ) (fun t : ℝ ↦ t - ε) (a : A⁺¹) ha_sa
      continuous_posPart.continuousOn (continuous_sub_right ε).continuousOn]
    rfl
  rw [hb_pos, ha_sub_pos] at hpos_mono
  exact hpos_mono

/-- As `ε → 0⁺`, `cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a` converges in norm to `a` for every `0 ≤ a`. -/
theorem tendsto_posPart_sub
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a : A} (ha : 0 ≤ a) :
    Tendsto (fun ε : ℝ ↦ cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (continuousWithinAt_id.tendsto)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf0 : ((0 : ℝ) - ε)⁺ = 0 := by simp [hε.le]
  have hsub : cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a - a = cfcₙ (fun t : ℝ ↦ (t - ε)⁺ - t) a := by
    nth_rw 2 [← cfcₙ_id (R := ℝ) a]
    rw [← cfcₙ_sub (fun t : ℝ ↦ (t - ε)⁺) (id : ℝ → ℝ) a]
    rfl
  rw [hsub]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht_nn : 0 ≤ t := quasispectrum_nonneg_of_nonneg (𝕜 := ℝ) a ha t ht
  rw [Real.norm_eq_abs]
  rcases le_total t ε with hle | hle
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr hle), zero_sub, abs_neg, abs_of_nonneg ht_nn]
    exact hle
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr hle), sub_sub_cancel_left, abs_neg,
      abs_of_nonneg hε.le]
    exact le_rfl

/-- Every norm lower semicontinuous weight `φ` on a possibly non-unital $C^*$-algebra `A`
recovers its values on `A₊` via spectral truncation from below:
`φ a = ⨆ ε > 0, φ (cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a)`. -/
theorem IsNormLowerSemicontinuous.eq_iSup_posPart_sub
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (hlsc : IsNormLowerSemicontinuous A φ)
    {a : A} (ha : 0 ≤ a) :
    φ a = ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) := by
  refine le_antisymm ?_ (iSup_le fun ε ↦ ?_)
  · have hlim := tendsto_posPart_sub ha
    have hnn : ∀ ε : ℝ, 0 ≤ cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a := fun ε ↦
      cfcₙ_nonneg fun t _ ↦ posPart_nonneg _
    have hle := hlsc.le_liminf (fun ε ↦ cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a) a hnn ha hlim
    have hbd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        φ (cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a) ≤
          ⨆ (e : {e : ℝ // 0 < e}), φ (cfcₙ (fun t : ℝ ↦ (t - e.val)⁺) a) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact le_iSup (fun (e : {e : ℝ // 0 < e}) ↦ φ (cfcₙ (fun t : ℝ ↦ (t - e.val)⁺) a)) ⟨ε, hε⟩
    exact hle.trans ((Filter.liminf_le_liminf hbd).trans_eq (Filter.liminf_const _))
  · have hcfc_nn : 0 ≤ cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a :=
      cfcₙ_nonneg fun t _ ↦ posPart_nonneg _
    have hf0 : ((0 : ℝ) - ε.val)⁺ = 0 := by simp [ε.property.le]
    have hcfc_le : cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a ≤ a := by
      nth_rw 2 [← cfcₙ_id (R := ℝ) a]
      refine cfcₙ_mono fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := quasispectrum_nonneg_of_nonneg (𝕜 := ℝ) a ha t ht
      rw [posPart_def]
      exact max_le (sub_le_self t ε.property.le) ht_nn
    exact hφ.mono hcfc_nn hcfc_le

/-- On a commutative non-unital $C^*$-algebra `A`, a weight `φ` is norm lower semicontinuous on
`A₊` if and only if `φ a = ⨆ ε > 0, φ (cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a)` for every `a ≥ 0`. -/
theorem isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub
    {A : Type*} [NonUnitalCommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) :
    IsNormLowerSemicontinuous A φ ↔
      ∀ a : A, 0 ≤ a → φ a = ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) := by
  refine ⟨fun hlsc a ha ↦ hlsc.eq_iSup_posPart_sub hφ ha, fun hrec ↦ ?_⟩
  rw [isNormLowerSemicontinuous_iff_forall_tendsto]
  intro x a hx ha hlim
  rw [hrec a ha]
  refine iSup_le fun ε ↦ ?_
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε.val ε.property
  have hle_ev : ∀ᶠ n : ℕ in atTop, φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) ≤ φ (x n) := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ hφ.mono (cfcₙ_nonneg fun _ _ ↦ posPart_nonneg _) ?_⟩
    exact posPart_sub_le_of_norm_sub_le_of_commute ha (hx n) (Commute.all a (x n))
      (by simpa [dist_eq_norm] using (hN n hn).le)
  exact le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ hle_ev

/-- A tracial weight `φ` on an arbitrary non-unital $C^*$-algebra `A` is norm lower
semicontinuous on `A₊` if and only if `φ a = ⨆ ε > 0, φ (cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a)`
for every `a ≥ 0`. -/
theorem isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub_of_tracial
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : IsWeight A φ) (htr : ∀ x : A, φ (star x * x) = φ (x * star x)) :
    IsNormLowerSemicontinuous A φ ↔
      ∀ a : A, 0 ≤ a → φ a = ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) := by
  refine ⟨fun hlsc a ha ↦ hlsc.eq_iSup_posPart_sub hφ ha, fun hrec ↦ ?_⟩
  rw [isNormLowerSemicontinuous_iff_forall_tendsto]
  intro x a hx ha hlim
  rw [hrec a ha]
  refine iSup_le fun ε ↦ ?_
  have hbound_eps : ∀ δ : ℝ, 0 < δ → δ < ε.val →
      ENNReal.ofReal (1 - δ / ε.val) * φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) ≤
        liminf (fun n ↦ φ (x n)) atTop := by
    intro δ hδ hδε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim δ hδ
    let kFn : ℝ → ℝ := fun t ↦ Real.sqrt (max (t - ε.val) 0 / max t ε.val)
    have hk_cont : Continuous kFn := by
      refine Continuous.sqrt ?_
      refine ((continuous_id.sub continuous_const).max continuous_const).div
        (continuous_id.max continuous_const) fun t ↦ ?_
      exact ((le_max_right t ε.val).trans_lt' ε.property).ne'
    have hk0 : kFn 0 = 0 := by simp [kFn, ε.property.le]
    let c : A := cfcₙ kFn a
    have hc_nn : 0 ≤ c := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hc_sa : IsSelfAdjoint c := hc_nn.isSelfAdjoint
    have hc_norm : ‖c‖ ≤ 1 := by
      refine norm_cfcₙ_le fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := quasispectrum_nonneg_of_nonneg (𝕜 := ℝ) a ha t ht
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_one.mpr ?_
      have hden : 0 < max t ε.val := ε.property.trans_le (le_max_right _ _)
      rw [div_le_one hden]
      rcases le_total t ε.val with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle]
        exact ε.property.le
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle]
        linarith [ε.property]
    have hconj_le (n : ℕ) (hn : N ≤ n) :
        (1 - δ / ε.val) • cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a ≤ c * x n * c := by
      rw [← Unitization.inr_le_inr_iff ℂ, Unitization.inr_smul, Unitization.inr_mul,
        Unitization.inr_mul]
      have hdist : ‖a - x n‖ ≤ δ := by
        simpa [dist_eq_norm, norm_sub_rev] using (hN n hn).le
      have ha_le : (a : A⁺¹) - algebraMap ℝ A⁺¹ δ ≤ (x n : A⁺¹) := by
        have hdiff_sa : IsSelfAdjoint ((a : A⁺¹) - (x n : A⁺¹)) :=
          (Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint).sub
            (Unitization.isSelfAdjoint_inr.mpr (hx n).isSelfAdjoint)
        have hle := hdiff_sa.le_algebraMap_norm_self
        have hnorm_eq : ‖(a : A⁺¹) - (x n : A⁺¹)‖ = ‖a - x n‖ := by
          rw [← Unitization.inr_sub, Unitization.norm_inr]
        rw [hnorm_eq] at hle
        exact sub_le_comm.mp (hle.trans (algebraMap_mono A⁺¹ hdist))
      have hc_sa_inr : IsSelfAdjoint (c : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr hc_sa
      have hconj := hc_sa_inr.conjugate_le_conjugate ha_le
      refine le_trans ?_ hconj
      have hc_cfc : (c : A⁺¹) = cfc kFn (a : A⁺¹) :=
        Unitization.real_cfcₙ_eq_cfc_inr a kFn hk0
      have hpos_cfc : (↑(cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) : A⁺¹) =
          cfc (fun t : ℝ ↦ (t - ε.val)⁺) (a : A⁺¹) :=
        Unitization.real_cfcₙ_eq_cfc_inr a (fun t : ℝ ↦ (t - ε.val)⁺) (by simp [ε.property.le])
      have ha_sa : IsSelfAdjoint (a : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint
      have ha_sub_cfc : cfc (fun t : ℝ ↦ t - δ) (a : A⁺¹) =
          (a : A⁺¹) - algebraMap ℝ A⁺¹ δ := by
        have hid : cfc (fun t : ℝ ↦ t) (a : A⁺¹) = (a : A⁺¹) := cfc_id ℝ (a : A⁺¹) ha_sa
        rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ δ) (a : A⁺¹) continuousOn_id continuousOn_const,
          hid, cfc_const δ (a : A⁺¹) ha_sa]
      have hpos_cont : Continuous (fun t : ℝ ↦ (t - ε.val)⁺) :=
        continuous_posPart.comp (continuous_sub_right ε.val)
      have hlhs_cfc : cfc (fun t : ℝ ↦ (1 - δ / ε.val) * (t - ε.val)⁺) (a : A⁺¹) =
          (1 - δ / ε.val) • (↑(cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) : A⁺¹) := by
        simpa only [smul_eq_mul, hpos_cfc] using
          (cfc_smul (1 - δ / ε.val) (fun t : ℝ ↦ (t - ε.val)⁺) (a : A⁺¹) hpos_cont.continuousOn)
      have hmul_cont : Continuous (fun t ↦ kFn t * (t - δ)) :=
        hk_cont.mul (continuous_sub_right δ)
      have hrhs_cfc : cfc (fun t : ℝ ↦ kFn t * (t - δ) * kFn t) (a : A⁺¹) =
          (c : A⁺¹) * ((a : A⁺¹) - algebraMap ℝ A⁺¹ δ) * (c : A⁺¹) := by
        rw [cfc_mul (fun t ↦ kFn t * (t - δ)) kFn (a : A⁺¹)
          hmul_cont.continuousOn hk_cont.continuousOn,
          cfc_mul kFn (fun t : ℝ ↦ t - δ) (a : A⁺¹)
            hk_cont.continuousOn (continuous_sub_right δ).continuousOn,
          hc_cfc, ha_sub_cfc]
      rw [← hlhs_cfc, ← hrhs_cfc]
      refine cfc_mono (fun t ht ↦ ?_) (continuous_const.mul hpos_cont).continuousOn
        (hmul_cont.mul hk_cont).continuousOn
      have ht_nn : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg ℂ a ha) ht
      dsimp [kFn]
      rcases le_total t ε.val with hle | hle
      · simp [posPart_eq_zero.mpr (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
      · have ht_pos : 0 < t := ε.property.trans_le hle
        rw [posPart_eq_self.mpr (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle),
          max_eq_left hle]
        have hsq : Real.sqrt ((t - ε.val) / t) * (t - δ) * Real.sqrt ((t - ε.val) / t) =
            ((t - ε.val) / t) * (t - δ) := by
          calc
            Real.sqrt ((t - ε.val) / t) * (t - δ) * Real.sqrt ((t - ε.val) / t) =
                (Real.sqrt ((t - ε.val) / t) * Real.sqrt ((t - ε.val) / t)) * (t - δ) := by ring
            _ = ((t - ε.val) / t) * (t - δ) := by
              rw [Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hle) ht_pos.le)]
        rw [hsq]
        have h_ineq : 1 - δ / ε.val ≤ (t - δ) / t := by
          rw [sub_div, div_self ht_pos.ne', sub_le_sub_iff_left]
          exact div_le_div_of_nonneg_left hδ.le ε.property hle
        calc
          (1 - δ / ε.val) * (t - ε.val) ≤ ((t - δ) / t) * (t - ε.val) :=
            mul_le_mul_of_nonneg_right h_ineq (sub_nonneg.mpr hle)
          _ = (t - ε.val) / t * (t - δ) := by ring
    have hφ_le_ev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (1 - δ / ε.val) * φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a) ≤ φ (x n) := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos_nn : 0 ≤ cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a :=
        cfcₙ_nonneg fun _ _ ↦ posPart_nonneg _
      have h1δ_nn : 0 ≤ 1 - δ / ε.val := by
        rw [sub_nonneg, div_le_one ε.property]
        exact hδε.le
      rw [← hφ.smul_real h1δ_nn hpos_nn]
      have hlhs_nn : 0 ≤ (1 - δ / ε.val) • cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a :=
        smul_nonneg h1δ_nn hpos_nn
      have htr_le : φ (c * x n * c) ≤ φ (x n) := by
        let y : A := CFC.sqrt (x n) * c
        have hy_star_y : star y * y = c * x n * c := by
          dsimp [y]
          rw [star_mul, hc_sa.star_eq, (CFC.sqrt_nonneg (x n)).isSelfAdjoint.star_eq]
          simp only [mul_assoc]
          rw [← mul_assoc (CFC.sqrt (x n)) (CFC.sqrt (x n)) c,
            CFC.sqrt_mul_sqrt_self (x n) (hx n)]
        have hy_y_star : y * star y = CFC.sqrt (x n) * (c * c) * CFC.sqrt (x n) := by
          dsimp [y]
          rw [star_mul, hc_sa.star_eq, (CFC.sqrt_nonneg (x n)).isSelfAdjoint.star_eq]
          simp only [mul_assoc]
        rw [← hy_star_y, htr y, hy_y_star]
        have hle_xn : CFC.sqrt (x n) * (c * c) * CFC.sqrt (x n) ≤ (‖c‖ ^ 2) • x n := by
          have hc2 : (c : A⁺¹) * (c : A⁺¹) ≤ algebraMap ℝ A⁺¹ (‖c‖ ^ 2) := by
            simpa [(Unitization.isSelfAdjoint_inr.mpr hc_sa).star_eq, Unitization.norm_inr] using
              CStarAlgebra.star_mul_le_algebraMap_norm_sq (c : A⁺¹)
          let sx : A⁺¹ := ((CFC.sqrt (x n) : A) : A⁺¹)
          have hs_sa_inr : IsSelfAdjoint sx :=
            Unitization.isSelfAdjoint_inr.mpr (CFC.sqrt_nonneg (x n)).isSelfAdjoint
          have hsx_sq : sx * sx = (x n : A⁺¹) := by
            dsimp [sx]
            rw [← Unitization.inr_mul, CFC.sqrt_mul_sqrt_self (x n) (hx n)]
          have hconj := hs_sa_inr.conjugate_le_conjugate hc2
          have hlhs_eq : sx * ((c : A⁺¹) * (c : A⁺¹)) * sx =
              (↑(CFC.sqrt (x n) * (c * c) * CFC.sqrt (x n)) : A⁺¹) := by
            simp [sx, Unitization.inr_mul]
          have hrhs_eq : sx * algebraMap ℝ A⁺¹ (‖c‖ ^ 2) * sx = ((‖c‖ ^ 2) • (x n : A⁺¹)) := by
            rw [mul_assoc, (Algebra.commute_algebraMap_left (‖c‖ ^ 2) sx).eq, ← mul_assoc,
              hsx_sq, Algebra.smul_def,
              (Algebra.commute_algebraMap_left (‖c‖ ^ 2) (x n : A⁺¹)).eq]
          rw [hlhs_eq, hrhs_eq, ← Unitization.inr_smul, Unitization.inr_le_inr_iff ℂ] at hconj
          exact hconj
        have hnorm_sq_le : ‖c‖ ^ 2 ≤ 1 := by nlinarith [hc_norm, norm_nonneg c]
        have hconj_nn : 0 ≤ CFC.sqrt (x n) * (c * c) * CFC.sqrt (x n) := by
          rw [← hy_y_star]
          exact mul_star_self_nonneg y
        have hle_final : CFC.sqrt (x n) * (c * c) * CFC.sqrt (x n) ≤ x n :=
          hle_xn.trans (smul_le_of_le_one_left (hx n) hnorm_sq_le)
        exact hφ.mono hconj_nn hle_final
      exact (hφ.mono hlhs_nn (hconj_le n hn)).trans htr_le
    exact le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ hφ_le_ev
  have h_tend_mul :
      Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (1 - δ / ε.val) * φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a))
        (𝓝[>] 0) (𝓝 (φ (cfcₙ (fun t : ℝ ↦ (t - ε.val)⁺) a))) := by
    have hlin : Tendsto (fun δ : ℝ ↦ 1 - δ / ε.val) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id.tendsto
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.div_const ε.val)
    have h1 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (1 - δ / ε.val)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  refine le_of_tendsto h_tend_mul ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ε.property] with δ hδ_pos hδ_lt
  exact hbound_eps δ hδ_pos hδ_lt.2

end SpectralRecovery

end CStarAlgebra
