/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.AutomorphismModulus
public import PaperLib.MeasureTheory.Group.NormalQuotientWeil
public import PaperLib.Topology.Algebra.SemidirectProduct
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Haar Measures and Action Moduli on Topological Semidirect Products

Given locally compact Hausdorff topological groups `K` and `H` and a jointly continuous twisting
homomorphism `θ : H →* MulAut K`, this module constructs the action modulus
`MeasureTheory.semidirectActionModulus θ : H → ℝ≥0`, builds the canonical regular left Haar
measure `MeasureTheory.semidirectHaar θ μK μH` on `K ⋊[θ] H` without assuming second
countability or σ-finiteness via Riesz–Markov–Kakutani representation, proves the invariant-subgroup
modulus factorization `δ_{H, K}(h) = δ_{H, N}(h) · δ_{H, K/N}(h)` (Bourbaki, *Integration*,
Chap. VII, §2, Prop. 11), identifies `(K ⋊[θ] H) ⧸ N'` topologically and Haar-theoretically with
`(K ⧸ N) ⋊[θ̃] H` when `N ≤ K` is `θ`-invariant closed normal, and provides a concrete
non-unimodular example.

## Main declarations

- `MeasureTheory.actionMulEquiv`: bundled topological group automorphism `K ≃ₜ* K` given by `θ h`.
- `MeasureTheory.semidirectActionModulus`, `MeasureTheory.semidirectActionModulus_def`,
  `MeasureTheory.semidirectActionModulus_eq_inv`,
  `MeasureTheory.continuous_semidirectActionModulus`,
  `MeasureTheory.semidirectActionModulus_one`, `MeasureTheory.semidirectActionModulus_mul`,
  `MeasureTheory.semidirectActionModulus_inv`,
  `MeasureTheory.semidirectActionModulus_eq_one_of_compactSpace`,
  `MeasureTheory.integral_comp_semidirectAction`,
  `MeasureTheory.lintegral_comp_semidirectAction`: the Haar action modulus `δ_{H,K}(h)`
  characterizing `dλ_K(θ_h(s)) = δ_{H,K}(h)⁻¹ dλ_K(s)` and its change-of-variables calculus.
- `MeasureTheory.semidirectPullbackFunctional`, `MeasureTheory.semidirectHaar`,
  `MeasureTheory.semidirectHaar_def`, `MeasureTheory.semidirectHaar_regular`,
  `MeasureTheory.semidirectHaar_isHaarMeasure`, `MeasureTheory.semidirectHaar_unique`,
  `MeasureTheory.integral_semidirectHaar_of_hasCompactSupport`,
  `MeasureTheory.integral_semidirectHaar_of_hasCompactSupport_vector`,
  `MeasureTheory.integral_semidirectHaar_of_hasCompactSupport_complex`: the canonical regular left
  Haar measure on `K ⋊[θ] H` integrating `f ∈ C_c(K ⋊[θ] H, E)` to
  `∫ h, δ_{H,K}(h) • ∫ k, f ⟨k, h⟩ ∂μK ∂μH`.
- `MeasureTheory.semidirectNormalSubgroup`, `MeasureTheory.normal_semidirectNormalSubgroup`,
  `MeasureTheory.semidirectNormalSubgroup_isClosed`, `MeasureTheory.semidirectNormalSubgroupEquiv`,
  `MeasureTheory.semidirectRestrictAction`, `MeasureTheory.semidirectQuotientAction`,
  `MeasureTheory.semidirectQuotientEquiv`,
  `MeasureTheory.semidirectActionModulus_restrict_mul_quotient`,
  `MeasureTheory.normalQuotientHaar_semidirectQuotientEquiv`: modulus factorization
  `δ_{H,K}(h) = δ_{H,N}(h) · δ_{H,K/N}(h)` and quotient isomorphism
  `(K ⋊[θ] H) ⧸ inl(N) ≃ₜ* (K ⧸ N) ⋊[θ̃] H` identifying `normalQuotientHaar` with
  `semidirectHaar`.
- `MeasureTheory.witness_semidirectHaar_affine_real`: concrete `ax + b`-style semidirect product
  example on `Multiplicative ℝ ⋊[θ] Multiplicative ℝ` showing non-unimodular scaling
  `δ_{H,K}(a) = exp(-a)`.

## References

* Arash Ghaani Farashahi, *Banach Convolution Modules of Group Algebras on Covariant Functions
  of Characters of Normal Subgroups*, arXiv:2103.04929 (2021) (source licensed under CC BY 4.0).
-/

open Set Filter Function TopologicalSpace Topology CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

public section

/-! ### Action modulus `semidirectActionModulus` -/

section ActionMulEquiv

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- The automorphism `θ h` of `K` bundled as a topological group isomorphism `K ≃ₜ* K`. -/
@[expose] def actionMulEquiv (h : H) : K ≃ₜ* K where
  toMulEquiv := θ h
  continuous_toFun := SemidirectProduct.ContinuousAction.continuous_mulAut h
  continuous_invFun := by
    change Continuous ⇑((θ h).symm)
    rw [show ⇑((θ h).symm) = ⇑(θ h⁻¹) from funext fun k ↦ by simp [map_inv]]
    exact SemidirectProduct.ContinuousAction.continuous_mulAut h⁻¹

theorem actionMulEquiv_def (h : H) :
    (actionMulEquiv θ h).toMulEquiv = θ h := rfl

@[simp, grind =]
theorem actionMulEquiv_apply (h : H) (k : K) :
    actionMulEquiv θ h k = θ h k := rfl

@[simp, grind =]
theorem actionMulEquiv_symm_apply (h : H) (k : K) :
    (actionMulEquiv θ h).symm k = θ h⁻¹ k := by
  change (θ h)⁻¹ k = θ h⁻¹ k
  rw [map_inv]

end ActionMulEquiv

section ActionModulus

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- The Haar action modulus `δ_{H,K}(h)` characterizing `dλ_K(θ_h(s)) = δ_{H,K}(h)⁻¹ dλ_K(s)`,
defined as `mulEquivHaarChar (actionMulEquiv θ h⁻¹) = (mulEquivHaarChar (actionMulEquiv θ h))⁻¹`. -/
@[expose] noncomputable def semidirectActionModulus (h : H) : ℝ≥0 :=
  mulEquivHaarChar (actionMulEquiv θ h⁻¹)

theorem semidirectActionModulus_def (h : H) :
    semidirectActionModulus θ h = mulEquivHaarChar (actionMulEquiv θ h⁻¹) := rfl

/-- The action modulus is the reciprocal of the Mathlib Haar character of `θ h`. -/
theorem semidirectActionModulus_eq_inv (h : H) :
    semidirectActionModulus θ h = (mulEquivHaarChar (actionMulEquiv θ h))⁻¹ := by
  rw [semidirectActionModulus_def]
  have hsymm : actionMulEquiv θ h⁻¹ = (actionMulEquiv θ h).symm := by
    ext k; simp
  rw [hsymm, mulEquivHaarChar_symm]

/-- Positivity of the Haar action modulus. -/
theorem semidirectActionModulus_pos (h : H) : 0 < semidirectActionModulus θ h :=
  mulEquivHaarChar_pos _

/-- The Haar action modulus maps `1 : H` to `1`. -/
@[simp, grind =]
theorem semidirectActionModulus_one : semidirectActionModulus θ 1 = 1 := by
  rw [semidirectActionModulus_def, inv_one]
  have hrefl : actionMulEquiv θ 1 = ContinuousMulEquiv.refl K := by
    ext k; simp
  rw [hrefl, mulEquivHaarChar_refl]

/-- Multiplicativity of the Haar action modulus: `δ(h₁ * h₂) = δ(h₁) * δ(h₂)`. -/
theorem semidirectActionModulus_mul (h₁ h₂ : H) :
    semidirectActionModulus θ (h₁ * h₂) =
      semidirectActionModulus θ h₁ * semidirectActionModulus θ h₂ := by
  rw [semidirectActionModulus_def, semidirectActionModulus_def, semidirectActionModulus_def,
    mul_inv_rev]
  have htrans : actionMulEquiv θ (h₂⁻¹ * h₁⁻¹) =
      (actionMulEquiv θ h₁⁻¹).trans (actionMulEquiv θ h₂⁻¹) := by
    ext k; simp
  rw [htrans, mulEquivHaarChar_trans]

/-- Inversion law for the Haar action modulus: `δ(h⁻¹) = δ(h)⁻¹`. -/
theorem semidirectActionModulus_inv (h : H) :
    semidirectActionModulus θ h⁻¹ = (semidirectActionModulus θ h)⁻¹ := by
  rw [semidirectActionModulus_def, semidirectActionModulus_eq_inv, inv_inv, inv_inv]

/-- On a compact group `K`, the Haar action modulus is identically `1`. -/
theorem semidirectActionModulus_eq_one_of_compactSpace [CompactSpace K] (h : H) :
    semidirectActionModulus θ h = 1 := by
  rw [semidirectActionModulus_def]
  exact mulEquivHaarChar_eq_one_of_compactSpace _

/-- Change of variables in the Bochner integral on `K` under the twisting automorphism `θ h`. -/
theorem integral_comp_semidirectAction (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : H) (g : K → E) :
    ∫ k : K, g (θ h k) ∂μK = (semidirectActionModulus θ h : ℝ) • ∫ k : K, g k ∂μK := by
  have hcomp := integral_comp_mulEquiv (μ := μK) (actionMulEquiv θ h) g
  rw [semidirectActionModulus_eq_inv, NNReal.coe_inv]
  exact hcomp

/-- Change of variables in the lower Lebesgue integral on `K` under `θ h`. -/
theorem lintegral_comp_semidirectAction (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (h : H) (g : K → ℝ≥0∞) :
    ∫⁻ k : K, g (θ h k) ∂μK = (semidirectActionModulus θ h : ℝ≥0∞) * ∫⁻ k : K, g k ∂μK := by
  have hcomp := lintegral_comp_mulEquiv (μ := μK) (actionMulEquiv θ h) g
  rw [semidirectActionModulus_eq_inv]
  exact hcomp

/-- Continuity of the Haar action modulus `δ_{H,K} : H → ℝ≥0`. -/
@[continuity, fun_prop]
theorem continuous_semidirectActionModulus [ContinuousInv H] [LocallyCompactSpace H] :
    Continuous (semidirectActionModulus θ) := by
  obtain ⟨g, hg_supp, hg_nonneg, hg_one⟩ := exists_continuous_nonneg_pos (1 : K)
  let μK : Measure K := Measure.haar
  have hpos_int : 0 < ∫ k : K, g k ∂μK :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nonneg hg_one
  let Φ : H → ℝ := fun h : H ↦ ∫ k : K, g (θ h k) ∂μK
  have hΦ_eq : ∀ h : H, Φ h = (semidirectActionModulus θ h : ℝ) * ∫ k : K, g k ∂μK := by
    intro h
    simpa [Φ, smul_eq_mul] using integral_comp_semidirectAction θ μK h (⇑g)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro h₀
    obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds h₀
    let C : Set K := (fun p : H × K ↦ θ p.1⁻¹ p.2) '' (V ×ˢ tsupport g)
    have hCc : IsCompact C :=
      (hVc.prod hg_supp).image (continuous_fst.inv.semidirectAction continuous_snd)
    have hcontOn :
        ContinuousOn (Function.uncurry fun (h : H) (k : K) ↦ g (θ h k)) (V ×ˢ Set.univ) :=
      (g.continuous.comp (continuous_fst.semidirectAction continuous_snd)).continuousOn
    refine (continuousOn_integral_of_compact_support hCc hcontOn fun h k hh hk ↦ ?_).continuousAt
      hVnhds
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hk ⟨(h, θ h k), ⟨hh, hmem⟩, ?_⟩
    change θ h⁻¹ (θ h k) = k
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  have hcoe_cont : Continuous (fun h : H ↦ (semidirectActionModulus θ h : ℝ)) := by
    have heq : (fun h : H ↦ (semidirectActionModulus θ h : ℝ)) =
        fun h : H ↦ Φ h / ∫ k : K, g k ∂μK := by
      ext h; rw [hΦ_eq h, mul_div_cancel_right₀ _ hpos_int.ne']
    rw [heq]
    exact hΦ_cont.div_const _
  exact Continuous.nnRealMk hcoe_cont _

end ActionModulus

/-! ### Canonical Regular Left Haar Measure on `K ⋊[θ] H` -/

section SemidirectHaar

private lemma integrable_fiber_of_hasCompactSupport {K H E : Type*} [Group K] [Group H]
    [TopologicalSpace K] [TopologicalSpace H] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] {θ : H →* MulAut K} (μK : Measure K)
    [IsFiniteMeasureOnCompacts μK] {f : K ⋊[θ] H → E} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (h : H) :
    Integrable (fun k : K ↦ f ⟨k, h⟩) μK := by
  refine (hfc.comp (SemidirectProduct.continuous_mk continuous_id
    continuous_const)).integrable_of_hasCompactSupport ?_
  have hcomp : IsCompact (SemidirectProduct.left '' tsupport f) :=
    hfs.image SemidirectProduct.continuous_left
  refine hcomp.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun k hk ↦ ?_) hcomp.isClosed)
  rw [Function.mem_support] at hk
  exact ⟨⟨k, h⟩, subset_tsupport f hk, rfl⟩

private lemma hasCompactSupport_fiberIntegral {K H E : Type*} [Group K] [Group H]
    [TopologicalSpace K] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ] (μK : Measure K)
    {f : K ⋊[θ] H → E} (hfs : HasCompactSupport f) :
    HasCompactSupport (fun h : H ↦ (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK) := by
  have hK : IsCompact (SemidirectProduct.right '' tsupport f) :=
    hfs.image SemidirectProduct.continuous_right
  refine HasCompactSupport.intro' hK hK.isClosed fun h hh ↦ ?_
  have hzero : (fun k : K ↦ f ⟨k, h⟩) = 0 := funext fun k ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hh ⟨⟨k, h⟩, hmem, rfl⟩
  rw [hzero]
  simp

private lemma continuous_fiberIntegral {K H E : Type*} [Group K] [Group H]
    [TopologicalSpace K] [TopologicalSpace H] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [ContinuousInv H] [LocallyCompactSpace H]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : H →* MulAut K)
    [SemidirectProduct.ContinuousAction θ] (μK : Measure K) [IsFiniteMeasureOnCompacts μK]
    {f : K ⋊[θ] H → E} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun h : H ↦ (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK) := by
  have hcont_int : Continuous (fun h : H ↦ ∫ k : K, f ⟨k, h⟩ ∂μK) := by
    have hK : IsCompact (SemidirectProduct.left '' tsupport f) :=
      hfs.image SemidirectProduct.continuous_left
    refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hK
      (hfc.comp (SemidirectProduct.continuous_mk continuous_snd continuous_fst)).continuousOn
      fun h k _ hk ↦ ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hk ⟨⟨k, h⟩, hmem, rfl⟩
  exact (NNReal.continuous_coe.comp (continuous_semidirectActionModulus θ)).smul hcont_int

private lemma integral_fiber_translate {K H E : Type*} [Group K] [Group H]
    [TopologicalSpace K] [TopologicalSpace H] [IsTopologicalGroup K] [IsTopologicalGroup H]
    [LocallyCompactSpace K] [MeasurableSpace K] [MeasurableSpace H]
    [BorelSpace K] [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (μH : Measure H) [μH.IsHaarMeasure]
    (f : K ⋊[θ] H → E) (a : K ⋊[θ] H) :
    ∫ h : H, (semidirectActionModulus θ h : ℝ) • ∫ k : K, f (a * ⟨k, h⟩) ∂μK ∂μH =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH := by
  have hmul : ∀ (h : H) (k : K), a * ⟨k, h⟩ = ⟨a.left * θ a.right k, a.right * h⟩ :=
    fun _ _ ↦ rfl
  simp_rw [hmul]
  have hK_shift : ∀ h : H,
      ∫ k : K, f ⟨a.left * θ a.right k, a.right * h⟩ ∂μK =
        (semidirectActionModulus θ a.right : ℝ) • ∫ k : K, f ⟨k, a.right * h⟩ ∂μK := by
    intro h
    let g : K → E := fun k ↦ f ⟨k, a.right * h⟩
    have hmul_left : MeasurableEmbedding (fun k : K ↦ a.left * k) :=
      (Homeomorph.mulLeft a.left).toMeasurableEquiv.measurableEmbedding
    have hleft_eq : ∫ k : K, g (a.left * k) ∂μK = ∫ k : K, g k ∂μK := by
      have himg := hmul_left.integral_map (μ := μK) g
      rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self a.left] at himg
      exact himg.symm
    have hθ_eq := integral_comp_semidirectAction θ μK a.right (fun k ↦ g (a.left * k))
    change ∫ k : K, f ⟨a.left * θ a.right k, a.right * h⟩ ∂μK = _ at hθ_eq
    rw [hleft_eq] at hθ_eq
    exact hθ_eq
  simp_rw [hK_shift]
  have hcoeff : ∀ h : H,
      (semidirectActionModulus θ h : ℝ) •
        ((semidirectActionModulus θ a.right : ℝ) • ∫ k : K, f ⟨k, a.right * h⟩ ∂μK) =
      (semidirectActionModulus θ (a.right * h) : ℝ) • ∫ k : K, f ⟨k, a.right * h⟩ ∂μK := by
    intro h
    rw [smul_smul, semidirectActionModulus_mul, NNReal.coe_mul, mul_comm]
  simp_rw [hcoeff]
  have hH_mul : MeasurableEmbedding (fun h : H ↦ a.right * h) :=
    (Homeomorph.mulLeft a.right).toMeasurableEquiv.measurableEmbedding
  have himg := hH_mul.integral_map (μ := μH) (fun h' : H ↦
    (semidirectActionModulus θ h' : ℝ) • ∫ k : K, f ⟨k, h'⟩ ∂μK)
  rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self a.right] at himg
  exact himg.symm

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [T2Space K] [T2Space H] [IsTopologicalGroup K] [IsTopologicalGroup H]
  [LocallyCompactSpace K] [LocallyCompactSpace H]
  [MeasurableSpace K] [MeasurableSpace H] [BorelSpace K] [BorelSpace H]
  (θ : H →* MulAut K) [SemidirectProduct.ContinuousAction θ]

/-- The positive linear functional on `C_c(K ⋊[θ] H, ℝ)` defining left Haar integration via
`f ↦ ∫ h, δ_{H,K}(h) * ∫ k, f ⟨k, h⟩ ∂μK ∂μH`. -/
@[expose] noncomputable def semidirectPullbackFunctional
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] :
    C_c(K ⋊[θ] H, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ∫ h : H, (semidirectActionModulus θ h : ℝ) * ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH
      map_add' := fun f₁ f₂ ↦ by
        have h1 := (continuous_fiberIntegral θ μK f₁.continuous
          f₁.hasCompactSupport).integrable_of_hasCompactSupport
          (μ := μH) (hasCompactSupport_fiberIntegral θ μK f₁.hasCompactSupport)
        have h2 := (continuous_fiberIntegral θ μK f₂.continuous
          f₂.hasCompactSupport).integrable_of_hasCompactSupport
          (μ := μH) (hasCompactSupport_fiberIntegral θ μK f₂.hasCompactSupport)
        have hpt : (fun h : H ↦ (semidirectActionModulus θ h : ℝ) * ∫ k : K, (f₁ + f₂) ⟨k, h⟩ ∂μK) =
            (fun h : H ↦ (semidirectActionModulus θ h : ℝ) * ∫ k : K, f₁ ⟨k, h⟩ ∂μK) +
            (fun h : H ↦ (semidirectActionModulus θ h : ℝ) * ∫ k : K, f₂ ⟨k, h⟩ ∂μK) := by
          ext h
          have hf1i : Integrable (fun k : K ↦ f₁ ⟨k, h⟩) μK :=
            integrable_fiber_of_hasCompactSupport μK f₁.continuous f₁.hasCompactSupport h
          have hf2i : Integrable (fun k : K ↦ f₂ ⟨k, h⟩) μK :=
            integrable_fiber_of_hasCompactSupport μK f₂.continuous f₂.hasCompactSupport h
          dsimp only [Pi.add_apply, CompactlySupportedContinuousMap.coe_add]
          rw [integral_add hf1i hf2i, mul_add]
        rw [hpt]
        exact integral_add h1 h2
      map_smul' := fun c f ↦ by
        have hpt : (fun h : H ↦ (semidirectActionModulus θ h : ℝ) * ∫ k : K, (c • f) ⟨k, h⟩ ∂μK) =
            fun h : H ↦ c * ((semidirectActionModulus θ h : ℝ) * ∫ k : K, f ⟨k, h⟩ ∂μK) := by
          ext h
          dsimp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [integral_const_mul]
          ring
        rw [hpt, RingHom.id_apply, integral_const_mul, smul_eq_mul] }
    fun f hf ↦ integral_nonneg fun h ↦
      mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun k ↦ hf ⟨k, h⟩)

theorem semidirectPullbackFunctional_apply
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (f : C_c(K ⋊[θ] H, ℝ)) :
    semidirectPullbackFunctional θ μK μH f =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) * ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH := rfl

variable [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]

/-- The canonical regular left Haar measure on `K ⋊[θ] H` constructed via
Riesz–Markov–Kakutani representation of `semidirectPullbackFunctional`. -/
@[expose] noncomputable def semidirectHaar
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] : Measure (K ⋊[θ] H) :=
  RealRMK.rieszMeasure (semidirectPullbackFunctional θ μK μH)

theorem semidirectHaar_def
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] :
    semidirectHaar θ μK μH = RealRMK.rieszMeasure (semidirectPullbackFunctional θ μK μH) := rfl

/-- `semidirectHaar` is a regular Borel measure on `K ⋊[θ] H`. -/
theorem semidirectHaar_regular
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] :
    (semidirectHaar θ μK μH).Regular :=
  RealRMK.regular_rieszMeasure _

/-- `semidirectHaar` is a left Haar measure on `K ⋊[θ] H`. -/
theorem semidirectHaar_isHaarMeasure
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] :
    (semidirectHaar θ μK μH).IsHaarMeasure := by
  let μ := semidirectHaar θ μK μH
  have hreg : μ.Regular := semidirectHaar_regular θ μK μH
  have hleft : μ.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    have : (Measure.map (a * ·) μ).Regular := Measure.Regular.map (μ := μ) (Homeomorph.mulLeft a)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let fa : C_c(K ⋊[θ] H, ℝ) :=
      ⟨⟨fun x ↦ f (a * x), f.continuous.comp (continuous_const.mul continuous_id)⟩,
        f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a)⟩
    calc
      ∫ x, f x ∂(Measure.map (a * ·) μ) = ∫ x, f (a * x) ∂μ :=
        integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
          f.continuous.aestronglyMeasurable
      _ = semidirectPullbackFunctional θ μK μH fa :=
        RealRMK.integral_rieszMeasure _ fa
      _ = semidirectPullbackFunctional θ μK μH f :=
        integral_fiber_translate θ μK μH (⇑f) a
      _ = ∫ x, f x ∂μ :=
        (RealRMK.integral_rieszMeasure _ f).symm
  have hne : NeZero μ := by
    refine ⟨fun h0 ↦ ?_⟩
    obtain ⟨gK, hgK_supp, hgK_nn, hgK_one⟩ := exists_continuous_nonneg_pos (1 : K)
    obtain ⟨gH, hgH_supp, hgH_nn, hgH_one⟩ := exists_continuous_nonneg_pos (1 : H)
    let hprod : (K ⋊[θ] H) ≃ₜ (K × H) := SemidirectProduct.homeomorphProd
    have hprod_comp : IsCompact (hprod.symm '' (tsupport gK ×ˢ tsupport gH)) :=
      (hgK_supp.prod hgH_supp).image hprod.symm.continuous
    let f₀ : C_c(K ⋊[θ] H, ℝ) :=
      ⟨⟨fun x ↦ gK x.left * gH x.right,
          (gK.continuous.comp SemidirectProduct.continuous_left).mul
            (gH.continuous.comp SemidirectProduct.continuous_right)⟩,
        HasCompactSupport.intro' hprod_comp hprod_comp.isClosed fun x hx ↦ by
          by_cases hxK : x.left ∈ tsupport gK
          · have hxH : x.right ∉ tsupport gH := fun hm ↦
              hx ⟨(x.left, x.right), ⟨hxK, hm⟩,
                hprod.symm_apply_eq.mpr (SemidirectProduct.homeomorphProd_apply x).symm⟩
            simp [image_eq_zero_of_notMem_tsupport hxH]
          · simp [image_eq_zero_of_notMem_tsupport hxK]⟩
    have hposK : 0 < ∫ k : K, gK k ∂μK :=
      gK.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgK_supp hgK_nn hgK_one
    have hposH : 0 < ∫ h : H, (semidirectActionModulus θ h : ℝ) * gH h ∂μH := by
      refine ((NNReal.continuous_coe.comp (continuous_semidirectActionModulus θ)).mul
        gH.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : H))
        (hgH_supp.mul_left) (fun h ↦ mul_nonneg (NNReal.coe_nonneg _) (hgH_nn h)) ?_
      simp [hgH_one]
    have hfun_eq : semidirectPullbackFunctional θ μK μH f₀ =
        (∫ h : H, (semidirectActionModulus θ h : ℝ) * gH h ∂μH) * ∫ k : K, gK k ∂μK := by
      rw [semidirectPullbackFunctional_apply]
      have hslice : ∀ h : H,
          (semidirectActionModulus θ h : ℝ) * ∫ k : K, f₀ ⟨k, h⟩ ∂μK =
            ((semidirectActionModulus θ h : ℝ) * gH h) * ∫ k : K, gK k ∂μK := fun h ↦ by
        change (semidirectActionModulus θ h : ℝ) * ∫ k : K, gK k * gH h ∂μK = _
        rw [integral_mul_const]
        ring
      simp_rw [hslice, integral_mul_const]
    have hpos_tot : 0 < ∫ x, f₀ x ∂μ := by
      dsimp only [μ]
      rw [semidirectHaar_def, RealRMK.integral_rieszMeasure, hfun_eq]
      exact mul_pos hposH hposK
    rw [h0, integral_zero_measure] at hpos_tot
    exact lt_irrefl 0 hpos_tot
  exact { map_mul_left_eq_self := hleft.map_mul_left_eq_self
          lt_top_of_isCompact := fun _ hK ↦ hK.measure_lt_top
          open_pos := fun _ hU hUne ↦ (IsOpen.measure_pos μ hU hUne).ne' }

/-- Integration formula for `semidirectHaar` on `C_c(K ⋊[θ] H, ℝ)`. -/
theorem integral_semidirectHaar_of_hasCompactSupport
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    {f : K ⋊[θ] H → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : K ⋊[θ] H, f x ∂(semidirectHaar θ μK μH) =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) * ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH :=
  RealRMK.integral_rieszMeasure (semidirectPullbackFunctional θ μK μH) ⟨⟨f, hfc⟩, hfs⟩

/-- Integration formula for `semidirectHaar` on `C_c(K ⋊[θ] H, E)` for any real Banach space `E`. -/
theorem integral_semidirectHaar_of_hasCompactSupport_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure]
    {f : K ⋊[θ] H → E} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : K ⋊[θ] H, f x ∂(semidirectHaar θ μK μH) =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH := by
  have : (semidirectHaar θ μK μH).IsHaarMeasure := semidirectHaar_isHaarMeasure θ μK μH
  have hintG : Integrable f (semidirectHaar θ μK μH) := hfc.integrable_of_hasCompactSupport hfs
  have hintH :
      Integrable (fun h : H ↦ (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK) μH :=
    (continuous_fiberIntegral θ μK hfc hfs).integrable_of_hasCompactSupport
      (hasCompactSupport_fiberIntegral θ μK hfs)
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro L
  rw [← L.integral_comp_comm hintG, ← L.integral_comp_comm hintH]
  have hcomm : ∀ h : H,
      L ((semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK) =
        (semidirectActionModulus θ h : ℝ) * ∫ k : K, L (f ⟨k, h⟩) ∂μK := fun h ↦ by
    rw [map_smul, smul_eq_mul, ← L.integral_comp_comm
      (integrable_fiber_of_hasCompactSupport μK hfc hfs h)]
  simp_rw [hcomm]
  exact integral_semidirectHaar_of_hasCompactSupport θ μK μH (L.continuous.comp hfc)
    (hfs.comp_left L.map_zero)

/-- Integration formula for `semidirectHaar` on `C_c(K ⋊[θ] H, ℂ)`. -/
theorem integral_semidirectHaar_of_hasCompactSupport_complex
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure]
    {f : K ⋊[θ] H → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ x : K ⋊[θ] H, f x ∂(semidirectHaar θ μK μH) =
      ∫ h : H, (semidirectActionModulus θ h : ℝ) • ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH :=
  integral_semidirectHaar_of_hasCompactSupport_vector θ μK μH hfc hfs

/-- Uniqueness of `semidirectHaar` among regular measures on `K ⋊[θ] H` satisfying
the iterated integration formula on `C_c(K ⋊[θ] H, ℝ)`. -/
theorem semidirectHaar_unique
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (ν : Measure (K ⋊[θ] H)) [ν.Regular]
    (hν : ∀ f : K ⋊[θ] H → ℝ, Continuous f → HasCompactSupport f →
      ∫ x : K ⋊[θ] H, f x ∂ν =
        ∫ h : H, (semidirectActionModulus θ h : ℝ) * ∫ k : K, f ⟨k, h⟩ ∂μK ∂μH) :
    ν = semidirectHaar θ μK μH := by
  have : (semidirectHaar θ μK μH).Regular := semidirectHaar_regular θ μK μH
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hfc : Continuous (⇑f) := f.continuous
  have hfs : HasCompactSupport (⇑f) := f.hasCompactSupport
  rw [hν (⇑f) hfc hfs,
    integral_semidirectHaar_of_hasCompactSupport θ μK μH hfc hfs]

end SemidirectHaar

/-! ### Invariant Subgroups, Quotient Modulus Factorization, and Quotient Haar Isomorphism -/

section InvariantSubgroupAlgebraic

variable {K H : Type*} [Group K] [Group H] (θ : H →* MulAut K) (N : Subgroup K)

/-- The embedded subgroup `inl(N) = {⟨s, 1⟩ | s ∈ N}` inside `K ⋊[θ] H` for a subgroup `N ≤ K`.
It is normal in `K ⋊[θ] H` when `N` is normal in `K` and `θ`-invariant
(see `normal_semidirectNormalSubgroup`). -/
@[expose] def semidirectNormalSubgroup : Subgroup (K ⋊[θ] H) where
  carrier := {x | x.left ∈ N ∧ x.right = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, by simp [ha.2, hb.2]⟩
    change a.left * θ a.right b.left ∈ N
    rw [ha.2, map_one, MulAut.one_apply]
    exact N.mul_mem ha.1 hb.1
  one_mem' := ⟨N.one_mem, rfl⟩
  inv_mem' {a} ha := ⟨by
    change θ a.right⁻¹ a.left⁻¹ ∈ N
    rw [ha.2, inv_one, map_one, MulAut.one_apply]
    exact N.inv_mem ha.1, by simp [ha.2]⟩

@[simp, grind =]
theorem semidirectNormalSubgroup_mem (x : K ⋊[θ] H) :
    x ∈ semidirectNormalSubgroup θ N ↔ x.left ∈ N ∧ x.right = 1 := Iff.rfl

/-- Normality of `semidirectNormalSubgroup θ N` in `K ⋊[θ] H` whenever `N ≤ K` is normal and
`θ`-invariant. -/
theorem normal_semidirectNormalSubgroup [N.Normal]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) :
    (semidirectNormalSubgroup θ N).Normal where
  conj_mem n hn g := by
    rw [semidirectNormalSubgroup_mem] at hn ⊢
    refine ⟨?_, by change g.right * n.right * g.right⁻¹ = 1; rw [hn.2, mul_one, mul_inv_cancel]⟩
    have hconj : (g * n * g⁻¹).left = g.left * θ g.right n.left * g.left⁻¹ := by
      simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hn.2, mul_assoc]
    rw [hconj]
    exact Subgroup.Normal.conj_mem _ (hθN g.right ⟨n.left, hn.1⟩) g.left

variable (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)

/-- Restriction of the twisting action `θ : H →* MulAut K` to a `θ`-invariant subgroup `N ≤ K`. -/
@[expose] def semidirectRestrictAction : H →* MulAut N where
  toFun h :=
    { toFun := fun s ↦ ⟨θ h (s : K), hθN h s⟩
      invFun := fun s ↦ ⟨θ h⁻¹ (s : K), hθN h⁻¹ s⟩
      left_inv := fun s ↦ Subtype.ext <| by
        change θ h⁻¹ (θ h (s : K)) = (s : K)
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun s ↦ Subtype.ext <| by
        change θ h (θ h⁻¹ (s : K)) = (s : K)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun s₁ s₂ ↦ Subtype.ext <| by simp }
  map_one' := by ext s; simp
  map_mul' h₁ h₂ := by ext s; simp

@[simp, grind =]
theorem semidirectRestrictAction_apply (h : H) (s : N) :
    ((semidirectRestrictAction θ N hθN h s : N) : K) = θ h (s : K) := rfl

/-- Induced twisting action `H →* MulAut (K ⧸ N)` on the quotient group `K ⧸ N` when `N ≤ K` is
normal and `θ`-invariant. -/
@[expose] def semidirectQuotientAction [N.Normal] : H →* MulAut (K ⧸ N) where
  toFun h :=
    { toFun := QuotientGroup.map N N (θ h).toMonoidHom fun s hs ↦ hθN h ⟨s, hs⟩
      invFun := QuotientGroup.map N N (θ h⁻¹).toMonoidHom fun s hs ↦ hθN h⁻¹ ⟨s, hs⟩
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H k =>
          change (((θ h⁻¹) ((θ h) k) : K) : K ⧸ N) = (k : K ⧸ N)
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H k =>
          change (((θ h) ((θ h⁻¹) k) : K) : K ⧸ N) = (k : K ⧸ N)
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := fun q₁ q₂ ↦ map_mul _ q₁ q₂ }
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H k => simp
  map_mul' h₁ h₂ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H k => simp

@[simp, grind =]
theorem semidirectQuotientAction_apply [N.Normal] (h : H) (k : K) :
    semidirectQuotientAction θ N hθN h (k : K ⧸ N) = ((θ h k : K) : K ⧸ N) := rfl

end InvariantSubgroupAlgebraic

section InvariantSubgroupTopological

variable {K H : Type*} [Group K] [Group H] (θ : H →* MulAut K) (N : Subgroup K)

/-- If `N ≤ K` is closed and `H` is `T₁`, then `semidirectNormalSubgroup θ N` is closed in
`K ⋊[θ] H`. -/
theorem semidirectNormalSubgroup_isClosed [TopologicalSpace K] [TopologicalSpace H] [T1Space H]
    (hN : IsClosed (N : Set K)) :
    IsClosed (semidirectNormalSubgroup θ N : Set (K ⋊[θ] H)) := by
  have heq : (semidirectNormalSubgroup θ N : Set (K ⋊[θ] H)) =
      (SemidirectProduct.left ⁻¹' (N : Set K)) ∩ (SemidirectProduct.right ⁻¹' ({1} : Set H)) := by
    ext x; simp [semidirectNormalSubgroup_mem]
  rw [heq]
  exact (hN.preimage SemidirectProduct.continuous_left).inter
    (isClosed_singleton.preimage SemidirectProduct.continuous_right)

/-- Topological group isomorphism `N ≃ₜ* semidirectNormalSubgroup θ N` sending `s ↦ ⟨s, 1⟩`. -/
@[expose] def semidirectNormalSubgroupEquiv [TopologicalSpace K] [TopologicalSpace H] :
    N ≃ₜ* semidirectNormalSubgroup θ N where
  toFun s := ⟨⟨(s : K), 1⟩, s.property, rfl⟩
  invFun x := ⟨(x : K ⋊[θ] H).left, x.property.1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.2.symm)
  map_mul' _ _ := Subtype.ext (SemidirectProduct.ext (by simp) (by simp))
  continuous_toFun :=
    (SemidirectProduct.continuous_mk continuous_subtypeVal continuous_const).subtype_mk _
  continuous_invFun := (SemidirectProduct.continuous_left.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem semidirectNormalSubgroupEquiv_apply [TopologicalSpace K] [TopologicalSpace H] (s : N) :
    ((semidirectNormalSubgroupEquiv θ N s : semidirectNormalSubgroup θ N) : K ⋊[θ] H) =
      ⟨(s : K), 1⟩ := rfl

/-- The restricted action on `N` is jointly continuous whenever `θ` is jointly continuous. -/
theorem semidirectRestrictAction_continuousAction [TopologicalSpace K] [TopologicalSpace H]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) [SemidirectProduct.ContinuousAction θ] :
    SemidirectProduct.ContinuousAction (semidirectRestrictAction θ N hθN) where
  continuous_apply :=
    (continuous_fst.semidirectAction (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- The induced quotient action on `K ⧸ N` is jointly continuous whenever `θ` is jointly
continuous. -/
theorem semidirectQuotientAction_continuousAction [TopologicalSpace K] [TopologicalSpace H]
    [IsTopologicalGroup K] [N.Normal] (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)
    [SemidirectProduct.ContinuousAction θ] :
    SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) where
  continuous_apply := by
    have hq : IsQuotientMap (Prod.map (id : H → H) (QuotientGroup.mk : K → K ⧸ N)) :=
      ((IsOpenQuotientMap.id (X := H)).prodMap
        (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap
    rw [hq.continuous_iff]
    change Continuous fun p : H × K ↦ ((θ p.1 p.2 : K) : K ⧸ N)
    exact QuotientGroup.continuous_mk.comp (continuous_fst.semidirectAction continuous_snd)

theorem semidirectQuotientEquiv_rel [N.Normal] (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)
    {a b : K ⋊[θ] H}
    (hab : @Setoid.r _ (QuotientGroup.leftRel (semidirectNormalSubgroup θ N)) a b) :
    (⟨(a.left : K ⧸ N), a.right⟩ : (K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H) =
      ⟨(b.left : K ⧸ N), b.right⟩ := by
  obtain ⟨haN, ha1⟩ := (semidirectNormalSubgroup_mem θ N _).mp (QuotientGroup.leftRel_apply.mp hab)
  have hr : a.right = b.right := inv_mul_eq_one.mp ha1
  have hl : (a.left : K ⧸ N) = (b.left : K ⧸ N) := by
    rw [QuotientGroup.eq]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, ← map_mul] at haN
    have hback := hθN a.right ⟨_, haN⟩
    change θ a.right (θ a.right⁻¹ (a.left⁻¹ * b.left)) ∈ N at hback
    rwa [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hback
  exact SemidirectProduct.ext hl hr

/-- Canonical topological group isomorphism `(K ⋊[θ] H) ⧸ inl(N) ≃ₜ* (K ⧸ N) ⋊[θ̃] H` sending
`⟨k, h⟩ N' ↦ ⟨k N, h⟩`. -/
@[expose] def semidirectQuotientEquiv [TopologicalSpace K] [TopologicalSpace H]
    [IsTopologicalGroup K] [N.Normal] [(semidirectNormalSubgroup θ N).Normal]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) :
    ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N) ≃ₜ*
      ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H) where
  toFun := Quotient.lift (fun x : K ⋊[θ] H ↦ (⟨(x.left : K ⧸ N), x.right⟩ :
      (K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)) fun _ _ hab ↦
    semidirectQuotientEquiv_rel θ N hθN hab
  invFun y := Quotient.liftOn' y.left (fun k : K ↦ ((⟨k, y.right⟩ : K ⋊[θ] H) :
      (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)) fun k₁ k₂ hk ↦ by
    rw [QuotientGroup.eq, semidirectNormalSubgroup_mem]
    refine ⟨?_, by simp⟩
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, ← map_mul]
    simpa using hθN y.right⁻¹ ⟨k₁⁻¹ * k₂, QuotientGroup.leftRel_apply.mp hk⟩
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with
    | H x₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H x₂ => rfl
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x => rfl
  right_inv y := by
    rcases y with ⟨q, h⟩
    induction q using QuotientGroup.induction_on with
    | H k => rfl
  continuous_toFun := Continuous.quotient_lift
    (SemidirectProduct.continuous_mk
      (QuotientGroup.continuous_mk.comp SemidirectProduct.continuous_left)
      SemidirectProduct.continuous_right)
    fun _ _ hab ↦ semidirectQuotientEquiv_rel θ N hθN hab
  continuous_invFun := by
    let hprod : (K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H ≃ₜ (K ⧸ N) × H :=
      SemidirectProduct.homeomorphProd
    have hq : IsQuotientMap (fun p : K × H ↦ hprod.symm ((p.1 : K ⧸ N), p.2)) := by
      have hm : IsQuotientMap (Prod.map (QuotientGroup.mk : K → K ⧸ N) (id : H → H)) :=
        ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
          (IsOpenQuotientMap.id (X := H))).isQuotientMap
      exact hprod.symm.isQuotientMap.comp hm
    rw [hq.continuous_iff]
    have hcomp_eq :
        ((fun y : (K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H ↦
            Quotient.liftOn' y.left (fun k : K ↦ ((⟨k, y.right⟩ : K ⋊[θ] H) :
              (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)) fun k₁ k₂ hk ↦ by
                rw [QuotientGroup.eq, semidirectNormalSubgroup_mem]
                refine ⟨?_, by simp⟩
                simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
                  SemidirectProduct.inv_right, ← map_mul]
                simpa using hθN y.right⁻¹ ⟨k₁⁻¹ * k₂, QuotientGroup.leftRel_apply.mp hk⟩) ∘
          fun p : K × H ↦ hprod.symm ((p.1 : K ⧸ N), p.2)) =
        fun p : K × H ↦
          ((⟨p.1, p.2⟩ : K ⋊[θ] H) : (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N) := by
      ext p
      dsimp only [Function.comp_apply]
      have happ :
          ((hprod.symm ((p.1 : K ⧸ N), p.2)).left, (hprod.symm ((p.1 : K ⧸ N), p.2)).right) =
            ((p.1 : K ⧸ N), p.2) :=
        (SemidirectProduct.homeomorphProd_apply _).symm.trans (hprod.apply_symm_apply _)
      have hl : (hprod.symm ((p.1 : K ⧸ N), p.2)).left = (p.1 : K ⧸ N) :=
        congrArg Prod.fst happ
      have hr : (hprod.symm ((p.1 : K ⧸ N), p.2)).right = p.2 :=
        congrArg Prod.snd happ
      rw [hl, hr]
      rfl
    rw [hcomp_eq]
    exact QuotientGroup.continuous_mk.comp
      (SemidirectProduct.continuous_mk continuous_fst continuous_snd)

@[simp, grind =]
theorem semidirectQuotientEquiv_apply [TopologicalSpace K] [TopologicalSpace H]
    [IsTopologicalGroup K] [N.Normal] [(semidirectNormalSubgroup θ N).Normal]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (x : K ⋊[θ] H) :
    semidirectQuotientEquiv θ N hθN (x : (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N) =
      ⟨(x.left : K ⧸ N), x.right⟩ := by
  dsimp only [semidirectQuotientEquiv, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rfl

theorem semidirectQuotientEquiv_symm_apply [TopologicalSpace K] [TopologicalSpace H]
    [IsTopologicalGroup K] [N.Normal] [(semidirectNormalSubgroup θ N).Normal]
    (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N) (k : K) (h : H) :
    (semidirectQuotientEquiv θ N hθN).symm ⟨(k : K ⧸ N), h⟩ =
      ((⟨k, h⟩ : K ⋊[θ] H) : (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N) := by
  dsimp only [semidirectQuotientEquiv, ContinuousMulEquiv.symm, ContinuousMulEquiv.coe_mk,
    MulEquiv.coe_mk, MulEquiv.symm, Equiv.coe_fn_mk, Equiv.symm]
  rfl

end InvariantSubgroupTopological

section QuotientFactorization

variable {K H : Type*} [Group K] [Group H] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  (θ : H →* MulAut K) (N : Subgroup K) (hθN : ∀ (h : H) (s : N), θ h (s : K) ∈ N)

omit [IsTopologicalGroup H] in
/-- **Bourbaki's invariant-subgroup modulus factorization** (*Integration*, Chap. VII, §2,
Prop. 11): for a `θ`-invariant closed normal subgroup `N ≤ K`,
`δ_{H, K}(h) = δ_{H, N}(h) * δ_{H, K/N}(h)`. -/
theorem semidirectActionModulus_restrict_mul_quotient
    [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [N.Normal] [MeasurableSpace (K ⧸ N)] [BorelSpace (K ⧸ N)]
    [SemidirectProduct.ContinuousAction θ] (hN : IsClosed (N : Set K)) (h : H) :
    have : SemidirectProduct.ContinuousAction (semidirectRestrictAction θ N hθN) :=
      semidirectRestrictAction_continuousAction θ N hθN
    have : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
      semidirectQuotientAction_continuousAction θ N hθN
    have : LocallyCompactSpace N := hN.locallyCompactSpace
    semidirectActionModulus θ h =
      semidirectActionModulus (semidirectRestrictAction θ N hθN) h *
        semidirectActionModulus (semidirectQuotientAction θ N hθN) h := by
  have hactN : SemidirectProduct.ContinuousAction (semidirectRestrictAction θ N hθN) :=
    semidirectRestrictAction_continuousAction θ N hθN
  have hactQ : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
    semidirectQuotientAction_continuousAction θ N hθN
  have hlcN : LocallyCompactSpace N := hN.locallyCompactSpace
  let μK : Measure K := Measure.haar
  let μN : Measure N := Measure.haar
  let ν : Measure (K ⧸ N) := normalQuotientHaar hN μK μN
  have hν_haar : ν.IsHaarMeasure := normalQuotientHaar_isHaarMeasure hN μK μN
  have hν_reg : ν.Regular := normalQuotientHaar_regular hN μK μN
  obtain ⟨g, hg_supp, hg_nn, hg_one⟩ := exists_continuous_nonneg_pos (1 : K)
  have hpos_int : 0 < ∫ k : K, g k ∂μK :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nn hg_one
  let gθ : K → ℝ := fun k ↦ g (θ h k)
  have hgθ_cont : Continuous gθ :=
    g.continuous.comp (SemidirectProduct.ContinuousAction.continuous_mulAut h)
  have hgθ_supp : HasCompactSupport gθ :=
    hg_supp.comp_homeomorph (actionMulEquiv θ h).toHomeomorph
  have h1 : ∫ k : K, gθ k ∂μK = (semidirectActionModulus θ h : ℝ) * ∫ k : K, g k ∂μK := by
    simpa [gθ, smul_eq_mul] using integral_comp_semidirectAction θ μK h (⇑g)
  have h2 : ∫ k : K, gθ k ∂μK =
      (semidirectActionModulus (semidirectRestrictAction θ N hθN) h *
        semidirectActionModulus (semidirectQuotientAction θ N hθN) h : ℝ≥0) *
      ∫ k : K, g k ∂μK := by
    rw [← integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μK μN hgθ_cont hgθ_supp]
    have hinner : ∀ x : K ⧸ N,
        normalQuotientIntegral μN gθ x =
          (semidirectActionModulus (semidirectRestrictAction θ N hθN) h : ℝ) *
            normalQuotientIntegral μN (⇑g) (semidirectQuotientAction θ N hθN h x) := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H k =>
        rw [normalQuotientIntegral_mk, semidirectQuotientAction_apply, normalQuotientIntegral_mk]
        have hcomp : (fun s : N ↦ gθ (k * (s : K))) =
            fun s : N ↦ g ((θ h k) * ((semidirectRestrictAction θ N hθN h s : N) : K)) :=
          funext fun s ↦ by simp [gθ]
        rw [hcomp]
        simpa [smul_eq_mul] using
          integral_comp_semidirectAction (semidirectRestrictAction θ N hθN) μN h
            (fun s : N ↦ g ((θ h k) * (s : K)))
    simp_rw [hinner, integral_const_mul]
    have houter := integral_comp_semidirectAction (semidirectQuotientAction θ N hθN) ν h
      (normalQuotientIntegral μN (⇑g))
    rw [houter, smul_eq_mul,
      integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μK μN g.continuous hg_supp,
      NNReal.coe_mul]
    ring
  have heq : (semidirectActionModulus θ h : ℝ) =
      (semidirectActionModulus (semidirectRestrictAction θ N hθN) h *
        semidirectActionModulus (semidirectQuotientAction θ N hθN) h : ℝ≥0) :=
    mul_right_cancel₀ hpos_int.ne' (h1.symm.trans h2)
  exact NNReal.coe_injective heq

/-- **Quotient Haar identification for semidirect products**: under the canonical topological group
isomorphism `(K ⋊[θ] H) ⧸ inl(N) ≃ₜ* (K ⧸ N) ⋊[θ̃] H`, the pushforward of `normalQuotientHaar`
coincides with `semidirectHaar` on `(K ⧸ N) ⋊[θ̃] H`. -/
theorem normalQuotientHaar_semidirectQuotientEquiv
    [LocallyCompactSpace K] [LocallyCompactSpace H] [T2Space K] [T2Space H]
    [MeasurableSpace K] [MeasurableSpace H] [BorelSpace K] [BorelSpace H]
    [N.Normal] [MeasurableSpace (K ⧸ N)] [BorelSpace (K ⧸ N)]
    [MeasurableSpace (K ⋊[θ] H)] [BorelSpace (K ⋊[θ] H)]
    [MeasurableSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]
    [BorelSpace ((K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)]
    [MeasurableSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    [BorelSpace ((K ⧸ N) ⋊[semidirectQuotientAction θ N hθN] H)]
    [SemidirectProduct.ContinuousAction θ]
    (hN : IsClosed (N : Set K)) (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] :
    have : SemidirectProduct.ContinuousAction (semidirectQuotientAction θ N hθN) :=
      semidirectQuotientAction_continuousAction θ N hθN
    have : (semidirectNormalSubgroup θ N).Normal :=
      normal_semidirectNormalSubgroup θ N hθN
    let hN' : IsClosed (semidirectNormalSubgroup θ N : Set (K ⋊[θ] H)) :=
      semidirectNormalSubgroup_isClosed θ N hN
    let μN' : Measure (semidirectNormalSubgroup θ N) :=
      Measure.map (semidirectNormalSubgroupEquiv θ N) μN
    have : μN'.IsHaarMeasure :=
      ContinuousMulEquiv.isHaarMeasure_map μN (semidirectNormalSubgroupEquiv θ N)
    have : (semidirectHaar θ μK μH).IsHaarMeasure := semidirectHaar_isHaarMeasure θ μK μH
    have : (semidirectHaar θ μK μH).Regular := semidirectHaar_regular θ μK μH
    have : (normalQuotientHaar hN μK μN).IsHaarMeasure :=
      normalQuotientHaar_isHaarMeasure hN μK μN
    have : (normalQuotientHaar hN μK μN).Regular :=
      normalQuotientHaar_regular hN μK μN
    Measure.map (semidirectQuotientEquiv θ N hθN)
      (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN') =
        semidirectHaar (semidirectQuotientAction θ N hθN) (normalQuotientHaar hN μK μN) μH := by
  intro hactQ _ hN' μN' hμN' hG_haar hG_reg hνK_haar hνK_reg
  have hactN : SemidirectProduct.ContinuousAction (semidirectRestrictAction θ N hθN) :=
    semidirectRestrictAction_continuousAction θ N hθN
  have hlcN : LocallyCompactSpace N := hN.locallyCompactSpace
  have hνQ_reg : (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN').Regular :=
    normalQuotientHaar_regular hN' (semidirectHaar θ μK μH) μN'
  have : (Measure.map (semidirectQuotientEquiv θ N hθN)
      (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN')).Regular :=
    Measure.Regular.map (semidirectQuotientEquiv θ N hθN).toHomeomorph
  refine semidirectHaar_unique (semidirectQuotientAction θ N hθN)
    (normalQuotientHaar hN μK μN) μH _ fun Φ hΦc hΦs ↦ ?_
  let e := semidirectQuotientEquiv θ N hθN
  have hΦe_cont : Continuous (Φ ∘ e) := hΦc.comp e.continuous
  have hΦe_supp : HasCompactSupport (Φ ∘ e) := hΦs.comp_homeomorph e.toHomeomorph
  obtain ⟨f, hf_eq⟩ :=
    exists_lift_normalQuotientIntegral_eq_vector hN' μN' ⟨⟨Φ ∘ e, hΦe_cont⟩, hΦe_supp⟩
  have hmap_int : ∫ y, Φ y ∂(Measure.map e (normalQuotientHaar hN' (semidirectHaar θ μK μH) μN')) =
      ∫ q, Φ (e q) ∂(normalQuotientHaar hN' (semidirectHaar θ μK μH) μN') :=
    integral_map_equiv e.toHomeomorph.toMeasurableEquiv Φ
  rw [hmap_int]
  have hquot_eq : (fun q ↦ Φ (e q)) = normalQuotientIntegral μN' (⇑f) :=
    funext fun q ↦ (congrFun hf_eq q).symm
  have hfc_f : Continuous (⇑f) := f.continuous
  have hfs_f : HasCompactSupport (⇑f) := f.hasCompactSupport
  rw [hquot_eq,
    integral_normalQuotientIntegral_eq_of_hasCompactSupport hN' (semidirectHaar θ μK μH) μN'
      hfc_f hfs_f,
    integral_semidirectHaar_of_hasCompactSupport θ μK μH hfc_f hfs_f]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  have hslice_lift : ∀ k : K,
      Φ ⟨(k : K ⧸ N), h⟩ =
        (semidirectActionModulus (semidirectRestrictAction θ N hθN) h : ℝ) *
          normalQuotientIntegral μN (fun k' : K ↦ f ⟨k', h⟩) (k : K ⧸ N) := by
    intro k
    have hΦ_mk : Φ ⟨(k : K ⧸ N), h⟩ = Φ (e ((⟨k, h⟩ : K ⋊[θ] H) :
        (K ⋊[θ] H) ⧸ semidirectNormalSubgroup θ N)) := by
      simp [e]
    rw [hΦ_mk, congrFun hquot_eq, normalQuotientIntegral_mk]
    dsimp only [μN']
    have hmap_s := integral_map (μ := μN)
      (φ := ⇑(semidirectNormalSubgroupEquiv θ N))
      (f := fun s : semidirectNormalSubgroup θ N ↦ f (⟨k, h⟩ * (s : K ⋊[θ] H)))
      (semidirectNormalSubgroupEquiv θ N).continuous.measurable.aemeasurable
      (f.continuous.comp (continuous_const.mul continuous_subtypeVal)).aestronglyMeasurable
    rw [hmap_s]
    have hpt : ∀ s : N,
        f ((⟨k, h⟩ : K ⋊[θ] H) *
          ((semidirectNormalSubgroupEquiv θ N s : semidirectNormalSubgroup θ N) : K ⋊[θ] H)) =
        f ⟨k * ((semidirectRestrictAction θ N hθN h s : N) : K), h⟩ := fun s ↦ by
      congr 1
      ext <;> simp
    simp_rw [hpt]
    rw [normalQuotientIntegral_mk]
    simpa [smul_eq_mul] using
      integral_comp_semidirectAction (semidirectRestrictAction θ N hθN) μN h
        (fun s : N ↦ f ⟨k * (s : K), h⟩)
  have hfc_h : Continuous (fun k : K ↦ f ⟨k, h⟩) :=
    f.continuous.comp (SemidirectProduct.continuous_mk continuous_id continuous_const)
  have hfs_h : HasCompactSupport (fun k : K ↦ f ⟨k, h⟩) := by
    have hcomp : IsCompact (SemidirectProduct.left '' tsupport f) :=
      f.hasCompactSupport.image SemidirectProduct.continuous_left
    refine hcomp.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun k hk ↦ ⟨⟨k, h⟩, subset_tsupport f hk, rfl⟩) hcomp.isClosed)
  have hq_int : ∫ x : K ⧸ N, Φ ⟨x, h⟩ ∂(normalQuotientHaar hN μK μN) =
      (semidirectActionModulus (semidirectRestrictAction θ N hθN) h : ℝ) *
        ∫ k : K, f ⟨k, h⟩ ∂μK := by
    have hq_fn : (fun x : K ⧸ N ↦ Φ ⟨x, h⟩) = fun x : K ⧸ N ↦
        (semidirectActionModulus (semidirectRestrictAction θ N hθN) h : ℝ) *
          normalQuotientIntegral μN (fun k' : K ↦ f ⟨k', h⟩) x := by
      ext x
      induction x using QuotientGroup.induction_on with
      | H k => exact hslice_lift k
    rw [hq_fn, integral_const_mul,
      integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μK μN hfc_h hfs_h]
  rw [hq_int, semidirectActionModulus_restrict_mul_quotient θ N hθN hN h, NNReal.coe_mul]
  ring

end QuotientFactorization

/-! ### Concrete Non-Unimodular Example (`ax + b` group) -/

section Witness

/-- Dilation action of `Multiplicative ℝ` on `Multiplicative ℝ` sending `(a, x) ↦ exp(a) · x`. -/
@[expose] noncomputable def affineRealAction :
    Multiplicative ℝ →* MulAut (Multiplicative ℝ) where
  toFun a :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (Real.exp (Multiplicative.toAdd a) * Multiplicative.toAdd x)
      invFun := fun x ↦
        Multiplicative.ofAdd (Real.exp (-Multiplicative.toAdd a) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun x ↦ by
        simp [← mul_assoc, ← Real.exp_add]
      map_mul' := fun x y ↦ by
        simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' a b := by
    ext x
    simp [Real.exp_add, mul_assoc]

theorem affineRealAction_def (a : Multiplicative ℝ) (x : Multiplicative ℝ) :
    affineRealAction a x =
      Multiplicative.ofAdd (Real.exp (Multiplicative.toAdd a) * Multiplicative.toAdd x) := rfl

@[simp, grind =]
theorem affineRealAction_apply (a : ℝ) (x : ℝ) :
    affineRealAction (Multiplicative.ofAdd a) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (Real.exp a * x) := rfl

theorem continuousAction_affineRealAction :
    SemidirectProduct.ContinuousAction affineRealAction where
  continuous_apply :=
    (Real.continuous_exp.comp continuous_fst).mul continuous_snd

/-- For the dilation action `θ_a(x) = exp(a) · x` on `Multiplicative ℝ` (the `ax + b` group),
the Haar action modulus is `δ(a) = Real.toNNReal (Real.exp (-a))`, which is nontrivial at
`a = 1`. -/
theorem witness_semidirectHaar_affine_real :
    have : SemidirectProduct.ContinuousAction affineRealAction := continuousAction_affineRealAction
    let μ₁ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
    have : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
    (∀ a : ℝ, semidirectActionModulus affineRealAction (Multiplicative.ofAdd a) =
        Real.toNNReal (Real.exp (-a))) ∧
      semidirectActionModulus affineRealAction (Multiplicative.ofAdd 1) ≠ 1 := by
  have _ : SemidirectProduct.ContinuousAction affineRealAction := continuousAction_affineRealAction
  let μ₁ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  have hμ₁ : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hμ₁_reg : μ₁.Regular := by
    have : SecondCountableTopology (Multiplicative ℝ) := inferInstance
    infer_instance
  let toMult : ℝ ≃ᵐ Multiplicative ℝ :=
    MeasurableEquiv.mk ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun _ h ↦ h) (fun _ h ↦ h)
  have hμ₁_map : μ₁ = Measure.map toMult volume := by
    ext s hs; rw [Measure.map_apply toMult.measurable hs]; rfl
  have hmod : ∀ a : ℝ,
      semidirectActionModulus affineRealAction (Multiplicative.ofAdd a) =
        Real.toNNReal (Real.exp (-a)) := by
    intro a
    let g : Multiplicative ℝ → ℝ := fun x ↦ max (1 - |Multiplicative.toAdd x|) 0
    have hg_cont : Continuous g :=
      (continuous_const.sub (continuous_abs.comp continuous_toAdd)).max continuous_const
    have hg_supp : HasCompactSupport g := by
      refine HasCompactSupport.intro' (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        (isClosed_Icc (α := ℝ)) fun x hx ↦ ?_
      have habs : 1 ≤ |Multiplicative.toAdd x| := by
        by_contra hlt; push Not at hlt
        exact hx (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
      simp [g, sub_nonpos.mpr habs]
    have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ le_max_right _ _
    have hg_one : g 1 ≠ 0 := by simp [g]
    have hpos_int : 0 < ∫ x, g x ∂μ₁ :=
      hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp hg_nn hg_one
    have hcomp := integral_comp_semidirectAction affineRealAction μ₁ (Multiplicative.ofAdd a) g
    rw [smul_eq_mul] at hcomp
    have hreal_lhs : ∫ x, g (affineRealAction (Multiplicative.ofAdd a) x) ∂μ₁ =
        ∫ t : ℝ, g (Multiplicative.ofAdd (Real.exp a * t)) ∂volume := by
      rw [hμ₁_map, integral_map_equiv toMult]
      rfl
    have hreal_rhs : ∫ x, g x ∂μ₁ = ∫ t : ℝ, g (Multiplicative.ofAdd t) ∂volume := by
      rw [hμ₁_map, integral_map_equiv toMult]
      rfl
    rw [hreal_lhs, hreal_rhs] at hcomp
    have hscale := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ g (Multiplicative.ofAdd t)) (Real.exp a)
    rw [hscale, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul] at hcomp
    have hpos_real : 0 < ∫ t : ℝ, g (Multiplicative.ofAdd t) ∂volume := by
      rwa [← hreal_rhs]
    have hcoe : (semidirectActionModulus affineRealAction (Multiplicative.ofAdd a) : ℝ) =
        Real.exp (-a) :=
      mul_right_cancel₀ hpos_real.ne' hcomp.symm
    apply NNReal.coe_injective
    rw [hcoe, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  refine ⟨hmod, ?_⟩
  rw [hmod]
  intro h1
  have h1' := congrArg NNReal.toReal h1
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_one, Real.exp_eq_one_iff] at h1'
  norm_num at h1'

end Witness

end

end MeasureTheory
