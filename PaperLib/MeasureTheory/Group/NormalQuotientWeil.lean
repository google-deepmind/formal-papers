/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-!
# Non-Commutative Normal-Subgroup Weil Quotient Formula on `C_c(G)`

Given a locally compact Hausdorff topological group `G` (not assumed commutative or σ-finite),
a closed normal subgroup `N ≤ G`, a regular left Haar measure `μG` on `G`, and a left Haar
measure `μN` on `N`, this module constructs the canonical regular left Haar measure
`MeasureTheory.normalQuotientHaar` on `G ⧸ N` satisfying Weil's quotient integral formula
`∫ x : G ⧸ N, (∫ s : N, f (Quotient.out x * s) ∂μN) ∂ν = ∫ g : G, f g ∂μG`
for all `f ∈ C_c(G, E)` valued in any real Banach space `E`.

## Main declarations

- `MeasureTheory.descendCoset`, `MeasureTheory.descendCosetCc`: descent of right `N`-invariant
  functions and compactly supported functions modulo `N` to `G ⧸ N`.
- `MeasureTheory.normalQuotientIntegral`, `MeasureTheory.normalQuotientIntegralCc`: the
  orbit-averaged integral `x ↦ ∫ s : N, f (Quotient.out x * (s : G)) ∂μN` on `G ⧸ N` and its
  bundled restriction `C_c(G, E) → C_c(G ⧸ N, E)`.
- `MeasureTheory.exists_lift_normalQuotientIntegral_eq_vector`,
  `MeasureTheory.exists_lift_normalQuotientIntegral_eq`,
  `MeasureTheory.exists_lift_normalQuotientIntegral_eq_complex`: surjectivity of
  `normalQuotientIntegral μN` from `C_c(G)` onto `C_c(G ⧸ N)`, preserving nonnegativity.
- `MeasureTheory.isProperMap_quotientGroup_mk`,
  `MeasureTheory.hasCompactSupport_of_isCompact_image_quotient`,
  `MeasureTheory.hasCompactSupport_comp_quotientGroup_mk`: properness of `G → G ⧸ H` for a
  compact subgroup `H ≤ G` and compact support of functions with compact support modulo `H`.
- `MeasureTheory.normalQuotientHaar`, `MeasureTheory.normalQuotientHaar_regular`,
  `MeasureTheory.normalQuotientHaar_isHaarMeasure`, `MeasureTheory.normalQuotientHaar_unique`,
  `MeasureTheory.normalQuotientHaar_smul_left`, `MeasureTheory.normalQuotientHaar_smul_right`:
  existence, regularity, uniqueness, and scaling laws of the canonical Weil quotient Haar measure
  on `G ⧸ N` via Riesz–Markov–Kakutani pullback and Haar scalar comparison.
- `MeasureTheory.integral_normalQuotientIntegral_eq_of_hasCompactSupport`,
  `MeasureTheory.integral_normalQuotientIntegral_eq_of_hasCompactSupport_vector`,
  `MeasureTheory.integral_normalQuotientIntegral_eq_of_hasCompactSupport_complex`: Weil's quotient
  integral formula on `C_c(G, ℝ)`, `C_c(G, E)`, and `C_c(G, ℂ)` without σ-finiteness assumptions.

## References

* Arash Ghaani Farashahi, *Banach Convolution Modules of Group Algebras on Covariant Functions
  of Characters of Normal Subgroups*, arXiv:2103.04929 (2021) (source licensed under CC BY 4.0).
-/

open Set Filter Function TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

public section

/-! ### Coset descent for right-invariant functions -/

section CosetDescent

private lemma t2Space_quotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

/-- Descent of a right `N`-invariant function `f : G → E` to the left coset space `G ⧸ N`. -/
@[expose] def descendCoset {G E : Type*} [Group G] {N : Subgroup G} (f : G → E)
    (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g) : G ⧸ N → E :=
  Quotient.lift f fun a b hab ↦ by
    have hmul : a * ((⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩ : N) : G) = b :=
      mul_inv_cancel_left a b
    rw [← hmul, hinv]

theorem descendCoset_def {G E : Type*} [Group G] {N : Subgroup G} (f : G → E)
    (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g) :
    descendCoset f hinv = Quotient.lift f (fun a b hab ↦ by
      have hmul : a * ((⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩ : N) : G) = b :=
        mul_inv_cancel_left a b
      rw [← hmul, hinv]) := rfl

@[simp, grind =]
theorem descendCoset_mk {G E : Type*} [Group G] {N : Subgroup G} (f : G → E)
    (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g) (g : G) :
    descendCoset f hinv (g : G ⧸ N) = f g := rfl

/-- Descent preserves continuity for right `N`-invariant functions on a topological group. -/
@[continuity, fun_prop]
theorem continuous_descendCoset {G E : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    {N : Subgroup G} {f : G → E} (hf : Continuous f)
    (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g) : Continuous (descendCoset f hinv) :=
  hf.quotient_lift _

/-- Descent preserves compact support whenever `N` is closed and the image of `tsupport f` in
`G ⧸ N` is compact. -/
theorem hasCompactSupport_descendCoset {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) [Zero E]
    {f : G → E} (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f)) :
    HasCompactSupport (descendCoset f hinv) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  refine HasCompactSupport.intro' hK hK.isClosed fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => rw [descendCoset_mk]; exact image_eq_zero_of_notMem_tsupport fun hg ↦ hx ⟨g, hg, rfl⟩

/-- Bundled descent of a right `N`-invariant continuous function with compact support modulo `N`
to `C_c(G ⧸ N, E)`. -/
@[expose] def descendCosetCc {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [Zero E] {N : Subgroup G} (hN : IsClosed (N : Set G))
    (f : C(G, E)) (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f)) : C_c(G ⧸ N, E) where
  toFun := descendCoset f hinv
  continuous_toFun := continuous_descendCoset f.continuous hinv
  hasCompactSupport' := hasCompactSupport_descendCoset hN hinv hK

theorem descendCosetCc_def {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [Zero E] {N : Subgroup G} (hN : IsClosed (N : Set G))
    (f : C(G, E)) (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f)) :
    (descendCosetCc hN f hinv hK : G ⧸ N → E) = descendCoset f hinv := rfl

@[simp, grind =]
theorem descendCosetCc_apply {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [Zero E] {N : Subgroup G} (hN : IsClosed (N : Set G))
    (f : C(G, E)) (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f)) (x : G ⧸ N) :
    descendCosetCc hN f hinv hK x = descendCoset f hinv x := rfl

@[simp, grind =]
theorem descendCosetCc_mk {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [Zero E] {N : Subgroup G} (hN : IsClosed (N : Set G))
    (f : C(G, E)) (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f)) (g : G) :
    descendCosetCc hN f hinv hK (g : G ⧸ N) = f g := rfl

end CosetDescent

/-! ### Orbit-averaged integral `normalQuotientIntegral` -/

section Basic

variable {G E : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Subgroup G}

/-- The orbit-averaged integral on `G ⧸ N` obtained by integrating `f` along the left coset
`x * N` with respect to a measure `μN` on `N`. -/
@[expose] noncomputable def normalQuotientIntegral (μN : Measure N) (f : G → E) (x : G ⧸ N) : E :=
  ∫ s : N, f (Quotient.out x * (s : G)) ∂μN

theorem normalQuotientIntegral_def (μN : Measure N) (f : G → E) (x : G ⧸ N) :
    normalQuotientIntegral μN f x = ∫ s : N, f (Quotient.out x * (s : G)) ∂μN := rfl

@[simp, grind =]
theorem normalQuotientIntegral_zero (μN : Measure N) (x : G ⧸ N) :
    normalQuotientIntegral μN (0 : G → E) x = 0 := by simp [normalQuotientIntegral_def]

@[simp, grind =]
theorem normalQuotientIntegral_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (μN : Measure N) (c : 𝕜) (f : G → E)
    (x : G ⧸ N) : normalQuotientIntegral μN (c • f) x = c • normalQuotientIntegral μN f x := by
  simpa [normalQuotientIntegral_def] using
    integral_smul (μ := μN) c (fun s : N ↦ f (Quotient.out x * (s : G)))

@[simp]
theorem normalQuotientIntegral_const_mul {L : Type*} [RCLike L] (μN : Measure N) (c : L)
    (f : G → L) (x : G ⧸ N) :
    normalQuotientIntegral μN (fun g ↦ c * f g) x = c * normalQuotientIntegral μN f x := by
  simpa [normalQuotientIntegral_def] using
    integral_const_mul (μ := μN) c (fun s : N ↦ f (Quotient.out x * (s : G)))

theorem normalQuotientIntegral_nonneg (μN : Measure N) {f : G → ℝ} (hf : ∀ g, 0 ≤ f g)
    (x : G ⧸ N) : 0 ≤ normalQuotientIntegral μN f x :=
  integral_nonneg fun s ↦ hf (Quotient.out x * (s : G))

theorem normalQuotientIntegral_add (μN : Measure N) {f₁ f₂ : G → E} {x : G ⧸ N}
    (hf₁ : Integrable (fun s : N ↦ f₁ (Quotient.out x * (s : G))) μN)
    (hf₂ : Integrable (fun s : N ↦ f₂ (Quotient.out x * (s : G))) μN) :
    normalQuotientIntegral μN (f₁ + f₂) x =
      normalQuotientIntegral μN f₁ x + normalQuotientIntegral μN f₂ x := by
  simpa [normalQuotientIntegral_def] using integral_add hf₁ hf₂

theorem normalQuotientIntegral_sub (μN : Measure N) {f₁ f₂ : G → E} {x : G ⧸ N}
    (hf₁ : Integrable (fun s : N ↦ f₁ (Quotient.out x * (s : G))) μN)
    (hf₂ : Integrable (fun s : N ↦ f₂ (Quotient.out x * (s : G))) μN) :
    normalQuotientIntegral μN (f₁ - f₂) x =
      normalQuotientIntegral μN f₁ x - normalQuotientIntegral μN f₂ x := by
  simpa [normalQuotientIntegral_def] using integral_sub hf₁ hf₂

theorem normalQuotientIntegral_neg (μN : Measure N) (f : G → E) (x : G ⧸ N) :
    normalQuotientIntegral μN (-f) x = -normalQuotientIntegral μN f x := by
  simpa [normalQuotientIntegral_def] using
    integral_neg (μ := μN) (fun s : N ↦ f (Quotient.out x * (s : G)))

theorem normalQuotientIntegral_re (μN : Measure N) {f : G → ℂ} {x : G ⧸ N}
    (hf : Integrable (fun s : N ↦ f (Quotient.out x * (s : G))) μN) :
    (normalQuotientIntegral μN f x).re = normalQuotientIntegral μN (fun g ↦ (f g).re) x := by
  simpa [normalQuotientIntegral_def] using (integral_re hf).symm

theorem normalQuotientIntegral_im (μN : Measure N) {f : G → ℂ} {x : G ⧸ N}
    (hf : Integrable (fun s : N ↦ f (Quotient.out x * (s : G))) μN) :
    (normalQuotientIntegral μN f x).im = normalQuotientIntegral μN (fun g ↦ (f g).im) x := by
  simpa [normalQuotientIntegral_def] using (integral_im hf).symm

/-- For a right `N`-invariant Banach-valued function and finite measure `μN`,
`normalQuotientIntegral` scales the descended function by `μN.real Set.univ`. -/
theorem normalQuotientIntegral_eq_const_smul_of_rightInvariant [CompleteSpace E] (μN : Measure N)
    (f : G → E) (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g)
    (x : G ⧸ N) : normalQuotientIntegral μN f x = μN.real Set.univ • descendCoset f hinv x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normalQuotientIntegral_def, descendCoset_mk]
    have hrel : g⁻¹ * Quotient.out (g : G ⧸ N) ∈ N := by
      rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' (g : G ⧸ N)).symm
    let s₀ : N := ⟨g⁻¹ * Quotient.out (g : G ⧸ N), hrel⟩
    have hconst : (fun s : N ↦ f (Quotient.out (g : G ⧸ N) * (s : G))) = fun _ : N ↦ f g := by
      ext s
      rw [show Quotient.out (g : G ⧸ N) * (s : G) = g * ((s₀ * s : N) : G) by
        simp [s₀, mul_assoc], hinv]
    rw [hconst, integral_const]

/-- For a right `N`-invariant scalar function and finite measure `μN`, `normalQuotientIntegral`
multiplies the descended function by `μN.real Set.univ`. -/
theorem normalQuotientIntegral_eq_const_mul_of_rightInvariant {L : Type*} [RCLike L]
    (μN : Measure N) (f : G → L)
    (hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g) (x : G ⧸ N) :
    normalQuotientIntegral μN f x = (μN.real Set.univ : L) * descendCoset f hinv x := by
  rw [normalQuotientIntegral_eq_const_smul_of_rightInvariant, Algebra.smul_def]

section Invariant

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

@[simp, grind =]
theorem normalQuotientIntegral_mk (μN : Measure N) [μN.IsMulLeftInvariant] (f : G → E) (g : G) :
    normalQuotientIntegral μN f (g : G ⧸ N) = ∫ s : N, f (g * (s : G)) ∂μN := by
  rw [normalQuotientIntegral_def]
  have hrel : g⁻¹ * Quotient.out (g : G ⧸ N) ∈ N := by
    rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' (g : G ⧸ N)).symm
  let s₀ : N := ⟨g⁻¹ * Quotient.out (g : G ⧸ N), hrel⟩
  simp_rw [show ∀ s : N, Quotient.out (g : G ⧸ N) * (s : G) = g * ((s₀ * s : N) : G) from
    fun s ↦ by simp [s₀, mul_assoc]]
  have h_mul : MeasurableEmbedding fun s : N ↦ s₀ * s :=
    (Homeomorph.mulLeft s₀).toMeasurableEquiv.measurableEmbedding
  have himg := h_mul.integral_map (μ := μN) (g := fun s' : N ↦ f (g * (s' : G)))
  rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self s₀] at himg
  exact himg.symm

/-- Left translation on `G` intertwines `normalQuotientIntegral` with left multiplication by
`(a : G ⧸ N)` when `N` is normal. -/
theorem normalQuotientIntegral_translate [N.Normal] (μN : Measure N) [μN.IsMulLeftInvariant]
    (f : G → E) (a : G) (x : G ⧸ N) :
    normalQuotientIntegral μN (fun y ↦ f (a * y)) x =
      normalQuotientIntegral μN f ((a : G ⧸ N) * x) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_mul, normalQuotientIntegral_mk, normalQuotientIntegral_mk]
    simp_rw [mul_assoc]

end Invariant

end Basic

/-! ### Continuity, compact support, and surjectivity on `C_c(G)` -/

section CompactSupport

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}

/-- The restriction of a left translate of a compactly supported function on `G` to a closed
subgroup `N` has compact support in `N`. -/
theorem hasCompactSupport_cosetRestrict [Zero E] (hN : IsClosed (N : Set G)) {f : G → E}
    (hf : HasCompactSupport f) (g : G) : HasCompactSupport (fun s : N ↦ f (g * (s : G))) := by
  have hcomp : IsCompact (((↑) : N → G) ⁻¹' (g⁻¹ • tsupport f)) :=
    hN.isClosedEmbedding_subtypeVal.isCompact_preimage (hf.smul g⁻¹)
  refine HasCompactSupport.intro' hcomp
    (((isClosed_tsupport f).smul g⁻¹).preimage continuous_subtypeVal) fun s hs ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hs ⟨g * (s : G), hmem, by simp⟩

variable [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]

/-- Left translates of compactly supported continuous functions on `G` are integrable along a
closed subgroup `N` with respect to any locally finite measure `μN` on `N`. -/
theorem integrable_cosetRestrict (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] {f : G → E} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (g : G) : Integrable (fun s : N ↦ f (g * (s : G))) μN :=
  (hfc.comp (continuous_const.mul continuous_subtypeVal)).integrable_of_hasCompactSupport
    (hasCompactSupport_cosetRestrict hN hfs g)

variable [NormedSpace ℝ E]

/-- The orbit-averaged function `normalQuotientIntegral μN f` has compact support whenever `f` has
compact support and `N` is closed. -/
theorem hasCompactSupport_normalQuotientIntegral (hN : IsClosed (N : Set G))
    (μN : Measure N) [μN.IsMulLeftInvariant] {f : G → E} (hfs : HasCompactSupport f) :
    HasCompactSupport (normalQuotientIntegral μN f) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  have hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport f) :=
    hfs.image QuotientGroup.continuous_mk
  refine HasCompactSupport.intro' hK hK.isClosed fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normalQuotientIntegral_mk]
    have hzero : ∀ s : N, f (g * (s : G)) = 0 := fun s ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨g * (s : G), hmem, by rw [QuotientGroup.eq]; simp⟩
    simp [hzero]

variable [LocallyCompactSpace G]

/-- The orbit-averaged function `normalQuotientIntegral μN f` is continuous whenever `f : G → E`
is continuous with compact support and `N` is closed. -/
theorem continuous_normalQuotientIntegral_of_hasCompactSupport (hN : IsClosed (N : Set G))
    (μN : Measure N) [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] {f : G → E}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (normalQuotientIntegral μN f) := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  have hcomp_eq : normalQuotientIntegral μN f ∘ (QuotientGroup.mk : G → G ⧸ N) =
      fun g : G ↦ ∫ s : N, f (g * (s : G)) ∂μN := funext (normalQuotientIntegral_mk μN f)
  rw [hcomp_eq, continuous_iff_continuousAt]; intro g₀
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds g₀
  let K : Set N := ((↑) : N → G) ⁻¹' (V⁻¹ * tsupport f)
  have hKc : IsCompact K := hN.isClosedEmbedding_subtypeVal.isCompact_preimage (hVc.inv.mul hfs)
  have hcontOn : ContinuousOn (Function.uncurry fun (g : G) (s : N) ↦ f (g * (s : G)))
      (V ×ˢ Set.univ) :=
    (hfc.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))).continuousOn
  exact (continuousOn_integral_of_compact_support hKc hcontOn fun g s hg hs ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hs ⟨g⁻¹, Set.inv_mem_inv.mpr hg, g * (s : G), hmem, by simp⟩).continuousAt hVnhds

/-- Orbit averaging as a bundled map from `C_c(G, E)` to `C_c(G ⧸ N, E)`. -/
@[expose] noncomputable def normalQuotientIntegralCc (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] (f : C_c(G, E)) :
    C_c(G ⧸ N, E) where
  toFun := normalQuotientIntegral μN f
  continuous_toFun :=
    continuous_normalQuotientIntegral_of_hasCompactSupport hN μN f.continuous f.hasCompactSupport
  hasCompactSupport' := hasCompactSupport_normalQuotientIntegral hN μN f.hasCompactSupport

theorem normalQuotientIntegralCc_def (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] (f : C_c(G, E)) :
    (normalQuotientIntegralCc hN μN f : G ⧸ N → E) = normalQuotientIntegral μN f := rfl

@[simp, grind =]
theorem normalQuotientIntegralCc_apply (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] (f : C_c(G, E)) (x : G ⧸ N) :
    normalQuotientIntegralCc hN μN f x = normalQuotientIntegral μN f x := rfl

@[grind =]
theorem normalQuotientIntegralCc_mk (hN : IsClosed (N : Set G)) (μN : Measure N)
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulLeftInvariant] (f : C_c(G, E)) (g : G) :
    normalQuotientIntegralCc hN μN f (g : G ⧸ N) = ∫ s : N, f (g * (s : G)) ∂μN :=
  normalQuotientIntegral_mk μN f g

end CompactSupport

section Surjectivity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

private noncomputable def liftQuotientFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) (ψ : C_c(G, ℝ)) (φ : C_c(G ⧸ N, E)) (g : G) : E :=
  (ψ g / normalQuotientIntegral μN ψ (g : G ⧸ N)) • φ (g : G ⧸ N)

private lemma exists_lift_normalQuotientIntegral_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (φ : C_c(G ⧸ N, E)) :
    ∃ ψ : C_c(G, ℝ), (∀ g, 0 ≤ ψ g) ∧ Continuous (liftQuotientFun μN ψ φ) ∧
      HasCompactSupport (liftQuotientFun μN ψ φ) ∧
      normalQuotientIntegral μN (liftQuotientFun μN ψ φ) = φ := by
  choose sec hsec using
    (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk : G → G ⧸ N))
  choose V hVc hVnhds using fun x : G ⧸ N ↦ exists_compact_mem_nhds (sec x)
  obtain ⟨t, ht⟩ := φ.hasCompactSupport.elim_finite_subcover
    (fun x ↦ (QuotientGroup.mk : G → G ⧸ N) '' interior (V x))
    (fun x ↦ QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, sec x, mem_interior_iff_mem_nhds.mpr (hVnhds x), hsec x⟩
  let L : Set G := ⋃ x ∈ t, V x
  have hLc : IsCompact L := t.isCompact_biUnion fun x _ ↦ hVc x
  have hKL : tsupport φ ⊆ (QuotientGroup.mk : G → G ⧸ N) '' L := fun y hy ↦ by
    obtain ⟨x, hx, g, hg, rfl⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact ⟨g, Set.mem_biUnion hx (interior_subset hg), rfl⟩
  obtain ⟨ψ₀, hψ_one, -, hψ_supp, hψ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hLc isClosed_empty (disjoint_empty L)
  let ψ : C_c(G, ℝ) := ⟨ψ₀, hψ_supp⟩
  have hq_cont : Continuous (normalQuotientIntegral μN ψ) :=
    continuous_normalQuotientIntegral_of_hasCompactSupport hN μN ψ.continuous hψ_supp
  have hq_pos : ∀ x ∈ tsupport φ, 0 < normalQuotientIntegral μN ψ x := by
    intro x hx; obtain ⟨g, hgL, rfl⟩ := hKL hx; rw [normalQuotientIntegral_mk]
    have hne : ψ₀ (g * ((1 : N) : G)) ≠ 0 := by
      rw [OneMemClass.coe_one, mul_one, hψ_one hgL]; exact one_ne_zero
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μN)
      (ψ₀.continuous.comp (continuous_const.mul continuous_subtypeVal))
      (hasCompactSupport_cosetRestrict hN hψ_supp g) (fun s ↦ (hψ_Icc _).1) hne
  have hf_cont : Continuous (liftQuotientFun μN ψ φ) := by
    let U₁ : Set G := {g | 0 < normalQuotientIntegral μN ψ (g : G ⧸ N)}
    let U₂ : Set G := {g | (g : G ⧸ N) ∉ tsupport φ}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (hq_cont.comp QuotientGroup.continuous_mk)
    have hU₂ : IsOpen U₂ := (isClosed_tsupport φ).isOpen_compl.preimage QuotientGroup.continuous_mk
    rw [continuous_iff_continuousAt]; intro g
    by_cases hg : (g : G ⧸ N) ∈ tsupport φ
    · exact ((ψ.continuous.continuousOn.div (hq_cont.comp QuotientGroup.continuous_mk).continuousOn
        (fun y hy ↦ (show 0 < normalQuotientIntegral μN ψ (y : G ⧸ N) from hy).ne')).smul
        (φ.continuous.comp QuotientGroup.continuous_mk).continuousOn).continuousAt
        (hU₁.mem_nhds (hq_pos _ hg))
    · exact ((continuousOn_const (c := (0 : E))).congr fun y hy ↦ by
        have h0 : φ (y : G ⧸ N) = 0 :=
          image_eq_zero_of_notMem_tsupport (show (y : G ⧸ N) ∉ tsupport φ from hy)
        simp [liftQuotientFun, h0]).continuousAt (hU₂.mem_nhds hg)
  have hf_supp : HasCompactSupport (liftQuotientFun μN ψ φ) :=
    HasCompactSupport.intro' hψ_supp (isClosed_tsupport ψ) fun g hg ↦ by
      have h0 : ψ g = 0 := image_eq_zero_of_notMem_tsupport hg
      simp [liftQuotientFun, h0]
  refine ⟨ψ, fun g ↦ (hψ_Icc g).1, hf_cont, hf_supp, ?_⟩
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normalQuotientIntegral_mk]
    have hfactor : ∀ s : N, liftQuotientFun μN ψ φ (g * (s : G)) =
        (ψ (g * (s : G)) / normalQuotientIntegral μN ψ (g : G ⧸ N)) • φ (g : G ⧸ N) := fun s ↦ by
      have hmk : ((g * (s : G) : G) : G ⧸ N) = (g : G ⧸ N) := by rw [QuotientGroup.eq]; simp
      simp [liftQuotientFun, hmk]
    simp_rw [hfactor, integral_smul_const, div_eq_mul_inv, integral_mul_const,
      ← normalQuotientIntegral_mk μN (⇑ψ) g]
    by_cases hqg : normalQuotientIntegral μN ψ (g : G ⧸ N) = 0
    · have hnotmem : (g : G ⧸ N) ∉ tsupport φ := fun hm ↦ (hq_pos _ hm).ne' hqg
      simp [hqg, image_eq_zero_of_notMem_tsupport hnotmem]
    · rw [mul_inv_cancel₀ hqg, one_smul]

/-- Every compactly supported continuous `E`-valued function on `G ⧸ N` is the orbit average of
some compactly supported continuous `E`-valued function on `G`. -/
theorem exists_lift_normalQuotientIntegral_eq_vector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (φ : C_c(G ⧸ N, E)) :
    ∃ f : C_c(G, E), normalQuotientIntegral μN f = φ := by
  obtain ⟨ψ, -, hf_cont, hf_supp, heq⟩ := exists_lift_normalQuotientIntegral_aux hN μN φ
  exact ⟨⟨⟨liftQuotientFun μN ψ φ, hf_cont⟩, hf_supp⟩, heq⟩

/-- Every compactly supported continuous real function on `G ⧸ N` is the orbit average of some
compactly supported continuous real function on `G`, which can be chosen nonnegative whenever the
target function is nonnegative. -/
theorem exists_lift_normalQuotientIntegral_eq (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (φ : C_c(G ⧸ N, ℝ)) :
    ∃ f : C_c(G, ℝ),
      normalQuotientIntegral μN f = φ ∧ ((∀ x, 0 ≤ φ x) → ∀ g, 0 ≤ f g) := by
  obtain ⟨ψ, hψ_nonneg, hf_cont, hf_supp, heq⟩ :=
    exists_lift_normalQuotientIntegral_aux hN μN φ
  refine ⟨⟨⟨liftQuotientFun μN ψ φ, hf_cont⟩, hf_supp⟩, heq, fun hφ_nonneg g ↦ ?_⟩
  exact mul_nonneg (div_nonneg (hψ_nonneg g) (normalQuotientIntegral_nonneg μN hψ_nonneg _))
    (hφ_nonneg _)

/-- Every compactly supported continuous complex function on `G ⧸ N` is the orbit average of some
compactly supported continuous complex function on `G`. -/
theorem exists_lift_normalQuotientIntegral_eq_complex (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (φ : C_c(G ⧸ N, ℂ)) :
    ∃ f : C_c(G, ℂ), normalQuotientIntegral μN f = φ :=
  exists_lift_normalQuotientIntegral_eq_vector hN μN φ

end Surjectivity

/-! ### Properness for compact subgroups (`C_c(G | H) ⊆ C_c(G)`) -/

section CompactSubgroupProperness

/-- For a compact subgroup `H ≤ G`, the quotient projection `G → G ⧸ H` is a proper map. -/
theorem isProperMap_quotientGroup_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsProperMap (QuotientGroup.mk : G → G ⧸ H) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hH, fun y ↦ ?_⟩
  induction y using QuotientGroup.induction_on with
  | H g =>
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {(g : G ⧸ H)} = g • (H : Set G) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq,
        Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    rw [hpre]; exact hH.smul g

/-- If `H ≤ G` is compact and `f : G → E` has compact support modulo `H`, then `f` has compact
support on `G`. -/
theorem hasCompactSupport_of_isCompact_image_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsCompact (H : Set G))
    {E : Type*} [Zero E] {f : G → E}
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ H) '' tsupport f)) : HasCompactSupport f :=
  ((isProperMap_quotientGroup_mk hH).isCompact_preimage hK).of_isClosed_subset
    (isClosed_tsupport f) (Set.subset_preimage_image _ _)

/-- Pulling back a compactly supported continuous function on `G ⧸ H` along `QuotientGroup.mk`
yields a compactly supported function on `G` whenever `H` is compact. -/
theorem hasCompactSupport_comp_quotientGroup_mk {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] [Zero E] {H : Subgroup G}
    (hH : IsCompact (H : Set G)) (φ : C_c(G ⧸ H, E)) :
    HasCompactSupport (φ ∘ (QuotientGroup.mk : G → G ⧸ H)) :=
  ((isProperMap_quotientGroup_mk hH).isCompact_preimage φ.hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun _ hg ↦ subset_tsupport _ hg)
      ((isClosed_tsupport φ).preimage QuotientGroup.continuous_mk))

end CompactSubgroupProperness

/-! ### Non-commutative normal quotient Haar measure and Weil's formula on `C_c` -/

section NormalQuotientHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G} [N.Normal]

/-- The positive linear functional on `C_c(G, ℝ)` obtained by integrating
`normalQuotientIntegral μN f` against the canonical Haar measure on `G ⧸ N`. -/
@[expose] noncomputable def normalQuotientPullbackFunctional (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μN : Measure N) [μN.IsHaarMeasure] :
    C_c(G, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(Measure.haar : Measure (G ⧸ N))
      map_add' := fun f₁ f₂ ↦ by
        have hq₁ := (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN f₁.continuous
          f₁.hasCompactSupport).integrable_of_hasCompactSupport
          (μ := (Measure.haar : Measure (G ⧸ N)))
          (hasCompactSupport_normalQuotientIntegral hN μN f₁.hasCompactSupport)
        have hq₂ := (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN f₂.continuous
          f₂.hasCompactSupport).integrable_of_hasCompactSupport
          (μ := (Measure.haar : Measure (G ⧸ N)))
          (hasCompactSupport_normalQuotientIntegral hN μN f₂.hasCompactSupport)
        have hpt : normalQuotientIntegral μN (⇑(f₁ + f₂)) =
            normalQuotientIntegral μN (⇑f₁) + normalQuotientIntegral μN (⇑f₂) := funext fun x ↦
          normalQuotientIntegral_add μN
            (integrable_cosetRestrict hN μN f₁.continuous f₁.hasCompactSupport (Quotient.out x))
            (integrable_cosetRestrict hN μN f₂.continuous f₂.hasCompactSupport (Quotient.out x))
        rw [hpt]; exact integral_add hq₁ hq₂
      map_smul' := fun c f ↦ by
        rw [show normalQuotientIntegral μN (⇑(c • f)) = c • normalQuotientIntegral μN (⇑f) from
          funext (normalQuotientIntegral_smul μN c (⇑f))]
        simpa [RingHom.id_apply] using
          integral_smul (μ := (Measure.haar : Measure (G ⧸ N))) c
            (normalQuotientIntegral μN (⇑f)) }
    fun f hf ↦ integral_nonneg (normalQuotientIntegral_nonneg μN fun g ↦ hf g)

theorem normalQuotientPullbackFunctional_apply (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μN : Measure N) [μN.IsHaarMeasure]
    (f : C_c(G, ℝ)) : normalQuotientPullbackFunctional hN μN f =
      ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(Measure.haar : Measure (G ⧸ N)) := rfl

variable [T2Space G]

/-- The Riesz measure of `normalQuotientPullbackFunctional` on `G` is left `G`-invariant. -/
theorem isMulLeftInvariant_rieszMeasure_normalQuotientPullbackFunctional
    (hN : IsClosed (N : Set G)) [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    (μN : Measure N) [μN.IsHaarMeasure] :
    (RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)).IsMulLeftInvariant := by
  let μI := RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)
  refine ⟨fun a ↦ ?_⟩
  have : (Measure.map (a * ·) μI).Regular := Measure.Regular.map (μ := μI) (Homeomorph.mulLeft a)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fa : C_c(G, ℝ) := ⟨⟨fun g : G ↦ f (a * g), f.continuous.comp (continuous_const.mul
    continuous_id)⟩, f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a)⟩
  calc
    ∫ g : G, f g ∂(Measure.map (a * ·) μI) = ∫ g : G, f (a * g) ∂μI :=
      integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    _ = normalQuotientPullbackFunctional hN μN fa :=
      RealRMK.integral_rieszMeasure (normalQuotientPullbackFunctional hN μN) fa
    _ = ∫ x : G ⧸ N, normalQuotientIntegral μN f ((a : G ⧸ N) * x)
          ∂(Measure.haar : Measure (G ⧸ N)) := by
        rw [normalQuotientPullbackFunctional_apply]
        congr 1 with x; exact normalQuotientIntegral_translate μN (⇑f) a x
    _ = ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(Measure.haar : Measure (G ⧸ N)) :=
      integral_mul_left_eq_self (normalQuotientIntegral μN (⇑f)) (a : G ⧸ N)
    _ = ∫ g : G, f g ∂μI :=
      (RealRMK.integral_rieszMeasure (normalQuotientPullbackFunctional hN μN) f).symm

/-- The positive proportionality scalar comparing the Riesz pullback of `Measure.haar` on `G ⧸ N`
with `μG`. -/
noncomputable def normalQuotientScaleFactor (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] : ℝ≥0 :=
  have : (RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)).IsMulLeftInvariant :=
    isMulLeftInvariant_rieszMeasure_normalQuotientPullbackFunctional hN μN
  Measure.haarScalarFactor (RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)) μG

private theorem normalQuotientScaleFactor_spec (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {f : G → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(Measure.haar : Measure (G ⧸ N)) =
      (normalQuotientScaleFactor hN μG μN : ℝ) * ∫ g : G, f g ∂μG := by
  have : (RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)).IsMulLeftInvariant :=
    isMulLeftInvariant_rieszMeasure_normalQuotientPullbackFunctional hN μN
  have h1 := RealRMK.integral_rieszMeasure (normalQuotientPullbackFunctional hN μN) ⟨⟨f, hfc⟩, hfs⟩
  have h2 := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport
    (RealRMK.rieszMeasure (normalQuotientPullbackFunctional hN μN)) μG hfc hfs
  rw [integral_smul_nnreal_measure (μ := μG), NNReal.smul_def, smul_eq_mul] at h2
  dsimp only [normalQuotientScaleFactor]; exact h1.symm.trans h2

private theorem normalQuotientScaleFactor_ne_zero (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] : normalQuotientScaleFactor hN μG μN ≠ 0 := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  obtain ⟨g, hg_supp, hg_nonneg, hg_one⟩ := exists_continuous_nonneg_pos (1 : G)
  have hq_one : normalQuotientIntegral μN g ((1 : G) : G ⧸ N) ≠ 0 := by
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μN)
      (g.continuous.comp (continuous_const.mul continuous_subtypeVal))
      (hasCompactSupport_cosetRestrict hN hg_supp 1) (fun s ↦ hg_nonneg _)
      (show g (1 * ((1 : N) : G)) ≠ 0 by simpa using hg_one)
    rw [normalQuotientIntegral_mk]; exact hpos.ne'
  have hq_int_pos :
      0 < ∫ x : G ⧸ N, normalQuotientIntegral μN g x ∂(Measure.haar : Measure (G ⧸ N)) :=
    (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN g.continuous
      hg_supp).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hasCompactSupport_normalQuotientIntegral hN μN hg_supp)
      (normalQuotientIntegral_nonneg μN hg_nonneg) hq_one
  have hspec := normalQuotientScaleFactor_spec hN μG μN g.continuous hg_supp
  intro hc0; rw [hc0, NNReal.coe_zero, zero_mul] at hspec; exact hq_int_pos.ne' hspec

/-- The canonical regular left Haar measure on the quotient group `G ⧸ N` associated to left Haar
measures `μG` on `G` and `μN` on a closed normal subgroup `N ≤ G`. -/
@[expose] noncomputable def normalQuotientHaar (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] : Measure (G ⧸ N) :=
  (normalQuotientScaleFactor hN μG μN)⁻¹ • (Measure.haar : Measure (G ⧸ N))

theorem normalQuotientHaar_def (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] :
    normalQuotientHaar hN μG μN =
      (normalQuotientScaleFactor hN μG μN)⁻¹ • (Measure.haar : Measure (G ⧸ N)) := rfl

/-- `normalQuotientHaar` is a regular Borel measure on `G ⧸ N`. -/
theorem normalQuotientHaar_regular (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] :
    (normalQuotientHaar hN μG μN).Regular :=
  Measure.Regular.smul ENNReal.coe_ne_top

/-- `normalQuotientHaar` is a left Haar measure on `G ⧸ N`. -/
theorem normalQuotientHaar_isHaarMeasure (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] :
    (normalQuotientHaar hN μG μN).IsHaarMeasure :=
  Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero (normalQuotientScaleFactor_ne_zero hN μG μN))

/-- **Non-commutative normal-subgroup Weil quotient formula on `C_c(G, ℝ)`**: for every compactly
supported continuous function `f : G → ℝ`, integrating `normalQuotientIntegral μN f` against
`normalQuotientHaar` yields `∫ g, f g ∂μG`. -/
theorem integral_normalQuotientIntegral_eq_of_hasCompactSupport (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {f : G → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(normalQuotientHaar hN μG μN) =
      ∫ g : G, f g ∂μG := by
  have hc_ne : (normalQuotientScaleFactor hN μG μN : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (normalQuotientScaleFactor_ne_zero hN μG μN)
  rw [normalQuotientHaar_def, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    normalQuotientScaleFactor_spec hN μG μN hfc hfs, NNReal.coe_inv, ← mul_assoc,
    inv_mul_cancel₀ hc_ne, one_mul]

/-- **Non-commutative normal-subgroup Weil quotient formula on `C_c(G, E)`** for any real Banach
space `E`. -/
theorem integral_normalQuotientIntegral_eq_of_hasCompactSupport_vector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {f : G → E} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(normalQuotientHaar hN μG μN) =
      ∫ g : G, f g ∂μG := by
  have : (normalQuotientHaar hN μG μN).IsHaarMeasure := normalQuotientHaar_isHaarMeasure hN μG μN
  have hq_int : Integrable (normalQuotientIntegral μN f) (normalQuotientHaar hN μG μN) :=
    (continuous_normalQuotientIntegral_of_hasCompactSupport hN μN hfc
      hfs).integrable_of_hasCompactSupport (hasCompactSupport_normalQuotientIntegral hN μN hfs)
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro L
  rw [← L.integral_comp_comm hq_int,
    ← L.integral_comp_comm (hfc.integrable_of_hasCompactSupport hfs)]
  have hcomm : ∀ x : G ⧸ N,
      L (normalQuotientIntegral μN f x) = normalQuotientIntegral μN (fun g : G ↦ L (f g)) x :=
    fun x ↦ (L.integral_comp_comm (integrable_cosetRestrict hN μN hfc hfs
      (Quotient.out x))).symm
  simp_rw [hcomm]
  exact integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN (L.continuous.comp hfc)
    (hfs.comp_left L.map_zero)

/-- **Non-commutative normal-subgroup Weil quotient formula on `C_c(G, ℂ)`**. -/
theorem integral_normalQuotientIntegral_eq_of_hasCompactSupport_complex (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂(normalQuotientHaar hN μG μN) =
      ∫ g : G, f g ∂μG :=
  integral_normalQuotientIntegral_eq_of_hasCompactSupport_vector hN μG μN hfc hfs

/-- Uniqueness of `normalQuotientHaar` among regular left Haar measures on `G ⧸ N` satisfying
Weil's quotient integral formula on `C_c(G, ℝ)`. -/
theorem normalQuotientHaar_unique (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ν : Measure (G ⧸ N))
    [ν.Regular]
    (hν : ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
      ∫ x : G ⧸ N, normalQuotientIntegral μN f x ∂ν = ∫ g : G, f g ∂μG) :
    ν = normalQuotientHaar hN μG μN := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  have : (normalQuotientHaar hN μG μN).Regular := normalQuotientHaar_regular hN μG μN
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  obtain ⟨f, hf_eq, -⟩ := exists_lift_normalQuotientIntegral_eq hN μN φ
  rw [← hf_eq, hν (⇑f) f.continuous f.hasCompactSupport,
    integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN (f := ⇑f)
      f.continuous f.hasCompactSupport]

/-- Scaling `μG` by a positive scalar `c : ℝ≥0` scales `normalQuotientHaar` by `c`. -/
theorem normalQuotientHaar_smul_left (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {c : ℝ≥0} (hc : c ≠ 0) :
    have : (c • μG).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μG hc
    normalQuotientHaar hN (c • μG) μN = c • normalQuotientHaar hN μG μN := by
  have : (c • μG).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μG hc
  have : (normalQuotientHaar hN μG μN).Regular := normalQuotientHaar_regular hN μG μN
  refine (normalQuotientHaar_unique hN (c • μG) μN (c • normalQuotientHaar hN μG μN) ?_).symm
  intro f hfc hfs
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfc hfs]

/-- Scaling `μN` by a positive scalar `c : ℝ≥0` scales `normalQuotientHaar` by `c⁻¹`. -/
theorem normalQuotientHaar_smul_right (hN : IsClosed (N : Set G))
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] {c : ℝ≥0} (hc : c ≠ 0) :
    have : (c • μN).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μN hc
    normalQuotientHaar hN μG (c • μN) = c⁻¹ • normalQuotientHaar hN μG μN := by
  have : (c • μN).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μN hc
  have : (normalQuotientHaar hN μG μN).Regular := normalQuotientHaar_regular hN μG μN
  refine (normalQuotientHaar_unique hN μG (c • μN) (c⁻¹ • normalQuotientHaar hN μG μN) ?_).symm
  intro f hfc hfs
  have hq : ∀ x : G ⧸ N,
      normalQuotientIntegral (c • μN) f x = (c : ℝ) * normalQuotientIntegral μN f x := fun x ↦ by
    rw [normalQuotientIntegral_def, normalQuotientIntegral_def, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul]
  simp_rw [hq]
  rw [integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def, smul_eq_mul,
    ← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_mul]
  exact integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfc hfs

end NormalQuotientHaar

end

end MeasureTheory
