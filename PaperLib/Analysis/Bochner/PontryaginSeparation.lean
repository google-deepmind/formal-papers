module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.ContinuousMap.Bounded.Star
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.LocallyCompactGroup
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Gelfand–Raikov Character Separation, Signed Convolution, and Fourier–Stieltjes Uniqueness

Dualizing Bochner's representation theorem on a locally compact Hausdorff abelian (LCA) group `G`
yields operational harmonic analysis on `G` itself without assuming Pontryagin biduality:

1. **Polish structure of second-countable locally compact groups**
   (`TopologicalSpace.polishSpace_of_locallyCompactGroup`,
   `TopologicalSpace.polishSpace_of_locallyCompactAddGroup`).
2. **Gelfand–Raikov character separation and trigonometric polynomials**
   (`PontryaginDual.exists_ne_one_of_ne_zero`, `PontryaginDual.exists_ne_one_of_ne_one`,
   `PontryaginDual.charBoundedContinuous`, `PontryaginDual.charPoly`,
   `PontryaginDual.separatesPoints_charPoly`).
3. **LCA characteristic functions of measures** (`MeasureTheory.Measure.pontryaginCharFun`):
   pushforward, product, and convolution multiplicativity, compact-open continuity, probability
   character rigidity and support containment, and Fourier–Stieltjes uniqueness.
4. **Jordan-decomposition convolution and Fourier–Stieltjes uniqueness of signed measures**
   (`MeasureTheory.SignedMeasure.conv`, `MeasureTheory.SignedMeasure.pontryaginCharFun`).
5. **Explicit separation witnesses on `ℝ` and `ℤ` and indiscrete `ZMod 2` Hausdorff sharpness**.

## Main declarations

* `TopologicalSpace.polishSpace_of_locallyCompactGroup`,
  `TopologicalSpace.polishSpace_of_locallyCompactAddGroup`,
  `TopologicalSpace.standardBorelSpace_of_locallyCompactGroup`,
  `TopologicalSpace.standardBorelSpace_of_locallyCompactAddGroup`.
* `PontryaginDual.exists_ne_one_of_ne_zero`,
  `PontryaginDual.exists_ne_one_of_ne_one`, `PontryaginDual.charBoundedContinuous`,
  `PontryaginDual.charMonoidHom`, `PontryaginDual.charPoly`,
  `PontryaginDual.separatesPoints_charPoly`.
* `MeasureTheory.Measure.pontryaginCharFun`, `MeasureTheory.Measure.pontryaginCharFun_map`,
  `MeasureTheory.Measure.pontryaginCharFun_prod`, `MeasureTheory.Measure.pontryaginCharFun_conv`,
  `MeasureTheory.Measure.continuous_pontryaginCharFun_of_isTightMeasureSet`,
  `MeasureTheory.Measure.continuous_pontryaginCharFun_of_innerRegular`,
  `MeasureTheory.Measure.continuous_pontryaginCharFun`,
  `MeasureTheory.Measure.eq_one_ae_of_pontryaginCharFun_eq_one`,
  `MeasureTheory.Measure.support_subset_of_pontryaginCharFun_eq_one`,
  `MeasureTheory.Measure.ext_of_forall_pontryaginCharFun_eq`,
  `MeasureTheory.Measure.ext_of_forall_pontryaginCharFun_eq_of_innerRegular`.
* `MeasureTheory.SignedMeasure.conv`, `MeasureTheory.Measure.toSignedMeasure_conv`,
  `MeasureTheory.SignedMeasure.conv_comm`, `MeasureTheory.SignedMeasure.conv_assoc`,
  `MeasureTheory.SignedMeasure.add_conv`, `MeasureTheory.SignedMeasure.conv_add`,
  `MeasureTheory.SignedMeasure.smul_conv`, `MeasureTheory.SignedMeasure.conv_smul`,
  `MeasureTheory.SignedMeasure.conv_dirac_zero`, `MeasureTheory.SignedMeasure.dirac_zero_conv`,
  `MeasureTheory.SignedMeasure.pontryaginCharFun`,
  `MeasureTheory.Measure.pontryaginCharFun_toSignedMeasure`,
  `MeasureTheory.SignedMeasure.pontryaginCharFun_conv`,
  `MeasureTheory.SignedMeasure.ext_of_forall_pontryaginCharFun_eq`.
* `PontryaginDual.realChar`, `PontryaginDual.realChar_separation_witness`,
  `PontryaginDual.exists_signedMeasure_real_pontryaginCharFun_witness`,
  `PontryaginDual.int_separation_witness`, `PontryaginDual.eq_one_of_topologicalSpace_eq_top`,
  `PontryaginDual.indiscrete_addCommGroup_counterexample`,
  `PontryaginDual.indiscrete_zmod_two_counterexample`.

## References

* Gennadiy Feldman, *Characterization of probability distributions on some locally compact
  Abelian groups containing an element of order 2*, arXiv:2405.20087 (2024) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open BoundedContinuousFunction ComplexConjugate Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal MeasureTheory NNReal Pointwise Uniformity

/-! ### Part 1: Polish Structure of Second-Countable Locally Compact Hausdorff Groups -/

namespace TopologicalSpace

/-- Every second-countable locally compact Hausdorff topological group is a Polish space. -/
@[to_additive /-- Every second-countable locally compact Hausdorff topological additive group is a
Polish space. -/]
theorem polishSpace_of_locallyCompactGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : PolishSpace G := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : IsRightUniformGroup G := ⟨rfl⟩
  have : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have : (𝓤 G).IsCountablyGenerated := by rw [uniformity_eq_comap_mul_inv_nhds_one]; infer_instance
  infer_instance

/-- Every second-countable locally compact Hausdorff group with its Borel σ-algebra is standard
Borel. -/
@[to_additive /-- Every second-countable locally compact Hausdorff additive group with its Borel
σ-algebra is standard Borel. -/]
theorem standardBorelSpace_of_locallyCompactGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] : StandardBorelSpace G :=
  have : PolishSpace G := polishSpace_of_locallyCompactGroup
  inferInstance

end TopologicalSpace

/-! ### Part 2: Gelfand–Raikov Character Separation and Trigonometric Polynomials -/

namespace PontryaginDual

section Separation

private lemma continuous_haarAutocorrelation {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [IsLocallyFiniteMeasure m]
    (u : C(G, ℝ)) (hu_comp : HasCompactSupport u) (hu_Icc : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun x : G ↦ ∫ y, (u (y + x) : ℂ) * (u y : ℂ) ∂m) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε ↦ ?_
  set K := tsupport (u : G → ℝ)
  have hK : IsCompact K := hu_comp
  let C : ℝ := m.real K + 1
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  have hjoint : Continuous (fun p : G × G ↦ |u (p.2 + p.1) - u (p.2 + x₀)|) :=
    continuous_abs.comp ((u.continuous.comp (continuous_snd.add continuous_fst)).sub
      (u.continuous.comp (continuous_snd.add continuous_const)))
  have hunif : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, |u (y + x) - u (y + x₀)| ≤ δ := by
    refine hK.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    exact (hjoint.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)).mono
      fun _ hx ↦ hx.le
  have hint_shift : ∀ x : G, Integrable (fun y : G ↦ (u (y + x) : ℂ) * (u y : ℂ)) m := fun x ↦
    ((Complex.continuous_ofReal.comp (u.continuous.comp (continuous_add_const x))).mul
      (Complex.continuous_ofReal.comp u.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ subset_tsupport _
        (Function.mem_support.mpr fun huy ↦ (Function.mem_support.mp hy) (by simp [huy])))
  filter_upwards [hunif] with x hx
  change dist (∫ y, (u (y + x) : ℂ) * (u y : ℂ) ∂m) (∫ y, (u (y + x₀) : ℂ) * (u y : ℂ) ∂m) < ε
  rw [dist_eq_norm, ← integral_sub (hint_shift x) (hint_shift x₀)]
  have hsplit := (integral_add_compl (f := fun y : G ↦
      (u (y + x) : ℂ) * (u y : ℂ) - (u (y + x₀) : ℂ) * (u y : ℂ))
    hK.isClosed.measurableSet ((hint_shift x).sub (hint_shift x₀))).symm
  have hcompl : ∫ y in Kᶜ, ((u (y + x) : ℂ) * (u y : ℂ) - (u (y + x₀) : ℂ) * (u y : ℂ)) ∂m = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy]
  rw [hsplit, hcompl, add_zero]
  have hbound : ‖∫ y in K, ((u (y + x) : ℂ) * (u y : ℂ) - (u (y + x₀) : ℂ) * (u y : ℂ)) ∂m‖ ≤
      δ * m.real K := by
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy ↦ ?_
    rw [show (u (y + x) : ℂ) * (u y : ℂ) - (u (y + x₀) : ℂ) * (u y : ℂ) =
      ((u (y + x) - u (y + x₀) : ℝ) : ℂ) * (u y : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (hu_Icc y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu_Icc y).2).trans (hx y hy)
  refine hbound.trans_lt ?_
  calc δ * m.real K ≤ δ * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hδ.le
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε

private lemma isPositiveDefiniteSub_haarAutocorrelation {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [IsLocallyFiniteMeasure m] [m.IsAddRightInvariant]
    (u : C(G, ℝ)) (hu_comp : HasCompactSupport u) :
    TauCeti.IsPositiveDefiniteSub (fun x : G ↦ ∫ y, (u (y + x) : ℂ) * (u y : ℂ) ∂m) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint_pair : ∀ i j : Fin n,
      Integrable (fun y : G ↦ c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ))) m := by
    intro i j
    have hcont : Continuous
        (fun y : G ↦ c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (u.continuous.comp (continuous_add_const (v i)))).mul
          (Complex.continuous_ofReal.comp (u.continuous.comp (continuous_add_const (v j)))))
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (hu_comp.isCompact.image (continuous_add_const (-v i))) fun y hy ↦ ?_)
    exact ⟨y + v i, subset_tsupport _
      (Function.mem_support.mpr fun h0 ↦ (Function.mem_support.mp hy) (by simp [h0])),
      add_neg_cancel_right y (v i)⟩
  have hshift : ∀ i j : Fin n,
      c i * conj (c j) * (∫ y, (u (y + (v i - v j)) : ℂ) * (u y : ℂ) ∂m) =
        ∫ y, c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ)) ∂m := fun i j ↦ by
    rw [← integral_const_mul, ← integral_add_right_eq_self (μ := m)
      (fun y : G ↦ c i * conj (c j) * ((u (y + (v i - v j)) : ℂ) * (u y : ℂ))) (v j)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [show y + v j + (v i - v j) = y + v i by rw [add_assoc, add_sub_cancel]])
  simp_rw [hshift]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      ∫ y, c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ)) ∂m) =
      ∫ y, ((‖∑ i : Fin n, c i * (u (y + v i) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂m := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, ∫ y, c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ)) ∂m) =
          ∫ y, ∑ j : Fin n, c i * conj (c j) * ((u (y + v i) : ℂ) * (u (y + v j) : ℂ)) ∂m :=
      fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    set z : ℂ := ∑ i : Fin n, c i * (u (y + v i) : ℂ)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [z, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.map_mul, Complex.conj_ofReal]
    ring
  rw [hsum, integral_complex_ofReal, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg (fun _ : G ↦ sq_nonneg _), rfl⟩

/-- **Gelfand–Raikov character separation** (additive form): on a locally compact Hausdorff abelian
group `G`, for every `g ≠ 0` there exists `χ : PontryaginDual (Multiplicative G)` with
`χ (Multiplicative.ofAdd g) ≠ 1`. -/
theorem exists_ne_one_of_ne_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {g : G} (hg : g ≠ 0) :
    ∃ χ : PontryaginDual (Multiplicative G), χ (Multiplicative.ofAdd g) ≠ 1 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (PontryaginDual (Multiplicative G)) :=
    borel (PontryaginDual (Multiplicative G))
  have : BorelSpace (PontryaginDual (Multiplicative G)) := ⟨rfl⟩
  have hopen_sub : IsOpen ((fun p : G × G ↦ p.1 - p.2) ⁻¹' ({g}ᶜ : Set G)) :=
    isClosed_singleton.isOpen_compl.preimage continuous_sub
  obtain ⟨U₁, U₂, hU₁, hU₂, h0₁, h0₂, hprod⟩ := isOpen_prod_iff.mp hopen_sub 0 0 (by simp [hg.symm])
  obtain ⟨u, hu1, hu_comp, hu_supp, hu_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton (hU₁.inter hU₂)
      (Set.singleton_subset_iff.mpr ⟨h0₁, h0₂⟩)
  have hu0 : u 0 = 1 := hu1 rfl
  have hu_cs : HasCompactSupport (u : G → ℝ) := hu_comp
  let m : Measure G := Measure.addHaar
  let φ : G → ℂ := fun x ↦ ∫ y, (u (y + x) : ℂ) * (u y : ℂ) ∂m
  have hcont : Continuous φ := continuous_haarAutocorrelation m u hu_cs hu_Icc
  have hpd : TauCeti.IsPositiveDefiniteSub φ :=
    isPositiveDefiniteSub_haarAutocorrelation m u hu_cs
  have hφg : φ g = 0 := by
    have hzero : ∀ y : G, (u (y + g) : ℂ) * (u y : ℂ) = 0 := fun y ↦ by
      by_cases hy : u y = 0
      · simp [hy]
      · by_cases hyg : u (y + g) = 0
        · simp [hyg]
        · exfalso
          have hyV := hu_supp (subset_tsupport _ (Function.mem_support.mpr hy))
          have hygV := hu_supp (subset_tsupport _ (Function.mem_support.mpr hyg))
          have hsub : ((y + g, y) : G × G) ∈ (fun p : G × G ↦ p.1 - p.2) ⁻¹' ({g}ᶜ : Set G) :=
            hprod ⟨hygV.1, hyV.2⟩
          simp at hsub
    simp [φ, hzero]
  have hφ0_pos : 0 < (φ 0).re := by
    have hφ0_eq : φ 0 = ((∫ y, u y ^ 2 ∂m : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [add_zero]; push_cast; ring)
    rw [hφ0_eq, Complex.ofReal_re]
    let W : Set G := {y : G | (1 / 2 : ℝ) < u y}
    have hW_open : IsOpen W := isOpen_lt continuous_const u.continuous
    have h0W : (0 : G) ∈ W := by simp [W, hu0]; norm_num
    have hW_sub : W ⊆ tsupport (u : G → ℝ) := fun y hy ↦
      subset_tsupport _ (Function.mem_support.mpr (by change (1 / 2 : ℝ) < u y at hy; linarith))
    have hW_lt_top : m W < ⊤ := (measure_mono hW_sub).trans_lt hu_comp.measure_lt_top
    have hW_pos : 0 < m.real W :=
      ENNReal.toReal_pos (hW_open.measure_pos m ⟨0, h0W⟩).ne' hW_lt_top.ne
    have hint_sq : Integrable (fun y : G ↦ u y ^ 2) m :=
      (u.continuous.pow 2).integrable_of_hasCompactSupport
        (hu_cs.comp_left (sq_eq_zero_iff.mpr rfl))
    have hle1 : (1 / 4 : ℝ) * m.real W ≤ ∫ y in W, u y ^ 2 ∂m := by
      rw [show (1 / 4 : ℝ) * m.real W = ∫ _ in W, (1 / 4 : ℝ) ∂m by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const hW_lt_top.ne) hint_sq.integrableOn
        hW_open.measurableSet fun y hy ↦ ?_
      change (1 / 2 : ℝ) < u y at hy; nlinarith
    have hle2 := setIntegral_le_integral (s := W) hint_sq (.of_forall fun y ↦ sq_nonneg (u y))
    linarith
  obtain ⟨σ, -, hσ⟩ := hpd.exists_pontryaginMeasureTransform_eq_of_continuousAt hcont.continuousAt
  by_contra! hall
  have heq : φ g = φ 0 := by
    rw [← hσ, FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    change (χ (Multiplicative.ofAdd g) : ℂ) = (χ (Multiplicative.ofAdd 0) : ℂ)
    rw [hall χ, ofAdd_zero, _root_.map_one]
  rw [hφg] at heq
  exact hφ0_pos.ne (by rw [← heq, Complex.zero_re])

/-- **Gelfand–Raikov character separation** (multiplicative form): on a locally compact Hausdorff
commutative group `G`, for every `g ≠ 1` there exists `χ : PontryaginDual G` with `χ g ≠ 1`. -/
theorem exists_ne_one_of_ne_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  have : T2Space (Additive G) := ‹T2Space G›
  obtain ⟨χ, hχ⟩ := exists_ne_one_of_ne_zero (fun h ↦ hg (Additive.ofMul.injective h))
  exact ⟨χ.comp ⟨⟨⟨fun x ↦ Multiplicative.ofAdd (Additive.ofMul x), rfl⟩, fun _ _ ↦ rfl⟩,
    continuous_ofAdd.comp continuous_ofMul⟩, hχ⟩

private lemma exists_apply_ne_of_ne {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {x y : G} (hxy : x ≠ y) :
    ∃ χ : PontryaginDual (Multiplicative G),
      χ (Multiplicative.ofAdd x) ≠ χ (Multiplicative.ofAdd y) := by
  obtain ⟨χ, hχ⟩ := exists_ne_one_of_ne_zero (sub_ne_zero.mpr hxy)
  refine ⟨χ, fun heq ↦ hχ ?_⟩
  rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, _root_.map_mul, map_inv, heq, mul_inv_cancel]

end Separation

section CharPoly

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- A continuous character `χ : PontryaginDual (Multiplicative G)` bundled in `G →ᵇ ℂ`. -/
def charBoundedContinuous (χ : PontryaginDual (Multiplicative G)) : G →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ))
    (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd)) 1 fun _ ↦ by simp

/-- Definitional expansion of `PontryaginDual.charBoundedContinuous`. -/
theorem charBoundedContinuous_def (χ : PontryaginDual (Multiplicative G)) :
    charBoundedContinuous χ =
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ))
        (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd))
        1 (fun _ ↦ by simp) := by rfl

/-- Evaluation of `PontryaginDual.charBoundedContinuous` at a group element. -/
@[simp, grind =]
theorem charBoundedContinuous_apply (χ : PontryaginDual (Multiplicative G)) (x : G) :
    charBoundedContinuous χ x = (χ (Multiplicative.ofAdd x) : ℂ) := by rfl

/-- The trivial character maps to `1 : G →ᵇ ℂ`. -/
@[simp]
theorem charBoundedContinuous_one :
    charBoundedContinuous (1 : PontryaginDual (Multiplicative G)) = 1 := by ext; simp

/-- Pointwise multiplication of characters commutes with `charBoundedContinuous`. -/
@[simp]
theorem charBoundedContinuous_mul (χ ψ : PontryaginDual (Multiplicative G)) :
    charBoundedContinuous (χ * ψ) = charBoundedContinuous χ * charBoundedContinuous ψ := by
  ext; simp

/-- Character inversion corresponds to complex conjugation in `G →ᵇ ℂ`. -/
@[simp]
theorem charBoundedContinuous_inv (χ : PontryaginDual (Multiplicative G)) :
    charBoundedContinuous χ⁻¹ = star (charBoundedContinuous χ) := by
  ext x
  simp only [charBoundedContinuous_apply, BoundedContinuousFunction.star_apply, RCLike.star_def]
  exact Circle.coe_inv_eq_conj (χ (Multiplicative.ofAdd x))

variable (G) in
/-- Monoid homomorphism sending each character to its element in `G →ᵇ ℂ`. -/
def charMonoidHom : PontryaginDual (Multiplicative G) →* (G →ᵇ ℂ) where
  toFun := charBoundedContinuous
  map_one' := charBoundedContinuous_one
  map_mul' := charBoundedContinuous_mul

/-- Definitional expansion of `PontryaginDual.charMonoidHom`. -/
theorem charMonoidHom_def :
    charMonoidHom G = ⟨⟨charBoundedContinuous, charBoundedContinuous_one⟩,
      charBoundedContinuous_mul⟩ := by rfl

/-- Evaluation of `PontryaginDual.charMonoidHom`. -/
@[simp, grind =]
theorem charMonoidHom_apply (χ : PontryaginDual (Multiplicative G)) :
    charMonoidHom G χ = charBoundedContinuous χ := by rfl

variable (G) in
/-- The complex `⋆`-subalgebra of trigonometric polynomials on `G`, generated by all bounded
continuous characters `charBoundedContinuous χ`. -/
def charPoly : StarSubalgebra ℂ (G →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (charBoundedContinuous (G := G)))
  star_mem' {f} hf := by
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨χ, rfl⟩
      rw [← charBoundedContinuous_inv]
      exact Algebra.subset_adjoin ⟨χ⁻¹, rfl⟩
    | algebraMap c => rw [← algebraMap_star_comm]; exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb =>
      rw [star_add]
      exact (Algebra.adjoin ℂ (Set.range (charBoundedContinuous (G := G)))).add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [star_mul]
      exact (Algebra.adjoin ℂ (Set.range (charBoundedContinuous (G := G)))).mul_mem hb ha

/-- Definitional expansion of `PontryaginDual.charPoly` as a `Subalgebra`. -/
theorem charPoly_toSubalgebra :
    (charPoly G).toSubalgebra =
      Algebra.adjoin ℂ (Set.range (charBoundedContinuous (G := G))) := by rfl

/-- Definitional expansion of `PontryaginDual.charPoly`. -/
theorem charPoly_def :
    (charPoly G : Set (G →ᵇ ℂ)) =
      (Algebra.adjoin ℂ (Set.range (charBoundedContinuous (G := G))) : Set (G →ᵇ ℂ)) := by rfl

/-- Every bounded continuous character belongs to `PontryaginDual.charPoly G`. -/
theorem charBoundedContinuous_mem_charPoly (χ : PontryaginDual (Multiplicative G)) :
    charBoundedContinuous χ ∈ charPoly G := Algebra.subset_adjoin ⟨χ, rfl⟩

/-- `charPoly G` coincides with the `ℂ`-linear span of `Set.range charBoundedContinuous`. -/
theorem mem_charPoly_iff (f : G →ᵇ ℂ) :
    f ∈ charPoly G ↔ f ∈ Submodule.span ℂ (Set.range (charBoundedContinuous (G := G))) := by
  change f ∈ Algebra.adjoin ℂ (MonoidHom.mrange (charMonoidHom G) : Set (G →ᵇ ℂ)) ↔
    f ∈ Submodule.span ℂ (MonoidHom.mrange (charMonoidHom G) : Set (G →ᵇ ℂ))
  have hspan :=
    Algebra.adjoin_eq_span (R := ℂ) (s := (MonoidHom.mrange (charMonoidHom G) : Set (G →ᵇ ℂ)))
  rw [Submonoid.closure_eq] at hspan
  exact SetLike.ext_iff.mp hspan f

/-- On a locally compact Hausdorff abelian group `G`, `PontryaginDual.charPoly G` separates points
of `G`. -/
theorem separatesPoints_charPoly [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    ((charPoly G).map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨χ, hχ⟩ := exists_apply_ne_of_ne hxy
  exact ⟨charBoundedContinuous χ, ⟨toContinuousMapStarₐ ℂ (charBoundedContinuous χ),
    StarSubalgebra.mem_map.mpr ⟨charBoundedContinuous χ, charBoundedContinuous_mem_charPoly χ, rfl⟩,
    rfl⟩, Subtype.coe_ne_coe.mpr hχ⟩

end CharPoly

end PontryaginDual

/-! ### Part 3: Fourier–Stieltjes Characteristic Function and Uniqueness on `Measure G` -/

namespace MeasureTheory.Measure

section Basic

variable {G : Type*} [AddMonoid G] [TopologicalSpace G] [MeasurableSpace G]

omit [MeasurableSpace G] in
private lemma continuous_coe_eval_ofAdd (χ : PontryaginDual (Multiplicative G)) :
    Continuous (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ)) :=
  continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd)

/-- The **Fourier–Stieltjes characteristic function** of `μ : Measure G`:
`μ.pontryaginCharFun χ = ∫ x, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ`. -/
def pontryaginCharFun (μ : Measure G) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ x, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ

/-- Definitional expansion of `Measure.pontryaginCharFun`. -/
theorem pontryaginCharFun_def (μ : Measure G) :
    μ.pontryaginCharFun = fun χ ↦ ∫ x, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := by rfl

/-- Evaluation of `Measure.pontryaginCharFun` at `χ`. -/
@[simp, grind =]
theorem pontryaginCharFun_apply (μ : Measure G) (χ : PontryaginDual (Multiplicative G)) :
    μ.pontryaginCharFun χ = ∫ x, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := by rfl

/-- Characteristic function of the zero measure. -/
theorem pontryaginCharFun_zero (χ : PontryaginDual (Multiplicative G)) :
    (0 : Measure G).pontryaginCharFun χ = 0 := by simp

/-- Value of `pontryaginCharFun` at the trivial character `1`. -/
theorem pontryaginCharFun_one (μ : Measure G) :
    μ.pontryaginCharFun 1 = (μ.real Set.univ : ℂ) := by simp

/-- Character inversion conjugates `pontryaginCharFun`. -/
theorem pontryaginCharFun_inv (μ : Measure G) (χ : PontryaginDual (Multiplicative G)) :
    μ.pontryaginCharFun χ⁻¹ = conj (μ.pontryaginCharFun χ) := by
  rw [pontryaginCharFun_apply, pontryaginCharFun_apply, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ Circle.coe_inv_eq_conj (χ (Multiplicative.ofAdd x)))

/-- Scalar multiplication of a measure by `c : ℝ≥0∞` scales `pontryaginCharFun` by `c.toReal`. -/
theorem pontryaginCharFun_smul (c : ℝ≥0∞) (μ : Measure G)
    (χ : PontryaginDual (Multiplicative G)) :
    (c • μ).pontryaginCharFun χ = c.toReal • μ.pontryaginCharFun χ := by
  simp [integral_smul_measure]

/-- Nonnegative real scalar multiplication commutes with `pontryaginCharFun`. -/
theorem pontryaginCharFun_nnreal_smul (c : ℝ≥0) (μ : Measure G)
    (χ : PontryaginDual (Multiplicative G)) :
    (c • μ).pontryaginCharFun χ = c • μ.pontryaginCharFun χ := by
  rw [← Measure.coe_nnreal_smul, pontryaginCharFun_smul, ENNReal.coe_toReal, NNReal.smul_def]

/-- Total-mass norm bound for `pontryaginCharFun` of a finite measure. -/
theorem norm_pontryaginCharFun_le (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    ‖μ.pontryaginCharFun χ‖ ≤ μ.real Set.univ := by
  rw [pontryaginCharFun_apply]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (.of_forall fun _ ↦ by simp)

/-- For a probability measure `μ`, `‖μ.pontryaginCharFun χ‖ ≤ 1`. -/
theorem norm_pontryaginCharFun_le_one (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    ‖μ.pontryaginCharFun χ‖ ≤ 1 := by simpa using norm_pontryaginCharFun_le μ χ

/-- Integrability of character evaluation against any finite measure. -/
theorem integrable_pontryaginChar [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    Integrable (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_coe_eval_ofAdd χ).aestronglyMeasurable
    (.of_forall fun _ ↦ by simp)

/-- Characteristic function of a Dirac point mass. -/
theorem pontryaginCharFun_dirac [OpensMeasurableSpace G] (x : G)
    (χ : PontryaginDual (Multiplicative G)) :
    (Measure.dirac x).pontryaginCharFun χ = (χ (Multiplicative.ofAdd x) : ℂ) := by
  rw [pontryaginCharFun_apply, integral_dirac' _ x (continuous_coe_eval_ofAdd χ).stronglyMeasurable]

/-- Additivity of `pontryaginCharFun` on finite measures. -/
theorem pontryaginCharFun_add [OpensMeasurableSpace G] (μ ν : Measure G) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (χ : PontryaginDual (Multiplicative G)) :
    (μ + ν).pontryaginCharFun χ = μ.pontryaginCharFun χ + ν.pontryaginCharFun χ := by
  rw [pontryaginCharFun_apply, pontryaginCharFun_apply, pontryaginCharFun_apply,
    integral_add_measure (integrable_pontryaginChar μ χ) (integrable_pontryaginChar ν χ)]

/-- Pushforward functoriality of `pontryaginCharFun` along `f : G →ₜ+ H`. -/
theorem pontryaginCharFun_map {H : Type*} [AddMonoid H] [TopologicalSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace G] [BorelSpace H] (μ : Measure G) (f : G →ₜ+ H)
    (ψ : PontryaginDual (Multiplicative H)) :
    (μ.map f).pontryaginCharFun ψ =
      μ.pontryaginCharFun (PontryaginDual.map f.toMultiplicative ψ) := by
  rw [pontryaginCharFun_apply, pontryaginCharFun_apply,
    integral_map (map_continuous f).measurable.aemeasurable
      (continuous_coe_eval_ofAdd ψ).aestronglyMeasurable]
  simp [PontryaginDual.map_apply]

/-- Product multiplicativity of `pontryaginCharFun` for s-finite measures on `G × H`. -/
theorem pontryaginCharFun_prod {H : Type*} [AddMonoid H] [TopologicalSpace H] [MeasurableSpace H]
    (μ : Measure G) (ν : Measure H) [SFinite μ] [SFinite ν]
    (χ : PontryaginDual (Multiplicative (G × H))) :
    (μ.prod ν).pontryaginCharFun χ =
      μ.pontryaginCharFun (PontryaginDual.map (ContinuousAddMonoidHom.inl G H).toMultiplicative χ) *
        ν.pontryaginCharFun
          (PontryaginDual.map (ContinuousAddMonoidHom.inr G H).toMultiplicative χ) := by
  rw [pontryaginCharFun_apply, pontryaginCharFun_apply, pontryaginCharFun_apply,
    ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hp : Multiplicative.ofAdd p =
      Multiplicative.ofAdd (p.1, (0 : H)) * Multiplicative.ofAdd ((0 : G), p.2) := by
    rw [← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
  dsimp only
  rw [PontryaginDual.map_apply, PontryaginDual.map_apply,
    ContinuousAddMonoidHom.toMultiplicative_apply_apply,
    ContinuousAddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, toAdd_ofAdd]
  change (χ (Multiplicative.ofAdd p) : ℂ) =
    (χ (Multiplicative.ofAdd (p.1, (0 : H))) : ℂ) * (χ (Multiplicative.ofAdd ((0 : G), p.2)) : ℂ)
  rw [hp, map_mul, Circle.coe_mul]

/-- **Convolution multiplicativity** of `pontryaginCharFun` for finite measures. -/
theorem pontryaginCharFun_conv [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (χ : PontryaginDual (Multiplicative G)) :
    (μ ∗ ν).pontryaginCharFun χ = μ.pontryaginCharFun χ * ν.pontryaginCharFun χ := by
  rw [pontryaginCharFun_apply, pontryaginCharFun_apply, pontryaginCharFun_apply,
    integral_conv (integrable_pontryaginChar (μ ∗ ν) χ)]
  simp_rw [ofAdd_add, map_mul, Circle.coe_mul, integral_const_mul, integral_mul_const]

/-- Continuity of `pontryaginCharFun` for a tight finite measure on a Hausdorff additive monoid. -/
theorem continuous_pontryaginCharFun_of_isTightMeasureSet [T2Space G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (hμ : IsTightMeasureSet {μ}) :
    Continuous μ.pontryaginCharFun := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε ↦ ?_
  let C : ℝ := μ.real Set.univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hμ
      (ENNReal.ofReal (ε / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
  have htail : μ.real Kᶜ ≤ ε / 8 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 8)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKmass μ (Set.mem_singleton _))
  let δ : ℝ := ε / (4 * C)
  have hδ : 0 < δ := by positivity
  let U₁ : Set (PontryaginDual (Multiplicative G)) :=
    {ψ | Set.MapsTo ψ (Multiplicative.ofAdd '' K) {z : Circle | ‖(z : ℂ) - 1‖ < δ}}
  have hU₁ : IsOpen U₁ :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo (hK.image continuous_ofAdd)
      (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const))
  let U : Set (PontryaginDual (Multiplicative G)) :=
    (fun χ : PontryaginDual (Multiplicative G) ↦ χ * χ₀⁻¹) ⁻¹' U₁
  have hχ₀U : χ₀ ∈ U := by
    change Set.MapsTo (χ₀ * χ₀⁻¹) (Multiplicative.ofAdd '' K) {z : Circle | ‖(z : ℂ) - 1‖ < δ}
    rw [mul_inv_cancel]; exact fun _ _ ↦ by simpa using hδ
  filter_upwards [(hU₁.preimage (continuous_id.mul continuous_const)).mem_nhds hχ₀U] with χ hχ
  change dist (μ.pontryaginCharFun χ) (μ.pontryaginCharFun χ₀) < ε
  rw [dist_eq_norm, pontryaginCharFun_apply, pontryaginCharFun_apply,
    ← integral_sub (integrable_pontryaginChar μ χ) (integrable_pontryaginChar μ χ₀)]
  rw [(integral_add_compl
    (f := fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ) - (χ₀ (Multiplicative.ofAdd x) : ℂ))
    hK.isClosed.measurableSet
    ((integrable_pontryaginChar μ χ).sub (integrable_pontryaginChar μ χ₀))).symm]
  have hK_le : ∀ x ∈ K,
      ‖(χ (Multiplicative.ofAdd x) : ℂ) - (χ₀ (Multiplicative.ofAdd x) : ℂ)‖ ≤ δ := fun x hx ↦ by
    have hmap : ‖(((χ * χ₀⁻¹) (Multiplicative.ofAdd x) : Circle) : ℂ) - 1‖ < δ := hχ ⟨x, hx, rfl⟩
    have hmul : (((χ * χ₀⁻¹) (Multiplicative.ofAdd x) : Circle) : ℂ) - 1 =
        ((χ (Multiplicative.ofAdd x) : ℂ) - (χ₀ (Multiplicative.ofAdd x) : ℂ)) *
          (χ₀ (Multiplicative.ofAdd x) : ℂ)⁻¹ := by
      change (χ (Multiplicative.ofAdd x) : ℂ) * (χ₀ (Multiplicative.ofAdd x) : ℂ)⁻¹ - 1 = _
      field_simp [Circle.coe_ne_zero (χ₀ (Multiplicative.ofAdd x))]
    rw [hmul, norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one] at hmap
    exact hmap.le
  have hcenter := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ K) hK_le
  have htail' : ‖∫ x in Kᶜ,
      ((χ (Multiplicative.ofAdd x) : ℂ) - (χ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ‖ ≤
        2 * μ.real Kᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Kᶜ) fun x _ ↦ by
      simpa only [Circle.norm_coe, one_add_one_eq_two] using
        norm_sub_le (χ (Multiplicative.ofAdd x) : ℂ) (χ₀ (Multiplicative.ofAdd x) : ℂ)
  have hcenter' : δ * μ.real K ≤ ε / 4 := by
    calc δ * μ.real K ≤ δ * C := mul_le_mul_of_nonneg_left
          ((measureReal_mono (μ := μ) (Set.subset_univ K)).trans (by dsimp [C]; linarith)) hδ.le
      _ = ε / 4 := by dsimp [δ]; field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuity of `pontryaginCharFun` for a finite inner regular Borel measure. -/
theorem continuous_pontryaginCharFun_of_innerRegular [T2Space G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.InnerRegular] : Continuous μ.pontryaginCharFun :=
  continuous_pontryaginCharFun_of_isTightMeasureSet μ isTightMeasureSet_singleton_of_innerRegular

/-- On a Polish Borel additive monoid, `μ.pontryaginCharFun` is continuous for every finite Borel
measure `μ`. -/
theorem continuous_pontryaginCharFun [PolishSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] : Continuous μ.pontryaginCharFun :=
  continuous_pontryaginCharFun_of_isTightMeasureSet μ isTightMeasureSet_singleton

private lemma circle_eq_one_iff_one_sub_re_eq_zero (z : Circle) :
    1 - (z : ℂ).re = 0 ↔ z = 1 := by
  refine ⟨fun hre ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : (z : ℂ).re = 1 := by linarith
  have hsq : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Complex.normSq_eq_norm_sq (z : ℂ)
  rw [h1, mul_one, add_eq_left, mul_self_eq_zero] at hsq
  exact Subtype.ext (Complex.ext (by simpa using h1) (by simpa using hsq))

/-- For a probability measure `μ`, `μ.pontryaginCharFun χ = 1` iff `χ(x) = 1` `μ`-a.e. -/
theorem eq_one_ae_of_pontryaginCharFun_eq_one [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (χ : PontryaginDual (Multiplicative G)) :
    μ.pontryaginCharFun χ = 1 ↔ ∀ᵐ x ∂μ, χ (Multiplicative.ofAdd x) = 1 := by
  constructor
  · intro h1
    let f : G → ℝ := fun x ↦ 1 - (χ (Multiplicative.ofAdd x) : ℂ).re
    have hf_nonneg : 0 ≤ f := fun x ↦ by
      have hle : (χ (Multiplicative.ofAdd x) : ℂ).re ≤ 1 := by
        simpa using Complex.re_le_norm (χ (Multiplicative.ofAdd x) : ℂ)
      dsimp [f]; linarith
    have hint_re : Integrable (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ).re) μ :=
      Complex.reCLM.integrable_comp (integrable_pontryaginChar μ χ)
    have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).sub hint_re
    have hf_zero : ∫ x, f x ∂μ = 0 := by
      change ∫ x, (1 - (χ (Multiplicative.ofAdd x) : ℂ).re) ∂μ = 0
      rw [integral_sub (integrable_const (1 : ℝ)) hint_re, integral_const, probReal_univ, one_smul]
      have hre_int : ∫ x, (χ (Multiplicative.ofAdd x) : ℂ).re ∂μ =
          (μ.pontryaginCharFun χ).re := by
        simpa [pontryaginCharFun_apply] using
          Complex.reCLM.integral_comp_comm (integrable_pontryaginChar μ χ)
      rw [hre_int, h1, Complex.one_re, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hf_zero).mono fun x hx ↦
      (circle_eq_one_iff_one_sub_re_eq_zero _).mp hx
  · intro hae
    have hcongr : ∫ x, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ = ∫ _, (1 : ℂ) ∂μ :=
      integral_congr_ae (hae.mono fun x hx ↦ by
        change (χ (Multiplicative.ofAdd x) : ℂ) = 1; rw [hx, Circle.coe_one])
    rw [pontryaginCharFun_apply, hcongr, integral_const, probReal_univ, one_smul]

/-- The support of a probability measure `μ` lies in the annihilator of
`{χ | μ.pontryaginCharFun χ = 1}`. -/
theorem support_subset_of_pontryaginCharFun_eq_one [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    μ.support ⊆ {x : G | ∀ χ : PontryaginDual (Multiplicative G),
      μ.pontryaginCharFun χ = 1 → χ (Multiplicative.ofAdd x) = 1} := by
  intro x hx χ hχ
  have hae := (eq_one_ae_of_pontryaginCharFun_eq_one μ χ).mp hχ
  by_contra hne
  let U : Set G := (fun y : G ↦ χ (Multiplicative.ofAdd y)) ⁻¹' ({1}ᶜ : Set Circle)
  have hU_open : IsOpen U :=
    isClosed_singleton.isOpen_compl.preimage ((map_continuous χ).comp continuous_ofAdd)
  exact ((mem_support_iff_forall x).mp hx U (hU_open.mem_nhds hne)).ne' (ae_iff.mp hae)

end Basic

section Uniqueness

/-- Finite measures with identical `pontryaginCharFun` agree on `PontryaginDual.charPoly G`. -/
theorem integral_eq_of_forall_pontryaginCharFun_eq {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ ν : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ χ : PontryaginDual (Multiplicative G),
      μ.pontryaginCharFun χ = ν.pontryaginCharFun χ)
    {f : G →ᵇ ℂ} (hf : f ∈ PontryaginDual.charPoly G) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  have hspan := (PontryaginDual.mem_charPoly_iff f).mp hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨χ, rfl⟩
    simpa [PontryaginDual.charBoundedContinuous_apply, ← pontryaginCharFun_apply] using h χ
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [integral_add (a.integrable μ) (b.integrable μ),
      integral_add (a.integrable ν) (b.integrable ν), ha, hb]
  | smul c a _ ha =>
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, ha]

/-- **Fourier–Stieltjes uniqueness on second-countable LCA groups**. -/
theorem ext_of_forall_pontryaginCharFun_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ χ : PontryaginDual (Multiplicative G),
      μ.pontryaginCharFun χ = ν.pontryaginCharFun χ) : μ = ν :=
  have : PolishSpace G := TopologicalSpace.polishSpace_of_locallyCompactAddGroup
  ext_of_forall_mem_subalgebra_integral_eq_of_polish PontryaginDual.separatesPoints_charPoly
    fun _ hf ↦ integral_eq_of_forall_pontryaginCharFun_eq h hf

/-- **Fourier–Stieltjes uniqueness for inner regular finite measures on LCA groups**. -/
theorem ext_of_forall_pontryaginCharFun_eq_of_innerRegular {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegular] [ν.InnerRegular]
    (h : ∀ χ : PontryaginDual (Multiplicative G),
      μ.pontryaginCharFun χ = ν.pontryaginCharFun χ) : μ = ν :=
  TauCeti.MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_innerRegular
    PontryaginDual.separatesPoints_charPoly
    fun _ hf ↦ integral_eq_of_forall_pontryaginCharFun_eq h hf

end Uniqueness

end MeasureTheory.Measure

/-! ### Part 4: Signed Measure Convolution and Fourier–Stieltjes Uniqueness -/

namespace MeasureTheory.SignedMeasure

private lemma map_real_smul_of_nnreal {α E : Type*} [MeasurableSpace α] [AddCommGroup E]
    [Module ℝ E] (F : SignedMeasure α → E) (hneg : ∀ s, F (-s) = -F s)
    (hnn : ∀ (r : ℝ≥0) (s : SignedMeasure α), F (r • s) = r • F s)
    (c : ℝ) (s : SignedMeasure α) : F (c • s) = c • F s := by
  rcases le_or_gt 0 c with hc | hc
  · lift c to ℝ≥0 using hc
    simpa [NNReal.smul_def] using hnn c s
  · let r : ℝ≥0 := ⟨-c, by linarith⟩
    have hcr : c = -(r : ℝ) := by change c = -(-c); ring
    have h1 : c • s = -(r • s) := by
      rw [hcr, neg_smul (r : ℝ) s, ← NNReal.smul_def]
    have h2 : c • F s = -(r • F s) := by
      rw [hcr, neg_smul (r : ℝ) (F s), ← NNReal.smul_def]
    rw [h1, h2, hneg, hnn]

section Convolution

variable {G : Type*} [AddMonoid G] [MeasurableSpace G]

/-- Additive convolution of finite signed measures on `G` via Jordan decomposition:
`(s⁺ ∗ t⁺ + s⁻ ∗ t⁻).toSignedMeasure - (s⁺ ∗ t⁻ + s⁻ ∗ t⁺).toSignedMeasure`. -/
def conv (s t : SignedMeasure G) : SignedMeasure G :=
  (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.posPart +
      s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.negPart).toSignedMeasure -
    (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.negPart +
      s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.posPart).toSignedMeasure

/-- Definitional expansion of `SignedMeasure.conv`. -/
theorem conv_def (s t : SignedMeasure G) :
    s.conv t =
      (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.posPart +
          s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.negPart).toSignedMeasure -
        (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.negPart +
          s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.posPart).toSignedMeasure := by
  rfl

omit [AddMonoid G] in
private lemma toJordanDecomposition_toSignedMeasure_finite (μ : Measure G) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
  SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])

/-- Signed-measure convolution extends positive-measure convolution. -/
@[simp, grind =]
theorem conv_toSignedMeasure (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure.conv ν.toSignedMeasure = (μ ∗ ν).toSignedMeasure := by
  simp [conv_def, toJordanDecomposition_toSignedMeasure_finite]

/-- Right zero law for `SignedMeasure.conv`. -/
@[simp]
theorem conv_zero (s : SignedMeasure G) : s.conv 0 = 0 := by
  simp [conv_def, SignedMeasure.toJordanDecomposition_zero]

/-- Left zero law for `SignedMeasure.conv`. -/
@[simp]
theorem zero_conv (s : SignedMeasure G) : (0 : SignedMeasure G).conv s = 0 := by
  simp [conv_def, SignedMeasure.toJordanDecomposition_zero]

/-- Left negation law for `SignedMeasure.conv`. -/
@[simp]
theorem neg_conv (s t : SignedMeasure G) : (-s).conv t = -s.conv t := by
  simp only [conv_def, Measure.toSignedMeasure_add, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; abel

/-- Right negation law for `SignedMeasure.conv`. -/
@[simp]
theorem conv_neg (s t : SignedMeasure G) : s.conv (-t) = -s.conv t := by
  simp only [conv_def, Measure.toSignedMeasure_add, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; abel

/-- Commutativity of `SignedMeasure.conv` on an additive commutative monoid. -/
theorem conv_comm {H : Type*} [AddCommMonoid H] [MeasurableSpace H] [MeasurableAdd₂ H]
    (s t : SignedMeasure H) : s.conv t = t.conv s := by
  simp only [conv_def, Measure.toSignedMeasure_add,
    Measure.conv_comm s.toJordanDecomposition.posPart,
    Measure.conv_comm s.toJordanDecomposition.negPart]; abel

section MeasurableAdd2

variable [MeasurableAdd₂ G]

omit [AddMonoid G] [MeasurableAdd₂ G] in
private lemma posPart_add_eq_negPart_add_of_sub (a b : Measure G) [IsFiniteMeasure a]
    [IsFiniteMeasure b] :
    (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.posPart + b =
      (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.negPart + a := by
  set s := a.toSignedMeasure - b.toSignedMeasure
  have hs : s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure = a.toSignedMeasure - b.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition
  rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_add]
  exact (sub_eq_sub_iff_add_eq_add.mp hs).trans (add_comm _ _)

private lemma conv_toSignedMeasure_sub_left (a b : Measure G) [IsFiniteMeasure a]
    [IsFiniteMeasure b] (t : SignedMeasure G) :
    (a.toSignedMeasure - b.toSignedMeasure).conv t =
      (a ∗ t.toJordanDecomposition.posPart + b ∗ t.toJordanDecomposition.negPart).toSignedMeasure -
        (a ∗ t.toJordanDecomposition.negPart +
          b ∗ t.toJordanDecomposition.posPart).toSignedMeasure := by
  have hab := posPart_add_eq_negPart_add_of_sub a b
  have h1 := congrArg (· ∗ t.toJordanDecomposition.posPart) hab
  have h2 := congrArg (· ∗ t.toJordanDecomposition.negPart) hab.symm
  simp only [Measure.add_conv] at h1 h2
  have hsum := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr (congr_arg₂ (· + ·) h1 h2)
  simp only [Measure.toSignedMeasure_add] at hsum
  rw [conv_def, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, sub_eq_sub_iff_add_eq_add,
    ← sub_eq_zero]
  rw [← sub_eq_zero] at hsum
  convert hsum using 1
  abel_nf

private lemma conv_toSignedMeasure_sub_right (s : SignedMeasure G) (a b : Measure G)
    [IsFiniteMeasure a] [IsFiniteMeasure b] :
    s.conv (a.toSignedMeasure - b.toSignedMeasure) =
      (s.toJordanDecomposition.posPart ∗ a + s.toJordanDecomposition.negPart ∗ b).toSignedMeasure -
        (s.toJordanDecomposition.posPart ∗ b +
          s.toJordanDecomposition.negPart ∗ a).toSignedMeasure := by
  have hab := posPart_add_eq_negPart_add_of_sub a b
  have h1 := congrArg (s.toJordanDecomposition.posPart ∗ ·) hab
  have h2 := congrArg (s.toJordanDecomposition.negPart ∗ ·) hab.symm
  simp only [Measure.conv_add] at h1 h2
  have hsum := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr (congr_arg₂ (· + ·) h1 h2)
  simp only [Measure.toSignedMeasure_add] at hsum
  rw [conv_def, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, sub_eq_sub_iff_add_eq_add,
    ← sub_eq_zero]
  rw [← sub_eq_zero] at hsum
  convert hsum using 1
  abel_nf

/-- Right distributivity of `SignedMeasure.conv` over addition. -/
theorem add_conv (s₁ s₂ t : SignedMeasure G) :
    (s₁ + s₂).conv t = s₁.conv t + s₂.conv t := by
  have hdecomp : s₁ + s₂ =
      (s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.posPart).toSignedMeasure -
        (s₁.toJordanDecomposition.negPart + s₂.toJordanDecomposition.negPart).toSignedMeasure := by
    conv_lhs =>
      rw [← s₁.toSignedMeasure_toJordanDecomposition, ← s₂.toSignedMeasure_toJordanDecomposition]
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_add]; abel
  rw [hdecomp, conv_toSignedMeasure_sub_left, conv_def s₁, conv_def s₂]
  simp only [Measure.add_conv, Measure.toSignedMeasure_add]; abel

/-- Left distributivity of `SignedMeasure.conv` over addition. -/
theorem conv_add (s t₁ t₂ : SignedMeasure G) :
    s.conv (t₁ + t₂) = s.conv t₁ + s.conv t₂ := by
  have hdecomp : t₁ + t₂ =
      (t₁.toJordanDecomposition.posPart + t₂.toJordanDecomposition.posPart).toSignedMeasure -
        (t₁.toJordanDecomposition.negPart + t₂.toJordanDecomposition.negPart).toSignedMeasure := by
    conv_lhs =>
      rw [← t₁.toSignedMeasure_toJordanDecomposition, ← t₂.toSignedMeasure_toJordanDecomposition]
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_add]; abel
  rw [hdecomp, conv_toSignedMeasure_sub_right, conv_def s t₁, conv_def s t₂]
  simp only [Measure.conv_add, Measure.toSignedMeasure_add]; abel

/-- Right distributivity of `SignedMeasure.conv` over subtraction. -/
theorem sub_conv (s₁ s₂ t : SignedMeasure G) :
    (s₁ - s₂).conv t = s₁.conv t - s₂.conv t := by
  rw [sub_eq_add_neg, add_conv, neg_conv, sub_eq_add_neg]

/-- Left distributivity of `SignedMeasure.conv` over subtraction. -/
theorem conv_sub (s t₁ t₂ : SignedMeasure G) :
    s.conv (t₁ - t₂) = s.conv t₁ - s.conv t₂ := by
  rw [sub_eq_add_neg, conv_add, conv_neg, sub_eq_add_neg]

/-- Associativity of `SignedMeasure.conv`. -/
theorem conv_assoc (s t u : SignedMeasure G) :
    (s.conv t).conv u = s.conv (t.conv u) := by
  rw [conv_def s t, conv_toSignedMeasure_sub_left, conv_def t u, conv_toSignedMeasure_sub_right]
  simp only [Measure.add_conv, Measure.conv_add, Measure.conv_assoc, Measure.toSignedMeasure_add]
  abel

private lemma measure_conv_nnreal_smul_left (r : ℝ≥0) (μ ν : Measure G) [SFinite ν] :
    (r • μ) ∗ ν = r • (μ ∗ ν) := by
  rw [← Measure.coe_nnreal_smul, Measure.conv_smul_left, Measure.coe_nnreal_smul]

private lemma measure_conv_nnreal_smul_right (r : ℝ≥0) (μ ν : Measure G) [SFinite ν] :
    μ ∗ (r • ν) = r • (μ ∗ ν) := by
  unfold Measure.conv
  rw [← Measure.coe_nnreal_smul, Measure.prod_smul_right,
    Measure.map_smul (r : ℝ≥0∞) measurable_add.aemeasurable, Measure.coe_nnreal_smul]

/-- Left real scalar homogeneity of `SignedMeasure.conv`. -/
theorem smul_conv (c : ℝ) (s t : SignedMeasure G) :
    (c • s).conv t = c • s.conv t :=
  map_real_smul_of_nnreal (fun s' ↦ s'.conv t) (fun s' ↦ neg_conv s' t) (fun r s' ↦ by
    simp only [conv_def, SignedMeasure.toJordanDecomposition_smul, JordanDecomposition.smul_posPart,
      JordanDecomposition.smul_negPart, measure_conv_nnreal_smul_left, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_smul, smul_sub, smul_add]) c s

/-- Right real scalar homogeneity of `SignedMeasure.conv`. -/
theorem conv_smul (c : ℝ) (s t : SignedMeasure G) :
    s.conv (c • t) = c • s.conv t :=
  map_real_smul_of_nnreal (fun t' ↦ s.conv t') (fun t' ↦ conv_neg s t') (fun r t' ↦ by
    simp only [conv_def, SignedMeasure.toJordanDecomposition_smul, JordanDecomposition.smul_posPart,
      JordanDecomposition.smul_negPart, measure_conv_nnreal_smul_right, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_smul, smul_sub, smul_add]) c t

/-- Right unit law for `SignedMeasure.conv` with `(Measure.dirac 0).toSignedMeasure`. -/
@[simp]
theorem conv_dirac_zero (s : SignedMeasure G) :
    s.conv (Measure.dirac 0).toSignedMeasure = s := by
  rw [show (Measure.dirac (0 : G)).toSignedMeasure =
      (Measure.dirac (0 : G)).toSignedMeasure - (0 : Measure G).toSignedMeasure by simp,
    conv_toSignedMeasure_sub_right]
  simp only [Measure.conv_dirac_zero, Measure.conv_zero, add_zero, zero_add]
  exact s.toSignedMeasure_toJordanDecomposition

/-- Left unit law for `SignedMeasure.conv` with `(Measure.dirac 0).toSignedMeasure`. -/
@[simp]
theorem dirac_zero_conv (s : SignedMeasure G) :
    (Measure.dirac 0).toSignedMeasure.conv s = s := by
  rw [show (Measure.dirac (0 : G)).toSignedMeasure =
      (Measure.dirac (0 : G)).toSignedMeasure - (0 : Measure G).toSignedMeasure by simp,
    conv_toSignedMeasure_sub_left]
  simp only [Measure.dirac_zero_conv, Measure.zero_conv, add_zero]
  exact s.toSignedMeasure_toJordanDecomposition

end MeasurableAdd2

end Convolution

section CharFun

variable {G : Type*} [AddMonoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- The **Fourier–Stieltjes characteristic function** of `s : SignedMeasure G`:
`s.pontryaginCharFun χ = s⁺.pontryaginCharFun χ - s⁻.pontryaginCharFun χ`. -/
def pontryaginCharFun (s : SignedMeasure G) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  s.toJordanDecomposition.posPart.pontryaginCharFun χ -
    s.toJordanDecomposition.negPart.pontryaginCharFun χ

/-- Definitional expansion of `SignedMeasure.pontryaginCharFun`. -/
theorem pontryaginCharFun_def (s : SignedMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    s.pontryaginCharFun χ =
      s.toJordanDecomposition.posPart.pontryaginCharFun χ -
        s.toJordanDecomposition.negPart.pontryaginCharFun χ := by rfl

/-- Characteristic function of the zero signed measure. -/
@[simp]
theorem pontryaginCharFun_zero (χ : PontryaginDual (Multiplicative G)) :
    (0 : SignedMeasure G).pontryaginCharFun χ = 0 := by
  simp [pontryaginCharFun_def, SignedMeasure.toJordanDecomposition_zero]

/-- Value of `SignedMeasure.pontryaginCharFun` at `1`. -/
@[simp]
theorem pontryaginCharFun_one (s : SignedMeasure G) :
    s.pontryaginCharFun 1 = (s Set.univ : ℂ) := by
  rw [pontryaginCharFun_def, Measure.pontryaginCharFun_one, Measure.pontryaginCharFun_one,
    s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ, Complex.ofReal_sub]

/-- Negation law for `SignedMeasure.pontryaginCharFun`. -/
@[simp]
theorem pontryaginCharFun_neg (s : SignedMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    (-s).pontryaginCharFun χ = -s.pontryaginCharFun χ := by
  simp only [pontryaginCharFun_def, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; ring

/-- Character inversion conjugates `SignedMeasure.pontryaginCharFun`. -/
theorem pontryaginCharFun_inv (s : SignedMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    s.pontryaginCharFun χ⁻¹ = conj (s.pontryaginCharFun χ) := by
  rw [pontryaginCharFun_def, pontryaginCharFun_def, Measure.pontryaginCharFun_inv,
    Measure.pontryaginCharFun_inv, map_sub]

private lemma pontryaginCharFun_toSignedMeasure_sub [OpensMeasurableSpace G]
    (a b : Measure G) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (χ : PontryaginDual (Multiplicative G)) :
    (a.toSignedMeasure - b.toSignedMeasure).pontryaginCharFun χ =
      a.pontryaginCharFun χ - b.pontryaginCharFun χ := by
  have hchar := congrArg (fun μ : Measure G ↦ μ.pontryaginCharFun χ)
    (posPart_add_eq_negPart_add_of_sub a b)
  rw [Measure.pontryaginCharFun_add, Measure.pontryaginCharFun_add] at hchar
  rw [pontryaginCharFun_def]; linear_combination hchar

/-- Additivity of `SignedMeasure.pontryaginCharFun`. -/
theorem pontryaginCharFun_add [OpensMeasurableSpace G] (s t : SignedMeasure G)
    (χ : PontryaginDual (Multiplicative G)) :
    (s + t).pontryaginCharFun χ = s.pontryaginCharFun χ + t.pontryaginCharFun χ := by
  have hdecomp : s + t =
      (s.toJordanDecomposition.posPart + t.toJordanDecomposition.posPart).toSignedMeasure -
        (s.toJordanDecomposition.negPart + t.toJordanDecomposition.negPart).toSignedMeasure := by
    conv_lhs =>
      rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_add]; abel
  rw [hdecomp, pontryaginCharFun_toSignedMeasure_sub, Measure.pontryaginCharFun_add,
    Measure.pontryaginCharFun_add, pontryaginCharFun_def, pontryaginCharFun_def]; ring

/-- Subtraction law for `SignedMeasure.pontryaginCharFun`. -/
theorem pontryaginCharFun_sub [OpensMeasurableSpace G] (s t : SignedMeasure G)
    (χ : PontryaginDual (Multiplicative G)) :
    (s - t).pontryaginCharFun χ = s.pontryaginCharFun χ - t.pontryaginCharFun χ := by
  rw [sub_eq_add_neg, pontryaginCharFun_add, pontryaginCharFun_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `SignedMeasure.pontryaginCharFun`. -/
@[simp]
theorem pontryaginCharFun_smul (c : ℝ) (s : SignedMeasure G)
    (χ : PontryaginDual (Multiplicative G)) :
    (c • s).pontryaginCharFun χ = c • s.pontryaginCharFun χ :=
  map_real_smul_of_nnreal (fun s' ↦ s'.pontryaginCharFun χ)
    (fun s' ↦ pontryaginCharFun_neg s' χ) (fun r s' ↦ by
      simp only [pontryaginCharFun_def, SignedMeasure.toJordanDecomposition_smul,
        JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart,
        Measure.pontryaginCharFun_nnreal_smul, smul_sub]) c s

/-- Continuity of `SignedMeasure.pontryaginCharFun` on a Polish Borel additive monoid. -/
theorem continuous_pontryaginCharFun [PolishSpace G] [BorelSpace G] (s : SignedMeasure G) :
    Continuous s.pontryaginCharFun :=
  (s.toJordanDecomposition.posPart.continuous_pontryaginCharFun).sub
    (s.toJordanDecomposition.negPart.continuous_pontryaginCharFun)

/-- **Convolution multiplicativity** for finite signed measures. -/
theorem pontryaginCharFun_conv [OpensMeasurableSpace G] [MeasurableAdd₂ G]
    (s t : SignedMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    (s.conv t).pontryaginCharFun χ = s.pontryaginCharFun χ * t.pontryaginCharFun χ := by
  rw [conv_def, pontryaginCharFun_toSignedMeasure_sub, Measure.pontryaginCharFun_add,
    Measure.pontryaginCharFun_add, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
    Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv, pontryaginCharFun_def,
    pontryaginCharFun_def]; ring

/-- **Fourier–Stieltjes uniqueness for finite signed Borel measures** on a second-countable LCA
group. -/
theorem ext_of_forall_pontryaginCharFun_eq {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {s t : SignedMeasure H}
    (h : ∀ χ : PontryaginDual (Multiplicative H),
      s.pontryaginCharFun χ = t.pontryaginCharFun χ) : s = t := by
  have hmeas : s.toJordanDecomposition.posPart + t.toJordanDecomposition.negPart =
      t.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := by
    refine Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
    have hχ := h χ
    rw [pontryaginCharFun_def, pontryaginCharFun_def] at hχ
    rw [Measure.pontryaginCharFun_add, Measure.pontryaginCharFun_add]; linear_combination hχ
  have hsm := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr hmeas
  simp only [Measure.toSignedMeasure_add] at hsm
  rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
  simp only [JordanDecomposition.toSignedMeasure, sub_eq_sub_iff_add_eq_add]
  exact hsm

end CharFun

end MeasureTheory.SignedMeasure

namespace MeasureTheory.Measure

/-- Bridge from positive-measure convolution to `SignedMeasure.conv`. -/
theorem toSignedMeasure_conv {G : Type*} [AddMonoid G] [MeasurableSpace G]
    (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ ∗ ν).toSignedMeasure = μ.toSignedMeasure.conv ν.toSignedMeasure :=
  (SignedMeasure.conv_toSignedMeasure μ ν).symm

/-- `SignedMeasure.pontryaginCharFun` extends `Measure.pontryaginCharFun`. -/
@[simp, grind =]
theorem pontryaginCharFun_toSignedMeasure {G : Type*} [AddMonoid G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    μ.toSignedMeasure.pontryaginCharFun χ = μ.pontryaginCharFun χ := by
  simp [SignedMeasure.pontryaginCharFun_def,
    MeasureTheory.SignedMeasure.toJordanDecomposition_toSignedMeasure_finite]

end MeasureTheory.Measure

/-! ### Part 5: Explicit Separation Witnesses and Sharpness of Hausdorff Separation -/

namespace PontryaginDual

/-- The continuous character `x ↦ exp(i ξ x)` on `ℝ` bundled in `PontryaginDual (Multiplicative ℝ)`.
-/
def realChar (ξ : ℝ) : PontryaginDual (Multiplicative ℝ) where
  toFun x := Circle.exp (ξ * x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)

/-- Definitional expansion of `PontryaginDual.realChar`. -/
theorem realChar_def (ξ : ℝ) :
    (realChar ξ : Multiplicative ℝ → Circle) = fun x ↦ Circle.exp (ξ * x.toAdd) := by rfl

/-- Evaluation of `PontryaginDual.realChar`. -/
@[simp, grind =]
theorem realChar_apply (ξ x : ℝ) :
    realChar ξ (Multiplicative.ofAdd x) = Circle.exp (ξ * x) := by rfl

/-- Explicit character separation witness on `ℝ`: for `x ≠ 0`, `realChar (π / x)` evaluates at `x`
to `-1 ≠ 1`. -/
theorem realChar_separation_witness {x : ℝ} (hx : x ≠ 0) :
    realChar (Real.pi / x) (Multiplicative.ofAdd x) = -1 ∧
      realChar (Real.pi / x) (Multiplicative.ofAdd x) ≠ 1 := by
  have heval : realChar (Real.pi / x) (Multiplicative.ofAdd x) = -1 := by
    apply Subtype.ext; rw [realChar_apply, div_mul_cancel₀ _ hx, Circle.coe_exp]
    exact Complex.exp_pi_mul_I
  refine ⟨heval, fun h1 ↦ ?_⟩
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val (heval.symm.trans h1)
  norm_num at hcoe

/-- Explicit nonzero signed-measure witness on `ℝ`: `s = δ₁ - δ₀` satisfies `s ≠ 0` and
`s.pontryaginCharFun (realChar π) = -2`. -/
theorem exists_signedMeasure_real_pontryaginCharFun_witness :
    ∃ s : SignedMeasure ℝ, s ≠ 0 ∧ s.pontryaginCharFun (realChar Real.pi) = -2 := by
  let s : SignedMeasure ℝ :=
    (Measure.dirac (1 : ℝ)).toSignedMeasure - (Measure.dirac (0 : ℝ)).toSignedMeasure
  refine ⟨s, fun hs0 ↦ ?_, ?_⟩
  · have hval := congrArg (fun μ : SignedMeasure ℝ ↦ μ ({1} : Set ℝ)) hs0
    simp only [s, sub_apply, zero_apply,
      Measure.toSignedMeasure_apply_measurable (measurableSet_singleton (1 : ℝ)),
      Measure.real, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ)),
      Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at hval
    norm_num at hval
  · simp only [s, SignedMeasure.pontryaginCharFun_sub, Measure.pontryaginCharFun_toSignedMeasure,
      Measure.pontryaginCharFun_dirac, realChar_apply, mul_one, mul_zero, Circle.exp_zero,
      Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num

/-- Explicit character separation witness on `ℤ`: for `n ≠ 0`, the character at `Circle.exp (π / n)`
evaluates at `n` to `-1 ≠ 1`. -/
theorem int_separation_witness {n : ℤ} (hn : n ≠ 0) :
    TauCeti.circleEquivPontryaginDualInt (Circle.exp (Real.pi / n))
        (Multiplicative.ofAdd n) = -1 ∧
      TauCeti.circleEquivPontryaginDualInt (Circle.exp (Real.pi / n))
        (Multiplicative.ofAdd n) ≠ 1 := by
  have heval : TauCeti.circleEquivPontryaginDualInt (Circle.exp (Real.pi / n))
      (Multiplicative.ofAdd n) = -1 := by
    apply Subtype.ext
    rw [TauCeti.circleEquivPontryaginDualInt_apply_apply, toAdd_ofAdd, Circle.coe_zpow,
      Circle.coe_exp, ← Complex.exp_intCast_mul]
    have hmul : (n : ℂ) * (↑(Real.pi / (n : ℝ)) * Complex.I) = Real.pi * Complex.I := by
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      push_cast; field_simp [hn']
    rw [hmul, Complex.exp_pi_mul_I]; rfl
  refine ⟨heval, fun h1 ↦ ?_⟩
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val (heval.symm.trans h1)
  norm_num at hcoe

/-- On any additive commutative group equipped with the indiscrete topology `⊤`, every continuous
character in `PontryaginDual (Multiplicative G)` is trivial. -/
theorem eq_one_of_topologicalSpace_eq_top {G : Type*} [AddCommGroup G]
    [tG : TopologicalSpace G] (htG : tG = ⊤) :
    ∀ χ : PontryaginDual (Multiplicative G), χ = 1 := by
  subst htG
  let : TopologicalSpace G := ⊤
  intro χ
  ext x
  by_contra hx
  have hopen_pre : IsOpen ((fun y : G ↦ χ (Multiplicative.ofAdd y)) ⁻¹' ({1}ᶜ : Set Circle)) :=
    isClosed_singleton.isOpen_compl.preimage ((map_continuous χ).comp continuous_ofAdd)
  rw [TopologicalSpace.isOpen_top_iff] at hopen_pre
  rcases hopen_pre with hempty | huniv
  · have hmem : x.toAdd ∈ (fun y : G ↦ χ (Multiplicative.ofAdd y)) ⁻¹' ({1}ᶜ : Set Circle) := by
      change χ (Multiplicative.ofAdd x.toAdd) ≠ 1
      intro h1
      rw [ofAdd_toAdd] at h1
      exact hx (by change (χ x : ℂ) = ((1 : Circle) : ℂ); rw [h1])
    rw [hempty] at hmem; exact hmem
  · have h0 : (0 : G) ∈ (Set.univ : Set G) := trivial
    rw [← huniv] at h0
    change χ (Multiplicative.ofAdd 0) ≠ 1 at h0
    rw [ofAdd_zero, _root_.map_one] at h0; exact h0 rfl

/-- Any nontrivial additive commutative group equipped with the indiscrete topology `⊤` is a
second-countable locally compact topological abelian group failing `T2Space` on which every
continuous character equals `1`. -/
theorem indiscrete_addCommGroup_counterexample {G : Type*} [AddCommGroup G] [Nontrivial G]
    [tG : TopologicalSpace G] (htG : tG = ⊤) :
    IsTopologicalAddGroup G ∧ LocallyCompactSpace G ∧ SecondCountableTopology G ∧
      ¬ T2Space G ∧ ∀ χ : PontryaginDual (Multiplicative G), χ = 1 := by
  have hchar := eq_one_of_topologicalSpace_eq_top (G := G) htG
  subst htG
  let : TopologicalSpace G := ⊤
  have htop_grp : IsTopologicalAddGroup G := by
    have : ContinuousAdd G := ⟨continuous_top⟩
    have : ContinuousNeg G := ⟨continuous_top⟩
    exact IsTopologicalAddGroup.mk
  have hloc_comp : LocallyCompactSpace G := by
    refine ⟨fun x s hs ↦ ⟨Set.univ, Filter.univ_mem, ?_, isCompact_univ⟩⟩
    obtain ⟨U, hUs, hUopen, hxU⟩ := mem_nhds_iff.mp hs
    rcases (TopologicalSpace.isOpen_top_iff U).mp hUopen with rfl | rfl
    · cases hxU
    · exact hUs
  have hsec : SecondCountableTopology G := by
    refine ⟨⟨({Set.univ} : Set (Set G)), Set.countable_singleton Set.univ, ?_⟩⟩
    ext U
    constructor
    · intro hU
      rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
      · exact @isOpen_empty _ (TopologicalSpace.generateFrom {Set.univ})
      · exact TopologicalSpace.GenerateOpen.basic _ (Set.mem_singleton Set.univ)
    · intro hU
      induction hU with
      | basic _ _ => simp only [Set.mem_singleton_iff] at *; subst_vars; exact isOpen_univ
      | univ => exact isOpen_univ
      | inter _ _ _ _ ha hb => exact ha.inter hb
      | sUnion _ _ ih => exact isOpen_sUnion ih
  have hnot_t2 : ¬ T2Space G := fun ht2 ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := ht2.t2 hxy
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
    · cases hxU
    · rcases (TopologicalSpace.isOpen_top_iff V).mp hV with rfl | rfl
      · cases hyV
      · exact (Set.disjoint_iff.mp hdisj ⟨hxU, hyV⟩ : False)
  exact ⟨htop_grp, hloc_comp, hsec, hnot_t2, hchar⟩

/-- **Sharpness of `T2Space` in Gelfand–Raikov character separation**: `ZMod 2` equipped with the
indiscrete topology `⊤` is a second-countable locally compact topological abelian group with
`(1 : ZMod 2) ≠ 0` that fails `T2Space`, and every continuous character on it equals `1`. -/
theorem indiscrete_zmod_two_counterexample :
    ∃ tG : TopologicalSpace (ZMod 2),
      tG = ⊤ ∧ @IsTopologicalAddGroup (ZMod 2) tG _ ∧ @LocallyCompactSpace (ZMod 2) tG ∧
        @SecondCountableTopology (ZMod 2) tG ∧ ¬ @T2Space (ZMod 2) tG ∧ (1 : ZMod 2) ≠ 0 ∧
        ∀ χ : @PontryaginDual (Multiplicative (ZMod 2)) _
          (let : TopologicalSpace (ZMod 2) := tG; inferInstance), χ = 1 := by
  let : TopologicalSpace (ZMod 2) := ⊤
  obtain ⟨h1, h2, h3, h4, h5⟩ := indiscrete_addCommGroup_counterexample (G := ZMod 2) rfl
  exact ⟨⊤, rfl, h1, h2, h3, h4, by decide, h5⟩

end PontryaginDual

end
