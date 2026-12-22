/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumExtension
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Tomography.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume

import PaperLib.Analysis.Fourier.SpectralMeasure.SpectralPolytopeSymmetry
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Lattice Tiling Duality and Central Symmetry of Spectral Convex Bodies and Polytopes

Fuglede's lattice duality theorem (Fuglede 1974) and the central-symmetry theorems of Kolountzakis
(2000) and Greenfeld–Lev (2017) in $\mathbb{R}^d$, all proved under standard Lean axioms, covering
$L^1$ Fourier uniqueness on fundamental domains, lattice tiling (`IsLatticeTile`), dual-lattice
spectral pairs, central symmetry of spectral convex bodies and polytope facets, and low-dimensional
base cases and sharpness witnesses ($d \le 1$, $[0, 1)$, 3D octahedron, $2[0,1)^d$).

## Main declarations

* `MeasureTheory.ae_eq_zero_of_forall_integral_dual_eq_zero`, `MeasureTheory.IsLatticeTile`,
  `MeasureTheory.isLatticeTile_iff_measurableSet_isAddFundamentalDomain`,
  `MeasureTheory.IsLatticeTile.isTranslationalTile`, `MeasureTheory.orthonormal_expCharLp_dual_iff`,
  `MeasureTheory.IsAddFundamentalDomain.isSpectralPair_dual`,
  `MeasureTheory.isSpectralPair_vadd_dual_iff_isAddFundamentalDomain`,
  `MeasureTheory.isSpectralPair_vadd_dual_iff_isLatticeTile`,
  `MeasureTheory.hasLebesgueSpectrum_vadd_dual_iff_isAddFundamentalDomain`,
  `MeasureTheory.isTranslationalTile_of_isSpectralPair_vadd_dual`
* `MeasureTheory.nonempty_interior_of_convex_of_volume_pos`,
  `MeasureTheory.IsSpectralSet.nonempty_interior_of_convex`,
  `MeasureTheory.kolountzakis_isCentrallySymmetric_of_isSpectralSet`,
  `MeasureTheory.greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet`,
  `MeasureTheory.isCentrallySymmetric_of_convex_isCompact_isSpectralSet`,
  `MeasureTheory.isCentrallySymmetric_and_facets_of_isPolytope_isSpectralSet`,
  `MeasureTheory.isCentrallySymmetric_and_facets_of_le_one`,
  `MeasureTheory.unitCubeIco_one_spectral_not_centrallySymmetric`, `MeasureTheory.octahedron3`,
  `MeasureTheory.octahedronPosFacet`, `MeasureTheory.isFacet_octahedron3_octahedronPosFacet`,
  `MeasureTheory.not_isCentrallySymmetric_octahedronPosFacet`, `MeasureTheory.stdLattice`,
  `MeasureTheory.orthonormal_expCharLp_two_smul_unitCubeIco_stdLattice`,
  `MeasureTheory.not_isSpectralPair_two_smul_unitCubeIco_stdLattice`

## References

* B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic problem*,
  J. Funct. Anal. **16** (1974), 101–121.
* M. Kolountzakis, *Non-symmetric convex domains have no basis of exponentials*, Illinois J. Math.
  **44** (2000), no. 3, 542–550, Theorem 1.
* M. Kolountzakis and M. Papadimitrakis, *A class of non-convex polytopes that admit no
  orthonormal basis of exponentials*, Illinois J. Math. **46** (2002), no. 4, 1227–1232.
* R. Greenfeld and N. Lev, *Fuglede's spectral set conjecture for convex polytopes*, Anal. PDE
  **10** (2017), no. 6, 1497–1538, doi:10.2140/apde.2017.10.1497, Theorem 4.1.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform InnerProductSpace
  Pointwise RealInnerProductSpace SchwartzMap

namespace MeasureTheory

/-! ### 1. $L^1$ Fourier uniqueness on fundamental domains via Poisson summation -/

section L1Uniqueness
private lemma mem_submodule_vadd {E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {l : L}
    {s : Set E} {x : E} : x ∈ l +ᵥ s ↔ -(l : E) + x ∈ s := by
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def]
private lemma countable_lattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] : Countable L :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance
private lemma fourierChar_dual_periodic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {κ : E} (hκ : κ ∈ ZLattice.dual L) (l : L) (x : E) :
    (Real.fourierChar (-⟪κ, (l : E) + x⟫_ℝ) : ℂ) = (Real.fourierChar (-⟪κ, x⟫_ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hκ l l.property
  rw [inner_add_right, hm, neg_add, Real.fourierChar_apply, Real.fourierChar_apply]
  have harg : (↑(2 * Real.pi * (-(m : ℤ) + -⟪κ, x⟫_ℝ)) * Complex.I : ℂ) =
      ↑(2 * Real.pi * -⟪κ, x⟫_ℝ) * Complex.I + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma lattice_instances (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L ∧ MeasurableVAdd L E ∧ VAddInvariantMeasure L E volume :=
  ⟨countable_lattice L, (inferInstance : MeasurableVAdd L.toAddSubgroup E),
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)⟩
private lemma integrableOn_fundamentalDomain_of_periodic {L : Submodule ℤ E} [DiscreteTopology L]
    {Ω D : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hD : IsAddFundamentalDomain L D volume) {f : E → ℂ}
    (hper : ∀ (l : L) (x : E), f (x + (l : E)) = f x) (hf : IntegrableOn f Ω volume) :
    IntegrableOn f D volume := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  refine ⟨(hD.aestronglyMeasurable_on_iff hΩ fun l x ↦ by
      change f ((l : E) + x) = f x; rw [add_comm, hper l x]).mpr hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, hD.setLIntegral_eq hΩ (fun x ↦ ‖f x‖ₑ) fun l x ↦ by
    change ‖f ((l : E) + x)‖ₑ = ‖f x‖ₑ; rw [add_comm, hper l x]]
  exact hf.2
private lemma locallyIntegrable_of_periodic_integrableOn {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) {f : E → ℂ}
    (hper : ∀ (l : L) (x : E), f (x + (l : E)) = f x) (hf : IntegrableOn f Ω volume) :
    LocallyIntegrable f volume := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let D := ZSpan.fundamentalDomain b
  have hD : IsAddFundamentalDomain L D volume :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  have hfD : IntegrableOn f D volume := integrableOn_fundamentalDomain_of_periodic hΩ hD hper hf
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hfin : {l : L | ((l +ᵥ D) ∩ K).Nonempty}.Finite := by
    have hsub : {l : L | ((l +ᵥ D) ∩ K).Nonempty} ⊆
        (Subtype.val : L → E) ⁻¹' ((L : Set E) ∩ closure (K - D)) := by
      rintro l ⟨x, hxD, hxK⟩; rw [mem_submodule_vadd] at hxD
      exact ⟨l.property, subset_closure ⟨x, hxK, -(l : E) + x, hxD, by abel_nf⟩⟩
    have hcpt : IsCompact ((L : Set E) ∩ closure (K - D)) :=
      (hK.isBounded.sub (ZSpan.fundamentalDomain_isBounded b)).isCompact_closure.inter_left
        L.toAddSubgroup.isClosed_of_discreteTopology
    have hdisc : IsDiscrete ((L : Set E) ∩ closure (K - D)) :=
      (isDiscrete_iff_discreteTopology.mpr inferInstance).mono Set.inter_subset_left
    exact ((hcpt.finite hdisc).preimage Subtype.val_injective.injOn).subset hsub
  have hcov : K ≤ᵐ[volume] ⋃ l ∈ hfin.toFinset, (l +ᵥ D) := by
    filter_upwards [hD.ae_covers] with x ⟨l, hl⟩ hxK
    have hx_mem : x ∈ (-l) +ᵥ D := by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]; exact hl
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hx_mem, hxK⟩) hx_mem
  refine (integrableOn_finset_iUnion.mpr fun l _ ↦ ?_).mono_set_ae hcov
  have heq : (· + (l : E)) '' D = l +ᵥ D := by
    ext y; simp only [Set.mem_image, mem_submodule_vadd]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by convert hz using 1; rw [← hy]; abel,
      fun hy ↦ ⟨-(l : E) + y, hy, by abel⟩⟩
  have hmp : MeasurePreserving (· + (l : E)) (volume.restrict D) (volume.restrict (l +ᵥ D)) := by
    rw [← heq]
    exact (measurePreserving_add_right volume (l : E)).restrict_image_emb
      (measurableEmbedding_addRight (l : E)) D
  rw [IntegrableOn, ← hmp.integrable_comp_emb (measurableEmbedding_addRight (l : E))]
  exact hfD.congr_fun (fun x _ ↦ (hper l x).symm) (ZSpan.fundamentalDomain_measurableSet b)
/-- **$L^1$ Fourier uniqueness on a fundamental domain**: if $f : E \to \mathbb{C}$ is $L$-periodic,
integrable on an additive fundamental domain $\Omega$ of a full lattice $L$, and all its dual
lattice Fourier integrals vanish, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_forall_integral_dual_eq_zero {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    {f : E → ℂ} (hper : ∀ (l : L) (x : E), f (x + (l : E)) = f x) (hf : IntegrableOn f Ω volume)
    (hzero : ∀ κ : ZLattice.dual L,
      ∫ x in Ω, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let D := ZSpan.fundamentalDomain b
  have hD : IsAddFundamentalDomain L D volume :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b
  have hfD : IntegrableOn f D volume := integrableOn_fundamentalDomain_of_periodic hΩ hD hper hf
  have hzero_D : ∀ κ : ZLattice.dual L,
      ∫ x in D, (Real.fourierChar (-⟪(κ : E), x⟫_ℝ) : ℂ) * f x = 0 := fun κ ↦ by
    refine (hD.setIntegral_eq hΩ fun l x ↦ ?_).trans (hzero κ)
    change (Real.fourierChar (-⟪(κ : E), (l : E) + x⟫_ℝ) : ℂ) * f ((l : E) + x) = _
    rw [fourierChar_dual_periodic κ.property l x, add_comm (l : E) x, hper l x]
  have hloc : LocallyIntegrable f volume := locallyIntegrable_of_periodic_integrableOn hΩ hper hf
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hg_supp ↦ ?_
  let φ : 𝓢(E, ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have h_smul : (fun x ↦ g x • f x) = fun x ↦ φ x * f x := funext fun x ↦ by
    have hφ : φ x = (g x : ℂ) := by
      simpa [φ] using HasCompactSupport.toSchwartzMap_toFun
        (hg_supp.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) x
    rw [hφ, Complex.real_smul]
  rw [h_smul, hD.integral_eq_tsum'' (fun x ↦ φ x * f x)
    (h_smul ▸ hloc.integrable_smul_left_of_hasCompactSupport hg.continuous hg_supp)]
  simp_rw [Submodule.vadd_def, vadd_eq_add]
  rw [show (∑' l : L, ∫ x in D, φ ((l : E) + x) * f ((l : E) + x)) =
      ∑' l : L, ∫ x in D, φ (x + (l : E)) * f x from
    tsum_congr fun l ↦ setIntegral_congr_fun hD_meas fun x _ ↦ by rw [add_comm (l : E) x, hper l x]]
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall 0
  obtain ⟨u, hu, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le L φ R
  have hint_l' : ∀ l : L, Integrable (fun x ↦ φ (x + (l : E)) * f x) (volume.restrict D) :=
    fun l ↦ hfD.bdd_mul ((φ.continuous.comp (continuous_add_const _)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem hD_meas fun x hx ↦ hle l x (hR hx))
  have hsum_l : Summable fun l : L ↦ ∫ x in D, ‖φ (x + (l : E)) * f x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦
      (setIntegral_mono_on (hint_l' l).norm (hfD.norm.const_mul _) hD_meas fun x hx ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hle l x (hR hx)) (norm_nonneg _)).trans_eq
        (integral_const_mul _ _)) (hu.mul_right (∫ x in D, ‖f x‖))
  rw [integral_tsum_of_summable_integral_norm hint_l' hsum_l]
  have hpoisson : (fun x ↦ ∑' l : L, φ (x + (l : E)) * f x) =
      fun x ↦ (ZLattice.covolume L volume : ℂ)⁻¹ *
        ∑' κ : ZLattice.dual L, 𝓕 (φ : E → ℂ) κ *
          Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ) * f x := funext fun x ↦ by
    rw [tsum_mul_right, SchwartzMap.tsum_eq_tsum_dual_fourier φ L x, mul_assoc, ← tsum_mul_right]
  rw [hpoisson, integral_const_mul]
  have hnorm_cexp : ∀ (x : E) (κ : ZLattice.dual L),
      ‖Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ)‖ = 1 := fun x κ ↦ by
    rw [show (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ : ℂ) =
      ((2 * Real.pi * ⟪x, (κ : E)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_κ : ∀ κ : ZLattice.dual L,
      Integrable (fun x ↦ 𝓕 (φ : E → ℂ) κ *
        Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ) * f x) (volume.restrict D) :=
    fun κ ↦ hfD.bdd_mul (c := ‖𝓕 (φ : E → ℂ) κ‖) (by fun_prop)
      (ae_of_all _ fun x ↦ by rw [norm_mul, hnorm_cexp, mul_one])
  have hsum_κ : Summable fun κ : ZLattice.dual L ↦
      ∫ x in D, ‖𝓕 (φ : E → ℂ) κ *
        Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ) * f x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun κ ↦
      (integral_mono (hint_κ κ).norm (hfD.norm.const_mul _) fun x ↦ by
        rw [norm_mul, norm_mul, hnorm_cexp, mul_one]).trans_eq (integral_const_mul _ _))
      (((ZLattice.summable_norm_poisson_right L φ 0).congr fun _ ↦ by simp).mul_right _)
  rw [← integral_tsum_of_summable_integral_norm hint_κ hsum_κ]
  have hterm0 : ∀ κ : ZLattice.dual L,
      ∫ x in D, 𝓕 (φ : E → ℂ) κ *
        Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ) * f x = 0 := fun κ ↦ by
    have hrew : (fun x ↦ 𝓕 (φ : E → ℂ) κ *
        Complex.exp (2 * Real.pi * Complex.I * ⟪x, (κ : E)⟫_ℝ) * f x) =
        fun x ↦ 𝓕 (φ : E → ℂ) κ *
          ((Real.fourierChar (-⟪((-κ : ZLattice.dual L) : E), x⟫_ℝ) : ℂ) * f x) := by
      ext x; rw [mul_assoc]; congr 1; rw [Real.fourierChar_apply]; congr 2
      simp [real_inner_comm]; ring
    rw [hrew, integral_const_mul, hzero_D (-κ), mul_zero]
  simp [hterm0]
end L1Uniqueness

/-! ### 2. Lattice tiling predicate (`IsLatticeTile`) -/

section LatticeTile
private lemma vadd_eq_image_add {E : Type*} [AddGroup E] (y : E) (s : Set E) :
    y +ᵥ s = (y + ·) '' s := by
  ext z; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_image, vadd_eq_add]
  exact ⟨fun hz ↦ ⟨-y + z, hz, add_neg_cancel_left y z⟩,
    fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, neg_add_cancel_left]; exact hw⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma nullMeasurableSet_vadd {s : Set E} (hs : NullMeasurableSet s volume) (y : E) :
    NullMeasurableSet (y +ᵥ s) volume := by
  rw [show y +ᵥ s = ((-y) + ·) ⁻¹' s by ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem]]
  exact hs.preimage (measurePreserving_add_left volume (-y)).quasiMeasurePreserving
private lemma isAddFundamentalDomain_congr_ae {L : Submodule ℤ E} [DiscreteTopology L]
    {Ω Ω' : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (hae : Ω =ᵐ[volume] Ω') :
    IsAddFundamentalDomain L Ω' volume := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have hvadd_ae : ∀ l : L, (l +ᵥ Ω : Set E) =ᵐ[volume] (l +ᵥ Ω') := fun l ↦ by
    have hs : ∀ s₁ s₂ : Set E, (l +ᵥ s₁) \ (l +ᵥ s₂) = (l : E) +ᵥ (s₁ \ s₂) := fun _ _ ↦ by
      ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def]
    rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae
  refine ⟨hΩ.nullMeasurableSet.congr hae, ?_, fun l₁ l₂ hne ↦ ?_⟩
  · have hbad : volume (⋃ l : L, (-l : L) +ᵥ (Ω \ Ω')) = 0 :=
      measure_iUnion_null fun l ↦ by
        change volume (((-l : L) : E) +ᵥ (Ω \ Ω')) = 0
        rw [measure_vadd]; exact (ae_eq_set.mp hae).1
    filter_upwards [hΩ.ae_covers, compl_mem_ae_iff.mpr hbad] with x ⟨l, hl⟩ hnot
    refine ⟨l, by_contra fun hn ↦ hnot (Set.mem_iUnion.mpr ⟨l, ?_⟩)⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]; exact ⟨hl, hn⟩
  · change volume ((l₁ +ᵥ Ω') ∩ (l₂ +ᵥ Ω')) = 0
    rw [measure_congr ((hvadd_ae l₁).symm.inter (hvadd_ae l₂).symm)]
    exact hΩ.aedisjoint hne
private lemma volume_pos_and_lt_top_of_isAddFundamentalDomain {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E}
    (hΩ : IsAddFundamentalDomain L Ω volume) : 0 < volume Ω ∧ volume Ω < ⊤ := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let b := Free.chooseBasis ℤ L
  have hD := ZLattice.isAddFundamentalDomain b volume
  have hD_fin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top
  rw [hΩ.measure_eq hD, ← ENNReal.ofReal_toReal hD_fin.ne, ← measureReal_def,
    ← ZLattice.covolume_eq_measure_fundamentalDomain L volume hD]
  exact ⟨ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos L volume), ENNReal.ofReal_lt_top⟩
/-- A Borel set $\Omega \subseteq E$ with $0 < \mathrm{vol}(\Omega) < \infty$ **tiles $E$ by a
full lattice $L$** if the translates $\{\ell + \Omega : \ell \in L\}$ are pairwise a.e. disjoint
and cover $E$ a.e. -/
@[expose] def IsLatticeTile (L : Submodule ℤ E) (Ω : Set E) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    Pairwise (fun l₁ l₂ : L ↦ volume ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) = 0) ∧
    volume (Set.univ \ ⋃ l : L, l +ᵥ Ω) = 0
theorem isLatticeTile_def (L : Submodule ℤ E) (Ω : Set E) :
    IsLatticeTile L Ω = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      Pairwise (fun l₁ l₂ : L ↦ volume ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ l : L, l +ᵥ Ω) = 0) := rfl
@[grind =] theorem isLatticeTile_iff {L : Submodule ℤ E} {Ω : Set E} :
    IsLatticeTile L Ω ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      Pairwise (fun l₁ l₂ : L ↦ volume ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ l : L, l +ᵥ Ω) = 0 := Iff.rfl
theorem IsLatticeTile.measurableSet {L : Submodule ℤ E} {Ω : Set E} (h : IsLatticeTile L Ω) :
    MeasurableSet Ω := h.1
theorem IsLatticeTile.volume_pos {L : Submodule ℤ E} {Ω : Set E} (h : IsLatticeTile L Ω) :
    0 < volume Ω := h.2.1
theorem IsLatticeTile.volume_lt_top {L : Submodule ℤ E} {Ω : Set E} (h : IsLatticeTile L Ω) :
    volume Ω < ⊤ := h.2.2.1
/-- `IsLatticeTile L Ω` is equivalent to `MeasurableSet Ω ∧ IsAddFundamentalDomain L Ω volume`
for any full lattice `L`. -/
theorem isLatticeTile_iff_measurableSet_isAddFundamentalDomain {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E} :
    IsLatticeTile L Ω ↔ MeasurableSet Ω ∧ IsAddFundamentalDomain L Ω volume := by
  constructor
  · rintro ⟨hmeas, _, _, hdisj, hcov⟩
    refine ⟨hmeas, hmeas.nullMeasurableSet, ae_iff.mpr (measure_mono_null ?_ hcov),
      fun l₁ l₂ hne ↦ hdisj hne⟩
    intro x hx; refine ⟨Set.mem_univ x, fun hmem ↦ ?_⟩
    obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := hmem; rw [mem_submodule_vadd] at hxl; exact hx ⟨-l, hxl⟩
  · rintro ⟨hmeas, hfund⟩
    obtain ⟨hpos, hfin⟩ := volume_pos_and_lt_top_of_isAddFundamentalDomain hfund
    refine ⟨hmeas, hpos, hfin, fun l₁ l₂ hne ↦ hfund.aedisjoint hne,
      measure_mono_null ?_ (mem_ae_iff.mp hfund.ae_covers)⟩
    rintro x ⟨_, hnot⟩ ⟨l, hlx⟩
    exact hnot (Set.mem_iUnion.mpr ⟨-l, by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg]; exact hlx⟩)
/-- Every lattice tile is an additive fundamental domain of `L`. -/
theorem IsLatticeTile.isAddFundamentalDomain {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Ω : Set E} (h : IsLatticeTile L Ω) :
    IsAddFundamentalDomain L Ω volume :=
  (isLatticeTile_iff_measurableSet_isAddFundamentalDomain.mp h).2
/-- Every lattice tile in `EuclideanSpace ℝ (Fin d)` is a translational tile. -/
theorem IsLatticeTile.isTranslationalTile {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsLatticeTile L Ω) : IsTranslationalTile Ω := by
  have : Countable L.toAddSubgroup := countable_lattice L
  exact isTranslationalTile_of_isAddFundamentalDomain (G := L.toAddSubgroup) h.measurableSet
    h.volume_pos h.volume_lt_top h.isAddFundamentalDomain
/-- Translating a lattice tile preserves `IsLatticeTile L`. -/
theorem IsLatticeTile.vadd {L : Submodule ℤ E} {Ω : Set E} (h : IsLatticeTile L Ω) (a : E) :
    IsLatticeTile L (a +ᵥ Ω) := by
  obtain ⟨hmeas, hpos, hfin, hdisj, hcov⟩ := h
  have hcomm : ∀ (l : L) (y : E), -a + (-(l : E) + y) = -(l : E) + (-a + y) := fun _ _ ↦ by abel
  refine ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd],
    fun l₁ l₂ hne ↦ ?_, ?_⟩
  · change volume ((l₁ +ᵥ (a +ᵥ Ω)) ∩ (l₂ +ᵥ (a +ᵥ Ω))) = 0
    rw [show (l₁ +ᵥ (a +ᵥ Ω)) ∩ (l₂ +ᵥ (a +ᵥ Ω)) = a +ᵥ ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def,
        vadd_eq_add]
      rw [hcomm l₁ x, hcomm l₂ x], measure_vadd]
    exact hdisj hne
  · rw [show Set.univ \ ⋃ l : L, l +ᵥ (a +ᵥ Ω) = a +ᵥ (Set.univ \ ⋃ l : L, l +ᵥ Ω) by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
        Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add]
      simp_rw [hcomm], measure_vadd]
    exact hcov
/-- A set `Ω` is a lattice tile for `L` if and only if any translate `a +ᵥ Ω` is. -/
@[simp] theorem isLatticeTile_vadd_iff {L : Submodule ℤ E} {Ω : Set E} (a : E) :
    IsLatticeTile L (a +ᵥ Ω) ↔ IsLatticeTile L Ω :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩
/-- Lattice tiling is preserved under Lebesgue null-set modification. -/
theorem IsLatticeTile.congr_ae {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω Ω' : Set E} (h : IsLatticeTile L Ω) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsLatticeTile L Ω' :=
  isLatticeTile_iff_measurableSet_isAddFundamentalDomain.mpr
    ⟨hmeas, isAddFundamentalDomain_congr_ae h.isAddFundamentalDomain hae⟩
end LatticeTile

/-! ### 3. Orthogonality and Fuglede's Lattice Duality Theorem -/

section LatticeDuality
variable {d : ℕ}
private lemma ae_restrict_of_ae_normalized {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : f =ᵐ[(volume Ω)⁻¹ • volume.restrict Ω] g) : f =ᵐ[volume.restrict Ω] g := by
  rw [show volume.restrict Ω = volume Ω • ((volume Ω)⁻¹ • volume.restrict Ω) by
    rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]]
  exact ae_iff.mpr (by rw [smul_apply, ae_iff.mp h, smul_zero])
private lemma expChar_eq_fourierChar (ξ x : EuclideanSpace ℝ (Fin d)) :
    expChar ξ x = (Real.fourierChar (-⟪ξ, x⟫_ℝ) : ℂ) := by
  rw [expChar_def, Real.fourierChar_apply]; congr 1; push_cast; ring
private lemma expChar_dual_periodic {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d)} (hκ : κ ∈ ZLattice.dual L) (l : L)
    (x : EuclideanSpace ℝ (Fin d)) :
    expChar κ ((l : EuclideanSpace ℝ (Fin d)) + x) = expChar κ x := by
  rw [expChar_eq_fourierChar, expChar_eq_fourierChar]; exact fourierChar_dual_periodic hκ l x
private lemma isAddFundamentalDomain_vadd {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAddFundamentalDomain L Ω volume) (y : EuclideanSpace ℝ (Fin d)) :
    IsAddFundamentalDomain L (y +ᵥ Ω) volume := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  refine ⟨nullMeasurableSet_vadd hΩ.nullMeasurableSet y, ?_, fun l₁ l₂ hne ↦ ?_⟩
  · have hmp := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving
    filter_upwards [hmp.tendsto_ae.eventually hΩ.ae_covers] with x ⟨l, hl⟩
    refine ⟨l, ?_⟩; rw [Set.mem_vadd_set_iff_neg_vadd_mem]; convert hl using 1
    change -y + ((l : EuclideanSpace ℝ (Fin d)) + x) = (l : _) + (x + -y); abel
  · change volume ((l₁ +ᵥ (y +ᵥ Ω)) ∩ (l₂ +ᵥ (y +ᵥ Ω))) = 0
    rw [show (l₁ +ᵥ (y +ᵥ Ω)) ∩ (l₂ +ᵥ (y +ᵥ Ω)) = y +ᵥ ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def,
        vadd_eq_add]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by convert h₁ using 1; abel, by convert h₂ using 1; abel⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨by convert h₁ using 1; abel, by convert h₂ using 1; abel⟩⟩, measure_vadd]
    exact hΩ.aedisjoint hne
private lemma integral_expChar_dual_eq_zero_of_ne_zero
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume)
    {κ : EuclideanSpace ℝ (Fin d)} (hκ : κ ∈ ZLattice.dual L) (hne : κ ≠ 0) :
    ∫ x in Ω, expChar κ x = 0 := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let y : EuclideanSpace ℝ (Fin d) := (2 * ‖κ‖ ^ 2)⁻¹ • κ
  have h1 : ∫ x in y +ᵥ Ω, expChar κ x = ∫ x in Ω, expChar κ x :=
    (isAddFundamentalDomain_vadd hΩ y).setIntegral_eq hΩ fun l x ↦ expChar_dual_periodic hκ l x
  have h2 : ∫ x in y +ᵥ Ω, expChar κ x = expChar κ y * ∫ x in Ω, expChar κ x := by
    rw [vadd_eq_image_add y Ω, (measurePreserving_add_left volume y).setIntegral_image_emb
      (measurableEmbedding_addLeft y) (expChar κ) Ω]
    simp_rw [expChar_add_right]; exact integral_const_mul _ _
  have hky : expChar κ y = -1 := by
    have hn : ‖κ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hinner : ⟪κ, y⟫_ℝ = 1 / 2 := by
      dsimp only [y]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hn]
    rw [expChar_def, hinner, show -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
      inv_one]
  rw [h2, hky] at h1
  exact (mul_eq_zero.mp (by linear_combination -h1 : (2 : ℂ) * ∫ x in Ω, expChar κ x = 0)
    ).resolve_left two_ne_zero
private lemma periodized_fourier_eq {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] {Ω D : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hfin : volume Ω < ⊤) (hD : IsAddFundamentalDomain L D volume) (hD_meas : MeasurableSet D)
    (hwEnn_lt_top_D : ∀ᵐ x ∂volume.restrict D,
      (∑' l : L, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    (κ : ZLattice.dual L) :
    ∫ x in D, expChar (κ : EuclideanSpace ℝ (Fin d)) x *
        (((∑' l : L, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (x + (l : EuclideanSpace ℝ (Fin d)))).toReal : ℝ) : ℂ) =
      ∫ x in Ω, expChar (κ : EuclideanSpace ℝ (Fin d)) x := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  let g : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator (expChar (κ : EuclideanSpace ℝ (Fin d)))
  have hg_int : Integrable g volume := (integrable_indicator_iff hmeas).mpr (integrable_expChar _)
  rw [← (integral_indicator hmeas : ∫ x, g x = _), hD.integral_eq_tsum'' g hg_int]
  have hterm_eq : ∀ (l : L) (x : EuclideanSpace ℝ (Fin d)),
      g (l +ᵥ x) = expChar (κ : EuclideanSpace ℝ (Fin d)) x *
        ((Ω.indicator (fun _ ↦ (1 : ℝ)) (x + (l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ) :=
    fun l x ↦ by
    change Ω.indicator (expChar (κ : EuclideanSpace ℝ (Fin d)))
      ((l : EuclideanSpace ℝ (Fin d)) + x) = _
    rw [add_comm]
    by_cases hx : x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω
    · simp only [Set.indicator_of_mem hx, Complex.ofReal_one, mul_one]
      simpa [add_comm] using expChar_dual_periodic κ.property l x
    · simp [Set.indicator_of_notMem hx]
  have hint_gl : ∀ l : L, IntegrableOn (fun x ↦ g (l +ᵥ x)) D volume := fun l ↦
    (((measurePreserving_add_left volume (l : EuclideanSpace ℝ (Fin d))).integrable_comp_emb
      (measurableEmbedding_addLeft _)).mpr hg_int).integrableOn
  simp_rw [hterm_eq]
  have hint_l : ∀ l : L, Integrable (fun x ↦ expChar (κ : EuclideanSpace ℝ (Fin d)) x *
      ((Ω.indicator (fun _ ↦ (1 : ℝ)) (x + (l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ))
      (volume.restrict D) := fun l ↦ (hint_gl l).congr_fun (fun x _ ↦ hterm_eq l x) hD_meas
  have hsum_l : Summable fun l : L ↦ ∫ x in D, ‖expChar (κ : EuclideanSpace ℝ (Fin d)) x *
      ((Ω.indicator (fun _ ↦ (1 : ℝ)) (x + (l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ)‖ := by
    have hfin_g : (∑' l : L, ∫⁻ x in D, ‖g (l +ᵥ x)‖ₑ) ≠ ⊤ := by
      rw [← hD.lintegral_eq_tsum'' (fun x ↦ ‖g x‖ₑ)]; exact hg_int.2.ne
    refine (ENNReal.summable_toReal hfin_g).congr fun l ↦ ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_gl l),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact setIntegral_congr_fun hD_meas fun x _ ↦ by rw [hterm_eq l x]
  rw [integral_tsum_of_summable_integral_norm hint_l hsum_l]
  refine integral_congr_ae ?_; filter_upwards [hwEnn_lt_top_D] with x _
  rw [tsum_mul_left, ← Complex.ofReal_tsum]; congr 2
  rw [ENNReal.tsum_toReal_eq fun l ↦ by
    by_cases hm : x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω <;> simp [hm]]
  exact tsum_congr fun l ↦ by by_cases hm : x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω <;> simp [hm]
private lemma orthonormal_expCharLp_dual_iff_of_measurableSet
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
      isProbabilityMeasure_normalized_restrict hpos hfin
    Orthonormal ℂ
        (fun κ : (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) ↦
          expCharLp ((volume Ω)⁻¹ • volume.restrict Ω) κ.val) ↔
      (fun x ↦ ∑' l : L,
          Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
        fun _ ↦ ENNReal.ofReal (volume.real Ω / ZLattice.covolume L volume) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let D := ZSpan.fundamentalDomain b
  have hD : IsAddFundamentalDomain L D volume :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b
  have hD_fin : volume D < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hD_real : volume.real D = ZLattice.covolume L volume :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hD).symm
  let wEnn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ∑' l : L, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))
  have hwEnn_per : ∀ (l₀ : L) (x : EuclideanSpace ℝ (Fin d)),
      wEnn (x + (l₀ : EuclideanSpace ℝ (Fin d))) = wEnn x := fun l₀ x ↦ by
    dsimp only [wEnn]; simp_rw [add_assoc, ← Submodule.coe_add]
    exact (Equiv.addLeft l₀).tsum_eq
      fun l ↦ Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))
  have hm_term : ∀ l : L, Measurable
      (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) :=
    fun l ↦ (measurable_const.indicator hmeas).comp (measurable_add_const _)
  have hwEnn_meas : Measurable wEnn := by
    classical dsimp only [wEnn]; simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun l _ ↦ hm_term l
  have hwEnn_lint : ∫⁻ x in D, wEnn x = volume Ω := by
    rw [lintegral_tsum fun l ↦ (hm_term l).aemeasurable.restrict]
    have h1 := hD.lintegral_eq_tsum'' (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hmeas, setLIntegral_const, one_mul] at h1
    refine (tsum_congr fun l ↦ lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h1.symm
    change _ = Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((l : EuclideanSpace ℝ (Fin d)) + x); rw [add_comm]
  have hwEnn_lt_top_D : ∀ᵐ x ∂volume.restrict D, wEnn x ≠ ⊤ :=
    (ae_lt_top hwEnn_meas (hwEnn_lint.trans_lt hfin).ne).mono fun _ h ↦ h.ne
  have hwEnn_lt_top : ∀ᵐ x ∂volume, wEnn x ≠ ⊤ := by
    have hnull_D : volume (D ∩ {x | wEnn x = ⊤}) = 0 := by
      have h := ae_iff.mp hwEnn_lt_top_D
      simpa only [Classical.not_not, Measure.restrict_apply' hD_meas, Set.inter_comm] using h
    rw [ae_iff]; simp only [Classical.not_not]; rw [hD.measure_eq_tsum {x | wEnn x = ⊤}]
    refine (tsum_congr fun l ↦ ?_).trans tsum_zero
    have heq : (l +ᵥ {x | wEnn x = ⊤}) ∩ D = D ∩ {x | wEnn x = ⊤} := by
      ext x; simp only [Set.mem_inter_iff, mem_submodule_vadd, Set.mem_ofPred_eq]
      rw [add_comm (-(l : EuclideanSpace ℝ (Fin d))) x, ← Submodule.coe_neg, hwEnn_per (-l) x,
        and_comm]
    rw [heq, hnull_D]
  let mReal : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (wEnn x).toReal
  have hm_int : IntegrableOn mReal D volume :=
    integrable_toReal_of_lintegral_ne_top hwEnn_meas.aemeasurable.restrict
      (hwEnn_lint.trans_lt hfin).ne
  have hm_fourier := periodized_fourier_eq hmeas hfin hD hD_meas hwEnn_lt_top_D
  let c : ℝ := volume.real Ω / ZLattice.covolume L volume
  have hc_nonneg : 0 ≤ c := div_nonneg measureReal_nonneg hcov_pos.le
  have hvr_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  dsimp only; rw [orthonormal_expCharLp_iff μ]
  constructor
  · intro horth
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((mReal x - c : ℝ) : ℂ)
    have hf_per : ∀ (l : L) (x : EuclideanSpace ℝ (Fin d)),
        f (x + (l : EuclideanSpace ℝ (Fin d))) = f x :=
      fun l x ↦ by simp only [f, mReal, hwEnn_per l x]
    have hf_int : IntegrableOn f D volume :=
      Complex.ofRealCLM.integrable_comp (hm_int.sub (integrableOn_const hD_fin.ne))
    have hf_zero : ∀ κ : ZLattice.dual L,
        ∫ x in D, (Real.fourierChar (-⟪(κ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) : ℂ) * f x = 0 :=
      fun κ ↦ by
      simp_rw [← expChar_eq_fourierChar]
      have hsub_fn : (fun x ↦ expChar (κ : EuclideanSpace ℝ (Fin d)) x * f x) =
          fun x ↦ expChar (κ : EuclideanSpace ℝ (Fin d)) x * (mReal x : ℂ) -
            (c : ℂ) * expChar (κ : EuclideanSpace ℝ (Fin d)) x := by
        ext x; dsimp only [f]; push_cast; ring
      have hint1 : Integrable (fun x ↦ expChar (κ : EuclideanSpace ℝ (Fin d)) x * (mReal x : ℂ))
          (volume.restrict D) :=
        (Complex.ofRealCLM.integrable_comp hm_int).bdd_mul (c := 1)
          (measurable_expChar _).aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp)
      have hint2 : Integrable (fun x ↦ (c : ℂ) * expChar (κ : EuclideanSpace ℝ (Fin d)) x)
          (volume.restrict D) := by
        have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD_fin⟩
        exact (integrable_expChar _).const_mul _
      rw [hsub_fn, integral_sub hint1 hint2, hm_fourier κ, integral_const_mul]
      by_cases hκ0 : (κ : EuclideanSpace ℝ (Fin d)) = 0
      · rw [hκ0, show ∫ x in Ω, expChar 0 x = (volume.real Ω : ℂ) by
          simp [expChar_zero_left, Complex.real_smul],
          show ∫ x in D, expChar 0 x = (ZLattice.covolume L volume : ℂ) by
          simp [expChar_zero_left, Complex.real_smul, hD_real]]
        dsimp only [c]; push_cast
        rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcov_pos.ne'), sub_self]
      · have h0 := horth 0 (ZLattice.dual L).zero_mem κ.val κ.property (Ne.symm hκ0)
        rw [sub_zero, fourierMeasure_smul, ENNReal.toReal_inv, ← Measure.real_def,
          fourierMeasure_def] at h0
        have hintΩ0 : ∫ x in Ω, expChar (κ : EuclideanSpace ℝ (Fin d)) x = 0 :=
          (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hvr_pos.ne'))
        rw [hintΩ0, integral_expChar_dual_eq_zero_of_ne_zero hD κ.property hκ0, mul_zero, sub_zero]
    have hae0 := ae_eq_zero_of_forall_integral_dual_eq_zero hD hf_per hf_int hf_zero
    filter_upwards [hae0, hwEnn_lt_top] with x hx0 hxt
    have hmx : mReal x = c := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx0)
    change wEnn x = ENNReal.ofReal c; rw [← hmx]; exact (ENNReal.ofReal_toReal hxt).symm
  · intro hae l₁ hl₁ l₂ hl₂ hne
    have hκ_mem : l₂ - l₁ ∈ ZLattice.dual L := (ZLattice.dual L).sub_mem hl₂ hl₁
    have hm_ae : ∀ᵐ x ∂volume, mReal x = c := by
      filter_upwards [hae] with x hx
      change (wEnn x).toReal = c
      have hwx : wEnn x = ENNReal.ofReal c := hx
      rw [hwx, ENNReal.toReal_ofReal hc_nonneg]
    have hintΩ : ∫ x in Ω, expChar (l₂ - l₁) x = (c : ℂ) * ∫ x in D, expChar (l₂ - l₁) x := by
      rw [← hm_fourier ⟨l₂ - l₁, hκ_mem⟩, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hm_ae] with x hx
      change expChar (l₂ - l₁) x * (mReal x : ℂ) = (c : ℂ) * expChar (l₂ - l₁) x; rw [hx, mul_comm]
    rw [fourierMeasure_smul, fourierMeasure_def, hintΩ,
      integral_expChar_dual_eq_zero_of_ne_zero hD hκ_mem (sub_ne_zero.mpr (Ne.symm hne)),
      mul_zero, mul_zero]
/-- **$k$-Tiling Characterization of Dual-Lattice Exponential Orthogonality**: for a null-measurable
set $\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ and a full lattice
$L \le \mathbb{R}^d$, $\{e_\kappa : \kappa \in L^\vee\}$ is orthonormal in $L^2(\mu_\Omega)$ iff
$\sum_{\ell \in L} \mathbf{1}_\Omega(x + \ell) = \mathrm{vol}(\Omega) / \mathrm{covol}(L)$ a.e. -/
theorem orthonormal_expCharLp_dual_iff
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet Ω volume)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
      isProbabilityMeasure_normalized_restrict hpos hfin
    Orthonormal ℂ
        (fun κ : (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) ↦
          expCharLp ((volume Ω)⁻¹ • volume.restrict Ω) κ.val) ↔
      (fun x ↦ ∑' l : L,
          Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
        fun _ ↦ ENNReal.ofReal (volume.real Ω / ZLattice.covolume L volume) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  obtain ⟨Ω₀, hΩ₀_sub, hΩ₀_meas, hΩ₀_ae⟩ := hmeas.exists_measurable_subset_ae_eq
  have hvol : volume Ω₀ = volume Ω := measure_congr hΩ₀_ae
  have hrest : volume.restrict Ω₀ = volume.restrict Ω := Measure.restrict_congr_set hΩ₀_ae
  have hreal : volume.real Ω₀ = volume.real Ω := by simp [Measure.real_def, hvol]
  have htsum_ae :
      (fun x ↦ ∑' l : L,
        Ω₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
      (fun x ↦ ∑' l : L,
        Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (l : EuclideanSpace ℝ (Fin d)))) := by
    have hall : ∀ᵐ x ∂volume, ∀ l : L,
        x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω₀ ↔ x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω := by
      rw [ae_all_iff]; intro l
      have hnull : volume (((-l : L) : EuclideanSpace ℝ (Fin d)) +ᵥ (Ω \ Ω₀)) = 0 := by
        rw [measure_vadd]; exact (ae_eq_set.mp hΩ₀_ae).2
      refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Submodule.coe_neg, neg_neg,
        add_comm (l : EuclideanSpace ℝ (Fin d)) x]
      exact ⟨by_contra fun hn ↦ hx ⟨fun h ↦ hΩ₀_sub h, fun hm ↦ (hn hm).elim⟩,
        fun h0 ↦ hx ⟨fun _ ↦ hΩ₀_sub h0, fun _ ↦ h0⟩⟩
    filter_upwards [hall] with x hx; refine tsum_congr fun l ↦ ?_
    by_cases hm : x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω₀
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hx l).mp hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt (hx l).mpr hm)]
  let μ₀ := (volume Ω₀)⁻¹ • volume.restrict Ω₀
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_normalized_restrict (hvol ▸ hpos) (hvol ▸ hfin)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  have hμ : μ₀ = μ := by dsimp only [μ₀, μ]; rw [hvol, hrest]
  have h₀ := orthonormal_expCharLp_dual_iff_of_measurableSet (L := L) hΩ₀_meas
    (hvol ▸ hpos) (hvol ▸ hfin)
  dsimp only at h₀ ⊢
  rw [orthonormal_expCharLp_iff μ₀, hμ, hreal] at h₀
  rw [orthonormal_expCharLp_iff μ]
  exact h₀.trans ⟨fun h ↦ htsum_ae.symm.trans h, fun h ↦ htsum_ae.trans h⟩
/-- **Fuglede's Lattice Duality (Forward Direction)**: if $\Omega \subseteq \mathbb{R}^d$ is an
additive fundamental domain of a full lattice $L \le \mathbb{R}^d$, then $(\mu_\Omega, L^\vee)$
is a spectral pair. -/
theorem IsAddFundamentalDomain.isSpectralPair_dual
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
      (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  obtain ⟨hpos, hfin⟩ := volume_pos_and_lt_top_of_isAddFundamentalDomain hΩ
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have : Countable (ZLattice.dual L) := countable_lattice (ZLattice.dual L)
  have horth : Orthonormal ℂ
      (fun κ : (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) ↦ expCharLp μ κ.val) := by
    rw [orthonormal_expCharLp_iff μ]; intro l₁ hl₁ l₂ hl₂ hne
    rw [fourierMeasure_smul, fourierMeasure_def,
      integral_expChar_dual_eq_zero_of_ne_zero hΩ ((ZLattice.dual L).sub_mem hl₂ hl₁)
        (sub_ne_zero.mpr (Ne.symm hne)), mul_zero]
  refine (isSpectralPair_iff μ _).mpr ⟨Set.to_countable _, horth, ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro g hg
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃! l : L, x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω}
  have hS_per : ∀ (l₀ : L) (x : EuclideanSpace ℝ (Fin d)),
      x + (l₀ : EuclideanSpace ℝ (Fin d)) ∈ S ↔ x ∈ S := fun l₀ x ↦ by
    dsimp only [S, Set.mem_ofPred_eq]
    refine ⟨fun ⟨l, hl, huniq⟩ ↦
        ⟨l₀ + l, by convert hl using 1; push_cast; abel_nf, fun l' hl' ↦ ?_⟩,
      fun ⟨l, hl, huniq⟩ ↦
        ⟨-l₀ + l, by convert hl using 1; push_cast; abel_nf, fun l' hl' ↦ ?_⟩⟩
    · rw [← huniq (-l₀ + l') (by convert hl' using 1; push_cast; abel_nf)]; abel
    · rw [← huniq (l₀ + l') (by convert hl' using 1; push_cast; abel_nf)]; abel
  have hS_ae : ∀ᵐ x ∂volume, x ∈ S := by
    have hOver : volume (⋃ (l₁ : L) (l₂ : L) (_ : l₁ ≠ l₂), ((-l₁) +ᵥ Ω) ∩ ((-l₂) +ᵥ Ω)) = 0 :=
      measure_iUnion_null fun l₁ ↦ measure_iUnion_null fun l₂ ↦
        measure_iUnion_null fun hne ↦ hΩ.aedisjoint (neg_injective.ne hne)
    filter_upwards [hΩ.ae_covers, compl_mem_ae_iff.mpr hOver] with x ⟨l, hl⟩ hno
    have hlx : x + (l : EuclideanSpace ℝ (Fin d)) ∈ Ω := by
      change (l : EuclideanSpace ℝ (Fin d)) + x ∈ Ω at hl; rwa [add_comm] at hl
    refine ⟨l, hlx, fun l' hl' ↦ by_contra fun hne ↦ hno ?_⟩
    refine Set.mem_iUnion.mpr ⟨l', Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hne, ?_, ?_⟩⟩⟩
    · rw [mem_submodule_vadd, Submodule.coe_neg, neg_neg, add_comm]; exact hl'
    · rw [mem_submodule_vadd, Submodule.coe_neg, neg_neg, add_comm]; exact hlx
  classical
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    if hx : x ∈ S then
      (g : EuclideanSpace ℝ (Fin d) → ℂ) (x + (hx.choose : EuclideanSpace ℝ (Fin d)))
    else 0
  have hf_per : ∀ (l₀ : L) (x : EuclideanSpace ℝ (Fin d)),
      f (x + (l₀ : EuclideanSpace ℝ (Fin d))) = f x := fun l₀ x ↦ by
    by_cases hx : x ∈ S
    · have hx' : x + (l₀ : EuclideanSpace ℝ (Fin d)) ∈ S := (hS_per l₀ x).mpr hx
      simp only [f, hx, hx', ↓reduceDIte]
      have huniq := hx.choose_spec.2 (l₀ + hx'.choose) (by
        convert hx'.choose_spec.1 using 1; push_cast; abel_nf)
      congr 1
      calc x + (l₀ : EuclideanSpace ℝ (Fin d)) + (hx'.choose : EuclideanSpace ℝ (Fin d))
          = x + ((l₀ + hx'.choose : L) : EuclideanSpace ℝ (Fin d)) := by push_cast; abel
        _ = x + (hx.choose : EuclideanSpace ℝ (Fin d)) := by rw [huniq]
    · have hx' : x + (l₀ : EuclideanSpace ℝ (Fin d)) ∉ S := mt (hS_per l₀ x).mp hx
      simp only [f, hx, hx', ↓reduceDIte]
  have hfg_ae : f =ᵐ[volume.restrict Ω] (g : EuclideanSpace ℝ (Fin d) → ℂ) := by
    filter_upwards [ae_restrict_mem₀ hΩ.nullMeasurableSet, ae_restrict_of_ae hS_ae] with x hxΩ hxS
    simp only [f, hxS, ↓reduceDIte]
    have hc0 : (hxS.choose : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← hxS.choose_spec.2 0 (by simpa using hxΩ), Submodule.coe_zero]
    rw [hc0, add_zero]
  have hvol_eq : volume.restrict Ω = volume Ω • μ := by
    dsimp only [μ]; rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]
  have hf_int_Ω : IntegrableOn f Ω volume :=
    (((hvol_eq ▸ (Lp.memLp g).smul_measure hfin.ne :
      MemLp (g : _ → ℂ) 2 (volume.restrict Ω))).integrable one_le_two).congr hfg_ae.symm
  have hvr_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hf_zero : ∀ κ : ZLattice.dual L,
      ∫ x in Ω, (Real.fourierChar (-⟪(κ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) : ℂ) * f x = 0 :=
    fun κ ↦ by
    have hinner0 : ⟪expCharLp μ (-(κ : EuclideanSpace ℝ (Fin d))), g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _
        (Submodule.subset_span
          ⟨⟨-(κ : EuclideanSpace ℝ (Fin d)), (ZLattice.dual L).neg_mem κ.property⟩, rfl⟩)
    rw [L2.inner_def] at hinner0
    have hcongr1 :
        ∫ x, ⟪(expCharLp μ (-(κ : EuclideanSpace ℝ (Fin d))) : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ ∂μ =
          ((volume Ω)⁻¹).toReal •
            ∫ x in Ω, (Real.fourierChar (-⟪(κ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) : ℂ) * f x := by
      dsimp only [μ]; rw [integral_smul_measure]; congr 1; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_normalized hpos hfin (expCharLp_ae_eq μ _), hfg_ae]
        with x hcx hfx
      rw [hcx, ← hfx, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar, neg_neg,
        expChar_eq_fourierChar]
    rw [hcongr1, Complex.real_smul, ENNReal.toReal_inv, ← Measure.real_def] at hinner0
    exact (mul_eq_zero.mp hinner0).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hvr_pos.ne'))
  have hf0 : f =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_integral_dual_eq_zero hΩ hf_per hf_int_Ω hf_zero
  have hg0_Ω : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] 0 :=
    hfg_ae.symm.trans (ae_restrict_of_ae hf0)
  have hg0_μ : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] 0 :=
    ae_iff.mpr (by dsimp only [μ]; rw [smul_apply, ae_iff.mp hg0_Ω, smul_zero])
  exact Lp.ext (hg0_μ.trans (Lp.coeFn_zero ℂ 2 μ).symm)
/-- Shifting the dual lattice by $a \in \mathbb{R}^d$ preserves the spectral-pair property for an
additive fundamental domain $\Omega$ of $L$. -/
theorem IsAddFundamentalDomain.isSpectralPair_vadd_dual
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
      (a +ᵥ (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [vadd_eq_image_add a]; exact hΩ.isSpectralPair_dual.image_add_left a
/-- Every Borel measurable additive fundamental domain of a full lattice $L \le \mathbb{R}^d$ is a
spectral set. -/
theorem IsAddFundamentalDomain.isSpectralSet
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hmeas : MeasurableSet Ω) : IsSpectralSet Ω := by
  obtain ⟨hpos, hfin⟩ := volume_pos_and_lt_top_of_isAddFundamentalDomain hΩ
  exact ⟨hmeas, hpos, hfin, _, hΩ.isSpectralPair_dual⟩
/-- Every lattice tile in $\mathbb{R}^d$ is a spectral set. -/
theorem IsLatticeTile.isSpectralSet
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsLatticeTile L Ω) : IsSpectralSet Ω :=
  h.isAddFundamentalDomain.isSpectralSet h.measurableSet
private lemma volume_pos_and_lt_top_of_isProbabilityMeasure_normalized
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω)) :
    0 < volume Ω ∧ volume Ω < ⊤ := by
  have h1 := hp.measure_univ; rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h1
  exact ⟨pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h1,
    lt_top_iff_ne_top.mpr fun htop ↦ by simp [htop] at h1⟩
private lemma pairwise_aedisjoint_of_isSpectralPair_dual
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hspec : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
      (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) :
    Pairwise (AEDisjoint volume on fun l : L ↦ l +ᵥ Ω) := by
  obtain ⟨_, _, _⟩ := lattice_instances L
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := hspec.isProbabilityMeasure
  intro l₁ l₂ hne
  suffices h0 : volume (Ω ∩ ((-(l₂ - l₁) : L) +ᵥ Ω)) = 0 by
    change volume ((l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω)) = 0
    rw [show (l₁ +ᵥ Ω) ∩ (l₂ +ᵥ Ω) = (l₂ : EuclideanSpace ℝ (Fin d)) +ᵥ
        (Ω ∩ ((-(l₂ - l₁) : L) +ᵥ Ω)) by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def,
        vadd_eq_add]
      simp_rw [Submodule.coe_neg, Submodule.coe_sub]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, by convert h₁ using 1; abel⟩,
        fun ⟨h₂, h₁⟩ ↦ ⟨by convert h₁ using 1; abel, h₂⟩⟩, measure_vadd, h0]
  let l₀ : L := l₂ - l₁
  have hl₀_ne : (l₀ : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    Submodule.coe_eq_zero.not.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let A : Set (EuclideanSpace ℝ (Fin d)) := Ω ∩ ((-l₀) +ᵥ Ω)
  by_contra hA_ne
  have hA_pos : 0 < volume A := pos_iff_ne_zero.mpr hA_ne
  let r : ℝ := ‖(l₀ : EuclideanSpace ℝ (Fin d))‖ / 3
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hl₀_ne) (by norm_num)
  obtain ⟨s, hs_cnt, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have hex_ball : ∃ y ∈ s, 0 < volume (A ∩ Metric.ball y r) := by
    by_contra hno; push Not at hno
    have hA_sub : A ⊆ ⋃ y ∈ s, A ∩ Metric.ball y r := fun x hx ↦ by
      obtain ⟨y, hys, hxy⟩ := hs_dense.exists_dist_lt x hr
      exact Set.mem_iUnion₂.mpr ⟨y, hys, hx, by simpa [Metric.mem_ball, dist_comm] using hxy⟩
    exact hA_pos.ne' (measure_mono_null hA_sub
      ((measure_biUnion_null_iff hs_cnt).mpr fun y hy ↦ nonpos_iff_eq_zero.mp (hno y hy)))
  obtain ⟨y₀, -, hy₀_pos⟩ := hex_ball
  let B : Set (EuclideanSpace ℝ (Fin d)) := A ∩ Metric.ball y₀ r
  have hB_meas : MeasurableSet B :=
    (hmeas.inter (hmeas.const_vadd (-l₀))).inter Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ Ω := fun _ hz ↦ hz.1.1
  have hlB_sub : (l₀ +ᵥ B) ⊆ Ω := fun x hx ↦ by
    rw [mem_submodule_vadd] at hx
    have hz2 := hx.1.2; rw [mem_submodule_vadd, Submodule.coe_neg, neg_neg] at hz2
    rwa [add_neg_cancel_left] at hz2
  have hlB_meas : MeasurableSet (l₀ +ᵥ B) := hB_meas.const_vadd l₀
  have hB_disj : Disjoint B (l₀ +ᵥ B) := by
    refine Set.disjoint_left.mpr fun z hzB hzL ↦ ?_; rw [mem_submodule_vadd] at hzL
    let w : EuclideanSpace ℝ (Fin d) := -(l₀ : EuclideanSpace ℝ (Fin d)) + z
    have h1 : dist z y₀ < r := hzB.2
    have h2 : dist w y₀ < r := hzL.2
    have htri : ‖(l₀ : EuclideanSpace ℝ (Fin d))‖ ≤ dist z y₀ + dist w y₀ := by
      have hzw : (l₀ : EuclideanSpace ℝ (Fin d)) = z - w := by dsimp only [w]; abel
      rw [hzw, ← dist_eq_norm, dist_comm w y₀]; exact dist_triangle z y₀ w
    dsimp only [r] at h1 h2 hr; linarith [hr]
  let hfn : EuclideanSpace ℝ (Fin d) → ℂ :=
    B.indicator (fun _ ↦ (1 : ℂ)) - (l₀ +ᵥ B).indicator (fun _ ↦ (1 : ℂ))
  have hh_memLp : MemLp hfn 2 μ :=
    MemLp.of_bound (((measurable_const.indicator hB_meas).sub
      (measurable_const.indicator hlB_meas)).aestronglyMeasurable)
      2 (ae_of_all μ fun x ↦ by
        dsimp only [hfn]; refine (norm_sub_le _ _).trans ?_
        have b1 : ‖B.indicator (fun _ ↦ (1 : ℂ)) x‖ ≤ 1 := by by_cases hx : x ∈ B <;> simp [hx]
        have b2 : ‖(l₀ +ᵥ B).indicator (fun _ ↦ (1 : ℂ)) x‖ ≤ 1 := by
          by_cases hx : x ∈ l₀ +ᵥ B <;> simp [hx]
        linarith)
  let hLp : Lp ℂ 2 μ := hh_memLp.toLp hfn
  have hh_orth : hLp ∈ (Submodule.span ℂ
      (Set.range fun κ : (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) ↦
        expCharLp μ κ.val))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    refine Submodule.span_induction (p := fun v _ ↦ ⟪v, hLp⟫_ℂ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨κ, rfl⟩; rw [L2.inner_def]
    have hcongr : ∫ x, ⟪(expCharLp μ κ.val : _ → ℂ) x, (hLp : _ → ℂ) x⟫_ℂ ∂μ =
        ((volume Ω)⁻¹).toReal • ∫ x in Ω, expChar (-κ.val) x * hfn x := by
      dsimp only [μ]; rw [integral_smul_measure]; congr 1; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_normalized hpos hfin (expCharLp_ae_eq μ _),
        ae_restrict_of_ae_normalized hpos hfin hh_memLp.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar]
    rw [hcongr]
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
    have hint_ind : ∀ (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S → S ⊆ Ω →
        Integrable (fun x ↦ expChar (-κ.val) x * S.indicator (fun _ ↦ (1 : ℂ)) x)
          (volume.restrict Ω) ∧
        ∫ x in Ω, expChar (-κ.val) x * S.indicator (fun _ ↦ (1 : ℂ)) x =
          ∫ x in S, expChar (-κ.val) x := fun S hSm hSsub ↦ by
      have hfn_eq : (fun x ↦ expChar (-κ.val) x * S.indicator (fun _ ↦ (1 : ℂ)) x) =
          S.indicator (expChar (-κ.val)) := by ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hfn_eq]
      exact ⟨(integrable_indicator_iff hSm).mpr (integrable_expChar (-κ.val)).integrableOn, by
        rw [integral_indicator hSm, Measure.restrict_restrict hSm,
          Set.inter_eq_self_of_subset_left hSsub]⟩
    have hsplit : ∫ x in Ω, expChar (-κ.val) x * hfn x =
        (∫ x in B, expChar (-κ.val) x) - ∫ x in l₀ +ᵥ B, expChar (-κ.val) x := by
      simp_rw [hfn, Pi.sub_apply, mul_sub]
      rw [integral_sub (hint_ind B hB_meas hB_sub).1 (hint_ind _ hlB_meas hlB_sub).1,
        (hint_ind B hB_meas hB_sub).2, (hint_ind _ hlB_meas hlB_sub).2]
    have hshift_eq : ∫ x in l₀ +ᵥ B, expChar (-κ.val) x = ∫ x in B, expChar (-κ.val) x := by
      rw [show (l₀ +ᵥ B : Set _) = (l₀ : EuclideanSpace ℝ (Fin d)) +ᵥ B from rfl,
        vadd_eq_image_add (l₀ : EuclideanSpace ℝ (Fin d)) B,
        (measurePreserving_add_left volume (l₀ : EuclideanSpace ℝ (Fin d))).setIntegral_image_emb
          (measurableEmbedding_addLeft _) (expChar (-κ.val)) B]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        expChar_dual_periodic ((ZLattice.dual L).neg_mem κ.property) l₀ x)
    rw [hsplit, hshift_eq, sub_self, smul_zero]
  have hh_zero : hLp = 0 := by
    have hbot := Submodule.topologicalClosure_eq_top_iff.mp hspec.dense_span
    rwa [hbot, Submodule.mem_bot] at hh_orth
  have hh_ae0 : hfn =ᵐ[μ] 0 :=
    hh_memLp.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hh_zero).trans (Lp.coeFn_zero ℂ 2 μ))
  have hμB_zero : μ B = 0 := by
    refine measure_mono_null (fun x hxB ↦ ?_) (ae_iff.mp hh_ae0)
    have hxnot : x ∉ l₀ +ᵥ B := Set.disjoint_left.mp hB_disj hxB
    simp [hfn, hxB, hxnot]
  have hμB_ne : μ B ≠ 0 := by
    dsimp only [μ]
    rw [smul_apply, Measure.restrict_apply hB_meas, Set.inter_eq_self_of_subset_left hB_sub,
      smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hfin.ne) hy₀_pos.ne'
  exact hμB_ne hμB_zero
/-- **Fuglede's Lattice Duality (Converse Direction)**: if $\Omega \subseteq \mathbb{R}^d$ is
null-measurable and $(\mu_\Omega, L^\vee)$ is a spectral pair for a full lattice $L$, then $\Omega$
is an additive fundamental domain of $L$. -/
theorem isAddFundamentalDomain_of_isSpectralPair_dual
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet Ω volume)
    (hspec : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
      (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) :
    IsAddFundamentalDomain L Ω volume := by
  obtain ⟨Ω₀, -, hΩ₀_meas, hΩ₀_ae⟩ := hmeas.exists_measurable_subset_ae_eq
  have hspec₀ : IsSpectralPair ((volume Ω₀)⁻¹ • volume.restrict Ω₀)
      (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) := by
    rwa [measure_congr hΩ₀_ae, Measure.restrict_congr_set hΩ₀_ae]
  let μ₀ := (volume Ω₀)⁻¹ • volume.restrict Ω₀
  have : IsProbabilityMeasure μ₀ := hspec₀.isProbabilityMeasure
  obtain ⟨hpos₀, hfin₀⟩ := volume_pos_and_lt_top_of_isProbabilityMeasure_normalized this
  have hdisj₀ := pairwise_aedisjoint_of_isSpectralPair_dual hΩ₀_meas hpos₀ hfin₀ hspec₀
  have hae_sum := (orthonormal_expCharLp_dual_iff_of_measurableSet hΩ₀_meas hpos₀ hfin₀).mp
    hspec₀.orthonormal
  have hc_pos : 0 < ENNReal.ofReal (volume.real Ω₀ / ZLattice.covolume L volume) :=
    ENNReal.ofReal_pos.mpr
      (div_pos (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne) (ZLattice.covolume_pos L volume))
  have hfund₀ : IsAddFundamentalDomain L Ω₀ volume := by
    refine ⟨hΩ₀_meas.nullMeasurableSet, ?_, hdisj₀⟩
    filter_upwards [hae_sum] with x hx; by_contra hno; push Not at hno
    have hzero :
        (∑' l : L, Ω₀.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (x + (l : EuclideanSpace ℝ (Fin d)))) = 0 := by
      refine (tsum_congr fun l ↦ Set.indicator_of_notMem (fun hm ↦ hno l ?_) _).trans tsum_zero
      change (l : EuclideanSpace ℝ (Fin d)) + x ∈ Ω₀; rwa [add_comm]
    rw [hzero] at hx; exact hc_pos.ne hx
  exact isAddFundamentalDomain_congr_ae hfund₀ hΩ₀_ae
/-- **Fuglede's Lattice Duality Theorem (Unshifted Dual)**: for null-measurable
$\Omega \subseteq \mathbb{R}^d$ and full lattice $L$, $(\mu_\Omega, L^\vee)$ is a spectral pair iff
$\Omega$ is an additive fundamental domain of $L$. -/
theorem isSpectralPair_dual_iff_isAddFundamentalDomain
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet Ω volume) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
        (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) ↔
      IsAddFundamentalDomain L Ω volume :=
  ⟨isAddFundamentalDomain_of_isSpectralPair_dual hmeas, IsAddFundamentalDomain.isSpectralPair_dual⟩
/-- **Fuglede's Lattice Duality Theorem**: for null-measurable $\Omega \subseteq \mathbb{R}^d$,
full lattice $L$, and shift $a \in \mathbb{R}^d$, $(\mu_\Omega, a + L^\vee)$ is a spectral pair iff
$\Omega$ is an additive fundamental domain of $L$. -/
theorem isSpectralPair_vadd_dual_iff_isAddFundamentalDomain
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet Ω volume)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
        (a +ᵥ (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) ↔
      IsAddFundamentalDomain L Ω volume := by
  refine ⟨fun h ↦ isAddFundamentalDomain_of_isSpectralPair_dual hmeas ?_,
    fun h ↦ h.isSpectralPair_vadd_dual a⟩
  have hshift := h.image_add_left (-a)
  rwa [vadd_eq_image_add a, ← Set.image_comp,
    show ((-a) + ·) ∘ (a + ·) = (id : EuclideanSpace ℝ (Fin d) → _) by
      ext x; simp [neg_add_cancel_left], Set.image_id] at hshift
/-- Borel-set lattice-tile form of **Fuglede's Lattice Duality Theorem**. -/
theorem isSpectralPair_vadd_dual_iff_isLatticeTile
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
        (a +ᵥ (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) ↔ IsLatticeTile L Ω := by
  rw [isSpectralPair_vadd_dual_iff_isAddFundamentalDomain hmeas.nullMeasurableSet a,
    isLatticeTile_iff_measurableSet_isAddFundamentalDomain]
  exact ⟨fun h ↦ ⟨hmeas, h⟩, fun h ↦ h.2⟩
/-- `HasLebesgueSpectrum` form of **Fuglede's Lattice Duality Theorem**. -/
theorem hasLebesgueSpectrum_vadd_dual_iff_isAddFundamentalDomain
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (a : EuclideanSpace ℝ (Fin d)) :
    HasLebesgueSpectrum Ω (a +ᵥ (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d)))) ↔
      IsAddFundamentalDomain L Ω volume := by
  rw [hasLebesgueSpectrum_iff_isSpectralPair]
  refine ⟨fun ⟨_, _, _, h⟩ ↦
      (isSpectralPair_vadd_dual_iff_isAddFundamentalDomain hmeas.nullMeasurableSet a).mp h,
    fun h ↦ ?_⟩
  obtain ⟨hpos, hfin⟩ := volume_pos_and_lt_top_of_isAddFundamentalDomain h
  exact ⟨hmeas, hpos, hfin, h.isSpectralPair_vadd_dual a⟩
/-- Any Borel set admitting a shifted dual-lattice spectrum $a + L^\vee$ is a translational tile. -/
theorem isTranslationalTile_of_isSpectralPair_vadd_dual
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    {a : EuclideanSpace ℝ (Fin d)}
    (h : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω)
      (a +ᵥ (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))))) : IsTranslationalTile Ω :=
  ((isSpectralPair_vadd_dual_iff_isLatticeTile hmeas a).mp h).isTranslationalTile
end LatticeDuality

/-! ### 4. Central symmetry of spectral convex bodies and polytopes -/

section SymmetryPillars
/-- Every convex subset of positive Haar measure in a finite-dimensional real normed space has
nonempty interior (since its frontier has Haar measure zero). -/
theorem nonempty_interior_of_convex_of_volume_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E}
    (hconv : Convex ℝ Ω) (hpos : 0 < volume Ω) : (interior Ω).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hpos.ne' (measure_mono_null (by rw [frontier, hemp, Set.sdiff_empty]; exact subset_closure)
    (hconv.addHaar_frontier volume))
/-- Every convex spectral set in $\mathbb{R}^d$ has nonempty interior. -/
theorem IsSpectralSet.nonempty_interior_of_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hspec : IsSpectralSet Ω) (hconv : Convex ℝ Ω) :
    (interior Ω).Nonempty :=
  nonempty_interior_of_convex_of_volume_pos hconv hspec.volume_pos
/-- **Kolountzakis's Theorem** (M. Kolountzakis, *Illinois J. Math.* **44** (2000), no. 3,
542–550, Theorem 1; M. Kolountzakis and M. Papadimitrakis, *Illinois J. Math.* **46** (2002),
no. 4, 1227–1232): every convex body $\Omega \subseteq \mathbb{R}^d$ that is a spectral set is
centrally symmetric. -/
theorem kolountzakis_isCentrallySymmetric_of_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hspec : IsSpectralSet Ω) : PaperLib.Convex.IsCentrallySymmetric Ω :=
  PaperLib.MeasureTheory.kolountzakis_isCentrallySymmetric_of_isSpectralSet
    hconv hcomp hint hspec
/-- **Greenfeld–Lev Facet Symmetry Theorem** (R. Greenfeld and N. Lev, *Anal. PDE* **10** (2017),
no. 6, 1497–1538, Theorem 4.1): if $\Omega \subseteq \mathbb{R}^d$ is a centrally symmetric convex
polytope with nonempty interior that is a spectral set, then every facet $F$ of $\Omega$ is
centrally symmetric. -/
theorem greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpoly : Convex.IsPolytope Ω) (hint : (interior Ω).Nonempty)
    (hsym : PaperLib.Convex.IsCentrallySymmetric Ω) (hspec : IsSpectralSet Ω)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Convex.IsFacet Ω F) :
    PaperLib.Convex.IsCentrallySymmetric F :=
  PaperLib.MeasureTheory.greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet
    hpoly hint hsym hspec hF
/-- Every compact convex spectral set in $\mathbb{R}^d$ is centrally symmetric. -/
theorem isCentrallySymmetric_of_convex_isCompact_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hspec : IsSpectralSet Ω) :
    PaperLib.Convex.IsCentrallySymmetric Ω :=
  kolountzakis_isCentrallySymmetric_of_isSpectralSet hconv hcomp
    (hspec.nonempty_interior_of_convex hconv) hspec
/-- Every spectral convex polytope $\Omega \subseteq \mathbb{R}^d$ is centrally symmetric and has
centrally symmetric facets. -/
theorem isCentrallySymmetric_and_facets_of_isPolytope_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpoly : Convex.IsPolytope Ω) (hspec : IsSpectralSet Ω) :
    PaperLib.Convex.IsCentrallySymmetric Ω ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin d)),
        Convex.IsFacet Ω F → PaperLib.Convex.IsCentrallySymmetric F := by
  have hint : (interior Ω).Nonempty := hspec.nonempty_interior_of_convex hpoly.convex
  have hsym : PaperLib.Convex.IsCentrallySymmetric Ω :=
    kolountzakis_isCentrallySymmetric_of_isSpectralSet hpoly.convex hpoly.isCompact hint hspec
  exact ⟨hsym, fun F hF ↦
    greenfeld_lev_facets_centrallySymmetric_of_isSpectralSet hpoly hint hsym hspec hF⟩
end SymmetryPillars

/-! ### 5. Unconditional low-dimensional base cases and sharpness witnesses -/

section BaseCaseAndSharpness
/-- **Unconditional Base Case ($d \le 1$, Body Symmetry)**: in dimension $d \le 1$, every nonempty
compact convex subset $\Omega \subseteq \mathbb{R}^d$ is centrally symmetric. -/
theorem isCentrallySymmetric_of_le_one {d : ℕ} (hd : d ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hne : Ω.Nonempty) :
    PaperLib.Convex.IsCentrallySymmetric Ω := by
  interval_cases d
  · obtain ⟨x₀, hx₀⟩ := hne
    exact PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨x₀, fun x _ ↦ by
      rw [Subsingleton.elim (2 • x₀ - x) x₀]; exact hx₀⟩
  · let proj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let S : Set ℝ := proj '' Ω
    have hS_cpt : IsCompact S := hcomp.image (PiLp.continuous_apply 2 _ 0)
    have ha : sInf S ∈ S := hS_cpt.isClosed.csInf_mem (hne.image proj) hS_cpt.bddBelow
    have hb : sSup S ∈ S := hS_cpt.isClosed.csSup_mem (hne.image proj) hS_cpt.bddAbove
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (sInf S + sSup S) / 2)
    refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨c, fun x hx ↦ ?_⟩
    have hxS : x 0 ∈ S := ⟨x, hx, rfl⟩
    have hax : sInf S ≤ x 0 := csInf_le hS_cpt.bddBelow hxS
    have hxb : x 0 ≤ sSup S := le_csSup hS_cpt.bddAbove hxS
    have hrefl : sInf S + sSup S - x 0 ∈ S :=
      (convex_iff_ordConnected.mp (hconv.linear_image proj)).out ha hb ⟨by linarith, by linarith⟩
    obtain ⟨y, hyΩ, hy0⟩ := hrefl
    have hyeq : 2 • c - x = y := by
      ext i; fin_cases i; rw [two_smul, PiLp.sub_apply, PiLp.add_apply]
      change (sInf S + sSup S) / 2 + (sInf S + sSup S) / 2 - x 0 = y 0
      change y 0 = sInf S + sSup S - x 0 at hy0; linarith
    rwa [hyeq]
/-- **Unconditional Base Case ($d \le 1$, Facet Symmetry)**: in dimension $d \le 1$, every facet
$F$ of any subset $\Omega \subseteq \mathbb{R}^d$ is a singleton and hence centrally symmetric. -/
theorem isCentrallySymmetric_of_isFacet_of_le_one {d : ℕ} (hd : d ≤ 1)
    {Ω F : Set (EuclideanSpace ℝ (Fin d))} (hF : Convex.IsFacet Ω F) :
    PaperLib.Convex.IsCentrallySymmetric F := by
  have hle : Module.finrank ℝ (vectorSpan ℝ Ω) ≤ d := by
    simpa using Submodule.finrank_le (vectorSpan ℝ Ω)
  have hdim0 : Convex.affineDim F = 0 := by
    rw [Convex.affineDim_def]; linarith [hF.finrank_vectorSpan]
  have hsub : F.Subsingleton := Convex.affineDim_eq_zero_iff_subsingleton.mp hdim0
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  exact PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨x₀, fun x hx ↦ by
    rw [hsub hx hx₀, two_smul, add_sub_cancel_right]; exact hx₀⟩
/-- **Unconditional Base Case ($d \le 1$, Combined)**: in dimension $d \le 1$, every nonempty
compact convex set $\Omega \subseteq \mathbb{R}^d$ and all of its facets are centrally symmetric. -/
theorem isCentrallySymmetric_and_facets_of_le_one {d : ℕ} (hd : d ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hne : Ω.Nonempty) :
    PaperLib.Convex.IsCentrallySymmetric Ω ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin d)),
        Convex.IsFacet Ω F → PaperLib.Convex.IsCentrallySymmetric F :=
  ⟨isCentrallySymmetric_of_le_one hd hconv hcomp hne,
    fun _ hF ↦ isCentrallySymmetric_of_isFacet_of_le_one hd hF⟩
/-- The half-open unit interval $[0, 1) \subset \mathbb{R}^1$ (`unitCubeIco 1`) is not centrally
symmetric. -/
theorem not_isCentrallySymmetric_unitCubeIco_one :
    ¬ PaperLib.Convex.IsCentrallySymmetric (unitCubeIco 1) := by
  intro hsym; obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hsym
  have hc2 := mem_unitCubeIco_iff.mp (hc 0 (fun _ ↦ ⟨le_rfl, zero_lt_one⟩)) 0
  rw [sub_zero, two_smul, PiLp.add_apply, Set.mem_Ico] at hc2
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 * c 0 + 1) / 2)
  have hx : x ∈ unitCubeIco 1 := fun i ↦ by
    fin_cases i; change (2 * c 0 + 1) / 2 ∈ Set.Ico (0 : ℝ) 1
    exact ⟨by linarith [hc2.1], by linarith [hc2.2]⟩
  have hcx := mem_unitCubeIco_iff.mp (hc x hx) 0
  rw [two_smul, PiLp.sub_apply, PiLp.add_apply, Set.mem_Ico] at hcx
  change 0 ≤ c 0 + c 0 - (2 * c 0 + 1) / 2 ∧ _ at hcx; linarith [hc2.2, hcx.1]
/-- **Sharpness of Compactness in Kolountzakis's Theorem**: `unitCubeIco 1` ($[0, 1)$ in
$\mathbb{R}^1$) is convex, bounded, spectral, and has nonempty interior, yet is not centrally
symmetric. -/
theorem unitCubeIco_one_spectral_not_centrallySymmetric :
    Convex ℝ (unitCubeIco 1) ∧ Bornology.IsBounded (unitCubeIco 1) ∧
      (interior (unitCubeIco 1)).Nonempty ∧ IsSpectralSet (unitCubeIco 1) ∧
      ¬ PaperLib.Convex.IsCentrallySymmetric (unitCubeIco 1) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ convex_Ico (0 : ℝ) 1 (hx i) (hy i) ha hb hab, ?_, ?_,
    isSpectralSet_unitCubeIco 1, not_isCentrallySymmetric_unitCubeIco_one⟩
  · refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hx0 := mem_unitCubeIco_iff.mp hx 0; rw [Set.mem_Ico] at hx0
    exact Real.sqrt_le_one.mpr (by nlinarith [hx0.1, hx0.2])
  · let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 4)) fun y hy ↦ ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hy0 : |y 0 - 1 / 2| ≤ ‖y - p‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, p] using PiLp.norm_apply_le (y - p) 0
    have habs := abs_lt.mp (hy0.trans_lt hy)
    rw [mem_unitCubeIco_iff]; intro i; fin_cases i
    simp only [Fin.zero_eta, Set.mem_Ico]; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
private def octahedronVertices : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image (fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)) ∪
    Finset.univ.image (fun i : Fin 3 ↦ -EuclideanSpace.single i (1 : ℝ))
/-- The regular cross-polytope (octahedron) $\mathrm{conv}\{\pm e_0, \pm e_1, \pm e_2\}$ in
$\mathbb{R}^3$. -/
def octahedron3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (octahedronVertices : Set (EuclideanSpace ℝ (Fin 3)))
private lemma octahedron3_def :
    octahedron3 = convexHull ℝ (octahedronVertices : Set (EuclideanSpace ℝ (Fin 3))) := rfl
/-- The positive-orthant triangular facet $\mathrm{conv}\{e_0, e_1, e_2\}$ of `octahedron3`. -/
@[expose] def octahedronPosFacet : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ),
    EuclideanSpace.single 2 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 3)))
theorem octahedronPosFacet_def :
    octahedronPosFacet = convexHull ℝ ({EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 2 (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 3))) := rfl
/-- `octahedron3` is a convex polytope. -/
theorem isPolytope_octahedron3 : Convex.IsPolytope octahedron3 := ⟨octahedronVertices, rfl⟩
private lemma abs_sum_le_one_of_mem_octahedron3 {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ octahedron3) : |y 0| + |y 1| + |y 2| ≤ 1 :=
  convexHull_min (s := (octahedronVertices : Set (EuclideanSpace ℝ (Fin 3))))
    (t := {z | |z 0| + |z 1| + |z 2| ≤ 1})
    (fun s hs ↦ by
      simp only [Finset.mem_coe, octahedronVertices, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hs
      rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        { fin_cases i <;> simp [Set.mem_ofPred_eq, PiLp.neg_apply] })
    (fun x hx z hz a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hz ⊢
      have htri : ∀ i : Fin 3, |a * x i + b * z i| ≤ a * |x i| + b * |z i| := fun i ↦
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      linarith [htri 0, htri 1, htri 2, mul_le_mul_of_nonneg_left hx ha,
        mul_le_mul_of_nonneg_left hz hb]) hy
/-- `octahedron3` has nonempty interior (containing the origin). -/
theorem nonempty_interior_octahedron3 : (interior octahedron3).Nonempty := by
  have hconv : Convex ℝ octahedron3 := convex_convexHull ℝ _
  have he0_pos : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ octahedron3 :=
    subset_convexHull ℝ _ (by simp [octahedronVertices])
  have he0_neg : -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ octahedron3 :=
    subset_convexHull ℝ _ (by simp [octahedronVertices])
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ octahedron3 := by
    simpa [smul_neg, add_neg_cancel] using hconv he0_pos he0_neg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 3)) fun x hx ↦ ?_)⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hcoord : ∀ i : Fin 3, |x i| ≤ 1 / 3 := fun i ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans hx
  let s : ℝ := |x 0| + |x 1| + |x 2|
  by_cases hs0 : s = 0
  · have hsum0 : ∑ i : Fin 3, |x i| = 0 := by simpa [s, Fin.sum_univ_three, add_assoc] using hs0
    have hx0 : x = 0 := by
      ext i
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (x j)).mp
        hsum0 i (Finset.mem_univ i))
    rwa [hx0]
  · have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; positivity) (Ne.symm hs0)
    have hs_le : s ≤ 1 := by dsimp only [s]; linarith [hcoord 0, hcoord 1, hcoord 2]
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if 0 ≤ x i then EuclideanSpace.single i 1 else -EuclideanSpace.single i 1
    have hv_mem : ∀ i : Fin 3, v i ∈ octahedron3 := fun i ↦ by
      dsimp only [v]; split_ifs <;> exact subset_convexHull ℝ _ (by simp [octahedronVertices])
    let z : EuclideanSpace ℝ (Fin 3) := ∑ k : Fin 3, (|x k| / s) • v k
    have hz_mem : z ∈ octahedron3 := hconv.sum_mem
      (fun k _ ↦ div_nonneg (abs_nonneg _) hs_pos.le)
      (by rw [Fin.sum_univ_three, ← add_div, ← add_div]; exact div_self hs0) (fun k _ ↦ hv_mem k)
    have hxz : s • z + (1 - s) • (0 : EuclideanSpace ℝ (Fin 3)) = x := by
      ext i; dsimp only [z]
      simp only [smul_zero, add_zero, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hd : ∀ k : Fin 3, s * (|x k| / s * v k i) = |x k| * v k i := fun k ↦ by
        rw [← mul_assoc, mul_div_cancel₀ _ hs0]
      have hv_i : ∀ k : Fin 3, |x k| * v k i = if i = k then x k else 0 := fun k ↦ by
        dsimp only [v]; by_cases hk : 0 ≤ x k
        · by_cases hik : i = k <;> simp [hk, hik, abs_of_nonneg hk]
        · push Not at hk
          by_cases hik : i = k <;> simp [hk.not_ge, hik, PiLp.neg_apply, abs_of_neg hk]
      rw [mul_add, mul_add, hd 0, hd 1, hd 2, hv_i 0, hv_i 1, hv_i 2]; fin_cases i <;> simp
    rw [← hxz]; exact hconv hz_mem h0_mem hs_pos.le (sub_nonneg.mpr hs_le) (add_sub_cancel s 1)
/-- `octahedron3` is centrally symmetric (about the origin). -/
theorem isCentrallySymmetric_octahedron3 : PaperLib.Convex.IsCentrallySymmetric octahedron3 := by
  refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨0, fun x hx ↦ ?_⟩
  simp only [smul_zero, zero_sub]
  have hneg : (-LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) '' octahedron3 ⊆ octahedron3 := by
    rw [octahedron3_def, LinearMap.image_convexHull]; refine convexHull_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    simp only [LinearMap.neg_apply, LinearMap.id_apply, Finset.mem_coe, octahedronVertices,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (neg_neg _).symm⟩
  exact hneg ⟨x, hx, rfl⟩
/-- `octahedronPosFacet` is a facet of `octahedron3`. -/
theorem isFacet_octahedron3_octahedronPosFacet :
    Convex.IsFacet octahedron3 octahedronPosFacet := by
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h00 : u 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    change (1 : ℝ) = 0 at h00; norm_num at h00
  have hinner_u : ∀ x : EuclideanSpace ℝ (Fin 3), ⟪x, u⟫_ℝ = x 0 + x 1 + x 2 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change 1 * x 0 + 1 * x 1 + 1 * x 2 = x 0 + x 1 + x 2; ring
  have hface_eq : octahedronPosFacet = Convex.supportFaceSet octahedron3 u := by
    have hle1 : ∀ y ∈ octahedron3, ⟪y, u⟫_ℝ ≤ 1 := fun y hy ↦ by
      rw [hinner_u]; linarith [abs_sum_le_one_of_mem_octahedron3 hy, le_abs_self (y 0),
        le_abs_self (y 1), le_abs_self (y 2)]
    refine Set.Subset.antisymm ?_ ?_
    · have hsub_oct : octahedronPosFacet ⊆ octahedron3 :=
        convexHull_mono (by rintro _ (rfl | rfl | rfl) <;> simp [octahedronVertices])
      have hge1 : ∀ x ∈ octahedronPosFacet, 1 ≤ ⟪x, u⟫_ℝ := fun x hx ↦
        convexHull_min (s := {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1}) (t := {z | 1 ≤ ⟪z, u⟫_ℝ})
          (fun s hs ↦ by rcases hs with rfl | rfl | rfl <;> simp [Set.mem_ofPred_eq, hinner_u])
          (by convert (convex_Ici (1 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap using 1
              ext z; simp [real_inner_comm]) hx
      exact fun x hx ↦ ⟨hsub_oct hx, fun y hy ↦ (hle1 y hy).trans (hge1 x hx)⟩
    · rintro x ⟨hx_oct, hxmax⟩
      have hge1 : 1 ≤ x 0 + x 1 + x 2 := by
        simpa [hinner_u] using hxmax (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (subset_convexHull ℝ _ (by simp [octahedronVertices]))
      have habs := abs_sum_le_one_of_mem_octahedron3 hx_oct
      have hx0 : 0 ≤ x 0 := by linarith [le_abs_self (x 1), le_abs_self (x 2), neg_le_abs (x 0)]
      have hx1 : 0 ≤ x 1 := by linarith [le_abs_self (x 0), le_abs_self (x 2), neg_le_abs (x 1)]
      have hx2 : 0 ≤ x 2 := by linarith [le_abs_self (x 0), le_abs_self (x 1), neg_le_abs (x 2)]
      have hsum1 : x 0 + x 1 + x 2 = 1 := by
        linarith [le_abs_self (x 0), le_abs_self (x 1), le_abs_self (x 2)]
      have hx_eq : ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) = x := by
        ext j; simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        fin_cases j <;> simp
      rw [← hx_eq]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ by fin_cases i <;> assumption)
        (by rw [Fin.sum_univ_three]; exact hsum1) (fun i _ ↦ ?_)
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  refine ⟨hface_eq ▸ Convex.isFace_supportFaceSet octahedron3 u,
    ⟨EuclideanSpace.single 0 1, subset_convexHull ℝ _ (by simp)⟩, ?_⟩
  have hspan_oct : vectorSpan ℝ octahedron3 = ⊤ := by
    obtain ⟨p, hp⟩ := nonempty_interior_octahedron3
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp; rw [eq_top_iff]; intro v _
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : p + t • v ∈ octahedron3 := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ octahedron3 := by
      simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
    simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ octahedron3).smul_mem t⁻¹ hsub
  have hspan_fac : vectorSpan ℝ octahedronPosFacet = (ℝ ∙ u)ᗮ := by
    rw [octahedronPosFacet_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    let T : Set (EuclideanSpace ℝ (Fin 3)) :=
      {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1}
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪a - b, u⟫_ℝ = 0; rw [inner_sub_left]
      have ha1 : ⟪a, u⟫_ℝ = 1 := by rcases ha with rfl | rfl | rfl <;> simp [hinner_u]
      have hb1 : ⟪b, u⟫_ℝ = 1 := by rcases hb with rfl | rfl | rfl <;> simp [hinner_u]
      rw [ha1, hb1, sub_self]
    · intro w hw
      have hw0 : w 0 + w 1 + w 2 = 0 := by
        rw [← hinner_u, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw]
      have hw_eq : w = w 1 • (EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1) +
          w 2 • (EuclideanSpace.single 2 1 - EuclideanSpace.single 0 1) := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        fin_cases i
        · simp; linarith
        · simp
        · simp
      rw [hw_eq]
      exact (vectorSpan ℝ T).add_mem
        ((vectorSpan ℝ T).smul_mem _ (vsub_mem_vectorSpan ℝ (by simp [T]) (by simp [T])))
        ((vectorSpan ℝ T).smul_mem _ (vsub_mem_vectorSpan ℝ (by simp [T]) (by simp [T])))
  rw [hspan_oct, finrank_top, hspan_fac]
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_span_singleton hu_ne] at horth
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  omega
/-- **Sharpness of Spectrality in the Greenfeld–Lev Theorem**: the triangular facet
`octahedronPosFacet` of `octahedron3` is not centrally symmetric. -/
theorem not_isCentrallySymmetric_octahedronPosFacet :
    ¬ PaperLib.Convex.IsCentrallySymmetric octahedronPosFacet := by
  intro hsym; obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp hsym
  have hprop : ∀ y ∈ octahedronPosFacet, (∀ i : Fin 3, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 :=
    fun y hy ↦ convexHull_min
      (s := {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 1, EuclideanSpace.single 2 1})
      (t := {z : EuclideanSpace ℝ (Fin 3) | (∀ i : Fin 3, 0 ≤ z i) ∧ z 0 + z 1 + z 2 = 1})
      (fun s hs ↦ by
        rcases hs with rfl | rfl | rfl <;> exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩)
      (fun x hx z hz a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hz ⊢
        refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hz.1 i)), ?_⟩
        calc a * x 0 + b * z 0 + (a * x 1 + b * z 1) + (a * x 2 + b * z 2)
            = a * (x 0 + x 1 + x 2) + b * (z 0 + z 1 + z 2) := by ring
          _ = 1 := by rw [hx.2, hz.2, mul_one, mul_one, hab]) hy
  have h0 := hprop _ (hc (EuclideanSpace.single 0 1) (subset_convexHull ℝ _ (by simp)))
  have h1 := hprop _ (hc (EuclideanSpace.single 1 1) (subset_convexHull ℝ _ (by simp)))
  have h2 := hprop _ (hc (EuclideanSpace.single 2 1) (subset_convexHull ℝ _ (by simp)))
  have hc0 : 0 ≤ c 0 + c 0 - 1 := by simpa [two_smul, PiLp.sub_apply, PiLp.add_apply] using h0.1 0
  have hc1 : 0 ≤ c 1 + c 1 - 1 := by simpa [two_smul, PiLp.sub_apply, PiLp.add_apply] using h1.1 1
  have hc2 : 0 ≤ c 2 + c 2 - 1 := by simpa [two_smul, PiLp.sub_apply, PiLp.add_apply] using h2.1 2
  have hsum : (c 0 + c 0 - 1) + (c 1 + c 1) + (c 2 + c 2) = 1 := by
    simpa [two_smul, PiLp.sub_apply, PiLp.add_apply] using h0.2
  linarith
/-- The standard integer lattice $\mathbb{Z}^d \le \mathbb{R}^d$ realized as a `Submodule ℤ` of
`EuclideanSpace ℝ (Fin d)` via the standard orthonormal basis. -/
@[expose] def stdLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))
theorem stdLattice_def (d : ℕ) :
    stdLattice d = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) := rfl
instance instDiscreteTopologyStdLattice (d : ℕ) : DiscreteTopology (stdLattice d) := by
  unfold stdLattice; infer_instance
instance instIsZLatticeStdLattice (d : ℕ) : IsZLattice ℝ (stdLattice d) := by
  unfold stdLattice; infer_instance
@[simp] theorem dual_stdLattice (d : ℕ) : ZLattice.dual (stdLattice d) = stdLattice d := by
  rw [stdLattice_def, ZLattice.dual_span_orthonormalBasis]
private lemma coe_stdLattice (d : ℕ) :
    (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) = Set.range (zLatticeVec (d := d)) := by
  ext x; rw [SetLike.mem_coe, stdLattice_def, ← OrthonormalBasis.coe_toBasis,
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Set.mem_range]
  refine ⟨fun h ↦ ⟨fun i ↦ (h i).choose, ?_⟩,
    fun ⟨k, hk⟩ i ↦ ⟨k i, by rw [← hk]; simp [zLatticeVec_apply]⟩⟩
  ext i; simp only [zLatticeVec_apply]; exact (h i).choose_spec
private lemma toAddSubgroup_stdLattice (d : ℕ) : (stdLattice d).toAddSubgroup = zLattice d := by
  ext x; change x ∈ (stdLattice d : Set _) ↔ x ∈ (zLattice d : Set _)
  rw [coe_stdLattice, zLattice_def]
/-- The half-open unit cube $[0, 1)^d$ is a lattice tile for `stdLattice d`. -/
theorem isLatticeTile_unitCubeIco (d : ℕ) : IsLatticeTile (stdLattice d) (unitCubeIco d) := by
  rw [isLatticeTile_iff_measurableSet_isAddFundamentalDomain]
  refine ⟨measurableSet_unitCubeIco d, ?_⟩
  have hfund := isAddFundamentalDomain_unitCubeIco d; rwa [← toAddSubgroup_stdLattice] at hfund
/-- **Sharpness of Completeness in Fuglede's Lattice Duality ($2^d$-Tiling Witness)**: on
$2[0, 1)^d$, the characters of `stdLattice d` are orthonormal in $L^2(\mu_{2[0,1)^d})$. -/
theorem orthonormal_expCharLp_two_smul_unitCubeIco_stdLattice (d : ℕ) :
    have hpos : 0 < volume ((2 : ℝ) • unitCubeIco d) := by
      rw [Measure.addHaar_smul, volume_unitCubeIco]; positivity
    have hfin : volume ((2 : ℝ) • unitCubeIco d) < ⊤ := by
      rw [Measure.addHaar_smul, volume_unitCubeIco]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top
    have : IsProbabilityMeasure
        ((volume ((2 : ℝ) • unitCubeIco d))⁻¹ • volume.restrict ((2 : ℝ) • unitCubeIco d)) :=
      isProbabilityMeasure_normalized_restrict hpos hfin
    Orthonormal ℂ
      (fun κ : (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ↦
        expCharLp ((volume ((2 : ℝ) • unitCubeIco d))⁻¹ •
          volume.restrict ((2 : ℝ) • unitCubeIco d)) κ.val) := by
  have hset : (2 : ℝ) • unitCubeIco d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2} := by
    ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero' ℝ), mem_unitCubeIco_iff,
      PiLp.smul_apply, smul_eq_mul, Set.mem_Ico, Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let μ := (volume ((2 : ℝ) • unitCubeIco d))⁻¹ • volume.restrict ((2 : ℝ) • unitCubeIco d)
  have hpos : 0 < volume ((2 : ℝ) • unitCubeIco d) := by
    rw [Measure.addHaar_smul, volume_unitCubeIco]; positivity
  have hfin : volume ((2 : ℝ) • unitCubeIco d) < ⊤ := by
    rw [Measure.addHaar_smul, volume_unitCubeIco]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  dsimp only; rw [orthonormal_expCharLp_iff μ]; intro l₁ hl₁ l₂ hl₂ hne
  obtain ⟨k, hk⟩ : l₂ - l₁ ∈ Set.range (zLatticeVec (d := d)) := by
    rw [← coe_stdLattice]; exact (stdLattice d).sub_mem hl₂ hl₁
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra hall; push Not at hall
    have hk0 : zLatticeVec k = 0 := by ext i; simp [zLatticeVec_apply, hall i]
    exact hne (sub_eq_zero.mp (hk.symm.trans hk0)).symm
  dsimp only [μ]
  rw [fourierMeasure_smul, hset, fourierMeasure_restrict_pi_Ico (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ by norm_num), ← hk]
  suffices hzero : (∫ t in (0 : ℝ)..2,
      Complex.exp (-(2 * Real.pi * (zLatticeVec k i₀) * t : ℝ) * Complex.I)) = 0 by
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
  rw [zLatticeVec_apply]
  let c : ℂ := -(2 * Real.pi * (k i₀ : ℝ) : ℝ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hi₀))))
    Complex.I_ne_zero
  have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * (k i₀ : ℝ) * t : ℝ) * Complex.I :=
    fun t ↦ by dsimp only [c]; push_cast; ring
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
      (Complex.exp (-(2 * Real.pi * (k i₀ : ℝ) * t : ℝ) * Complex.I)) t := fun t _ ↦ by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa [mul_one, mul_div_cancel_right₀ _ hc, harg t] using h1.cexp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 2)]
  have hexp2 : Complex.exp (c * ((2 : ℝ) : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-(2 * k i₀), by dsimp only [c]; push_cast; ring⟩
  have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [hexp2, hexp0, sub_self]
/-- **Sharpness of Completeness in Fuglede's Lattice Duality**: for $d \ge 1$, the doubled cube
$2[0, 1)^d$ does not form a spectral pair with `stdLattice d`. -/
theorem not_isSpectralPair_two_smul_unitCubeIco_stdLattice (d : ℕ) [NeZero d] :
    ¬ IsSpectralPair
      ((volume ((2 : ℝ) • unitCubeIco d))⁻¹ • volume.restrict ((2 : ℝ) • unitCubeIco d))
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro hspec
  have hmeas : NullMeasurableSet ((2 : ℝ) • unitCubeIco d) volume := by
    rw [show (2 : ℝ) • unitCubeIco d = (fun x : EuclideanSpace ℝ (Fin d) ↦ (2⁻¹ : ℝ) • x) ⁻¹'
        unitCubeIco d by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero' ℝ)]]
    exact ((measurableSet_unitCubeIco d).preimage (by fun_prop)).nullMeasurableSet
  rw [← dual_stdLattice d] at hspec
  have hfund := isAddFundamentalDomain_of_isSpectralPair_dual hmeas hspec
  obtain ⟨_, _, _⟩ := lattice_instances (stdLattice d)
  have hvol_eq := hfund.measure_eq (isLatticeTile_unitCubeIco d).isAddFundamentalDomain
  rw [Measure.addHaar_smul, volume_unitCubeIco, mul_one,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by simp,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d)] at hvol_eq
  have hgt : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (NeZero.ne d)
  have henn : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
  exact henn.ne hvol_eq.symm
end BaseCaseAndSharpness
end MeasureTheory
