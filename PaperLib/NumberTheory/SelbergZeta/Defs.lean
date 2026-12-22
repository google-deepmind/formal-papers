module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Cocompact Torsion-Free Fuchsian Groups, Primitive Geodesics, and Selberg Zeta Functions

This module establishes the foundational definitions and properties under standard Lean axioms
for compact hyperbolic Riemann surfaces `Γ \ ℍ`, their primitive closed geodesics, norms,
canonical Selberg zeta Euler products, uniqueness of entire continuation, and sharpness
counterexamples.

## Main declarations

- **Cocompact torsion-free Fuchsian groups**: `TauCeti.Fuchsian.IsCocompactTorsionFree`,
  `TauCeti.Fuchsian.instIsCocompactTorsionFreeHyperbolicSurfaceGroup`,
  `TauCeti.Fuchsian.IsCocompactTorsionFree.isCofinite`,
  `TauCeti.Fuchsian.IsCocompactTorsionFree.exists_ne_one`,
  `TauCeti.Fuchsian.IsCocompactTorsionFree.exists_pos_systole`,
  `TauCeti.Fuchsian.IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one`.
- **Hyperbolic translation length and primitive geodesics**:
  `TauCeti.Fuchsian.translationLength`, `TauCeti.Fuchsian.translationLength_conj`,
  `TauCeti.Fuchsian.translationLength_conj_dilation`,
  `TauCeti.Fuchsian.translationLength_pow_of_two_lt_abs_trace`,
  `TauCeti.Fuchsian.translationLength_pos_of_ne_one`,
  `TauCeti.Fuchsian.exists_pos_le_translationLength`,
  `TauCeti.Fuchsian.IsPrimitiveElement`, `TauCeti.Fuchsian.PrimitiveGeodesic`,
  `TauCeti.Fuchsian.PrimitiveGeodesic.mkOfElement`,
  `TauCeti.Fuchsian.PrimitiveGeodesic.length`, `TauCeti.Fuchsian.PrimitiveGeodesic.norm`,
  `TauCeti.Fuchsian.PrimitiveGeodesic.length_pos`,
  `TauCeti.Fuchsian.PrimitiveGeodesic.one_lt_norm`,
  `TauCeti.Fuchsian.exists_pos_systole_primitiveGeodesic`,
  `TauCeti.Fuchsian.PrimitiveGeodesic.nonempty`.
- **Genus, Euler products, and Selberg zeta functions**:
  `TauCeti.Fuchsian.surfaceGenus`, `TauCeti.Fuchsian.surfaceGenus_eq_of_covolume`,
  `TauCeti.Fuchsian.surfaceGenus_hyperbolicSurfaceGroup`,
  `TauCeti.Fuchsian.selbergEulerProduct`, `TauCeti.Fuchsian.simpleEulerProduct`,
  `TauCeti.Fuchsian.selbergZeta`, `TauCeti.Fuchsian.simpleSelbergZeta`,
  `TauCeti.Fuchsian.selbergZeta_eq_of_differentiable`,
  `TauCeti.Fuchsian.multipliable_selbergEulerProduct_inner`,
  `TauCeti.Fuchsian.multipliable_selbergEulerProduct`,
  `TauCeti.Fuchsian.multipliable_simpleEulerProduct`,
  `TauCeti.Fuchsian.selbergEulerProduct_ne_zero`,
  `TauCeti.Fuchsian.simpleEulerProduct_ne_zero`,
  `TauCeti.Fuchsian.selbergEulerProduct_real_lt_one`,
  `TauCeti.Fuchsian.selbergEulerProduct_real_ne_one`,
  `TauCeti.Fuchsian.selbergEulerProduct_add_one_div`.
- **Base cases and hypothesis-sharpness counterexamples**:
  `TauCeti.Fuchsian.nonempty_primitiveGeodesic_hyperbolicSurfaceGroup`,
  `TauCeti.Fuchsian.not_isCocompactTorsionFree_bot`,
  `TauCeti.Fuchsian.instIsEmptyPrimitiveGeodesicBot`,
  `TauCeti.Fuchsian.selbergEulerProduct_bot`, `TauCeti.Fuchsian.selbergZeta_bot`,
  `TauCeti.Fuchsian.analyticOrderAt_selbergZeta_bot_one_ne_one`,
  `TauCeti.Fuchsian.ellipticRotationGroup`,
  `TauCeti.Fuchsian.instDiscreteTopologyEllipticRotationGroup`,
  `TauCeti.Fuchsian.not_isCancelSMul_ellipticRotationGroup`,
  `TauCeti.Fuchsian.not_isCocompactTorsionFree_ellipticRotationGroup`,
  `TauCeti.Fuchsian.cyclicHyperbolicGroup`,
  `TauCeti.Fuchsian.instDiscreteTopologyCyclicHyperbolicGroup`,
  `TauCeti.Fuchsian.instIsCancelSMulCyclicHyperbolicGroup`,
  `TauCeti.Fuchsian.nonempty_primitiveGeodesic_cyclicHyperbolicGroup`,
  `TauCeti.Fuchsian.not_isCocompactTorsionFree_cyclicHyperbolicGroup`.

## References

* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real ENNReal

namespace TauCeti.Fuchsian

open Matrix.SpecialLinearGroup (abs_le_dist_conj_dilation_smul abs_le_dist_dilation_smul dilation
  dilation_zpow dist_conj_dilation_smul_smul_I dist_dilation_smul_I rotation)
open Matrix.ProjectiveSpecialLinearGroup (IsParabolic upperRightHom)

/-! ### 1. Cocompact Torsion-Free Fuchsian Groups -/

section CocompactTorsionFree

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **cocompact and torsion-free** when it is discrete, has a
compact orbit space `Γ \ ℍ`, and acts freely on the upper half-plane `ℍ`. -/
class IsCocompactTorsionFree (Γ : Subgroup PSL(2, ℝ)) : Prop where
  /-- `Γ` is a discrete subgroup of `PSL(2, ℝ)`. -/
  discreteTopology : DiscreteTopology Γ
  /-- The quotient `Γ \ ℍ` is compact. -/
  compactQuotient : CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)
  /-- `Γ` acts freely on `ℍ` (equivalently, `Γ` has no nontrivial elliptic elements). -/
  isCancelSMul : IsCancelSMul Γ ℍ

attribute [instance] IsCocompactTorsionFree.discreteTopology
  IsCocompactTorsionFree.compactQuotient IsCocompactTorsionFree.isCancelSMul

/-- Every explicit hyperbolic surface group `Γ_g` of genus `g ≥ 2` is cocompact and
torsion-free. -/
instance instIsCocompactTorsionFreeHyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    IsCocompactTorsionFree (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Any subgroup `Γ ≤ PSL(2, ℝ)` with compact quotient `Γ \ ℍ` admits a radius `R > 0` such that
every point of `ℍ` has a `Γ`-translate within distance `R` of `I`. -/
private theorem exists_pos_orbit_dist_le (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ∃ γ : Γ, dist (γ • z) UpperHalfPlane.I ≤ R := by
  let q : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ)
  let U : ℕ → Set (MulAction.orbitRel.Quotient Γ ℍ) :=
    fun n ↦ q '' Metric.ball UpperHalfPlane.I (n : ℝ)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    rw [isOpen_coinduced]
    have hpre : q ⁻¹' U n =
        ⋃ γ : Γ, (fun z : ℍ ↦ (γ : PSL(2, ℝ))⁻¹ • z) ⁻¹'
          Metric.ball UpperHalfPlane.I (n : ℝ) := by
      ext z
      simp only [mem_preimage, mem_image, mem_iUnion, U]
      constructor
      · rintro ⟨w, hw, heq⟩
        obtain ⟨γ, hγ⟩ := Quotient.exact heq
        refine ⟨γ⁻¹, ?_⟩
        simpa only [Subgroup.coe_inv, inv_inv, ← Subgroup.smul_def, hγ] using hw
      · rintro ⟨γ, hz⟩
        refine ⟨(γ : PSL(2, ℝ))⁻¹ • z, hz, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
        change (γ⁻¹ : Γ) • z = (γ : PSL(2, ℝ))⁻¹ • z
        rfl
    change IsOpen (q ⁻¹' U n)
    rw [hpre]
    exact isOpen_iUnion fun γ ↦
      isOpen_ball.preimage (isometry_smul ℍ (γ : PSL(2, ℝ))⁻¹).continuous
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, U n := by
    intro p _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    refine mem_iUnion.2 ⟨⌈dist z UpperHalfPlane.I⌉₊ + 1, z, ?_, rfl⟩
    rw [Metric.mem_ball]
    calc dist z UpperHalfPlane.I ≤ (⌈dist z UpperHalfPlane.I⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈dist z UpperHalfPlane.I⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, by positivity, fun z ↦ ?_⟩
  have hmem : q z ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  simp only [mem_iUnion, mem_image, U] at hmem
  obtain ⟨n, hnt, w, hw, heq⟩ := hmem
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨γ, ?_⟩
  have hle : (n : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  have hγ' : γ • z = w := hγ
  rw [hγ']
  linarith [Metric.mem_ball.1 hw]

/-- Every cocompact torsion-free Fuchsian group is cofinite (has finite hyperbolic covolume). -/
theorem IsCocompactTorsionFree.isCofinite (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    Γ.IsCofinite := by
  obtain ⟨R, _, hcov⟩ := exists_pos_orbit_dist_le Γ
  obtain ⟨F, -, -, hF⟩ := Subgroup.exists_isFundamentalDomain Γ
  refine hF.isCofinite_of_volume_ne_top (ne_top_of_le_ne_top
    ((isCompact_closedBall UpperHalfPlane.I R).measure_lt_top (μ := (volume : Measure ℍ))).ne ?_)
  have hF_eq : F = ⋃ g : Γ, g • Metric.closedBall UpperHalfPlane.I R ∩ F := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hz
      obtain ⟨γ, hγ⟩ := hcov z
      refine ⟨γ⁻¹, ?_, hz⟩
      rw [mem_smul_set_iff_inv_smul_mem, inv_inv, mem_closedBall]
      exact hγ
    · rintro ⟨_, _, hz⟩
      exact hz
  calc volume F
      = volume (⋃ g : Γ, g • Metric.closedBall UpperHalfPlane.I R ∩ F) := by rw [← hF_eq]
    _ ≤ ∑' g : Γ, volume (g • Metric.closedBall UpperHalfPlane.I R ∩ F) := measure_iUnion_le _
    _ = volume (Metric.closedBall UpperHalfPlane.I R) := (hF.measure_eq_tsum _).symm

/-- Every cocompact torsion-free Fuchsian group is nontrivial. -/
theorem IsCocompactTorsionFree.exists_ne_one (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    ∃ γ : Γ, γ ≠ 1 := by
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le Γ
  let z : ℍ := dilation (R + 1) • UpperHalfPlane.I
  obtain ⟨γ, hγ⟩ := hcov z
  refine ⟨γ, ?_⟩
  rintro rfl
  rw [one_smul] at hγ
  have hz : dist z UpperHalfPlane.I = R + 1 := by
    simp only [z, dist_dilation_smul_I, abs_of_pos (by linarith : 0 < R + 1)]
  linarith

/-- **Uniform positive systole for cocompact torsion-free Fuchsian groups.** There exists `δ > 0`
such that every non-identity element of `Γ` moves every point of `ℍ` by hyperbolic distance at
least `δ`. -/
theorem IsCocompactTorsionFree.exists_pos_systole (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    ∃ δ > 0, ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, δ ≤ dist z (γ • z) := by
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le Γ
  set K₀ := Metric.closedBall UpperHalfPlane.I R
  set K₁ := Metric.closedBall UpperHalfPlane.I (R + 1)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_ne : K₀.Nonempty := ⟨UpperHalfPlane.I, mem_closedBall_self hR.le⟩
  set F : Set Γ := {η : Γ | ((η • ·) '' K₀ ∩ K₁).Nonempty}
  have hF : F.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK₀_comp
    (isCompact_closedBall _ _)
  have hmin : ∀ η ∈ F, η ≠ 1 → ∃ c > 0, ∀ w ∈ K₀, c ≤ dist w (η • w) := by
    intro η _ hη
    have hcont : Continuous fun w : ℍ ↦ dist w (η • w) :=
      continuous_id.dist (isometry_smul ℍ η).continuous
    obtain ⟨w₀, hw₀, hle⟩ := hK₀_comp.exists_isMinOn hK₀_ne hcont.continuousOn
    refine ⟨dist w₀ (η • w₀), dist_pos.2 fun h ↦ hη ?_, fun w hw ↦ hle hw⟩
    exact IsCancelSMul.eq_one_of_smul h.symm
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ η ∈ F, η ≠ 1 → ∀ w ∈ K₀, δ ≤ dist w (η • w) := by
    refine eventually_mem_nhdsWithin.and
      (((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        (hF.eventually_all.2 fun η hηF ↦ ?_))
    by_cases hη : η = 1
    · exact Eventually.of_forall fun _ h ↦ absurd hη h
    · obtain ⟨c, hc, hcw⟩ := hmin η hηF hη
      filter_upwards [(eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with δ hδ _ w hw
      exact hδ.le.trans (hcw w hw)
  obtain ⟨δ, hδ, hδ1, hδF⟩ := hev.exists
  refine ⟨δ, hδ, fun γ hγ z ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcov z
  set w : ℍ := g • z
  set η : Γ := g * γ * g⁻¹
  have hwK₀ : w ∈ K₀ := mem_closedBall.2 hg
  have hη : η ≠ 1 := by
    intro h
    apply hγ
    calc γ = g⁻¹ * η * g := by simp [η, mul_assoc]
      _ = 1 := by simp [h]
  have hdist : dist z (γ • z) = dist w (η • w) := by
    dsimp only [w, η]
    rw [mul_smul, mul_smul, inv_smul_smul, dist_smul]
  rw [hdist]
  by_cases hlt : dist w (η • w) < 1
  · have hηF : η ∈ F := by
      refine ⟨η • w, ⟨w, hwK₀, rfl⟩, mem_closedBall.2 ?_⟩
      linarith [dist_triangle (η • w) w UpperHalfPlane.I, dist_comm w (η • w)]
    exact hδF η hηF hη w hwK₀
  · push Not at hlt
    exact hδ1.trans hlt

/-- Every non-identity element of a cocompact torsion-free Fuchsian group is hyperbolic: any lift
to `SL(2, ℝ)` has trace of absolute value strictly greater than `2`. -/
theorem IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {γ : Γ} (hγ : γ ≠ 1) {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) = γ.val) : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · exfalso
    have hell : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
    set w : ℍ := UpperHalfPlane.fixedPt _ hell
    have hγw : γ • w = w := by
      rw [Subgroup.smul_def, ← hA, UpperHalfPlane.pslMk_smul]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).2 rfl
    have hle := hsyst γ hγ w
    rw [hγw, dist_self] at hle
    linarith
  · exfalso
    have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      rw [← sq_abs, heq]; norm_num
    rcases Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four htr with
      h1 | hpar
    · exact hγ (Subtype.ext (hA.symm.trans h1))
    · rw [hA] at hpar
      obtain ⟨σ, x, hx, hσ⟩ :=
        Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.1 hpar
      have hc : 0 < Real.cosh δ - 1 := sub_pos.2 (Real.one_lt_cosh.2 hδ.ne')
      set y : ℝ := |x| / Real.sqrt (Real.cosh δ - 1) + 1
      have hy : 0 < y := by positivity
      set z₀ : ℍ := UpperHalfPlane.mk ⟨0, y⟩ hy
      set z : ℍ := σ • z₀
      have hdist_eq : dist z (γ • z) = dist z₀ (x +ᵥ z₀) := by
        rw [Subgroup.smul_def, hσ, mul_smul, mul_smul, inv_smul_smul, dist_smul,
          TauCeti.UpperHalfPlane.upperRightHom_smul]
      have hcosh : Real.cosh (dist z (γ • z)) = 1 + x ^ 2 / (2 * y ^ 2) := by
        rw [hdist_eq, UpperHalfPlane.cosh_dist']
        simp only [z₀, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im, UpperHalfPlane.mk_re,
          UpperHalfPlane.mk_im, zero_sub, neg_sq, add_zero]
        have hy0 : y ≠ 0 := hy.ne'
        field_simp
        ring
      have hle : Real.cosh δ ≤ Real.cosh (dist z (γ • z)) :=
        Real.cosh_le_cosh.2 (by rw [abs_of_pos hδ, abs_of_nonneg dist_nonneg]; exact hsyst γ hγ z)
      rw [hcosh] at hle
      have hy_gt : |x| / Real.sqrt (Real.cosh δ - 1) < y := by dsimp [y]; linarith
      have hy_sq : x ^ 2 / (Real.cosh δ - 1) < y ^ 2 := by
        have h1 : (|x| / Real.sqrt (Real.cosh δ - 1)) ^ 2 < y ^ 2 :=
          pow_lt_pow_left₀ hy_gt (by positivity) two_ne_zero
        rwa [div_pow, sq_abs, Real.sq_sqrt hc.le] at h1
      have h2 : x ^ 2 / (2 * y ^ 2) < Real.cosh δ - 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 : x ^ 2 < y ^ 2 * (Real.cosh δ - 1) := (div_lt_iff₀ hc).1 hy_sq
        nlinarith [mul_pos hc (sq_pos_of_pos hy)]
      linarith
  · exact hgt

end CocompactTorsionFree

/-! ### 2. Hyperbolic Translation Length and Primitive Closed Geodesics -/

section TranslationLengthAndGeodesics

/-- The **hyperbolic translation length** `⨅ z : ℍ, dist z (g • z)` of an isometry
`g ∈ PSL(2, ℝ)`. -/
def translationLength (g : PSL(2, ℝ)) : ℝ :=
  ⨅ z : ℍ, dist z (g • z)

/-- Definitional unfolding of `TauCeti.Fuchsian.translationLength`. -/
theorem translationLength_def (g : PSL(2, ℝ)) :
    translationLength g = ⨅ z : ℍ, dist z (g • z) :=
  rfl

private theorem bddBelow_range_dist_smul (g : PSL(2, ℝ)) :
    BddBelow (Set.range fun z : ℍ ↦ dist z (g • z)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩

/-- The translation length of every `g ∈ PSL(2, ℝ)` is nonnegative. -/
theorem translationLength_nonneg (g : PSL(2, ℝ)) : 0 ≤ translationLength g :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- Every point `z ∈ ℍ` is moved by at least `translationLength g`. -/
theorem translationLength_le_dist (g : PSL(2, ℝ)) (z : ℍ) :
    translationLength g ≤ dist z (g • z) :=
  ciInf_le (bddBelow_range_dist_smul g) z

/-- Characterization of lower bounds on `translationLength g`. -/
theorem le_translationLength_iff {g : PSL(2, ℝ)} {r : ℝ} :
    r ≤ translationLength g ↔ ∀ z : ℍ, r ≤ dist z (g • z) :=
  ⟨fun h z ↦ h.trans (translationLength_le_dist g z),
    fun h ↦ le_ciInf h⟩

/-- The identity element has translation length `0`. -/
@[simp, grind =]
theorem translationLength_one : translationLength (1 : PSL(2, ℝ)) = 0 := by
  refine le_antisymm ?_ (translationLength_nonneg 1)
  simpa only [one_smul, dist_self] using translationLength_le_dist 1 UpperHalfPlane.I

/-- Inversion preserves hyperbolic translation length. -/
@[simp, grind =]
theorem translationLength_inv (g : PSL(2, ℝ)) :
    translationLength g⁻¹ = translationLength g := by
  rw [translationLength_def, translationLength_def]
  congr 1
  funext z
  rw [← dist_smul g, smul_inv_smul, dist_comm]

/-- Conjugation in `PSL(2, ℝ)` preserves hyperbolic translation length. -/
@[simp, grind =]
theorem translationLength_conj (h g : PSL(2, ℝ)) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  refine le_antisymm ?_ ?_
  · rw [le_translationLength_iff]
    intro z
    calc translationLength (h * g * h⁻¹)
        ≤ dist (h • z) ((h * g * h⁻¹) • (h • z)) := translationLength_le_dist _ _
      _ = dist z (g • z) := by
          rw [mul_smul, mul_smul, inv_smul_smul, dist_smul]
  · rw [le_translationLength_iff]
    intro z
    calc translationLength g
        ≤ dist (h⁻¹ • z) (g • (h⁻¹ • z)) := translationLength_le_dist _ _
      _ = dist z ((h * g * h⁻¹) • z) := by
          rw [← dist_smul h, smul_inv_smul, mul_smul, mul_smul]

/-- The translation length of a conjugate of the dilation `z ↦ exp s * z` is `|s|`. -/
theorem translationLength_conj_dilation (σ : PSL(2, ℝ)) (s : ℝ) :
    translationLength (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) = |s| := by
  refine le_antisymm ?_ ?_
  · calc translationLength (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)
        ≤ dist (σ • UpperHalfPlane.I)
            ((σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) • (σ • UpperHalfPlane.I)) :=
          translationLength_le_dist _ _
      _ = |s| := by rw [dist_comm, dist_conj_dilation_smul_smul_I]
  · rw [le_translationLength_iff]
    intro z
    rw [dist_comm]
    exact abs_le_dist_conj_dilation_smul σ s z

/-- The translation length of the dilation `z ↦ exp s * z` is `|s|`. -/
@[simp, grind =]
theorem translationLength_dilation (s : ℝ) :
    translationLength ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) = |s| := by
  simpa using translationLength_conj_dilation 1 s

/-- For any hyperbolic element `g ∈ PSL(2, ℝ)` (with lift `A ∈ SL(2, ℝ)` satisfying `|tr A| > 2`),
translation length is multiplicative on natural powers: `translationLength (g ^ n) = n * ℓ(g)`. -/
theorem translationLength_pow_of_two_lt_abs_trace {g : PSL(2, ℝ)} {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) = g) (htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) (n : ℕ) :
    translationLength (g ^ n) = (n : ℝ) * translationLength g := by
  obtain ⟨σ, s, -, hAs⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  have hgs : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := hA.symm.trans hAs
  have hpow : g ^ n = σ * ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
    rw [hgs, conj_pow, ← QuotientGroup.mk_pow, ← zpow_natCast, dilation_zpow]
    simp
  rw [hpow, translationLength_conj_dilation, hgs, translationLength_conj_dilation, abs_mul,
    Nat.abs_cast]

/-- Every non-identity element of a cocompact torsion-free Fuchsian group has strictly positive
translation length. -/
theorem translationLength_pos_of_ne_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {γ : Γ} (hγ : γ ≠ 1) : 0 < translationLength (γ : PSL(2, ℝ)) := by
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  exact hδ.trans_le (le_translationLength_iff.2 fun z ↦ hsyst γ hγ z)

/-- The translation lengths of all non-identity elements of a cocompact torsion-free Fuchsian group
are uniformly bounded below by a positive systole `δ > 0`. -/
theorem exists_pos_le_translationLength (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    ∃ δ > 0, ∀ γ : Γ, γ ≠ 1 → δ ≤ translationLength (γ : PSL(2, ℝ)) := by
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  exact ⟨δ, hδ, fun γ hγ ↦ le_translationLength_iff.2 fun z ↦ hsyst γ hγ z⟩

/-- An element `γ ∈ Γ` is **primitive** if `γ ≠ 1` and `γ` is not a proper positive power
`δ ^ m` (`m ≥ 2`) of any element `δ ∈ Γ`. -/
def IsPrimitiveElement (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) : Prop :=
  γ ≠ 1 ∧ ∀ (δ : Γ) (m : ℕ), 2 ≤ m → δ ^ m ≠ γ

/-- Definitional unfolding of `TauCeti.Fuchsian.IsPrimitiveElement`. -/
theorem isPrimitiveElement_def (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) :
    IsPrimitiveElement Γ γ = (γ ≠ 1 ∧ ∀ (δ : Γ) (m : ℕ), 2 ≤ m → δ ^ m ≠ γ) :=
  rfl

/-- Characterization of `TauCeti.Fuchsian.IsPrimitiveElement`. -/
@[simp, grind =]
theorem isPrimitiveElement_iff (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) :
    IsPrimitiveElement Γ γ ↔ γ ≠ 1 ∧ ∀ (δ : Γ) (m : ℕ), 2 ≤ m → δ ^ m ≠ γ :=
  Iff.rfl

/-- Primitivity of elements in `Γ` is invariant under conjugation in `Γ`. -/
theorem isPrimitiveElement_conj {Γ : Subgroup PSL(2, ℝ)} (g γ : Γ) :
    IsPrimitiveElement Γ (g * γ * g⁻¹) ↔ IsPrimitiveElement Γ γ := by
  simp only [isPrimitiveElement_iff]
  constructor
  · rintro ⟨hne, hpow⟩
    refine ⟨fun h ↦ hne (by simp [h]), fun δ m hm hδ ↦ hpow (g * δ * g⁻¹) m hm ?_⟩
    rw [conj_pow, hδ]
  · rintro ⟨hne, hpow⟩
    refine ⟨fun h ↦ hne ?_, fun δ m hm hδ ↦ hpow (g⁻¹ * δ * g) m hm ?_⟩
    · calc γ = g⁻¹ * (g * γ * g⁻¹) * g := by group
        _ = 1 := by simp [h]
    · rw [show g⁻¹ * δ * g = g⁻¹ * δ * (g⁻¹)⁻¹ by rw [inv_inv], conj_pow, hδ]
      group

/-- Primitivity depends only on the conjugacy class in `Γ`. -/
theorem isPrimitiveElement_of_isConj {Γ : Subgroup PSL(2, ℝ)} {γ₁ γ₂ : Γ}
    (h : IsConj γ₁ γ₂) : IsPrimitiveElement Γ γ₁ ↔ IsPrimitiveElement Γ γ₂ := by
  obtain ⟨u, hu⟩ := h
  have hEq : (u : Γ) * γ₁ * (u : Γ)⁻¹ = γ₂ := by
    rw [mul_inv_eq_iff_eq_mul]
    exact hu.eq
  rw [← hEq, isPrimitiveElement_conj]

/-- A **primitive closed geodesic** on `Γ \ ℍ`, modeled canonically as a conjugacy class in `Γ`
consisting of primitive elements. -/
def PrimitiveGeodesic (Γ : Subgroup PSL(2, ℝ)) : Type :=
  {c : ConjClasses Γ // ∀ γ ∈ c.carrier, IsPrimitiveElement Γ γ}

/-- Construct a primitive closed geodesic from any primitive element `γ ∈ Γ`. -/
def PrimitiveGeodesic.mkOfElement {Γ : Subgroup PSL(2, ℝ)} {γ : Γ}
    (hγ : IsPrimitiveElement Γ γ) : PrimitiveGeodesic Γ :=
  ⟨ConjClasses.mk γ, fun γ' hγ' ↦ by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hγ'
    exact (isPrimitiveElement_of_isConj hγ').2 hγ⟩

/-- Every primitive closed geodesic has a primitive group element representing its conjugacy
class. -/
theorem PrimitiveGeodesic.exists_rep {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) :
    ∃ (γ : Γ) (hγ : IsPrimitiveElement Γ γ), P = PrimitiveGeodesic.mkOfElement hγ := by
  obtain ⟨γ, hγc⟩ := ConjClasses.exists_rep P.val
  have hmem : γ ∈ P.val.carrier := ConjClasses.mem_carrier_iff_mk_eq.2 hγc
  have hγ : IsPrimitiveElement Γ γ := P.property γ hmem
  exact ⟨γ, hγ, Subtype.ext hγc.symm⟩

/-- The **hyperbolic length** of a primitive closed geodesic `P`, defined as the common
translation length of its representing elements in `Γ`. -/
def PrimitiveGeodesic.length {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) : ℝ :=
  Quotient.liftOn P.val (fun γ : Γ ↦ translationLength (γ : PSL(2, ℝ))) fun γ₁ γ₂ h ↦ by
    obtain ⟨u, hu⟩ := h
    have hu' : (u : Γ) * γ₁ * (u : Γ)⁻¹ = γ₂ := by
      rw [mul_inv_eq_iff_eq_mul]
      exact hu.eq
    have hEq : ((u : Γ) : PSL(2, ℝ)) * (γ₁ : PSL(2, ℝ)) * ((u : Γ) : PSL(2, ℝ))⁻¹ =
        (γ₂ : PSL(2, ℝ)) := by
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val hu'
    rw [← hEq, translationLength_conj]

/-- The length of the primitive closed geodesic generated by a primitive element `γ ∈ Γ` is the
translation length of `γ`. -/
@[simp, grind =]
theorem PrimitiveGeodesic.length_mkOfElement {Γ : Subgroup PSL(2, ℝ)} {γ : Γ}
    (hγ : IsPrimitiveElement Γ γ) :
    (PrimitiveGeodesic.mkOfElement hγ).length = translationLength (γ : PSL(2, ℝ)) :=
  rfl

/-- The **norm** `N(P) = exp(ℓ(P))` of a primitive closed geodesic `P`. -/
def PrimitiveGeodesic.norm {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) : ℝ :=
  Real.exp P.length

/-- Definitional unfolding of `TauCeti.Fuchsian.PrimitiveGeodesic.norm`. -/
theorem PrimitiveGeodesic.norm_def {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) :
    P.norm = Real.exp P.length :=
  rfl

/-- Every primitive closed geodesic has positive norm. -/
theorem PrimitiveGeodesic.norm_pos {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) :
    0 < P.norm :=
  Real.exp_pos P.length

/-- Every primitive closed geodesic of a cocompact torsion-free Fuchsian group has positive
length. -/
theorem PrimitiveGeodesic.length_pos {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) : 0 < P.length := by
  obtain ⟨γ, hγ, rfl⟩ := P.exists_rep
  rw [PrimitiveGeodesic.length_mkOfElement]
  exact translationLength_pos_of_ne_one hγ.1

/-- Every primitive closed geodesic of a cocompact torsion-free Fuchsian group has norm strictly
greater than `1`. -/
theorem PrimitiveGeodesic.one_lt_norm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) : 1 < P.norm := by
  rw [PrimitiveGeodesic.norm_def, Real.one_lt_exp_iff]
  exact P.length_pos

/-- The lengths of all primitive closed geodesics of a cocompact torsion-free Fuchsian group are
bounded below by a uniform positive systole. -/
theorem exists_pos_systole_primitiveGeodesic (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    ∃ δ > 0, ∀ P : PrimitiveGeodesic Γ, δ ≤ P.length := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_le_translationLength Γ
  refine ⟨δ, hδ, fun P ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := P.exists_rep
  rw [PrimitiveGeodesic.length_mkOfElement]
  exact hsyst γ hγ.1

/-- Every cocompact torsion-free Fuchsian group admits at least one primitive closed geodesic. -/
theorem PrimitiveGeodesic.nonempty {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ] :
    Nonempty (PrimitiveGeodesic Γ) := by
  obtain ⟨γ, hγ⟩ := IsCocompactTorsionFree.exists_ne_one Γ
  obtain ⟨δ₀, hδ₀, hsyst⟩ := exists_pos_le_translationLength Γ
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ∃ η : Γ, η ^ m = γ}
  have h1S : 1 ∈ S := ⟨le_rfl, γ, pow_one γ⟩
  have hS_bdd : ∀ m ∈ S, m ≤ ⌊translationLength (γ : PSL(2, ℝ)) / δ₀⌋₊ := by
    rintro m ⟨-, η, hη⟩
    have hη1 : η ≠ 1 := by
      rintro rfl
      rw [one_pow] at hη
      exact hγ hη.symm
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (η : PSL(2, ℝ))
    have htr := IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one hη1 hA
    have hlen : translationLength (γ : PSL(2, ℝ)) =
        (m : ℝ) * translationLength (η : PSL(2, ℝ)) := by
      rw [← hη, Subgroup.coe_pow]
      exact translationLength_pow_of_two_lt_abs_trace hA htr m
    have hle : (m : ℝ) * δ₀ ≤ translationLength (γ : PSL(2, ℝ)) := by
      rw [hlen]
      exact mul_le_mul_of_nonneg_left (hsyst η hη1) (Nat.cast_nonneg m)
    exact Nat.le_floor ((le_div_iff₀ hδ₀).2 hle)
  have hS_fin : S.Finite := (Set.finite_Iic _).subset hS_bdd
  obtain ⟨m₀, ⟨hm₀1, η₀, hη₀⟩, hm₀_max⟩ := Set.exists_max_image S id hS_fin ⟨1, h1S⟩
  have hη₀_prim : IsPrimitiveElement Γ η₀ := by
    refine ⟨?_, fun ζ k hk hζ ↦ ?_⟩
    · rintro rfl
      rw [one_pow] at hη₀
      exact hγ hη₀.symm
    · have hkm_mem : k * m₀ ∈ S := ⟨by nlinarith, ζ, by rw [pow_mul, hζ, hη₀]⟩
      have hle : k * m₀ ≤ m₀ := hm₀_max (k * m₀) hkm_mem
      nlinarith
  exact ⟨PrimitiveGeodesic.mkOfElement hη₀_prim⟩

end TranslationLengthAndGeodesics

/-! ### 3. Canonical Surface Genus, Euler Products, and Selberg Zeta Functions -/

section SelbergZeta

/-- The canonical hyperbolic genus of a Fuchsian group `Γ ≤ PSL(2, ℝ)`, extracted from its
Gauss–Bonnet covolume `4π (g - 1)`. -/
def surfaceGenus (Γ : Subgroup PSL(2, ℝ)) : ℕ :=
  sInf {g : ℕ | 2 ≤ g ∧ MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1))}

/-- Definitional unfolding of `TauCeti.Fuchsian.surfaceGenus`. -/
theorem surfaceGenus_def (Γ : Subgroup PSL(2, ℝ)) :
    surfaceGenus Γ =
      sInf {g : ℕ | 2 ≤ g ∧
        MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1))} :=
  rfl

/-- If `Γ` has covolume `4π (g - 1)` for `g ≥ 2`, then `surfaceGenus Γ = g`. -/
theorem surfaceGenus_eq_of_covolume {Γ : Subgroup PSL(2, ℝ)} {g : ℕ} (hg : 2 ≤ g)
    (hvol : MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1))) :
    surfaceGenus Γ = g := by
  have hset : {g' : ℕ | 2 ≤ g' ∧
      MeasureTheory.covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g' : ℝ) - 1))} = {g} := by
    ext g'
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hg', hvol'⟩
      have heq : ENNReal.ofReal (4 * Real.pi * ((g' : ℝ) - 1)) =
          ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := hvol'.symm.trans hvol
      have hpos : 0 ≤ 4 * Real.pi * ((g : ℝ) - 1) := by
        have : (2 : ℝ) ≤ g := by exact_mod_cast hg
        have := Real.pi_pos
        nlinarith
      have hpos' : 0 ≤ 4 * Real.pi * ((g' : ℝ) - 1) := by
        have : (2 : ℝ) ≤ g' := by exact_mod_cast hg'
        have := Real.pi_pos
        nlinarith
      rw [ENNReal.ofReal_eq_ofReal_iff hpos' hpos] at heq
      have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcast : ((g' : ℝ) - 1) = ((g : ℝ) - 1) := mul_left_cancel₀ hpi heq
      have hcast' : (g' : ℝ) = (g : ℝ) := by linarith
      exact_mod_cast hcast'
    · rintro rfl
      exact ⟨hg, hvol⟩
  rw [surfaceGenus_def, hset, csInf_singleton]

/-- The surface genus of the explicit hyperbolic surface group `hyperbolicSurfaceGroup hg` is
`g`. -/
@[simp]
theorem surfaceGenus_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    surfaceGenus (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) = g :=
  surfaceGenus_eq_of_covolume hg (TauCeti.UpperHalfPlane.covolume_hyperbolicSurfaceGroup hg)

/-- The canonical Selberg zeta Euler product
`∏_{P} ∏_{n ≥ 0} (1 - N(P)^{-s - n})` over primitive closed geodesics `P` of `Γ`. -/
def selbergEulerProduct (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  ∏' P : PrimitiveGeodesic Γ, ∏' n : ℕ, (1 - (P.norm : ℂ) ^ (-s - (n : ℂ)))

/-- Definitional unfolding of `TauCeti.Fuchsian.selbergEulerProduct`. -/
theorem selbergEulerProduct_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergEulerProduct Γ s =
      ∏' P : PrimitiveGeodesic Γ, ∏' n : ℕ, (1 - (P.norm : ℂ) ^ (-s - (n : ℂ))) :=
  rfl

/-- The simple (Ruelle-type) geodesic Euler product `∏_{P} (1 - N(P)^{-s})^{-1}`. -/
def simpleEulerProduct (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  ∏' P : PrimitiveGeodesic Γ, (1 - (P.norm : ℂ) ^ (-s))⁻¹

/-- Definitional unfolding of `TauCeti.Fuchsian.simpleEulerProduct`. -/
theorem simpleEulerProduct_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    simpleEulerProduct Γ s = ∏' P : PrimitiveGeodesic Γ, (1 - (P.norm : ℂ) ^ (-s))⁻¹ :=
  rfl

/-- The canonical **Selberg zeta function** `Z_Γ : ℂ → ℂ`, defined as the unique entire function
agreeing with `selbergEulerProduct Γ` on `{Re(s) > 1}` when such a continuation exists (and `0`
otherwise). -/
def selbergZeta (Γ : Subgroup PSL(2, ℝ)) : ℂ → ℂ :=
  @dite (ℂ → ℂ)
    (∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re → Z s = selbergEulerProduct Γ s)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `TauCeti.Fuchsian.selbergZeta`. -/
theorem selbergZeta_def (Γ : Subgroup PSL(2, ℝ)) :
    selbergZeta Γ =
      @dite (ℂ → ℂ)
        (∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re → Z s = selbergEulerProduct Γ s)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ 0) :=
  rfl

/-- The simple (Ruelle-type) Selberg zeta ratio `Z_Γ(s + 1) / Z_Γ(s)`. -/
def simpleSelbergZeta (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  selbergZeta Γ (s + 1) / selbergZeta Γ s

/-- Definitional unfolding of `TauCeti.Fuchsian.simpleSelbergZeta`. -/
theorem simpleSelbergZeta_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    simpleSelbergZeta Γ s = selbergZeta Γ (s + 1) / selbergZeta Γ s :=
  rfl

/-- **Uniqueness of the entire continuation of the Selberg zeta function.** Any entire function
`Z : ℂ → ℂ` agreeing with `selbergEulerProduct Γ` on `{Re(s) > 1}` equals `selbergZeta Γ`
everywhere on `ℂ`. -/
theorem selbergZeta_eq_of_differentiable {Γ : Subgroup PSL(2, ℝ)} {Z : ℂ → ℂ}
    (hZ : Differentiable ℂ Z)
    (heq : ∀ s : ℂ, 1 < s.re → Z s = selbergEulerProduct Γ s) :
    selbergZeta Γ = Z := by
  have hex : ∃ Z₀ : ℂ → ℂ, Differentiable ℂ Z₀ ∧
      ∀ s : ℂ, 1 < s.re → Z₀ s = selbergEulerProduct Γ s := ⟨Z, hZ, heq⟩
  rw [selbergZeta_def, dite_eq_left_of_eq_true (eq_true hex)]
  set Z₀ := Classical.choose hex
  have hZ₀ : Differentiable ℂ Z₀ := (Classical.choose_spec hex).1
  have heq₀ : ∀ s : ℂ, 1 < s.re → Z₀ s = selbergEulerProduct Γ s := (Classical.choose_spec hex).2
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hev : Z₀ =ᶠ[𝓝 (2 : ℂ)] Z :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) fun s hs ↦ (heq₀ s hs).trans (heq s hs).symm
  funext s
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ hZ₀.analyticAt z) (fun z _ ↦ hZ.analyticAt z)
    isPreconnected_univ (mem_univ (2 : ℂ)) hev (mem_univ s)

private theorem norm_geodesic_term {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ)
    (s : ℂ) (n : ℕ) :
    ‖(P.norm : ℂ) ^ (-s - (n : ℂ))‖ = P.norm ^ (-s.re) * (P.norm⁻¹) ^ n := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos]
  have hre : (-s - (n : ℂ)).re = -s.re + -((n : ℝ)) := by simp [sub_eq_add_neg]
  rw [hre, Real.rpow_add P.norm_pos]
  congr 1
  rw [Real.rpow_neg P.norm_pos.le, Real.rpow_natCast, inv_pow]

private theorem norm_geodesic_term_lt_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖(P.norm : ℂ) ^ (-s - (n : ℂ))‖ < 1 := by
  rw [norm_geodesic_term]
  have hN : 1 < P.norm := P.one_lt_norm
  have h1 : P.norm ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (neg_lt_zero.2 hs)
  have h2 : (P.norm⁻¹) ^ n ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 P.norm_pos.le) (inv_le_one_of_one_le₀ hN.le)
  calc P.norm ^ (-s.re) * (P.norm⁻¹) ^ n ≤ P.norm ^ (-s.re) * 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg P.norm_pos.le _)
    _ < 1 := by linarith

private theorem summable_norm_geodesic_term {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) (s : ℂ) :
    Summable fun n : ℕ ↦ ‖(P.norm : ℂ) ^ (-s - (n : ℂ))‖ := by
  simp_rw [norm_geodesic_term]
  exact (summable_geometric_of_lt_one (inv_nonneg.2 P.norm_pos.le)
    (inv_lt_one_of_one_lt₀ P.one_lt_norm)).mul_left _

/-- For each primitive closed geodesic `P` of a cocompact torsion-free Fuchsian group and every
`s ∈ ℂ` with `Re(s) > 0`, the inner Selberg Euler product
`∏' n : ℕ, (1 - N(P)^{-s - n})` converges. -/
theorem multipliable_selbergEulerProduct_inner {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) (s : ℂ) :
    Multipliable fun n : ℕ ↦ (1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)) :=
  multipliable_one_sub_of_summable (summable_norm_geodesic_term P s)

private theorem inner_selbergEulerProduct_ne_zero {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) {s : ℂ} (hs : 0 < s.re) :
    (∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) ≠ 0 := by
  have hne : ∀ n : ℕ, (1 : ℂ) + (-(P.norm : ℂ) ^ (-s - (n : ℂ))) ≠ 0 := fun n h ↦ by
    have heq : (P.norm : ℂ) ^ (-s - (n : ℂ)) = 1 := by linear_combination -h
    have hlt := norm_geodesic_term_lt_one P hs n
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hsum : Summable fun n : ℕ ↦ ‖-(P.norm : ℂ) ^ (-s - (n : ℂ))‖ := by
    simpa only [norm_neg] using summable_norm_geodesic_term P s
  simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne hsum

private theorem exp_sub_one_le_exp_mul {C u : ℝ} (hu0 : 0 ≤ u) (huC : u ≤ C) :
    Real.exp u - 1 ≤ Real.exp C * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h3 : Real.exp u - 1 ≤ Real.exp u * u := by linarith
  exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 huC) hu0)

private theorem summable_norm_inner_sub_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun P : PrimitiveGeodesic Γ ↦
      ‖(∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1‖ := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ)
  have hden_pos : 0 < 1 - Real.exp (-δ) := sub_pos.2 hexp_lt
  set C₀ : ℝ := (1 - Real.exp (-δ))⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.2 hden_pos
  refine ((hsum s.re hs).mul_left (Real.exp C₀ * C₀)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun P ↦ ?_
  have hN_ge : Real.exp δ ≤ P.norm := by
    rw [PrimitiveGeodesic.norm_def]
    exact Real.exp_le_exp.2 (hsyst P)
  have hinv_le : P.norm⁻¹ ≤ Real.exp (-δ) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos δ) hN_ge
  have h1sub_ge : 1 - Real.exp (-δ) ≤ 1 - P.norm⁻¹ := by linarith
  have hinv_den : (1 - P.norm⁻¹)⁻¹ ≤ C₀ := inv_anti₀ hden_pos h1sub_ge
  have htsum_eq : (∑' n : ℕ, ‖-(P.norm : ℂ) ^ (-s - (n : ℂ))‖) =
      P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹ := by
    simp_rw [norm_neg, norm_geodesic_term, tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.2 P.norm_pos.le) (inv_lt_one_of_one_lt₀ P.one_lt_norm)]
  have hterm_le : ‖(∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1‖ ≤
      Real.exp (P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹) - 1 := by
    have hprod := (multipliable_selbergEulerProduct_inner P s).hasProd
    have htend : Tendsto
        (fun t : Finset ℕ ↦ ‖(∏ n ∈ t, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1‖)
        atTop (𝓝 ‖(∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1‖) :=
      (hprod.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend (Eventually.of_forall fun t ↦ ?_)
    have h1 := Finset.norm_prod_one_add_sub_one_le t (fun n ↦ -(P.norm : ℂ) ^ (-s - (n : ℂ)))
    simp only [← sub_eq_add_neg] at h1
    refine h1.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    rw [← htsum_eq]
    have hs' : Summable fun n : ℕ ↦ ‖-(P.norm : ℂ) ^ (-s - (n : ℂ))‖ := by
      simpa only [norm_neg] using summable_norm_geodesic_term P s
    exact hs'.sum_le_tsum t fun _ _ ↦ norm_nonneg _
  have hu_le : P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹ ≤ C₀ * P.norm ^ (-s.re) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_den (Real.rpow_nonneg P.norm_pos.le _)
  have hu_le_C₀ : P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹ ≤ C₀ := by
    have hrpow_le : P.norm ^ (-s.re) ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith)).le
    calc P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹ ≤ C₀ * P.norm ^ (-s.re) := hu_le
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le
      _ = C₀ := mul_one C₀
  have hu_nn : 0 ≤ P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg P.norm_pos.le _) (inv_nonneg.2 (by linarith))
  calc ‖(∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1‖
      ≤ Real.exp (P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹) - 1 := hterm_le
    _ ≤ Real.exp C₀ * (P.norm ^ (-s.re) * (1 - P.norm⁻¹)⁻¹) :=
        exp_sub_one_le_exp_mul hu_nn hu_le_C₀
    _ ≤ Real.exp C₀ * (C₀ * P.norm ^ (-s.re)) :=
        mul_le_mul_of_nonneg_left hu_le (Real.exp_nonneg C₀)
    _ = Real.exp C₀ * C₀ * P.norm ^ (-s.re) := by ring

/-- On `{Re(s) > 1}`, the outer Selberg Euler product converges whenever the prime geodesic sum
`∑_P N(P)^{-σ}` converges for all `σ > 1`. -/
theorem multipliable_selbergEulerProduct {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun P : PrimitiveGeodesic Γ ↦
      ∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ))) := by
  have h := multipliable_one_add_of_summable (summable_norm_inner_sub_one hsum hs)
  simpa only [add_sub_cancel] using h

/-- On `{Re(s) > 1}`, the Selberg Euler product is nonzero whenever `∑_P N(P)^{-σ}` converges for
all `σ > 1`. -/
theorem selbergEulerProduct_ne_zero {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) : selbergEulerProduct Γ s ≠ 0 := by
  rw [selbergEulerProduct_def]
  have hne : ∀ P : PrimitiveGeodesic Γ,
      (1 : ℂ) + ((∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) - 1) ≠ 0 := fun P ↦ by
    rw [add_sub_cancel]
    exact inner_selbergEulerProduct_ne_zero P (by linarith)
  simpa only [add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable hne (summable_norm_inner_sub_one hsum hs)

private theorem multipliable_one_sub_norm_cpow {Γ : Subgroup PSL(2, ℝ)}
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun P : PrimitiveGeodesic Γ ↦ (1 : ℂ) - (P.norm : ℂ) ^ (-s) := by
  refine multipliable_one_sub_of_summable ?_
  have hnorm : (fun P : PrimitiveGeodesic Γ ↦ ‖(P.norm : ℂ) ^ (-s)‖) =
      fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-s.re) := by
    funext P
    rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos, Complex.neg_re]
  rw [hnorm]
  exact hsum s.re hs

private theorem tprod_one_sub_norm_cpow_ne_zero {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) :
    (∏' P : PrimitiveGeodesic Γ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s))) ≠ 0 := by
  have hne : ∀ P : PrimitiveGeodesic Γ, (1 : ℂ) + (-(P.norm : ℂ) ^ (-s)) ≠ 0 := fun P h ↦ by
    have heq : (P.norm : ℂ) ^ (-s) = 1 := by linear_combination -h
    have hlt := norm_geodesic_term_lt_one P (by linarith : 0 < s.re) 0
    simp only [Nat.cast_zero, sub_zero, heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hnorm : Summable fun P : PrimitiveGeodesic Γ ↦ ‖-(P.norm : ℂ) ^ (-s)‖ := by
    simp only [norm_neg]
    have hEq : (fun P : PrimitiveGeodesic Γ ↦ ‖(P.norm : ℂ) ^ (-s)‖) =
        fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-s.re) := by
      funext P
      rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos, Complex.neg_re]
    rw [hEq]
    exact hsum s.re hs
  simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne hnorm

/-- On `{Re(s) > 1}`, the simple geodesic Euler product converges whenever `∑_P N(P)^{-σ}`
converges for all `σ > 1`. -/
theorem multipliable_simpleEulerProduct {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun P : PrimitiveGeodesic Γ ↦ ((1 : ℂ) - (P.norm : ℂ) ^ (-s))⁻¹ :=
  (multipliable_one_sub_norm_cpow hsum hs).inv₀ (tprod_one_sub_norm_cpow_ne_zero hsum hs)

/-- On `{Re(s) > 1}`, the simple geodesic Euler product is nonzero whenever `∑_P N(P)^{-σ}`
converges for all `σ > 1`. -/
theorem simpleEulerProduct_ne_zero {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {s : ℂ} (hs : 1 < s.re) : simpleEulerProduct Γ s ≠ 0 := by
  rw [simpleEulerProduct_def,
    (multipliable_one_sub_norm_cpow hsum hs).tprod_inv₀ (tprod_one_sub_norm_cpow_ne_zero hsum hs)]
  exact inv_ne_zero (tprod_one_sub_norm_cpow_ne_zero hsum hs)

/-- On the real ray `(1, ∞)`, the Selberg Euler product takes strictly positive real values
strictly less than `1`. -/
theorem selbergEulerProduct_real_lt_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {σ : ℝ} (hσ : 1 < σ) :
    0 < (selbergEulerProduct Γ (σ : ℂ)).re ∧ (selbergEulerProduct Γ (σ : ℂ)).re < 1 := by
  let r : PrimitiveGeodesic Γ → ℕ → ℝ := fun P n ↦ 1 - P.norm ^ (-σ - (n : ℝ))
  have hr_pos : ∀ P n, 0 < r P n := fun P n ↦ by
    dsimp only [r]
    have hlt : P.norm ^ (-σ - (n : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg P.one_lt_norm (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_lt : ∀ P n, r P n < 1 := fun P n ↦ by
    dsimp only [r]
    linarith [Real.rpow_pos_of_pos P.norm_pos (-σ - (n : ℝ))]
  have hrcoe : ∀ P n, ((r P n : ℝ) : ℂ) = 1 - (P.norm : ℂ) ^ (-(σ : ℂ) - (n : ℂ)) := fun P n ↦ by
    dsimp only [r]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow P.norm_pos.le]
    push_cast
    rfl
  let R : PrimitiveGeodesic Γ → ℝ := fun P ↦ ∏' n : ℕ, r P n
  have hR_sumlog : ∀ P, Summable fun n : ℕ ↦ Real.log (r P n) := fun P ↦ by
    have hsub : Summable fun n : ℕ ↦ -(P.norm ^ (-σ - (n : ℝ))) := by
      have h := summable_norm_geodesic_term P (σ : ℂ)
      have hEq : (fun n : ℕ ↦ ‖(P.norm : ℂ) ^ (-(σ : ℂ) - (n : ℂ))‖) =
          fun n : ℕ ↦ P.norm ^ (-σ - (n : ℝ)) := by
        funext n
        rw [Complex.norm_cpow_eq_rpow_re_of_pos P.norm_pos]
        simp
      rw [hEq] at h
      exact h.neg
    simpa only [r, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsub
  have hR_hasProd : ∀ P, HasProd (r P) (R P) := fun P ↦
    (Real.multipliable_of_summable_log (hr_pos P) (hR_sumlog P)).hasProd
  have hR_coe : ∀ P, ((R P : ℝ) : ℂ) =
      ∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-(σ : ℂ) - (n : ℂ))) := fun P ↦ by
    have hmap := (hR_hasProd P).map Complex.ofRealHom Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, hrcoe] using hmap.tprod_eq.symm
  have hR_pos : ∀ P, 0 < R P := fun P ↦ by
    rw [show R P = Real.exp (∑' n : ℕ, Real.log (r P n)) from
      (Real.rexp_tsum_eq_tprod (hr_pos P) (hR_sumlog P)).symm]
    exact Real.exp_pos _
  have hR_lt : ∀ P, R P < 1 := fun P ↦ by
    rw [show R P = Real.exp (∑' n : ℕ, Real.log (r P n)) from
      (Real.rexp_tsum_eq_tprod (hr_pos P) (hR_sumlog P)).symm, Real.exp_lt_one_iff]
    have hle : ∑' n : ℕ, Real.log (r P n) ≤ Real.log (r P 0) := by
      have hneg := (hR_sumlog P).neg
      have hle' : -(Real.log (r P 0)) ≤ ∑' n : ℕ, -(Real.log (r P n)) :=
        hneg.le_tsum 0 fun n _ ↦ neg_nonneg.2 (Real.log_nonpos (hr_pos P n).le (hr_lt P n).le)
      rw [tsum_neg] at hle'
      linarith
    exact hle.trans_lt (Real.log_neg (hr_pos P 0) (hr_lt P 0))
  have hR_sub_sum : Summable fun P : PrimitiveGeodesic Γ ↦ R P - 1 := by
    have h := summable_norm_inner_sub_one hsum (s := (σ : ℂ)) (by simpa using hσ)
    have hEq : (fun P : PrimitiveGeodesic Γ ↦ ‖R P - 1‖) =
        fun P : PrimitiveGeodesic Γ ↦
          ‖(∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-(σ : ℂ) - (n : ℂ)))) - 1‖ := by
      funext P
      rw [← hR_coe P, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact (hEq.symm ▸ h).of_norm
  have hlogR_sum : Summable fun P : PrimitiveGeodesic Γ ↦ Real.log (R P) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hR_sub_sum
  have hprod_R : HasProd R (Real.exp (∑' P : PrimitiveGeodesic Γ, Real.log (R P))) :=
    Real.hasProd_of_hasSum_log hR_pos hlogR_sum.hasSum
  have hprod_C : selbergEulerProduct Γ (σ : ℂ) =
      ((Real.exp (∑' P : PrimitiveGeodesic Γ, Real.log (R P)) : ℝ) : ℂ) := by
    rw [selbergEulerProduct_def]
    have hmap := hprod_R.map Complex.ofRealHom Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, hR_coe] using hmap.tprod_eq
  rw [hprod_C, Complex.ofReal_re]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 ?_⟩
  obtain ⟨P₀⟩ := PrimitiveGeodesic.nonempty (Γ := Γ)
  have hle : ∑' P : PrimitiveGeodesic Γ, Real.log (R P) ≤ Real.log (R P₀) := by
    have hneg := hlogR_sum.neg
    have hle' : -(Real.log (R P₀)) ≤ ∑' P : PrimitiveGeodesic Γ, -(Real.log (R P)) :=
      hneg.le_tsum P₀ fun P _ ↦ neg_nonneg.2 (Real.log_nonpos (hR_pos P).le (hR_lt P).le)
    rw [tsum_neg] at hle'
    linarith
  exact hle.trans_lt (Real.log_neg (hR_pos P₀) (hR_lt P₀))

/-- On the real ray `(1, ∞)`, the Selberg Euler product is never equal to `1`. -/
theorem selbergEulerProduct_real_ne_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {σ : ℝ} (hσ : 1 < σ) : selbergEulerProduct Γ (σ : ℂ) ≠ 1 := by
  intro h
  have hlt := (selbergEulerProduct_real_lt_one hsum hσ).2
  rw [h, Complex.one_re] at hlt
  exact lt_irrefl 1 hlt

/-- **Euler-product telescoping identity.** For `Re(s) > 1`, the ratio
`selbergEulerProduct Γ (s + 1) / selbergEulerProduct Γ s` telescopes to the simple geodesic Euler
product `simpleEulerProduct Γ s`. -/
theorem selbergEulerProduct_add_one_div {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    (s : ℂ) (hs : 1 < s.re) :
    selbergEulerProduct Γ (s + 1) / selbergEulerProduct Γ s = simpleEulerProduct Γ s := by
  have hs1 : 1 < (s + 1).re := by simp; linarith
  have hm1 := multipliable_selbergEulerProduct hsum hs1
  have hm0 := multipliable_selbergEulerProduct hsum hs
  have hne0 : (∏' P : PrimitiveGeodesic Γ,
      ∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ)))) ≠ 0 :=
    selbergEulerProduct_ne_zero hsum hs
  rw [selbergEulerProduct_def, selbergEulerProduct_def, simpleEulerProduct_def,
    ← hm1.tprod_div₀ hm0 hne0]
  refine tprod_congr fun P ↦ ?_
  let f : ℕ → ℂ := fun n ↦ (1 : ℂ) - (P.norm : ℂ) ^ (-s - (n : ℂ))
  have hshift : (fun n : ℕ ↦ (1 : ℂ) - (P.norm : ℂ) ^ (-(s + 1) - (n : ℂ))) =
      fun n : ℕ ↦ f (n + 1) := by
    funext n
    dsimp only [f]
    congr 2
    push_cast
    ring
  have hmf : Multipliable (fun n : ℕ ↦ f (n + 1)) := by
    rw [← hshift]
    exact multipliable_selbergEulerProduct_inner P (s + 1)
  have hmul : (∏' n : ℕ, f n) = f 0 * (∏' n : ℕ, f (n + 1)) := tprod_eq_zero_mul' hmf
  have hf0 : f 0 = (1 : ℂ) - (P.norm : ℂ) ^ (-s) := by simp [f]
  have hne : (∏' n : ℕ, f (n + 1)) ≠ 0 := by
    rw [← hshift]
    exact inner_selbergEulerProduct_ne_zero P (by simp; linarith)
  change (∏' n : ℕ, ((1 : ℂ) - (P.norm : ℂ) ^ (-(s + 1) - (n : ℂ)))) / (∏' n : ℕ, f n) =
    ((1 : ℂ) - (P.norm : ℂ) ^ (-s))⁻¹
  rw [hshift, hmul, hf0, div_mul_cancel_right₀ hne]

end SelbergZeta

/-! ### 4. Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Every explicit hyperbolic surface group `hyperbolicSurfaceGroup hg` (`g ≥ 2`) admits at least
one primitive closed geodesic. -/
theorem nonempty_primitiveGeodesic_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    Nonempty (PrimitiveGeodesic (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg)) :=
  PrimitiveGeodesic.nonempty

/-- The trivial subgroup `⊥ ≤ PSL(2, ℝ)` acts freely on `ℍ`. -/
theorem isCancelSMul_bot : IsCancelSMul (⊥ : Subgroup PSL(2, ℝ)) ℍ :=
  ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- **Sharpness (dropping compactness).** The trivial subgroup `⊥ ≤ PSL(2, ℝ)` is discrete and
acts freely on `ℍ`, yet fails `IsCocompactTorsionFree`. -/
theorem not_isCocompactTorsionFree_bot : ¬ IsCocompactTorsionFree (⊥ : Subgroup PSL(2, ℝ)) := by
  intro h
  obtain ⟨γ, hγ⟩ := IsCocompactTorsionFree.exists_ne_one (⊥ : Subgroup PSL(2, ℝ))
  exact hγ (Subsingleton.elim γ 1)

/-- The trivial subgroup `⊥ ≤ PSL(2, ℝ)` has no primitive closed geodesics. -/
instance instIsEmptyPrimitiveGeodesicBot : IsEmpty (PrimitiveGeodesic (⊥ : Subgroup PSL(2, ℝ))) :=
  ⟨fun P ↦ by
    obtain ⟨γ, hγ, -⟩ := P.exists_rep
    exact hγ.1 (Subsingleton.elim γ 1)⟩

/-- The Selberg Euler product of the trivial subgroup is identically `1`. -/
@[simp]
theorem selbergEulerProduct_bot (s : ℂ) :
    selbergEulerProduct (⊥ : Subgroup PSL(2, ℝ)) s = 1 := by
  rw [selbergEulerProduct_def]
  exact tprod_empty

/-- The Selberg zeta function of the trivial subgroup is the constant function `1`. -/
@[simp]
theorem selbergZeta_bot : selbergZeta (⊥ : Subgroup PSL(2, ℝ)) = Function.const ℂ 1 :=
  selbergZeta_eq_of_differentiable (differentiable_const 1) fun s _ ↦
    (selbergEulerProduct_bot s).symm

/-- For the non-cocompact trivial subgroup `⊥`, `selbergZeta ⊥` does not have a simple zero at
`s = 1` (its analytic order at `1` is `0 ≠ 1`). -/
theorem analyticOrderAt_selbergZeta_bot_one_ne_one :
    analyticOrderAt (selbergZeta (⊥ : Subgroup PSL(2, ℝ))) 1 ≠ 1 := by
  rw [selbergZeta_bot]
  have h0 : analyticOrderAt (Function.const ℂ (1 : ℂ)) (1 : ℂ) = 0 :=
    (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := (1 : ℂ))).analyticOrderAt_eq_zero.2
      one_ne_zero
  rw [h0]
  simp

/-- The cyclic elliptic subgroup of `PSL(2, ℝ)` generated by the quarter-turn rotation
`z ↦ -1 / z` about `I`. -/
def ellipticRotationGroup : Subgroup PSL(2, ℝ) :=
  Subgroup.zpowers ((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ))

/-- Definitional unfolding of `TauCeti.Fuchsian.ellipticRotationGroup`. -/
theorem ellipticRotationGroup_def :
    ellipticRotationGroup = Subgroup.zpowers ((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ)) :=
  rfl

private theorem ellipticRotationGen_sq :
    (((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ))) ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.SpecialLinearGroup.coe_rotation]

private theorem ellipticRotationGen_ne_one :
    ((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ)) ≠ 1 := by
  intro h
  have h0 := congrArg (fun g : PSL(2, ℝ) ↦ g • ((0 : ℝ) : OnePoint ℝ)) h
  rw [Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two,
    TauCeti.UpperHalfPlane.pslS_smul_zero, one_smul] at h0
  exact OnePoint.coe_ne_infty 0 h0.symm

/-- `ellipticRotationGroup` is discrete (in fact finite of order `2`). -/
instance instDiscreteTopologyEllipticRotationGroup : DiscreteTopology ellipticRotationGroup := by
  have hfin : Finite ellipticRotationGroup := by
    let gen : PSL(2, ℝ) := ((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ))
    have hgen_sq : gen ^ (2 : ℤ) = 1 := by
      have h : gen ^ (2 : ℕ) = 1 := ellipticRotationGen_sq
      exact_mod_cast h
    have hsub : (ellipticRotationGroup : Set PSL(2, ℝ)) ⊆ {1, gen} := by
      intro x hx
      rw [SetLike.mem_coe, ellipticRotationGroup_def, Subgroup.mem_zpowers_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      change gen ^ k ∈ ({1, gen} : Set PSL(2, ℝ))
      rw [hdiv, zpow_add, zpow_mul, hgen_sq, one_zpow, one_mul]
      rcases hmod with h | h
      · rw [h, zpow_zero]; exact Or.inl rfl
      · rw [h, zpow_one]; exact Or.inr rfl
    exact Set.Finite.to_subtype ((Set.finite_singleton gen).insert 1 |>.subset hsub)
  exact Finite.instDiscreteTopology

/-- `ellipticRotationGroup` does not act freely on `ℍ`, because its generator fixes `I`. -/
theorem not_isCancelSMul_ellipticRotationGroup : ¬ IsCancelSMul ellipticRotationGroup ℍ := by
  intro h
  let g : ellipticRotationGroup :=
    ⟨((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ)),
      by rw [ellipticRotationGroup_def]; exact Subgroup.mem_zpowers _⟩
  have hfix : g • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [Subgroup.smul_def]
    change ((rotation (Real.pi / 2) : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.rotation_smul_I]
  exact ellipticRotationGen_ne_one (congrArg Subtype.val (IsCancelSMul.eq_one_of_smul hfix))

/-- **Sharpness (dropping torsion-freeness).** `ellipticRotationGroup` is discrete in `PSL(2, ℝ)`,
yet fails `IsCocompactTorsionFree` because it has elliptic torsion fixing `I`. -/
theorem not_isCocompactTorsionFree_ellipticRotationGroup :
    ¬ IsCocompactTorsionFree ellipticRotationGroup :=
  fun h ↦ not_isCancelSMul_ellipticRotationGroup h.isCancelSMul

/-- The infinite cyclic hyperbolic subgroup `⟨z ↦ e · z⟩ ≤ PSL(2, ℝ)`. -/
def cyclicHyperbolicGroup : Subgroup PSL(2, ℝ) :=
  Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ))

/-- Definitional unfolding of `TauCeti.Fuchsian.cyclicHyperbolicGroup`. -/
theorem cyclicHyperbolicGroup_def :
    cyclicHyperbolicGroup = Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ)) :=
  rfl

private theorem cyclicHyperbolicGroup_eq_dilation (g : cyclicHyperbolicGroup) :
    ∃ k : ℤ, (g : PSL(2, ℝ)) = ((dilation (k : ℝ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  have hg : (g : PSL(2, ℝ)) ∈ Subgroup.zpowers ((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ)) := g.property
  rw [Subgroup.mem_zpowers_iff] at hg
  obtain ⟨k, hk⟩ := hg
  refine ⟨k, ?_⟩
  rw [← hk, ← QuotientGroup.mk_zpow, dilation_zpow, mul_one]

/-- `cyclicHyperbolicGroup` is discrete in `PSL(2, ℝ)`. -/
instance instDiscreteTopologyCyclicHyperbolicGroup : DiscreteTopology cyclicHyperbolicGroup := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  have hEq : ({1} : Set cyclicHyperbolicGroup) =
      {g : cyclicHyperbolicGroup | dist (g • UpperHalfPlane.I) UpperHalfPlane.I < 1} := by
    ext g
    simp only [mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      simp
    · intro hlt
      obtain ⟨k, hk⟩ := cyclicHyperbolicGroup_eq_dilation g
      rw [Subgroup.smul_def, hk, UpperHalfPlane.pslMk_smul, dist_dilation_smul_I] at hlt
      have hk0 : k = 0 := by
        have h1 : |(k : ℝ)| < ((1 : ℤ) : ℝ) := by simpa using hlt
        have h2 : |k| < 1 := by exact_mod_cast h1
        rw [abs_lt] at h2
        omega
      apply Subtype.ext
      rw [hk, hk0, Int.cast_zero, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one,
        Subgroup.coe_one]
  rw [hEq]
  have hcont : Continuous fun g : cyclicHyperbolicGroup ↦
      dist (g • UpperHalfPlane.I) UpperHalfPlane.I :=
    ((continuous_subtypeVal.smul continuous_const).dist continuous_const)
  exact isOpen_lt hcont continuous_const

/-- `cyclicHyperbolicGroup` acts freely on `ℍ`. -/
instance instIsCancelSMulCyclicHyperbolicGroup : IsCancelSMul cyclicHyperbolicGroup ℍ := by
  refine ⟨fun {g₁ g₂ z} h ↦ ?_⟩
  obtain ⟨k, hk⟩ := cyclicHyperbolicGroup_eq_dilation (g₂⁻¹ * g₁)
  have hfix : (g₂⁻¹ * g₁) • z = z := by
    rw [mul_smul, h, inv_smul_smul]
  have hle := abs_le_dist_dilation_smul (k : ℝ) z
  rw [← UpperHalfPlane.pslMk_smul, ← hk, ← Subgroup.smul_def, hfix, dist_self] at hle
  have hk0 : k = 0 := by
    have : (k : ℝ) = 0 := abs_nonpos_iff.1 hle
    exact_mod_cast this
  have h1 : g₂⁻¹ * g₁ = 1 := Subtype.ext <| by
    rw [hk, hk0, Int.cast_zero, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one,
      Subgroup.coe_one]
  exact (inv_mul_eq_one.1 h1).symm

/-- `cyclicHyperbolicGroup` admits a primitive closed geodesic (generated by `z ↦ e · z`). -/
theorem nonempty_primitiveGeodesic_cyclicHyperbolicGroup :
    Nonempty (PrimitiveGeodesic cyclicHyperbolicGroup) := by
  let γ₀ : cyclicHyperbolicGroup :=
    ⟨((dilation 1 : SL(2, ℝ)) : PSL(2, ℝ)),
      by rw [cyclicHyperbolicGroup_def]; exact Subgroup.mem_zpowers _⟩
  have hγ₀ : IsPrimitiveElement cyclicHyperbolicGroup γ₀ := by
    refine ⟨?_, fun δ m hm hδ ↦ ?_⟩
    · intro h
      have hd := congrArg (fun g : cyclicHyperbolicGroup ↦
        dist (g • UpperHalfPlane.I) UpperHalfPlane.I) h
      simp only [γ₀, Subgroup.smul_def, UpperHalfPlane.pslMk_smul, dist_dilation_smul_I,
        abs_one, one_smul, dist_self] at hd
      norm_num at hd
    · obtain ⟨k, hk⟩ := cyclicHyperbolicGroup_eq_dilation δ
      have hpow : ((δ ^ m : cyclicHyperbolicGroup) : PSL(2, ℝ)) =
          ((dilation ((k * m : ℤ) : ℝ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [Subgroup.coe_pow, hk, ← QuotientGroup.mk_pow, ← zpow_natCast, dilation_zpow]
        push_cast
        ring_nf
      have hdist := congrArg (fun g : PSL(2, ℝ) ↦ dist (g • UpperHalfPlane.I) UpperHalfPlane.I)
        (hpow.symm.trans (congrArg Subtype.val hδ))
      simp only [γ₀, UpperHalfPlane.pslMk_smul, dist_dilation_smul_I, abs_one] at hdist
      have habs : |k * (m : ℤ)| = 1 := by exact_mod_cast hdist
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)] at habs
      have hmk : (m : ℤ) ∣ 1 := ⟨|k|, by linarith⟩
      have hm1 : m = 1 := Nat.dvd_one.1 (by simpa using Int.natAbs_dvd_natAbs.2 hmk)
      omega
  exact ⟨PrimitiveGeodesic.mkOfElement hγ₀⟩

/-- **Sharpness (nontrivial hyperbolic group failing compactness).** `cyclicHyperbolicGroup` is
discrete, torsion-free, and admits primitive closed geodesics, yet fails `IsCocompactTorsionFree`
because `ℍ / ⟨z ↦ e · z⟩` is noncompact (the dilation-invariant ratio `Re(z) / Im(z)` is
unbounded). -/
theorem not_isCocompactTorsionFree_cyclicHyperbolicGroup :
    ¬ IsCocompactTorsionFree cyclicHyperbolicGroup := by
  intro h
  obtain ⟨R, hR, hcov⟩ := exists_pos_orbit_dist_le cyclicHyperbolicGroup
  let z : ℍ := UpperHalfPlane.mk ⟨Real.cosh R + 1, 1⟩ zero_lt_one
  obtain ⟨g, hg⟩ := hcov z
  obtain ⟨k, hk⟩ := cyclicHyperbolicGroup_eq_dilation g
  set w : ℍ := g • z
  have hre : w.re = Real.exp (k : ℝ) * (Real.cosh R + 1) := by
    change (g • z).re = _
    rw [Subgroup.smul_def, hk, UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_re,
      TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.re_ofReal_mul]
  have him : w.im = Real.exp (k : ℝ) := by
    change (g • z).im = _
    rw [Subgroup.smul_def, hk, UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_im,
      TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.im_ofReal_mul]
    simp [z]
  have hcosh_w : Real.cosh (dist w UpperHalfPlane.I) =
      (w.re ^ 2 + w.im ^ 2 + 1) / (2 * w.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, mul_one]
    have hw : w.im ≠ 0 := w.im_pos.ne'
    field_simp
  have hge : w.re / w.im ≤ Real.cosh (dist w UpperHalfPlane.I) := by
    rw [hcosh_w, div_le_div_iff₀ w.im_pos (by positivity)]
    nlinarith [sq_nonneg (w.re - 1), sq_nonneg w.im, w.im_pos]
  have hratio : w.re / w.im = Real.cosh R + 1 := by
    rw [hre, him, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  have hle : Real.cosh (dist w UpperHalfPlane.I) ≤ Real.cosh R :=
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hR]; exact hg)
  linarith

end BaseCasesAndSharpness

end TauCeti.Fuchsian
