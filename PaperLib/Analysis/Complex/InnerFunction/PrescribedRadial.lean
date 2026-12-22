module

public import PaperLib.Analysis.Complex.InnerFunction.BoundaryExtension

import PaperLib.Analysis.Complex.InnerFunction.BermanRadialOne
import PaperLib.Analysis.Complex.InnerFunction.BermanRadialZero
import PaperLib.Analysis.Complex.InnerFunction.NicolauPrescribedRadial
import PaperLib.Analysis.Complex.InnerFunction.NullSetPotential
import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.Complex.InnerFunction.SchurNevanlinnaInner
import PaperLib.Analysis.Complex.InnerFunction.SchurNevanlinnaMatrix
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
import Mathlib.Analysis.PSeries

/-!
# Prescribed Radial Limits of Blaschke Products: Theorems of Berman and Nicolau

This leaf module proves three classical theorems on prescribed radial boundary limits of Blaschke
products in $H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with their joint corollaries, base cases,
and hypothesis-sharpness counterexamples:

1. **Berman's radial-zero and radial-one Blaschke existence theorems**
   (`Complex.berman_exists_blaschke_radial_zero`, `Complex.berman_exists_blaschke_radial_one`):
   for every measure-zero $F_\sigma \cap G_\delta$ subset $E \subseteq S^1$, there exist Blaschke
   elements $B_0$ and $B_1$ in $H^\infty_b(B(0, 1))$ such that $B_0$ extends analytically across
   $S^1 \setminus \overline{E}$ with exact radial-zero locus $E$, and $B_1$ has exact radial-one
   locus $E$ (Berman 1985; Nicolau 1991).
2. **Nicolau's prescribed radial-limit Blaschke theorem**
   (`Complex.nicolau_exists_blaschke_prescribed_radial_diff`):
   given a subset $E \subseteq S^1$, a Blaschke element $B_0$ extending analytically across
   $S^1 \setminus \overline{E}$ with radial limit $0$ on $E$, an element $f_1 \ne 1$ with
   $\|f_1\| \le 1$ and radial limit $1$ on $E$, and any $g \in H^\infty_b(B(0, 1))$ with
   $\|g\| \le 1$, there exists a Blaschke element $I$ extending analytically across
   $S^1 \setminus \overline{E}$ such that $I - g$ has radial limit $0$ at every point of $E$
   (Nicolau 1991).
3. **Combined corollaries**:
   - `Complex.berman_exists_blaschke_radial_zero_and_one`: simultaneous existence of $B_0$ and
     $B_1$.
   - `Complex.nicolau_exists_blaschke_prescribed_radial_diff_of_fsigma_gdelta`: direct deduction
     of Nicolau's Blaschke approximation for every measure-zero $F_\sigma \cap G_\delta$ set $E$
     and every $g$ with $\|g\| \le 1$.
4. **Explicit base cases and hypothesis-sharpness counterexamples**:
   - `Complex.berman_empty_unconditional`: explicit realization of Berman's conclusions for
     $E = \emptyset$ by $B_0 = 1$ and $B_1 = -1$.
   - `Complex.berman_singleton_one_unconditional`: explicit realization of Berman's hypotheses
     and conclusions for $E = \{1\}$ via `Complex.hInftyCoord` and the explicit infinite Blaschke
     product with zeros $a_n = 1 - 1 / (n + 2)^2$.
   - `Complex.not_exists_blaschke_radial_zero_of_measure_ne_zero` and
     `Complex.not_exists_blaschke_radial_zero_univ_sharpness`: F. Riesz obstruction showing that
     no positive-measure subset (in particular $E = S^1$) admits a Blaschke product with radial
     limit $0$ everywhere on $E$.
   - `Complex.nicolau_const_circle_unconditional` and
     `Complex.not_exists_blaschke_prescribed_radial_diff_two_sharpness`: unimodular constant base
     case for Nicolau's theorem and sharpness of $\|g\| \le 1$ witnessed on $E = \{1\}$ by
     $g = 2$.

## Main declarations

- `Complex.ExtendsAnalyticallyComplClosure`
- `Complex.berman_exists_blaschke_radial_zero`, `Complex.berman_exists_blaschke_radial_one`,
  `Complex.nicolau_exists_blaschke_prescribed_radial_diff`
- `Complex.berman_exists_blaschke_radial_zero_and_one`,
  `Complex.nicolau_exists_blaschke_prescribed_radial_diff_of_fsigma_gdelta`
- `Complex.berman_empty_unconditional`, `Complex.berman_singleton_one_unconditional`
- `Complex.not_exists_blaschke_radial_zero_of_measure_ne_zero`,
  `Complex.not_exists_blaschke_radial_zero_univ_sharpness`
- `Complex.nicolau_const_circle_unconditional`,
  `Complex.not_exists_blaschke_prescribed_radial_diff_two_sharpness`

## References

* Arthur Danielyan, Spyros Pasias, *On a boundary property of Blaschke products*,
  arXiv:2110.10297 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology PaperLib.Complex

namespace Complex

/-! ### 1. Boundary Analytic Continuation Across $S^1 \setminus \overline{E}$ and Helpers -/

/-- Analytic extension of a bounded holomorphic element $B \in H^\infty_b(B(0, 1))$ across the
complement $S^1 \setminus \overline{E}$ of the closure of $E \subseteq S^1$. -/
def ExtendsAnalyticallyComplClosure (B : HInftyBanachAlg (ball (0 : ℂ) 1))
    (E : Set Circle) : Prop :=
  ExtendsAnalyticallyAcross (bcfZeroExtend B.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ)

/-- Explicit propositional formula for `Complex.ExtendsAnalyticallyComplClosure`. -/
theorem extendsAnalyticallyComplClosure_def
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (E : Set Circle) :
    ExtendsAnalyticallyComplClosure B E =
      ExtendsAnalyticallyAcross (bcfZeroExtend B.val)
        (((↑) : Circle → ℂ) '' (closure E)ᶜ) := by
  rfl

/-- Definitional characterization of `Complex.ExtendsAnalyticallyComplClosure`. -/
@[simp, grind =] theorem extendsAnalyticallyComplClosure_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} {E : Set Circle} :
    ExtendsAnalyticallyComplClosure B E ↔
      ExtendsAnalyticallyAcross (bcfZeroExtend B.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) := by
  rfl

private lemma bcfZeroExtend_algebraMap_of_mem (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).val z = c := by
  rw [Algebra.algebraMap_eq_smul_one, bcfZeroExtend_smul_of_mem c _ hz,
    bcfZeroExtend_one_of_mem hz, mul_one]

private lemma hasFiniteRadialLimitAt_algebraMap (c : ℂ) (ζ : Circle) :
    HasFiniteRadialLimitAt
      (bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).val) (ζ : ℂ) c :=
  (HasFiniteRadialLimitAt.const (ζ : ℂ) c).congr_ball
    (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)) fun _ hz ↦
    (bcfZeroExtend_algebraMap_of_mem c hz).symm

private lemma hasFiniteRadialLimitAt_one (ζ : Circle) :
    HasFiniteRadialLimitAt (bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).val) (ζ : ℂ) 1 :=
  (HasFiniteRadialLimitAt.const (ζ : ℂ) 1).congr_ball
    (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)) fun _ hz ↦
    (bcfZeroExtend_one_of_mem hz).symm

private lemma extendsAnalyticallyAcross_algebraMap (c : ℂ) (A : Set ℂ) :
    ExtendsAnalyticallyAcross
      (bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).val) A :=
  (ExtendsAnalyticallyAcross.const c A).congr_ball fun _ hz ↦
    (bcfZeroExtend_algebraMap_of_mem c hz).symm

private lemma extendsAnalyticallyAcross_one (A : Set ℂ) :
    ExtendsAnalyticallyAcross (bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).val) A :=
  (ExtendsAnalyticallyAcross.const 1 A).congr_ball fun _ hz ↦
    (bcfZeroExtend_one_of_mem hz).symm

private lemma image_coe_univ_eq_unitCircleSet :
    (((↑) : Circle → ℂ) '' (Set.univ : Set Circle)) = unitCircleSet := by
  ext z
  refine ⟨fun ⟨ζ, _, hζ⟩ ↦ hζ ▸ mem_unitCircleSet_iff.mpr (Circle.norm_coe ζ), fun hz ↦ ?_⟩
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr (mem_unitCircleSet_iff.mp hz)⟩, trivial, rfl⟩

private lemma unitCircleMeasure_unitCircleSet_eq_one :
    unitCircleMeasure unitCircleSet = 1 := by
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hcompl : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
  have hadd := measure_add_measure_compl (μ := unitCircleMeasure) measurableSet_unitCircleSet
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

private lemma exists_notMem_of_unitCircleMeasure_image_eq_zero {E : Set Circle}
    (hE_null : unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0) : ∃ ζ : Circle, ζ ∉ E := by
  by_contra h
  push Not at h
  have hE_univ : E = Set.univ := Set.eq_univ_of_forall h
  rw [hE_univ, image_coe_univ_eq_unitCircleSet, unitCircleMeasure_unitCircleSet_eq_one] at hE_null
  exact one_ne_zero hE_null

/-! ### 2. Berman's Radial-Zero Theorem and F. Riesz Sharpness -/

/-- **Berman's Radial-Zero Blaschke Existence Theorem**: for every measure-zero $F_\sigma \cap
G_\delta$ subset $E \subseteq S^1$, there exists a Blaschke element $B_0 \in H^\infty_b(B(0, 1))$
that extends analytically across $S^1 \setminus \overline{E}$ and has finite radial limit $0$ at
$\zeta \in S^1$ if and only if $\zeta \in E$.

References: R. D. Berman (1985), *The sets of fixed radial limit value for inner functions*,
Illinois J. Math. 29 (1985), no. 2, 191–219, Theorems 1.1 and 4.1; see also A. Nicolau (1991),
*Blaschke products with prescribed radial limits*, Bull. London Math. Soc. 23 (1991), 249–255,
p. 250. -/
theorem berman_exists_blaschke_radial_zero {E : Set Circle}
    (hE_null : unitCircleMeasure ((↑) '' E) = 0)
    (hE_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 E) (hE_gdelta : IsGδ E) :
    ∃ B₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧ ExtendsAnalyticallyComplClosure B₀ E ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 ↔ ζ ∈ E := by
  obtain ⟨F, U, δ, hF_closed, hE_eq_iUnion, hF_null, _, hU_anti, hE_eq_iInter, hδ_pos, hδ_sep⟩ :=
    exists_isClosed_isOpen_of_fsigma_gdelta_null hE_null hE_fsigma hE_gdelta
  exact exists_blaschke_radial_zero_of_atomic_potentials hF_closed hE_eq_iUnion hU_anti
    hE_eq_iInter hδ_pos hδ_sep fun n hne ↦
      exists_atomic_poisson_tendsto_atTop_uniform_of_isCompact_null (hF_closed n) hne (hF_null n)

/-- **F. Riesz Positive-Measure Obstruction**: under standard Lean axioms, if $E \subseteq S^1$
has nonzero normalized arc-length measure `Complex.unitCircleMeasure ((↑) '' E) ≠ 0`, then no
Blaschke element $B_0 \in H^\infty_b(B(0, 1))$ can have finite radial limit $0$ at every point of
$E$. -/
theorem not_exists_blaschke_radial_zero_of_measure_ne_zero {E : Set Circle}
    (hE_pos : unitCircleMeasure (((↑) : Circle → ℂ) '' E) ≠ 0) :
    ¬ ∃ B₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 := by
  rintro ⟨B₀, hB₀, hrad⟩
  have hae : ∀ᵐ z ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B₀.val ((r : ℂ) * z)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    ae_unitCircleMeasure_iff_ae_unitAddCircle.mpr hB₀.isInnerElement.ae_tendsto_norm_radial_one
  have hsub : (((↑) : Circle → ℂ) '' E) ⊆
      {z : ℂ | ¬ Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B₀.val ((r : ℂ) * z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 1)} := by
    rintro _ ⟨ζ, hζ, rfl⟩ h1
    have h0 : Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend B₀.val ((r : ℂ) * (ζ : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (hasFiniteRadialLimitAt_iff.mp (hrad ζ hζ)).norm
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  exact hE_pos (measure_mono_null hsub (ae_iff.mp hae))

/-- **Sharpness of the Null-Measure Hypothesis in Berman's Theorem**: under standard Lean axioms,
the full unit circle `Set.univ : Set Circle` is both $F_\sigma$ and $G_\delta$, yet admits no
Blaschke element having finite radial limit $0$ at every point. -/
theorem not_exists_blaschke_radial_zero_univ_sharpness :
    PaperLib.Descriptive.IsBoldfaceSigma0 2 (Set.univ : Set Circle) ∧
    IsGδ (Set.univ : Set Circle) ∧
    ¬ ∃ B₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      ∀ ζ ∈ (Set.univ : Set Circle), HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 := by
  refine ⟨PaperLib.Descriptive.IsBoldfaceSigma0.univ, isOpen_univ.isGδ,
    not_exists_blaschke_radial_zero_of_measure_ne_zero ?_⟩
  rw [image_coe_univ_eq_unitCircleSet, unitCircleMeasure_unitCircleSet_eq_one]
  exact one_ne_zero

/-! ### 3. Berman's Radial-One Theorem and Simultaneous Corollary -/

/-- **Berman's Radial-One Blaschke Existence Theorem**: for every measure-zero $F_\sigma \cap
G_\delta$ subset $E \subseteq S^1$, there exists a Blaschke element $B_1 \in H^\infty_b(B(0, 1))$
whose exact set of unit-circle points with finite radial limit $1$ is $E$.

References: R. D. Berman (1985), *The sets of fixed radial limit value for inner functions*,
Illinois J. Math. 29 (1985), no. 2, 191–219, Theorems 1.1 and 4.1; see also A. Nicolau (1991),
*Blaschke products with prescribed radial limits*, Bull. London Math. Soc. 23 (1991), 249–255,
p. 250. -/
theorem berman_exists_blaschke_radial_one {E : Set Circle}
    (hE_null : unitCircleMeasure ((↑) '' E) = 0)
    (hE_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 E) (hE_gdelta : IsGδ E) :
    ∃ B₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₁ ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₁.val) (ζ : ℂ) 1 ↔ ζ ∈ E := by
  obtain ⟨F, U, δ, hF_closed, hE_eq_iUnion, hF_null, _, hU_anti, hE_eq_iInter, hδ_pos, hδ_sep⟩ :=
    exists_isClosed_isOpen_of_fsigma_gdelta_null hE_null hE_fsigma hE_gdelta
  exact exists_blaschke_radial_one_of_atomic_potentials hE_null hF_closed hE_eq_iUnion hU_anti
    hE_eq_iInter hδ_pos hδ_sep fun n hne ↦
      exists_atomic_poisson_tendsto_atTop_uniform_of_isCompact_null (hF_closed n) hne (hF_null n)

/-- **Simultaneous Radial-Zero and Radial-One Blaschke Elements**: for every measure-zero
$F_\sigma \cap G_\delta$ subset $E \subseteq S^1$, there exist Blaschke elements $B_0, B_1 \in
H^\infty_b(B(0, 1))$ such that $B_0$ extends analytically across $S^1 \setminus \overline{E}$ with
exact radial-zero locus $E$, and $B_1$ has exact radial-one locus $E$. -/
theorem berman_exists_blaschke_radial_zero_and_one {E : Set Circle}
    (hE_null : unitCircleMeasure ((↑) '' E) = 0)
    (hE_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 E)
    (hE_gdelta : IsGδ E) :
    ∃ B₀ B₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      IsBlaschkeElement B₁ ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend B₀.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      (∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 ↔ ζ ∈ E) ∧
      (∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₁.val) (ζ : ℂ) 1 ↔ ζ ∈ E) := by
  obtain ⟨B₀, hB₀, hB₀_ext, hB₀_rad⟩ :=
    berman_exists_blaschke_radial_zero hE_null hE_fsigma hE_gdelta
  obtain ⟨B₁, hB₁, hB₁_rad⟩ :=
    berman_exists_blaschke_radial_one hE_null hE_fsigma hE_gdelta
  exact ⟨B₀, B₁, hB₀, hB₁, hB₀_ext, hB₀_rad, hB₁_rad⟩

/-! ### 4. Nicolau's Prescribed Radial-Limit Theorem and Corollary -/

private lemma exists_ball_pt_avoiding_countable {z₁ : ball (0 : ℂ) 1} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ball z₁.val δ ⊆ ball (0 : ℂ) 1) {S : Set ℂ} (hS : S.Countable) :
    ∃ z₀ : ball (0 : ℂ) 1, z₀.val ∈ ball z₁.val δ ∧ z₀.val ∉ S := by
  let φ : ℝ → ℂ := fun t ↦ z₁.val + (t : ℂ)
  have hφ_inj : Function.Injective φ := fun s t h ↦
    Complex.ofReal_injective (add_left_cancel h)
  have hpre : (φ ⁻¹' S).Countable := hS.preimage hφ_inj
  have hnot : ¬ (Ioo (0 : ℝ) δ ⊆ φ ⁻¹' S) := fun hsubS ↦ by
    have hvol0 : volume (Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsubS (hpre.measure_zero volume)
    rw [Real.volume_Ioo, sub_zero] at hvol0
    exact (ENNReal.ofReal_pos.mpr hδ).ne' hvol0
  obtain ⟨t, ht_Ioo, ht_not⟩ := Set.not_subset.mp hnot
  have hmem_δ : φ t ∈ ball z₁.val δ := by
    rw [mem_ball, dist_eq_norm]
    simp only [φ, add_sub_cancel_left, Complex.norm_of_nonneg ht_Ioo.1.le]
    exact ht_Ioo.2
  exact ⟨⟨φ t, hsub hmem_δ⟩, hmem_δ, ht_not⟩

private lemma norm_one_add_div_two_add_norm_one_sub_sq_div_eight_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖1 + v‖ / 2 + ‖1 - v‖ ^ 2 / 8 ≤ 1 := by
  have hpar : ‖(1 : ℂ) + v‖ ^ 2 + ‖(1 : ℂ) - v‖ ^ 2 = 2 * (1 + ‖v‖ ^ 2) := by
    have h1 := parallelogram_law_with_norm ℝ (1 : ℂ) v
    rw [norm_one, one_pow] at h1
    linarith
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  nlinarith [sq_nonneg (2 - ‖(1 : ℂ) + v‖)]

/-- **Nicolau's Prescribed Radial-Limit Blaschke Theorem**: given $E \subseteq S^1$, a Blaschke
element $B_0$ extending analytically across $S^1 \setminus \overline{E}$ with radial limit $0$ on
$E$, an element $f_1 \in H^\infty_b(B(0, 1))$ with $\|f_1\| \le 1$, $f_1 \ne 1$, and radial limit
$1$ on $E$, and any $g \in H^\infty_b(B(0, 1))$ with $\|g\| \le 1$, there exists a Blaschke
element $I \in H^\infty_b(B(0, 1))$ extending analytically across $S^1 \setminus \overline{E}$
such that $I - g$ has finite radial limit $0$ at every point of $E$.

Reference: A. Nicolau (1991), *Blaschke products with prescribed radial limits*, Bull. London
Math. Soc. 23 (1991), 249–255, Proposition on p. 251. -/
theorem nicolau_exists_blaschke_prescribed_radial_diff {E : Set Circle}
    {B₀ f₁ g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB₀ : IsBlaschkeElement B₀) (hB₀_ext : ExtendsAnalyticallyComplClosure B₀ E)
    (hB₀_rad : ∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0)
    (hf₁_norm : ‖f₁‖ ≤ 1) (hf₁_ne : f₁ ≠ 1)
    (hf₁_rad : ∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend f₁.val) (ζ : ℂ) 1)
    (hg_norm : ‖g‖ ≤ 1) :
    ∃ I : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement I ∧ ExtendsAnalyticallyComplClosure I E ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt
        (fun z ↦ bcfZeroExtend I.val z - bcfZeroExtend g.val z) (ζ : ℂ) 0 := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨ζE, hζE⟩
  · exact ⟨1, isInterpolatingBlaschkeElement_one.isBlaschkeElement,
      extendsAnalyticallyComplClosure_iff.mpr (extendsAnalyticallyAcross_one _),
      fun _ h ↦ False.elim h⟩
  rcases isBlaschkeElement_iff.mp hB₀ with ⟨u, A, hA, rfl⟩ | ⟨u, a, ha, rfl⟩
  · exfalso
    have hζE_sph : (ζE : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζE)
    have hzeros : blaschkeElementZeros (finiteBlaschkeHInfty u hA) = {z : ℂ | z ∈ A} :=
      blaschkeElementZeros_finiteBlaschkeHInfty u hA
    have hfin : ({z : ℂ | z ∈ A} : Set ℂ).Finite := by
      classical
      have : ({z : ℂ | z ∈ A} : Set ℂ) = (A.toFinset : Set ℂ) := by
        ext z; simp
      rw [this]; exact A.toFinset.finite_toSet
    have hnot_cl : (ζE : ℂ) ∉ closure (blaschkeElementZeros (finiteBlaschkeHInfty u hA)) := by
      rw [hzeros, hfin.isClosed.closure_eq]
      intro hmem
      have hlt := hA (ζE : ℂ) hmem
      linarith [Circle.norm_coe ζE]
    obtain ⟨d, hd⟩ := (hB₀.exists_hasUnrestrictedDiskLimitAt_iff_notMem_closure hζE_sph).mpr hnot_cl
    have hd0 : d = 0 := (hd.hasFiniteRadialLimitAt hζE_sph).unique (hB₀_rad ζE hζE)
    have hd1 : ‖d‖ = 1 := hB₀.norm_eq_one_of_hasUnrestrictedDiskLimitAt hζE_sph hd
    simp [hd0] at hd1
  let G : HInftyBanachAlg (ball (0 : ℂ) 1) := ((1 / 2 : ℂ) • (1 + f₁)) * g
  let w : HInftyBanachAlg (ball (0 : ℂ) 1) := (1 / 8 : ℂ) • ((1 - f₁) * (1 - f₁))
  have hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1 := fun z ↦ by
    have hf1_pt : ‖f₁.val z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm f₁.val z).trans hf₁_norm
    have hg_pt : ‖g.val z‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm g.val z).trans hg_norm
    have hG_le : ‖G.val z‖ ≤ ‖(1 : ℂ) + f₁.val z‖ / 2 := by
      change ‖(1 / 2 : ℂ) * (1 + f₁.val z) * g.val z‖ ≤ _
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      nlinarith [norm_nonneg ((1 : ℂ) + f₁.val z)]
    have hw_eq : ‖w.val z‖ = ‖(1 : ℂ) - f₁.val z‖ ^ 2 / 8 := by
      change ‖(1 / 8 : ℂ) * ((1 - f₁.val z) * (1 - f₁.val z))‖ = _
      rw [norm_mul, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]; ring
    linarith [norm_one_add_div_two_add_norm_one_sub_sq_div_eight_le_one hf1_pt]
  have hw_ne_zero_pt : ∃ z₁ : ball (0 : ℂ) 1, w.val z₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hf₁_ne
    refine Subtype.ext (BoundedContinuousFunction.ext fun z ↦ ?_)
    have hz := h z
    change (1 / 8 : ℂ) * ((1 - f₁.val z) * (1 - f₁.val z)) = 0 at hz
    have h18 : (1 / 8 : ℂ) ≠ 0 := by norm_num
    have hsub0 : 1 - f₁.val z = 0 := by
      rcases mul_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_left h18) with h0 | h0 <;> exact h0
    exact sub_eq_zero.mp hsub0 |>.symm
  obtain ⟨z₁, hz₁_ne⟩ := hw_ne_zero_pt
  have hw_open : IsOpen {z : ball (0 : ℂ) 1 | w.val z ≠ 0} :=
    isOpen_ne_fun w.val.continuous continuous_const
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hw_open z₁ hz₁_ne
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₁.val z₁.property
  obtain ⟨z₀, hz₀_ball, hz₀_notRange⟩ := exists_ball_pt_avoiding_countable
    (lt_min hε_pos hρ₁_pos) ((Metric.ball_subset_ball (min_le_right _ _)).trans hρ₁_sub)
    (Set.countable_range a)
  have hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0 := by
    intro h0
    have hmem : z₀.val ∈ blaschkeElementZeros (blaschkeSeqHInfty 1 ha) :=
      mem_blaschkeElementZeros_iff.mpr ⟨z₀.property, h0⟩
    rw [blaschkeElementZeros_blaschkeSeqHInfty 1 ha] at hmem
    exact hz₀_notRange hmem
  have hw_z₀ : w.val z₀ ≠ 0 :=
    hε_sub ((Metric.mem_ball.mpr ((Metric.mem_ball.mp hz₀_ball).trans_le (min_le_left _ _))))
  obtain ⟨u₀, b, PN, QN, RN, SN, P, Q, R, S, aH, bH, cH, dH, I,
    _, hΩ_sub, hb_props, hb_lim, hb_tail, hWN_diff, hWN_cont, hRN_z₀, hWN_sph, hWN_jc,
    hWN_det, hWN_fwd, _, hW_lim, ha_norm, hb_norm, hc_norm, hd_norm, hABCD,
    ha_nz_hb_lt, hdet, hI_norm, hI_eq, hI_ext, hIG_le, hc_mem, hK_surj⟩ :=
    exists_schurNevanlinna_potapov_limit ha hGw hB_z₀ hw_z₀
  have hball_sub :
      ball (0 : ℂ) 1 ⊆ {z : ℂ | ∀ ζ ∈ closure (Set.range a), starRingEnd ℂ ζ * z ≠ 1} :=
    subset_union_left.trans hΩ_sub
  have hI_inner : ∀ lam : Circle, IsInnerElement (I lam) :=
    isInnerElement_of_schurNevanlinna_limit ha hGw hB_z₀ hw_z₀
      (fun k ↦ (hb_props k).2.1) hb_lim hb_tail
      (fun N ↦ ⟨(hWN_diff N).1.mono hball_sub, (hWN_diff N).2.1.mono hball_sub,
        (hWN_diff N).2.2.1.mono hball_sub, (hWN_diff N).2.2.2.mono hball_sub⟩)
      hWN_cont hRN_z₀ hWN_sph hWN_jc hWN_det hWN_fwd
      ⟨hW_lim.1.mono hball_sub, hW_lim.2.1.mono hball_sub,
        hW_lim.2.2.1.mono hball_sub, hW_lim.2.2.2.mono hball_sub⟩
      hABCD (fun z ↦ (ha_nz_hb_lt z).2) hI_norm hI_eq
  obtain ⟨lam, hI_bl⟩ := exists_blaschke_of_schurNevanlinna_family ha ha_norm hb_norm hc_norm
    hd_norm (fun z ↦ (ha_nz_hb_lt z).1) (fun z ↦ (ha_nz_hb_lt z).2) ⟨u₀, hdet⟩ hI_eq hI_inner
    hK_surj hc_mem
  have hcompl_sub : (((↑) : Circle → ℂ) '' (closure E)ᶜ) ⊆
      sphere (0 : ℂ) 1 \ closure (Set.range a) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ_sph : (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)
    obtain ⟨d, hd⟩ :=
      (extendsAnalyticallyComplClosure_iff.mp hB₀_ext).exists_hasUnrestrictedDiskLimitAt
        ⟨ζ, hζ, rfl⟩
    have hnot := hB₀.notMem_closure_blaschkeElementZeros_of_hasUnrestrictedDiskLimitAt hζ_sph hd
    rw [blaschkeElementZeros_blaschkeSeqHInfty u ha] at hnot
    exact ⟨hζ_sph, hnot⟩
  refine ⟨I lam, hI_bl,
    extendsAnalyticallyComplClosure_iff.mpr ((hI_ext lam).mono hcompl_sub), fun ζ hζ ↦ ?_⟩
  rw [hasFiniteRadialLimitAt_iff]
  have hB₀_lim :
      Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend (blaschkeSeqHInfty u ha).val ((r : ℂ) * (ζ : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (hasFiniteRadialLimitAt_iff.mp (hB₀_rad ζ hζ)).norm
  have hf₁_lim : Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend f₁.val ((r : ℂ) * (ζ : ℂ)) - 1‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 := ((hasFiniteRadialLimitAt_iff.mp (hf₁_rad ζ hζ)).sub
      (tendsto_const_nhds (x := (1 : ℂ)))).norm
    simpa using h1
  have hrhs : Tendsto (fun r : ℝ ↦
      4 * ‖bcfZeroExtend (blaschkeSeqHInfty u ha).val ((r : ℂ) * (ζ : ℂ))‖ +
        (1 / 2 : ℝ) * ‖bcfZeroExtend f₁.val ((r : ℂ) * (ζ : ℂ)) - 1‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hB₀_lim).add (tendsto_const_nhds.mul hf₁_lim)
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hz_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
    exact hr.2
  set z' : ball (0 : ℂ) 1 := ⟨(r : ℂ) * (ζ : ℂ), hz_ball⟩
  rw [bcfZeroExtend_of_mem _ hz_ball, bcfZeroExtend_of_mem _ hz_ball,
    bcfZeroExtend_of_mem _ hz_ball, bcfZeroExtend_of_mem _ hz_ball]
  have hB_eq : ‖(blaschkeSeqHInfty 1 ha).val z'‖ = ‖(blaschkeSeqHInfty u ha).val z'‖ := by
    rw [norm_blaschkeSeqHInfty_apply, norm_blaschkeSeqHInfty_apply]
  have hGg_le : ‖G.val z' - g.val z'‖ ≤ (1 / 2 : ℝ) * ‖f₁.val z' - 1‖ := by
    have hsub_eq : G.val z' - g.val z' = (1 / 2 : ℂ) * (f₁.val z' - 1) * g.val z' := by
      change (1 / 2 : ℂ) * (1 + f₁.val z') * g.val z' - g.val z' = _
      ring
    have hg_pt : ‖g.val z'‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm g.val z').trans hg_norm
    rw [hsub_eq, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [norm_nonneg (f₁.val z' - 1)]
  calc ‖(I lam).val z' - g.val z'‖
      = ‖((I lam).val z' - G.val z') + (G.val z' - g.val z')‖ := by ring_nf
    _ ≤ ‖(I lam).val z' - G.val z'‖ + ‖G.val z' - g.val z'‖ := norm_add_le _ _
    _ ≤ 4 * ‖(blaschkeSeqHInfty 1 ha).val z'‖ + (1 / 2 : ℝ) * ‖f₁.val z' - 1‖ :=
        add_le_add (hIG_le lam z') hGg_le
    _ = 4 * ‖(blaschkeSeqHInfty u ha).val z'‖ + (1 / 2 : ℝ) * ‖f₁.val z' - 1‖ := by rw [hB_eq]

/-- **Prescribed Radial Limits on Measure-Zero $F_\sigma \cap G_\delta$ Sets**: for every
measure-zero $F_\sigma \cap G_\delta$ subset $E \subseteq S^1$ and every $g \in
H^\infty_b(B(0, 1))$ with $\|g\| \le 1$, there exists a Blaschke element $I \in
H^\infty_b(B(0, 1))$ extending analytically across $S^1 \setminus \overline{E}$ such that $I - g$
has finite radial limit $0$ at every point of $E$. -/
theorem nicolau_exists_blaschke_prescribed_radial_diff_of_fsigma_gdelta {E : Set Circle}
    (hE_null : unitCircleMeasure ((↑) '' E) = 0)
    (hE_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 E)
    (hE_gdelta : IsGδ E)
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_norm : ‖g‖ ≤ 1) :
    ∃ I : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement I ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend I.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt
        (fun z ↦ bcfZeroExtend I.val z - bcfZeroExtend g.val z) (ζ : ℂ) 0 := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hB₀_ext, hB₀_rad, hB₁_rad⟩ :=
    berman_exists_blaschke_radial_zero_and_one hE_null hE_fsigma hE_gdelta
  obtain ⟨ζ₀, hζ₀⟩ := exists_notMem_of_unitCircleMeasure_image_eq_zero hE_null
  have hB₁_ne : B₁ ≠ 1 := by
    intro hEq
    exact hζ₀ ((hB₁_rad ζ₀).mp (hEq ▸ hasFiniteRadialLimitAt_one ζ₀))
  exact nicolau_exists_blaschke_prescribed_radial_diff hB₀
    (extendsAnalyticallyComplClosure_iff.mpr hB₀_ext)
    (fun ζ hζ ↦ (hB₀_rad ζ).mpr hζ) hB₁.norm_le_one hB₁_ne
    (fun ζ hζ ↦ (hB₁_rad ζ).mpr hζ) hg_norm

/-! ### 5. Unconditional Base Cases and Nicolau Norm Sharpness -/

/-- **Berman Base Case ($E = \emptyset$)**: under standard Lean axioms, for
$E = \emptyset \subseteq S^1$, the unimodular constant Blaschke elements $B_0 = 1$ and $B_1 = -1$
satisfy all hypotheses and conclusions of Berman's radial-zero and radial-one Blaschke existence
theorems. -/
theorem berman_empty_unconditional :
    let E : Set Circle := ∅
    let B₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := 1
    let B₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (-1 : ℂ)
    unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0 ∧
    PaperLib.Descriptive.IsBoldfaceSigma0 2 E ∧
    IsGδ E ∧
    IsBlaschkeElement B₀ ∧
    ExtendsAnalyticallyAcross (bcfZeroExtend B₀.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
    (∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 ↔ ζ ∈ E) ∧
    IsBlaschkeElement B₁ ∧
    (∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₁.val) (ζ : ℂ) 1 ↔ ζ ∈ E) := by
  dsimp only
  let uNeg : Circle := ⟨(-1 : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hemp : (((↑) : Circle → ℂ) '' (∅ : Set Circle)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ ↦ h
  have hB₀_blaschke : IsBlaschkeElement (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) :=
    isInterpolatingBlaschkeElement_one.isBlaschkeElement
  have hB₁_blaschke :
      IsBlaschkeElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (-1 : ℂ)) :=
    (isInterpolatingBlaschkeElement_algebraMap uNeg).isBlaschkeElement
  refine ⟨by rw [hemp, measure_empty], PaperLib.Descriptive.IsBoldfaceSigma0.empty,
    isOpen_empty.isGδ,
    hB₀_blaschke, extendsAnalyticallyAcross_one _, fun ζ ↦ ?_, hB₁_blaschke, fun ζ ↦ ?_⟩
  · refine ⟨fun h0 ↦ False.elim ?_, fun h ↦ False.elim h⟩
    exact one_ne_zero ((hasFiniteRadialLimitAt_one ζ).unique h0)
  · refine ⟨fun h1 ↦ False.elim ?_, fun h ↦ False.elim h⟩
    have hEq := (hasFiniteRadialLimitAt_algebraMap (-1 : ℂ) ζ).unique h1
    norm_num at hEq

private noncomputable def singletonZeroReal (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2) ^ 2

private noncomputable def singletonZeroSeq (n : ℕ) : ℂ := (singletonZeroReal n : ℂ)

private lemma singletonZeroReal_pos (n : ℕ) : 0 < singletonZeroReal n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hdiv : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2
  dsimp [singletonZeroReal]; linarith

private lemma singletonZeroReal_lt_one (n : ℕ) : singletonZeroReal n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma singletonZeroReal_strictMono : StrictMono singletonZeroReal := by
  intro m n hmn
  dsimp [singletonZeroReal]
  have hlt : ((m : ℝ) + 2) ^ 2 < ((n : ℝ) + 2) ^ 2 := by
    have hm : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiv : 1 / ((n : ℝ) + 2) ^ 2 < 1 / ((m : ℝ) + 2) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  linarith

private lemma tendsto_singletonZeroReal : Tendsto singletonZeroReal atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [one_div, sq, mul_inv] using hsq.mul hsq
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  exact h1

private lemma isBlaschkeSeq_singletonZeroSeq : IsBlaschkeSeq singletonZeroSeq := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [mem_ball_zero_iff, singletonZeroSeq, Complex.norm_of_nonneg (singletonZeroReal_pos n).le]
    exact singletonZeroReal_lt_one n
  · have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr hsum
    refine hshift.congr fun n ↦ ?_
    rw [singletonZeroSeq, Complex.norm_of_nonneg (singletonZeroReal_pos n).le]
    dsimp [singletonZeroReal]; ring

private lemma closure_range_singletonZeroSeq_inter_sphere :
    ∀ ζ : Circle, ζ ≠ 1 → (ζ : ℂ) ∉ closure (Set.range singletonZeroSeq) := by
  intro ζ hζ hmem
  have hlim : Tendsto singletonZeroSeq atTop (𝓝 (1 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp tendsto_singletonZeroReal
    rw [Complex.ofReal_one] at h
    exact h
  have hζ_ne : (ζ : ℂ) ≠ 1 := fun h ↦ hζ (Subtype.ext h)
  obtain ⟨u, hu⟩ := Metric.tendsto_atTop.mp hlim (dist (ζ : ℂ) 1 / 2)
    (half_pos (dist_pos.mpr hζ_ne))
  have hfinite_dist : ∃ δ > 0, ∀ n < u, δ ≤ dist (ζ : ℂ) (singletonZeroSeq n) := by
    by_cases hu0 : u = 0
    · exact ⟨1, zero_lt_one, fun n hn ↦ False.elim (by omega)⟩
    · have hne : (Finset.range u).Nonempty := Finset.nonempty_range_iff.mpr hu0
      obtain ⟨n₀, hn₀, hmin⟩ :=
        (Finset.range u).exists_min_image (fun n ↦ dist (ζ : ℂ) (singletonZeroSeq n)) hne
      have hpos : 0 < dist (ζ : ℂ) (singletonZeroSeq n₀) := by
        rw [dist_pos]
        intro hEq
        have h1 : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
        have hlt : ‖singletonZeroSeq n₀‖ < 1 :=
          mem_ball_zero_iff.mp (isBlaschkeSeq_singletonZeroSeq.1 n₀)
        linarith [hEq ▸ h1]
      exact ⟨dist (ζ : ℂ) (singletonZeroSeq n₀), hpos,
        fun n hn ↦ hmin n (Finset.mem_range.mpr hn)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hfinite_dist
  set ε : ℝ := min δ (dist (ζ : ℂ) 1 / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (half_pos (dist_pos.mpr hζ_ne))
  obtain ⟨w, ⟨n, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hmem ε hε_pos
  by_cases hnu : n < u
  · have := (hδ_le n hnu).trans_lt (hw.trans_le (min_le_left _ _))
    exact lt_irrefl _ this
  · have h1 := hu n (not_lt.mp hnu)
    have htri := dist_triangle (ζ : ℂ) (singletonZeroSeq n) 1
    have h2 : dist (ζ : ℂ) (singletonZeroSeq n) < dist (ζ : ℂ) 1 / 2 :=
      hw.trans_le (min_le_right _ _)
    linarith

private lemma singletonZeroReal_step_bound (n : ℕ) {r : ℝ}
    (hr_lo : singletonZeroReal n ≤ r) (hr_hi : r < singletonZeroReal (n + 1)) :
    TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq n) ≤ 12 / ((n : ℝ) + 2) := by
  set x : ℝ := singletonZeroReal n
  have hx_pos : 0 < x := singletonZeroReal_pos n
  have hr_pos : 0 < r := hx_pos.trans_le hr_lo
  have hr_lt1 : r < 1 := hr_hi.trans (singletonZeroReal_lt_one (n + 1))
  have hx_lt1 : x < 1 := singletonZeroReal_lt_one n
  have hden_pos : 0 < 1 - x * r := by nlinarith
  have hph :
      TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq n) = (r - x) / (1 - x * r) := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, singletonZeroSeq, Complex.conj_ofReal,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hr_lo), Complex.norm_of_nonneg hden_pos.le]
  rw [hph]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hgap : r - x ≤ 3 / ((n : ℝ) + 2) ^ 3 := by
    have hstep : singletonZeroReal (n + 1) - x =
        (2 * ((n : ℝ) + 2) + 1) / (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) ^ 2) := by
      dsimp [x, singletonZeroReal]
      push_cast
      have h1 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + 1 + 2) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    have hnum : 2 * ((n : ℝ) + 2) + 1 ≤ 3 * ((n : ℝ) + 2) := by linarith
    have hden_ge : ((n : ℝ) + 2) ^ 4 ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) ^ 2 := by nlinarith
    have hstep_le : singletonZeroReal (n + 1) - x ≤ 3 / ((n : ℝ) + 2) ^ 3 := by
      rw [hstep, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h1r_ge : 1 / ((n : ℝ) + 3) ^ 2 ≤ 1 - r := by
    have : singletonZeroReal (n + 1) = 1 - 1 / ((n : ℝ) + 3) ^ 2 := by
      dsimp [singletonZeroReal]; push_cast; ring_nf
    linarith
  have hden_ge : 1 / ((n : ℝ) + 3) ^ 2 ≤ 1 - x * r := by nlinarith
  have hratio : ((n : ℝ) + 3) ^ 2 ≤ 4 * ((n : ℝ) + 2) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  calc (r - x) * ((n : ℝ) + 2)
      ≤ (3 / ((n : ℝ) + 2) ^ 3) * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = 3 / ((n : ℝ) + 2) ^ 2 := by field_simp
    _ ≤ 12 * (1 / ((n : ℝ) + 3) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ ≤ 12 * (1 - x * r) := mul_le_mul_of_nonneg_left hden_ge (by norm_num)

private lemma hasFiniteRadialLimitAt_singletonBlaschke_one :
    HasFiniteRadialLimitAt
      (bcfZeroExtend (blaschkeSeqHInfty 1 isBlaschkeSeq_singletonZeroSeq).val) (1 : ℂ) 0 := by
  classical
  rw [hasFiniteRadialLimitAt_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / ε)
  have hN_lt : singletonZeroReal N < 1 := singletonZeroReal_lt_one N
  filter_upwards [Ioo_mem_nhdsLT hN_lt] with r hr
  rw [dist_zero_right, mul_one]
  have hr_pos : 0 < r := (singletonZeroReal_pos N).trans hr.1
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr.2
  rw [bcfZeroExtend_of_mem _ hr_ball, norm_blaschkeSeqHInfty_apply]
  have hex : ∃ m : ℕ, r < singletonZeroReal m :=
    (tendsto_singletonZeroReal.eventually (lt_mem_nhds hr.2)).exists
  set m : ℕ := Nat.find hex
  have hm_gt : r < singletonZeroReal m := Nat.find_spec hex
  have hm_ge : N < m := by
    by_contra hle
    exact (not_lt_of_ge (singletonZeroReal_strictMono.monotone (not_lt.mp hle)))
      (hr.1.trans hm_gt)
  have hm_pos : 1 ≤ m := by omega
  set n : ℕ := m - 1
  have hn_succ : n + 1 = m := Nat.sub_add_cancel hm_pos
  have hn_ge : N ≤ n := by omega
  have hr_lo : singletonZeroReal n ≤ r := by
    by_contra hlt
    exact Nat.find_min hex (show n < m by omega) (not_le.mp hlt)
  have hr_hi : r < singletonZeroReal (n + 1) := hn_succ ▸ hm_gt
  have hmul :
      Multipliable (fun k : ℕ ↦ TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq k)) :=
    multipliable_pseudoHyperbolicExpr isBlaschkeSeq_singletonZeroSeq hr_ball
  have hprod_le :
      (∏' k : ℕ, TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq k)) ≤
        TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq n) := by
    have hle_fin :
        (∏' k : ℕ, TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq k)) ≤
          ∏ k ∈ ({n} : Finset ℕ), TauCeti.pseudoHyperbolicExpr (r : ℂ) (singletonZeroSeq k) := by
      refine le_of_tendsto hmul.hasProd ?_
      filter_upwards [Filter.eventually_ge_atTop ({n} : Finset ℕ)] with s hs
      exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
        (fun k _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun k _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hr_ball)
          (mem_ball_zero_iff.mp (isBlaschkeSeq_singletonZeroSeq.1 k))).le)
    simpa using hle_fin
  have hstep := singletonZeroReal_step_bound n hr_lo hr_hi
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
  have h12 : 12 / ((n : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h12' : 12 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact (hprod_le.trans hstep).trans_lt h12

/-- **Berman Base Case ($E = \{1\}$)**: under standard Lean axioms, the singleton $\{1\} \subseteq
S^1$ satisfies all three hypotheses of Berman's theorems, `Complex.hInftyCoord` ($z \mapsto z$)
unconditionally realizes Berman's radial-one Blaschke product on $\{1\}$, and the infinite
Blaschke product `Complex.blaschkeSeqHInfty 1` over $a_n = 1 - 1 / (n + 2)^2$ unconditionally
realizes Berman's radial-zero Blaschke product on $\{1\}$ with analytic continuation across
$S^1 \setminus \{1\}$. -/
theorem berman_singleton_one_unconditional :
    let E : Set Circle := {1}
    unitCircleMeasure (((↑) : Circle → ℂ) '' E) = 0 ∧
    PaperLib.Descriptive.IsBoldfaceSigma0 2 E ∧
    IsGδ E ∧
    (∃ B₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend B₀.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0 ↔ ζ ∈ E) ∧
    (IsBlaschkeElement hInftyCoord ∧
      ∀ ζ : Circle, HasFiniteRadialLimitAt (bcfZeroExtend hInftyCoord.val) (ζ : ℂ) 1 ↔ ζ ∈ E) := by
  dsimp only
  have hsing : (((↑) : Circle → ℂ) '' ({1} : Set Circle)) = {(1 : ℂ)} := by
    ext z
    exact ⟨fun ⟨ζ, hζ, hEq⟩ ↦ hEq ▸ (show ζ = 1 from hζ) ▸ rfl,
      fun hz ↦ ⟨1, rfl, hz.symm⟩⟩
  have hnull : unitCircleMeasure (((↑) : Circle → ℂ) '' ({1} : Set Circle)) = 0 := by
    rw [hsing]
    exact unitCircleMeasure_singleton (1 : ℂ)
  have hfsig : PaperLib.Descriptive.IsBoldfaceSigma0 2 ({1} : Set Circle) :=
    (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ
  have hgdelta : IsGδ ({1} : Set Circle) := (Set.finite_singleton (1 : Circle)).isGδ
  have hcoord_rad : ∀ ζ : Circle,
      HasFiniteRadialLimitAt (bcfZeroExtend hInftyCoord.val) (ζ : ℂ) (ζ : ℂ) := fun ζ ↦ by
    have hcont : HasUnrestrictedDiskLimitAt (fun z : ℂ ↦ z) (ζ : ℂ) (ζ : ℂ) :=
      hasUnrestrictedDiskLimitAt_of_continuousAt continuous_id.continuousAt
    have hζ_sph : (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)
    exact (hcont.hasFiniteRadialLimitAt hζ_sph).congr_ball hζ_sph fun _ hz ↦
      (bcfZeroExtend_hInftyCoord_of_mem hz).symm
  refine ⟨hnull, hfsig, hgdelta, ?_,
    isInterpolatingBlaschkeElement_hInftyCoord.isBlaschkeElement, fun ζ ↦ ?_⟩
  · set B₀ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      blaschkeSeqHInfty 1 isBlaschkeSeq_singletonZeroSeq
    have hB₀ : IsBlaschkeElement B₀ :=
      Or.inr ⟨1, singletonZeroSeq, isBlaschkeSeq_singletonZeroSeq, rfl⟩
    have hzeros : blaschkeElementZeros B₀ = Set.range singletonZeroSeq :=
      blaschkeElementZeros_blaschkeSeqHInfty 1 isBlaschkeSeq_singletonZeroSeq
    have hdisj : Disjoint (((↑) : Circle → ℂ) '' (closure ({1} : Set Circle))ᶜ)
        (closure (blaschkeElementZeros B₀)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨ζ, hζ, rfl⟩ hcl
      have hne : ζ ≠ 1 := fun hEq ↦ hζ (subset_closure hEq)
      exact closure_range_singletonZeroSeq_inter_sphere ζ hne (hzeros ▸ hcl)
    have hsub_sph : (((↑) : Circle → ℂ) '' (closure ({1} : Set Circle))ᶜ) ⊆ sphere (0 : ℂ) 1 := by
      rintro _ ⟨ζ, _, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)
    refine ⟨B₀, hB₀, hB₀.extendsAnalyticallyAcross_of_disjoint_closure_zeros hsub_sph hdisj,
      fun ζ ↦ ?_⟩
    refine ⟨fun h0 ↦ ?_, fun hζ ↦ ?_⟩
    · by_contra hne
      have hne' : ζ ≠ 1 := by simpa using hne
      have hnot_cl : (ζ : ℂ) ∉ closure (blaschkeElementZeros B₀) := by
        rw [hzeros]; exact closure_range_singletonZeroSeq_inter_sphere ζ hne'
      have hζ_sph : (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ζ)
      obtain ⟨d, hd⟩ :=
        (hB₀.exists_hasUnrestrictedDiskLimitAt_iff_notMem_closure hζ_sph).mpr hnot_cl
      have hd0 : d = 0 := (hd.hasFiniteRadialLimitAt hζ_sph).unique h0
      have hd1 : ‖d‖ = 1 := hB₀.norm_eq_one_of_hasUnrestrictedDiskLimitAt hζ_sph hd
      simp [hd0] at hd1
    · rw [Set.mem_singleton_iff.mp hζ, Circle.coe_one]
      exact hasFiniteRadialLimitAt_singletonBlaschke_one
  · refine ⟨fun h1 ↦ Set.mem_singleton_iff.mpr (Subtype.ext ((hcoord_rad ζ).unique h1)),
      fun hζ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hζ, Circle.coe_one]
    simpa using hcoord_rad 1

/-- **Nicolau Base Case (Unimodular Constant Target)**: under standard Lean axioms, for every
subset $E \subseteq S^1$ and every unimodular constant $u \in S^1$, the constant Blaschke element
$I = u$ satisfies all conclusions of Nicolau's prescribed radial-limit theorem for target
$g = u$. -/
theorem nicolau_const_circle_unconditional (E : Set Circle) (u : Circle) :
    let g : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)
    ‖g‖ ≤ 1 ∧
    ∃ I : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement I ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend I.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt
        (fun z ↦ bcfZeroExtend I.val z - bcfZeroExtend g.val z) (ζ : ℂ) 0 := by
  dsimp only
  have hg_bl :
      IsBlaschkeElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) :=
    (isInterpolatingBlaschkeElement_algebraMap u).isBlaschkeElement
  refine ⟨hg_bl.norm_le_one, algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ), hg_bl,
    extendsAnalyticallyAcross_algebraMap (u : ℂ) _, fun ζ _ ↦ ?_⟩
  simpa only [sub_self] using HasFiniteRadialLimitAt.const (ζ : ℂ) 0

/-- **Sharpness of $\|g\| \le 1$ in Nicolau's Theorem**: under standard Lean axioms, on
$E = \{1\}$ there exist $B_0$ and $f_1$ satisfying every non-$g$ hypothesis of
`Complex.nicolau_exists_blaschke_prescribed_radial_diff`, yet for the constant target $g = 2$
($\|g\| = 2 > 1$), no Blaschke element $I$ has $I - g$ tending radially to $0$ at $1$. -/
theorem not_exists_blaschke_prescribed_radial_diff_two_sharpness :
    let E : Set Circle := {1}
    let g : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)
    1 < ‖g‖ ∧
    (∃ B₀ f₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B₀ ∧
      ExtendsAnalyticallyAcross (bcfZeroExtend B₀.val) (((↑) : Circle → ℂ) '' (closure E)ᶜ) ∧
      (∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend B₀.val) (ζ : ℂ) 0) ∧
      ‖f₁‖ ≤ 1 ∧ f₁ ≠ 1 ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt (bcfZeroExtend f₁.val) (ζ : ℂ) 1) ∧
    ¬ ∃ I : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement I ∧
      ∀ ζ ∈ E, HasFiniteRadialLimitAt
        (fun z ↦ bcfZeroExtend I.val z - bcfZeroExtend g.val z) (ζ : ℂ) 0 := by
  dsimp only
  have hg_gt : 1 < ‖algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)‖ := by
    have h0 :
        ‖(algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)).val
          ⟨0, mem_ball_self zero_lt_one⟩‖ ≤
          ‖algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)‖ :=
      BoundedContinuousFunction.norm_coe_le_norm _ _
    have hval :
        ‖(algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)).val
          ⟨0, mem_ball_self zero_lt_one⟩‖ = 2 := by
      rw [← bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one),
        bcfZeroExtend_algebraMap_of_mem (2 : ℂ) (mem_ball_self zero_lt_one)]
      simp
    linarith
  obtain ⟨_, _, _, ⟨B₀, hB₀, hB₀_ext, hB₀_rad⟩, hcoord_bl, hcoord_rad⟩ :=
    berman_singleton_one_unconditional
  have hcoord_ne : hInftyCoord ≠ 1 := by
    intro hEq
    have h0 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      f.val ⟨0, mem_ball_self zero_lt_one⟩) hEq
    exact zero_ne_one h0
  refine ⟨hg_gt, ⟨B₀, hInftyCoord, hB₀, hB₀_ext, fun ζ hζ ↦ (hB₀_rad ζ).mpr hζ,
    hcoord_bl.norm_le_one, hcoord_ne, fun ζ hζ ↦ (hcoord_rad ζ).mpr hζ⟩, ?_⟩
  rintro ⟨I, hI, hdiff⟩
  have hI_rad : HasFiniteRadialLimitAt (bcfZeroExtend I.val) (1 : ℂ) 2 := by
    have hdiff1 := hdiff 1 (Set.mem_singleton 1)
    rw [Circle.coe_one] at hdiff1
    have hg1 :
        HasFiniteRadialLimitAt
          (bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (2 : ℂ)).val) (1 : ℂ)
          2 := by
      have h := hasFiniteRadialLimitAt_algebraMap (2 : ℂ) 1
      rwa [Circle.coe_one] at h
    exact (hasFiniteRadialLimitAt_sub_zero_iff hdiff1).mpr hg1
  have hnorm_lim : Tendsto (fun r : ℝ ↦ ‖bcfZeroExtend I.val ((r : ℂ) * (1 : ℂ))‖)
      (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    simpa using (hasFiniteRadialLimitAt_iff.mp hI_rad).norm
  have hle : (2 : ℝ) ≤ 1 :=
    le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun r ↦
      (norm_bcfZeroExtend_le_norm I ((r : ℂ) * (1 : ℂ))).trans hI.norm_le_one)
  linarith

end Complex

end
