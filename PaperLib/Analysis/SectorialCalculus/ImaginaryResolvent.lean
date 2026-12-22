module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.Semigroups.PseudospectralAbscissa
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Complex Dissipative Generation and Imaginary-Axis Resolvent Analyticity

Develops complex Hilbert and Banach semigroup generation and the imaginary-axis resolvent
characterization of bounded analytic $C_0$-semigroups (Liu–Zheng, Theorems 1.2.4 and 1.3.3),
proved under standard Lean axioms; companion higher-order domain regularity lives in
`PaperLib.Analysis.SectorialCalculus.IteratedOrbit`:

1. **Complex inner-product dissipativity, dissipative generation, and complex Hille–Yosida**:
   characterizes real-restricted dissipativity of $B : H \to_{l.} H$ on a complex inner-product
   space by $\mathrm{Re}\,\langle B x, x \rangle \le 0$
   (`LinearPMap.isDissipative_restrictScalars_iff_re_inner_nonpos`), proves complex dissipative
   contraction generation when $0 \in \rho(B)$
   (`LinearPMap.exists_contractionSemigroup_of_re_inner_nonpos_zero_mem_resolventSet`), and
   establishes the complex Hille–Yosida theorems for contraction and $(M, \omega)$ semigroups.
2. **Imaginary-axis resolvent characterization of bounded analytic semigroups**:
   proves that a uniformly bounded complex-linear $C_0$-semigroup (in particular a contraction
   semigroup) with $i\mathbb{R} \subseteq \rho(G)$ is bounded analytic (equivalently, analytic) if
   and only if $\limsup_{|\omega| \to \infty} \|\omega R(i\omega, G)\| < \infty$, together with
   imaginary-axis necessity for general and bounded analytic semigroups.
3. **Non-vacuity and sharpness models**:
   an end-to-end non-self-adjoint damped diagonal model `LinearPMap.dampedDiagOp` on
   $\mathbb{C}^2$, non-dissipative `LinearPMap.posIdOp`, undamped `unitaryPhaseSemigroup`, and
   `TauCeti.Semigroups.StronglyContinuousSemigroup.slowDampingLadderSemigroup` on
   `TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)` showing sharpness of $\limsup < \infty$ and
   $x \in D(G)$.

## Main declarations

- `LinearPMap`:
  `isDissipative_restrictScalars_iff_re_inner_nonpos`,
  `exists_contractionSemigroup_of_isDissipative_restrictScalars_zero_mem_resolventSet`,
  `exists_contractionSemigroup_of_re_inner_nonpos_zero_mem_resolventSet`,
  `exists_contractionSemigroup_complex_hilleYosida`,
  `exists_contractionSemigroup_complex_hilleYosida_iff`,
  `exists_stronglyContinuousSemigroup_complex_hilleYosida`,
  `exists_stronglyContinuousSemigroup_complex_hilleYosida_iff`,
  `dampedDiagOp`, `dampedDiagContraction_isBoundedAnalytic`,
  `posIdOp`, `not_exists_contractionSemigroup_posIdOp`.
- `TauCeti.Semigroups.ContractionSemigroup`:
  `isBoundedAnalyticSemigroup_of_imag_resolvent`,
  `isBoundedAnalyticSemigroup_of_imag_resolvent_limsup`,
  `isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent`.
- `TauCeti.Semigroups.StronglyContinuousSemigroup`:
  `isBoundedAnalyticSemigroup_of_imag_resolvent_bounded`,
  `isBoundedAnalyticSemigroup_of_imag_resolvent_bddAbove`,
  `isBoundedAnalyticSemigroup_of_imag_resolvent_limsup`,
  `isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent`,
  `isAnalyticSemigroup_iff_limsup_imag_resolvent`,
  `IsBoundedAnalyticSemigroup.imag_resolvent_bounded_ne_zero`,
  `IsBoundedAnalyticSemigroup.imag_resolvent_bounded_of_zero_mem`,
  `IsAnalyticSemigroup.limsup_norm_smul_resolvent_imag_lt_top`,
  `not_mem_resolventSet_unitaryPhaseSemigroup_I`,
  `slowDampingLadderSemigroup`, `isComplexLinear_slowDampingLadderSemigroup`,
  `hasGrowthBound_slowDampingLadderSemigroup`, `mem_resolventSet_slowDampingLadder_imag`,
  `not_isAnalyticSemigroup_slowDampingLadderSemigroup`,
  `not_differentiableWithinAt_slowDampingLadder_zero`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Part 1: Complex inner-product dissipativity and dissipative generation -/

namespace LinearPMap

open TauCeti.Semigroups

section HilbertDissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `B : H →ₗ.[ℂ] H` on a complex inner-product space has dissipative real
restriction `B.restrictScalars ℝ` if and only if $\mathrm{Re}\,\langle B x, x \rangle \le 0$ for
all $x \in D(B)$. -/
theorem isDissipative_restrictScalars_iff_re_inner_nonpos (B : H →ₗ.[ℂ] H) :
    IsDissipative (B.restrictScalars ℝ) ↔ ∀ x : B.domain, (⟪B x, (x : H)⟫_ℂ).re ≤ 0 := by
  let instR : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rw [isDissipative_iff_real_inner_nonpos]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa [real_inner_eq_re_inner] using h ⟨x, (B.mem_restrictScalars_domain ℝ).mpr x.property⟩
  · simpa [real_inner_eq_re_inner] using h ⟨x, (B.mem_restrictScalars_domain ℝ).mp x.property⟩

end HilbertDissipative

section ComplexGeneration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma contraction_complexGenerator_eq_iff_generator_eq_restrictScalars
    (B : X →ₗ.[ℂ] X) :
    (∃ (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
        S.toStronglyContinuousSemigroup.complexGenerator hS = B) ↔
      ∃ S : ContractionSemigroup X, S.toStronglyContinuousSemigroup.generator =
        B.restrictScalars ℝ := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, (S.toStronglyContinuousSemigroup.complexGenerator_restrictScalars hS).symm⟩
  · rintro ⟨S, hgen⟩
    have hS := S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hgen
    exact ⟨S, hS,
      S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen⟩

/-- **Banach-space complex dissipative generation theorem**: a densely defined $\mathbb{C}$-linear
operator `B : X →ₗ.[ℂ] X` on a complex Banach space `X` whose real restriction is dissipative and
for which $0 \in \rho(B)$ generates a complex-linear $C_0$-contraction semigroup with complex
generator `B`. -/
theorem exists_contractionSemigroup_of_isDissipative_restrictScalars_zero_mem_resolventSet
    {B : X →ₗ.[ℂ] X} (hdense : Dense (B.domain : Set X))
    (hdiss : IsDissipative (B.restrictScalars ℝ))
    (h0 : (0 : ℂ) ∈ B.continuousResolventSet) :
    ∃ (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = B := by
  let lam : ℝ := (2 * (‖B.resolvent 0‖ + 1))⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hstep : ‖((lam : ℂ) - 0)‖ * ‖B.resolvent 0‖ < 1 := by
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖B.resolvent 0‖
        < lam * (‖B.resolvent 0‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hlam_pos
      _ = 1 / 2 := by dsimp [lam]; field_simp
      _ < 1 := by norm_num
  have hlam_C : (lam : ℂ) ∈ B.continuousResolventSet :=
    TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one h0 hstep
  have hlam_R : lam ∈ (B.restrictScalars ℝ).continuousResolventSet :=
    LinearPMap.mem_continuousResolventSet_restrictScalars_iff.mpr (by simpa using hlam_C)
  have hm : IsMDissipative (B.restrictScalars ℝ) :=
    hdiss.isMDissipative hlam_pos (LinearPMap.isResolventAt_resolvent hlam_R).smul_sub_surjective
  have hdenseR : Dense ((B.restrictScalars ℝ).domain : Set X) := by
    simpa [LinearPMap.restrictScalars_domain] using hdense
  obtain ⟨S, hgen⟩ := hm.exists_contractionSemigroup_generator_eq hdenseR
  have hS := S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hgen
  exact ⟨S, hS, S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    hS hgen⟩

/-- **Hilbert-space complex dissipative generation theorem**: a densely defined $\mathbb{C}$-linear
operator `B : H →ₗ.[ℂ] H` on a complex Hilbert space `H` satisfying
$\mathrm{Re}\,\langle B x, x \rangle \le 0$ for all $x \in D(B)$ and $0 \in \rho(B)$ is the complex
infinitesimal generator of a complex-linear $C_0$-contraction semigroup on `H`. -/
theorem exists_contractionSemigroup_of_re_inner_nonpos_zero_mem_resolventSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →ₗ.[ℂ] H} (hdense : Dense (B.domain : Set H))
    (hdiss : ∀ x : B.domain, (⟪B x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ B.continuousResolventSet) :
    ∃ (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = B :=
  exists_contractionSemigroup_of_isDissipative_restrictScalars_zero_mem_resolventSet hdense
    ((isDissipative_restrictScalars_iff_re_inner_nonpos B).mpr hdiss) h0

/-- **Complex Hille–Yosida characterization for contraction semigroups**: `B : X →ₗ.[ℂ] X` is
the complex generator of a complex-linear $C_0$-contraction semigroup if and only if $D(B)$ is
dense, $(0, \infty) \subseteq \rho(B)$, and $\|R(\lambda, B)\| \le \lambda^{-1}$ for all
$\lambda > 0$. -/
theorem exists_contractionSemigroup_complex_hilleYosida_iff (B : X →ₗ.[ℂ] X) :
    (∃ (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
        S.toStronglyContinuousSemigroup.complexGenerator hS = B) ↔
      Dense (B.domain : Set X) ∧
        (∀ lam : ℝ, 0 < lam → (lam : ℂ) ∈ B.continuousResolventSet) ∧
        ∀ lam : ℝ, 0 < lam → ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹ := by
  rw [contraction_complexGenerator_eq_iff_generator_eq_restrictScalars,
    exists_contractionSemigroup_generator_eq_iff_forall_norm_resolvent_le]
  have hr_iff (lam : ℝ) :
      lam ∈ (B.restrictScalars ℝ).continuousResolventSet ↔
        (lam : ℂ) ∈ B.continuousResolventSet := by
    simp [LinearPMap.mem_continuousResolventSet_restrictScalars_iff]
  have hn_eq {lam : ℝ} (h : lam ∈ (B.restrictScalars ℝ).continuousResolventSet) :
      ‖(B.restrictScalars ℝ).resolvent lam‖ = ‖B.resolvent (lam : ℂ)‖ := by
    rw [← LinearPMap.restrictScalars_resolvent h, Complex.coe_algebraMap,
      ContinuousLinearMap.norm_restrictScalars]
  refine ⟨fun ⟨hd, hr, hn⟩ ↦ ⟨by simpa [LinearPMap.restrictScalars_domain] using hd,
    fun lam hl ↦ (hr_iff lam).mp (hr lam hl),
    fun lam hl ↦ by rw [← hn_eq (hr lam hl)]; exact hn lam hl⟩,
    fun ⟨hd, hr, hn⟩ ↦ ⟨by simpa [LinearPMap.restrictScalars_domain] using hd,
    fun lam hl ↦ (hr_iff lam).mpr (hr lam hl),
    fun lam hl ↦ by rw [hn_eq ((hr_iff lam).mpr (hr lam hl))]; exact hn lam hl⟩⟩

/-- **Complex Hille–Yosida generation theorem for contraction semigroups**. -/
theorem exists_contractionSemigroup_complex_hilleYosida {B : X →ₗ.[ℂ] X}
    (hdense : Dense (B.domain : Set X))
    (hres : ∀ lam : ℝ, 0 < lam → (lam : ℂ) ∈ B.continuousResolventSet)
    (hnorm : ∀ lam : ℝ, 0 < lam → ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹) :
    ∃ (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = B :=
  (exists_contractionSemigroup_complex_hilleYosida_iff B).mpr ⟨hdense, hres, hnorm⟩

/-- **General $(M, \omega)$ complex Hille–Yosida characterization**: `B : X →ₗ.[ℂ] X` is the
complex generator of a complex-linear $C_0$-semigroup with growth bound $(\omega, M)$ if and only
if $1 \le M$, $D(B)$ is dense, $(\omega, \infty) \subseteq \rho(B)$, and
$\|R(\lambda, B)^n\| \le M (\lambda - \omega)^{-n}$ for all $n \ge 1$ and $\lambda > \omega$. -/
theorem exists_stronglyContinuousSemigroup_complex_hilleYosida_iff
    (B : X →ₗ.[ℂ] X) (M omega : ℝ) :
    (∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
        S.complexGenerator hS = B ∧ S.HasGrowthBound omega M) ↔
      1 ≤ M ∧ Dense (B.domain : Set X) ∧
        (∀ lam : ℝ, omega < lam → (lam : ℂ) ∈ B.continuousResolventSet) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, omega < lam →
          ‖B.resolvent (lam : ℂ) ^ n‖ ≤ M / (lam - omega) ^ n := by
  have heq :
      (∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
          S.complexGenerator hS = B ∧ S.HasGrowthBound omega M) ↔
        ∃ S : StronglyContinuousSemigroup X, S.generator = B.restrictScalars ℝ ∧
          S.HasGrowthBound omega M :=
    ⟨fun ⟨S, hS, hgen, hb⟩ ↦ ⟨S, hgen ▸ (S.complexGenerator_restrictScalars hS).symm, hb⟩,
     fun ⟨S, hgen, hb⟩ ↦ let hS := S.isComplexLinear_of_generator_eq_restrictScalars hgen
      ⟨S, hS, S.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen, hb⟩⟩
  rw [heq, hilleYosida_generation_iff]
  have hr_iff (lam : ℝ) :
      lam ∈ (B.restrictScalars ℝ).continuousResolventSet ↔
        (lam : ℂ) ∈ B.continuousResolventSet := by
    simp [LinearPMap.mem_continuousResolventSet_restrictScalars_iff]
  have hpow_norm : ∀ {lam : ℝ} (_ : lam ∈ (B.restrictScalars ℝ).continuousResolventSet) (n : ℕ),
      ‖(B.restrictScalars ℝ).resolvent lam ^ n‖ = ‖B.resolvent (lam : ℂ) ^ n‖ := by
    intro lam hresR n
    have hpow : (B.resolvent (lam : ℂ) ^ n).restrictScalars ℝ =
        (B.restrictScalars ℝ).resolvent lam ^ n := by
      rw [← LinearPMap.restrictScalars_resolvent hresR, Complex.coe_algebraMap]
      ext x; simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_pow_eq_iterate]
    rw [← hpow, ContinuousLinearMap.norm_restrictScalars]
  refine ⟨fun ⟨hM, hd, hr, hp⟩ ↦ ⟨hM, by simpa [LinearPMap.restrictScalars_domain] using hd,
    fun lam hl ↦ (hr_iff lam).mp (hr lam hl),
    fun n hn lam hl ↦ by rw [← hpow_norm (hr lam hl) n]; exact hp n hn lam hl⟩,
    fun ⟨hM, hd, hr, hp⟩ ↦ ⟨hM, by simpa [LinearPMap.restrictScalars_domain] using hd,
    fun lam hl ↦ (hr_iff lam).mpr (hr lam hl),
    fun n hn lam hl ↦ by rw [hpow_norm ((hr_iff lam).mpr (hr lam hl)) n]; exact hp n hn lam hl⟩⟩

/-- **General $(M, \omega)$ complex Hille–Yosida generation theorem**. -/
theorem exists_stronglyContinuousSemigroup_complex_hilleYosida
    {B : X →ₗ.[ℂ] X} {M omega : ℝ} (hM : 1 ≤ M)
    (hdense : Dense (B.domain : Set X))
    (hres : ∀ lam : ℝ, omega < lam → (lam : ℂ) ∈ B.continuousResolventSet)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, omega < lam →
      ‖B.resolvent (lam : ℂ) ^ n‖ ≤ M / (lam - omega) ^ n) :
    ∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
      S.complexGenerator hS = B ∧ S.HasGrowthBound omega M :=
  (exists_stronglyContinuousSemigroup_complex_hilleYosida_iff B M omega).mpr
    ⟨hM, hdense, hres, hpow⟩

end ComplexGeneration

end LinearPMap

/-! ### Part 2: Imaginary-axis resolvent analyticity -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section ImaginaryResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma re_pos_and_abs_im_le_of_mem_closedSector {θ : ℝ} (hθ : θ < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.closedSector θ) (hz0 : z ≠ 0) :
    0 < z.re ∧ |z.im| ≤ Real.tan θ * z.re := by
  obtain h | harg := Complex.mem_closedSector_iff.mp hz
  · exact absurd h hz0
  · have harg_lt : |z.arg| < Real.pi / 2 := harg.trans_lt hθ
    have hcos_pos : 0 < Real.cos z.arg := by
      rw [← Real.cos_abs]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], harg_lt⟩
    have hz_re : 0 < z.re := by
      rw [← Complex.norm_mul_cos_arg z]; exact mul_pos (norm_pos_iff.mpr hz0) hcos_pos
    have hsin_abs : |Real.sin z.arg| = Real.sin |z.arg| := by
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg z.arg)
        (by linarith [Real.pi_pos, harg_lt])
      rcases le_or_gt 0 z.arg with ha | ha
      · rw [abs_of_nonneg ha] at hsn ⊢; exact abs_of_nonneg hsn
      · rw [abs_of_neg ha, Real.sin_neg] at hsn ⊢; exact abs_of_nonpos (by linarith)
    have htan_eq : |z.im| / z.re = Real.tan |z.arg| := by
      rw [← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_cos_arg z, abs_mul, abs_norm,
        mul_div_mul_left _ _ (norm_pos_iff.mpr hz0).ne', hsin_abs, Real.tan_eq_sin_div_cos,
        Real.cos_abs]
    have htan_le : Real.tan |z.arg| ≤ Real.tan θ := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], harg_lt⟩
      ⟨by linarith [Real.pi_pos, (abs_nonneg z.arg).trans harg], hθ⟩ harg
    rw [← htan_eq, div_le_iff₀ hz_re] at htan_le
    exact ⟨hz_re, htan_le⟩

private lemma sub_ofReal_mul_I_notMem_closedSector {r θ ω : ℝ} (hθ : θ < Real.pi / 2)
    (hω : max 1 (|r| * Real.tan θ) < |ω|) :
    (r : ℂ) - (ω : ℂ) * Complex.I ∉ Complex.closedSector θ := by
  intro hmem
  set w : ℂ := (r : ℂ) - (ω : ℂ) * Complex.I
  have hw_re : w.re = r := by simp [w]
  have hw_im : w.im = -ω := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; rw [hw_im, Complex.zero_im, neg_eq_zero] at him
    have h1 : (1 : ℝ) < |ω| := lt_of_le_of_lt (le_max_left _ _) hω
    simp only [him, abs_zero] at h1; linarith
  obtain ⟨_, hle⟩ := re_pos_and_abs_im_le_of_mem_closedSector hθ hmem hw0
  rw [hw_re, hw_im, abs_neg] at hle
  have hθ0 : 0 ≤ θ :=
    (abs_nonneg _).trans ((Complex.mem_closedSector_iff.mp hmem).resolve_left hw0)
  have htan0 : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.le⟩)
  have hlt : Real.tan θ * r ≤ |r| * Real.tan θ := by
    rw [mul_comm (Real.tan θ) r]; exact mul_le_mul_of_nonneg_right (le_abs_self r) htan0
  linarith [le_max_right (1 : ℝ) (|r| * Real.tan θ)]

private lemma imag_resolvent_bounds_of_limsup
    {G : X →ₗ.[ℂ] X}
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ G.continuousResolventSet)
    (hbd : Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤) :
    (∃ K₁ : ℝ, 0 < K₁ ∧ ∀ ω : ℝ, ‖G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₁) ∧
      (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ ω : ℝ, ‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K₂) := by
  obtain ⟨B₀, hLB₀, _⟩ := EReal.exists_between_coe_real hbd
  let B : ℝ := max B₀ 1
  have hLB : Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < (B : EReal) :=
    lt_of_lt_of_le hLB₀ (EReal.coe_le_coe_iff.mpr (le_max_left B₀ 1))
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp (Filter.eventually_lt_of_limsup_lt hLB)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hcont : Continuous (fun ω : ℝ ↦ ‖G.resolvent ((ω : ℂ) * Complex.I)‖) :=
    ((LinearPMap.analyticOnNhd_resolvent G).continuousOn.comp_continuous
      (by fun_prop) (fun ω ↦ hres ω)).norm
  obtain ⟨ω₀, _, hω₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  let C₀ : ℝ := max ‖G.resolvent ((ω₀ : ℂ) * Complex.I)‖ 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hIcc_le : ∀ ω ∈ Set.Icc (-R) R, ‖G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ C₀ := fun ω hω ↦
    (hω₀_max hω).trans (le_max_left _ _)
  have hout_le : ∀ ω : ℝ, R < |ω| → ‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ B :=
    fun ω hω ↦ (EReal.coe_lt_coe_iff.mp (hKsub fun hmem ↦ by
      have := hR₀ hmem; simp only [Metric.mem_closedBall, Real.dist_0_eq_abs] at this
      linarith [le_max_left R₀ 1])).le
  refine ⟨⟨max C₀ B, by positivity, fun ω ↦ ?_⟩,
      ⟨max (R * C₀) B, by positivity, fun ω ↦ ?_⟩⟩
  · by_cases hω : |ω| ≤ R
    · exact (hIcc_le ω (abs_le.mp hω)).trans (le_max_left _ _)
    · push Not at hω
      have hsmul := hout_le ω hω
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at hsmul
      exact (((le_div_iff₀' (hR_pos.trans hω)).mpr hsmul).trans
        (div_le_self hB_pos.le ((le_max_right R₀ 1).trans hω.le))).trans (le_max_right _ _)
  · by_cases hω : |ω| ≤ R
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hω (hIcc_le ω (abs_le.mp hω)) (norm_nonneg _) hR_pos.le).trans
        (le_max_left _ _)
    · push Not at hω; exact (hout_le ω hω).trans (le_max_right _ _)

private lemma norm_resolvent_le_two_mul_of_re_mul_le_half
    {G : X →ₗ.[ℂ] X} {z : ℂ}
    (hlam : ((z.im : ℂ) * Complex.I) ∈ G.continuousResolventSet)
    (hq : |z.re| * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ ≤ 1 / 2) :
    z ∈ G.continuousResolventSet ∧
      ‖G.resolvent z‖ ≤ 2 * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ := by
  let lam : ℂ := (z.im : ℂ) * Complex.I
  have hz_diff : z - lam = (z.re : ℂ) := by apply Complex.ext <;> simp [lam]
  have hdiff_norm : ‖z - lam‖ = |z.re| := by
    rw [hz_diff, Complex.norm_real, Real.norm_eq_abs]
  have hq1 : ‖z - lam‖ * ‖G.resolvent lam‖ < 1 := by
    rw [hdiff_norm]; exact hq.trans_lt (by norm_num)
  refine ⟨TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hlam hq1, ?_⟩
  have hneum := LinearPMap.norm_resolvent_sub_sum_le hlam hq1 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, _root_.pow_zero, mul_one] at hneum
  rw [hdiff_norm] at hneum
  calc ‖G.resolvent z‖
      ≤ ‖G.resolvent lam‖ / (1 - |z.re| * ‖G.resolvent lam‖) := hneum
    _ ≤ ‖G.resolvent lam‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
    _ = 2 * ‖G.resolvent lam‖ := by ring

/-- **Imaginary-axis resolvent criterion for bounded analytic semigroups (limsup form)**: a
uniformly bounded complex-linear $C_0$-semigroup `S` (having growth bound `(0, M)`) whose complex
generator `G` satisfies $i\mathbb{R} \subseteq \rho(G)$ and
$\limsup_{|\omega| \to \infty} \|\omega R(i\omega, G)\| < \infty$ is a bounded analytic
semigroup. -/
theorem isBoundedAnalyticSemigroup_of_imag_resolvent_limsup
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbd : Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) < ⊤) :
    S.IsBoundedAnalyticSemigroup hS := by
  let G := S.complexGenerator hS
  change ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ G.continuousResolventSet at hres
  obtain ⟨⟨K₁, hK₁, hbound₁⟩, ⟨K₂, hK₂, hbound₂⟩⟩ := imag_resolvent_bounds_of_limsup hres hbd
  let r₀ : ℝ := -(1 / (2 * K₁))
  have hr₀ : r₀ < 0 := neg_lt_zero.mpr (by positivity)
  have hstrip : ∀ z : ℂ, r₀ < z.re →
      z ∈ G.continuousResolventSet ∧ ‖z • G.resolvent z‖ ≤ M * (1 + 2 * K₂) := by
    intro z hz
    have hM1 : 1 ≤ M := hb.one_le
    have hzim_bound : |z.im| * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ ≤ K₂ := by
      have hb2 := hbound₂ z.im
      rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs] at hb2
    by_cases hnear : z.re ≤ 1 / (2 * K₁)
    · have hre_abs : |z.re| ≤ 1 / (2 * K₁) := abs_le.mpr ⟨by linarith [hr₀], hnear⟩
      have hq : |z.re| * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ ≤ 1 / 2 :=
        ((mul_le_mul hre_abs (hbound₁ z.im) (norm_nonneg _) (by positivity))).trans_eq
          (by field_simp [hK₁.ne'])
      obtain ⟨hz_res, hRz⟩ := norm_resolvent_le_two_mul_of_re_mul_le_half (hres z.im) hq
      refine ⟨hz_res, ?_⟩
      rw [norm_smul]
      have htri := mul_le_mul (Complex.norm_le_abs_re_add_abs_im z) hRz (norm_nonneg _)
        (by positivity)
      have h12 : (|z.re| + |z.im|) * (2 * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖) ≤ 1 + 2 * K₂ := by
        linarith
      exact htri.trans (h12.trans (le_mul_of_one_le_left (by positivity) hM1))
    · push Not at hnear
      have hz_pos : 0 < z.re := lt_trans (by positivity) hnear
      by_cases him_large : 2 * K₂ * z.re < |z.im|
      · have him_pos : 0 < |z.im| := lt_trans (by positivity) him_large
        have hlam_bound : ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ ≤ K₂ / |z.im| :=
          (le_div_iff₀' him_pos).mpr hzim_bound
        have hq : |z.re| * ‖G.resolvent ((z.im : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
          rw [abs_of_pos hz_pos]
          refine (mul_le_mul_of_nonneg_left hlam_bound hz_pos.le).trans ?_
          rw [mul_div_assoc', div_le_div_iff₀ him_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        obtain ⟨hz_res, hRz⟩ := norm_resolvent_le_two_mul_of_re_mul_le_half (hres z.im) hq
        have hRz_im : ‖G.resolvent z‖ ≤ 2 * K₂ / |z.im| :=
          (hRz.trans (mul_le_mul_of_nonneg_left hlam_bound (by norm_num))).trans_eq (by ring)
        have hnorm_z : ‖z‖ ≤ (1 / (2 * K₂) + 1) * |z.im| := by
          have htri := Complex.norm_le_abs_re_add_abs_im z; rw [abs_of_pos hz_pos] at htri
          have hre_le : z.re ≤ (1 / (2 * K₂)) * |z.im| := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨hz_res, ?_⟩
        rw [norm_smul]
        exact (mul_le_mul hnorm_z hRz_im (norm_nonneg _) (by positivity)).trans
          ((le_of_eq (by field_simp [hK₂.ne', him_pos.ne'])).trans
            (le_mul_of_one_le_left (by positivity) hM1))
      · push Not at him_large
        refine ⟨S.mem_continuousResolventSet_complexGenerator hS hb hz_pos, ?_⟩
        have hRz : ‖G.resolvent z‖ ≤ M / z.re := by
          simpa only [sub_zero] using S.norm_resolvent_complexGenerator_le hS hb hz_pos
        have hnorm_z : ‖z‖ ≤ (1 + 2 * K₂) * z.re := by
          have htri := Complex.norm_le_abs_re_add_abs_im z; rw [abs_of_pos hz_pos] at htri; linarith
        rw [norm_smul]
        exact (mul_le_mul hnorm_z hRz (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hz_pos.ne'])
  have hdenseG : Dense (G.domain : Set X) := by
    simpa only [G, S.complexGenerator_domain hS] using S.dense_complexDomain hS
  obtain ⟨S', hS', hba', hgen'⟩ :=
    exists_stronglyContinuousSemigroup_isBoundedAnalyticSemigroup_of_re_gt
      hdenseG hr₀ (fun z hz ↦ (hstrip z hz).1)
      ⟨M * (1 + 2 * K₂), fun z hz ↦ (hstrip z hz).2⟩
  have hSS' : S' = S := StronglyContinuousSemigroup.eq_of_generator_eq <| by
    rw [← S'.complexGenerator_restrictScalars hS', ← S.complexGenerator_restrictScalars hS, hgen']
  subst hSS'
  exact hba'

/-- **Imaginary-axis resolvent criterion for bounded analytic semigroups (explicit bound form)**. -/
theorem isBoundedAnalyticSemigroup_of_imag_resolvent_bounded
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbd : ∃ K : ℝ, ∀ ω : ℝ,
      ‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K) :
    S.IsBoundedAnalyticSemigroup hS := by
  obtain ⟨K, hK⟩ := hbd
  refine S.isBoundedAnalyticSemigroup_of_imag_resolvent_limsup hS hb hres ?_
  exact lt_of_le_of_lt
    (Filter.limsup_le_of_le (h := Eventually.of_forall fun ω ↦ EReal.coe_le_coe_iff.mpr (hK ω)))
    (EReal.coe_lt_top K)

/-- **Imaginary-axis resolvent criterion for bounded analytic semigroups (`BddAbove` form)**. -/
theorem isBoundedAnalyticSemigroup_of_imag_resolvent_bddAbove
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbd : BddAbove (Set.range fun ω : ℝ ↦
      ‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖)) :
    S.IsBoundedAnalyticSemigroup hS :=
  S.isBoundedAnalyticSemigroup_of_imag_resolvent_bounded hS hb hres <| by
    obtain ⟨K, hK⟩ := hbd
    exact ⟨K, fun ω ↦ hK ⟨ω, rfl⟩⟩

/-- Every bounded analytic $C_0$-semigroup satisfies $i\omega \in \rho(G)$ for all nonzero
$\omega \in \mathbb{R}$, with $\|\omega R(i\omega, G)\| \le K$ uniformly for $\omega \ne 0$. -/
theorem IsBoundedAnalyticSemigroup.imag_resolvent_bounded_ne_zero
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hba : S.IsBoundedAnalyticSemigroup hS) :
    (∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ, ω ≠ 0 →
        ‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨θ₀, ⟨_, hθ₀π⟩, hsec⟩ :=
    (S.isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle hS).mp hba
  let G := S.complexGenerator hS
  let θ : ℝ := (θ₀ + Real.pi / 2) / 2
  have hθ₀θ : θ₀ < θ := by dsimp only [θ]; linarith
  have hθπ2 : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hθπ : θ < Real.pi := hθπ2.trans (by linarith [Real.pi_pos])
  obtain ⟨K, hK, hbound⟩ := hsec.exists_resolvent_bound hθ₀θ hθπ
  have hnot_mem : ∀ {ω : ℝ}, ω ≠ 0 →
      -((ω : ℂ) * Complex.I) ∉ Complex.closedSector θ := fun {ω} hω hmem ↦ by
    have hz0 : -((ω : ℂ) * Complex.I) ≠ 0 := by simp [hω]
    have hre := (re_pos_and_abs_im_le_of_mem_closedSector hθπ2 hmem hz0).1
    simp at hre
  refine ⟨fun ω hω ↦ ?_, K, hK, fun ω hω ↦ ?_⟩
  · exact LinearPMap.mem_continuousResolventSet_neg_iff.mp <|
      hsec.mem_resolventSet fun hmem ↦ hnot_mem hω (Complex.closedSector_mono hθ₀θ.le hmem)
  · have hmem_G : ((ω : ℂ) * Complex.I) ∈ G.continuousResolventSet :=
      LinearPMap.mem_continuousResolventSet_neg_iff.mp <|
        hsec.mem_resolventSet fun hmem ↦ hnot_mem hω (Complex.closedSector_mono hθ₀θ.le hmem)
    have hres_neg : (-G).resolvent (-((ω : ℂ) * Complex.I)) =
        -G.resolvent ((ω : ℂ) * Complex.I) := by
      simpa only [neg_neg] using LinearPMap.resolvent_neg hmem_G
    have hb := hbound (-((ω : ℂ) * Complex.I)) (hnot_mem hω)
    rw [hres_neg, neg_smul, smul_neg, neg_neg, mul_smul, norm_smul, norm_smul Complex.I,
      Complex.norm_I, one_mul] at hb
    rwa [norm_smul]

/-- If `S` is a bounded analytic $C_0$-semigroup and $0 \in \rho(G)$, then
$i\mathbb{R} \subseteq \rho(G)$ and $\|\omega R(i\omega, G)\| \le K$ uniformly for all
$\omega \in \mathbb{R}$. -/
theorem IsBoundedAnalyticSemigroup.imag_resolvent_bounded_of_zero_mem
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hba : S.IsBoundedAnalyticSemigroup hS)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ,
        ‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨hres, K, hK, hbd⟩ := hba.imag_resolvent_bounded_ne_zero
  refine ⟨fun ω ↦ ?_, K, hK, fun ω ↦ ?_⟩
  · rcases eq_or_ne ω 0 with rfl | hω
    · simpa using h0
    · exact hres ω hω
  · rcases eq_or_ne ω 0 with rfl | hω
    · simp [hK.le]
    · exact hbd ω hω

/-- Every (possibly shifted) analytic $C_0$-semigroup satisfies $i\omega \in \rho(G)$ for
sufficiently large $|\omega|$ and
$\limsup_{|\omega| \to \infty} \|\omega R(i\omega, G)\| < \infty$. -/
theorem IsAnalyticSemigroup.limsup_norm_smul_resolvent_imag_lt_top
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (ha : S.IsAnalyticSemigroup hS) :
    (∀ᶠ ω : ℝ in Filter.cocompact ℝ,
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet) ∧
      Filter.limsup (fun ω : ℝ ↦
        (‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) < ⊤ := by
  obtain ⟨r, θ₀, ⟨_, hθ₀π⟩, hsec⟩ :=
    (S.isAnalyticSemigroup_iff_exists_isSectorialOfAngle hS).mp ha
  let G := S.complexGenerator hS
  let A₀ : X →ₗ.[ℂ] X := -LinearPMap.subScalar G (r : ℂ)
  change A₀.IsSectorialOfAngle θ₀ at hsec
  let θ : ℝ := (θ₀ + Real.pi / 2) / 2
  have hθ₀θ : θ₀ < θ := by dsimp only [θ]; linarith
  have hθπ2 : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hθπ : θ < Real.pi := hθπ2.trans (by linarith [Real.pi_pos])
  obtain ⟨K, hK, hbound⟩ := hsec.exists_resolvent_bound hθ₀θ hθπ
  let R : ℝ := max 1 (|r| * Real.tan θ)
  have hev_out : ∀ᶠ ω : ℝ in Filter.cocompact ℝ, R < |ω| := by
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨(Metric.closedBall (0 : ℝ) R)ᶜ,
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, le_rfl⟩,
      fun ω hω ↦ ?_⟩
    simpa only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] using hω
  have hpt : ∀ ω : ℝ, R < |ω| →
      ((ω : ℂ) * Complex.I) ∈ G.continuousResolventSet ∧
        ‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
    intro ω hω
    let w : ℂ := (r : ℂ) - (ω : ℂ) * Complex.I
    have hw_not : w ∉ Complex.closedSector θ := sub_ofReal_mul_I_notMem_closedSector hθπ2 hω
    have hw_sub : -w ∈ (LinearPMap.subScalar G (r : ℂ)).continuousResolventSet :=
      LinearPMap.mem_continuousResolventSet_neg_iff.mp (by
        simpa only [neg_neg] using
          hsec.mem_resolventSet fun hmem ↦ hw_not (Complex.closedSector_mono hθ₀θ.le hmem))
    have hw_eq : -w + (r : ℂ) = (ω : ℂ) * Complex.I := by dsimp only [w]; ring
    have hω_resG : ((ω : ℂ) * Complex.I) ∈ G.continuousResolventSet := by
      have h := TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff.mp hw_sub
      rwa [hw_eq] at h
    have hres_eq : A₀.resolvent w = -G.resolvent ((ω : ℂ) * Complex.I) := by
      dsimp only [A₀]
      have hneg : A₀.resolvent (-(-w)) = -(LinearPMap.subScalar G (r : ℂ)).resolvent (-w) :=
        LinearPMap.resolvent_neg hw_sub
      rw [neg_neg] at hneg
      rw [hneg, TauCeti.LinearPMap.resolvent_subScalar (by rw [hw_eq]; exact hω_resG), hw_eq]
    have hnorm_le : |ω| ≤ ‖w‖ := by
      have him : |w.im| = |ω| := by simp [w]
      exact him ▸ Complex.abs_im_le_norm w
    have hwb := hbound w hw_not
    rw [hres_eq, smul_neg, norm_neg, norm_smul] at hwb
    refine ⟨hω_resG, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)).trans hwb
  exact ⟨hev_out.mono fun ω hω ↦ (hpt ω hω).1,
    lt_of_le_of_lt (Filter.limsup_le_of_le
      (h := hev_out.mono fun ω hω ↦ EReal.coe_le_coe_iff.mpr (hpt ω hω).2))
      (EReal.coe_lt_top K)⟩

/-- **Imaginary-axis resolvent characterization for `IsBoundedAnalyticSemigroup`**: a uniformly
bounded complex-linear $C_0$-semigroup with $i\mathbb{R} \subseteq \rho(G)$ is bounded analytic if
and only if $\limsup_{|\omega| \to \infty} \|\omega R(i\omega, G)\| < \infty$. -/
theorem isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.complexGenerator hS).continuousResolventSet) :
    S.IsBoundedAnalyticSemigroup hS ↔ Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) < ⊤ :=
  ⟨fun hba ↦ hba.isAnalyticSemigroup.limsup_norm_smul_resolvent_imag_lt_top.2,
    fun hbd ↦ S.isBoundedAnalyticSemigroup_of_imag_resolvent_limsup hS hb hres hbd⟩

/-- **Imaginary-axis resolvent characterization for `IsAnalyticSemigroup`**: a uniformly bounded
complex-linear $C_0$-semigroup with $i\mathbb{R} \subseteq \rho(G)$ is analytic if and only if
$\limsup_{|\omega| \to \infty} \|\omega R(i\omega, G)\| < \infty$. -/
theorem isAnalyticSemigroup_iff_limsup_imag_resolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.complexGenerator hS).continuousResolventSet) :
    S.IsAnalyticSemigroup hS ↔ Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) < ⊤ :=
  ⟨fun ha ↦ ha.limsup_norm_smul_resolvent_imag_lt_top.2, fun hbd ↦
    (S.isBoundedAnalyticSemigroup_of_imag_resolvent_limsup hS hb hres hbd).isAnalyticSemigroup⟩

end ImaginaryResolvent

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

section ImaginaryResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Imaginary-axis resolvent criterion for contraction semigroups (explicit bound form)**. -/
theorem isBoundedAnalyticSemigroup_of_imag_resolvent
    (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    (hbd : ∃ K : ℝ, ∀ ω : ℝ, ‖(ω : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator
      hS).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS :=
  S.toStronglyContinuousSemigroup.isBoundedAnalyticSemigroup_of_imag_resolvent_bounded hS
    S.hasGrowthBound hres hbd

/-- **Imaginary-axis resolvent criterion for contraction semigroups (limsup form)**. -/
theorem isBoundedAnalyticSemigroup_of_imag_resolvent_limsup
    (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    (hbd : Filter.limsup (fun ω : ℝ ↦ (‖(ω : ℂ) •
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
        ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS :=
  S.toStronglyContinuousSemigroup.isBoundedAnalyticSemigroup_of_imag_resolvent_limsup hS
    S.hasGrowthBound hres hbd

/-- **Imaginary-axis resolvent characterization for contraction semigroups**. -/
theorem isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent
    (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hres : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS ↔
      Filter.limsup (fun ω : ℝ ↦ (‖(ω : ℂ) •
        (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ :=
  S.toStronglyContinuousSemigroup.isBoundedAnalyticSemigroup_iff_limsup_imag_resolvent hS
    S.hasGrowthBound hres

end ImaginaryResolvent

end TauCeti.Semigroups.ContractionSemigroup

/-! ### Part 3: Concrete positive and sharpness witnesses -/

namespace LinearPMap

private def diagTwoOp (d : Fin 2 → ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ d i * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
    (max ‖d 0‖ ‖d 1‖)
    (fun x ↦ by
      let y := WithLp.toLp 2 (fun i : Fin 2 ↦ d i * x i)
      have hM : 0 ≤ max ‖d 0‖ ‖d 1‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      have hsq : ‖y‖ ^ 2 ≤ (max ‖d 0‖ ‖d 1‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [y, Fin.sum_univ_two, norm_mul, mul_pow]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖d 0‖ ‖d 1‖) 2,
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖d 0‖ ‖d 1‖) 2,
          sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      change ‖y‖ ≤ max ‖d 0‖ ‖d 1‖ * ‖x‖
      nlinarith [norm_nonneg y, mul_nonneg hM (norm_nonneg x)])

@[simp] private lemma diagTwoOp_apply (d : Fin 2 → ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagTwoOp d x i = d i * x i := rfl

private lemma isResolventAt_diagTwo {d : Fin 2 → ℂ} {z : ℂ} (h0 : z - d 0 ≠ 0) (h1 : z - d 1 ≠ 0) :
    LinearPMap.IsResolventAt ((diagTwoOp d).toLinearMap.toPMap ⊤) z
      (diagTwoOp fun i ↦ (z - d i)⁻¹) := by
  have hne : ∀ i : Fin 2, z - d i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · ext i; change z * ((z - d i)⁻¹ * y i) - d i * ((z - d i)⁻¹ * y i) = y i
    linear_combination y i * mul_inv_cancel₀ (hne i)
  · ext i; change (z - d i)⁻¹ * (z * (x : EuclideanSpace ℂ (Fin 2)) i -
      d i * (x : EuclideanSpace ℂ (Fin 2)) i) = (x : EuclideanSpace ℂ (Fin 2)) i
    linear_combination (x : EuclideanSpace ℂ (Fin 2)) i * inv_mul_cancel₀ (hne i)

/-- Non-self-adjoint damped diagonal operator $\mathrm{diag}(-1 + i, -2 - i)$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def dampedDiagOp : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diagTwoOp ![(-1 : ℂ) + Complex.I, (-2 : ℂ) - Complex.I]).toLinearMap.toPMap ⊤

@[simp, grind =] lemma dampedDiagOp_domain : dampedDiagOp.domain = ⊤ := by dsimp [dampedDiagOp]

@[simp, grind =] lemma dampedDiagOp_apply (x : dampedDiagOp.domain) (i : Fin 2) :
    dampedDiagOp x i =
      ![(-1 : ℂ) + Complex.I, (-2 : ℂ) - Complex.I] i * (x : EuclideanSpace ℂ (Fin 2)) i := by
  cases x; dsimp [dampedDiagOp]

private lemma dampedDiagOp_dissipative (x : dampedDiagOp.domain) :
    (⟪dampedDiagOp x, (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ).re ≤ 0 := by
  rw [PiLp.inner_apply, Complex.re_sum, Fin.sum_univ_two]
  simp only [dampedDiagOp_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [sq_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0).re,
    sq_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
    sq_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1).re,
    sq_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1).im]

private lemma dampedDiagOp_imag_resolvent (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ dampedDiagOp.continuousResolventSet ∧
      ‖(ω : ℂ) • dampedDiagOp.resolvent ((ω : ℂ) * Complex.I)‖ ≤ 2 := by
  have hne0 : (ω : ℂ) * Complex.I - ((-1 : ℂ) + Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hne1 : (ω : ℂ) * Complex.I - ((-2 : ℂ) - Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hres : LinearPMap.IsResolventAt dampedDiagOp ((ω : ℂ) * Complex.I)
      (diagTwoOp fun i ↦
        ((ω : ℂ) * Complex.I - ![(-1 : ℂ) + Complex.I, (-2 : ℂ) - Complex.I] i)⁻¹) :=
    isResolventAt_diagTwo hne0 hne1
  refine ⟨hres.mem_continuousResolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg _) (le_max_left _ _)) _)
    (abs_nonneg ω)).trans ?_
  have hb (a b : ℝ) (ha : |b| ≤ |a|) (ha0 : a ≠ 0) :
      |ω| * ‖((ω : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I))⁻¹‖ ≤ 2 := by
    have hnz : (ω : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := fun h ↦
      ha0 (by simpa using congrArg Complex.re h)
    have hsq : |ω| ^ 2 ≤ (2 * ‖(ω : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
        zero_sub, Complex.sub_im, Complex.add_im, Complex.mul_im, sq_abs]
      nlinarith [(by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) ha 2 : b ^ 2 ≤ a ^ 2),
        sq_nonneg (ω - 2 * b), sq_nonneg a, sq_nonneg (ω - b)]
    have hle : |ω| ≤ 2 * ‖(ω : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
      nlinarith [abs_nonneg ω, norm_nonneg ((ω : ℂ) * Complex.I - ((a : ℂ) + (b : ℂ) * Complex.I))]
    rw [norm_inv, ← div_eq_mul_inv]; exact (div_le_iff₀ (norm_pos_iff.mpr hnz)).mpr (by linarith)
  rw [mul_max_of_nonneg _ _ (abs_nonneg ω)]
  exact max_le (by simpa using hb (-1) 1 (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hb (-2) (-1) (by norm_num) (by norm_num))

/-- End-to-end positive witness uniting complex dissipative generation and imaginary-axis
resolvent analyticity on the non-self-adjoint damped diagonal operator `dampedDiagOp`: it
generates a complex-linear contraction semigroup `S` which is bounded analytic. -/
theorem dampedDiagContraction_isBoundedAnalytic :
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup (EuclideanSpace ℂ (Fin 2)))
      (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = dampedDiagOp ∧
        S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS := by
  have hdense : Dense (dampedDiagOp.domain : Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [dampedDiagOp_domain, Submodule.top_coe]; exact dense_univ
  obtain ⟨S, hS, hgen⟩ :=
    exists_contractionSemigroup_of_re_inner_nonpos_zero_mem_resolventSet
      hdense dampedDiagOp_dissipative (by simpa using (dampedDiagOp_imag_resolvent 0).1)
  exact ⟨S, hS, hgen, S.isBoundedAnalyticSemigroup_of_imag_resolvent hS
    (fun ω ↦ by rw [hgen]; exact (dampedDiagOp_imag_resolvent ω).1)
    ⟨2, fun ω ↦ by rw [hgen]; exact (dampedDiagOp_imag_resolvent ω).2⟩⟩

/-- Non-dissipative identity operator on $\mathbb{C}$ (everywhere defined, $0 \in \rho(I)$). -/
def posIdOp : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

@[simp, grind =] lemma posIdOp_domain : posIdOp.domain = ⊤ := by dsimp [posIdOp]

@[simp, grind =] lemma posIdOp_apply (x : posIdOp.domain) : posIdOp x = (x : ℂ) := by
  cases x; dsimp [posIdOp]

/-- Negative witness for complex dissipative contraction generation: `posIdOp` is densely defined
with $0 \in \rho(\mathrm{id})$, yet fails inner-product dissipativity and does not generate a
contraction semigroup. -/
theorem not_exists_contractionSemigroup_posIdOp :
    Dense (posIdOp.domain : Set ℂ) ∧ (0 : ℂ) ∈ posIdOp.continuousResolventSet ∧
      ¬ (∀ x : posIdOp.domain, (⟪posIdOp x, (x : ℂ)⟫_ℂ).re ≤ 0) ∧
      ¬ ∃ (S : TauCeti.Semigroups.ContractionSemigroup ℂ)
          (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
          S.toStronglyContinuousSemigroup.complexGenerator hS = posIdOp := by
  have hdense : Dense (posIdOp.domain : Set ℂ) := by
    rw [posIdOp_domain, Submodule.top_coe]; exact dense_univ
  have h0 : (0 : ℂ) ∈ posIdOp.continuousResolventSet := by
    refine LinearPMap.IsResolventAt.mem_continuousResolventSet (R := -ContinuousLinearMap.id ℂ ℂ)
      ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · change (0 : ℂ) • (-y) - posIdOp ⟨-y, Submodule.mem_top⟩ = y; simp
    · change -((0 : ℂ) • (x : ℂ) - posIdOp x) = (x : ℂ); simp
  refine ⟨hdense, h0, fun hdiss ↦ ?_, ?_⟩
  · have h1 := hdiss ⟨1, Submodule.mem_top⟩; rw [posIdOp_apply] at h1; norm_num at h1
  · rintro ⟨S, hS, hgen⟩
    have hmem : (1 : ℂ) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain := by
      rw [hgen]; exact Submodule.mem_top
    have h1 := S.re_inner_complexGenerator_nonpos hS ⟨1, hmem⟩
    have heq : S.toStronglyContinuousSemigroup.complexGenerator hS ⟨1, hmem⟩ = 1 := by
      simpa using LinearPMap.congr_fun hgen hmem (by rw [posIdOp_domain]; exact Submodule.mem_top)
    rw [heq] at h1; norm_num at h1

end LinearPMap

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Negative witness for $i\mathbb{R} \subseteq \rho(G)$ in imaginary-axis resolvent analyticity:
the unitary group `unitaryPhaseSemigroup` on $\mathbb{C}$ is a complex-linear contraction
semigroup whose complex generator has $i \notin \rho(G)$. -/
theorem not_mem_resolventSet_unitaryPhaseSemigroup_I :
    ((1 : ℝ) : ℂ) * Complex.I ∉
      (unitaryPhaseSemigroup.complexGenerator
        isComplexLinear_unitaryPhaseSemigroup).continuousResolventSet := by
  intro hres
  let S := unitaryPhaseSemigroup
  let hS := isComplexLinear_unitaryPhaseSemigroup
  have horb : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t (1 : ℂ)) Complex.I (Set.Ici 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    refine hlin.hasDerivWithinAt.congr (fun t (ht : 0 ≤ t) ↦ ?_) (by simp)
    rw [S.realOperator_def, ← S.complexLinearOperator_apply hS]
    simp [S, Real.coe_toNNReal t ht]
  obtain ⟨h1_dom, hgen1⟩ := (S.realOperator_hasDerivWithinAt_zero_iff 1 Complex.I).mp horb
  have h1_cdom : (1 : ℂ) ∈ (S.complexGenerator hS).domain := by
    rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
  have heig : S.complexGenerator hS ⟨1, h1_cdom⟩ = (((1 : ℝ) : ℂ) * Complex.I) • (1 : ℂ) := by
    rw [S.complexGenerator_apply hS, hgen1, Complex.ofReal_one, one_mul, smul_eq_mul, mul_one]
  exact one_ne_zero (congrArg Subtype.val
    (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨1, h1_cdom⟩ heig))

private noncomputable def lp1DiagOp (w : ℕ → ℝ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  let L : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun x ↦
        ⟨fun n : ℕ ↦ w n * x n, by
          change Memℓp (fun n : ℕ ↦ w n * x n) 1
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hx.mul_left C)
          simp only [ENNReal.toReal_one, Real.rpow_one, norm_mul]
          exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)⟩
      map_add' := fun x y ↦ by ext n; exact mul_add (w n) (x n) (y n)
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm (w n) c (x n) }
  LinearMap.mkContinuous L C fun x ↦ by
    have hx : Summable (fun n : ℕ ↦ ‖x n‖) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (hx.mul_left C)
    · change ‖w n * x n‖ ≤ C * ‖x n‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        change ‖w n * x n‖ ≤ C * ‖x n‖
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)) (hx.mul_left C)

private lemma lp1DiagOp_apply (w : ℕ → ℝ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C)
    (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) : lp1DiagOp w C hw x n = w n * x n := rfl

private noncomputable def cLp1DiagOp (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C) :
    TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℂ]
      TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) :=
  (lp1DiagOp (fun n ↦ (w n).re) C fun n ↦
    (Real.norm_eq_abs _).symm ▸ (Complex.abs_re_le_norm _).trans (hw n)).complexify +
  Complex.I • (lp1DiagOp (fun n ↦ (w n).im) C fun n ↦
    (Real.norm_eq_abs _).symm ▸ (Complex.abs_im_le_norm _).trans (hw n)).complexify

private lemma cLp1DiagOp_apply_re (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C)
    (z : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) (n : ℕ) :
    (cLp1DiagOp w C hw z).re n = (w n).re * z.re n - (w n).im * z.im n := by
  simp [cLp1DiagOp, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im, lp1DiagOp_apply, sub_eq_add_neg]

private lemma cLp1DiagOp_apply_im (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C)
    (z : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) (n : ℕ) :
    (cLp1DiagOp w C hw z).im n = (w n).re * z.im n + (w n).im * z.re n := by
  simp [cLp1DiagOp, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im, lp1DiagOp_apply]

private lemma norm_cLp1DiagOp_le (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) :
    ‖cLp1DiagOp w C hw‖ ≤ 2 * C := by
  dsimp only [cLp1DiagOp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, ContinuousLinearMap.norm_complexify,
    ContinuousLinearMap.norm_complexify]
  have h1 : ‖lp1DiagOp (fun n ↦ (w n).re) C fun n ↦
      (Real.norm_eq_abs _).symm ▸ (Complex.abs_re_le_norm _).trans (hw n)‖ ≤ C := by
    dsimp [lp1DiagOp]; exact LinearMap.mkContinuous_norm_le _ hC _
  have h2 : ‖lp1DiagOp (fun n ↦ (w n).im) C fun n ↦
      (Real.norm_eq_abs _).symm ▸ (Complex.abs_im_le_norm _).trans (hw n)‖ ≤ C := by
    dsimp [lp1DiagOp]; exact LinearMap.mkContinuous_norm_le _ hC _
  linarith

private lemma tendsto_lp1DiagOp_zero (f : ℝ≥0 → ℕ → ℝ)
    (hf : ∀ n, Tendsto (fun t : ℝ≥0 ↦ f t n) (𝓝 0) (𝓝 0))
    (hfb : ∀ t n, |f t n| ≤ 2) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Tendsto (fun t : ℝ≥0 ↦ ‖lp1DiagOp (f t) 2 (fun n ↦ by
        simpa [Real.norm_eq_abs] using hfb t n) x‖) (𝓝 0) (𝓝 0) := by
  have hx : Summable (fun n : ℕ ↦ ‖x n‖) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
  have hnorm : ∀ t : ℝ≥0, ‖lp1DiagOp (f t) 2 (fun n ↦ by
      simpa [Real.norm_eq_abs] using hfb t n) x‖ = ∑' n : ℕ, |f t n| * ‖x n‖ := fun t ↦ by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    refine tsum_congr fun n ↦ ?_; change ‖f t n * x n‖ = _; rw [norm_mul, Real.norm_eq_abs]
  simp_rw [hnorm]
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hx.mul_left 2)
    (f := fun (t : ℝ≥0) (n : ℕ) ↦ |f t n| * ‖x n‖) (g := fun _ : ℕ ↦ (0 : ℝ))
    (fun n ↦ by simpa using ((hf n).abs.mul_const ‖x n‖))
    (Eventually.of_forall fun t n ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hfb t n) (norm_nonneg _))

private noncomputable def ladderEig (n : ℕ) : ℂ := ⟨-(1 / ((n : ℝ) + 1)), (n : ℝ)⟩

private lemma norm_exp_ladderEig_le_one (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ‖Complex.exp (ladderEig n * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
  have hre : (ladderEig n * (t : ℂ)).re = -(1 / ((n : ℝ) + 1)) * t := by
    simp [ladderEig, Complex.mul_re]
  rw [hre]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht

/-- Infinite-dimensional Banach-space bounded $C_0$-semigroup $L(t) x =
\bigl(e^{(-(n+1)^{-1} + i n) t} x_n\bigr)_{n \in \mathbb{N}}$ on the complexification of
$\ell^1(\mathbb{N}; \mathbb{R})$. -/
def slowDampingLadderSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) where
  toFun t := (cLp1DiagOp (fun n ↦ Complex.exp (ladderEig n * (t : ℂ))) 1
    (norm_exp_ladderEig_le_one t t.val_nonneg)).restrictScalars ℝ
  map_zero' := by ext z n <;> simp [cLp1DiagOp_apply_re, cLp1DiagOp_apply_im]
  map_add' s t := by
    ext z n <;>
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        cLp1DiagOp_apply_re, cLp1DiagOp_apply_im, NNReal.coe_add, Complex.ofReal_add, mul_add,
        Complex.exp_add, Complex.mul_re, Complex.mul_im]
      ring
  continuousAt_zero' z := by
    have h0 : (cLp1DiagOp (fun n ↦ Complex.exp (ladderEig n * ((0 : ℝ≥0) : ℂ))) 1
        (norm_exp_ladderEig_le_one 0 le_rfl)).restrictScalars ℝ z = z := by
      ext n <;> simp [cLp1DiagOp_apply_re, cLp1DiagOp_apply_im]
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    let fC (t : ℝ≥0) (n : ℕ) : ℝ := (Complex.exp (ladderEig n * (t : ℂ))).re - 1
    let fS (t : ℝ≥0) (n : ℕ) : ℝ := (Complex.exp (ladderEig n * (t : ℂ))).im
    have hfCb : ∀ t n, |fC t n| ≤ 2 := fun t n ↦ (abs_sub _ _).trans <| by
      linarith [(Complex.abs_re_le_norm _).trans (norm_exp_ladderEig_le_one t t.val_nonneg n),
        abs_one (α := ℝ)]
    have hfSb : ∀ t n, |fS t n| ≤ 2 := fun t n ↦
      ((Complex.abs_im_le_norm _).trans (norm_exp_ladderEig_le_one t t.val_nonneg n)).trans
          (by norm_num)
    have hC_lim : ∀ n, Tendsto (fun t : ℝ≥0 ↦ fC t n) (𝓝 0) (𝓝 0) := fun n ↦ by
      have hc : Continuous (fun t : ℝ≥0 ↦ fC t n) := by dsimp [fC]; fun_prop
      simpa [fC] using (hc.continuousAt (x := (0 : ℝ≥0))).tendsto
    have hS_lim : ∀ n, Tendsto (fun t : ℝ≥0 ↦ fS t n) (𝓝 0) (𝓝 0) := fun n ↦ by
      have hc : Continuous (fun t : ℝ≥0 ↦ fS t n) := by dsimp [fS]; fun_prop
      simpa [fS] using (hc.continuousAt (x := (0 : ℝ≥0))).tendsto
    have hsum := ((tendsto_lp1DiagOp_zero fC hC_lim hfCb z.re).add
      (tendsto_lp1DiagOp_zero fS hS_lim hfSb z.im)).add
      ((tendsto_lp1DiagOp_zero fC hC_lim hfCb z.im).add
      (tendsto_lp1DiagOp_zero fS hS_lim hfSb z.re))
    simp only [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
    refine (TauCeti.Complexification.norm_le_norm_re_add_norm_im _).trans (add_le_add ?_ ?_)
    · have hre : ((cLp1DiagOp (fun n ↦ Complex.exp (ladderEig n * (t : ℂ))) 1
          (norm_exp_ladderEig_le_one t t.val_nonneg)).restrictScalars ℝ z - z).re =
          lp1DiagOp (fC t) 2 (fun n ↦ by simpa [Real.norm_eq_abs] using hfCb t n) z.re -
          lp1DiagOp (fS t) 2 (fun n ↦ by simpa [Real.norm_eq_abs] using hfSb t n) z.im := by
        ext n
        rw [TauCeti.Complexification.sub_re, FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply,
          Pi.sub_apply, ContinuousLinearMap.coe_restrictScalars', cLp1DiagOp_apply_re,
          lp1DiagOp_apply, lp1DiagOp_apply]
        dsimp [fC, fS]; ring
      rw [hre]; exact norm_sub_le _ _
    · have him : ((cLp1DiagOp (fun n ↦ Complex.exp (ladderEig n * (t : ℂ))) 1
          (norm_exp_ladderEig_le_one t t.val_nonneg)).restrictScalars ℝ z - z).im =
          lp1DiagOp (fC t) 2 (fun n ↦ by simpa [Real.norm_eq_abs] using hfCb t n) z.im +
          lp1DiagOp (fS t) 2 (fun n ↦ by simpa [Real.norm_eq_abs] using hfSb t n) z.re := by
        ext n
        rw [TauCeti.Complexification.sub_im, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
          Pi.add_apply, ContinuousLinearMap.coe_restrictScalars', cLp1DiagOp_apply_im,
          lp1DiagOp_apply, lp1DiagOp_apply]
        dsimp [fC, fS]; ring
      rw [him]; exact norm_add_le _ _

@[simp, grind =] lemma slowDampingLadderSemigroup_apply_re (t : ℝ≥0)
    (z : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) (n : ℕ) :
    (slowDampingLadderSemigroup t z).re n =
      (Complex.exp ((⟨-(1 / ((n : ℝ) + 1)), (n : ℝ)⟩ : ℂ) * (t : ℂ))).re * z.re n -
        (Complex.exp ((⟨-(1 / ((n : ℝ) + 1)), (n : ℝ)⟩ : ℂ) * (t : ℂ))).im * z.im n := by
  exact cLp1DiagOp_apply_re (fun m ↦ Complex.exp (ladderEig m * (t : ℂ))) 1
    (norm_exp_ladderEig_le_one t t.val_nonneg) z n

@[simp, grind =] lemma slowDampingLadderSemigroup_apply_im (t : ℝ≥0)
    (z : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) (n : ℕ) :
    (slowDampingLadderSemigroup t z).im n =
      (Complex.exp ((⟨-(1 / ((n : ℝ) + 1)), (n : ℝ)⟩ : ℂ) * (t : ℂ))).re * z.im n +
        (Complex.exp ((⟨-(1 / ((n : ℝ) + 1)), (n : ℝ)⟩ : ℂ) * (t : ℂ))).im * z.re n := by
  exact cLp1DiagOp_apply_im (fun m ↦ Complex.exp (ladderEig m * (t : ℂ))) 1
    (norm_exp_ladderEig_le_one t t.val_nonneg) z n

/-- `slowDampingLadderSemigroup` is complex linear. -/
theorem isComplexLinear_slowDampingLadderSemigroup :
    slowDampingLadderSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c z
  exact (cLp1DiagOp (fun n ↦ Complex.exp (ladderEig n * (t : ℂ))) 1
    (norm_exp_ladderEig_le_one t t.val_nonneg)).map_smul c z

/-- `slowDampingLadderSemigroup` has growth bound `(0, 2)`. -/
theorem hasGrowthBound_slowDampingLadderSemigroup :
    slowDampingLadderSemigroup.HasGrowthBound 0 2 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound (by norm_num)
    fun t _ ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖(cLp1DiagOp _ 1 _).restrictScalars ℝ‖ ≤ 2
  rw [ContinuousLinearMap.norm_restrictScalars]
  simpa using norm_cLp1DiagOp_le _ 1 zero_le_one
    (norm_exp_ladderEig_le_one t.toNNReal t.toNNReal.val_nonneg)

private def evCoordCLM (isIm : Bool) (n : ℕ) :
    TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] ℝ :=
  { toFun := fun v ↦ if isIm then v.im n else v.re n
    map_add' := fun _ _ ↦ by cases isIm <;> rfl
    map_smul' := fun r v ↦ by cases isIm <;> simp
    cont := AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun v : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) ↦
           if isIm then v.im n else v.re n
         map_zero' := by cases isIm <;> simp
         map_add' := fun _ _ ↦ by cases isIm <;> rfl } :
        TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) →+ ℝ) 1 fun v ↦ by
      rw [one_mul]; cases isIm
      · exact (lp.norm_apply_le_norm (by norm_num) v.re n).trans
          (TauCeti.Complexification.norm_re_le v)
      · exact (lp.norm_apply_le_norm (by norm_num) v.im n).trans
          (TauCeti.Complexification.norm_im_le v) }

private lemma slowDampingLadder_generator_apply
    (x : slowDampingLadderSemigroup.generator.domain) (n : ℕ) :
    (slowDampingLadderSemigroup.generator x).re n =
      (ladderEig n).re * x.val.re n - (ladderEig n).im * x.val.im n ∧
    (slowDampingLadderSemigroup.generator x).im n =
      (ladderEig n).re * x.val.im n + (ladderEig n).im * x.val.re n := by
  let S := slowDampingLadderSemigroup
  have hxS : (x : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) ∈ S.domain := by
    rw [← S.generator_domain]; exact x.property
  have hexp_split (t : ℝ) :
      Complex.exp (ladderEig n * (t : ℂ)) =
        ((Real.exp ((ladderEig n).re * t) : ℝ) : ℂ) *
          (Real.cos ((ladderEig n).im * t) + Real.sin ((ladderEig n).im * t) * Complex.I) := by
    rw [show ladderEig n * (t : ℂ) = (((ladderEig n).re * t : ℝ) : ℂ) +
      (((ladderEig n).im * t : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp,
      Complex.exp_add, Complex.exp_mul_I]
    simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hd_re : HasDerivAt (fun t : ℝ ↦ (Complex.exp (ladderEig n * (t : ℂ))).re)
      (ladderEig n).re 0 := by
    have heq : (fun t : ℝ ↦ (Complex.exp (ladderEig n * (t : ℂ))).re) =
        fun t : ℝ ↦ Real.exp ((ladderEig n).re * t) * Real.cos ((ladderEig n).im * t) := by
      ext t; rw [hexp_split]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, sub_zero]
    rw [heq]
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (ladderEig n).re).exp
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (ladderEig n).im).cos
    convert h1.mul h2 using 1 <;> first | rfl | simp
  have hd_im : HasDerivAt (fun t : ℝ ↦ (Complex.exp (ladderEig n * (t : ℂ))).im)
      (ladderEig n).im 0 := by
    have heq : (fun t : ℝ ↦ (Complex.exp (ladderEig n * (t : ℂ))).im) =
        fun t : ℝ ↦ Real.exp ((ladderEig n).re * t) * Real.sin ((ladderEig n).im * t) := by
      ext t; rw [hexp_split]
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, sub_zero, zero_add]
    rw [heq]
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (ladderEig n).re).exp
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (ladderEig n).im).sin
    convert h1.mul h2 using 1 <;> first | rfl | simp
  have hslope_lim : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivAt f d 0 →
      Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) := fun {f} {d} hf ↦ by
    have hI : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
    simpa only [hI] using
      hasDerivWithinAt_iff_tendsto_slope.mp (hf.hasDerivWithinAt (s := Set.Ici 0))
  constructor
  · have h1 := ((evCoordCLM false n).continuous.continuousAt.tendsto).comp
      (S.generator_tendsto ⟨x.val, hxS⟩)
    have heq : (fun t : ℝ ↦
        slope (fun s : ℝ ↦ (Complex.exp (ladderEig n * (s : ℂ))).re) 0 t * x.val.re n -
          slope (fun s : ℝ ↦ (Complex.exp (ladderEig n * (s : ℂ))).im) 0 t * x.val.im n) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦ evCoordCLM false n ((1 / t) • (S.realOperator t x.val - x.val))) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [S]
      simp only [evCoordCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Bool.false_eq_true, ↓reduceIte, TauCeti.Complexification.real_smul_re,
        TauCeti.Complexification.sub_re, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul,
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        slowDampingLadderSemigroup_apply_re, Real.coe_toNNReal t ht.le, slope_def_module, one_div,
        sub_zero]
      rw [show ladderEig n * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, Complex.one_re,
        Complex.one_im]
      dsimp only [ladderEig]; rw [one_div, add_comm (n : ℝ) 1]; ring
    exact tendsto_nhds_unique h1
      ((((hslope_lim hd_re).mul_const (x.val.re n)).sub
        ((hslope_lim hd_im).mul_const (x.val.im n))).congr' heq)
  · have h1 := ((evCoordCLM true n).continuous.continuousAt.tendsto).comp
      (S.generator_tendsto ⟨x.val, hxS⟩)
    have heq : (fun t : ℝ ↦
        slope (fun s : ℝ ↦ (Complex.exp (ladderEig n * (s : ℂ))).re) 0 t * x.val.im n +
          slope (fun s : ℝ ↦ (Complex.exp (ladderEig n * (s : ℂ))).im) 0 t * x.val.re n) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦ evCoordCLM true n ((1 / t) • (S.realOperator t x.val - x.val))) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [S]
      simp only [evCoordCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ↓reduceIte, TauCeti.Complexification.real_smul_im, TauCeti.Complexification.sub_im,
        FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        slowDampingLadderSemigroup_apply_im, Real.coe_toNNReal t ht.le, slope_def_module, one_div,
        sub_zero]
      rw [show ladderEig n * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero, Complex.one_re,
        Complex.one_im]
      dsimp only [ladderEig]; rw [one_div, add_comm (n : ℝ) 1]; ring
    exact tendsto_nhds_unique h1
      ((((hslope_lim hd_re).mul_const (x.val.im n)).add
        ((hslope_lim hd_im).mul_const (x.val.re n))).congr' heq)

private lemma slowDampingLadder_isResolventAt (ω : ℝ) :
    let C : ℝ := Nat.ceil |ω| + 2
    ∃ (hw : ∀ n : ℕ, ‖((ω : ℂ) * Complex.I - ladderEig n)⁻¹‖ ≤ C),
      LinearPMap.IsResolventAt
        (slowDampingLadderSemigroup.complexGenerator isComplexLinear_slowDampingLadderSemigroup)
        ((ω : ℂ) * Complex.I)
        (cLp1DiagOp (fun n ↦ ((ω : ℂ) * Complex.I - ladderEig n)⁻¹) C hw) := by
  let S := slowDampingLadderSemigroup; let hS := isComplexLinear_slowDampingLadderSemigroup
  let G := S.complexGenerator hS; let C : ℝ := Nat.ceil |ω| + 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hlb : ∀ n : ℕ, 1 / C ≤ ‖(ω : ℂ) * Complex.I - ladderEig n‖ := fun n ↦ by
    by_cases hn : (n : ℝ) ≤ Nat.ceil |ω| + 1
    · have hre : 1 / C ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by dsimp only [C]; linarith)
      have hre_eq : |((ω : ℂ) * Complex.I - ladderEig n).re| = 1 / ((n : ℝ) + 1) := by
        simp only [ladderEig, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub, neg_neg]
        exact abs_of_pos (by positivity)
      exact hre.trans (hre_eq ▸ Complex.abs_re_le_norm _)
    · push Not at hn
      have him_ge : 1 ≤ |ω - (n : ℝ)| := by
        have := Nat.le_ceil |ω|; have := le_abs_self ω; rw [abs_of_neg (by linarith)]; linarith
      have him_eq : |((ω : ℂ) * Complex.I - ladderEig n).im| = |ω - (n : ℝ)| := by
        simp [ladderEig, Complex.sub_im, Complex.mul_im]
      exact (div_le_one_of_le₀ (by dsimp only [C]; linarith [(Nat.cast_nonneg ⌈|ω|⌉₊ :
        (0 : ℝ) ≤ _)]) hC.le).trans (him_ge.trans (him_eq ▸ Complex.abs_im_le_norm _))
  have hinv_le : ∀ n : ℕ, ‖((ω : ℂ) * Complex.I - ladderEig n)⁻¹‖ ≤ C := fun n ↦ by
    rw [norm_inv]
    exact (inv_le_comm₀ (lt_of_lt_of_le (by positivity) (hlb n)) hC).mpr
      (by simpa [one_div] using hlb n)
  refine ⟨hinv_le, ?_⟩
  let R := cLp1DiagOp (fun n ↦ ((ω : ℂ) * Complex.I - ladderEig n)⁻¹) C hinv_le
  have hne : ∀ n : ℕ, (ω : ℂ) * Complex.I - ladderEig n ≠ 0 := fun n ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hlb n))
  let eBasis : ℕ → TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) :=
    fun n ↦ TauCeti.Complexification.ofReal (lp.single 1 n 1)
  have hsingle : ∀ n : ℕ, (eBasis n, ladderEig n • eBasis n) ∈ G.graph := fun n ↦ by
    have horb : HasDerivWithinAt
        (fun t : ℝ ↦ S.realOperator t (eBasis n)) (ladderEig n • eBasis n) (Set.Ici 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (ladderEig n * (t : ℂ))) (ladderEig n) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (ladderEig n)).cexp
      refine (hd.smul_const (eBasis n)).hasDerivWithinAt.congr (fun t (ht : 0 ≤ t) ↦ ?_) (by simp)
      ext m
      · rw [S.realOperator_def, TauCeti.Complexification.smul_re,
          TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, smul_zero,
          sub_zero, slowDampingLadderSemigroup_apply_re, Real.coe_toNNReal t ht]
        simp only [eBasis, TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
          lp.single_apply]
        by_cases hm : m = n <;> simp [hm, ladderEig]
      · rw [S.realOperator_def, TauCeti.Complexification.smul_im,
          TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im, smul_zero,
          add_zero, slowDampingLadderSemigroup_apply_im, Real.coe_toNNReal t ht]
        simp only [eBasis, TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
          lp.single_apply]
        by_cases hm : m = n <;> simp [hm, ladderEig]
    obtain ⟨_, hgen⟩ := (S.realOperator_hasDerivWithinAt_zero_iff _ _).mp horb
    refine G.mem_graph_iff.mpr ⟨⟨eBasis n, by rwa [S.complexGenerator_domain hS,
      S.mem_complexDomain_iff hS]⟩, rfl, by rw [S.complexGenerator_apply hS, hgen]⟩
  let ofReCLM : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) :=
    { toFun := TauCeti.Complexification.ofReal
      map_add' := fun x y ↦ by ext n <;> simp
      map_smul' := fun r x ↦ by ext n <;> simp
      cont := AddMonoidHomClass.continuous_of_bound
        ({ toFun := TauCeti.Complexification.ofReal,
           map_zero' := TauCeti.Complexification.ofReal_zero,
           map_add' := fun x y ↦ by ext n <;> simp } : lp (fun _ : ℕ ↦ ℝ) 1 →+ _) 1 fun x ↦ by
        change ‖TauCeti.Complexification.ofReal x‖ ≤ 1 * ‖x‖
        rw [one_mul, TauCeti.Complexification.norm_ofReal] }
  have hgraph : ∀ y : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1),
      (R y, ((ω : ℂ) * Complex.I) • R y - y) ∈ G.graph := by
    intro y
    have hhas_re := (ofReCLM.hasSum (lp.hasSum_single (by norm_num) y.re)).tendsto_sum_nat
    have hhas_im := (ofReCLM.hasSum (lp.hasSum_single (by norm_num) y.im)).tendsto_sum_nat
    have hre (n : ℕ) : ofReCLM (lp.single 1 n (y.re n)) = (y.re n : ℂ) • eBasis n := by
      ext m <;> (by_cases hm : m = n <;> simp [eBasis, ofReCLM, lp.single_apply, hm])
    have him (n : ℕ) : Complex.I • ofReCLM (lp.single 1 n (y.im n)) =
        (Complex.I * (y.im n : ℂ)) • eBasis n := by
      ext m <;> (by_cases hm : m = n <;> simp [eBasis, ofReCLM, lp.single_apply, mul_comm, hm])
    have hyhas : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ((y.re n : ℂ) • eBasis n + (Complex.I * (y.im n : ℂ)) • eBasis n)) atTop (nhds y) := by
      have him' := ((continuous_const_smul Complex.I :
          Continuous fun v : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) ↦
            Complex.I • v).tendsto _).comp hhas_im
      have htot := hhas_re.add him'
      have hof : ofReCLM y.re + Complex.I • ofReCLM y.im = y :=
        TauCeti.Complexification.re_add_I_smul_im y
      rw [hof] at htot
      simpa only [Function.comp_def, Finset.sum_add_distrib, Finset.smul_sum, hre, him] using htot
    have hRhas := (R.continuous.tendsto y).comp hyhas
    refine (S.isClosed_complexGenerator hS).mem_of_tendsto
      (hRhas.prodMk_nhds ((hRhas.const_smul ((ω : ℂ) * Complex.I)).sub hyhas))
      (Eventually.of_forall fun N ↦ ?_)
    have hmem_e (c : ℂ) (n : ℕ) :
        (R (c • eBasis n), ((ω : ℂ) * Complex.I) • R (c • eBasis n) - c • eBasis n) ∈ G.graph := by
      have hR1 : R (eBasis n) = ((ω : ℂ) * Complex.I - ladderEig n)⁻¹ • eBasis n := by
        ext m
        · rw [cLp1DiagOp_apply_re, TauCeti.Complexification.smul_re]
          by_cases hm : m = n <;> simp [eBasis, lp.single_apply, hm]
        · rw [cLp1DiagOp_apply_im, TauCeti.Complexification.smul_im]
          by_cases hm : m = n <;> simp [eBasis, lp.single_apply, hm]
      have hRc : R (c • eBasis n) = (c * ((ω : ℂ) * Complex.I - ladderEig n)⁻¹) • eBasis n := by
        rw [R.map_smul, hR1, smul_smul]
      have hce : c • eBasis n = ((ω : ℂ) * Complex.I - ladderEig n) •
          ((c * ((ω : ℂ) * Complex.I - ladderEig n)⁻¹) • eBasis n) := by
        rw [smul_smul]; congr 1; field_simp [hne n]
      rw [hRc, hce, sub_smul, sub_sub_cancel]
      simpa only [Prod.smul_mk, smul_smul, mul_comm] using
        G.graph.smul_mem (c * ((ω : ℂ) * Complex.I - ladderEig n)⁻¹) (hsingle n)
    have hmemN := sum_mem fun n (_ : n ∈ Finset.range N) ↦
      G.graph.add_mem (hmem_e (y.re n : ℂ) n) (hmem_e (Complex.I * (y.im n : ℂ)) n)
    have hpair : (∑ n ∈ Finset.range N,
          ((R ((y.re n : ℂ) • eBasis n), ((ω : ℂ) * Complex.I) • R ((y.re n : ℂ) • eBasis n) -
              (y.re n : ℂ) • eBasis n) +
           (R ((Complex.I * (y.im n : ℂ)) • eBasis n),
             ((ω : ℂ) * Complex.I) • R ((Complex.I * (y.im n : ℂ)) • eBasis n) -
               (Complex.I * (y.im n : ℂ)) • eBasis n))) =
        (R (∑ n ∈ Finset.range N,
            ((y.re n : ℂ) • eBasis n + (Complex.I * (y.im n : ℂ)) • eBasis n)),
         ((ω : ℂ) * Complex.I) • R (∑ n ∈ Finset.range N,
           ((y.re n : ℂ) • eBasis n + (Complex.I * (y.im n : ℂ)) • eBasis n)) -
         ∑ n ∈ Finset.range N, ((y.re n : ℂ) • eBasis n + (Complex.I * (y.im n : ℂ)) • eBasis n)) :=
      Prod.ext (by simp [Prod.fst_sum, map_sum])
        (by simp [Prod.snd_sum, map_sum, Finset.smul_sum, Finset.sum_add_distrib]; abel)
    dsimp only [Function.comp_def]; rwa [← hpair]
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph]
  refine ⟨hgraph, fun p hp ↦ ?_⟩
  obtain ⟨x, hx1, hAx⟩ := G.mem_graph_iff.mp hp; rw [← hx1, ← hAx]
  have hxdom : (x : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1)) ∈ S.generator.domain := by
    rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]; exact
        x.property
  have hcoord_id (n : ℕ) :
      ((R (((ω : ℂ) * Complex.I) • x.val - S.complexGenerator hS x)).re n = x.val.re n ∧
       (R (((ω : ℂ) * Complex.I) • x.val - S.complexGenerator hS x)).im n = x.val.im n) := by
    obtain ⟨hre, him⟩ := slowDampingLadder_generator_apply ⟨x.val, hxdom⟩ n
    have hinv_re := congrArg Complex.re (inv_mul_cancel₀ (hne n))
    have hinv_im := congrArg Complex.im (inv_mul_cancel₀ (hne n))
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
      at hinv_re hinv_im
    rw [S.complexGenerator_apply hS]
    change (R (((ω : ℂ) * Complex.I) • x.val - S.generator ⟨x.val, _⟩)).re n = x.val.re n ∧
      (R (((ω : ℂ) * Complex.I) • x.val - S.generator ⟨x.val, _⟩)).im n = x.val.im n
    rw [cLp1DiagOp_apply_re, cLp1DiagOp_apply_im]
    simp only [TauCeti.Complexification.sub_re, TauCeti.Complexification.sub_im,
      TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im, FunLike.coe_sub,
      FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    rw [hre, him]
    exact ⟨by linear_combination x.val.re n * hinv_re - x.val.im n * hinv_im,
           by linear_combination x.val.im n * hinv_re + x.val.re n * hinv_im⟩
  ext n
  · exact (hcoord_id n).1
  · exact (hcoord_id n).2

/-- For every $\omega \in \mathbb{R}$, $i\omega$ lies in the resolvent set of the complex
generator of `slowDampingLadderSemigroup`. -/
theorem mem_resolventSet_slowDampingLadder_imag (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈
      (slowDampingLadderSemigroup.complexGenerator
        isComplexLinear_slowDampingLadderSemigroup).continuousResolventSet :=
  (slowDampingLadder_isResolventAt ω).2.mem_continuousResolventSet

/-- Sharpness witness for imaginary-axis resolvent analyticity: although
`slowDampingLadderSemigroup` is a bounded complex-linear $C_0$-semigroup
(`hasGrowthBound_slowDampingLadderSemigroup`) with $i\mathbb{R} \subseteq \rho(G)$, its
imaginary-axis resolvent norm satisfies $\|n R(i n, G)\| \ge n (n + 1)$, so
$\limsup_{|\omega|\to\infty} \|\omega R(i\omega, G)\| = \infty$ and the semigroup is neither
bounded analytic nor analytic. -/
theorem not_isAnalyticSemigroup_slowDampingLadderSemigroup :
    ¬ slowDampingLadderSemigroup.IsAnalyticSemigroup
        isComplexLinear_slowDampingLadderSemigroup ∧
      ¬ slowDampingLadderSemigroup.IsBoundedAnalyticSemigroup
        isComplexLinear_slowDampingLadderSemigroup := by
  let S := slowDampingLadderSemigroup; let hS := isComplexLinear_slowDampingLadderSemigroup
  let G := S.complexGenerator hS
  have hnot_lim : ¬ Filter.limsup (fun ω : ℝ ↦
      (‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ := by
    intro hlt
    obtain ⟨B₀, hLB₀, _⟩ := EReal.exists_between_coe_real hlt
    let B : ℝ := max B₀ 1
    have hLB : Filter.limsup (fun ω : ℝ ↦ (‖(ω : ℂ) • G.resolvent ((ω : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) < (B : EReal) :=
      lt_of_lt_of_le hLB₀ (EReal.coe_le_coe_iff.mpr (le_max_left B₀ 1))
    obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp (Filter.eventually_lt_of_limsup_lt hLB)
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt (max R₀ (max B 1))
    have hn_not : (n : ℝ) ∉ K := fun hmem ↦ by
      have hball := hR₀ hmem
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hball
      linarith [le_max_left R₀ (max B 1)]
    have hbound := EReal.coe_lt_coe_iff.mp (hKsub hn_not)
    simp only [Complex.ofReal_natCast] at hbound
    obtain ⟨hw, hisres⟩ := slowDampingLadder_isResolventAt (n : ℝ)
    have hReq : G.resolvent ((n : ℂ) * Complex.I) =
        cLp1DiagOp (fun m ↦ ((n : ℂ) * Complex.I - ladderEig m)⁻¹) _ hw := by
      simpa only [Complex.ofReal_natCast] using LinearPMap.resolvent_eq_of_isResolventAt hisres
    let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 n (1 : ℝ)
    let e : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) := TauCeti.Complexification.ofReal e0
    have he_norm : ‖e‖ = 1 := by
      rw [TauCeti.Complexification.norm_ofReal]; simp [e0, lp.norm_single]
    have heval : ‖((n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)) e‖ ≤
        ‖(n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)‖ := by
      simpa [he_norm] using ((n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)).le_opNorm e
    have hcoord : ‖(((n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)) e).re n‖ ≤
        ‖((n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)) e‖ :=
      (lp.norm_apply_le_norm (by norm_num) _ _).trans (TauCeti.Complexification.norm_re_le _)
    have hval_n : ‖(((n : ℂ) • G.resolvent ((n : ℂ) * Complex.I)) e).re n‖ =
        (n : ℝ) * ((n : ℝ) + 1) := by
      rw [_root_.smul_apply, TauCeti.Complexification.smul_re, hReq,
        Complex.natCast_re, Complex.natCast_im, zero_smul, sub_zero,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cLp1DiagOp_apply_re]
      have hsub : (n : ℂ) * Complex.I - ladderEig n = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [ladderEig, Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.I_re,
            mul_zero, Complex.natCast_im, Complex.I_im, mul_one, sub_self, zero_sub, neg_neg,
            Complex.ofReal_re]
        · simp only [ladderEig, Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.I_im,
            mul_one, Complex.natCast_im, Complex.I_re, mul_zero, add_zero, sub_self,
            Complex.ofReal_im]
      have hinv : ((n : ℂ) * Complex.I - ladderEig n)⁻¹ = (((n : ℝ) + 1 : ℝ) : ℂ) := by
        rw [hsub, one_div, ← Complex.ofReal_inv, inv_inv]
      rw [hinv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : e.re n = 1 := by simp [e, e0, lp.single_apply]
      rw [h1, mul_one, Real.norm_of_nonneg (by positivity)]
    have hn_gt_B : B < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left B 1) (le_max_right _ _)) hn
    have hn_gt_1 : (1 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right B 1) (le_max_right _ _)) hn
    nlinarith
  exact ⟨fun ha ↦ hnot_lim ha.limsup_norm_smul_resolvent_imag_lt_top.2,
    fun hba ↦ hnot_lim hba.isAnalyticSemigroup.limsup_norm_smul_resolvent_imag_lt_top.2⟩

private noncomputable def ladderNonDomRe : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2, by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hs1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hs
    refine hs1.congr fun n ↦ ?_
    push_cast
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity)]⟩

private noncomputable def ladderNonDomVec :
    TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1) :=
  TauCeti.Complexification.ofReal ladderNonDomRe

/-- Sharpness witness for domain regularity: the vector $x_0 = ((n+1)^{-2})_{n \in \mathbb{N}}$
belongs to $\ell^1(\mathbb{N}; \mathbb{R}) \subseteq \ell^1(\mathbb{N}; \mathbb{C})$ outside
the generator domain of `slowDampingLadderSemigroup`, so its orbit is not right-differentiable at
$t = 0$. -/
theorem not_differentiableWithinAt_slowDampingLadder_zero :
    ∃ x₀ : TauCeti.Complexification (lp (fun _ : ℕ ↦ ℝ) 1),
      x₀ ∉ (slowDampingLadderSemigroup.complexGenerator
        isComplexLinear_slowDampingLadderSemigroup).domain ∧
      ¬ DifferentiableWithinAt ℝ
        (fun t : ℝ ↦ slowDampingLadderSemigroup.realOperator t x₀)
        (Set.Ici 0) 0 := by
  let S := slowDampingLadderSemigroup; let hS := isComplexLinear_slowDampingLadderSemigroup
  have hnot_dom : ladderNonDomVec ∉ (S.complexGenerator hS).domain := by
    intro hx
    have hxS : ladderNonDomVec ∈ S.generator.domain := by
      rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact hx
    have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp
      (lp.memℓp (S.generator ⟨ladderNonDomVec, hxS⟩).im)
    have hge : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) ≤
        ‖(S.generator ⟨ladderNonDomVec, hxS⟩).im (n + 1)‖ := fun n ↦ by
      rw [(slowDampingLadder_generator_apply ⟨ladderNonDomVec, hxS⟩ (n + 1)).2]
      have hval : (ladderEig (n + 1)).re * ladderNonDomVec.im (n + 1) +
          (ladderEig (n + 1)).im * ladderNonDomVec.re (n + 1) =
          ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        simp [ladderNonDomVec, ladderNonDomRe, ladderEig]; ring
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      calc (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2))
          = (((n : ℝ) + 2) / 2) / (((n : ℝ) + 2) ^ 2) := by field_simp
        _ ≤ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            push_cast; rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmem1 : Summable (fun n : ℕ ↦ ‖(S.generator ⟨ladderNonDomVec, hxS⟩).im n‖) :=
      hmem.congr fun n ↦ by rw [ENNReal.toReal_one, Real.rpow_one]
    have hshift : Summable (fun n : ℕ ↦ ‖(S.generator ⟨ladderNonDomVec, hxS⟩).im (n + 1)‖) :=
      (summable_nat_add_iff 1).mpr hmem1
    have hsum_inv := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge hshift
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp
      ((hsum_inv.mul_left 2).congr fun n ↦ by push_cast; field_simp))
  refine ⟨ladderNonDomVec, hnot_dom, fun hd ↦ hnot_dom ?_⟩
  have hxS := (S.mem_domain_iff_differentiableWithinAt_realOperator_zero ladderNonDomVec).mpr hd
  rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
  exact hxS

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
