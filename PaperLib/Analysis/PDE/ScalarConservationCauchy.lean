module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Scalar Conservation Cauchy Problem and Boundary Kružkov Entropy

Develops the distributional Cauchy-problem theory on $(0, \infty) \times \mathbb{R}$ for
one-dimensional scalar conservation laws $\partial_t u + \partial_x (f(u)) = 0$ with initial
datum $u_0$ encoded via space-time test functions $\varphi \in C_c^\infty(\mathbb{R}^2)$ reaching
the initial line $\{t = 0\}$, proved under standard Lean axioms.

## Main declarations

* `ScalarConservation.IsSpacetimeTest`, `ScalarConservation.IsNonnegSpacetimeTest`,
  `ScalarConservation.IsSpacetimeTest.exists_sub_nonneg`: smooth compactly supported test functions
  on $\mathbb{R}^2$ and their difference decomposition.
* `ScalarConservation.IsSpacetimeTest.integral_Ioi_deriv_t`,
  `ScalarConservation.setIntegral_Ioi_prod_univ_eq_iterated_tx`,
  `ScalarConservation.setIntegral_Ioi_prod_univ_eq_iterated_xt`,
  `ScalarConservation.IsSpacetimeTest.setIntegral_deriv_t`,
  `ScalarConservation.IsSpacetimeTest.setIntegral_deriv_x`: Fubini and boundary integration-by-parts
  identities on $(0, \infty) \times \mathbb{R}$.
* `ScalarConservation.IsWeakCauchySolution`, `ScalarConservation.IsBoundaryEntropySolution`,
  `ScalarConservation.locallyIntegrableOn_flux_of_locallyLipschitz`,
  `ScalarConservation.isWeakCauchySolution_iff_iterated`: weak Cauchy and global Kružkov
  boundary-entropy predicates with almost-everywhere congruence and iterated-integral equivalences.
* `ScalarConservation.IsBoundaryEntropySolution.satisfiesKruzkovEntropy1DOn`,
  `ScalarConservation.IsBoundaryEntropySolution.isWeakCauchySolution`: interior Kružkov entropy and
  weak Cauchy consequences of boundary entropy solutions.
* `ScalarConservation.isWeakCauchySolution_congr_flux_of_ae_mem_Icc`,
  `ScalarConservation.satisfiesKruzkovEntropy1DOn_congr_flux_of_ae_mem_Icc`,
  `ScalarConservation.isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc`: flux localization on
  $[a, b]$.
* `ScalarConservation.isWeakCauchySolution_const`,
  `ScalarConservation.isBoundaryEntropySolution_const`: constant-state solutions.

## References

* Fabio Ancona, Mohamed Bentaibi, Francesco Rossi, *On the continuum limit of the
  Follow-the-Leader model and its stability*, arXiv:2403.11526 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ScalarConservation

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Space-Time Test Functions and Boundary Integration by Parts -/

section SpacetimeTests

/-- Smooth compactly supported space-time test function $\varphi \in C_c^\infty(\mathbb{R}^2)$
allowed to be non-zero along the initial line $\{t = 0\}$. -/
def IsSpacetimeTest (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

lemma isSpacetimeTest_def (φ : ℝ × ℝ → ℝ) :
    IsSpacetimeTest φ = (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ) := by rfl

@[simp, grind =]
lemma isSpacetimeTest_iff {φ : ℝ × ℝ → ℝ} :
    IsSpacetimeTest φ ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ := Iff.rfl

lemma IsSpacetimeTest.contDiff {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    ContDiff ℝ ∞ φ := hφ.1

lemma IsSpacetimeTest.hasCompactSupport {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    HasCompactSupport φ := hφ.2

lemma IsSpacetimeTest.add {φ ψ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ)
    (hψ : IsSpacetimeTest ψ) : IsSpacetimeTest (fun p ↦ φ p + ψ p) :=
  ⟨hφ.contDiff.add hψ.contDiff, hφ.hasCompactSupport.add hψ.hasCompactSupport⟩

lemma IsSpacetimeTest.neg {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IsSpacetimeTest (fun p ↦ -φ p) :=
  ⟨hφ.contDiff.neg, hφ.hasCompactSupport.neg⟩

lemma IsSpacetimeTest.sub {φ ψ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ)
    (hψ : IsSpacetimeTest ψ) : IsSpacetimeTest (fun p ↦ φ p - ψ p) :=
  ⟨hφ.contDiff.sub hψ.contDiff, hφ.hasCompactSupport.sub hψ.hasCompactSupport⟩

lemma IsSpacetimeTest.const_mul {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) (c : ℝ) :
    IsSpacetimeTest (fun p ↦ c * φ p) :=
  ⟨contDiff_const.mul hφ.contDiff, hφ.hasCompactSupport.mul_left⟩

lemma IsSpacetimeTest.of_isSmoothCompactTestOn {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) : IsSpacetimeTest φ :=
  ⟨hφ.contDiff, hφ.hasCompactSupport⟩

lemma IsSpacetimeTest.isSmoothCompactTestOn_univ {φ : ℝ × ℝ → ℝ}
    (hφ : IsSpacetimeTest φ) : IsSmoothCompactTestOn univ φ :=
  ⟨hφ.contDiff, hφ.hasCompactSupport, subset_univ _⟩

/-- Non-negative smooth compactly supported space-time test function
$\varphi \in C_c^\infty(\mathbb{R}^2; [0, \infty))$. -/
def IsNonnegSpacetimeTest (φ : ℝ × ℝ → ℝ) : Prop :=
  IsSpacetimeTest φ ∧ ∀ p : ℝ × ℝ, 0 ≤ φ p

lemma isNonnegSpacetimeTest_def (φ : ℝ × ℝ → ℝ) :
    IsNonnegSpacetimeTest φ = (IsSpacetimeTest φ ∧ ∀ p : ℝ × ℝ, 0 ≤ φ p) := by rfl

@[simp, grind =]
lemma isNonnegSpacetimeTest_iff {φ : ℝ × ℝ → ℝ} :
    IsNonnegSpacetimeTest φ ↔ IsSpacetimeTest φ ∧ ∀ p : ℝ × ℝ, 0 ≤ φ p := Iff.rfl

lemma IsNonnegSpacetimeTest.isSpacetimeTest {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSpacetimeTest φ) : IsSpacetimeTest φ := hφ.1

lemma IsNonnegSpacetimeTest.nonneg {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSpacetimeTest φ) (p : ℝ × ℝ) : 0 ≤ φ p := hφ.2 p

lemma IsNonnegSpacetimeTest.of_isNonnegSmoothCompactTestOn {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) : IsNonnegSpacetimeTest φ :=
  ⟨⟨hφ.isSmoothCompactTestOn.contDiff, hφ.isSmoothCompactTestOn.hasCompactSupport⟩, hφ.nonneg⟩

lemma IsNonnegSpacetimeTest.isNonnegSmoothCompactTestOn {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSpacetimeTest φ) (hsub : tsupport φ ⊆ D) :
    IsNonnegSmoothCompactTestOn D φ :=
  ⟨⟨hφ.isSpacetimeTest.contDiff, hφ.isSpacetimeTest.hasCompactSupport, hsub⟩, hφ.nonneg⟩

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

/-- Every smooth compactly supported space-time test function decomposes as the difference of two
non-negative smooth compactly supported space-time test functions. -/
theorem IsSpacetimeTest.exists_sub_nonneg {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    ∃ φ₁ φ₂ : ℝ × ℝ → ℝ, IsNonnegSpacetimeTest φ₁ ∧ IsNonnegSpacetimeTest φ₂ ∧
      φ = fun p ↦ φ₁ p - φ₂ p := by
  obtain ⟨R₀, hR₀⟩ := hφ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  obtain ⟨M, hM⟩ := hφ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    hφ.contDiff.continuous.continuousOn
  let C : ℝ := max M 0 + 1
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR_pos, by linarith⟩
  let χ : ℝ × ℝ → ℝ := fun p ↦ C * (b p.1 * b p.2)
  have hχ_test : IsNonnegSpacetimeTest χ := by
    refine ⟨⟨contDiff_const.mul ((b.contDiff.comp contDiff_fst).mul
      (b.contDiff.comp contDiff_snd)), ?_⟩,
      fun p ↦ mul_nonneg (by positivity) (mul_nonneg b.nonneg b.nonneg)⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.isCompact.prod b.hasCompactSupport.isCompact) fun p hp ↦
      ⟨subset_tsupport b fun h0 ↦ hp (by simp [χ, h0]),
        subset_tsupport b fun h0 ↦ hp (by simp [χ, h0])⟩
  refine ⟨fun p ↦ φ p + χ p, χ, ⟨hφ.add hχ_test.isSpacetimeTest, fun p ↦ ?_⟩, hχ_test,
    funext fun p ↦ by simp⟩
  dsimp only
  by_cases hp : p ∈ tsupport φ
  · have hpR : p ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
      Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hp)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs] at hpR
    have hb1 : b p.1 = 1 :=
      b.one_of_mem_closedBall (by simpa [Real.dist_eq] using (le_max_left _ _).trans hpR)
    have hb2 : b p.2 = 1 :=
      b.one_of_mem_closedBall (by simpa [Real.dist_eq] using (le_max_right _ _).trans hpR)
    have hbound : |φ p| ≤ M := by simpa [Real.norm_eq_abs] using hM p hp
    have hχp : χ p = C := by simp [χ, hb1, hb2]
    rw [hχp]; linarith [neg_abs_le (φ p), le_max_left M 0]
  · rw [eq_zero_of_notMem_tsupport hp, zero_add]; exact hχ_test.nonneg p

private lemma hasCompactSupport_slice_zero {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    HasCompactSupport (fun x : ℝ ↦ φ (0, x)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hφ.hasCompactSupport.isCompact.image continuous_snd)
    fun x hx ↦ ⟨(0, x), subset_tsupport φ hx, rfl⟩

private lemma continuous_slice_zero {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun x : ℝ ↦ φ (0, x)) :=
  hφ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)

/-- Fundamental theorem of calculus along $(0, \infty)$ for a space-time test function:
$\int_0^\infty \partial_t \varphi(t, x)\,dt = -\varphi(0, x)$. -/
theorem IsSpacetimeTest.integral_Ioi_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), deriv (fun s ↦ φ (s, x)) t = -φ (0, x) := by
  obtain ⟨R₀, hR₀⟩ := hφ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR₀_lt : R₀ < R := by dsimp only [R]; linarith [le_max_left R₀ 0]
  have hvan : ∀ s : ℝ, R₀ < s → φ (s, x) = 0 := fun s hs ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hR₀ hm
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hb
      linarith [(le_abs_self s).trans ((le_max_left _ _).trans hb)]
  have hg_cd : ContDiff ℝ 1 (fun s : ℝ ↦ φ (s, x)) :=
    (contDiff_one_of_infty hφ.contDiff).comp (contDiff_id.prodMk contDiff_const)
  have hderiv_van : ∀ t : ℝ, R < t → deriv (fun s ↦ φ (s, x)) t = 0 := fun t ht ↦ by
    have hev : (fun s : ℝ ↦ φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds (hR₀_lt.trans ht)) fun s hs ↦ hvan s hs
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const t (0 : ℝ))).deriv
  have hind : (Ioi (0 : ℝ)).indicator (deriv (fun s ↦ φ (s, x))) =
      (Ioc (0 : ℝ) R).indicator (deriv (fun s ↦ φ (s, x))) := by
    ext t
    by_cases ht0 : 0 < t
    · by_cases htR : t ≤ R
      · have hmem : t ∈ Ioc (0 : ℝ) R := ⟨ht0, htR⟩
        rw [indicator_of_mem ht0, indicator_of_mem hmem]
      · have hnmem : t ∉ Ioc (0 : ℝ) R := fun h ↦ htR h.2
        rw [indicator_of_mem ht0, indicator_of_notMem hnmem,
          hderiv_van t (not_le.mp htR)]
    · have hnmem : t ∉ Ioc (0 : ℝ) R := fun h ↦ ht0 h.1
      rw [indicator_of_notMem ht0, indicator_of_notMem hnmem]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hg_cd.differentiable one_ne_zero s).hasDerivAt)
      ((hg_cd.continuous_deriv le_rfl).intervalIntegrable 0 R),
    hvan R hR₀_lt, zero_sub]

private lemma restrict_Ioi_prod_univ :
    (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
  calc (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by rw [Measure.volume_eq_prod]
    _ = ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
          ((volume : Measure ℝ).restrict (univ : Set ℝ)) :=
          (Measure.prod_restrict (Ioi (0 : ℝ)) (univ : Set ℝ)).symm
    _ = ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
          rw [Measure.restrict_univ]

/-- Fubini iterated-integral identity on $(0, \infty) \times \mathbb{R}$ integrating first in
space and then in time. -/
theorem setIntegral_Ioi_prod_univ_eq_iterated_tx {H : ℝ × ℝ → ℝ}
    (hH : IntegrableOn H (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), H p = ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, H (t, x) := by
  change Integrable H
    ((volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) at hH
  rw [restrict_Ioi_prod_univ] at hH ⊢
  exact integral_prod H hH

/-- Fubini iterated-integral identity on $(0, \infty) \times \mathbb{R}$ integrating first in
time and then in space. -/
theorem setIntegral_Ioi_prod_univ_eq_iterated_xt {H : ℝ × ℝ → ℝ}
    (hH : IntegrableOn H (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), H p = ∫ x : ℝ, ∫ t in Ioi (0 : ℝ), H (t, x) := by
  change Integrable H
    ((volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) at hH
  rw [restrict_Ioi_prod_univ] at hH ⊢
  exact integral_prod_symm H hH

/-- Space-time integration by parts in time on $(0, \infty) \times \mathbb{R}$:
$\iint_{(0, \infty) \times \mathbb{R}} \partial_t \varphi(t, x)\,dt\,dx =
-\int_{\mathbb{R}} \varphi(0, x)\,dx$. -/
theorem IsSpacetimeTest.setIntegral_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun s ↦ φ (s, p.2)) p.1 =
      -∫ x : ℝ, φ (0, x) := by
  rw [setIntegral_Ioi_prod_univ_eq_iterated_xt
    (integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn]
  simp_rw [hφ.integral_Ioi_deriv_t, integral_neg]

/-- Space-time integration by parts in space on $(0, \infty) \times \mathbb{R}$:
$\iint_{(0, \infty) \times \mathbb{R}} \partial_x \varphi(t, x)\,dt\,dx = 0$. -/
theorem IsSpacetimeTest.setIntegral_deriv_x {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  rw [setIntegral_Ioi_prod_univ_eq_iterated_tx
    (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn]
  have hslice : ∀ t : ℝ, ∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x = 0 := fun t ↦
    integral_deriv_eq_zero_of_hasCompactSupport
      ((contDiff_one_of_infty hφ.contDiff).comp (contDiff_const.prodMk contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact
        (hφ.hasCompactSupport.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)
  simp [hslice]

private lemma setIntegral_const_linear_deriv {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ)
    (a b : ℝ) :
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (a * deriv (fun s ↦ φ (s, p.2)) p.1 + b * deriv (fun y ↦ φ (p.1, y)) p.2) =
      -a * ∫ x : ℝ, φ (0, x) := by
  have hdt : IntegrableOn (fun p : ℝ × ℝ ↦ a * deriv (fun s ↦ φ (s, p.2)) p.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
    (integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul a
  have hdx : IntegrableOn (fun p : ℝ × ℝ ↦ b * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
    (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul b
  rw [integral_add hdt hdx, integral_const_mul, integral_const_mul,
    hφ.setIntegral_deriv_t, hφ.setIntegral_deriv_x]
  ring

end SpacetimeTests

/-! ### Section 2: Weak Cauchy Solutions, Boundary Entropy Solutions, and Fubini Bridges -/

section CauchyDefinitions

/-- Distributional weak solution on $(0, \infty) \times \mathbb{R}$ of the one-dimensional Cauchy
problem $\partial_t u + \partial_x (f(u)) = 0$, $u(0, \cdot) = u_0$, tested against all
$\varphi \in C_c^\infty(\mathbb{R}^2)$. -/
def IsWeakCauchySolution (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
    LocallyIntegrable u₀ volume ∧
    LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
    ∀ φ : ℝ × ℝ → ℝ, IsSpacetimeTest φ →
      (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
        (∫ x : ℝ, u₀ x * φ (0, x)) = 0

lemma isWeakCauchySolution_def (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsWeakCauchySolution f u₀ u =
      (MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        LocallyIntegrable u₀ volume ∧
        LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
        ∀ φ : ℝ × ℝ → ℝ, IsSpacetimeTest φ →
          (∫ p in Ioi (0 : ℝ) ×ˢ univ,
            (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
            (∫ x : ℝ, u₀ x * φ (0, x)) = 0) := by rfl

@[simp, grind =]
lemma isWeakCauchySolution_iff {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakCauchySolution f u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        LocallyIntegrable u₀ volume ∧
        LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
        ∀ φ : ℝ × ℝ → ℝ, IsSpacetimeTest φ →
          (∫ p in Ioi (0 : ℝ) ×ˢ univ,
            (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
              f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
            (∫ x : ℝ, u₀ x * φ (0, x)) = 0 := Iff.rfl

lemma IsWeakCauchySolution.memLp_top {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) :
    MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := hu.1

lemma IsWeakCauchySolution.locallyIntegrable_init {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) : LocallyIntegrable u₀ volume := hu.2.1

lemma IsWeakCauchySolution.locallyIntegrableOn_flux {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) :
    LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := hu.2.2.1

lemma IsWeakCauchySolution.weak_eq {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, u₀ x * φ (0, x)) = 0 := hu.2.2.2 φ hφ

/-- Global Kružkov boundary-entropy solution on $(0, \infty) \times \mathbb{R}$ for
$\partial_t u + \partial_x (f(u)) = 0$ with initial datum $u_0$, incorporating the initial
entropy trace $\int_{\mathbb{R}} |u_0(x) - k| \varphi(0, x)\,dx$ for all $k \in \mathbb{R}$ and
all non-negative $\varphi \in C_c^\infty(\mathbb{R}^2)$. -/
def IsBoundaryEntropySolution (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
    LocallyIntegrable u₀ volume ∧
    LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest φ →
      0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) +
        (∫ x : ℝ, |u₀ x - k| * φ (0, x))

lemma isBoundaryEntropySolution_def (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsBoundaryEntropySolution f u₀ u =
      (MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        LocallyIntegrable u₀ volume ∧
        LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest φ →
          0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ,
            (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
                deriv (fun y ↦ φ (p.1, y)) p.2)) +
            (∫ x : ℝ, |u₀ x - k| * φ (0, x))) := by rfl

@[simp, grind =]
lemma isBoundaryEntropySolution_iff {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsBoundaryEntropySolution f u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        LocallyIntegrable u₀ volume ∧
        LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest φ →
          0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ,
            (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
                deriv (fun y ↦ φ (p.1, y)) p.2)) +
            (∫ x : ℝ, |u₀ x - k| * φ (0, x)) := Iff.rfl

lemma IsBoundaryEntropySolution.memLp_top {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) :
    MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := hu.1

lemma IsBoundaryEntropySolution.locallyIntegrable_init {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) : LocallyIntegrable u₀ volume := hu.2.1

lemma IsBoundaryEntropySolution.locallyIntegrableOn_flux {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) :
    LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume := hu.2.2.1

lemma IsBoundaryEntropySolution.entropy_ineq {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSpacetimeTest φ) :
    0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, |u₀ x - k| * φ (0, x)) := hu.2.2.2 k φ hφ

private lemma locallyIntegrableOn_of_memLp_top_open {g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hg : MemLp g ∞ (volume.restrict D)) :
    LocallyIntegrableOn g D volume := by
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD p hp
  let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
  have hK_sub : K ⊆ D := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
  have hmemK : MemLp g ∞ (volume.restrict K) := by
    rw [← Measure.restrict_restrict_of_subset hK_sub]; exact hg.restrict K
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
    hmemK.integrable le_top⟩

private lemma locallyIntegrableOn_congr_ae {D : Set (ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hg₁ : LocallyIntegrableOn g₁ D volume)
    (hae : g₁ =ᵐ[volume.restrict D] g₂) :
    LocallyIntegrableOn g₂ D volume := by
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD p hp
  let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
  have hK_sub : K ⊆ D := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hint₁ : IntegrableOn g₁ K volume :=
    hg₁.integrableOn_compact_subset hK_sub (isCompact_closedBall p (r / 2))
  have haeK : g₁ =ᵐ[volume.restrict K] g₂ := by
    rw [← Measure.restrict_restrict_of_subset hK_sub]; exact ae_restrict_of_ae hae
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
    hint₁.congr_fun_ae haeK⟩

private lemma ae_norm_le_toReal_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ (eLpNorm g ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  have h1 : ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
    rwa [eLpNorm_exponent_top hg.aestronglyMeasurable]
  simpa [toReal_eNorm] using ENNReal.toReal_mono hg.eLpNorm_lt_top.ne h1

private lemma memLp_top_flux_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {u : ℝ → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))) :
    MemLp (f ∘ Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  let M : ℝ := (eLpNorm (Function.uncurry u) ∞ μ).toReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|M|) (b := |M|)).exists_bound_of_continuousOn
    hf.continuousOn
  refine memLp_top_of_bound (hf.comp_aestronglyMeasurable hu.aestronglyMeasurable) C ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm hu] with p hp
  rw [Real.norm_eq_abs] at hp
  exact hC _ (abs_le.mp (hp.trans (le_abs_self M)))

private lemma memLp_top_flux_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {u : ℝ → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hmem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), u p.1 p.2 ∈ Icc a b) :
    MemLp (f ∘ Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hf_clamp : Continuous (fun s : ℝ ↦ f (clamp s)) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine (memLp_top_flux_of_continuous hf_clamp hu).ae_eq (hmem.mono fun p hp ↦ ?_)
  have hcl : clamp (u p.1 p.2) = u p.1 p.2 := by
    change max a (min b (u p.1 p.2)) = u p.1 p.2
    rw [min_eq_right hp.2, max_eq_right hp.1]
  change f (clamp (u p.1 p.2)) = f (u p.1 p.2)
  rw [hcl]

/-- If $f : \mathbb{R} \to \mathbb{R}$ is locally Lipschitz and $u \in L^\infty((0, \infty) \times
\mathbb{R})$, then $f \circ u$ is locally integrable on $(0, \infty) \times \mathbb{R}$. -/
theorem locallyIntegrableOn_flux_of_locallyLipschitz {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u : ℝ → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ))) :
    LocallyIntegrableOn (f ∘ Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ) volume :=
  locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ)
    (memLp_top_flux_of_continuous hf.continuous hu)

/-- Almost-everywhere congruence of `IsWeakCauchySolution` in both the space-time profile $u$ on
$(0, \infty) \times \mathbb{R}$ and the initial datum $u_0$ on $\mathbb{R}$. -/
theorem IsWeakCauchySolution.congr_ae {f : ℝ → ℝ} {u₀ u₀' : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ}
    (hu : IsWeakCauchySolution f u₀ u) (hu₀ : u₀ =ᵐ[volume] u₀')
    (huu : Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u') :
    IsWeakCauchySolution f u₀' u' := by
  refine ⟨hu.memLp_top.ae_eq huu, hu.locallyIntegrable_init.congr hu₀,
    locallyIntegrableOn_congr_ae (isOpen_Ioi.prod isOpen_univ) hu.locallyIntegrableOn_flux
      (huu.mono fun p hp ↦ congrArg f hp), fun φ hφ ↦ ?_⟩
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (u' p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u' p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
    integral_congr_ae (huu.symm.mono fun p (hp : u' p.1 p.2 = u p.1 p.2) ↦ by dsimp only; rw [hp])
  have h2 : ∫ x : ℝ, u₀' x * φ (0, x) = ∫ x : ℝ, u₀ x * φ (0, x) :=
    integral_congr_ae (hu₀.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2]; exact hu.weak_eq hφ

/-- Equivalence form of almost-everywhere congruence for `IsWeakCauchySolution`. -/
theorem isWeakCauchySolution_congr_ae {f : ℝ → ℝ} {u₀ u₀' : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ}
    (hu₀ : u₀ =ᵐ[volume] u₀')
    (huu : Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u') :
    IsWeakCauchySolution f u₀ u ↔ IsWeakCauchySolution f u₀' u' :=
  ⟨fun h ↦ h.congr_ae hu₀ huu, fun h ↦ h.congr_ae hu₀.symm huu.symm⟩

/-- Almost-everywhere congruence of `IsBoundaryEntropySolution` in both $u$ on
$(0, \infty) \times \mathbb{R}$ and $u_0$ on $\mathbb{R}$. -/
theorem IsBoundaryEntropySolution.congr_ae {f : ℝ → ℝ} {u₀ u₀' : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (hu₀ : u₀ =ᵐ[volume] u₀')
    (huu : Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u') :
    IsBoundaryEntropySolution f u₀' u' := by
  refine ⟨hu.memLp_top.ae_eq huu, hu.locallyIntegrable_init.congr hu₀,
    locallyIntegrableOn_congr_ae (isOpen_Ioi.prod isOpen_univ) hu.locallyIntegrableOn_flux
      (huu.mono fun p hp ↦ congrArg f hp), fun k φ hφ ↦ ?_⟩
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u' p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u' p.1 p.2 - k) * (f (u' p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
      ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2) :=
    integral_congr_ae (huu.symm.mono fun p (hp : u' p.1 p.2 = u p.1 p.2) ↦ by dsimp only; rw [hp])
  have h2 : ∫ x : ℝ, |u₀' x - k| * φ (0, x) = ∫ x : ℝ, |u₀ x - k| * φ (0, x) :=
    integral_congr_ae (hu₀.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2]; exact hu.entropy_ineq k hφ

/-- Equivalence form of almost-everywhere congruence for `IsBoundaryEntropySolution`. -/
theorem isBoundaryEntropySolution_congr_ae {f : ℝ → ℝ} {u₀ u₀' : ℝ → ℝ} {u u' : ℝ → ℝ → ℝ}
    (hu₀ : u₀ =ᵐ[volume] u₀')
    (huu : Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u') :
    IsBoundaryEntropySolution f u₀ u ↔ IsBoundaryEntropySolution f u₀' u' :=
  ⟨fun h ↦ h.congr_ae hu₀ huu, fun h ↦ h.congr_ae hu₀.symm huu.symm⟩

private lemma integrableOn_memLp_top_mul {G ψ : ℝ × ℝ → ℝ}
    (hG : MemLp G ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hψ : Integrable ψ volume) :
    IntegrableOn (fun p ↦ G p * ψ p) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
  hψ.integrableOn.bdd_mul hG.aestronglyMeasurable (ae_norm_le_toReal_eLpNorm hG)

private lemma integrableOn_weakPair {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hflux_mem : MemLp (f ∘ Function.uncurry u) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
  (integrableOn_memLp_top_mul hu_mem
    (integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ)).add
    (integrableOn_memLp_top_mul hflux_mem
      (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ))

/-- Iterated-integral characterization of `IsWeakCauchySolution` for continuous fluxes. -/
theorem isWeakCauchySolution_iff_iterated {f : ℝ → ℝ} (hf : Continuous f)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakCauchySolution f u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) ∧
        LocallyIntegrable u₀ volume ∧
        ∀ φ : ℝ × ℝ → ℝ, IsSpacetimeTest φ →
          (∫ x : ℝ, ∫ t in Ioi (0 : ℝ),
            (u t x * deriv (fun s ↦ φ (s, x)) t +
              f (u t x) * deriv (fun y ↦ φ (t, y)) x)) +
            (∫ x : ℝ, u₀ x * φ (0, x)) = 0 := by
  constructor
  · intro hu
    refine ⟨hu.memLp_top, hu.locallyIntegrable_init, fun φ hφ ↦ ?_⟩
    rw [← setIntegral_Ioi_prod_univ_eq_iterated_xt
      (integrableOn_weakPair hu.memLp_top (memLp_top_flux_of_continuous hf hu.memLp_top) hφ)]
    exact hu.weak_eq hφ
  · rintro ⟨hu_mem, hu₀_loc, hweak⟩
    have hflux_mem := memLp_top_flux_of_continuous hf hu_mem
    refine ⟨hu_mem, hu₀_loc,
      locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ) hflux_mem,
      fun φ hφ ↦ ?_⟩
    rw [setIntegral_Ioi_prod_univ_eq_iterated_xt (integrableOn_weakPair hu_mem hflux_mem hφ)]
    exact hweak φ hφ

end CauchyDefinitions

/-! ### Section 3: Interior Entropy Bridge, Weak Formulation, and Flux Localization -/

section EntropyAndLocalization

/-- Every boundary Kružkov entropy solution satisfies the interior one-dimensional Kružkov
entropy inequalities on $(0, \infty) \times \mathbb{R}$. -/
theorem IsBoundaryEntropySolution.satisfiesKruzkovEntropy1DOn {f : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsBoundaryEntropySolution f u₀ u) :
    TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) := by
  refine ⟨locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ) hu.memLp_top,
    hu.locallyIntegrableOn_flux, fun k φ hφ ↦ ?_⟩
  have hzero : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      lt_irrefl (0 : ℝ) (hφ.isSmoothCompactTestOn.tsupport_subset hm).1
  have hineq := hu.entropy_ineq k (.of_isNonnegSmoothCompactTestOn hφ)
  simp_rw [hzero, mul_zero, integral_zero, add_zero] at hineq
  refine hineq.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  dsimp only [Function.uncurry]
  rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]

private lemma sign_mul_sub_of_le (f : ℝ → ℝ) {v k : ℝ} (hvk : v ≤ k) :
    Real.sign (v - k) * (f v - f k) = f k - f v := by
  rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux, TauCeti.PDE.kruzkovFlux_apply]
  split_ifs with hkv
  · simp [le_antisymm hvk hkv]
  · rfl

private lemma sign_mul_sub_of_ge (f : ℝ → ℝ) {v k : ℝ} (hkv : k ≤ v) :
    Real.sign (v - k) * (f v - f k) = f v - f k := by
  rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux, TauCeti.PDE.kruzkovFlux_apply]
  split_ifs; rfl

private lemma integrable_init_mul_slice {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Integrable (fun x : ℝ ↦ u₀ x * φ (0, x)) volume :=
  (hu₀.integrable_smul_left_of_hasCompactSupport (continuous_slice_zero hφ)
    (hasCompactSupport_slice_zero hφ)).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm (φ (0, x)) (u₀ x))

private lemma entropyFunctional_eq_neg_weak_of_ae_le {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hflux_mem : MemLp (f ∘ Function.uncurry u) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hu₀_loc : LocallyIntegrable u₀ volume) {k : ℝ}
    (hu_le : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), u p.1 p.2 ≤ k)
    (hu₀_le : ∀ᵐ x ∂volume, u₀ x ≤ k) {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, |u₀ x - k| * φ (0, x)) =
    -((∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, u₀ x * φ (0, x))) := by
  have hi_c : IntegrableOn
      (fun p : ℝ × ℝ ↦ k * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f k * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
    ((integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul
      k).add
      ((integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul
        (f k))
  have hi_w := integrableOn_weakPair hu_mem hflux_mem hφ
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun y ↦ φ (p.1, y)) p.2)) -
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) := by
    rw [← integral_sub hi_c hi_w]
    exact integral_congr_ae (hu_le.mono fun p hp ↦ by
      dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hp), sign_mul_sub_of_le f hp]; ring)
  have hi_φ0 := (continuous_slice_zero hφ).integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ)) (hasCompactSupport_slice_zero hφ)
  have h2 : ∫ x : ℝ, |u₀ x - k| * φ (0, x) =
      k * (∫ x : ℝ, φ (0, x)) - ∫ x : ℝ, u₀ x * φ (0, x) := by
    rw [← integral_const_mul, ← integral_sub (hi_φ0.const_mul k)
      (integrable_init_mul_slice hu₀_loc hφ)]
    exact integral_congr_ae (hu₀_le.mono fun x hx ↦ by
      dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hx)]; ring)
  rw [h1, setIntegral_const_linear_deriv hφ k (f k), h2]; ring

private lemma entropyFunctional_eq_weak_of_ae_ge {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hflux_mem : MemLp (f ∘ Function.uncurry u) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hu₀_loc : LocallyIntegrable u₀ volume) {k : ℝ}
    (hu_ge : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), k ≤ u p.1 p.2)
    (hu₀_ge : ∀ᵐ x ∂volume, k ≤ u₀ x) {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, |u₀ x - k| * φ (0, x)) =
    (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, u₀ x * φ (0, x)) := by
  have hi_c : IntegrableOn
      (fun p : ℝ × ℝ ↦ k * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f k * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
    ((integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul
      k).add
      ((integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn.const_mul
        (f k))
  have hi_w := integrableOn_weakPair hu_mem hflux_mem hφ
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) -
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (k * deriv (fun s ↦ φ (s, p.2)) p.1 + f k * deriv (fun y ↦ φ (p.1, y)) p.2)) := by
    rw [← integral_sub hi_w hi_c]
    exact integral_congr_ae (hu_ge.mono fun p hp ↦ by
      dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hp), sign_mul_sub_of_ge f hp]; ring)
  have hi_φ0 := (continuous_slice_zero hφ).integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ)) (hasCompactSupport_slice_zero hφ)
  have h2 : ∫ x : ℝ, |u₀ x - k| * φ (0, x) =
      (∫ x : ℝ, u₀ x * φ (0, x)) - k * ∫ x : ℝ, φ (0, x) := by
    rw [← integral_const_mul, ← integral_sub (integrable_init_mul_slice hu₀_loc hφ)
      (hi_φ0.const_mul k)]
    exact integral_congr_ae (hu₀_ge.mono fun x hx ↦ by
      dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hx)]; ring)
  rw [h1, setIntegral_const_linear_deriv hφ k (f k), h2]; ring

private lemma isWeakCauchySolution_of_memLp_flux {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) (hu₀ : MemLp u₀ ∞ volume)
    (hflux_mem : MemLp (f ∘ Function.uncurry u) ∞
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))) :
    IsWeakCauchySolution f u₀ u := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  let M : ℝ := max |(eLpNorm (Function.uncurry u) ∞ μ).toReal|
    |(eLpNorm u₀ ∞ volume).toReal|
  have hu_abs : ∀ᵐ p ∂μ, |u p.1 p.2| ≤ M :=
    (ae_norm_le_toReal_eLpNorm hu.memLp_top).mono fun p hp ↦ by
      rw [Real.norm_eq_abs] at hp; exact (hp.trans (le_abs_self _)).trans (le_max_left _ _)
  have hu₀_abs : ∀ᵐ x ∂volume, |u₀ x| ≤ M :=
    (ae_norm_le_toReal_eLpNorm hu₀).mono fun x hx ↦ by
      rw [Real.norm_eq_abs] at hx; exact (hx.trans (le_abs_self _)).trans (le_max_right _ _)
  have hnonneg_zero : ∀ ψ : ℝ × ℝ → ℝ, IsNonnegSpacetimeTest ψ →
      (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (u p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2)) +
        (∫ x : ℝ, u₀ x * ψ (0, x)) = 0 := fun ψ hψ ↦ by
    have hle := hu.entropy_ineq M hψ
    rw [entropyFunctional_eq_neg_weak_of_ae_le hu.memLp_top hflux_mem hu.locallyIntegrable_init
      (hu_abs.mono fun _ h ↦ (abs_le.mp h).2) (hu₀_abs.mono fun _ h ↦ (abs_le.mp h).2)
      hψ.isSpacetimeTest] at hle
    have hge := hu.entropy_ineq (-M) hψ
    rw [entropyFunctional_eq_weak_of_ae_ge hu.memLp_top hflux_mem hu.locallyIntegrable_init
      (hu_abs.mono fun _ h ↦ (abs_le.mp h).1) (hu₀_abs.mono fun _ h ↦ (abs_le.mp h).1)
      hψ.isSpacetimeTest] at hge
    linarith
  refine ⟨hu.memLp_top, hu.locallyIntegrable_init, hu.locallyIntegrableOn_flux, fun φ hφ ↦ ?_⟩
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩ := hφ.exists_sub_nonneg
  have hdt_sub : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ₁ (s, p.2) - φ₂ (s, p.2)) p.1 =
      deriv (fun s ↦ φ₁ (s, p.2)) p.1 - deriv (fun s ↦ φ₂ (s, p.2)) p.1 := fun p ↦
    deriv_sub
      (((contDiff_one_of_infty hφ₁.isSpacetimeTest.contDiff).comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
      (((contDiff_one_of_infty hφ₂.isSpacetimeTest.contDiff).comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
  have hdx_sub : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ₁ (p.1, y) - φ₂ (p.1, y)) p.2 =
      deriv (fun y ↦ φ₁ (p.1, y)) p.2 - deriv (fun y ↦ φ₂ (p.1, y)) p.2 := fun p ↦
    deriv_sub
      (((contDiff_one_of_infty hφ₁.isSpacetimeTest.contDiff).comp
        (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)
      (((contDiff_one_of_infty hφ₂.isSpacetimeTest.contDiff).comp
        (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)
  have heq_int : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (u p.1 p.2 * deriv (fun s ↦ φ₁ (s, p.2) - φ₂ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ₁ (p.1, y) - φ₂ (p.1, y)) p.2) =
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (u p.1 p.2 * deriv (fun s ↦ φ₁ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ₁ (p.1, y)) p.2)) -
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (u p.1 p.2 * deriv (fun s ↦ φ₂ (s, p.2)) p.1 +
          f (u p.1 p.2) * deriv (fun y ↦ φ₂ (p.1, y)) p.2)) := by
    rw [← integral_sub (integrableOn_weakPair hu.memLp_top hflux_mem hφ₁.isSpacetimeTest)
      (integrableOn_weakPair hu.memLp_top hflux_mem hφ₂.isSpacetimeTest)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [hdt_sub p, hdx_sub p]; ring)
  have heq_bdry : ∫ x : ℝ, u₀ x * (φ₁ (0, x) - φ₂ (0, x)) =
      (∫ x : ℝ, u₀ x * φ₁ (0, x)) - (∫ x : ℝ, u₀ x * φ₂ (0, x)) := by
    rw [← integral_sub (integrable_init_mul_slice hu.locallyIntegrable_init hφ₁.isSpacetimeTest)
      (integrable_init_mul_slice hu.locallyIntegrable_init hφ₂.isSpacetimeTest)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [heq_int, heq_bdry]
  linarith [hnonneg_zero φ₁ hφ₁, hnonneg_zero φ₂ hφ₂]

/-- Every boundary Kružkov entropy solution with continuous flux $f$ and initial datum
$u_0 \in L^\infty(\mathbb{R})$ is a distributional weak Cauchy solution. -/
theorem IsBoundaryEntropySolution.isWeakCauchySolution {f : ℝ → ℝ} (hf : Continuous f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) :
    IsWeakCauchySolution f u₀ u :=
  isWeakCauchySolution_of_memLp_flux hu hu₀ (memLp_top_flux_of_continuous hf hu.memLp_top)

/-- Flux localization for `IsWeakCauchySolution`: if $u$ takes values almost everywhere in
$[a, b]$ and $f_1 = f_2$ on $[a, b]$, then `IsWeakCauchySolution` coincides for $f_1$ and
$f_2$. -/
theorem isWeakCauchySolution_congr_flux_of_ae_mem_Icc {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (heq : EqOn f₁ f₂ (Icc a b)) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), u p.1 p.2 ∈ Icc a b) :
    IsWeakCauchySolution f₁ u₀ u ↔ IsWeakCauchySolution f₂ u₀ u := by
  have hwlog : ∀ {g₁ g₂ : ℝ → ℝ}, EqOn g₁ g₂ (Icc a b) →
      IsWeakCauchySolution g₁ u₀ u → IsWeakCauchySolution g₂ u₀ u := fun {g₁ g₂} hg hsol ↦ by
    refine ⟨hsol.memLp_top, hsol.locallyIntegrable_init,
      locallyIntegrableOn_congr_ae (isOpen_Ioi.prod isOpen_univ) hsol.locallyIntegrableOn_flux
        (hu_mem.mono fun p hp ↦ hg hp), fun φ hφ ↦ ?_⟩
    have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g₂ (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (u p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g₁ (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
      integral_congr_ae (hu_mem.mono fun p hp ↦ by dsimp only; rw [hg hp])
    rw [hcongr]; exact hsol.weak_eq hφ
  exact ⟨hwlog heq, hwlog heq.symm⟩

private lemma integrableOn_smoothCompactTest_mul {D : Set (ℝ × ℝ)} {G ψ : ℝ × ℝ → ℝ}
    (hG : LocallyIntegrableOn G D volume) {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ p ∉ tsupport φ, ψ p = 0) :
    IntegrableOn (fun p ↦ G p * ψ p) D volume := by
  have hK : IsCompact (tsupport φ) := hφ.hasCompactSupport.isCompact
  have hintK : IntegrableOn (fun p ↦ G p * ψ p) (tsupport φ) volume :=
    (hG.integrableOn_compact_subset hφ.tsupport_subset hK).mul_continuousOn hψ_cont.continuousOn hK
  exact ((integrableOn_iff_integrable_of_support_subset fun p hp ↦
    Classical.byContradiction fun hnp ↦ hp (by simp [hψ_supp p hnp])).mp hintK).integrableOn

private lemma setIntegral_const_linear_deriv_on {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) (a b : ℝ) :
    ∫ p in D, (a * deriv (fun s ↦ φ (s, p.2)) p.1 + b * deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := by
  have hdt := ((integrable_deriv_t_smoothCompactTest hφ).integrableOn (s := D)).const_mul a
  have hdx := ((integrable_deriv_x_smoothCompactTest hφ).integrableOn (s := D)).const_mul b
  rw [integral_add hdt hdx, integral_const_mul, integral_const_mul,
    integral_deriv_t_smoothCompactTest_eq_zero hφ,
    integral_deriv_x_smoothCompactTest_eq_zero hφ]
  ring

private lemma deriv_snd_eq_fderiv_local {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using
      ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

/-- Flux localization for interior 1D Kružkov entropy solutions on an open domain $D$: if $v$
takes values almost everywhere in $[a, b]$ on $D$ and $f_1 = f_2$ on $[a, b]$, then
`TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D` coincides for $f_1$ and $f_2$. -/
theorem satisfiesKruzkovEntropy1DOn_congr_flux_of_ae_mem_Icc {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {a b : ℝ} {f₁ f₂ : ℝ → ℝ} (heq : EqOn f₁ f₂ (Icc a b)) {v : ℝ × ℝ → ℝ}
    (hv_mem : ∀ᵐ p ∂volume.restrict D, v p ∈ Icc a b) :
    TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D f₁ v ↔
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D f₂ v := by
  have hwlog : ∀ {g₁ g₂ : ℝ → ℝ}, EqOn g₁ g₂ (Icc a b) →
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D g₁ v →
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D g₂ v := fun {g₁ g₂} hg hent ↦ by
    have hloc₂ : LocallyIntegrableOn (g₂ ∘ v) D volume :=
      locallyIntegrableOn_congr_ae hD hent.locallyIntegrableOn_flux
        (hv_mem.mono fun p hp ↦ hg hp)
    refine ⟨hent.locallyIntegrableOn, hloc₂, fun k φ hφ ↦ ?_⟩
    have h1 : ContDiff ℝ 1 φ := contDiff_one_of_infty hφ.isSmoothCompactTestOn.contDiff
    have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
      have hfn : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
          fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv h1)
      rw [hfn]; fun_prop
    have hdx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
      have hfn : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
          fun p ↦ fderiv ℝ φ p (0, 1) := funext (deriv_snd_eq_fderiv_local h1)
      rw [hfn]; fun_prop
    have hdt_supp : ∀ p ∉ tsupport φ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p hp ↦ by
      rw [deriv_fst_eq_fderiv h1 p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
    have hdx_supp : ∀ p ∉ tsupport φ, deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := fun p hp ↦ by
      rw [deriv_snd_eq_fderiv_local h1 p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
    have hi_w₁ : IntegrableOn
        (fun p : ℝ × ℝ ↦ v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g₁ (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) D volume :=
      (integrableOn_smoothCompactTest_mul hent.locallyIntegrableOn
        hφ.isSmoothCompactTestOn hdt_cont hdt_supp).add
        (integrableOn_smoothCompactTest_mul hent.locallyIntegrableOn_flux
          hφ.isSmoothCompactTestOn hdx_cont hdx_supp)
    have hi_w₂ : IntegrableOn
        (fun p : ℝ × ℝ ↦ v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g₂ (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) D volume :=
      (integrableOn_smoothCompactTest_mul hent.locallyIntegrableOn
        hφ.isSmoothCompactTestOn hdt_cont hdt_supp).add
        (integrableOn_smoothCompactTest_mul hloc₂
          hφ.isSmoothCompactTestOn hdx_cont hdx_supp)
    have hi_c : ∀ (c d : ℝ), IntegrableOn
        (fun p : ℝ × ℝ ↦ c * deriv (fun s ↦ φ (s, p.2)) p.1 +
          d * deriv (fun y ↦ φ (p.1, y)) p.2) D volume := fun c d ↦
      ((integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn).integrableOn.const_mul
        c).add
        ((integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn).integrableOn.const_mul d)
    have heval_le : ∀ {g : ℝ → ℝ} (hi_wg : IntegrableOn
          (fun p : ℝ × ℝ ↦ v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) D volume) {m : ℝ}
        (hvm : ∀ᵐ p ∂volume.restrict D, v p ≤ m),
        ∫ p in D, (|v p - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux g m (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
        -∫ p in D, (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) := fun {g} hi_wg {m} hvm ↦ by
      have hc : ∫ p in D, (|v p - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            TauCeti.PDE.kruzkovFlux g m (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
          (∫ p in D, (m * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g m * deriv (fun y ↦ φ (p.1, y)) p.2)) -
          (∫ p in D, (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2)) := by
        rw [← integral_sub (hi_c m (g m)) hi_wg]
        exact integral_congr_ae (hvm.mono fun p hp ↦ by
          dsimp only
          rw [abs_of_nonpos (sub_nonpos.mpr hp), ← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux,
            sign_mul_sub_of_le g hp]
          ring)
      rw [hc, setIntegral_const_linear_deriv_on hφ.isSmoothCompactTestOn m (g m), zero_sub]
    have heval_ge : ∀ {g : ℝ → ℝ} (hi_wg : IntegrableOn
          (fun p : ℝ × ℝ ↦ v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) D volume) {m : ℝ}
        (hmv : ∀ᵐ p ∂volume.restrict D, m ≤ v p),
        ∫ p in D, (|v p - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux g m (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in D, (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) := fun {g} hi_wg {m} hmv ↦ by
      have hc : ∫ p in D, (|v p - m| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            TauCeti.PDE.kruzkovFlux g m (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
          (∫ p in D, (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g (v p) * deriv (fun y ↦ φ (p.1, y)) p.2)) -
          (∫ p in D, (m * deriv (fun s ↦ φ (s, p.2)) p.1 +
            g m * deriv (fun y ↦ φ (p.1, y)) p.2)) := by
        rw [← integral_sub hi_wg (hi_c m (g m))]
        exact integral_congr_ae (hmv.mono fun p hp ↦ by
          dsimp only
          rw [abs_of_nonneg (sub_nonneg.mpr hp), ← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux,
            sign_mul_sub_of_ge g hp]
          ring)
      rw [hc, setIntegral_const_linear_deriv_on hφ.isSmoothCompactTestOn m (g m), sub_zero]
    have hweak₁ : ∫ p in D,
        (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g₁ (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := by
      have h_up := hent.entropy_ineq b hφ
      rw [heval_le hi_w₁ (hv_mem.mono fun _ h ↦ h.2)] at h_up
      have h_lo := hent.entropy_ineq a hφ
      rw [heval_ge hi_w₁ (hv_mem.mono fun _ h ↦ h.1)] at h_lo
      linarith
    have hweak₂ : ∫ p in D,
        (v p * deriv (fun s ↦ φ (s, p.2)) p.1 +
          g₂ (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := by
      rw [← hweak₁]
      exact integral_congr_ae (hv_mem.mono fun p hp ↦ by dsimp only; rw [hg hp])
    by_cases hka : k < a
    · rw [heval_ge hi_w₂ (hv_mem.mono fun _ h ↦ hka.le.trans h.1), hweak₂]
    · by_cases hbk : b < k
      · rw [heval_le hi_w₂ (hv_mem.mono fun _ h ↦ h.2.trans hbk.le), hweak₂, neg_zero]
      · have hk_mem : k ∈ Icc a b := ⟨not_lt.mp hka, not_lt.mp hbk⟩
        have hc : ∫ p in D,
              (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
                TauCeti.PDE.kruzkovFlux g₂ k (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
            ∫ p in D,
              (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
                TauCeti.PDE.kruzkovFlux g₁ k (v p) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
          integral_congr_ae (hv_mem.mono fun p hp ↦ by
            dsimp only
            rw [← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux,
              ← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux, hg hp, hg hk_mem])
        rw [hc]; exact hent.entropy_ineq k hφ
  exact ⟨hwlog heq, hwlog heq.symm⟩

/-- Flux localization for `IsBoundaryEntropySolution`: if $u$ on $(0, \infty) \times \mathbb{R}$
and $u_0$ on $\mathbb{R}$ take values almost everywhere in $[a, b]$ ($a \le b$), $f_1$ is
continuous on $[a, b]$, and $f_1 = f_2$ on $[a, b]$, then `IsBoundaryEntropySolution` coincides
for $f_1$ and $f_2$. -/
theorem isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc a b)) (heq : EqOn f₁ f₂ (Icc a b))
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), u p.1 p.2 ∈ Icc a b)
    (hu₀_mem : ∀ᵐ x ∂volume, u₀ x ∈ Icc a b) :
    IsBoundaryEntropySolution f₁ u₀ u ↔ IsBoundaryEntropySolution f₂ u₀ u := by
  have hwlog : ∀ {g₁ g₂ : ℝ → ℝ}, ContinuousOn g₁ (Icc a b) → EqOn g₁ g₂ (Icc a b) →
      IsBoundaryEntropySolution g₁ u₀ u → IsBoundaryEntropySolution g₂ u₀ u :=
    fun {g₁ g₂} hg₁_cont hg hent ↦ by
      have hg₂_cont : ContinuousOn g₂ (Icc a b) := hg₁_cont.congr hg.symm
      have hu₀_top : MemLp u₀ ∞ volume :=
        memLp_top_of_bound hent.locallyIntegrable_init.aestronglyMeasurable (max |a| |b|)
          (hu₀_mem.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
              by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩)
      have hflux₁ := memLp_top_flux_of_continuousOn_Icc hab hg₁_cont hent.memLp_top hu_mem
      have hflux₂ := memLp_top_flux_of_continuousOn_Icc hab hg₂_cont hent.memLp_top hu_mem
      have hwk₂ := (isWeakCauchySolution_congr_flux_of_ae_mem_Icc hg hu_mem).mp
        (isWeakCauchySolution_of_memLp_flux hent hu₀_top hflux₁)
      refine ⟨hent.memLp_top, hent.locallyIntegrable_init,
        locallyIntegrableOn_of_memLp_top_open (isOpen_Ioi.prod isOpen_univ) hflux₂,
        fun k φ hφ ↦ ?_⟩
      by_cases hka : k < a
      · rw [entropyFunctional_eq_weak_of_ae_ge hent.memLp_top hflux₂ hent.locallyIntegrable_init
          (hu_mem.mono fun _ hp ↦ hka.le.trans hp.1)
          (hu₀_mem.mono fun _ hx ↦ hka.le.trans hx.1) hφ.isSpacetimeTest,
          hwk₂.weak_eq hφ.isSpacetimeTest]
      · by_cases hbk : b < k
        · rw [entropyFunctional_eq_neg_weak_of_ae_le hent.memLp_top hflux₂
            hent.locallyIntegrable_init (hu_mem.mono fun _ hp ↦ hp.2.trans hbk.le)
            (hu₀_mem.mono fun _ hx ↦ hx.2.trans hbk.le) hφ.isSpacetimeTest,
            hwk₂.weak_eq hφ.isSpacetimeTest, neg_zero]
        · have hk_mem : k ∈ Icc a b := ⟨not_lt.mp hka, not_lt.mp hbk⟩
          have hc : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
                (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
                  Real.sign (u p.1 p.2 - k) * (g₂ (u p.1 p.2) - g₂ k) *
                    deriv (fun y ↦ φ (p.1, y)) p.2) =
              ∫ p in Ioi (0 : ℝ) ×ˢ univ,
                (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
                  Real.sign (u p.1 p.2 - k) * (g₁ (u p.1 p.2) - g₁ k) *
                    deriv (fun y ↦ φ (p.1, y)) p.2) :=
            integral_congr_ae (hu_mem.mono fun p hp ↦ by dsimp only; rw [hg hp, hg hk_mem])
          rw [hc]; exact hent.entropy_ineq k hφ
  exact ⟨hwlog hf₁ heq, hwlog (hf₁.congr heq.symm) heq.symm⟩

/-- Every constant state $u(t, x) \equiv c$ with $u_0(x) \equiv c$ is a distributional weak Cauchy
solution for any scalar flux $f : \mathbb{R} \to \mathbb{R}$. -/
theorem isWeakCauchySolution_const (f : ℝ → ℝ) (c : ℝ) :
    IsWeakCauchySolution f (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨memLp_top_of_bound aestronglyMeasurable_const |c|
      (Filter.Eventually.of_forall fun _ ↦ le_rfl),
    locallyIntegrable_const c, locallyIntegrableOn_const (f c), fun φ hφ ↦ ?_⟩
  rw [setIntegral_const_linear_deriv hφ c (f c), integral_const_mul]
  ring

/-- Every constant state $u(t, x) \equiv c$ with $u_0(x) \equiv c$ is a boundary Kružkov entropy
solution for any scalar flux $f : \mathbb{R} \to \mathbb{R}$. -/
theorem isBoundaryEntropySolution_const (f : ℝ → ℝ) (c : ℝ) :
    IsBoundaryEntropySolution f (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨memLp_top_of_bound aestronglyMeasurable_const |c|
      (Filter.Eventually.of_forall fun _ ↦ le_rfl),
    locallyIntegrable_const c, locallyIntegrableOn_const (f c), fun k φ hφ ↦ ?_⟩
  rw [setIntegral_const_linear_deriv hφ.isSpacetimeTest |c - k|
    (Real.sign (c - k) * (f c - f k)), integral_const_mul]
  linarith

end EntropyAndLocalization

end ScalarConservation
