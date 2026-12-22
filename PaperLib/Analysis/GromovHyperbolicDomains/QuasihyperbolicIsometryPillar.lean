module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import PaperLib.Analysis.GromovHyperbolicDomains.ConformalRegularity
import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicBlowup
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Analysis.Calculus.Conformal.Liouville

/-!
# Martin–Osgood Conformality of Quasihyperbolic Isometries and Classification

This module formalizes the Martin–Osgood conformality theorem for surjective quasihyperbolic
isometries between proper connected open domains in finite-dimensional real inner product spaces
of dimension at least $2$, together with its complex and higher-dimensional classification
corollaries and witnesses (under standard Lean axioms):

- **Martin–Osgood conformality theorem
  (`Metric.martinOsgood_conformal_of_quasihyperbolicIsometry`)**:
  every surjective quasihyperbolic isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$
  between proper connected open subsets of a finite-dimensional real inner product space $E$ with
  $\dim_{\mathbb{R}} E \ge 2$ is $C^3$-smooth and conformal on $\Omega$, with differential norm
  $\|Df(x)v\| = (\delta_{\Omega'}(f(x)) / \delta_\Omega(x)) \|v\|$.
- **Complex planar dichotomy (`Metric.martinOsgood_complex_holomorphic_or_antiholomorphic`,
  `Metric.martinOsgood_complex_analytic_and_boundaryDist`)**: on proper connected open domains
  $\Omega, \Omega' \subsetneq \mathbb{C}$, $f$ is either holomorphic or antiholomorphic on
  $\Omega$ with nowhere-vanishing complex derivative and exact boundary-distance scaling
  $\delta_{\Omega'}(f(z)) = |f'(z)| \delta_\Omega(z)$ (or $|\overline{f}'(z)| \delta_\Omega(z)$).
- **Higher-dimensional Möbius rigidity (`Metric.martinOsgood_mobius_of_three_le_finrank`)**: for
  $\dim_{\mathbb{R}} E \ge 3$, combining the Martin–Osgood theorem with Liouville's theorem
  (`TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt`) shows that $f$ agrees
  on $\Omega$ with either a similarity $x \mapsto r A x + a$ or a similarity composed with a unit
  inversion centered outside $\Omega$.
- **Subtype isometry interface (`Metric.martinOsgood_of_isometryEquiv`,
  `Metric.martinOsgood_complex_of_isometryEquiv`, `Metric.martinOsgood_mobius_of_isometryEquiv`)**:
  ergonomic corollaries for `IsometryEquiv` maps `Φ : Ω ≃ᵢ Ω'` with
  `quasihyperbolicMetricSpace`.
- **Witnesses (under standard Lean axioms) (`Metric.quasihyperbolicDist_similarity_bijOn`,
  `Metric.quasihyperbolicDist_inv_compl_zero`, `Metric.quasihyperbolicDist_univ_eq_zero`,
  `Metric.exists_nonconformal_bijOn_univ_quasihyperbolicIsometry`)**: affine similarities, complex
  inversion on $\mathbb{C} \setminus \{0\}$, and sharpness of properness on $\mathbb{C}$.

## Main declarations

- `Metric.quasihyperbolicDist_similarity_bijOn`: similarity bijections and quasihyperbolic
  isometry witnesses.
- `Metric.quasihyperbolicDist_inv_compl_zero`: complex inversion $z \mapsto z^{-1}$ as a
  surjective quasihyperbolic isometry of $\mathbb{C} \setminus \{0\}$.
- `Metric.quasihyperbolicDist_univ_eq_zero`,
  `Metric.exists_nonconformal_bijOn_univ_quasihyperbolicIsometry`: vanishing of
  `quasihyperbolicDist Set.univ` and a non-conformal affine bijection preserving it.
- `Metric.martinOsgood_conformal_of_quasihyperbolicIsometry`: Martin–Osgood (1986, Theorem 2.6)
  conformality and $C^3$-smoothness theorem.
- `Metric.martinOsgood_complex_holomorphic_or_antiholomorphic`,
  `Metric.martinOsgood_complex_analytic_and_boundaryDist`: planar holomorphic/antiholomorphic
  classification corollaries.
- `Metric.martinOsgood_mobius_of_three_le_finrank`: higher-dimensional ($\dim E \ge 3$) Möbius
  classification corollary.
- `Metric.martinOsgood_of_isometryEquiv`, `Metric.martinOsgood_complex_of_isometryEquiv`,
  `Metric.martinOsgood_mobius_of_isometryEquiv`: `IsometryEquiv` subtype corollaries.

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

namespace Metric

public section

open Complex Filter Set TauCeti Topology

/-! ### Witnesses (under standard Lean axioms) and properness sharpness -/

section QuasihyperbolicIsometryWitnesses

/-- **Similarity witnesses**: for any subset $\Omega \subseteq E$ of a real normed space $E$,
every affine similarity $S(z) = b + c\,Q z$ ($c > 0$, $Q : E \simeqₗᵢ[\mathbb{R}] E$) maps
$\Omega$ bijectively onto $S(\Omega)$ and preserves quasihyperbolic distance. -/
theorem quasihyperbolicDist_similarity_bijOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E) (Ω : Set E) :
    Set.BijOn (fun z ↦ b + c • Q z) Ω ((fun z ↦ b + c • Q z) '' Ω) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        quasihyperbolicDist ((fun z ↦ b + c • Q z) '' Ω) (b + c • Q x) (b + c • Q y) =
          quasihyperbolicDist Ω x y := by
  refine ⟨InjOn.bijOn_image fun x _ y _ hxy ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have h1 : c • Q x = c • Q y := add_left_cancel hxy
    have h2 : Q x = Q y := smul_right_injective E hc.ne' h1
    exact Q.injective h2
  · exact quasihyperbolicDist_similarity b hc Q Ω x y

/-- **Complex inversion witness**: on the punctured plane $\Omega = \mathbb{C} \setminus \{0\}$,
the involution $z \mapsto z^{-1}$ is a bijection of $\Omega$ onto itself preserving
`Metric.quasihyperbolicDist`. -/
theorem quasihyperbolicDist_inv_compl_zero :
    Set.BijOn (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) ∧
      ∀ x ∈ ({0}ᶜ : Set ℂ), ∀ y ∈ ({0}ᶜ : Set ℂ),
        quasihyperbolicDist ({0}ᶜ : Set ℂ) x⁻¹ y⁻¹ =
          quasihyperbolicDist ({0}ᶜ : Set ℂ) x y := by
  have hmaps : MapsTo (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
    fun z hz ↦ by
      simpa [mem_compl_iff, mem_singleton_iff] using hz
  have hinv : LeftInvOn (fun z : ℂ ↦ z⁻¹) (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) :=
    fun z _ ↦ inv_inv z
  have hbij : Set.BijOn (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
    ⟨hmaps, fun x _ y _ hxy ↦ by simpa using congrArg Inv.inv hxy,
      fun y hy ↦ ⟨y⁻¹, hmaps hy, inv_inv y⟩⟩
  refine ⟨hbij, fun x hx y hy ↦ ?_⟩
  have hf : ContDiffOn ℝ 1 (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) :=
    ((contDiffOn_id.inv fun z hz ↦ hz) :
      ContDiffOn ℂ 1 (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ)).restrict_scalars ℝ
  have hlam : ∀ z ∈ ({0}ᶜ : Set ℂ), 0 < (‖z‖ ^ 2)⁻¹ := fun z hz ↦
    inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hdf : ∀ z ∈ ({0}ᶜ : Set ℂ), ∀ v : ℂ,
      ‖fderiv ℝ (fun w : ℂ ↦ w⁻¹) z v‖ = (‖z‖ ^ 2)⁻¹ * ‖v‖ :=
    fun z hz v ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
      have hfd : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
          ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
        hd.hasFDerivAt.restrictScalars ℝ
      rw [hfd.fderiv]
      simp [norm_pow, mul_comm]
  have hbd : ∀ z ∈ ({0}ᶜ : Set ℂ),
      boundaryDist ({0}ᶜ : Set ℂ) z⁻¹ =
        (‖z‖ ^ 2)⁻¹ * boundaryDist ({0}ᶜ : Set ℂ) z :=
    fun z hz ↦ by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [boundaryDist_compl_singleton, boundaryDist_compl_singleton, dist_zero_right,
        dist_zero_right, norm_inv]
      field_simp
  exact quasihyperbolicDist_eq_of_c1_diffeo isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl hf hf hmaps hmaps hinv hinv hlam hdf hbd hx hy

/-- On the whole space `Set.univ` of a real normed space, the quasihyperbolic distance vanishes
identically (by totalization of `Metric.boundaryDist` on the empty complement). -/
theorem quasihyperbolicDist_univ_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : quasihyperbolicDist (Set.univ : Set E) x y = 0 := by
  refine le_antisymm ?_ (quasihyperbolicDist_nonneg Set.univ x y)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hc1 : ContDiffOn ℝ 1 γ (uIcc 0 1) :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  have hlen : quasihyperbolicLength (Set.univ : Set E) γ 0 1 = 0 := by
    rw [quasihyperbolicLength_def, TauCeti.densityLength_def]
    simp [quasihyperbolicDensity_def]
  calc quasihyperbolicDist (Set.univ : Set E) x y
      ≤ quasihyperbolicLength (Set.univ : Set E) γ 0 1 :=
        quasihyperbolicDist_le_quasihyperbolicLength (by simp [γ]) (by simp [γ])
          (TauCeti.IsPiecewiseC1On.of_contDiffOn hc1) fun _ _ ↦ mem_univ _
    _ = 0 := hlen

/-- **Sharpness of properness ($\Omega = \mathbb{C}$)**: when the properness hypothesis
$\Omega^c \neq \emptyset$ is dropped, the non-conformal affine stretch
$x + \mathrm{i}y \mapsto 2x + \mathrm{i}y$ is a bijection of $\mathbb{C}$ onto itself preserving
`Metric.quasihyperbolicDist Set.univ` yet failing to be conformal at $0$. -/
theorem exists_nonconformal_bijOn_univ_quasihyperbolicIsometry :
    ∃ g : ℂ → ℂ, Set.BijOn g Set.univ Set.univ ∧
      (∀ x ∈ (Set.univ : Set ℂ), ∀ y ∈ (Set.univ : Set ℂ),
        quasihyperbolicDist Set.univ (g x) (g y) = quasihyperbolicDist Set.univ x y) ∧
      ¬ ConformalAt g 0 := by
  let L : ℂ →L[ℝ] ℂ :=
    (2 : ℝ) • (Complex.ofRealCLM.comp Complex.reCLM) +
      Complex.imCLM.smulRight Complex.I
  let L_inv : ℂ →L[ℝ] ℂ :=
    (1 / 2 : ℝ) • (Complex.ofRealCLM.comp Complex.reCLM) +
      Complex.imCLM.smulRight Complex.I
  have hL_apply : ∀ z : ℂ, L z = ⟨2 * z.re, z.im⟩ := fun z ↦ by
    apply Complex.ext <;> simp [L, mul_comm]
  have hL_inv_apply : ∀ z : ℂ, L_inv z = ⟨z.re / 2, z.im⟩ := fun z ↦ by
    apply Complex.ext <;> simp [L_inv]; ring
  have hL_left : ∀ z : ℂ, L_inv (L z) = z := fun z ↦ by
    rw [hL_apply, hL_inv_apply]
    apply Complex.ext <;> simp
  have hL_right : ∀ z : ℂ, L (L_inv z) = z := fun z ↦ by
    rw [hL_inv_apply, hL_apply]
    apply Complex.ext <;> simp; ring
  refine ⟨L, ⟨mapsTo_univ _ _, fun x _ y _ hxy ↦ ?_,
    fun y _ ↦ ⟨L_inv y, mem_univ _, hL_right y⟩⟩,
    fun x _ y _ ↦ by simp [quasihyperbolicDist_univ_eq_zero], ?_⟩
  · simpa [hL_left] using congrArg L_inv hxy
  · intro hconf
    rw [conformalAt_iff_isConformalMap_fderiv, L.hasFDerivAt.fderiv] at hconf
    rcases hconf with ⟨c, -, li, hEq⟩
    have hL1 : L 1 = 2 := by rw [hL_apply]; apply Complex.ext <;> simp
    have hLI : L Complex.I = Complex.I := by rw [hL_apply]; apply Complex.ext <;> simp
    have h1 : ‖L 1‖ = |c| := by
      have hT := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ ‖T 1‖) hEq
      simpa [norm_smul, Real.norm_eq_abs, li.norm_map] using hT
    have hI : ‖L Complex.I‖ = |c| := by
      have hT := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ ‖T Complex.I‖) hEq
      simpa [norm_smul, Real.norm_eq_abs, li.norm_map] using hT
    rw [hL1] at h1
    rw [hLI] at hI
    simp at h1 hI
    linarith

end QuasihyperbolicIsometryWitnesses

/-! ### Martin–Osgood conformality theorem -/

section MartinOsgoodPillar

/-- **Martin–Osgood conformality theorem for quasihyperbolic isometries** (Martin–Osgood 1986,
*J. Anal. Math.* 47, Theorem 2.6): let $E$ be a finite-dimensional real inner product space with
$\dim_{\mathbb{R}} E \ge 2$, let $\Omega, \Omega' \subsetneq E$ be proper connected open subsets,
and let $f : E \to E$ restrict to a surjective quasihyperbolic isometry
$(\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$. Then $f$ is $C^3$-smooth and conformal at every
point $x \in \Omega$, with conformal scaling factor
$\|Df(x)v\| = \frac{\delta_{\Omega'}(f(x))}{\delta_\Omega(x)} \|v\|$ for all $x \in \Omega$ and
$v \in E$. -/
theorem martinOsgood_conformal_of_quasihyperbolicIsometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hbij : Set.BijOn f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    ContDiffOn ℝ 3 f Ω ∧ (∀ x ∈ Ω, ConformalAt f x) ∧
      ∀ x ∈ Ω, ∀ v : E,
        ‖fderiv ℝ f x v‖ = (boundaryDist Ω' (f x) / boundaryDist Ω x) * ‖v‖ := by
  obtain ⟨hf_c1, hconf, -, hnorm⟩ :=
    PaperLib.Metric.contDiffOn_one_and_conformalAt_of_quasihyperbolicIsometry
      hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij.mapsTo hisom
  have hDf_lip : LocallyLipschitzOn Ω (fderiv ℝ f) :=
    PaperLib.Metric.locallyLipschitzOn_fderiv_of_quasihyperbolicIsometry
      hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij.mapsTo hisom
  exact ⟨InnerProductSpace.contDiffOn_three_of_conformalAt_locallyLipschitzOn
    hdim hΩo hf_c1 hDf_lip hconf, hconf, hnorm⟩

end MartinOsgoodPillar

/-! ### Complex and higher-dimensional classification corollaries -/

section MartinOsgoodCorollaries

private lemma isConformalMap_complex_fderiv_dichotomy {L : ℂ →L[ℝ] ℂ}
    (hL : IsConformalMap L) :
    L Complex.I = Complex.I * L 1 ∨ L Complex.I = -Complex.I * L 1 := by
  rcases hL.is_complex_or_conj_linear with ⟨map, hmap⟩ | ⟨map, hmap⟩
  · left
    have h1 : map 1 = L 1 := by simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hmap
    have hI : map Complex.I = L Complex.I := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T Complex.I) hmap
    rw [← hI, ← h1]
    simpa [smul_eq_mul] using map.map_smul Complex.I (1 : ℂ)
  · right
    have h1 : map 1 = L 1 := by simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hmap
    have hnegI : map (-Complex.I) = L Complex.I := by
      have := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (-Complex.I)) hmap
      simpa [ContinuousLinearMap.comp_apply, Complex.conjCLE_apply] using this
    rw [← hnegI, ← h1]
    simpa [smul_eq_mul] using map.map_smul (-Complex.I) (1 : ℂ)

private lemma differentiableAt_star_comp_of_fderiv_I {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hI : fderiv ℝ f z Complex.I = -Complex.I * fderiv ℝ f z 1) :
    DifferentiableAt ℂ (star ∘ f) z ∧
      deriv (star ∘ f) z = star (fderiv ℝ f z 1) := by
  have hconj : (star : ℂ → ℂ) = Complex.conjCLE := by
    ext w; exact (Complex.conjCLE_apply w).symm
  have hcomp_diff : DifferentiableAt ℝ (star ∘ f) z := by
    rw [hconj]
    exact Complex.conjCLE.differentiableAt.comp z hf
  have hcomp_fderiv : fderiv ℝ (star ∘ f) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) := by
    rw [hconj]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt |>.fderiv
  have hCR : fderiv ℝ (star ∘ f) z Complex.I = Complex.I • fderiv ℝ (star ∘ f) z 1 := by
    rw [hcomp_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_neg,
      Complex.conj_I, neg_neg, smul_eq_mul]
  refine ⟨_root_.differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hcomp_diff, hCR⟩,
    ?_⟩
  rw [_root_.complexOfReal_deriv hcomp_diff hCR, hcomp_fderiv, ContinuousLinearMap.comp_apply]
  simp

/-- **Planar Martin–Osgood classification**: every surjective quasihyperbolic isometry
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ between proper connected open subsets
$\Omega, \Omega' \subsetneq \mathbb{C}$ is either holomorphic on $\Omega$ with
$f'(z) \neq 0$ everywhere, or antiholomorphic on $\Omega$ (`DifferentiableOn ℂ (star ∘ f) Ω`)
with $(\overline{f})'(z) \neq 0$ everywhere. -/
theorem martinOsgood_complex_holomorphic_or_antiholomorphic
    {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hbij : Set.BijOn f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    (DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, deriv f z ≠ 0) ∨
      (DifferentiableOn ℂ (star ∘ f) Ω ∧ ∀ z ∈ Ω, deriv (star ∘ f) z ≠ 0) := by
  have hdim : 2 ≤ Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  obtain ⟨hf_c3, hconf, hnorm⟩ :=
    martinOsgood_conformal_of_quasihyperbolicIsometry hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij
      hisom
  have hf_cont : ContinuousOn (fderiv ℝ f) Ω :=
    hf_c3.continuousOn_fderiv_of_isOpen hΩo (by norm_num)
  have h1_ne : ∀ z ∈ Ω, fderiv ℝ f z 1 ≠ 0 := fun z hz ↦ by
    have hpos : 0 < boundaryDist Ω' (f z) / boundaryDist Ω z :=
      div_pos (boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hbij.mapsTo hz))
        (boundaryDist_pos_of_isOpen hΩo hΩne hz)
    have hn : ‖fderiv ℝ f z 1‖ = boundaryDist Ω' (f z) / boundaryDist Ω z := by
      simpa using hnorm z hz 1
    exact norm_ne_zero_iff.mp (hn ▸ hpos.ne')
  have hdich : ∀ z ∈ Ω,
      fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 ∨
        fderiv ℝ f z Complex.I = -Complex.I * fderiv ℝ f z 1 := fun z hz ↦
    isConformalMap_complex_fderiv_dichotomy (conformalAt_iff_isConformalMap_fderiv.mp (hconf z hz))
  let g₁ : ℂ → ℂ := fun z ↦ fderiv ℝ f z Complex.I + Complex.I * fderiv ℝ f z 1
  let g₂ : ℂ → ℂ := fun z ↦ fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1
  have hg₁_cont : ContinuousOn g₁ Ω :=
    (hf_cont.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hf_cont.clm_apply continuousOn_const))
  have hg₂_cont : ContinuousOn g₂ Ω :=
    (hf_cont.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hf_cont.clm_apply continuousOn_const))
  let V₁ : Set ℂ := Ω ∩ g₁ ⁻¹' ({0}ᶜ : Set ℂ)
  let V₂ : Set ℂ := Ω ∩ g₂ ⁻¹' ({0}ᶜ : Set ℂ)
  have hV₁_open : IsOpen V₁ := hg₁_cont.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hV₂_open : IsOpen V₂ := hg₂_cont.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hz1⟩ ⟨_, hz2⟩
    rcases hdich z hz with hpos | hneg
    · apply hz2
      simp [g₂, hpos]
    · apply hz1
      simp [g₁, hneg]
  have hcov : Ω ⊆ V₁ ∪ V₂ := fun z hz ↦ by
    have h2I : 2 * Complex.I * fderiv ℝ f z 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (h1_ne z hz)
    rcases hdich z hz with hpos | hneg
    · exact Or.inl ⟨hz, fun h0 ↦ h2I (by simpa [g₁, hpos, two_mul, mul_assoc] using h0)⟩
    · refine Or.inr ⟨hz, fun h0 ↦ h2I ?_⟩
      have heq : -Complex.I * fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z 1 = 0 := by
        simpa [g₂, hneg] using h0
      linear_combination -heq
  rcases hΩc.isPreconnected.subset_or_subset hV₁_open hV₂_open hdisj hcov with hsub1 | hsub2
  · left
    have hCR : ∀ z ∈ Ω, fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 :=
      fun z hz ↦ by
        have hz1 : g₁ z ≠ 0 := (hsub1 hz).2
        rcases hdich z hz with hpos | hneg
        · exact hpos
        · exact absurd (by simp [g₁, hneg]) hz1
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hdiff := (hconf z hz).differentiableAt
      exact (_root_.differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨hdiff, by simpa [smul_eq_mul] using hCR z hz⟩).differentiableWithinAt
    · have hdiff := (hconf z hz).differentiableAt
      rw [_root_.complexOfReal_deriv hdiff (by simpa [smul_eq_mul] using hCR z hz)]
      exact h1_ne z hz
  · right
    have hCR : ∀ z ∈ Ω, fderiv ℝ f z Complex.I = -Complex.I * fderiv ℝ f z 1 :=
      fun z hz ↦ by
      have hz2 : g₂ z ≠ 0 := (hsub2 hz).2
      rcases hdich z hz with hpos | hneg
      · exact absurd (by simp [g₂, hpos]) hz2
      · exact hneg
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact (differentiableAt_star_comp_of_fderiv_I
        (hconf z hz).differentiableAt (hCR z hz)).1.differentiableWithinAt
    · rw [(differentiableAt_star_comp_of_fderiv_I
        (hconf z hz).differentiableAt (hCR z hz)).2]
      simpa using h1_ne z hz

/-- **Planar Martin–Osgood analytic regularity and boundary-distance scaling**: every surjective
quasihyperbolic isometry $f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ on proper connected
open subsets $\Omega, \Omega' \subsetneq \mathbb{C}$ is $C^3$-smooth on $\Omega$ and either $f$
or $\overline{f}$ is complex-analytic (`AnalyticOnNhd ℂ`) on $\Omega$ with nonvanishing derivative
and $\delta_{\Omega'}(f(z)) = \|f'(z)\| \, \delta_\Omega(z)$ (respectively
$\|\overline{f}'(z)\| \, \delta_\Omega(z)$) for all $z \in \Omega$. -/
theorem martinOsgood_complex_analytic_and_boundaryDist
    {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hbij : Set.BijOn f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    ContDiffOn ℝ 3 f Ω ∧
      ((AnalyticOnNhd ℂ f Ω ∧
          ∀ z ∈ Ω, deriv f z ≠ 0 ∧
            boundaryDist Ω' (f z) = ‖deriv f z‖ * boundaryDist Ω z) ∨
        (AnalyticOnNhd ℂ (star ∘ f) Ω ∧
          ∀ z ∈ Ω, deriv (star ∘ f) z ≠ 0 ∧
            boundaryDist Ω' (f z) = ‖deriv (star ∘ f) z‖ * boundaryDist Ω z)) := by
  have hdim : 2 ≤ Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  obtain ⟨hf_c3, hconf, hnorm⟩ :=
    martinOsgood_conformal_of_quasihyperbolicIsometry hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij
      hisom
  have hbd_eq : ∀ z ∈ Ω, boundaryDist Ω' (f z) = ‖fderiv ℝ f z 1‖ * boundaryDist Ω z :=
    fun z hz ↦ by
      have hδ : boundaryDist Ω z ≠ 0 := (boundaryDist_pos_of_isOpen hΩo hΩne hz).ne'
      have hn : ‖fderiv ℝ f z 1‖ = boundaryDist Ω' (f z) / boundaryDist Ω z := by
        simpa using hnorm z hz 1
      rw [hn, div_mul_cancel₀ _ hδ]
  refine ⟨hf_c3, ?_⟩
  rcases martinOsgood_complex_holomorphic_or_antiholomorphic hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij
      hisom with ⟨hdiff, hnz⟩ | ⟨hdiff, hnz⟩
  · left
    refine ⟨(Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hdiff, fun z hz ↦ ?_⟩
    have hdz : DifferentiableAt ℂ f z := hdiff.differentiableAt (hΩo.mem_nhds hz)
    have hfd : fderiv ℝ f z 1 = deriv f z := by
      have hcr := _root_.differentiableAt_complex_iff_differentiableAt_real.mp hdz
      exact (_root_.complexOfReal_deriv hcr.1 hcr.2).symm
    exact ⟨hnz z hz, by rw [← hfd]; exact hbd_eq z hz⟩
  · right
    refine ⟨(Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hdiff, fun z hz ↦ ?_⟩
    have hdz : DifferentiableAt ℝ f z := (hconf z hz).differentiableAt
    have hconj : (star : ℂ → ℂ) = Complex.conjCLE := by
      ext w; exact (Complex.conjCLE_apply w).symm
    have hcdz : DifferentiableAt ℂ (star ∘ f) z := hdiff.differentiableAt (hΩo.mem_nhds hz)
    have hcr := _root_.differentiableAt_complex_iff_differentiableAt_real.mp hcdz
    have hderiv_norm : ‖deriv (star ∘ f) z‖ = ‖fderiv ℝ f z 1‖ := by
      rw [_root_.complexOfReal_deriv hcr.1 hcr.2, hconj]
      have hcomp := (Complex.conjCLE.hasFDerivAt (x := f z)).comp z hdz.hasFDerivAt
      rw [hcomp.fderiv]
      simp
    exact ⟨hnz z hz, by rw [hderiv_norm]; exact hbd_eq z hz⟩

/-- **Higher-dimensional Martin–Osgood–Liouville rigidity**: in a finite-dimensional real inner
product space $E$ with $\dim_{\mathbb{R}} E \ge 3$, every surjective quasihyperbolic isometry
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ between proper connected open domains agrees
on $\Omega$ with either a similarity $x \mapsto r A x + a$ ($r > 0$, $A \in O(E)$, $a \in E$) or a
similarity composed with the unit inversion `EuclideanGeometry.inversion b 1` centered at some
$b \notin \Omega$. -/
theorem martinOsgood_mobius_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hbij : Set.BijOn f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    ∃ (r : ℝ) (A : E →ₗᵢ[ℝ] E) (a : E), 0 < r ∧
      ((∀ x ∈ Ω, f x = r • A x + a) ∨
        ∃ b ∉ Ω, ∀ x ∈ Ω, f x = r • A (EuclideanGeometry.inversion b 1 x) + a) := by
  obtain ⟨hf, hconf, -⟩ :=
    martinOsgood_conformal_of_quasihyperbolicIsometry (by omega) hΩo hΩc hΩne
      hΩ'o hΩ'c hΩ'ne hbij hisom
  exact TauCeti.exists_eq_smul_linearIsometry_add_or_inversion_of_conformalAt hdim rfl hf hΩo hΩc
    hconf

section IsometryEquivInterface

private lemma isometryEquiv_extension_bijOn_and_isom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω Ω' : Set E}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (Φ : @IsometryEquiv Ω Ω' (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoEMetricSpace
      (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoEMetricSpace) :
    let f : E → E := Function.extend Subtype.val (fun x : Ω ↦ (Φ x).val) (fun _ ↦ 0)
    Set.BijOn f Ω Ω' ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y := by
  intro f
  have hf_val : ∀ (x : E) (hx : x ∈ Ω), f x = (Φ ⟨x, hx⟩).val := fun x hx ↦
    Subtype.val_injective.extend_apply (fun z : Ω ↦ (Φ z).val) (fun _ ↦ 0) ⟨x, hx⟩
  let e : Ω ≃ Ω' := @IsometryEquiv.toEquiv Ω Ω'
    (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoEMetricSpace
    (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoEMetricSpace Φ
  refine ⟨⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩,
    fun x hx y hy ↦ ?_⟩
  · rw [hf_val x hx]
    exact (Φ ⟨x, hx⟩).property
  · rw [hf_val x hx, hf_val y hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · refine ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [hf_val _ (e.symm ⟨y, hy⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  · rw [hf_val x hx, hf_val y hy]
    have hd := @IsometryEquiv.dist_eq Ω Ω'
      (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace
      (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoMetricSpace Φ ⟨x, hx⟩ ⟨y, hy⟩
    simpa [quasihyperbolicMetricSpace_dist] using hd

/-- **Subtype isometry interface for Martin–Osgood conformality**: given an `IsometryEquiv`
$\Phi : \Omega \simeq_i \Omega'$ with respect to `Metric.quasihyperbolicMetricSpace`, its
extension $f(x) = \Phi(x)$ ($x \in \Omega$) is $C^3$-smooth and conformal on $\Omega$ with
$\|Df(x)v\| = (\delta_{\Omega'}(f(x)) / \delta_\Omega(x)) \|v\|$. -/
theorem martinOsgood_of_isometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (Φ : @IsometryEquiv Ω Ω' (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoEMetricSpace
      (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoEMetricSpace) :
    let f : E → E := Function.extend Subtype.val (fun x : Ω ↦ (Φ x).val) (fun _ ↦ 0)
    ContDiffOn ℝ 3 f Ω ∧ (∀ x ∈ Ω, ConformalAt f x) ∧
      ∀ x ∈ Ω, ∀ v : E,
        ‖fderiv ℝ f x v‖ = (boundaryDist Ω' (f x) / boundaryDist Ω x) * ‖v‖ := by
  obtain ⟨hbij, hisom⟩ :=
    isometryEquiv_extension_bijOn_and_isom hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne Φ
  exact martinOsgood_conformal_of_quasihyperbolicIsometry hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
    hbij hisom

/-- **Subtype isometry interface in $\mathbb{C}$**: for any `IsometryEquiv`
$\Phi : \Omega \simeq_i \Omega'$ between proper connected open subsets of $\mathbb{C}$, the
extended map $f(z) = \Phi(z)$ ($z \in \Omega$) is either holomorphic or antiholomorphic on
$\Omega$ with nowhere-vanishing derivative. -/
theorem martinOsgood_complex_of_isometryEquiv
    {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (Φ : @IsometryEquiv Ω Ω' (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoEMetricSpace
      (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoEMetricSpace) :
    let f : ℂ → ℂ := Function.extend Subtype.val (fun x : Ω ↦ (Φ x).val) (fun _ ↦ 0)
    (DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, deriv f z ≠ 0) ∨
      (DifferentiableOn ℂ (star ∘ f) Ω ∧ ∀ z ∈ Ω, deriv (star ∘ f) z ≠ 0) := by
  obtain ⟨hbij, hisom⟩ :=
    isometryEquiv_extension_bijOn_and_isom hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne Φ
  exact martinOsgood_complex_holomorphic_or_antiholomorphic hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
    hbij hisom

/-- **Subtype isometry interface in dimension $\ge 3$**: for any `IsometryEquiv`
$\Phi : \Omega \simeq_i \Omega'$ between proper connected open domains in $E$ ($\dim E \ge 3$),
$\Phi$ is the restriction to $\Omega$ of a similarity or a similarity composed with a unit
inversion centered outside $\Omega$. -/
theorem martinOsgood_mobius_of_isometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    (Φ : @IsometryEquiv Ω Ω' (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoEMetricSpace
      (quasihyperbolicMetricSpace hΩ'o hΩ'c hΩ'ne).toPseudoEMetricSpace) :
    ∃ (r : ℝ) (A : E →ₗᵢ[ℝ] E) (a : E), 0 < r ∧
      ((∀ x : Ω, (Φ x).val = r • A x.val + a) ∨
        ∃ b ∉ Ω, ∀ x : Ω,
          (Φ x).val = r • A (EuclideanGeometry.inversion b 1 x.val) + a) := by
  obtain ⟨hbij, hisom⟩ :=
    isometryEquiv_extension_bijOn_and_isom hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne Φ
  obtain ⟨r, A, a, hr, hsim | ⟨b, hb, hinv⟩⟩ :=
    martinOsgood_mobius_of_three_le_finrank hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij hisom
  · refine ⟨r, A, a, hr, Or.inl fun x ↦ ?_⟩
    have hf_val :
        Function.extend Subtype.val (fun z : Ω ↦ (Φ z).val) (fun _ ↦ 0) x.val = (Φ x).val :=
      Subtype.val_injective.extend_apply (fun z : Ω ↦ (Φ z).val) (fun _ ↦ 0) x
    rw [← hf_val]
    exact hsim x.val x.property
  · refine ⟨r, A, a, hr, Or.inr ⟨b, hb, fun x ↦ ?_⟩⟩
    have hf_val :
        Function.extend Subtype.val (fun z : Ω ↦ (Φ z).val) (fun _ ↦ 0) x.val = (Φ x).val :=
      Subtype.val_injective.extend_apply (fun z : Ω ↦ (Φ z).val) (fun _ ↦ 0) x
    rw [← hf_val]
    exact hinv x.val x.property

end IsometryEquivInterface

end MartinOsgoodCorollaries

end

end Metric
