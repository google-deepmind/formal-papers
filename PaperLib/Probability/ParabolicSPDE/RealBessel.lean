module

public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Real Fractional Bessel-Potential Hilbert Spaces, Duality, and Sobolev–Morrey Embedding

Real-valued fractional Bessel-potential Hilbert spaces $H^s_{\mathbb{R}}(E)$ on any
finite-dimensional real inner product space $E$ at arbitrary regularity $s \in \mathbb{R}$, built
directly on Mathlib's `BesselPotentialSpace E ℂ s 2` and TauCeti's Bessel-potential calculus:

1. **Real Bessel-potential subspace & $L^2$ isometry**: elements $u \in H^s(E, \mathbb{C})$ with
   $(J^s u).\mathrm{im} = 0$ a.e. (equivalently, real-valued distributions) form a closed,
   complete, separable, nontrivial real Hilbert subspace $H^s_{\mathbb{R}}(E) \simeq_{\mathrm{li}}
   L^2(E; \mathbb{R})$.
2. **Real Schwartz density, contractive inclusions, & Gelfand pivot embedding**: real Schwartz
   functions embed densely into $H^s_{\mathbb{R}}(E)$; inclusions $H^s_{\mathbb{R}}(E)
   \hookrightarrow H^r_{\mathbb{R}}(E)$ ($r \le s$) are injective, contractive, and dense,
   yielding $H^s_{\mathbb{R}}(E) \hookrightarrow L^2(E; \mathbb{R})$ for $s \ge 0$.
3. **Isometric Hilbert duality & supercritical $C_0$ embedding**: the continuous bilinear pairing
   induces $H^{-s}_{\mathbb{R}}(E) \simeq_{\mathrm{li}} (H^s_{\mathbb{R}}(E))^*$ extending
   $\int \varphi\psi$, and for $2s > \dim_{\mathbb{R}} E$ every element admits a unique bounded
   continuous representative in $C_0(E, \mathbb{R})$, accompanied by explicit witnesses on
   $\mathbb{R}$.

## Main declarations

* `ProbabilityTheory.IsRealBesselPotential`, `ProbabilityTheory.isRealBesselPotential_iff`,
  `ProbabilityTheory.isRealBesselPotential_iff_toDistr_im_eq_zero`,
  `ProbabilityTheory.isClosed_setOf_isRealBesselPotential`,
  `ProbabilityTheory.realBesselSubmodule`, `ProbabilityTheory.RealBesselSpace`,
  `ProbabilityTheory.realBesselToLpLIE`.
* `ProbabilityTheory.realSchwartzToRealBesselCLM`,
  `ProbabilityTheory.denseRange_realSchwartzToRealBesselCLM`,
  `ProbabilityTheory.realBesselInclusionCLM`, `ProbabilityTheory.realBesselToL2CLM`.
* `ProbabilityTheory.realBesselPairing`, `ProbabilityTheory.realBesselPairing_realSchwartz`,
  `ProbabilityTheory.realBesselDualEquiv`.
* `ProbabilityTheory.realBesselToZeroAtInftyCLM`,
  `ProbabilityTheory.realBesselToZeroAtInftyCLM_ae_eq`,
  `ProbabilityTheory.eq_realBesselToZeroAtInftyCLM_of_ae_eq`,
  `ProbabilityTheory.injective_realBesselToZeroAtInftyCLM`,
  `ProbabilityTheory.exists_norm_realBesselToZeroAtInftyCLM_le`,
  `ProbabilityTheory.exists_nontrivial_realBesselSpace`,
  `ProbabilityTheory.exists_not_isRealBesselPotential`.
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace Real InnerProductSpace ZeroAtInfty

section RealBessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma conj_fourierChar_smul (t : ℝ) (z : ℂ) :
    starRingEnd ℂ (𝐞 t • z) = 𝐞 (-t) • starRingEnd ℂ z := by
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 2; rw [Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma im_fourier_smulLeft_fourierInv_eq_zero {g : E → ℝ} (hg : g.HasTemperateGrowth)
    (hg_even : ∀ ξ : E, g (-ξ) = g ξ) {φ : 𝓢(E, ℂ)} (hφ : ∀ x : E, (φ x).im = 0) (x : E) :
    (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (g ξ : ℂ)) (𝓕⁻ φ)) x).im = 0 := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (g ξ : ℂ)) (𝓕⁻ φ)
  have hψ_conj : ∀ ξ : E, starRingEnd ℂ (ψ ξ) = ψ (-ξ) := fun ξ ↦ by
    have hgtemp : (fun ξ : E ↦ (g ξ : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hg
    rw [SchwartzMap.smulLeftCLM_apply_apply hgtemp, SchwartzMap.smulLeftCLM_apply_apply hgtemp,
      smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, hg_even ξ]
    congr 1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; have hv : starRingEnd ℂ (φ v) = φ v := Complex.ext rfl (by simp [hφ v])
    rw [conj_fourierChar_smul, hv, inner_neg_right]
  rw [← Complex.conj_eq_iff_im, SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
  have hneg : ∫ v : E, starRingEnd ℂ (𝐞 (-inner ℝ v x) • ψ v) =
      ∫ v : E, 𝐞 (-inner ℝ (-v) x) • ψ (-v) :=
    integral_congr_ae (Eventually.of_forall fun v ↦ by
      dsimp only; rw [conj_fourierChar_smul, hψ_conj v, inner_neg_left, neg_neg])
  rw [hneg]
  exact integral_neg_eq_self (fun v : E ↦ 𝐞 (-inner ℝ v x) • ψ v) volume

/-- Predicate stating that $u \in H^s(E, \mathbb{C})$ has a real-valued Bessel-potential $L^2$
representative, i.e., $(u.\mathrm{toLp}\,x).\mathrm{im} = 0$ almost everywhere. -/
def IsRealBesselPotential {s : ℝ} (u : H^{s}(E, ℂ)) : Prop :=
  ∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0

/-- Definitional equality for `ProbabilityTheory.IsRealBesselPotential`. -/
theorem isRealBesselPotential_def {s : ℝ} (u : H^{s}(E, ℂ)) :
    IsRealBesselPotential u = (∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0) := by rfl

/-- Logical characterization of `ProbabilityTheory.IsRealBesselPotential`. -/
@[simp, grind =]
theorem isRealBesselPotential_iff {s : ℝ} (u : H^{s}(E, ℂ)) :
    IsRealBesselPotential u ↔ ∀ᵐ x ∂(volume : Measure E), (u.toLp x).im = 0 := by rfl

/-- `IsRealBesselPotential u` holds iff the imaginary part of `u.toLp` vanishes in $L^2$. -/
theorem isRealBesselPotential_iff_im_compLpL_eq_zero {s : ℝ} (u : H^{s}(E, ℂ)) :
    IsRealBesselPotential u ↔ Complex.imCLM.compLpL 2 (volume : Measure E) u.toLp = 0 := by
  constructor
  · intro hu; ext1
    filter_upwards [Complex.imCLM.coeFn_compLpL u.toLp, hu,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx him hz
    rw [hx, hz]; exact him
  · intro h0
    have hval : (Complex.imCLM.compLpL 2 (volume : Measure E) u.toLp : E → ℝ) =ᵐ[volume] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 (volume : Measure E)
    filter_upwards [Complex.imCLM.coeFn_compLpL u.toLp, hval] with x hx h0x
    simpa only [Complex.imCLM_apply, Pi.zero_apply] using hx.symm.trans h0x

/-- Distributional characterization: `IsRealBesselPotential u` holds iff `u.toDistr` evaluates to a
real number on every real-valued Schwartz test function. -/
theorem isRealBesselPotential_iff_toDistr_im_eq_zero {s : ℝ} (u : H^{s}(E, ℂ)) :
    IsRealBesselPotential u ↔
      ∀ φ : 𝓢(E, ℂ), (∀ x, (φ x).im = 0) → (u.toDistr φ).im = 0 := by
  constructor
  · intro him φ hφ
    rw [← BesselPotentialSpace.besselPotential_neg_toLp_eq]
    let ψ : 𝓢(E, ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕⁻ φ))
    have hψ_im : ∀ x : E, (ψ x).im = 0 := fun x ↦
      im_fourier_smulLeft_fourierInv_eq_zero (g := fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2))
        (by fun_prop) (fun ξ ↦ by simp) hφ x
    have hbp : besselPotential E ℂ (-s) (u.toLp : 𝓢'(E, ℂ)) φ = (u.toLp : 𝓢'(E, ℂ)) ψ :=
      fourierMultiplierCLM_apply_apply _ (u.toLp : 𝓢'(E, ℂ)) φ
    rw [hbp, Lp.toTemperedDistribution_apply]
    have hint : Integrable (fun x : E ↦ ψ x • u.toLp x) volume :=
      (ψ.memLp 2 two_ne_zero volume).integrable_mul (Lp.memLp u.toLp)
    change Complex.imCLM (∫ x : E, ψ x • u.toLp x) = 0
    rw [← Complex.imCLM.integral_comp_comm hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [him] with x hx
    change (ψ x * u.toLp x).im = 0
    rw [Complex.mul_im, hx, hψ_im x, mul_zero, zero_mul, add_zero]
  · intro hu
    have hmem : MemLp (fun x : E ↦ (u.toLp x).im) 2 volume :=
      (Lp.memLp (Complex.imCLM.compLpL 2 volume u.toLp)).ae_eq (Complex.imCLM.coeFn_compLpL u.toLp)
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hmem.locallyIntegrable one_le_two)
    intro g hg_smooth hg_cpt
    let φ₀ : 𝓢(E, ℂ) := (hg_cpt.comp_left (rfl : Complex.ofRealCLM 0 = 0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)
    let ψ : 𝓢(E, ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕⁻ φ₀))
    have hψ_im : ∀ x : E, (ψ x).im = 0 := fun x ↦
      im_fourier_smulLeft_fourierInv_eq_zero (g := fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2))
        (by fun_prop) (fun ξ ↦ by simp) (fun x ↦ Complex.ofReal_im (g x)) x
    have h0 := hu ψ hψ_im
    have hbp : (u.toLp : 𝓢'(E, ℂ)) φ₀ = u.toDistr ψ := by
      rw [← u.bessel_toDistr_eq_toLp]
      exact fourierMultiplierCLM_apply_apply _ u.toDistr φ₀
    rw [← hbp, Lp.toTemperedDistribution_apply] at h0
    have hint : Integrable (fun x : E ↦ φ₀ x • u.toLp x) volume :=
      (φ₀.memLp 2 two_ne_zero volume).integrable_mul (Lp.memLp u.toLp)
    change Complex.imCLM (∫ x : E, φ₀ x • u.toLp x) = 0 at h0
    rw [← Complex.imCLM.integral_comp_comm hint] at h0
    simpa [φ₀, smul_eq_mul, Complex.mul_im] using h0

/-- The zero element of $H^s(E, \mathbb{C})$ satisfies `IsRealBesselPotential`. -/
theorem isRealBesselPotential_zero {s : ℝ} : IsRealBesselPotential (0 : H^{s}(E, ℂ)) := by
  rw [isRealBesselPotential_iff_im_compLpL_eq_zero, BesselPotentialSpace.toLp_zero, map_zero]

/-- `IsRealBesselPotential` is closed under addition. -/
theorem IsRealBesselPotential.add {s : ℝ} {u v : H^{s}(E, ℂ)} (hu : IsRealBesselPotential u)
    (hv : IsRealBesselPotential v) : IsRealBesselPotential (u + v) := by
  rw [isRealBesselPotential_iff_im_compLpL_eq_zero] at hu hv ⊢
  rw [BesselPotentialSpace.toLp_add, map_add, hu, hv, add_zero]

/-- `IsRealBesselPotential` is closed under negation. -/
theorem IsRealBesselPotential.neg {s : ℝ} {u : H^{s}(E, ℂ)} (hu : IsRealBesselPotential u) :
    IsRealBesselPotential (-u) := by
  rw [isRealBesselPotential_iff_im_compLpL_eq_zero] at hu ⊢
  rw [BesselPotentialSpace.toLp_neg, map_neg, hu, neg_zero]

/-- `IsRealBesselPotential` is closed under subtraction. -/
theorem IsRealBesselPotential.sub {s : ℝ} {u v : H^{s}(E, ℂ)} (hu : IsRealBesselPotential u)
    (hv : IsRealBesselPotential v) : IsRealBesselPotential (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- `IsRealBesselPotential` is closed under real scalar multiplication. -/
theorem IsRealBesselPotential.smul {s : ℝ} (c : ℝ) {u : H^{s}(E, ℂ)}
    (hu : IsRealBesselPotential u) : IsRealBesselPotential (c • u) := by
  rw [isRealBesselPotential_iff_im_compLpL_eq_zero] at hu ⊢
  rw [BesselPotentialSpace.toLp_smul, map_smul, hu, smul_zero]

/-- The set of real-valued Bessel-potential elements is closed in $H^s(E, \mathbb{C})$. -/
theorem isClosed_setOf_isRealBesselPotential (s : ℝ) :
    IsClosed {u : H^{s}(E, ℂ) | IsRealBesselPotential u} := by
  have hEq : {u : H^{s}(E, ℂ) | IsRealBesselPotential u} =
      ((Complex.imCLM.compLpL 2 (volume : Measure E)) ∘
        (BesselPotentialSpace.toLpₗᵢ E ℂ s 2)) ⁻¹' {0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
      BesselPotentialSpace.toLpₗᵢ_apply, Set.mem_singleton_iff]
    exact isRealBesselPotential_iff_im_compLpL_eq_zero u
  rw [hEq]
  exact isClosed_singleton.preimage
    ((Complex.imCLM.compLpL 2 (volume : Measure E)).continuous.comp
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).continuous)

variable (E) in
/-- Real linear submodule of $H^s(E, \mathbb{C})$ consisting of real-valued elements. -/
def realBesselSubmodule (s : ℝ) : Submodule ℝ H^{s}(E, ℂ) where
  carrier := {u | IsRealBesselPotential u}
  zero_mem' := isRealBesselPotential_zero
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

variable (E) in
/-- Carrier characterization of `ProbabilityTheory.realBesselSubmodule`. -/
theorem realBesselSubmodule_def (s : ℝ) :
    (realBesselSubmodule E s : Set H^{s}(E, ℂ)) = {u | IsRealBesselPotential u} := by rfl

/-- Membership in `realBesselSubmodule` coincides with `IsRealBesselPotential`. -/
@[simp, grind =]
theorem mem_realBesselSubmodule_iff {s : ℝ} {u : H^{s}(E, ℂ)} :
    u ∈ realBesselSubmodule E s ↔ IsRealBesselPotential u := by rfl

variable (E) in
/-- Real fractional Bessel-potential Hilbert space $H^s_{\mathbb{R}}(E)$ realized as the closed
real subspace `ProbabilityTheory.realBesselSubmodule E s`. -/
abbrev RealBesselSpace (s : ℝ) : Type _ :=
  realBesselSubmodule E s

/-- Real inner product space structure on `RealBesselSpace`, induced by the real part of the
complex inner product on $H^s(E, \mathbb{C})$ and compatible with the inherited subspace norm. -/
instance instInnerProductSpaceRealBesselSpace {s : ℝ} :
    InnerProductSpace ℝ (RealBesselSpace E s) where
  inner u v := (inner ℂ u.val v.val).re
  norm_sq_eq_re_inner u := by
    simp only [RCLike.re_to_real]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) u.val
  conj_inner_symm u v := by
    simp only [conj_trivial]
    have h := congrArg Complex.re (inner_conj_symm v.val u.val)
    rw [Complex.conj_re] at h; exact h.symm
  add_left u v w := by
    change (inner ℂ (u.val + v.val) w.val).re = (inner ℂ u.val w.val).re + (inner ℂ v.val w.val).re
    rw [inner_add_left, Complex.add_re]
  smul_left u v c := by
    simp only [conj_trivial]
    change (inner ℂ ((c : ℂ) • u.val) v.val).re = c * (inner ℂ u.val v.val).re
    rw [inner_smul_left]; simp

/-- The real inner product on `RealBesselSpace` is the real part of the $H^s(E, \mathbb{C})$
inner product. -/
theorem realBesselSpace_inner_def {s : ℝ} (u v : RealBesselSpace E s) :
    ⟪u, v⟫_ℝ = (inner ℂ u.val v.val).re := by rfl

/-- The norm on `RealBesselSpace` coincides with the $H^s(E, \mathbb{C})$ norm of `u.1`. -/
theorem realBesselSpace_norm_eq {s : ℝ} (u : RealBesselSpace E s) :
    ‖u‖ = ‖u.val‖ := by rfl

/-! ### Isometric identification with $L^2(E; \mathbb{R})$ -/

private lemma toLp_symm_eq {s : ℝ} (g : Lp ℂ 2 (volume : Measure E)) :
    ((BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm g).toLp = g := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

variable (E) in
/-- Real linear isometric isomorphism $H^s_{\mathbb{R}}(E) \simeq_{\mathrm{li}}
L^2(E; \mathbb{R})$ mapping $u \mapsto \mathrm{Re}(u.\mathrm{toLp})$. -/
def realBesselToLpLIE (s : ℝ) : RealBesselSpace E s ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun u := Complex.reCLM.compLp u.val.toLp
  map_add' u v := by
    change Complex.reCLM.compLpL 2 (volume : Measure E) (u.val + v.val).toLp =
      Complex.reCLM.compLpL 2 (volume : Measure E) u.val.toLp +
      Complex.reCLM.compLpL 2 (volume : Measure E) v.val.toLp
    rw [BesselPotentialSpace.toLp_add, map_add]
  map_smul' c u := by
    rw [RingHom.id_apply]
    change Complex.reCLM.compLpL 2 (volume : Measure E) (c • u.val).toLp =
      c • Complex.reCLM.compLpL 2 (volume : Measure E) u.val.toLp
    rw [BesselPotentialSpace.toLp_smul, map_smul]
  invFun f :=
    ⟨(BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm (Complex.ofRealCLM.compLp f), by
      rw [mem_realBesselSubmodule_iff, isRealBesselPotential_iff, toLp_symm_eq]
      filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
      rw [hx]; exact Complex.ofReal_im (f x)⟩
  left_inv u := by
    apply Subtype.ext; apply BesselPotentialSpace.injective_toLp E ℂ s 2
    rw [toLp_symm_eq]; ext1
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u.val.toLp),
      Complex.reCLM.coeFn_compLp u.val.toLp, u.property] with x h1 h2 him
    rw [h1, h2]; exact Complex.ext rfl him.symm
  right_inv f := by
    ext1
    change (Complex.reCLM.compLp ((BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm
        (Complex.ofRealCLM.compLp f)).toLp) =ᵐ[volume] f
    rw [toLp_symm_eq]
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]; exact Complex.ofReal_re (f x)
  norm_map' u := by
    have hsq : ‖Complex.reCLM.compLp u.val.toLp‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, realBesselSpace_norm_eq,
        ← BesselPotentialSpace.norm_toLp_eq, norm_sq_eq_re_inner (𝕜 := ℂ),
        L2.inner_def, L2.inner_def]
      have hre := ((RCLike.reCLM (K := ℂ)).integral_comp_comm
        (L2.integrable_inner u.val.toLp u.val.toLp)).symm
      change ∫ x : E, ⟪Complex.reCLM.compLp u.val.toLp x, Complex.reCLM.compLp u.val.toLp x⟫_ℝ =
        (RCLike.reCLM (K := ℂ)) (∫ x : E, ⟪u.val.toLp x, u.val.toLp x⟫_ℂ)
      rw [hre]; refine integral_congr_ae ?_
      filter_upwards [Complex.reCLM.coeFn_compLp u.val.toLp, u.property] with x hx him
      rw [hx]
      change (u.val.toLp x).re * (u.val.toLp x).re = RCLike.re ⟪u.val.toLp x, u.val.toLp x⟫_ℂ
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), Complex.sq_norm, Complex.normSq_apply, him]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `ProbabilityTheory.realBesselToLpLIE`. -/
@[simp, grind =]
theorem realBesselToLpLIE_apply {s : ℝ} (u : RealBesselSpace E s) :
    realBesselToLpLIE E s u = Complex.reCLM.compLp u.val.toLp := by rfl

/-- Underlying complex Bessel-potential element of `(realBesselToLpLIE E s).symm`. -/
@[simp, grind =]
theorem realBesselToLpLIE_symm_val {s : ℝ} (f : Lp ℝ 2 (volume : Measure E)) :
    ((realBesselToLpLIE E s).symm f).val =
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm (Complex.ofRealCLM.compLp f) := by rfl

/-- `ProbabilityTheory.realBesselToLpLIE` preserves the real inner product. -/
theorem inner_realBesselToLpLIE {s : ℝ} (u v : RealBesselSpace E s) :
    ⟪realBesselToLpLIE E s u, realBesselToLpLIE E s v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (realBesselToLpLIE E s).inner_map_map u v

/-- Completeness of `RealBesselSpace`, transferred from $L^2(E; \mathbb{R})$. -/
instance instCompleteSpaceRealBesselSpace {s : ℝ} : CompleteSpace (RealBesselSpace E s) :=
  (realBesselToLpLIE E s).toIsometryEquiv.completeSpace

/-- Second-countable topology on `RealBesselSpace`. -/
instance instSecondCountableTopologyRealBesselSpace {s : ℝ} :
    SecondCountableTopology (RealBesselSpace E s) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact Topology.IsInducing.secondCountableTopology
    (realBesselToLpLIE E s).toHomeomorph.isInducing

/-- Separability of `RealBesselSpace`. -/
instance instSeparableSpaceRealBesselSpace {s : ℝ} :
    TopologicalSpace.SeparableSpace (RealBesselSpace E s) :=
  inferInstance

/-- Nontriviality of `RealBesselSpace` for every $s \in \mathbb{R}$, witnessed by lifting the
indicator of the closed unit ball in $L^2(E; \mathbb{R})$. -/
instance instNontrivialRealBesselSpace {s : ℝ} : Nontrivial (RealBesselSpace E s) := by
  have hlt : volume (Metric.closedBall (0 : E) 1) ≠ (⊤ : ℝ≥0∞) := measure_closedBall_lt_top.ne
  have hpos : 0 < volume (Metric.closedBall (0 : E) 1) :=
    Metric.measure_closedBall_pos volume (0 : E) zero_lt_one
  let f₀ : Lp ℝ 2 (volume : Measure E) :=
    indicatorConstLp 2 Metric.isClosed_closedBall.measurableSet hlt (1 : ℝ)
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖f₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at hn
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat, measureReal_def] at hn
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hlt) (1 / 2 : ℝ)).ne' hn
  refine ⟨⟨(realBesselToLpLIE E s).symm f₀, 0, fun h ↦ hf₀_ne ?_⟩⟩
  have h' := congrArg (realBesselToLpLIE E s) h
  rwa [LinearIsometryEquiv.apply_symm_apply, map_zero] at h'

/-! ### Real Schwartz density, contractive inclusions, and Gelfand pivot embedding -/

private def reToRealBesselCLM (s : ℝ) : H^{s}(E, ℂ) →L[ℝ] RealBesselSpace E s :=
  (realBesselToLpLIE E s).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Complex.reCLM.compLpL 2 (volume : Measure E) ∘L
    (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ

private lemma reToRealBesselCLM_val {s : ℝ} (u : RealBesselSpace E s) :
    reToRealBesselCLM s u.val = u := by
  apply (realBesselToLpLIE E s).injective
  simp only [reToRealBesselCLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.apply_symm_apply]
  change Complex.reCLM.compLp (BesselPotentialSpace.toLpₗᵢ E ℂ s 2 u.val) =
    Complex.reCLM.compLp u.val.toLp
  rw [BesselPotentialSpace.toLpₗᵢ_apply]

private lemma reToRealBesselCLM_I_smul_val {s : ℝ} (u : RealBesselSpace E s) :
    reToRealBesselCLM s (Complex.I • u.val) = 0 := by
  apply (realBesselToLpLIE E s).injective
  simp only [reToRealBesselCLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.apply_symm_apply, map_zero]
  change Complex.reCLM.compLp (BesselPotentialSpace.toLpₗᵢ E ℂ s 2 (Complex.I • u.val)) = 0
  rw [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_smul]; ext1
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.I • u.val.toLp),
    Lp.coeFn_smul Complex.I u.val.toLp, u.property, Lp.coeFn_zero ℝ 2 (volume : Measure E)]
    with x hre hsm him hz
  rw [hre, hsm, Pi.smul_apply, hz]
  change (Complex.I * u.val.toLp x).re = 0
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_self]

/-- Continuous real-linear embedding of real Schwartz functions $\mathcal{S}(E, \mathbb{R})$ into
$H^s_{\mathbb{R}}(E)$ for any $s \in \mathbb{R}$. -/
def realSchwartzToRealBesselCLM (s : ℝ) : 𝓢(E, ℝ) →L[ℝ] RealBesselSpace E s :=
  (((SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2).restrictScalars ℝ).comp
    (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)).codRestrict (realBesselSubmodule E s)
    fun φ ↦ by
      rw [mem_realBesselSubmodule_iff, isRealBesselPotential_iff_toDistr_im_eq_zero]
      intro ψ hψ
      change ((SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)).toDistr ψ).im = 0
      rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply]
      have hint : Integrable
          (fun x : E ↦ ψ x • (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) x)
          (volume : Measure E) :=
        (ψ.memLp 2 two_ne_zero volume).integrable_mul
          ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ).memLp 2 two_ne_zero volume)
      change Complex.imCLM
        (∫ x : E, ψ x • (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) x) = 0
      rw [← Complex.imCLM.integral_comp_comm hint]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      change (ψ x * (φ x : ℂ)).im = 0
      rw [Complex.mul_im, hψ x, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- Definitional formula for `ProbabilityTheory.realSchwartzToRealBesselCLM`. -/
theorem realSchwartzToRealBesselCLM_def (s : ℝ) (φ : 𝓢(E, ℝ)) :
    (realSchwartzToRealBesselCLM s φ).val =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) := by rfl

/-- Underlying tempered distribution of a real Schwartz function in `RealBesselSpace`. -/
@[simp, grind =]
theorem toDistr_val_realSchwartzToRealBesselCLM (s : ℝ) (φ : 𝓢(E, ℝ)) :
    (realSchwartzToRealBesselCLM s φ).val.toDistr =
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ : 𝓢'(E, ℂ)) := by
  rw [realSchwartzToRealBesselCLM_def, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- Real Schwartz functions are dense in $H^s_{\mathbb{R}}(E)$ for every $s \in \mathbb{R}$. -/
theorem denseRange_realSchwartzToRealBesselCLM (s : ℝ) :
    DenseRange (realSchwartzToRealBesselCLM (E := E) s) := by
  have hcomp : reToRealBesselCLM (E := E) s ∘
      SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2 =
      realSchwartzToRealBesselCLM (E := E) s ∘
        SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM := by
    ext1 φ
    let φRe : 𝓢(E, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
    let φIm : 𝓢(E, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
    have hφ : φ = SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φRe +
        Complex.I • SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φIm := by
      ext x
      simp only [add_apply, smul_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, φRe, φIm, smul_eq_mul]
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (φ x)).symm
    change reToRealBesselCLM s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      realSchwartzToRealBesselCLM s φRe
    conv_lhs => rw [hφ]
    rw [map_add, map_smul, map_add]
    change reToRealBesselCLM s (realSchwartzToRealBesselCLM s φRe).val +
      reToRealBesselCLM s (Complex.I • (realSchwartzToRealBesselCLM s φIm).val) =
      realSchwartzToRealBesselCLM s φRe
    rw [reToRealBesselCLM_val, reToRealBesselCLM_I_smul_val, add_zero]
  have hsurj : Function.Surjective (reToRealBesselCLM (E := E) s) :=
    fun u ↦ ⟨u.val, reToRealBesselCLM_val u⟩
  exact DenseRange.of_comp <| hcomp ▸ hsurj.denseRange.comp
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s ENNReal.ofNat_ne_top)
    (reToRealBesselCLM (E := E) s).continuous

/-- `BesselPotentialSpace.inclusion` preserves `IsRealBesselPotential`. -/
theorem isRealBesselPotential_inclusion {r s : ℝ} (h : r ≤ s) {u : H^{s}(E, ℂ)}
    (hu : IsRealBesselPotential u) :
    IsRealBesselPotential (BesselPotentialSpace.inclusion h u) := by
  rw [isRealBesselPotential_iff_toDistr_im_eq_zero] at hu ⊢
  intro φ hφ; rw [BesselPotentialSpace.toDistr_inclusion]; exact hu φ hφ

/-- Contractive continuous real-linear inclusion
$H^s_{\mathbb{R}}(E) \hookrightarrow H^r_{\mathbb{R}}(E)$ for $r \le s$. -/
def realBesselInclusionCLM {r s : ℝ} (h : r ≤ s) :
    RealBesselSpace E s →L[ℝ] RealBesselSpace E r :=
  (((BesselPotentialSpace.inclusion h).restrictScalars ℝ).comp
    (realBesselSubmodule E s).subtypeL).codRestrict (realBesselSubmodule E r)
    fun u ↦ isRealBesselPotential_inclusion h u.property

/-- Underlying complex element of `ProbabilityTheory.realBesselInclusionCLM`. -/
@[simp, grind =]
theorem val_realBesselInclusionCLM {r s : ℝ} (h : r ≤ s) (u : RealBesselSpace E s) :
    (realBesselInclusionCLM h u).val = BesselPotentialSpace.inclusion h u.val := by rfl

/-- `realBesselInclusionCLM` preserves the underlying tempered distribution. -/
@[grind =]
theorem toDistr_val_realBesselInclusionCLM {r s : ℝ} (h : r ≤ s) (u : RealBesselSpace E s) :
    (realBesselInclusionCLM h u).val.toDistr = u.val.toDistr := by
  rw [val_realBesselInclusionCLM, BesselPotentialSpace.toDistr_inclusion]

/-- `realBesselInclusionCLM` is pointwise contractive: $\|u\|_{H^r} \le \|u\|_{H^s}$. -/
theorem norm_realBesselInclusionCLM_apply_le {r s : ℝ} (h : r ≤ s) (u : RealBesselSpace E s) :
    ‖realBesselInclusionCLM h u‖ ≤ ‖u‖ := by
  simpa only [realBesselSpace_norm_eq, val_realBesselInclusionCLM] using
    BesselPotentialSpace.norm_inclusion_apply_le h u.val

/-- `realBesselInclusionCLM` has operator norm at most $1$. -/
theorem norm_realBesselInclusionCLM_le {r s : ℝ} (h : r ≤ s) :
    ‖realBesselInclusionCLM (E := E) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_realBesselInclusionCLM_apply_le h u

/-- `realBesselInclusionCLM` is injective for every $r \le s$. -/
theorem injective_realBesselInclusionCLM {r s : ℝ} (h : r ≤ s) :
    Function.Injective (realBesselInclusionCLM (E := E) h) := fun _ _ huv ↦ by
  apply Subtype.ext; apply BesselPotentialSpace.ext
  simpa only [toDistr_val_realBesselInclusionCLM] using
    congrArg (fun w : RealBesselSpace E r ↦ w.val.toDistr) huv

/-- On real Schwartz functions, `realBesselInclusionCLM` is the identity. -/
@[simp, grind =]
theorem realBesselInclusionCLM_realSchwartz {r s : ℝ} (h : r ≤ s) (φ : 𝓢(E, ℝ)) :
    realBesselInclusionCLM h (realSchwartzToRealBesselCLM s φ) =
      realSchwartzToRealBesselCLM r φ := by
  apply Subtype.ext; apply BesselPotentialSpace.ext; simp

/-- `realBesselInclusionCLM` has dense range for every $r \le s$. -/
theorem denseRange_realBesselInclusionCLM {r s : ℝ} (h : r ≤ s) :
    DenseRange (realBesselInclusionCLM (E := E) h) := by
  have hcomp : realBesselInclusionCLM (E := E) h ∘ realSchwartzToRealBesselCLM (E := E) s =
      realSchwartzToRealBesselCLM (E := E) r :=
    funext (realBesselInclusionCLM_realSchwartz h)
  exact DenseRange.of_comp (hcomp ▸ denseRange_realSchwartzToRealBesselCLM (E := E) r)

/-- The inclusion of $H^s_{\mathbb{R}}(E)$ into itself is the identity map. -/
@[simp]
theorem realBesselInclusionCLM_self {s : ℝ} :
    realBesselInclusionCLM (E := E) (le_refl s) =
      ContinuousLinearMap.id ℝ (RealBesselSpace E s) := by ext u; simp

/-- Inclusions between real Bessel-potential spaces compose. -/
@[simp]
theorem realBesselInclusionCLM_comp {t r s : ℝ} (h₁ : r ≤ s) (h₂ : t ≤ r) :
    (realBesselInclusionCLM (E := E) h₂).comp (realBesselInclusionCLM h₁) =
      realBesselInclusionCLM (h₂.trans h₁) := by ext u; simp

/-- Canonical contractive Gelfand pivot embedding
$H^s_{\mathbb{R}}(E) \hookrightarrow L^2(E; \mathbb{R})$ for $s \ge 0$. -/
def realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s) :
    RealBesselSpace E s →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (realBesselToLpLIE E 0).toLinearIsometry.toContinuousLinearMap.comp (realBesselInclusionCLM hs)

/-- Definitional formula for `ProbabilityTheory.realBesselToL2CLM`. -/
theorem realBesselToL2CLM_def {s : ℝ} (hs : 0 ≤ s) :
    realBesselToL2CLM (E := E) hs =
      (realBesselToLpLIE E 0).toLinearIsometry.toContinuousLinearMap.comp
        (realBesselInclusionCLM hs) := by rfl

/-- Evaluation of `ProbabilityTheory.realBesselToL2CLM`. -/
@[simp, grind =]
theorem realBesselToL2CLM_apply {s : ℝ} (hs : 0 ≤ s) (u : RealBesselSpace E s) :
    realBesselToL2CLM hs u = realBesselToLpLIE E 0 (realBesselInclusionCLM hs u) := by rfl

/-- The Gelfand pivot embedding `realBesselToL2CLM` is injective. -/
theorem injective_realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (realBesselToL2CLM (E := E) hs) :=
  (realBesselToLpLIE E 0).injective.comp (injective_realBesselInclusionCLM hs)

/-- The Gelfand pivot embedding `realBesselToL2CLM` has dense range. -/
theorem denseRange_realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (realBesselToL2CLM (E := E) hs) :=
  (realBesselToLpLIE E 0).surjective.denseRange.comp
    (denseRange_realBesselInclusionCLM hs) (realBesselToLpLIE E 0).continuous

/-- The Gelfand pivot embedding `realBesselToL2CLM` is contractive ($\|\cdot\| \le 1$). -/
theorem norm_realBesselToL2CLM_le {s : ℝ} (hs : 0 ≤ s) :
    ‖realBesselToL2CLM (E := E) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, realBesselToL2CLM_apply, LinearIsometryEquiv.norm_map]
    exact norm_realBesselInclusionCLM_apply_le hs u

/-- The tempered distribution of the complexified $L^2$ image under `realBesselToL2CLM` coincides
with `u.val.toDistr`. -/
theorem toDistr_ofReal_realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s) (u : RealBesselSpace E s) :
    ((Complex.ofRealCLM.compLp (realBesselToL2CLM hs u) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.val.toDistr := by
  have hEq : Complex.ofRealCLM.compLp (realBesselToL2CLM hs u) =
      (realBesselInclusionCLM hs u).val.toLp := by
    have hsym := congrArg (fun w : RealBesselSpace E 0 ↦ w.val.toLp)
      ((realBesselToLpLIE E 0).symm_apply_apply (realBesselInclusionCLM hs u))
    rw [realBesselToL2CLM_apply, ← hsym, realBesselToLpLIE_symm_val, toLp_symm_eq]
  rw [hEq, ← (realBesselInclusionCLM hs u).val.bessel_toDistr_eq_toLp, besselPotential_zero,
    ContinuousLinearMap.id_apply, toDistr_val_realBesselInclusionCLM]

/-! ### Isometric Hilbert duality $H^{-s}_{\mathbb{R}}(E) \simeq (H^s_{\mathbb{R}}(E))^*$ -/

/-- Continuous real bilinear pairing $H^s_{\mathbb{R}}(E) \times H^{-s}_{\mathbb{R}}(E) \to
\mathbb{R}$, sending $(u, w)$ to $\int_E (J^s_{\mathbb{R}} u)(x)(J^{-s}_{\mathbb{R}} w)(x)\,dx$. -/
def realBesselPairing (s : ℝ) :
    RealBesselSpace E s →L[ℝ] RealBesselSpace E (-s) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E) 2 2).bilinearComp
    (realBesselToLpLIE E s).toLinearIsometry.toContinuousLinearMap
    (realBesselToLpLIE E (-s)).toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `ProbabilityTheory.realBesselPairing`. -/
theorem realBesselPairing_def (s : ℝ) :
    realBesselPairing (E := E) s =
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E) 2 2).bilinearComp
        (realBesselToLpLIE E s).toLinearIsometry.toContinuousLinearMap
        (realBesselToLpLIE E (-s)).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Integral formula for `ProbabilityTheory.realBesselPairing`. -/
theorem realBesselPairing_apply (s : ℝ) (u : RealBesselSpace E s)
    (w : RealBesselSpace E (-s)) :
    realBesselPairing s u w =
      ∫ x : E, (realBesselToLpLIE E s u) x * (realBesselToLpLIE E (-s) w) x := by
  simp [realBesselPairing, ContinuousLinearMap.lpPairing_eq_integral]

/-- `realBesselPairing` equals the $L^2(E; \mathbb{R})$ inner product of the Bessel-potential
representatives. -/
theorem realBesselPairing_eq_inner (s : ℝ) (u : RealBesselSpace E s)
    (w : RealBesselSpace E (-s)) :
    realBesselPairing s u w = ⟪realBesselToLpLIE E (-s) w, realBesselToLpLIE E s u⟫_ℝ := by
  rw [realBesselPairing_apply, L2.inner_def]; rfl

/-- On real Schwartz functions, `realBesselPairing` equals $\int_E \varphi(x)\psi(x)\,dx$. -/
@[simp]
theorem realBesselPairing_realSchwartz (s : ℝ) (φ ψ : 𝓢(E, ℝ)) :
    realBesselPairing s (realSchwartzToRealBesselCLM s φ)
      (realSchwartzToRealBesselCLM (-s) ψ) = ∫ x : E, φ x * ψ x := by
  let φc : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
  let ψc : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have hC := (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing_toBesselPotentialSpaceCLM
    (p := 2) (q := 2) s φc ψc
  rw [ContinuousLinearMap.besselPotentialPairing_apply] at hC
  have hre : (∫ x : E, (realSchwartzToRealBesselCLM s φ).val.toLp x *
      (realSchwartzToRealBesselCLM (-s) ψ).val.toLp x).re = (∫ x : E, φc x * ψc x).re := by
    simpa only [realSchwartzToRealBesselCLM_def, ContinuousLinearMap.mul_apply'] using
      congrArg Complex.re hC
  have hInt1 : Integrable (fun x : E ↦ (realSchwartzToRealBesselCLM s φ).val.toLp x *
      (realSchwartzToRealBesselCLM (-s) ψ).val.toLp x) (volume : Measure E) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hInt2 : Integrable (fun x : E ↦ φc x * ψc x) (volume : Measure E) :=
    (φc.memLp 2 two_ne_zero volume).integrable_mul (ψc.memLp 2 two_ne_zero volume)
  have hL : (∫ x : E, (realSchwartzToRealBesselCLM s φ).val.toLp x *
      (realSchwartzToRealBesselCLM (-s) ψ).val.toLp x).re =
      realBesselPairing s (realSchwartzToRealBesselCLM s φ)
        (realSchwartzToRealBesselCLM (-s) ψ) := by
    change Complex.reCLM (∫ x : E, _) = _
    rw [← Complex.reCLM.integral_comp_comm hInt1, realBesselPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLp (realSchwartzToRealBesselCLM s φ).val.toLp,
      Complex.reCLM.coeFn_compLp (realSchwartzToRealBesselCLM (-s) ψ).val.toLp,
      (realSchwartzToRealBesselCLM s φ).property, (realSchwartzToRealBesselCLM (-s) ψ).property]
      with x h1 h2 him1 him2
    change ((realSchwartzToRealBesselCLM s φ).val.toLp x *
        (realSchwartzToRealBesselCLM (-s) ψ).val.toLp x).re = _
    rw [Complex.mul_re, him1, him2, mul_zero, sub_zero, realBesselToLpLIE_apply,
      realBesselToLpLIE_apply, h1, h2]; rfl
  have hR : (∫ x : E, φc x * ψc x).re = ∫ x : E, φ x * ψ x := by
    change Complex.reCLM (∫ x : E, _) = _
    rw [← Complex.reCLM.integral_comp_comm hInt2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [φc, ψc])
  rw [← hL, hre, hR]

variable (E) in
/-- Isometric real linear duality $H^{-s}_{\mathbb{R}}(E) \simeq_{\mathrm{li}}
(H^s_{\mathbb{R}}(E))^*$ induced by `ProbabilityTheory.realBesselPairing`. -/
def realBesselDualEquiv (s : ℝ) :
    RealBesselSpace E (-s) ≃ₗᵢ[ℝ] StrongDual ℝ (RealBesselSpace E s) :=
  ((realBesselToLpLIE E (-s)).trans (realBesselToLpLIE E s).symm).trans
    (InnerProductSpace.toDual ℝ (RealBesselSpace E s))

variable (E) in
/-- Definitional formula for `ProbabilityTheory.realBesselDualEquiv`. -/
theorem realBesselDualEquiv_def (s : ℝ) :
    realBesselDualEquiv E s =
      ((realBesselToLpLIE E (-s)).trans (realBesselToLpLIE E s).symm).trans
        (InnerProductSpace.toDual ℝ (RealBesselSpace E s)) := by rfl

/-- Evaluation of `realBesselDualEquiv` coincides with `realBesselPairing`. -/
@[simp, grind =]
theorem realBesselDualEquiv_apply_apply (s : ℝ) (w : RealBesselSpace E (-s))
    (u : RealBesselSpace E s) :
    realBesselDualEquiv E s w u = realBesselPairing s u w := by
  simp only [realBesselDualEquiv, LinearIsometryEquiv.trans_apply]
  rw [InnerProductSpace.toDual_apply_apply, ← (realBesselToLpLIE E s).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, realBesselPairing_eq_inner]

/-- `realBesselDualEquiv` factors through `InnerProductSpace.toDual ℝ (Lp ℝ 2 volume)` and
`realBesselToLpLIE`. -/
theorem realBesselDualEquiv_eq_toDual_comp (s : ℝ) (w : RealBesselSpace E (-s)) :
    realBesselDualEquiv E s w =
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E))
        (realBesselToLpLIE E (-s) w)).comp
        (realBesselToLpLIE E s).toLinearIsometry.toContinuousLinearMap := by
  ext u; simp [realBesselPairing_eq_inner]

/-! ### Supercritical Sobolev–Morrey embedding into $C_0(E, \mathbb{R})$ -/

private lemma memSobolev_ofReal_realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s)
    (u : RealBesselSpace E s) :
    MemSobolev s 2 ((Complex.ofRealCLM.compLp (realBesselToL2CLM hs u) :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  rw [toDistr_ofReal_realBesselToL2CLM hs u]; exact u.val.memSobolev_toDistr

private lemma exists_zeroAtInfty_ae_eq_realBesselToL2CLM {s : ℝ}
    (hs : Module.finrank ℝ E < 2 * s) (u : RealBesselSpace E s) :
    ∃ g : C₀(E, ℝ),
      (realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u :
        E → ℝ) =ᵐ[volume] g := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨g, hg⟩ :=
    (memSobolev_ofReal_realBesselToL2CLM hs0 u).exists_zeroAtInftyContinuousMap_ae_eq hs
  refine ⟨⟨⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩, by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp g.zero_at_infty'⟩, ?_⟩
  filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp (realBesselToL2CLM hs0 u)] with x hgx hx
  have h1 : ((realBesselToL2CLM hs0 u x : ℝ) : ℂ) = g x := by
    rw [← Complex.ofRealCLM_apply, ← hx]; exact hgx
  simpa using congrArg Complex.re h1

private lemma eq_of_ae_eq_realBesselToL2CLM {s : ℝ} (hs : 0 ≤ s) {u : RealBesselSpace E s}
    {g₁ g₂ : C₀(E, ℝ)}
    (h₁ : (realBesselToL2CLM hs u : E → ℝ) =ᵐ[volume] g₁)
    (h₂ : (realBesselToL2CLM hs u : E → ℝ) =ᵐ[volume] g₂) : g₁ = g₂ :=
  ZeroAtInftyContinuousMap.ext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure E) g₁.continuous g₂.continuous).mp (h₁.symm.trans h₂)

/-- Supercritical Sobolev–Morrey continuous linear embedding
$H^s_{\mathbb{R}}(E) \hookrightarrow C_0(E, \mathbb{R})$ for $2s > \dim_{\mathbb{R}} E$. -/
def realBesselToZeroAtInftyCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    RealBesselSpace E s →L[ℝ] C₀(E, ℝ) :=
  let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  let hC := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := ℂ) hs
  let f : RealBesselSpace E s →ₗ[ℝ] C₀(E, ℝ) :=
    { toFun u := (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs u).choose
      map_add' u v := by
        refine eq_of_ae_eq_realBesselToL2CLM hs0
          (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs (u + v)).choose_spec ?_
        filter_upwards [(exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs u).choose_spec,
          (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs v).choose_spec,
          Lp.coeFn_add (realBesselToL2CLM hs0 u) (realBesselToL2CLM hs0 v)] with x hu hv hadd
        rw [map_add, hadd, Pi.add_apply, hu, hv]; rfl
      map_smul' c u := by
        refine eq_of_ae_eq_realBesselToL2CLM hs0
          (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs (c • u)).choose_spec ?_
        filter_upwards [(exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs u).choose_spec,
          Lp.coeFn_smul c (realBesselToL2CLM hs0 u)] with x hu hsmul
        rw [map_smul, hsmul, Pi.smul_apply, hu, RingHom.id_apply]; rfl }
  LinearMap.mkContinuous f hC.choose fun u ↦ by
    have hu_mem := memSobolev_ofReal_realBesselToL2CLM hs0 u
    have hnorm : ‖hu_mem.toBesselPotentialSpace‖ = ‖u‖ := by
      have heq : hu_mem.toBesselPotentialSpace = u.val := BesselPotentialSpace.ext
        (hu_mem.toBesselPotentialSpace_toDistr.trans (toDistr_ofReal_realBesselToL2CLM hs0 u))
      rw [heq, realBesselSpace_norm_eq]
    have hae : ∀ᵐ x ∂(volume : Measure E), ‖f u x‖ ≤ hC.choose * ‖u‖ := by
      filter_upwards [hC.choose_spec.2 hu_mem,
        Complex.ofRealCLM.coeFn_compLp (realBesselToL2CLM hs0 u),
        (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs u).choose_spec] with x hle hof hrep
      rw [hnorm] at hle
      have hval : ‖(realBesselToL2CLM hs0 u x : ℂ)‖ = ‖f u x‖ := by
        rw [Complex.norm_real]; exact congrArg norm hrep
      simpa only [hof, Complex.ofRealCLM_apply, hval] using hle
    have hpt : ∀ x : E, ‖f u x‖ ≤ hC.choose * ‖u‖ := by
      have hopen : IsOpen {x : E | hC.choose * ‖u‖ < ‖f u x‖} :=
        isOpen_lt continuous_const (f u).continuous.norm
      have hzero : volume {x : E | hC.choose * ‖u‖ < ‖f u x‖} = 0 := by
        rw [ae_iff] at hae; simpa only [not_le] using hae
      have hempty := (hopen.measure_eq_zero_iff (volume : Measure E)).mp hzero
      intro x; by_contra hlt; push Not at hlt
      exact Set.notMem_empty x (hempty ▸ hlt)
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (mul_nonneg hC.choose_spec.1 (norm_nonneg u))]
    exact hpt

/-- `realBesselToZeroAtInftyCLM` agrees a.e. with the $L^2$ image `realBesselToL2CLM`. -/
theorem realBesselToZeroAtInftyCLM_ae_eq {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u : RealBesselSpace E s) :
    (realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u :
      E → ℝ) =ᵐ[volume] realBesselToZeroAtInftyCLM hs u :=
  (exists_zeroAtInfty_ae_eq_realBesselToL2CLM hs u).choose_spec

/-- Uniqueness of the $C_0(E, \mathbb{R})$ representative of `realBesselToL2CLM`. -/
theorem eq_realBesselToZeroAtInftyCLM_of_ae_eq {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    {u : RealBesselSpace E s} {g : C₀(E, ℝ)}
    (hg : (realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u :
      E → ℝ) =ᵐ[volume] g) :
    g = realBesselToZeroAtInftyCLM hs u :=
  eq_of_ae_eq_realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) hg
    (realBesselToZeroAtInftyCLM_ae_eq hs u)

/-- Characterization of `realBesselToZeroAtInftyCLM` as the unique $C_0$ representative. -/
theorem realBesselToZeroAtInftyCLM_eq_iff {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u : RealBesselSpace E s) (g : C₀(E, ℝ)) :
    realBesselToZeroAtInftyCLM hs u = g ↔
      (realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u :
        E → ℝ) =ᵐ[volume] g :=
  ⟨fun h ↦ h ▸ realBesselToZeroAtInftyCLM_ae_eq hs u,
    fun h ↦ (eq_realBesselToZeroAtInftyCLM_of_ae_eq hs h).symm⟩

/-- `realBesselToZeroAtInftyCLM` is injective for $2s > \dim_{\mathbb{R}} E$. -/
theorem injective_realBesselToZeroAtInftyCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    Function.Injective (realBesselToZeroAtInftyCLM (E := E) hs) := by
  intro u v huv
  apply injective_realBesselToL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
  ext1
  filter_upwards [realBesselToZeroAtInftyCLM_ae_eq hs u,
    realBesselToZeroAtInftyCLM_ae_eq hs v] with x hu hv
  rw [hu, hv, huv]

/-- Explicit uniform Sobolev–Morrey norm bound for `realBesselToZeroAtInftyCLM`. -/
theorem exists_norm_realBesselToZeroAtInftyCLM_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C ≥ 0, ∀ u : RealBesselSpace E s, ‖realBesselToZeroAtInftyCLM hs u‖ ≤ C * ‖u‖ :=
  ⟨‖realBesselToZeroAtInftyCLM (E := E) hs‖, norm_nonneg _,
    fun u ↦ (realBesselToZeroAtInftyCLM hs).le_opNorm u⟩

/-- On a real Schwartz function $\varphi \in \mathcal{S}(E, \mathbb{R})$,
`realBesselToZeroAtInftyCLM` recovers $\varphi$ pointwise. -/
@[simp]
theorem realBesselToZeroAtInftyCLM_realSchwartz {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (φ : 𝓢(E, ℝ)) :
    realBesselToZeroAtInftyCLM hs (realSchwartzToRealBesselCLM s φ) = φ.toZeroAtInfty := by
  rw [realBesselToZeroAtInftyCLM_eq_iff, realBesselToL2CLM_apply,
    realBesselInclusionCLM_realSchwartz, realBesselToLpLIE_apply,
    realSchwartzToRealBesselCLM_def, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  filter_upwards [Complex.reCLM.coeFn_compLp
      ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ).toLp 2),
    SchwartzMap.coeFn_toLp (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
      (p := 2) two_ne_zero volume]
    with x h1 h2
  rw [h1, h2]; simp

end RealBessel

section Witnesses

/-- Domain-authentic positive witness on $\mathbb{R}$ at $s = 1$: an explicit smooth bump function
embedded via `realSchwartzToRealBesselCLM` gives a nonzero element of `RealBesselSpace ℝ 1` whose
$C_0(\mathbb{R}, \mathbb{R})$ representative is nonzero. -/
theorem exists_nontrivial_realBesselSpace :
    ∃ u : RealBesselSpace ℝ 1, u ≠ 0 ∧
      realBesselToZeroAtInftyCLM
        (by simp [Module.finrank_self] : (Module.finrank ℝ ℝ : ℝ) < 2 * 1) u ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓢(ℝ, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let hs : (Module.finrank ℝ ℝ : ℝ) < 2 * 1 := by simp [Module.finrank_self]
  have hne : realBesselToZeroAtInftyCLM hs (realSchwartzToRealBesselCLM 1 φ) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : C₀(ℝ, ℝ) ↦ f 0) h0
    rw [realBesselToZeroAtInftyCLM_realSchwartz] at hval
    have h1 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [h1] at hval
  exact ⟨realSchwartzToRealBesselCLM 1 φ, fun h0 ↦ hne (by rw [h0, map_zero]), hne⟩

/-- Domain-authentic negative witness on $\mathbb{R}$: multiplying a nonzero element of
`RealBesselSpace ℝ s` by $i \in \mathbb{C}$ yields an element of $H^s(\mathbb{R}, \mathbb{C})$
failing `IsRealBesselPotential`. -/
theorem exists_not_isRealBesselPotential (s : ℝ) :
    ∃ u : H^{s}(ℝ, ℂ), ¬ IsRealBesselPotential u := by
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : RealBesselSpace ℝ s)
  refine ⟨Complex.I • v.val, fun hIv ↦ hv_ne ?_⟩
  apply Subtype.ext; apply BesselPotentialSpace.injective_toLp ℝ ℂ s 2; ext1
  filter_upwards [v.property, hIv, Lp.coeFn_smul Complex.I v.val.toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hvim hIvim hsm hz
  have h2 : ((Complex.I • v.val).toLp x).im = 0 := hIvim
  rw [BesselPotentialSpace.toLp_smul, hsm, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h2
  rw [Submodule.coe_zero, BesselPotentialSpace.toLp_zero, hz]
  exact Complex.ext h2 hvim

end Witnesses

end ProbabilityTheory
