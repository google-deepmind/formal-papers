module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Elliptic.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Elliptic.Ramification
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.Meromorphic.Order

/-!
# The Weight-2 Form $j'$ and Canonical-Twist Divisor $D_{2k}$ on $X_0(N)$

Constructs the weight-$2$ meromorphic differential form `PaperLib.ModularForm.jDerivX0`
($j'(\tau) = dj/d\tau$ on $\mathbb{H}$) together with its cusp-coordinate expansion
`PaperLib.ModularForm.jDerivCuspH` at $\infty$, establishes its vanishing orders at
$\tau \in \mathbb{H}$ and $q = 0$, and defines the canonical-twist divisor
`PaperLib.ModularForm.cuspDivisorX0` ($D_{2k}$) on $\mathcal{M}(X_0(N)) / \mathbb{C}$ under
standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.jDerivX0`, `PaperLib.ModularForm.jDerivCuspH`: the complex derivative
  $j'(\tau) = \frac{d}{d\tau} j(\tau)$ on $\mathbb{H}$ and its local $q$-expansion at $\infty$.
* `PaperLib.ModularForm.cuspSetX0`, `PaperLib.ModularForm.cuspDivisorX0`: the finite cusp locus on
  $X_0(N)$ and the canonical-twist divisor $D_{2k}$ on $\mathcal{M}(X_0(N)) / \mathbb{C}$.

## Main results

* `PaperLib.ModularForm.mdifferentiable_jDerivX0`, `PaperLib.ModularForm.jDerivX0_slash`,
  `PaperLib.ModularForm.jDerivX0_smul_eq`, `PaperLib.ModularForm.jDerivX0_zpow_smul_eq`,
  `PaperLib.ModularForm.meromorphicOrderAt_jDerivX0_eq`,
  `PaperLib.ModularForm.jDerivX0_ne_zero_eventually`,
  `PaperLib.ModularForm.jDerivX0_ne_zero_of_orbit_ne`: holomorphy, weight-$2$ slash invariance,
  and order-of-vanishing formula for $j'$.
* `PaperLib.ModularForm.meromorphicAt_jDerivCuspH_zero`,
  `PaperLib.ModularForm.meromorphicOrderAt_jDerivCuspH_zero`,
  `PaperLib.ModularForm.jDerivX0_eventuallyEq_jDerivCuspH_atImInfty`: local $q$-coordinate expansion
  of $j'$ at $\infty$ with meromorphic order $-1$.
* `PaperLib.ModularForm.finite_cuspSetX0`, `PaperLib.ModularForm.cuspDivisorX0_one`,
  `PaperLib.ModularForm.coeff_cuspDivisorX0_ofCusp_eq`,
  `PaperLib.ModularForm.coeff_cuspDivisorX0_ofQuotient`,
  `PaperLib.ModularForm.interior_order_iff_neg_coeff_le`: agreement of $D_2$ with
  `TauCeti.weilDifferentialDivisor (Cotr dt)` and exact cusp and interior valuation identities.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PaperLib.ModularCurve Set Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Fuchsian TauCeti.ModularGroup TauCeti.RiemannSurface
  UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups ModularForm PaperLib.ModularCurve Pointwise Topology

namespace PaperLib.ModularForm

/-! ### 1. The weight-$2$ meromorphic differential form $j'$ -/

/-- The complex derivative $j'(\tau) = \frac{d}{d\tau} j(\tau)$ on $\mathbb{H}$. -/
def jDerivX0 (τ : ℍ) : ℂ :=
  deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

theorem jDerivX0_def (τ : ℍ) :
    jDerivX0 τ = deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  unfold jDerivX0; rfl

private lemma jDerivX0_comp_ofComplex_eventuallyEq (τ : ℍ) :
    (jDerivX0 ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) := by
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  simp only [Function.comp_apply, jDerivX0, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.coe_mk]

/-- Holomorphy of $j'$ on the upper half-plane $\mathbb{H}$. -/
theorem mdifferentiable_jDerivX0 : MDiff jDerivX0 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have han : AnalyticOnNhd ℂ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | 0 < z.im} := fun w hw ↦
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable hw
  intro w hw
  have hd : AnalyticAt ℂ (deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) w :=
    (han w hw).deriv
  have heq : (jDerivX0 ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 w]
      deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with z hz
    simp only [Function.comp_apply, jDerivX0, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.coe_mk]
  exact (hd.differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Weight-$2$ slash invariance of $j'$ under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem jDerivX0_slash (γ : SL(2, ℤ)) : jDerivX0 ∣[(2 : ℤ)] γ = jDerivX0 := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  let φ : ℂ → ℂ := fun w : ℂ ↦ (((γ : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hφ : HasStrictDerivAt φ (Matrix.ProjectiveSpecialLinearGroup.smulDeriv (γ : PSL(2, ℝ)) τ)
      (τ : ℂ) :=
    Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul (γ : PSL(2, ℝ)) τ
  have hj : HasDerivAt (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (jDerivX0 (γ • τ))
      (φ (τ : ℂ)) := by
    have hγτ : φ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
      simp [φ, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.pslMk_smul]
    rw [hγτ]
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable (γ • τ).im_pos).differentiableAt.hasDerivAt
  have hcomp := hj.comp (τ : ℂ) hφ.hasDerivAt
  have heq : ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) ∘ φ) =ᶠ[𝓝 (τ : ℂ)]
      (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [Function.comp_apply, φ]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (UpperHalfPlane.im_pos _)]
    change TauCeti.ModularForm.j ((γ : PSL(2, ℝ)) • UpperHalfPlane.ofComplex w) = _
    rw [UpperHalfPlane.pslMk_smul]
    exact TauCeti.ModularForm.j_smul γ (UpperHalfPlane.ofComplex w)
  have hderiv := (hcomp.congr_of_eventuallyEq heq.symm).deriv
  have hjderiv_eq : deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      jDerivX0 τ := rfl
  rw [hjderiv_eq, Matrix.SpecialLinearGroup.smulDeriv_coe] at hderiv
  have hmap : toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) = mapGL ℝ γ := by
    ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [hmap, _root_.zpow_neg, zpow_two]
  have hderiv' : jDerivX0 τ = jDerivX0 (γ • τ) * (denom (mapGL ℝ γ) (τ : ℂ) ^ 2)⁻¹ := hderiv
  rw [hderiv']
  ring

/-- Automorphy transformation formula for $j'(\gamma \cdot \tau)$
($\gamma \in \mathrm{SL}_2(\mathbb{Z})$). -/
theorem jDerivX0_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    jDerivX0 (γ • τ) = denom (mapGL ℝ γ) (τ : ℂ) ^ 2 * jDerivX0 τ := by
  have h := congrFun (jDerivX0_slash γ) τ
  rw [ModularForm.SL_slash_apply] at h
  have hmap : toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) = mapGL ℝ γ := by
    ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hden : denom (mapGL ℝ γ) (τ : ℂ) ≠ 0 := denom_ne_zero (mapGL ℝ γ) τ
  have h1 : jDerivX0 (γ • τ) * (denom (mapGL ℝ γ) (τ : ℂ) ^ 2)⁻¹ = jDerivX0 τ := by
    simpa [hmap, _root_.zpow_neg, zpow_two] using h
  calc jDerivX0 (γ • τ)
      = jDerivX0 (γ • τ) * (denom (mapGL ℝ γ) (τ : ℂ) ^ 2)⁻¹ *
          denom (mapGL ℝ γ) (τ : ℂ) ^ 2 := by field_simp [hden]
    _ = jDerivX0 τ * denom (mapGL ℝ γ) (τ : ℂ) ^ 2 := by rw [h1]
    _ = denom (mapGL ℝ γ) (τ : ℂ) ^ 2 * jDerivX0 τ := mul_comm _ _

/-- Automorphy transformation formula for $j'(\gamma \cdot \tau)^k$. -/
theorem jDerivX0_zpow_smul_eq (γ : SL(2, ℤ)) (k : ℕ) (τ : ℍ) :
    jDerivX0 (γ • τ) ^ k = denom (mapGL ℝ γ) (τ : ℂ) ^ (2 * (k : ℤ)) * jDerivX0 τ ^ k := by
  rw [jDerivX0_smul_eq, mul_pow, ← pow_mul, ← zpow_natCast]
  congr 1

private lemma meromorphicOrderAt_jDerivX0_ρ :
    _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (UpperHalfPlane.ρ : ℂ) =
      (2 : ℤ) := by
  rw [_root_.meromorphicOrderAt_congr
      ((jDerivX0_comp_ofComplex_eventuallyEq UpperHalfPlane.ρ).filter_mono nhdsWithin_le_nhds)]
  have h3 : _root_.meromorphicOrderAt (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)
      (UpperHalfPlane.ρ : ℂ) = ((3 : ℤ) : WithTop ℤ) := by
    rw [(TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable UpperHalfPlane.ρ.im_pos).meromorphicOrderAt_eq,
      TauCeti.ModularForm.analyticOrderAt_j_comp_ofComplex_ρ]
    rfl
  exact _root_.meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h3

private lemma meromorphicOrderAt_jDerivX0_I :
    _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (UpperHalfPlane.I : ℂ) =
      (1 : ℤ) := by
  rw [_root_.meromorphicOrderAt_congr
      ((jDerivX0_comp_ofComplex_eventuallyEq UpperHalfPlane.I).filter_mono nhdsWithin_le_nhds)]
  have hd : deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) =
      deriv ((TauCeti.ModularForm.j - 1728) ∘ UpperHalfPlane.ofComplex) := by
    funext w
    have hfun : ((TauCeti.ModularForm.j - 1728) ∘ UpperHalfPlane.ofComplex) =
        fun z ↦ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) z - 1728 := rfl
    rw [hfun, deriv_sub_const]
  rw [hd]
  have h2 : _root_.meromorphicOrderAt ((TauCeti.ModularForm.j - 1728) ∘ UpperHalfPlane.ofComplex)
      (UpperHalfPlane.I : ℂ) = ((2 : ℤ) : WithTop ℤ) := by
    have han : AnalyticAt ℂ ((TauCeti.ModularForm.j - 1728) ∘ UpperHalfPlane.ofComplex)
        (UpperHalfPlane.I : ℂ) :=
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
        TauCeti.ModularForm.j_mdifferentiable UpperHalfPlane.I.im_pos).sub analyticAt_const
    rw [han.meromorphicOrderAt_eq, UpperHalfPlane.coe_I,
      TauCeti.ModularForm.analyticOrderAt_j_sub_1728_comp_ofComplex_I]
    rfl
  exact _root_.meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h2

/-- Non-vanishing of $j'(\tau)$ away from the $\mathrm{SL}_2(\mathbb{Z})$-orbits of $i$ and
$\rho$. -/
theorem jDerivX0_ne_zero_of_orbit_ne {τ : ℍ}
    (hI : (Quotient.mk'' τ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' UpperHalfPlane.I)
    (hρ : (Quotient.mk'' τ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' UpperHalfPlane.ρ) :
    jDerivX0 τ ≠ 0 := by
  let f : ℍ → OnePoint ℂ := fun z ↦ (TauCeti.ModularForm.j z : OnePoint ℂ)
  have hf_eq : f = (jSphere ∘ ofQuotient) ∘ Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) := by
    funext z; simp [f, jSphere_ofQuotient]
  have hmult_quot : localMultiplicity (Quotient.mk (orbitRel psl2zToPSL2R.range ℍ)) τ = 1 := by
    rw [Subgroup.localMultiplicity_quotientMk]
    have hbot := (TauCeti.ModularGroup.stabilizer_psl2zToPSL2RRange_eq_bot_iff τ).mpr ⟨?_, ?_⟩
    · simp [hbot]
    · rwa [ne_eq, quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq]
    · rwa [ne_eq, quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq]
  have hmult_j : localMultiplicity jSphere (ofQuotient (Quotient.mk _ τ)) = 1 := by
    have hpos : 0 < localMultiplicity jFiniteHolomorphicMap (ofQuotient (Quotient.mk _ τ)) :=
      localMultiplicity_pos _ _
    have hle : localMultiplicity jFiniteHolomorphicMap (ofQuotient (Quotient.mk _ τ)) ≤
        RiemannSurface.degree jFiniteHolomorphicMap :=
      localMultiplicity_le_degree _ _
    have hdeg : RiemannSurface.degree jSphere = 1 := degree_jSphere
    rw [coe_jFiniteHolomorphicMap] at hpos hle
    rw [hdeg] at hle
    omega
  have hmult_f : localMultiplicity f τ = 1 := by
    have hmd_js : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (jSphere ∘ ofQuotient) :=
      mdifferentiable_jSphere.comp mdifferentiable_ofQuotient
    rw [hf_eq, localMultiplicity_comp_of_eventually_mdifferentiableAt
        (.of_forall hmd_js) (.of_forall (mdifferentiable_quotientMk _)),
      ← TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient,
      hmult_j, hmult_quot, mul_one]
  have hnat : analyticOrderNatAt
      (fun w ↦ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w -
        TauCeti.ModularForm.j τ) (τ : ℂ) = 1 := by
    have hf_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦
      (OnePoint.mdifferentiableAt_coe_comp_iff (I := 𝓘(ℂ))
        (g := TauCeti.ModularForm.j)).mpr (TauCeti.ModularForm.j_mdifferentiable z)
    have hsrc : f τ ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.affineChart_source]
      exact OnePoint.coe_ne_infty _
    have ha := localMultiplicity_eq_analyticOrderNatAt (IsManifold.chart_mem_maximalAtlas τ)
      (IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl)))
      (mem_chart_source ℂ τ) hsrc (.of_forall hf_md)
    rw [hmult_f] at ha
    have hchart : chartAt ℂ τ τ = (τ : ℂ) := by simp
    have heq : (fun w ↦ OnePoint.affineChart (f ((chartAt ℂ τ).symm w)) -
        OnePoint.affineChart (f τ)) =ᶠ[𝓝 (τ : ℂ)]
        fun w ↦ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w -
          TauCeti.ModularForm.j τ := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      have hwt : w ∈ (chartAt ℂ τ).target := by simpa using hw
      have hsymm : (chartAt ℂ τ).symm w = UpperHalfPlane.ofComplex w := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, UpperHalfPlane.coe_mk]
        simpa using (chartAt ℂ τ).right_inv hwt
      simp only [hsymm, f, OnePoint.affineChart_coe, Function.comp_apply]
    rw [hchart, analyticOrderNatAt_congr heq] at ha
    exact ha.symm
  intro h0
  let h : ℂ → ℂ := fun w ↦ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w -
    TauCeti.ModularForm.j τ
  have han : AnalyticAt ℂ h (τ : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      TauCeti.ModularForm.j_mdifferentiable τ.im_pos).sub analyticAt_const
  have h1 : _root_.meromorphicOrderAt h (τ : ℂ) = (1 : ℤ) := by
    have hne_top : analyticOrderAt h (τ : ℂ) ≠ ⊤ := by
      intro htop
      rw [analyticOrderNatAt, htop, ENat.toNat_top] at hnat
      omega
    have ha1 : analyticOrderAt h (τ : ℂ) = 1 := by
      have := Nat.cast_analyticOrderNatAt hne_top
      rw [hnat] at this
      exact this.symm
    rw [han.meromorphicOrderAt_eq, ha1]
    rfl
  have hd0 : _root_.meromorphicOrderAt (deriv h) (τ : ℂ) = 0 :=
    _root_.meromorphicOrderAt_deriv_eq_sub_one (by norm_num) h1
  have hder_eq : deriv h = deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) := by
    funext w; exact deriv_sub_const _
  have hder0 : deriv h (τ : ℂ) = 0 := by rw [hder_eq]; exact h0
  have hpos : (0 : WithTop ℤ) < _root_.meromorphicOrderAt (deriv h) (τ : ℂ) := by
    rw [han.deriv.meromorphicOrderAt_eq]
    have hne0 : analyticOrderAt (deriv h) (τ : ℂ) ≠ 0 :=
      (han.deriv.analyticOrderAt_ne_zero).mpr hder0
    have hpos_nat : (0 : ℕ∞) < analyticOrderAt (deriv h) (τ : ℂ) := pos_iff_ne_zero.mpr hne0
    cases ho : analyticOrderAt (deriv h) (τ : ℂ) with
    | top => simp
    | coe n =>
      rw [ho] at hpos_nat
      have hn : 0 < n := by exact_mod_cast hpos_nat
      simp [hn]
  rw [hd0] at hpos
  exact lt_irrefl 0 hpos

private lemma det_mapGL_pos (γ : SL(2, ℤ)) : 0 < (mapGL ℝ γ).val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
  exact one_pos

private lemma meromorphicOrderAt_jDerivX0_sl_smul (γ : SL(2, ℤ)) (z₀ : ℍ) :
    _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) ((γ • z₀ : ℍ) : ℂ) =
      _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (z₀ : ℂ) := by
  have hsmul := UpperHalfPlane.meromorphicOrderAt_comp_smul (f := jDerivX0)
    (τ := z₀) (g := mapGL ℝ γ) (det_mapGL_pos γ)
  have hfun : (fun z ↦ jDerivX0 (mapGL ℝ γ • UpperHalfPlane.ofComplex z)) =ᶠ[𝓝[≠] (z₀ : ℂ)]
      ((fun z ↦ denom (mapGL ℝ γ) (UpperHalfPlane.ofComplex z : ℂ) ^ 2) *
        (jDerivX0 ∘ UpperHalfPlane.ofComplex)) := by
    filter_upwards [nhdsWithin_le_nhds
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos)] with z _
    have hcoe : mapGL ℝ γ • UpperHalfPlane.ofComplex z = γ • UpperHalfPlane.ofComplex z := rfl
    rw [hcoe, jDerivX0_smul_eq, Pi.mul_apply, Function.comp_apply]
  have hden_an : AnalyticAt ℂ (fun z ↦ denom (mapGL ℝ γ) (UpperHalfPlane.ofComplex z : ℂ) ^ 2)
      (z₀ : ℂ) := by
    have hden_eq : (fun z ↦ denom (mapGL ℝ γ) (UpperHalfPlane.ofComplex z : ℂ) ^ 2) =ᶠ[𝓝
        (z₀ : ℂ)] fun z ↦ denom (mapGL ℝ γ) z ^ 2 := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with z hz
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]
    exact (((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow 2).congr hden_eq.symm
  have hden_ne : denom (mapGL ℝ γ) (UpperHalfPlane.ofComplex (z₀ : ℂ) : ℂ) ^ 2 ≠ 0 := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact pow_ne_zero 2 (denom_ne_zero (mapGL ℝ γ) z₀)
  change _ = _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex)
    ((γ • z₀ : ℍ) : ℂ) at hsmul
  rw [← hsmul, _root_.meromorphicOrderAt_congr hfun,
    _root_.meromorphicOrderAt_mul_of_ne_zero hden_an hden_ne]

/-- Exact vanishing order of $j'$ at $\tau \in \mathbb{H}$:
$\mathrm{ord}_\tau(j') = |\mathrm{Stab}_{\mathrm{PSL}_2(\mathbb{Z})}(\tau)| - 1$. -/
theorem meromorphicOrderAt_jDerivX0_eq (τ : ℍ) :
    _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      ((Nat.card (stabilizer psl2zToPSL2R.range τ) : ℤ) - 1 : ℤ) := by
  by_cases hρ : (Quotient.mk'' τ : orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ
  · obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp (Quotient.exact' hρ)
    have hcard : Nat.card (stabilizer psl2zToPSL2R.range (γ • UpperHalfPlane.ρ)) = 3 := by
      have hmk : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) (γ • UpperHalfPlane.ρ) =
          Quotient.mk _ UpperHalfPlane.ρ :=
        (quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq).mpr (Quotient.sound' ⟨γ, rfl⟩)
      rw [← cardStabilizerOnOrbit_mk, Quotient.mk''_eq_mk, hmk, ← Quotient.mk''_eq_mk,
        cardStabilizerOnOrbit_mk, card_stabilizer_psl2zToPSL2RRange_ρ]
    rw [hcard, meromorphicOrderAt_jDerivX0_sl_smul, meromorphicOrderAt_jDerivX0_ρ]; norm_num
  · by_cases hI : (Quotient.mk'' τ : orbitRel.Quotient SL(2, ℤ) ℍ) =
        Quotient.mk'' UpperHalfPlane.I
    · obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp (Quotient.exact' hI)
      have hcard : Nat.card (stabilizer psl2zToPSL2R.range (γ • UpperHalfPlane.I)) = 2 := by
        have hmk : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) (γ • UpperHalfPlane.I) =
            Quotient.mk _ UpperHalfPlane.I :=
          (quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq).mpr (Quotient.sound' ⟨γ, rfl⟩)
        rw [← cardStabilizerOnOrbit_mk, Quotient.mk''_eq_mk, hmk, ← Quotient.mk''_eq_mk,
          cardStabilizerOnOrbit_mk, card_stabilizer_psl2zToPSL2RRange_I]
      rw [hcard, meromorphicOrderAt_jDerivX0_sl_smul, meromorphicOrderAt_jDerivX0_I]; norm_num
    · have hcard : Nat.card (stabilizer psl2zToPSL2R.range τ) = 1 := by
        rw [Subgroup.card_eq_one]
        exact (stabilizer_psl2zToPSL2RRange_eq_bot_iff τ).mpr
          ⟨fun h ↦ hI ((quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq).mp h),
            fun h ↦ hρ ((quotientMk_psl2zToPSL2RRange_eq_iff_quotientMk_sl_eq).mp h)⟩
      rw [hcard]
      have hne := jDerivX0_ne_zero_of_orbit_ne hI hρ
      have han := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_jDerivX0 τ.im_pos
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by
        simpa [UpperHalfPlane.ofComplex_apply] using hne)]; norm_num

private lemma meromorphicOrderAt_jDerivX0_ne_top (τ : ℍ) :
    _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ≠ ⊤ := by
  rw [meromorphicOrderAt_jDerivX0_eq]; exact WithTop.coe_ne_top

/-- On any punctured neighborhood of $\tau \in \mathbb{H}$, $j'$ is eventually nonzero. -/
theorem jDerivX0_ne_zero_eventually (τ : ℍ) :
    ∀ᶠ z in 𝓝[≠] τ, jDerivX0 z ≠ 0 := by
  have hm : _root_.MeromorphicAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (τ : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      mdifferentiable_jDerivX0 τ.im_pos).meromorphicAt
  have hord : _root_.meromorphicOrderAt (jDerivX0 ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ≠ ⊤ :=
    meromorphicOrderAt_jDerivX0_ne_top τ
  have hne := (_root_.meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hord
  have hev : ∀ᶠ z : ℍ in 𝓝[≠] τ, (z : ℂ) ≠ (τ : ℂ) :=
    eventually_nhdsWithin_iff.mpr (.of_forall fun z hz h ↦ hz (UpperHalfPlane.coe_injective h))
  have htend : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] τ) (𝓝[≠] (τ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨UpperHalfPlane.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hev⟩
  filter_upwards [htend.eventually hne] with z hz
  simpa [UpperHalfPlane.ofComplex_apply] using hz

/-- Local $q$-coordinate expansion of $j'$ at $\infty$:
$j'_\infty(q) = 2\pi i q\,\frac{dj_\infty}{dq}(q)$. -/
def jDerivCuspH (q : ℂ) : ℂ :=
  2 * Real.pi * Complex.I * q *
    deriv (Function.Periodic.cuspFunction 1 (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) q

@[simp]
theorem jDerivCuspH_zero : jDerivCuspH 0 = 0 := by
  simp [jDerivCuspH]

/-- Meromorphy of $j'_\infty$ at $q = 0$. -/
theorem meromorphicAt_jDerivCuspH_zero : _root_.MeromorphicAt jDerivCuspH 0 := by
  have hj : _root_.MeromorphicAt
      (Function.Periodic.cuspFunction 1 (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) 0 :=
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j
  have hlin : _root_.MeromorphicAt (fun q : ℂ ↦ 2 * Real.pi * Complex.I * q) 0 :=
    (analyticAt_const.mul analyticAt_id).meromorphicAt
  exact hlin.mul hj.deriv

/-- Exact meromorphic order $\mathrm{ord}_0(j'_\infty) = -1$ at $q = 0$. -/
theorem meromorphicOrderAt_jDerivCuspH_zero :
    _root_.meromorphicOrderAt jDerivCuspH 0 = (-1 : ℤ) := by
  have hj : _root_.MeromorphicAt
      (Function.Periodic.cuspFunction 1 (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) 0 :=
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j
  have hordj : _root_.meromorphicOrderAt
      (Function.Periodic.cuspFunction 1 (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) 0 =
      (-1 : ℤ) :=
    TauCeti.ModularForm.meromorphicOrderAt_cuspFunction_j
  have hderiv : _root_.meromorphicOrderAt
      (deriv (Function.Periodic.cuspFunction 1
        (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex))) 0 = (-2 : ℤ) :=
    _root_.meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hordj
  have hfun : jDerivCuspH = (fun q : ℂ ↦ 2 * Real.pi * Complex.I * q) *
      deriv (Function.Periodic.cuspFunction 1
        (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) := rfl
  have hlin : AnalyticAt ℂ (fun q : ℂ ↦ 2 * Real.pi * Complex.I * q) 0 :=
    analyticAt_const.mul analyticAt_id
  have hlin_ord : _root_.meromorphicOrderAt (fun q : ℂ ↦ 2 * Real.pi * Complex.I * q) 0 =
      (1 : ℤ) := by
    rw [show (fun q : ℂ ↦ 2 * Real.pi * Complex.I * q) =
        (2 * Real.pi * Complex.I : ℂ) • id from by funext q; simp [smul_eq_mul],
      _root_.meromorphicOrderAt_const_smul_eq_meromorphicOrderAt Complex.two_pi_I_ne_zero,
      _root_.meromorphicOrderAt_id]
    rfl
  rw [hfun, _root_.meromorphicOrderAt_mul hlin.meromorphicAt hj.deriv, hlin_ord, hderiv]
  rfl

/-- Agreement of $j'(z)$ with $j'_\infty(e^{2\pi i z})$ near $i\infty$. -/
theorem jDerivX0_eventuallyEq_jDerivCuspH_atImInfty :
    ∀ᶠ z : ℍ in atImInfty, jDerivX0 z = jDerivCuspH (Function.Periodic.qParam 1 (z : ℂ)) := by
  have hj_an : ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ
      (Function.Periodic.cuspFunction 1 (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) q :=
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j.eventually_analyticAt
  filter_upwards [(TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).eventually hj_an]
    with z hz
  have hq : HasDerivAt (Function.Periodic.qParam 1)
      (2 * Real.pi * Complex.I * Function.Periodic.qParam 1 (z : ℂ)) (z : ℂ) := by
    have h := TauCeti.Periodic.hasDerivAt_qParam 1 (z : ℂ)
    rw [Complex.ofReal_one, div_one, mul_comm] at h
    exact h
  have hcomp := hz.differentiableAt.hasDerivAt.comp (z : ℂ) hq
  have heq : (Function.Periodic.cuspFunction 1
      (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) ∘ Function.Periodic.qParam 1) =ᶠ[𝓝 (z : ℂ)]
      (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply]
    have h : UpperHalfPlane.cuspFunction 1 TauCeti.ModularForm.j
        (Function.Periodic.qParam 1 (⟨w, hw⟩ : ℍ)) = TauCeti.ModularForm.j ⟨w, hw⟩ :=
      UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero
        TauCeti.ModularForm.periodic_j_comp_ofComplex
    change Function.Periodic.cuspFunction 1
      (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (Function.Periodic.qParam 1 w) =
      TauCeti.ModularForm.j ⟨w, hw⟩ at h
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact h
  have hd := (hcomp.congr_of_eventuallyEq heq.symm).deriv
  change jDerivX0 z = _
  rw [jDerivX0, hd, jDerivCuspH]
  ring

/-! ### 2. Canonical-twist divisor $D_{2k}$ on $X_0(N)$ -/

private abbrev gamma0PSL (N : ℕ) : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R

/-- The finite set of cusp points in $X_0(N)$. -/
def cuspSetX0 (N : ℕ) : Set (X0 N) :=
  Set.range (ofCusp : (gamma0PSL N).CuspOrbit → X0 N)

theorem cuspSetX0_def (N : ℕ) :
    cuspSetX0 N = Set.range (ofCusp : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit → X0 N) := by
  unfold cuspSetX0 gamma0PSL; rfl

@[simp]
theorem ofCusp_mem_cuspSetX0 (N : ℕ)
    (C : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
    ofCusp C ∈ cuspSetX0 N :=
  ⟨C, rfl⟩

@[simp]
theorem ofQuotient_notMem_cuspSetX0 (N : ℕ)
    (q : orbitRel.Quotient ((Gamma0 N).map _root_.sl2zToPSL2R) ℍ) :
    ofQuotient q ∉ cuspSetX0 N := by
  rintro ⟨C, hC⟩; cases hC

private def ell2SetX0 (N : ℕ) : Set (X0 N) :=
  (ofQuotient : orbitRel.Quotient (gamma0PSL N) ℍ → X0 N) ''
    {q | TauCeti.cardStabilizerOnOrbit q = 2}

private def ell3SetX0 (N : ℕ) : Set (X0 N) :=
  (ofQuotient : orbitRel.Quotient (gamma0PSL N) ℍ → X0 N) ''
    {q | TauCeti.cardStabilizerOnOrbit q = 3}

/-- Finiteness of the cusp locus `cuspSetX0 N` for `N ≥ 1`. -/
theorem finite_cuspSetX0 (N : ℕ) [NeZero N] : (cuspSetX0 N).Finite :=
  Set.finite_range _

private lemma finite_ell2SetX0 (N : ℕ) [NeZero N] : (ell2SetX0 N).Finite := by
  have hfin := (Gamma0 N).isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
  refine (hfin.subset fun q hq ↦ ?_).image _
  rw [Subgroup.mem_ellipticOrbits_iff_cardStabilizerOnOrbit_ne_one]
  exact ne_of_eq_of_ne hq (by norm_num)

private lemma finite_ell3SetX0 (N : ℕ) [NeZero N] : (ell3SetX0 N).Finite := by
  have hfin := (Gamma0 N).isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
  refine (hfin.subset fun q hq ↦ ?_).image _
  rw [Subgroup.mem_ellipticOrbits_iff_cardStabilizerOnOrbit_ne_one]
  exact ne_of_eq_of_ne hq (by norm_num)

private def cuspDivX0 (N : ℕ) [NeZero N] : WeilDivisor (X0 N) :=
  WeilDivisor.ofFinset (finite_cuspSetX0 N).toFinset

private def ell2DivX0 (N : ℕ) [NeZero N] : WeilDivisor (X0 N) :=
  WeilDivisor.ofFinset (finite_ell2SetX0 N).toFinset

private def ell3DivX0 (N : ℕ) [NeZero N] : WeilDivisor (X0 N) :=
  WeilDivisor.ofFinset (finite_ell3SetX0 N).toFinset

private def rawCuspDivisorX0 (N k : ℕ) [NeZero N] : WeilDivisor (X0 N) :=
  (k : ℤ) • (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor +
    ((k : ℤ) - 1) • cuspDivX0 N +
    ((k / 2 : ℕ) : ℤ) • ell2DivX0 N +
    ((2 * k / 3 : ℕ) : ℤ) • ell3DivX0 N

/-- The canonical-twist divisor $D_{2k}$ on the function field $\mathcal{M}(X_0(N)) / \mathbb{C}$
whose Riemann--Roch space $L(D_{2k})$ is canonically isomorphic to $S_{2k}(\Gamma_0(N))$. -/
def cuspDivisorX0 (N k : ℕ) [NeZero N] :
    TauCeti.Divisor ℂ (MeromorphicFunction (X0 N)) :=
  WeilDivisor.pushforward (placeEquivX0 N) (rawCuspDivisorX0 N k)

theorem coeff_cuspDivisorX0_ofCusp (N k : ℕ) [NeZero N]
    (C : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
    WeilDivisor.coeff (cuspDivisorX0 N k) (placeEquivX0 N (.ofCusp C)) =
      (k : ℤ) * WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor
        (.ofCusp C) + ((k : ℤ) - 1) := by
  classical
  have h1 : ofCusp C ∈ (finite_cuspSetX0 N).toFinset :=
    (finite_cuspSetX0 N).mem_toFinset.mpr ⟨C, rfl⟩
  have h2 : ofCusp C ∉ (finite_ell2SetX0 N).toFinset := by
    rw [(finite_ell2SetX0 N).mem_toFinset]
    rintro ⟨q, -, hq⟩; cases hq
  have h3 : ofCusp C ∉ (finite_ell3SetX0 N).toFinset := by
    rw [(finite_ell3SetX0 N).mem_toFinset]
    rintro ⟨q, -, hq⟩; cases hq
  rw [cuspDivisorX0, WeilDivisor.coeff_pushforward_of_injective (placeEquivX0 N).injective,
    rawCuspDivisorX0]
  simp [cuspDivX0, ell2DivX0, ell3DivX0, h1, h2, h3]

/-- At $k = 1$, `cuspDivisorX0 N 1` coincides with the canonical Weil differential divisor. -/
theorem cuspDivisorX0_one (N : ℕ) [NeZero N] :
    cuspDivisorX0 N 1 =
      TauCeti.weilDifferentialDivisor (isFunctionField_X0 N) (isIntegrallyClosedIn_X0 N)
        (TauCeti.weilDifferentialCotrace ℂ (MeromorphicFunction (X0 N))
          (IsFunctionField.ratFunc ℂ) (isFunctionField_X0 N)
          ⟨TauCeti.ratFuncWeilDifferential ℂ, TauCeti.ratFuncWeilDifferential_mem ℂ⟩).property
        (TauCeti.weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero
          (isFunctionField_X0 N)) := by
  have hraw : rawCuspDivisorX0 N 1 =
      (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor := by
    rw [rawCuspDivisorX0, Nat.cast_one, one_zsmul, sub_self, zero_zsmul, add_zero,
      show (1 / 2 : ℕ) = 0 from rfl, Nat.cast_zero, zero_zsmul, add_zero,
      zero_zsmul, add_zero]
  rw [cuspDivisorX0]
  exact (congrArg (WeilDivisor.pushforward (placeEquivX0 N)) hraw).trans
    (weilDifferentialDivisor_cotrace_eq_pullback_sphereCoordinateDifferential N).symm

/-! ### 3. Local divisor coefficients, cusp widths, and order equivalences -/

private lemma coeff_pullback_sphere_ofQuotient (N : ℕ) [NeZero N]
    (q : orbitRel.Quotient (gamma0PSL N) ℍ) :
    WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor (.ofQuotient q) =
      (localMultiplicity (jGamma0 N) (.ofQuotient q) : ℤ) - 1 := by
  have hm : (sphereCoordinateDifferential.pullback (jGamma0 N)).MeromorphicAt (.ofQuotient q) :=
    OneForm.MeromorphicAt.pullback (meromorphicAt_sphereCoordinateDifferential _)
      (.of_forall (jGamma0 N).holomorphic)
  have hne : (sphereCoordinateDifferential.pullback (jGamma0 N)).order (.ofQuotient q) ≠ ⊤ :=
    OneForm.order_pullback_ne_top (meromorphicAt_sphereCoordinateDifferential _)
      (order_sphereCoordinateDifferential_ne_top _) (.of_forall (jGamma0 N).holomorphic)
      ((jGamma0 N).not_eventuallyConst (.ofQuotient q))
  have hcoe : (WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor
      (.ofQuotient q) : WithTop ℤ) =
      (sphereCoordinateDifferential.pullback (jGamma0 N)).order (.ofQuotient q) :=
    OneForm.coe_coeff_divisor (fun _ ↦ OneForm.MeromorphicAt.pullback
      (meromorphicAt_sphereCoordinateDifferential _) (.of_forall (jGamma0 N).holomorphic)) hne
  induction q using Quotient.inductionOn with
  | h z =>
    rw [OneForm.order_pullback (meromorphicAt_sphereCoordinateDifferential _)
      (.of_forall (jGamma0 N).holomorphic) ((jGamma0 N).not_eventuallyConst _),
      jGamma0_ofQuotient_mk, order_sphereCoordinateDifferential_coe, zero_mul, zero_add] at hcoe
    exact WithTop.coe_inj.mp hcoe

private lemma coeff_pullback_sphere_ofCusp (N : ℕ) [NeZero N]
    (C : (gamma0PSL N).CuspOrbit) :
    WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor (.ofCusp C) =
      -(localMultiplicity (jGamma0 N) (.ofCusp C) : ℤ) - 1 := by
  have hne : (sphereCoordinateDifferential.pullback (jGamma0 N)).order (.ofCusp C) ≠ ⊤ :=
    OneForm.order_pullback_ne_top (meromorphicAt_sphereCoordinateDifferential _)
      (order_sphereCoordinateDifferential_ne_top _) (.of_forall (jGamma0 N).holomorphic)
      ((jGamma0 N).not_eventuallyConst (.ofCusp C))
  have hcoe : (WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor
      (.ofCusp C) : WithTop ℤ) =
      (sphereCoordinateDifferential.pullback (jGamma0 N)).order (.ofCusp C) :=
    OneForm.coe_coeff_divisor (fun _ ↦ OneForm.MeromorphicAt.pullback
      (meromorphicAt_sphereCoordinateDifferential _) (.of_forall (jGamma0 N).holomorphic)) hne
  rw [OneForm.order_pullback (meromorphicAt_sphereCoordinateDifferential _)
      (.of_forall (jGamma0 N).holomorphic) ((jGamma0 N).not_eventuallyConst _),
    jGamma0_ofCusp, order_sphereCoordinateDifferential_infty] at hcoe
  have he : 1 ≤ localMultiplicity (jGamma0 N) (.ofCusp C) :=
    localMultiplicity_pos (jGamma0 N) (.ofCusp C)
  have hcoe'' : (WeilDivisor.coeff (sphereCoordinateDifferential.pullback (jGamma0 N)).divisor
      (.ofCusp C) : ℤ) =
      (-2 : ℤ) * (localMultiplicity (jGamma0 N) (.ofCusp C) : ℤ) +
        ((localMultiplicity (jGamma0 N) (.ofCusp C) : ℤ) - 1) := by
    rw [← WithTop.coe_inj, hcoe]; push_cast; rfl
  rw [hcoe'']; ring

/-- Closed cusp coefficient formula `-(k * width) - 1` for `cuspDivisorX0 N k`. -/
theorem coeff_cuspDivisorX0_ofCusp_eq (N k : ℕ) [NeZero N]
    (C : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
    WeilDivisor.coeff (cuspDivisorX0 N k) (placeEquivX0 N (.ofCusp C)) =
      -((k : ℤ) * (localMultiplicity (jGamma0 N) (.ofCusp C) : ℤ)) - 1 := by
  rw [coeff_cuspDivisorX0_ofCusp, coeff_pullback_sphere_ofCusp]; ring

/-- Interior coefficient of `cuspDivisorX0 N k` at an orbit `[z]`. -/
theorem coeff_cuspDivisorX0_ofQuotient (N k : ℕ) [NeZero N] (z : ℍ) :
    WeilDivisor.coeff (cuspDivisorX0 N k) (placeEquivX0 N (.ofQuotient (Quotient.mk'' z))) =
      (k : ℤ) * ((localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) : ℤ) - 1) +
        (if Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) = 2 then
          ((k / 2 : ℕ) : ℤ) else 0) +
        (if Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) = 3 then
          ((2 * k / 3 : ℕ) : ℤ) else 0) := by
  classical
  have h1 : ofQuotient (Quotient.mk'' z : orbitRel.Quotient (gamma0PSL N) ℍ) ∉
      (finite_cuspSetX0 N).toFinset := by
    rw [(finite_cuspSetX0 N).mem_toFinset]; rintro ⟨C, hC⟩; cases hC
  have h2 : ofQuotient (Quotient.mk'' z : orbitRel.Quotient (gamma0PSL N) ℍ) ∈
      (finite_ell2SetX0 N).toFinset ↔
      Nat.card (stabilizer (gamma0PSL N) z) = 2 := by
    rw [(finite_ell2SetX0 N).mem_toFinset]
    constructor
    · rintro ⟨q', hq', hqq⟩; cases ofQuotient_injective hqq
      change cardStabilizerOnOrbit (Quotient.mk'' z) = 2 at hq'; rwa [← cardStabilizerOnOrbit_mk]
    · intro hz; refine ⟨Quotient.mk'' z, ?_, rfl⟩
      change cardStabilizerOnOrbit (Quotient.mk'' z) = 2; rwa [cardStabilizerOnOrbit_mk]
  have h3 : ofQuotient (Quotient.mk'' z : orbitRel.Quotient (gamma0PSL N) ℍ) ∈
      (finite_ell3SetX0 N).toFinset ↔
      Nat.card (stabilizer (gamma0PSL N) z) = 3 := by
    rw [(finite_ell3SetX0 N).mem_toFinset]
    constructor
    · rintro ⟨q', hq', hqq⟩; cases ofQuotient_injective hqq
      change cardStabilizerOnOrbit (Quotient.mk'' z) = 3 at hq'; rwa [← cardStabilizerOnOrbit_mk]
    · intro hz; refine ⟨Quotient.mk'' z, ?_, rfl⟩
      change cardStabilizerOnOrbit (Quotient.mk'' z) = 3; rwa [cardStabilizerOnOrbit_mk]
  rw [cuspDivisorX0, WeilDivisor.coeff_pushforward_of_injective (placeEquivX0 N).injective,
    rawCuspDivisorX0]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, cuspDivX0, ell2DivX0, ell3DivX0,
    WeilDivisor.coeff_ofFinset, coeff_pullback_sphere_ofQuotient]
  rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext h3) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp only [mul_ite, mul_one, mul_zero]; ring

private lemma card_stabilizer_psl2zToPSL2RRange_cases (z : ℍ) :
    Nat.card (stabilizer psl2zToPSL2R.range z) = 1 ∨
      Nat.card (stabilizer psl2zToPSL2R.range z) = 2 ∨
      Nat.card (stabilizer psl2zToPSL2R.range z) = 3 := by
  by_cases h1 : Nat.card (stabilizer psl2zToPSL2R.range z) = 1
  · exact Or.inl h1
  · have hne : stabilizer psl2zToPSL2R.range z ≠ ⊥ := mt Subgroup.card_eq_one.mpr h1
    have hq : Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z = Quotient.mk _ UpperHalfPlane.I ∨
        Quotient.mk (orbitRel psl2zToPSL2R.range ℍ) z = Quotient.mk _ UpperHalfPlane.ρ := by
      have hiff := stabilizer_psl2zToPSL2RRange_eq_bot_iff z
      tauto
    rcases hq with hI | hρ
    · right; left
      rw [← cardStabilizerOnOrbit_mk z, Quotient.mk''_eq_mk, hI, ← Quotient.mk''_eq_mk,
        cardStabilizerOnOrbit_mk, card_stabilizer_psl2zToPSL2RRange_I]
    · right; right
      rw [← cardStabilizerOnOrbit_mk z, Quotient.mk''_eq_mk, hρ, ← Quotient.mk''_eq_mk,
        cardStabilizerOnOrbit_mk, card_stabilizer_psl2zToPSL2RRange_ρ]

/-- Equivalence between holomorphy of $g(\tau) j'(\tau)^k$ at $z \in \mathbb{H}$ and the
Riemann--Roch valuation bound for $g$ at $e_N([z])$. -/
theorem interior_order_iff_neg_coeff_le (N k : ℕ) [NeZero N] (z : ℍ) (y : ℤ) :
    0 ≤ (Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) : ℤ) * y +
        (k : ℤ) * ((Nat.card (stabilizer psl2zToPSL2R.range z) : ℤ) - 1) ↔
      -WeilDivisor.coeff (cuspDivisorX0 N k)
          (placeEquivX0 N (.ofQuotient (Quotient.mk'' z))) ≤ y := by
  have hle : gamma0PSL N ≤ psl2zToPSL2R.range := (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have he : localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) =
      ellipticRamificationIndex hle z := by
    rw [localMultiplicity_jGamma0,
      localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
  have hmul : Nat.card (stabilizer (gamma0PSL N) z) *
      localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) =
      Nat.card (stabilizer psl2zToPSL2R.range z) := by
    rw [he]
    exact Subgroup.card_stabilizer_mul_ellipticRamificationIndex hle z
  have hmpos : 0 < Nat.card (stabilizer (gamma0PSL N) z) := Nat.card_pos
  have hepos : 0 < localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) :=
    localMultiplicity_pos _ _
  rw [coeff_cuspDivisorX0_ofQuotient]
  rcases card_stabilizer_psl2zToPSL2RRange_cases z with hm1 | hm1 | hm1
  · have hm : Nat.card (stabilizer (gamma0PSL N) z) = 1 := by nlinarith
    have he1 : localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) = 1 := by nlinarith
    rw [hm, hm1, he1]; simp only [Nat.cast_one, one_mul, sub_self, mul_zero, add_zero]; norm_num
  · have hm_le : Nat.card (stabilizer (gamma0PSL N) z) ≤ 2 := by nlinarith
    have hcases : (Nat.card (stabilizer (gamma0PSL N) z) = 1 ∧
        localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) = 2) ∨
        (Nat.card (stabilizer (gamma0PSL N) z) = 2 ∧
        localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) = 1) := by
      rcases Nat.lt_or_eq_of_le hm_le with hlt | heq
      · have hm : Nat.card (stabilizer (gamma0PSL N) z) = 1 := by omega
        exact Or.inl ⟨hm, by nlinarith⟩
      · exact Or.inr ⟨heq, by nlinarith⟩
    rcases hcases with ⟨hm, he1⟩ | ⟨hm, he1⟩
    · rw [hm, hm1, he1]; norm_num; omega
    · rw [hm, hm1, he1]; norm_num; omega
  · have hm_le : Nat.card (stabilizer (gamma0PSL N) z) ≤ 3 := by nlinarith
    have hcases : (Nat.card (stabilizer (gamma0PSL N) z) = 1 ∧
        localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) = 3) ∨
        (Nat.card (stabilizer (gamma0PSL N) z) = 3 ∧
        localMultiplicity (jGamma0 N) (.ofQuotient (Quotient.mk'' z)) = 1) := by
      rcases Nat.lt_or_eq_of_le hm_le with hlt | heq
      · have hne2 : Nat.card (stabilizer (gamma0PSL N) z) ≠ 2 := by
          intro h2; rw [h2, hm1] at hmul; omega
        have hm : Nat.card (stabilizer (gamma0PSL N) z) = 1 := by omega
        exact Or.inl ⟨hm, by nlinarith⟩
      · exact Or.inr ⟨heq, by nlinarith⟩
    rcases hcases with ⟨hm, he1⟩ | ⟨hm, he1⟩
    · rw [hm, hm1, he1]; norm_num; omega
    · rw [hm, hm1, he1]; norm_num; omega

end PaperLib.ModularForm
