module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Spectrum
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Contour.Cycle.Fubini
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.PowerSeries

/-!
# Primary Matrix Functions via Holomorphic Functional Calculus

Using `TauCeti.holomorphicCalculus` on complete complex normed algebras—and in particular on
`Matrix n n ℂ` under the `L²`-operator C*-algebra norm (`Matrix.Norms.L2Operator`)—this module
establishes exponential compatibility, similarity equivariance, and the general composition theorem
for `TauCeti.holomorphicCalculus`, together with matrix-specific eigenvector, diagonal,
diagonalizable, Hermitian `cfc`-compatibility, duality, and positive-definite square-root
reduction theorems.

## Main declarations

* `PaperLib.holomorphicCalculus_exp`: `TauCeti.holomorphicCalculus a (ofFun Complex.exp _) =
  NormedSpace.exp a` in any complete complex normed algebra.
* `PaperLib.holomorphicCalculus_units_conj`: similarity equivariance under conjugation by a unit
  in any complete complex normed algebra.
* `PaperLib.holomorphicCalculus_comp`, `PaperLib.holomorphicCalculus_comp_ofFun`,
  `PaperLib.holomorphicCalculus_ofFun_congr_left`: composition theorem and left congruence for
  `TauCeti.holomorphicCalculus` in any complete complex normed algebra.
* `PaperLib.Matrix.spectrum_toEuclideanCLM`, `PaperLib.Matrix.spectrum_conj_eq`: spectral
  identification across `Matrix.toEuclideanCLM` and under invertible matrix conjugation.
* `PaperLib.Matrix.holomorphicCalculus_conj`,
  `PaperLib.Matrix.holomorphicCalculus_mulVec_of_mulVec_eq_smul`,
  `PaperLib.Matrix.holomorphicCalculus_diagonal`,
  `PaperLib.Matrix.holomorphicCalculus_eq_conj_diagonal`,
  `PaperLib.Matrix.holomorphicCalculus_eq_cfc_of_isHermitian`: similarity equivariance,
  eigenvector action, diagonal and diagonalizable formulas, and Hermitian `cfc` compatibility for
  primary matrix functions.
* `PaperLib.Matrix.dualScalar`, `PaperLib.Matrix.dualScalar_apply`,
  `PaperLib.Matrix.dualScalar_dualScalar`, `PaperLib.Matrix.differentiableOn_dualScalar`,
  `PaperLib.Matrix.analyticOnNhd_dualScalar`, `PaperLib.Matrix.analyticOnNhd_dualScalar_of_inv_mul`,
  `PaperLib.Matrix.spectrum_inv_mul_eq_inv_spectrum_inv_mul`,
  `PaperLib.Matrix.mul_holomorphicCalculus_inv_mul_eq_mul_holomorphicCalculus_dualScalar`: dual
  scalar transform and the matrix duality identity `A * f(A⁻¹ B) = B * dualScalar(f)(B⁻¹ A)`.
* `PaperLib.Matrix.PosDef.inv_mul_eq_conj_hermitian`,
  `PaperLib.Matrix.PosDef.exists_isUnit_conj_diagonal_of_isHermitian`,
  `PaperLib.Matrix.PosDef.spectrum_inv_mul_eq_ofReal_image`,
  `PaperLib.Matrix.PosDef.spectrum_inv_sqrt_mul_mul_inv_sqrt`,
  `PaperLib.Matrix.PosDef.mul_holomorphicCalculus_inv_mul_eq_sqrt_mul`: square-root similarity
  of `A⁻¹ * B` (`A` positive definite, `B` Hermitian) to a Hermitian matrix, real
  diagonalizability, and primary-function reduction.

## References

* Dario A. Bini, Massimiliano Fasi, Bruno Iannazzo, *Computing matrix functions associated with
  a Hermitian-definite pencil*, arXiv:2510.16473 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix Metric Set

namespace PaperLib

/-! ## General theorems for `TauCeti.holomorphicCalculus` -/

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- In any complete complex normed algebra, the holomorphic functional calculus of `Complex.exp`
coincides with the Banach-algebra exponential `NormedSpace.exp`. -/
theorem holomorphicCalculus_exp (a : A)
    (hexp : AnalyticOnNhd ℂ Complex.exp (spectrum ℂ a) :=
      (Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ).mono
        (subset_univ _)) :
    TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun Complex.exp hexp) =
      NormedSpace.exp a := by
  have hps : HasFPowerSeriesOnBall Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 ⊤ := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ))
  have hsum := TauCeti.hasSum_holomorphicCalculus_of_hasFPowerSeriesOnBall a hps
    (by simp [Metric.eball_top])
  have hsum' : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • a ^ k)
      (TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun Complex.exp hexp)) := by
    refine hsum.congr_fun fun k ↦ ?_
    have hc : (NormedSpace.expSeries ℂ ℂ).coeff k = (k.factorial : ℂ)⁻¹ := by
      change NormedSpace.expSeries ℂ ℂ k (fun _ ↦ (1 : ℂ)) = _
      rw [NormedSpace.expSeries_apply_eq]
      simp
    rw [hc, map_zero, sub_zero]
  exact hsum'.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a)

/-- **Similarity equivariance** for `TauCeti.holomorphicCalculus`: conjugation by any unit commutes
with the holomorphic functional calculus. -/
theorem holomorphicCalculus_units_conj (u : Aˣ) (a : A)
    (g : TauCeti.holomorphicGerms (spectrum ℂ a)) :
    TauCeti.holomorphicCalculus (u * a * u⁻¹ : A)
        (TauCeti.holomorphicGerms.restrict
          (spectrum.units_conjugate (a := a) (u := u)).le g) =
      u * TauCeti.holomorphicCalculus a g * u⁻¹ := by
  let φ : A →ₐ[ℂ] A :=
    { toFun := fun x ↦ u * x * u⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  have hcont : Continuous φ :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (AlgHom.map_holomorphicCalculus φ hcont a g).symm

/-- **Composition Theorem** for `TauCeti.holomorphicCalculus` on germs. -/
theorem holomorphicCalculus_comp (a : A)
    (g : TauCeti.holomorphicGerms (spectrum ℂ a))
    (f : TauCeti.holomorphicGerms (spectrum ℂ (TauCeti.holomorphicCalculus a g))) :
    TauCeti.holomorphicCalculus (TauCeti.holomorphicCalculus a g) f =
      TauCeti.holomorphicCalculus a
        (TauCeti.holomorphicGerms.comp g (TauCeti.spectrum_holomorphicCalculus a g).ge f) := by
  obtain ⟨g0, hg0, rfl⟩ := TauCeti.holomorphicGerms.exists_ofFun_eq g
  obtain ⟨f0, hf0, rfl⟩ := TauCeti.holomorphicGerms.exists_ofFun_eq f
  set b : A := TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun g0 hg0)
  have hspec_b : spectrum ℂ b = g0 '' spectrum ℂ a := by
    rw [TauCeti.spectrum_holomorphicCalculus_ofFun]
  let V : Set ℂ := {w | AnalyticAt ℂ f0 w}
  have hV_open : IsOpen V := isOpen_analyticAt ℂ f0
  have hbV : spectrum ℂ b ⊆ V := fun w hw ↦ hf0 w hw
  have hf0_diff : DifferentiableOn ℂ f0 V := fun w hw ↦ hw.differentiableAt.differentiableWithinAt
  let U : Set ℂ := {z | AnalyticAt ℂ g0 z}
  have hU_open : IsOpen U := isOpen_analyticAt ℂ g0
  have haU : spectrum ℂ a ⊆ U := fun z hz ↦ hg0 z hz
  have hg0_diff : DifferentiableOn ℂ g0 U := fun z hz ↦ hz.differentiableAt.differentiableWithinAt
  have hcomp_eq : TauCeti.holomorphicGerms.comp (TauCeti.holomorphicGerms.ofFun g0 hg0)
        (TauCeti.spectrum_holomorphicCalculus a _).ge (TauCeti.holomorphicGerms.ofFun f0 hf0) =
      TauCeti.holomorphicGerms.ofFun (f0 ∘ g0)
        (hf0.comp hg0 fun z hz ↦ hspec_b.symm ▸ ⟨z, hz, rfl⟩) := by
    rw [TauCeti.holomorphicGerms.comp_ofFun]
  rw [hcomp_eq]
  obtain ⟨Γ₂, hΓ₂_in, hΓ₂_null, hΓ₂_wind⟩ :=
    (spectrum.isCompact ℂ b).exists_cycle_windingNumber_eq_one hV_open hbV
  have hΓ₂_sub : Γ₂.trace ⊆ V \ spectrum ℂ b := TauCeti.Contour.Cycle.isIn_iff.mp hΓ₂_in
  let U₀ : Set ℂ := U ∩ g0 ⁻¹' (V ∩ (Γ₂.windingOneOpen : Set ℂ))
  have hU₀_open : IsOpen U₀ :=
    hg0_diff.continuousOn.isOpen_inter_preimage hU_open (hV_open.inter Γ₂.windingOneOpen.isOpen)
  have haU₀ : spectrum ℂ a ⊆ U₀ := by
    intro z hz
    have hgz : g0 z ∈ spectrum ℂ b := hspec_b.symm ▸ ⟨z, hz, rfl⟩
    refine ⟨haU hz, hbV hgz, ?_⟩
    exact TauCeti.Contour.Cycle.mem_windingOneOpen.mpr
      ⟨fun htr ↦ (hΓ₂_sub htr).2 hgz, hΓ₂_wind _ hgz⟩
  obtain ⟨Γ₁, hΓ₁_in, hΓ₁_null, hΓ₁_wind⟩ :=
    (spectrum.isCompact ℂ a).exists_cycle_windingNumber_eq_one hU₀_open haU₀
  have hΓ₁_sub : Γ₁.trace ⊆ U₀ \ spectrum ℂ a := TauCeti.Contour.Cycle.isIn_iff.mp hΓ₁_in
  have hcomp_diff : DifferentiableOn ℂ (f0 ∘ g0) U₀ :=
    hf0_diff.comp (hg0_diff.mono Set.inter_subset_left) fun z hz ↦ hz.2.1
  have hLHS := TauCeti.holomorphicCalculus_ofFun_eq_integral b hV_open hbV f0 hf0_diff Γ₂
    hΓ₂_in hΓ₂_null hΓ₂_wind
  have hRHS := TauCeti.holomorphicCalculus_ofFun_eq_integral a hU₀_open haU₀ (f0 ∘ g0) hcomp_diff Γ₁
    hΓ₁_in hΓ₁_null hΓ₁_wind
  rw [hLHS, hRHS]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcauchy : ∀ z ∈ Γ₁.trace,
      f0 (g0 z) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Γ₂.integral (fun w ↦ f0 w / (w - g0 z)) := by
    intro z hz
    have hgz_w1 : g0 z ∉ Γ₂.trace ∧ Γ₂.windingNumber (g0 z) = 1 :=
      TauCeti.Contour.Cycle.mem_windingOneOpen.mp (hΓ₁_sub hz).1.2.2
    have hcif := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous hV_open hf0_diff
      (hΓ₂_in.mono Set.sdiff_subset) hΓ₂_null hgz_w1.1
    rw [hgz_w1.2, mul_one] at hcif
    rw [hcif, smul_eq_mul, inv_mul_cancel_left₀ h2pi]
  have hF_cont : ContinuousOn
      (Function.uncurry fun z w : ℂ ↦ (f0 w / (w - g0 z)) • resolvent a z)
      (Γ₁.trace ×ˢ Γ₂.trace) := by
    have hg0_cont : ContinuousOn (fun p : ℂ × ℂ ↦ g0 p.1) (Γ₁.trace ×ˢ Γ₂.trace) :=
      (hg0_diff.continuousOn.mono fun z hz ↦ (hΓ₁_sub hz).1.1).comp continuousOn_fst
        fun _ hp ↦ hp.1
    have hf0_cont : ContinuousOn (fun p : ℂ × ℂ ↦ f0 p.2) (Γ₁.trace ×ˢ Γ₂.trace) :=
      (hf0_diff.continuousOn.mono fun w hw ↦ (hΓ₂_sub hw).1).comp continuousOn_snd
        fun _ hp ↦ hp.2
    have hsub_ne : ∀ p ∈ Γ₁.trace ×ˢ Γ₂.trace, p.2 - g0 p.1 ≠ 0 := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩ h0
      have hgz_w1 : g0 z ∉ Γ₂.trace ∧ Γ₂.windingNumber (g0 z) = 1 :=
        TauCeti.Contour.Cycle.mem_windingOneOpen.mp (hΓ₁_sub hz).1.2.2
      exact hgz_w1.1 (sub_eq_zero.mp h0 ▸ hw)
    have hres_cont : ContinuousOn (fun p : ℂ × ℂ ↦ resolvent a p.1) (Γ₁.trace ×ˢ Γ₂.trace) := by
      have hΓ₁_res : Γ₁.IsIn (resolventSet ℂ a) :=
        hΓ₁_in.mono fun _ hz ↦ by simpa [spectrum] using hz.2
      exact (TauCeti.Contour.Cycle.continuousOn_resolvent hΓ₁_res).comp continuousOn_fst
        fun _ hp ↦ hp.1
    exact (hf0_cont.div (continuousOn_snd.sub hg0_cont) hsub_ne).smul hres_cont
  have hinner : ∀ w ∈ Γ₂.trace,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Γ₁.integral (fun z ↦ (f0 w / (w - g0 z)) • resolvent a z) =
        f0 w • resolvent b w := by
    intro w hw
    have hw_not : ∀ z ∈ U₀, w - g0 z ≠ 0 := by
      intro z hz h0
      have hgz_w1 : g0 z ∉ Γ₂.trace ∧ Γ₂.windingNumber (g0 z) = 1 :=
        TauCeti.Contour.Cycle.mem_windingOneOpen.mp hz.2.2
      exact hgz_w1.1 (sub_eq_zero.mp h0 ▸ hw)
    have hdiff_inv : DifferentiableOn ℂ (fun z ↦ (w - g0 z)⁻¹) U₀ :=
      ((differentiableOn_const w).sub (hg0_diff.mono Set.inter_subset_left)).inv hw_not
    have hspec_ne : ∀ z ∈ spectrum ℂ a, w - g0 z ≠ 0 := fun z hz ↦ hw_not z (haU₀ hz)
    have hsub_an : AnalyticOnNhd ℂ (fun z ↦ w - g0 z) (spectrum ℂ a) :=
      analyticOnNhd_const.sub hg0
    have hcalc_inv := TauCeti.holomorphicCalculus_ofFun_eq_integral a hU₀_open haU₀
      (fun z ↦ (w - g0 z)⁻¹) hdiff_inv Γ₁ hΓ₁_in hΓ₁_null hΓ₁_wind
    have hcalc_res : TauCeti.holomorphicCalculus a
        (TauCeti.holomorphicGerms.ofFun (fun z ↦ (w - g0 z)⁻¹)
          ((hdiff_inv.analyticOnNhd hU₀_open).mono haU₀)) = resolvent b w := by
      rw [TauCeti.holomorphicCalculus_ofFun_inv a (fun z ↦ w - g0 z) hsub_an hspec_ne]
      have hsub_eq : TauCeti.holomorphicGerms.ofFun (fun z ↦ w - g0 z) hsub_an =
          algebraMap ℂ _ w - TauCeti.holomorphicGerms.ofFun g0 hg0 := by
        rw [← TauCeti.holomorphicGerms.ofFun_const, ← TauCeti.holomorphicGerms.ofFun_sub]
        rfl
      rw [hsub_eq, map_sub, AlgHom.commutes]
      rfl
    have hpull : Γ₁.integral (fun z ↦ (f0 w / (w - g0 z)) • resolvent a z) =
        f0 w • Γ₁.integral (fun z ↦ (w - g0 z)⁻¹ • resolvent a z) := by
      rw [← TauCeti.Contour.Cycle.integral_smul]
      refine TauCeti.Contour.Cycle.integral_congr fun z _ ↦ ?_
      rw [div_eq_mul_inv, mul_smul]
    rw [hpull, smul_comm, ← hcalc_inv, hcalc_res]
  have hstep1 : Γ₁.integral (fun z ↦ (f0 ∘ g0) z • resolvent a z) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Γ₁.integral (fun z ↦ Γ₂.integral (fun w ↦ (f0 w / (w - g0 z)) • resolvent a z)) := by
    rw [← TauCeti.Contour.Cycle.integral_smul]
    refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
    rw [Function.comp_apply, hcauchy z hz, smul_assoc,
      TauCeti.Contour.Cycle.integral_smul_const]
  rw [hstep1, TauCeti.Contour.Cycle.integral_integral_swap hF_cont]
  congr 1
  rw [← TauCeti.Contour.Cycle.integral_smul]
  exact (TauCeti.Contour.Cycle.integral_congr hinner).symm

/-- **Composition Theorem** for `TauCeti.holomorphicCalculus` on concrete analytic functions. -/
theorem holomorphicCalculus_comp_ofFun (a : A) {g f : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (spectrum ℂ a))
    (hf : AnalyticOnNhd ℂ f
      (spectrum ℂ (TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun g hg)))) :
    TauCeti.holomorphicCalculus
        (TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun g hg))
        (TauCeti.holomorphicGerms.ofFun f hf) =
      TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun (f ∘ g)
        (hf.comp hg fun _ hz ↦
          (TauCeti.spectrum_holomorphicCalculus_ofFun a g hg).symm ▸ ⟨_, hz, rfl⟩)) := by
  rw [holomorphicCalculus_comp, TauCeti.holomorphicGerms.comp_ofFun]

/-- Congruence in the algebra element for `TauCeti.holomorphicCalculus` on concrete functions. -/
theorem holomorphicCalculus_ofFun_congr_left {a b : A} (hab : a = b) {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (spectrum ℂ a)) (hb : AnalyticOnNhd ℂ f (spectrum ℂ b)) :
    TauCeti.holomorphicCalculus a (TauCeti.holomorphicGerms.ofFun f ha) =
      TauCeti.holomorphicCalculus b (TauCeti.holomorphicGerms.ofFun f hb) := by
  subst hab
  rfl

end BanachAlgebra

end PaperLib

namespace PaperLib.Matrix

/-! ## Spectrum across `toEuclideanCLM` and matrix holomorphic functional calculus -/

section PrimaryFun

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectrum of `Matrix.toEuclideanCLM A` coincides with the spectrum of `A`. -/
theorem spectrum_toEuclideanCLM {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    spectrum 𝕜 (toEuclideanCLM (n := n) (𝕜 := 𝕜) A) = spectrum 𝕜 A :=
  AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv A

/-- Conjugation by an invertible matrix preserves the spectrum. -/
theorem spectrum_conj_eq {𝕜 : Type*} [Field 𝕜] {P A : Matrix n n 𝕜} (hP : IsUnit P) :
    spectrum 𝕜 (P * A * P⁻¹) = spectrum 𝕜 A := by
  have hinv : ((hP.unit⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = P⁻¹ := by
    simp [Matrix.nonsing_inv_eq_ringInverse]
  have h := spectrum.units_conjugate (R := 𝕜) (a := A) (u := hP.unit)
  rwa [hinv] at h

/-- **Similarity equivariance:** for an invertible matrix `P`,
`holomorphicCalculus (P * A * P⁻¹) (ofFun f _) = P * holomorphicCalculus A (ofFun f hf) * P⁻¹`. -/
theorem holomorphicCalculus_conj {f : ℂ → ℂ} {P A : Matrix n n ℂ}
    (hP : IsUnit P) (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) :
    TauCeti.holomorphicCalculus (P * A * P⁻¹)
        (TauCeti.holomorphicGerms.ofFun f ((spectrum_conj_eq hP).symm ▸ hf)) =
      P * TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf) * P⁻¹ := by
  have hinv : ((hP.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = P⁻¹ := by
    simp [Matrix.nonsing_inv_eq_ringInverse]
  have hconj : P * A * P⁻¹ = (hP.unit : Matrix n n ℂ) * A * ((hP.unit⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) := by
    simp [hinv]
  have h := PaperLib.holomorphicCalculus_units_conj hP.unit A
    (TauCeti.holomorphicGerms.ofFun f hf)
  rw [TauCeti.holomorphicGerms.restrict_ofFun] at h
  rw [PaperLib.holomorphicCalculus_ofFun_congr_left hconj ((spectrum_conj_eq hP).symm ▸ hf)
      ((spectrum.units_conjugate (R := ℂ) (a := A) (u := hP.unit)).symm ▸ hf)]
  simpa only [IsUnit.unit_spec, hinv] using h

/-- **Eigenvector action:** if `A *ᵥ v = μ • v`, then
`TauCeti.holomorphicCalculus A (ofFun f hf) *ᵥ v = f μ • v`. -/
theorem holomorphicCalculus_mulVec_of_mulVec_eq_smul {f : ℂ → ℂ} {A : Matrix n n ℂ}
    {μ : ℂ} {v : n → ℂ} (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) (hv : A *ᵥ v = μ • v) :
    TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf) *ᵥ v = f μ • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hμ : μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff]
    intro hunit
    have hzero : (algebraMap ℂ (Matrix n n ℂ) μ - A) *ᵥ v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv, sub_self]
    have hdet : IsUnit (algebraMap ℂ (Matrix n n ℂ) μ - A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hv' : v = 0 := by
      calc v = ((algebraMap ℂ (Matrix n n ℂ) μ - A)⁻¹ *
              (algebraMap ℂ (Matrix n n ℂ) μ - A)) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (algebraMap ℂ (Matrix n n ℂ) μ - A)⁻¹ *ᵥ
              ((algebraMap ℂ (Matrix n n ℂ) μ - A) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    exact hv0 hv'
  set g : TauCeti.holomorphicGerms (spectrum ℂ A) := TauCeti.holomorphicGerms.ofFun f hf
  have heval : TauCeti.holomorphicGerms.eval μ hμ (g - algebraMap ℂ _ (f μ)) = 0 := by
    simp [g, TauCeti.holomorphicGerms.eval_ofFun]
  obtain ⟨q, hq⟩ := (TauCeti.holomorphicGerms.dvd_iff_eval_eq_zero hμ _).mpr heval
  rw [mul_comm] at hq
  have hmap := congrArg (TauCeti.holomorphicCalculus A) hq
  rw [map_sub, map_mul, map_sub, TauCeti.holomorphicCalculus_id, AlgHom.commutes,
    AlgHom.commutes] at hmap
  have hmul : (TauCeti.holomorphicCalculus A g - algebraMap ℂ (Matrix n n ℂ) (f μ)) *ᵥ v = 0 := by
    rw [hmap, ← Matrix.mulVec_mulVec]
    have hAv : (A - algebraMap ℂ (Matrix n n ℂ) μ) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv, sub_self]
    rw [hAv, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hmul
  exact hmul

/-- **Diagonal formula:** `holomorphicCalculus (diagonal d) (ofFun f hf) = diagonal (f ∘ d)`. -/
theorem holomorphicCalculus_diagonal {f : ℂ → ℂ} {d : n → ℂ}
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ (diagonal d))) :
    TauCeti.holomorphicCalculus (diagonal d) (TauCeti.holomorphicGerms.ofFun f hf) =
      diagonal (f ∘ d) := by
  ext i j
  have hmul : diagonal d *ᵥ Pi.single j (1 : ℂ) = d j • Pi.single j (1 : ℂ) := by
    ext k
    by_cases hkj : k = j <;> simp [hkj, mulVec_diagonal]
  have hcol := holomorphicCalculus_mulVec_of_mulVec_eq_smul hf hmul
  have hi := congrFun hcol i
  by_cases hij : i = j
  · subst hij
    simpa using hi
  · simpa [hij] using hi

/-- **Diagonalizable formula:** for `A = Z * diagonal d * Z⁻¹` with `IsUnit Z`,
`holomorphicCalculus A (ofFun f hf) = Z * diagonal (f ∘ d) * Z⁻¹`. -/
theorem holomorphicCalculus_eq_conj_diagonal {f : ℂ → ℂ} {A Z : Matrix n n ℂ} {d : n → ℂ}
    (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹)
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) :
    TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf) =
      Z * diagonal (f ∘ d) * Z⁻¹ := by
  subst hA
  have hfd : AnalyticOnNhd ℂ f (spectrum ℂ (diagonal d)) := by
    rwa [spectrum_conj_eq hZ] at hf
  rw [holomorphicCalculus_conj hZ hfd, holomorphicCalculus_diagonal hfd]

/-- **Compatibility with Hermitian continuous functional calculus:** for Hermitian `A`,
`holomorphicCalculus A (ofFun f hf) = cfc g A` whenever `f (x : ℂ) = (g x : ℂ)` on
`spectrum ℝ A`. -/
theorem holomorphicCalculus_eq_cfc_of_isHermitian {f : ℂ → ℂ} {g : ℝ → ℝ} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hf : AnalyticOnNhd ℂ f (spectrum ℂ A))
    (hfg : ∀ x ∈ spectrum ℝ A, f (x : ℂ) = (g x : ℂ)) :
    TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf) = cfc g A := by
  apply (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.coe_injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro j
  change toEuclideanCLM (n := n) (𝕜 := ℂ)
      (TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf))
      (hA.eigenvectorBasis j) =
    toEuclideanCLM (n := n) (𝕜 := ℂ) (cfc g A) (hA.eigenvectorBasis j)
  have hv : A *ᵥ WithLp.ofLp (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • WithLp.ofLp (hA.eigenvectorBasis j) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
  have h1 : toEuclideanCLM (n := n) (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    rw [toEuclideanCLM_apply, toLpLin_apply, hA.mulVec_eigenvectorBasis,
      RCLike.real_smul_eq_coe_smul (K := ℂ), WithLp.toLp_smul]
    rfl
  have h2 : toEuclideanCLM (n := n) (𝕜 := ℂ)
      (TauCeti.holomorphicCalculus A (TauCeti.holomorphicGerms.ofFun f hf))
      (hA.eigenvectorBasis j) =
      f (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul,
      holomorphicCalculus_mulVec_of_mulVec_eq_smul hf hv]
  rw [h2, toEuclideanCLM_apply,
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul g (by simpa [toEuclideanCLM_apply] using h1),
    hfg (hA.eigenvalues j) (hA.eigenvalues_mem_spectrum_real j)]
  rfl

end PrimaryFun

/-! ## Dual scalar function and matrix duality identity -/

section Duality

open scoped Matrix.Norms.L2Operator

/-- The **dual scalar transform** `(dualScalar f)(z) = z * f(z⁻¹)`. -/
def dualScalar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * f z⁻¹

/-- Evaluation lemma for `PaperLib.Matrix.dualScalar`. -/
@[grind =]
theorem dualScalar_apply (f : ℂ → ℂ) (z : ℂ) : dualScalar f z = z * f z⁻¹ := by
  rw [dualScalar]

/-- `PaperLib.Matrix.dualScalar` is an involution at nonzero points:
`dualScalar (dualScalar f) z = f z`. -/
theorem dualScalar_dualScalar (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dualScalar (dualScalar f) z = f z := by
  simp [dualScalar_apply, inv_inv, ← mul_assoc, mul_inv_cancel₀ hz]

/-- If `f` is holomorphic on `U`, then `dualScalar f` is holomorphic on
`{z | z ≠ 0 ∧ z⁻¹ ∈ U}`. -/
theorem differentiableOn_dualScalar {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (dualScalar f) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} :=
    differentiableOn_id.inv fun _ hz ↦ hz.1
  have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ f z⁻¹) {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ U} :=
    hf.comp hinv fun _ hz ↦ hz.2
  have hfun : dualScalar f = fun z ↦ z * f z⁻¹ := rfl
  simpa only [hfun, id_eq] using differentiableOn_id.fun_mul hcomp

/-- If `s` avoids `0` and `f` is analytic on `Inv.inv '' s`, then `dualScalar f` is analytic
on `s`. -/
theorem analyticOnNhd_dualScalar {s : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀ z ∈ s, z ≠ 0) (hf : AnalyticOnNhd ℂ f (Inv.inv '' s)) :
    AnalyticOnNhd ℂ (dualScalar f) s := by
  have hinv : AnalyticOnNhd ℂ (fun z : ℂ ↦ z⁻¹) s :=
    fun z hz ↦ analyticAt_id.inv (hs z hz)
  have hcomp : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z⁻¹) s :=
    hf.comp hinv fun z hz ↦ ⟨z, hz, rfl⟩
  exact analyticOnNhd_id.mul hcomp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A` and `B` are invertible matrices over a field, then
`spectrum 𝕜 (B⁻¹ * A) = Inv.inv '' spectrum 𝕜 (A⁻¹ * B)`. -/
theorem spectrum_inv_mul_eq_inv_spectrum_inv_mul {𝕜 : Type*} [Field 𝕜] {A B : Matrix n n 𝕜}
    (hA : IsUnit A) (hB : IsUnit B) :
    spectrum 𝕜 (B⁻¹ * A) = Inv.inv '' spectrum 𝕜 (A⁻¹ * B) := by
  let u : (Matrix n n 𝕜)ˣ := hA.unit⁻¹ * hB.unit
  have hu : (u : Matrix n n 𝕜) = A⁻¹ * B := by
    simp [u, Matrix.nonsing_inv_eq_ringInverse]
  have huinv : ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = B⁻¹ * A := by
    simp [u, Matrix.nonsing_inv_eq_ringInverse]
  rw [← huinv, ← spectrum.map_inv u, hu]
  ext z
  simp [Set.mem_inv]

/-- If `A` and `B` are invertible and `f` is analytic on `spectrum ℂ (A⁻¹ * B)`, then
`dualScalar f` is analytic on `spectrum ℂ (B⁻¹ * A)`. -/
theorem analyticOnNhd_dualScalar_of_inv_mul {f : ℂ → ℂ} {A B : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hf : AnalyticOnNhd ℂ f (spectrum ℂ (A⁻¹ * B))) :
    AnalyticOnNhd ℂ (dualScalar f) (spectrum ℂ (B⁻¹ * A)) := by
  have hYunit : IsUnit (B⁻¹ * A) := (Matrix.isUnit_nonsing_inv_iff.mpr hB).mul hA
  have hspec_eq : Inv.inv '' spectrum ℂ (B⁻¹ * A) = spectrum ℂ (A⁻¹ * B) := by
    rw [spectrum_inv_mul_eq_inv_spectrum_inv_mul hA hB, ← Set.image_comp]
    simp
  exact analyticOnNhd_dualScalar
    (fun z hz h0 ↦ spectrum.zero_notMem ℂ hYunit (h0 ▸ hz))
    (hspec_eq.symm ▸ hf)

/-- **Duality identity for primary matrix functions:** for invertible `A, B : Matrix n n ℂ` and `f`
analytic on `spectrum ℂ (A⁻¹ * B)`,
`A * f(A⁻¹ * B) = B * dualScalar(f)(B⁻¹ * A)`. -/
theorem mul_holomorphicCalculus_inv_mul_eq_mul_holomorphicCalculus_dualScalar
    {f : ℂ → ℂ} {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ (A⁻¹ * B))) :
    A * TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf) =
      B * TauCeti.holomorphicCalculus (B⁻¹ * A)
        (TauCeti.holomorphicGerms.ofFun (dualScalar f)
          (analyticOnNhd_dualScalar_of_inv_mul hA hB hf)) := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hYunit : IsUnit (B⁻¹ * A) := (Matrix.isUnit_nonsing_inv_iff.mpr hB).mul hA
  have hYinv : (B⁻¹ * A)⁻¹ = A⁻¹ * B := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hBdet]
  have h0Y : ∀ z ∈ spectrum ℂ (B⁻¹ * A), z ≠ 0 :=
    fun z hz h0 ↦ spectrum.zero_notMem ℂ hYunit (h0 ▸ hz)
  have hinv_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z⁻¹) (spectrum ℂ (B⁻¹ * A)) :=
    fun z hz ↦ analyticAt_id.inv (h0Y z hz)
  have hinv_calc : TauCeti.holomorphicCalculus (B⁻¹ * A)
      (TauCeti.holomorphicGerms.ofFun (fun z : ℂ ↦ z⁻¹) hinv_an) = A⁻¹ * B := by
    have h := TauCeti.holomorphicCalculus_ofFun_inv (B⁻¹ * A) id analyticOnNhd_id h0Y
    rw [TauCeti.holomorphicCalculus_id, ← Matrix.nonsing_inv_eq_ringInverse, hYinv] at h
    exact h
  have hf_comp_an : AnalyticOnNhd ℂ (f ∘ fun z : ℂ ↦ z⁻¹) (spectrum ℂ (B⁻¹ * A)) := by
    refine hf.comp hinv_an ?_
    intro z hz
    rw [spectrum_inv_mul_eq_inv_spectrum_inv_mul hA hB] at hz
    rcases hz with ⟨w, hw, rfl⟩
    simpa only [inv_inv] using hw
  have hcomp_calc : TauCeti.holomorphicCalculus (B⁻¹ * A)
      (TauCeti.holomorphicGerms.ofFun (f ∘ fun z : ℂ ↦ z⁻¹) hf_comp_an) =
      TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf) := by
    have hf' : AnalyticOnNhd ℂ f (spectrum ℂ (TauCeti.holomorphicCalculus (B⁻¹ * A)
        (TauCeti.holomorphicGerms.ofFun (fun z : ℂ ↦ z⁻¹) hinv_an))) := by
      rwa [hinv_calc]
    rw [← PaperLib.holomorphicCalculus_comp_ofFun (B⁻¹ * A) hinv_an hf']
    exact PaperLib.holomorphicCalculus_ofFun_congr_left hinv_calc hf' hf
  have hfd : AnalyticOnNhd ℂ (dualScalar f) (spectrum ℂ (B⁻¹ * A)) :=
    analyticOnNhd_dualScalar_of_inv_mul hA hB hf
  have hdual_eq : TauCeti.holomorphicGerms.ofFun (dualScalar f) hfd =
      TauCeti.holomorphicGerms.ofFun id analyticOnNhd_id *
        TauCeti.holomorphicGerms.ofFun (f ∘ fun z : ℂ ↦ z⁻¹) hf_comp_an := by
    rw [← TauCeti.holomorphicGerms.ofFun_mul]
    rfl
  have hdual : TauCeti.holomorphicCalculus (B⁻¹ * A)
      (TauCeti.holomorphicGerms.ofFun (dualScalar f) hfd) =
      (B⁻¹ * A) * TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf) := by
    rw [hdual_eq, map_mul, TauCeti.holomorphicCalculus_id, hcomp_calc]
  rw [hdual, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mul]

end Duality

/-! ## Positive-definite square-root similarity and real diagonalizability -/

section PosDefReduction

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Square-root conjugation identity:** for positive-definite `A` and any square matrix `B`,
`A⁻¹ * B = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A`. -/
theorem PosDef.inv_mul_eq_conj_hermitian {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.PosDef) (B : Matrix n n 𝕜) :
    A⁻¹ * B = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
  have hsqrt_det : IsUnit (CFC.sqrt A).det := hA.isUnit_det_sqrt
  calc A⁻¹ * B
      = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * B := by rw [hA.posSemidef.inv_sqrt_mul_inv_sqrt]
    _ = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ * B) * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
        rw [Matrix.nonsing_inv_mul _ hsqrt_det, Matrix.mul_one]
    _ = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        simp only [Matrix.mul_assoc]

/-- If `A` is positive definite and `B` is Hermitian, then `A⁻¹ * B` is diagonalizable with real
eigenvalues. -/
theorem PosDef.exists_isUnit_conj_diagonal_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ (Z : Matrix n n 𝕜) (d : n → ℝ),
      IsUnit Z ∧ A⁻¹ * B = Z * diagonal (RCLike.ofReal ∘ d) * Z⁻¹ := by
  let H := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
  have hH : H.IsHermitian := Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hsqrt_det : IsUnit (CFC.sqrt A).det := hA.isUnit_det_sqrt
  have hsqrt_unit : IsUnit (CFC.sqrt A) := (Matrix.isUnit_iff_isUnit_det _).mpr hsqrt_det
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  let Z : Matrix n n 𝕜 := (CFC.sqrt A)⁻¹ * U
  have hZ_unit : IsUnit Z := hinv_unit.mul hU_unit
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self _)
  have hZ_inv : Z⁻¹ = star U * CFC.sqrt A := by
    rw [Matrix.mul_inv_rev, hU_inv, Matrix.nonsing_inv_nonsing_inv _ hsqrt_det]
  refine ⟨Z, hH.eigenvalues, hZ_unit, ?_⟩
  rw [PosDef.inv_mul_eq_conj_hermitian hA B, hZ_inv]
  conv_lhs =>
    rw [show (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ = H from rfl, hH.spectral_theorem,
      Unitary.conjStarAlgAut_apply]
  simp only [Z, U, Matrix.mul_assoc]

/-- For positive-definite `A` and Hermitian `B`, the spectrum of `A⁻¹ * B` coincides with the real
image of the spectrum of `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.spectrum_inv_mul_eq_ofReal_image {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    spectrum 𝕜 (A⁻¹ * B) =
      RCLike.ofReal '' spectrum ℝ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  have hsqrt_det : IsUnit (CFC.sqrt A).det := hA.isUnit_det_sqrt
  have hsqrt_unit : IsUnit (CFC.sqrt A) := (Matrix.isUnit_iff_isUnit_det _).mpr hsqrt_det
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  have hconj : A⁻¹ * B =
      ((hinv_unit.unit : Matrix n n 𝕜) *
        ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
        ((hinv_unit.unit⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)) := by
    have hinv_eq : ((hinv_unit.unit⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = CFC.sqrt A := by
      simp [Matrix.nonsing_inv_nonsing_inv _ hsqrt_det]
    rw [hinv_eq]
    exact PosDef.inv_mul_eq_conj_hermitian hA B
  rw [hconj, spectrum.units_conjugate,
    (Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).spectrum_eq_image_range,
    (Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).spectrum_real_eq_range_eigenvalues]

/-- For positive-definite `A : Matrix n n ℂ` and any `B : Matrix n n ℂ`,
`(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` has the same complex spectrum as `A⁻¹ * B`. -/
theorem PosDef.spectrum_inv_sqrt_mul_mul_inv_sqrt {A : Matrix n n ℂ}
    (hA : A.PosDef) (B : Matrix n n ℂ) :
    spectrum ℂ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) = spectrum ℂ (A⁻¹ * B) := by
  have hsqrt_det : IsUnit (CFC.sqrt A).det := hA.isUnit_det_sqrt
  have hsqrt_unit : IsUnit (CFC.sqrt A) := (Matrix.isUnit_iff_isUnit_det _).mpr hsqrt_det
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  have hinv_inv : ((CFC.sqrt A)⁻¹)⁻¹ = CFC.sqrt A := Matrix.nonsing_inv_nonsing_inv _ hsqrt_det
  have h := spectrum_conj_eq (A := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) hinv_unit
  rw [hinv_inv, ← PosDef.inv_mul_eq_conj_hermitian hA B] at h
  exact h.symm

/-- **Square-root reduction for primary matrix functions:** for positive-definite `A : Matrix n n ℂ`
and any `B : Matrix n n ℂ`,
`A * f(A⁻¹ * B) = CFC.sqrt A * f((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A`. -/
theorem PosDef.mul_holomorphicCalculus_inv_mul_eq_sqrt_mul {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hA : A.PosDef) (B : Matrix n n ℂ)
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ (A⁻¹ * B))) :
    A * TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf) =
      CFC.sqrt A *
        TauCeti.holomorphicCalculus ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)
          (TauCeti.holomorphicGerms.ofFun f
            ((PosDef.spectrum_inv_sqrt_mul_mul_inv_sqrt hA B).symm ▸ hf)) *
        CFC.sqrt A := by
  have hsqrt_det : IsUnit (CFC.sqrt A).det := hA.isUnit_det_sqrt
  have hsqrt_unit : IsUnit (CFC.sqrt A) := (Matrix.isUnit_iff_isUnit_det _).mpr hsqrt_det
  have hinv_unit : IsUnit (CFC.sqrt A)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hsqrt_unit
  have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hinv_inv : ((CFC.sqrt A)⁻¹)⁻¹ = CFC.sqrt A := Matrix.nonsing_inv_nonsing_inv _ hsqrt_det
  have hfH : AnalyticOnNhd ℂ f (spectrum ℂ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)) :=
    (PosDef.spectrum_inv_sqrt_mul_mul_inv_sqrt hA B).symm ▸ hf
  have hconj_eq : A⁻¹ * B = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
      ((CFC.sqrt A)⁻¹)⁻¹ := by
    rw [hinv_inv]
    exact PosDef.inv_mul_eq_conj_hermitian hA B
  have hconj_pf : TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf) =
      (CFC.sqrt A)⁻¹ *
        TauCeti.holomorphicCalculus ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)
          (TauCeti.holomorphicGerms.ofFun f hfH) *
        CFC.sqrt A := by
    rw [PaperLib.holomorphicCalculus_ofFun_congr_left hconj_eq hf
        ((spectrum_conj_eq hinv_unit).symm ▸ hfH),
      holomorphicCalculus_conj hinv_unit hfH, hinv_inv]
  calc A * TauCeti.holomorphicCalculus (A⁻¹ * B) (TauCeti.holomorphicGerms.ofFun f hf)
      = (CFC.sqrt A * CFC.sqrt A) *
          ((CFC.sqrt A)⁻¹ *
            TauCeti.holomorphicCalculus ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)
              (TauCeti.holomorphicGerms.ofFun f hfH) *
            CFC.sqrt A) := by
        rw [hsqrt_sq, hconj_pf]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) *
          TauCeti.holomorphicCalculus ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)
            (TauCeti.holomorphicGerms.ofFun f hfH) *
          CFC.sqrt A := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A *
          TauCeti.holomorphicCalculus ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)
            (TauCeti.holomorphicGerms.ofFun f hfH) *
          CFC.sqrt A := by
        rw [Matrix.mul_nonsing_inv _ hsqrt_det, Matrix.mul_one]

end PosDefReduction

/-! ## Concrete `Fin 2` witnesses -/

section Witnesses

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Upper unitriangular similarity matrix `[[1, 1], [0, 1]]` for the diagonalizable witness. -/
private def diagWitnessZFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise evaluation of `diagWitnessZFin2`. -/
private theorem diagWitnessZFin2_apply (i j : Fin 2) :
    diagWitnessZFin2 i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [diagWitnessZFin2]; rfl

/-- Diagonalizable non-normal `2 × 2` matrix `Z * diag(2, 5) * Z⁻¹ = [[2, 3], [0, 5]]`. -/
private def diagWitnessFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 1 then 5 else 0

/-- Entrywise evaluation of `diagWitnessFin2`. -/
private theorem diagWitnessFin2_apply (i j : Fin 2) :
    diagWitnessFin2 i j =
      if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 1 then 5 else 0 := by
  rw [diagWitnessFin2]; rfl

/-- Invertibility of `diagWitnessZFin2`. -/
private theorem isUnit_diagWitnessZFin2 : IsUnit diagWitnessZFin2 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : diagWitnessZFin2.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [diagWitnessZFin2_apply]
  rw [hdet]
  exact isUnit_one

/-- Closed-form inverse of `diagWitnessZFin2`. -/
private theorem diagWitnessZFin2_inv :
    diagWitnessZFin2⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagWitnessZFin2_apply]

/-- Diagonalization identity `diagWitnessFin2 = Z * diag(2, 5) * Z⁻¹`. -/
private theorem diagWitnessFin2_eq :
    diagWitnessFin2 = diagWitnessZFin2 * diagonal ![2, 5] * diagWitnessZFin2⁻¹ := by
  rw [diagWitnessZFin2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagWitnessFin2_apply, diagWitnessZFin2_apply]
  norm_num

-- Diagonalizable non-normal `Fin 2` witness: `diagWitnessFin2` is non-normal, has spectrum
-- `{2, 5}`, and `TauCeti.holomorphicCalculus diagWitnessFin2 (ofFun f hf)` has `(0, 1)` entry
-- `f 5 - f 2`.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (spectrum ℂ diagWitnessFin2)) :
    diagWitnessFin2 * diagWitnessFin2ᴴ ≠ diagWitnessFin2ᴴ * diagWitnessFin2 ∧
      spectrum ℂ diagWitnessFin2 = {2, 5} ∧
      TauCeti.holomorphicCalculus diagWitnessFin2 (TauCeti.holomorphicGerms.ofFun f hf) =
        diagWitnessZFin2 * diagonal (f ∘ ![2, 5]) * diagWitnessZFin2⁻¹ ∧
      TauCeti.holomorphicCalculus diagWitnessFin2 (TauCeti.holomorphicGerms.ofFun f hf) 0 1 =
        f 5 - f 2 := by
  have hnn : diagWitnessFin2 * diagWitnessFin2ᴴ ≠ diagWitnessFin2ᴴ * diagWitnessFin2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      diagWitnessFin2_apply] at h00
  have hspec : spectrum ℂ diagWitnessFin2 = {2, 5} := by
    rw [diagWitnessFin2_eq, spectrum_conj_eq isUnit_diagWitnessZFin2, spectrum_diagonal]
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hpf := holomorphicCalculus_eq_conj_diagonal isUnit_diagWitnessZFin2 diagWitnessFin2_eq hf
  have h01 : TauCeti.holomorphicCalculus diagWitnessFin2
      (TauCeti.holomorphicGerms.ofFun f hf) 0 1 = f 5 - f 2 := by
    rw [hpf, diagWitnessZFin2_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    simp [diagWitnessZFin2_apply]
    ring
  exact ⟨hnn, hspec, hpf, h01⟩

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]`. -/
private def jordanBlockFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Entrywise evaluation of `jordanBlockFin2`. -/
private theorem jordanBlockFin2_apply (i j : Fin 2) :
    jordanBlockFin2 i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [jordanBlockFin2]; rfl

/-- Nilpotence of `jordanBlockFin2`: `jordanBlockFin2 ^ 2 = 0`. -/
private theorem jordanBlockFin2_sq : jordanBlockFin2 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, jordanBlockFin2_apply]

/-- Spectrum of `jordanBlockFin2`: `spectrum ℂ jordanBlockFin2 = {0}`. -/
private theorem spectrum_jordanBlockFin2 : spectrum ℂ jordanBlockFin2 = {0} := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.isUnit_iff_isUnit_det]
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2).det = z * z := by
    rw [Matrix.det_fin_two]
    simp [jordanBlockFin2_apply]
  rw [hdet, isUnit_iff_ne_zero, mul_self_ne_zero, not_not, Set.mem_singleton_iff]

-- Non-diagonalizable Jordan-block `Fin 2` witness: `jordanBlockFin2` is nilpotent with
-- spectrum `{0}`, is not diagonalizable, and satisfies
-- `holomorphicCalculus jordanBlockFin2 (ofFun f hf) = f 0 • 1 + deriv f 0 • jordanBlockFin2`
-- (in particular `exp(jordanBlockFin2) = 1 + jordanBlockFin2`).
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (spectrum ℂ jordanBlockFin2)) :
    jordanBlockFin2 ^ 2 = 0 ∧
      spectrum ℂ jordanBlockFin2 = {0} ∧
      (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
        IsUnit Z ∧ jordanBlockFin2 = Z * diagonal d * Z⁻¹) ∧
      TauCeti.holomorphicCalculus jordanBlockFin2 (TauCeti.holomorphicGerms.ofFun f hf) =
        f 0 • 1 + deriv f 0 • jordanBlockFin2 ∧
      TauCeti.holomorphicCalculus jordanBlockFin2
          (TauCeti.holomorphicGerms.ofFun Complex.exp
            ((Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ).mono
              (subset_univ _))) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanBlockFin2 := by
  have hJ2 : jordanBlockFin2 ^ 2 = 0 := jordanBlockFin2_sq
  have hspec : spectrum ℂ jordanBlockFin2 = {0} := spectrum_jordanBlockFin2
  have hnot_diag : ¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit Z ∧ jordanBlockFin2 = Z * diagonal d * Z⁻¹ := by
    rintro ⟨Z, d, hZ, hEq⟩
    have hspec_d : spectrum ℂ (diagonal d) = {0} := by
      rw [← spectrum_conj_eq hZ, ← hEq, hspec]
    have hd0 : d = 0 := by
      ext i
      have hi : d i ∈ ({0} : Set ℂ) := by
        rw [← hspec_d, spectrum_diagonal]
        exact ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mp hi
    have hdiag0 : diagonal (0 : Fin 2 → ℂ) = 0 := by ext; simp
    rw [hd0, hdiag0, Matrix.mul_zero, Matrix.zero_mul] at hEq
    have h01 := congrFun (congrFun hEq 0) 1
    simp [jordanBlockFin2_apply] at h01
  have hformula : ∀ {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (spectrum ℂ jordanBlockFin2)),
      TauCeti.holomorphicCalculus jordanBlockFin2 (TauCeti.holomorphicGerms.ofFun φ hφ) =
        φ 0 • 1 + deriv φ 0 • jordanBlockFin2 := by
    intro φ hφ
    let V : Set ℂ := {z | AnalyticAt ℂ φ z}
    have hV : IsOpen V := isOpen_analyticAt ℂ φ
    have h0V : (0 : ℂ) ∈ V := hφ 0 (hspec ▸ rfl)
    have hJV : spectrum ℂ jordanBlockFin2 ⊆ V := fun z hz ↦ hφ z hz
    have hφV : DifferentiableOn ℂ φ V := fun z hz ↦ hz.differentiableAt.differentiableWithinAt
    have hd1 : DifferentiableOn ℂ (dslope φ 0) V :=
      (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).mpr hφV
    have hd2 : DifferentiableOn ℂ (dslope (dslope φ 0) 0) V :=
      (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).mpr hd1
    have hd2_an : AnalyticOnNhd ℂ (dslope (dslope φ 0) 0) (spectrum ℂ jordanBlockFin2) :=
      (hd2.analyticOnNhd hV).mono hJV
    have hsq_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2) (spectrum ℂ jordanBlockFin2) :=
      analyticOnNhd_id.pow 2
    have hlin_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ φ 0 + deriv φ 0 * z)
        (spectrum ℂ jordanBlockFin2) :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
    have hrem_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2 * dslope (dslope φ 0) 0 z)
        (spectrum ℂ jordanBlockFin2) :=
      hsq_an.mul hd2_an
    have hexp : Set.EqOn φ (fun z ↦ (φ 0 + deriv φ 0 * z) +
        z ^ 2 * dslope (dslope φ 0) 0 z) V := fun z _ ↦ by
      have h1 := sub_smul_dslope φ 0 z
      have h2 := sub_smul_dslope (dslope φ 0) 0 z
      simp only [sub_zero, smul_eq_mul, dslope_same] at h1 h2 ⊢
      linear_combination -h1 - z * h2
    have hgerm : TauCeti.holomorphicGerms.ofFun φ hφ =
        algebraMap ℂ _ (φ 0) + deriv φ 0 • TauCeti.holomorphicGerms.ofFun id analyticOnNhd_id +
          TauCeti.holomorphicGerms.ofFun id analyticOnNhd_id ^ 2 *
            TauCeti.holomorphicGerms.ofFun (dslope (dslope φ 0) 0) hd2_an := by
      rw [TauCeti.holomorphicGerms.ofFun_eq_of_eqOn hφ (hlin_an.add hrem_an) hV hJV hexp]
      rw [← TauCeti.holomorphicGerms.ofFun_const, ← TauCeti.holomorphicGerms.ofFun_smul,
        ← TauCeti.holomorphicGerms.ofFun_pow, ← TauCeti.holomorphicGerms.ofFun_mul,
        ← TauCeti.holomorphicGerms.ofFun_add, ← TauCeti.holomorphicGerms.ofFun_add]
      rfl
    rw [hgerm, map_add, map_add, map_smul, map_mul, map_pow, AlgHom.commutes,
      TauCeti.holomorphicCalculus_id, Algebra.algebraMap_eq_smul_one, hJ2, Matrix.zero_mul,
      add_zero]
  have hpf := hformula hf
  have hexp_J : TauCeti.holomorphicCalculus jordanBlockFin2
      (TauCeti.holomorphicGerms.ofFun Complex.exp
        ((Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ).mono
          (subset_univ _))) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanBlockFin2 := by
    rw [hformula, Complex.exp_zero, one_smul, Complex.deriv_exp, Complex.exp_zero, one_smul]
  exact ⟨hJ2, hspec, hnot_diag, hpf, hexp_J⟩

/-- Diagonal positive-definite `2 × 2` matrix `diag(1, 2)` for the non-commuting dual witness. -/
private def dualWitnessAFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, 2]

/-- Entrywise evaluation of `dualWitnessAFin2`. -/
private theorem dualWitnessAFin2_apply (i j : Fin 2) :
    dualWitnessAFin2 i j = diagonal (![(1 : ℂ), 2]) i j := by
  rw [dualWitnessAFin2]

/-- Symmetric positive-definite `2 × 2` matrix `[[2, 1], [1, 1]]` not commuting with
`dualWitnessAFin2`. -/
private def dualWitnessBFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 1

/-- Entrywise evaluation of `dualWitnessBFin2`. -/
private theorem dualWitnessBFin2_apply (i j : Fin 2) :
    dualWitnessBFin2 i j = if i = j then (if i = 0 then 2 else 1) else 1 := by
  rw [dualWitnessBFin2]; rfl

-- Non-commuting dual-identity `Fin 2` witness: `dualWitnessAFin2` and `dualWitnessBFin2`
-- are invertible positive-definite matrices that do not commute (`A * B ≠ B * A` and
-- `A⁻¹ * B ≠ B⁻¹ * A`), satisfying the dual identity
-- `A * f(A⁻¹ * B) = B * dualScalar(f)(B⁻¹ * A)` and the square-root Hermitian similarity reduction.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (spectrum ℂ (dualWitnessAFin2⁻¹ * dualWitnessBFin2))) :
    IsUnit dualWitnessAFin2 ∧ IsUnit dualWitnessBFin2 ∧
      dualWitnessAFin2.PosDef ∧ dualWitnessBFin2.IsHermitian ∧
      dualWitnessAFin2 * dualWitnessBFin2 ≠ dualWitnessBFin2 * dualWitnessAFin2 ∧
      dualWitnessAFin2⁻¹ * dualWitnessBFin2 ≠ dualWitnessBFin2⁻¹ * dualWitnessAFin2 ∧
      (∃ hfd : AnalyticOnNhd ℂ (dualScalar f) (spectrum ℂ (dualWitnessBFin2⁻¹ * dualWitnessAFin2)),
        dualWitnessAFin2 *
            TauCeti.holomorphicCalculus (dualWitnessAFin2⁻¹ * dualWitnessBFin2)
              (TauCeti.holomorphicGerms.ofFun f hf) =
          dualWitnessBFin2 *
            TauCeti.holomorphicCalculus (dualWitnessBFin2⁻¹ * dualWitnessAFin2)
              (TauCeti.holomorphicGerms.ofFun (dualScalar f) hfd)) ∧
      (∃ hfH : AnalyticOnNhd ℂ f
          (spectrum ℂ ((CFC.sqrt dualWitnessAFin2)⁻¹ * dualWitnessBFin2 *
            (CFC.sqrt dualWitnessAFin2)⁻¹)),
        dualWitnessAFin2 *
            TauCeti.holomorphicCalculus (dualWitnessAFin2⁻¹ * dualWitnessBFin2)
              (TauCeti.holomorphicGerms.ofFun f hf) =
          CFC.sqrt dualWitnessAFin2 *
            TauCeti.holomorphicCalculus ((CFC.sqrt dualWitnessAFin2)⁻¹ * dualWitnessBFin2 *
              (CFC.sqrt dualWitnessAFin2)⁻¹)
              (TauCeti.holomorphicGerms.ofFun f hfH) *
            CFC.sqrt dualWitnessAFin2) := by
  have hA_unit : IsUnit dualWitnessAFin2 := by
    rw [Matrix.isUnit_iff_isUnit_det, dualWitnessAFin2, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, isUnit_iff_ne_zero]
  have hB_unit : IsUnit dualWitnessBFin2 := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [dualWitnessBFin2_apply]; norm_num
  have hA_pos : dualWitnessAFin2.PosDef := by
    rw [dualWitnessAFin2, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hB_herm : dualWitnessBFin2.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dualWitnessBFin2_apply]
  have hnc1 : dualWitnessAFin2 * dualWitnessBFin2 ≠ dualWitnessBFin2 * dualWitnessAFin2 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply,
      dualWitnessBFin2_apply] at h01
  have hnc2 : dualWitnessAFin2⁻¹ * dualWitnessBFin2 ≠ dualWitnessBFin2⁻¹ * dualWitnessAFin2 := by
    intro h
    have hAinv : dualWitnessAFin2⁻¹ = diagonal ![1, 2⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply]
    have hBinv : dualWitnessBFin2⁻¹ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else 2) else -1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessBFin2_apply] <;> norm_num
    have h01 := congrFun (congrFun h 0) 1
    rw [hAinv, hBinv] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two, dualWitnessAFin2_apply,
      dualWitnessBFin2_apply] at h01
    norm_num at h01
  exact ⟨hA_unit, hB_unit, hA_pos, hB_herm, hnc1, hnc2,
    ⟨_, mul_holomorphicCalculus_inv_mul_eq_mul_holomorphicCalculus_dualScalar hA_unit hB_unit hf⟩,
    ⟨_, PosDef.mul_holomorphicCalculus_inv_mul_eq_sqrt_mul hA_pos dualWitnessBFin2 hf⟩⟩

end Witnesses

end PaperLib.Matrix

end
