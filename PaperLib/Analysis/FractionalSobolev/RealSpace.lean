module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Real Fractional Sobolev Hilbert Spaces

For a finite-dimensional real inner product space `E` and order `s : ℝ`, `PaperLib.RealFracSobolev`
is the real fractional Sobolev Hilbert space built on `TemperedDistribution.realSobolevSubmodule`,
namely real `L²` functions whose complexification lies in Mathlib's `H^{s,2}(E, ℂ)`.

For `0 ≤ s`, the Fourier weight `ξ ↦ (2π‖ξ‖)^s` defines a bounded real-linear map
`weightedFourier : RealFracSobolev E s →L[ℝ] Lp ℂ 2 volume`, yielding
`fracDirichletForm u v = Re ⟪weightedFourier u, weightedFourier v⟫_ℂ` and
`fracSeminormSq u = ‖weightedFourier u‖² = ∫ (2π‖ξ‖)^{2s} ‖𝓕 u(ξ)‖² dξ`. (For `s < 0`,
`weightedFourier` defaults to `0`, so the inner product reduces to the `L²` inner product; every
Fourier-integral formula and two-sided Bessel equivalence explicitly requires `0 ≤ s`.) With
`⟪u, v⟫_ℝ = fracDirichletForm u v + ⟪u.toLp, v.toLp⟫_ℝ`, `RealFracSobolev E s` is a real Hilbert
space with explicit two-sided norm equivalence to `H^{s,2}(E, ℂ)` for `0 ≤ s`, smooth compactly
supported elements (`ofCompactSupport`), nontriviality on nonempty open sets, weak sequential
compactness, Hilbert splitting, local Rellich compactness (`0 < s`), and a.e. subsequences.

## Main declarations

* `PaperLib.RealFracSobolev`, `PaperLib.RealFracSobolev.toRealSobolevSubmoduleEquiv`,
  `PaperLib.RealFracSobolev.toBessel`, `PaperLib.RealFracSobolev.fourierLp`:
  carrier, equivalence with `realSobolevSubmodule`, Bessel embedding, and `L²` Fourier transform.
* `PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae`,
  `PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier`,
  `PaperLib.RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier`:
  Fourier-weight characterizations of real `H^{s,2}` membership.
* `PaperLib.RealFracSobolev.weightedFourier`, `PaperLib.RealFracSobolev.fracDirichletForm`,
  `PaperLib.RealFracSobolev.fracSeminormSq`,
  `PaperLib.RealFracSobolev.fracDirichletForm_eq_integral`,
  `PaperLib.RealFracSobolev.fracSeminormSq_eq_integral`:
  homogeneous fractional Dirichlet bilinear form and seminorm.
* `PaperLib.RealFracSobolev.instInnerProductSpace`, `PaperLib.RealFracSobolev.instCompleteSpace`,
  `PaperLib.RealFracSobolev.norm_toBessel_le`, `PaperLib.RealFracSobolev.norm_le_norm_toBessel`,
  `PaperLib.RealFracSobolev.toLpCLM`, `PaperLib.RealFracSobolev.toBesselCLM`,
  `PaperLib.RealFracSobolev.weightedFourierCLM`:
  real Hilbert space structure, completeness, Bessel norm equivalence, and continuous linear maps.
* `PaperLib.RealFracSobolev.ofCompactSupport`,
  `PaperLib.RealFracSobolev.exists_nonzero_supported_in_open`,
  `PaperLib.RealFracSobolev.exists_weak_tendsto_subseq`,
  `PaperLib.RealFracSobolev.tendsto_fracSeminormSq_sub_of_weak`,
  `PaperLib.RealFracSobolev.tendsto_toLp_norm_sq_sub_of_weak`,
  `PaperLib.RealFracSobolev.tendsto_setIntegral_sq_sub_zero_of_weak`,
  `PaperLib.RealFracSobolev.exists_subseq_ae_tendsto_of_weak`:
  compactly supported elements, nontriviality, weak compactness, splitting, and Rellich compactness.
-/

public section

noncomputable section

namespace PaperLib

open TauCeti
open Filter MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap Topology

section RealHelpers

private theorem rpow_two_mul_eq_sq_rpow {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    a ^ (2 * r) = (a ^ 2) ^ r := by rw [Real.rpow_mul ha, Real.rpow_two]

private theorem two_pi_mul_rpow_le_jb {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (2 * π * x) ^ s ≤ (2 * π) ^ s * (1 + x ^ 2) ^ (s / 2) := by
  rw [Real.mul_rpow (by positivity) hx,
    show x ^ s = (x ^ 2) ^ (s / 2) by rw [← rpow_two_mul_eq_sq_rpow hx]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sq_nonneg x) (by linarith) (by linarith)) (by positivity)

private theorem jb_sq_le_two_rpow_mul {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (1 + x ^ 2) ^ s ≤ 2 ^ s * ((2 * π * x) ^ (2 * s) + 1) := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  by_cases h : x ^ 2 ≤ 1
  · calc (1 + x ^ 2) ^ s ≤ 2 ^ s * (0 + 1) := by
          simpa using Real.rpow_le_rpow (by positivity) (by linarith : 1 + x ^ 2 ≤ 2) hs
      _ ≤ 2 ^ s * ((2 * π * x) ^ (2 * s) + 1) := by gcongr; positivity
  · push Not at h
    have hb : (2 * x ^ 2) ^ s = 2 ^ s * x ^ (2 * s) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg x), rpow_two_mul_eq_sq_rpow hx]
    have hc : x ^ (2 * s) ≤ (2 * π * x) ^ (2 * s) :=
      Real.rpow_le_rpow hx (by nlinarith) (by linarith)
    calc (1 + x ^ 2) ^ s ≤ 2 ^ s * x ^ (2 * s) :=
          hb ▸ Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ ≤ 2 ^ s * (2 * π * x) ^ (2 * s) := by gcongr
      _ ≤ 2 ^ s * ((2 * π * x) ^ (2 * s) + 1) := by gcongr; linarith

end RealHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The real fractional Sobolev Hilbert space `H^s(E; ℝ)` of order `s : ℝ`, consisting of real
`L²(E)` functions whose complexification belongs to Mathlib's Bessel potential space
`H^{s,2}(E, ℂ)`. -/
@[ext]
structure RealFracSobolev (s : ℝ) where
  /-- The underlying real `L²` function. -/
  toLp : Lp ℝ 2 (volume : Measure E)
  /-- Membership of the complexified tempered distribution in `H^{s,2}(E, ℂ)`. -/
  mem_sobolev : TemperedDistribution.MemSobolev s 2
    (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp toLp))

namespace RealFracSobolev

section Algebraic

variable {s : ℝ}

/-- Coercion to a pointwise representative `E → ℝ` via the underlying `L²` function. -/
instance : CoeFun (RealFracSobolev E s) (fun _ ↦ E → ℝ) where coe u := u.toLp

@[simp] theorem coe_apply (u : RealFracSobolev E s) (x : E) : u x = u.toLp x := by rfl

theorem toLp_injective : Function.Injective (toLp (E := E) (s := s)) := fun _ _ h ↦
  RealFracSobolev.ext h

/-- The underlying `L²` function belongs to `TemperedDistribution.realSobolevSubmodule E s 2`. -/
theorem mem_realSobolevSubmodule (u : RealFracSobolev E s) :
    u.toLp ∈ TemperedDistribution.realSobolevSubmodule E s 2 :=
  TemperedDistribution.mem_realSobolevSubmodule.mpr u.mem_sobolev

/-- Zero element of `RealFracSobolev E s`. -/
instance : Zero (RealFracSobolev E s) where
  zero := ⟨0, TemperedDistribution.mem_realSobolevSubmodule.mp
    (TemperedDistribution.realSobolevSubmodule E s 2).zero_mem⟩

/-- Addition on `RealFracSobolev E s`. -/
instance : Add (RealFracSobolev E s) where
  add u v := ⟨u.toLp + v.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).add_mem
      u.mem_realSobolevSubmodule v.mem_realSobolevSubmodule)⟩

/-- Negation on `RealFracSobolev E s`. -/
instance : Neg (RealFracSobolev E s) where
  neg u := ⟨-u.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).neg_mem u.mem_realSobolevSubmodule)⟩

/-- Subtraction on `RealFracSobolev E s`. -/
instance : Sub (RealFracSobolev E s) where
  sub u v := ⟨u.toLp - v.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).sub_mem
      u.mem_realSobolevSubmodule v.mem_realSobolevSubmodule)⟩

/-- Real scalar multiplication on `RealFracSobolev E s`. -/
instance : SMul ℝ (RealFracSobolev E s) where
  smul c u := ⟨c • u.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).smul_mem c u.mem_realSobolevSubmodule)⟩

/-- Natural scalar multiplication on `RealFracSobolev E s`. -/
instance : SMul ℕ (RealFracSobolev E s) where
  smul n u := ⟨n • u.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).toAddSubmonoid.nsmul_mem
      u.mem_realSobolevSubmodule n)⟩

/-- Integer scalar multiplication on `RealFracSobolev E s`. -/
instance : SMul ℤ (RealFracSobolev E s) where
  smul n u := ⟨n • u.toLp, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((TemperedDistribution.realSobolevSubmodule E s 2).toAddSubgroup.zsmul_mem
      u.mem_realSobolevSubmodule n)⟩

@[simp] theorem toLp_zero : (0 : RealFracSobolev E s).toLp = 0 := by rfl

@[simp] theorem toLp_add (u v : RealFracSobolev E s) : (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp] theorem toLp_neg (u : RealFracSobolev E s) : (-u).toLp = -u.toLp := by rfl

@[simp] theorem toLp_sub (u v : RealFracSobolev E s) : (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp] theorem toLp_smul (c : ℝ) (u : RealFracSobolev E s) : (c • u).toLp = c • u.toLp := by rfl

/-- Additive commutative group structure on `RealFracSobolev E s`. -/
instance instAddCommGroup : AddCommGroup (RealFracSobolev E s) :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `RealFracSobolev E s`. -/
instance instModuleReal : Module ℝ (RealFracSobolev E s) :=
  fast_instance% toLp_injective.module ℝ
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

variable (E s) in
/-- Canonical real-linear equivalence between `RealFracSobolev E s` and
`TemperedDistribution.realSobolevSubmodule E s 2`. -/
def toRealSobolevSubmoduleEquiv :
    RealFracSobolev E s ≃ₗ[ℝ] TemperedDistribution.realSobolevSubmodule E s 2 where
  toFun u := ⟨u.toLp, u.mem_realSobolevSubmodule⟩
  invFun u := ⟨u.val, TemperedDistribution.mem_realSobolevSubmodule.mp u.property⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem toRealSobolevSubmoduleEquiv_apply (u : RealFracSobolev E s) :
    (toRealSobolevSubmoduleEquiv E s u : Lp ℝ 2 (volume : Measure E)) = u.toLp := by rfl

@[simp] theorem toRealSobolevSubmoduleEquiv_symm_apply
    (u : TemperedDistribution.realSobolevSubmodule E s 2) :
    ((toRealSobolevSubmoduleEquiv E s).symm u).toLp = u.val := by rfl

end Algebraic

section FourierCharacterization

variable {s : ℝ}

private def ofRealLpCLM : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure E)

private theorem norm_ofRealLp (f : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]

private theorem ofReal_compLp_zero :
    Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure E)) = 0 :=
  map_zero (ofRealLpCLM (E := E))

private theorem ofReal_compLp_add (f g : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (f + g) = Complex.ofRealCLM.compLp f + Complex.ofRealCLM.compLp g :=
  map_add (ofRealLpCLM (E := E)) f g

private theorem ofReal_compLp_neg (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (-f) = -Complex.ofRealCLM.compLp f :=
  map_neg (ofRealLpCLM (E := E)) f

private theorem ofReal_compLp_sub (f g : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (f - g) = Complex.ofRealCLM.compLp f - Complex.ofRealCLM.compLp g :=
  map_sub (ofRealLpCLM (E := E)) f g

private theorem ofReal_compLp_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (c • f) = (c : ℂ) • Complex.ofRealCLM.compLp f :=
  (map_smul (ofRealLpCLM (E := E)) c f).trans (Complex.coe_smul _ _).symm

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

/-- Canonical real-linear injection into Mathlib's complex Bessel potential space
`BesselPotentialSpace E ℂ s 2`. -/
def toBessel (u : RealFracSobolev E s) : H^{s}(E) := u.mem_sobolev.toBesselPotentialSpace

/-- Definitional formula for `RealFracSobolev.toBessel`. -/
theorem toBessel_def (u : RealFracSobolev E s) :
    u.toBessel = u.mem_sobolev.toBesselPotentialSpace := by rfl

@[simp] theorem toDistr_toBessel (u : RealFracSobolev E s) :
    u.toBessel.toDistr = Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) :=
  TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr u.mem_sobolev

@[simp] theorem toBessel_zero : (0 : RealFracSobolev E s).toBessel = 0 :=
  BesselPotentialSpace.ext (by simp [ofReal_compLp_zero])

@[simp] theorem toBessel_add (u v : RealFracSobolev E s) :
    (u + v).toBessel = u.toBessel + v.toBessel :=
  BesselPotentialSpace.ext (by simp [ofReal_compLp_add])

@[simp] theorem toBessel_neg (u : RealFracSobolev E s) : (-u).toBessel = -u.toBessel :=
  BesselPotentialSpace.ext (by simp [ofReal_compLp_neg])

@[simp] theorem toBessel_sub (u v : RealFracSobolev E s) :
    (u - v).toBessel = u.toBessel - v.toBessel :=
  BesselPotentialSpace.ext (by simp [ofReal_compLp_sub])

@[simp] theorem toBessel_smul (c : ℝ) (u : RealFracSobolev E s) :
    (c • u).toBessel = (c : ℂ) • u.toBessel :=
  BesselPotentialSpace.ext <| by
    rw [BesselPotentialSpace.toDistr_smul, toDistr_toBessel, toDistr_toBessel, toLp_smul,
      ofReal_compLp_smul, Lp.toTemperedDistribution_smul]

/-- The `L²` Fourier transform `𝓕 (ofReal ∘ u) ∈ Lp ℂ 2 volume`, via Mathlib's Plancherel
linear isometry `MeasureTheory.Lp.fourierTransformₗᵢ`. -/
def fourierLp (u : RealFracSobolev E s) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (Complex.ofRealCLM.compLp u.toLp)

/-- Definitional formula for `RealFracSobolev.fourierLp`. -/
theorem fourierLp_def (u : RealFracSobolev E s) :
    u.fourierLp = 𝓕 (Complex.ofRealCLM.compLp u.toLp) := by rfl

@[simp] theorem fourierLp_zero : (0 : RealFracSobolev E s).fourierLp = 0 := by
  rw [fourierLp_def, toLp_zero, ofReal_compLp_zero]; exact map_zero (Lp.fourierTransformₗᵢ E ℂ)

@[simp] theorem fourierLp_add (u v : RealFracSobolev E s) :
    (u + v).fourierLp = u.fourierLp + v.fourierLp := by
  rw [fourierLp_def, fourierLp_def, fourierLp_def, toLp_add, ofReal_compLp_add]
  exact map_add (Lp.fourierTransformₗᵢ E ℂ) _ _

@[simp] theorem fourierLp_neg (u : RealFracSobolev E s) : (-u).fourierLp = -u.fourierLp := by
  rw [fourierLp_def, fourierLp_def, toLp_neg, ofReal_compLp_neg]
  exact map_neg (Lp.fourierTransformₗᵢ E ℂ) _

@[simp] theorem fourierLp_sub (u v : RealFracSobolev E s) :
    (u - v).fourierLp = u.fourierLp - v.fourierLp := by
  rw [fourierLp_def, fourierLp_def, fourierLp_def, toLp_sub, ofReal_compLp_sub]
  exact map_sub (Lp.fourierTransformₗᵢ E ℂ) _ _

@[simp] theorem fourierLp_smul (c : ℝ) (u : RealFracSobolev E s) :
    (c • u).fourierLp = (c : ℂ) • u.fourierLp := by
  rw [fourierLp_def, fourierLp_def, toLp_smul, ofReal_compLp_smul]
  exact map_smul (Lp.fourierTransformₗᵢ E ℂ) (c : ℂ) _

/-- Plancherel isometry: `‖u.fourierLp‖ = ‖u.toLp‖`. -/
@[simp] theorem norm_fourierLp (u : RealFracSobolev E s) : ‖u.fourierLp‖ = ‖u.toLp‖ := by
  rw [fourierLp_def, Lp.norm_fourier_eq, norm_ofRealLp]

/-- The `L²` Fourier transform of the Bessel-potential representative `u.toBessel.toLp` agrees
almost everywhere with `ξ ↦ (1 + ‖ξ‖²)^{s/2} • u.fourierLp ξ`. -/
theorem fourier_toBessel_toLp_ae (u : RealFracSobolev E s) :
    (𝓕 u.toBessel.toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • u.fourierLp ξ := by
  set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable (fun ξ ↦ w ξ • u.fourierLp ξ) volume :=
    ((Lp.memLp u.fourierLp).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 u.toBessel.toLp) hloc fun φ ↦ ?_
  have hdist : ((𝓕 u.toBessel.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ w (u.fourierLp : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← u.toBessel.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      toDistr_toBessel, Lp.fourier_toTemperedDistribution_eq, fourierLp_def]
  rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hw u.fourierLp φ]

/-- Fourier characterization of real `H^{s,2}` membership: a real `L²` function `v` has
complexification in `H^{s,2}(E, ℂ)` if and only if `(1 + ‖ξ‖²)^{s/2} 𝓕 v(ξ)` lies in `L²(E, ℂ)`. -/
theorem memSobolev_iff_memLp_japaneseBracket_smul_fourier (v : Lp ℝ 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) ↔
      MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  constructor
  · intro hv
    exact (Lp.memLp (𝓕 (⟨v, hv⟩ : RealFracSobolev E s).toBessel.toLp)).ae_eq
      (fourier_toBessel_toLp_ae ⟨v, hv⟩)
  · intro hmem
    set H : Lp ℂ 2 (volume : Measure E) := hmem.toLp _
    refine ⟨𝓕⁻ H, ?_⟩
    have hfour : 𝓕 (besselPotential E ℂ s
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v))) = (H : 𝓢'(E, ℂ)) := by
      ext φ
      rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hw,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [H, hξ, w])
    have hinv := congrArg (fun T : 𝓢'(E, ℂ) ↦ 𝓕⁻ T) hfour
    rw [FourierTransform.fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq] at hinv
    exact hinv

/-- Homogeneous Fourier-weight characterization of real `H^{s,2}` membership for `0 ≤ s`:
a real `L²` function `v` lies in `H^{s,2}` if and only if `(2π‖ξ‖)^s 𝓕 v(ξ)` lies in `L²`. -/
theorem memSobolev_iff_memLp_rpow_smul_fourier (hs : 0 ≤ s) (v : Lp ℝ 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) ↔
      MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  rw [memSobolev_iff_memLp_japaneseBracket_smul_fourier]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas_hom : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hmeas_jb : AEStronglyMeasurable
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • F ξ) volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne'))).aestronglyMeasurable
      |>.smul (Lp.aestronglyMeasurable F)
  constructor
  · intro hjb
    refine (hjb.const_smul ((2 * π) ^ s : ℝ)).mono hmeas_hom (.of_forall fun ξ ↦ ?_)
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hnn s),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s),
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (two_pi_mul_rpow_le_jb hs (norm_nonneg ξ)) (norm_nonneg _)
  · intro hhom
    have hsum : MemLp (fun ξ : E ↦ 2 ^ (s / 2) * (‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ + ‖F ξ‖))
        2 volume := (hhom.norm.add (Lp.memLp F).norm).const_mul (2 ^ (s / 2))
    refine hsum.mono hmeas_jb (.of_forall fun ξ ↦ ?_)
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have hbd : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * ((2 * π * ‖ξ‖) ^ s + 1) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
        jb_sq_le_two_rpow_mul (div_nonneg hs zero_le_two) (norm_nonneg ξ)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnn s),
      show (2 * π * ‖ξ‖) ^ s * ‖F ξ‖ + ‖F ξ‖ = ((2 * π * ‖ξ‖) ^ s + 1) * ‖F ξ‖ by ring,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

end FourierCharacterization

section DirichletForm

variable {s : ℝ}

/-- For `0 ≤ s`, the weighted Fourier transform `ξ ↦ (2π‖ξ‖)^s • u.fourierLp ξ` lies in `L²`. -/
theorem memLp_weightedFourier (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • u.fourierLp ξ) 2 volume :=
  (memSobolev_iff_memLp_rpow_smul_fourier hs u.toLp).mp u.mem_sobolev

/-- The homogeneously weighted Fourier transform `ξ ↦ (2π‖ξ‖)^s • u.fourierLp ξ` as an element of
`Lp ℂ 2 volume` for `0 ≤ s` (defaulting to `0` when `s < 0`). -/
def weightedFourier (u : RealFracSobolev E s) : Lp ℂ 2 (volume : Measure E) :=
  if hs : 0 ≤ s then (memLp_weightedFourier hs u).toLp _ else 0

/-- Almost-everywhere evaluation of `weightedFourier u` for `0 ≤ s`. -/
theorem weightedFourier_ae (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    u.weightedFourier =ᵐ[volume] fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • u.fourierLp ξ := by
  simp only [weightedFourier, hs, ↓reduceDIte]
  exact (memLp_weightedFourier hs u).coeFn_toLp

/-- For `s < 0`, `weightedFourier` defaults to `0`. -/
theorem weightedFourier_of_neg (hs : s < 0) (u : RealFracSobolev E s) :
    u.weightedFourier = 0 := by
  simp only [weightedFourier, not_le.mpr hs, ↓reduceDIte]

@[simp] theorem weightedFourier_zero : (0 : RealFracSobolev E s).weightedFourier = 0 := by
  by_cases hs : 0 ≤ s
  · refine Lp.ext ?_
    filter_upwards [weightedFourier_ae hs 0, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h1 h2
    rw [h1, fourierLp_zero, h2, Pi.zero_apply, smul_zero]
  · simp only [weightedFourier, hs, ↓reduceDIte]

@[simp] theorem weightedFourier_add (u v : RealFracSobolev E s) :
    (u + v).weightedFourier = u.weightedFourier + v.weightedFourier := by
  by_cases hs : 0 ≤ s
  · refine Lp.ext ?_
    filter_upwards [weightedFourier_ae hs (u + v), weightedFourier_ae hs u,
      weightedFourier_ae hs v, Lp.coeFn_add u.weightedFourier v.weightedFourier,
      Lp.coeFn_add u.fourierLp v.fourierLp] with ξ h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, fourierLp_add, h5, Pi.add_apply, smul_add]
  · simp [weightedFourier, hs]

@[simp] theorem weightedFourier_neg (u : RealFracSobolev E s) :
    (-u).weightedFourier = -u.weightedFourier := by
  by_cases hs : 0 ≤ s
  · refine Lp.ext ?_
    filter_upwards [weightedFourier_ae hs (-u), weightedFourier_ae hs u,
      Lp.coeFn_neg u.weightedFourier, Lp.coeFn_neg u.fourierLp] with ξ h1 h2 h3 h4
    rw [h1, h3, Pi.neg_apply, h2, fourierLp_neg, h4, Pi.neg_apply, smul_neg]
  · simp [weightedFourier, hs]

@[simp] theorem weightedFourier_sub (u v : RealFracSobolev E s) :
    (u - v).weightedFourier = u.weightedFourier - v.weightedFourier := by
  rw [sub_eq_add_neg u v, weightedFourier_add, weightedFourier_neg, ← sub_eq_add_neg]

@[simp] theorem weightedFourier_smul (c : ℝ) (u : RealFracSobolev E s) :
    (c • u).weightedFourier = (c : ℂ) • u.weightedFourier := by
  by_cases hs : 0 ≤ s
  · refine Lp.ext ?_
    filter_upwards [weightedFourier_ae hs (c • u), weightedFourier_ae hs u,
      Lp.coeFn_smul (c : ℂ) u.weightedFourier,
      Lp.coeFn_smul (c : ℂ) u.fourierLp] with ξ h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, fourierLp_smul, h4, Pi.smul_apply, smul_comm]
  · simp [weightedFourier, hs]

/-- The homogeneous fractional Dirichlet bilinear form
`B_s(u, v) = Re ⟪weightedFourier u, weightedFourier v⟫_ℂ`. -/
def fracDirichletForm (u v : RealFracSobolev E s) : ℝ :=
  RCLike.re ⟪u.weightedFourier, v.weightedFourier⟫_ℂ

/-- Definitional formula for `RealFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_def (u v : RealFracSobolev E s) :
    fracDirichletForm u v = RCLike.re ⟪u.weightedFourier, v.weightedFourier⟫_ℂ := by rfl

/-- The homogeneous fractional seminorm squared `|u|_{H^s}² = B_s(u, u) = ‖weightedFourier u‖²`. -/
def fracSeminormSq (u : RealFracSobolev E s) : ℝ := fracDirichletForm u u

/-- Definitional formula for `RealFracSobolev.fracSeminormSq`. -/
theorem fracSeminormSq_def (u : RealFracSobolev E s) :
    fracSeminormSq u = fracDirichletForm u u := by rfl

theorem fracSeminormSq_eq_norm_sq (u : RealFracSobolev E s) :
    fracSeminormSq u = ‖u.weightedFourier‖ ^ 2 := by
  rw [fracSeminormSq_def, fracDirichletForm_def, ← norm_sq_eq_re_inner]

theorem fracDirichletForm_symm (u v : RealFracSobolev E s) :
    fracDirichletForm u v = fracDirichletForm v u := by
  rw [fracDirichletForm_def, fracDirichletForm_def, ← inner_conj_symm]
  exact Complex.conj_re _

@[simp] theorem fracDirichletForm_zero_left (v : RealFracSobolev E s) :
    fracDirichletForm 0 v = 0 := by simp [fracDirichletForm_def]

@[simp] theorem fracDirichletForm_zero_right (u : RealFracSobolev E s) :
    fracDirichletForm u 0 = 0 := by simp [fracDirichletForm_def]

theorem fracDirichletForm_add_left (u v w : RealFracSobolev E s) :
    fracDirichletForm (u + v) w = fracDirichletForm u w + fracDirichletForm v w := by
  simp [fracDirichletForm_def, inner_add_left]

theorem fracDirichletForm_add_right (u v w : RealFracSobolev E s) :
    fracDirichletForm u (v + w) = fracDirichletForm u v + fracDirichletForm u w := by
  simp [fracDirichletForm_def, inner_add_right]

theorem fracDirichletForm_neg_left (u v : RealFracSobolev E s) :
    fracDirichletForm (-u) v = -fracDirichletForm u v := by
  simp [fracDirichletForm_def, inner_neg_left]

theorem fracDirichletForm_neg_right (u v : RealFracSobolev E s) :
    fracDirichletForm u (-v) = -fracDirichletForm u v := by
  simp [fracDirichletForm_def, inner_neg_right]

theorem fracDirichletForm_sub_left (u v w : RealFracSobolev E s) :
    fracDirichletForm (u - v) w = fracDirichletForm u w - fracDirichletForm v w := by
  simp [fracDirichletForm_def, inner_sub_left]

theorem fracDirichletForm_sub_right (u v w : RealFracSobolev E s) :
    fracDirichletForm u (v - w) = fracDirichletForm u v - fracDirichletForm u w := by
  simp [fracDirichletForm_def, inner_sub_right]

theorem fracDirichletForm_smul_left (c : ℝ) (u v : RealFracSobolev E s) :
    fracDirichletForm (c • u) v = c * fracDirichletForm u v := by
  rw [fracDirichletForm_def, fracDirichletForm_def, weightedFourier_smul, inner_smul_left]
  simp [RCLike.re_to_complex]

theorem fracDirichletForm_smul_right (c : ℝ) (u v : RealFracSobolev E s) :
    fracDirichletForm u (c • v) = c * fracDirichletForm u v := by
  rw [fracDirichletForm_def, fracDirichletForm_def, weightedFourier_smul, inner_smul_right]
  simp [RCLike.re_to_complex]

theorem fracSeminormSq_nonneg (u : RealFracSobolev E s) : 0 ≤ fracSeminormSq u := by
  rw [fracSeminormSq_eq_norm_sq]; exact sq_nonneg _

@[simp] theorem fracSeminormSq_zero : fracSeminormSq (0 : RealFracSobolev E s) = 0 := by
  simp [fracSeminormSq_def]

@[simp] theorem fracSeminormSq_neg (u : RealFracSobolev E s) :
    fracSeminormSq (-u) = fracSeminormSq u := by
  simp [fracSeminormSq_def, fracDirichletForm_neg_left, fracDirichletForm_neg_right]

theorem fracSeminormSq_smul (c : ℝ) (u : RealFracSobolev E s) :
    fracSeminormSq (c • u) = c ^ 2 * fracSeminormSq u := by
  rw [fracSeminormSq_def, fracDirichletForm_smul_left, fracDirichletForm_smul_right,
    ← mul_assoc, sq, fracSeminormSq_def]

/-- Cauchy--Schwarz bound for the homogeneous fractional Dirichlet bilinear form. -/
theorem abs_fracDirichletForm_le (u v : RealFracSobolev E s) :
    |fracDirichletForm u v| ≤ Real.sqrt (fracSeminormSq u) * Real.sqrt (fracSeminormSq v) := by
  rw [fracDirichletForm_def, fracSeminormSq_eq_norm_sq, fracSeminormSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Fourier-integral representation of `fracDirichletForm u v` for `0 ≤ s`. -/
theorem fracDirichletForm_eq_integral (hs : 0 ≤ s) (u v : RealFracSobolev E s) :
    fracDirichletForm u v =
      ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) * (u.fourierLp ξ * star (v.fourierLp ξ)).re := by
  rw [fracDirichletForm_def, L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ ξ : E, ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [weightedFourier_ae hs u, weightedFourier_ae hs v] with ξ hu hv
  rw [hu, hv]
  have hnonneg : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have hpow : (2 * π * ‖ξ‖) ^ s * (2 * π * ‖ξ‖) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg, Nat.cast_ofNat, mul_comm s 2]
  have hconj : (v.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)).re =
      (u.fourierLp ξ * star (v.fourierLp ξ)).re := by simp [mul_comm]
  simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  have hre : ((((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * v.fourierLp ξ *
      ((((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * starRingEnd ℂ (u.fourierLp ξ))) =
      ((((2 * π * ‖ξ‖) ^ s * (2 * π * ‖ξ‖) ^ s : ℝ) : ℂ)) *
        (v.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)) := by
    push_cast; ring
  rw [hre, Complex.re_ofReal_mul, hpow, hconj]

/-- Fourier-integral representation of `fracSeminormSq u` for `0 ≤ s`. -/
theorem fracSeminormSq_eq_integral (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    fracSeminormSq u = ∫ ξ : E, (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [fracSeminormSq_def, fracDirichletForm_eq_integral hs u u]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; congr 1
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

end DirichletForm

section HilbertSpace

variable {s : ℝ}

/-- The real Hilbert inner product core
`⟪u, v⟫_ℝ = fracDirichletForm u v + ⟪u.toLp, v.toLp⟫_ℝ` on `RealFracSobolev E s`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (RealFracSobolev E s) where
  inner u v := fracDirichletForm u v + ⟪u.toLp, v.toLp⟫_ℝ
  conj_inner_symm u v := by simp only [conj_trivial, fracDirichletForm_symm, real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (fracSeminormSq_def u ▸ fracSeminormSq_nonneg u) real_inner_self_nonneg
  definite u hu := by
    have h1 : 0 ≤ fracDirichletForm u u := fracSeminormSq_def u ▸ fracSeminormSq_nonneg u
    have hlp : ⟪u.toLp, u.toLp⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.toLp)]
    exact toLp_injective ((inner_self_eq_zero.mp hlp).trans toLp_zero.symm)
  add_left u v w := by simp only [fracDirichletForm_add_left, toLp_add, inner_add_left]; ring
  smul_left u v r := by
    simp only [fracDirichletForm_smul_left, toLp_smul, inner_smul_left, conj_trivial]; ring

/-- Normed additive commutative group structure on `RealFracSobolev E s`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RealFracSobolev E s) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real Hilbert inner product space structure on `RealFracSobolev E s`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (RealFracSobolev E s) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `RealFracSobolev E s`. -/
theorem inner_def (u v : RealFracSobolev E s) :
    ⟪u, v⟫_ℝ = fracDirichletForm u v + ⟪u.toLp, v.toLp⟫_ℝ := by rfl

/-- Squared norm identity: `‖u‖² = fracSeminormSq u + ‖u.toLp‖²`. -/
theorem norm_sq_eq (u : RealFracSobolev E s) :
    ‖u‖ ^ 2 = fracSeminormSq u + ‖u.toLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, fracSeminormSq_def, real_inner_self_eq_norm_sq]

/-- The `L²` norm is bounded by the `H^s` norm. -/
theorem norm_toLp_le (u : RealFracSobolev E s) : ‖u.toLp‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, fracSeminormSq_nonneg u, norm_nonneg u, norm_nonneg u.toLp]

/-- The homogeneous fractional seminorm squared is bounded by `‖u‖²`. -/
theorem fracSeminormSq_le_norm_sq (u : RealFracSobolev E s) : fracSeminormSq u ≤ ‖u‖ ^ 2 := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖u.toLp‖]

/-- The norm of `weightedFourier u` is bounded by `‖u‖`. -/
theorem norm_weightedFourier_le (u : RealFracSobolev E s) : ‖u.weightedFourier‖ ≤ ‖u‖ := by
  have h := fracSeminormSq_le_norm_sq u
  rw [fracSeminormSq_eq_norm_sq] at h
  nlinarith [norm_nonneg u.weightedFourier, norm_nonneg u]

private theorem integrable_jb_mul_fourierLp_sq (u : RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp (𝓕 u.toBessel.toLp)).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [fourier_toBessel_toLp_ae u] with ξ hξ
  rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

private theorem integrable_rpow_mul_fourierLp_sq (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [weightedFourier_ae hs u] with ξ hξ
  rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2; ring

private theorem integrable_fourierLp_sq (u : RealFracSobolev E s) :
    Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private theorem norm_toBessel_sq_eq_integral (u : RealFracSobolev E s) :
    ‖u.toBessel‖ ^ 2 = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toBessel_toLp_ae u] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- Explicit lower Bessel norm equivalence for `0 ≤ s`:
`2 ^ (-s / 2) * ‖u.toBessel‖ ≤ ‖u‖`. -/
theorem norm_toBessel_le (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    2 ^ (-s / 2) * ‖u.toBessel‖ ≤ ‖u‖ := by
  have hsq : ‖u.toBessel‖ ^ 2 ≤ 2 ^ s * ‖u‖ ^ 2 := by
    rw [norm_toBessel_sq_eq_integral, norm_sq_eq, fracSeminormSq_eq_integral hs,
      ← norm_fourierLp u, lp_complex_norm_sq_eq_integral,
      ← integral_add (integrable_rpow_mul_fourierLp_sq hs u) (integrable_fourierLp_sq u),
      ← integral_const_mul]
    refine integral_mono (integrable_jb_mul_fourierLp_sq u)
      (((integrable_rpow_mul_fourierLp_sq hs u).add (integrable_fourierLp_sq u)).const_mul _)
      fun ξ ↦ ?_
    calc (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2
        ≤ 2 ^ s * ((2 * π * ‖ξ‖) ^ (2 * s) + 1) * ‖u.fourierLp ξ‖ ^ 2 := by
          gcongr; exact jb_sq_le_two_rpow_mul hs (norm_nonneg ξ)
      _ = 2 ^ s * ((2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2) := by ring
  have hpow : (2 ^ (-s / 2) : ℝ) ^ 2 * 2 ^ s = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]; norm_num
  have hmul : (2 ^ (-s / 2) * ‖u.toBessel‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    calc (2 ^ (-s / 2) * ‖u.toBessel‖) ^ 2
        = (2 ^ (-s / 2) : ℝ) ^ 2 * ‖u.toBessel‖ ^ 2 := by ring
      _ ≤ (2 ^ (-s / 2) : ℝ) ^ 2 * (2 ^ s * ‖u‖ ^ 2) := by gcongr
      _ = ((2 ^ (-s / 2) : ℝ) ^ 2 * 2 ^ s) * ‖u‖ ^ 2 := by ring
      _ = ‖u‖ ^ 2 := by rw [hpow, one_mul]
  exact le_of_sq_le_sq hmul (norm_nonneg u)

/-- Explicit upper Bessel norm equivalence for `0 ≤ s`:
`‖u‖ ≤ √(1 + (2π)^{2s}) * ‖u.toBessel‖`. -/
theorem norm_le_norm_toBessel (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    ‖u‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖ := by
  have hsq : ‖u‖ ^ 2 ≤ (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖ ^ 2 := by
    rw [norm_sq_eq, fracSeminormSq_eq_integral hs, ← norm_fourierLp u,
      lp_complex_norm_sq_eq_integral, norm_toBessel_sq_eq_integral,
      ← integral_add (integrable_rpow_mul_fourierLp_sq hs u) (integrable_fourierLp_sq u),
      ← integral_const_mul]
    refine integral_mono
      ((integrable_rpow_mul_fourierLp_sq hs u).add (integrable_fourierLp_sq u))
      ((integrable_jb_mul_fourierLp_sq u).const_mul _) fun ξ ↦ ?_
    have hle1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs
    have hle2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg ξ), rpow_two_mul_eq_sq_rpow (norm_nonneg ξ)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs) (by positivity)
    calc (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2
        = ((2 * π * ‖ξ‖) ^ (2 * s) + 1) * ‖u.fourierLp ξ‖ ^ 2 := by ring
      _ ≤ ((2 * π) ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s + (1 + ‖ξ‖ ^ 2) ^ s) *
          ‖u.fourierLp ξ‖ ^ 2 := by gcongr
      _ = (1 + (2 * π) ^ (2 * s)) * ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourierLp ξ‖ ^ 2) := by ring
  have hsq' : ‖u‖ ^ 2 ≤ (Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖u.toBessel‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u.toBessel))

/-- For `s ≤ 0`, `‖u.toBessel‖ ≤ ‖u‖`. -/
theorem norm_toBessel_le_of_nonpos (hs : s ≤ 0) (u : RealFracSobolev E s) :
    ‖u.toBessel‖ ≤ ‖u‖ := by
  have h0 : TemperedDistribution.MemSobolev 0 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) :=
    memSobolev_zero_iff.mpr ⟨Complex.ofRealCLM.compLp u.toLp, rfl⟩
  have hinc : u.toBessel = BesselPotentialSpace.inclusion hs h0.toBesselPotentialSpace :=
    BesselPotentialSpace.ext (by simp)
  rw [hinc]
  have hle2 : ‖h0.toBesselPotentialSpace‖ = ‖u.toLp‖ := by
    have heq : h0.toBesselPotentialSpace =
        (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (Complex.ofRealCLM.compLp u.toLp) :=
      BesselPotentialSpace.ext (by simp)
    rw [heq, LinearIsometryEquiv.norm_map, norm_ofRealLp]
  exact (BesselPotentialSpace.norm_inclusion_apply_le hs _).trans (hle2.le.trans (norm_toLp_le u))

/-- The continuous real-linear embedding `RealFracSobolev E s →L[ℝ] Lp ℝ 2 volume`. -/
def toLpCLM : RealFracSobolev E s →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := toLp (E := E) (s := s), map_add' := toLp_add, map_smul' := toLp_smul }
    1 (fun u ↦ by simpa using norm_toLp_le u)

@[simp] theorem toLpCLM_apply (u : RealFracSobolev E s) : toLpCLM u = u.toLp := by rfl

/-- Continuous real-linear map `weightedFourierCLM : RealFracSobolev E s →L[ℝ] Lp ℂ 2 volume`. -/
def weightedFourierCLM : RealFracSobolev E s →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := weightedFourier (E := E) (s := s)
      map_add' := weightedFourier_add
      map_smul' := fun c u ↦ by rw [weightedFourier_smul, Complex.coe_smul]; rfl }
    1 (fun u ↦ by simpa using norm_weightedFourier_le u)

@[simp] theorem weightedFourierCLM_apply (u : RealFracSobolev E s) :
    weightedFourierCLM u = u.weightedFourier := by rfl

/-- The continuous real-linear embedding into Mathlib's Bessel potential space `H^{s,2}(E, ℂ)`. -/
def toBesselCLM : RealFracSobolev E s →L[ℝ] H^{s}(E) :=
  LinearMap.mkContinuous
    { toFun := toBessel (E := E) (s := s)
      map_add' := toBessel_add
      map_smul' := fun c u ↦ by rw [toBessel_smul, Complex.coe_smul]; rfl }
    (if 0 ≤ s then 2 ^ (s / 2) else 1)
    (fun u ↦ by
      split_ifs with hs
      · have hmul : (2 ^ (s / 2) : ℝ) * 2 ^ (-s / 2) = 1 := by
          rw [← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
        calc ‖u.toBessel‖ = 2 ^ (s / 2) * (2 ^ (-s / 2) * ‖u.toBessel‖) := by
              rw [← mul_assoc, hmul, one_mul]
          _ ≤ 2 ^ (s / 2) * ‖u‖ := mul_le_mul_of_nonneg_left (norm_toBessel_le hs u) (by positivity)
      · simpa using norm_toBessel_le_of_nonpos (le_of_not_ge hs) u)

@[simp] theorem toBesselCLM_apply (u : RealFracSobolev E s) : toBesselCLM u = u.toBessel := by rfl

/-- `RealFracSobolev E s` is a complete real Hilbert space for every `s : ℝ`. -/
instance instCompleteSpace : CompleteSpace (RealFracSobolev E s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (toLpCLM.uniformContinuous.comp_cauchySeq hu)
  by_cases hs : 0 ≤ s
  · obtain ⟨b, hb⟩ :=
      cauchySeq_tendsto_of_complete (toBesselCLM.uniformContinuous.comp_cauchySeq hu)
    have hdist_lim1 : Tendsto (fun n ↦ (u n).toBessel.toDistr) atTop
        (𝓝 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f))) := by
      simp_rw [toDistr_toBessel]
      exact ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.tendsto _).comp
        (((Complex.ofRealCLM.compLpL 2 (volume : Measure E)).continuous.tendsto f).comp hf)
    have hdist_lim2 : Tendsto (fun n ↦ (u n).toBessel.toDistr) atTop (𝓝 b.toDistr) := by
      have hcont : Continuous (fun w : H^{s}(E) ↦ w.toDistr) := by
        have : (fun w : H^{s}(E) ↦ w.toDistr) =
            (TemperedDistribution.besselPotential E ℂ (-s)) ∘
              (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) ∘
              (BesselPotentialSpace.toLpₗᵢ E ℂ s 2) := by ext w φ; simp
        rw [this]
        exact (TemperedDistribution.besselPotential E ℂ (-s)).continuous.comp
          ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.comp
            (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).continuous)
      exact (hcont.tendsto b).comp hb
    have hdist_eq : b.toDistr = Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f) :=
      tendsto_nhds_unique hdist_lim2 hdist_lim1
    let u₀ : RealFracSobolev E s := ⟨f, hdist_eq ▸ b.memSobolev_toDistr⟩
    have hu₀_bessel : u₀.toBessel = b :=
      BesselPotentialSpace.ext ((toDistr_toBessel u₀).trans hdist_eq.symm)
    refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [toBessel_sub, hu₀_bessel] using norm_le_norm_toBessel hs (u n - u₀)) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hb).const_mul
      (Real.sqrt (1 + (2 * π) ^ (2 * s)))
  · have hneg : s < 0 := lt_of_not_ge hs
    let u₀ : RealFracSobolev E s :=
      ⟨f, (memSobolev_zero_iff.mpr ⟨Complex.ofRealCLM.compLp f, rfl⟩).mono hneg.le⟩
    refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hnorm : ∀ n, ‖u n - u₀‖ = ‖(u n).toLp - f‖ := fun n ↦ by
      have hsq := norm_sq_eq (u n - u₀)
      rw [fracSeminormSq_eq_norm_sq, weightedFourier_of_neg hneg, norm_zero, zero_pow two_ne_zero,
        zero_add, toLp_sub] at hsq
      nlinarith [norm_nonneg (u n - u₀), norm_nonneg ((u n).toLp - f)]
    simp_rw [hnorm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hf

end HilbertSpace

section SmoothAndNontriviality

variable {s : ℝ}

/-- Embed a smooth compactly supported real function into `RealFracSobolev E s`. -/
def ofCompactSupport {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    RealFracSobolev E s where
  toLp := (hf.continuous.memLp_of_hasCompactSupport hc).toLp f
  mem_sobolev := by
    have hm : MemLp f 2 (volume : Measure E) := hf.continuous.memLp_of_hasCompactSupport hc
    refine TemperedDistribution.memSobolev_of_ae_eq_of_hasCompactSupport
      (u := fun x ↦ (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp hf)
      (hc.comp_left Complex.ofReal_zero) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hm.toLp f), hm.coeFn_toLp] with x h1 h2
    simp [h1, h2]

/-- The `L²` representative of `ofCompactSupport hf hc` agrees almost everywhere with `f`. -/
theorem ofCompactSupport_toLp_ae {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    (ofCompactSupport (s := s) hf hc).toLp =ᵐ[volume] f :=
  (hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp

/-- Non-vacuity and localization witness: every nonempty open set `Ω ⊆ E` supports a nonzero
nonnegative element `u ∈ RealFracSobolev E s` with `∫ (u x)² dx > 0`. -/
theorem exists_nonzero_supported_in_open {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : RealFracSobolev E s, u ≠ 0 ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, x ∉ Ω → u x = 0) ∧ 0 < ∫ x, (u x) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let b : ContDiffBump x₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hae : (u : E → ℝ) =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hint_pos : 0 < ∫ x, (u x) ^ 2 := by
    rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (· ^ 2) hx)]
    have hint_b : Integrable (fun x : E ↦ (b x) ^ 2) volume :=
      (b.continuous.pow 2).integrable_of_hasCompactSupport
        (b.hasCompactSupport.comp_left (zero_pow two_ne_zero))
    have hball_pos : (0 : ℝ) < volume.real (ball x₀ (r / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (half_pos hr)).ne' measure_ball_lt_top.ne
    refine hball_pos.trans_le ?_
    calc volume.real (ball x₀ (r / 2)) = ∫ _ in ball x₀ (r / 2), (1 : ℝ) := by simp
      _ ≤ ∫ x in ball x₀ (r / 2), (b x) ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_b.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
          rw [b.one_of_mem_closedBall (ball_subset_closedBall hx)]; norm_num
      _ ≤ ∫ x, (b x) ^ 2 := setIntegral_le_integral hint_b (.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨u, fun h0 ↦ ?_, hae.mono fun x hx ↦ hx ▸ b.nonneg, ?_, hint_pos⟩
  · have hzero : ∫ x, (u x) ^ 2 = 0 := by
      rw [h0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
      rw [coe_apply, toLp_zero, hx, Pi.zero_apply, zero_pow two_ne_zero]
    linarith
  · filter_upwards [hae] with x hx hxΩ
    exact hx.symm ▸ Function.notMem_support.mp fun hmem ↦ hxΩ (hball (b.support_eq ▸ hmem))

/-- `RealFracSobolev E s` is nontrivial for every `E` and `s : ℝ`. -/
instance instNontrivial : Nontrivial (RealFracSobolev E s) := by
  obtain ⟨u, hu, _, _, _⟩ :=
    exists_nonzero_supported_in_open (E := E) (s := s) isOpen_univ ⟨0, trivial⟩
  exact ⟨⟨u, 0, hu⟩⟩

end SmoothAndNontriviality

section WeakCompactnessAndRellich

variable {s : ℝ}

/-- Weak sequential compactness: every norm-bounded sequence in `RealFracSobolev E s` admits a
weakly convergent subsequence. -/
theorem exists_weak_tendsto_subseq {u : ℕ → RealFracSobolev E s}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : RealFracSobolev E s) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hcmp : IsCompact (toWeakSpace ℝ (RealFracSobolev E s) ''
      closedBall (0 : RealFracSobolev E s) M) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 M
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n))
    (fun n ↦ ⟨u n, mem_closedBall_zero_iff.mpr (hM n), rfl⟩)
  exact ⟨u₀, φ, hφ, hlim⟩

/-- Weak convergence in `RealFracSobolev E s` implies convergence of the fractional Dirichlet
bilinear form against any fixed test element. -/
theorem tendsto_fracDirichletForm_of_weak {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) (v : RealFracSobolev E s) :
    Tendsto (fun n ↦ fracDirichletForm (u n) v) atTop (𝓝 (fracDirichletForm u₀ v)) := by
  let f : StrongDual ℝ (RealFracSobolev E s) :=
    LinearMap.mkContinuous
      { toFun w := fracDirichletForm w v
        map_add' w₁ w₂ := fracDirichletForm_add_left w₁ w₂ v
        map_smul' c w := by simp [fracDirichletForm_smul_left] }
      ‖v.weightedFourier‖
      (fun w ↦ by
        have h := abs_fracDirichletForm_le w v
        rw [fracSeminormSq_eq_norm_sq, fracSeminormSq_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
        calc ‖fracDirichletForm w v‖ = |fracDirichletForm w v| := Real.norm_eq_abs _
          _ ≤ ‖w.weightedFourier‖ * ‖v.weightedFourier‖ := h
          _ ≤ ‖w‖ * ‖v.weightedFourier‖ :=
              mul_le_mul_of_nonneg_right (norm_weightedFourier_le w) (norm_nonneg _)
          _ = ‖v.weightedFourier‖ * ‖w‖ := mul_comm _ _)
  exact (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) f

/-- Weak Hilbert splitting for the homogeneous fractional seminorm squared:
if `u n ⇀ u₀`, then `fracSeminormSq (u n) - fracSeminormSq (u n - u₀) → fracSeminormSq u₀`. -/
theorem tendsto_fracSeminormSq_sub_of_weak {u : ℕ → RealFracSobolev E s}
    {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ fracSeminormSq (u n) - fracSeminormSq (u n - u₀)) atTop
      (𝓝 (fracSeminormSq u₀)) := by
  have heq : (fun n ↦ fracSeminormSq (u n) - fracSeminormSq (u n - u₀)) =
      fun n ↦ 2 * fracDirichletForm (u n) u₀ - fracSeminormSq u₀ := by
    funext n
    have hsub : fracSeminormSq (u n - u₀) =
        fracSeminormSq (u n) - 2 * fracDirichletForm (u n) u₀ + fracSeminormSq u₀ := by
      rw [fracSeminormSq_def, fracDirichletForm_sub_left, fracDirichletForm_sub_right,
        fracDirichletForm_sub_right, fracDirichletForm_symm u₀ (u n)]
      simp only [fracSeminormSq_def]; ring
    linarith
  rw [heq]
  have hlim := ((tendsto_fracDirichletForm_of_weak hw u₀).const_mul 2).sub
    (tendsto_const_nhds (x := fracSeminormSq u₀))
  rwa [← fracSeminormSq_def, show 2 * fracSeminormSq u₀ - fracSeminormSq u₀ =
    fracSeminormSq u₀ by ring] at hlim

/-- Weak Hilbert splitting for the `L²` norm squared:
if `u n ⇀ u₀`, then `‖(u n).toLp‖² - ‖(u n - u₀).toLp‖² → ‖u₀.toLp‖²`. -/
theorem tendsto_toLp_norm_sq_sub_of_weak {u : ℕ → RealFracSobolev E s}
    {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ‖(u n).toLp‖ ^ 2 - ‖(u n - u₀).toLp‖ ^ 2) atTop (𝓝 (‖u₀.toLp‖ ^ 2)) := by
  have hinner : Tendsto (fun n ↦ ⟪(u n).toLp, u₀.toLp⟫_ℝ) atTop (𝓝 ⟪u₀.toLp, u₀.toLp⟫_ℝ) := by
    simpa only [ContinuousLinearMap.comp_apply, toLpCLM_apply, innerSL_apply_apply,
      real_inner_comm] using
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) ((innerSL ℝ u₀.toLp).comp toLpCLM)
  have heq : (fun n ↦ ‖(u n).toLp‖ ^ 2 - ‖(u n - u₀).toLp‖ ^ 2) =
      fun n ↦ 2 * ⟪(u n).toLp, u₀.toLp⟫_ℝ - ‖u₀.toLp‖ ^ 2 := by
    funext n; rw [toLp_sub, norm_sub_sq_real]; ring
  rw [heq]
  have hlim := (hinner.const_mul 2).sub (tendsto_const_nhds (x := ‖u₀.toLp‖ ^ 2))
  rwa [real_inner_self_eq_norm_sq,
    show 2 * ‖u₀.toLp‖ ^ 2 - ‖u₀.toLp‖ ^ 2 = ‖u₀.toLp‖ ^ 2 by ring] at hlim

/-- Local Rellich compactness: for `0 < s`, any `R : ℝ`, and any weakly convergent sequence
`u n ⇀ u₀` in `RealFracSobolev E s`, the `L²` error on `Metric.ball 0 R` converges to `0`. -/
theorem tendsto_setIntegral_sq_sub_zero_of_weak (hs : 0 < s) (R : ℝ)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x in ball (0 : E) R, ((u n).toLp x - u₀.toLp x) ^ 2) atTop (𝓝 0) := by
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let b : ContDiffBump (0 : E) :=
    { rIn := R', rOut := R' + 1, rIn_pos := hR', rIn_lt_rOut := by linarith }
  let φ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let T₀ : H^{s}(E) →L[ℂ] H^{0}(E) :=
    BesselPotentialSpace.inclusion hs.le ∘L BesselPotentialSpace.smulLeftCLM s φ
  let toLp0 : H^{0}(E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).restrictScalars ℝ
  let K : RealFracSobolev E s →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    toLp0 ∘L (T₀.restrictScalars ℝ) ∘L toBesselCLM
  have hK : IsCompactOperator K :=
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM φ hs).comp_clm
      toBesselCLM).clm_comp toLp0
  have hstrong : Tendsto (fun n ↦ K (u n)) atTop (𝓝 (K u₀)) :=
    ContinuousLinearMap.isDunfordPettis_def.mp hK.isDunfordPettis hw
  have hnorm_sq : Tendsto (fun n ↦ ‖K (u n - u₀)‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖K (u n - u₀)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_sub, norm_zero] using
        (continuous_norm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hstrong)
    simpa only [zero_pow two_ne_zero] using h0.pow 2
  have hK_ae : ∀ w : RealFracSobolev E s,
      (K w : E → ℂ) =ᵐ[volume] fun x ↦ φ x * (w.toLp x : ℂ) := fun w ↦ by
    have hloc : LocallyIntegrable (fun x : E ↦ φ x * (w.toLp x : ℂ)) volume :=
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp w.toLp)).locallyIntegrable
        one_le_two).continuous_mul φ.continuous
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (K w) hloc fun ψ ↦ ?_
    have hK_dist : ((K w : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ)
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) := by
      have h1 := (BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (K w)).symm
      have h2 : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (K w) = T₀ w.toBessel := by
        change (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm
          (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2 (T₀ w.toBessel)) = T₀ w.toBessel
        exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm_apply_apply _
      rw [h1, h2]; simp [T₀, BesselPotentialSpace.toDistr_smulLeftCLM]
    rw [hK_dist, Lp.smulLeftCLM_toTemperedDistribution_apply φ.hasTemperateGrowth]
    exact integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp w.toLp).mono fun x hx ↦ by simp [hx])
  refine squeeze_zero (fun _ ↦ setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hnorm_sq
  rw [lp_complex_norm_sq_eq_integral]
  have hint_full : Integrable (fun x : E ↦ ‖K (u n - u₀) x‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (K (u n - u₀))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hball_eq : ∫ x in ball (0 : E) R, ((u n).toLp x - u₀.toLp x) ^ 2 =
      ∫ x in ball (0 : E) R, ‖K (u n - u₀) x‖ ^ 2 := by
    refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
    filter_upwards [hK_ae (u n - u₀), Lp.coeFn_sub (u n).toLp u₀.toLp] with x hKx hsub hx
    have hφ1 : φ x = 1 := by
      change (b x : ℂ) = 1
      rw [b.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball (le_max_left R 1) hx)),
        Complex.ofReal_one]
    rw [hKx, hφ1, one_mul, toLp_sub, hsub, Pi.sub_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [hball_eq]
  exact setIntegral_le_integral hint_full (.of_forall fun _ ↦ sq_nonneg _)

/-- Every weakly convergent sequence in `RealFracSobolev E s` (`0 < s`) admits a subsequence
converging pointwise almost everywhere on `E`. -/
theorem exists_subseq_ae_tendsto_of_weak (hs : 0 < s) {u : ℕ → RealFracSobolev E s}
    {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume, Tendsto (fun n ↦ (u (φ n)).toLp x) atTop (𝓝 (u₀.toLp x)) := by
  have hstep : ∀ m k : ℕ, ∃ n : ℕ, k < n ∧
      (∫ x in ball (0 : E) ((m : ℝ) + 1), ((u n).toLp x - u₀.toLp x) ^ 2) <
        (1 / 4 : ℝ) ^ m := fun m k ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_setIntegral_sq_sub_zero_of_weak hs ((m : ℝ) + 1) hw)
      ((1 / 4 : ℝ) ^ m) (by positivity)
    refine ⟨max N₀ (k + 1), by omega, ?_⟩
    have hnn : 0 ≤ ∫ x in ball (0 : E) ((m : ℝ) + 1),
        ((u (max N₀ (k + 1))).toLp x - u₀.toLp x) ^ 2 :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₀ (max N₀ (k + 1)) (le_max_left _ _)
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun m prev ↦ (hstep (m + 1) prev).choose)
  have hφ_bd : ∀ m : ℕ, (∫ x in ball (0 : E) ((m : ℝ) + 1),
      ((u (φ m)).toLp x - u₀.toLp x) ^ 2) < (1 / 4 : ℝ) ^ m := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ m => exact (hstep (m + 1) (φ m)).choose_spec.2
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (hstep (m + 1) (φ m)).choose_spec.1, ?_⟩
  have hball : ∀ R : ℕ, ∀ᵐ x ∂volume.restrict (ball (0 : E) ((R : ℝ) + 1)),
      Tendsto (fun n ↦ (u (φ n)).toLp x) atTop (𝓝 (u₀.toLp x)) := fun R ↦ by
    let g : ℕ → E → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal (((u (φ (m + R))).toLp x - u₀.toLp x) ^ 2)
    have hgm : ∀ m, AEMeasurable (g m) (volume.restrict (ball (0 : E) ((R : ℝ) + 1))) := fun m ↦
      ((((Lp.aestronglyMeasurable (u (φ (m + R))).toLp).mono_measure Measure.restrict_le_self).sub
        ((Lp.aestronglyMeasurable u₀.toLp).mono_measure Measure.restrict_le_self)).pow
        2).aemeasurable.ennreal_ofReal
    have hsum_fin : (∫⁻ x in ball (0 : E) ((R : ℝ) + 1), ∑' m, g m x) ≠ ∞ := by
      rw [lintegral_tsum hgm]
      have hle : ∀ m : ℕ, (∫⁻ x in ball (0 : E) ((R : ℝ) + 1), g m x) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := fun m ↦ by
        have hsub : ball (0 : E) ((R : ℝ) + 1) ⊆ ball (0 : E) (((m + R : ℕ) : ℝ) + 1) :=
          ball_subset_ball (by push_cast; linarith)
        have hint : IntegrableOn (fun x ↦ ((u (φ (m + R))).toLp x - u₀.toLp x) ^ 2)
            (ball (0 : E) (((m + R : ℕ) : ℝ) + 1)) volume := by
          simpa only [Pi.sub_apply] using
            (((Lp.memLp (u (φ (m + R))).toLp).sub (Lp.memLp u₀.toLp)).integrable_sq).integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
          (.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : (1 / 4 : ℝ) ^ (m + R) ≤ (1 / 4 : ℝ) ^ m := by
          rw [pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        exact (setIntegral_mono_set hint (.of_forall fun _ ↦ sq_nonneg _)
          (.of_forall fun _ hx ↦ hsub hx)).trans ((hφ_bd (m + R)).le.trans hpow)
      have hgeom : (∑' m : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ m)) < ∞ := by
        simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.tsum_geometric]
        refine ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr ?_)
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact ((tsum_le_tsum hle).trans_lt hgeom).ne
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hgm) hsum_fin] with x hx
    have hsq_zero : Tendsto (fun m ↦ ((u (φ (m + R))).toLp x - u₀.toLp x) ^ 2) atTop (𝓝 0) := by
      have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
      simp only [Function.comp_def, ENNReal.toReal_zero, g] at hto
      exact hto.congr fun m ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    have hdiff_zero : Tendsto (fun m ↦ (u (φ (m + R))).toLp x - u₀.toLp x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hsq_zero ⊢
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨M₀, fun m hm ↦ ?_⟩
      have h1 := hM₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      nlinarith [sq_abs ((u (φ (m + R))).toLp x - u₀.toLp x),
        abs_nonneg ((u (φ (m + R))).toLp x - u₀.toLp x)]
    exact (tendsto_add_atTop_iff_nat R).mp (tendsto_sub_nhds_zero_iff.mp hdiff_zero)
  have hcover : (⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    exact ⟨Nat.floor ‖x‖, by linarith [Nat.lt_floor_add_one ‖x‖]⟩
  refine ae_iff.mpr ?_
  have hsub : {x : E | ¬ Tendsto (fun n ↦ (u (φ n)).toLp x) atTop (𝓝 (u₀.toLp x))} =
      ⋃ R : ℕ, ({x : E | ¬ Tendsto (fun n ↦ (u (φ n)).toLp x) atTop (𝓝 (u₀.toLp x))} ∩
        ball (0 : E) ((R : ℝ) + 1)) := by
    rw [← inter_iUnion, hcover, inter_univ]
  rw [hsub, measure_iUnion_null_iff]
  intro R
  have hR := ae_iff.mp ((ae_restrict_iff' isOpen_ball.measurableSet).mp (hball R))
  convert hR using 2
  ext x; simp [and_comm]

end WeakCompactnessAndRellich

end RealFracSobolev

end PaperLib
