module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import PaperLib.Analysis.TorusSobolev.Fractional
public import PaperLib.Analysis.TorusSobolev.FractionalEmbedding

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Real-Valued Real-Order Periodic Sobolev Spaces on the Unit Torus

Constructs the real-valued real-order periodic Sobolev spaces $H^s(\mathbb{T}^d; \mathbb{R})$
on `UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`) with normalized Haar probability measure
`volume`. `MemRealFracSobolev s f` characterizes `f : Lp ℝ 2 volume` whose complexification
`Complex.ofRealCLM.compLpL 2 volume f` belongs to `MemFracSobolev s`. `RealFracSobolev d s`
pulls back the inner-product structure isometrically from `FracSobolev d s`, yielding a real
inner product space for all `s : ℝ` and a complete real Hilbert space for `0 ≤ s`, together with
real Fourier synthesis, symmetric frequency truncation, Hermitian Fourier multipliers, a
continuous linear equivalence with `PeriodicSobolev d 1 m`, and supercritical pointwise $C^k$
evaluations.

## Main declarations

* `UnitAddTorus.MemRealFracSobolev`, `UnitAddTorus.RealFracSobolev`,
  `UnitAddTorus.RealFracSobolev.toFracSobolev`, `UnitAddTorus.RealFracSobolev.instCompleteSpace`,
  `UnitAddTorus.RealFracSobolev.toL2`, `UnitAddTorus.RealFracSobolev.toLower`,
  `UnitAddTorus.RealFracSobolev.ofComplex`, `UnitAddTorus.RealFracSobolev.ofRealCoeffs`,
  `UnitAddTorus.RealFracSobolev.ofRealFourierCoeffs`, `UnitAddTorus.RealFracSobolev.freqTrunc`,
  `UnitAddTorus.RealFracSobolev.realMultiplierCLM`,
  `UnitAddTorus.RealFracSobolev.realMultiplierCLMOfLe`.
* `UnitAddTorus.PeriodicSobolev.toRealFracSobolev`,
  `UnitAddTorus.RealFracSobolev.toPeriodicSobolev`,
  `UnitAddTorus.realFracSobolevEquivPeriodicSobolev`.
* `UnitAddTorus.realSobolevRep`, `UnitAddTorus.RealFracSobolev.toContinuousMapCLM`,
  `UnitAddTorus.RealFracSobolev.evalCLM`, `UnitAddTorus.contDiff_realSobolevRep_lift`,
  `UnitAddTorus.exists_norm_iteratedFDeriv_realSobolevRep_le`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Real `L²` Complexification Bridge and `MemRealFracSobolev` -/

section Membership

variable {d : Type*} [Fintype d]

private abbrev ofRealLp (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f

private abbrev reLp (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Lp ℝ 2 (volume : Measure (UnitAddTorus d)) :=
  Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f

private theorem ofRealLp_ae (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    (ofRealLp f : UnitAddTorus d → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

private theorem ofRealLp_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    ofRealLp (c • f) = (c : ℂ) • ofRealLp f := by
  apply Lp.ext
  filter_upwards [ofRealLp_ae (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (c : ℂ) (ofRealLp f),
    ofRealLp_ae f] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  simp only [Pi.smul_apply, h4, smul_eq_mul, Complex.ofReal_mul]

private theorem reLp_smul (r : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    reLp ((r : ℂ) • f) = r • reLp f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL ((r : ℂ) • f), Lp.coeFn_smul r (reLp f),
    Complex.reCLM.coeFn_compLpL f, Lp.coeFn_smul (r : ℂ) f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]
  simp only [Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem mFourierCoeff_add_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact mFourierCoeff_add ((Lp.memLp f).integrable one_le_two)
    ((Lp.memLp g).integrable one_le_two) k

private theorem mFourierCoeff_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f), mFourierCoeff_smul, smul_eq_mul]

private theorem hasSum_sq_mFourierCoeff_vol (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun k : d → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := FracSobolev.hasSum_norm_sq ⟨f, memFracSobolev_zero_order f⟩
  rw [FracSobolev.norm_zero_order] at h
  simpa only [Real.rpow_zero, one_mul] using h

/-- Complex Fourier coefficients of the complexification `Complex.ofRealCLM.compLpL 2 volume f`
equal `torusCosCoeff f k + torusSinCoeff f k * I`. -/
theorem mFourierCoeff_ofRealLp (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierCoeff (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) k =
      ((torusCosCoeff f k : ℝ) : ℂ) + ((torusSinCoeff f k : ℝ) : ℂ) * I := by
  rw [mFourierCoeff_congr_ae (ofRealLp_ae f) k,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint : Integrable (fun x : UnitAddTorus d ↦ mFourier (-k) x • (f x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp ((Lp.memLp f).integrable one_le_two)).bdd_smul 1
      (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
  apply Complex.ext
  · rw [show (∫ x, mFourier (-k) x • (f x : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-k) x • (f x : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint, torusCosCoeff_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero])
  · rw [show (∫ x, mFourier (-k) x • (f x : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-k) x • (f x : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint, torusSinCoeff_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add])

/-- Squared norm of the `k`-th Fourier coefficient of `Complex.ofRealCLM.compLpL 2 volume f`. -/
theorem norm_sq_mFourierCoeff_ofRealLp (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) :
    ‖mFourierCoeff (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) k‖ ^ 2 =
      torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2 := by
  rw [mFourierCoeff_ofRealLp, Complex.sq_norm, Complex.normSq_apply]; simp [sq]

/-- Hermitian conjugate symmetry of Fourier coefficients of a real-valued `L²` function. -/
theorem mFourierCoeff_ofRealLp_neg (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) :
    mFourierCoeff (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) (-k) =
      conj (mFourierCoeff
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) k) := by
  rw [mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp, torusCosCoeff_neg, torusSinCoeff_neg]
  simp only [ofReal_neg, map_add, map_mul, conj_ofReal, conj_I]; ring

/-- `Complex.ofRealCLM.compLpL 2 volume` preserves the `L²` norm. -/
@[simp]
theorem norm_ofRealLp (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    ‖Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f‖ = ‖f‖ := by
  have heq : ‖ofRealLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    refine ((hasSum_sq_mFourierCoeff_vol (ofRealLp f)).congr_fun fun k ↦ ?_).unique
      (hasSum_norm_sq_torusCoeff f)
    rw [norm_sq_mFourierCoeff_ofRealLp, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [norm_nonneg (ofRealLp f), norm_nonneg f]

/-- `Complex.ofRealCLM.compLpL 2 volume` is injective on `Lp ℝ 2 volume`. -/
theorem ofRealLp_injective :
    Function.Injective
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d))) := fun f g hfg ↦ by
  have h0 :
      ‖Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) (f - g)‖ = 0 := by
    rw [ContinuousLinearMap.map_sub, hfg, sub_self, norm_zero]
  rwa [norm_ofRealLp, norm_eq_zero, sub_eq_zero] at h0

/-- **Real-valued real-order periodic Sobolev membership** on `UnitAddTorus d`:
`MemFracSobolev s (Complex.ofRealCLM.compLpL 2 volume f)`. -/
def MemRealFracSobolev (s : ℝ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) : Prop :=
  MemFracSobolev s (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f)

theorem memRealFracSobolev_def (s : ℝ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    MemRealFracSobolev s f ↔
      MemFracSobolev s (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) := by
  rfl

@[simp, grind =]
theorem memRealFracSobolev_iff (s : ℝ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    MemRealFracSobolev s f ↔
      Summable fun k : d → ℤ ↦
        torusBracketSq k ^ s * (torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2) := by
  rw [memRealFracSobolev_def, memFracSobolev_iff]; simp_rw [norm_sq_mFourierCoeff_ofRealLp]

theorem memRealFracSobolev_zero_order (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    MemRealFracSobolev 0 f := memFracSobolev_zero_order _

theorem memRealFracSobolev_zero (s : ℝ) :
    MemRealFracSobolev s (0 : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) := by
  rw [memRealFracSobolev_def, map_zero]; exact memFracSobolev_zero s

theorem MemRealFracSobolev.add {s : ℝ} {f g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemRealFracSobolev s f) (hg : MemRealFracSobolev s g) :
    MemRealFracSobolev s (f + g) := by
  rw [memRealFracSobolev_def, map_add]; exact MemFracSobolev.add hf hg

theorem MemRealFracSobolev.smul {s : ℝ} (c : ℝ) {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemRealFracSobolev s f) : MemRealFracSobolev s (c • f) := by
  rw [memRealFracSobolev_def]; change MemFracSobolev s (ofRealLp (c • f))
  rw [ofRealLp_smul]; exact MemFracSobolev.smul (c : ℂ) hf

theorem MemRealFracSobolev.neg {s : ℝ} {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemRealFracSobolev s f) : MemRealFracSobolev s (-f) := by
  rw [memRealFracSobolev_def, map_neg]; exact MemFracSobolev.neg hf

theorem MemRealFracSobolev.sub {s : ℝ} {f g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemRealFracSobolev s f) (hg : MemRealFracSobolev s g) :
    MemRealFracSobolev s (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem MemRealFracSobolev.of_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s₂ f) :
    MemRealFracSobolev s₁ f := MemFracSobolev.of_le h hf

/-- Any real `L²` class agreeing a.e. with `f : UnitAddTorus d → ℝ` whose periodic lift is `C^m`
(`m : ℕ`) satisfies `MemRealFracSobolev (m : ℝ)`. -/
theorem memRealFracSobolev_nat_of_contDiff_ae {m : ℕ} {f : UnitAddTorus d → ℝ}
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
    {F : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hF : (F : UnitAddTorus d → ℝ) =ᵐ[volume] f) : MemRealFracSobolev (m : ℝ) F := by
  rw [memRealFracSobolev_def]
  exact memFracSobolev_nat_of_contDiff_ae
    ((Complex.ofRealCLM.contDiff.of_le (mod_cast le_top)).comp hf)
    ((ofRealLp_ae F).trans (hF.mono fun _ h ↦ congrArg Complex.ofReal h))

/-- If `f : UnitAddTorus d → ℝ` is continuous with `C^m` periodic lift (`m : ℕ`), then its `L²`
class satisfies `MemRealFracSobolev (m : ℝ)`. -/
theorem memRealFracSobolev_nat_of_contDiff {m : ℕ} {f : UnitAddTorus d → ℝ}
    (hf_cont : Continuous f)
    (hf : ContDiff ℝ m fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :
    MemRealFracSobolev (m : ℝ)
      ((hf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp f) :=
  memRealFracSobolev_nat_of_contDiff_ae hf (MemLp.coeFn_toLp _)

end Membership

/-! ### 2. Real Sobolev Space `RealFracSobolev d s` and Hilbert Space Structure -/

/-- **Real-valued real-order periodic Sobolev space** $H^s(\mathbb{T}^d; \mathbb{R})$ of order
`s : ℝ` on `UnitAddTorus d`, modeled as `val : Lp ℝ 2 volume` with `MemRealFracSobolev s val`. -/
@[ext]
structure RealFracSobolev (d : Type*) [Fintype d] (s : ℝ) where
  /-- The underlying real-valued `L²(UnitAddTorus d, ℝ)` function. -/
  val : Lp ℝ 2 (volume : Measure (UnitAddTorus d))
  /-- Weighted Fourier summability of order `s`. -/
  mem : MemRealFracSobolev s val

namespace RealFracSobolev

section Algebraic

variable {d : Type*} [Fintype d] {s : ℝ}

theorem val_injective : Function.Injective
    (RealFracSobolev.val : RealFracSobolev d s → Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :=
  fun _ _ h ↦ RealFracSobolev.ext h

instance instZero : Zero (RealFracSobolev d s) := ⟨⟨0, memRealFracSobolev_zero s⟩⟩

instance instAdd : Add (RealFracSobolev d s) := ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add v.mem⟩⟩

instance instNeg : Neg (RealFracSobolev d s) := ⟨fun u ↦ ⟨-u.val, u.mem.neg⟩⟩

instance instSub : Sub (RealFracSobolev d s) := ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub v.mem⟩⟩

instance instSMulReal : SMul ℝ (RealFracSobolev d s) := ⟨fun c u ↦ ⟨c • u.val, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (RealFracSobolev d s) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (RealFracSobolev d s) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem val_zero : (0 : RealFracSobolev d s).val = 0 := by rfl

@[simp] theorem val_add (u v : RealFracSobolev d s) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : RealFracSobolev d s) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : RealFracSobolev d s) : (u - v).val = u.val - v.val := by rfl

@[simp] theorem val_smul (c : ℝ) (u : RealFracSobolev d s) : (c • u).val = c • u.val := by rfl

instance instAddCommGroup : AddCommGroup (RealFracSobolev d s) :=
  fast_instance% val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℝ n u.val)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℝ n u.val)

instance instModuleReal : Module ℝ (RealFracSobolev d s) :=
  fast_instance% val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Real-linear embedding of `RealFracSobolev d s` into `FracSobolev d s`. -/
def toFracSobolevLM : RealFracSobolev d s →ₗ[ℝ] FracSobolev d s where
  toFun u := ⟨ofRealLp u.val, u.mem⟩
  map_add' u v := FracSobolev.ext (map_add (Complex.ofRealCLM.compLpL 2 volume) u.val v.val)
  map_smul' c u := FracSobolev.ext (ofRealLp_smul c u.val)

theorem toFracSobolevLM_injective :
    Function.Injective (toFracSobolevLM (d := d) (s := s)) := fun _ _ huv ↦
  RealFracSobolev.ext (ofRealLp_injective (congrArg FracSobolev.val huv))

instance instNormedAddCommGroup : NormedAddCommGroup (RealFracSobolev d s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toFracSobolevLM toFracSobolevLM_injective

instance instNormedSpace : NormedSpace ℝ (RealFracSobolev d s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toFracSobolevLM

instance instInnerProductSpace : InnerProductSpace ℝ (RealFracSobolev d s) :=
  let _ : InnerProductSpace ℝ (FracSobolev d s) := InnerProductSpace.complexToReal
  fast_instance% InnerProductSpace.induced (toFracSobolevLM (d := d) (s := s))

/-- Isometric real-linear embedding `RealFracSobolev d s →L[ℝ] FracSobolev d s`. -/
def toFracSobolev : RealFracSobolev d s →L[ℝ] FracSobolev d s :=
  LinearMap.mkContinuous toFracSobolevLM 1 fun u ↦ by rw [one_mul]; rfl

theorem toFracSobolev_def :
    (toFracSobolev : RealFracSobolev d s →L[ℝ] FracSobolev d s) =
      LinearMap.mkContinuous toFracSobolevLM 1 fun _ ↦ by rw [one_mul]; rfl := by rfl

theorem val_toFracSobolev (u : RealFracSobolev d s) :
    (u.toFracSobolev).val =
      Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) u.val := by rfl

private theorem val_toFracSobolev_smul (c : ℝ) (u : RealFracSobolev d s) :
    (c • u).toFracSobolev.val = (c : ℂ) • u.toFracSobolev.val :=
  ofRealLp_smul c u.val

theorem toFracSobolev_injective : Function.Injective (toFracSobolev (d := d) (s := s)) :=
  toFracSobolevLM_injective

@[simp]
theorem norm_toFracSobolev (u : RealFracSobolev d s) : ‖u.toFracSobolev‖ = ‖u‖ := by rfl

theorem isometry_toFracSobolev : Isometry (toFracSobolev (d := d) (s := s)) :=
  AddMonoidHomClass.isometry_of_norm _ fun u ↦ norm_toFracSobolev u

theorem inner_toFracSobolev (u v : RealFracSobolev d s) :
    ⟪u, v⟫_ℝ = (⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ).re := by rfl

/-- Real Fourier Parseval formula for the inner product on `RealFracSobolev d s`. -/
theorem hasSum_inner (u v : RealFracSobolev d s) :
    HasSum (fun k : d → ℤ ↦
        torusBracketSq k ^ s *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k))
      ⟪u, v⟫_ℝ := by
  have h := Complex.reCLM.hasSum (FracSobolev.hasSum_inner u.toFracSobolev v.toFracSobolev)
  have hR : Complex.reCLM ⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ = ⟪u, v⟫_ℝ := rfl
  rw [hR] at h
  refine h.congr_fun fun k ↦ ?_
  rw [val_toFracSobolev, val_toFracSobolev, mFourierCoeff_ofRealLp, mFourierCoeff_ofRealLp]
  simp only [Complex.reCLM_apply, map_add, map_mul, conj_ofReal, conj_I, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_neg, neg_re, neg_im]; ring

/-- Real Fourier Plancherel formula for `‖u‖ ^ 2` on `RealFracSobolev d s`. -/
theorem hasSum_norm_sq (u : RealFracSobolev d s) :
    HasSum (fun k : d → ℤ ↦
        torusBracketSq k ^ s * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

end Algebraic

/-! ### 3. Completeness (`0 ≤ s`), Inclusions, Synthesis, Truncation, and Multipliers -/

section CompletenessAndAPI

variable {d : Type*} [Fintype d]

theorem norm_val_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev d s) :
    ‖u.val‖ ≤ ‖u‖ := by
  rw [← norm_ofRealLp u.val, ← val_toFracSobolev u, ← norm_toFracSobolev u]
  exact FracSobolev.norm_val_le_of_nonneg hs u.toFracSobolev

/-- Continuous real-linear inclusion `RealFracSobolev d s →L[ℝ] Lp ℝ 2 volume` for `0 ≤ s`. -/
def toL2 {s : ℝ} (hs : 0 ≤ s) :
    RealFracSobolev d s →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus d)) :=
  LinearMap.mkContinuous ⟨⟨RealFracSobolev.val, fun _ _ ↦ val_add _ _⟩, fun _ _ ↦ val_smul _ _⟩
    1 (fun u ↦ by rw [one_mul]; exact norm_val_le_of_nonneg hs u)

@[simp] theorem toL2_apply {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev d s) :
    toL2 hs u = u.val := by rfl

@[simp] theorem norm_zero_order (u : RealFracSobolev d 0) : ‖u‖ = ‖u.val‖ := by
  rw [← norm_toFracSobolev u, FracSobolev.norm_zero_order, val_toFracSobolev, norm_ofRealLp]

private theorem isClosed_range_toFracSobolev {s : ℝ} (hs : 0 ≤ s) :
    IsClosed (Set.range (toFracSobolev (d := d) (s := s))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have hucauchy : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hfy.cauchySeq ε hε
    ⟨N, fun a ha b hb ↦ by rw [← isometry_toFracSobolev.dist_eq, hu a, hu b]; exact hN a ha b hb⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toL2 hs).uniformContinuous.comp_cauchySeq hucauchy)
  have hv_c : Tendsto (fun n ↦ (u n).toFracSobolev.val) atTop (𝓝 (ofRealLp v)) := by
    have hcont : Continuous (ofRealLp (d := d)) := (Complex.ofRealCLM.compLpL 2 volume).continuous
    simpa only [Function.comp_def, val_toFracSobolev, toL2_apply] using (hcont.tendsto v).comp hv
  have hy_val : Tendsto (fun n ↦ (u n).toFracSobolev.val) atTop (𝓝 y.val) := by
    have hcont : Continuous (FracSobolev.toL2 (d := d) hs) := (FracSobolev.toL2 hs).continuous
    simpa only [Function.comp_def, FracSobolev.toL2_apply, ← hu] using (hcont.tendsto y).comp hfy
  have hveq : ofRealLp v = y.val := tendsto_nhds_unique hv_c hy_val
  refine ⟨⟨v, ?_⟩, FracSobolev.ext hveq⟩
  rw [memRealFracSobolev_def]; change MemFracSobolev s (ofRealLp v); rw [hveq]; exact y.mem

/-- Completeness of `RealFracSobolev d s` for `0 ≤ s` (`[Fact (0 ≤ s)]`). -/
instance instCompleteSpace {s : ℝ} [hs : Fact (0 ≤ s)] :
    CompleteSpace (RealFracSobolev d s) :=
  (completeSpace_iff_isComplete_range isometry_toFracSobolev.isUniformInducing).2
    (isClosed_range_toFracSobolev hs.out).isComplete

/-- Explicit-hypothesis completeness of `RealFracSobolev d s` when `0 ≤ s`. -/
theorem completeSpace_of_nonneg {s : ℝ} (hs : 0 ≤ s) : CompleteSpace (RealFracSobolev d s) :=
  let _ : Fact (0 ≤ s) := ⟨hs⟩; instCompleteSpace

/-- Continuous contractive inclusion `RealFracSobolev d s₂ →L[ℝ] RealFracSobolev d s₁`
for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    RealFracSobolev d s₂ →L[ℝ] RealFracSobolev d s₁ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.val, u.mem.of_le h⟩, fun _ _ ↦ RealFracSobolev.ext (val_add _ _)⟩,
      fun _ _ ↦ RealFracSobolev.ext (val_smul _ _)⟩
    1 fun u ↦ by
      rw [one_mul]
      let u' : RealFracSobolev d s₁ := ⟨u.val, u.mem.of_le h⟩
      change ‖u'‖ ≤ ‖u‖; rw [← norm_toFracSobolev u', ← norm_toFracSobolev u]
      have hlow : u'.toFracSobolev = FracSobolev.toLower h u.toFracSobolev :=
        FracSobolev.ext (by rw [val_toFracSobolev, FracSobolev.val_toLower, val_toFracSobolev])
      rw [hlow]; exact FracSobolev.norm_toLower_le h u.toFracSobolev

@[simp] theorem val_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev d s₂) :
    (toLower h u).val = u.val := by rfl

theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) h) := fun _ _ huv ↦
  RealFracSobolev.ext (by rw [← val_toLower h, ← val_toLower h, huv])

theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev d s₂) :
    ‖toLower h u‖ ≤ ‖u‖ :=
  (toLower h).le_opNorm u |>.trans <| by
    dsimp only [toLower]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg u)

@[simp] theorem toLower_refl {s : ℝ} (u : RealFracSobolev d s) : toLower le_rfl u = u :=
  RealFracSobolev.ext (val_toLower le_rfl u)

@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : RealFracSobolev d s₃) : toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u :=
  RealFracSobolev.ext (by simp only [val_toLower])

theorem toFracSobolev_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev d s₂) :
    (toLower h u).toFracSobolev = FracSobolev.toLower h u.toFracSobolev :=
  FracSobolev.ext (by
    rw [val_toFracSobolev, FracSobolev.val_toLower, val_toLower, val_toFracSobolev])

/-- Fourier uniqueness on `RealFracSobolev d s` via complexified Fourier coefficients. -/
theorem eq_of_mFourierCoeff_eq {s : ℝ} {u v : RealFracSobolev d s}
    (h : ∀ k : d → ℤ,
      mFourierCoeff u.toFracSobolev.val k = mFourierCoeff v.toFracSobolev.val k) : u = v :=
  toFracSobolev_injective (FracSobolev.eq_of_mFourierCoeff_eq h)

private theorem mFourierCoeff_ofReal_re_lp
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierCoeff (ofRealLp (reLp f)) k =
      (mFourierCoeff f k + conj (mFourierCoeff f (-k))) / 2 := by
  let fConj := (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume f
  have hcj (z : ℂ) : (Complex.conjCLE.toContinuousLinearMap) z = conj z := rfl
  have hae : (ofRealLp (reLp f) : UnitAddTorus d → ℂ) =ᵐ[volume]
      ((1 / 2 : ℂ) • (f + fConj) : Lp ℂ 2 volume) := by
    filter_upwards [ofRealLp_ae (reLp f), Complex.reCLM.coeFn_compLpL f,
      Lp.coeFn_smul (1 / 2 : ℂ) (f + fConj), Lp.coeFn_add f fConj,
      (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f] with x h1 h2 h3 h4 h5
    have hre_eq : ((Complex.reCLM (f x) : ℝ) : ℂ) = (f x + conj (f x)) / 2 := by
      apply Complex.ext <;> simp
    rw [h1, h2, hre_eq, h3, Pi.smul_apply, h4, Pi.add_apply, h5, hcj]
    simp only [smul_eq_mul]; ring
  rw [mFourierCoeff_congr_ae hae k, mFourierCoeff_smul_lp, mFourierCoeff_add_lp]
  have hconj : mFourierCoeff fConj k = conj (mFourierCoeff f (-k)) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have h1 : ∫ x, mFourier (-k) x • fConj x = ∫ x, conj (mFourier (- -k) x • f x) :=
      integral_congr_ae (((Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL f).mono
        fun x hx ↦ by
          change mFourier (-k) x • fConj x = _; rw [hx]; dsimp only; rw [hcj]
          simp only [neg_neg, smul_eq_mul, map_mul, ← mFourier_neg])
    rw [h1]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (((Lp.memLp f).integrable one_le_two).bdd_smul 1
        (mFourier (- -k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_mFourier_apply _ x).le))
  rw [hconj]; ring

private theorem sq_norm_add_conj_div_two_le (a b : ℂ) :
    ‖(a + conj b) / 2‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [norm_div, Complex.norm_ofNat, div_pow]
  have htri : ‖a + conj b‖ ≤ ‖a‖ + ‖b‖ := by
    simpa only [Complex.norm_conj] using norm_add_le a (conj b)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖a‖ - ‖b‖)]

private theorem re_energy_term_le (s : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) :
    torusBracketSq k ^ s * ‖mFourierCoeff (ofRealLp (reLp f)) k‖ ^ 2 ≤
      (torusBracketSq k ^ s * ‖mFourierCoeff f k‖ ^ 2 +
        torusBracketSq k ^ s * ‖mFourierCoeff f (-k)‖ ^ 2) / 2 := by
  rw [mFourierCoeff_ofReal_re_lp]
  calc torusBracketSq k ^ s *
        ‖(mFourierCoeff f k + conj (mFourierCoeff f (-k))) / 2‖ ^ 2
      ≤ torusBracketSq k ^ s *
          ((‖mFourierCoeff f k‖ ^ 2 + ‖mFourierCoeff f (-k)‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (sq_norm_add_conj_div_two_le _ _)
          (torusBracketSq_rpow_nonneg s k)
    _ = _ := by ring

private theorem memRealFracSobolev_re {s : ℝ} (f : FracSobolev d s) :
    MemRealFracSobolev s (reLp f.val) := by
  rw [memRealFracSobolev_def, memFracSobolev_iff]
  have hneg : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff f.val (-k)‖ ^ 2 :=
    ((Equiv.neg (d → ℤ)).summable_iff.2 ((memFracSobolev_iff s f.val).1 f.mem)).congr
      fun k ↦ by simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg]
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (torusBracketSq_rpow_nonneg s k) (sq_nonneg _))
    (re_energy_term_le s f.val) ((((memFracSobolev_iff s f.val).1 f.mem).add hneg).div_const 2)

private theorem norm_re_frac_le {s : ℝ} (f : FracSobolev d s) :
    ‖(⟨reLp f.val, memRealFracSobolev_re f⟩ : RealFracSobolev d s)‖ ≤ ‖f‖ := by
  let g : RealFracSobolev d s := ⟨reLp f.val, memRealFracSobolev_re f⟩
  have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hneg : HasSum (fun k : d → ℤ ↦
          torusBracketSq k ^ s * ‖mFourierCoeff f.val (-k)‖ ^ 2) (‖f‖ ^ 2) :=
      ((Equiv.neg (d → ℤ)).hasSum_iff.2 (FracSobolev.hasSum_norm_sq f)).congr_fun
        fun k ↦ by simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg]
    have hrhs : HasSum (fun k : d → ℤ ↦ (torusBracketSq k ^ s * ‖mFourierCoeff f.val k‖ ^ 2 +
          torusBracketSq k ^ s * ‖mFourierCoeff f.val (-k)‖ ^ 2) / 2) (‖f‖ ^ 2) := by
      have hadd := ((FracSobolev.hasSum_norm_sq f).add hneg).div_const 2
      rwa [add_self_div_two] at hadd
    have hgf : HasSum (fun k : d → ℤ ↦ torusBracketSq k ^ s *
          ‖mFourierCoeff g.toFracSobolev.val k‖ ^ 2) (‖g‖ ^ 2) := by
      simpa only [← norm_toFracSobolev g] using FracSobolev.hasSum_norm_sq g.toFracSobolev
    exact hasSum_le (re_energy_term_le s f.val) hgf hrhs
  nlinarith [norm_nonneg g, norm_nonneg f]

/-- Continuous real-linear projection `FracSobolev d s →L[ℝ] RealFracSobolev d s` taking the
real part. -/
def ofComplex {s : ℝ} : FracSobolev d s →L[ℝ] RealFracSobolev d s :=
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ ⟨reLp f.val, memRealFracSobolev_re f⟩,
      fun _ _ ↦ RealFracSobolev.ext (map_add (Complex.reCLM.compLpL 2 volume) _ _)⟩,
      fun r f ↦ RealFracSobolev.ext <| by
        change reLp (r • f).val = r • reLp f.val
        have hval : (r • f).val = (r : ℂ) • f.val := by
          rw [← Complex.coe_smul r f, FracSobolev.val_smul]
        rw [hval, reLp_smul]⟩
    1 fun f ↦ by rw [one_mul]; exact norm_re_frac_le f

@[simp]
theorem mFourierCoeff_ofComplex {s : ℝ} (f : FracSobolev d s) (k : d → ℤ) :
    mFourierCoeff (ofComplex f).toFracSobolev.val k =
      (mFourierCoeff f.val k + conj (mFourierCoeff f.val (-k))) / 2 :=
  mFourierCoeff_ofReal_re_lp f.val k

theorem norm_ofComplex_le {s : ℝ} (f : FracSobolev d s) : ‖ofComplex f‖ ≤ ‖f‖ :=
  norm_re_frac_le f

@[simp]
theorem ofComplex_toFracSobolev {s : ℝ} (u : RealFracSobolev d s) :
    ofComplex u.toFracSobolev = u := by
  refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_ofComplex, val_toFracSobolev, mFourierCoeff_ofRealLp_neg,
    Complex.conj_conj, add_self_div_two]

/-- **Real Fourier synthesis** in `RealFracSobolev d s` from a Hermitian sequence
`c : (d → ℤ) → ℂ` (`c (-k) = star (c k)`) with finite `H^s` and `L²` energies. -/
def ofRealCoeffs {s : ℝ} (c : (d → ℤ) → ℂ) (hHerm : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) : RealFracSobolev d s :=
  ⟨reLp (FracSobolev.ofCoefficients c hs hl2).val, by
    rw [memRealFracSobolev_def, memFracSobolev_iff]
    refine hs.congr fun k ↦ ?_
    rw [mFourierCoeff_ofReal_re_lp, FracSobolev.mFourierCoeff_ofCoefficients,
      FracSobolev.mFourierCoeff_ofCoefficients, hHerm k]
    change _ = torusBracketSq k ^ s * ‖(c k + conj (conj (c k))) / 2‖ ^ 2
    rw [Complex.conj_conj, add_self_div_two]⟩

@[simp]
theorem mFourierCoeff_ofRealCoeffs {s : ℝ} (c : (d → ℤ) → ℂ) (hHerm : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) (k : d → ℤ) :
    mFourierCoeff (ofRealCoeffs c hHerm hs hl2).toFracSobolev.val k = c k := by
  dsimp only [ofRealCoeffs]; rw [val_toFracSobolev, mFourierCoeff_ofReal_re_lp,
    FracSobolev.mFourierCoeff_ofCoefficients, FracSobolev.mFourierCoeff_ofCoefficients, hHerm k]
  change (c k + conj (conj (c k))) / 2 = c k; rw [Complex.conj_conj, add_self_div_two]

private theorem norm_sq_complex_add_I (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

omit [Fintype d] in
private theorem herm_of_even_odd {c s' : (d → ℤ) → ℝ} (hc : ∀ k, c (-k) = c k)
    (hs' : ∀ k, s' (-k) = -s' k) (k : d → ℤ) :
    ((c (-k) : ℂ) + (s' (-k) : ℂ) * I) = star ((c k : ℂ) + (s' k : ℂ) * I) := by
  rw [hc k, hs' k]
  change (c k : ℂ) + ((-s' k : ℝ) : ℂ) * I = conj ((c k : ℂ) + (s' k : ℂ) * I)
  simp only [ofReal_neg, map_add, map_mul, conj_ofReal, conj_I]; ring

/-- Synthesize `RealFracSobolev d s` from even cosine coefficients `c` and odd sine coefficients
`s'` with finite `H^s` and `L²` energies. -/
def ofRealFourierCoeffs {s : ℝ} (c s' : (d → ℤ) → ℝ) (hc : ∀ k, c (-k) = c k)
    (hs' : ∀ k, s' (-k) = -s' k)
    (hsum : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * (c k ^ 2 + s' k ^ 2))
    (hl2 : Summable fun k : d → ℤ ↦ c k ^ 2 + s' k ^ 2) : RealFracSobolev d s :=
  ofRealCoeffs (fun k ↦ (c k : ℂ) + (s' k : ℂ) * I) (herm_of_even_odd hc hs')
    (hsum.congr fun k ↦ by rw [norm_sq_complex_add_I])
    (hl2.congr fun k ↦ (norm_sq_complex_add_I (c k) (s' k)).symm)

@[simp]
theorem torusCosCoeff_ofRealFourierCoeffs {s : ℝ} (c s' : (d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs' : ∀ k, s' (-k) = -s' k)
    (hsum : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * (c k ^ 2 + s' k ^ 2))
    (hl2 : Summable fun k : d → ℤ ↦ c k ^ 2 + s' k ^ 2) (k : d → ℤ) :
    torusCosCoeff (ofRealFourierCoeffs c s' hc hs' hsum hl2).val k = c k := by
  have h : mFourierCoeff (ofRealFourierCoeffs c s' hc hs' hsum hl2).toFracSobolev.val k =
      (c k : ℂ) + (s' k : ℂ) * I := mFourierCoeff_ofRealCoeffs _ _ _ _ k
  rw [val_toFracSobolev, mFourierCoeff_ofRealLp] at h; simpa using congrArg Complex.re h

@[simp]
theorem torusSinCoeff_ofRealFourierCoeffs {s : ℝ} (c s' : (d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs' : ∀ k, s' (-k) = -s' k)
    (hsum : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * (c k ^ 2 + s' k ^ 2))
    (hl2 : Summable fun k : d → ℤ ↦ c k ^ 2 + s' k ^ 2) (k : d → ℤ) :
    torusSinCoeff (ofRealFourierCoeffs c s' hc hs' hsum hl2).val k = s' k := by
  have h : mFourierCoeff (ofRealFourierCoeffs c s' hc hs' hsum hl2).toFracSobolev.val k =
      (c k : ℂ) + (s' k : ℂ) * I := mFourierCoeff_ofRealCoeffs _ _ _ _ k
  rw [val_toFracSobolev, mFourierCoeff_ofRealLp] at h; simpa using congrArg Complex.im h

private theorem mem_symmClosure_iff (S : Finset (d → ℤ)) (k : d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  classical
  simp only [Finset.mem_union, Finset.mem_image]
  exact ⟨fun h ↦ h.elim (fun hk ↦ Or.inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨j, hj, hjk⟩ ↦ Or.inl ((neg_inj.1 hjk) ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ Or.inr ⟨k, hk, rfl⟩)
      (fun ⟨j, hj, hjk⟩ ↦ by rw [← hjk, neg_neg]; exact Or.inl hj)⟩

/-- Symmetric finite-frequency truncation of `u : RealFracSobolev d s` onto `S ∪ (-S)`. -/
def freqTrunc {s : ℝ} (S : Finset (d → ℤ)) (u : RealFracSobolev d s) : RealFracSobolev d s := by
  classical
  exact ofComplex (FracSobolev.freqTrunc (S ∪ S.image Neg.neg) u.toFracSobolev)

theorem mFourierCoeff_freqTrunc {s : ℝ} (S : Finset (d → ℤ)) (u : RealFracSobolev d s)
    (k : d → ℤ) [Decidable (k ∈ S ∪ S.image Neg.neg)] :
    mFourierCoeff (freqTrunc S u).toFracSobolev.val k =
      if k ∈ S ∪ S.image Neg.neg then mFourierCoeff u.toFracSobolev.val k else 0 := by
  classical
  dsimp only [freqTrunc]
  rw [mFourierCoeff_ofComplex, FracSobolev.mFourierCoeff_freqTrunc,
    FracSobolev.mFourierCoeff_freqTrunc]
  have hmem := mem_symmClosure_iff S k
  by_cases hk : k ∈ S ∪ S.image Neg.neg
  · simp only [hk, hmem.2 hk, ↓reduceIte, val_toFracSobolev, mFourierCoeff_ofRealLp_neg,
      Complex.conj_conj, add_self_div_two]
  · simp only [hk, mt hmem.1 hk, ↓reduceIte, map_zero, add_zero, zero_div]

theorem tendsto_freqTrunc {s : ℝ} (u : RealFracSobolev d s) :
    Tendsto (fun S : Finset (d → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  classical
  have ht : Tendsto (fun T : Finset (d → ℤ) ↦
      ofComplex (FracSobolev.freqTrunc T u.toFracSobolev)) atTop (𝓝 u) := by
    simpa only [Function.comp_def, ofComplex_toFracSobolev] using
      (ofComplex.continuous.tendsto u.toFracSobolev).comp
        (FracSobolev.tendsto_freqTrunc u.toFracSobolev)
  rw [Metric.tendsto_atTop] at ht ⊢
  exact fun ε hε ↦ let ⟨S₀, hS₀⟩ := ht ε hε
    ⟨S₀, fun S hS ↦ hS₀ (S ∪ S.image Neg.neg) (hS.trans Finset.subset_union_left)⟩

private theorem mFourierCoeff_re_multiplier_eq {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) (u : RealFracSobolev d s₁) (w : FracSobolev d s₂)
    (hw : ∀ k, mFourierCoeff w.val k = σ k * mFourierCoeff u.toFracSobolev.val k) (k : d → ℤ) :
    mFourierCoeff (ofRealLp (reLp w.val)) k = σ k * mFourierCoeff u.toFracSobolev.val k := by
  rw [mFourierCoeff_ofReal_re_lp, hw k, hw (-k), hHerm k, val_toFracSobolev,
    mFourierCoeff_ofRealLp_neg]
  change (σ k * mFourierCoeff (ofRealLp u.val) k +
      conj (conj (σ k) * conj (mFourierCoeff (ofRealLp u.val) k))) / 2 = _
  rw [map_mul, Complex.conj_conj, Complex.conj_conj, add_self_div_two]

private def mkRealMultiplierCLM {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) (T : FracSobolev d s₁ →L[ℂ] FracSobolev d s₂)
    (hCoeff : ∀ u k, mFourierCoeff (T u).val k = σ k * mFourierCoeff u.val k)
    {C : ℝ} (hNorm : ∀ u, ‖T u‖ ≤ C * ‖u‖) :
    RealFracSobolev d s₁ →L[ℝ] RealFracSobolev d s₂ :=
  let mem_re : ∀ u : RealFracSobolev d s₁,
      MemRealFracSobolev s₂ (reLp (T u.toFracSobolev).val) := fun u ↦ by
    rw [memRealFracSobolev_def, memFracSobolev_iff]
    refine ((memFracSobolev_iff s₂ (T u.toFracSobolev).val).1
      (T u.toFracSobolev).mem).congr fun k ↦ ?_
    change _ = torusBracketSq k ^ s₂ * ‖mFourierCoeff (ofRealLp (reLp _)) k‖ ^ 2
    rw [mFourierCoeff_re_multiplier_eq σ hHerm u (T u.toFracSobolev) (hCoeff u.toFracSobolev) k,
      hCoeff u.toFracSobolev k]
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨reLp (T u.toFracSobolev).val, mem_re u⟩,
      fun _ _ ↦ RealFracSobolev.ext (by simp only [val_add, map_add, FracSobolev.val_add])⟩,
      fun r u ↦ RealFracSobolev.ext <| by
        change reLp (T (r • u).toFracSobolev).val = r • reLp (T u.toFracSobolev).val
        have h1 : (r • u).toFracSobolev = (r : ℂ) • u.toFracSobolev :=
          FracSobolev.ext (val_toFracSobolev_smul r u)
        rw [h1, map_smul, FracSobolev.val_smul, reLp_smul]⟩
    C fun u ↦ (norm_re_frac_le (T u.toFracSobolev)).trans
      (by simpa only [norm_toFracSobolev] using hNorm u.toFracSobolev)

private theorem mFourierCoeff_mkRealMultiplierCLM {s₁ s₂ : ℝ} (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) (T : FracSobolev d s₁ →L[ℂ] FracSobolev d s₂)
    (hCoeff : ∀ u k, mFourierCoeff (T u).val k = σ k * mFourierCoeff u.val k)
    {C : ℝ} (hNorm : ∀ u, ‖T u‖ ≤ C * ‖u‖) (u : RealFracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (mkRealMultiplierCLM σ hHerm T hCoeff hNorm u).toFracSobolev.val k =
      σ k * mFourierCoeff u.toFracSobolev.val k := by
  dsimp only [mkRealMultiplierCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, val_toFracSobolev]
  exact mFourierCoeff_re_multiplier_eq σ hHerm u _ (hCoeff u.toFracSobolev) k

private theorem nonneg_of_symbol_bound_real {s₁ s₂ : ℝ} {σ : (d → ℤ) → ℂ} {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) : 0 ≤ C := by
  have h0 := (norm_nonneg (σ 0)).trans (hσ 0)
  rwa [torusBracketSq_zero, Real.one_rpow, mul_one] at h0

/-- **Real fractional Fourier multiplier** `RealFracSobolev d s₁ →L[ℝ] RealFracSobolev d s₂`
for `0 ≤ s₂` and Hermitian symbol `σ (-k) = star (σ k)`. -/
def realMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    RealFracSobolev d s₁ →L[ℝ] RealFracSobolev d s₂ :=
  mkRealMultiplierCLM σ hHerm (FracSobolev.fracMultiplierCLM hs₂ σ hσ)
    (FracSobolev.mFourierCoeff_fracMultiplierCLM hs₂ σ hσ) fun u ↦
      (FracSobolev.fracMultiplierCLM hs₂ σ hσ).le_opNorm u |>.trans <|
        mul_le_mul_of_nonneg_right (FracSobolev.norm_fracMultiplierCLM_le hs₂ σ hσ) (norm_nonneg u)

@[simp]
theorem mFourierCoeff_realMultiplierCLM {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : RealFracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (realMultiplierCLM hs₂ σ hHerm hσ u).toFracSobolev.val k =
      σ k * mFourierCoeff u.toFracSobolev.val k :=
  mFourierCoeff_mkRealMultiplierCLM _ _ _ _ _ u k

theorem norm_realMultiplierCLM_le {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : RealFracSobolev d s₁) : ‖realMultiplierCLM hs₂ σ hHerm hσ u‖ ≤ C * ‖u‖ :=
  (realMultiplierCLM hs₂ σ hHerm hσ).le_opNorm u |>.trans <|
    mul_le_mul_of_nonneg_right (by
      dsimp only [realMultiplierCLM, mkRealMultiplierCLM]
      exact LinearMap.mkContinuous_norm_le _ (nonneg_of_symbol_bound_real hσ) _) (norm_nonneg u)

/-- **Smoothing real fractional Fourier multiplier** `RealFracSobolev d s₁ →L[ℝ]
RealFracSobolev d s₂` for `s₁ ≤ s₂` and Hermitian symbol `σ`. -/
def realMultiplierCLMOfLe {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2)) :
    RealFracSobolev d s₁ →L[ℝ] RealFracSobolev d s₂ :=
  mkRealMultiplierCLM σ hHerm (FracSobolev.fracMultiplierCLMOfLe hs σ hσ)
    (FracSobolev.mFourierCoeff_fracMultiplierCLMOfLe hs σ hσ) fun u ↦ by
      have hC0 : 0 ≤ C := nonneg_of_symbol_bound_real hσ
      have hsq : ‖FracSobolev.fracMultiplierCLMOfLe hs σ hσ u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_)
          (FracSobolev.hasSum_norm_sq (FracSobolev.fracMultiplierCLMOfLe hs σ hσ u))
          ((FracSobolev.hasSum_norm_sq u).mul_left (C ^ 2))
        rw [FracSobolev.mFourierCoeff_fracMultiplierCLMOfLe, norm_mul, mul_pow]
        have hσ2 : ‖σ k‖ ^ 2 ≤ C ^ 2 * torusBracketSq k ^ (s₁ - s₂) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hσ k) 2
          rwa [mul_pow, ← Real.rpow_two (torusBracketSq k ^ _),
            ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ (by norm_num)] at h1
        calc torusBracketSq k ^ s₂ * (‖σ k‖ ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2)
            ≤ torusBracketSq k ^ s₂ *
                (C ^ 2 * torusBracketSq k ^ (s₁ - s₂) * ‖mFourierCoeff u.val k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ2 (sq_nonneg _))
                (torusBracketSq_rpow_nonneg s₂ k)
          _ = C ^ 2 * ((torusBracketSq k ^ s₂ * torusBracketSq k ^ (s₁ - s₂)) *
                ‖mFourierCoeff u.val k‖ ^ 2) := by ring
          _ = C ^ 2 * (torusBracketSq k ^ s₁ * ‖mFourierCoeff u.val k‖ ^ 2) := by
              rw [← torusBracketSq_rpow_add, add_sub_cancel]
      nlinarith [norm_nonneg (FracSobolev.fracMultiplierCLMOfLe hs σ hσ u),
        mul_nonneg hC0 (norm_nonneg u)]

@[simp]
theorem mFourierCoeff_realMultiplierCLMOfLe {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : RealFracSobolev d s₁) (k : d → ℤ) :
    mFourierCoeff (realMultiplierCLMOfLe hs σ hHerm hσ u).toFracSobolev.val k =
      σ k * mFourierCoeff u.toFracSobolev.val k :=
  mFourierCoeff_mkRealMultiplierCLM _ _ _ _ _ u k

theorem norm_realMultiplierCLMOfLe_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (σ : (d → ℤ) → ℂ)
    (hHerm : ∀ k, σ (-k) = star (σ k)) {C : ℝ}
    (hσ : ∀ k : d → ℤ, ‖σ k‖ ≤ C * torusBracketSq k ^ ((s₁ - s₂) / 2))
    (u : RealFracSobolev d s₁) : ‖realMultiplierCLMOfLe hs σ hHerm hσ u‖ ≤ C * ‖u‖ :=
  (realMultiplierCLMOfLe hs σ hHerm hσ).le_opNorm u |>.trans <|
    mul_le_mul_of_nonneg_right (by
      dsimp only [realMultiplierCLMOfLe, mkRealMultiplierCLM]
      exact LinearMap.mkContinuous_norm_le _ (nonneg_of_symbol_bound_real hσ) _) (norm_nonneg u)

end CompletenessAndAPI

end RealFracSobolev

/-! ### 4. Bridge to `UnitAddTorus.PeriodicSobolev d 1 m` -/

section PeriodicSobolevBridge

theorem memRealFracSobolev_iff_memPeriodicSobolev {d m : ℕ}
    (u : Lp ℝ 2 (periodicBoxMeasure d 1)) :
    MemRealFracSobolev (m : ℝ) (periodicL2ToVolCLE d zero_lt_one u) ↔
      MemPeriodicSobolev 1 m u :=
  memFracSobolev_ofReal_iff_memPeriodicSobolev u

/-- Canonical continuous real-linear embedding
`PeriodicSobolev d 1 m →L[ℝ] RealFracSobolev (Fin d) (m : ℝ)`. -/
def PeriodicSobolev.toRealFracSobolev {d m : ℕ} :
    PeriodicSobolev d 1 m →L[ℝ] RealFracSobolev (Fin d) (m : ℝ) :=
  let f : PeriodicSobolev d 1 m → RealFracSobolev (Fin d) (m : ℝ) := fun u ↦
    ⟨periodicL2ToVolCLE d zero_lt_one u.val,
      (memRealFracSobolev_iff_memPeriodicSobolev u.val).2 u.mem⟩
  LinearMap.mkContinuous ⟨⟨f, fun _ _ ↦ RealFracSobolev.ext (map_add _ _ _)⟩,
    fun _ _ ↦ RealFracSobolev.ext (map_smul _ _ _)⟩ 1 fun u ↦ by
      rw [one_mul]; change ‖f u‖ ≤ ‖u‖; rw [← RealFracSobolev.norm_toFracSobolev (f u)]
      have hcomm : (f u).toFracSobolev = u.toFracSobolev := FracSobolev.ext (by
        rw [RealFracSobolev.val_toFracSobolev, PeriodicSobolev.val_toFracSobolev])
      rw [hcomm]; exact PeriodicSobolev.norm_toFracSobolev_le u

@[simp]
theorem PeriodicSobolev.val_toRealFracSobolev {d m : ℕ} (u : PeriodicSobolev d 1 m) :
    (u.toRealFracSobolev).val = periodicL2ToVolCLE d zero_lt_one u.val := by rfl

theorem PeriodicSobolev.toFracSobolev_toRealFracSobolev {d m : ℕ}
    (u : PeriodicSobolev d 1 m) : u.toRealFracSobolev.toFracSobolev = u.toFracSobolev :=
  FracSobolev.ext (by
    rw [RealFracSobolev.val_toFracSobolev, PeriodicSobolev.val_toRealFracSobolev,
      PeriodicSobolev.val_toFracSobolev])

theorem PeriodicSobolev.norm_toRealFracSobolev_le {d m : ℕ} (u : PeriodicSobolev d 1 m) :
    ‖u.toRealFracSobolev‖ ≤ ‖u‖ := by
  rw [← RealFracSobolev.norm_toFracSobolev, PeriodicSobolev.toFracSobolev_toRealFracSobolev]
  exact PeriodicSobolev.norm_toFracSobolev_le u

theorem PeriodicSobolev.norm_le_two_pi_pow_mul_toRealFracSobolev {d m : ℕ}
    (u : PeriodicSobolev d 1 m) : ‖u‖ ≤ (2 * Real.pi) ^ m * ‖u.toRealFracSobolev‖ := by
  rw [← RealFracSobolev.norm_toFracSobolev, PeriodicSobolev.toFracSobolev_toRealFracSobolev]
  exact PeriodicSobolev.norm_le_two_pi_pow_mul_toFracSobolev u

/-- Canonical continuous real-linear inverse
`RealFracSobolev (Fin d) (m : ℝ) →L[ℝ] PeriodicSobolev d 1 m`. -/
def RealFracSobolev.toPeriodicSobolev {d m : ℕ} :
    RealFracSobolev (Fin d) (m : ℝ) →L[ℝ] PeriodicSobolev d 1 m :=
  FracSobolev.toPeriodicSobolevRe.comp RealFracSobolev.toFracSobolev

@[simp]
theorem RealFracSobolev.val_toPeriodicSobolev {d m : ℕ}
    (u : RealFracSobolev (Fin d) (m : ℝ)) :
    (u.toPeriodicSobolev).val = (periodicL2ToVolCLE d zero_lt_one).symm u.val := by
  let w : PeriodicSobolev d 1 m :=
    ⟨(periodicL2ToVolCLE d zero_lt_one).symm u.val,
      (memRealFracSobolev_iff_memPeriodicSobolev _).1 (by simpa using u.mem)⟩
  have hwf : w.toFracSobolev = u.toFracSobolev :=
    FracSobolev.ext
      (by simp [w, PeriodicSobolev.val_toFracSobolev, RealFracSobolev.val_toFracSobolev])
  have hw : u.toPeriodicSobolev = w := by
    change u.toFracSobolev.toPeriodicSobolevRe = w
    rw [← hwf]; exact FracSobolev.toPeriodicSobolevRe_toFracSobolev w
  exact congrArg PeriodicSobolev.val hw

@[simp]
theorem PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev {d m : ℕ}
    (u : RealFracSobolev (Fin d) (m : ℝ)) :
    u.toPeriodicSobolev.toRealFracSobolev = u :=
  RealFracSobolev.ext <| by simp

@[simp]
theorem RealFracSobolev.toPeriodicSobolev_toRealFracSobolev {d m : ℕ}
    (u : PeriodicSobolev d 1 m) :
    u.toRealFracSobolev.toPeriodicSobolev = u :=
  PeriodicSobolev.ext <| by simp

/-- **Continuous linear equivalence** between `RealFracSobolev (Fin d) (m : ℝ)` and
`PeriodicSobolev d 1 m`. -/
def realFracSobolevEquivPeriodicSobolev (d m : ℕ) :
    RealFracSobolev (Fin d) (m : ℝ) ≃L[ℝ] PeriodicSobolev d 1 m :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    RealFracSobolev.toPeriodicSobolev PeriodicSobolev.toRealFracSobolev
    (ContinuousLinearMap.ext RealFracSobolev.toPeriodicSobolev_toRealFracSobolev)
    (ContinuousLinearMap.ext PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev)

end PeriodicSobolevBridge

/-! ### 5. Real Pointwise $C^k$ Evaluation (`realSobolevRep`, `toContinuousMapCLM`, `evalCLM`) -/

section Representative

variable {d : Type*} [Fintype d]

/-- **Canonical real Fourier representative** of `f : Lp ℝ 2 volume` on `UnitAddTorus d`,
defined as the real part of `sobolevRep (Complex.ofRealCLM.compLpL 2 volume f) z`. -/
def realSobolevRep (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) (z : UnitAddTorus d) : ℝ :=
  (sobolevRep (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) z).re

theorem realSobolevRep_def (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))) :
    realSobolevRep f = fun z ↦
      (sobolevRep (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) z).re := by
  rfl

theorem realSobolevRep_apply (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d)))
    (z : UnitAddTorus d) :
    realSobolevRep f z =
      (sobolevRep (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) z).re := by
  rfl

private theorem summable_sobolevRep_term_of_real {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f)
    (z : UnitAddTorus d) :
    Summable fun n : d → ℤ ↦ mFourierCoeff (ofRealLp f) n * mFourier n z := by
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card d : ℝ) / 2 < s := by simpa using hs
  exact (Summable.congr (summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 hf) fun n ↦ by
    simp only [norm_mul, norm_mFourier_apply, mul_one, pow_zero, one_mul]).of_norm

/-- In the supercritical regime `(Fintype.card d : ℝ) / 2 < s`, `sobolevRep` of a complexified
real function has vanishing imaginary part everywhere. -/
theorem sobolevRep_ofRealLp_im_eq_zero {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f)
    (z : UnitAddTorus d) :
    (sobolevRep (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) z).im = 0 := by
  have hconj : conj (sobolevRep (ofRealLp f) z) = sobolevRep (ofRealLp f) z := by
    rw [sobolevRep_apply]
    change Complex.conjCLE.toContinuousLinearMap
        (∑' n : d → ℤ, mFourierCoeff (ofRealLp f) n * mFourier n z) = _
    rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_sobolevRep_term_of_real hs hf z)]
    have hterm (n : d → ℤ) :
        Complex.conjCLE.toContinuousLinearMap (mFourierCoeff (ofRealLp f) n * mFourier n z) =
          mFourierCoeff (ofRealLp f) (-n) * mFourier (-n) z := by
      change conj (mFourierCoeff (ofRealLp f) n * mFourier n z) = _
      rw [map_mul, ← mFourierCoeff_ofRealLp_neg f n]
      congr 1; change star (mFourier n z) = mFourier (-n) z
      rw [← ContinuousMap.star_apply, mFourier_neg]; rfl
    simp_rw [hterm]
    exact (Equiv.neg (d → ℤ)).tsum_eq fun k ↦ mFourierCoeff (ofRealLp f) k * mFourier k z
  have him : -(sobolevRep (ofRealLp f) z).im = (sobolevRep (ofRealLp f) z).im := by
    simpa only [Complex.conj_im] using congrArg Complex.im hconj
  linarith

theorem ofReal_realSobolevRep {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f)
    (z : UnitAddTorus d) :
    ((realSobolevRep f z : ℝ) : ℂ) =
      sobolevRep (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus d)) f) z :=
  Complex.ext rfl (sobolevRep_ofRealLp_im_eq_zero hs hf z).symm

theorem realSobolevRep_add {s₁ s₂ : ℝ} (hs₁ : (Fintype.card d : ℝ) / 2 < s₁)
    (hs₂ : (Fintype.card d : ℝ) / 2 < s₂)
    {f g : Lp ℝ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemRealFracSobolev s₁ f) (hg : MemRealFracSobolev s₂ g) (z : UnitAddTorus d) :
    realSobolevRep (f + g) z = realSobolevRep f z + realSobolevRep g z := by
  simp only [realSobolevRep_apply, map_add, sobolevRep_add hs₁ hs₂ hf hg z, Complex.add_re]

theorem realSobolevRep_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure (UnitAddTorus d)))
    (z : UnitAddTorus d) : realSobolevRep (c • f) z = c * realSobolevRep f z := by
  rw [realSobolevRep_apply, realSobolevRep_apply]
  change (sobolevRep (ofRealLp (c • f)) z).re = c * (sobolevRep (ofRealLp f) z).re
  rw [ofRealLp_smul, sobolevRep_smul]; simp

theorem continuous_realSobolevRep {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f) :
    Continuous (realSobolevRep f) :=
  Complex.continuous_re.comp (continuous_sobolevRep hs hf)

theorem realSobolevRep_ae_eq {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f) :
    ∀ᵐ z, f z = realSobolevRep f z := by
  filter_upwards [ofRealLp_ae f, sobolevRep_ae_eq hs hf] with z h1 h2
  exact congrArg Complex.re (h1.symm.trans h2)

theorem norm_realSobolevRep_le {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u : RealFracSobolev d s) (z : UnitAddTorus d) :
    |realSobolevRep u.val z| ≤ Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-s)) * ‖u‖ :=
  (Complex.abs_re_le_norm _).trans (by
    simpa only [RealFracSobolev.norm_toFracSobolev, RealFracSobolev.val_toFracSobolev] using
      norm_sobolevRep_le hs u.toFracSobolev z)

/-- **$C^k$ regularity of the periodic lift** of `realSobolevRep f` when `MemRealFracSobolev s f`
holds with `(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`. -/
theorem contDiff_realSobolevRep_lift {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℝ 2 (volume : Measure (UnitAddTorus d))} (hf : MemRealFracSobolev s f) :
    ContDiff ℝ k fun x : d → ℝ ↦ realSobolevRep f fun i ↦ (x i : UnitAddCircle) :=
  (Complex.reCLM.contDiff.of_le (mod_cast le_top)).comp (contDiff_sobolevRep_lift hs hf)

/-- **Uniform $C^k$ derivative bounds** on `realSobolevRep u.val` for `j ≤ k`. -/
theorem exists_norm_iteratedFDeriv_realSobolevRep_le {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s) :
    ∀ j ≤ k, ∃ C > 0, ∀ (u : RealFracSobolev d s) (x : d → ℝ),
      ‖iteratedFDeriv ℝ j
        (fun y : d → ℝ ↦ realSobolevRep u.val fun i ↦ (y i : UnitAddCircle)) x‖ ≤ C * ‖u‖ := by
  intro j hj
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_sobolevRep_le hs j hj
  refine ⟨C, hC0, fun u x ↦ ?_⟩
  have hcd : ContDiffAt ℝ j
      (fun y : d → ℝ ↦ sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) x :=
    (contDiff_sobolevRep_lift hs u.mem).contDiffAt.of_le (mod_cast hj)
  change ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ _) x‖ ≤ _
  rw [← RealFracSobolev.val_toFracSobolev u, Complex.reCLM.iteratedFDeriv_comp_left hcd le_rfl]
  have hre : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  calc ‖Complex.reCLM.compContinuousMultilinearMap _‖
      ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j
          (fun y : d → ℝ ↦ sobolevRep u.toFracSobolev.val fun i ↦ (y i : UnitAddCircle)) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le Complex.reCLM _
    _ ≤ 1 * (C * ‖u.toFracSobolev‖) :=
        mul_le_mul hre (hC u.toFracSobolev x) (norm_nonneg _) zero_le_one
    _ = C * ‖u‖ := by rw [one_mul, RealFracSobolev.norm_toFracSobolev]

namespace RealFracSobolev

/-- Continuous injective real-linear embedding `RealFracSobolev d s →L[ℝ] C(UnitAddTorus d, ℝ)`
for supercritical Sobolev order `(Fintype.card d : ℝ) / 2 < s`. -/
def toContinuousMapCLM {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    RealFracSobolev d s →L[ℝ] C(UnitAddTorus d, ℝ) :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨realSobolevRep u.val, continuous_realSobolevRep hs u.mem⟩,
      fun u v ↦ ContinuousMap.ext fun z ↦ realSobolevRep_add hs hs u.mem v.mem z⟩,
      fun c u ↦ ContinuousMap.ext fun z ↦ realSobolevRep_smul c u.val z⟩
    (Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-s))) fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))]
      exact fun z ↦ norm_realSobolevRep_le hs u z

@[simp, grind =]
theorem toContinuousMapCLM_apply {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u : RealFracSobolev d s) (z : UnitAddTorus d) :
    toContinuousMapCLM hs u z = realSobolevRep u.val z := by rfl

theorem toContinuousMapCLM_injective {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    Function.Injective (toContinuousMapCLM (d := d) hs) := fun u v huv ↦ by
  apply RealFracSobolev.ext; apply Lp.ext
  filter_upwards [realSobolevRep_ae_eq hs u.mem, realSobolevRep_ae_eq hs v.mem] with z hu hv
  rw [hu, hv]; exact congrFun (congrArg DFunLike.coe huv) z

/-- Continuous pointwise evaluation functional `RealFracSobolev d s →L[ℝ] ℝ` at `z`
when `(Fintype.card d : ℝ) / 2 < s`. -/
def evalCLM {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) (z : UnitAddTorus d) :
    RealFracSobolev d s →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ z).comp (toContinuousMapCLM hs)

@[simp, grind =]
theorem evalCLM_apply {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) (z : UnitAddTorus d)
    (u : RealFracSobolev d s) : evalCLM hs z u = realSobolevRep u.val z := by rfl

end RealFracSobolev

end Representative

end UnitAddTorus
