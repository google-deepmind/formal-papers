module

public import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

import TauCeti.Analysis.Sobolev.BesselPotential.Algebra

/-!
# Supercritical `L^∞` Embedding and Banach Algebra Structure for Real Fractional Sobolev Spaces

For a finite-dimensional real inner product space `E` and fractional order `s : ℝ` in the
supercritical regime `dim E < 2s`, every element `u : PaperLib.RealFracSobolev E s` admits a
unique continuous representative vanishing at infinity `toZeroAtInftyCLM hs u : C₀(E, ℝ)`.

This module establishes two core supercritical structures on `PaperLib.RealFracSobolev E s`:

1. **Isometric `C₀`-to-`L^∞` Sobolev embedding** (`toLpTopCLM`):
   composing `toZeroAtInftyCLM hs` with the isometric inclusion `C₀(E, ℝ) →ₗᵢ[ℝ] (E →ᵇ ℝ)` and
   `BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ` produces a continuous real-linear
   embedding `RealFracSobolev E s →L[ℝ] Lp ℝ ∞ volume`. Because Lebesgue measure on `E` is positive
   on nonempty open sets, the `L^∞` norm of `toLpTopCLM hs u` (and the essential supremum norm of
   `u.toLp`) equals `‖toZeroAtInftyCLM hs u‖`, so `‖toLpTopCLM hs‖ = ‖toZeroAtInftyCLM hs‖ > 0`.
2. **Supercritical Banach algebra multiplication and iterated powers** (`mulCLM`, `mulPow`):
   combining the Fourier-convolution product estimate in `BesselPotentialSpace`
   (`TemperedDistribution.MemSobolev.mul`,
   `TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le`) with the two-sided norm
   equivalence between `RealFracSobolev E s` and `H^{s,2}(E, ℂ)` yields a continuous, symmetric,
   associative real-bilinear multiplication
   `mulCLM hs : RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] RealFracSobolev E s` with
   `‖mulCLM hs‖ > 0`, compatible with `toZeroAtInftyCLM hs`, `toLp`, `toLpTopCLM hs`,
   `ofCompactSupport`, and `mono`, together with the `m`-fold product `mulPow hs u m` satisfying
   `‖mulPow hs u m‖ ≤ ‖mulCLM hs‖ ^ (m - 1) * ‖u‖ ^ m` for `1 ≤ m`.

## Main declarations

* `TauCeti.RealFracSobolev.toLpTopCLM`, `TauCeti.RealFracSobolev.toLpTopCLM_def`:
  supercritical continuous linear embedding `RealFracSobolev E s →L[ℝ] Lp ℝ ∞ volume`.
* `TauCeti.RealFracSobolev.coeFn_toLpTopCLM_ae`,
  `TauCeti.RealFracSobolev.toLp_ae_eq_toLpTopCLM`,
  `TauCeti.RealFracSobolev.memLp_top_toLp`,
  `TauCeti.RealFracSobolev.toLpTopCLM_injective`,
  `TauCeti.RealFracSobolev.norm_toLpTopCLM_apply_eq`,
  `TauCeti.RealFracSobolev.eLpNorm_top_toLp_eq`,
  `TauCeti.RealFracSobolev.norm_toLpTopCLM_apply_le`,
  `TauCeti.RealFracSobolev.abs_toZeroAtInftyCLM_le_opNorm_mul`,
  `TauCeti.RealFracSobolev.ae_abs_toLp_le`,
  `TauCeti.RealFracSobolev.norm_toLpTopCLM_eq`,
  `TauCeti.RealFracSobolev.norm_toZeroAtInftyCLM_pos`,
  `TauCeti.RealFracSobolev.norm_toLpTopCLM_pos`:
  almost-everywhere compatibility, exact `L^∞` / `C₀` norm equalities, uniform and a.e. pointwise
  bounds, and strict positivity of the embedding operator norm.
* `TauCeti.RealFracSobolev.instNormedAddCommGroupCLMEnd`,
  `TauCeti.RealFracSobolev.instNormedSpaceCLMEnd`,
  `TauCeti.RealFracSobolev.memLp_mul_toLp`,
  `TauCeti.RealFracSobolev.mulCLM`,
  `TauCeti.RealFracSobolev.mulCLM_def`,
  `TauCeti.RealFracSobolev.toZeroAtInftyCLM_mulCLM`,
  `TauCeti.RealFracSobolev.toZeroAtInftyCLM_mulCLM_eq`,
  `TauCeti.RealFracSobolev.toLp_mulCLM_ae`,
  `TauCeti.RealFracSobolev.toLpTopCLM_mulCLM_ae`,
  `TauCeti.RealFracSobolev.mulCLM_comm`,
  `TauCeti.RealFracSobolev.mulCLM_assoc`,
  `TauCeti.RealFracSobolev.mulCLM_ofCompactSupport`,
  `TauCeti.RealFracSobolev.mono_mulCLM`,
  `TauCeti.RealFracSobolev.norm_mulCLM_apply_le`,
  `TauCeti.RealFracSobolev.norm_mulCLM_pos`:
  supercritical continuous bilinear multiplication on `RealFracSobolev E s` and its algebraic and
  analytic API.
* `TauCeti.RealFracSobolev.mulPow`,
  `TauCeti.RealFracSobolev.mulPow_def`,
  `TauCeti.RealFracSobolev.mulPow_zero`,
  `TauCeti.RealFracSobolev.mulPow_one`,
  `TauCeti.RealFracSobolev.mulPow_add_two`,
  `TauCeti.RealFracSobolev.mulPow_succ_of_pos`,
  `TauCeti.RealFracSobolev.mulPow_zero_left`,
  `TauCeti.RealFracSobolev.mulPow_add`,
  `TauCeti.RealFracSobolev.toZeroAtInftyCLM_mulPow`,
  `TauCeti.RealFracSobolev.toLp_mulPow_ae`,
  `TauCeti.RealFracSobolev.toLpTopCLM_mulPow_ae`,
  `TauCeti.RealFracSobolev.mono_mulPow`,
  `TauCeti.RealFracSobolev.norm_mulPow_le`:
  iterated supercritical `m`-fold product on `RealFracSobolev E s`, representative compatibility,
  and quantitative power norm bound for `1 ≤ m`.

## References

* Vitali Vougalter, *On the solvability of some systems of quadratic integral equations in
  dimensions two and three*, arXiv:2506.15069 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Real SchwartzMap
  Topology ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Supercritical `L^∞` Sobolev Embedding -/

section SupercriticalLpTop

variable {s : ℝ}

@[simp]
private theorem toZeroAtInftyCLM_ofCompactSupport_apply (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (x : E) :
    toZeroAtInftyCLM hs (ofCompactSupport (s := s) hf hc) x = f x := by
  have hae : (toZeroAtInftyCLM hs (ofCompactSupport (s := s) hf hc) : E → ℝ) =ᵐ[volume] f :=
    (toZeroAtInftyCLM_ae_eq hs _).trans (ofCompactSupport_toLp_ae hf hc)
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure E)
    (toZeroAtInftyCLM hs _).continuous hf.continuous).mp hae) x

@[simp]
private theorem toZeroAtInftyCLM_comp_mono {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r)
    (hrs : r ≤ s) (u : RealFracSobolev E s) :
    toZeroAtInftyCLM hr (mono hrs u) =
      toZeroAtInftyCLM (hr.trans_le (mul_le_mul_of_nonneg_left hrs zero_le_two)) u := by
  rw [toZeroAtInftyCLM_eq_iff, mono_toLp]
  exact toZeroAtInftyCLM_ae_eq (hr.trans_le (mul_le_mul_of_nonneg_left hrs zero_le_two)) u

/-- Continuous real-linear `L^∞` Sobolev embedding
`RealFracSobolev E s →L[ℝ] Lp ℝ ∞ (volume : Measure E)` for `dim E < 2 * s`, sending each element
`u` to the `L^∞` equivalence class of its continuous representative `toZeroAtInftyCLM hs u`. -/
def toLpTopCLM (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    RealFracSobolev E s →L[ℝ] Lp ℝ ∞ (volume : Measure E) :=
  (BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ).comp
    (({ toFun := ZeroAtInftyContinuousMap.toBCF
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun _ ↦ ZeroAtInftyContinuousMap.norm_toBCF_eq_norm } :
          C₀(E, ℝ) →ₗᵢ[ℝ] (E →ᵇ ℝ)).toContinuousLinearMap.comp
      (toZeroAtInftyCLM hs))

/-- Definitional formula for `RealFracSobolev.toLpTopCLM` applied to `u`. -/
theorem toLpTopCLM_def (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    toLpTopCLM hs u =
      BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ (toZeroAtInftyCLM hs u).toBCF := by
  rfl

/-- The `L^∞` class `toLpTopCLM hs u` agrees almost everywhere with the continuous representative
`toZeroAtInftyCLM hs u`. -/
theorem coeFn_toLpTopCLM_ae (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    (toLpTopCLM hs u : E → ℝ) =ᵐ[volume] toZeroAtInftyCLM hs u := by
  rw [toLpTopCLM_def]
  exact BoundedContinuousFunction.coeFn_toLpTop (volume : Measure E)
    (toZeroAtInftyCLM hs u).toBCF

/-- The `L²` function `u.toLp` agrees almost everywhere with `toLpTopCLM hs u`. -/
theorem toLp_ae_eq_toLpTopCLM (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    u.toLp =ᵐ[volume] toLpTopCLM hs u :=
  (toZeroAtInftyCLM_ae_eq hs u).symm.trans (coeFn_toLpTopCLM_ae hs u).symm

/-- Every `u : RealFracSobolev E s` (`dim E < 2 * s`) has an `L^∞(E)` underlying function
`MemLp u.toLp ∞ volume`. -/
theorem memLp_top_toLp (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    MemLp u.toLp ∞ (volume : Measure E) :=
  (Lp.memLp (toLpTopCLM hs u)).ae_eq (toLp_ae_eq_toLpTopCLM hs u).symm

/-- Because Lebesgue measure on `E` is positive on nonempty open sets, the `L^∞` norm of
`toLpTopCLM hs u` equals the uniform `C₀` norm of `toZeroAtInftyCLM hs u`. -/
@[simp, grind =]
theorem norm_toLpTopCLM_apply_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) :
    ‖toLpTopCLM hs u‖ = ‖toZeroAtInftyCLM hs u‖ := by
  rw [toLpTopCLM_def, BoundedContinuousFunction.norm_toLpTop,
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

/-- The supercritical `L^∞` embedding `toLpTopCLM hs` is injective. -/
theorem toLpTopCLM_injective (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    Function.Injective (toLpTopCLM (E := E) hs) := fun u v huv ↦ by
  apply toZeroAtInftyCLM_injective hs
  rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, ← norm_toLpTopCLM_apply_eq hs, map_sub, huv,
    sub_self, norm_zero]

/-- For `dim E < 2 * s`, the extended-real `L^∞` seminorm `eLpNorm u.toLp ∞ volume` equals
`ENNReal.ofReal ‖toZeroAtInftyCLM hs u‖`. -/
theorem eLpNorm_top_toLp_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    eLpNorm u.toLp ∞ (volume : Measure E) = ENNReal.ofReal ‖toZeroAtInftyCLM hs u‖ := by
  rw [eLpNorm_congr_ae (toLp_ae_eq_toLpTopCLM hs u), ← Lp.eNorm_def, ← ofReal_norm,
    norm_toLpTopCLM_apply_eq]

/-- Norm bound `‖toLpTopCLM hs u‖ ≤ ‖toZeroAtInftyCLM hs‖ * ‖u‖` for every
`u : RealFracSobolev E s`. -/
theorem norm_toLpTopCLM_apply_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) :
    ‖toLpTopCLM hs u‖ ≤ ‖toZeroAtInftyCLM (E := E) hs‖ * ‖u‖ := by
  rw [norm_toLpTopCLM_apply_eq]
  exact (toZeroAtInftyCLM hs).le_opNorm u

/-- Pointwise operator-norm bound `|toZeroAtInftyCLM hs u x| ≤ ‖toZeroAtInftyCLM hs‖ * ‖u‖` for
every `x : E`. -/
theorem abs_toZeroAtInftyCLM_le_opNorm_mul (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) (x : E) :
    |toZeroAtInftyCLM hs u x| ≤ ‖toZeroAtInftyCLM (E := E) hs‖ * ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x).trans
    ((toZeroAtInftyCLM hs).le_opNorm u)

/-- Almost-everywhere pointwise bound `|u.toLp x| ≤ ‖toZeroAtInftyCLM hs‖ * ‖u‖` on `E`. -/
theorem ae_abs_toLp_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    ∀ᵐ x ∂(volume : Measure E), |u.toLp x| ≤ ‖toZeroAtInftyCLM (E := E) hs‖ * ‖u‖ := by
  filter_upwards [(toZeroAtInftyCLM_ae_eq hs u).symm] with x hx
  rw [hx]
  exact abs_toZeroAtInftyCLM_le_opNorm_mul hs u x

/-- Exact operator-norm equality `‖toLpTopCLM hs‖ = ‖toZeroAtInftyCLM hs‖`. -/
@[simp, grind =]
theorem norm_toLpTopCLM_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    ‖toLpTopCLM (E := E) hs‖ = ‖toZeroAtInftyCLM (E := E) hs‖ := by
  refine le_antisymm
    ((toLpTopCLM hs).opNorm_le_bound (toZeroAtInftyCLM (E := E) hs).opNorm_nonneg
      (norm_toLpTopCLM_apply_le hs))
    ((toZeroAtInftyCLM hs).opNorm_le_bound (toLpTopCLM (E := E) hs).opNorm_nonneg fun u ↦ ?_)
  rw [← norm_toLpTopCLM_apply_eq hs u]
  exact (toLpTopCLM hs).le_opNorm u

/-- Strict positivity of the operator norm `‖toZeroAtInftyCLM hs‖` for `dim E < 2 * s`. -/
theorem norm_toZeroAtInftyCLM_pos (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    0 < ‖toZeroAtInftyCLM (E := E) hs‖ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hb0 : b (0 : E) = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have h1 : (1 : ℝ) ≤ ‖toZeroAtInftyCLM (E := E) hs‖ * ‖u‖ := by
    have hval := abs_toZeroAtInftyCLM_le_opNorm_mul hs u 0
    rwa [toZeroAtInftyCLM_ofCompactSupport_apply, hb0, abs_one] at hval
  by_contra hle
  have h0 : ‖toZeroAtInftyCLM (E := E) hs‖ = 0 :=
    le_antisymm (not_lt.mp hle) (toZeroAtInftyCLM (E := E) hs).opNorm_nonneg
  rw [h0, zero_mul] at h1
  linarith

/-- Strict positivity of the operator norm `‖toLpTopCLM hs‖` for `dim E < 2 * s`. -/
theorem norm_toLpTopCLM_pos (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    0 < ‖toLpTopCLM (E := E) hs‖ := by
  rw [norm_toLpTopCLM_eq]
  exact norm_toZeroAtInftyCLM_pos hs

end SupercriticalLpTop

/-! ### 2. Supercritical Banach Algebra Multiplication -/

section SupercriticalAlgebra

/-- Normed additive commutative group shortcut instance on continuous linear endomorphisms of
`RealFracSobolev E s`, keeping nested bilinear operator-norm synthesis within Lean's default
typeclass term-size budget. -/
instance instNormedAddCommGroupCLMEnd (s : ℝ) :
    NormedAddCommGroup (RealFracSobolev E s →L[ℝ] RealFracSobolev E s) :=
  inferInstance

/-- Real normed space shortcut instance on continuous linear endomorphisms of
`RealFracSobolev E s`. -/
instance instNormedSpaceCLMEnd (s : ℝ) :
    NormedSpace ℝ (RealFracSobolev E s →L[ℝ] RealFracSobolev E s) :=
  inferInstance

variable {s : ℝ}

/-- For `dim E < 2 * s` and `u, v : RealFracSobolev E s`, the pointwise product
`x ↦ u.toLp x * v.toLp x` belongs to `L²(E)`. -/
theorem memLp_mul_toLp (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : RealFracSobolev E s) :
    MemLp (fun x ↦ u.toLp x * v.toLp x) 2 (volume : Measure E) :=
  (memLp_top_toLp hs u).fun_mul (Lp.memLp v.toLp)

private theorem ofReal_compLp_mul_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    Complex.ofRealCLM.compLp ((memLp_mul_toLp hs u v).toLp (fun x ↦ u.toLp x * v.toLp x)) =
      (u.mem_sobolev.memLp_mul hs (Complex.ofRealCLM.compLp v.toLp)).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      ((memLp_mul_toLp hs u v).toLp (fun x ↦ u.toLp x * v.toLp x)),
    (memLp_mul_toLp hs u v).coeFn_toLp,
    (u.mem_sobolev.memLp_mul hs (Complex.ofRealCLM.compLp v.toLp)).coeFn_toLp,
    Complex.ofRealCLM.coeFn_compLp u.toLp,
    Complex.ofRealCLM.coeFn_compLp v.toLp] with x h1 h2 h3 hu hv
  rw [h1, Complex.ofRealCLM_apply, h2, h3, hu, hv, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, Complex.ofReal_mul]

private def mulRaw (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) : RealFracSobolev E s where
  toLp := (memLp_mul_toLp hs u v).toLp (fun x ↦ u.toLp x * v.toLp x)
  mem_sobolev := by
    rw [ofReal_compLp_mul_eq hs u v]
    exact u.mem_sobolev.mul hs v.mem_sobolev

private theorem toZeroAtInftyCLM_mulRaw_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    toZeroAtInftyCLM hs (mulRaw hs u v) = toZeroAtInftyCLM hs u * toZeroAtInftyCLM hs v := by
  rw [toZeroAtInftyCLM_eq_iff]
  filter_upwards [(memLp_mul_toLp hs u v).coeFn_toLp,
    (toZeroAtInftyCLM_ae_eq hs u).symm, (toZeroAtInftyCLM_ae_eq hs v).symm] with x hmul hu hv
  rw [show (mulRaw hs u v).toLp = (memLp_mul_toLp hs u v).toLp (fun x ↦ u.toLp x * v.toLp x)
    from rfl, hmul, hu, hv, _root_.mul_apply]

private theorem toBessel_mulRaw_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    (mulRaw hs u v).toBessel =
      (u.mem_sobolev.mul hs v.mem_sobolev).toBesselPotentialSpace := by
  apply BesselPotentialSpace.ext
  rw [toDistr_toBessel, TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
  exact congrArg Lp.toTemperedDistribution (ofReal_compLp_mul_eq hs u v)

private def mulBilinear (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    RealFracSobolev E s →ₗ[ℝ] RealFracSobolev E s →ₗ[ℝ] RealFracSobolev E s :=
  LinearMap.mk₂ ℝ (mulRaw hs)
    (fun u₁ u₂ v ↦ toZeroAtInftyCLM_injective hs <| by
      simp only [map_add, toZeroAtInftyCLM_mulRaw_eq, add_mul])
    (fun c u v ↦ toZeroAtInftyCLM_injective hs <| by
      simp only [map_smul, toZeroAtInftyCLM_mulRaw_eq, smul_mul_assoc])
    (fun u v₁ v₂ ↦ toZeroAtInftyCLM_injective hs <| by
      simp only [map_add, toZeroAtInftyCLM_mulRaw_eq, mul_add])
    (fun c u v ↦ toZeroAtInftyCLM_injective hs <| by
      simp only [map_smul, toZeroAtInftyCLM_mulRaw_eq, mul_smul_comm])

private theorem exists_norm_mulRaw_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    ∃ K : ℝ, ∀ u v : RealFracSobolev E s, ‖mulRaw hs u v‖ ≤ K * ‖u‖ * ‖v‖ := by
  have hs0 : 0 ≤ s := by
    have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  obtain ⟨C₀, _, hC₀⟩ :=
    TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le (E := E) hs
  refine ⟨Real.sqrt (1 + (2 * π) ^ (2 * s)) * C₀ * 2 ^ s, fun u v ↦ ?_⟩
  have hb_le : ∀ w : RealFracSobolev E s, ‖w.toBessel‖ ≤ 2 ^ (s / 2) * ‖w‖ := fun w ↦ by
    have hmul : (2 ^ (s / 2) : ℝ) * 2 ^ (-s / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
    calc ‖w.toBessel‖ = 2 ^ (s / 2) * (2 ^ (-s / 2) * ‖w.toBessel‖) := by
          rw [← mul_assoc, hmul, one_mul]
      _ ≤ 2 ^ (s / 2) * ‖w‖ :=
          mul_le_mul_of_nonneg_left (norm_toBessel_le hs0 w) (by positivity)
  have hprod_bessel : ‖(mulRaw hs u v).toBessel‖ ≤ C₀ * ‖u.toBessel‖ * ‖v.toBessel‖ := by
    rw [toBessel_mulRaw_eq hs u v, toBessel_def u, toBessel_def v]
    exact hC₀ u.mem_sobolev v.mem_sobolev
  have h2pow : (2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2) = (2 : ℝ) ^ s := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc ‖mulRaw hs u v‖
      ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖(mulRaw hs u v).toBessel‖ :=
        norm_le_norm_toBessel hs0 (mulRaw hs u v)
    _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * (C₀ * ‖u.toBessel‖ * ‖v.toBessel‖) :=
        mul_le_mul_of_nonneg_left hprod_bessel (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) *
          (C₀ * (2 ^ (s / 2) * ‖u‖) * (2 ^ (s / 2) * ‖v‖)) := by
        gcongr
        · exact hb_le u
        · exact hb_le v
    _ = (Real.sqrt (1 + (2 * π) ^ (2 * s)) * C₀ * ((2 : ℝ) ^ (s / 2) * (2 : ℝ) ^ (s / 2))) *
          ‖u‖ * ‖v‖ := by ring
    _ = (Real.sqrt (1 + (2 * π) ^ (2 * s)) * C₀ * 2 ^ s) * ‖u‖ * ‖v‖ := by rw [h2pow]

/-- Supercritical continuous real-bilinear multiplication
`RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] RealFracSobolev E s` for `dim E < 2 * s`,
realizing pointwise multiplication on `RealFracSobolev E s`. -/
def mulCLM (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous₂ (mulBilinear hs)
    (exists_norm_mulRaw_le (E := E) hs).choose
    (fun u v ↦ (exists_norm_mulRaw_le (E := E) hs).choose_spec u v)

/-- Definitional formula for the underlying `L²` function of `mulCLM hs u v`. -/
theorem mulCLM_def (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : RealFracSobolev E s) :
    (mulCLM hs u v).toLp =
      (memLp_mul_toLp hs u v).toLp (fun x ↦ u.toLp x * v.toLp x) := by
  rfl

/-- Compatibility of `mulCLM hs` with `toZeroAtInftyCLM hs` as an identity in `C₀(E, ℝ)`. -/
theorem toZeroAtInftyCLM_mulCLM_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    toZeroAtInftyCLM hs (mulCLM hs u v) = toZeroAtInftyCLM hs u * toZeroAtInftyCLM hs v :=
  toZeroAtInftyCLM_mulRaw_eq hs u v

/-- Pointwise evaluation of the continuous representative of `mulCLM hs u v`. -/
@[simp, grind =]
theorem toZeroAtInftyCLM_mulCLM (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) (x : E) :
    toZeroAtInftyCLM hs (mulCLM hs u v) x =
      toZeroAtInftyCLM hs u x * toZeroAtInftyCLM hs v x := by
  rw [toZeroAtInftyCLM_mulCLM_eq, _root_.mul_apply]

/-- Almost-everywhere pointwise multiplication formula for `(mulCLM hs u v).toLp`. -/
theorem toLp_mulCLM_ae (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : RealFracSobolev E s) :
    (mulCLM hs u v).toLp =ᵐ[volume] fun x ↦ u.toLp x * v.toLp x := by
  rw [mulCLM_def]
  exact (memLp_mul_toLp hs u v).coeFn_toLp

/-- Almost-everywhere pointwise multiplication formula for `toLpTopCLM hs (mulCLM hs u v)`. -/
theorem toLpTopCLM_mulCLM_ae (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    (toLpTopCLM hs (mulCLM hs u v) : E → ℝ) =ᵐ[volume]
      fun x ↦ toLpTopCLM hs u x * toLpTopCLM hs v x := by
  filter_upwards [coeFn_toLpTopCLM_ae hs (mulCLM hs u v), coeFn_toLpTopCLM_ae hs u,
    coeFn_toLpTopCLM_ae hs v] with x hmul hu hv
  rw [hmul, toZeroAtInftyCLM_mulCLM, hu, hv]

/-- Commutativity of supercritical multiplication `mulCLM hs`. -/
theorem mulCLM_comm (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : RealFracSobolev E s) :
    mulCLM hs u v = mulCLM hs v u := by
  apply toZeroAtInftyCLM_injective hs
  rw [toZeroAtInftyCLM_mulCLM_eq, toZeroAtInftyCLM_mulCLM_eq, mul_comm]

/-- Associativity of supercritical multiplication `mulCLM hs`. -/
theorem mulCLM_assoc (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v w : RealFracSobolev E s) :
    mulCLM hs (mulCLM hs u v) w = mulCLM hs u (mulCLM hs v w) := by
  apply toZeroAtInftyCLM_injective hs
  simp only [toZeroAtInftyCLM_mulCLM_eq, mul_assoc]

/-- Supercritical multiplication commutes with `ofCompactSupport` on smooth compactly supported
real functions. -/
@[simp]
theorem mulCLM_ofCompactSupport (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {f₁ f₂ : E → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hc₁ : HasCompactSupport f₁)
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (hc₂ : HasCompactSupport f₂) :
    mulCLM hs (ofCompactSupport hf₁ hc₁) (ofCompactSupport hf₂ hc₂) =
      ofCompactSupport (hf₁.mul hf₂) (hc₁.mul_right (f' := f₂)) := by
  apply toZeroAtInftyCLM_injective hs
  ext x
  simp

/-- Submultiplicative bilinear norm bound `‖mulCLM hs u v‖ ≤ ‖mulCLM hs‖ * ‖u‖ * ‖v‖`. -/
theorem norm_mulCLM_apply_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : RealFracSobolev E s) :
    ‖mulCLM hs u v‖ ≤ ‖mulCLM (E := E) hs‖ * ‖u‖ * ‖v‖ :=
  (mulCLM hs).le_opNorm₂ u v

/-- Strict positivity of the bilinear operator norm `‖mulCLM hs‖` for `dim E < 2 * s`. -/
theorem norm_mulCLM_pos (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    0 < ‖mulCLM (E := E) hs‖ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hb0 : b (0 : E) = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hne : mulCLM hs u u ≠ 0 := by
    intro h0
    have hval : toZeroAtInftyCLM hs (mulCLM hs u u) 0 = 0 := by simp [h0]
    rw [toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_ofCompactSupport_apply, hb0, mul_one] at hval
    exact one_ne_zero hval
  have hpos : 0 < ‖mulCLM hs u u‖ := norm_pos_iff.mpr hne
  have hle : ‖mulCLM hs u u‖ ≤ ‖mulCLM (E := E) hs‖ * ‖u‖ * ‖u‖ :=
    norm_mulCLM_apply_le hs u u
  by_contra hnp
  have hz : ‖mulCLM (E := E) hs‖ = 0 :=
    le_antisymm (not_lt.mp hnp) (mulCLM (E := E) hs).opNorm_nonneg
  rw [hz, zero_mul, zero_mul] at hle
  linarith

end SupercriticalAlgebra

/-- Supercritical multiplication commutes with order monotonicity `RealFracSobolev.mono` for
`dim E < 2 * r` and `r ≤ s`. -/
@[simp]
theorem mono_mulCLM {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u v : RealFracSobolev E s) :
    mono hrs (mulCLM (hr.trans_le (mul_le_mul_of_nonneg_left hrs zero_le_two)) u v) =
      mulCLM hr (mono hrs u) (mono hrs v) := by
  apply toZeroAtInftyCLM_injective hr
  ext x
  simp

/-! ### 3. Iterated Supercritical Product and Power Norm Bound -/

section SupercriticalPower

variable {s : ℝ}

/-- Iterated supercritical product on `RealFracSobolev E s` (`dim E < 2 * s`), sending `0 ↦ 0`,
`1 ↦ u`, and `m + 2 ↦ mulCLM hs u (mulPow hs u (m + 1))`, realizing the `m`-fold pointwise
product `u ^ m` in `RealFracSobolev E s` for every integer `1 ≤ m`. -/
def mulPow (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    ℕ → RealFracSobolev E s
  | 0 => 0
  | 1 => u
  | m + 2 => mulCLM hs u (mulPow hs u (m + 1))

/-- Explicit case-split formula for `RealFracSobolev.mulPow`. -/
theorem mulPow_def (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) (m : ℕ) :
    mulPow hs u m =
      match m with
      | 0 => 0
      | 1 => u
      | k + 2 => mulCLM hs u (mulPow hs u (k + 1)) := by
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ _ => rfl

/-- At exponent `0`, `mulPow hs u 0` is `0`. -/
@[simp, grind =]
theorem mulPow_zero (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    mulPow hs u 0 = 0 := by
  rfl

/-- At exponent `1`, `mulPow hs u 1` is `u`. -/
@[simp, grind =]
theorem mulPow_one (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s) :
    mulPow hs u 1 = u := by
  rfl

/-- Recurrence `mulPow hs u (m + 2) = mulCLM hs u (mulPow hs u (m + 1))`. -/
@[simp, grind =]
theorem mulPow_add_two (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    (m : ℕ) :
    mulPow hs u (m + 2) = mulCLM hs u (mulPow hs u (m + 1)) := by
  rfl

/-- Step recurrence `mulPow hs u (m + 1) = mulCLM hs u (mulPow hs u m)` for `1 ≤ m`. -/
theorem mulPow_succ_of_pos (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m : ℕ} (hm : 1 ≤ m) :
    mulPow hs u (m + 1) = mulCLM hs u (mulPow hs u m) := by
  cases m with
  | zero => omega
  | succ _ => rfl

/-- Every iterated supercritical power of `0` is `0`. -/
@[simp, grind =]
theorem mulPow_zero_left (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (m : ℕ) :
    mulPow hs (0 : RealFracSobolev E s) m = 0 := by
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ _ => rw [mulPow_add_two, map_zero, zero_apply]

/-- Pointwise evaluation of the continuous representative of `mulPow hs u m` for `1 ≤ m`. -/
theorem toZeroAtInftyCLM_mulPow (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m : ℕ} (hm : 1 ≤ m) (x : E) :
    toZeroAtInftyCLM hs (mulPow hs u m) x = (toZeroAtInftyCLM hs u x) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => rw [mulPow_one, pow_one]
  | succ n hn ih => rw [mulPow_succ_of_pos hs u hn, toZeroAtInftyCLM_mulCLM, ih, pow_succ']

/-- Almost-everywhere pointwise power formula for `(mulPow hs u m).toLp` when `1 ≤ m`. -/
theorem toLp_mulPow_ae (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m : ℕ} (hm : 1 ≤ m) :
    (mulPow hs u m).toLp =ᵐ[volume] fun x ↦ (u.toLp x) ^ m := by
  filter_upwards [(toZeroAtInftyCLM_ae_eq hs (mulPow hs u m)).symm,
    (toZeroAtInftyCLM_ae_eq hs u).symm] with x hpow hu
  rw [hpow, toZeroAtInftyCLM_mulPow hs u hm x, hu]

/-- Almost-everywhere pointwise power formula for `toLpTopCLM hs (mulPow hs u m)` when `1 ≤ m`. -/
theorem toLpTopCLM_mulPow_ae (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m : ℕ} (hm : 1 ≤ m) :
    (toLpTopCLM hs (mulPow hs u m) : E → ℝ) =ᵐ[volume] fun x ↦ (toLpTopCLM hs u x) ^ m := by
  filter_upwards [coeFn_toLpTopCLM_ae hs (mulPow hs u m),
    coeFn_toLpTopCLM_ae hs u] with x hpow hu
  rw [hpow, toZeroAtInftyCLM_mulPow hs u hm x, hu]

/-- Addition law `mulPow hs u (m + n) = mulCLM hs (mulPow hs u m) (mulPow hs u n)` for positive
exponents `1 ≤ m` and `1 ≤ n`. -/
theorem mulPow_add (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mulPow hs u (m + n) = mulCLM hs (mulPow hs u m) (mulPow hs u n) := by
  apply toZeroAtInftyCLM_injective hs
  ext x
  rw [toZeroAtInftyCLM_mulPow hs u (by omega) x, toZeroAtInftyCLM_mulCLM,
    toZeroAtInftyCLM_mulPow hs u hm x, toZeroAtInftyCLM_mulPow hs u hn x, pow_add]

/-- Quantitative supercritical power norm bound
`‖mulPow hs u m‖ ≤ ‖mulCLM hs‖ ^ (m - 1) * ‖u‖ ^ m` for every integer `1 ≤ m` and
`u : RealFracSobolev E s`. -/
theorem norm_mulPow_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : RealFracSobolev E s)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖mulPow hs u m‖ ≤ ‖mulCLM (E := E) hs‖ ^ (m - 1) * ‖u‖ ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hpow : ‖mulCLM (E := E) hs‖ ^ n =
        ‖mulCLM (E := E) hs‖ * ‖mulCLM (E := E) hs‖ ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [Nat.add_sub_cancel, mulPow_succ_of_pos hs u hn]
    calc ‖mulCLM hs u (mulPow hs u n)‖
        ≤ ‖mulCLM (E := E) hs‖ * ‖u‖ * ‖mulPow hs u n‖ :=
          norm_mulCLM_apply_le hs u (mulPow hs u n)
      _ ≤ ‖mulCLM (E := E) hs‖ * ‖u‖ * (‖mulCLM (E := E) hs‖ ^ (n - 1) * ‖u‖ ^ n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (‖mulCLM (E := E) hs‖ * ‖mulCLM (E := E) hs‖ ^ (n - 1)) * (‖u‖ * ‖u‖ ^ n) := by ring
      _ = ‖mulCLM (E := E) hs‖ ^ n * ‖u‖ ^ (n + 1) := by rw [← hpow, ← pow_succ']

end SupercriticalPower

/-- Iterated supercritical multiplication commutes with order monotonicity `RealFracSobolev.mono`
for `dim E < 2 * r` and `r ≤ s`. -/
@[simp]
theorem mono_mulPow {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u : RealFracSobolev E s) (m : ℕ) :
    mono hrs (mulPow (hr.trans_le (mul_le_mul_of_nonneg_left hrs zero_le_two)) u m) =
      mulPow hr (mono hrs u) m := by
  cases m with
  | zero => simp
  | succ _ =>
    apply toZeroAtInftyCLM_injective hr
    ext x
    rw [toZeroAtInftyCLM_comp_mono,
      toZeroAtInftyCLM_mulPow (hr.trans_le (mul_le_mul_of_nonneg_left hrs zero_le_two)) u
        (by omega) x,
      toZeroAtInftyCLM_mulPow hr (mono hrs u) (by omega) x, toZeroAtInftyCLM_comp_mono]

end TauCeti.RealFracSobolev
