module

public import PaperLib.Analysis.NormedSpace.FrechetSmoothness
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Šmulian's Criterion and Dual Sequential Characterization

This module develops Šmulian's pointwise strong-exposure characterization of Fréchet smoothness
for norms on real and `RCLike` normed spaces, the dual sequential characterization of Fréchet
smoothness, Goldstine's bidual sequential characterization of Fréchet smoothness of strong duals,
and the Fréchet smoothness instance for uniformly smooth normed spaces.

## Main declarations

* `NormedSpace.IsSmulyanSmooth`, `NormedSpace.isSmulyanSmooth_def`: Šmulian's pointwise
  strong-exposure smoothness predicate on unit vectors and its defining characterization.
* `NormedSpace.isSmulyanSmooth_iff_rclike`,
  `NormedSpace.isSmulyanSmooth_iff_rclike_realPairing`: `RCLike` real-part and real-pairing
  characterizations of `NormedSpace.IsSmulyanSmooth`.
* `NormedSpace.isFrechetSmoothNorm_iff_isSmulyanSmooth`: Šmulian's equivalence between Fréchet
  smoothness of the norm and `NormedSpace.IsSmulyanSmooth`.
* `NormedSpace.isSmulyanSmooth_iff_seq_dual`: sequential dual characterization of
  `NormedSpace.IsSmulyanSmooth` over `RCLike` scalars.
* `NormedSpace.isSmulyanSmooth_strongDual_iff_seq`: sequential primal characterization of
  `NormedSpace.IsSmulyanSmooth (StrongDual 𝕜 E)` via Goldstine's theorem.
* `NormedSpace.isFrechetSmoothNorm_strongDual_tfae`: three-way equivalence between Fréchet
  smoothness of `StrongDual 𝕜 E`, sequential norm convergence of almost-norming sequences in `S_E`,
  and `NormedSpace.IsSmulyanSmooth (StrongDual 𝕜 E)`.
* `NormedSpace.IsUniformlySmooth.toIsFrechetSmoothNorm`: every uniformly smooth real normed space
  has a Fréchet smooth norm.

## References

* Mohammad Daher, *Caracterisation of Frechet differentiability norm for dual complex Banach
  spaces*, arXiv:2403.16213 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric RCLike Set
open scoped Topology

namespace NormedSpace

section SmulyanDef

/-- A real normed space `E` satisfies **Šmulian's pointwise smoothness condition** if every unit
vector `x : E` (`‖x‖ = 1`) admits a unique norm-one continuous real-linear functional
`f : StrongDual ℝ E` with `f x = 1` that is strongly exposed by `x` in the dual closed unit ball:
for every `ε > 0` there exists `δ > 0` such that `‖f - g‖ < ε` whenever `‖g‖ ≤ 1` and
`1 - δ < g x`. -/
def IsSmulyanSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    ∃! f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = 1 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → 1 - δ < g x → ‖f - g‖ < ε

/-- Defining characterization of `NormedSpace.IsSmulyanSmooth`. -/
theorem isSmulyanSmooth_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSmulyanSmooth E ↔
      ∀ x : E, ‖x‖ = 1 →
        ∃! f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = 1 ∧
          ∀ ε > 0, ∃ δ > 0, ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → 1 - δ < g x → ‖f - g‖ < ε :=
  Iff.rfl

end SmulyanDef

section Helpers

private lemma existsUnique_of_exists_stronglyExposed {F : Type*} [NormedAddCommGroup F]
    (P Q : F → Prop) (val : F → ℝ)
    (hPQ : ∀ f, P f → Q f → ‖f‖ ≤ 1 ∧ val f = 1)
    (hex : ∃ f : F, P f ∧ Q f ∧
      ∀ ε > 0, ∃ δ > 0, ∀ g : F, ‖g‖ ≤ 1 → 1 - δ < val g → ‖f - g‖ < ε) :
    ∃! f : F, P f ∧ Q f ∧
      ∀ ε > 0, ∃ δ > 0, ∀ g : F, ‖g‖ ≤ 1 → 1 - δ < val g → ‖f - g‖ < ε := by
  obtain ⟨f, hfP, hfQ, hf_exp⟩ := hex
  refine ⟨f, ⟨hfP, hfQ, hf_exp⟩, fun g ⟨hgP, hgQ, _⟩ ↦ ?_⟩
  obtain ⟨hg_norm, hg_val⟩ := hPQ g hgP hgQ
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hfg⟩ := hf_exp ε hε
  rw [zero_add, norm_sub_rev]
  exact (hfg g hg_norm (by linarith)).le

private lemma rclike_eq_one_of_norm_le_one_of_re_eq_one {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : ‖z‖ ≤ 1) (hre : RCLike.re z = 1) : z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [RCLike.norm_sq_eq_def, hre] at hsq
  have him_sq : RCLike.im z ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have him : RCLike.im z = 0 := sq_eq_zero_iff.mp him_sq
  apply RCLike.ext <;> simp [hre, him]

private lemma tendsto_one_of_norm_le_one_of_re_tendsto_one {𝕜 : Type*} [RCLike 𝕜]
    {z : ℕ → 𝕜} (hz : ∀ n, ‖z n‖ ≤ 1)
    (hre : Tendsto (fun n ↦ RCLike.re (z n)) atTop (𝓝 1)) :
    Tendsto z atTop (𝓝 1) := by
  have him_sq_le : ∀ n, RCLike.im (z n) ^ 2 ≤ 1 - RCLike.re (z n) ^ 2 := by
    intro n
    have hsq : ‖z n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z n), hz n]
    rw [RCLike.norm_sq_eq_def] at hsq
    linarith
  have him_sq_tendsto : Tendsto (fun n ↦ RCLike.im (z n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hre.pow 2))
      (fun n ↦ sq_nonneg _) him_sq_le
  have him_norm : Tendsto (fun n ↦ ‖RCLike.im (z n)‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp him_sq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  have him : Tendsto (fun n ↦ RCLike.im (z n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr him_norm
  have hdecomp : z = fun n ↦ (RCLike.re (z n) : 𝕜) + (RCLike.im (z n) : 𝕜) * RCLike.I := by
    ext n
    exact (RCLike.re_add_im (z n)).symm
  rw [hdecomp]
  have hre_k : Tendsto (fun n ↦ (RCLike.re (z n) : 𝕜)) atTop (𝓝 (1 : 𝕜)) := by
    simpa [Function.comp_def, RCLike.ofReal_one] using
      (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hre
  have him_k : Tendsto (fun n ↦ (RCLike.im (z n) : 𝕜) * RCLike.I) atTop (𝓝 (0 : 𝕜)) := by
    simpa [Function.comp_def, RCLike.ofReal_zero] using
      ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp him).mul_const RCLike.I
  simpa using hre_k.add him_k

private lemma norm_sub_le_of_symmDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) (hg : ‖g‖ ≤ 1)
    {τ η δ : ℝ} (hτ : 0 < τ) (hgx : 1 - δ < g x)
    (hsymm : ∀ y : E, ‖y‖ ≤ 1 → ‖x + τ • y‖ + ‖x - τ • y‖ - 2 ≤ η) :
    ‖f - g‖ ≤ (η + δ) / τ := by
  have hpoint : ∀ u : E, ‖u‖ ≤ 1 → τ * (f u - g u) ≤ η + δ := by
    intro u hu
    have h1 : f (x + τ • u) ≤ ‖x + τ • u‖ :=
      (le_abs_self _).trans ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf))
    have h2 : g (x - τ • u) ≤ ‖x - τ • u‖ :=
      (le_abs_self _).trans ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg))
    rw [map_add, map_smul, smul_eq_mul, hfx] at h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    have h3 := hsymm u hu
    linarith
  have h0 : 0 ≤ η + δ := by simpa using hpoint 0 (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg h0 hτ.le) fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set y : E := ‖z‖⁻¹ • z
    have hy : ‖y‖ ≤ 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ hzn.ne']
    have hy_neg : ‖-y‖ ≤ 1 := by simpa using hy
    have hpos := hpoint y hy
    have hneg : -(τ * (f y - g y)) ≤ η + δ := by
      have h := hpoint (-y) hy_neg
      simp only [map_neg] at h
      linarith
    have habs : |(f - g) y| ≤ (η + δ) / τ := by
      rw [sub_apply, le_div_iff₀ hτ, mul_comm, ← abs_of_pos hτ, ← abs_mul, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hzy : z = ‖z‖ • y := by
      simp [y, smul_smul, mul_inv_cancel₀ hzn.ne']
    nth_rw 1 [hzy]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hzn.le, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right habs hzn.le

private lemma norm_eq_one_and_apply_eq_one_of_hasFDerivAt_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : HasFDerivAt (norm : E → ℝ) f x) :
    ‖f‖ = 1 ∧ f x = 1 := by
  have hray : HasDerivAt (fun t : ℝ ↦ ‖x + t • x‖) (f x) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • x) x 0 := by
      simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x)
    exact (by simpa using hf : HasFDerivAt (norm : E → ℝ) f (x + (0 : ℝ) • x)).comp_hasDerivAt
      0 hline
  have hray_id : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using HasDerivAt.const_add (1 : ℝ) (hasDerivAt_id (0 : ℝ))
  have hev : (fun t : ℝ ↦ ‖x + t • x‖) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ 1 + t := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : -1 < t)
    have hcomb : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    rw [hcomb, norm_smul, Real.norm_of_nonneg (by linarith), hx, mul_one]
  have hfx : f x = 1 := (hray.congr_of_eventuallyEq hev.symm).unique hray_id
  have hnorm_le : ‖f‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    have hdir : ∀ u : E, f u ≤ ‖u‖ := by
      intro u
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
        simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
      have hd : HasDerivAt (fun t : ℝ ↦ ‖x + t • u‖) (f u) 0 :=
        (by simpa using hf : HasFDerivAt (norm : E → ℝ) f (x + (0 : ℝ) • u)).comp_hasDerivAt
          0 hline
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ht.ne')
      refine le_of_tendsto hsl ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [slope_def_field, zero_smul, add_zero, sub_zero, hx]
      rw [div_le_iff₀ ht]
      have htri : ‖x + t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_add_le x (t • u)
      rw [hx, norm_smul, Real.norm_of_nonneg ht.le] at htri
      linarith
    rw [Real.norm_eq_abs, abs_le, one_mul]
    exact ⟨by simpa using neg_le_neg (hdir (-y)), hdir y⟩
  have hnorm_ge : 1 ≤ ‖f‖ := by
    calc (1 : ℝ) = f x := hfx.symm
      _ ≤ ‖f x‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ = ‖f‖ := by rw [hx, mul_one]
  exact ⟨le_antisymm hnorm_le hnorm_ge, hfx⟩

private lemma tendsto_div_natCast_add_atTop (c k : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + k)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop)

end Helpers

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Over `RCLike 𝕜`, a normed space is Šmulian smooth if and only if every unit vector `x` admits
a unique norm-one continuous `𝕜`-linear functional `f` with `f x = 1` that is strongly exposed by
`x` with respect to `RCLike.re (g x)` in the dual closed unit ball. -/
theorem isSmulyanSmooth_iff_rclike :
    IsSmulyanSmooth E ↔
      ∀ x : E, ‖x‖ = 1 →
        ∃! f : StrongDual 𝕜 E, ‖f‖ = 1 ∧ f x = 1 ∧
          ∀ ε > 0, ∃ δ > 0,
            ∀ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 → 1 - δ < RCLike.re (g x) → ‖f - g‖ < ε := by
  let Φ := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  have hΦ_re : ∀ (u : StrongDual ℝ E) (x : E), RCLike.re ((Φ u) x) = u x := by
    intro u x
    simp [Φ, StrongDual.extendRCLikeₗᵢ_apply]
  have hΦ_symm : ∀ (f : StrongDual 𝕜 E) (x : E), (Φ.symm f) x = RCLike.re (f x) := by
    intro f x
    simp [Φ, StrongDual.extendRCLikeₗᵢ_symm_apply]
  rw [isSmulyanSmooth_def]
  refine forall₂_congr fun x hx ↦ ⟨fun hex ↦ ?_, fun hex ↦ ?_⟩
  · obtain ⟨u, ⟨hun, hux, hu_exp⟩, _⟩ := hex
    refine existsUnique_of_exists_stronglyExposed (fun f : StrongDual 𝕜 E ↦ ‖f‖ = 1)
      (fun f : StrongDual 𝕜 E ↦ f x = 1) (fun g ↦ RCLike.re (g x))
      (fun f hfn hfx ↦ ⟨hfn.le, by simp [hfx]⟩) ⟨Φ u, ?_, ?_, ?_⟩
    · rw [Φ.norm_map, hun]
    · refine rclike_eq_one_of_norm_le_one_of_re_eq_one ?_ (by rw [hΦ_re, hux])
      calc ‖(Φ u) x‖ ≤ ‖Φ u‖ * ‖x‖ := (Φ u).le_opNorm x
        _ = 1 := by rw [Φ.norm_map, hun, hx, mul_one]
    · intro ε hε
      obtain ⟨δ, hδ, huv⟩ := hu_exp ε hε
      refine ⟨δ, hδ, fun g hg hgx ↦ ?_⟩
      have hvg : ‖Φ.symm g‖ ≤ 1 := by simpa [Φ.symm.norm_map] using hg
      have hvgx : 1 - δ < (Φ.symm g) x := by simpa [hΦ_symm] using hgx
      have hdist := huv (Φ.symm g) hvg hvgx
      have heq : Φ u - g = Φ (u - Φ.symm g) := by simp
      rwa [heq, Φ.norm_map]
  · obtain ⟨f, ⟨hfn, hfx, hf_exp⟩, _⟩ := hex
    refine existsUnique_of_exists_stronglyExposed (fun u : StrongDual ℝ E ↦ ‖u‖ = 1)
      (fun u : StrongDual ℝ E ↦ u x = 1) (fun v ↦ v x)
      (fun u hun hux ↦ ⟨hun.le, hux⟩) ⟨Φ.symm f, ?_, ?_, ?_⟩
    · rw [Φ.symm.norm_map, hfn]
    · rw [hΦ_symm, hfx, one_re]
    · intro ε hε
      obtain ⟨δ, hδ, hfg⟩ := hf_exp ε hε
      refine ⟨δ, hδ, fun v hv hvx ↦ ?_⟩
      have hfv : ‖Φ v‖ ≤ 1 := by simpa [Φ.norm_map] using hv
      have hfvx : 1 - δ < RCLike.re ((Φ v) x) := by simpa [hΦ_re] using hvx
      have hdist := hfg (Φ v) hfv hfvx
      have heq : Φ.symm f - v = Φ.symm (f - Φ v) := by simp
      rwa [heq, Φ.symm.norm_map]

/-- Over `RCLike 𝕜`, a normed space is Šmulian smooth if and only if the strong-exposure condition
holds for continuous `𝕜`-linear functionals `g` in the closed unit ball whose pairing `g x` is
real (`g x = (r : 𝕜)`) with `1 - δ < r`. -/
theorem isSmulyanSmooth_iff_rclike_realPairing :
    IsSmulyanSmooth E ↔
      ∀ x : E, ‖x‖ = 1 →
        ∃! f : StrongDual 𝕜 E, ‖f‖ = 1 ∧ f x = 1 ∧
          ∀ ε > 0, ∃ δ > 0,
            ∀ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 → ∀ r : ℝ, g x = (r : 𝕜) → 1 - δ < r →
              ‖f - g‖ < ε := by
  rw [isSmulyanSmooth_iff_rclike (𝕜 := 𝕜)]
  refine forall₂_congr fun x hx ↦ ?_
  have hiff (f : StrongDual 𝕜 E) :
      (∀ ε > 0, ∃ δ > 0, ∀ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 → 1 - δ < RCLike.re (g x) → ‖f - g‖ < ε) ↔
        (∀ ε > 0, ∃ δ > 0, ∀ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 → ∀ r : ℝ, g x = (r : 𝕜) →
          1 - δ < r → ‖f - g‖ < ε) := by
    refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hfg⟩ := h ε hε
      exact ⟨δ, hδ, fun g hg r hgx hr ↦ hfg g hg (by simpa [hgx] using hr)⟩
    · obtain ⟨δ₁, hδ₁, hfh⟩ := h (ε / 2) (half_pos hε)
      refine ⟨min δ₁ (min (1 / 2) (ε ^ 2 / 32)), lt_min hδ₁ (lt_min (by norm_num) (by positivity)),
        fun g hg hgx ↦ ?_⟩
      set δ := min δ₁ (min (1 / 2) (ε ^ 2 / 32))
      have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
      have hδ_le_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_le_eps : δ ≤ ε ^ 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
      set z : 𝕜 := g x
      have hz_norm_le : ‖z‖ ≤ 1 := by
        calc ‖z‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul hg hx.le (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      have hz_re_gt : 1 - δ < RCLike.re z := hgx
      have hz_norm_gt : 1 / 2 < ‖z‖ := by
        have h1 : 1 / 2 ≤ 1 - δ := by linarith
        exact h1.trans_lt (hz_re_gt.trans_le (RCLike.re_le_norm z))
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      set c : 𝕜 := (‖z‖ : 𝕜) / z
      have hc_norm : ‖c‖ = 1 := by
        rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (by linarith)]
      set h : StrongDual 𝕜 E := c • g
      have hh_norm : ‖h‖ ≤ 1 := by
        rw [norm_smul, hc_norm, one_mul]
        exact hg
      have hhx : h x = (‖z‖ : 𝕜) := by
        simp [h, c, z, div_mul_cancel₀ _ hz_ne]
      have hfh_lt : ‖f - h‖ < ε / 2 :=
        hfh h hh_norm ‖z‖ hhx (by linarith [hz_re_gt.trans_le (RCLike.re_le_norm z)])
      have hw_sq : ‖(‖z‖ : 𝕜) - z‖ ^ 2 ≤ (ε / 4) ^ 2 := by
        have hid : ‖(‖z‖ : 𝕜) - z‖ ^ 2 = 2 * ‖z‖ * (‖z‖ - RCLike.re z) := by
          rw [RCLike.norm_sq_eq_def]
          have hre_sub : RCLike.re ((‖z‖ : 𝕜) - z) = ‖z‖ - RCLike.re z := by simp
          have him_sub : RCLike.im ((‖z‖ : 𝕜) - z) = -RCLike.im z := by simp
          have hzsq : RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z = ‖z‖ ^ 2 :=
            (RCLike.norm_sq_eq_def (z := z)).symm
          rw [hre_sub, him_sub]
          nlinarith
        rw [hid]
        have hdiff : ‖z‖ - RCLike.re z ≤ δ := by linarith
        have hdiff_nn : 0 ≤ ‖z‖ - RCLike.re z := sub_nonneg.mpr (RCLike.re_le_norm z)
        calc 2 * ‖z‖ * (‖z‖ - RCLike.re z)
            ≤ 2 * 1 * δ := by gcongr
          _ ≤ 2 * 1 * (ε ^ 2 / 32) := by gcongr
          _ = (ε / 4) ^ 2 := by ring
      have hw_le : ‖(‖z‖ : 𝕜) - z‖ ≤ ε / 4 := by
        by_contra! hw
        nlinarith [norm_nonneg ((‖z‖ : 𝕜) - z)]
      have hc_sub_le : ‖c - 1‖ ≤ ε / 2 := by
        have hce : c - 1 = ((‖z‖ : 𝕜) - z) / z := by
          dsimp [c]
          field_simp [hz_ne]
        rw [hce, norm_div]
        calc ‖(‖z‖ : 𝕜) - z‖ / ‖z‖
            ≤ (ε / 4) / (1 / 2) := div_le_div₀ (by positivity) hw_le (by norm_num) hz_norm_gt.le
          _ = ε / 2 := by ring
      have hhg_le : ‖h - g‖ ≤ ε / 2 := by
        have hsub : h - g = (c - 1) • g := by
          ext y
          simp [h, sub_mul]
        rw [hsub, norm_smul]
        calc ‖c - 1‖ * ‖g‖ ≤ (ε / 2) * 1 := mul_le_mul hc_sub_le hg (norm_nonneg g) (by positivity)
          _ = ε / 2 := mul_one _
      calc ‖f - g‖ = ‖(f - h) + (h - g)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f - h‖ + ‖h - g‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hfh_lt hhg_le
        _ = ε := add_halves ε
  simp only [ExistsUnique]
  refine exists_congr fun f ↦
    and_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff f)
      (forall_congr' fun y ↦
        imp_congr_left (and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff y))

end RCLike

section FrechetEquiv

/-- **Šmulian's criterion**: a real normed space `E` has a Fréchet smooth norm if and only if
it satisfies `NormedSpace.IsSmulyanSmooth E`. -/
theorem isFrechetSmoothNorm_iff_isSmulyanSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsFrechetSmoothNorm E ↔ IsSmulyanSmooth E := by
  constructor
  · intro hE
    rw [isSmulyanSmooth_def]
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨f, hf⟩ := isFrechetSmoothNorm_iff_hasFDerivAt.mp hE x hx0
    obtain ⟨hfn, hfx⟩ := norm_eq_one_and_apply_eq_one_of_hasFDerivAt_norm hx hf
    refine existsUnique_of_exists_stronglyExposed (fun u : StrongDual ℝ E ↦ ‖u‖ = 1)
      (fun u : StrongDual ℝ E ↦ u x = 1) (fun g ↦ g x)
      (fun u hun hux ↦ ⟨hun.le, hux⟩) ⟨f, hfn, hfx, fun ε hε ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 (isFrechetSmoothNorm_iff_sphere.mp hE x hx) (ε / 4)
        (by positivity)
    set t : ℝ := r / 2
    have ht : 0 < t := half_pos hr
    set δ : ℝ := (ε / 4) * t
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun g hg hgx ↦ ?_⟩
    have hsymm : ∀ y : E, ‖y‖ ≤ 1 → ‖x + t • y‖ + ‖x - t • y‖ - 2 ≤ (ε / 4) * t := by
      intro y hy
      rcases eq_or_ne (t • y) 0 with hty | hty
      · rw [hty, add_zero, sub_zero, hx]
        linarith [mul_nonneg (by positivity : 0 ≤ ε / 4) ht.le]
      · have hty_norm : 0 < ‖t • y‖ := norm_pos_iff.mpr hty
        have hty_lt : ‖t • y‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          calc t * ‖y‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hy ht.le
            _ = r / 2 := mul_one t
            _ < r := half_lt_self hr
        have hdist := hball hty (by simpa [Real.dist_eq] using hty_lt)
        rw [Real.dist_eq, sub_zero, abs_lt] at hdist
        have hmul : ‖x + t • y‖ + ‖x - t • y‖ - 2 < (ε / 4) * ‖t • y‖ :=
          (div_lt_iff₀ hty_norm).1 hdist.2
        have hle_t : ‖t • y‖ ≤ t := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          exact mul_le_of_le_one_right ht.le hy
        exact hmul.le.trans (mul_le_mul_of_nonneg_left hle_t (by positivity))
    have hfg_le := norm_sub_le_of_symmDiff_le hfn.le hfx hg ht hgx hsymm
    have hdiv : ((ε / 4) * t + δ) / t = ε / 2 := by
      dsimp [δ]
      field_simp [ht.ne']
      ring
    linarith
  · intro hS
    rw [isFrechetSmoothNorm_iff_sphere]
    intro x hx
    obtain ⟨f, ⟨_, hfx, hf_exp⟩, _⟩ := (isSmulyanSmooth_def.mp hS) x hx
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hfg⟩ := hf_exp (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun h hh0 hhr ↦ ?_⟩
    have hh_norm : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hh_lt : ‖h‖ < δ / 2 := by simpa [Real.dist_eq] using hhr
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ (x + h)
    obtain ⟨k, hk_norm, hk_eq⟩ := exists_dual_vector'' ℝ (x - h)
    have hgx_gt : 1 - δ < g x := by
      have htri : 1 ≤ ‖x + h‖ + ‖h‖ := by
        simpa [hx] using norm_add_le (x + h) (-h)
      have hgh : g h ≤ ‖h‖ :=
        (le_abs_self _).trans ((g.le_opNorm h).trans (mul_le_of_le_one_left hh_norm.le hg_norm))
      have hadd : g x + g h = ‖x + h‖ := by simpa [map_add] using hg_eq
      linarith
    have hkx_gt : 1 - δ < k x := by
      have htri : 1 ≤ ‖x - h‖ + ‖h‖ := by
        simpa [hx] using norm_add_le (x - h) h
      have hkh : -k h ≤ ‖h‖ := by
        calc -k h = k (-h) := (map_neg k h).symm
          _ ≤ ‖k (-h)‖ := le_abs_self _
          _ ≤ ‖k‖ * ‖-h‖ := k.le_opNorm (-h)
          _ ≤ 1 * ‖h‖ := by rw [norm_neg]; exact mul_le_mul_of_nonneg_right hk_norm hh_norm.le
          _ = ‖h‖ := one_mul _
      have hsub : k x - k h = ‖x - h‖ := by simpa [map_sub] using hk_eq
      linarith
    have hfg_lt : ‖f - g‖ < ε / 2 := hfg g hg_norm hgx_gt
    have hfk_lt : ‖f - k‖ < ε / 2 := hfg k hk_norm hkx_gt
    have hgx_le : g x ≤ 1 := by
      calc g x ≤ ‖g x‖ := le_abs_self _
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hg_norm hx.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hkx_le : k x ≤ 1 := by
      calc k x ≤ ‖k x‖ := le_abs_self _
        _ ≤ ‖k‖ * ‖x‖ := k.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hk_norm hx.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hnum_nonneg : 0 ≤ ‖x + h‖ + ‖x - h‖ - 2 := by
      have h2 : (2 : ℝ) • x = (x + h) + (x - h) := by
        rw [two_smul]
        abel
      have htri : 2 ≤ ‖x + h‖ + ‖x - h‖ := by
        calc (2 : ℝ) = ‖(2 : ℝ) • x‖ := by
              rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one]
          _ = ‖(x + h) + (x - h)‖ := by rw [h2]
          _ ≤ ‖x + h‖ + ‖x - h‖ := norm_add_le _ _
      linarith
    have hnum_lt : ‖x + h‖ + ‖x - h‖ - 2 < ε * ‖h‖ := by
      have hgh_le : (g - f) h ≤ ‖f - g‖ * ‖h‖ := by
        rw [norm_sub_rev]
        exact (le_abs_self _).trans ((g - f).le_opNorm h)
      have hkh_le : (f - k) h ≤ ‖f - k‖ * ‖h‖ :=
        (le_abs_self _).trans ((f - k).le_opNorm h)
      have hsum_eq : ‖x + h‖ + ‖x - h‖ - 2 =
          (g x - 1) + (k x - 1) + (g - f) h + (f - k) h := by
        have h1 : ‖x + h‖ = g x + g h := by simpa [map_add] using hg_eq.symm
        have h2 : ‖x - h‖ = k x - k h := by simpa [map_sub] using hk_eq.symm
        simp only [sub_apply]
        linarith
      have hmul_lt : (‖f - g‖ + ‖f - k‖) * ‖h‖ < ε * ‖h‖ :=
        mul_lt_mul_of_pos_right (by linarith) hh_norm
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nonneg hh_norm.le),
      div_lt_iff₀ hh_norm]
    exact hnum_lt

end FrechetEquiv

section Sequential

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Sequential dual characterization of Šmulian smoothness over `RCLike 𝕜`: `E` is Šmulian
smooth if and only if for every unit vector `x : E` and all sequences `(f n)` and `(g n)` in the
dual unit sphere with `f n x → 1` and `g n x → 1`, one has `‖f n - g n‖ → 0`. -/
theorem isSmulyanSmooth_iff_seq_dual :
    IsSmulyanSmooth E ↔
      ∀ (x : E) (f g : ℕ → StrongDual 𝕜 E), ‖x‖ = 1 →
        (∀ n, ‖f n‖ = 1) → (∀ n, ‖g n‖ = 1) →
        Tendsto (fun n ↦ f n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ g n x) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖f n - g n‖) atTop (𝓝 0) := by
  rw [isSmulyanSmooth_iff_rclike (𝕜 := 𝕜)]
  constructor
  · intro hS x f g hx hf_norm hg_norm hfx hgx
    obtain ⟨f₀, ⟨_, _, hf₀_exp⟩, _⟩ := hS x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := hf₀_exp (ε / 2) (half_pos hε)
    have hfx_re : Tendsto (fun n ↦ RCLike.re (f n x)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using RCLike.continuous_re.continuousAt.tendsto.comp hfx
    have hgx_re : Tendsto (fun n ↦ RCLike.re (g n x)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using RCLike.continuous_re.continuousAt.tendsto.comp hgx
    obtain ⟨Nf, hNf⟩ := eventually_atTop.mp ((tendsto_order.1 hfx_re).1 (1 - δ) (by linarith))
    obtain ⟨Ng, hNg⟩ := eventually_atTop.mp ((tendsto_order.1 hgx_re).1 (1 - δ) (by linarith))
    refine ⟨max Nf Ng, fun n hn ↦ ?_⟩
    have hf_lt : ‖f₀ - f n‖ < ε / 2 :=
      hdist (f n) (hf_norm n).le (hNf n ((le_max_left _ _).trans hn))
    have hg_lt : ‖f₀ - g n‖ < ε / 2 :=
      hdist (g n) (hg_norm n).le (hNg n ((le_max_right _ _).trans hn))
    have hfg_lt : ‖f n - g n‖ < ε := by
      calc ‖f n - g n‖ = ‖(f n - f₀) + (f₀ - g n)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f n - f₀‖ + ‖f₀ - g n‖ := norm_add_le _ _
        _ = ‖f₀ - f n‖ + ‖f₀ - g n‖ := by rw [norm_sub_rev]
        _ < ε / 2 + ε / 2 := add_lt_add hf_lt hg_lt
        _ = ε := add_halves ε
    simpa [Real.dist_eq] using hfg_lt
  · intro hSeq x hx
    obtain ⟨f₀, hf₀_norm_le, hf₀_x⟩ := exists_dual_vector'' 𝕜 x
    rw [hx, RCLike.ofReal_one] at hf₀_x
    have hf₀_norm : ‖f₀‖ = 1 := le_antisymm hf₀_norm_le <| by
      calc (1 : ℝ) = ‖f₀ x‖ := by simp [hf₀_x]
        _ ≤ ‖f₀‖ * ‖x‖ := f₀.le_opNorm x
        _ = ‖f₀‖ := by rw [hx, mul_one]
    refine existsUnique_of_exists_stronglyExposed (fun f : StrongDual 𝕜 E ↦ ‖f‖ = 1)
      (fun f : StrongDual 𝕜 E ↦ f x = 1) (fun g ↦ RCLike.re (g x))
      (fun f hfn hfx ↦ ⟨hfn.le, by simp [hfx]⟩) ⟨f₀, hf₀_norm, hf₀_x, ?_⟩
    by_contra! hnot
    obtain ⟨ε, hε, hcounter⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ g : StrongDual 𝕜 E,
        ‖g‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) < RCLike.re (g x) ∧ ε ≤ ‖f₀ - g‖ :=
      fun n ↦ hcounter (1 / ((n : ℝ) + 1)) (by positivity)
    choose g hg_norm hgx_re hfg_dist using hchoose
    have hg_low : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < ‖g n‖ := by
      intro n
      calc 1 - 1 / ((n : ℝ) + 1) < RCLike.re (g n x) := hgx_re n
        _ ≤ ‖g n x‖ := RCLike.re_le_norm _
        _ ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
        _ = ‖g n‖ := by rw [hx, mul_one]
    have hg_pos : ∀ n : ℕ, 0 < ‖g n‖ := by
      intro n
      have h0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      exact h0.trans_lt (hg_low n)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hg_norm_tendsto : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto)
        tendsto_const_nhds (fun n ↦ (hg_low n).le) hg_norm
    have hgx_re_le : ∀ n : ℕ, RCLike.re (g n x) ≤ 1 := by
      intro n
      calc RCLike.re (g n x) ≤ ‖g n x‖ := RCLike.re_le_norm _
        _ ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul (hg_norm n) hx.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hgx_re_tendsto : Tendsto (fun n ↦ RCLike.re (g n x)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto)
        tendsto_const_nhds (fun n ↦ (hgx_re n).le) hgx_re_le
    have hgx_tendsto : Tendsto (fun n ↦ g n x) atTop (𝓝 1) :=
      tendsto_one_of_norm_le_one_of_re_tendsto_one (fun n ↦ by
        calc ‖g n x‖ ≤ ‖g n‖ * ‖x‖ := (g n).le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul (hg_norm n) hx.le (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1) hgx_re_tendsto
    let h : ℕ → StrongDual 𝕜 E := fun n ↦ (‖g n‖ : 𝕜)⁻¹ • g n
    have hh_norm : ∀ n, ‖h n‖ = 1 := by
      intro n
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (hg_pos n).ne']
    have hhx_tendsto : Tendsto (fun n ↦ h n x) atTop (𝓝 1) := by
      have hinv_k : Tendsto (fun n ↦ (‖g n‖ : 𝕜)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def, RCLike.ofReal_one] using
          ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hg_norm_tendsto).inv₀
            (RCLike.ofReal_ne_zero.mpr one_ne_zero)
      have heq : (fun n ↦ h n x) = fun n ↦ (‖g n‖ : 𝕜)⁻¹ * g n x := by
        ext n
        simp [h]
      rw [heq]
      simpa using hinv_k.mul hgx_tendsto
    have hseq_lim : Tendsto (fun n ↦ ‖f₀ - h n‖) atTop (𝓝 0) :=
      hSeq x (fun _ ↦ f₀) h hx (fun _ ↦ hf₀_norm) hh_norm
        (by simp [hf₀_x]) hhx_tendsto
    have hle_lim : ∀ n : ℕ, ε ≤ ‖f₀ - h n‖ + (1 - ‖g n‖) := by
      intro n
      have hdiff : h n - g n = (1 - ‖g n‖) • h n := by
        have hgne : (‖g n‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hg_pos n).ne'
        ext y
        simp only [h, sub_apply, smul_apply, smul_eq_mul,
          RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_one]
        field_simp [hgne]
      have hdiff_norm : ‖h n - g n‖ = 1 - ‖g n‖ := by
        rw [hdiff, norm_smul, hh_norm n, mul_one, Real.norm_of_nonneg (by linarith [hg_norm n])]
      have htri : ‖f₀ - g n‖ ≤ ‖f₀ - h n‖ + ‖h n - g n‖ := by
        calc ‖f₀ - g n‖ = ‖(f₀ - h n) + (h n - g n)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖f₀ - h n‖ + ‖h n - g n‖ := norm_add_le _ _
      linarith [hfg_dist n]
    have hlim_zero : Tendsto (fun n ↦ ‖f₀ - h n‖ + (1 - ‖g n‖)) atTop (𝓝 0) := by
      simpa using hseq_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hg_norm_tendsto)
    have hle0 : ε ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
      (Eventually.of_forall hle_lim)
    linarith

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
private lemma exists_norm_le_one_pair_dist_lt
    (φ : StrongDual 𝕜 (StrongDual 𝕜 E)) (hφ : ‖φ‖ ≤ 1)
    (a u : StrongDual 𝕜 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : E, ‖z‖ ≤ 1 ∧ ‖a z - φ a‖ < δ ∧ ‖u z - φ u‖ < δ := by
  have hmem : StrongDual.toWeakDual φ ∈
      closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall 0 1)) := by
    rw [closure_image_inclusionInDoubleDualWeak_closedBall_zero_one, Set.mem_preimage,
      StrongDual.toStrongDual_toWeakDual]
    exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).2 hφ
  let U : Set (WeakDual 𝕜 (StrongDual 𝕜 E)) :=
    {ψ | ‖ψ a - φ a‖ < δ ∧ ‖ψ u - φ u‖ < δ}
  have hU : IsOpen U :=
    (isOpen_lt ((WeakDual.continuous_eval continuous_id a).sub continuous_const).norm
      continuous_const).inter
      (isOpen_lt ((WeakDual.continuous_eval continuous_id u).sub continuous_const).norm
        continuous_const)
  have hψU : StrongDual.toWeakDual φ ∈ U := by
    simp [U, hδ]
  obtain ⟨_, ⟨ha_lt, hu_lt⟩, _, ⟨z, hz, rfl⟩, rfl⟩ :=
    mem_closure_iff.1 hmem U hU hψU
  refine ⟨z, mem_closedBall_zero_iff.1 hz, ?_, ?_⟩
  · simpa [inclusionInDoubleDualWeak_apply] using ha_lt
  · simpa [inclusionInDoubleDualWeak_apply] using hu_lt

/-- Goldstine's sequential characterization of Šmulian smoothness for strong duals:
`StrongDual 𝕜 E` is Šmulian smooth if and only if for every `a : StrongDual 𝕜 E` with `‖a‖ = 1`
and all sequences `(x n)` and `(y n)` in the unit sphere of `E` satisfying `a (x n) → 1` and
`a (y n) → 1`, one has `‖x n - y n‖ → 0`. -/
theorem isSmulyanSmooth_strongDual_iff_seq :
    IsSmulyanSmooth (StrongDual 𝕜 E) ↔
      ∀ (a : StrongDual 𝕜 E) (x y : ℕ → E), ‖a‖ = 1 →
        (∀ n, ‖x n‖ = 1) → (∀ n, ‖y n‖ = 1) →
        Tendsto (fun n ↦ a (x n)) atTop (𝓝 1) →
        Tendsto (fun n ↦ a (y n)) atTop (𝓝 1) →
        Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  constructor
  · intro hDual a x y ha hx hy hax hay
    let J := inclusionInDoubleDualLi 𝕜 (E := E)
    have hseq := (isSmulyanSmooth_iff_seq_dual (𝕜 := 𝕜) (E := StrongDual 𝕜 E)).mp hDual
      a (fun n ↦ J (x n)) (fun n ↦ J (y n)) ha
      (fun n ↦ by rw [J.norm_map, hx n]) (fun n ↦ by rw [J.norm_map, hy n])
      (hax.congr fun n ↦ rfl) (hay.congr fun n ↦ rfl)
    refine hseq.congr fun n ↦ ?_
    have hsub : J (x n) - J (y n) = J (x n - y n) := (LinearIsometry.map_sub J (x n) (y n)).symm
    rw [hsub, J.norm_map]
  · intro hSeq
    rw [isSmulyanSmooth_iff_rclike (𝕜 := 𝕜)]
    intro a ha
    obtain ⟨a'', ha''_norm, ha''_a⟩ := exists_dual_vector'' 𝕜 a
    rw [ha, RCLike.ofReal_one] at ha''_a
    have ha''_norm_eq : ‖a''‖ = 1 := le_antisymm ha''_norm <| by
      calc (1 : ℝ) = ‖a'' a‖ := by simp [ha''_a]
        _ ≤ ‖a''‖ * ‖a‖ := a''.le_opNorm a
        _ = ‖a''‖ := by rw [ha, mul_one]
    refine existsUnique_of_exists_stronglyExposed
      (fun φ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ ‖φ‖ = 1)
      (fun φ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ φ a = 1)
      (fun φ ↦ RCLike.re (φ a)) (fun φ hφn hφa ↦ ⟨hφn.le, by simp [hφa]⟩)
      ⟨a'', ha''_norm_eq, ha''_a, ?_⟩
    by_contra! hnot
    obtain ⟨ε, hε, hcounter⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ x'' : StrongDual 𝕜 (StrongDual 𝕜 E),
        ‖x''‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 3) < RCLike.re (x'' a) ∧ ε ≤ ‖a'' - x''‖ :=
      fun n ↦ hcounter (1 / ((n : ℝ) + 3)) (by positivity)
    choose x'' hx''_norm hx''_re hx''_dist using hchoose
    have hu_choose : ∀ n : ℕ, ∃ u : StrongDual 𝕜 E,
        ‖u‖ ≤ 1 ∧ ε / 2 ≤ RCLike.re ((a'' - x'' n) u) := by
      intro n
      obtain ⟨u, hu_norm, hu_re⟩ :=
        StrongDual.exists_norm_le_one_lt_re_apply (a'' - x'' n) (r := ε / 2)
          (by linarith [hx''_dist n])
      exact ⟨u, hu_norm, hu_re.le⟩
    choose u hu_norm hu_re using hu_choose
    have hx'_choose : ∀ n : ℕ, ∃ z : E,
        ‖z‖ ≤ 1 ∧ ‖a z - 1‖ < 1 / ((n : ℝ) + 3) ∧
          ‖u n z - a'' (u n)‖ < 1 / ((n : ℝ) + 3) := by
      intro n
      simpa [ha''_a] using exists_norm_le_one_pair_dist_lt a'' ha''_norm a (u n)
        (δ := 1 / ((n : ℝ) + 3)) (by positivity)
    choose x' hx'_norm hx'_a hx'_u using hx'_choose
    have hy'_choose : ∀ n : ℕ, ∃ z : E,
        ‖z‖ ≤ 1 ∧ ‖a z - x'' n a‖ < 1 / ((n : ℝ) + 3) ∧
          ‖u n z - x'' n (u n)‖ < 1 / ((n : ℝ) + 3) :=
      fun n ↦ exists_norm_le_one_pair_dist_lt (x'' n) (hx''_norm n) a (u n)
        (δ := 1 / ((n : ℝ) + 3)) (by positivity)
    choose y' hy'_norm hy'_a hy'_u using hy'_choose
    have hx'_low : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 3) < ‖x' n‖ := by
      intro n
      have h1 : 1 - ‖a (x' n)‖ ≤ ‖a (x' n) - 1‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (1 : 𝕜) (a (x' n))
      have h2 : ‖a (x' n)‖ ≤ ‖x' n‖ := by
        simpa [ha] using a.le_opNorm (x' n)
      linarith [hx'_a n]
    have hy'_re_low : ∀ n : ℕ, 1 - 2 / ((n : ℝ) + 3) < RCLike.re (a (y' n)) := by
      intro n
      have hdiff : RCLike.re (x'' n a) - RCLike.re (a (y' n)) ≤ ‖a (y' n) - x'' n a‖ := by
        calc RCLike.re (x'' n a) - RCLike.re (a (y' n))
            = RCLike.re (x'' n a - a (y' n)) := by rw [map_sub]
          _ ≤ ‖x'' n a - a (y' n)‖ := RCLike.re_le_norm _
          _ = ‖a (y' n) - x'' n a‖ := norm_sub_rev _ _
      have h2eq : (2 : ℝ) / ((n : ℝ) + 3) = 1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 3) := by ring
      linarith [hx''_re n, hy'_a n, h2eq]
    have hy'_low : ∀ n : ℕ, 1 - 2 / ((n : ℝ) + 3) < ‖y' n‖ := by
      intro n
      have h1 : RCLike.re (a (y' n)) ≤ ‖y' n‖ :=
        (RCLike.re_le_norm _).trans (by simpa [ha] using a.le_opNorm (y' n))
      linarith [hy'_re_low n]
    have hx'_pos : ∀ n : ℕ, 0 < ‖x' n‖ := by
      intro n
      have h0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      exact h0.trans_lt (hx'_low n)
    have hy'_pos : ∀ n : ℕ, 0 < ‖y' n‖ := by
      intro n
      have h0 : (0 : ℝ) < 1 - 2 / ((n : ℝ) + 3) := by
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
      exact h0.trans (hy'_low n)
    have hinv3 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_div_natCast_add_atTop 1 3
    have h2inv3 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_div_natCast_add_atTop 2 3
    have hx'_norm_tendsto : Tendsto (fun n ↦ ‖x' n‖) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv3)
        tendsto_const_nhds (fun n ↦ (hx'_low n).le) hx'_norm
    have hy'_norm_tendsto : Tendsto (fun n ↦ ‖y' n‖) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2inv3)
        tendsto_const_nhds (fun n ↦ (hy'_low n).le) hy'_norm
    have hax'_tendsto : Tendsto (fun n ↦ a (x' n)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv3
        (fun _ ↦ norm_nonneg _) (fun n ↦ (hx'_a n).le)
    have hay'_re_le : ∀ n : ℕ, RCLike.re (a (y' n)) ≤ 1 := by
      intro n
      calc RCLike.re (a (y' n)) ≤ ‖a (y' n)‖ := RCLike.re_le_norm _
        _ ≤ ‖a‖ * ‖y' n‖ := a.le_opNorm (y' n)
        _ ≤ 1 * 1 := mul_le_mul ha.le (hy'_norm n) (norm_nonneg (y' n)) zero_le_one
        _ = 1 := one_mul 1
    have hay'_re_tendsto : Tendsto (fun n ↦ RCLike.re (a (y' n))) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2inv3)
        tendsto_const_nhds (fun n ↦ (hy'_re_low n).le) hay'_re_le
    have hay'_tendsto : Tendsto (fun n ↦ a (y' n)) atTop (𝓝 1) :=
      tendsto_one_of_norm_le_one_of_re_tendsto_one (fun n ↦ by
        calc ‖a (y' n)‖ ≤ ‖a‖ * ‖y' n‖ := a.le_opNorm (y' n)
          _ ≤ 1 * 1 := mul_le_mul ha.le (hy'_norm n) (norm_nonneg (y' n)) zero_le_one
          _ = 1 := one_mul 1) hay'_re_tendsto
    let x : ℕ → E := fun n ↦ ‖x' n‖⁻¹ • x' n
    let y : ℕ → E := fun n ↦ ‖y' n‖⁻¹ • y' n
    have hx_norm : ∀ n, ‖x n‖ = 1 := fun n ↦ by
      simp [x, norm_smul, inv_mul_cancel₀ (hx'_pos n).ne']
    have hy_norm : ∀ n, ‖y n‖ = 1 := fun n ↦ by
      simp [y, norm_smul, inv_mul_cancel₀ (hy'_pos n).ne']
    have hax_tendsto : Tendsto (fun n ↦ a (x n)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n ↦ (‖x' n‖ : 𝕜)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def, RCLike.ofReal_one] using
          ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hx'_norm_tendsto).inv₀
            (RCLike.ofReal_ne_zero.mpr one_ne_zero)
      have heq : (fun n ↦ a (x n)) = fun n ↦ (‖x' n‖ : 𝕜)⁻¹ * a (x' n) := by
        ext n
        dsimp [x]
        rw [← algebraMap_smul 𝕜 (‖x' n‖⁻¹), map_smul, smul_eq_mul, algebraMap_eq_ofReal,
          RCLike.ofReal_inv]
      rw [heq]
      simpa using hinv.mul hax'_tendsto
    have hay_tendsto : Tendsto (fun n ↦ a (y n)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n ↦ (‖y' n‖ : 𝕜)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def, RCLike.ofReal_one] using
          ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hy'_norm_tendsto).inv₀
            (RCLike.ofReal_ne_zero.mpr one_ne_zero)
      have heq : (fun n ↦ a (y n)) = fun n ↦ (‖y' n‖ : 𝕜)⁻¹ * a (y' n) := by
        ext n
        dsimp [y]
        rw [← algebraMap_smul 𝕜 (‖y' n‖⁻¹), map_smul, smul_eq_mul, algebraMap_eq_ofReal,
          RCLike.ofReal_inv]
      rw [heq]
      simpa using hinv.mul hay'_tendsto
    have hxy_tendsto : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
      hSeq a x y ha hx_norm hy_norm hax_tendsto hay_tendsto
    have hineq : ∀ n : ℕ,
        ε / 2 - 2 / ((n : ℝ) + 3) ≤ (1 - ‖x' n‖) + ‖x n - y n‖ + (1 - ‖y' n‖) := by
      intro n
      have hux : RCLike.re (a'' (u n)) - RCLike.re (u n (x' n)) ≤ ‖u n (x' n) - a'' (u n)‖ := by
        calc RCLike.re (a'' (u n)) - RCLike.re (u n (x' n))
            = RCLike.re (a'' (u n) - u n (x' n)) := by rw [map_sub]
          _ ≤ ‖a'' (u n) - u n (x' n)‖ := RCLike.re_le_norm _
          _ = ‖u n (x' n) - a'' (u n)‖ := norm_sub_rev _ _
      have huy : RCLike.re (u n (y' n)) - RCLike.re (x'' n (u n)) ≤
          ‖u n (y' n) - x'' n (u n)‖ := by
        calc RCLike.re (u n (y' n)) - RCLike.re (x'' n (u n))
            = RCLike.re (u n (y' n) - x'' n (u n)) := by rw [map_sub]
          _ ≤ ‖u n (y' n) - x'' n (u n)‖ := RCLike.re_le_norm _
      have hu_diff : RCLike.re ((a'' - x'' n) (u n)) =
          RCLike.re (a'' (u n)) - RCLike.re (x'' n (u n)) := by
        simp [map_sub]
      have hlow : ε / 2 - 2 / ((n : ℝ) + 3) ≤ ‖x' n - y' n‖ := by
        have hre_pair : RCLike.re (u n (x' n - y' n)) ≤ ‖x' n - y' n‖ := by
          calc RCLike.re (u n (x' n - y' n))
              ≤ ‖u n (x' n - y' n)‖ := RCLike.re_le_norm _
            _ ≤ ‖u n‖ * ‖x' n - y' n‖ := (u n).le_opNorm _
            _ ≤ 1 * ‖x' n - y' n‖ := mul_le_mul_of_nonneg_right (hu_norm n) (norm_nonneg _)
            _ = ‖x' n - y' n‖ := one_mul _
        have hre_eq : RCLike.re (u n (x' n - y' n)) =
            RCLike.re (u n (x' n)) - RCLike.re (u n (y' n)) := by
          simp [map_sub]
        calc ε / 2 - 2 / ((n : ℝ) + 3)
            = ε / 2 - 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 3) := by ring
          _ ≤ RCLike.re ((a'' - x'' n) (u n)) -
                ‖u n (x' n) - a'' (u n)‖ - ‖u n (y' n) - x'' n (u n)‖ := by
              linarith [hu_re n, hx'_u n, hy'_u n]
          _ ≤ (RCLike.re (a'' (u n)) - RCLike.re (x'' n (u n))) -
                (RCLike.re (a'' (u n)) - RCLike.re (u n (x' n))) -
                (RCLike.re (u n (y' n)) - RCLike.re (x'' n (u n))) := by
              linarith [hu_diff, hux, huy]
          _ = RCLike.re (u n (x' n - y' n)) := by rw [hre_eq]; ring
          _ ≤ ‖x' n - y' n‖ := hre_pair
      have hxx' : ‖x n - x' n‖ = 1 - ‖x' n‖ := by
        have hdiff : x n - x' n = (1 - ‖x' n‖) • x n := by
          dsimp [x]
          rw [smul_smul]
          have h1 : (1 - ‖x' n‖) * ‖x' n‖⁻¹ = ‖x' n‖⁻¹ - 1 := by
            field_simp [(hx'_pos n).ne']
          rw [h1, sub_smul, one_smul]
        rw [hdiff, norm_smul, hx_norm n, mul_one, Real.norm_of_nonneg (by linarith [hx'_norm n])]
      have hyy' : ‖y n - y' n‖ = 1 - ‖y' n‖ := by
        have hdiff : y n - y' n = (1 - ‖y' n‖) • y n := by
          dsimp [y]
          rw [smul_smul]
          have h1 : (1 - ‖y' n‖) * ‖y' n‖⁻¹ = ‖y' n‖⁻¹ - 1 := by
            field_simp [(hy'_pos n).ne']
          rw [h1, sub_smul, one_smul]
        rw [hdiff, norm_smul, hy_norm n, mul_one, Real.norm_of_nonneg (by linarith [hy'_norm n])]
      have htri : ‖x' n - y' n‖ ≤ ‖x n - x' n‖ + ‖x n - y n‖ + ‖y n - y' n‖ := by
        calc ‖x' n - y' n‖
            = ‖(x' n - x n) + (x n - y n) + (y n - y' n)‖ := by
              congr 1
              abel
          _ ≤ ‖(x' n - x n) + (x n - y n)‖ + ‖y n - y' n‖ := norm_add_le _ _
          _ ≤ (‖x' n - x n‖ + ‖x n - y n‖) + ‖y n - y' n‖ := by gcongr; exact norm_add_le _ _
          _ = ‖x n - x' n‖ + ‖x n - y n‖ + ‖y n - y' n‖ := by rw [norm_sub_rev (x' n) (x n)]
      linarith
    have hlhs : Tendsto (fun n : ℕ ↦ ε / 2 - 2 / ((n : ℝ) + 3)) atTop (𝓝 (ε / 2)) := by
      simpa using (tendsto_const_nhds (x := ε / 2)).sub h2inv3
    have hrhs : Tendsto
        (fun n : ℕ ↦ (1 - ‖x' n‖) + ‖x n - y n‖ + (1 - ‖y' n‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ‖x' n‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx'_norm_tendsto
      have h2 : Tendsto (fun n : ℕ ↦ 1 - ‖y' n‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hy'_norm_tendsto
      simpa using (h1.add hxy_tendsto).add h2
    have hle0 : ε / 2 ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
    linarith

/-- Three-way equivalence for Fréchet smoothness of the strong dual `StrongDual 𝕜 E` over
`RCLike 𝕜`: Fréchet smoothness of `StrongDual 𝕜 E`, sequential norm convergence of almost-norming
sequences in the unit sphere of `E`, and Šmulian smoothness of `StrongDual 𝕜 E`. -/
theorem isFrechetSmoothNorm_strongDual_tfae :
    List.TFAE
      [IsFrechetSmoothNorm (StrongDual 𝕜 E),
       ∀ (a : StrongDual 𝕜 E) (x y : ℕ → E), ‖a‖ = 1 →
         (∀ n, ‖x n‖ = 1) → (∀ n, ‖y n‖ = 1) →
         Tendsto (fun n ↦ a (x n)) atTop (𝓝 1) →
         Tendsto (fun n ↦ a (y n)) atTop (𝓝 1) →
         Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0),
       IsSmulyanSmooth (StrongDual 𝕜 E)] := by
  tfae_have 1 ↔ 3 := isFrechetSmoothNorm_iff_isSmulyanSmooth
  tfae_have 3 ↔ 2 := isSmulyanSmooth_strongDual_iff_seq
  tfae_finish

end Sequential

section UniformlySmooth

/-- Every uniformly smooth real normed space has a Fréchet smooth norm. -/
instance (priority := 100) IsUniformlySmooth.toIsFrechetSmoothNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsUniformlySmooth E] :
    IsFrechetSmoothNorm E := by
  rw [isFrechetSmoothNorm_iff_isSmulyanSmooth, isSmulyanSmooth_def]
  intro x hx
  obtain ⟨f, hfn_le, hfx⟩ := exists_dual_vector'' ℝ x
  rw [hx] at hfx
  have hfn : ‖f‖ = 1 := le_antisymm hfn_le <| by
    calc (1 : ℝ) = ‖f x‖ := by simp [hfx]
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ = ‖f‖ := by rw [hx, mul_one]
  refine existsUnique_of_exists_stronglyExposed (fun u : StrongDual ℝ E ↦ ‖u‖ = 1)
    (fun u : StrongDual ℝ E ↦ u x = 1) (fun g ↦ g x)
    (fun u hun hux ↦ ⟨hun.le, hux⟩) ⟨f, hfn, hfx, fun ε hε ↦ ?_⟩
  obtain ⟨τ₀, hτ₀, hmod⟩ := (isUniformlySmooth_iff E).1 inferInstance (ε / 8) (by positivity)
  set τ : ℝ := τ₀ / 2
  have hτ : 0 < τ := half_pos hτ₀
  set δ : ℝ := (ε / 4) * τ
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun g hg hgx ↦ ?_⟩
  have hsymm : ∀ y : E, ‖y‖ ≤ 1 → ‖x + τ • y‖ + ‖x - τ • y‖ - 2 ≤ (ε / 4) * τ := by
    intro y hy
    have h1 := le_modulusOfSmoothness E (τ := τ) hx.le hy
    have h2 := hmod τ hτ (half_lt_self hτ₀)
    linarith
  have hfg_le := norm_sub_le_of_symmDiff_le hfn_le hfx hg hτ hgx hsymm
  have hdiv : ((ε / 4) * τ + δ) / τ = ε / 2 := by
    dsimp [δ]
    field_simp [hτ.ne']
    ring
  linarith

end UniformlySmooth

end NormedSpace
