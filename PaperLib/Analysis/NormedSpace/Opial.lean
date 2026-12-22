module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Opial and Uniform Opial Properties

This module develops Opial's property (`NormedSpace.HasOpial`), its shifted weak-limit
formulation (`NormedSpace.HasOpialShifted`), the uniform Opial property on the unit sphere
(`NormedSpace.HasUniformOpial`), and the liminf uniform Opial property
(`NormedSpace.HasUniformOpialLiminf`) over canonical `WeakSpace 𝕜 E` / `toWeakSpace 𝕜 E`.

## Main declarations

* `NormedSpace.HasOpial`, `NormedSpace.hasOpial_iff`: Opial's strict `liminf` property for
  weakly null sequences in a seminormed space.
* `NormedSpace.HasOpialShifted`, `NormedSpace.hasOpialShifted_iff`,
  `NormedSpace.hasOpial_iff_hasOpialShifted`, `NormedSpace.HasOpial.toHasOpialShifted`:
  shifted weak-limit characterization and equivalence with `NormedSpace.HasOpial`.
* `NormedSpace.HasUniformOpial`, `NormedSpace.hasUniformOpial_iff`,
  `NormedSpace.HasUniformOpialLiminf`, `NormedSpace.hasUniformOpialLiminf_iff`: uniform Opial
  properties on the unit sphere and on sequences with `1 ≤ liminf (fun n ↦ ‖u n‖) atTop`.
* `NormedSpace.HasUniformOpialLiminf.toHasUniformOpial`,
  `NormedSpace.HasUniformOpial.toHasOpial`,
  `NormedSpace.HasUniformOpial.toHasOpialShifted`: implication hierarchy
  `HasUniformOpialLiminf → HasUniformOpial → HasOpial ↔ HasOpialShifted`.
* `Submodule.hasOpial`, `Submodule.hasUniformOpial`, `Submodule.hasUniformOpialLiminf`,
  `LinearIsometryEquiv.hasOpial_iff`, `LinearIsometryEquiv.hasUniformOpial_iff`,
  `LinearIsometryEquiv.hasUniformOpialLiminf_iff`: submodule inheritance and linear isometric
  invariance.
* `InnerProductSpace.toHasUniformOpialLiminf`: every inner product space over `ℝ` or `ℂ` has
  the liminf uniform Opial property with explicit modulus `√(1 + c ^ 2) - 1`.
* `NormedSpace.hasUniformOpialLiminf_of_properSpace`, `NormedSpace.hasOpial_real`,
  `NormedSpace.hasUniformOpial_real`, `NormedSpace.hasUniformOpialLiminf_real`: finite-dimensional
  (`ProperSpace`) vacuity criterion and positive non-vacuity witnesses on `ℝ`.
* `NormedSpace.not_hasOpial_lp_two_prod_real`,
  `NormedSpace.not_hasUniformOpial_lp_two_prod_real`: negative separation witnesses on the
  supremum-norm product `ℓ²(ℕ; ℝ) × ℝ`.
-/

public section

open Bornology Filter Metric Set
open scoped InnerProductSpace Topology ENNReal

namespace NormedSpace

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has **Opial's property** if for
every sequence `u : ℕ → E` converging weakly to `0` and every nonzero vector `y : E`,
`liminf (fun n ↦ ‖u n‖) atTop < liminf (fun n ↦ ‖u n + y‖) atTop`. -/
class HasOpial (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Strict `liminf` growth under nonzero translation of a weakly null sequence. -/
  liminf_lt_liminf_add :
    ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
      y ≠ 0 →
      liminf (fun n ↦ ‖u n‖) atTop < liminf (fun n ↦ ‖u n + y‖) atTop

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has the **shifted Opial
property** if for every sequence `u : ℕ → E` converging weakly to `x₀` and every `y ≠ x₀`,
`liminf (fun n ↦ ‖u n - x₀‖) atTop < liminf (fun n ↦ ‖u n - y‖) atTop`. -/
class HasOpialShifted (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Strict `liminf` dominance of the weak limit over any distinct vector. -/
  liminf_sub_lt_liminf_sub :
    ∀ ⦃u : ℕ → E⦄ ⦃x₀ y : E⦄,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x₀)) →
      y ≠ x₀ →
      liminf (fun n ↦ ‖u n - x₀‖) atTop < liminf (fun n ↦ ‖u n - y‖) atTop

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has the **uniform Opial
property** if for every `c > 0`, there exists `r > 0` such that every unit-sphere weakly null
sequence `u` and vector `y` with `c ≤ ‖y‖` satisfy
`1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop`. -/
class HasUniformOpial (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Uniform Opial lower bound on unit-sphere weakly null sequences. -/
  uniform_opial :
    ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
      ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
        (∀ n, ‖u n‖ = 1) →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
        c ≤ ‖y‖ →
        1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has the **liminf uniform Opial
property** if for every `c > 0`, there exists `r > 0` such that every weakly null sequence `u`
with `1 ≤ liminf (fun n ↦ ‖u n‖) atTop` and vector `y` with `c ≤ ‖y‖` satisfy
`1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop`. -/
class HasUniformOpialLiminf (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Uniform Opial lower bound for weakly null sequences with `1 ≤ liminf ‖u n‖`. -/
  uniform_opial :
    ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
      ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
        1 ≤ liminf (fun n ↦ ‖u n‖) atTop →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
        c ≤ ‖y‖ →
        1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop

section IffAndShifted

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Defining characterization of `HasOpial`. -/
@[grind =]
theorem hasOpial_iff :
    HasOpial 𝕜 E ↔
      ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
        y ≠ 0 →
        liminf (fun n ↦ ‖u n‖) atTop < liminf (fun n ↦ ‖u n + y‖) atTop :=
  ⟨fun h ↦ h.liminf_lt_liminf_add, fun h ↦ ⟨h⟩⟩

/-- Defining characterization of `HasOpialShifted`. -/
@[grind =]
theorem hasOpialShifted_iff :
    HasOpialShifted 𝕜 E ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x₀ y : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x₀)) →
        y ≠ x₀ →
        liminf (fun n ↦ ‖u n - x₀‖) atTop < liminf (fun n ↦ ‖u n - y‖) atTop :=
  ⟨fun h ↦ h.liminf_sub_lt_liminf_sub, fun h ↦ ⟨h⟩⟩

/-- Defining characterization of `HasUniformOpial`. -/
@[grind =]
theorem hasUniformOpial_iff :
    HasUniformOpial 𝕜 E ↔
      ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
        ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
          (∀ n, ‖u n‖ = 1) →
          Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
          c ≤ ‖y‖ →
          1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop :=
  ⟨fun h ↦ h.uniform_opial, fun h ↦ ⟨h⟩⟩

/-- Defining characterization of `HasUniformOpialLiminf`. -/
@[grind =]
theorem hasUniformOpialLiminf_iff :
    HasUniformOpialLiminf 𝕜 E ↔
      ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
        ∀ ⦃u : ℕ → E⦄ ⦃y : E⦄,
          1 ≤ liminf (fun n ↦ ‖u n‖) atTop →
          Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) →
          c ≤ ‖y‖ →
          1 + r ≤ liminf (fun n ↦ ‖u n + y‖) atTop :=
  ⟨fun h ↦ h.uniform_opial, fun h ↦ ⟨h⟩⟩

/-- Equivalence between Opial's property at `0` (`HasOpial`) and the shifted weak-limit
formulation (`HasOpialShifted`). -/
theorem hasOpial_iff_hasOpialShifted : HasOpial 𝕜 E ↔ HasOpialShifted 𝕜 E := by
  constructor
  · intro h
    refine ⟨fun u x₀ y hu hy ↦ ?_⟩
    have hsub : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n - x₀)) atTop (𝓝 (toWeakSpace 𝕜 E 0)) := by
      simpa only [map_sub, map_zero, sub_self] using
        hu.sub (tendsto_const_nhds (x := toWeakSpace 𝕜 E x₀))
    have hlt := h.liminf_lt_liminf_add hsub (sub_ne_zero.2 hy.symm)
    simpa only [sub_add_sub_cancel] using hlt
  · intro h
    refine ⟨fun u y hu hy ↦ ?_⟩
    have hlt := h.liminf_sub_lt_liminf_sub hu (neg_ne_zero.2 hy)
    simpa only [sub_zero, sub_neg_eq_add] using hlt

/-- Every space with Opial's property has the shifted Opial property. -/
instance (priority := 100) HasOpial.toHasOpialShifted [HasOpial 𝕜 E] : HasOpialShifted 𝕜 E :=
  hasOpial_iff_hasOpialShifted.1 inferInstance

/-- The liminf uniform Opial property implies the unit-sphere uniform Opial property. -/
instance (priority := 100) HasUniformOpialLiminf.toHasUniformOpial
    [HasUniformOpialLiminf 𝕜 E] : HasUniformOpial 𝕜 E where
  uniform_opial _ hc :=
    let ⟨r, hr, h⟩ := HasUniformOpialLiminf.uniform_opial (𝕜 := 𝕜) (E := E) hc
    ⟨r, hr, fun u y hu_norm hweak hy ↦
      h (by simp only [hu_norm, liminf_const, le_rfl]) hweak hy⟩

end IffAndShifted

section UniformOpialToOpial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_le_liminf_of_tendsto_weak {E' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {u : ℕ → E'} {x : E'}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E' (u n)) atTop (𝓝 (toWeakSpace 𝕜 E' x))) :
    ‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    isCoboundedUnder_ge_of_le atTop fun n ↦ hC (u n) (mem_range_self n)
  obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' 𝕜 x
  have hf_eval : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu f
  have hre_tendsto : Tendsto (fun n ↦ RCLike.re (f (u n))) atTop (𝓝 ‖x‖) := by
    have hre := (RCLike.continuous_re.tendsto (f x)).comp hf_eval
    rwa [hfx, RCLike.ofReal_re] at hre
  have hre_le (n : ℕ) : RCLike.re (f (u n)) ≤ ‖u n‖ :=
    (RCLike.re_le_norm (f (u n))).trans
      ((f.le_opNorm (u n)).trans (mul_le_of_le_one_left (norm_nonneg (u n)) hf_norm))
  calc
    ‖x‖ = liminf (fun n ↦ RCLike.re (f (u n))) atTop := hre_tendsto.liminf_eq.symm
    _ ≤ liminf (fun n ↦ ‖u n‖) atTop :=
      liminf_le_liminf (Eventually.of_forall hre_le) hre_tendsto.isBoundedUnder_ge hcobdd

/-- Every normed space over `ℝ` or `ℂ` with the uniform Opial property satisfies Opial's
property. -/
instance (priority := 100) HasUniformOpial.toHasOpial [HasUniformOpial 𝕜 E] : HasOpial 𝕜 E where
  liminf_lt_liminf_add u y hu hy := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
    have hun_le (n : ℕ) : ‖u n‖ ≤ C := hC (u n) (mem_range_self n)
    have hun_add_le (n : ℕ) : ‖u n + y‖ ≤ C + ‖y‖ :=
      (norm_add_le (u n) y).trans (add_le_add (hun_le n) le_rfl)
    set L : ℝ := liminf (fun n ↦ ‖u n‖) atTop
    set M : ℝ := liminf (fun n ↦ ‖u n + y‖) atTop
    have hL_nonneg : 0 ≤ L :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hun_le)
        (Eventually.of_forall fun n ↦ norm_nonneg (u n))
    rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
    · have hy_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n + y)) atTop
          (𝓝 (toWeakSpace 𝕜 E y)) := by
        simpa only [map_add, map_zero, zero_add] using
          hu.add (tendsto_const_nhds (x := toWeakSpace 𝕜 E y))
      have hy_le : ‖y‖ ≤ M := norm_le_liminf_of_tendsto_weak hy_weak
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      linarith
    · obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
        (u := fun n ↦ ‖u n + y‖) (isCoboundedUnder_ge_of_le atTop hun_add_le)
        (isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩)
      obtain ⟨τ, hτ_lim, hτ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
        (u := fun k ↦ ‖u (φ k)‖) (isCoboundedUnder_ge_of_le atTop fun k ↦ hun_le (φ k))
        (isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩)
      set L' : ℝ := liminf (fun k ↦ ‖u (φ k)‖) atTop
      have hL_le_L' : L ≤ L' :=
        hφ_top.liminf_le_liminf_comp (isCoboundedUnder_ge_of_le atTop fun k ↦ hun_le (φ k))
          (isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩)
      have hL'_pos : 0 < L' := hL_pos.trans_le hL_le_L'
      have hev_pos : ∀ᶠ k in atTop, 0 < ‖u (φ (τ k))‖ :=
        hτ_lim.eventually (Ioi_mem_nhds hL'_pos)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev_pos
      let ψ : ℕ → ℕ := fun k ↦ φ (τ (k + N))
      have hψ_pos (k : ℕ) : 0 < ‖u (ψ k)‖ := hN (k + N) (Nat.le_add_left N k)
      have hψ_top : Tendsto ψ atTop atTop :=
        hφ_top.comp (hτ_top.comp (tendsto_add_atTop_nat N))
      have hψ_norm : Tendsto (fun k ↦ ‖u (ψ k)‖) atTop (𝓝 L') :=
        hτ_lim.comp (tendsto_add_atTop_nat N)
      have hψ_add_norm : Tendsto (fun k ↦ ‖u (ψ k) + y‖) atTop (𝓝 M) :=
        hφ_lim.comp (hτ_top.comp (tendsto_add_atTop_nat N))
      have hψ_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (u (ψ k))) atTop
          (𝓝 (toWeakSpace 𝕜 E 0)) := hu.comp hψ_top
      let v : ℕ → E := fun k ↦ ((‖u (ψ k)‖⁻¹ : ℝ) : 𝕜) • u (ψ k)
      have hv_norm (k : ℕ) : ‖v k‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (hψ_pos k).le),
          inv_mul_cancel₀ (hψ_pos k).ne']
      have hv_weak : Tendsto (fun k ↦ toWeakSpace 𝕜 E (v k)) atTop
          (𝓝 (toWeakSpace 𝕜 E 0)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hψ_weak ⊢
        intro g
        have hinv : Tendsto (fun k ↦ ((‖u (ψ k)‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((L'⁻¹ : ℝ) : 𝕜)) :=
          (RCLike.continuous_ofReal.tendsto L'⁻¹).comp (hψ_norm.inv₀ hL'_pos.ne')
        have hg := hinv.mul (hψ_weak g)
        simpa only [v, map_smul, smul_eq_mul, map_zero, mul_zero] using hg
      let z : E := ((L'⁻¹ : ℝ) : 𝕜) • y
      have hz_norm : ‖z‖ = L'⁻¹ * ‖y‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL'_pos.le)]
      have hz_pos : 0 < ‖z‖ := by
        rw [hz_norm]
        exact mul_pos (inv_pos.2 hL'_pos) (norm_pos_iff.2 hy)
      have hvz_lim : Tendsto (fun k ↦ ‖v k + z‖) atTop (𝓝 (L'⁻¹ * M)) := by
        have hdiff_lim : Tendsto (fun k ↦ ‖v k + z‖ - L'⁻¹ * ‖u (ψ k) + y‖) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun k ↦ |‖u (ψ k)‖⁻¹ - L'⁻¹| * ‖u (ψ k)‖) ?_ ?_
          · intro k
            have hsub : v k + z - ((L'⁻¹ : ℝ) : 𝕜) • (u (ψ k) + y) =
                ((‖u (ψ k)‖⁻¹ - L'⁻¹ : ℝ) : 𝕜) • u (ψ k) := by
              simp only [v, z, smul_add, RCLike.ofReal_sub, sub_smul]
              abel
            have hnorm_sc : ‖((L'⁻¹ : ℝ) : 𝕜) • (u (ψ k) + y)‖ = L'⁻¹ * ‖u (ψ k) + y‖ := by
              rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hL'_pos.le)]
            rw [Real.norm_eq_abs, ← hnorm_sc]
            refine (abs_norm_sub_norm_le _ _).trans ?_
            rw [hsub, norm_smul, RCLike.norm_ofReal]
          · have hzero : Tendsto (fun k ↦ |‖u (ψ k)‖⁻¹ - L'⁻¹| * ‖u (ψ k)‖) atTop
                (𝓝 (|L'⁻¹ - L'⁻¹| * L')) :=
              ((hψ_norm.inv₀ hL'_pos.ne').sub_const L'⁻¹).abs.mul hψ_norm
            simpa only [sub_self, abs_zero, zero_mul] using hzero
        have hscaled : Tendsto (fun k ↦ L'⁻¹ * ‖u (ψ k) + y‖) atTop (𝓝 (L'⁻¹ * M)) :=
          tendsto_const_nhds.mul hψ_add_norm
        simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hscaled
      obtain ⟨r, hr, hbound⟩ := HasUniformOpial.uniform_opial (𝕜 := 𝕜) (E := E) hz_pos
      have h1r : 1 + r ≤ L'⁻¹ * M := by
        simpa only [hvz_lim.liminf_eq] using hbound hv_norm hv_weak le_rfl
      have hLM : L' * (1 + r) ≤ M := by
        have hmul := mul_le_mul_of_nonneg_left h1r hL'_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hL'_pos.ne', one_mul] at hmul
      have hlt : L' < L' * (1 + r) := lt_mul_of_one_lt_right hL'_pos (by linarith)
      exact hL_le_L'.trans_lt (hlt.trans_le hLM)

/-- Every normed space over `ℝ` or `ℂ` with the uniform Opial property has the shifted Opial
property. -/
theorem HasUniformOpial.toHasOpialShifted [HasUniformOpial 𝕜 E] : HasOpialShifted 𝕜 E :=
  HasOpial.toHasOpialShifted

end UniformOpialToOpial

end NormedSpace

section IsometricInvariance

private lemma tendsto_weak_comp_linearIsometry {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F) {u : ℕ → E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E 0))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (f (u n))) atTop (𝓝 (toWeakSpace 𝕜 F 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro g
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_zero] using hu (g.comp f.toContinuousLinearMap)

private theorem hasOpial_of_linearIsometry {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F) (hf : Function.Injective f)
    [NormedSpace.HasOpial 𝕜 F] : NormedSpace.HasOpial 𝕜 E where
  liminf_lt_liminf_add u y hu hy := by
    have hlt := NormedSpace.HasOpial.liminf_lt_liminf_add
      (tendsto_weak_comp_linearIsometry f hu) (fun h0 ↦ hy (hf (h0.trans (map_zero f).symm)))
    simpa only [← map_add, f.norm_map] using hlt

private theorem hasUniformOpial_of_linearIsometry {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F)
    [NormedSpace.HasUniformOpial 𝕜 F] : NormedSpace.HasUniformOpial 𝕜 E where
  uniform_opial c hc := by
    obtain ⟨r, hr, h⟩ := NormedSpace.HasUniformOpial.uniform_opial (𝕜 := 𝕜) (E := F) hc
    refine ⟨r, hr, fun u y hu hu_weak hy ↦ ?_⟩
    have hbound := h (fun n ↦ (f.norm_map (u n)).trans (hu n))
      (tendsto_weak_comp_linearIsometry f hu_weak) (by rwa [f.norm_map])
    simpa only [← map_add, f.norm_map] using hbound

private theorem hasUniformOpialLiminf_of_linearIsometry {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F)
    [NormedSpace.HasUniformOpialLiminf 𝕜 F] : NormedSpace.HasUniformOpialLiminf 𝕜 E where
  uniform_opial c hc := by
    obtain ⟨r, hr, h⟩ := NormedSpace.HasUniformOpialLiminf.uniform_opial (𝕜 := 𝕜) (E := F) hc
    refine ⟨r, hr, fun u y hu_liminf hu_weak hy ↦ ?_⟩
    have hbound := h (by simpa only [f.norm_map] using hu_liminf)
      (tendsto_weak_comp_linearIsometry f hu_weak) (by rwa [f.norm_map])
    simpa only [← map_add, f.norm_map] using hbound

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every submodule of a space with Opial's property inherits Opial's property. -/
instance hasOpial [NormedSpace.HasOpial 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.HasOpial 𝕜 M :=
  hasOpial_of_linearIsometry M.subtypeₗᵢ Subtype.coe_injective

/-- Every submodule of a space with the uniform Opial property inherits the uniform Opial
property. -/
instance hasUniformOpial [NormedSpace.HasUniformOpial 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.HasUniformOpial 𝕜 M :=
  hasUniformOpial_of_linearIsometry M.subtypeₗᵢ

/-- Every submodule of a space with the liminf uniform Opial property inherits the liminf uniform
Opial property. -/
instance hasUniformOpialLiminf [NormedSpace.HasUniformOpialLiminf 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.HasUniformOpialLiminf 𝕜 M :=
  hasUniformOpialLiminf_of_linearIsometry M.subtypeₗᵢ

end Submodule

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Opial's property is invariant under `𝕜`-linear isometric equivalence. -/
theorem hasOpial_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasOpial 𝕜 E ↔ NormedSpace.HasOpial 𝕜 F :=
  ⟨fun _ ↦ hasOpial_of_linearIsometry e.symm.toLinearIsometry e.symm.injective,
    fun _ ↦ hasOpial_of_linearIsometry e.toLinearIsometry e.injective⟩

/-- The uniform Opial property is invariant under `𝕜`-linear isometric equivalence. -/
theorem hasUniformOpial_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasUniformOpial 𝕜 E ↔ NormedSpace.HasUniformOpial 𝕜 F :=
  ⟨fun _ ↦ hasUniformOpial_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ hasUniformOpial_of_linearIsometry e.toLinearIsometry⟩

/-- The liminf uniform Opial property is invariant under `𝕜`-linear isometric equivalence. -/
theorem hasUniformOpialLiminf_iff (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasUniformOpialLiminf 𝕜 E ↔ NormedSpace.HasUniformOpialLiminf 𝕜 F :=
  ⟨fun _ ↦ hasUniformOpialLiminf_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ hasUniformOpialLiminf_of_linearIsometry e.toLinearIsometry⟩

end LinearIsometryEquiv

end IsometricInvariance

namespace InnerProductSpace

/-- Every inner product space over `ℝ` or `ℂ` satisfies the liminf uniform Opial property with
explicit modulus `r = √(1 + c ^ 2) - 1`. -/
instance (priority := 100) toHasUniformOpialLiminf {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    NormedSpace.HasUniformOpialLiminf 𝕜 E where
  uniform_opial c hc := by
    refine ⟨Real.sqrt (1 + c ^ 2) - 1, ?_, fun u y hu_liminf hu_weak hy ↦ ?_⟩
    · have h1 : (1 : ℝ) ^ 2 < 1 + c ^ 2 := by nlinarith
      linarith [Real.lt_sqrt_of_sq_lt h1]
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
      have hun_le (n : ℕ) : ‖u n‖ ≤ C := hC (u n) (mem_range_self n)
      have hun_sq_le (n : ℕ) : ‖u n‖ ^ 2 ≤ max C 0 ^ 2 := by
        have h0 : ‖u n‖ ≤ max C 0 := (hun_le n).trans (le_max_left _ _)
        nlinarith [norm_nonneg (u n), le_max_right C (0 : ℝ)]
      have hinner_eval : Tendsto (fun n ↦ ⟪y, u n⟫_𝕜) atTop (𝓝 0) := by
        simpa only [coe_innerSL_apply, inner_zero_right] using
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu_weak (innerSL 𝕜 y)
      have hre_inner : Tendsto (fun n ↦ 2 * RCLike.re ⟪u n, y⟫_𝕜) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ 2 * RCLike.re ⟪y, u n⟫_𝕜) atTop (𝓝 (2 * RCLike.re (0 : 𝕜))) :=
          tendsto_const_nhds.mul ((RCLike.continuous_re.tendsto 0).comp hinner_eval)
        simpa only [map_zero, mul_zero, inner_re_symm] using h0
      let g : ℝ → ℝ := fun t ↦ max 0 t ^ 2
      have hg_mono : Monotone g := by
        intro a b hab
        dsimp only [g]
        have ha : 0 ≤ max 0 a := le_max_left _ _
        have hm : max 0 a ≤ max 0 b := max_le_max_left 0 hab
        nlinarith
      have hg_cont : Continuous g := (continuous_const.max continuous_id).pow 2
      have hu_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
        isCoboundedUnder_ge_of_le atTop hun_le
      have hu_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
        isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩
      have hL_nonneg : 0 ≤ liminf (fun n ↦ ‖u n‖) atTop := zero_le_one.trans hu_liminf
      have hlim_sq : liminf (fun n ↦ ‖u n‖ ^ 2) atTop = (liminf (fun n ↦ ‖u n‖) atTop) ^ 2 := by
        have hmap := hg_mono.map_liminf_of_continuousAt (fun n ↦ ‖u n‖)
          hg_cont.continuousAt hu_cobdd hu_bdd
        simpa only [g, Function.comp_def, max_eq_right (norm_nonneg _), max_eq_right hL_nonneg]
          using hmap.symm
      have h1_le_sq : 1 ≤ liminf (fun n ↦ ‖u n‖ ^ 2) atTop := by
        rw [hlim_sq]
        nlinarith
      have hsq_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖ ^ 2) :=
        isBoundedUnder_of ⟨max C 0 ^ 2, hun_sq_le⟩
      have hsq_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖ ^ 2) :=
        isBoundedUnder_of ⟨0, fun n ↦ sq_nonneg _⟩
      have hadd_le :
          liminf (fun n ↦ ‖u n‖ ^ 2) atTop + liminf (fun n ↦ 2 * RCLike.re ⟪u n, y⟫_𝕜) atTop ≤
            liminf (fun n ↦ ‖u n‖ ^ 2 + 2 * RCLike.re ⟪u n, y⟫_𝕜) atTop :=
        le_liminf_add hsq_bdd_below hsq_bdd_above hre_inner.isBoundedUnder_ge
          hre_inner.isCoboundedUnder_ge
      rw [hre_inner.liminf_eq, add_zero] at hadd_le
      have hadd_cobdd :
          IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖ ^ 2 + 2 * RCLike.re ⟪u n, y⟫_𝕜) := by
        refine isCoboundedUnder_ge_of_le atTop (x := max C 0 ^ 2 + 2 * C * ‖y‖) fun n ↦ ?_
        have h1 : ‖u n‖ ^ 2 ≤ max C 0 ^ 2 := hun_sq_le n
        have h2 : RCLike.re ⟪u n, y⟫_𝕜 ≤ C * ‖y‖ := by
          calc
            RCLike.re ⟪u n, y⟫_𝕜 ≤ ‖⟪u n, y⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖u n‖ * ‖y‖ := norm_inner_le_norm _ _
            _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (hun_le n) (norm_nonneg y)
        linarith
      have hadd_bdd :
          IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖ ^ 2 + 2 * RCLike.re ⟪u n, y⟫_𝕜) := by
        refine isBoundedUnder_of ⟨-(‖y‖ ^ 2), fun n ↦ ?_⟩
        linarith [sq_nonneg ‖u n + y‖, norm_add_sq (𝕜 := 𝕜) (u n) y]
      have hlim_sum_sq :
          1 + ‖y‖ ^ 2 ≤ liminf (fun n ↦ ‖u n + y‖ ^ 2) atTop := by
        have hconst := liminf_add_const atTop (fun n ↦ ‖u n‖ ^ 2 + 2 * RCLike.re ⟪u n, y⟫_𝕜)
          (‖y‖ ^ 2) hadd_cobdd hadd_bdd
        have hrewrite : (fun n ↦ ‖u n‖ ^ 2 + 2 * RCLike.re ⟪u n, y⟫_𝕜 + ‖y‖ ^ 2) =
            (fun n ↦ ‖u n + y‖ ^ 2) := by
          ext n
          exact (norm_add_sq (𝕜 := 𝕜) (u n) y).symm
        rw [hrewrite] at hconst
        linarith
      have hsum_sq_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + y‖ ^ 2) := by
        refine isCoboundedUnder_ge_of_le atTop (x := (max C 0 + ‖y‖) ^ 2) fun n ↦ ?_
        have htri : ‖u n + y‖ ≤ max C 0 + ‖y‖ :=
          (norm_add_le (u n) y).trans (add_le_add ((hun_le n).trans (le_max_left _ _)) le_rfl)
        have h0 : 0 ≤ max C 0 + ‖y‖ := add_nonneg (le_max_right _ _) (norm_nonneg y)
        nlinarith [norm_nonneg (u n + y)]
      have hsum_sq_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + y‖ ^ 2) :=
        isBoundedUnder_of ⟨0, fun n ↦ sq_nonneg _⟩
      have hsqrt_map :
          Real.sqrt (liminf (fun n ↦ ‖u n + y‖ ^ 2) atTop) =
            liminf (fun n ↦ ‖u n + y‖) atTop := by
        have hsqrt_mono : Monotone Real.sqrt := fun _ _ h ↦ Real.sqrt_le_sqrt h
        have hmap := hsqrt_mono.map_liminf_of_continuousAt (fun n ↦ ‖u n + y‖ ^ 2)
          Real.continuous_sqrt.continuousAt hsum_sq_cobdd hsum_sq_bdd
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hmap
      have hsqrt_le : Real.sqrt (1 + c ^ 2) ≤ liminf (fun n ↦ ‖u n + y‖) atTop := by
        rw [← hsqrt_map]
        refine Real.sqrt_le_sqrt (le_trans ?_ hlim_sum_sq)
        nlinarith
      linarith

end InnerProductSpace

namespace NormedSpace

/-- Every proper (in particular, finite-dimensional) normed space over `ℝ` or `ℂ` satisfies
`HasUniformOpialLiminf` vacuously, because every weakly null sequence is norm bounded inside a
compact ball and hence converges in norm to `0`. -/
theorem hasUniformOpialLiminf_of_properSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [ProperSpace E] : HasUniformOpialLiminf 𝕜 E where
  uniform_opial _ _ := by
    refine ⟨1, zero_lt_one, fun u _ hu_liminf hu_weak _ ↦ ?_⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
    have hu_mem : ∀ᶠ n in atTop, u n ∈ closedBall (0 : E) C :=
      Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.2 (hC (u n) (mem_range_self n))
    have hu_norm0 : Tendsto u atTop (𝓝 0) :=
      TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : E) C)
        hu_mem hu_weak
    have hlim0 : liminf (fun n ↦ ‖u n‖) atTop = 0 := by
      simpa only [norm_zero] using hu_norm0.norm.liminf_eq
    linarith

/-- Positive non-vacuity witness on `ℝ`: the real line has Opial's property over `ℝ`. -/
theorem hasOpial_real : HasOpial ℝ ℝ :=
  inferInstance

/-- Positive non-vacuity witness on `ℝ`: the real line has the uniform Opial property over `ℝ`. -/
theorem hasUniformOpial_real : HasUniformOpial ℝ ℝ :=
  inferInstance

/-- Positive non-vacuity witness on `ℝ`: the real line has the liminf uniform Opial property
over `ℝ`. -/
theorem hasUniformOpialLiminf_real : HasUniformOpialLiminf ℝ ℝ :=
  inferInstance

/-- **Failure of Opial's property on `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm**: the sequence
`u n = (eₙ, 0)` converges weakly to `0` and has `‖u n‖ = 1` for all `n`, yet adding `y = (0, 1)`
gives `‖u n + y‖ = max ‖eₙ‖ 1 = 1` for every `n`, so `liminf ‖u n‖ = 1 = liminf ‖u n + y‖`. -/
theorem not_hasOpial_lp_two_prod_real :
    ¬ HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) := by
  intro hop
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 × ℝ := fun n ↦ (lp.single 2 n (1 : ℝ), (0 : ℝ))
  let y : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ := (0, 1)
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro F
    let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      F.comp (ContinuousLinearMap.inl ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
    have hsumm : Summable (fun n : ℕ ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) := by
      refine summable_of_sum_le (c := ‖g‖ ^ (2 : ℝ)) (fun n ↦ by positivity) (fun s ↦ ?_)
      simpa using g.sum_norm_lp_single_rpow_le (p := 2) (by simp) s
    have hsq0 : Tendsto (fun n ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hg0 : Tendsto (fun n ↦ g (lp.single 2 n (1 : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n ↦ ?_
      rw [Function.comp_apply, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
    simpa only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, u, map_zero]
      using hg0
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 : (y.2 : ℝ) = 0 := congrArg Prod.snd h
    simp [y] at h0
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    simp [u, Prod.norm_def]
  have huy_norm (n : ℕ) : ‖u n + y‖ = 1 := by
    have hadd : u n + y = (lp.single 2 n (1 : ℝ), (1 : ℝ)) := by
      ext <;> simp [u, y]
    rw [hadd, Prod.norm_def]
    simp
  have hlt := hop.liminf_lt_liminf_add hu_weak hy_ne
  simp only [hu_norm, huy_norm, liminf_const] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- **Failure of the uniform Opial property on `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm**. -/
theorem not_hasUniformOpial_lp_two_prod_real :
    ¬ HasUniformOpial ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) :=
  fun h ↦ not_hasOpial_lp_two_prod_real h.toHasOpial

end NormedSpace
