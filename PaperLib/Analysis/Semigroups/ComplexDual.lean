module

public import PaperLib.Analysis.OperatorSemigroup.SunDual
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Complex Dual Semigroups and Complex Resolvent Duality

For a complex-linear strongly continuous semigroup `S` on a reflexive complex normed space `X`,
the real strong dual `StrongDual ℝ X` is isometrically isomorphic over `ℝ` to the complex strong
dual `StrongDual ℂ X` via `StrongDual.extendRCLikeₗᵢ`. Descending reflexivity from `ℂ` to `ℝ`
allows transporting Phillips' reflexive dual semigroup `S.dualSemigroup` along
`StrongDual.extendRCLikeₗᵢ` to obtain the **complex dual semigroup** `S.complexDualSemigroup` on
`StrongDual ℂ X`.

Because `S` commutes with complex scalars, the transported semigroup acts simply by complex
precomposition: `(S.complexDualSemigroup hS hrefl t) φ x = φ (S t x)`, preserving operator norms,
complex linearity, and every exponential growth bound `(ω, M)`. Moreover, for every `z : ℂ` in the
complex resolvent set `LinearPMap.continuousResolventSet (S.complexGenerator hS)`, the
precomposition operator
`ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z)` is the exact
two-sided resolvent inverse of `z • I - (S.complexDualSemigroup hS hrefl).complexGenerator` on
`StrongDual ℂ X`, yielding full equality of complex resolvent sets, resolvent norms, and spectra
by biduality.

All results are proved under standard Lean axioms.

## Main declarations

* `NormedSpace.surjective_inclusionInDoubleDual_real_of_complex`:
  reflexivity over `ℂ` implies reflexivity over `ℝ`.
* `StronglyContinuousSemigroup.complexDualSemigroup`: complex dual strongly continuous
  semigroup on `StrongDual ℂ X`.
* `StronglyContinuousSemigroup.complexDualSemigroup_def`, `complexDualSemigroup_apply`,
  `complexDualSemigroup_apply_eq_precomp`, `isComplexLinear_complexDualSemigroup`,
  `complexLinearOperator_complexDualSemigroup`, `complexDualSemigroup_realOperator_apply`,
  `norm_complexDualSemigroup`, `norm_complexLinearOperator_complexDualSemigroup`,
  `HasGrowthBound.complexDualSemigroup`:
  definitional, pointwise, complex-linear, norm-isometric, and growth-bound API.
* `StronglyContinuousSemigroup.isResolventAt_complexDualSemigroup_precomp_resolvent`,
  `mem_resolventSet_complexDualSemigroup_of_mem`, `mem_resolventSet_complexDualSemigroup_iff`,
  `resolvent_complexDualSemigroup_eq_precomp`, `norm_resolvent_complexDualSemigroup_eq`,
  `spectrum_complexDualSemigroup_eq`: full complex-resolvent and spectral duality on
  `continuousResolventSet`.

## References

* L. Arnold, C. Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on
  $L^p$ and $\mathcal{C}(K)$*, arXiv:2207.08443 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

/-! ### 1. Real reflexivity from complex reflexivity -/

namespace NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Reflexivity of a complex normed space `X` over `ℂ` descends to reflexivity of its underlying
real normed space over `ℝ`. -/
theorem surjective_inclusionInDoubleDual_real_of_complex
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  intro Φ
  let e : StrongDual ℝ X ≃L[ℝ] StrongDual ℂ X :=
    StrongDual.extendRCLikeₗᵢ.toContinuousLinearEquiv
  let Φ₀ : StrongDual ℝ (StrongDual ℂ X) := Φ.comp e.symm.toContinuousLinearMap
  obtain ⟨x, hx⟩ := hrefl (StrongDual.extendRCLike (𝕜 := ℂ) Φ₀)
  refine ⟨x, ContinuousLinearMap.ext fun ψ ↦ ?_⟩
  have h1 : RCLike.re ((e ψ) x) =
      RCLike.re (StrongDual.extendRCLike (𝕜 := ℂ) Φ₀ (e ψ)) := by
    simpa [NormedSpace.dual_def] using
      congrArg (RCLike.re (K := ℂ)) (DFunLike.congr_fun hx (e ψ))
  have hL : RCLike.re ((e ψ) x) = ψ x := by
    simp [e, StrongDual.extendRCLikeL_apply]
  have hR : RCLike.re (StrongDual.extendRCLike (𝕜 := ℂ) Φ₀ (e ψ)) = Φ ψ := by
    rw [StrongDual.re_extendRCLike_apply]
    simp [Φ₀]
  exact hL.symm.trans (h1.trans hR)

end NormedSpace

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ### 2. The complex dual semigroup and its basic properties -/

private theorem extendRCLike_adjointOp_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ≥0) (φ : StrongDual ℂ X) (x : X) :
    (StrongDual.extendRCLikeₗᵢ.toContinuousLinearEquiv
      (S.adjointOp t (StrongDual.extendRCLikeₗᵢ.toContinuousLinearEquiv.symm φ))) x =
      φ (S t x) := by
  simp only [StrongDual.toContinuousLinearEquiv_extendRCLikeₗᵢ, StrongDual.extendRCLikeL_apply,
    StrongDual.extendRCLike_apply, S.adjointOp_apply_apply]
  have hre : ∀ y : X, (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := X)).symm φ y =
      Complex.re (φ y) := fun y ↦ rfl
  rw [hre, hre, show (RCLike.I : ℂ) = Complex.I from rfl, hS.map_smul t Complex.I x, map_smul]
  apply Complex.ext <;> simp

/-- The **complex dual semigroup** on `StrongDual ℂ X` associated with a complex-linear strongly
continuous semigroup `S` on a reflexive complex normed space `X`, acting by precomposition with
`S.complexLinearOperator hS t` and proved strongly continuous via similarity transport of
`S.dualSemigroup` along `StrongDual.extendRCLikeₗᵢ`. -/
def complexDualSemigroup (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    StronglyContinuousSemigroup (StrongDual ℂ X) where
  toFun t := (ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)).restrictScalars ℝ
  map_zero' := by
    ext φ x
    simp
  map_add' s t := by
    ext φ x
    rw [add_comm s t]
    simp
  continuousAt_zero' φ := by
    let T : StronglyContinuousSemigroup (StrongDual ℂ X) :=
      (S.dualSemigroup
        (NormedSpace.surjective_inclusionInDoubleDual_real_of_complex hrefl)).similar
        (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := X)).toContinuousLinearEquiv
    have hT : (fun t : ℝ≥0 ↦
        (ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)).restrictScalars ℝ φ) =
        fun t : ℝ≥0 ↦ T t φ := by
      ext t x
      simp only [T, similar_apply_apply, dualSemigroup_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, complexLinearOperator_apply]
      exact (extendRCLike_adjointOp_apply S hS t φ x).symm
    rw [hT]
    exact T.continuousAt_zero φ

/-- Operator-level identification of `S.complexDualSemigroup hS hrefl t` as the real restriction
of complex dual precomposition by `S.complexLinearOperator hS t`. -/
theorem complexDualSemigroup_apply_eq_precomp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ≥0) :
    S.complexDualSemigroup hS hrefl t =
      (ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)).restrictScalars ℝ := by
  rw [complexDualSemigroup]; rfl

/-- Pointwise evaluation of the complex dual semigroup:
`(S.complexDualSemigroup hS hrefl t φ) x = φ (S t x)`. -/
@[simp, grind =]
theorem complexDualSemigroup_apply (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (t : ℝ≥0) (φ : StrongDual ℂ X) (x : X) :
    S.complexDualSemigroup hS hrefl t φ x = φ (S t x) := by
  rw [complexDualSemigroup_apply_eq_precomp]
  simp [ContinuousLinearMap.precomp_apply]

/-- Definitional characterization of `S.complexDualSemigroup hS hrefl` as the similarity
transport of `S.dualSemigroup` along `StrongDual.extendRCLikeₗᵢ`. -/
theorem complexDualSemigroup_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    S.complexDualSemigroup hS hrefl =
      (S.dualSemigroup
        (NormedSpace.surjective_inclusionInDoubleDual_real_of_complex hrefl)).similar
        StrongDual.extendRCLikeₗᵢ.toContinuousLinearEquiv := by
  refine ext fun t ↦ ContinuousLinearMap.ext fun φ ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [complexDualSemigroup_apply, similar_apply_apply, dualSemigroup_apply]
  exact (extendRCLike_adjointOp_apply S hS t φ x).symm

/-- Every operator of `S.complexDualSemigroup hS hrefl` is complex linear. -/
theorem isComplexLinear_complexDualSemigroup (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (S.complexDualSemigroup hS hrefl).IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z φ
  ext x
  simp

/-- The bundled complex-linear operator of `S.complexDualSemigroup hS hrefl` at time `t` is
`ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t)`. -/
@[simp]
theorem complexLinearOperator_complexDualSemigroup (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ≥0) :
    (S.complexDualSemigroup hS hrefl).complexLinearOperator
        (S.isComplexLinear_complexDualSemigroup hS hrefl) t =
      ContinuousLinearMap.precomp ℂ (S.complexLinearOperator hS t) := by
  ext φ x
  simp [ContinuousLinearMap.precomp_apply]

/-- Pointwise evaluation of the real-time operator
`(S.complexDualSemigroup hS hrefl).realOperator` at any `t : ℝ`. -/
@[simp]
theorem complexDualSemigroup_realOperator_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (t : ℝ) (φ : StrongDual ℂ X) (x : X) :
    (S.complexDualSemigroup hS hrefl).realOperator t φ x = φ (S.realOperator t x) := by
  rw [realOperator_def, complexDualSemigroup_apply, realOperator_def]

/-- Operator-norm isometry of `S.complexDualSemigroup`:
`‖S.complexDualSemigroup hS hrefl t‖ = ‖S t‖`. -/
theorem norm_complexDualSemigroup (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ≥0) :
    ‖S.complexDualSemigroup hS hrefl t‖ = ‖S t‖ := by
  rw [S.complexDualSemigroup_apply_eq_precomp hS hrefl t,
    ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_precomp,
    ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
    S.complexLinearOperator_restrictScalars hS t]

/-- Complex-operator-norm isometry of `S.complexDualSemigroup`. -/
theorem norm_complexLinearOperator_complexDualSemigroup (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (t : ℝ≥0) :
    ‖(S.complexDualSemigroup hS hrefl).complexLinearOperator
        (S.isComplexLinear_complexDualSemigroup hS hrefl) t‖ =
      ‖S.complexLinearOperator hS t‖ := by
  rw [complexLinearOperator_complexDualSemigroup, ContinuousLinearMap.norm_precomp]

/-- Every exponential growth bound `(ω, M)` of `S` transfers unchanged to
`S.complexDualSemigroup hS hrefl`. -/
theorem HasGrowthBound.complexDualSemigroup {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (S.complexDualSemigroup hS hrefl).HasGrowthBound ω M :=
  hasGrowthBound_of_bound hb.one_le fun t ht ↦ by
    rw [realOperator_def, norm_complexDualSemigroup, ← S.realOperator_def]
    exact hb.bound t ht

/-! ### 3. Full complex-resolvent duality on `continuousResolventSet` -/

private theorem realOperator_resolvent_comm_aux (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ}
    (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (t : ℝ) (x : X) :
    S.realOperator t (LinearPMap.resolvent (S.complexGenerator hS) z x) =
      LinearPMap.resolvent (S.complexGenerator hS) z (S.realOperator t x) := by
  let G := S.complexGenerator hS
  let R := LinearPMap.resolvent G z
  let u : G.domain := ⟨R x, LinearPMap.resolvent_mem_domain hz x⟩
  obtain ⟨hmem, hgen⟩ := S.complexGenerator_commute hS (S.complexLinearOperator hS t.toNNReal)
    (fun s y ↦ by simp only [S.complexLinearOperator_apply hS, ← S.map_add_apply, add_comm]) u
  have heq : S.realOperator t (u : X) = S.complexLinearOperator hS t.toNNReal (u : X) := by
    simp [S.realOperator_def]
  have hmem' : S.realOperator t (u : X) ∈ G.domain := heq ▸ hmem
  have hsub_eq : (⟨S.realOperator t (u : X), hmem'⟩ : G.domain) =
      ⟨S.complexLinearOperator hS t.toNNReal (u : X), hmem⟩ := Subtype.ext heq
  have h1 : z • S.realOperator t (u : X) - G ⟨S.realOperator t (u : X), hmem'⟩ =
      S.realOperator t x := by
    calc z • S.realOperator t (u : X) - G ⟨S.realOperator t (u : X), hmem'⟩
        = S.complexLinearOperator hS t.toNNReal (z • (u : X) - G u) := by
          rw [map_sub, map_smul, ← heq, hsub_eq, hgen]
      _ = S.realOperator t x := by
          rw [LinearPMap.smul_sub_apply_resolvent hz x]
          simp [S.realOperator_def]
  have h2 := LinearPMap.resolvent_smul_sub_apply hz ⟨S.realOperator t (u : X), hmem'⟩
  rw [h1] at h2
  exact h2.symm

private theorem complexDualSemigroup_realOperator_sub_eq_integral
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {z : ℂ} (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS))
    (φ : StrongDual ℂ X) {t : ℝ} (ht : 0 ≤ t) :
    (S.complexDualSemigroup hS hrefl).realOperator t
        (ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z) φ) -
      ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z) φ =
      ∫ s in (0 : ℝ)..t,
        (S.complexDualSemigroup hS hrefl).realOperator s
          (z • ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z) φ -
            φ) := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  let G := S.complexGenerator hS
  let R := LinearPMap.resolvent G z
  let Rstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ R
  let Sstar := S.complexDualSemigroup hS hrefl
  let ψ : StrongDual ℂ X := z • Rstar φ - φ
  have hint_star : IntervalIntegrable (fun s : ℝ ↦ Sstar.realOperator s ψ) volume 0 t :=
    (Sstar.continuous_realOperator_apply ψ).intervalIntegrable 0 t
  ext x
  have hev : (∫ s in (0 : ℝ)..t, Sstar.realOperator s ψ) x =
      ∫ s in (0 : ℝ)..t, Sstar.realOperator s ψ x := by
    let ev : StrongDual ℂ X →L[ℝ] ℂ :=
      (NormedSpace.inclusionInDoubleDual ℂ X x).restrictScalars ℝ
    simpa [ev, NormedSpace.dual_def] using (ev.intervalIntegral_comp_comm hint_star).symm
  rw [hev]
  have hRx_dom : R x ∈ S.domain :=
    (S.mem_complexDomain_iff hS _).mp (S.complexGenerator_domain hS ▸
      LinearPMap.resolvent_mem_domain hz x)
  have hgen_Rx : S.generator ⟨R x, by rw [S.generator_domain]; exact hRx_dom⟩ = z • R x - x := by
    rw [← S.complexGenerator_apply hS ⟨R x, S.complexGenerator_domain hS ▸
      LinearPMap.resolvent_mem_domain hz x⟩]
    exact LinearPMap.apply_resolvent hz x
  have hftc : S.realOperator t (R x) - R x =
      ∫ s in (0 : ℝ)..t, S.realOperator s (z • R x - x) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ S.realOperator s (R x)) (Set.Icc 0 t) :=
      (S.realOperator_continuousOn_Ici (R x)).mono Set.Icc_subset_Ici_self
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u (R x))
          (S.realOperator s (z • R x - x)) (Set.Ioi s) s := fun s hs ↦ by
      rw [← hgen_Rx]
      exact (S.realOperator_hasDerivWithinAt_map_generator ⟨R x, hRx_dom⟩ hs.1.le).mono
        Set.Ioi_subset_Ici_self
    have hint_orb : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s (z • R x - x)) volume 0 t :=
      (S.continuous_realOperator_apply (z • R x - x)).intervalIntegrable 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint_orb
    simpa only [S.realOperator_zero_apply] using h.symm
  have hφ_int : φ (S.realOperator t (R x) - R x) =
      ∫ s in (0 : ℝ)..t, φ (S.realOperator s (z • R x - x)) := by
    rw [hftc]
    have hint_orb : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s (z • R x - x)) volume 0 t :=
      (S.continuous_realOperator_apply (z • R x - x)).intervalIntegrable 0 t
    exact ((φ.restrictScalars ℝ).intervalIntegral_comp_comm hint_orb).symm
  have hLHS :
      (Sstar.realOperator t (Rstar φ) - Rstar φ) x = φ (S.realOperator t (R x) - R x) := by
    change Sstar.realOperator t (Rstar φ) x - Rstar φ x = φ (S.realOperator t (R x) - R x)
    rw [S.complexDualSemigroup_realOperator_apply hS hrefl t (Rstar φ) x]
    dsimp only [Rstar]
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [S.realOperator_resolvent_comm_aux hS hz t x]
  rw [hLHS, hφ_int]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [S.complexDualSemigroup_realOperator_apply hS hrefl s ψ x, map_sub,
    hS.realOperator_map_smul s z (R x), map_sub, map_smul,
    S.realOperator_resolvent_comm_aux hS hz s x]
  dsimp only [ψ, Rstar, R, G]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- For every `z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)`, the precomposition
`ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z)` is a two-sided
resolvent inverse of `(S.complexDualSemigroup hS hrefl).complexGenerator` at `z`. -/
theorem isResolventAt_complexDualSemigroup_precomp_resolvent
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {z : ℂ}
    (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    LinearPMap.IsResolventAt
      ((S.complexDualSemigroup hS hrefl).complexGenerator
        (S.isComplexLinear_complexDualSemigroup hS hrefl))
      z (ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z)) := by
  let Sstar := S.complexDualSemigroup hS hrefl
  let hSstar := S.isComplexLinear_complexDualSemigroup hS hrefl
  let G := S.complexGenerator hS
  let Gstar := Sstar.complexGenerator hSstar
  let R := LinearPMap.resolvent G z
  let Rstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ R
  have htend (φ : StrongDual ℂ X) :
      Tendsto (fun t : ℝ ↦ (1 / t) • (Sstar.realOperator t (Rstar φ) - Rstar φ))
        (𝓝[>] (0 : ℝ)) (𝓝 (z • Rstar φ - φ)) := by
    have havg := Sstar.tendsto_average_orbit_zero (z • Rstar φ - φ)
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← intervalIntegral.integral_of_le ht.le,
      ← S.complexDualSemigroup_realOperator_sub_eq_integral hS hrefl hz φ ht.le]
  have hmem (φ : StrongDual ℂ X) : Rstar φ ∈ Gstar.domain := by
    rw [complexGenerator_domain, mem_complexDomain_iff]
    exact (Sstar.mem_domain_iff_tendsto (Rstar φ)).mpr ⟨z • Rstar φ - φ, htend φ⟩
  refine ⟨hmem, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hGφ : Gstar ⟨Rstar φ, hmem φ⟩ = z • Rstar φ - φ := by
      rw [complexGenerator_apply]
      exact Sstar.generator_eq_of_tendsto
        ((Sstar.mem_complexDomain_iff hSstar _).mp
          (Sstar.complexGenerator_domain hSstar ▸ hmem φ))
        (htend φ)
    rw [hGφ]
    abel
  · ext x
    have hRx_mem : R x ∈ G.domain := LinearPMap.resolvent_mem_domain hz x
    have hRx_real : R x ∈ S.domain :=
      (S.mem_complexDomain_iff hS _).mp (S.complexGenerator_domain hS ▸ hRx_mem)
    have hφ_real : (φ : StrongDual ℂ X) ∈ Sstar.domain :=
      (Sstar.mem_complexDomain_iff hSstar _).mp
        (Sstar.complexGenerator_domain hSstar ▸ φ.property)
    have hlim₁ : Tendsto
        (fun t : ℝ ↦ ((1 / t) • (Sstar.realOperator t (φ : StrongDual ℂ X) -
          (φ : StrongDual ℂ X))) (R x))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Gstar φ) (R x))) := by
      have hev : Continuous (fun ψ : StrongDual ℂ X ↦ ψ (R x)) :=
        (NormedSpace.inclusionInDoubleDual ℂ X (R x)).continuous
      have hgen := (hev.continuousAt.tendsto).comp (Sstar.generator_tendsto ⟨φ.val, hφ_real⟩)
      have heq_gen : Sstar.generator ⟨(φ : StrongDual ℂ X),
          by rw [Sstar.generator_domain]; exact hφ_real⟩ = Gstar φ :=
        (Sstar.complexGenerator_apply hSstar φ).symm
      rw [heq_gen] at hgen
      simpa only [Function.comp_def] using hgen
    have hlim₂ : Tendsto
        (fun t : ℝ ↦ (φ : StrongDual ℂ X) ((1 / t) • (S.realOperator t (R x) - R x)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((φ : StrongDual ℂ X) (G ⟨R x, hRx_mem⟩))) := by
      have hgen := ((φ : StrongDual ℂ X).continuous.continuousAt.tendsto).comp
        (S.generator_tendsto ⟨R x, hRx_real⟩)
      have heq_gen : S.generator ⟨R x, by rw [S.generator_domain]; exact hRx_real⟩ =
          G ⟨R x, hRx_mem⟩ :=
        (S.complexGenerator_apply hS ⟨R x, hRx_mem⟩).symm
      rw [heq_gen] at hgen
      simpa only [Function.comp_def] using hgen
    have hfun_eq :
        (fun t : ℝ ↦ ((1 / t) • (Sstar.realOperator t (φ : StrongDual ℂ X) -
          (φ : StrongDual ℂ X))) (R x)) =
        (fun t : ℝ ↦ (φ : StrongDual ℂ X) ((1 / t) • (S.realOperator t (R x) - R x))) := by
      ext t
      change (1 / t) • (Sstar.realOperator t (φ : StrongDual ℂ X) (R x) -
        (φ : StrongDual ℂ X) (R x)) =
        (φ : StrongDual ℂ X) ((1 / t) • (S.realOperator t (R x) - R x))
      rw [S.complexDualSemigroup_realOperator_apply hS hrefl t (φ : StrongDual ℂ X) (R x),
        ← map_sub, ← ContinuousLinearMap.map_smul_of_tower]
    rw [hfun_eq] at hlim₁
    have hG_Rx : (Gstar φ) (R x) = (φ : StrongDual ℂ X) (G ⟨R x, hRx_mem⟩) :=
      tendsto_nhds_unique hlim₁ hlim₂
    change (z • (φ : StrongDual ℂ X) - Gstar φ) (R x) = (φ : StrongDual ℂ X) x
    rw [sub_apply, smul_apply, hG_Rx, LinearPMap.apply_resolvent hz x, map_sub, map_smul,
      smul_eq_mul]
    ring

/-- Complex resolvent membership transfers from `S.complexGenerator` to
`(S.complexDualSemigroup hS hrefl).complexGenerator` on all of `continuousResolventSet`. -/
theorem mem_resolventSet_complexDualSemigroup_of_mem (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {z : ℂ}
    (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    z ∈ LinearPMap.continuousResolventSet
      ((S.complexDualSemigroup hS hrefl).complexGenerator
        (S.isComplexLinear_complexDualSemigroup hS hrefl)) :=
  (S.isResolventAt_complexDualSemigroup_precomp_resolvent hS hrefl hz).mem_continuousResolventSet

/-- On all of `LinearPMap.continuousResolventSet (S.complexGenerator hS)`, the complex resolvent
of the complex dual semigroup is the complex dual transpose `ContinuousLinearMap.precomp ℂ` of the
original resolvent. -/
theorem resolvent_complexDualSemigroup_eq_precomp (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {z : ℂ}
    (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    LinearPMap.resolvent
        ((S.complexDualSemigroup hS hrefl).complexGenerator
          (S.isComplexLinear_complexDualSemigroup hS hrefl)) z =
      ContinuousLinearMap.precomp ℂ (LinearPMap.resolvent (S.complexGenerator hS) z) :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (S.isResolventAt_complexDualSemigroup_precomp_resolvent hS hrefl hz)

/-- For every `z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)`, the resolvent of
`(S.complexDualSemigroup hS hrefl).complexGenerator` has the same operator norm as the resolvent
of `S.complexGenerator hS`. -/
theorem norm_resolvent_complexDualSemigroup_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {z : ℂ}
    (hz : z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS)) :
    ‖LinearPMap.resolvent
        ((S.complexDualSemigroup hS hrefl).complexGenerator
          (S.isComplexLinear_complexDualSemigroup hS hrefl)) z‖ =
      ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ := by
  rw [S.resolvent_complexDualSemigroup_eq_precomp hS hrefl hz,
    ContinuousLinearMap.norm_precomp]

/-- Full complex resolvent set invariance for the complex dual semigroup on a reflexive complex
normed space: `z ∈ ρ(A*)` if and only if `z ∈ ρ(A)`. -/
theorem mem_resolventSet_complexDualSemigroup_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (z : ℂ) :
    z ∈ LinearPMap.continuousResolventSet
        ((S.complexDualSemigroup hS hrefl).complexGenerator
          (S.isComplexLinear_complexDualSemigroup hS hrefl)) ↔
      z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ S.mem_resolventSet_complexDualSemigroup_of_mem hS hrefl hz⟩
  let hreflDual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ X)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  let Sstar := S.complexDualSemigroup hS hrefl
  let hSstar := S.isComplexLinear_complexDualSemigroup hS hrefl
  let Sdd := Sstar.complexDualSemigroup hSstar hreflDual
  let hSdd := Sstar.isComplexLinear_complexDualSemigroup hSstar hreflDual
  have hzdd : z ∈ LinearPMap.continuousResolventSet (Sdd.complexGenerator hSdd) :=
    Sstar.mem_resolventSet_complexDualSemigroup_of_mem hSstar hreflDual hz
  let J : X ≃L[ℂ] StrongDual ℂ (StrongDual ℂ X) :=
    (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ)
      hrefl).toContinuousLinearEquiv
  have hJ_real (t : ℝ) (x : X) : Sdd.realOperator t (J x) = J (S.realOperator t x) := by
    ext φ
    change Sdd.realOperator t (J x) φ = (J (S.realOperator t x)) φ
    rw [Sstar.complexDualSemigroup_realOperator_apply hSstar hreflDual t (J x) φ]
    change (J x) (Sstar.realOperator t φ) = φ (S.realOperator t x)
    have hJx : ∀ ψ : StrongDual ℂ X, (J x) ψ = ψ x := fun ψ ↦ rfl
    rw [hJx, S.complexDualSemigroup_realOperator_apply hS hrefl t φ x]
  have hquot (t : ℝ) (x : X) :
      (1 / t) • (Sdd.realOperator t (J x) - J x) = J ((1 / t) • (S.realOperator t x - x)) := by
    rw [hJ_real t x, ← J.map_sub]
    exact (ContinuousLinearMap.map_smul_of_tower
      (J : X →L[ℂ] StrongDual ℂ (StrongDual ℂ X)) (1 / t) (S.realOperator t x - x)).symm
  have hdom (x : X) :
      x ∈ (S.complexGenerator hS).domain ↔ J x ∈ (Sdd.complexGenerator hSdd).domain := by
    rw [complexGenerator_domain, mem_complexDomain_iff, complexGenerator_domain,
      mem_complexDomain_iff, S.mem_domain_iff_tendsto, Sdd.mem_domain_iff_tendsto]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      refine ⟨J y, ?_⟩
      refine ((J.continuous.tendsto y).comp hy).congr' (Eventually.of_forall fun t ↦ ?_)
      exact (hquot t x).symm
    · rintro ⟨w, hw⟩
      refine ⟨J.symm w, ?_⟩
      refine ((J.symm.continuous.tendsto w).comp hw).congr' (Eventually.of_forall fun t ↦ ?_)
      simp only [Function.comp_apply, hquot t x, J.symm_apply_apply]
  have hinter (x : X) (hx : x ∈ (S.complexGenerator hS).domain) :
      J (S.complexGenerator hS ⟨x, hx⟩) =
        Sdd.complexGenerator hSdd ⟨J x, (hdom x).mp hx⟩ := by
    have hx_real : x ∈ S.domain :=
      (S.mem_complexDomain_iff hS x).mp (S.complexGenerator_domain hS ▸ hx)
    have hJx_real : J x ∈ Sdd.domain :=
      (Sdd.mem_complexDomain_iff hSdd (J x)).mp
        (Sdd.complexGenerator_domain hSdd ▸ (hdom x).mp hx)
    have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (Sdd.realOperator t (J x) - J x))
        (𝓝[>] (0 : ℝ)) (𝓝 (J (S.complexGenerator hS ⟨x, hx⟩))) := by
      have h := (J.continuous.tendsto _).comp (S.generator_tendsto ⟨x, hx_real⟩)
      rw [← S.complexGenerator_apply hS ⟨x, hx⟩] at h
      refine h.congr' (Eventually.of_forall fun t ↦ ?_)
      exact (hquot t x).symm
    rw [Sdd.complexGenerator_apply hSdd]
    exact (Sdd.generator_eq_of_tendsto hJx_real htend).symm
  let Rdd := LinearPMap.resolvent (Sdd.complexGenerator hSdd) z
  let R : X →L[ℂ] X :=
    J.symm.toContinuousLinearMap ∘L Rdd ∘L J.toContinuousLinearMap
  rw [LinearPMap.mem_continuousResolventSet_iff]
  refine ⟨R, ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [hdom (R y)]
    have hR : J (R y) = Rdd (J y) := by simp [R]
    rw [hR]
    exact LinearPMap.resolvent_mem_domain hzdd (J y)
  · apply J.injective
    have hmem_Ry : R y ∈ (S.complexGenerator hS).domain := by
      rw [hdom (R y)]
      have hR : J (R y) = Rdd (J y) := by simp [R]
      rw [hR]
      exact LinearPMap.resolvent_mem_domain hzdd (J y)
    have hR : J (R y) = Rdd (J y) := by simp [R]
    rw [map_sub, map_smul, hinter (R y) hmem_Ry]
    have hsub_eq : (⟨J (R y), (hdom (R y)).mp hmem_Ry⟩ : (Sdd.complexGenerator hSdd).domain) =
        ⟨Rdd (J y), LinearPMap.resolvent_mem_domain hzdd (J y)⟩ := Subtype.ext hR
    have hcong := congrArg
      (fun p : (Sdd.complexGenerator hSdd).domain ↦
        z • (p : StrongDual ℂ (StrongDual ℂ X)) - Sdd.complexGenerator hSdd p) hsub_eq
    exact hcong.trans (LinearPMap.smul_sub_apply_resolvent hzdd (J y))
  · have hJx_mem : J x ∈ (Sdd.complexGenerator hSdd).domain := (hdom x.val).mp x.property
    have hR_eq : R (z • (x : X) - S.complexGenerator hS x) =
        J.symm (Rdd (J (z • (x : X) - S.complexGenerator hS x))) := by simp [R]
    rw [hR_eq, map_sub, map_smul, hinter x.val x.property]
    change J.symm (Rdd (z • (⟨J x.val, hJx_mem⟩ : (Sdd.complexGenerator hSdd).domain).val -
      Sdd.complexGenerator hSdd ⟨J x.val, hJx_mem⟩)) = x.val
    rw [LinearPMap.resolvent_smul_sub_apply hzdd ⟨J x.val, hJx_mem⟩]
    exact J.symm_apply_apply x.val

/-- Spectrum invariance for the complex dual semigroup on a reflexive complex normed space:
`σ(A*) = σ(A)`. -/
theorem spectrum_complexDualSemigroup_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    LinearPMap.spectrum
        ((S.complexDualSemigroup hS hrefl).complexGenerator
          (S.isComplexLinear_complexDualSemigroup hS hrefl)) =
      LinearPMap.spectrum (S.complexGenerator hS) := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, S.mem_resolventSet_complexDualSemigroup_iff hS hrefl]

end TauCeti.Semigroups.StronglyContinuousSemigroup
end
