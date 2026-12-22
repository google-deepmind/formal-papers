module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.FiniteDimensional
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Comparison of the Norm and Weak Topologies

This module develops the classical comparison between the norm topology and the weak topology
`WeakSpace ℝ E` on a real normed space `E`, culminating in the finite-dimensionality
characterization `NormedSpace.finiteDimensional_weakSpace_tfae`:

1. **Coarseness of the weak topology (`WeakSpace.isOpen_of_isOpen`,
   `NormedSpace.isClosed_of_isClosed_toWeakSpace_image`)**: on any real normed space `E`, every
   weakly open (resp. weakly closed) subset is norm-open (resp. norm-closed), and the norm
   topology is finer than the weak topology.
2. **Finite-dimensional coincidence**: building on `TauCeti.toWeakSpaceContinuousLinearEquiv`, when
   `E` is finite-dimensional over `ℝ`, the norm and weak topologies have the same open sets
   (`NormedSpace.isOpen_toWeakSpace_image_iff_of_finiteDimensional`), and `WeakSpace ℝ E` is
   metrizable and first-countable.
3. **Infinite-dimensional strictness**: when `¬ FiniteDimensional ℝ E`, every finite family of
   continuous linear functionals has a nontrivial common kernel
   (`NormedSpace.exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional`), and (building on
   `TauCeti.exists_ne_zero_forall_toWeakSpace_smul_mem_of_mem_nhds_zero`) every weak neighborhood of
   any point contains a full affine line (`NormedSpace.exists_line_subset_of_mem_nhds_toWeakSpace`)
   and has norm-unbounded preimage (`NormedSpace.not_isBounded_preimage_of_mem_nhds_toWeakSpace`).
   Consequently, no open norm ball is weakly open
   (`NormedSpace.not_isOpen_toWeakSpace_ball_of_not_finiteDimensional`) and the weak topology is
   strictly coarser than the norm topology.
4. **Failure of first-countability and metrizability in infinite dimensions**: using the
   finite-intersection kernel characterization `NormedSpace.mem_span_of_iInter_ker_subset_ker`,
   infinite-dimensionality of the strong dual
   `NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional`, and the Baire category
   theorem on the Banach space `StrongDual ℝ E`, we show that `WeakSpace ℝ E` is neither
   first-countable nor metrizable when `¬ FiniteDimensional ℝ E`.
5. **TFAE characterization and concrete witnesses**: we assemble the five-way equivalence
   `NormedSpace.finiteDimensional_weakSpace_tfae` and provide concrete finite- and
   infinite-dimensional witnesses on `EuclideanSpace ℝ (Fin 2)` and `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* `NormedSpace.isClosed_of_isClosed_toWeakSpace_image`: weakly closed sets are norm-closed.
* `NormedSpace.isOpen_toWeakSpace_image_iff_of_finiteDimensional`: equality of norm-open and
  weakly-open sets in finite dimensions.
* `NormedSpace.metrizableSpace_weakSpace_of_finiteDimensional`,
  `NormedSpace.firstCountableTopology_weakSpace_of_finiteDimensional`: metrizability and
  first-countability of `WeakSpace ℝ E` in finite dimensions.
* `NormedSpace.exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional`: nontrivial common kernel
  of finitely many continuous linear functionals on an infinite-dimensional space.
* `NormedSpace.exists_line_subset_of_mem_nhds_toWeakSpace`: every weak neighborhood of a point in
  an infinite-dimensional space contains a full affine line through that point.
* `NormedSpace.not_isBounded_preimage_of_mem_nhds_toWeakSpace`: every weak neighborhood in an
  infinite-dimensional space has unbounded preimage in `E`.
* `NormedSpace.not_isOpen_toWeakSpace_ball_of_not_finiteDimensional`,
  `NormedSpace.exists_isOpen_not_isOpen_toWeakSpace_of_not_finiteDimensional`: strict coarseness of
  the weak topology in infinite dimensions.
* `NormedSpace.not_finiteDimensional_strongDual_of_not_finiteDimensional`: the strong dual of an
  infinite-dimensional real normed space is infinite-dimensional.
* `NormedSpace.mem_span_of_iInter_ker_subset_ker`: a continuous linear functional vanishing on the
  common kernel of finitely many continuous linear functionals lies in their linear span.
* `NormedSpace.not_firstCountableTopology_weakSpace_of_not_finiteDimensional`,
  `NormedSpace.not_metrizableSpace_weakSpace_of_not_finiteDimensional`: `WeakSpace ℝ E` is neither
  first-countable nor metrizable when `¬ FiniteDimensional ℝ E`.
* `NormedSpace.finiteDimensional_weakSpace_tfae`: five-way equivalence between finite
  dimensionality of `E`, continuity of `(toWeakSpace ℝ E).symm`, equality of norm-open and
  weakly-open sets, metrizability of `WeakSpace ℝ E`, and first-countability of `WeakSpace ℝ E`.
* `NormedSpace.continuous_toWeakSpace_symm_iff_finiteDimensional`,
  `NormedSpace.isOpen_toWeakSpace_image_iff_finiteDimensional`,
  `NormedSpace.metrizableSpace_weakSpace_iff_finiteDimensional`,
  `NormedSpace.firstCountableTopology_weakSpace_iff_finiteDimensional`: pairwise equivalence
  corollaries.
* `NormedSpace.metrizableSpace_weakSpace_euclidean_fin_two`,
  `NormedSpace.isOpen_toWeakSpace_ball_euclidean_fin_two`: positive witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
* `NormedSpace.not_metrizableSpace_weakSpace_lp_two_nat`,
  `NormedSpace.not_isOpen_toWeakSpace_unitBall_lp_two_nat`: negative witnesses on
  `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Flavia Esposito, Laura Selicato, Caterina Sportelli, *Theoretical aspects in penalty
  hyperparameters optimization*, arXiv:2301.13542 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace NormedSpace

/-! ### 1. Coarseness of the weak topology -/

section Coarseness

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every weakly closed subset of a real seminormed space is norm-closed. -/
theorem isClosed_of_isClosed_toWeakSpace_image {s : Set E}
    (hs : IsClosed (toWeakSpace ℝ E '' s)) : IsClosed s := by
  have hpre : (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' s) = s := by
    ext x
    simp only [Set.mem_preimage, toWeakSpaceCLM_apply, Set.mem_image,
      (toWeakSpace ℝ E).injective.eq_iff, exists_eq_right]
  rw [← hpre]
  exact hs.preimage (toWeakSpaceCLM ℝ E).continuous

/-- Every weak neighborhood of a point `toWeakSpace ℝ E x` pulls back to a norm neighborhood of
`x`. -/
theorem preimage_mem_nhds_of_mem_nhds_toWeakSpace {x : E} {U : Set (WeakSpace ℝ E)}
    (hU : U ∈ 𝓝 (toWeakSpace ℝ E x)) : toWeakSpace ℝ E ⁻¹' U ∈ 𝓝 x :=
  (toWeakSpaceCLM ℝ E).continuous.continuousAt.preimage_mem_nhds hU

end Coarseness

/-! ### 2. Finite-dimensional coincidence -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, a subset is weakly open if and only if it is
norm-open. -/
theorem isOpen_toWeakSpace_image_iff_of_finiteDimensional {s : Set E} :
    IsOpen (toWeakSpace ℝ E '' s) ↔ IsOpen s := by
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph,
    TauCeti.coe_toWeakSpaceContinuousLinearEquiv] using
    (TauCeti.toWeakSpaceContinuousLinearEquiv ℝ E).toHomeomorph.isOpen_image (s := s)

/-- The weak topology on a finite-dimensional real normed space is metrizable. -/
theorem metrizableSpace_weakSpace_of_finiteDimensional :
    MetrizableSpace (WeakSpace ℝ E) :=
  (TauCeti.toWeakSpaceContinuousLinearEquiv ℝ E).symm.toHomeomorph.isEmbedding.metrizableSpace

/-- The weak topology on a finite-dimensional real normed space is first-countable. -/
theorem firstCountableTopology_weakSpace_of_finiteDimensional :
    FirstCountableTopology (WeakSpace ℝ E) := by
  have := metrizableSpace_weakSpace_of_finiteDimensional (E := E)
  infer_instance

end FiniteDimensional

/-! ### 3. Infinite-dimensional strict coarseness -/

section InfiniteDimensionalStrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper extracting a basic weak neighborhood around `toWeakSpace ℝ E x` defined by finitely many
continuous linear functionals and a positive radius. -/
private lemma exists_finset_pos_subset_of_mem_nhds_toWeakSpace {x : E} {U : Set (WeakSpace ℝ E)}
    (hU : U ∈ 𝓝 (toWeakSpace ℝ E x)) :
    ∃ (F : Finset (StrongDual ℝ E)) (ε : ℝ), 0 < ε ∧
      {w : WeakSpace ℝ E | ∀ f ∈ F, |f ((toWeakSpace ℝ E).symm w) - f x| < ε} ⊆ U := by
  let p : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
    (WeakSpace.pairing ℝ E).toSeminormFamily
  have hp : WithSeminorms p := LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ E)
  have hU_zero : (fun w : WeakSpace ℝ E ↦ w + toWeakSpace ℝ E x) ⁻¹' U ∈
      𝓝 (0 : WeakSpace ℝ E) := by
    refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
    simpa only [Pi.add_apply, id_eq, zero_add] using hU
  obtain ⟨V, hV_mem, hV_sub⟩ := hp.hasBasis.mem_iff.mp hU_zero
  obtain ⟨F, ε, hε_pos, hV_eq⟩ := p.basisSets_iff.mp hV_mem
  refine ⟨F, ε, hε_pos, fun w hw ↦ ?_⟩
  have hmem : (w - toWeakSpace ℝ E x : WeakSpace ℝ E) ∈ V := by
    rw [hV_eq, Seminorm.ball_finset_sup_eq_iInter _ _ _ hε_pos]
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero]
    intro f hf
    have hval : p f (w - toWeakSpace ℝ E x) = |f ((toWeakSpace ℝ E).symm w) - f x| := by
      change ‖f ((toWeakSpace ℝ E).symm (w - toWeakSpace ℝ E x))‖ = _
      rw [map_sub, LinearEquiv.symm_apply_apply, map_sub, Real.norm_eq_abs]
    rw [hval]
    exact hw f hf
  have hmem' := hV_sub hmem
  simpa only [Set.mem_preimage, sub_add_cancel] using hmem'

/-- On an infinite-dimensional real normed space, any finite collection of continuous linear
functionals admits a nonzero vector in their common kernel. -/
theorem exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) (F : Finset (StrongDual ℝ E)) :
    ∃ v : E, v ≠ 0 ∧ ∀ f ∈ F, f v = 0 := by
  let T : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun f : F ↦ (f.val : E →ₗ[ℝ] ℝ)
  have hnotinj : ¬ Function.Injective T := fun hinj ↦
    hinf (FiniteDimensional.of_injective T hinj)
  rw [← LinearMap.ker_eq_bot] at hnotinj
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotinj
  refine ⟨v, hv_ne, fun f hf ↦ ?_⟩
  have hTv : T v = 0 := LinearMap.mem_ker.mp hv_ker
  exact congr_fun hTv ⟨f, hf⟩

/-- Every weak neighborhood of a point `x` in an infinite-dimensional real normed space contains an
entire affine line `t ↦ x + t • v` with `v ≠ 0`. -/
theorem exists_line_subset_of_mem_nhds_toWeakSpace
    (hinf : ¬ FiniteDimensional ℝ E) (x : E) {U : Set (WeakSpace ℝ E)}
    (hU : U ∈ 𝓝 (toWeakSpace ℝ E x)) :
    ∃ v : E, v ≠ 0 ∧ ∀ t : ℝ, toWeakSpace ℝ E (x + t • v) ∈ U := by
  have hU_zero : (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E x + w) ⁻¹' U ∈
      𝓝 (0 : WeakSpace ℝ E) := by
    refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa only [Pi.add_apply, id_eq, add_zero] using hU
  obtain ⟨v, hv_ne, hv_mem⟩ :=
    TauCeti.exists_ne_zero_forall_toWeakSpace_smul_mem_of_mem_nhds_zero hinf hU_zero
  refine ⟨v, hv_ne, fun t ↦ ?_⟩
  simpa only [Set.mem_preimage, map_add] using hv_mem t

/-- Every weak neighborhood of any point in an infinite-dimensional real normed space has
norm-unbounded preimage in `E`. -/
theorem not_isBounded_preimage_of_mem_nhds_toWeakSpace
    (hinf : ¬ FiniteDimensional ℝ E) (x : E) {U : Set (WeakSpace ℝ E)}
    (hU : U ∈ 𝓝 (toWeakSpace ℝ E x)) :
    ¬ Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U) := by
  intro hbdd
  obtain ⟨v, hv_ne, hline⟩ := exists_line_subset_of_mem_nhds_toWeakSpace hinf x hU
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall x |>.mp hbdd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := by positivity
  have hmem : x + t • v ∈ toWeakSpace ℝ E ⁻¹' U := hline t
  have hdist : dist (x + t • v) x ≤ R := Metric.mem_closedBall.mp (hR hmem)
  have hdist_eq : dist (x + t • v) x = max R 0 + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nonneg,
      div_mul_cancel₀ _ hv_pos.ne']
  linarith [le_max_left R 0]

/-- In an infinite-dimensional real normed space, no open norm ball of positive radius is weakly
open. -/
theorem not_isOpen_toWeakSpace_ball_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    ¬ IsOpen (toWeakSpace ℝ E '' Metric.ball x r) := by
  intro hopen
  have hmem : toWeakSpace ℝ E x ∈ toWeakSpace ℝ E '' Metric.ball x r :=
    ⟨x, Metric.mem_ball_self hr, rfl⟩
  have hnhds : toWeakSpace ℝ E '' Metric.ball x r ∈ 𝓝 (toWeakSpace ℝ E x) :=
    hopen.mem_nhds hmem
  have hnotbdd := not_isBounded_preimage_of_mem_nhds_toWeakSpace hinf x hnhds
  have hpre : toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' Metric.ball x r) = Metric.ball x r :=
    Set.preimage_image_eq _ (toWeakSpace ℝ E).injective
  rw [hpre] at hnotbdd
  exact hnotbdd Metric.isBounded_ball

/-- On an infinite-dimensional real normed space, there exists a norm-open set that is not weakly
open (namely the open unit ball). -/
theorem exists_isOpen_not_isOpen_toWeakSpace_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ s : Set E, IsOpen s ∧ ¬ IsOpen (toWeakSpace ℝ E '' s) :=
  ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball,
    not_isOpen_toWeakSpace_ball_of_not_finiteDimensional hinf 0 one_pos⟩

end InfiniteDimensionalStrict

/-! ### 4. Non-first-countability and non-metrizability in infinite dimensions -/

section InfiniteDimensionalNonMetrizable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strong dual of an infinite-dimensional real normed space is infinite-dimensional. -/
theorem not_finiteDimensional_strongDual_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) :
    ¬ FiniteDimensional ℝ (StrongDual ℝ E) := by
  intro hdual
  have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  have hinj : Function.Injective (inclusionInDoubleDual ℝ E).toLinearMap :=
    (inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).injective
  exact hinf (FiniteDimensional.of_injective (inclusionInDoubleDual ℝ E).toLinearMap hinj)

/-- If a continuous linear functional `g : StrongDual ℝ E` vanishes on the common kernel of
finitely many continuous linear functionals `F : Finset (StrongDual ℝ E)`, then `g` lies in the
linear span of `F`. -/
theorem mem_span_of_iInter_ker_subset_ker (F : Finset (StrongDual ℝ E)) (g : StrongDual ℝ E)
    (hker : ∀ x : E, (∀ f ∈ F, f x = 0) → g x = 0) :
    g ∈ Submodule.span ℝ (F : Set (StrongDual ℝ E)) := by
  have hinf_le : (⨅ f : F, LinearMap.ker (f.val : E →ₗ[ℝ] ℝ)) ≤ LinearMap.ker (g : E →ₗ[ℝ] ℝ) := by
    intro x hx
    rw [Submodule.mem_iInf] at hx
    exact LinearMap.mem_ker.mpr (hker x fun f hf ↦ LinearMap.mem_ker.mp (hx ⟨f, hf⟩))
  have hmem : (g : E →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (Set.range fun f : F ↦ (f.val : E →ₗ[ℝ] ℝ)) :=
    mem_span_of_iInf_ker_le_ker hinf_le
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hgeq : g = ∑ f : F, c f • f.val := by
    ext x
    have hx := congr_arg (fun φ : E →ₗ[ℝ] ℝ ↦ φ x) hc
    simpa only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply] using hx.symm
  rw [hgeq]
  refine Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span f.property

/-- The weak topology on an infinite-dimensional real normed space is not first-countable. -/
theorem not_firstCountableTopology_weakSpace_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) :
    ¬ FirstCountableTopology (WeakSpace ℝ E) := by
  intro hfc
  obtain ⟨B, hB_basis⟩ := (𝓝 (0 : WeakSpace ℝ E)).exists_antitone_basis
  have hB_mem : ∀ n : ℕ, B n ∈ 𝓝 (toWeakSpace ℝ E (0 : E)) := by
    intro n
    simpa only [map_zero] using hB_basis.mem n
  have hex : ∀ n : ℕ, ∃ (F : Finset (StrongDual ℝ E)) (ε : ℝ), 0 < ε ∧
      {w : WeakSpace ℝ E | ∀ f ∈ F, |f ((toWeakSpace ℝ E).symm w) - f 0| < ε} ⊆ B n :=
    fun n ↦ exists_finset_pos_subset_of_mem_nhds_toWeakSpace (hB_mem n)
  choose F ε hε_pos hF_sub using hex
  let S : ℕ → Submodule ℝ (StrongDual ℝ E) :=
    fun n ↦ Submodule.span ℝ (F n : Set (StrongDual ℝ E))
  have hS_closed : ∀ n : ℕ, IsClosed (S n : Set (StrongDual ℝ E)) := fun n ↦ by
    have : FiniteDimensional ℝ (S n) := FiniteDimensional.span_of_finite ℝ (F n).finite_toSet
    exact (S n).isClosed_of_finiteDimensional
  have hS_proper : ∀ n : ℕ, S n ≠ ⊤ := fun n htop ↦ by
    have hfin_S : FiniteDimensional ℝ (S n) :=
      FiniteDimensional.span_of_finite ℝ (F n).finite_toSet
    have hfin_dual : FiniteDimensional ℝ (StrongDual ℝ E) := by
      have e : (S n : Type _) ≃ₗ[ℝ] StrongDual ℝ E :=
        (LinearEquiv.ofEq (S n) ⊤ htop).trans Submodule.topEquiv
      exact e.finiteDimensional
    exact not_finiteDimensional_strongDual_of_not_finiteDimensional hinf hfin_dual
  obtain ⟨g, hg_not⟩ := Submodule.exists_forall_notMem_of_isClosed S hS_closed hS_proper
  have hV_nhds : {w : WeakSpace ℝ E | |g ((toWeakSpace ℝ E).symm w)| < 1} ∈
      𝓝 (0 : WeakSpace ℝ E) := by
    have hcont : Continuous fun w : WeakSpace ℝ E ↦ |g ((toWeakSpace ℝ E).symm w)| :=
      continuous_abs.comp (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) g)
    have hopen : IsOpen {w : WeakSpace ℝ E | |g ((toWeakSpace ℝ E).symm w)| < 1} :=
      isOpen_lt hcont continuous_const
    refine hopen.mem_nhds ?_
    simp only [Set.mem_ofPred_eq, map_zero, abs_zero, zero_lt_one]
  obtain ⟨n, hn_sub⟩ := hB_basis.mem_iff.mp hV_nhds
  have hker : ∀ x : E, (∀ f ∈ F n, f x = 0) → g x = 0 := by
    intro x hx
    by_contra hgx
    let t : ℝ := 1 / |g x|
    have hgx_pos : 0 < |g x| := abs_pos.mpr hgx
    have ht_mem : toWeakSpace ℝ E (t • x) ∈ B n := by
      refine hF_sub n fun f hf ↦ ?_
      simp only [LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul, hx f hf, mul_zero, map_zero,
        sub_self, abs_zero, hε_pos n]
    have hlt : |g (t • x)| < 1 := by
      simpa only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hn_sub ht_mem
    have heq : |g (t • x)| = 1 := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (div_pos one_pos hgx_pos),
        div_mul_cancel₀ _ hgx_pos.ne']
    linarith
  exact hg_not n (mem_span_of_iInter_ker_subset_ker (F n) g hker)

/-- The weak topology on an infinite-dimensional real normed space is not metrizable. -/
theorem not_metrizableSpace_weakSpace_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) :
    ¬ MetrizableSpace (WeakSpace ℝ E) := fun hmet ↦
  not_firstCountableTopology_weakSpace_of_not_finiteDimensional hinf
    (by
      have := hmet
      infer_instance)

end InfiniteDimensionalNonMetrizable

/-! ### 5. TFAE characterization and equivalence corollaries -/

section Characterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Characterization of finite-dimensionality via the weak topology**: for a real normed space
`E`, the following five conditions are equivalent:
1. `E` is finite-dimensional over `ℝ`;
2. `(toWeakSpace ℝ E).symm : WeakSpace ℝ E → E` is continuous;
3. the weak and norm topologies on `E` have the same open sets;
4. `WeakSpace ℝ E` is metrizable;
5. `WeakSpace ℝ E` is first-countable. -/
theorem finiteDimensional_weakSpace_tfae :
    List.TFAE [
      FiniteDimensional ℝ E,
      Continuous (toWeakSpace ℝ E).symm,
      ∀ s : Set E, IsOpen (toWeakSpace ℝ E '' s) ↔ IsOpen s,
      MetrizableSpace (WeakSpace ℝ E),
      FirstCountableTopology (WeakSpace ℝ E)
    ] := by
  tfae_have 1 → 2 := fun _ ↦ by
    simpa only [TauCeti.coe_toWeakSpaceContinuousLinearEquiv_symm] using
      (TauCeti.toWeakSpaceContinuousLinearEquiv ℝ E).symm.continuous
  tfae_have 2 → 3 := fun hcont s ↦ by
    refine ⟨WeakSpace.isOpen_of_isOpen s, fun hs ↦ ?_⟩
    have hpre : (toWeakSpace ℝ E).symm ⁻¹' s = toWeakSpace ℝ E '' s := by
      ext w
      constructor
      · intro hw
        exact ⟨(toWeakSpace ℝ E).symm w, hw, (toWeakSpace ℝ E).apply_symm_apply w⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [Set.mem_preimage, LinearEquiv.symm_apply_apply] using hx
    exact hpre ▸ hs.preimage hcont
  tfae_have 3 → 1 := fun hopen ↦ by
    by_contra hinf
    obtain ⟨s, hs_open, hs_not_weak⟩ :=
      exists_isOpen_not_isOpen_toWeakSpace_of_not_finiteDimensional hinf
    exact hs_not_weak ((hopen s).mpr hs_open)
  tfae_have 1 → 4 := fun _ ↦ metrizableSpace_weakSpace_of_finiteDimensional
  tfae_have 4 → 5 := fun hmet ↦ by
    have := hmet
    infer_instance
  tfae_have 5 → 1 := fun hfc ↦ by
    by_contra hinf
    exact not_firstCountableTopology_weakSpace_of_not_finiteDimensional hinf hfc
  tfae_finish

/-- `(toWeakSpace ℝ E).symm` is continuous if and only if `E` is finite-dimensional over `ℝ`. -/
theorem continuous_toWeakSpace_symm_iff_finiteDimensional :
    Continuous (toWeakSpace ℝ E).symm ↔ FiniteDimensional ℝ E :=
  (finiteDimensional_weakSpace_tfae (E := E)).out 2 1

/-- Every norm-open subset of `E` is weakly open (i.e., the norm and weak topologies have the same
open sets) if and only if `E` is finite-dimensional over `ℝ`. -/
theorem isOpen_toWeakSpace_image_iff_finiteDimensional :
    (∀ s : Set E, IsOpen (toWeakSpace ℝ E '' s) ↔ IsOpen s) ↔ FiniteDimensional ℝ E :=
  (finiteDimensional_weakSpace_tfae (E := E)).out 3 1

/-- `WeakSpace ℝ E` is metrizable if and only if `E` is finite-dimensional over `ℝ`. -/
theorem metrizableSpace_weakSpace_iff_finiteDimensional :
    MetrizableSpace (WeakSpace ℝ E) ↔ FiniteDimensional ℝ E :=
  (finiteDimensional_weakSpace_tfae (E := E)).out 4 1

/-- `WeakSpace ℝ E` is first-countable if and only if `E` is finite-dimensional over `ℝ`. -/
theorem firstCountableTopology_weakSpace_iff_finiteDimensional :
    FirstCountableTopology (WeakSpace ℝ E) ↔ FiniteDimensional ℝ E :=
  (finiteDimensional_weakSpace_tfae (E := E)).out 5 1

end Characterization

/-! ### 6. Concrete finite- and infinite-dimensional witnesses -/

section Witnesses

/-- Positive finite-dimensional witness: the weak topology on `EuclideanSpace ℝ (Fin 2)` is
metrizable. -/
theorem metrizableSpace_weakSpace_euclidean_fin_two :
    MetrizableSpace (WeakSpace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  metrizableSpace_weakSpace_of_finiteDimensional

/-- Positive finite-dimensional witness: every open norm ball in `EuclideanSpace ℝ (Fin 2)` is
weakly open. -/
theorem isOpen_toWeakSpace_ball_euclidean_fin_two (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsOpen (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) '' Metric.ball x r) :=
  isOpen_toWeakSpace_image_iff_of_finiteDimensional.mpr Metric.isOpen_ball

/-- Negative infinite-dimensional witness: the weak topology on `ℓ²(ℕ; ℝ)` is not metrizable. -/
theorem not_metrizableSpace_weakSpace_lp_two_nat :
    ¬ MetrizableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  not_metrizableSpace_weakSpace_of_not_finiteDimensional lp.not_finite

/-- Negative infinite-dimensional witness: the open unit ball in `ℓ²(ℕ; ℝ)` is not weakly open. -/
theorem not_isOpen_toWeakSpace_unitBall_lp_two_nat :
    ¬ IsOpen (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  not_isOpen_toWeakSpace_ball_of_not_finiteDimensional lp.not_finite 0 one_pos

end Witnesses

end NormedSpace
