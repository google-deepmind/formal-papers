module

public import PaperLib.Analysis.Normed.Rosenthal
public import PaperLib.Analysis.LocallyConvex.LocalCompleteness

import PaperLib.Analysis.LocallyConvex.Completion
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# The Rosenthal Property, Ruess's Theorem, and Nicolescu's Complemented `ℓ¹` Theorem

This module develops the locally convex Rosenthal dichotomy, Ruess's theorem (2014), and
Nicolescu's theorem (1981) on complemented `ℓ¹`-subsequences in `ℓ¹(ℕ, 𝕜)`:

1. **`LocallyConvex.HasRosenthalProperty`**: a TVS `E` over `𝕜 ∈ {ℝ, ℂ}` has the Rosenthal property
   if every von Neumann bounded sequence has a weakly Cauchy or `ℓ¹` subsequence (holding for all
   normed spaces via `LocallyConvex.hasRosenthalProperty_of_normed`).
2. **`ℓ¹`-sequences in convenient spaces**: every `ℓ¹`-sequence in a TVS has bounded range
   (`lp.IsEllOneSeq.isVonNBounded`), and in a Hausdorff locally convex convenient space its closed
   span is isomorphic to `ℓ¹(ℕ, 𝕜)` via `LocallyConvex.lpOneFamilyCLM`
   (`lp.IsEllOneSeq.submodule_eq_top_of_convenientSpace`,
   `lp.IsEllOneSeq.onto_of_convenientSpace`).
3. **Ruess's theorem (2014)**: a Hausdorff locally convex convenient (or locally complete) space
   whose separable bounded subsets are metrizable satisfies
   `LocallyConvex.HasRosenthalProperty 𝕜 E` and `S = ⊤`.
4. **Nicolescu's theorem (1981)**: every bounded subset of `ℓ¹(ℕ, 𝕜)` without compact closure
   contains an `ℓ¹`-sequence whose closed span is complemented in `ℓ¹(ℕ, 𝕜)`.
5. **`[Nontrivial]` witnesses** on `EuclideanSpace ℝ (Fin 2)`, `ℕ → ℝ`, `WeakSpace ℝ ℓ¹`,
   `LocallyConvex.finitelySupportedLpOne ℝ ℕ`, and `Metric.sphere (0 : lp _ 1) 1`.

## Main declarations

- `LocallyConvex.HasRosenthalProperty`, `LocallyConvex.hasRosenthalProperty_def`,
  `LocallyConvex.hasRosenthalProperty_iff`, `LocallyConvex.hasRosenthalProperty_of_normed`
- `lp.IsEllOneSeq.isVonNBounded`, `lp.IsEllOneSeq.submodule_eq_top_of_convenientSpace`,
  `lp.IsEllOneSeq.onto_of_convenientSpace`
- `LocallyConvex.HasRosenthalProperty.of_convenientSpace_of_metrizable`,
  `LocallyConvex.HasRosenthalProperty.of_isLocallyComplete_of_metrizable`,
  `LocallyConvex.ruess_rosenthalProperty_of_convenientSpace`,
  `LocallyConvex.ruess_rosenthalProperty_of_isLocallyComplete`
- `lp.exists_isEllOneSeq_complemented_of_not_isCompact_closure`
- `LocallyConvex.hasRosenthalProperty_euclideanSpace_fin_two`,
  `LocallyConvex.hasRosenthalProperty_pi_nat_real`,
  `LocallyConvex.not_hasRosenthalProperty_weakSpace_lp_one`,
  `LocallyConvex.finitelySupportedLpOne_isEllOneSeq_ne_top`,
  `lp.not_isCompact_unitSphere`, `lp.nicolescu_witness_lp_one_sphere`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Bornology Filter Function LocallyConvex Metric Set Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise

/-! ### Section 1: The Rosenthal Property for Topological Vector Spaces -/

namespace LocallyConvex
section RosenthalPropertyDef
variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

/-- A topological vector space `E` over `𝕜 ∈ {ℝ, ℂ}` has the **Rosenthal property**
(`LocallyConvex.HasRosenthalProperty 𝕜 E`) if every von Neumann bounded sequence `x : ℕ → E` admits
a subsequence `x ∘ φ` (`StrictMono φ`) that is either weakly Cauchy or an `ℓ¹`-sequence. -/
class HasRosenthalProperty : Prop where
  /-- Every bounded sequence admits a weakly Cauchy or `ℓ¹` subsequence. -/
  exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq :
    ∀ x : ℕ → E, IsVonNBounded 𝕜 (range x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (WeakSpace.IsWeaklyCauchySeq 𝕜 (x ∘ φ) ∨ lp.IsEllOneSeq 𝕜 (x ∘ φ))

variable {𝕜 E}

/-- Definitional unfolding of `LocallyConvex.HasRosenthalProperty`. -/
theorem hasRosenthalProperty_def :
    HasRosenthalProperty 𝕜 E =
      (∀ x : ℕ → E, IsVonNBounded 𝕜 (range x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (WeakSpace.IsWeaklyCauchySeq 𝕜 (x ∘ φ) ∨ lp.IsEllOneSeq 𝕜 (x ∘ φ))) :=
  propext ⟨fun h ↦ h.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `LocallyConvex.HasRosenthalProperty`. -/
@[simp, grind =]
theorem hasRosenthalProperty_iff :
    HasRosenthalProperty 𝕜 E ↔
      ∀ x : ℕ → E, IsVonNBounded 𝕜 (range x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (WeakSpace.IsWeaklyCauchySeq 𝕜 (x ∘ φ) ∨ lp.IsEllOneSeq 𝕜 (x ∘ φ)) :=
  ⟨fun h ↦ h.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq, fun h ↦ ⟨h⟩⟩

end RosenthalPropertyDef

/-- **Rosenthal's `ℓ¹` dichotomy for normed spaces**: every normed space over `ℝ` or `ℂ` has
`LocallyConvex.HasRosenthalProperty`. -/
theorem hasRosenthalProperty_of_normed {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : HasRosenthalProperty 𝕜 E :=
  ⟨fun _ hx ↦ NormedSpace.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq
    ((NormedSpace.isVonNBounded_iff 𝕜).mp hx)⟩
end LocallyConvex

/-! ### Section 2: `ℓ¹`-Sequences in Convenient Locally Convex Spaces -/

namespace lp

section EllOneTVSBounded

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

/-- Every `ℓ¹`-sequence in a topological vector space has von Neumann bounded range. -/
theorem IsEllOneSeq.isVonNBounded {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x) :
    IsVonNBounded 𝕜 (range x) := by
  obtain ⟨S, e, he⟩ := hx
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range x)).topologicalClosure
  let u : ℕ → S := fun n ↦ e ⟨x n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self n))⟩
  have hu_bdd : IsVonNBounded 𝕜 (range u) := by
    have h1 : IsVonNBounded 𝕜 (Subtype.val '' range u) := by
      rw [NormedSpace.isVonNBounded_iff 𝕜, isBounded_iff_forall_norm_le]
      refine ⟨1, ?_⟩; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      change ‖(u n : lp (fun _ : ℕ ↦ 𝕜) 1)‖ ≤ 1
      rw [he n, lp.norm_single zero_lt_one, norm_one]
    intro V hV
    rw [nhds_subtype_eq_comap] at hV
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    refine Filter.Eventually.mono (h1 hW) fun c hc ↦ ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨w, hwW, hwc⟩ := hc ⟨u n, mem_range_self n, rfl⟩
    have hc0 : c ≠ 0 := by
      intro h0; subst h0; simp only [zero_smul] at hwc
      have he0 := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ f n) (hwc.trans (he n))
      simp at he0
    refine ⟨⟨w, ?_⟩, hWV hwW, Subtype.ext hwc⟩
    have hw_eq : w = c⁻¹ • (u n : lp (fun _ : ℕ ↦ 𝕜) 1) := by
      rw [← hwc, inv_smul_smul₀ hc0]
    rw [hw_eq]
    exact S.smul_mem c⁻¹ (u n).property
  let inc : S →L[𝕜] E := Z.subtypeL.comp e.symm.toContinuousLinearMap
  have himg : inc '' range u = range x := by
    ext y; simp only [mem_image, mem_range, exists_exists_eq_and]; refine exists_congr fun n ↦ ?_
    change (e.symm (e ⟨x n, _⟩) : E) = y ↔ x n = y; rw [e.symm_apply_apply]
  exact himg ▸ hu_bdd.image inc

end EllOneTVSBounded

section EllOneConvenient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [ConvenientSpace E]

private lemma lp_eq_finset_sum_single (w : lp (fun _ : ℕ ↦ 𝕜) 1)
    (hw : (Function.support (w : ℕ → 𝕜)).Finite) :
    w = ∑ n ∈ hw.toFinset, w n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := by
  apply lp.ext; funext m
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    lp.coeFn_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ hw.toFinset
  · simp [hm]
  · have hm0 : w m = 0 := Function.notMem_support.mp (by simpa using hm); simp [hm0, hm]

private lemma lpOneFamilyCLM_mem_topologicalClosure (y : ℕ → E) (hy : IsVonNBounded 𝕜 (range y))
    (w : lp (fun _ : ℕ ↦ 𝕜) 1) :
    lpOneFamilyCLM y hy w ∈ (Submodule.span 𝕜 (range y)).topologicalClosure := by
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range y)).topologicalClosure
  let T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E := lpOneFamilyCLM y hy
  have hsub : finitelySupportedLpOne 𝕜 ℕ ≤ Submodule.comap T.toLinearMap Z := by
    intro v hv; change T v ∈ Z; rw [lpOneFamilyCLM_coe y hy ⟨v, hv⟩, lpOneFamilySubCLM_apply]
    have hfin : (Function.support (v : ℕ → 𝕜)).Finite := hv
    rw [tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ by
      have hn0 : v n = 0 := Function.notMem_support.mp (by simpa using hn); simp [hn0]]
    exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n)))
  exact ((Submodule.span 𝕜 (range y)).isClosed_topologicalClosure.preimage
    T.continuous).closure_subset_iff.2 hsub (dense_finitelySupportedLpOne 𝕜 ℕ w)

/-- When `E` is a Hausdorff locally convex convenient space, any submodule `S ≤ ℓ¹(ℕ, 𝕜)`
witnessing `lp.IsEllOneSeq 𝕜 x` equals `⊤`. -/
theorem IsEllOneSeq.submodule_eq_top_of_convenientSpace {x : ℕ → E}
    (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
    (e : (Submodule.span 𝕜 (range x)).topologicalClosure ≃L[𝕜] S)
    (he : ∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) : S = ⊤ := by
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range x)).topologicalClosure
  have hx_bdd : IsVonNBounded 𝕜 (range x) := IsEllOneSeq.isVonNBounded ⟨S, e, he⟩
  let T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E := lpOneFamilyCLM x hx_bdd
  let TZ : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] Z :=
    T.codRestrict Z (lpOneFamilyCLM_mem_topologicalClosure x hx_bdd)
  let L : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    (S.subtypeL.comp e.toContinuousLinearMap).comp TZ
  have hL_id : L = ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := by
    apply DFunLike.ext'
    refine Continuous.ext_on (dense_finitelySupportedLpOne 𝕜 ℕ) L.continuous continuous_id
      fun w hw ↦ ?_
    rw [lp_eq_finset_sum_single (𝕜 := 𝕜) w hw, map_sum, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [map_smul]; congr 1
    change (e (TZ (lp.single 1 n 1)) : lp (fun _ : ℕ ↦ 𝕜) 1) = lp.single 1 n 1
    have hTZ : TZ (lp.single 1 n 1) =
        ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩ :=
      Subtype.ext (by change T (lp.single 1 n 1) = x n; rw [lpOneFamilyCLM_single, one_smul])
    rw [hTZ]; exact he n
  rw [eq_top_iff]; intro y _
  have hy : L y = y := DFunLike.congr_fun hL_id y; rw [← hy]; exact (e (TZ y)).property

/-- When `E` is a Hausdorff locally convex convenient space and `x : ℕ → E` is an `ℓ¹`-sequence,
`(span (range x)).topologicalClosure` is topologically linearly isomorphic to `lp (fun _ : ℕ ↦ 𝕜) 1`
sending `x n` to `lp.single 1 n 1`, with inverse given by `lpOneFamilyCLM`. -/
theorem IsEllOneSeq.onto_of_convenientSpace {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x) :
    ∃ e : (Submodule.span 𝕜 (range x)).topologicalClosure ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1,
      (∀ n, e ⟨x n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self n))⟩ =
          lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) ∧
      ∀ y, (e.symm y : E) = lpOneFamilyCLM x (IsEllOneSeq.isVonNBounded hx) y := by
  have hx_bdd : IsVonNBounded 𝕜 (range x) := IsEllOneSeq.isVonNBounded hx
  obtain ⟨S, e, he⟩ := hx
  have hS : S = ⊤ := IsEllOneSeq.submodule_eq_top_of_convenientSpace S e he; subst hS
  let topEquivL : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    { toLinearEquiv := Submodule.topEquiv, continuous_toFun := continuous_subtypeVal,
      continuous_invFun := continuous_id.subtype_mk _ }
  let e' := e.trans topEquivL; refine ⟨e', fun n ↦ he n, fun y ↦ ?_⟩
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range x)).topologicalClosure
  let g : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E := Z.subtypeL.comp e'.symm.toContinuousLinearMap
  have huniq : g = lpOneFamilyCLM x hx_bdd := by
    refine lpOneFamilyCLM_unique x hx_bdd fun w ↦ ?_
    have hfin : (Function.support (w.val : ℕ → 𝕜)).Finite := w.property
    have hg_single (n : ℕ) : g (lp.single 1 n (1 : 𝕜)) = x n := by
      change (e'.symm (lp.single 1 n 1) : E) = x n
      rw [← he n]; exact congrArg Subtype.val (e'.symm_apply_apply _)
    rw [lp_eq_finset_sum_single (𝕜 := 𝕜) w.val hfin, map_sum, lpOneFamilySubCLM_apply,
      tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ by
        have hn0 : w.val n = 0 := Function.notMem_support.mp
          (by simpa only [Set.Finite.mem_toFinset] using hn)
        simp [hn0]]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hg_single]
  exact congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] E ↦ f y) huniq

end EllOneConvenient
end lp

/-! ### Section 3: Ruess's 2014 Theorem -/

namespace LocallyConvex
section SharedHelpers

private lemma dense_span_comap_topologicalClosure {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E] (y : ℕ → E) :
    let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range y)).topologicalClosure
    Dense (((Submodule.span 𝕜 (range y)).comap Z.subtype) : Set Z) := by
  intro Z; rw [dense_iff_closure_eq, eq_univ_iff_forall]; rintro ⟨z₀, hz₀⟩
  rw [mem_closure_iff_nhds]; intro W hW; rw [nhds_subtype_eq_comap] at hW
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hW
  obtain ⟨w, hwV, hwspan⟩ := mem_closure_iff_nhds.mp (by exact hz₀ : z₀ ∈ closure _) V hV
  exact ⟨⟨w, Submodule.le_topologicalClosure _ hwspan⟩, hVW hwV, hwspan⟩

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def qDense (𝕜 : Type*) [RCLike 𝕜] (p : ℚ × ℚ) : 𝕜 := (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I

private lemma exists_qDense_near {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℚ × ℚ, ‖qDense 𝕜 p - w‖ < ε := by
  obtain ⟨a, _, _⟩ := exists_rat_btwn (show RCLike.re w - ε / 2 < RCLike.re w + ε / 2 by linarith)
  obtain ⟨b, _, _⟩ := exists_rat_btwn (show RCLike.im w - ε / 2 < RCLike.im w + ε / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  have hdiff : qDense 𝕜 (a, b) - w =
      (((a : ℝ) - RCLike.re w : ℝ) : 𝕜) + (((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I := by
    calc qDense 𝕜 (a, b) - w = ((a : 𝕜) + (b : 𝕜) * RCLike.I) -
            ((RCLike.re w : 𝕜) + (RCLike.im w : 𝕜) * RCLike.I) := by rw [RCLike.re_add_im]; rfl
      _ = _ := by simp only [RCLike.ofReal_sub, RCLike.ofReal_ratCast]; ring
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖qDense 𝕜 (a, b) - w‖ ≤ ‖(((a : ℝ) - RCLike.re w : ℝ) : 𝕜)‖ +
          ‖(((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I‖ := hdiff ▸ norm_add_le _ _
    _ ≤ |(a : ℝ) - RCLike.re w| + |(b : ℝ) - RCLike.im w| := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]; gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hI_le
    _ < ε / 2 + ε / 2 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
    _ = ε := add_halves ε

private noncomputable def diagRec (hstep : ∀ _ : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
    { ψ : ℕ → ℕ // StrictMono ψ }) : ℕ → { φ : ℕ → ℕ // StrictMono φ }
  | 0 => ⟨id, strictMono_id⟩
  | k + 1 =>
    let p := diagRec hstep k
    ⟨p.val ∘ (hstep k p.val p.property).val, p.property.comp (hstep k p.val p.property).property⟩

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hP_sub : ∀ k {φ ψ : ℕ → ℕ}, P k φ → StrictMono ψ → P k (φ ∘ ψ))
    (hP_shift : ∀ k (φ : ℕ → ℕ), P k (fun n ↦ φ (n + k)) → P k φ)
    (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k σ := by
  let stepFn (k : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) : { ψ : ℕ → ℕ // StrictMono ψ } :=
    ⟨(hstep k φ hφ).choose, (hstep k φ hφ).choose_spec.1⟩
  let recPair := diagRec stepFn
  have hcomp (k d : ℕ) :
      ∃ g : ℕ → ℕ, StrictMono g ∧ (recPair (k + d)).val = (recPair k).val ∘ g := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg, hgd⟩ := ih
      exact ⟨g ∘ (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).val,
        hg.comp (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).property,
        congrArg (· ∘ _) hgd⟩
  let σ : ℕ → ℕ := fun k ↦ (recPair (k + 1)).val k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    (recPair (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((stepFn (k + 1) (recPair (k + 1)).val (recPair (k + 1)).property).property.id_le (k + 1)))
  refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
  have hmem (n : ℕ) : ∃ m : ℕ, σ (n + k) = (recPair (k + 1)).val m := by
    obtain ⟨g, -, hgd⟩ := hcomp (k + 1) n; refine ⟨g (n + k), ?_⟩
    change (recPair (n + k + 1)).val (n + k) = _
    rw [show n + k + 1 = k + 1 + n by omega, hgd]; rfl
  choose g hg using hmem
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    have hlt : σ (n + k) < σ (n + 1 + k) := hσ_mono (by omega)
    rw [hg n, hg (n + 1)] at hlt; exact (recPair (k + 1)).property.lt_iff_lt.1 hlt
  exact hP_shift k σ ((funext hg : (fun n ↦ σ (n + k)) = (recPair (k + 1)).val ∘ g) ▸
    hP_sub k ((hstep k (recPair k).val (recPair k).property).choose_spec.2) hg_mono)

end SharedHelpers

section RuessHelpers

private lemma finset_sum_smul_mem_absConvex {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {V : Set E} (hV0 : (0 : E) ∈ V)
    (hV_abs : AbsConvex 𝕜 V) (s : Finset ι) (a : ι → 𝕜) (v : ι → E) (hv : ∀ i ∈ s, v i ∈ V)
    (hsum : ∑ i ∈ s, ‖a i‖ ≤ 1) : ∑ i ∈ s, a i • v i ∈ V := by
  classical
  let W : ℝ := ∑ i ∈ s, ‖a i‖
  rcases (Finset.sum_nonneg fun _ _ ↦ norm_nonneg (a _)).eq_or_lt with hW0 | hW_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ norm_eq_zero.mp <| le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) hi).trans hW0.symm.le) (norm_nonneg _)
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, zero_smul]]; exact hV0
  · have hconv : W⁻¹ • ∑ i ∈ s, a i • v i ∈ V := by
      have heq : W⁻¹ • ∑ i ∈ s, a i • v i = ∑ i ∈ s.attach, (‖a i.val‖ / W) •
          (if ha : a i.val = 0 then (0 : E) else ((‖a i.val‖⁻¹ : ℝ) • a i.val) • v i.val) := by
        rw [Finset.smul_sum, ← Finset.sum_attach]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases ha : a i.val = 0
        · simp [ha]
        · simp only [ha, ↓reduceDIte]; rw [← smul_assoc, ← smul_assoc, smul_smul,
            show (‖a i.val‖ / W) * ‖a i.val‖⁻¹ = W⁻¹ by
              field_simp [norm_ne_zero_iff.mpr ha, hW_pos.ne']]
      rw [heq]; refine (hV_abs.2.lift ℝ).sum_mem (fun _ _ ↦ div_nonneg (norm_nonneg _) hW_pos.le)
        (by rw [← Finset.sum_div, Finset.sum_attach s (fun j ↦ ‖a j‖)]; exact div_self hW_pos.ne')
        fun i _ ↦ ?_
      by_cases ha : a i.val = 0
      · simp [ha, hV0]
      · simp only [ha, ↓reduceDIte]; refine hV_abs.1.smul_mem ?_ (hv i.val i.property)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    have hbal : (W : 𝕜) • (W⁻¹ • ∑ i ∈ s, a i • v i) ∈ V :=
      hV_abs.1.smul_mem (by rw [RCLike.norm_ofReal, abs_of_pos hW_pos]; exact hsum) hconv
    rwa [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
      mul_inv_cancel₀ hW_pos.ne', one_smul] at hbal

private lemma zero_mem_closedAbsConvexHull_range {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (x : ℕ → E) : (0 : E) ∈ closedAbsConvexHull 𝕜 (range x) := by
  have hx0 : x 0 ∈ absConvexHull 𝕜 (range x) := subset_absConvexHull (mem_range_self 0)
  have h0 : (0 : E) ∈ absConvexHull 𝕜 (range x) := by
    simpa using balanced_absConvexHull.smul_mem (by simp : ‖(0 : 𝕜)‖ ≤ 1) hx0
  exact absConvexHull_subset_closedAbsConvexHull h0

private lemma absConvexHull_range_subset_finset_sum {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (x : ℕ → E) :
    absConvexHull 𝕜 (range x) ⊆
      { z : E | ∃ (s : Finset ℕ) (a : ℕ → 𝕜), (∑ i ∈ s, ‖a i‖ ≤ 1) ∧ z = ∑ i ∈ s, a i • x i } := by
  classical
  refine absConvexHull_min ?_ ⟨?_, convex_RCLike_iff_convex_real.mpr ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨{n}, fun _ ↦ 1, by simp, by simp⟩
  · rintro c hc _ ⟨_, ⟨s, a, hsum, rfl⟩, rfl⟩
    refine ⟨s, fun i ↦ c * a i, ?_, ?_⟩
    · calc ∑ i ∈ s, ‖c * a i‖ = ‖c‖ * ∑ i ∈ s, ‖a i‖ := by simp_rw [norm_mul, Finset.mul_sum]
        _ ≤ 1 * 1 := mul_le_mul hc hsum (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · dsimp only; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul c (a i) (x i)
  · rintro _ ⟨s₁, a₁, hsum₁, rfl⟩ _ ⟨s₂, a₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hr12
    refine ⟨s₁ ∪ s₂, fun i ↦ (r₁ : 𝕜) * (if i ∈ s₁ then a₁ i else 0) +
        (r₂ : 𝕜) * (if i ∈ s₂ then a₂ i else 0), ?_, ?_⟩
    · calc ∑ i ∈ s₁ ∪ s₂, ‖(r₁ : 𝕜) * (if i ∈ s₁ then a₁ i else 0) +
            (r₂ : 𝕜) * (if i ∈ s₂ then a₂ i else 0)‖
          ≤ ∑ i ∈ s₁ ∪ s₂, (r₁ * (if i ∈ s₁ then ‖a₁ i‖ else 0) +
              r₂ * (if i ∈ s₂ then ‖a₂ i‖ else 0)) := Finset.sum_le_sum fun i _ ↦ by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg hr₁, abs_of_nonneg hr₂]
            gcongr <;> split_ifs <;> simp
        _ = r₁ * ∑ i ∈ s₁, ‖a₁ i‖ + r₂ * ∑ i ∈ s₂, ‖a₂ i‖ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
              Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
        _ ≤ 1 := by nlinarith
    · have hpart (t₁ t₂ : Finset ℕ) (ht : t₁ ⊆ t₂) (r : ℝ) (a : ℕ → 𝕜) :
          r • ∑ i ∈ t₁, a i • x i =
            ∑ i ∈ t₂, ((r : 𝕜) * (if i ∈ t₁ then a i else 0)) • x i := by
        have heq : r • ∑ i ∈ t₁, a i • x i =
            ∑ i ∈ t₁, ((r : 𝕜) * (if i ∈ t₁ then a i else 0)) • x i := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Finset.smul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, smul_smul]
        have hsdiff := Finset.sum_sdiff ht
          (f := fun i ↦ ((r : 𝕜) * (if i ∈ t₁ then a i else 0)) • x i)
        rw [Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2], zero_add] at hsdiff
        exact heq.trans hsdiff
      rw [hpart s₁ (s₁ ∪ s₂) Finset.subset_union_left,
        hpart s₂ (s₁ ∪ s₂) Finset.subset_union_right, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul ..).symm

private lemma separableSpace_closedAbsConvexHull_range {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (x : ℕ → E) :
    TopologicalSpace.SeparableSpace (closedAbsConvexHull 𝕜 (range x)) := by
  classical
  let B : Set E := closedAbsConvexHull 𝕜 (range x)
  let QCoeff := { p : (s : Finset ℕ) × (s → ℚ × ℚ) // ∑ i : p.1, ‖qDense 𝕜 (p.2 i)‖ ≤ 1 }
  let f : QCoeff → E := fun p ↦ ∑ i : p.val.1, qDense 𝕜 (p.val.2 i) • x i.val
  let C₀ : Set E := range f
  have hC₀_sub : C₀ ⊆ B := by
    rintro _ ⟨p, rfl⟩
    exact finset_sum_smul_mem_absConvex (zero_mem_closedAbsConvexHull_range x)
      absConvex_convexClosedHull Finset.univ (fun i ↦ qDense 𝕜 (p.val.2 i))
      (fun i : p.val.1 ↦ x i.val)
      (fun i _ ↦ subset_closedAbsConvexHull (mem_range_self i.val)) p.property
  have hS₀_closure : absConvexHull 𝕜 (range x) ⊆ closure C₀ := by
    intro z hz; obtain ⟨s, a, hsum, rfl⟩ := absConvexHull_range_subset_finset_sum x hz
    rw [mem_closure_iff_nhds]; intro U hU
    let ΦL : (s → 𝕜) →ₗ[𝕜] E :=
      { toFun := fun b ↦ ∑ i : s, b i • x i.val
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hΦ_mem : ΦL (fun i ↦ a i.val) = ∑ i ∈ s, a i • x i := by
      simp [ΦL, Finset.sum_attach s (fun i ↦ a i • x i)]
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.mp
      (ΦL.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (by rwa [hΦ_mem]))
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let a' : s → 𝕜 := fun i ↦ ((1 - η : ℝ) : 𝕜) * a i.val
    choose q hq using fun i : s ↦ exists_qDense_near (a' i)
      (lt_min (by positivity) (by positivity) : 0 < min (δ / 2) (η / (s.card + 1)))
    have hq_sum : ∑ i : s, ‖qDense 𝕜 (q i)‖ ≤ 1 := by
      calc ∑ i : s, ‖qDense 𝕜 (q i)‖
          ≤ ∑ i : s, (‖a' i‖ + η / (s.card + 1)) := Finset.sum_le_sum fun i _ ↦ by
            calc ‖qDense 𝕜 (q i)‖ = ‖a' i + (qDense 𝕜 (q i) - a' i)‖ := by ring_nf
              _ ≤ ‖a' i‖ + ‖qDense 𝕜 (q i) - a' i‖ := norm_add_le _ _
              _ ≤ ‖a' i‖ + η / (s.card + 1) := by gcongr; exact (hq i).le.trans (min_le_right _ _)
        _ = (1 - η) * ∑ i : s, ‖a i.val‖ + s.card * (η / (s.card + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              nsmul_eq_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [a', norm_mul, RCLike.norm_ofReal, abs_of_pos (sub_pos.mpr hη_lt1)]
        _ ≤ (1 - η) * 1 + s.card * (η / (s.card + 1)) := by
            have hsub_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη_lt1.le
            have hs_le : ∑ i : s, ‖a i.val‖ ≤ 1 := by
              simpa [Finset.sum_attach s (fun i ↦ ‖a i‖)] using hsum
            gcongr
        _ ≤ 1 := by
            have h1 : (s.card : ℝ) * (η / (s.card + 1)) ≤ η := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hη_pos]
            linarith
    have hq_dist : dist (fun i ↦ qDense 𝕜 (q i)) (fun i : s ↦ a i.val) < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro i; rw [dist_eq_norm]
      calc ‖qDense 𝕜 (q i) - a i.val‖
          = ‖(qDense 𝕜 (q i) - a' i) + (a' i - a i.val)‖ := by ring_nf
        _ ≤ ‖qDense 𝕜 (q i) - a' i‖ + ‖a' i - a i.val‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := by
            refine add_lt_add_of_lt_of_le ((hq i).trans_le (min_le_left _ _)) ?_
            have hdiff : a' i - a i.val = -((η : 𝕜) * a i.val) := by
              simp only [a', RCLike.ofReal_sub, RCLike.ofReal_one]; ring
            rw [hdiff, norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_pos hη_pos]
            have hai_le : ‖a i.val‖ ≤ 1 :=
              (Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) i.property).trans hsum
            exact ((mul_le_mul_of_nonneg_left hai_le hη_pos.le).trans_eq (mul_one η)).trans
              (min_le_right _ _)
        _ = δ := add_halves δ
    exact ⟨f ⟨⟨s, q⟩, hq_sum⟩, hδU hq_dist, mem_range_self _⟩
  have hB_closure : B ⊆ closure C₀ := by
    have heq : B = closure (absConvexHull 𝕜 (range x)) :=
      closedAbsConvexHull_eq_closure_absConvexHull
    rw [heq]; exact closure_minimal hS₀_closure isClosed_closure
  refine ⟨⟨Subtype.val ⁻¹' C₀, (countable_range f).preimage Subtype.coe_injective, ?_⟩⟩
  rw [dense_iff_closure_eq, eq_univ_iff_forall]; rintro ⟨b, hbB⟩
  rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_subtype_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  obtain ⟨c, hcV, hcC₀⟩ := mem_closure_iff_nhds.mp (hB_closure hbB) V hV
  exact ⟨⟨c, hC₀_sub hcC₀⟩, hVU hcV, hcC₀⟩

private lemma exists_countable_absConvex_nhds_basis_on_disk {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {B : Set E}
    (hB0 : (0 : E) ∈ B) [TopologicalSpace.MetrizableSpace B] :
    ∃ U : ℕ → Set E, (∀ k, U k ∈ 𝓝 (0 : E) ∧ IsClosed (U k) ∧ AbsConvex 𝕜 (U k)) ∧
      ∀ φ : StrongDual 𝕜 E, ∀ ε > 0, ∃ k : ℕ, ∀ z ∈ U k ∩ B, ‖φ z‖ ≤ ε := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  obtain ⟨W, hW_basis⟩ := Filter.exists_antitone_basis (𝓝 (⟨0, hB0⟩ : B))
  have hchoose (k : ℕ) : ∃ Uk : Set E, (Uk ∈ 𝓝 (0 : E) ∧ IsClosed Uk ∧ AbsConvex 𝕜 Uk) ∧
      (Subtype.val ⁻¹' Uk : Set B) ⊆ W k := by
    have hmem : W k ∈ Filter.comap (Subtype.val : B → E) (𝓝 0) := by
      have hw := hW_basis.mem k; rwa [nhds_subtype_eq_comap] at hw
    obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hmem
    obtain ⟨Uk, hUk, hUkV⟩ := (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.mp hV
    exact ⟨Uk, hUk, (preimage_mono hUkV).trans hVW⟩
  choose U hU hUW using hchoose; refine ⟨U, hU, fun φ ε hε ↦ ?_⟩
  let S : Set E := { z : E | ‖φ z‖ ≤ ε }
  have hS_nhds : S ∈ 𝓝 (0 : E) :=
    (continuous_norm.comp φ.continuous).continuousAt.preimage_mem_nhds
      (show Iic ε ∈ 𝓝 ‖φ 0‖ by simpa [map_zero] using Iic_mem_nhds hε)
  have hSB : (Subtype.val ⁻¹' S : Set B) ∈ 𝓝 (⟨0, hB0⟩ : B) := by
    rw [nhds_subtype_eq_comap]; exact Filter.preimage_mem_comap hS_nhds
  obtain ⟨k, hk⟩ := hW_basis.mem_iff.mp hSB
  exact ⟨k, fun z ⟨hzU, hzB⟩ ↦ hk (hUW k (a := ⟨z, hzB⟩) hzU)⟩

private lemma hahnBanach_split_on_disk {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    {B : Set E} (hB0 : (0 : E) ∈ B) (hB_abs : AbsConvex 𝕜 B) (hB_bdd : IsVonNBounded 𝕜 B)
    {U : Set E} (hU_nhds : U ∈ 𝓝 (0 : E)) (hU_abs : AbsConvex 𝕜 U) (φ : StrongDual 𝕜 E)
    {ε : ℝ} (hε : 0 < ε) (hφU : ∀ z ∈ U ∩ B, ‖φ z‖ ≤ ε) :
    let p : Seminorm 𝕜 E :=
      gaugeSeminorm hU_abs.1 (hU_abs.2.lift ℝ) (absorbent_nhds_zero hU_nhds)
    ∃ ψ₂ : StrongDual 𝕜 p.LocalCompletion, ∀ b ∈ B, ‖φ b - ψ₂ (p.toLocalCompletion b)‖ ≤ ε := by
  intro p
  let _ : IsBoundedDisk B := isBoundedDisk_of_absConvex hB0 hB_abs hB_bdd
  let _ := DiskSpan.normedSpaceOfBalanced B hB_abs.1
  have hle_diag (z : DiskSpan B) : ‖φ (z : E)‖ ≤ ε * ‖z‖ + ε * p (z : E) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let r : ℝ := ‖z‖ + δ / (2 * ε); let s : ℝ := p (z : E) + δ / (2 * ε)
    have hr : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg z) (by positivity)
    have hs : 0 < s := add_pos_of_nonneg_of_pos (apply_nonneg p (z : E)) (by positivity)
    let M : ℝ := r + s; have hM : 0 < M := add_pos hr hs
    obtain ⟨b, hbB, hzb⟩ :=
      DiskSpan.norm_lt_imp_mem_smul (lt_add_of_pos_right ‖z‖ (by positivity) : ‖z‖ < r)
    have hMinvB : (M : ℝ)⁻¹ • (z : E) ∈ B := by
      have heq : (M : ℝ)⁻¹ • (z : E) = ((r / M : ℝ) : 𝕜) • b := by
        dsimp only at hzb
        rw [← hzb, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, show M⁻¹ * r = r / M by ring]
      rw [heq]; refine hB_abs.1.smul_mem ?_ hbB
      rw [RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hr.le hM.le), div_le_one hM]; linarith [hs]
    have hsinvU : s⁻¹ • (z : E) ∈ U :=
      setOfPred_gauge_lt_one_subset_self (hU_abs.2.lift ℝ) (mem_of_mem_nhds hU_nhds)
        (absorbent_nhds_zero hU_nhds) <| by
        change gauge U (s⁻¹ • (z : E)) < 1
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hs.le), smul_eq_mul]
        change s⁻¹ * p (z : E) < 1
        rw [inv_mul_lt_one₀ hs]; dsimp [s]; linarith [show (0 : ℝ) < δ / (2 * ε) by positivity]
    have hMinvU : (M : ℝ)⁻¹ • (z : E) ∈ U := by
      have heq : (M : ℝ)⁻¹ • (z : E) = ((s / M : ℝ) : 𝕜) • (s⁻¹ • (z : E)) := by
        rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
          show (s / M) * s⁻¹ = M⁻¹ by field_simp [hM.ne', hs.ne']]
      rw [heq]; refine hU_abs.1.smul_mem ?_ hsinvU
      rw [RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hs.le hM.le), div_le_one hM]; linarith [hr]
    have hbound := hφU ((M : ℝ)⁻¹ • (z : E)) ⟨hMinvU, hMinvB⟩
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM] at hbound
    calc ‖φ (z : E)‖ ≤ ε * M := by linarith
      _ = ε * ‖z‖ + ε * p (z : E) + δ := by dsimp [M, r, s]; field_simp [hε.ne']; ring
  let εnn : ℝ≥0 := ⟨ε, hε.le⟩
  let N : Seminorm 𝕜 (DiskSpan B × E) :=
    εnn • ((normSeminorm 𝕜 (DiskSpan B)).comp (LinearMap.fst 𝕜 (DiskSpan B) E)) +
      εnn • (p.comp (LinearMap.snd 𝕜 (DiskSpan B) E))
  let Δ : Submodule 𝕜 (DiskSpan B × E) :=
    { carrier := { x : DiskSpan B × E | (x.1 : E) = x.2 }, zero_mem' := rfl
      add_mem' := fun {a b} ha hy ↦ by
        change ((a.1 + b.1 : DiskSpan B) : E) = a.2 + b.2; rw [DiskSpan.coe_add, ha, hy]
      smul_mem' := fun c x hx ↦ by
        change ((c • x.1 : DiskSpan B) : E) = c • x.2
        rw [DiskSpan.coe_smulOfNormedSpace B hB_abs.1, hx] }
  let f : Module.Dual 𝕜 Δ :=
    { toFun := fun x ↦ φ x.val.2, map_add' := fun x y ↦ map_add φ x.val.2 y.val.2,
      map_smul' := fun c x ↦ map_smul φ c x.val.2 }
  obtain ⟨g, hg_ext, hg_le⟩ := Module.Dual.exists_extension_of_le_seminorm Δ f (p := N) fun x ↦ by
    have hxeq : (x.val.1 : E) = x.val.2 := x.property
    change ‖φ x.val.2‖ ≤ ε * ‖x.val.1‖ + ε * p x.val.2; rw [← hxeq]; exact hle_diag x.val.1
  let ψ₂L : E →ₗ[𝕜] 𝕜 := g.comp (LinearMap.inr 𝕜 (DiskSpan B) E)
  have hψ₂_le : ∀ v : E, ‖ψ₂L v‖ ≤ ε * p v := fun v ↦ by
    have hgv := hg_le (0, v)
    change ‖ψ₂L v‖ ≤ ε * ‖(0 : DiskSpan B)‖ + ε * p v at hgv; simpa using hgv
  refine ⟨p.localCompletionLift ψ₂L ε hψ₂_le, fun b hbB ↦ ?_⟩
  let zb : DiskSpan B := DiskSpan.ofMem B (Submodule.subset_span hbB)
  have hg_diag : g (zb, b) = φ b := hg_ext ⟨(zb, b), rfl⟩
  have hsplit : g (zb, b) = g (zb, 0) + ψ₂L b := by
    have heq : (zb, b) = (zb, (0 : E)) + ((0 : DiskSpan B), b) := by ext <;> simp
    rw [heq, map_add]; rfl
  have hψ₁_le : ‖g (zb, 0)‖ ≤ ε := by
    have hgz := hg_le (zb, 0)
    change ‖g (zb, 0)‖ ≤ ε * ‖zb‖ + ε * p 0 at hgz; rw [map_zero, mul_zero, add_zero] at hgz
    exact hgz.trans (mul_le_of_le_one_right hε.le (DiskSpan.norm_le_one_of_mem hbB))
  rw [p.localCompletionLift_apply_toLocalCompletion, ← hg_diag, hsplit]
  simpa [sub_eq_add_neg] using hψ₁_le

private lemma ruess_ellOne_of_quotient {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [ConvenientSpace E]
    (p : Seminorm 𝕜 E) (π : E →L[𝕜] p.LocalCompletion) {y : ℕ → E}
    (hy_bdd : IsVonNBounded 𝕜 (range y)) (hpi : lp.IsEllOneSeq 𝕜 (π ∘ y)) :
    lp.IsEllOneSeq 𝕜 y := by
  obtain ⟨e_hat, he_hat⟩ := hpi.onto_of_completeSpace
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range y)).topologicalClosure
  let Z_hat : Submodule 𝕜 p.LocalCompletion := (Submodule.span 𝕜 (range (π ∘ y))).topologicalClosure
  have hZ_map : ∀ z ∈ Z, π z ∈ Z_hat := fun z hz ↦ by
    have hspan : Submodule.span 𝕜 (range y) ≤ Submodule.comap π.toLinearMap Z_hat := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    exact ((Submodule.span 𝕜 (range (π ∘ y))).isClosed_topologicalClosure.preimage
      π.continuous).closure_subset_iff.2 hspan hz
  let Ψ : Z →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    e_hat.toContinuousLinearMap.comp
      ((π.comp Z.subtypeL).codRestrict Z_hat fun z ↦ hZ_map z.val z.property)
  have hΨ_single (n : ℕ) :
      Ψ ⟨y n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩ =
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := by change e_hat ⟨π (y n), _⟩ = _; exact he_hat n
  let TZ : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] Z :=
    (lpOneFamilyCLM y hy_bdd).codRestrict Z (lp.lpOneFamilyCLM_mem_topologicalClosure y hy_bdd)
  have hTZ_single (n : ℕ) : TZ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) =
      ⟨y n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩ :=
    Subtype.ext (by
      change lpOneFamilyCLM y hy_bdd (lp.single 1 n 1) = y n; rw [lpOneFamilyCLM_single, one_smul])
  have hleft (z : Z) : TZ (Ψ z) = z := by
    refine (isClosed_eq (TZ.continuous.comp Ψ.continuous) continuous_id).closure_subset_iff.2
      (fun z hz ↦ ?_) (dense_span_comap_topologicalClosure y z)
    have hmem : ∀ u (hu : u ∈ Submodule.span 𝕜 (range y)),
        TZ (Ψ ⟨u, Submodule.le_topologicalClosure _ hu⟩) =
          ⟨u, Submodule.le_topologicalClosure _ hu⟩ := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨n, rfl⟩ := h; rw [hΨ_single, hTZ_single]
      | zero =>
        have h0 : (⟨0, Submodule.le_topologicalClosure _ (Submodule.zero_mem _)⟩ : Z) = 0 := rfl
        rw [h0, map_zero, map_zero]
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        have hadd : (⟨u₁ + u₂, Submodule.le_topologicalClosure _ (add_mem hu₁ hu₂)⟩ : Z) =
            ⟨u₁, Submodule.le_topologicalClosure _ hu₁⟩ +
              ⟨u₂, Submodule.le_topologicalClosure _ hu₂⟩ := rfl
        rw [hadd, map_add, map_add, ih₁, ih₂]
      | smul c u hu ih =>
        have hsm : (⟨c • u, Submodule.le_topologicalClosure _ (Submodule.smul_mem _ c hu)⟩ : Z) =
            c • ⟨u, Submodule.le_topologicalClosure _ hu⟩ := rfl
        rw [hsm, map_smul, map_smul, ih]
    exact hmem z.val hz
  have hright (w : lp (fun _ : ℕ ↦ 𝕜) 1) : Ψ (TZ w) = w := by
    have hsub : finitelySupportedLpOne 𝕜 ℕ ≤
        LinearMap.ker ((Ψ.comp TZ).toLinearMap - LinearMap.id) := fun v hv ↦ by
      change Ψ (TZ v) - v = 0
      rw [lp.lp_eq_finset_sum_single (𝕜 := 𝕜) v hv, map_sum, map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, map_smul, hTZ_single, hΨ_single]
    exact (isClosed_eq (Ψ.continuous.comp TZ.continuous) continuous_id).closure_subset_iff.2
      (fun _ hw ↦ sub_eq_zero.mp (hsub hw)) (dense_finitelySupportedLpOne 𝕜 ℕ w)
  let topEquivL : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    { toLinearEquiv := Submodule.topEquiv, continuous_toFun := continuous_subtypeVal,
      continuous_invFun := continuous_id.subtype_mk _ }
  exact ⟨⊤, (ContinuousLinearEquiv.ofContinuousLinearMap Ψ TZ (ContinuousLinearMap.ext hright)
    (ContinuousLinearMap.ext hleft)).trans topEquivL.symm, fun n ↦ hΨ_single n⟩

end RuessHelpers

section RuessTheorem

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [ConvenientSpace E]

/-- **Ruess's Rosenthal-Property Theorem (2014)**: if `E` is a Hausdorff locally convex convenient
space over `𝕜 ∈ {ℝ, ℂ}` in which every separable von Neumann bounded subset `s` is metrizable
(`TopologicalSpace.MetrizableSpace s`), then `E` has `HasRosenthalProperty 𝕜 E`. -/
theorem HasRosenthalProperty.of_convenientSpace_of_metrizable
    (hmetr : ∀ s : Set E, TopologicalSpace.SeparableSpace s → IsVonNBounded 𝕜 s →
      TopologicalSpace.MetrizableSpace s) : HasRosenthalProperty 𝕜 E := by
  classical
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  let B : Set E := closedAbsConvexHull 𝕜 (range x)
  have hB0 : (0 : E) ∈ B := zero_mem_closedAbsConvexHull_range x
  have hB_abs : AbsConvex 𝕜 B := absConvex_convexClosedHull
  have hB_bdd : IsVonNBounded 𝕜 B := hx.closedAbsConvexHull
  have : TopologicalSpace.SeparableSpace B := separableSpace_closedAbsConvexHull_range x
  have : TopologicalSpace.MetrizableSpace B := hmetr B inferInstance hB_bdd
  obtain ⟨U, hU, hU_basis⟩ := exists_countable_absConvex_nhds_basis_on_disk (𝕜 := 𝕜) hB0
  let p : ℕ → Seminorm 𝕜 E := fun k ↦
    gaugeSeminorm (hU k).2.2.1 ((hU k).2.2.2.lift ℝ) (absorbent_nhds_zero (hU k).1)
  let π : ∀ k : ℕ, E →L[𝕜] (p k).LocalCompletion := fun k ↦
    { toLinearMap := (p k).toLocalCompletion
      cont := (p k).continuous_toLocalCompletion
        (continuous_gauge ((hU k).2.2.2.lift ℝ) (hU k).1) }
  by_cases hell1 : ∃ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ lp.IsEllOneSeq 𝕜 (π k ∘ x ∘ φ)
  · obtain ⟨k, φ, hφ, hpi⟩ := hell1
    exact ⟨φ, hφ, Or.inr (ruess_ellOne_of_quotient (p k) (π k)
      (hx.subset (range_comp_subset_range φ x)) hpi)⟩
  · push Not at hell1
    let P (k : ℕ) (φ : ℕ → ℕ) : Prop := WeakSpace.IsWeaklyCauchySeq 𝕜 (π k ∘ x ∘ φ)
    have hP_shift (k : ℕ) (φ : ℕ → ℕ) (hk : P k (fun n ↦ φ (n + k))) : P k φ := fun ψ ↦ by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hk ψ) ε hε
      refine ⟨N + k, fun m hm n hn ↦ ?_⟩
      simpa only [Function.comp_apply, Nat.sub_add_cancel (by omega : k ≤ m),
        Nat.sub_add_cancel (by omega : k ≤ n)] using hN (m - k) (by omega) (n - k) (by omega)
    obtain ⟨σ, hσ, hPσ⟩ := exists_diagonal_subseq (fun _ _ _ h hψ ↦ h.comp_strictMono hψ)
      hP_shift fun k φ hφ ↦ by
        have hbdd_normed : IsBounded (range (π k ∘ x ∘ φ)) := by
          rw [← NormedSpace.isVonNBounded_iff (E := (p k).LocalCompletion) 𝕜, range_comp]
          exact (hx.subset (range_comp_subset_range φ x)).image (π k)
        obtain ⟨ψ, hψ, hor⟩ :=
          NormedSpace.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq (𝕜 := 𝕜) hbdd_normed
        exact hor.elim (fun hwc ↦ ⟨ψ, hψ, hwc⟩)
          (fun hell ↦ False.elim (hell1 k (φ ∘ ψ) (hφ.comp hψ) hell))
    refine ⟨σ, hσ, Or.inl fun φ ↦ ?_⟩
    rw [Metric.cauchySeq_iff]; intro δ hδ; have hε : 0 < δ / 3 := by positivity
    obtain ⟨k, hkU⟩ := hU_basis φ (δ / 3) hε
    obtain ⟨ψ₂, hψ₂⟩ := hahnBanach_split_on_disk hB0 hB_abs hB_bdd (hU k).1 (hU k).2.2 φ hε hkU
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hPσ k ψ₂) (δ / 3) hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_err : dist (φ (x (σ m))) (ψ₂ (π k (x (σ m)))) ≤ δ / 3 := by
      rw [dist_eq_norm]; exact hψ₂ (x (σ m)) (subset_closedAbsConvexHull (mem_range_self (σ m)))
    have hn_err : dist (ψ₂ (π k (x (σ n)))) (φ (x (σ n))) ≤ δ / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact hψ₂ (x (σ n)) (subset_closedAbsConvexHull (mem_range_self (σ n)))
    have hmid : dist (ψ₂ (π k (x (σ m)))) (ψ₂ (π k (x (σ n)))) < δ / 3 := hN m hm n hn
    have htri := dist_triangle4 (φ (x (σ m))) (ψ₂ (π k (x (σ m)))) (ψ₂ (π k (x (σ n))))
      (φ (x (σ n)))
    dsimp only [Function.comp_apply]; linarith

/-- **Ruess's Rosenthal-Property Theorem (2014)** combining `HasRosenthalProperty 𝕜 E` and the
`lpOneFamilyCLM` surjectivity `S = ⊤` for all `ℓ¹`-sequences in `E`. -/
theorem ruess_rosenthalProperty_of_convenientSpace
    (hmetr : ∀ s : Set E, TopologicalSpace.SeparableSpace s → IsVonNBounded 𝕜 s →
      TopologicalSpace.MetrizableSpace s) :
    HasRosenthalProperty 𝕜 E ∧
      ∀ (x : ℕ → E) (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
        (e : (Submodule.span 𝕜 (range x)).topologicalClosure ≃L[𝕜] S),
        (∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
            lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) → S = ⊤ :=
  ⟨HasRosenthalProperty.of_convenientSpace_of_metrizable hmetr,
    fun _ S e he ↦ lp.IsEllOneSeq.submodule_eq_top_of_convenientSpace S e he⟩

end RuessTheorem

section RuessLocalCompleteness

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [IsLocallyComplete 𝕜 E]

/-- **Ruess's Theorem (2014)** formulated with `[IsLocallyComplete 𝕜 E]`: every Hausdorff locally
complete locally convex space in which every separable von Neumann bounded subset is metrizable
has `HasRosenthalProperty 𝕜 E`. -/
theorem HasRosenthalProperty.of_isLocallyComplete_of_metrizable
    (hmetr : ∀ s : Set E, TopologicalSpace.SeparableSpace s → IsVonNBounded 𝕜 s →
      TopologicalSpace.MetrizableSpace s) : HasRosenthalProperty 𝕜 E := by
  have : ConvenientSpace E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).mp inferInstance
  exact HasRosenthalProperty.of_convenientSpace_of_metrizable hmetr

/-- **Ruess's Theorem (2014)** formulated with `[IsLocallyComplete 𝕜 E]`, yielding both
`HasRosenthalProperty 𝕜 E` and surjectivity `S = ⊤` for all `ℓ¹`-sequences. -/
theorem ruess_rosenthalProperty_of_isLocallyComplete
    (hmetr : ∀ s : Set E, TopologicalSpace.SeparableSpace s → IsVonNBounded 𝕜 s →
      TopologicalSpace.MetrizableSpace s) :
    HasRosenthalProperty 𝕜 E ∧
      ∀ (x : ℕ → E) (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
        (e : (Submodule.span 𝕜 (range x)).topologicalClosure ≃L[𝕜] S),
        (∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
            lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) → S = ⊤ := by
  have : ConvenientSpace E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).mp inferInstance
  exact ruess_rosenthalProperty_of_convenientSpace hmetr

end RuessLocalCompleteness
end LocallyConvex

/-! ### Section 4: Nicolescu's 1981 Complemented `ℓ¹`-Subsequence Theorem -/

namespace lp

section NicolescuHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma lp_hasSum_norm_one (y : lp (fun _ : ℕ ↦ 𝕜) 1) : HasSum (fun i ↦ ‖y i‖) ‖y‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) y

private noncomputable def sepStep {K : Set (lp (fun _ : ℕ ↦ 𝕜) 1)} {ε : ℝ}
    (hcov : ∀ t : Set (lp (fun _ : ℕ ↦ 𝕜) 1), t.Finite → ¬ K ⊆ ⋃ y ∈ t, Metric.ball y ε)
    (k : ℕ) (s : { f : Fin k → lp (fun _ : ℕ ↦ 𝕜) 1 //
      (∀ i, f i ∈ K) ∧ ∀ i j, i ≠ j → ε ≤ ‖f i - f j‖ }) :
    { f : Fin (k + 1) → lp (fun _ : ℕ ↦ 𝕜) 1 //
      (∀ i, f i ∈ K) ∧ ∀ i j, i ≠ j → ε ≤ ‖f i - f j‖ } := by
  classical
  have hex : ∃ w ∈ K, ∀ i : Fin k, ε ≤ ‖s.val i - w‖ := by
    have hnot := hcov (Finset.univ.image s.val : Set (lp (fun _ : ℕ ↦ 𝕜) 1))
      (Finset.finite_toSet _)
    rw [not_subset] at hnot; obtain ⟨w, hwK, hw_not⟩ := hnot
    simp only [mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists, not_and, Metric.mem_ball, not_lt, dist_eq_norm] at hw_not
    exact ⟨w, hwK, fun i ↦ by simpa only [norm_sub_rev] using hw_not (s.val i) ⟨i, rfl⟩⟩
  let w := hex.choose; have hw := hex.choose_spec
  exact ⟨fun i ↦ if hi : i.val < k then s.val ⟨i.val, hi⟩ else w,
    fun i ↦ by
      dsimp only; split_ifs with hi
      · exact s.property.1 _
      · exact hw.1,
    fun i j hij ↦ by
      dsimp only
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp only [hi, hj, ↓reduceDIte]
      · exact s.property.2 _ _ fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      · exact hw.2 ⟨i.val, hi⟩
      · rw [norm_sub_rev]; exact hw.2 ⟨j.val, hj⟩
      · exact False.elim (hij (Fin.ext (by omega)))⟩

private noncomputable def sepRec {K : Set (lp (fun _ : ℕ ↦ 𝕜) 1)} {ε : ℝ}
    (hcov : ∀ t : Set (lp (fun _ : ℕ ↦ 𝕜) 1), t.Finite → ¬ K ⊆ ⋃ y ∈ t, Metric.ball y ε) :
    ∀ k : ℕ, { f : Fin k → lp (fun _ : ℕ ↦ 𝕜) 1 //
      (∀ i, f i ∈ K) ∧ ∀ i j, i ≠ j → ε ≤ ‖f i - f j‖ }
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1 => sepStep hcov k (sepRec hcov k)

private lemma exists_separated_seq_of_not_isCompact_closure
    {K : Set (lp (fun _ : ℕ ↦ 𝕜) 1)} (hK_ncpt : ¬ IsCompact (closure K)) :
    ∃ ε > 0, ∃ z : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1,
      (∀ n, z n ∈ K) ∧ ∀ i j, i ≠ j → ε ≤ ‖z i - z j‖ := by
  classical
  have hntb : ¬ TotallyBounded K := fun htb ↦
    hK_ncpt (htb.closure.isCompact_of_isComplete isClosed_closure.isComplete)
  rw [Metric.totallyBounded_iff] at hntb; push Not at hntb; obtain ⟨ε, hε, hcov⟩ := hntb
  let z : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ (sepRec hcov (n + 1)).val ⟨n, Nat.lt_succ_self n⟩
  have hrec_eq (k j : ℕ) (hjk : j < k) : (sepRec hcov k).val ⟨j, hjk⟩ = z j := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hj : j = k
      · subst hj; rfl
      · have hcast : (sepRec hcov (k + 1)).val ⟨j, hjk⟩ = (sepRec hcov k).val ⟨j, by omega⟩ := by
          dsimp only [sepRec, sepStep]; simp [show j < k by omega]
        exact hcast.trans (ih (by omega))
  refine ⟨ε, hε, z, fun n ↦ (sepRec hcov (n + 1)).property.1 ⟨n, Nat.lt_succ_self n⟩,
    fun i j hij ↦ ?_⟩
  let m := max i j + 1; rw [← hrec_eq m i (by omega), ← hrec_eq m j (by omega)]
  exact (sepRec hcov m).property.2 ⟨i, by omega⟩ ⟨j, by omega⟩
    fun h ↦ hij (by simpa using congrArg Fin.val h)

private lemma exists_pointwise_limit_subseq {z : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ n, ‖z n‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) 1),
      StrictMono σ ∧ ‖c‖ ≤ M ∧ ∀ i, Tendsto (fun n ↦ z (σ n) i) atTop (𝓝 (c i)) := by
  let P (i : ℕ) (φ : ℕ → ℕ) : Prop := ∃ l : 𝕜, Tendsto (fun n ↦ z (φ n) i) atTop (𝓝 l)
  obtain ⟨σ, hσ, hPσ⟩ := exists_diagonal_subseq (P := P)
    (fun _ _ _ ⟨l, hl⟩ hψ ↦ ⟨l, hl.comp hψ.tendsto_atTop⟩)
    (fun i _ ⟨l, hl⟩ ↦ ⟨l, (tendsto_add_atTop_iff_nat i).mp hl⟩) fun i φ _ ↦ by
      have hmem (n : ℕ) : z (φ n) i ∈ Metric.closedBall (0 : 𝕜) M := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lp.norm_apply_le_norm one_ne_zero (z (φ n)) i).trans (hz (φ n))
      obtain ⟨l, -, ψ, hψ, hl⟩ := (isCompact_closedBall (0 : 𝕜) M).isSeqCompact hmem
      exact ⟨ψ, hψ, l, hl⟩
  choose cFun hcFun using hPσ
  have hsum_le (s : Finset ℕ) : ∑ i ∈ s, ‖cFun i‖ ^ (1 : ℝ≥0∞).toReal ≤ M := by
    have hlim := tendsto_finset_sum_nhds s fun i _ ↦ (hcFun i).norm
    have hle_n (n : ℕ) : ∑ i ∈ s, ‖z (σ n) i‖ ≤ M := by
      have hs := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) (z (σ n)) s
      simp only [ENNReal.toReal_one, Real.rpow_one] at hs; exact hs.trans (hz (σ n))
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      le_of_tendsto hlim (Eventually.of_forall hle_n)
  exact ⟨σ, ⟨cFun, memℓp_gen' hsum_le⟩, hσ, lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) hM
    fun s ↦ by simpa only [ENNReal.toReal_one, Real.rpow_one, lp.coe_mk] using hsum_le s, hcFun⟩

private lemma exists_disjoint_block_subseq {v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1} {ε η : ℝ} {N₀ : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ ε / 12) (hN₀ : ∀ n ≥ N₀, ε / 2 ≤ ‖v n‖)
    (hv_lim : ∀ i, Tendsto (fun n ↦ v n i) atTop (𝓝 0)) (m₀ : ℕ) :
    ∃ (m n : ℕ → ℕ), StrictMono m ∧ StrictMono n ∧ m 0 = m₀ ∧ (∀ k, N₀ ≤ n k) ∧
      (∀ k, ∑ i ∈ Finset.range (m k), ‖v (n k) i‖ < η / 2) ∧
      (∀ k, ‖v (n k)‖ - ∑ i ∈ Finset.range (m (k + 1)), ‖v (n k) i‖ < η / 2) ∧
      (∀ k, ε / 3 ≤ ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖v (n k) i‖) := by
  have hpickN (m prev : ℕ) : ∃ n : ℕ, prev + 1 ≤ n ∧ ∑ i ∈ Finset.range m, ‖v n i‖ < η / 2 := by
    have htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range m, ‖v n i‖) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_nhds (Finset.range m) fun i _ ↦ (hv_lim i).norm
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (η / 2) (by positivity)
    exact ⟨max K (prev + 1), le_max_right _ _, by
      simpa [Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
        hK (max K (prev + 1)) (le_max_left _ _)⟩
  have hpickM (n m : ℕ) :
      ∃ m' : ℕ, m + 1 ≤ m' ∧ ‖v n‖ - ∑ i ∈ Finset.range m', ‖v n i‖ < η / 2 := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (lp_hasSum_norm_one (v n)).tendsto_sum_nat
      (η / 2) (by positivity)
    have hsub := hK (max K (m + 1)) (le_max_left _ _); rw [Real.dist_eq, abs_sub_lt_iff] at hsub
    exact ⟨max K (m + 1), le_max_right _ _, by linarith⟩
  let step (p : ℕ × ℕ) : ℕ × ℕ :=
    let n := (hpickN p.1 p.2).choose; ((hpickM n p.1).choose, n)
  let seq : ℕ → ℕ × ℕ := Nat.rec (m₀, N₀) (fun _ p ↦ step p)
  let m : ℕ → ℕ := fun k ↦ (seq k).1; let n : ℕ → ℕ := fun k ↦ (seq (k + 1)).2
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hpickM (n k) (m k)).choose_spec.1
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hpickN (m (k + 1)) (seq (k + 1)).2).choose_spec.1
  have hn_ge (k : ℕ) : N₀ ≤ n k := by
    induction k with
    | zero => have h := (hpickN (m 0) N₀).choose_spec.1; change N₀ + 1 ≤ n 0 at h; omega
    | succ k ih => exact ih.trans (hn_mono (Nat.lt_succ_self k)).le
  refine ⟨m, n, hm_mono, hn_mono, rfl, hn_ge,
    fun k ↦ (hpickN (m k) (seq k).2).choose_spec.2,
    fun k ↦ (hpickM (n k) (m k)).choose_spec.2, fun k ↦ ?_⟩
  have hsplit : ∑ i ∈ Finset.range (m (k + 1)), ‖v (n k) i‖ =
      ∑ i ∈ Finset.range (m k), ‖v (n k) i‖ + ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖v (n k) i‖ := by
    simp_rw [Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive (fun i ↦ ‖v (n k) i‖) (Nat.zero_le _)
      (hm_mono (Nat.lt_succ_self k)).le).symm
  have hhead := (hpickN (m k) (seq k).2).choose_spec.2
  have htail := (hpickM (n k) (m k)).choose_spec.2; linarith [hN₀ (n k) (hn_ge k)]

private lemma block_ellOne_lower_bound {c : lp (fun _ : ℕ ↦ 𝕜) 1}
    {v y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1} {m : ℕ → ℕ} {ε η : ℝ} (hη_le1 : η ≤ ε / 12)
    (hy_eq : ∀ k, y k = c + v k) (hm_mono : StrictMono m)
    (hc_tail : ‖c‖ - ∑ i ∈ Finset.range (m 0), ‖c i‖ < η)
    (hv_head : ∀ k, ∑ i ∈ Finset.range (m k), ‖v k i‖ < η / 2)
    (hv_tail : ∀ k, ‖v k‖ - ∑ i ∈ Finset.range (m (k + 1)), ‖v k i‖ < η / 2)
    (hv_block : ∀ k, ε / 3 ≤ ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖v k i‖) :
    let I : ℕ → Finset ℕ := fun k ↦ Finset.Ico (m k) (m (k + 1))
    (Pairwise fun j k ↦ Disjoint (I j) (I k)) ∧
      (∀ S : Finset ℕ, ∑ k ∈ S, ∑ i ∈ I k, ‖c i‖ ≤ η) ∧
      (∀ (j : ℕ) (S : Finset ℕ), j ∉ S → ∑ k ∈ S, ∑ i ∈ I k, ‖v j i‖ ≤ η) ∧
      (∀ (s : Finset ℕ) (α : ℕ → 𝕜), (ε / 6) * ∑ k ∈ s, ‖α k‖ ≤ ‖∑ k ∈ s, α k • y k‖) := by
  intro I
  have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := fun j k hjk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hlt
    · refine Finset.disjoint_left.mpr fun i hi hj ↦ ?_
      have hi2 := (Finset.mem_Ico.mp hi).2; have hj1 := (Finset.mem_Ico.mp hj).1
      have hle := hm_mono.monotone (show j + 1 ≤ k by omega); omega
    · exact (hjk rfl).elim
    · refine Finset.disjoint_left.mpr fun i hi hj ↦ ?_
      have hi1 := (Finset.mem_Ico.mp hi).1; have hj2 := (Finset.mem_Ico.mp hj).2
      have hle := hm_mono.monotone (show k + 1 ≤ j by omega); omega
  have hc_sum_ico (S : Finset ℕ) : ∑ k ∈ S, ∑ i ∈ I k, ‖c i‖ ≤ η := by
    have hdisj : Disjoint (Finset.range (m 0)) (S.biUnion I) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        rw [Finset.mem_range] at hi1; obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp hi2
        have hle := hm_mono.monotone (Nat.zero_le k); have hik1 := (Finset.mem_Ico.mp hik).1; omega
    have hbiu : ∑ k ∈ S, ∑ i ∈ I k, ‖c i‖ = ∑ i ∈ S.biUnion I, ‖c i‖ :=
      (Finset.sum_biUnion fun j _ k _ hjk ↦ hI_disj hjk).symm
    have htotal : ∑ i ∈ Finset.range (m 0), ‖c i‖ + ∑ i ∈ S.biUnion I, ‖c i‖ ≤ ‖c‖ := by
      rw [← Finset.sum_union hdisj, ← (lp_hasSum_norm_one c).tsum_eq]
      exact (lp_hasSum_norm_one c).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    linarith [hbiu]
  have hv_sum_ico (j : ℕ) (S : Finset ℕ) (hjS : j ∉ S) : ∑ k ∈ S, ∑ i ∈ I k, ‖v j i‖ ≤ η := by
    let T := S.biUnion I; let T₁ := T.filter (· < m j); let T₂ := T.filter (m (j + 1) ≤ ·)
    have hbiu : ∑ k ∈ S, ∑ i ∈ I k, ‖v j i‖ = ∑ i ∈ T, ‖v j i‖ :=
      (Finset.sum_biUnion fun a _ b _ hab ↦ hI_disj hab).symm
    have hT_sub : T ⊆ T₁ ∪ T₂ := fun i hiT ↦ by
      obtain ⟨k, hkS, hik⟩ := Finset.mem_biUnion.mp hiT
      have hkj : k ≠ j := fun h ↦ hjS (h ▸ hkS)
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiT,
          (Finset.mem_Ico.mp hik).2.trans_le (hm_mono.monotone (show k + 1 ≤ j by omega))⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiT,
          (hm_mono.monotone (show j + 1 ≤ k by omega)).trans (Finset.mem_Ico.mp hik).1⟩)
    have hT12_disj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
      have hlt := hm_mono (show j < j + 1 by omega); omega
    have hT1_le : ∑ i ∈ T₁, ‖v j i‖ ≤ ∑ i ∈ Finset.range (m j), ‖v j i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) fun _ _ _ ↦ norm_nonneg _
    have hT2_disj : Disjoint (Finset.range (m (j + 1))) T₂ :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        rw [Finset.mem_range] at hi1; have h2 := (Finset.mem_filter.mp hi2).2; omega
    have hT2_le : ∑ i ∈ T₂, ‖v j i‖ ≤ ‖v j‖ - ∑ i ∈ Finset.range (m (j + 1)), ‖v j i‖ := by
      have htot : ∑ i ∈ Finset.range (m (j + 1)), ‖v j i‖ + ∑ i ∈ T₂, ‖v j i‖ ≤ ‖v j‖ := by
        rw [← Finset.sum_union hT2_disj, ← (lp_hasSum_norm_one (v j)).tsum_eq]
        exact (lp_hasSum_norm_one (v j)).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      linarith
    have hT_le : ∑ i ∈ T, ‖v j i‖ ≤ ∑ i ∈ T₁, ‖v j i‖ + ∑ i ∈ T₂, ‖v j i‖ := by
      rw [← Finset.sum_union hT12_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ ↦ norm_nonneg _
    linarith [hbiu, hv_head j, hv_tail j]
  refine ⟨hI_disj, hc_sum_ico, hv_sum_ico, fun s α ↦ ?_⟩
  let w := ∑ k ∈ s, α k • y k
  have hw_norm : ∑ k ∈ s, ∑ i ∈ I k, ‖w i‖ ≤ ‖w‖ := by
    rw [← Finset.sum_biUnion fun j _ k _ hjk ↦ hI_disj hjk, ← (lp_hasSum_norm_one w).tsum_eq]
    exact (lp_hasSum_norm_one w).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  have hwi (k : ℕ) (hk : k ∈ s) (i : ℕ) :
      ‖α k‖ * ‖v k i‖ - (∑ j ∈ s, ‖α j‖) * ‖c i‖ - ∑ j ∈ s.erase k, ‖α j‖ * ‖v j i‖ ≤ ‖w i‖ := by
    have heq : α k * v k i = w i - (∑ j ∈ s, α j) * c i - ∑ j ∈ s.erase k, α j * v j i := by
      have hw_eval : w i = (∑ j ∈ s, α j) * c i + ∑ j ∈ s, α j * v j i := by
        simp only [w, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, hy_eq, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          Finset.sum_mul]
      rw [hw_eval, ← Finset.add_sum_erase s (fun j ↦ α j * v j i) hk]; ring
    have htri : ‖α k * v k i‖ ≤ ‖w i‖ + ‖(∑ j ∈ s, α j) * c i‖ + ‖∑ j ∈ s.erase k, α j * v j i‖ :=
      heq ▸ (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have h1 : ‖α k * v k i‖ = ‖α k‖ * ‖v k i‖ := norm_mul _ _
    have h2 : ‖(∑ j ∈ s, α j) * c i‖ ≤ (∑ j ∈ s, ‖α j‖) * ‖c i‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    have h3 : ‖∑ j ∈ s.erase k, α j * v j i‖ ≤ ∑ j ∈ s.erase k, ‖α j‖ * ‖v j i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    linarith
  have hsum_k : ∑ k ∈ s, (‖α k‖ * ∑ i ∈ I k, ‖v k i‖ - (∑ j ∈ s, ‖α j‖) * ∑ i ∈ I k, ‖c i‖ -
      ∑ j ∈ s.erase k, ‖α j‖ * ∑ i ∈ I k, ‖v j i‖) ≤ ∑ k ∈ s, ∑ i ∈ I k, ‖w i‖ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hs1 := Finset.sum_le_sum (s := I k) fun i _ ↦ hwi k hk i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm (s := I k)] at hs1
    exact hs1
  have hterm1 : (ε / 3) * ∑ k ∈ s, ‖α k‖ ≤ ∑ k ∈ s, ‖α k‖ * ∑ i ∈ I k, ‖v k i‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (ε / 3)]; exact mul_le_mul_of_nonneg_left (hv_block k) (norm_nonneg _)
  have hterm2 : ∑ k ∈ s, (∑ j ∈ s, ‖α j‖) * ∑ i ∈ I k, ‖c i‖ ≤ η * ∑ j ∈ s, ‖α j‖ := by
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hc_sum_ico s) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hterm3 : ∑ k ∈ s, ∑ j ∈ s.erase k, ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ ≤ η * ∑ j ∈ s, ‖α j‖ := by
    have hswap : ∑ k ∈ s, ∑ j ∈ s.erase k, ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ =
        ∑ j ∈ s, ‖α j‖ * ∑ k ∈ s.erase j, ∑ i ∈ I k, ‖v j i‖ := by
      have hL (k : ℕ) : ∑ j ∈ s.erase k, ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ =
          ∑ j ∈ s, (if j ≠ k then ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ else 0) := by
        rw [← Finset.filter_ne' s k, Finset.sum_filter]
      have hR (j : ℕ) : ‖α j‖ * ∑ k ∈ s.erase j, ∑ i ∈ I k, ‖v j i‖ =
          ∑ k ∈ s, (if j ≠ k then ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ else 0) := by
        rw [← Finset.filter_ne' s j, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj, Ne.symm]
      simp_rw [hL, hR]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (hv_sum_ico j (s.erase j) (Finset.notMem_erase j s))
      (norm_nonneg _)
  have hsub_tot : ∑ k ∈ s, ‖α k‖ * ∑ i ∈ I k, ‖v k i‖ -
      ∑ k ∈ s, (∑ j ∈ s, ‖α j‖) * ∑ i ∈ I k, ‖c i‖ -
      ∑ k ∈ s, ∑ j ∈ s.erase k, ‖α j‖ * ∑ i ∈ I k, ‖v j i‖ ≤ ∑ k ∈ s, ∑ i ∈ I k, ‖w i‖ := by
    simpa only [Finset.sum_sub_distrib] using hsum_k
  have hcomb : (ε / 3 - η - η) * ∑ k ∈ s, ‖α k‖ ≤ ‖w‖ := by linarith
  exact (mul_le_mul_of_nonneg_right (by linarith : ε / 6 ≤ ε / 3 - η - η)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans hcomb

private lemma block_complemented_projection {c : lp (fun _ : ℕ ↦ 𝕜) 1}
    {v y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1} {m : ℕ → ℕ} {ε η M : ℝ} (hε : 0 < ε) (hη_pos : 0 < η)
    (hη_le2 : η ≤ ε ^ 2 / (100 * max M 1)) (hM : 0 ≤ M) (hy_eq : ∀ k, y k = c + v k)
    (hy_norm : ∀ k, ‖y k‖ ≤ M) (hy_vnbdd : IsVonNBounded 𝕜 (range y))
    (hv_block : ∀ k, ε / 3 ≤ ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖v k i‖)
    (hI_disj : Pairwise fun j k ↦
      Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))))
    (hc_sum_ico : ∀ S : Finset ℕ, ∑ k ∈ S, ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖c i‖ ≤ η)
    (hv_sum_ico : ∀ (j : ℕ) (S : Finset ℕ),
      j ∉ S → ∑ k ∈ S, ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖v j i‖ ≤ η)
    (hlow : ∀ (s : Finset ℕ) (α : ℕ → 𝕜), (ε / 6) * ∑ k ∈ s, ‖α k‖ ≤ ‖∑ k ∈ s, α k • y k‖) :
    ∃ P : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1,
      P.comp P = P ∧
      LinearMap.range P.toLinearMap = (Submodule.span 𝕜 (range y)).topologicalClosure ∧
      ∀ h ∈ (Submodule.span 𝕜 (range y)).topologicalClosure, P h = h := by
  classical
  let I : ℕ → Finset ℕ := fun k ↦ Finset.Ico (m k) (m (k + 1))
  let sk : ℕ → ℝ := fun k ↦ ∑ i ∈ I k, ‖v k i‖
  have hsk_pos (k : ℕ) : 0 < sk k := lt_of_lt_of_le (by positivity) (hv_block k)
  let bk : ℕ → ℕ → 𝕜 := fun k i ↦ if v k i = 0 then 0 else ((‖v k i‖ : 𝕜) / v k i) / (sk k : 𝕜)
  have hbk_norm (k i : ℕ) : ‖bk k i‖ ≤ 3 / ε := by
    by_cases hv0 : v k i = 0
    · simpa [bk, hv0] using (by positivity : (0 : ℝ) ≤ 3 / ε)
    · have hnorm_unit : ‖((‖v k i‖ : 𝕜) / v k i)‖ = 1 := by
        rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hv0)]
      simp only [bk, hv0, ↓reduceIte, norm_div, hnorm_unit, RCLike.norm_ofReal,
        abs_of_pos (hsk_pos k), one_div]
      exact (inv_anti₀ (by positivity) (hv_block k)).trans_eq (by ring)
  have hbk_mul (k i : ℕ) : bk k i * v k i = (‖v k i‖ : 𝕜) / (sk k : 𝕜) := by
    by_cases hv0 : v k i = 0
    · simp [bk, hv0]
    · simp only [bk, hv0, ↓reduceIte]
      field_simp [hv0, show (sk k : 𝕜) ≠ 0 by exact_mod_cast (hsk_pos k).ne']
  let fk : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 → 𝕜 := fun k x ↦ ∑ i ∈ I k, bk k i * x i
  have hfk_vk (k : ℕ) : fk k (v k) = 1 := by
    simp only [fk, hbk_mul, ← Finset.sum_div]
    rw [show (∑ i ∈ I k, (‖v k i‖ : 𝕜)) = (sk k : 𝕜) by simp [sk],
      div_self (by exact_mod_cast (hsk_pos k).ne')]
  have hfk_sum (S : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
      ∑ k ∈ S, ‖fk k x‖ ≤ (3 / ε) * ∑ k ∈ S, ∑ i ∈ I k, ‖x i‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    calc ‖∑ i ∈ I k, bk k i * x i‖ ≤ ∑ i ∈ I k, ‖bk k i * x i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ I k, (3 / ε) * ‖x i‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbk_norm k i) (norm_nonneg _)
      _ = (3 / ε) * ∑ i ∈ I k, ‖x i‖ := (Finset.mul_sum ..).symm
  have hfk_all (S : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 1) : ∑ k ∈ S, ‖fk k x‖ ≤ (3 / ε) * ‖x‖ := by
    refine (hfk_sum S x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.sum_biUnion fun j _ k _ hjk ↦ hI_disj hjk, ← (lp_hasSum_norm_one x).tsum_eq]
    exact (lp_hasSum_norm_one x).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  let F : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun k ↦ fk k x, memℓp_gen' fun S ↦ by simpa using hfk_all S x⟩
        map_add' := fun x₁ x₂ ↦ lp.ext (funext fun k ↦ by
          simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, fk, mul_add,
            Finset.sum_add_distrib])
        map_smul' := fun a x ↦ lp.ext (funext fun k ↦ by
          simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, fk,
            Finset.mul_sum, mul_left_comm]) }
      (3 / ε) fun x ↦ lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun S ↦ by
        simpa using hfk_all S x
  have : LocallyConvexSpace ℝ (lp (fun _ : ℕ ↦ 𝕜) 1) := NormedSpace.toLocallyConvexSpace
  have : ConvenientSpace (lp (fun _ : ℕ ↦ 𝕜) 1) := CompleteSpace.convenientSpace
  let T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := lpOneFamilyCLM y hy_vnbdd
  have hT_norm (a : lp (fun _ : ℕ ↦ 𝕜) 1) : ‖T a‖ ≤ M * ‖a‖ := by
    have hball_sub : closedAbsConvexHull 𝕜 (insert (0 : lp (fun _ : ℕ ↦ 𝕜) 1) (range y)) ⊆
        Metric.closedBall 0 M := by
      refine closedAbsConvexHull_min (insert_subset (Metric.mem_closedBall_self hM) ?_)
        ⟨balanced_closedBall_zero, convex_RCLike_iff_convex_real.mpr (convex_closedBall 0 M)⟩
        Metric.isClosed_closedBall
      rintro _ ⟨k, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm k
    rcases (norm_nonneg a).eq_or_lt with ha0 | ha_pos
    · rw [norm_eq_zero.mp ha0.symm, map_zero, norm_zero, mul_zero]
    · have hunit : ‖(‖a‖⁻¹ : ℝ) • a‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
      have hmem := hball_sub (lpOneFamilyCLM_mem_closedAbsConvexHull y hy_vnbdd hunit)
      rwa [Metric.mem_closedBall, dist_zero_right, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ha_pos),
        inv_mul_le_iff₀ ha_pos, mul_comm] at hmem
  let Q : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := T.comp F
  let H : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := (Submodule.span 𝕜 (range y)).topologicalClosure
  have hQ_mem (x : lp (fun _ : ℕ ↦ 𝕜) 1) : Q x ∈ H :=
    lp.lpOneFamilyCLM_mem_topologicalClosure y hy_vnbdd (F x)
  let QH : H →L[𝕜] H := (Q.comp H.subtypeL).codRestrict H fun h ↦ hQ_mem h.val
  have hQ_yk (k : ℕ) : ‖Q (y k) - y k‖ ≤ M * ((6 / ε) * η) := by
    have hTy : y k = T (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1) := by
      dsimp [T]; rw [lpOneFamilyCLM_single, one_smul]
    have hF_le : ‖F (y k) - lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1‖ ≤ (6 / ε) * η := by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun S ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      have hcoord (j : ℕ) : ‖(F (y k) - lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1) j‖ ≤
          ‖fk j c‖ + (if j ≠ k then ‖fk j (v k)‖ else 0) := by
        have hadd : fk j (y k) = fk j c + fk j (v k) := by
          simp only [fk, hy_eq, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [FunLike.coe_sub, Pi.sub_apply]
        change ‖fk j (y k) - lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜) j‖ ≤ _; rw [hadd]
        by_cases hjk : j = k
        · subst hjk; simp [hfk_vk j]
        · simp [hjk, lp.single_apply, norm_add_le]
      calc ∑ j ∈ S, ‖(F (y k) - lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k 1) j‖
          ≤ ∑ j ∈ S, ‖fk j c‖ + ∑ j ∈ S, (if j ≠ k then ‖fk j (v k)‖ else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ hcoord j
        _ ≤ (3 / ε) * η + (3 / ε) * η := by
            gcongr
            · exact (hfk_sum S c).trans (mul_le_mul_of_nonneg_left (hc_sum_ico S) (by positivity))
            · rw [← Finset.sum_filter, Finset.filter_ne' S k]
              exact (hfk_sum (S.erase k) (v k)).trans (mul_le_mul_of_nonneg_left
                (hv_sum_ico k (S.erase k) (Finset.notMem_erase k S)) (by positivity))
        _ = (6 / ε) * η := by ring
    calc ‖Q (y k) - y k‖ = ‖T (F (y k)) - T (lp.single 1 k 1)‖ := by rw [← hTy]; rfl
      _ = ‖T (F (y k) - lp.single 1 k 1)‖ := by rw [← map_sub]
      _ ≤ M * ‖F (y k) - lp.single 1 k 1‖ := hT_norm _
      _ ≤ M * ((6 / ε) * η) := mul_le_mul_of_nonneg_left hF_le hM
  have hQH_bound : ∀ h : H, ‖(ContinuousLinearMap.id 𝕜 H - QH) h‖ ≤ (1 / 2) * ‖h‖ := fun h ↦ by
    refine (isClosed_le (continuous_norm.comp (ContinuousLinearMap.id 𝕜 H - QH).continuous)
      (continuous_const.mul continuous_norm)).closure_subset_iff.2 (fun h₀ hh₀ ↦ ?_)
      (dense_span_comap_topologicalClosure y h)
    obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh₀
    have hh₀_eq : (h₀ : lp (fun _ : ℕ ↦ 𝕜) 1) = ∑ k ∈ c₀.support, c₀ k • y k := hc₀.symm
    have hdiff_eq : (h₀ : lp (fun _ : ℕ ↦ 𝕜) 1) - Q h₀ =
        ∑ k ∈ c₀.support, c₀ k • (y k - Q (y k)) := by
      conv_lhs => rw [hh₀_eq, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_sub]
    have hmaxM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hconst : M * ((6 / ε) * η) * (6 / ε) ≤ 1 / 2 := by
      calc M * ((6 / ε) * η) * (6 / ε) = (36 * M / ε ^ 2) * η := by ring
        _ ≤ (36 * M / ε ^ 2) * (ε ^ 2 / (100 * max M 1)) := by gcongr
        _ = (36 / 100) * (M / max M 1) := by field_simp [hε.ne', hmaxM_pos.ne']
        _ ≤ (36 / 100) * 1 := by gcongr; exact (div_le_one hmaxM_pos).mpr (le_max_left _ _)
        _ ≤ 1 / 2 := by norm_num
    have h6 : ∑ k ∈ c₀.support, ‖c₀ k‖ ≤ (6 / ε) * ‖(h₀ : lp (fun _ : ℕ ↦ 𝕜) 1)‖ := by
      have hlow_h0 := hlow c₀.support c₀; rw [← hh₀_eq] at hlow_h0
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    have hspan_est : ‖(h₀ : lp (fun _ : ℕ ↦ 𝕜) 1) - Q h₀‖ ≤ (1 / 2) * ‖h₀‖ :=
      calc ‖(h₀ : lp (fun _ : ℕ ↦ 𝕜) 1) - Q h₀‖
          ≤ ∑ k ∈ c₀.support, ‖c₀ k • (y k - Q (y k))‖ := hdiff_eq ▸ norm_sum_le _ _
        _ ≤ ∑ k ∈ c₀.support, ‖c₀ k‖ * (M * ((6 / ε) * η)) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hQ_yk k) (norm_nonneg _)
        _ = (M * ((6 / ε) * η)) * ∑ k ∈ c₀.support, ‖c₀ k‖ := (Finset.sum_mul ..).symm.trans
            (mul_comm _ _)
        _ ≤ (M * ((6 / ε) * η)) * ((6 / ε) * ‖(h₀ : lp (fun _ : ℕ ↦ 𝕜) 1)‖) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (M * ((6 / ε) * η) * (6 / ε)) * ‖h₀‖ := by rw [Submodule.norm_coe]; ring
        _ ≤ (1 / 2) * ‖h₀‖ := by gcongr
    change ‖(ContinuousLinearMap.id 𝕜 H - QH) h₀‖ ≤ (1 / 2) * ‖h₀‖
    rw [← Submodule.norm_coe]
    have hcoe_sub : (((ContinuousLinearMap.id 𝕜 H - QH) h₀ : H) : lp (fun _ : ℕ ↦ 𝕜) 1) =
        (h₀ : lp (fun _ : ℕ ↦ 𝕜) 1) - Q h₀ := rfl
    rw [hcoe_sub]; exact hspan_est
  have hdiff_norm : ‖ContinuousLinearMap.id 𝕜 H - QH‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hQH_bound).trans_lt (by norm_num)
  have : CompleteSpace H :=
    (Submodule.span 𝕜 (range y)).isClosed_topologicalClosure.completeSpace_coe
  let u : (H →L[𝕜] H)ˣ := Units.oneSub (ContinuousLinearMap.id 𝕜 H - QH) hdiff_norm
  let P : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    H.subtypeL.comp ((u⁻¹ : (H →L[𝕜] H)ˣ).val.comp (Q.codRestrict H fun x ↦ hQ_mem x))
  have hP_fix : ∀ h ∈ H, P h = h := fun h hh ↦ by
    let h' : H := ⟨h, hh⟩
    have hQ_eq : Q.codRestrict H (fun x ↦ hQ_mem x) h = (u : H →L[𝕜] H) h' := by simp [u]; rfl
    change ((u⁻¹ : (H →L[𝕜] H)ˣ).val (Q.codRestrict H (fun x ↦ hQ_mem x) h) : _) = h
    rw [hQ_eq]
    have hinv : ((u⁻¹ : (H →L[𝕜] H)ˣ).val ((u : H →L[𝕜] H) h')) = h' := by
      change (u⁻¹ * u).val h' = h'; simp
    exact congrArg Subtype.val hinv
  refine ⟨P, ContinuousLinearMap.ext fun x ↦ hP_fix (P x) ((u⁻¹ : (H →L[𝕜] H)ˣ).val _).property,
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact ((u⁻¹ : (H →L[𝕜] H)ˣ).val _).property)
      (fun h hh ↦ ⟨h, hP_fix h hh⟩), hP_fix⟩

end NicolescuHelpers

section NicolescuTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Nicolescu's Complemented `ℓ¹`-Subsequence Theorem (1981)**: if
`K : Set (lp (fun _ : ℕ ↦ 𝕜) 1)` is bounded (`Bornology.IsBounded K`) and `¬ IsCompact (closure K)`,
then `K` contains a sequence `y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1` which is an `ℓ¹`-sequence
(`lp.IsEllOneSeq 𝕜 y`) whose closed linear span `(Submodule.span 𝕜 (range y)).topologicalClosure`
is complemented in `lp (fun _ : ℕ ↦ 𝕜) 1` by a continuous linear projection `P`. -/
theorem exists_isEllOneSeq_complemented_of_not_isCompact_closure
    {K : Set (lp (fun _ : ℕ ↦ 𝕜) 1)} (hK_bdd : IsBounded K)
    (hK_ncpt : ¬ IsCompact (closure K)) :
    ∃ (y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1)
      (P : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1),
      (∀ n, y n ∈ K) ∧ IsEllOneSeq 𝕜 y ∧
        P.comp P = P ∧
        LinearMap.range P.toLinearMap = (Submodule.span 𝕜 (range y)).topologicalClosure ∧
        ∀ h ∈ (Submodule.span 𝕜 (range y)).topologicalClosure, P h = h := by
  obtain ⟨M, hM_pos, hKM⟩ := hK_bdd.exists_pos_norm_le
  obtain ⟨ε, hε, z, hzK, hz_sep⟩ := exists_separated_seq_of_not_isCompact_closure hK_ncpt
  obtain ⟨σ, c, hσ, _, hc_lim⟩ := exists_pointwise_limit_subseq hM_pos.le fun n ↦ hKM (z n) (hzK n)
  let w : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := z ∘ σ
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ w n - c
  have hN₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, ε / 2 ≤ ‖v n‖ := by
    by_contra hnot; push Not at hnot
    obtain ⟨n₁, _, hn₁⟩ := hnot 0; obtain ⟨n₂, hn₂_ge, hn₂⟩ := hnot (n₁ + 1)
    have htri : ‖w n₁ - w n₂‖ ≤ ‖v n₁‖ + ‖v n₂‖ := by
      rw [show w n₁ - w n₂ = v n₁ - v n₂ by dsimp [v]; abel]; exact norm_sub_le _ _
    dsimp only [w, Function.comp_apply] at htri
    linarith [hz_sep (σ n₁) (σ n₂) (hσ.injective.ne (by omega : n₁ ≠ n₂))]
  obtain ⟨N₀, hN₀⟩ := hN₀
  have hv_lim (i : ℕ) : Tendsto (fun n ↦ v n i) atTop (𝓝 0) := by
    dsimp only [v, w, Function.comp_apply]; simpa using (hc_lim i).sub_const (c i)
  let η : ℝ := min (ε / 12) (ε ^ 2 / (100 * max M 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp (lp_hasSum_norm_one c).tendsto_sum_nat η hη_pos
  have hc_tail : ‖c‖ - ∑ i ∈ Finset.range m₀, ‖c i‖ < η := by
    have h1 := hm₀ m₀ le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at h1; linarith
  obtain ⟨m, n, hm_mono, _, hm0, _, hv_head, hv_tail, hv_block⟩ :=
    exists_disjoint_block_subseq hη_pos (min_le_left _ _) hN₀ hv_lim m₀
  let y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := w ∘ n
  have hy_mem (k : ℕ) : y k ∈ K := hzK (σ (n k))
  have hy_norm (k : ℕ) : ‖y k‖ ≤ M := hKM (y k) (hy_mem k)
  have hy_eq (k : ℕ) : y k = c + v (n k) := by dsimp [y, v]; abel
  obtain ⟨hI_disj, hc_sum_ico, hv_sum_ico, hlow⟩ :=
    block_ellOne_lower_bound (min_le_left _ _) hy_eq hm_mono
      (hm0 ▸ hc_tail) hv_head hv_tail hv_block
  have hy_bdd : IsBounded (range y) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hy_norm k⟩
  obtain ⟨P, hP_idem, hP_range, hP_fix⟩ :=
    block_complemented_projection hε hη_pos (min_le_right _ _) hM_pos.le hy_eq
      hy_norm ((NormedSpace.isVonNBounded_iff 𝕜).mpr hy_bdd) hv_block hI_disj
      hc_sum_ico hv_sum_ico hlow
  exact ⟨y, P, hy_mem,
    (lp.isEllOneSeq_iff_exists_lower_bound hy_bdd).mpr ⟨ε / 6, by positivity, hlow⟩,
    hP_idem, hP_range, hP_fix⟩

end NicolescuTheorem
end lp

/-! ### Section 5: `[Nontrivial]` Positive and Negative Witnesses -/

namespace LocallyConvex

/-- **Positive normed and metrizable-convenient witness**: `EuclideanSpace ℝ (Fin 2)` is
nontrivial, convenient, has metrizable bounded subsets, and satisfies `HasRosenthalProperty ℝ`. -/
theorem hasRosenthalProperty_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ ConvenientSpace (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ s : Set (EuclideanSpace ℝ (Fin 2)), TopologicalSpace.MetrizableSpace s) ∧
      HasRosenthalProperty ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, CompleteSpace.convenientSpace, fun _ ↦ inferInstance,
    hasRosenthalProperty_of_normed⟩

/-- **Non-normed Fréchet witness for Ruess's theorem**: the countable product `ℕ → ℝ` is
nontrivial, convenient, has metrizable subsets, and hence has `HasRosenthalProperty ℝ (ℕ → ℝ)` by
Ruess's theorem. -/
theorem hasRosenthalProperty_pi_nat_real :
    Nontrivial (ℕ → ℝ) ∧ ConvenientSpace (ℕ → ℝ) ∧
      (∀ s : Set (ℕ → ℝ), TopologicalSpace.MetrizableSpace s) ∧
      HasRosenthalProperty ℝ (ℕ → ℝ) := by
  have hconv : ConvenientSpace (ℕ → ℝ) := ConvenientSpace.pi fun _ ↦ CompleteSpace.convenientSpace
  have := IsUniformAddGroup.uniformity_countably_generated (α := ℕ → ℝ)
  have : TopologicalSpace.PseudoMetrizableSpace (ℕ → ℝ) := UniformSpace.pseudoMetrizableSpace
  have : TopologicalSpace.MetrizableSpace (ℕ → ℝ) := inferInstance
  exact ⟨inferInstance, hconv, fun _ ↦ inferInstance,
    HasRosenthalProperty.of_convenientSpace_of_metrizable fun _ _ _ ↦ inferInstance⟩

private lemma weakSpace_lp_one_not_ellOne {φ : ℕ → ℕ}
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (e : (Submodule.span ℝ (range (fun n ↦
      toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp.single 1 (φ n) 1)))).topologicalClosure ≃L[ℝ] S)
    (he : ∀ n, (e ⟨toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp.single 1 (φ n) 1),
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩ :
        lp (fun _ : ℕ ↦ ℝ) 1) = lp.single 1 n 1) : False := by
  let Z := (Submodule.span ℝ (range (fun n ↦
    toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp.single 1 (φ n) 1)))).topologicalClosure
  let fZ : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := S.subtypeL.comp e.toContinuousLinearMap
  have hU : fZ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : Z) :=
    fZ.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 zero_lt_one)
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  change V ∈ 𝓝 (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) at hV
  let q : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) →
      Seminorm ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).toSeminormFamily
  have hw : WithSeminorms q :=
    LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
  rw [hw.mem_nhds_iff] at hV; obtain ⟨F, δ, hδ, hFV⟩ := hV
  let L : (Fin (F.card + 1) → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun c ψ ↦ ∑ j : Fin (F.card + 1), c j * ψ.val (lp.single 1 (φ j.val) 1)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hfin : Module.finrank ℝ (F → ℝ) < Module.finrank ℝ (Fin (F.card + 1) → ℝ) := by simp
  obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfin)
  let v₀ : Z := ∑ j : Fin (F.card + 1), c j •
    ⟨toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp.single 1 (φ j.val) 1),
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self j.val))⟩
  have hker_eval (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (hψ : ψ ∈ F) :
      ψ ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).symm v₀.val) = 0 := by
    have hv_coe : (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).symm v₀.val =
        ∑ j : Fin (F.card + 1), c j • lp.single (E := fun _ : ℕ ↦ ℝ) 1 (φ j.val) 1 := by
      simp only [v₀, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]; rfl
    rw [hv_coe, map_sum]
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_smul, smul_eq_mul] using
      congrFun (LinearMap.mem_ker.mp hc_mem) ⟨ψ, hψ⟩
  have hv_mem : ∀ t : ℝ, t • (v₀ : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∈ V := fun t ↦ by
    refine hFV ?_; rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hδ fun ψ hψ ↦ ?_
    have hq_val : q ψ (t • v₀.val) =
        ‖ψ ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).symm (t • v₀.val))‖ := rfl
    rw [hq_val, map_smul, map_smul, hker_eval ψ hψ, smul_zero, norm_zero]; exact hδ
  have hball_all (t : ℝ) : ‖fZ (t • v₀)‖ < 1 := by
    have hmem := hVU (a := t • v₀) (hv_mem t); simpa [Metric.mem_ball, dist_zero_right] using hmem
  have hfz0 : fZ v₀ = 0 := by
    by_contra hne; have hpos : 0 < ‖fZ v₀‖ := norm_pos_iff.mpr hne
    have hlt := hball_all (‖fZ v₀‖⁻¹)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne'] at hlt
    exact lt_irrefl 1 hlt
  have hev_eq : fZ v₀ =
      ∑ j : Fin (F.card + 1), c j • lp.single (E := fun _ : ℕ ↦ ℝ) 1 j.val 1 := by
    dsimp only [v₀]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; congr 1; exact he j.val
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (F.card + 1), c j₀ ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hc0 (funext hnot)
  have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f j₀.val) hfz0
  rw [hev_eq, FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum, Finset.sum_apply] at hcoord
  simp only [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul,
    Fin.val_inj, mul_ite, mul_one, mul_zero] at hcoord
  rw [Finset.sum_ite_eq] at hcoord
  exact hj₀ (by simpa using hcoord)

/-- **Negative locally convex witness**: `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` is nontrivial,
Hausdorff, and locally convex, yet fails `HasRosenthalProperty ℝ` (witnessed by the standard
unit vector basis in the weak topology). -/
theorem not_hasRosenthalProperty_weakSpace_lp_one :
    Nontrivial (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      T2Space (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      LocallyConvexSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      ¬ HasRosenthalProperty ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  have hnontriv : Nontrivial (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    ⟨⟨toWeakSpace ℝ _ 0, toWeakSpace ℝ _ (lp.single 1 0 1), fun h ↦ by
      have h0 := congrArg (fun z : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦
        ((toWeakSpace ℝ _).symm z) 0) h; simp at h0⟩⟩
  refine ⟨hnontriv, inferInstance, WeakBilin.locallyConvexSpace, fun hros ↦ ?_⟩
  let x : ℕ → WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    fun n ↦ toWeakSpace ℝ _ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1)
  have hx_bdd : IsVonNBounded ℝ (range x) := by
    have h1 : IsVonNBounded ℝ (range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) := by
      rw [NormedSpace.isVonNBounded_iff ℝ, isBounded_iff_forall_norm_le]
      exact ⟨1, by rintro _ ⟨n, rfl⟩; rw [lp.norm_single zero_lt_one, norm_one]⟩
    have himg : range x = toWeakSpace ℝ _ '' range (fun n ↦ lp.single 1 n 1) := by
      ext z; simp [x]
    exact himg ▸ isVonNBounded_iff_isVonNBounded_toWeakSpace.mp h1
  obtain ⟨φ, hφ, hor⟩ := hros.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq x hx_bdd
  rcases hor with hwc | ⟨S, e, he⟩
  · refine (lp.isEllOneSeq_single_one ℝ).not_isWeaklyCauchySeq_comp_strictMono hφ fun ψ ↦ ?_
    exact hwc
      { toLinearMap :=
          { toFun := fun z ↦ ψ ((toWeakSpace ℝ _).symm z)
            map_add' := fun _ _ ↦ map_add ψ _ _
            map_smul' := fun c _ ↦ map_smul ψ c _ }
        cont := LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ _).flip) ψ }
  · exact weakSpace_lp_one_not_ellOne e he

/-- **Sharpness of local completeness for `S = ⊤`**: `finitelySupportedLpOne ℝ ℕ` is a nontrivial
normed space (hence has `HasRosenthalProperty ℝ`), is not `ConvenientSpace`, and its coordinate
sequence is an `ℓ¹`-sequence whose witnessing submodule `S = finitelySupportedLpOne ℝ ℕ ≠ ⊤`. -/
theorem finitelySupportedLpOne_isEllOneSeq_ne_top :
    Nontrivial (finitelySupportedLpOne ℝ ℕ) ∧ HasRosenthalProperty ℝ (finitelySupportedLpOne ℝ ℕ) ∧
      ¬ ConvenientSpace (finitelySupportedLpOne ℝ ℕ) ∧
      ∃ (x : ℕ → finitelySupportedLpOne ℝ ℕ) (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
        (e : (Submodule.span ℝ (range x)).topologicalClosure ≃L[ℝ] S),
        (∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (mem_range_self n))⟩ : lp (fun _ : ℕ ↦ ℝ) 1) =
            lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) ∧ S ≠ ⊤ := by
  obtain ⟨hnontriv, hdense, hne_top⟩ := finitelySupportedLpOne_nat_witness
  have hnot_comp : ¬ CompleteSpace (finitelySupportedLpOne ℝ ℕ) := fun hcomp ↦ by
    have hclosed : IsClosed (finitelySupportedLpOne ℝ ℕ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) :=
      (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
    have hset : (finitelySupportedLpOne ℝ ℕ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) = univ :=
      hclosed.closure_eq.symm.trans hdense.closure_eq
    exact hne_top (Submodule.ext fun y ↦ by simp [← SetLike.mem_coe, hset])
  let x : ℕ → finitelySupportedLpOne ℝ ℕ :=
    fun n ↦ ⟨lp.single 1 n 1, single_mem_finitelySupportedLpOne n 1⟩
  have hx_span : (Submodule.span ℝ (range x)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    intro ⟨w, hw⟩; rw [mem_closure_iff_nhds]; intro U hU
    refine ⟨⟨w, hw⟩, mem_of_mem_nhds hU, ?_⟩
    have hw_coe : (⟨w, hw⟩ : finitelySupportedLpOne ℝ ℕ) = ∑ n ∈ hw.toFinset, w n • x n := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        lp.lp_eq_finset_sum_single (𝕜 := ℝ) w hw
    rw [hw_coe]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  let topEquivZ : (Submodule.span ℝ (range x)).topologicalClosure ≃L[ℝ]
      finitelySupportedLpOne ℝ ℕ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hx_span ≪≫ₗ Submodule.topEquiv
      continuous_toFun := continuous_subtypeVal, continuous_invFun := continuous_id.subtype_mk _ }
  exact ⟨hnontriv, hasRosenthalProperty_of_normed,
    convenientSpace_iff_completeSpace.not.mpr hnot_comp, x, finitelySupportedLpOne ℝ ℕ,
    topEquivZ, fun _ ↦ rfl, hne_top⟩

end LocallyConvex

namespace lp

/-- The closed unit sphere in `lp (fun _ : ℕ ↦ 𝕜) 1` is not compact. -/
theorem not_isCompact_unitSphere (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsCompact (closure (Metric.sphere (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1)) := by
  intro hcpt
  have hmem (n : ℕ) : lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 ∈
      closure (Metric.sphere (0 : lp (fun _ : ℕ ↦ 𝕜) 1) 1) :=
    subset_closure (by simp [lp.norm_single zero_lt_one])
  obtain ⟨_, -, φ, hφ, hlim⟩ := hcpt.isSeqCompact hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hdist
  have hge : 1 ≤ dist (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ N) 1)
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ (N + 1)) 1) := by
    rw [dist_eq_norm]
    have hev := lp.norm_apply_le_norm one_ne_zero
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ N) 1 - lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ (N + 1)) 1)
      (φ N)
    have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
    simpa [lp.single_apply, Pi.single_apply, hne] using hev
  linarith

/-- **Active Nicolescu witness on the unit sphere of `ℓ¹(ℕ, ℝ)`**: the unit sphere is bounded
with noncompact closure, hence contains a complemented `ℓ¹`-sequence. -/
theorem nicolescu_witness_lp_one_sphere :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      IsBounded (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) ∧
      ¬ IsCompact (closure (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)) ∧
      ∃ (y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1)
        (P : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1),
        (∀ n, y n ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) ∧
        IsEllOneSeq ℝ y ∧ P.comp P = P ∧
        LinearMap.range P.toLinearMap = (Submodule.span ℝ (range y)).topologicalClosure := by
  have hb : IsBounded (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) := isBounded_sphere
  have hnc : ¬ IsCompact (closure (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)) :=
    not_isCompact_unitSphere ℝ
  obtain ⟨y, P, hy, hell, hidem, hrange, _⟩ :=
    exists_isEllOneSeq_complemented_of_not_isCompact_closure hb hnc
  exact ⟨⟨⟨lp.single 1 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h; simp at h0⟩⟩,
    hb, hnc, y, P, hy, hell, hidem, hrange⟩

end lp
