/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Characterizations
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import TauCeti.Analysis.LocallyConvex.DualProjectiveLimit

import PaperLib.Analysis.LocallyConvex.NuclearFactorization
import Mathlib.Data.Nat.Pairing

/-!
# Permanence Properties of Nuclear Spaces and Strong Duals of Nuclear Fréchet Spaces

This module establishes the fundamental permanence properties of nuclear locally convex spaces
(`IsNuclearSpace`) and the nuclearity of strong duals of nuclear Fréchet spaces and nuclear dual
projective limits:

## Main declarations

1. **Product permanence**:
   - `IsNuclearSpace.prod`: binary products of nuclear spaces are nuclear.
   - `IsNuclearSpace.pi`: arbitrary products of nuclear spaces are nuclear.
2. **Completion permanence**:
   - `IsNuclearSpace.uniformCompletion`: the separated uniform completion
     `UniformSpace.Completion E` of a polynormable nuclear uniform vector space `E` is nuclear.
3. **Topological tensor product permanence**:
   - `LocallyConvex.ProjectiveTensor.isNuclearSpace`: `LocallyConvex.ProjectiveTensor 𝕜 E F` is
     nuclear when both `E` and `F` are nuclear over `[RCLike 𝕜]`.
   - `LocallyConvex.CompletedProjectiveTensor.isNuclearSpace`:
     `LocallyConvex.CompletedProjectiveTensor 𝕜 E F` is nuclear.
   - `LocallyConvex.InjectiveTensorProduct.isNuclearSpace`:
     `LocallyConvex.InjectiveTensorProduct 𝕜 E F` is nuclear.
   - `LocallyConvex.CompletedInjectiveTensorProduct.isNuclearSpace`:
     `LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F` is nuclear.
4. **Montel property and dual projective limits**:
   - `IsNuclearSpace.toMontelSpace`: every complete polynormable nuclear space over `[RCLike 𝕜]` is
     a `MontelSpace 𝕜 E`.
   - `TauCeti.dualProjectiveLimit.isNuclearSpace`: the projective limit of the duals of a
     sequence of Banach spaces with nuclear bonding maps is nuclear.
5. **Strong dual of a nuclear Fréchet space**:
   - `IsNuclearSpace.strongDual_of_isFrechetSpace`: for every nuclear Fréchet space `E` over
     `[RCLike 𝕜]`, its strong dual `StrongDual 𝕜 E` is nuclear.
6. **Non-vacuity witnesses**:
   - `SchwartzMap.montelSpace`, `SchwartzMap.isNuclearSpace_strongDual`, and
     `SchwartzMap.isNuclearSpace_completedProjectiveTensor` on Schwartz spaces
     `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal TensorProduct Uniformity

/-! ### 1. Finite and arbitrary products of nuclear spaces -/

section ProductPermanence

private theorem continuous_seminorm_single {𝕜 ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)]
    {p : Seminorm 𝕜 (∀ i, E i)} (hp : Continuous p) (i : ι) :
    Continuous (p.comp (LinearMap.single 𝕜 E i)) := by
  have hsingle : Continuous (LinearMap.single 𝕜 E i) := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      have hid : (fun x : E j ↦ LinearMap.single 𝕜 E j x j) = id := by
        ext x; simp [LinearMap.single_apply]
      rw [hid]
      exact continuous_id
    · have hconst : (fun x : E i ↦ LinearMap.single 𝕜 E i x j) = fun _ ↦ (0 : E j) := by
        ext x
        simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
      rw [hconst]
      exact continuous_const
  exact hp.comp hsingle

/-- Every continuous seminorm `p` on a product space `∀ i, E i` vanishes on coordinates outside a
finite index set `s : Finset ι` and is bounded by `∑ i ∈ s, p (Pi.single i (x i))`. -/
private theorem seminorm_le_finset_sum_single_of_continuous {𝕜 ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [DecidableEq ι] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] {p : Seminorm 𝕜 (∀ i, E i)} (hp : Continuous p) :
    ∃ s : Finset ι, ∀ x : ∀ i, E i,
      p x ≤ ∑ i ∈ s, p (LinearMap.single 𝕜 E i (x i)) := by
  have hmem : p ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : ∀ i, E i) :=
    hp.isOpen_preimage _ Metric.isOpen_ball |>.mem_nhds (by simp)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI_fin, U, hU_nhds, hIU⟩ := hmem
  let s : Finset ι := hI_fin.toFinset
  refine ⟨s, fun x ↦ ?_⟩
  let xTail : ∀ i, E i := x - ∑ i ∈ s, LinearMap.single 𝕜 E i (x i)
  have htail_zero : p xTail = 0 := by
    by_contra hne
    have hpos : 0 < p xTail := lt_of_le_of_ne (apply_nonneg p xTail) (Ne.symm hne)
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (1 / p xTail)
    have hc_mem : c • xTail ∈ Set.pi I U := fun i hi ↦ by
      have his : i ∈ s := hI_fin.mem_toFinset.2 hi
      have hcoord : xTail i = 0 := by
        simp [xTail, LinearMap.single_apply, his]
      simpa [hcoord] using mem_of_mem_nhds (hU_nhds i)
    have hlt : p (c • xTail) < 1 := by
      have h := hIU hc_mem
      simpa [Seminorm.mem_ball_zero] using h
    rw [map_smul_eq_mul] at hlt
    have h1 : 1 < ‖c‖ * p xTail := (div_lt_iff₀ hpos).1 (by simpa [one_div] using hc)
    linarith
  have hx_eq : x = (∑ i ∈ s, LinearMap.single 𝕜 E i (x i)) + xTail := by
    simp [xTail]
  calc
    p x = p ((∑ i ∈ s, LinearMap.single 𝕜 E i (x i)) + xTail) := by
      exact congrArg p hx_eq
    _ ≤ p (∑ i ∈ s, LinearMap.single 𝕜 E i (x i)) + p xTail := map_add_le_add p _ _
    _ = p (∑ i ∈ s, LinearMap.single 𝕜 E i (x i)) := by rw [htail_zero, add_zero]
    _ ≤ ∑ i ∈ s, p (LinearMap.single 𝕜 E i (x i)) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _

/-- **Binary product permanence**: the product `E × F` of two nuclear spaces is nuclear. -/
theorem IsNuclearSpace.prod {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (E × F) := by
  refine ⟨fun p hp ↦ ?_⟩
  let p₁ : Seminorm 𝕜 E := p.comp (LinearMap.inl 𝕜 E F)
  let p₂ : Seminorm 𝕜 F := p.comp (LinearMap.inr 𝕜 E F)
  have hp₁ : Continuous p₁ := hp.comp (continuous_id.prodMk continuous_const)
  have hp₂ : Continuous p₂ := hp.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q₁, hq₁_cont, hpq₁, hnuc₁⟩ := IsNuclearSpace.exists_le_mem_nuclearOperators p₁ hp₁
  obtain ⟨q₂, hq₂_cont, hpq₂, hnuc₂⟩ := IsNuclearSpace.exists_le_mem_nuclearOperators p₂ hp₂
  let q : Seminorm 𝕜 (E × F) :=
    q₁.comp (LinearMap.fst 𝕜 E F) + q₂.comp (LinearMap.snd 𝕜 E F)
  have hq_cont : Continuous q := (hq₁_cont.comp continuous_fst).add (hq₂_cont.comp continuous_snd)
  have hpq : p ≤ q := fun ⟨x, y⟩ ↦ by
    have hxy : (x, y) = LinearMap.inl 𝕜 E F x + LinearMap.inr 𝕜 E F y := by ext <;> simp
    calc
      p (x, y) ≤ p (LinearMap.inl 𝕜 E F x) + p (LinearMap.inr 𝕜 E F y) := by
            conv_lhs => rw [hxy]
            exact map_add_le_add p _ _
      _ = p₁ x + p₂ y := rfl
      _ ≤ q₁ x + q₂ y := add_le_add (hpq₁ x) (hpq₂ y)
      _ = q (x, y) := rfl
  refine ⟨q, hq_cont, hpq, ?_⟩
  let π₁ : q.LocalCompletion →L[𝕜] q₁.LocalCompletion :=
    q.localCompletionLift (q₁.toLocalCompletion.comp (LinearMap.fst 𝕜 E F)) 1 fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, Seminorm.norm_toLocalCompletion,
        one_mul]
      exact le_add_of_nonneg_right (apply_nonneg q₂ z.2)
  let π₂ : q.LocalCompletion →L[𝕜] q₂.LocalCompletion :=
    q.localCompletionLift (q₂.toLocalCompletion.comp (LinearMap.snd 𝕜 E F)) 1 fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.snd_apply, Seminorm.norm_toLocalCompletion,
        one_mul]
      exact le_add_of_nonneg_left (apply_nonneg q₁ z.1)
  let ι₁ : p₁.LocalCompletion →L[𝕜] p.LocalCompletion :=
    p₁.localCompletionLift (p.toLocalCompletion.comp (LinearMap.inl 𝕜 E F)) 1 fun x ↦ by
      simp [p₁]
  let ι₂ : p₂.LocalCompletion →L[𝕜] p.LocalCompletion :=
    p₂.localCompletionLift (p.toLocalCompletion.comp (LinearMap.inr 𝕜 E F)) 1 fun y ↦ by
      simp [p₂]
  have hdecomp : Seminorm.localLinkingOfLe hpq =
      ι₁.comp ((Seminorm.localLinkingOfLe hpq₁).comp π₁) +
        ι₂.comp ((Seminorm.localLinkingOfLe hpq₂).comp π₂) := by
    ext z
    induction z using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      rcases a with ⟨x, y⟩
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, add_apply,
        ContinuousLinearMap.comp_apply, π₁, π₂, ι₁, ι₂,
        Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply]
      rw [← map_add]
      congr 1
      ext <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _
    (TauCeti.comp_left_mem_nuclearOperators ι₁ (TauCeti.comp_right_mem_nuclearOperators hnuc₁ π₁))
    (TauCeti.comp_left_mem_nuclearOperators ι₂ (TauCeti.comp_right_mem_nuclearOperators hnuc₂ π₂))

/-- **Arbitrary product permanence**: any product `∀ i, E i` of nuclear spaces is nuclear. -/
theorem IsNuclearSpace.pi {𝕜 ι : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsNuclearSpace 𝕜 (E i)] :
    IsNuclearSpace 𝕜 (∀ i, E i) := by
  classical
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨s, hs_le⟩ := seminorm_le_finset_sum_single_of_continuous hp
  let p_coord : ∀ i, Seminorm 𝕜 (E i) := fun i ↦ p.comp (LinearMap.single 𝕜 E i)
  have hp_coord : ∀ i, Continuous (p_coord i) := fun i ↦ by
    refine hp.comp (continuous_pi fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji
      have hid : (fun x : E j ↦ LinearMap.single 𝕜 E j x j) = id := by
        ext x; simp [LinearMap.single_apply]
      rw [hid]
      exact continuous_id
    · have h0 : (fun x : E i ↦ LinearMap.single 𝕜 E i x j) = fun _ ↦ (0 : E j) := by
        ext x; simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
      rw [h0]
      exact continuous_const
  have hex : ∀ i, ∃ (q_i : Seminorm 𝕜 (E i)) (_ : Continuous q_i) (hle : p_coord i ≤ q_i),
      Seminorm.localLinkingOfLe hle ∈
        TauCeti.nuclearOperators 𝕜 q_i.LocalCompletion (p_coord i).LocalCompletion :=
    fun i ↦ IsNuclearSpace.exists_le_mem_nuclearOperators (p_coord i) (hp_coord i)
  choose q_coord hq_cont hpq_coord hnuc_coord using hex
  let q : Seminorm 𝕜 (∀ i, E i) := ∑ i ∈ s, (q_coord i).comp (LinearMap.proj i)
  have hq_eq : ∀ x : ∀ i, E i, q x = ∑ i ∈ s, q_coord i (x i) := fun x ↦ by
    have hsum : ∀ t : Finset ι,
        (∑ i ∈ t, (q_coord i).comp (LinearMap.proj i)) x = ∑ i ∈ t, q_coord i (x i) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
        rfl
    exact hsum s
  have hq_cont_fn : Continuous q := by
    rw [show (q : (∀ i, E i) → ℝ) = fun x ↦ ∑ i ∈ s, q_coord i (x i) from funext hq_eq]
    exact continuous_finsetSum s fun i _ ↦ (hq_cont i).comp (continuous_apply i)
  have hpq : p ≤ q := fun x ↦ by
    refine (hs_le x).trans ?_
    rw [hq_eq x]
    exact Finset.sum_le_sum fun i _ ↦ hpq_coord i (x i)
  refine ⟨q, hq_cont_fn, hpq, ?_⟩
  let π_coord : ∀ i ∈ s, q.LocalCompletion →L[𝕜] (q_coord i).LocalCompletion := fun i hi ↦
    q.localCompletionLift ((q_coord i).toLocalCompletion.comp (LinearMap.proj i)) 1 fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, Seminorm.norm_toLocalCompletion,
        one_mul]
      rw [hq_eq x]
      exact Finset.single_le_sum (fun j _ ↦ apply_nonneg (q_coord j) (x j)) hi
  let ι_coord : ∀ i, (p_coord i).LocalCompletion →L[𝕜] p.LocalCompletion := fun i ↦
    (p_coord i).localCompletionLift (p.toLocalCompletion.comp (LinearMap.single 𝕜 E i)) 1
      fun y ↦ by simp [p_coord]
  have hdecomp : Seminorm.localLinkingOfLe hpq =
      ∑ i ∈ s.attach,
        (ι_coord i.val).comp
          ((Seminorm.localLinkingOfLe (hpq_coord i.val)).comp (π_coord i.val i.property)) := by
    ext v
    induction v using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, sum_apply]
      have hterm : ∀ i : s,
          ((ι_coord i.val).comp
              ((Seminorm.localLinkingOfLe (hpq_coord i.val)).comp (π_coord i.val i.property)))
            (q.toLocalCompletion x) =
            p.toLocalCompletion (LinearMap.single 𝕜 E i.val (x i.val)) := fun i ↦ by
        simp [π_coord, ι_coord]
      simp_rw [hterm, Finset.sum_attach s
        fun i ↦ p.toLocalCompletion (LinearMap.single 𝕜 E i (x i)), ← map_sum]
      apply eq_of_sub_eq_zero
      rw [← map_sub, ← norm_eq_zero, Seminorm.norm_toLocalCompletion]
      have htail : p (x - ∑ i ∈ s, LinearMap.single 𝕜 E i (x i)) = 0 := by
        have hx_le := hs_le (x - ∑ i ∈ s, LinearMap.single 𝕜 E i (x i))
        have hsum0 : ∑ i ∈ s,
            p (LinearMap.single 𝕜 E i ((x - ∑ j ∈ s, LinearMap.single 𝕜 E j (x j)) i)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hi]
        exact le_antisymm (hx_le.trans_eq hsum0) (apply_nonneg p _)
      simpa [map_sub, norm_sub_rev] using htail
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ ↦
    TauCeti.comp_left_mem_nuclearOperators (ι_coord i.val)
      (TauCeti.comp_right_mem_nuclearOperators (hnuc_coord i.val) (π_coord i.val i.property))

end ProductPermanence

/-! ### 2. Separated uniform completion of a nuclear space -/

section CompletionPermanence

/-- Isometric linear equivalence between `(p.completion hp).LocalCompletion` on
`UniformSpace.Completion E` and `p.LocalCompletion` on `E`. -/
private noncomputable def localCompletionEquivCompletion {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    (p.completion hp).LocalCompletion ≃L[𝕜] p.LocalCompletion :=
  let toComplL : E →L[𝕜] p.LocalCompletion :=
    { toLinearMap := p.toLocalCompletion
      cont := p.continuous_toLocalCompletion hp }
  let toCompl : UniformSpace.Completion E →L[𝕜] p.LocalCompletion := toComplL.fromCompletion
  let htoCompl_coe : ∀ x : E, toCompl (x : UniformSpace.Completion E) = p.toLocalCompletion x :=
    fun x ↦ toComplL.fromCompletion_apply_coe x
  let hnorm : ∀ w : UniformSpace.Completion E, ‖toCompl w‖ = p.completion hp w := fun w ↦ by
    induction w using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_norm.comp toCompl.continuous) (p.continuous_completion hp)
    | ih a => rw [htoCompl_coe, Seminorm.norm_toLocalCompletion, Seminorm.completion_coe]
  let fwd : (p.completion hp).LocalCompletion →L[𝕜] p.LocalCompletion :=
    (p.completion hp).localCompletionLift toCompl.toLinearMap 1 fun w ↦ by
      rw [one_mul]
      exact (hnorm w).le
  let bwd : p.LocalCompletion →L[𝕜] (p.completion hp).LocalCompletion :=
    p.localCompletionLift
      ((p.completion hp).toLocalCompletion.comp
        (UniformSpace.Completion.toComplL (S := 𝕜)).toLinearMap)
      1 fun x ↦ by simp
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (by
      ext y
      induction y using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id
      | ih a =>
        simp [fwd, bwd, htoCompl_coe])
    (by
      ext z
      induction z using (p.completion hp).localCompletionInduction with
      | hclosed => exact isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
      | ih w =>
        dsimp only [fwd]
        simp only [ContinuousLinearMap.comp_apply,
          Seminorm.localCompletionLift_apply_toLocalCompletion, ContinuousLinearMap.id_apply]
        induction w using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq (bwd.continuous.comp toCompl.continuous)
            ((p.completion hp).continuous_toLocalCompletion (p.continuous_completion hp))
        | ih a =>
          simp only [ContinuousLinearMap.coe_coe, htoCompl_coe]
          simp [bwd])

private theorem localLinking_completion_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E] {p q : Seminorm 𝕜 E} (hp : Continuous p)
    (hq : Continuous q) {C : ℝ≥0} (hpq : p ≤ C • q) :
    let hpqHat : p.completion hp ≤ C • q.completion hq := fun w ↦ by
      induction w using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le (p.continuous_completion hp) ((q.continuous_completion hq).const_smul _)
      | ih a => simpa only [Seminorm.completion_coe, smul_apply] using hpq a
    Seminorm.localLinking hpqHat =
      (localCompletionEquivCompletion hp).symm.toContinuousLinearMap.comp
        ((Seminorm.localLinking hpq).comp
          (localCompletionEquivCompletion hq).toContinuousLinearMap) := by
  intro hpqHat
  ext z
  induction z using (q.completion hq).localCompletionInduction with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih w =>
    rw [Seminorm.localLinking_apply_toLocalCompletion]
    induction w using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((p.completion hp).continuous_toLocalCompletion (p.continuous_completion hp))
        (((localCompletionEquivCompletion hp).symm.continuous.comp
          (Seminorm.localLinking hpq).continuous).comp
          ((localCompletionEquivCompletion hq).continuous.comp
            ((q.completion hq).continuous_toLocalCompletion (q.continuous_completion hq))))
    | ih a =>
      simp [localCompletionEquivCompletion]

/-- **Separated uniform completion permanence**: the separated uniform completion
`UniformSpace.Completion E` of a polynormable nuclear uniform topological vector space `E` is
nuclear. -/
theorem IsNuclearSpace.uniformCompletion {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E] [PolynormableSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    IsNuclearSpace 𝕜 (UniformSpace.Completion E) := by
  let ι := {p : Seminorm 𝕜 E // Continuous p}
  have : Nonempty ι := ⟨⟨0, continuous_const⟩⟩
  let f : SeminormFamily 𝕜 (UniformSpace.Completion E) ι := fun p ↦ p.val.completion p.property
  have hf : WithSeminorms f := (PolynormableSpace.withSeminorms 𝕜 E).completion
  have hdir : Directed (· ≤ ·) f := fun p₁ p₂ ↦ by
    have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
    refine ⟨⟨p₁.val ⊔ p₂.val, p₁.property.sup p₂.property⟩, ?_, ?_⟩
    · exact Seminorm.completion_le_of_le p₁.property (p₁.property.sup p₂.property) le_sup_left
    · exact Seminorm.completion_le_of_le p₂.property (p₁.property.sup p₂.property) le_sup_right
  refine IsNuclearSpace.of_withSeminorms hf hdir fun p ↦ ?_
  obtain ⟨q, hq_cont, hpq, hnuc⟩ := IsNuclearSpace.exists_le_mem_nuclearOperators p.val p.property
  have hpqHat : f p ≤ (1 : ℝ≥0) • f ⟨q, hq_cont⟩ := by
    rw [one_smul]
    exact Seminorm.completion_le_of_le p.property hq_cont hpq
  refine ⟨⟨q, hq_cont⟩, 1, hpqHat, ?_⟩
  rw [localLinking_completion_eq p.property hq_cont (by simpa only [one_smul] using hpq)]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_right_mem_nuclearOperators hnuc _)

end CompletionPermanence

/-! ### 3. Projective and injective topological tensor products -/

section TensorPermanence

private theorem projectiveLocalCompletionBilinear_bound {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) :
    ‖q.localCompletionLift
        ((p.projectiveTensor q).toLocalCompletion.comp (TensorProduct.mk 𝕜 E F x)) (p x)
        (fun y ↦ by
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, Seminorm.norm_toLocalCompletion]
          exact p.projectiveTensor_tmul_le q x y)‖ ≤ 1 * p x := by
  rw [one_mul]
  exact q.norm_localCompletionLift_le _ (p x) (apply_nonneg p x) _

private noncomputable def projectiveLocalCompletionBilinear {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    p.LocalCompletion →L[𝕜] q.LocalCompletion →L[𝕜]
      (p.projectiveTensor q).LocalCompletion :=
  let r := p.projectiveTensor q
  let B₀ : E →ₗ[𝕜] q.LocalCompletion →L[𝕜] r.LocalCompletion :=
    { toFun := fun x ↦
        q.localCompletionLift
          (r.toLocalCompletion.comp (TensorProduct.mk 𝕜 E F x)) (p x) fun y ↦ by
            simp only [LinearMap.comp_apply, TensorProduct.mk_apply,
              Seminorm.norm_toLocalCompletion]
            exact p.projectiveTensor_tmul_le q x y
      map_add' := fun x₁ x₂ ↦ by
        refine (q.localCompletionLift_unique _ _ _ fun y ↦ ?_).symm
        simp only [add_apply, Seminorm.localCompletionLift_apply_toLocalCompletion,
          LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.mk_apply, map_add]
      map_smul' := fun c x ↦ by
        refine (q.localCompletionLift_unique _ _ _ fun y ↦ ?_).symm
        simp only [smul_apply, Seminorm.localCompletionLift_apply_toLocalCompletion,
          LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.mk_apply, map_smul,
          RingHom.id_apply] }
  p.localCompletionLift B₀ 1 (projectiveLocalCompletionBilinear_bound p q)

private theorem projectiveLocalCompletionBilinear_apply_toLocalCompletion {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    projectiveLocalCompletionBilinear p q (p.toLocalCompletion x) (q.toLocalCompletion y) =
      (p.projectiveTensor q).toLocalCompletion (x ⊗ₜ[𝕜] y) := by
  simp [projectiveLocalCompletionBilinear]

private theorem norm_projectiveLocalCompletionBilinear_le {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : p.LocalCompletion) (v : q.LocalCompletion) :
    ‖projectiveLocalCompletionBilinear p q u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖projectiveLocalCompletionBilinear p q u v‖ ≤
      ‖projectiveLocalCompletionBilinear p q u‖ * ‖v‖ :=
    (projectiveLocalCompletionBilinear p q u).le_opNorm v
  have h2 : ‖projectiveLocalCompletionBilinear p q u‖ ≤ 1 * ‖u‖ :=
    p.norm_localCompletionLift_apply_le _ 1 (projectiveLocalCompletionBilinear_bound p q) u
  rw [one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))

private theorem projectiveLocalCompletionFunctional_bound {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F)
    (f : StrongDual 𝕜 p'.LocalCompletion) (g : StrongDual 𝕜 q'.LocalCompletion)
    (z : E ⊗[𝕜] F) :
    ‖TensorProduct.lift
        ({ toFun := fun x ↦ f (p'.toLocalCompletion x) • (g.toLinearMap.comp q'.toLocalCompletion)
           map_add' := fun _ _ ↦ by ext y; simp [map_add, add_smul]
           map_smul' := fun _ _ ↦ by ext y; simp [map_smul, smul_eq_mul, mul_assoc] } :
          E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) z‖ ≤
      (‖f‖ * ‖g‖) * (p'.projectiveTensor q') z := by
  let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ f (p'.toLocalCompletion x) • (g.toLinearMap.comp q'.toLocalCompletion)
      map_add' := fun _ _ ↦ by ext y; simp [map_add, add_smul]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul, smul_eq_mul, mul_assoc] }
  have hB : ∀ x y, normSeminorm 𝕜 𝕜 (B x y) ≤ (‖f‖ * ‖g‖) * p' x * q' y := fun x y ↦ by
    change ‖f (p'.toLocalCompletion x) * g (q'.toLocalCompletion y)‖ ≤ (‖f‖ * ‖g‖) * p' x * q' y
    rw [norm_mul]
    have hf : ‖f (p'.toLocalCompletion x)‖ ≤ ‖f‖ * p' x := by
      simpa only [Seminorm.norm_toLocalCompletion] using f.le_opNorm (p'.toLocalCompletion x)
    have hg : ‖g (q'.toLocalCompletion y)‖ ≤ ‖g‖ * q' y := by
      simpa only [Seminorm.norm_toLocalCompletion] using g.le_opNorm (q'.toLocalCompletion y)
    calc
      ‖f (p'.toLocalCompletion x)‖ * ‖g (q'.toLocalCompletion y)‖
          ≤ (‖f‖ * p' x) * (‖g‖ * q' y) :=
            mul_le_mul hf hg (norm_nonneg _) (mul_nonneg (norm_nonneg f) (apply_nonneg p' x))
      _ = (‖f‖ * ‖g‖) * p' x * q' y := by ring
  simpa only [coe_normSeminorm] using
    p'.apply_lift_le_mul_projectiveTensor q' (normSeminorm 𝕜 𝕜) B hB z

private noncomputable def projectiveLocalCompletionFunctional {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F)
    (f : StrongDual 𝕜 p'.LocalCompletion) (g : StrongDual 𝕜 q'.LocalCompletion) :
    StrongDual 𝕜 (p'.projectiveTensor q').LocalCompletion :=
  let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ f (p'.toLocalCompletion x) • (g.toLinearMap.comp q'.toLocalCompletion)
      map_add' := fun _ _ ↦ by ext y; simp [map_add, add_smul]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul, smul_eq_mul, mul_assoc] }
  (p'.projectiveTensor q').localCompletionLift (TensorProduct.lift B) (‖f‖ * ‖g‖)
    (projectiveLocalCompletionFunctional_bound p' q' f g)

private theorem projectiveLocalCompletionFunctional_tmul {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F)
    (f : StrongDual 𝕜 p'.LocalCompletion) (g : StrongDual 𝕜 q'.LocalCompletion)
    (x : E) (y : F) :
    projectiveLocalCompletionFunctional p' q' f g
        ((p'.projectiveTensor q').toLocalCompletion (x ⊗ₜ[𝕜] y)) =
      f (p'.toLocalCompletion x) * g (q'.toLocalCompletion y) := by
  simp [projectiveLocalCompletionFunctional]

private theorem norm_projectiveLocalCompletionFunctional_le {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F)
    (f : StrongDual 𝕜 p'.LocalCompletion) (g : StrongDual 𝕜 q'.LocalCompletion) :
    ‖projectiveLocalCompletionFunctional p' q' f g‖ ≤ ‖f‖ * ‖g‖ :=
  (p'.projectiveTensor q').norm_localCompletionLift_le _ (‖f‖ * ‖g‖)
    (mul_nonneg (norm_nonneg f) (norm_nonneg g))
    (projectiveLocalCompletionFunctional_bound p' q' f g)

private noncomputable def projectiveLocalCompletionEquiv {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    (LocallyConvex.ProjectiveTensor.seminorm p q).LocalCompletion ≃L[𝕜]
      (p.projectiveTensor q).LocalCompletion :=
  let s := LocallyConvex.ProjectiveTensor.seminorm p q
  let r := p.projectiveTensor q
  let fwd : s.LocalCompletion →L[𝕜] r.LocalCompletion :=
    s.localCompletionLift
      (r.toLocalCompletion.comp (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap) 1
      fun u ↦ by simp [s, r]
  let bwd : r.LocalCompletion →L[𝕜] s.LocalCompletion :=
    r.localCompletionLift
      (s.toLocalCompletion.comp (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap) 1
      fun z ↦ by simp [s, r]
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (by
      ext w
      induction w using r.localCompletionInduction with
      | hclosed => exact isClosed_eq (fwd.continuous.comp bwd.continuous) continuous_id
      | ih z => simp [fwd, bwd])
    (by
      ext v
      induction v using s.localCompletionInduction with
      | hclosed => exact isClosed_eq (bwd.continuous.comp fwd.continuous) continuous_id
      | ih u => simp [fwd, bwd])

private theorem projectiveLocalCompletion_tmul_hasSum
    {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {p p' : Seminorm 𝕜 E} {q q' : Seminorm 𝕜 F} (hp : p ≤ p') (hq : q ≤ q')
    (f : ℕ → StrongDual 𝕜 p'.LocalCompletion) (y : ℕ → p.LocalCompletion)
    (g : ℕ → StrongDual 𝕜 q'.LocalCompletion) (w : ℕ → q.LocalCompletion)
    (hprod_sum : Summable fun mn : ℕ × ℕ ↦
      ‖projectiveLocalCompletionFunctional p' q' (f mn.1) (g mn.2)‖ *
        ‖projectiveLocalCompletionBilinear p q (y mn.1) (w mn.2)‖)
    (hT_E : ∀ u, HasSum (fun m ↦ f m u • y m) (Seminorm.localLinkingOfLe hp u))
    (hT_F : ∀ v, HasSum (fun n ↦ g n v • w n) (Seminorm.localLinkingOfLe hq v))
    (e : ℕ ≃ ℕ × ℕ) (x₀ : E) (y₀ : F) :
    HasSum
      (fun k ↦ projectiveLocalCompletionFunctional p' q' (f (e k).1) (g (e k).2)
          ((p'.projectiveTensor q').toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)) •
        projectiveLocalCompletionBilinear p q (y (e k).1) (w (e k).2))
      ((p.projectiveTensor q).toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)) := by
  let B := projectiveLocalCompletionBilinear p q
  let Φ : ℕ × ℕ → StrongDual 𝕜 (p'.projectiveTensor q').LocalCompletion :=
    fun mn ↦ projectiveLocalCompletionFunctional p' q' (f mn.1) (g mn.2)
  let Z : ℕ × ℕ → (p.projectiveTensor q).LocalCompletion :=
    fun mn ↦ B (y mn.1) (w mn.2)
  let z' : (p'.projectiveTensor q').LocalCompletion :=
    (p'.projectiveTensor q').toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)
  have h1 : HasSum (fun m ↦ f m (p'.toLocalCompletion x₀) • y m) (p.toLocalCompletion x₀) := by
    simpa only [Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
      hT_E (p'.toLocalCompletion x₀)
  have h2 : HasSum (fun n ↦ g n (q'.toLocalCompletion y₀) • w n) (q.toLocalCompletion y₀) := by
    simpa only [Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
      hT_F (q'.toLocalCompletion y₀)
  have hb1 : HasSum (fun m ↦ B (f m (p'.toLocalCompletion x₀) • y m))
      (B (p.toLocalCompletion x₀)) := B.hasSum h1
  have hrow : ∀ m, HasSum (fun n ↦ Φ (m, n) z' • Z (m, n))
      (B (f m (p'.toLocalCompletion x₀) • y m) (q.toLocalCompletion y₀)) := fun m ↦ by
    refine ((B (f m (p'.toLocalCompletion x₀) • y m)).hasSum h2).congr_fun fun n ↦ ?_
    dsimp only [Φ, Z, z']
    rw [projectiveLocalCompletionFunctional_tmul]
    simp only [map_smul, smul_apply, smul_smul, mul_comm]
  have hterm_sum : Summable (fun mn : ℕ × ℕ ↦ Φ mn z' • Z mn) :=
    Summable.of_norm_bounded (hprod_sum.mul_left ‖z'‖) fun mn ↦ by
      rw [norm_smul]
      calc ‖Φ mn z'‖ * ‖Z mn‖
          ≤ (‖Φ mn‖ * ‖z'‖) * ‖Z mn‖ :=
            mul_le_mul_of_nonneg_right ((Φ mn).le_opNorm _) (norm_nonneg _)
        _ = ‖z'‖ * (‖Φ mn‖ * ‖Z mn‖) := by ring
  have heval_sum : HasSum (fun m ↦ B (f m (p'.toLocalCompletion x₀) • y m) (q.toLocalCompletion y₀))
      ((p.projectiveTensor q).toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)) := by
    have h0 := (ContinuousLinearMap.apply 𝕜 (p.projectiveTensor q).LocalCompletion
      (q.toLocalCompletion y₀)).hasSum hb1
    rwa [ContinuousLinearMap.apply_apply,
      projectiveLocalCompletionBilinear_apply_toLocalCompletion p q x₀ y₀] at h0
  have hfib : HasSum (fun m ↦ ∑' n, Φ (m, n) z' • Z (m, n))
      ((p.projectiveTensor q).toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)) :=
    heval_sum.congr_fun fun m ↦ (hrow m).tsum_eq
  have hrow_sum : ∀ m : ℕ, Summable fun n : ℕ ↦ Φ (m, n) z' • Z (m, n) := fun m ↦
    (hrow m).summable
  have hts : ∑' p : ℕ × ℕ, Φ p z' • Z p = ∑' m, ∑' n, Φ (m, n) z' • Z (m, n) :=
    hterm_sum.tsum_prod' hrow_sum
  have hdouble : HasSum (fun mn : ℕ × ℕ ↦ Φ mn z' • Z mn)
      ((p.projectiveTensor q).toLocalCompletion (x₀ ⊗ₜ[𝕜] y₀)) := by
    have hsum := hterm_sum.hasSum
    rwa [hts, hfib.tsum_eq] at hsum
  exact e.hasSum_iff.2 hdouble

/-- **Projective tensor product permanence**: if `E` and `F` are nuclear spaces over `[RCLike 𝕜]`,
then `LocallyConvex.ProjectiveTensor 𝕜 E F` is nuclear. -/
theorem LocallyConvex.ProjectiveTensor.isNuclearSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) := by
  let ι := {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}
  have : Nonempty ι := ⟨(⟨0, continuous_const⟩, ⟨0, continuous_const⟩)⟩
  let fam : SeminormFamily 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) ι :=
    fun pq ↦ LocallyConvex.ProjectiveTensor.seminorm pq.1.val pq.2.val
  have hfam : WithSeminorms fam := LocallyConvex.ProjectiveTensor.withSeminorms
  have hdir : Directed (· ≤ ·) fam := fun pq₁ pq₂ ↦ by
    have hcontE : Continuous (pq₁.1.val ⊔ pq₂.1.val) := pq₁.1.property.max pq₂.1.property
    have hcontF : Continuous (pq₁.2.val ⊔ pq₂.2.val) := pq₁.2.property.max pq₂.2.property
    refine ⟨(⟨pq₁.1.val ⊔ pq₂.1.val, hcontE⟩, ⟨pq₁.2.val ⊔ pq₂.2.val, hcontF⟩), ?_, ?_⟩
    · intro u
      exact Seminorm.projectiveTensor_mono le_sup_left le_sup_left u.toTensorProduct
    · intro u
      exact Seminorm.projectiveTensor_mono le_sup_right le_sup_right u.toTensorProduct
  refine IsNuclearSpace.of_withSeminorms hfam hdir fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨p', hp', hp_le, hnucE⟩ := IsNuclearSpace.exists_le_mem_nuclearOperators p hp
  obtain ⟨q', hq', hq_le, hnucF⟩ := IsNuclearSpace.exists_le_mem_nuclearOperators q hq
  have hr_le : fam (⟨p, hp⟩, ⟨q, hq⟩) ≤ (1 : ℝ≥0) • fam (⟨p', hp'⟩, ⟨q', hq'⟩) := by
    rw [one_smul]
    intro u
    exact Seminorm.projectiveTensor_mono hp_le hq_le u.toTensorProduct
  refine ⟨(⟨p', hp'⟩, ⟨q', hq'⟩), 1, hr_le, ?_⟩
  let r : Seminorm 𝕜 (E ⊗[𝕜] F) := p.projectiveTensor q
  let r' : Seminorm 𝕜 (E ⊗[𝕜] F) := p'.projectiveTensor q'
  have hr'_le : r ≤ r' := Seminorm.projectiveTensor_mono hp_le hq_le
  let e_pq : (LocallyConvex.ProjectiveTensor.seminorm p q).LocalCompletion ≃L[𝕜]
      r.LocalCompletion :=
    projectiveLocalCompletionEquiv p q
  let e_pq' : (LocallyConvex.ProjectiveTensor.seminorm p' q').LocalCompletion ≃L[𝕜]
      r'.LocalCompletion :=
    projectiveLocalCompletionEquiv p' q'
  have hlink_eq : Seminorm.localLinking hr_le =
      e_pq.symm.toContinuousLinearMap.comp
        ((Seminorm.localLinkingOfLe hr'_le).comp e_pq'.toContinuousLinearMap) := by
    ext v
    induction v using (LocallyConvex.ProjectiveTensor.seminorm p' q').localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      change (Seminorm.localLinking hr_le)
          ((LocallyConvex.ProjectiveTensor.seminorm p' q').toLocalCompletion u) = _
      rw [Seminorm.localLinking_apply_toLocalCompletion]
      change (LocallyConvex.ProjectiveTensor.seminorm p q).toLocalCompletion u = _
      simp [e_pq, e_pq', projectiveLocalCompletionEquiv, r, r']
  rw [hlink_eq]
  refine TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators ?_ _)
  obtain ⟨f, y, hfy_sum, hT_E⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnucE
  obtain ⟨g, w, hgw_sum, hT_F⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnucF
  let B := projectiveLocalCompletionBilinear p q
  let Φ : ℕ × ℕ → StrongDual 𝕜 r'.LocalCompletion :=
    fun mn ↦ projectiveLocalCompletionFunctional p' q' (f mn.1) (g mn.2)
  let Z : ℕ × ℕ → r.LocalCompletion :=
    fun mn ↦ B (y mn.1) (w mn.2)
  have hprod_sum : Summable (fun mn : ℕ × ℕ ↦ ‖Φ mn‖ * ‖Z mn‖) := by
    have hmul_sum : Summable (fun mn : ℕ × ℕ ↦ (‖f mn.1‖ * ‖y mn.1‖) * (‖g mn.2‖ * ‖w mn.2‖)) :=
      hfy_sum.mul_of_nonneg hgw_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hmul_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨m, n⟩ ↦ ?_
    have hΦ : ‖Φ (m, n)‖ ≤ ‖f m‖ * ‖g n‖ :=
      norm_projectiveLocalCompletionFunctional_le p' q' (f m) (g n)
    have hZ : ‖Z (m, n)‖ ≤ ‖y m‖ * ‖w n‖ :=
      norm_projectiveLocalCompletionBilinear_le p q (y m) (w n)
    calc
      ‖Φ (m, n)‖ * ‖Z (m, n)‖ ≤ (‖f m‖ * ‖g n‖) * (‖y m‖ * ‖w n‖) :=
        mul_le_mul hΦ hZ (norm_nonneg _) (by positivity)
      _ = (‖f m‖ * ‖y m‖) * (‖g n‖ * ‖w n‖) := by ring
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
  refine ⟨fun k ↦ Φ (e k), fun k ↦ Z (e k), e.summable_iff.2 hprod_sum, ?_⟩
  let op : ℕ → r'.LocalCompletion →L[𝕜] r.LocalCompletion := fun k ↦ (Φ (e k)).smulRight (Z (e k))
  have hop_sum : Summable (fun k ↦ ‖op k‖) :=
    (e.summable_iff.2 hprod_sum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      simp [op, ContinuousLinearMap.norm_smulRight_apply]
  have hhas_S : ∀ v : r'.LocalCompletion,
      HasSum (fun k ↦ Φ (e k) v • Z (e k)) ((∑' k, op k) v) := fun v ↦ by
    simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
      (ContinuousLinearMap.apply 𝕜 r.LocalCompletion v).hasSum hop_sum.of_norm.hasSum
  have hS_eq : ∑' k, op k = Seminorm.localLinkingOfLe hr'_le := by
    ext v
    induction v using r'.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (∑' k, op k).continuous (Seminorm.localLinkingOfLe hr'_le).continuous
    | ih z =>
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      have hhas_z : HasSum (fun k ↦ Φ (e k) (r'.toLocalCompletion z) • Z (e k))
          (r.toLocalCompletion z) := by
        induction z with
        | tmul x₀ y₀ =>
          exact projectiveLocalCompletion_tmul_hasSum hp_le hq_le f y g w hprod_sum hT_E hT_F
            e x₀ y₀
        | add u v hu hv =>
          have hadd := hu.add hv
          rw [← map_add r.toLocalCompletion] at hadd
          refine hadd.congr_fun fun k ↦ ?_
          simp only [map_add, add_smul]
      exact (hhas_S (r'.toLocalCompletion z)).unique hhas_z
  intro v
  rw [← hS_eq]
  exact hhas_S v

/-- **Completed projective tensor product permanence**:
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F` is nuclear whenever `E` and `F` are nuclear over
`[RCLike 𝕜]`. -/
theorem LocallyConvex.CompletedProjectiveTensor.isNuclearSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
  let _ : IsNuclearSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) :=
    LocallyConvex.ProjectiveTensor.isNuclearSpace
  IsNuclearSpace.uniformCompletion

/-- **Injective tensor product permanence**: `LocallyConvex.InjectiveTensorProduct 𝕜 E F` is
nuclear whenever `E` and `F` are nuclear over `[RCLike 𝕜]`. -/
theorem LocallyConvex.InjectiveTensorProduct.isNuclearSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.InjectiveTensorProduct 𝕜 E F) :=
  let _ : IsNuclearSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) :=
    LocallyConvex.ProjectiveTensor.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv
    (IsNuclearSpace.projectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm

/-- **Completed injective tensor product permanence**:
`LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F` is nuclear whenever `E` and `F` are nuclear
over `[RCLike 𝕜]`. -/
theorem LocallyConvex.CompletedInjectiveTensorProduct.isNuclearSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.CompletedInjectiveTensorProduct 𝕜 E F) :=
  let _ : IsNuclearSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
    LocallyConvex.CompletedProjectiveTensor.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv
    (IsNuclearSpace.completedProjectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).symm

end TensorPermanence

/-! ### 4. Montel property and nuclear dual projective limits -/

section MontelAndDualProjectiveLimit

/-- Every complete polynormable nuclear uniform vector space over `[RCLike 𝕜]` has the
Heine–Borel property (`MontelSpace 𝕜 E`). -/
theorem IsNuclearSpace.toMontelSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [CompleteSpace E]
    [IsNuclearSpace 𝕜 E] : MontelSpace 𝕜 E :=
  let _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  ⟨fun _ hK_closed hK_bdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hK_closed hK_bdd⟩

/-- The projective limit `TauCeti.dualProjectiveLimit T` of the duals of a sequence of Banach spaces
with nuclear bonding maps `T n : B n →L[𝕜] B (n + 1)` is nuclear. -/
theorem TauCeti.dualProjectiveLimit.isNuclearSpace {𝕜 : Type*} [RCLike 𝕜] {B : ℕ → Type*}
    [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)] [∀ n, CompleteSpace (B n)]
    {T : ∀ n, B n →L[𝕜] B (n + 1)}
    (hT : ∀ n, T n ∈ TauCeti.nuclearOperators 𝕜 (B n) (B (n + 1))) :
    IsNuclearSpace 𝕜 (TauCeti.dualProjectiveLimit T) := by
  refine IsNuclearSpace.of_forall_exists_absolutelySumming_two fun p hp ↦ ?_
  obtain ⟨j, C, hC⟩ := TauCeti.dualProjectiveLimit.exists_bound_of_continuous p hp
  let p_j : Seminorm 𝕜 (TauCeti.dualProjectiveLimit T) :=
    (normSeminorm 𝕜 (StrongDual 𝕜 (B j))).comp (TauCeti.dualProjectiveLimit.coord T j).toLinearMap
  let q₀ : Seminorm 𝕜 (TauCeti.dualProjectiveLimit T) :=
    (normSeminorm 𝕜 (StrongDual 𝕜 (B (j + 1)))).comp
      (TauCeti.dualProjectiveLimit.coord T (j + 1)).toLinearMap
  let K : ℝ≥0 := max (C * ‖T j‖₊) 1
  let q : Seminorm 𝕜 (TauCeti.dualProjectiveLimit T) := p ⊔ K • q₀
  have hq₀_cont : Continuous q₀ :=
    continuous_norm.comp (TauCeti.dualProjectiveLimit.coord T (j + 1)).continuous
  have hq_cont : Continuous q := hp.max (hq₀_cont.const_smul (K : ℝ))
  have hpq : p ≤ q := le_sup_left
  refine ⟨q, hq_cont, hpq, ?_⟩
  have hT_adj : ContinuousLinearMap.precomp 𝕜 (T j) ∈
      TauCeti.absolutelySummingOperators 𝕜 2
        (StrongDual 𝕜 (B (j + 1))) (StrongDual 𝕜 (B j)) :=
    TauCeti.mem_absolutelySummingOperators_of_mem_nuclear 2
      (ContinuousLinearMap.precomp_mem_nuclearOperators (hT j))
  have hq₀_le : ∀ f : TauCeti.dualProjectiveLimit T, (K : ℝ) * q₀ f ≤ q f := fun f ↦
    le_sup_right (a := p f) (b := (K • q₀) f)
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (by simp [K])
  let L_next : q.LocalCompletion →L[𝕜] StrongDual 𝕜 (B (j + 1)) :=
    q.localCompletionLift (TauCeti.dualProjectiveLimit.coord T (j + 1)).toLinearMap (K : ℝ)⁻¹
      fun f ↦ by
        rw [le_inv_mul_iff₀ hK_pos]
        simpa [q₀] using hq₀_le f
  obtain ⟨π₂_const, hπ₂_nonneg, hpi_bound⟩ := TauCeti.mem_absolutelySummingOperators_iff.1 hT_adj
  rw [TauCeti.mem_absolutelySummingOperators_iff]
  refine ⟨(C : ℝ) * π₂_const * (K : ℝ)⁻¹, by positivity, fun n v ↦ ?_⟩
  let lhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun u ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (u i))‖
  let rhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun u ↦ ((C : ℝ) * π₂_const * (K : ℝ)⁻¹) * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 u
  have hlhs_cont : Continuous lhs := by
    have hcomp : Continuous (fun u : Fin n → q.LocalCompletion ↦
        fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (u i)) :=
      continuous_pi fun i ↦ (Seminorm.localLinkingOfLe hpq).continuous.comp (continuous_apply i)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ p.LocalCompletion)).comp hcomp).norm
  have hrhs_cont : Continuous rhs :=
    continuous_const.mul (TauCeti.continuous_weakLpNorm (𝕜 := 𝕜) (E := q.LocalCompletion) 2)
  have hdense : DenseRange (Pi.map fun _ : Fin n ↦ q.toLocalCompletion) :=
    DenseRange.piMap (fun _ ↦ q.denseRange_toLocalCompletion)
  have hclosed : IsClosed {u : Fin n → q.LocalCompletion | lhs u ≤ rhs u} :=
    isClosed_le hlhs_cont hrhs_cont
  refine hdense.induction_on v hclosed fun f ↦ ?_
  dsimp only [lhs, rhs, Pi.map]
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hLHS_le : ‖WithLp.toLp 2 (fun i : Fin n ↦
      Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (f i)))‖ ≤
      (C : ℝ) * ‖WithLp.toLp 2 (fun i : Fin n ↦
        ContinuousLinearMap.precomp 𝕜 (T j)
          (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i)))‖ := by
    rw [PiLp.norm_eq_sum h2pos, PiLp.norm_eq_sum h2pos, ENNReal.toReal_ofNat, one_div]
    have hterm : ∀ i : Fin n,
        ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (f i))‖ ^ (2 : ℝ) ≤
          ((C : ℝ) * ‖ContinuousLinearMap.precomp 𝕜 (T j)
            (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i))‖) ^ (2 : ℝ) := fun i ↦ by
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion]
      have hcoord_eq : ContinuousLinearMap.precomp 𝕜 (T j)
          (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i)) =
          TauCeti.dualProjectiveLimit.coord T j (f i) := by
        ext x
        simp
      rw [hcoord_eq]
      exact Real.rpow_le_rpow (apply_nonneg p _)
        (by simpa only [TauCeti.dualProjectiveLimit.coord_apply] using hC (f i)) (by norm_num)
    have hsum_le : ∑ i : Fin n,
        ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (f i))‖ ^ (2 : ℝ) ≤
        (C : ℝ) ^ (2 : ℝ) * ∑ i : Fin n, ‖ContinuousLinearMap.precomp 𝕜 (T j)
          (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i))‖ ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [Real.mul_rpow C.coe_nonneg (norm_nonneg _)] using hterm i
    calc
      (∑ i : Fin n, ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (f i))‖ ^ (2 : ℝ)) ^
          (2 : ℝ)⁻¹
          ≤ ((C : ℝ) ^ (2 : ℝ) * ∑ i : Fin n, ‖ContinuousLinearMap.precomp 𝕜 (T j)
              (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i))‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by norm_num)
      _ = (C : ℝ) * (∑ i : Fin n, ‖ContinuousLinearMap.precomp 𝕜 (T j)
            (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i))‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul C.coe_nonneg]
          norm_num
  have hpi : ‖WithLp.toLp 2 (fun i : Fin n ↦
      ContinuousLinearMap.precomp 𝕜 (T j)
        (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i)))‖ ≤
      π₂_const * TauCeti.weakLpNorm (𝕜 := 𝕜) 2
        (fun i : Fin n ↦ TauCeti.dualProjectiveLimit.coord T (j + 1) (f i)) :=
    hpi_bound n _
  have hweak : TauCeti.weakLpNorm (𝕜 := 𝕜) 2
      (fun i : Fin n ↦ L_next (q.toLocalCompletion (f i))) ≤
      ‖L_next‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ q.toLocalCompletion (f i)) :=
    TauCeti.weakLpNorm_comp_le 2 L_next _
  have hL_norm : ‖L_next‖ ≤ (K : ℝ)⁻¹ :=
    q.norm_localCompletionLift_le _ (K : ℝ)⁻¹ (inv_nonneg.mpr K.coe_nonneg) _
  have hL_eq : (fun i : Fin n ↦ L_next (q.toLocalCompletion (f i))) =
      fun i : Fin n ↦ TauCeti.dualProjectiveLimit.coord T (j + 1) (f i) := funext fun i ↦ by
    simp [L_next]
  rw [hL_eq] at hweak
  calc
    ‖WithLp.toLp 2 (fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (f i)))‖
        ≤ (C : ℝ) * ‖WithLp.toLp 2 (fun i : Fin n ↦
            ContinuousLinearMap.precomp 𝕜 (T j)
              (TauCeti.dualProjectiveLimit.coord T (j + 1) (f i)))‖ := hLHS_le
    _ ≤ (C : ℝ) * (π₂_const * TauCeti.weakLpNorm (𝕜 := 𝕜) 2
          (fun i : Fin n ↦ TauCeti.dualProjectiveLimit.coord T (j + 1) (f i))) :=
        mul_le_mul_of_nonneg_left hpi C.coe_nonneg
    _ ≤ (C : ℝ) * (π₂_const * ((K : ℝ)⁻¹ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2
          (fun i : Fin n ↦ q.toLocalCompletion (f i)))) := by
        gcongr
        exact hweak.trans (mul_le_mul_of_nonneg_right hL_norm (apply_nonneg _ _))
    _ = ((C : ℝ) * π₂_const * (K : ℝ)⁻¹) *
          TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ q.toLocalCompletion (f i)) := by ring

end MontelAndDualProjectiveLimit

/-! ### 5. Strong dual of a nuclear Fréchet space -/

section StrongDualNuclearFrechet

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Submodule of `lp (fun k : ℕ ↦ (h k).LocalCompletion) 2` consisting of weighted diagonal
images of vectors in `E`. -/
private noncomputable def dualWeightSubmodule (h : ℕ → Seminorm 𝕜 E) (ω : ℕ → ℝ) :
    Submodule 𝕜 (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) where
  carrier := {u | ∃ x : E, ∀ k : ℕ, u k = (ω k : 𝕜) • (h k).toLocalCompletion x}
  add_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun k ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, hx k, hy k, map_add, smul_add]⟩
  zero_mem' := ⟨0, fun k ↦ by simp⟩
  smul_mem' := by
    rintro c u ⟨x, hx⟩
    exact ⟨c • x, fun k ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, hx k, map_smul]; rw [smul_comm]⟩

private noncomputable def mkDualWeight (h : ℕ → Seminorm 𝕜 E) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) : dualWeightSubmodule h ω :=
  ⟨⟨fun k ↦ (ω k : 𝕜) • (h k).toLocalCompletion x, by
    rw [memℓp_gen_iff (by norm_num)]
    exact hx.congr fun k ↦ by simp [norm_smul, abs_of_pos (hω k)]⟩, ⟨x, fun _ ↦ rfl⟩⟩

private theorem norm_sq_mkDualWeight (h : ℕ → Seminorm 𝕜 E) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    ‖mkDualWeight h hω x hx‖ ^ 2 = ∑' k : ℕ, (ω k * h k x) ^ 2 := by
  change ‖(mkDualWeight h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)‖ ^ 2 = _
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (mkDualWeight h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]; exact tsum_congr fun k ↦ by simp [mkDualWeight, norm_smul, abs_of_pos (hω k)]

section FrechetWeight

variable [UniformSpace E] [IsFrechetSpace 𝕜 E]

private theorem isClosed_dualWeightSubmodule
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    IsClosed (dualWeightSubmodule h ω : Set (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  rw [← isSeqClosed_iff_isClosed]
  intro u u₀ hu hlim
  choose x hx using hu
  have hx_cauchy : CauchySeq x := by
    have hbasis : (𝓤 E).HasBasis (fun sr : Finset ℕ × ℝ ↦ 0 < sr.2)
        (fun sr ↦ {ab : E × E | ab.2 - ab.1 ∈ (sr.1.sup h).ball 0 sr.2}) := by
      rw [uniformity_eq_comap_nhds_zero E]; exact h_ws.hasBasis_zero_ball.comap _
    rw [hbasis.cauchySeq_iff]
    rintro ⟨s, ε⟩ hε
    have hc := Metric.cauchySeq_iff.mp hlim.cauchySeq
    have hstep : ∀ k ∈ s, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, h k (x n - x m) < ε := fun k _ ↦ by
      obtain ⟨N, hN⟩ := hc (ω k * ε) (mul_pos (hω k) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hcoord := (lp.norm_apply_le_norm (by norm_num) (u n - u m) k).trans_lt
        (by simpa [dist_eq_norm] using hN n hn m hm)
      have hsub : (u n - u m) k = (ω k : 𝕜) • (h k).toLocalCompletion (x n - x m) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, hx n k, hx m k, map_sub, smul_sub]
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
        Seminorm.norm_toLocalCompletion] at hcoord
      exact lt_of_mul_lt_mul_left hcoord (hω k).le
    choose N hN using hstep
    refine ⟨s.attach.sup (fun k ↦ N k.val k.property), fun m hm n hn ↦ ?_⟩
    change x n - x m ∈ (s.sup h).ball 0 ε
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun k hk ↦ ?_
    have hNk : N k hk ≤ s.attach.sup (fun j ↦ N j.val j.property) :=
      Finset.le_sup (f := fun j : {j // j ∈ s} ↦ N j.val j.property) (Finset.mem_attach s ⟨k, hk⟩)
    exact hN k hk m (hNk.trans hm) n (hNk.trans hn)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨x₀, fun k ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)) :=
    ((lp.evalCLM 𝕜 (fun k : ℕ ↦ (h k).LocalCompletion) (p := 2) k).continuous.tendsto u₀).comp hlim
  have h2 : Tendsto (fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)) atTop
      (𝓝 ((ω k : 𝕜) • (h k).toLocalCompletion x₀)) :=
    (((continuous_const_smul (ω k : 𝕜)).comp
      ((h k).continuous_toLocalCompletion (h_ws.continuous_seminorm k))).tendsto x₀).comp hx₀
  rw [show (fun n ↦ u n k) = fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)
    from funext fun n ↦ hx n k] at h1
  exact tendsto_nhds_unique h1 h2

private theorem dualWeightSubmodule_val_unique
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    {u : dualWeightSubmodule h ω} {x₁ x₂ : E}
    (h₁ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₁)
    (h₂ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₂) : x₁ = x₂ := by
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have hzero : ∀ k, h k (x₁ - x₂) = 0 := fun k ↦ by
    have hω_ne : (ω k : 𝕜) ≠ 0 := by exact_mod_cast (hω k).ne'
    have hlc := smul_right_injective _ hω_ne ((h₁ k).symm.trans (h₂ k))
    rw [← Seminorm.norm_toLocalCompletion, map_sub, hlc, sub_self, norm_zero]
  apply eq_of_sub_eq_zero; by_contra hne
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := h_ws.hasBasis_zero_ball.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne] : (0 : E) ∈ ({x₁ - x₂}ᶜ)))
  refine hsub ?_ rfl
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hr fun k _ ↦ by simpa [hzero k] using hr

private noncomputable def dualWeightToECLM
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    dualWeightSubmodule h ω →L[𝕜] E :=
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  let f : dualWeightSubmodule h ω →ₗ[𝕜] E :=
    { toFun := fun u ↦ u.property.choose
      map_add' := fun u v ↦
        dualWeightSubmodule_val_unique h_ws hω (u := u + v) (u + v).property.choose_spec fun k ↦ by
          simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, u.property.choose_spec k,
            v.property.choose_spec k, map_add, smul_add]
      map_smul' := fun c u ↦
        dualWeightSubmodule_val_unique h_ws hω (u := c • u) (c • u).property.choose_spec fun k ↦ by
          simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, u.property.choose_spec k,
            map_smul, RingHom.id_apply]; rw [smul_comm] }
  have hle : ∀ (u : dualWeightSubmodule h ω) (k : ℕ), h k (f u) ≤ (ω k)⁻¹ * ‖u‖ := fun u k ↦ by
    have h1 : ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ≤ ‖u‖ :=
      lp.norm_apply_le_norm (by norm_num) (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k
    rw [u.property.choose_spec k, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
      Seminorm.norm_toLocalCompletion] at h1
    exact (le_inv_mul_iff₀ (hω k)).mpr h1
  ⟨f, WithSeminorms.continuous_of_isBounded (norm_withSeminorms 𝕜 (dualWeightSubmodule h ω)) h_ws f
    fun k ↦ ⟨{()}, ⟨(ω k)⁻¹, inv_nonneg.mpr (hω k).le⟩, fun u ↦ by
      have hsub : (Seminorm.comp (h k) f) u = (h k) (f u) := rfl
      have hsup : ((({()} : Finset Unit).sup
          (fun _ ↦ normSeminorm 𝕜 ↥(dualWeightSubmodule h ω))) u) = ‖u‖ := by
        simp only [Finset.sup_singleton, coe_normSeminorm]
      rw [hsub]
      change h k (f u) ≤ (ω k)⁻¹ *
        ((({()} : Finset Unit).sup
          (fun _ ↦ normSeminorm 𝕜 ↥(dualWeightSubmodule h ω))) u)
      rw [hsup]
      exact hle u k⟩⟩

private theorem dualWeightToECLM_spec
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (u : dualWeightSubmodule h ω) (k : ℕ) :
    (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω u) :=
  u.property.choose_spec k

private noncomputable def dualWeightIncl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k) :
    dualWeightSubmodule h ω₁ →L[𝕜] dualWeightSubmodule h ω₂ := by
  have hcoord : ∀ (u : dualWeightSubmodule h ω₁) (k : ℕ),
      (ω₂ k * h k (dualWeightToECLM h_ws hω₁ u)) ^ 2 ≤
        ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 := fun u k ↦ by
    rw [dualWeightToECLM_spec h_ws hω₁ u k, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hω₁ k), Seminorm.norm_toLocalCompletion]
    exact pow_le_pow_left₀ (mul_nonneg (hω₂ k).le (apply_nonneg _ _))
      (mul_le_mul_of_nonneg_right (hle k) (apply_nonneg _ _)) 2
  have hu_sum : ∀ u : dualWeightSubmodule h ω₁,
      Summable fun k : ℕ ↦ ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 := fun u ↦ by
    have h2 := lp.memℓp (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
    rw [memℓp_gen_iff (by norm_num)] at h2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h2
  have hmem : ∀ u : dualWeightSubmodule h ω₁,
      Summable fun k : ℕ ↦ (ω₂ k * h k (dualWeightToECLM h_ws hω₁ u)) ^ 2 := fun u ↦
    (hu_sum u).of_nonneg_of_le (fun _ ↦ by positivity) (hcoord u)
  let f : dualWeightSubmodule h ω₁ →ₗ[𝕜] dualWeightSubmodule h ω₂ :=
    { toFun := fun u ↦ mkDualWeight h hω₂ (dualWeightToECLM h_ws hω₁ u) (hmem u)
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply lp.ext; funext k
        change (ω₂ k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω₁ (u + v)) =
          (ω₂ k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω₁ u) +
            (ω₂ k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω₁ v)
        rw [map_add, map_add, smul_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply lp.ext; funext k
        change (ω₂ k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω₁ (c • u)) =
          c • ((ω₂ k : 𝕜) • (h k).toLocalCompletion (dualWeightToECLM h_ws hω₁ u))
        rw [map_smul, map_smul, smul_comm] }
  refine f.mkContinuous 1 fun u ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖mkDualWeight h hω₂ (dualWeightToECLM h_ws hω₁ u) (hmem u)‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [norm_sq_mkDualWeight]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [show ‖u‖ ^ 2 = ∑' k : ℕ, ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ^ 2 from hlp]
  exact (hmem u).tsum_le_tsum (hcoord u) (hu_sum u)

private theorem dualWeightToECLM_incl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k)
    (u : dualWeightSubmodule h ω₁) :
    dualWeightToECLM h_ws hω₂ (dualWeightIncl h_ws hω₁ hω₂ hle u) =
      dualWeightToECLM h_ws hω₁ u :=
  dualWeightSubmodule_val_unique h_ws hω₂ (dualWeightToECLM_spec h_ws hω₂ _) fun _ ↦ rfl

private theorem norm_sq_dualWeightIncl
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hle : ∀ k, ω₂ k ≤ ω₁ k)
    (u : dualWeightSubmodule h ω₁) :
    ‖dualWeightIncl h_ws hω₁ hω₂ hle u‖ ^ 2 =
      ∑' k : ℕ, (ω₂ k * h k (dualWeightToECLM h_ws hω₁ u)) ^ 2 := by
  change ‖(dualWeightIncl h_ws hω₁ hω₂ hle u :
    lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)‖ ^ 2 = _
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (dualWeightIncl h_ws hω₁ hω₂ hle u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]; refine tsum_congr fun k ↦ ?_
  have hspec := dualWeightToECLM_spec h_ws hω₂ (dualWeightIncl h_ws hω₁ hω₂ hle u) k
  rw [dualWeightToECLM_incl] at hspec
  rw [hspec, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω₂ k), Seminorm.norm_toLocalCompletion]

private theorem exists_shrunk_dualWeight_hilbertSchmidt
    {h : ℕ → Seminorm 𝕜 E} {h_mono : Monotone h}
    (h_ws : WithSeminorms h) (hh : ∀ k, (h k).IsHilbert)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    ∃ (ω' : ℕ → ℝ) (hω' : ∀ k, 0 < ω' k) (hle : ∀ k, ω' k ≤ ω k),
      let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
        fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)
      ∀ {ι : Type*} (b : HilbertBasis ι 𝕜 (dualWeightSubmodule h ω)),
        (dualWeightIncl h_ws hω hω' hle).hilbertSchmidtEnergy b ≠ ∞ := by
  let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
    fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)
  have : CompleteSpace (dualWeightSubmodule h ω) :=
    (isClosed_dualWeightSubmodule h_ws hω).completeSpace_coe
  obtain ⟨w, b₀, -⟩ := exists_hilbertBasis 𝕜 (dualWeightSubmodule h ω)
  let L : ∀ k, dualWeightSubmodule h ω →L[𝕜] (h k).LocalCompletion := fun k ↦
    ((h k).toLocalCompletion.comp (dualWeightToECLM h_ws hω).toLinearMap).mkContinuous (ω k)⁻¹
      fun u ↦ by
        have h1 : ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ≤ ‖u‖ :=
          lp.norm_apply_le_norm (by norm_num) (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k
        rw [dualWeightToECLM_spec h_ws hω u k, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
          Seminorm.norm_toLocalCompletion] at h1
        simpa [Seminorm.norm_toLocalCompletion] using (le_inv_mul_iff₀ (hω k)).mpr h1
  have hL_hs : ∀ k : ℕ, (L k).hilbertSchmidtEnergy b₀ ≠ ∞ := fun k ↦ by
    have hfac : L k = (Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k))).comp (L (k + 1)) := by
      ext u; simp [L]
    rw [hfac]
    exact ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_of_mem_absolutelySummingOperators_two
      (TauCeti.comp_right_mem_absolutelySummingOperators
        (TauCeti.mem_absolutelySummingOperators_of_mem_nuclear 2 (h_nuc k)) (L (k + 1))) b₀
  have hS_sum : ∀ k : ℕ, Summable fun γ : w ↦ h k (dualWeightToECLM h_ws hω (b₀ γ)) ^ 2 :=
    fun k ↦ ((ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable (L k) b₀).mp
      (hL_hs k)).congr fun γ ↦ by simp [L, Seminorm.norm_toLocalCompletion]
  let S : ℕ → ℝ := fun k ↦ ∑' γ : w, h k (dualWeightToECLM h_ws hω (b₀ γ)) ^ 2
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k ↦ tsum_nonneg fun _ ↦ by positivity
  let ω' : ℕ → ℝ := fun k ↦ min (ω k) ((1 / 2 : ℝ) ^ (k + 1) / Real.sqrt (S k + 1))
  have hω' : ∀ k, 0 < ω' k := fun k ↦
    lt_min (hω k) (div_pos (by positivity) (Real.sqrt_pos.mpr (by linarith [hS_nonneg k])))
  have hle : ∀ k, ω' k ≤ ω k := fun k ↦ min_le_left _ _
  have : CompleteSpace (dualWeightSubmodule h ω') :=
    (isClosed_dualWeightSubmodule h_ws hω').completeSpace_coe
  refine ⟨ω', hω', hle, fun {ι} b ↦ ?_⟩
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_indep _ b b₀,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  simp_rw [norm_sq_dualWeightIncl]
  have hrow_sum : ∀ k : ℕ, Summable fun γ : w ↦
      (ω' k * h k (dualWeightToECLM h_ws hω (b₀ γ))) ^ 2 := fun k ↦
    ((hS_sum k).mul_left (ω' k ^ 2)).congr fun γ ↦ by ring
  have houter : Summable fun k : ℕ ↦
      ∑' γ : w, (ω' k * h k (dualWeightToECLM h_ws hω (b₀ γ))) ^ 2 := by
    refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun k ↦ ?_
    have hts : ∑' γ : w, (ω' k * h k (dualWeightToECLM h_ws hω (b₀ γ))) ^ 2 = ω' k ^ 2 * S k := by
      simp_rw [mul_pow, tsum_mul_left]; rfl
    rw [hts]
    have hsq : ω' k ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 / (S k + 1) := by
      have h1 := pow_le_pow_left₀ (hω' k).le (min_le_right _ _) 2
      rwa [div_pow, Real.sq_sqrt (by linarith [hS_nonneg k])] at h1
    have hS_div : S k / (S k + 1) ≤ 1 := by rw [div_le_one (by linarith [hS_nonneg k])]; linarith
    have hhalf_sq : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
          = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := sq _
        _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_succ']
    calc ω' k ^ 2 * S k ≤ (((1 / 2 : ℝ) ^ (k + 1)) ^ 2 / (S k + 1)) * S k :=
          mul_le_mul_of_nonneg_right hsq (hS_nonneg k)
      _ = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * (S k / (S k + 1)) := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hS_div (by positivity)
      _ = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := mul_one _
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := hhalf_sq
  have hprod : Summable fun p : ℕ × w ↦
      (ω' p.1 * h p.1 (dualWeightToECLM h_ws hω (b₀ p.2))) ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hrow_sum, houter⟩
  exact ((summable_prod_of_nonneg fun p : w × ℕ ↦ sq_nonneg _).mp
    (hprod.comp_injective (Equiv.prodComm w ℕ).injective)).2

private theorem dualWeightIncl_mem_nuclearOperators
    {h : ℕ → Seminorm 𝕜 E} {h_mono : Monotone h}
    (h_ws : WithSeminorms h) (hh : ∀ k, (h k).IsHilbert)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {ω₁ : ℕ → ℝ} (hω₁ : ∀ k, 0 < ω₁ k) :
    ∃ (ω₃ : ℕ → ℝ) (hω₃ : ∀ k, 0 < ω₃ k) (hω₃₁ : ∀ k, ω₃ k ≤ ω₁ k),
      let _ : CompleteSpace (dualWeightSubmodule h ω₃) :=
        (isClosed_dualWeightSubmodule h_ws hω₃).completeSpace_coe
      dualWeightIncl h_ws hω₁ hω₃ hω₃₁ ∈
        TauCeti.nuclearOperators 𝕜 (dualWeightSubmodule h ω₁) (dualWeightSubmodule h ω₃) := by
  obtain ⟨ω₂, hω₂_pos, hω₂_le, hHS₁⟩ :=
    exists_shrunk_dualWeight_hilbertSchmidt h_ws hh h_nuc hω₁
  obtain ⟨ω₃, hω₃_pos, hω₃_le, hHS₂⟩ :=
    exists_shrunk_dualWeight_hilbertSchmidt h_ws hh h_nuc hω₂_pos
  have hω₃₁ : ∀ k, ω₃ k ≤ ω₁ k := fun k ↦ (hω₃_le k).trans (hω₂_le k)
  let _ : ∀ k, InnerProductSpace 𝕜 (h k).LocalCompletion :=
    fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)
  have : CompleteSpace (dualWeightSubmodule h ω₁) :=
    (isClosed_dualWeightSubmodule h_ws hω₁).completeSpace_coe
  have : CompleteSpace (dualWeightSubmodule h ω₂) :=
    (isClosed_dualWeightSubmodule h_ws hω₂_pos).completeSpace_coe
  have : CompleteSpace (dualWeightSubmodule h ω₃) :=
    (isClosed_dualWeightSubmodule h_ws hω₃_pos).completeSpace_coe
  let j₁₂ := dualWeightIncl h_ws hω₁ hω₂_pos hω₂_le
  let j₂₃ := dualWeightIncl h_ws hω₂_pos hω₃_pos hω₃_le
  let ι := dualWeightIncl h_ws hω₁ hω₃_pos hω₃₁
  have hj_comp : j₂₃.comp j₁₂ = ι := by
    ext u k
    change (j₂₃ (j₁₂ u) : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k = _
    rw [dualWeightToECLM_spec h_ws hω₃_pos, dualWeightToECLM_incl, dualWeightToECLM_incl]
    rfl
  refine ⟨ω₃, hω₃_pos, hω₃₁, ?_⟩
  change ι ∈ TauCeti.nuclearOperators 𝕜 (dualWeightSubmodule h ω₁) (dualWeightSubmodule h ω₃)
  rw [← hj_comp]
  obtain ⟨w₁, b₁, -⟩ := exists_hilbertBasis 𝕜 (dualWeightSubmodule h ω₁)
  obtain ⟨w₂, b₂, -⟩ := exists_hilbertBasis 𝕜 (dualWeightSubmodule h ω₂)
  have h₁ : j₁₂.adjoint.hilbertSchmidtEnergy b₂ ≠ ∞ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_adjoint j₁₂ b₁ b₂]
    exact hHS₁ b₁
  have hs1 := (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b₂).mp h₁
  have hs2 := (ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b₂).mp (hHS₂ b₂)
  have hprod : Summable fun i : w₂ ↦ ‖j₁₂.adjoint (b₂ i)‖ * ‖j₂₃ (b₂ i)‖ :=
    (hs1.add hs2).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
      nlinarith [sq_nonneg (‖j₁₂.adjoint (b₂ i)‖ - ‖j₂₃ (b₂ i)‖)]
  let g : w₂ → StrongDual 𝕜 (dualWeightSubmodule h ω₁) :=
    fun i ↦ InnerProductSpace.toDual 𝕜 (dualWeightSubmodule h ω₁) (j₁₂.adjoint (b₂ i))
  have hg_norm : ∀ i, ‖g i‖ = ‖j₁₂.adjoint (b₂ i)‖ := fun i ↦
    (InnerProductSpace.toDual 𝕜 _).norm_map _
  have hhas : ∀ x : dualWeightSubmodule h ω₁,
      HasSum (fun i : w₂ ↦ g i x • j₂₃ (b₂ i)) ((j₂₃ ∘L j₁₂) x) := fun x ↦
    (j₂₃.hasSum (b₂.hasSum_repr (j₁₂ x))).congr_fun fun i ↦ by
      simp only [g, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        HilbertBasis.repr_apply_apply, map_smul]
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine (TauCeti.nuclearGauge_le_tsum_of_hasSum (f := g)
    (y := fun i ↦ j₂₃ (b₂ i)) hhas).trans_lt ?_
  have hof : ENNReal.ofReal (∑' i : w₂, ‖g i‖ * ‖j₂₃ (b₂ i)‖) =
      ∑' i : w₂, ‖g i‖ₑ * ‖j₂₃ (b₂ i)‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (by simpa only [hg_norm] using hprod)]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [← hof]
  exact ENNReal.ofReal_lt_top

end FrechetWeight

end StrongDualNuclearFrechet

section StrongDualNuclearFrechetMain

private theorem exists_nuclear_strongDual_bound {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (s : Seminorm 𝕜 (StrongDual 𝕜 E)) (hs : Continuous s) :
    ∃ (ω₁ ω₃ : ℕ → ℝ) (hω₁ : ∀ k, 0 < ω₁ k) (hω₃ : ∀ k, 0 < ω₃ k)
      (hω₃₁ : ∀ k, ω₃ k ≤ ω₁ k) (h : ℕ → Seminorm 𝕜 E) (h_ws : WithSeminorms h)
      (ε : ℝ) (_ : 0 < ε),
      have : IsUniformAddGroup E := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
      let _ : CompleteSpace (dualWeightSubmodule h ω₃) :=
        (isClosed_dualWeightSubmodule h_ws hω₃).completeSpace_coe
      dualWeightIncl h_ws hω₁ hω₃ hω₃₁ ∈
        TauCeti.nuclearOperators 𝕜 (dualWeightSubmodule h ω₁) (dualWeightSubmodule h ω₃) ∧
      ∀ φ : StrongDual 𝕜 E,
        s φ ≤ ε⁻¹ * ‖ContinuousLinearMap.precomp 𝕜 (dualWeightToECLM h_ws hω₁) φ‖ := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (‹IsFrechetSpace 𝕜 E›).completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  obtain ⟨h, h_mono, h_ws, h_hilb, h_nuc⟩ :=
    IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms (𝕜 := 𝕜) (E := E)
  have hs_nhds : s.ball 0 1 ∈ 𝓝 (0 : StrongDual 𝕜 E) := s.ball_mem_nhds hs zero_lt_one
  obtain ⟨⟨B, ε⟩, ⟨hB_bdd, hε_pos⟩, hB_sub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := E) (σ := RingHom.id 𝕜)
      Metric.nhds_basis_ball).mem_iff.1 hs_nhds
  have hB_h_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, h k x ≤ M := fun k ↦ by
    obtain ⟨M, hM_pos, hM⟩ := (h_ws.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) k
    exact ⟨M, hM_pos.le, fun x hx ↦ (hM x hx).le⟩
  choose M hM_nonneg hM using hB_h_bdd
  let ω₁ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) / (M k + 1)
  have hω₁_pos : ∀ k, 0 < ω₁ k := fun k ↦ div_pos (by positivity) (by linarith [hM_nonneg k])
  obtain ⟨ω₃, hω₃_pos, hω₃₁, hι_nuc⟩ :=
    dualWeightIncl_mem_nuclearOperators h_ws h_hilb h_nuc hω₁_pos
  refine ⟨ω₁, ω₃, hω₁_pos, hω₃_pos, hω₃₁, h, h_ws, ε, hε_pos, hι_nuc, fun φ ↦ ?_⟩
  let T₁ : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 (dualWeightSubmodule h ω₁) :=
    ContinuousLinearMap.precomp 𝕜 (dualWeightToECLM h_ws hω₁_pos)
  have hB_sub_ball : ∀ x ∈ B, ∃ hx : Summable (fun k : ℕ ↦ (ω₁ k * h k x) ^ 2),
      ‖mkDualWeight h hω₁_pos x hx‖ ≤ 1 := fun x hxB ↦ by
    have hterm : ∀ k : ℕ, (ω₁ k * h k x) ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := fun k ↦ by
      have h1 : ω₁ k * h k x ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        calc
          ω₁ k * h k x ≤ ω₁ k * M k := mul_le_mul_of_nonneg_left (hM k x hxB) (hω₁_pos k).le
          _ = (1 / 2 : ℝ) ^ (k + 1) * (M k / (M k + 1)) := by simp only [ω₁]; ring
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := by
              gcongr; rw [div_le_one (by linarith [hM_nonneg k])]; linarith
          _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _
      exact pow_le_pow_left₀ (mul_nonneg (hω₁_pos k).le (apply_nonneg _ _)) h1 2
    have hgeom_sq : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) :=
      (summable_geometric_two.mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity)
        fun k ↦ by
          have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          calc ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
              = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := sq _
            _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_succ']
    have hsum : Summable (fun k : ℕ ↦ (ω₁ k * h k x) ^ 2) :=
      hgeom_sq.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    refine ⟨hsum, le_of_sq_le_sq ?_ zero_le_one⟩
    rw [one_pow, norm_sq_mkDualWeight]
    calc
      ∑' k : ℕ, (ω₁ k * h k x) ^ 2 ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 :=
        hsum.tsum_le_tsum hterm hgeom_sq
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        hgeom_sq.tsum_le_tsum (fun k ↦ by
          have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          calc ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
              = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := sq _
            _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_succ'])
          (summable_geometric_two.mul_left (1 / 2 : ℝ))
      _ = 1 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  have hmem_ball : ∀ x ∈ B, ‖φ x‖ ≤ ‖T₁ φ‖ := fun x hxB ↦ by
    obtain ⟨hx_sum, hx_norm⟩ := hB_sub_ball x hxB
    have hval : φ x = T₁ φ (mkDualWeight h hω₁_pos x hx_sum) := by
      change φ x = φ (dualWeightToECLM h_ws hω₁_pos (mkDualWeight h hω₁_pos x hx_sum))
      rw [dualWeightSubmodule_val_unique h_ws hω₁_pos
        (dualWeightToECLM_spec h_ws hω₁_pos (mkDualWeight h hω₁_pos x hx_sum))
        (fun _ ↦ rfl)]
    rw [hval]
    exact ((T₁ φ).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx_norm)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let r : ℝ := ε⁻¹ * ‖T₁ φ‖ + δ
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos
    (mul_nonneg (inv_nonneg.2 hε_pos.le) (norm_nonneg _)) hδ
  have hball_mem : ((r : 𝕜)⁻¹ • φ) ∈ s.ball 0 1 := by
    refine hB_sub fun x hxB ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, smul_apply, norm_smul,
      norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos]
    have h1 : r⁻¹ * ‖φ x‖ ≤ r⁻¹ * ‖T₁ φ‖ :=
      mul_le_mul_of_nonneg_left (hmem_ball x hxB) (inv_nonneg.2 hr_pos.le)
    have h2 : r⁻¹ * ‖T₁ φ‖ < ε := by
      rw [inv_mul_lt_iff₀ hr_pos, mul_comm r ε]
      have hεr : ε * r = ‖T₁ φ‖ + ε * δ := by
        dsimp only [r]
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul]
      rw [hεr]
      linarith [mul_pos hε_pos hδ]
    exact h1.trans_lt h2
  rw [Seminorm.mem_ball_zero, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hr_pos] at hball_mem
  exact (by simpa only [mul_one] using ((inv_mul_lt_iff₀ hr_pos).1 hball_mem).le)

/-- **Nuclearity of the strong dual of a nuclear Fréchet space**: for any nuclear Fréchet space
`E` over `[RCLike 𝕜]`, the strong dual `StrongDual 𝕜 E` is nuclear. -/
theorem IsNuclearSpace.strongDual_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  have := (‹IsFrechetSpace 𝕜 E›).t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  refine IsNuclearSpace.of_forall_exists_absolutelySumming_two fun s hs ↦ ?_
  obtain ⟨ω₁, ω₃, hω₁_pos, hω₃_pos, hω₃₁, h, h_ws, ε, hε_pos, hι_nuc, hs_le_T₁⟩ :=
    exists_nuclear_strongDual_bound s hs
  have : CompleteSpace (dualWeightSubmodule h ω₃) :=
    (isClosed_dualWeightSubmodule h_ws hω₃_pos).completeSpace_coe
  let ι := dualWeightIncl h_ws hω₁_pos hω₃_pos hω₃₁
  have hT_adj_2sum : ContinuousLinearMap.precomp 𝕜 ι ∈
      TauCeti.absolutelySummingOperators 𝕜 2
        (StrongDual 𝕜 (dualWeightSubmodule h ω₃)) (StrongDual 𝕜 (dualWeightSubmodule h ω₁)) :=
    TauCeti.mem_absolutelySummingOperators_of_mem_nuclear 2
      (ContinuousLinearMap.precomp_mem_nuclearOperators hι_nuc)
  let T₁ : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 (dualWeightSubmodule h ω₁) :=
    ContinuousLinearMap.precomp 𝕜 (dualWeightToECLM h_ws hω₁_pos)
  let T₃ : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 (dualWeightSubmodule h ω₃) :=
    ContinuousLinearMap.precomp 𝕜 (dualWeightToECLM h_ws hω₃_pos)
  have hT_compat : ContinuousLinearMap.precomp 𝕜 ι ∘L T₃ = T₁ := by
    ext φ u
    change φ (dualWeightToECLM h_ws hω₃_pos (ι u)) = φ (dualWeightToECLM h_ws hω₁_pos u)
    rw [dualWeightToECLM_incl]
  let q₀ : Seminorm 𝕜 (StrongDual 𝕜 E) :=
    (normSeminorm 𝕜 (StrongDual 𝕜 (dualWeightSubmodule h ω₃))).comp T₃.toLinearMap
  let q : Seminorm 𝕜 (StrongDual 𝕜 E) := s ⊔ q₀
  have hq₀_cont : Continuous q₀ := continuous_norm.comp T₃.continuous
  have hq_cont : Continuous q := hs.max hq₀_cont
  have hpq : s ≤ q := le_sup_left
  refine ⟨q, hq_cont, hpq, ?_⟩
  obtain ⟨π₂_const, hπ₂_nonneg, hpi_bound⟩ :=
    TauCeti.mem_absolutelySummingOperators_iff.1 hT_adj_2sum
  rw [TauCeti.mem_absolutelySummingOperators_iff]
  refine ⟨ε⁻¹ * π₂_const, by positivity, fun n v ↦ ?_⟩
  let lhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun u ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (u i))‖
  let rhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun u ↦ (ε⁻¹ * π₂_const) * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 u
  have hlhs_cont : Continuous lhs := by
    have hcomp : Continuous (fun u : Fin n → q.LocalCompletion ↦
        fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (u i)) :=
      continuous_pi fun i ↦ (Seminorm.localLinkingOfLe hpq).continuous.comp (continuous_apply i)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ s.LocalCompletion)).comp hcomp).norm
  have hrhs_cont : Continuous rhs :=
    continuous_const.mul (TauCeti.continuous_weakLpNorm (𝕜 := 𝕜) (E := q.LocalCompletion) 2)
  have hdense : DenseRange (Pi.map fun _ : Fin n ↦ q.toLocalCompletion) :=
    DenseRange.piMap (fun _ ↦ q.denseRange_toLocalCompletion)
  have hclosed : IsClosed {u : Fin n → q.LocalCompletion | lhs u ≤ rhs u} :=
    isClosed_le hlhs_cont hrhs_cont
  refine hdense.induction_on v hclosed fun φ ↦ ?_
  dsimp only [lhs, rhs, Pi.map]
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hLHS_le : ‖WithLp.toLp 2 (fun i : Fin n ↦
      Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (φ i)))‖ ≤
      ε⁻¹ * ‖WithLp.toLp 2 (fun i : Fin n ↦ ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i)))‖ := by
    rw [PiLp.norm_eq_sum h2pos, PiLp.norm_eq_sum h2pos, ENNReal.toReal_ofNat, one_div]
    have hterm : ∀ i : Fin n,
        ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (φ i))‖ ^ (2 : ℝ) ≤
          (ε⁻¹ * ‖ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i))‖) ^ (2 : ℝ) := fun i ↦ by
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion]
      have heq : ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i)) = T₁ (φ i) := by
        simpa using DFunLike.congr_fun hT_compat (φ i)
      rw [heq]
      exact Real.rpow_le_rpow (apply_nonneg s _) (hs_le_T₁ (φ i)) (by norm_num)
    have hsum_le : ∑ i : Fin n,
        ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (φ i))‖ ^ (2 : ℝ) ≤
        (ε⁻¹) ^ (2 : ℝ) * ∑ i : Fin n,
          ‖ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i))‖ ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [Real.mul_rpow (inv_nonneg.2 hε_pos.le) (norm_nonneg _)] using hterm i
    calc
      (∑ i : Fin n, ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (φ i))‖ ^ (2 : ℝ)) ^
          (2 : ℝ)⁻¹
          ≤ ((ε⁻¹) ^ (2 : ℝ) * ∑ i : Fin n,
              ‖ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i))‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by norm_num)
      _ = ε⁻¹ * (∑ i : Fin n,
            ‖ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i))‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
          rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul (inv_nonneg.2 hε_pos.le)]
          norm_num
  have hpi : ‖WithLp.toLp 2 (fun i : Fin n ↦ ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i)))‖ ≤
      π₂_const * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ T₃ (φ i)) :=
    hpi_bound n _
  let L₃ : q.LocalCompletion →L[𝕜] StrongDual 𝕜 (dualWeightSubmodule h ω₃) :=
    q.localCompletionLift T₃.toLinearMap 1 fun ψ ↦ by
      rw [one_mul]
      exact le_sup_right (a := s ψ) (b := q₀ ψ)
  have hweak : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ L₃ (q.toLocalCompletion (φ i))) ≤
      ‖L₃‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ q.toLocalCompletion (φ i)) :=
    TauCeti.weakLpNorm_comp_le 2 L₃ _
  have hL₃_norm : ‖L₃‖ ≤ 1 := q.norm_localCompletionLift_le _ 1 zero_le_one _
  have hL₃_eq : (fun i : Fin n ↦ L₃ (q.toLocalCompletion (φ i))) =
      fun i : Fin n ↦ T₃ (φ i) := funext fun i ↦ by simp [L₃]
  rw [hL₃_eq] at hweak
  calc
    ‖WithLp.toLp 2 (fun i : Fin n ↦ Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (φ i)))‖
        ≤ ε⁻¹ * ‖WithLp.toLp 2 (fun i : Fin n ↦ ContinuousLinearMap.precomp 𝕜 ι (T₃ (φ i)))‖ :=
          hLHS_le
    _ ≤ ε⁻¹ * (π₂_const * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ T₃ (φ i))) :=
        mul_le_mul_of_nonneg_left hpi (inv_nonneg.2 hε_pos.le)
    _ ≤ ε⁻¹ * (π₂_const * (1 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2
          (fun i : Fin n ↦ q.toLocalCompletion (φ i)))) := by
        gcongr
        exact hweak.trans (mul_le_mul_of_nonneg_right hL₃_norm (apply_nonneg _ _))
    _ = (ε⁻¹ * π₂_const) *
          TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : Fin n ↦ q.toLocalCompletion (φ i)) := by ring

end StrongDualNuclearFrechetMain

/-! ### 6. Concrete non-vacuity witnesses on Schwartz space -/

section SchwartzWitnesses

open scoped SchwartzMap

/-- Every Schwartz space `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` is a Montel space. -/
theorem SchwartzMap.montelSpace (d : ℕ) :
    MontelSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsUniformAddGroup 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    IsFrechetSpace.isUniformAddGroup (𝕜 := ℂ)
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isNuclearSpace d
  IsNuclearSpace.toMontelSpace

/-- The strong dual `StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` (tempered distributions) is a
nuclear space. -/
theorem SchwartzMap.isNuclearSpace_strongDual (d : ℕ) :
    IsNuclearSpace ℂ (StrongDual ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :=
  let _ : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.isNuclearSpace d
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- The completed projective tensor product
`LocallyConvex.CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)`
`𝓢(EuclideanSpace ℝ (Fin n), ℂ)` is a nuclear space. -/
theorem SchwartzMap.isNuclearSpace_completedProjectiveTensor (m n : ℕ) :
    IsNuclearSpace ℂ (LocallyConvex.CompletedProjectiveTensor ℂ
      𝓢(EuclideanSpace ℝ (Fin m), ℂ) 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.isNuclearSpace m
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.isNuclearSpace n
  LocallyConvex.CompletedProjectiveTensor.isNuclearSpace

end SchwartzWitnesses
